module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PuiseuxWitness
public import PaperLib.Geometry.RealAlgebraic.OneDim
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Geometry.RealAlgebraic.Nash.Derivative

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Geometry.RealAlgebraic.Nash.Inverse
import TauCeti.Geometry.RealAlgebraic.Nash.LocallySemialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Derivative

/-!
# Univariate Nash Functions, Rings, and Noetherianity

Develops the univariate theory of real semialgebraic and Nash functions on `ℝ`, connecting
`TauCeti.IsSemialgebraicOn` and `TauCeti.IsNashAt`:

1. **Univariate semialgebraic and Nash predicates** (`TauCeti.IsUnarySemialgebraicOn`,
   `TauCeti.IsUnarySemialgebraic`, `TauCeti.IsUnaryNashOn`, `TauCeti.IsUnaryNash`): complete
   `_def`/`_iff` API, algebraic and differential closure (`const`, `id`, `add`, `neg`, `sub`,
   `mul`, `pow`, `smul`, `inv`, `div`, `Finset.sum`, `Finset.prod`, `Real.sqrt`, `Polynomial.eval`,
   rational powers `t ↦ t ^ (q : ℝ)` on `I ⊆ Ioi 0`, `deriv`, `iteratedDeriv`, affine
   reparametrizations), open-interval equivalence with pointwise `IsNashAt`, plus `[Nontrivial]`
   separation witnesses (`abs` and `Real.sin`).
2. **Rings, positive subsemirings, and Noetherianity** (`TauCeti.UnaryNashSubalgebra`,
   `TauCeti.unaryNashPolyRestriction`, `TauCeti.isDomain_unaryNashSubalgebra`,
   `TauCeti.finite_zeros_of_isUnaryNashOn`, `TauCeti.exists_unit_mul_prod_zeros_of_ne_zero`,
   `TauCeti.existsUnique_monic_poly_generator_ideal_unaryNashSubalgebra`,
   `TauCeti.isPrincipalIdealRing_unaryNashSubalgebra`,
   `TauCeti.isNoetherianRing_unaryNashSubalgebra`, `TauCeti.unaryNashNonnegSubsemiring`):
   the `ℝ`-subalgebra of univariate Nash functions on `I : Set ℝ`, its nonnegative subsemiring,
   injective polynomial restriction, integral domain structure, finiteness of zeros and
   analytic-multiplicity factorization, and unique monic polynomial ideal generators showing that
   `UnaryNashSubalgebra I` is a PID (and hence Noetherian) on every nonempty open interval or ray.

See `PaperLib.Geometry.RealAlgebraic.NashGerm` for Puiseux germs, Nash derivative growth
bounds, `ContDiffOn ℝ ⊤` equivalence, and semialgebraic `C^k` cutoffs.

## Main declarations

- `TauCeti.IsUnarySemialgebraicOn`, `TauCeti.IsUnarySemialgebraic`,
  `TauCeti.IsUnaryNashOn`, `TauCeti.IsUnaryNash`
- `TauCeti.isUnaryNashOn_iff_forall_isNashAt`
- `TauCeti.UnaryNashSubalgebra`, `TauCeti.unaryNashNonnegSubsemiring`,
  `TauCeti.unaryNashPolyRestriction`, `TauCeti.unaryNashPolyRestriction_injective`,
  `TauCeti.isDomain_unaryNashSubalgebra`, `TauCeti.finite_zeros_of_isUnaryNashOn`,
  `TauCeti.exists_unit_mul_prod_zeros_of_ne_zero`,
  `TauCeti.existsUnique_monic_poly_generator_ideal_unaryNashSubalgebra`,
  `TauCeti.isPrincipalIdealRing_unaryNashSubalgebra`,
  `TauCeti.isNoetherianRing_unaryNashSubalgebra`
-/

@[expose] public section

open Filter Polynomial Set Topology

namespace TauCeti

/-! ### 1. Univariate Semialgebraic and Nash Predicates -/

/-- A univariate real function `f : ℝ → ℝ` is *semialgebraic on `D`* if the corresponding map
`x ↦ fun _ : Unit ↦ f (x 0)` is semialgebraic on `{x : Fin 1 → ℝ | x 0 ∈ D}`. -/
def IsUnarySemialgebraicOn (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) {x : Fin 1 → ℝ | x 0 ∈ D}

/-- Definitional equality for `TauCeti.IsUnarySemialgebraicOn`. -/
theorem isUnarySemialgebraicOn_def (f : ℝ → ℝ) (D : Set ℝ) :
    IsUnarySemialgebraicOn f D =
      IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) {x : Fin 1 → ℝ | x 0 ∈ D} :=
  rfl

/-- Unfolding characterization of `TauCeti.IsUnarySemialgebraicOn`. -/
@[simp, grind =]
theorem isUnarySemialgebraicOn_iff {f : ℝ → ℝ} {D : Set ℝ} :
    IsUnarySemialgebraicOn f D ↔
      IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) {x : Fin 1 → ℝ | x 0 ∈ D} :=
  Iff.rfl

/-- A univariate real function `f : ℝ → ℝ` is *semialgebraic* if it is semialgebraic on `univ`. -/
def IsUnarySemialgebraic (f : ℝ → ℝ) : Prop :=
  IsUnarySemialgebraicOn f univ

/-- Definitional equality for `TauCeti.IsUnarySemialgebraic`. -/
theorem isUnarySemialgebraic_def (f : ℝ → ℝ) :
    IsUnarySemialgebraic f = IsUnarySemialgebraicOn f univ :=
  rfl

/-- Unfolding characterization of `TauCeti.IsUnarySemialgebraic`. -/
@[simp, grind =]
theorem isUnarySemialgebraic_iff {f : ℝ → ℝ} :
    IsUnarySemialgebraic f ↔ IsUnarySemialgebraicOn f univ :=
  Iff.rfl

/-- A univariate real function `f : ℝ → ℝ` is *Nash on `I`* if it is real-analytic on a
neighbourhood of every point of `I` and semialgebraic on `I`. -/
def IsUnaryNashOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  AnalyticOnNhd ℝ f I ∧ IsUnarySemialgebraicOn f I

/-- Definitional equality for `TauCeti.IsUnaryNashOn`. -/
theorem isUnaryNashOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsUnaryNashOn f I = (AnalyticOnNhd ℝ f I ∧ IsUnarySemialgebraicOn f I) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsUnaryNashOn`. -/
@[simp, grind =]
theorem isUnaryNashOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsUnaryNashOn f I ↔ AnalyticOnNhd ℝ f I ∧ IsUnarySemialgebraicOn f I :=
  Iff.rfl

/-- A univariate real function `f : ℝ → ℝ` is *globally Nash* if it is Nash on `univ`. -/
def IsUnaryNash (f : ℝ → ℝ) : Prop :=
  IsUnaryNashOn f univ

/-- Definitional equality for `TauCeti.IsUnaryNash`. -/
theorem isUnaryNash_def (f : ℝ → ℝ) :
    IsUnaryNash f = IsUnaryNashOn f univ :=
  rfl

/-- Unfolding characterization of `TauCeti.IsUnaryNash`. -/
@[simp, grind =]
theorem isUnaryNash_iff {f : ℝ → ℝ} :
    IsUnaryNash f ↔ IsUnaryNashOn f univ :=
  Iff.rfl

private lemma isSemialgebraic_fin1_iff {D : Set ℝ} :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D} ↔ D.IsFiniteUnionOfPointsAndIntervals :=
  isSemialgebraic_setOf_apply_zero_mem_iff

lemma isSemialgebraic_fin1_of_isOpenIntervalOrRay {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I} :=
  isSemialgebraic_of_isOpenIntervalOrRay hI

private lemma isPreconnected_of_isOpenIntervalOrRay {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) : IsPreconnected I := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact isPreconnected_empty
  · exact isPreconnected_univ
  · exact isPreconnected_Iio
  · exact isPreconnected_Ioi
  · exact isPreconnected_Ioo

private lemma isOpen_fin1_preimage {I : Set ℝ} (hI : IsOpen I) :
    IsOpen {x : Fin 1 → ℝ | x 0 ∈ I} :=
  hI.preimage (continuous_apply 0)

private lemma const_apply_zero_fin1 (x : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ x 0) = x :=
  funext fun i ↦ congrArg x (Subsingleton.elim 0 i)

/-! #### Basic API for `IsUnarySemialgebraicOn` and `IsUnaryNashOn` -/

theorem IsUnarySemialgebraicOn.isSemialgebraic {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D} :=
  IsSemialgebraicOn.isSemialgebraic hf

theorem IsUnarySemialgebraicOn.isFiniteUnionOfPointsAndIntervals {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) : D.IsFiniteUnionOfPointsAndIntervals :=
  isSemialgebraic_fin1_iff.mp hf.isSemialgebraic

theorem IsUnarySemialgebraicOn.mono {f : ℝ → ℝ} {D₁ D₂ : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D₂) (hD₁ : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D₁})
    (hsub : D₁ ⊆ D₂) : IsUnarySemialgebraicOn f D₁ :=
  IsSemialgebraicOn.mono hf hD₁ fun _ hx ↦ hsub hx

theorem IsUnarySemialgebraicOn.mono_of_isOpenIntervalOrRay {f : ℝ → ℝ} {I D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hI : I.IsOpenIntervalOrRay) (hsub : I ⊆ D) :
    IsUnarySemialgebraicOn f I :=
  hf.mono (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI) hsub

theorem IsUnarySemialgebraic.isUnarySemialgebraicOn {f : ℝ → ℝ} (hf : IsUnarySemialgebraic f)
    {D : Set ℝ} (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D}) : IsUnarySemialgebraicOn f D :=
  hf.mono hD (subset_univ D)

theorem IsUnarySemialgebraicOn.congr {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (h : D.EqOn f g) : IsUnarySemialgebraicOn g D :=
  IsSemialgebraicOn.congr hf fun _ hx ↦ funext fun _ ↦ h hx

theorem isUnarySemialgebraicOn_congr {f g : ℝ → ℝ} {D : Set ℝ} (h : D.EqOn f g) :
    IsUnarySemialgebraicOn f D ↔ IsUnarySemialgebraicOn g D :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

theorem isUnarySemialgebraicOn_empty (f : ℝ → ℝ) : IsUnarySemialgebraicOn f ∅ := by
  simp [IsUnarySemialgebraicOn]

theorem isUnarySemialgebraicOn_const (c : ℝ) {D : Set ℝ}
    (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D}) :
    IsUnarySemialgebraicOn (fun _ ↦ c) D :=
  isSemialgebraicOn_const (fun _ : Unit ↦ c) hD

theorem isUnarySemialgebraic_const (c : ℝ) : IsUnarySemialgebraic (fun _ ↦ c) :=
  isUnarySemialgebraicOn_const c (by simp)

theorem isUnarySemialgebraicOn_id {D : Set ℝ} (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D}) :
    IsUnarySemialgebraicOn id D := by
  simpa [IsUnarySemialgebraicOn] using isSemialgebraicOn_eval (fun _ : Unit ↦ MvPolynomial.X 0) hD

theorem isUnarySemialgebraic_id : IsUnarySemialgebraic id :=
  isUnarySemialgebraicOn_id (by simp)

theorem IsUnarySemialgebraicOn.add {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hg : IsUnarySemialgebraicOn g D) :
    IsUnarySemialgebraicOn (fun t ↦ f t + g t) D :=
  IsSemialgebraicOn.add hf hg

theorem IsUnarySemialgebraic.add {f g : ℝ → ℝ}
    (hf : IsUnarySemialgebraic f) (hg : IsUnarySemialgebraic g) :
    IsUnarySemialgebraic (fun t ↦ f t + g t) :=
  IsUnarySemialgebraicOn.add hf hg

theorem IsUnarySemialgebraicOn.neg {f : ℝ → ℝ} {D : Set ℝ} (hf : IsUnarySemialgebraicOn f D) :
    IsUnarySemialgebraicOn (fun t ↦ -f t) D :=
  IsSemialgebraicOn.neg hf

theorem IsUnarySemialgebraic.neg {f : ℝ → ℝ} (hf : IsUnarySemialgebraic f) :
    IsUnarySemialgebraic (fun t ↦ -f t) :=
  IsUnarySemialgebraicOn.neg hf

theorem IsUnarySemialgebraicOn.sub {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hg : IsUnarySemialgebraicOn g D) :
    IsUnarySemialgebraicOn (fun t ↦ f t - g t) D :=
  IsSemialgebraicOn.sub hf hg

theorem IsUnarySemialgebraic.sub {f g : ℝ → ℝ}
    (hf : IsUnarySemialgebraic f) (hg : IsUnarySemialgebraic g) :
    IsUnarySemialgebraic (fun t ↦ f t - g t) :=
  IsUnarySemialgebraicOn.sub hf hg

theorem IsUnarySemialgebraicOn.mul {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hg : IsUnarySemialgebraicOn g D) :
    IsUnarySemialgebraicOn (fun t ↦ f t * g t) D :=
  IsSemialgebraicOn.mul hf hg

theorem IsUnarySemialgebraic.mul {f g : ℝ → ℝ}
    (hf : IsUnarySemialgebraic f) (hg : IsUnarySemialgebraic g) :
    IsUnarySemialgebraic (fun t ↦ f t * g t) :=
  IsUnarySemialgebraicOn.mul hf hg

theorem IsUnarySemialgebraicOn.smul {f : ℝ → ℝ} {D : Set ℝ} (c : ℝ)
    (hf : IsUnarySemialgebraicOn f D) : IsUnarySemialgebraicOn (fun t ↦ c * f t) D :=
  (isUnarySemialgebraicOn_const c hf.isSemialgebraic).mul hf

theorem IsUnarySemialgebraic.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsUnarySemialgebraic f) :
    IsUnarySemialgebraic (fun t ↦ c * f t) :=
  IsUnarySemialgebraicOn.smul c hf

theorem IsUnarySemialgebraicOn.pow {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (n : ℕ) : IsUnarySemialgebraicOn (fun t ↦ f t ^ n) D := by
  induction n with
  | zero => simpa using isUnarySemialgebraicOn_const 1 hf.isSemialgebraic
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem IsUnarySemialgebraic.pow {f : ℝ → ℝ} (hf : IsUnarySemialgebraic f) (n : ℕ) :
    IsUnarySemialgebraic (fun t ↦ f t ^ n) :=
  IsUnarySemialgebraicOn.pow hf n

theorem isUnarySemialgebraicOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {D : Set ℝ}
    (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D})
    (hf : ∀ i ∈ s, IsUnarySemialgebraicOn (f i) D) :
    IsUnarySemialgebraicOn (fun t ↦ ∑ i ∈ s, f i t) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnarySemialgebraicOn_const 0 hD
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isUnarySemialgebraicOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {D : Set ℝ}
    (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D})
    (hf : ∀ i ∈ s, IsUnarySemialgebraicOn (f i) D) :
    IsUnarySemialgebraicOn (fun t ↦ ∏ i ∈ s, f i t) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnarySemialgebraicOn_const 1 hD
  | @insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isUnarySemialgebraicOn_polynomial_eval (P : ℝ[X]) {D : Set ℝ}
    (hD : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ D}) :
    IsUnarySemialgebraicOn (fun t ↦ P.eval t) D := by
  have heq : (fun t : ℝ ↦ P.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i :=
    funext fun t ↦ P.eval_eq_sum_range t
  rw [heq]
  exact isUnarySemialgebraicOn_finset_sum _ hD fun i _ ↦
    (isUnarySemialgebraicOn_id hD |>.pow i).smul (P.coeff i)

theorem isUnarySemialgebraic_polynomial_eval (P : ℝ[X]) :
    IsUnarySemialgebraic (fun t ↦ P.eval t) :=
  isUnarySemialgebraicOn_polynomial_eval P (by simp)

theorem IsUnarySemialgebraicOn.comp {f g : ℝ → ℝ} {D₁ D₂ : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D₂) (hg : IsUnarySemialgebraicOn g D₁)
    (hmaps : MapsTo g D₁ D₂) : IsUnarySemialgebraicOn (f ∘ g) D₁ := by
  let g' : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ g (x 0)
  have hg' : IsSemialgebraicOn g' {x : Fin 1 → ℝ | x 0 ∈ D₁} :=
    IsSemialgebraicOn.pi hg.isSemialgebraic fun _ ↦ hg
  have hf' : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D₂} := hf
  exact hf'.comp hg' fun x hx ↦ hmaps hx

theorem IsUnarySemialgebraicOn.inv {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) : IsUnarySemialgebraicOn (fun t ↦ (f t)⁻¹) D := by
  have hinv_univ : IsUnarySemialgebraic (fun u : ℝ ↦ u⁻¹) := by
    refine isSemialgebraicOn_def.mpr ⟨by simp, ?_⟩
    let p_x : MvPolynomial (Fin 1 ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl 0)
    let p_y : MvPolynomial (Fin 1 ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
    have hS : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ |
        (z (Sum.inl 0) = 0 ∧ z (Sum.inr ()) = 0) ∨ z (Sum.inl 0) * z (Sum.inr ()) = 1} := by
      convert ((isSemialgebraic_eval_eq_zero p_x).inter
        (isSemialgebraic_eval_eq_zero p_y)).union
        (isSemialgebraic_eval_eq (p_x * p_y) 1) using 1
      ext z
      simp [p_x, p_y]
    convert hS using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, true_and, mem_ofPred_eq]
    by_cases hx0 : z (Sum.inl 0) = 0
    · constructor
      · intro hy; left; exact ⟨hx0, by rw [← hy, show (z ∘ Sum.inl) 0 = 0 from hx0, inv_zero]⟩
      · rintro (⟨_, hy⟩ | hmul)
        · rw [show (z ∘ Sum.inl) 0 = 0 from hx0, inv_zero, hy]
        · exfalso; simp [hx0] at hmul
    · constructor
      · intro hy; right; rw [← hy]; exact mul_inv_cancel₀ hx0
      · rintro (⟨hx0', _⟩ | hmul)
        · exact absurd hx0' hx0
        · exact (eq_inv_of_mul_eq_one_right hmul).symm
  exact IsUnarySemialgebraicOn.comp hinv_univ hf (mapsTo_univ _ _)

theorem IsUnarySemialgebraic.inv {f : ℝ → ℝ} (hf : IsUnarySemialgebraic f) :
    IsUnarySemialgebraic (fun t ↦ (f t)⁻¹) :=
  IsUnarySemialgebraicOn.inv hf

theorem IsUnarySemialgebraicOn.div {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hg : IsUnarySemialgebraicOn g D) :
    IsUnarySemialgebraicOn (fun t ↦ f t / g t) D := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem IsUnarySemialgebraic.div {f g : ℝ → ℝ}
    (hf : IsUnarySemialgebraic f) (hg : IsUnarySemialgebraic g) :
    IsUnarySemialgebraic (fun t ↦ f t / g t) :=
  IsUnarySemialgebraicOn.div hf hg

theorem IsUnarySemialgebraicOn.sqrt {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) :
    IsUnarySemialgebraicOn (fun t ↦ Real.sqrt (f t)) D := by
  have hsqrt_univ : IsUnarySemialgebraic Real.sqrt := by
    refine isSemialgebraicOn_def.mpr ⟨by simp, ?_⟩
    let p_x : MvPolynomial (Fin 1 ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl 0)
    let p_y : MvPolynomial (Fin 1 ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
    have hS : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ |
        0 ≤ z (Sum.inr ()) ∧
        ((z (Sum.inl 0) ≤ 0 ∧ z (Sum.inr ()) = 0) ∨
          (0 ≤ z (Sum.inl 0) ∧ z (Sum.inr ()) ^ 2 = z (Sum.inl 0)))} := by
      convert (isSemialgebraic_eval_nonneg p_y).inter
        (((isSemialgebraic_eval_nonpos p_x).inter (isSemialgebraic_eval_eq_zero p_y)).union
          ((isSemialgebraic_eval_nonneg p_x).inter (isSemialgebraic_eval_eq (p_y ^ 2) p_x))) using 1
      ext z
      simp [p_x, p_y]
    convert hS using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, true_and, mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨hy ▸ Real.sqrt_nonneg _, ?_⟩
      by_cases hnn : 0 ≤ z (Sum.inl 0)
      · right; exact ⟨hnn, by rw [← hy]; exact Real.sq_sqrt hnn⟩
      · left
        exact ⟨le_of_not_ge hnn, by rw [← hy]; exact Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn)⟩
    · rintro ⟨hy0, ⟨hx0, hy⟩ | ⟨hx0, hsq⟩⟩
      · change Real.sqrt (z (Sum.inl 0)) = z (Sum.inr ())
        rw [Real.sqrt_eq_zero_of_nonpos hx0, hy]
      · exact (Real.sqrt_eq_iff_eq_sq hx0 hy0).mpr hsq.symm
  exact IsUnarySemialgebraicOn.comp hsqrt_univ hf (mapsTo_univ _ _)

theorem IsUnarySemialgebraic.sqrt {f : ℝ → ℝ} (hf : IsUnarySemialgebraic f) :
    IsUnarySemialgebraic (fun t ↦ Real.sqrt (f t)) :=
  IsUnarySemialgebraicOn.sqrt hf

theorem IsUnarySemialgebraicOn.comp_affine {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (a b : ℝ) :
    IsUnarySemialgebraicOn (fun t ↦ f (a * t + b)) {t | a * t + b ∈ D} := by
  let p : Fin 1 → MvPolynomial (Fin 1) ℝ :=
    fun _ ↦ MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b
  have hcomp := hf.comp_eval p
  convert hcomp using 1
  simp [p, Function.comp_def]

theorem IsUnarySemialgebraic.comp_affine {f : ℝ → ℝ}
    (hf : IsUnarySemialgebraic f) (a b : ℝ) :
    IsUnarySemialgebraic (fun t ↦ f (a * t + b)) := by
  simpa [IsUnarySemialgebraic] using IsUnarySemialgebraicOn.comp_affine hf a b

theorem IsUnarySemialgebraicOn.comp_const_add {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (c : ℝ) :
    IsUnarySemialgebraicOn (fun t ↦ f (c + t)) {t | c + t ∈ D} := by
  simpa [one_mul, add_comm] using hf.comp_affine 1 c

theorem IsUnarySemialgebraicOn.comp_const_sub {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (c : ℝ) :
    IsUnarySemialgebraicOn (fun t ↦ f (c - t)) {t | c - t ∈ D} := by
  simpa [sub_eq_add_neg, neg_one_mul, add_comm] using hf.comp_affine (-1) c

theorem isUnarySemialgebraicOn_rpow_rat {q : ℚ} {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (hpos : I ⊆ Ioi 0) :
    IsUnarySemialgebraicOn (fun t : ℝ ↦ t ^ (q : ℝ)) I := by
  refine isSemialgebraicOn_def.mpr ⟨hI, ?_⟩
  let m : ℤ := q.num; let p : ℕ := q.den; have hp : 0 < p := q.pos
  let S : Set ((Fin 1 ⊕ Unit) → ℝ) :=
    {z | z ∘ Sum.inl ∈ {x : Fin 1 → ℝ | x 0 ∈ I} ∧ 0 < z (Sum.inr ()) ∧
      z (Sum.inr ()) ^ p = z (Sum.inl 0) ^ m}
  have hS : IsSemialgebraic S := by
    have hD : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | z ∘ Sum.inl ∈ {x : Fin 1 → ℝ | x 0 ∈ I}} :=
      hI.preimage_comp Sum.inl
    have hpos_y : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inr ())} := by
      simpa using isSemialgebraic_eval_pos
        (MvPolynomial.X (Sum.inr ()) : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
    have heq : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ |
        0 < z (Sum.inl 0) ∧ z (Sum.inr ()) ^ p = z (Sum.inl 0) ^ m} := by
      have hpos_x : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inl 0)} := by
        simpa using
          isSemialgebraic_eval_pos (MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
      rcases le_or_gt 0 m with hm | hm
      · let k : ℕ := m.toNat; have hk : (k : ℤ) = m := Int.toNat_of_nonneg hm
        convert hpos_x.inter (isSemialgebraic_eval_eq
          (MvPolynomial.X (Sum.inr ()) ^ p : MvPolynomial (Fin 1 ⊕ Unit) ℝ)
          (MvPolynomial.X (Sum.inl 0) ^ k)) using 1
        ext z; simp [← hk]
      · let k : ℕ := (-m).toNat; have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        convert hpos_x.inter (isSemialgebraic_eval_eq
          ((MvPolynomial.X (Sum.inr ()) ^ p * MvPolynomial.X (Sum.inl 0) ^ k :
            MvPolynomial (Fin 1 ⊕ Unit) ℝ)) 1) using 1
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, map_mul, map_pow, map_one, MvPolynomial.eval_X]
        refine and_congr_right fun hx0 ↦ ?_
        rw [show z (Sum.inl 0) ^ k = (z (Sum.inl 0) ^ m)⁻¹ by rw [← zpow_natCast, hk, zpow_neg],
          mul_inv_eq_one₀ (zpow_ne_zero m hx0.ne')]
    have hset : S = {z : Fin 1 ⊕ Unit → ℝ | z ∘ Sum.inl ∈ {x : Fin 1 → ℝ | x 0 ∈ I}} ∩
        ({z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inr ())} ∩
          {z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inl 0) ∧ z (Sum.inr ()) ^ p = z (Sum.inl 0) ^ m}) := by
      ext z; simp only [S, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hpos h1, h3⟩, fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hset]
    exact hD.inter (hpos_y.inter heq)
  convert hS using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [S, mem_ofPred_eq]
  refine and_congr_right fun hzI ↦ ?_
  have ht : 0 < (z ∘ Sum.inl) 0 := hpos hzI
  have hpow : (((z ∘ Sum.inl) 0) ^ (q : ℝ)) ^ p = ((z ∘ Sum.inl) 0) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_intCast]
    congr 1
    have hq : (q : ℝ) = (m : ℝ) / (p : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  refine ⟨fun h ↦ ⟨h ▸ Real.rpow_pos_of_pos ht _, h ▸ hpow⟩, fun ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact ((pow_left_inj₀ hy_pos.le (Real.rpow_pos_of_pos ht _).le hp.ne').mp
    (hy_eq.trans hpow.symm)).symm

theorem IsUnarySemialgebraicOn.deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsUnarySemialgebraicOn f I) (hI : IsOpen I) (hd : DifferentiableOn ℝ f I) :
    IsUnarySemialgebraicOn (_root_.deriv f) I := by
  have hd1 : DifferentiableOn ℝ (fun x : Fin 1 → ℝ ↦ f (x 0)) {x : Fin 1 → ℝ | x 0 ∈ I} :=
    fun x hx ↦ (((hd (x 0) hx).differentiableAt (hI.mem_nhds hx)).comp x
      (differentiableAt_apply 0 x)).differentiableWithinAt
  refine (IsSemialgebraicOn.fderiv_apply hf (isOpen_fin1_preimage hI) hd1 (fun _ ↦ 1)).congr
    fun x hx ↦ funext fun _ ↦ ?_
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ (f ∘ proj0) x (fun _ ↦ 1) = _root_.deriv f (x 0)
  rw [fderiv_comp x ((hd (x 0) hx).differentiableAt (hI.mem_nhds hx)) proj0.differentiableAt,
    proj0.fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem IsUnarySemialgebraicOn.iteratedDeriv {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsUnarySemialgebraicOn f I) (hI : IsOpen I) (n : ℕ)
    (hd : ContDiffOn ℝ n f I) : IsUnarySemialgebraicOn (_root_.iteratedDeriv n f) I := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (hf.deriv hI ((hd.of_le (by norm_cast; omega)).differentiableOn one_ne_zero))
      (hd.deriv_of_isOpen hI (by norm_cast))

/-! #### Equivalence with pointwise `IsNashAt` and `ContDiffOn ℝ ⊤`, and `IsUnaryNashOn` API -/

theorem isUnaryNashOn_iff_forall_isNashAt {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    IsUnaryNashOn f I ↔ ∀ t ∈ I, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t) := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let emb : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  constructor
  · rintro ⟨han, hsa⟩ t ht
    exact hsa.isNashAt ((han t ht).comp_of_eq (proj0.analyticAt _) rfl)
      ((isOpen_fin1_preimage hI).mem_nhds ht)
  · intro h
    have han : AnalyticOnNhd ℝ f I := fun t ht ↦
      (h t ht).analyticAt.comp_of_eq (emb.analyticAt t) rfl
    refine ⟨han, isSemialgebraicOn_def.mpr ⟨hI_sa, ?_⟩⟩
    let S : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ I}
    have hS_open : IsOpen S := isOpen_fin1_preimage hI
    let 𝒞 : Set (Set (Fin 1 → ℝ)) := _root_.connectedComponentIn S '' S
    have hcomp_sa : ∀ C ∈ 𝒞, IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) C := by
      rintro C ⟨x₀, hx₀S, rfl⟩
      have hC_open : IsOpen (_root_.connectedComponentIn S x₀) := hS_open.connectedComponentIn
      have hC_sub : _root_.connectedComponentIn S x₀ ⊆ S := connectedComponentIn_subset S x₀
      let emb0 : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
      let J : Set ℝ := emb0 '' _root_.connectedComponentIn S x₀
      have hJ_conn : IsConnected J :=
        (isConnected_connectedComponentIn_iff.mpr hx₀S).image emb0 emb0.continuous.continuousOn
      have hJ_sub : J ⊆ I := by rintro _ ⟨y, hy, rfl⟩; exact hC_sub hy
      have ht₀J : x₀ 0 ∈ J := ⟨x₀, mem_connectedComponentIn hx₀S, rfl⟩
      have hx₀_const : (fun _ : Fin 1 ↦ x₀ 0) = x₀ := const_apply_zero_fin1 x₀
      obtain ⟨U, hU, -, P, hP, hrel⟩ :=
        isNashAt_iff_exists_mem_nhds.mp (hx₀_const ▸ h (x₀ 0) hx₀S)
      have hP_eval_an : AnalyticOnNhd ℝ
          (fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
            MvPolynomial.eval (fun _ : Fin 1 ↦ t) (P.coeff i) * f t ^ i) J := fun t ht ↦
        Finset.analyticAt_fun_sum _ fun i _ ↦ by
          have hc : AnalyticAt ℝ
              (fun s : ℝ ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ s) (P.coeff i)) t := by
            simpa [MvPolynomial.aeval_eq_eval] using
              AnalyticAt.aeval_mvPolynomial (𝕜 := ℝ) (E := ℝ) (σ := Fin 1)
                (fun _ ↦ analyticAt_id) (P.coeff i)
          exact hc.mul ((han t (hJ_sub ht)).pow i)
      have h_nhds : ∀ᶠ t in 𝓝 (x₀ 0),
          (∑ i ∈ Finset.range (P.natDegree + 1),
            MvPolynomial.eval (fun _ : Fin 1 ↦ t) (P.coeff i) * f t ^ i) = 0 := by
        have hU' : (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) ⁻¹' U ∈ 𝓝 (x₀ 0) :=
          (continuous_pi fun _ ↦ continuous_id).continuousAt.preimage_mem_nhds
            (by simpa [hx₀_const] using hU)
        filter_upwards [hU'] with t htU
        have ht_eq := hrel (fun _ ↦ t) htU
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum,
          Polynomial.sum_over_range' _ _ (P.natDegree + 1) (Nat.lt_succ_of_le le_rfl)] at ht_eq
        · exact ht_eq
        · intro; simp
      have h_eq := hP_eval_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hJ_conn.isPreconnected ht₀J h_nhds
      have hrel_C : ∀ x ∈ _root_.connectedComponentIn S x₀,
          (P.map (MvPolynomial.eval x)).IsRoot (f (x 0)) := fun x hxC ↦ by
        rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
          Polynomial.sum_over_range' _ _ (P.natDegree + 1) (Nat.lt_succ_of_le le_rfl)]
        · simpa [const_apply_zero_fin1 x] using h_eq (show x 0 ∈ J from ⟨x, hxC, rfl⟩)
        · intro; simp
      have han_C : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ f (x 0))
          (_root_.connectedComponentIn S x₀) := fun x hx ↦
        (han (x 0) (hC_sub hx)).comp_of_eq (proj0.analyticAt x) rfl
      exact isSemialgebraicOn_of_polynomial_relation (hI_sa.connectedComponentIn x₀)
        hC_open han_C.continuousOn P hP hrel_C
    have heq_graph :
        Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          S.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) =
          ⋃ C ∈ 𝒞, Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
            C.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) := by
      ext z
      simp only [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_iUnion, exists_prop]
      exact ⟨fun ⟨hzS, hfz⟩ ↦ ⟨_root_.connectedComponentIn S (z ∘ Sum.inl), ⟨_, hzS, rfl⟩,
          mem_connectedComponentIn hzS, hfz⟩,
        fun ⟨_, ⟨x₀, _, rfl⟩, hzC, hfz⟩ ↦ ⟨connectedComponentIn_subset S x₀ hzC, hfz⟩⟩
    rw [heq_graph]
    exact .biUnion hI_sa.finite_image_connectedComponentIn fun C hC ↦ (hcomp_sa C hC).graph

/-! #### Closure properties of `IsUnaryNashOn` and `IsUnaryNash` -/

theorem IsUnaryNashOn.analyticOnNhd {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) :
    AnalyticOnNhd ℝ f I :=
  hf.1

theorem IsUnaryNashOn.isUnarySemialgebraicOn {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) :
    IsUnarySemialgebraicOn f I :=
  hf.2

theorem IsUnaryNashOn.continuousOn {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) :
    ContinuousOn f I :=
  hf.1.continuousOn

theorem IsUnaryNashOn.differentiableOn {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) :
    DifferentiableOn ℝ f I :=
  hf.1.differentiableOn

theorem IsUnaryNashOn.contDiffOn {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (n : WithTop ℕ∞) : ContDiffOn ℝ n f I :=
  hf.1.contDiffOn_of_completeSpace

theorem IsUnaryNash.analyticOnNhd {f : ℝ → ℝ} (hf : IsUnaryNash f) : AnalyticOnNhd ℝ f univ :=
  hf.1

theorem IsUnaryNash.isUnarySemialgebraic {f : ℝ → ℝ} (hf : IsUnaryNash f) :
    IsUnarySemialgebraic f :=
  hf.2

theorem IsUnaryNash.continuous {f : ℝ → ℝ} (hf : IsUnaryNash f) : Continuous f :=
  continuousOn_univ.mp hf.1.continuousOn

theorem IsUnaryNash.contDiff {f : ℝ → ℝ} (hf : IsUnaryNash f) (n : WithTop ℕ∞) :
    ContDiff ℝ n f :=
  contDiffOn_univ.mp hf.1.contDiffOn_of_completeSpace

theorem IsUnaryNashOn.mono {f : ℝ → ℝ} {I₁ I₂ : Set ℝ} (hf : IsUnaryNashOn f I₂)
    (hI₁ : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I₁}) (hsub : I₁ ⊆ I₂) :
    IsUnaryNashOn f I₁ :=
  ⟨hf.1.mono hsub, hf.2.mono hI₁ hsub⟩

theorem IsUnaryNashOn.mono_of_isOpenIntervalOrRay {f : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hf : IsUnaryNashOn f I₂) (hI₁ : I₁.IsOpenIntervalOrRay) (hsub : I₁ ⊆ I₂) :
    IsUnaryNashOn f I₁ :=
  hf.mono (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI₁) hsub

theorem IsUnaryNash.isUnaryNashOn {f : ℝ → ℝ} (hf : IsUnaryNash f) {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) : IsUnaryNashOn f I :=
  hf.mono hI (subset_univ I)

theorem IsUnaryNashOn.congr {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hI : IsOpen I) (h : I.EqOn f g) : IsUnaryNashOn g I :=
  ⟨hf.1.congr hI h, hf.2.congr h⟩

theorem isUnaryNashOn_empty (f : ℝ → ℝ) : IsUnaryNashOn f ∅ :=
  ⟨fun _ h ↦ h.elim, isUnarySemialgebraicOn_empty f⟩

theorem isUnaryNashOn_const (c : ℝ) {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) : IsUnaryNashOn (fun _ ↦ c) I :=
  ⟨fun _ _ ↦ analyticAt_const, isUnarySemialgebraicOn_const c hI⟩

theorem isUnaryNash_const (c : ℝ) : IsUnaryNash (fun _ ↦ c) :=
  isUnaryNashOn_const c (by simp)

theorem isUnaryNashOn_id {I : Set ℝ} (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    IsUnaryNashOn id I :=
  ⟨fun _ _ ↦ analyticAt_id, isUnarySemialgebraicOn_id hI⟩

theorem isUnaryNash_id : IsUnaryNash id :=
  isUnaryNashOn_id (by simp)

theorem IsUnaryNashOn.add {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hg : IsUnaryNashOn g I) : IsUnaryNashOn (fun t ↦ f t + g t) I :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsUnaryNash.add {f g : ℝ → ℝ} (hf : IsUnaryNash f) (hg : IsUnaryNash g) :
    IsUnaryNash (fun t ↦ f t + g t) :=
  IsUnaryNashOn.add hf hg

theorem IsUnaryNashOn.neg {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) :
    IsUnaryNashOn (fun t ↦ -f t) I :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem IsUnaryNash.neg {f : ℝ → ℝ} (hf : IsUnaryNash f) : IsUnaryNash (fun t ↦ -f t) :=
  IsUnaryNashOn.neg hf

theorem IsUnaryNashOn.sub {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hg : IsUnaryNashOn g I) : IsUnaryNashOn (fun t ↦ f t - g t) I :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem IsUnaryNash.sub {f g : ℝ → ℝ} (hf : IsUnaryNash f) (hg : IsUnaryNash g) :
    IsUnaryNash (fun t ↦ f t - g t) :=
  IsUnaryNashOn.sub hf hg

theorem IsUnaryNashOn.mul {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hg : IsUnaryNashOn g I) : IsUnaryNashOn (fun t ↦ f t * g t) I :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

theorem IsUnaryNash.mul {f g : ℝ → ℝ} (hf : IsUnaryNash f) (hg : IsUnaryNash g) :
    IsUnaryNash (fun t ↦ f t * g t) :=
  IsUnaryNashOn.mul hf hg

theorem IsUnaryNashOn.smul {f : ℝ → ℝ} {I : Set ℝ} (c : ℝ) (hf : IsUnaryNashOn f I) :
    IsUnaryNashOn (fun t ↦ c * f t) I :=
  (isUnaryNashOn_const c hf.2.isSemialgebraic).mul hf

theorem IsUnaryNash.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsUnaryNash f) :
    IsUnaryNash (fun t ↦ c * f t) :=
  IsUnaryNashOn.smul c hf

theorem IsUnaryNashOn.pow {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) (n : ℕ) :
    IsUnaryNashOn (fun t ↦ f t ^ n) I :=
  ⟨hf.1.pow n, hf.2.pow n⟩

theorem IsUnaryNash.pow {f : ℝ → ℝ} (hf : IsUnaryNash f) (n : ℕ) :
    IsUnaryNash (fun t ↦ f t ^ n) :=
  IsUnaryNashOn.pow hf n

theorem isUnaryNashOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (hf : ∀ i ∈ s, IsUnaryNashOn (f i) I) :
    IsUnaryNashOn (fun t ↦ ∑ i ∈ s, f i t) I :=
  ⟨fun t ht ↦ Finset.analyticAt_fun_sum s fun i hi ↦ (hf i hi).1 t ht,
    isUnarySemialgebraicOn_finset_sum s hI fun i hi ↦ (hf i hi).2⟩

theorem isUnaryNashOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (hf : ∀ i ∈ s, IsUnaryNashOn (f i) I) :
    IsUnaryNashOn (fun t ↦ ∏ i ∈ s, f i t) I :=
  ⟨fun t ht ↦ Finset.analyticAt_fun_prod s fun i hi ↦ (hf i hi).1 t ht,
    isUnarySemialgebraicOn_finset_prod s hI fun i hi ↦ (hf i hi).2⟩

theorem isUnaryNashOn_polynomial_eval (P : ℝ[X]) {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    IsUnaryNashOn (fun t ↦ P.eval t) I := by
  have heq : (fun t : ℝ ↦ P.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i :=
    funext fun t ↦ P.eval_eq_sum_range t
  rw [heq]
  exact isUnaryNashOn_finset_sum _ hI fun i _ ↦ (isUnaryNashOn_id hI |>.pow i).smul (P.coeff i)

theorem isUnaryNash_polynomial_eval (P : ℝ[X]) : IsUnaryNash (fun t ↦ P.eval t) :=
  isUnaryNashOn_polynomial_eval P (by simp)

theorem IsUnaryNashOn.inv {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hne : ∀ t ∈ I, f t ≠ 0) : IsUnaryNashOn (fun t ↦ (f t)⁻¹) I :=
  ⟨fun t ht ↦ (hf.1 t ht).inv (hne t ht), hf.2.inv⟩

theorem IsUnaryNash.inv {f : ℝ → ℝ} (hf : IsUnaryNash f) (hne : ∀ t, f t ≠ 0) :
    IsUnaryNash (fun t ↦ (f t)⁻¹) :=
  IsUnaryNashOn.inv hf fun t _ ↦ hne t

theorem IsUnaryNashOn.div {f g : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hg : IsUnaryNashOn g I) (hne : ∀ t ∈ I, g t ≠ 0) :
    IsUnaryNashOn (fun t ↦ f t / g t) I := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

theorem IsUnaryNash.div {f g : ℝ → ℝ} (hf : IsUnaryNash f) (hg : IsUnaryNash g)
    (hne : ∀ t, g t ≠ 0) : IsUnaryNash (fun t ↦ f t / g t) :=
  IsUnaryNashOn.div hf hg fun t _ ↦ hne t

private lemma analyticAt_real_sqrt_of_pos {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (hpos : 0 < g x) : AnalyticAt ℝ (fun t ↦ Real.sqrt (g t)) x :=
  ((analyticAt_const (v := (1 / 2 : ℝ))).mul (hg.log hpos)).rexp'.congr <| by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]; rfl

theorem IsUnaryNashOn.sqrt {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hpos : ∀ t ∈ I, 0 < f t) : IsUnaryNashOn (fun t ↦ Real.sqrt (f t)) I :=
  ⟨fun t ht ↦ analyticAt_real_sqrt_of_pos (hf.1 t ht) (hpos t ht), hf.2.sqrt⟩

theorem IsUnaryNash.sqrt {f : ℝ → ℝ} (hf : IsUnaryNash f) (hpos : ∀ t, 0 < f t) :
    IsUnaryNash (fun t ↦ Real.sqrt (f t)) :=
  IsUnaryNashOn.sqrt hf fun t _ ↦ hpos t

theorem IsUnaryNashOn.comp_affine {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) (a b : ℝ) :
    IsUnaryNashOn (fun t ↦ f (a * t + b)) {t | a * t + b ∈ I} :=
  ⟨fun t ht ↦ (hf.1 (a * t + b) ht).comp_of_eq
      ((analyticAt_const (v := a)).mul analyticAt_id |>.add (analyticAt_const (v := b))) rfl,
    hf.2.comp_affine a b⟩

theorem IsUnaryNash.comp_affine {f : ℝ → ℝ} (hf : IsUnaryNash f) (a b : ℝ) :
    IsUnaryNash (fun t ↦ f (a * t + b)) := by
  simpa [IsUnaryNash] using IsUnaryNashOn.comp_affine hf a b

theorem IsUnaryNashOn.comp_const_add {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) (c : ℝ) :
    IsUnaryNashOn (fun t ↦ f (c + t)) {t | c + t ∈ I} := by
  simpa [one_mul, add_comm] using hf.comp_affine 1 c

theorem IsUnaryNashOn.comp_const_sub {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) (c : ℝ) :
    IsUnaryNashOn (fun t ↦ f (c - t)) {t | c - t ∈ I} := by
  simpa [sub_eq_add_neg, neg_one_mul, add_comm] using hf.comp_affine (-1) c

theorem IsUnaryNashOn.comp {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ} (hf : IsUnaryNashOn f I₂)
    (hg : IsUnaryNashOn g I₁) (hmaps : MapsTo g I₁ I₂) : IsUnaryNashOn (f ∘ g) I₁ :=
  ⟨fun t ht ↦ (hf.1 (g t) (hmaps ht)).comp (hg.1 t ht),
    TauCeti.IsUnarySemialgebraicOn.comp hf.2 hg.2 hmaps⟩

theorem isUnaryNashOn_rpow_rat {q : ℚ} {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (hpos : I ⊆ Ioi 0) :
    IsUnaryNashOn (fun t : ℝ ↦ t ^ (q : ℝ)) I := by
  refine ⟨fun t ht ↦ ?_, isUnarySemialgebraicOn_rpow_rat hI hpos⟩
  have he : AnalyticAt ℝ (fun s : ℝ ↦ Real.exp (Real.log s * (q : ℝ))) t :=
    ((analyticAt_id.log (hpos ht)).mul (analyticAt_const (v := (q : ℝ)))).rexp'
  refine he.congr ?_
  filter_upwards [eventually_gt_nhds (hpos ht)] with s hs
  exact (Real.rpow_def_of_pos hs q).symm

theorem IsUnaryNashOn.deriv {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I) (hI : IsOpen I) :
    IsUnaryNashOn (_root_.deriv f) I :=
  ⟨fun t ht ↦ (hf.1 t ht).deriv, hf.2.deriv hI hf.differentiableOn⟩

theorem IsUnaryNash.deriv {f : ℝ → ℝ} (hf : IsUnaryNash f) : IsUnaryNash (_root_.deriv f) :=
  IsUnaryNashOn.deriv hf isOpen_univ

theorem IsUnaryNashOn.iteratedDeriv {f : ℝ → ℝ} {I : Set ℝ} (hf : IsUnaryNashOn f I)
    (hI : IsOpen I) (n : ℕ) : IsUnaryNashOn (_root_.iteratedDeriv n f) I := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (hf.deriv hI)

theorem IsUnaryNash.iteratedDeriv {f : ℝ → ℝ} (hf : IsUnaryNash f) (n : ℕ) :
    IsUnaryNash (_root_.iteratedDeriv n f) :=
  IsUnaryNashOn.iteratedDeriv hf isOpen_univ n

/-! #### Separation Witnesses for Univariate Predicates -/

/-- `t ↦ |t|` is globally semialgebraic but not Nash on `univ`. -/
theorem isUnarySemialgebraic_abs_not_isUnaryNash :
    IsUnarySemialgebraic (fun t : ℝ ↦ |t|) ∧ ¬ IsUnaryNash (fun t : ℝ ↦ |t|) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ |t|) = fun t ↦ Real.sqrt (t ^ 2) from
      funext fun t ↦ (Real.sqrt_sq_eq_abs t).symm]
    exact (isUnarySemialgebraic_id.pow 2).sqrt
  · have hd : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := (h.1 0 (mem_univ 0)).differentiableAt
    have h1' : _root_.deriv (fun t : ℝ ↦ |t|) 0 = 1 := by
      rw [← hd.hasDerivAt.deriv, ← (hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0))]
      exact ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht ↦ abs_of_nonneg ht)
        (by simp)).derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2' : _root_.deriv (fun t : ℝ ↦ |t|) 0 = -1 := by
      rw [← hd.hasDerivAt.deriv, ← (hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Iic 0))]
      exact ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun _ ht ↦ abs_of_nonpos ht)
        (by simp)).derivWithin (uniqueDiffWithinAt_Iic 0)
    linarith

/-- `Real.sin` is real-analytic everywhere (`AnalyticOnNhd ℝ Real.sin univ`) but not
semialgebraic (and hence not Nash). -/
theorem analyticOnNhd_sin_not_isUnarySemialgebraic :
    AnalyticOnNhd ℝ Real.sin univ ∧ ¬ IsUnarySemialgebraic Real.sin := by
  refine ⟨fun x _ ↦ Real.analyticAt_sin, fun h ↦ ?_⟩
  obtain ⟨P, hP0, hrel⟩ := h.exists_ne_zero_polynomial_relation
  let toPoly (q : MvPolynomial (Fin 1) ℝ) : ℝ[X] :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) q
  have htoPoly (q : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
      (toPoly q).eval x = MvPolynomial.eval (fun _ : Fin 1 ↦ x) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add p q hp hq =>
      simp only [toPoly, map_add, Polynomial.eval_add] at *
      rw [hp, hq]
    | mul_X p i hp => simp [toPoly, hp]
  have htoPoly_inj : Function.Injective toPoly := fun q₁ q₂ hq ↦ MvPolynomial.funext fun x ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval (x 0)) hq
    rwa [htoPoly, htoPoly, const_apply_zero_fin1 x] at this
  have hzero_coeff : ∀ i, toPoly (P.coeff i) = 0 := by
    have hQy : ∀ y : ℝ, (∑ i ∈ Finset.range (P.natDegree + 1),
        toPoly (P.coeff i) * Polynomial.C (Real.sin y ^ i)) = 0 := fun y ↦ by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : Set.Infinite {x : ℝ | ∃ k : ℕ, x = y + 2 * Real.pi * k} :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ y + 2 * Real.pi * k)
          (fun k₁ k₂ hk ↦ Nat.cast_injective <|
            mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (add_left_cancel hk))
          fun k ↦ ⟨k, rfl⟩
      refine hinf.mono ?_
      rintro _ ⟨k, rfl⟩
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      have hsin : Real.sin (y + 2 * Real.pi * k) = Real.sin y := by
        rw [show y + 2 * Real.pi * k = y + k * (2 * Real.pi) by ring]
        exact Real.sin_add_nat_mul_two_pi y k
      have hx_eq := hrel (fun _ ↦ y + 2 * Real.pi * k) (mem_univ _)
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum,
        Polynomial.sum_over_range' _ _ (P.natDegree + 1) (Nat.lt_succ_of_le le_rfl)] at hx_eq
      · simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          htoPoly, hsin] using hx_eq
      · intro; simp
    have hPx : ∀ x : ℝ, (∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C ((toPoly (P.coeff i)).eval x) * Polynomial.X ^ i) = 0 := fun x ↦ by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun s hs ↦ ?_
      obtain ⟨y, hy⟩ := Real.range_sin ▸ hs
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      have hq := congrArg (fun q : ℝ[X] ↦ q.eval x) (hQy y)
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum] at hq
      simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hy] using hq
    intro i
    by_cases hi : i ≤ P.natDegree
    · refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (0 : ℝ)).mono fun t _ ↦ ?_)
      have := congrArg (fun q : ℝ[X] ↦ q.coeff i) (hPx t)
      rw [Polynomial.coeff_zero] at this
      simpa [Polynomial.IsRoot.def, Polynomial.coeff_C_mul_X_pow, Finset.mem_range,
        Nat.lt_succ_iff, hi] using this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]; simp [toPoly]
  have htoPoly0 : toPoly 0 = 0 := by simp [toPoly]
  exact hP0 (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦
    htoPoly_inj ((hzero_coeff i).trans htoPoly0.symm)))

/-! ### 2. Rings, Positive Subsemirings, and Noetherianity -/

/-- The `ℝ`-subalgebra of univariate Nash functions on `I : Set ℝ` (defined via subtype on `I`
so that equality in `UnaryNashSubalgebra I hI` is equality on `I`). -/
noncomputable def UnaryNashSubalgebra (I : Set ℝ)
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) : Subalgebra ℝ (I → ℝ) where
  carrier := {g : I → ℝ | ∃ f : ℝ → ℝ, IsUnaryNashOn f I ∧ ∀ t : I, g t = f t}
  mul_mem' := by
    rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    exact ⟨fun t ↦ f₁ t * f₂ t, hf₁.mul hf₂, fun t ↦ by simp [h₁ t, h₂ t]⟩
  one_mem' := ⟨fun _ ↦ 1, isUnaryNashOn_const 1 hI, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
    exact ⟨fun t ↦ f₁ t + f₂ t, hf₁.add hf₂, fun t ↦ by simp [h₁ t, h₂ t]⟩
  zero_mem' := ⟨fun _ ↦ 0, isUnaryNashOn_const 0 hI, fun _ ↦ rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, isUnaryNashOn_const r hI, fun _ ↦ rfl⟩

/-- Definitional membership in `TauCeti.UnaryNashSubalgebra`. -/
@[simp, grind =]
theorem mem_unaryNashSubalgebra_iff {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} {g : I → ℝ} :
    g ∈ UnaryNashSubalgebra I hI ↔
      ∃ f : ℝ → ℝ, IsUnaryNashOn f I ∧ ∀ t : I, g t = f t :=
  Iff.rfl

/-- Helper to coerce a univariate Nash function `f` on `I` to `UnaryNashSubalgebra I hI`. -/
noncomputable def UnaryNashSubalgebra.ofFn {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} {f : ℝ → ℝ}
    (hf : IsUnaryNashOn f I) : UnaryNashSubalgebra I hI :=
  ⟨fun t ↦ f t, f, hf, fun _ ↦ rfl⟩

@[simp, grind =]
theorem UnaryNashSubalgebra.ofFn_apply {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} {f : ℝ → ℝ}
    (hf : IsUnaryNashOn f I) (t : I) :
    (UnaryNashSubalgebra.ofFn (hI := hI) hf : I → ℝ) t = f t :=
  rfl

private noncomputable def extendZeroUnaryNash {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}}
    (g : UnaryNashSubalgebra I hI) : ℝ → ℝ :=
  Classical.choose g.property

private lemma extendZeroUnaryNash_spec {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} (g : UnaryNashSubalgebra I hI) :
    IsUnaryNashOn (extendZeroUnaryNash g) I ∧ ∀ t : I, g.val t = extendZeroUnaryNash g t :=
  Classical.choose_spec g.property

/-- The nonnegative subsemiring of `TauCeti.UnaryNashSubalgebra I hI`. -/
noncomputable def unaryNashNonnegSubsemiring (I : Set ℝ)
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    Subsemiring (UnaryNashSubalgebra I hI) where
  carrier := {g | ∀ t : I, 0 ≤ g.val t}
  mul_mem' hg₁ hg₂ t := mul_nonneg (hg₁ t) (hg₂ t)
  one_mem' _ := zero_le_one
  add_mem' hg₁ hg₂ t := add_nonneg (hg₁ t) (hg₂ t)
  zero_mem' _ := le_rfl

/-- Definitional membership in `TauCeti.unaryNashNonnegSubsemiring`. -/
@[simp, grind =]
theorem mem_unaryNashNonnegSubsemiring_iff {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} {g : UnaryNashSubalgebra I hI} :
    g ∈ unaryNashNonnegSubsemiring I hI ↔ ∀ t : I, 0 ≤ g.val t :=
  Iff.rfl

/-- Active positive and negative witnesses for `TauCeti.unaryNashNonnegSubsemiring` on `univ`:
`1` lies in the nonnegative subsemiring while `-1` does not. -/
theorem unaryNashNonnegSubsemiring_witnesses :
    (1 : UnaryNashSubalgebra univ (by simp)) ∈ unaryNashNonnegSubsemiring univ (by simp) ∧
      (-1 : UnaryNashSubalgebra univ (by simp)) ∉ unaryNashNonnegSubsemiring univ (by simp) := by
  refine ⟨(unaryNashNonnegSubsemiring univ (by simp)).one_mem, fun h ↦ ?_⟩
  have h0 := h ⟨0, mem_univ 0⟩
  norm_num at h0

/-- The restriction ring homomorphism `ℝ[X] →+* UnaryNashSubalgebra I hI` sending a polynomial `P`
to its restriction `t ↦ P.eval t` on `I`. -/
noncomputable def unaryNashPolyRestriction {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    ℝ[X] →+* UnaryNashSubalgebra I hI where
  toFun P := UnaryNashSubalgebra.ofFn (isUnaryNashOn_polynomial_eval P hI)
  map_one' := by ext ⟨t, _⟩; simp [UnaryNashSubalgebra.ofFn]
  map_mul' P Q := by ext ⟨t, _⟩; simp [UnaryNashSubalgebra.ofFn]
  map_zero' := by ext ⟨t, _⟩; simp [UnaryNashSubalgebra.ofFn]
  map_add' P Q := by ext ⟨t, _⟩; simp [UnaryNashSubalgebra.ofFn]

/-- Definitional formula for `TauCeti.unaryNashPolyRestriction`. -/
theorem unaryNashPolyRestriction_def {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (P : ℝ[X]) :
    unaryNashPolyRestriction hI P =
      UnaryNashSubalgebra.ofFn (isUnaryNashOn_polynomial_eval P hI) :=
  rfl

@[simp, grind =]
theorem unaryNashPolyRestriction_apply {I : Set ℝ}
    (hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) (P : ℝ[X]) (t : I) :
    (unaryNashPolyRestriction hI P).val t = P.eval t.val :=
  rfl

private lemma isOpen_of_isOpenIntervalOrRay {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsOpen I := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

private lemma exists_extendZeroUnaryNash_ne_zero {I : Set ℝ}
    {hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}} {g : UnaryNashSubalgebra I hI}
    (hg : g ≠ 0) : ∃ t ∈ I, extendZeroUnaryNash g t ≠ 0 := by
  by_contra hall
  apply hg
  ext ⟨t, ht⟩
  rw [(extendZeroUnaryNash_spec g).2 ⟨t, ht⟩]
  exact not_not.mp fun hne0 ↦ hall ⟨t, ht, hne0⟩

/-- On a nonempty open interval or ray `I ⊆ ℝ`, polynomial restriction into
`TauCeti.UnaryNashSubalgebra I` is injective. -/
theorem unaryNashPolyRestriction_injective {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    (hne : I.Nonempty) :
    Function.Injective
      (unaryNashPolyRestriction (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_of_isOpenIntervalOrRay hI) t₀ ht₀
  have hinf : I.Infinite :=
    (Set.Ioo_infinite (show t₀ - ε < t₀ + ε by linarith)).mono fun t ht ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono fun t ht ↦ ?_)
  simpa [Polynomial.IsRoot.def] using congrArg (fun g : UnaryNashSubalgebra I _ ↦ g.val ⟨t, ht⟩) hP

/-- On a nonempty open interval or ray `I ⊆ ℝ`, `TauCeti.UnaryNashSubalgebra I` is an integral
domain. -/
theorem isDomain_unaryNashSubalgebra {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    (hne : I.Nonempty) :
    IsDomain (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) := by
  have : Nontrivial (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) := by
    obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun g : UnaryNashSubalgebra I _ ↦ g.val ⟨t₀, ht₀⟩) h
    norm_num at h0
  have : NoZeroDivisors
      (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) := by
    refine ⟨fun {g₁ g₂} hmul ↦ ?_⟩
    by_cases hg₁ : g₁ = 0
    · exact Or.inl hg₁
    · right
      obtain ⟨t₀, ht₀I, ht₀_ne⟩ := exists_extendZeroUnaryNash_ne_zero hg₁
      have hne_ev : ∀ᶠ t in 𝓝 t₀, extendZeroUnaryNash g₁ t ≠ 0 :=
        ((extendZeroUnaryNash_spec g₁).1.1 t₀ ht₀I).continuousAt.eventually_ne ht₀_ne
      have hg₂_ev : ∀ᶠ t in 𝓝 t₀, extendZeroUnaryNash g₂ t = 0 := by
        filter_upwards [(isOpen_of_isOpenIntervalOrRay hI).mem_nhds ht₀I, hne_ev] with t htI h1ne
        have hprod := congrArg (fun g : UnaryNashSubalgebra I _ ↦ g.val ⟨t, htI⟩) hmul
        simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_zero, Pi.zero_apply,
          (extendZeroUnaryNash_spec g₁).2 ⟨t, htI⟩,
          (extendZeroUnaryNash_spec g₂).2 ⟨t, htI⟩] at hprod
        exact (mul_eq_zero.mp hprod).resolve_left h1ne
      ext ⟨t, ht⟩
      rw [(extendZeroUnaryNash_spec g₂).2 ⟨t, ht⟩]
      exact (extendZeroUnaryNash_spec g₂).1.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_of_isOpenIntervalOrRay hI) ht₀I hg₂_ev ht
  exact NoZeroDivisors.to_isDomain _

/-- Every univariate Nash function on an open interval or ray `I` that does not vanish identically
on `I` has only finitely many zeros in `I`. -/
theorem finite_zeros_of_isUnaryNashOn {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    {f : ℝ → ℝ} (hf : IsUnaryNashOn f I) (hf0 : ∃ t ∈ I, f t ≠ 0) :
    {t ∈ I | f t = 0}.Finite := by
  have hZ_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ {t ∈ I | f t = 0}} := by
    have h0 : IsSemialgebraic {y : Unit → ℝ | y () = 0} := by
      simpa using isSemialgebraic_eval_eq_zero (MvPolynomial.X () : MvPolynomial Unit ℝ)
    convert hf.2.isSemialgebraic_inter_preimage h0 using 1
    ext x; simp
  rcases isSemialgebraic_fin1_iff.mp hZ_sa with ⟨P, ℐ, hP, _, hℐ, hEq⟩
  have hEmpty : ∀ J ∈ ℐ, ¬ J.Nonempty := by
    intro J hJ ⟨t₀, ht₀J⟩
    have hJ_sub : J ⊆ {t ∈ I | f t = 0} := by
      rw [hEq]; exact (subset_sUnion_of_mem hJ).trans subset_union_right
    have hfreq : ∀ᶠ t in 𝓝 t₀, f t = 0 :=
      Filter.eventually_of_mem ((isOpen_of_isOpenIntervalOrRay (hℐ J hJ)).mem_nhds ht₀J)
        fun t ht ↦ (hJ_sub ht).2
    obtain ⟨t₁, ht₁I, ht₁0⟩ := hf0
    exact ht₁0 (hf.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_of_isOpenIntervalOrRay hI) (hJ_sub ht₀J).1 hfreq ht₁I)
  refine hP.subset fun t ht ↦ ?_
  rcases (hEq ▸ ht : t ∈ P ∪ ⋃₀ ℐ) with htP | ⟨J, hJ, htJ⟩
  · exact htP
  · exact absurd ⟨t, htJ⟩ (hEmpty J hJ)

private lemma div_pow_sub_isUnaryNashOn {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    {f : ℝ → ℝ} (hf : IsUnaryNashOn f I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (n : ℕ)
    (hg : ∃ g, AnalyticAt ℝ g t₀ ∧ g t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, f t = (t - t₀) ^ n * g t) :
    ∃ h : ℝ → ℝ, IsUnaryNashOn h I ∧ h t₀ ≠ 0 ∧ ∀ t ∈ I, f t = (t - t₀) ^ n * h t := by
  obtain ⟨g, hg_an, hg0, hfg⟩ := hg
  let h : ℝ → ℝ := fun t ↦ if t = t₀ then g t₀ else f t / (t - t₀) ^ n
  have hh_eq : ∀ᶠ t in 𝓝 t₀, g t = h t := by
    filter_upwards [hfg] with t ht
    by_cases heq : t = t₀
    · subst heq; simp [h]
    · simp only [h, heq, ↓reduceIte, ht]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr heq))]
  have hh_an : AnalyticOnNhd ℝ h I := by
    intro t ht
    by_cases heq : t = t₀
    · subst heq; exact hg_an.congr hh_eq
    · have han_div : AnalyticAt ℝ (fun s ↦ f s / (s - t₀) ^ n) t :=
        (hf.1 t ht).div ((analyticAt_id.sub analyticAt_const).pow n)
          (pow_ne_zero n (sub_ne_zero.mpr heq))
      exact han_div.congr (by filter_upwards [eventually_ne_nhds heq] with s hs; simp [h, hs])
  have hh_sa : IsUnarySemialgebraicOn h I := by
    let I' : Set ℝ := I \ {t₀}
    have hI_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I} :=
      isSemialgebraic_fin1_of_isOpenIntervalOrRay hI
    have hI'_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I'} := by
      have ht₀_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ ({t₀} : Set ℝ)} := by
        convert (Set.finite_singleton (fun _ : Fin 1 ↦ t₀)).isSemialgebraic using 1
        ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun hx ↦ funext fun i ↦ (congrArg x (Subsingleton.elim i 0)).trans hx,
          fun hx ↦ congrFun hx 0⟩
      convert hI_sa.sdiff ht₀_sa using 1; ext x; simp [I']
    have hh_sa' : IsUnarySemialgebraicOn h I' :=
      ((hf.2.mono hI'_sa sdiff_subset).div
        (((isUnarySemialgebraicOn_id hI'_sa).sub
          (isUnarySemialgebraicOn_const t₀ hI'_sa)).pow n)).congr fun t ht ↦ by
            have hne : t ≠ t₀ := fun heq ↦ ht.2 (mem_singleton_iff.mpr heq)
            simp [h, hne]
    have ht₀_gr : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ |
        z ∘ Sum.inl ∈ {x : Fin 1 → ℝ | x 0 ∈ ({t₀} : Set ℝ)} ∧
          h ((z ∘ Sum.inl) 0) = z (Sum.inr ())} := by
      have hx0 : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | z (Sum.inl 0) = t₀} := by
        simpa using isSemialgebraic_eval_eq (MvPolynomial.X (Sum.inl 0)) (MvPolynomial.C t₀)
      have hy0 : IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | z (Sum.inr ()) = g t₀} := by
        simpa using isSemialgebraic_eval_eq (MvPolynomial.X (Sum.inr ())) (MvPolynomial.C (g t₀))
      convert hx0.inter hy0 using 1
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_apply, mem_singleton_iff]
      exact and_congr_right fun hz ↦ by simp [h, hz, eq_comm]
    refine isSemialgebraicOn_def.mpr ⟨hI_sa, ?_⟩
    have heq_gr : Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ I}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ h (x 0)) =
        (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          {x : Fin 1 → ℝ | x 0 ∈ I'}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ h (x 0))) ∪
          {z : Fin 1 ⊕ Unit → ℝ |
            z ∘ Sum.inl ∈ {x : Fin 1 → ℝ | x 0 ∈ ({t₀} : Set ℝ)} ∧
              h ((z ∘ Sum.inl) 0) = z (Sum.inr ())} := by
      ext z
      simp only [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_union, mem_ofPred_eq,
        mem_singleton_iff, I', Set.mem_sdiff]
      constructor
      · rintro ⟨hzI, hzh⟩
        by_cases hz0 : (z ∘ Sum.inl) 0 = t₀
        · exact Or.inr ⟨hz0, hzh⟩
        · exact Or.inl ⟨⟨hzI, hz0⟩, hzh⟩
      · rintro (⟨⟨hzI, _⟩, hzh⟩ | ⟨hz0, hzh⟩)
        · exact ⟨hzI, hzh⟩
        · exact ⟨hz0 ▸ ht₀, hzh⟩
    rw [heq_gr]
    exact hh_sa'.graph.union ht₀_gr
  refine ⟨h, ⟨hh_an, hh_sa⟩, by simpa [h] using hg0, fun t _ ↦ ?_⟩
  by_cases heq : t = t₀
  · subst heq; simpa [h] using hfg.self_of_nhds
  · simp only [h, heq, ↓reduceIte]
    rw [mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr heq))]

private lemma exists_polynomial_eq_multiplicity_of_isUnaryNashOn {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) {f : ℝ → ℝ} (hf : IsUnaryNashOn f I) (hf0 : ∃ t ∈ I, f t ≠ 0) :
    ∃ (P : ℝ[X]) (u : ℝ → ℝ), IsUnaryNashOn u I ∧ (∀ t ∈ I, u t ≠ 0) ∧
      ∀ t ∈ I, f t = P.eval t * u t := by
  have hI_conn : IsPreconnected I := isPreconnected_of_isOpenIntervalOrRay hI
  suffices h : ∀ n : ℕ, ∀ (f : ℝ → ℝ), IsUnaryNashOn f I → (∃ t ∈ I, f t ≠ 0) →
      {t ∈ I | f t = 0}.ncard ≤ n →
      ∃ (P : ℝ[X]) (u : ℝ → ℝ), IsUnaryNashOn u I ∧ (∀ t ∈ I, u t ≠ 0) ∧
        ∀ t ∈ I, f t = P.eval t * u t from h _ f hf hf0 le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf hf0 hcard
    have hne : ∀ t ∈ I, f t ≠ 0 := fun t ht hft ↦ by
      have hpos := (Set.ncard_pos (finite_zeros_of_isUnaryNashOn hI hf hf0)).mpr ⟨t, ht, hft⟩
      omega
    exact ⟨1, f, hf, hne, fun t _ ↦ by simp⟩
  | succ n ih =>
    intro f hf hf0 hcard
    have hZ_fin' : {t ∈ I | f t = 0}.Finite := finite_zeros_of_isUnaryNashOn hI hf hf0
    by_cases hZ_empty : {t ∈ I | f t = 0} = ∅
    · refine ⟨1, f, hf, fun t ht hft ↦ ?_, fun t _ ↦ by simp⟩
      have hmem : t ∈ (∅ : Set ℝ) := hZ_empty ▸ (⟨ht, hft⟩ : t ∈ {t ∈ I | f t = 0})
      exact hmem.elim
    · obtain ⟨t₀, ht₀I, ht₀0⟩ := Set.ne_empty_iff_nonempty.mp hZ_empty
      have htop : analyticOrderAt f t₀ ≠ ⊤ := fun htop ↦ by
        obtain ⟨t₁, ht₁I, ht₁0⟩ := hf0
        exact ht₁0 (hf.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hI_conn ht₀I
          (analyticOrderAt_eq_top.mp htop) ht₁I)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨g, hg_an, hg0, hfg⟩ := (hf.1 t₀ ht₀I).analyticOrderAt_eq_natCast.mp hk.symm
      obtain ⟨h, hh, hh0, hh_eq⟩ := div_pow_sub_isUnaryNashOn hI hf t₀ ht₀I k
        ⟨g, hg_an, hg0, by simpa only [smul_eq_mul] using hfg⟩
      have hZ_sub : {t ∈ I | h t = 0} ⊆ {t ∈ I | f t = 0} \ {t₀} := by
        rintro t ⟨htI, hht⟩
        exact ⟨⟨htI, by rw [hh_eq t htI, hht, mul_zero]⟩, fun heq ↦ hh0 (heq ▸ hht)⟩
      have hcard_lt : {t ∈ I | h t = 0}.ncard ≤ n := by
        have hdiff_fin := hZ_fin'.sdiff (t := {t₀})
        have h1 := Set.ncard_le_ncard hZ_sub hdiff_fin
        have hnot : t₀ ∉ {t ∈ I | f t = 0} \ {t₀} := fun hx ↦ hx.2 rfl
        have h2 : ({t ∈ I | f t = 0} \ {t₀}).ncard + 1 = {t ∈ I | f t = 0}.ncard := by
          have hmem : t₀ ∈ {t ∈ I | f t = 0} := ⟨ht₀I, ht₀0⟩
          rw [← Set.ncard_insert_of_notMem hnot hdiff_fin, Set.insert_sdiff_self_of_mem hmem]
        omega
      obtain ⟨P, u, hu, hu_nz, hu_eq⟩ := ih h hh ⟨t₀, ht₀I, hh0⟩ hcard_lt
      refine ⟨(Polynomial.X - Polynomial.C t₀) ^ k * P, u, hu, hu_nz, fun t ht ↦ ?_⟩
      rw [hh_eq t ht, hu_eq t ht]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring

private lemma analyticOrderAt_prod_X_sub_C {Z : Finset ℝ} {e : ℝ → ℕ} (a : ℝ) :
    analyticOrderAt (fun t ↦ (∏ b ∈ Z, (Polynomial.X - Polynomial.C b) ^ e b).eval t) a =
      if a ∈ Z then (e a : ℕ∞) else 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hbs ih =>
    have heq : (fun t ↦ (∏ c ∈ insert b s, (Polynomial.X - Polynomial.C c) ^ e c).eval t) =
        ((fun t : ℝ ↦ t - b) ^ e b) *
          (fun t ↦ (∏ c ∈ s, (Polynomial.X - Polynomial.C c) ^ e c).eval t) := by
      ext t; simp [Finset.prod_insert hbs]
    have h1_an : AnalyticAt ℝ ((fun t : ℝ ↦ t - b) ^ e b) a :=
      (analyticAt_id.sub analyticAt_const).pow (e b)
    have h2_an : AnalyticAt ℝ
        (fun t ↦ (∏ c ∈ s, (Polynomial.X - Polynomial.C c) ^ e c).eval t) a :=
      (isUnaryNash_polynomial_eval _).1 a (mem_univ a)
    have hpow : analyticOrderAt ((fun t : ℝ ↦ t - b) ^ e b) a =
        e b • analyticOrderAt (fun t : ℝ ↦ t - b) a :=
      analyticOrderAt_pow (f := fun t : ℝ ↦ t - b) (analyticAt_id.sub analyticAt_const) (e b)
    rw [heq, analyticOrderAt_mul h1_an h2_an, ih, hpow]
    by_cases hab : a = b
    · subst hab
      simp [hbs, analyticOrderAt_id_sub_const_self]
    · simp [hab, analyticOrderAt_id_sub_const_of_ne hab]

private lemma exists_poly_factor_on_set (P : ℝ[X]) (hP : P ≠ 0) (I : Set ℝ) :
    ∃ (Z : Finset ℝ) (q : ℝ[X]),
      (∀ a : ℝ, a ∈ Z ↔ a ∈ I ∧ P.IsRoot a) ∧
      (∀ a ∈ I, q.eval a ≠ 0) ∧
      P = (∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ P.rootMultiplicity a) * q := by
  classical
  let Z : Finset ℝ := P.roots.toFinset.filter (fun a ↦ a ∈ I)
  let d : ℝ[X] := ∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ P.rootMultiplicity a
  have hZ_iff : ∀ a : ℝ, a ∈ Z ↔ a ∈ I ∧ P.IsRoot a := fun a ↦ by
    simp [Z, Polynomial.mem_roots hP, and_comm]
  have hd_dvd : d ∣ P :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow_right.pow_left)
      fun a _ ↦ Polynomial.pow_rootMultiplicity_dvd P a
  obtain ⟨q, hPq⟩ := hd_dvd
  have hq_ne0 : q ≠ 0 := right_ne_zero_of_mul (hPq ▸ hP)
  have hq_no_root : ∀ a ∈ I, q.eval a ≠ 0 := by
    intro a haI hqa
    have haZ : a ∈ Z := (hZ_iff a).mpr ⟨haI, by rw [Polynomial.IsRoot.def, hPq]; simp [hqa]⟩
    have hrm_d : d.rootMultiplicity a = P.rootMultiplicity a := by
      have h1 : analyticOrderAt (fun t ↦ d.eval t) a = (P.rootMultiplicity a : ℕ∞) := by
        simpa [d, haZ] using
          analyticOrderAt_prod_X_sub_C (Z := Z) (e := fun b ↦ P.rootMultiplicity b) a
      have hd_ne0 : d ≠ 0 := left_ne_zero_of_mul (hPq ▸ hP)
      obtain ⟨r, hdr, hr_ndvd⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd_ne0 a
      have h2 : analyticOrderAt (fun t ↦ d.eval t) a = (d.rootMultiplicity a : ℕ∞) :=
        ((isUnaryNash_polynomial_eval d).1 a (mem_univ a)).analyticOrderAt_eq_natCast.mpr
          ⟨fun t ↦ r.eval t, (isUnaryNash_polynomial_eval r).1 a (mem_univ a),
            fun hr0 ↦ hr_ndvd (Polynomial.dvd_iff_isRoot.mpr hr0),
            Filter.Eventually.of_forall fun t ↦ by
              conv_lhs => rw [hdr]
              simp [smul_eq_mul]⟩
      exact Nat.cast_injective (h2.symm.trans h1)
    have hrm_mul := Polynomial.rootMultiplicity_mul (x := a) (hPq ▸ hP)
    rw [← hPq, hrm_d] at hrm_mul
    have hq_pos : 0 < q.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hq_ne0).mpr hqa
    omega
  exact ⟨Z, q, hZ_iff, hq_no_root, hPq⟩

/-- Every nonzero element `g` of `TauCeti.UnaryNashSubalgebra I` on an open interval or ray `I` has
finitely many zeros `Z` in `I`, each of positive finite analytic order `m a`, and factors as a unit
times the polynomial restriction of `∏ a ∈ Z, (X - C a) ^ m a`. -/
theorem exists_unit_mul_prod_zeros_of_ne_zero {I : Set ℝ} (hI : I.IsOpenIntervalOrRay)
    (g : UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI))
    (hg : g ≠ 0) :
    ∃ (Z : Finset ℝ) (m : ℝ → ℕ) (u : (UnaryNashSubalgebra I
      (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI))ˣ),
      (∀ a : ℝ, a ∈ Z ↔ ∃ ha : a ∈ I, g.val ⟨a, ha⟩ = 0) ∧
      (∀ a ∈ Z, 0 < m a ∧
        analyticOrderAt (fun t ↦ @dite ℝ (t ∈ I) (Classical.dec _) (fun ht ↦ g.val ⟨t, ht⟩)
          (fun _ ↦ 0)) a = (m a : ℕ∞)) ∧
      g = (u : UnaryNashSubalgebra I _) *
        unaryNashPolyRestriction _ (∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ m a) := by
  classical
  let hIsa := isSemialgebraic_fin1_of_isOpenIntervalOrRay hI
  have hf_nz := exists_extendZeroUnaryNash_ne_zero hg
  obtain ⟨P, u₀, hu₀_nash, hu₀_ne, hfu₀⟩ :=
    exists_polynomial_eq_multiplicity_of_isUnaryNashOn hI (extendZeroUnaryNash_spec g).1 hf_nz
  have hP_ne0 : P ≠ 0 := by
    rintro rfl
    obtain ⟨t, htI, hft⟩ := hf_nz
    exact hft (by simpa using hfu₀ t htI)
  obtain ⟨Z, q, hZ_iff, hq_ne, hPq⟩ := exists_poly_factor_on_set P hP_ne0 I
  let m : ℝ → ℕ := fun a ↦ P.rootMultiplicity a
  let d : ℝ[X] := ∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ m a
  let v : ℝ → ℝ := fun t ↦ u₀ t * q.eval t
  have hv_nash : IsUnaryNashOn v I := hu₀_nash.mul (isUnaryNashOn_polynomial_eval q hIsa)
  have hv_ne : ∀ t ∈ I, v t ≠ 0 := fun t ht ↦ mul_ne_zero (hu₀_ne t ht) (hq_ne t ht)
  let u : (UnaryNashSubalgebra I hIsa)ˣ :=
    { val := UnaryNashSubalgebra.ofFn hv_nash
      inv := UnaryNashSubalgebra.ofFn (hv_nash.inv hv_ne)
      val_inv := by ext ⟨t, ht⟩; simp [mul_inv_cancel₀ (hv_ne t ht)]
      inv_val := by ext ⟨t, ht⟩; simp [inv_mul_cancel₀ (hv_ne t ht)] }
  have hg_eq : g = (u : UnaryNashSubalgebra I hIsa) * unaryNashPolyRestriction hIsa d := by
    ext ⟨t, ht⟩
    rw [(extendZeroUnaryNash_spec g).2 ⟨t, ht⟩, hfu₀ t ht, hPq]
    simp only [Subalgebra.coe_mul, Pi.mul_apply, u, UnaryNashSubalgebra.ofFn_apply,
      unaryNashPolyRestriction_apply, Polynomial.eval_mul, v]
    ring
  refine ⟨Z, m, u, fun a ↦ ?_, fun a haZ ↦ ?_, hg_eq⟩
  · rw [hZ_iff a]
    refine ⟨fun ⟨haI, hPa⟩ ↦ ⟨haI, by rw [(extendZeroUnaryNash_spec g).2 ⟨a, haI⟩,
        hfu₀ a haI, hPa, zero_mul]⟩,
      fun ⟨haI, hga⟩ ↦ ⟨haI, ?_⟩⟩
    rw [(extendZeroUnaryNash_spec g).2 ⟨a, haI⟩, hfu₀ a haI] at hga
    exact (mul_eq_zero.mp hga).resolve_right (hu₀_ne a haI)
  · obtain ⟨haI, hPa⟩ := (hZ_iff a).mp haZ
    refine ⟨(Polynomial.rootMultiplicity_pos hP_ne0).mpr hPa, ?_⟩
    have hev : (fun t ↦ @dite ℝ (t ∈ I) (Classical.dec _) (fun ht ↦ g.val ⟨t, ht⟩) (fun _ ↦ 0)) =ᶠ[
        𝓝 a] (v * fun t ↦ d.eval t) := by
      filter_upwards [(isOpen_of_isOpenIntervalOrRay hI).mem_nhds haI] with t ht
      simp [ht, hg_eq, u]
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul (hv_nash.1 a haI) ((isUnaryNash_polynomial_eval d).1 a (mem_univ a)),
      (hv_nash.1 a haI).analyticOrderAt_eq_zero.mpr (hv_ne a haI), zero_add,
      analyticOrderAt_prod_X_sub_C]
    simp [haZ]

/-- Every ideal of `TauCeti.UnaryNashSubalgebra I hI` is principal when `I` is an open interval or
ray (`Set.IsOpenIntervalOrRay`), and hence `UnaryNashSubalgebra I hI` is a Noetherian ring. -/
theorem isPrincipalIdealRing_unaryNashSubalgebra {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsPrincipalIdealRing
      (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) := by
  let hIsa := isSemialgebraic_fin1_of_isOpenIntervalOrRay hI
  let R := UnaryNashSubalgebra I hIsa
  refine ⟨fun J ↦ ?_⟩
  rcases eq_or_ne J ⊥ with rfl | hJ
  · exact ⟨⟨0, by simp⟩⟩
  · let φ : ℝ[X] →+* R := unaryNashPolyRestriction hIsa
    let K : Ideal ℝ[X] := Ideal.comap φ J
    obtain ⟨P₀, hP₀⟩ := IsPrincipalIdealRing.principal K
    refine ⟨⟨φ P₀, ?_⟩⟩
    ext g
    constructor
    · intro hgJ
      by_cases hg0 : g = 0
      · subst hg0; exact Submodule.zero_mem _
      · obtain ⟨P, u, hu_nash, hu_ne, hu_eq⟩ :=
          exists_polynomial_eq_multiplicity_of_isUnaryNashOn hI
            (extendZeroUnaryNash_spec g).1 (exists_extendZeroUnaryNash_ne_zero hg0)
        let uR : R := UnaryNashSubalgebra.ofFn hu_nash
        let uInvR : R := UnaryNashSubalgebra.ofFn (hu_nash.inv hu_ne)
        have hu_mul : uR * uInvR = 1 := by
          ext ⟨t, ht⟩; simp [uR, uInvR, mul_inv_cancel₀ (hu_ne t ht)]
        have hg_eq : g = φ P * uR := by
          ext ⟨t, ht⟩; rw [(extendZeroUnaryNash_spec g).2 ⟨t, ht⟩]; exact hu_eq t ht
        have hP_K : P ∈ K := by
          change φ P ∈ J
          rw [show φ P = g * uInvR by rw [hg_eq, mul_assoc, hu_mul, mul_one]]
          exact J.mul_mem_right uInvR hgJ
        have hP_span : P ∈ Ideal.span {P₀} := by
          change P ∈ ℝ[X] ∙ P₀; rw [← hP₀]; exact hP_K
        obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP_span
        rw [Ideal.mem_span_singleton]
        exact ⟨φ Q * uR, by rw [hg_eq, map_mul, mul_assoc]⟩
    · intro hg_span
      have hP₀_J : φ P₀ ∈ J := by
        change P₀ ∈ K; rw [hP₀]; exact Ideal.mem_span_singleton_self P₀
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg_span
      exact J.mul_mem_right q hP₀_J

/-- Every nonzero ideal of `TauCeti.UnaryNashSubalgebra I` on a nonempty open interval or ray `I`
is generated by the restriction of a unique monic polynomial whose roots all lie in `I`. -/
theorem existsUnique_monic_poly_generator_ideal_unaryNashSubalgebra {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) (hne : I.Nonempty)
    (J : Ideal (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)))
    (hJ : J ≠ ⊥) :
    ∃! d : ℝ[X], d.Monic ∧
      (∃ (Z : Finset ℝ) (e : ℝ → ℕ), (∀ a ∈ Z, a ∈ I ∧ 0 < e a) ∧
        d = ∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ e a) ∧
      J = Ideal.span {unaryNashPolyRestriction _ d} := by
  classical
  let hIsa := isSemialgebraic_fin1_of_isOpenIntervalOrRay hI
  let R := UnaryNashSubalgebra I hIsa
  let φ : ℝ[X] →+* R := unaryNashPolyRestriction hIsa
  have : IsDomain R := isDomain_unaryNashSubalgebra hI hne
  have : IsPrincipalIdealRing R := isPrincipalIdealRing_unaryNashSubalgebra hI
  obtain ⟨g, hg_span⟩ := IsPrincipalIdealRing.principal J
  have hg_ne0 : g ≠ 0 := fun h0 ↦ hJ (by simpa [h0, Submodule.span_singleton_eq_bot] using hg_span)
  obtain ⟨Z, m, u, hZ_iff, hm_spec, hg_fac⟩ := exists_unit_mul_prod_zeros_of_ne_zero hI g hg_ne0
  let d : ℝ[X] := ∏ a ∈ Z, (Polynomial.X - Polynomial.C a) ^ m a
  have hJ_eq : J = Ideal.span {φ d} :=
    hg_span.trans (by rw [hg_fac]; exact Ideal.span_singleton_mul_left_unit u.isUnit (φ d))
  refine ⟨d, ⟨Polynomial.monic_prod_of_monic Z _ fun a _ ↦ (Polynomial.monic_X_sub_C a).pow (m a),
    ⟨Z, m, fun a haZ ↦ ⟨((hZ_iff a).mp haZ).1, (hm_spec a haZ).1⟩, rfl⟩, hJ_eq⟩, ?_⟩
  rintro d' ⟨_, ⟨Z', e', hZ'e', rfl⟩, hJ_eq'⟩
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp (hJ_eq'.symm.trans hJ_eq)
  let vFun : ℝ → ℝ := extendZeroUnaryNash (v : R)
  have hv_spec := extendZeroUnaryNash_spec (v : R)
  have hv_ne : ∀ a ∈ I, vFun a ≠ 0 := fun a haI hva ↦ by
    have h1 := congrArg (fun x : R ↦ x.val ⟨a, haI⟩) v.mul_inv
    simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_one, Pi.one_apply,
      hv_spec.2 ⟨a, haI⟩] at h1
    change vFun a * _ = 1 at h1
    rw [hva, zero_mul] at h1
    exact zero_ne_one h1
  have hord_eq : ∀ a ∈ I, (if a ∈ Z' then (e' a : ℕ∞) else 0) =
      (if a ∈ Z then (m a : ℕ∞) else 0) := fun a haI ↦ by
    have hev : ((fun t ↦ (∏ b ∈ Z', (Polynomial.X - Polynomial.C b) ^ e' b).eval t) * vFun) =ᶠ[𝓝 a]
        (fun t ↦ d.eval t) := by
      filter_upwards [(isOpen_of_isOpenIntervalOrRay hI).mem_nhds haI] with t ht
      have ht_eq := congrArg (fun x : R ↦ x.val ⟨t, ht⟩) hv
      change (φ _).val ⟨t, ht⟩ * (v : R).val ⟨t, ht⟩ = (φ d).val ⟨t, ht⟩ at ht_eq
      rw [unaryNashPolyRestriction_apply, unaryNashPolyRestriction_apply,
        hv_spec.2 ⟨t, ht⟩] at ht_eq
      exact ht_eq
    have hmul := analyticOrderAt_congr hev
    rw [analyticOrderAt_mul ((isUnaryNash_polynomial_eval _).1 a (mem_univ a)) (hv_spec.1.1 a haI),
      (hv_spec.1.1 a haI).analyticOrderAt_eq_zero.mpr (hv_ne a haI), add_zero,
      analyticOrderAt_prod_X_sub_C, analyticOrderAt_prod_X_sub_C] at hmul
    exact hmul
  have hZ_eq : Z' = Z := by
    ext a
    constructor
    · intro haZ'
      have h := hord_eq a (hZ'e' a haZ').1
      by_contra haZ
      simp only [haZ', haZ, ↓reduceIte] at h
      exact absurd (Nat.cast_injective h) (hZ'e' a haZ').2.ne'
    · intro haZ
      have h := hord_eq a ((hZ_iff a).mp haZ).1
      by_contra haZ'
      simp only [haZ', haZ, ↓reduceIte] at h
      exact absurd (Nat.cast_injective h.symm) (hm_spec a haZ).1.ne'
  subst hZ_eq
  refine Finset.prod_congr rfl fun a haZ ↦ ?_
  have h := hord_eq a (hZ'e' a haZ).1
  simp only [haZ, ↓reduceIte] at h
  rw [Nat.cast_injective h]

/-- `TauCeti.UnaryNashSubalgebra I hI` is a Noetherian ring whenever `I` is an open interval or
ray (`Set.IsOpenIntervalOrRay`). -/
theorem isNoetherianRing_unaryNashSubalgebra {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsNoetherianRing (UnaryNashSubalgebra I (isSemialgebraic_fin1_of_isOpenIntervalOrRay hI)) :=
  have := isPrincipalIdealRing_unaryNashSubalgebra hI
  inferInstance

end TauCeti
