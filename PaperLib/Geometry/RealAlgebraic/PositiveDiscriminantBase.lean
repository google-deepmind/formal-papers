module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Real
import TauCeti.Analysis.Convex.Extreme

/-!
# Real-Exponent Signomials, Face Truncations, and the Positive `A`-Discriminant

Foundational carriers, logarithmic derivative calculus, exposed polytope face truncations,
unconditional chamber analyses, and hypothesis-sharpness counterexamples (proved in Lean with
standard axioms) for real-exponent signomials on the open positive orthant
$\mathbb{R}^n_{>0} = \{x \in \mathbb{R}^n \mid \forall i,\; 0 < x_i\}$ (`Signomial.posOrthant n`)
and the Bihan–Humbert–Tavenas positive $\mathcal{A}$-discriminant locus:

1. **Positive orthant and real-exponent monomials** (`Signomial.posOrthant`,
   `Signomial.monomialRpow`): openness, convexity, preconnectedness, nonemptiness, closure under
   componentwise multiplication and inversion, positivity, exponential-logarithmic identities, and
   $C^\infty$ smoothness on `posOrthant n`.
2. **Signomials, face truncations, positive zero loci, and logarithmic critical systems**
   (`Signomial.signomialEval`, `Signomial.signomialTruncCoeff`, `Signomial.signomialTruncEval`,
   `Signomial.positiveZeroLocus`, `Signomial.IsPositiveSingularZero`):
   linearity in coefficients, smoothness on `posOrthant n`, coordinate slice derivative bridge
   $x_i \frac{\partial f_c}{\partial x_i}(x) = \sum_{a \in A} c_a a_i x^a$, and restricted-sum
   characterizations for face truncations.
3. **Positive `A`-discriminant union and regular chamber complement**
   (`Signomial.nonzeroCoeffSpace`, `Signomial.truncatedSingularDiscriminant`,
   `Signomial.positiveADiscriminantUnion`, `Signomial.positiveDiscriminantComplement`):
   scaling and sign-flip invariance, coordinate sign constancy on preconnected subsets of
   `nonzeroCoeffSpace A`, and nonemptiness of $A \cap \Gamma$ on nonempty exposed faces $\Gamma$ of
   $\mathrm{conv}(A)$.
4. **Unconditional chamber base cases** (`Signomial.mem_positiveDiscriminantComplement_of_pos`,
   `Signomial.positiveZeroLocus_homeomorph_of_pos`, `Signomial.binomialSupport1D`,
   `Signomial.positiveZeroLocus_binomialSupport1D_homeomorph`):
   same-sign chambers in arbitrary dimension $n$ and the opposite-sign univariate binomial chamber
   $\{0, 1\} \subseteq \mathbb{R}^1$.
5. **Hypothesis-sharpness counterexamples** (`Signomial.quadraticSupport1D`,
   `Signomial.not_nonempty_homeomorph_quadraticCoeff1D`, `Signomial.faceSharpnessSupport2D`,
   `Signomial.faceSharpnessCoeff2D_sharpness`):
   crossing the interior discriminant wall on $\{0, 1, 2\} \subseteq \mathbb{R}^1$, and omitting
   proper exposed face truncations on $\{(0,0), (1,0), (2,0), (0,1)\} \subseteq \mathbb{R}^2$.

## Main declarations

- `Signomial.posOrthant`, `Signomial.monomialRpow`, `Signomial.signomialEval`,
  `Signomial.signomialTruncCoeff`, `Signomial.signomialTruncEval`, `Signomial.positiveZeroLocus`,
  `Signomial.IsPositiveSingularZero`
- `Signomial.mul_deriv_update_signomialEval`, `Signomial.isPositiveSingularZero_iff_deriv`
- `Signomial.nonzeroCoeffSpace`, `Signomial.truncatedSingularDiscriminant`,
  `Signomial.positiveADiscriminantUnion`, `Signomial.positiveDiscriminantComplement`
- `Signomial.exists_mem_of_isExposed_convexHull`, `Signomial.convexHull_filter_eq_of_isExposed`
- `Signomial.mem_positiveDiscriminantComplement_of_pos`,
  `Signomial.positiveZeroLocus_homeomorph_of_pos`,
  `Signomial.positiveZeroLocus_binomialSupport1D_homeomorph`
- `Signomial.not_nonempty_homeomorph_quadraticCoeff1D`,
  `Signomial.faceSharpnessCoeff2D_sharpness`

## References

* Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
  signed supports*, arXiv:2512.07373 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Signomial

open scoped ContDiff

/-! ### 1. Open positive orthant and real-exponent monomials -/

/-- The open positive orthant `(0, ∞)^n = {x : Fin n → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

/-- Definitional unfolding of `Signomial.posOrthant`. -/
theorem posOrthant_def (n : ℕ) : posOrthant n = {x : Fin n → ℝ | ∀ i, 0 < x i} := by rfl

/-- Coordinatewise characterization of membership in `Signomial.posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOrthant n ↔ ∀ i, 0 < x i := Iff.rfl

/-- `posOrthant n` as a product of open rays `(0, ∞)`. -/
theorem posOrthant_eq_univ_pi (n : ℕ) :
    posOrthant n = Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) := by
  ext x
  simp [posOrthant]

/-- `posOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  rw [posOrthant_eq_univ_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- `posOrthant n` is convex over `ℝ`. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy u v hu hv huv i
  rcases eq_or_lt_of_le hu with rfl | hupos
  · have hv1 : v = 1 := by linarith
    subst hv1
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hupos (hx i)) (mul_nonneg hv (hy i).le)

/-- `posOrthant n` is preconnected. -/
theorem isPreconnected_posOrthant (n : ℕ) : IsPreconnected (posOrthant n) :=
  (convex_posOrthant n).isPreconnected

/-- The all-ones vector `1` belongs to `posOrthant n`. -/
theorem one_mem_posOrthant (n : ℕ) : (1 : Fin n → ℝ) ∈ posOrthant n :=
  fun _ ↦ zero_lt_one

/-- `posOrthant n` is nonempty. -/
theorem posOrthant_nonempty (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨1, one_mem_posOrthant n⟩

/-- `posOrthant n` is connected. -/
theorem isConnected_posOrthant (n : ℕ) : IsConnected (posOrthant n) :=
  ⟨posOrthant_nonempty n, isPreconnected_posOrthant n⟩

/-- `posOrthant n` is closed under componentwise multiplication. -/
theorem mul_mem_posOrthant {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) : x * y ∈ posOrthant n :=
  fun i ↦ mul_pos (hx i) (hy i)

/-- `posOrthant n` is closed under componentwise inversion. -/
theorem inv_mem_posOrthant {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    x⁻¹ ∈ posOrthant n :=
  fun i ↦ inv_pos.mpr (hx i)

/-- Coordinatewise exponential vectors lie in `posOrthant n`. -/
theorem exp_mem_posOrthant {n : ℕ} (y : Fin n → ℝ) :
    (fun i ↦ Real.exp (y i)) ∈ posOrthant n :=
  fun i ↦ Real.exp_pos (y i)

/-- Real-exponent monomial `x^a = ∏ i, (x i) ^ (a i)` on `Fin n → ℝ`. -/
noncomputable def monomialRpow {n : ℕ} (a : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (a i)

/-- Definitional unfolding of `Signomial.monomialRpow`. -/
theorem monomialRpow_def {n : ℕ} (a x : Fin n → ℝ) :
    monomialRpow a x = ∏ i : Fin n, (x i) ^ (a i) := by rfl

/-- Evaluating any real-exponent monomial at `1` yields `1`. -/
@[simp]
theorem monomialRpow_one {n : ℕ} (a : Fin n → ℝ) : monomialRpow a 1 = 1 := by
  simp [monomialRpow]

/-- The zero exponent vector evaluates to `1` everywhere. -/
@[simp]
theorem monomialRpow_zero_left {n : ℕ} (x : Fin n → ℝ) : monomialRpow 0 x = 1 := by
  simp [monomialRpow]

/-- Every real-exponent monomial is strictly positive on `posOrthant n`. -/
theorem monomialRpow_pos {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    0 < monomialRpow a x :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i)

/-- Every real-exponent monomial is nonzero on `posOrthant n`. -/
theorem monomialRpow_ne_zero {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    monomialRpow a x ≠ 0 :=
  (monomialRpow_pos a hx).ne'

/-- Logarithmic-exponential identity `monomialRpow a (exp y) = exp (∑ i, a i * y i)`. -/
theorem monomialRpow_exp {n : ℕ} (a y : Fin n → ℝ) :
    monomialRpow a (fun i ↦ Real.exp (y i)) = Real.exp (∑ i : Fin n, a i * y i) := by
  rw [monomialRpow_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_mul, mul_comm]

/-- On `posOrthant n`, `monomialRpow a x = exp (∑ i, a i * log (x i))`. -/
theorem monomialRpow_eq_exp_sum_log {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    monomialRpow a x = Real.exp (∑ i : Fin n, a i * Real.log (x i)) := by
  have hxexp : x = fun i ↦ Real.exp (Real.log (x i)) :=
    funext fun i ↦ (Real.exp_log (hx i)).symm
  conv_lhs => rw [hxexp]
  exact monomialRpow_exp a (fun i ↦ Real.log (x i))

/-- Multiplicativity of `monomialRpow` in the exponent on `posOrthant n`. -/
theorem monomialRpow_add {n : ℕ} (a b : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    monomialRpow (a + b) x = monomialRpow a x * monomialRpow b x := by
  simp only [monomialRpow_eq_exp_sum_log _ hx, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    Real.exp_add]

/-- Exponent negation inverts `monomialRpow` on `posOrthant n`. -/
theorem monomialRpow_neg {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    monomialRpow (-a) x = (monomialRpow a x)⁻¹ := by
  simp only [monomialRpow_eq_exp_sum_log _ hx, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    Real.exp_neg]

/-- Multiplicativity of `monomialRpow` in the base vector on `posOrthant n`. -/
theorem monomialRpow_mul_right {n : ℕ} (a : Fin n → ℝ) {x y : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) :
    monomialRpow a (x * y) = monomialRpow a x * monomialRpow a y := by
  rw [monomialRpow_def, monomialRpow_def, monomialRpow_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa [Pi.mul_apply] using Real.mul_rpow (hx i).le (hy i).le

/-- Inversion of the base vector inverts `monomialRpow` on `posOrthant n`. -/
theorem monomialRpow_inv_right {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    monomialRpow a x⁻¹ = (monomialRpow a x)⁻¹ := by
  apply mul_left_cancel₀ (monomialRpow_ne_zero a hx)
  have hmul : x * x⁻¹ = 1 := by ext i; exact mul_inv_cancel₀ (hx i).ne'
  rw [← monomialRpow_mul_right a hx (inv_mem_posOrthant hx), hmul, monomialRpow_one,
    mul_inv_cancel₀ (monomialRpow_ne_zero a hx)]

/-- Smoothness (`ContDiffOn`) of `monomialRpow a` of arbitrary order `k` on `posOrthant n`. -/
theorem contDiffOn_monomialRpow {n : ℕ} (a : Fin n → ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (monomialRpow a) (posOrthant n) := by
  have hsum : ContDiffOn ℝ k (fun x : Fin n → ℝ ↦ ∑ i : Fin n, a i * Real.log (x i))
      (posOrthant n) := by
    refine ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul ?_
    have hproj : ContDiff ℝ k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) :=
      ContinuousLinearMap.contDiff _
    exact Real.contDiffOn_log.comp hproj.contDiffOn fun x hx ↦ (hx i).ne'
  exact (Real.contDiff_exp.comp_contDiffOn hsum).congr
    fun x hx ↦ monomialRpow_eq_exp_sum_log a hx

/-- Continuity of `monomialRpow a` on `posOrthant n`. -/
theorem continuousOn_monomialRpow {n : ℕ} (a : Fin n → ℝ) :
    ContinuousOn (monomialRpow a) (posOrthant n) :=
  (contDiffOn_monomialRpow (k := 0) a).continuousOn

/-! ### 2. Signomial evaluation, face truncations, and positive zero loci -/

/-- Evaluation `∑ a : A, c a * x^a` of a real-exponent signomial with finite support `A`. -/
noncomputable def signomialEval {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ a : A, c a * monomialRpow a.val x

/-- Definitional unfolding of `Signomial.signomialEval`. -/
theorem signomialEval_def {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) (x : Fin n → ℝ) :
    signomialEval A c x = ∑ a : A, c a * monomialRpow a.val x := by rfl

/-- Evaluating a signomial over the empty support yields `0`. -/
@[simp]
theorem signomialEval_empty {n : ℕ} (c : (∅ : Finset (Fin n → ℝ)) → ℝ) (x : Fin n → ℝ) :
    signomialEval ∅ c x = 0 := by
  simp [signomialEval]

/-- Evaluating the zero coefficient vector yields `0`. -/
@[simp]
theorem signomialEval_zero_coeff {n : ℕ} (A : Finset (Fin n → ℝ)) (x : Fin n → ℝ) :
    signomialEval A 0 x = 0 := by
  simp [signomialEval]

/-- Evaluating `signomialEval A c` at `1` sums the coefficients. -/
@[simp]
theorem signomialEval_one {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    signomialEval A c 1 = ∑ a : A, c a := by
  simp [signomialEval]

/-- Additivity of `signomialEval` in the coefficient vector `c`. -/
theorem signomialEval_add {n : ℕ} (A : Finset (Fin n → ℝ)) (c₁ c₂ : A → ℝ) (x : Fin n → ℝ) :
    signomialEval A (c₁ + c₂) x = signomialEval A c₁ x + signomialEval A c₂ x := by
  simp only [signomialEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `signomialEval` in the coefficient vector `c`. -/
theorem signomialEval_smul {n : ℕ} (A : Finset (Fin n → ℝ)) (r : ℝ) (c : A → ℝ)
    (x : Fin n → ℝ) :
    signomialEval A (r • c) x = r * signomialEval A c x := by
  simp only [signomialEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Negation of coefficients negates `signomialEval`. -/
theorem signomialEval_neg {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) (x : Fin n → ℝ) :
    signomialEval A (-c) x = -signomialEval A c x := by
  simp only [signomialEval_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Smoothness (`ContDiffOn`) of `signomialEval A c` on `posOrthant n`. -/
theorem contDiffOn_signomialEval {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (signomialEval A c) (posOrthant n) :=
  ContDiffOn.sum fun a _ ↦ contDiffOn_const.mul (contDiffOn_monomialRpow a.val)

/-- Continuity of `signomialEval A c` on `posOrthant n`. -/
theorem continuousOn_signomialEval {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    ContinuousOn (signomialEval A c) (posOrthant n) :=
  (contDiffOn_signomialEval (k := 0) A c).continuousOn

/-- Truncated coefficient vector keeping `c a` for `a.1 ∈ Γ` and setting `0` outside `Γ`. -/
noncomputable def signomialTruncCoeff {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) : A → ℝ :=
  Set.indicator (Subtype.val ⁻¹' Γ) c

/-- Definitional unfolding of `Signomial.signomialTruncCoeff`. -/
theorem signomialTruncCoeff_def {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) :
    signomialTruncCoeff A Γ c = Set.indicator (Subtype.val ⁻¹' Γ) c := by rfl

/-- On `a.1 ∈ Γ`, `signomialTruncCoeff A Γ c a = c a`. -/
@[simp, grind =]
theorem signomialTruncCoeff_of_mem {n : ℕ} {A : Finset (Fin n → ℝ)} {Γ : Set (Fin n → ℝ)}
    (c : A → ℝ) {a : A} (ha : a.val ∈ Γ) :
    signomialTruncCoeff A Γ c a = c a :=
  Set.indicator_of_mem (s := (Subtype.val ⁻¹' Γ : Set A)) ha c

/-- Outside `Γ`, `signomialTruncCoeff A Γ c a = 0`. -/
@[simp, grind =]
theorem signomialTruncCoeff_of_notMem {n : ℕ} {A : Finset (Fin n → ℝ)} {Γ : Set (Fin n → ℝ)}
    (c : A → ℝ) {a : A} (ha : a.val ∉ Γ) :
    signomialTruncCoeff A Γ c a = 0 :=
  Set.indicator_of_notMem (s := (Subtype.val ⁻¹' Γ : Set A)) ha c

/-- `if`-characterization of `Signomial.signomialTruncCoeff` at `a : A`. -/
theorem signomialTruncCoeff_apply {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) (a : A) [Decidable (a.val ∈ Γ)] :
    signomialTruncCoeff A Γ c a = if a.val ∈ Γ then c a else 0 := by
  by_cases ha : a.val ∈ Γ
  · simp [signomialTruncCoeff_of_mem, ha]
  · simp [signomialTruncCoeff_of_notMem, ha]

/-- Truncating to a superset of `A` leaves `c` unchanged. -/
theorem signomialTruncCoeff_of_subset {n : ℕ} {A : Finset (Fin n → ℝ)} {Γ : Set (Fin n → ℝ)}
    (hAΓ : (A : Set (Fin n → ℝ)) ⊆ Γ) (c : A → ℝ) :
    signomialTruncCoeff A Γ c = c := by
  ext a
  exact signomialTruncCoeff_of_mem c (hAΓ a.property)

/-- Truncating to `convexHull ℝ A` leaves `c` unchanged. -/
@[simp]
theorem signomialTruncCoeff_convexHull {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    signomialTruncCoeff A (convexHull ℝ (A : Set (Fin n → ℝ))) c = c :=
  signomialTruncCoeff_of_subset (subset_convexHull ℝ (A : Set (Fin n → ℝ))) c

/-- Truncating to `Set.univ` leaves `c` unchanged. -/
@[simp]
theorem signomialTruncCoeff_univ {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    signomialTruncCoeff A Set.univ c = c :=
  signomialTruncCoeff_of_subset (Set.subset_univ _) c

/-- Truncating to `∅` yields the zero coefficient vector. -/
@[simp]
theorem signomialTruncCoeff_empty {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    signomialTruncCoeff A ∅ c = 0 := by
  ext a
  exact signomialTruncCoeff_of_notMem c (Set.notMem_empty a.val)

/-- Scalar homogeneity of `signomialTruncCoeff`. -/
theorem signomialTruncCoeff_smul {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (r : ℝ) (c : A → ℝ) :
    signomialTruncCoeff A Γ (r • c) = r • signomialTruncCoeff A Γ c := by
  ext a
  by_cases ha : a.val ∈ Γ
  · simp [signomialTruncCoeff_of_mem, ha]
  · simp [signomialTruncCoeff_of_notMem, ha]

/-- Negation commutes with `signomialTruncCoeff`. -/
theorem signomialTruncCoeff_neg {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) :
    signomialTruncCoeff A Γ (-c) = -signomialTruncCoeff A Γ c := by
  ext a
  by_cases ha : a.val ∈ Γ
  · simp [signomialTruncCoeff_of_mem, ha]
  · simp [signomialTruncCoeff_of_notMem, ha]

/-- Iterated truncation equals truncation to the intersection `Γ ∩ Δ`. -/
theorem signomialTruncCoeff_trunc {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ Δ : Set (Fin n → ℝ))
    (c : A → ℝ) :
    signomialTruncCoeff A Δ (signomialTruncCoeff A Γ c) = signomialTruncCoeff A (Γ ∩ Δ) c := by
  ext a
  by_cases hΓ : a.val ∈ Γ <;> by_cases hΔ : a.val ∈ Δ <;>
    simp [Set.mem_inter_iff, hΓ, hΔ]

/-- Evaluation `∑_{a ∈ A ∩ Γ} c_a x^a` of the `Γ`-truncated signomial. -/
noncomputable def signomialTruncEval {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) (x : Fin n → ℝ) : ℝ :=
  signomialEval A (signomialTruncCoeff A Γ c) x

/-- Definitional unfolding of `Signomial.signomialTruncEval`. -/
theorem signomialTruncEval_def {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    (c : A → ℝ) (x : Fin n → ℝ) :
    signomialTruncEval A Γ c x = signomialEval A (signomialTruncCoeff A Γ c) x := by rfl

/-- `if`-sum expansion of `signomialTruncEval`. -/
theorem signomialTruncEval_eq_sum_ite {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    [DecidablePred (· ∈ Γ)] (c : A → ℝ) (x : Fin n → ℝ) :
    signomialTruncEval A Γ c x =
      ∑ a : A, (if a.val ∈ Γ then c a else 0) * monomialRpow a.val x := by
  rw [signomialTruncEval_def, signomialEval_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [signomialTruncCoeff_apply]

/-- Filtered-sum representation of `signomialTruncEval` over `{a : A | a.1 ∈ Γ}`. -/
theorem signomialTruncEval_eq_sum_filter {n : ℕ} (A : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ))
    [DecidablePred (· ∈ Γ)] (c : A → ℝ) (x : Fin n → ℝ) :
    signomialTruncEval A Γ c x =
      ∑ a ∈ Finset.univ.filter (fun a : A ↦ a.val ∈ Γ), c a * monomialRpow a.val x := by
  rw [signomialTruncEval_eq_sum_ite, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- The positive zero locus `V_{>0}(f_c) = {x ∈ posOrthant n | signomialEval A c x = 0}`. -/
def positiveZeroLocus {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ posOrthant n | signomialEval A c x = 0}

/-- Definitional unfolding of `Signomial.positiveZeroLocus`. -/
theorem positiveZeroLocus_def {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    positiveZeroLocus A c = {x ∈ posOrthant n | signomialEval A c x = 0} := by rfl

/-- Membership characterization for `Signomial.positiveZeroLocus`. -/
@[simp, grind =]
theorem mem_positiveZeroLocus_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ}
    {x : Fin n → ℝ} :
    x ∈ positiveZeroLocus A c ↔ x ∈ posOrthant n ∧ signomialEval A c x = 0 := Iff.rfl

/-- Every point of `positiveZeroLocus A c` belongs to `posOrthant n`. -/
theorem positiveZeroLocus_subset_posOrthant {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    positiveZeroLocus A c ⊆ posOrthant n :=
  fun _ hx ↦ hx.1

/-- Nonzero scalar multiplication of coefficients preserves `positiveZeroLocus`. -/
theorem positiveZeroLocus_smul {n : ℕ} (A : Finset (Fin n → ℝ)) {r : ℝ} (hr : r ≠ 0)
    (c : A → ℝ) :
    positiveZeroLocus A (r • c) = positiveZeroLocus A c := by
  ext x
  simp [signomialEval_smul, mul_eq_zero, hr]

/-- Negating coefficients preserves `positiveZeroLocus`. -/
@[simp]
theorem positiveZeroLocus_neg {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ) :
    positiveZeroLocus A (-c) = positiveZeroLocus A c := by
  ext x
  simp [signomialEval_neg]

/-! ### 3. Logarithmic critical system and partial derivative bridge -/

/-- `IsPositiveSingularZero A c x` states that `x ∈ posOrthant n` solves the logarithmic critical
system `f_c(x) = 0` and `∑_{a ∈ A} c_a a_i x^a = 0` for all `i : Fin n`. -/
def IsPositiveSingularZero {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ posOrthant n ∧ signomialEval A c x = 0 ∧
    ∀ i : Fin n, ∑ a : A, c a * a.val i * monomialRpow a.val x = 0

/-- Definitional unfolding of `Signomial.IsPositiveSingularZero`. -/
theorem isPositiveSingularZero_def {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ)
    (x : Fin n → ℝ) :
    IsPositiveSingularZero A c x =
      (x ∈ posOrthant n ∧ signomialEval A c x = 0 ∧
        ∀ i : Fin n, ∑ a : A, c a * a.val i * monomialRpow a.val x = 0) := by rfl

/-- Characterization of `Signomial.IsPositiveSingularZero`. -/
@[simp, grind =]
theorem isPositiveSingularZero_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ}
    {x : Fin n → ℝ} :
    IsPositiveSingularZero A c x ↔
      x ∈ posOrthant n ∧ signomialEval A c x = 0 ∧
        ∀ i : Fin n, ∑ a : A, c a * a.val i * monomialRpow a.val x = 0 := Iff.rfl

/-- Every positive singular zero lies in `posOrthant n`. -/
theorem IsPositiveSingularZero.mem_posOrthant {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ}
    {x : Fin n → ℝ} (hx : IsPositiveSingularZero A c x) :
    x ∈ posOrthant n := hx.1

/-- Every positive singular zero lies in `positiveZeroLocus A c`. -/
theorem IsPositiveSingularZero.mem_positiveZeroLocus {n : ℕ} {A : Finset (Fin n → ℝ)}
    {c : A → ℝ} {x : Fin n → ℝ} (hx : IsPositiveSingularZero A c x) :
    x ∈ positiveZeroLocus A c := ⟨hx.1, hx.2.1⟩

/-- Nonzero scalar multiplication of `c` preserves `IsPositiveSingularZero`. -/
theorem isPositiveSingularZero_smul_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {r : ℝ} (hr : r ≠ 0)
    {c : A → ℝ} {x : Fin n → ℝ} :
    IsPositiveSingularZero A (r • c) x ↔ IsPositiveSingularZero A c x := by
  refine and_congr_right fun _ ↦ and_congr ?_ (forall_congr' fun i ↦ ?_)
  · simp [signomialEval_smul, mul_eq_zero, hr]
  · have hsum : (∑ a : A, (r • c) a * a.val i * monomialRpow a.val x) =
        r * ∑ a : A, c a * a.val i * monomialRpow a.val x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, mul_eq_zero, or_iff_right hr]

/-- Negating `c` preserves `IsPositiveSingularZero`. -/
theorem isPositiveSingularZero_neg_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ}
    {x : Fin n → ℝ} :
    IsPositiveSingularZero A (-c) x ↔ IsPositiveSingularZero A c x := by
  simpa using isPositiveSingularZero_smul_iff (A := A) (r := -1) (by norm_num) (c := c) (x := x)

private lemma monomialRpow_update_eq {n : ℕ} (a x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    monomialRpow a (Function.update x i t) =
      t ^ (a i) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a j) := by
  rw [monomialRpow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Univariate coordinate-slice derivative of `monomialRpow a` on `posOrthant n`. -/
theorem hasDerivAt_update_monomialRpow {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (i : Fin n) :
    HasDerivAt (fun t ↦ monomialRpow a (Function.update x i t))
      (a i * (x i) ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a j)) (x i) := by
  have hfn : (fun t ↦ monomialRpow a (Function.update x i t)) =
      fun t ↦ t ^ (a i) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a j) :=
    funext (monomialRpow_update_eq a x i)
  rw [hfn]
  exact (Real.hasDerivAt_rpow_const (Or.inl (hx i).ne')).mul_const _

/-- Univariate coordinate-slice derivative of `signomialEval A c` on `posOrthant n`. -/
theorem hasDerivAt_update_signomialEval {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (i : Fin n) :
    HasDerivAt (fun t ↦ signomialEval A c (Function.update x i t))
      (∑ a : A, c a *
        (a.val i * (x i) ^ (a.val i -
          1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a.val j))) (x i) := by
  have hsum := HasDerivAt.sum fun (a : A) (_ : a ∈ (Finset.univ : Finset A)) ↦
    (hasDerivAt_update_monomialRpow a.val hx i).const_mul (c a)
  convert hsum using 1
  ext t
  simp [signomialEval_def]

/-- **Logarithmic partial derivative bridge**: on `posOrthant n`,
`x i * ∂_i (signomialEval A c)(x) = ∑ a : A, c a * a.1 i * monomialRpow a.1 x`. -/
theorem mul_deriv_update_signomialEval {n : ℕ} (A : Finset (Fin n → ℝ)) (c : A → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) (i : Fin n) :
    x i * deriv (fun t ↦ signomialEval A c (Function.update x i t)) (x i) =
      ∑ a : A, c a * a.val i * monomialRpow a.val x := by
  rw [(hasDerivAt_update_signomialEval A c hx i).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpow : x i * (x i) ^ (a.val i - 1) = (x i) ^ (a.val i) := by
    calc
      x i * (x i) ^ (a.val i - 1) = (x i) ^ (1 : ℝ) * (x i) ^ (a.val i - 1) := by
        rw [Real.rpow_one]
      _ = (x i) ^ (1 + (a.val i - 1)) := (Real.rpow_add (hx i) 1 (a.val i - 1)).symm
      _ = (x i) ^ (a.val i) := by ring_nf
  have hmon : (x i) ^ (a.val i) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a.val j) =
      monomialRpow a.val x := by
    simpa [Function.update_eq_self] using (monomialRpow_update_eq a.val x i (x i)).symm
  calc
    x i * (c a * (a.val i * (x i) ^ (a.val i - 1) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (a.val j)))
        = c a * a.val i * ((x i * (x i) ^ (a.val i - 1)) *
            ∏ j ∈ Finset.univ.erase i, (x j) ^ (a.val j)) := by ring
    _ = c a * a.val i * monomialRpow a.val x := by rw [hpow, hmon]

/-- Differential characterization of `IsPositiveSingularZero` via coordinate partial derivatives. -/
theorem isPositiveSingularZero_iff_deriv {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ}
    {x : Fin n → ℝ} :
    IsPositiveSingularZero A c x ↔
      x ∈ posOrthant n ∧ signomialEval A c x = 0 ∧
        ∀ i : Fin n, deriv (fun t ↦ signomialEval A c (Function.update x i t)) (x i) = 0 := by
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← mul_deriv_update_signomialEval A c hx i, mul_eq_zero, or_iff_right (hx i).ne']

/-- Restricted-sum characterization of `IsPositiveSingularZero` for a truncated signomial. -/
theorem isPositiveSingularZero_signomialTruncCoeff_iff {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} [DecidablePred (· ∈ Γ)] {c : A → ℝ} {x : Fin n → ℝ} :
    IsPositiveSingularZero A (signomialTruncCoeff A Γ c) x ↔
      x ∈ posOrthant n ∧
        (∑ a : A, (if a.val ∈ Γ then c a else 0) * monomialRpow a.val x = 0) ∧
        ∀ i : Fin n, ∑ a : A, (if a.val ∈ Γ then c a else 0) * a.val i * monomialRpow a.val x =
          0 := by
  rw [isPositiveSingularZero_iff, ← signomialTruncEval_def, signomialTruncEval_eq_sum_ite]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : (∑ a : A, signomialTruncCoeff A Γ c a * a.val i * monomialRpow a.val x) =
      ∑ a : A, (if a.val ∈ Γ then c a else 0) * a.val i * monomialRpow a.val x :=
    Finset.sum_congr rfl fun a _ ↦ by rw [signomialTruncCoeff_apply]
  rw [hsum]

/-- Filtered-sum characterization of `IsPositiveSingularZero` over `{a : A | a.1 ∈ Γ}`. -/
theorem isPositiveSingularZero_signomialTruncCoeff_iff_filter {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} [DecidablePred (· ∈ Γ)] {c : A → ℝ} {x : Fin n → ℝ} :
    IsPositiveSingularZero A (signomialTruncCoeff A Γ c) x ↔
      x ∈ posOrthant n ∧
        (∑ a ∈ Finset.univ.filter (fun a : A ↦ a.val ∈ Γ), c a * monomialRpow a.val x = 0) ∧
        ∀ i : Fin n,
          ∑ a ∈ Finset.univ.filter (fun a : A ↦ a.val ∈ Γ), c a * a.val i * monomialRpow a.val x =
            0 := by
  rw [isPositiveSingularZero_signomialTruncCoeff_iff, ← signomialTruncEval_eq_sum_ite,
    signomialTruncEval_eq_sum_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : (∑ a : A, (if a.val ∈ Γ then c a else 0) * a.val i * monomialRpow a.val x) =
      ∑ a ∈ Finset.univ.filter (fun a : A ↦ a.val ∈ Γ), c a * a.val i * monomialRpow a.val x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]

/-! ### 4. Exposed polytope faces and the positive `A`-discriminant locus -/

/-- Every nonempty exposed face `Γ` of `convexHull ℝ A` contains at least one point of `A`. -/
theorem exists_mem_of_isExposed_convexHull {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} (hΓ : IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ)
    (hne : Γ.Nonempty) :
    ∃ a ∈ A, a ∈ Γ := by
  obtain ⟨l, rfl⟩ := hΓ hne
  obtain ⟨x₀, hx₀P, _⟩ := hne
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hx₀P
  obtain ⟨a₀, ha₀A, ha₀max⟩ := A.exists_max_image l hAne
  have hle : ∀ y ∈ convexHull ℝ (A : Set (Fin n → ℝ)), l y ≤ l a₀ :=
    convexHull_min (fun a ha ↦ ha₀max a ha)
      ((convex_Iic (l a₀)).linear_preimage l.toLinearMap)
  exact ⟨a₀, ha₀A, subset_convexHull ℝ (A : Set (Fin n → ℝ)) ha₀A, hle⟩

/-- Every exposed face `Γ` of `convexHull ℝ A` equals `convexHull ℝ (A ∩ Γ)`. -/
theorem convexHull_filter_eq_of_isExposed {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} [DecidablePred (· ∈ Γ)]
    (hΓ : IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ) :
    convexHull ℝ ((A.filter (· ∈ Γ) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = Γ := by
  refine Set.Subset.antisymm
    (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
      (hΓ.convex (convex_convexHull ℝ (A : Set (Fin n → ℝ))))) ?_
  rw [show ((A.filter (· ∈ Γ) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      (A : Set (Fin n → ℝ)) ∩ Γ by ext; simp]
  exact fun _ hx ↦ hΓ.isExtreme.convexHull_inter_subset Set.Subset.rfl ⟨hΓ.subset hx, hx⟩

/-- Full-support coefficient space `(ℝ \ {0})^A = {c : A → ℝ | ∀ a, c a ≠ 0}`. -/
def nonzeroCoeffSpace {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (A → ℝ) :=
  {c | ∀ a : A, c a ≠ 0}

/-- Definitional unfolding of `Signomial.nonzeroCoeffSpace`. -/
theorem nonzeroCoeffSpace_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    nonzeroCoeffSpace A = {c : A → ℝ | ∀ a : A, c a ≠ 0} := by rfl

/-- Membership characterization for `Signomial.nonzeroCoeffSpace`. -/
@[simp, grind =]
theorem mem_nonzeroCoeffSpace_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    c ∈ nonzeroCoeffSpace A ↔ ∀ a : A, c a ≠ 0 := Iff.rfl

/-- `nonzeroCoeffSpace A` is open in `A → ℝ`. -/
theorem isOpen_nonzeroCoeffSpace {n : ℕ} (A : Finset (Fin n → ℝ)) :
    IsOpen (nonzeroCoeffSpace A) := by
  rw [show nonzeroCoeffSpace A = Set.univ.pi (fun _ : A ↦ ({0}ᶜ : Set ℝ)) by ext; simp]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_compl_singleton

/-- Nonzero scalar multiplication preserves `nonzeroCoeffSpace A`. -/
theorem smul_mem_nonzeroCoeffSpace_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {r : ℝ} (hr : r ≠ 0)
    {c : A → ℝ} :
    r • c ∈ nonzeroCoeffSpace A ↔ c ∈ nonzeroCoeffSpace A := by
  simp [hr]

/-- Negation preserves `nonzeroCoeffSpace A`. -/
theorem neg_mem_nonzeroCoeffSpace_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    -c ∈ nonzeroCoeffSpace A ↔ c ∈ nonzeroCoeffSpace A := by
  simp

/-- On any preconnected subset `U ⊆ nonzeroCoeffSpace A`, each coordinate `c ↦ c a` preserves
positivity across `U`. -/
theorem pos_iff_pos_of_isPreconnected_nonzeroCoeffSpace {n : ℕ} {A : Finset (Fin n → ℝ)}
    {U : Set (A → ℝ)} (hU : U ⊆ nonzeroCoeffSpace A) (hconn : IsPreconnected U)
    {c c' : A → ℝ} (hc : c ∈ U) (hc' : c' ∈ U) (a : A) :
    0 < c a ↔ 0 < c' a := by
  have himg : IsPreconnected ((fun d : A → ℝ ↦ d a) '' U) :=
    hconn.image _ (continuous_apply a).continuousOn
  have h0not : (0 : ℝ) ∉ (fun d : A → ℝ ↦ d a) '' U := by
    rintro ⟨d, hdU, hd0⟩
    exact hU hdU a hd0
  constructor
  · intro hpos
    rcases lt_trichotomy (c' a) 0 with hneg | hzero | hpos'
    · exfalso
      exact h0not (himg.Icc_subset ⟨c', hc', rfl⟩ ⟨c, hc, rfl⟩ ⟨hneg.le, hpos.le⟩)
    · exact False.elim (hU hc' a hzero)
    · exact hpos'
  · intro hpos'
    rcases lt_trichotomy (c a) 0 with hneg | hzero | hpos
    · exfalso
      exact h0not (himg.Icc_subset ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩ ⟨hneg.le, hpos'.le⟩)
    · exact False.elim (hU hc a hzero)
    · exact hpos

/-- The `Γ`-truncated positive singular discriminant locus inside `nonzeroCoeffSpace A`. -/
def truncatedSingularDiscriminant {n : ℕ} (A : Finset (Fin n → ℝ))
    (Γ : Set (Fin n → ℝ)) : Set (A → ℝ) :=
  {c ∈ nonzeroCoeffSpace A |
    ∃ x : Fin n → ℝ, IsPositiveSingularZero A (signomialTruncCoeff A Γ c) x}

/-- Definitional unfolding of `Signomial.truncatedSingularDiscriminant`. -/
theorem truncatedSingularDiscriminant_def {n : ℕ} (A : Finset (Fin n → ℝ))
    (Γ : Set (Fin n → ℝ)) :
    truncatedSingularDiscriminant A Γ =
      {c ∈ nonzeroCoeffSpace A |
        ∃ x : Fin n → ℝ, IsPositiveSingularZero A (signomialTruncCoeff A Γ c) x} := by rfl

/-- Membership characterization for `Signomial.truncatedSingularDiscriminant`. -/
@[simp, grind =]
theorem mem_truncatedSingularDiscriminant_iff {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} {c : A → ℝ} :
    c ∈ truncatedSingularDiscriminant A Γ ↔
      c ∈ nonzeroCoeffSpace A ∧
        ∃ x : Fin n → ℝ, IsPositiveSingularZero A (signomialTruncCoeff A Γ c) x := Iff.rfl

/-- Nonzero scalar multiplication preserves `truncatedSingularDiscriminant A Γ`. -/
theorem smul_mem_truncatedSingularDiscriminant_iff {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} {r : ℝ} (hr : r ≠ 0) {c : A → ℝ} :
    r • c ∈ truncatedSingularDiscriminant A Γ ↔ c ∈ truncatedSingularDiscriminant A Γ := by
  simp only [mem_truncatedSingularDiscriminant_iff, smul_mem_nonzeroCoeffSpace_iff hr,
    signomialTruncCoeff_smul, isPositiveSingularZero_smul_iff hr]

/-- The union of `Γ`-truncated positive singular discriminant loci over all nonempty exposed faces
`Γ` of `convexHull ℝ A`. -/
def positiveADiscriminantUnion {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (A → ℝ) :=
  ⋃ (Γ : Set (Fin n → ℝ)) (_ : IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ)
    (_ : Γ.Nonempty), truncatedSingularDiscriminant A Γ

/-- Definitional unfolding of `Signomial.positiveADiscriminantUnion`. -/
theorem positiveADiscriminantUnion_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    positiveADiscriminantUnion A =
      ⋃ (Γ : Set (Fin n → ℝ)) (_ : IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ)
        (_ : Γ.Nonempty), truncatedSingularDiscriminant A Γ := by rfl

/-- Membership characterization for `Signomial.positiveADiscriminantUnion`. -/
@[simp, grind =]
theorem mem_positiveADiscriminantUnion_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    c ∈ positiveADiscriminantUnion A ↔
      ∃ Γ : Set (Fin n → ℝ),
        IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ ∧ Γ.Nonempty ∧
          c ∈ truncatedSingularDiscriminant A Γ := by
  simp only [positiveADiscriminantUnion, Set.mem_iUnion, exists_prop]

/-- For the empty support `∅`, `positiveADiscriminantUnion ∅` is empty. -/
@[simp]
theorem positiveADiscriminantUnion_empty {n : ℕ} :
    positiveADiscriminantUnion (∅ : Finset (Fin n → ℝ)) = ∅ := by
  ext c
  simp only [mem_positiveADiscriminantUnion_iff, Finset.coe_empty, convexHull_empty,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨Γ, hΓ, hne, _⟩
  exact Set.not_nonempty_empty (hne.mono hΓ.subset)

/-- Every interior positive singular zero of `f_c` (`A.Nonempty`, `c ∈ nonzeroCoeffSpace A`) places
`c` in `positiveADiscriminantUnion A` via the full improper face `Γ = convexHull ℝ A`. -/
theorem mem_positiveADiscriminantUnion_of_isPositiveSingularZero {n : ℕ}
    {A : Finset (Fin n → ℝ)} (hA : A.Nonempty) {c : A → ℝ} (hc : c ∈ nonzeroCoeffSpace A)
    {x : Fin n → ℝ} (hx : IsPositiveSingularZero A c x) :
    c ∈ positiveADiscriminantUnion A := by
  refine mem_positiveADiscriminantUnion_iff.mpr
    ⟨convexHull ℝ (A : Set (Fin n → ℝ)), IsExposed.refl _, ?_, hc, x, ?_⟩
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, subset_convexHull ℝ (A : Set (Fin n → ℝ)) ha⟩
  · simpa using hx

/-- The positive `A`-discriminant complement
`nonzeroCoeffSpace A \ positiveADiscriminantUnion A`. -/
def positiveDiscriminantComplement {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (A → ℝ) :=
  nonzeroCoeffSpace A \ positiveADiscriminantUnion A

/-- Definitional unfolding of `Signomial.positiveDiscriminantComplement`. -/
theorem positiveDiscriminantComplement_def {n : ℕ} (A : Finset (Fin n → ℝ)) :
    positiveDiscriminantComplement A = nonzeroCoeffSpace A \ positiveADiscriminantUnion A := by rfl

/-- Membership characterization for `Signomial.positiveDiscriminantComplement`. -/
@[simp, grind =]
theorem mem_positiveDiscriminantComplement_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    c ∈ positiveDiscriminantComplement A ↔
      c ∈ nonzeroCoeffSpace A ∧ c ∉ positiveADiscriminantUnion A := Iff.rfl

/-- `positiveDiscriminantComplement A` is contained in `nonzeroCoeffSpace A`. -/
theorem positiveDiscriminantComplement_subset_nonzeroCoeffSpace {n : ℕ}
    (A : Finset (Fin n → ℝ)) :
    positiveDiscriminantComplement A ⊆ nonzeroCoeffSpace A :=
  Set.sdiff_subset

/-- Nonzero scalar multiplication preserves `positiveADiscriminantUnion A`. -/
theorem smul_mem_positiveADiscriminantUnion_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {r : ℝ}
    (hr : r ≠ 0) {c : A → ℝ} :
    r • c ∈ positiveADiscriminantUnion A ↔ c ∈ positiveADiscriminantUnion A := by
  simp only [mem_positiveADiscriminantUnion_iff, smul_mem_truncatedSingularDiscriminant_iff hr]

/-- Nonzero scalar multiplication preserves `positiveDiscriminantComplement A`. -/
theorem smul_mem_positiveDiscriminantComplement_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {r : ℝ}
    (hr : r ≠ 0) {c : A → ℝ} :
    r • c ∈ positiveDiscriminantComplement A ↔ c ∈ positiveDiscriminantComplement A := by
  simp only [mem_positiveDiscriminantComplement_iff, smul_mem_nonzeroCoeffSpace_iff hr,
    smul_mem_positiveADiscriminantUnion_iff hr]

/-- Negation preserves `positiveADiscriminantUnion A`. -/
theorem neg_mem_positiveADiscriminantUnion_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    -c ∈ positiveADiscriminantUnion A ↔ c ∈ positiveADiscriminantUnion A := by
  simpa using smul_mem_positiveADiscriminantUnion_iff (A := A) (r := -1) (by norm_num) (c := c)

/-- Negation preserves `positiveDiscriminantComplement A`. -/
theorem neg_mem_positiveDiscriminantComplement_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {c : A → ℝ} :
    -c ∈ positiveDiscriminantComplement A ↔ c ∈ positiveDiscriminantComplement A := by
  simpa using
    smul_mem_positiveDiscriminantComplement_iff (A := A) (r := -1) (by norm_num) (c := c)

/-! ### 5. Unconditional chamber base case 1: same-sign coefficients -/

/-- If `A` is nonempty and every coefficient `c a` is strictly positive, then `signomialEval A c` is
strictly positive on `posOrthant n`. -/
theorem signomialEval_pos_of_pos {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    {c : A → ℝ} (hc : ∀ a : A, 0 < c a) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    0 < signomialEval A c x := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact Finset.sum_pos' (fun a _ ↦ (mul_pos (hc a) (monomialRpow_pos a.val hx)).le)
    ⟨⟨a₀, ha₀⟩, Finset.mem_univ _, mul_pos (hc ⟨a₀, ha₀⟩) (monomialRpow_pos a₀ hx)⟩

/-- If `A` is nonempty and `∀ a : A, 0 < c a`, then `positiveZeroLocus A c = ∅`. -/
theorem positiveZeroLocus_eq_empty_of_pos {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    {c : A → ℝ} (hc : ∀ a : A, 0 < c a) :
    positiveZeroLocus A c = ∅ := by
  ext x
  simp only [mem_positiveZeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  exact (signomialEval_pos_of_pos hA hc hx).ne'

/-- Every strictly positive coefficient vector `c` (`∀ a : A, 0 < c a`) lies in
`positiveDiscriminantComplement A`. -/
theorem mem_positiveDiscriminantComplement_of_pos {n : ℕ} {A : Finset (Fin n → ℝ)}
    {c : A → ℝ} (hc : ∀ a : A, 0 < c a) :
    c ∈ positiveDiscriminantComplement A := by
  refine ⟨fun a ↦ (hc a).ne', fun hmem ↦ ?_⟩
  obtain ⟨Γ, hΓ, hne, _, x, hxpos, hxzero, _⟩ := mem_positiveADiscriminantUnion_iff.mp hmem
  obtain ⟨a₀, ha₀A, ha₀Γ⟩ := exists_mem_of_isExposed_convexHull hΓ hne
  have hpos : 0 < signomialEval A (signomialTruncCoeff A Γ c) x := by
    refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨⟨a₀, ha₀A⟩, Finset.mem_univ _, ?_⟩
    · by_cases ha : a.val ∈ Γ
      · simp [ha, (mul_pos (hc a) (monomialRpow_pos a.val hxpos)).le]
      · simp [ha]
    · simp [ha₀Γ, mul_pos (hc ⟨a₀, ha₀A⟩) (monomialRpow_pos a₀ hxpos)]
  exact hpos.ne' hxzero

/-- Every strictly negative coefficient vector `c` (`∀ a : A, c a < 0`) lies in
`positiveDiscriminantComplement A`. -/
theorem mem_positiveDiscriminantComplement_of_neg {n : ℕ} {A : Finset (Fin n → ℝ)}
    {c : A → ℝ} (hc : ∀ a : A, c a < 0) :
    c ∈ positiveDiscriminantComplement A := by
  rw [← neg_mem_positiveDiscriminantComplement_iff]
  exact mem_positiveDiscriminantComplement_of_pos fun a ↦ neg_pos.mpr (hc a)

/-- Unconditional chamber base case 1: for any finite support `A` and any two strictly positive
coefficient vectors `c, c' : A → ℝ`, `positiveZeroLocus A c` and `positiveZeroLocus A c'` are
homeomorphic. -/
theorem positiveZeroLocus_homeomorph_of_pos {n : ℕ} {A : Finset (Fin n → ℝ)}
    {c c' : A → ℝ} (hc : ∀ a : A, 0 < c a) (hc' : ∀ a : A, 0 < c' a) :
    Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A c') := by
  have heq : positiveZeroLocus A c = positiveZeroLocus A c' := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · ext x
      simp
    · rw [positiveZeroLocus_eq_empty_of_pos hA hc, positiveZeroLocus_eq_empty_of_pos hA hc']
  exact ⟨heq ▸ Homeomorph.refl _⟩

/-! ### 6. Unconditional chamber base case 2: opposite-sign 1D binomial `{0, 1}` -/

/-- Univariate binomial support `{0, 1} ⊆ Fin 1 → ℝ`. -/
noncomputable def binomialSupport1D : Finset (Fin 1 → ℝ) := {0, 1}

/-- The constant-term exponent `0` in `binomialSupport1D`. -/
noncomputable def binZero1D : binomialSupport1D :=
  ⟨0, by simp [binomialSupport1D]⟩

/-- The linear-term exponent `1` in `binomialSupport1D`. -/
noncomputable def binOne1D : binomialSupport1D :=
  ⟨1, by simp [binomialSupport1D]⟩

private lemma subtype_ne_of_apply_ne {n : ℕ} {A : Finset (Fin n → ℝ)} {x y : A} (i : Fin n)
    (h : x.val i ≠ y.val i) : x ≠ y :=
  fun e ↦ h (congrFun (congrArg Subtype.val e) i)

private lemma univ_binomialSupport1D :
    (Finset.univ : Finset binomialSupport1D) = {binZero1D, binOne1D} := by
  ext a
  rcases a with ⟨v, hv⟩
  simp only [binomialSupport1D, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [binZero1D, binOne1D]

/-- Sum expansion over `binomialSupport1D = {0, 1}`. -/
theorem sum_binomialSupport1D (f : binomialSupport1D → ℝ) :
    (∑ a : binomialSupport1D, f a) = f binZero1D + f binOne1D := by
  rw [univ_binomialSupport1D,
    Finset.sum_pair (subtype_ne_of_apply_ne 0 (by norm_num [binZero1D, binOne1D]))]

/-- Evaluation of a univariate binomial signomial `c(0) + c(1) * x_0` on `posOrthant 1`. -/
theorem signomialEval_binomialSupport1D (c : binomialSupport1D → ℝ) (x : Fin 1 → ℝ) :
    signomialEval binomialSupport1D c x = c binZero1D + c binOne1D * x 0 := by
  rw [signomialEval_def, sum_binomialSupport1D]
  simp [binZero1D, binOne1D, monomialRpow]

/-- Every opposite-sign coefficient vector `c(0) > 0`, `c(1) < 0` on `binomialSupport1D` belongs to
`positiveDiscriminantComplement binomialSupport1D`. -/
theorem mem_positiveDiscriminantComplement_binomialSupport1D {c : binomialSupport1D → ℝ}
    (hc₀ : 0 < c binZero1D) (hc₁ : c binOne1D < 0) :
    c ∈ positiveDiscriminantComplement binomialSupport1D := by
  refine ⟨fun a ↦ ?_, fun hmem ↦ ?_⟩
  · have hmemA : a ∈ ({binZero1D, binOne1D} : Finset binomialSupport1D) := by
      rw [← univ_binomialSupport1D]
      exact Finset.mem_univ a
    rcases Finset.mem_insert.mp hmemA with rfl | ha
    · exact hc₀.ne'
    · rw [Finset.mem_singleton.mp ha]
      exact hc₁.ne
  · obtain ⟨Γ, hΓ, hne, _, x, hxpos, hxzero, hxderiv⟩ :=
      mem_positiveADiscriminantUnion_iff.mp hmem
    have hx0 : 0 < x 0 := hxpos 0
    obtain ⟨a, haA, haΓ⟩ := exists_mem_of_isExposed_convexHull hΓ hne
    simp only [binomialSupport1D, Finset.mem_insert, Finset.mem_singleton] at haA
    have hd0 := hxderiv 0
    rw [sum_binomialSupport1D] at hd0
    rw [signomialEval_binomialSupport1D] at hxzero
    have hm0 : monomialRpow binZero1D.val x = 1 := by simp [binZero1D, monomialRpow]
    have hm1 : monomialRpow binOne1D.val x = x 0 := by simp [binOne1D, monomialRpow]
    have hb0 : binZero1D.val 0 = 0 := rfl
    have hb1 : binOne1D.val 0 = 1 := rfl
    rw [hm0, hm1, hb0, hb1] at hd0
    by_cases h0 : (0 : Fin 1 → ℝ) ∈ Γ <;> by_cases h1 : (1 : Fin 1 → ℝ) ∈ Γ
    · rw [signomialTruncCoeff_of_mem c (a := binZero1D) h0,
        signomialTruncCoeff_of_mem c (a := binOne1D) h1] at hd0
      nlinarith
    · rw [signomialTruncCoeff_of_mem c (a := binZero1D) h0,
        signomialTruncCoeff_of_notMem c (a := binOne1D) h1] at hxzero
      linarith
    · rw [signomialTruncCoeff_of_notMem c (a := binZero1D) h0,
        signomialTruncCoeff_of_mem c (a := binOne1D) h1] at hxzero
      nlinarith
    · rcases haA with rfl | rfl
      · exact h0 haΓ
      · exact h1 haΓ

/-- For `c(0) > 0` and `c(1) < 0`, the positive zero locus on `binomialSupport1D` is the singleton
`{fun _ ↦ -c(0) / c(1)}`. -/
theorem positiveZeroLocus_binomialSupport1D_eq_singleton {c : binomialSupport1D → ℝ}
    (hc₀ : 0 < c binZero1D) (hc₁ : c binOne1D < 0) :
    positiveZeroLocus binomialSupport1D c = {fun _ ↦ -c binZero1D / c binOne1D} := by
  have hroot_pos : 0 < -c binZero1D / c binOne1D :=
    div_pos_of_neg_of_neg (neg_neg_of_pos hc₀) hc₁
  ext x
  simp only [mem_positiveZeroLocus_iff, signomialEval_binomialSupport1D, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hsum⟩
    ext i
    rw [Subsingleton.elim i 0]
    exact (eq_div_iff hc₁.ne).mpr (by linarith)
  · rintro rfl
    refine ⟨fun _ ↦ hroot_pos, ?_⟩
    have hcancel : c binOne1D * (-c binZero1D / c binOne1D) = -c binZero1D :=
      mul_div_cancel₀ (-c binZero1D) hc₁.ne
    linarith

private def homeomorphSingleton {X : Type*} [TopologicalSpace X] (x y : X) :
    ({x} : Set X) ≃ₜ ({y} : Set X) where
  toFun := fun _ ↦ ⟨y, rfl⟩
  invFun := fun _ ↦ ⟨x, rfl⟩
  left_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hz).symm
  right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hz).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Unconditional chamber base case 2: any two opposite-sign univariate binomials (`c(0) > 0`,
`c(1) < 0`) have homeomorphic singleton positive zero loci. -/
theorem positiveZeroLocus_binomialSupport1D_homeomorph {c c' : binomialSupport1D → ℝ}
    (hc₀ : 0 < c binZero1D) (hc₁ : c binOne1D < 0)
    (hc'₀ : 0 < c' binZero1D) (hc'₁ : c' binOne1D < 0) :
    Nonempty
      (positiveZeroLocus binomialSupport1D c ≃ₜ positiveZeroLocus binomialSupport1D c') := by
  rw [positiveZeroLocus_binomialSupport1D_eq_singleton hc₀ hc₁,
    positiveZeroLocus_binomialSupport1D_eq_singleton hc'₀ hc'₁]
  exact ⟨homeomorphSingleton _ _⟩

/-! ### 7. Sharpness counterexample 1: crossing the discriminant wall in 1D quadratic `{0, 1, 2}` -/

/-- Univariate quadratic support `{0, 1, 2} ⊆ Fin 1 → ℝ`. -/
noncomputable def quadraticSupport1D : Finset (Fin 1 → ℝ) := {0, 1, 2}

/-- Exponent `0` in `quadraticSupport1D`. -/
noncomputable def quadZero1D : quadraticSupport1D :=
  ⟨0, by simp [quadraticSupport1D]⟩

/-- Exponent `1` in `quadraticSupport1D`. -/
noncomputable def quadOne1D : quadraticSupport1D :=
  ⟨1, by simp [quadraticSupport1D]⟩

/-- Exponent `2` in `quadraticSupport1D`. -/
noncomputable def quadTwo1D : quadraticSupport1D :=
  ⟨2, by simp [quadraticSupport1D]⟩

private lemma univ_quadraticSupport1D :
    (Finset.univ : Finset quadraticSupport1D) = {quadZero1D, quadOne1D, quadTwo1D} := by
  ext a
  rcases a with ⟨v, hv⟩
  simp only [quadraticSupport1D, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [quadZero1D, quadOne1D, quadTwo1D]

/-- Sum expansion over `quadraticSupport1D = {0, 1, 2}`. -/
theorem sum_quadraticSupport1D (f : quadraticSupport1D → ℝ) :
    (∑ a : quadraticSupport1D, f a) = f quadZero1D + f quadOne1D + f quadTwo1D := by
  have h01 : quadZero1D ≠ quadOne1D :=
    subtype_ne_of_apply_ne 0 (by norm_num [quadZero1D, quadOne1D])
  have h02 : quadZero1D ≠ quadTwo1D :=
    subtype_ne_of_apply_ne 0 (by norm_num [quadZero1D, quadTwo1D])
  have h12 : quadOne1D ≠ quadTwo1D := subtype_ne_of_apply_ne 0 (by norm_num [quadOne1D, quadTwo1D])
  rw [univ_quadraticSupport1D, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  ring

/-- One-parameter family `c(s) = (1, -s, 1)` on `quadraticSupport1D`, representing
`1 - s x_0 + x_0^2`. -/
noncomputable def quadraticCoeff1D (s : ℝ) : quadraticSupport1D → ℝ :=
  fun a ↦ if a.val 0 = 1 then -s else 1

@[simp]
theorem quadraticCoeff1D_zero (s : ℝ) : quadraticCoeff1D s quadZero1D = 1 := by
  simp [quadraticCoeff1D, quadZero1D]

@[simp]
theorem quadraticCoeff1D_one (s : ℝ) : quadraticCoeff1D s quadOne1D = -s := by
  simp [quadraticCoeff1D, quadOne1D]

@[simp]
theorem quadraticCoeff1D_two (s : ℝ) : quadraticCoeff1D s quadTwo1D = 1 := by
  norm_num [quadraticCoeff1D, quadTwo1D]

/-- On `posOrthant 1`, `signomialEval quadraticSupport1D (quadraticCoeff1D s) x` equals
`1 - s * x 0 + (x 0) ^ 2`. -/
theorem signomialEval_quadraticCoeff1D (s : ℝ) {x : Fin 1 → ℝ} (_hx : x ∈ posOrthant 1) :
    signomialEval quadraticSupport1D (quadraticCoeff1D s) x = 1 - s * x 0 + (x 0) ^ 2 := by
  rw [signomialEval_def, sum_quadraticSupport1D, quadraticCoeff1D_zero, quadraticCoeff1D_one,
    quadraticCoeff1D_two]
  simp only [quadZero1D, quadOne1D, quadTwo1D, monomialRpow, Fin.prod_univ_one,
    Pi.ofNat_apply, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  ring

/-- For every `s > 0`, `quadraticCoeff1D s` lies in `nonzeroCoeffSpace quadraticSupport1D`. -/
theorem quadraticCoeff1D_mem_nonzeroCoeffSpace {s : ℝ} (hs : 0 < s) :
    quadraticCoeff1D s ∈ nonzeroCoeffSpace quadraticSupport1D := by
  intro a
  have hmem : a ∈ ({quadZero1D, quadOne1D, quadTwo1D} : Finset quadraticSupport1D) := by
    rw [← univ_quadraticSupport1D]
    exact Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> simp [hs.ne']

/-- Exact discriminant-wall characterization for `quadraticCoeff1D s` (`s > 0`):
`quadraticCoeff1D s ∈ positiveADiscriminantUnion quadraticSupport1D ↔ s = 2`. -/
theorem quadraticCoeff1D_mem_positiveADiscriminantUnion_iff {s : ℝ} (hs : 0 < s) :
    quadraticCoeff1D s ∈ positiveADiscriminantUnion quadraticSupport1D ↔ s = 2 := by
  constructor
  · intro hmem
    obtain ⟨Γ, hΓ, hne, _, x, hxpos, hxzero, hxderiv⟩ :=
      mem_positiveADiscriminantUnion_iff.mp hmem
    have hx0 : 0 < x 0 := hxpos 0
    obtain ⟨a, haA, haΓ⟩ := exists_mem_of_isExposed_convexHull hΓ hne
    simp only [quadraticSupport1D, Finset.mem_insert, Finset.mem_singleton] at haA
    have hd0 := hxderiv 0
    rw [signomialEval_def, sum_quadraticSupport1D] at hxzero
    rw [sum_quadraticSupport1D] at hd0
    have hm0 : monomialRpow quadZero1D.val x = 1 := by simp [quadZero1D, monomialRpow]
    have hm1 : monomialRpow quadOne1D.val x = x 0 := by simp [quadOne1D, monomialRpow]
    have hm2 : monomialRpow quadTwo1D.val x = (x 0) ^ 2 := by
      simp [quadTwo1D, monomialRpow]
    rw [hm0, hm1, hm2] at hxzero hd0
    have hq0 : quadZero1D.val 0 = 0 := rfl
    have hq1 : quadOne1D.val 0 = 1 := rfl
    have hq2 : quadTwo1D.val 0 = 2 := rfl
    rw [hq0, hq1, hq2] at hd0
    by_cases h0 : (0 : Fin 1 → ℝ) ∈ Γ <;> by_cases h1 : (1 : Fin 1 → ℝ) ∈ Γ <;>
      by_cases h2 : (2 : Fin 1 → ℝ) ∈ Γ
    · rw [signomialTruncCoeff_of_mem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_mem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_mem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_zero, quadraticCoeff1D_one, quadraticCoeff1D_two] at hxzero hd0
      have hsx : s * x 0 = 2 * (x 0) ^ 2 := by linarith
      have hxsq : (x 0) ^ 2 = 1 := by linarith
      have hx1 : x 0 = 1 := by nlinarith
      rw [hx1] at hsx
      linarith
    · rw [signomialTruncCoeff_of_mem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_mem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_notMem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_one] at hd0
      nlinarith
    · rw [signomialTruncCoeff_of_mem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_notMem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_mem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_zero, quadraticCoeff1D_two] at hxzero
      nlinarith
    · rw [signomialTruncCoeff_of_mem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_notMem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_notMem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_zero] at hxzero
      linarith
    · rw [signomialTruncCoeff_of_notMem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_mem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_mem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_one, quadraticCoeff1D_two] at hxzero hd0
      nlinarith
    · rw [signomialTruncCoeff_of_notMem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_mem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_notMem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_one] at hd0
      nlinarith
    · rw [signomialTruncCoeff_of_notMem _ (a := quadZero1D) h0,
        signomialTruncCoeff_of_notMem _ (a := quadOne1D) h1,
        signomialTruncCoeff_of_mem _ (a := quadTwo1D) h2,
        quadraticCoeff1D_two] at hxzero
      nlinarith
    · rcases haA with rfl | rfl | rfl
      · exact False.elim (h0 haΓ)
      · exact False.elim (h1 haΓ)
      · exact False.elim (h2 haΓ)
  · rintro rfl
    refine mem_positiveADiscriminantUnion_of_isPositiveSingularZero
      ⟨0, by simp [quadraticSupport1D]⟩ (quadraticCoeff1D_mem_nonzeroCoeffSpace (by norm_num))
      (x := 1) ⟨one_mem_posOrthant 1, ?_, ?_⟩
    · rw [signomialEval_quadraticCoeff1D 2 (one_mem_posOrthant 1)]
      norm_num
    · intro i
      rw [Subsingleton.elim i 0, sum_quadraticSupport1D, quadraticCoeff1D_zero,
        quadraticCoeff1D_one, quadraticCoeff1D_two]
      simp only [monomialRpow_one]
      change 1 * 0 * 1 + -2 * 1 * 1 + 1 * 2 * 1 = (0 : ℝ)
      norm_num

/-- Both `quadraticCoeff1D 1` and `quadraticCoeff1D 3` belong to
`positiveDiscriminantComplement quadraticSupport1D`. -/
theorem quadraticCoeff1D_one_and_three_mem_complement :
    quadraticCoeff1D 1 ∈ positiveDiscriminantComplement quadraticSupport1D ∧
      quadraticCoeff1D 3 ∈ positiveDiscriminantComplement quadraticSupport1D := by
  refine ⟨⟨quadraticCoeff1D_mem_nonzeroCoeffSpace (by norm_num), ?_⟩,
    ⟨quadraticCoeff1D_mem_nonzeroCoeffSpace (by norm_num), ?_⟩⟩
  · rw [quadraticCoeff1D_mem_positiveADiscriminantUnion_iff (by norm_num)]
    norm_num
  · rw [quadraticCoeff1D_mem_positiveADiscriminantUnion_iff (by norm_num)]
    norm_num

/-- At `s = 1`, `1 - x_0 + x_0^2 > 0` on `posOrthant 1`, so the positive zero locus is empty. -/
theorem positiveZeroLocus_quadraticCoeff1D_one :
    positiveZeroLocus quadraticSupport1D (quadraticCoeff1D 1) = ∅ := by
  ext x
  simp only [mem_positiveZeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  rw [signomialEval_quadraticCoeff1D 1 hx]
  nlinarith [sq_nonneg (x 0 - 1 / 2)]

/-- At `s = 3`, `1 - 3 x_0 + x_0^2` has two distinct positive zeros `(3 ± √5) / 2` in
`posOrthant 1`; in particular its positive zero locus is nonempty. -/
theorem positiveZeroLocus_quadraticCoeff1D_three_nonempty :
    (positiveZeroLocus quadraticSupport1D (quadraticCoeff1D 3)).Nonempty := by
  let r : ℝ := (3 + Real.sqrt 5) / 2
  have hrpos : 0 < r := by positivity
  refine ⟨fun _ ↦ r, fun _ ↦ hrpos, ?_⟩
  rw [signomialEval_quadraticCoeff1D 3 (fun _ ↦ hrpos)]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [r]
  linarith [show ((3 + Real.sqrt 5) / 2) ^ 2 = (9 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

/-- Sharpness counterexample 1 (crossing the discriminant wall): `quadraticCoeff1D 1` and
`quadraticCoeff1D 3` lie in the same open sign orthant of `nonzeroCoeffSpace quadraticSupport1D`
and both belong to `positiveDiscriminantComplement quadraticSupport1D`, yet are separated by
`quadraticCoeff1D 2 ∈ positiveADiscriminantUnion quadraticSupport1D` and have non-homeomorphic
positive zero loci. -/
theorem not_nonempty_homeomorph_quadraticCoeff1D :
    ¬ Nonempty (positiveZeroLocus quadraticSupport1D (quadraticCoeff1D 1) ≃ₜ
      positiveZeroLocus quadraticSupport1D (quadraticCoeff1D 3)) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := positiveZeroLocus_quadraticCoeff1D_three_nonempty
  obtain ⟨y, hy⟩ := e.symm ⟨x, hx⟩
  rw [positiveZeroLocus_quadraticCoeff1D_one] at hy
  exact hy

/-! ### 8. Sharpness counterexample 2: necessity of proper face truncations in `ℝ^2` -/

/-- Planar support `{(0,0), (1,0), (2,0), (0,1)} ⊆ Fin 2 → ℝ` witnessing boundary escape along a
proper exposed face. -/
noncomputable def faceSharpnessSupport2D : Finset (Fin 2 → ℝ) :=
  {![0, 0], ![1, 0], ![2, 0], ![0, 1]}

/-- Point `(0, 0)` of `faceSharpnessSupport2D`. -/
noncomputable def facePt00 : faceSharpnessSupport2D :=
  ⟨![0, 0], by simp [faceSharpnessSupport2D]⟩

/-- Point `(1, 0)` of `faceSharpnessSupport2D`. -/
noncomputable def facePt10 : faceSharpnessSupport2D :=
  ⟨![1, 0], by simp [faceSharpnessSupport2D]⟩

/-- Point `(2, 0)` of `faceSharpnessSupport2D`. -/
noncomputable def facePt20 : faceSharpnessSupport2D :=
  ⟨![2, 0], by simp [faceSharpnessSupport2D]⟩

/-- Point `(0, 1)` of `faceSharpnessSupport2D`. -/
noncomputable def facePt01 : faceSharpnessSupport2D :=
  ⟨![0, 1], by simp [faceSharpnessSupport2D]⟩

private lemma univ_faceSharpnessSupport2D :
    (Finset.univ : Finset faceSharpnessSupport2D) =
      {facePt00, facePt10, facePt20, facePt01} := by
  ext a
  rcases a with ⟨v, hv⟩
  simp only [faceSharpnessSupport2D, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [facePt00, facePt10, facePt20, facePt01]

/-- Sum expansion over `faceSharpnessSupport2D`. -/
theorem sum_faceSharpnessSupport2D (f : faceSharpnessSupport2D → ℝ) :
    (∑ a : faceSharpnessSupport2D, f a) =
      f facePt00 + f facePt10 + f facePt20 + f facePt01 := by
  have h01 : facePt00 ≠ facePt10 := subtype_ne_of_apply_ne 0 (by norm_num [facePt00, facePt10])
  have h02 : facePt00 ≠ facePt20 := subtype_ne_of_apply_ne 0 (by norm_num [facePt00, facePt20])
  have h03 : facePt00 ≠ facePt01 := subtype_ne_of_apply_ne 1 (by norm_num [facePt00, facePt01])
  have h12 : facePt10 ≠ facePt20 := subtype_ne_of_apply_ne 0 (by norm_num [facePt10, facePt20])
  have h13 : facePt10 ≠ facePt01 := subtype_ne_of_apply_ne 0 (by norm_num [facePt10, facePt01])
  have h23 : facePt20 ≠ facePt01 := subtype_ne_of_apply_ne 0 (by norm_num [facePt20, facePt01])
  rw [univ_faceSharpnessSupport2D,
    Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23]
  ring

/-- Planar one-parameter coefficient family `c(s) = (1, -s, 1, 1)` on `faceSharpnessSupport2D`,
representing `h_s(x_0, x_1) = 1 - s x_0 + x_0^2 + x_1`. -/
noncomputable def faceSharpnessCoeff2D (s : ℝ) : faceSharpnessSupport2D → ℝ :=
  fun a ↦ if a.val 1 = 1 then 1 else if a.val 0 = 1 then -s else 1

@[simp]
theorem faceSharpnessCoeff2D_pt00 (s : ℝ) : faceSharpnessCoeff2D s facePt00 = 1 := by
  simp [faceSharpnessCoeff2D, facePt00]

@[simp]
theorem faceSharpnessCoeff2D_pt10 (s : ℝ) : faceSharpnessCoeff2D s facePt10 = -s := by
  simp [faceSharpnessCoeff2D, facePt10]

@[simp]
theorem faceSharpnessCoeff2D_pt20 (s : ℝ) : faceSharpnessCoeff2D s facePt20 = 1 := by
  norm_num [faceSharpnessCoeff2D, facePt20]

@[simp]
theorem faceSharpnessCoeff2D_pt01 (s : ℝ) : faceSharpnessCoeff2D s facePt01 = 1 := by
  simp [faceSharpnessCoeff2D, facePt01]

/-- Evaluation of `faceSharpnessCoeff2D s` on `posOrthant 2` equals
`1 - s * x 0 + (x 0)^2 + x 1`. -/
theorem signomialEval_faceSharpnessCoeff2D (s : ℝ) {x : Fin 2 → ℝ} (_hx : x ∈ posOrthant 2) :
    signomialEval faceSharpnessSupport2D (faceSharpnessCoeff2D s) x =
      1 - s * x 0 + (x 0) ^ 2 + x 1 := by
  rw [signomialEval_def, sum_faceSharpnessSupport2D, faceSharpnessCoeff2D_pt00,
    faceSharpnessCoeff2D_pt10, faceSharpnessCoeff2D_pt20, faceSharpnessCoeff2D_pt01]
  simp only [facePt00, facePt10, facePt20, facePt01, monomialRpow, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  ring

/-- Continuity of the path `s ↦ faceSharpnessCoeff2D s`. -/
theorem continuous_faceSharpnessCoeff2D : Continuous faceSharpnessCoeff2D := by
  refine continuous_pi fun a ↦ ?_
  dsimp [faceSharpnessCoeff2D]
  split_ifs
  · exact continuous_const
  · exact continuous_neg
  · exact continuous_const

/-- For every `s > 0`, `faceSharpnessCoeff2D s` belongs to
`nonzeroCoeffSpace faceSharpnessSupport2D`. -/
theorem faceSharpnessCoeff2D_mem_nonzeroCoeffSpace {s : ℝ} (hs : 0 < s) :
    faceSharpnessCoeff2D s ∈ nonzeroCoeffSpace faceSharpnessSupport2D := by
  intro a
  have hmem : a ∈ ({facePt00, facePt10, facePt20, facePt01} : Finset faceSharpnessSupport2D) := by
    rw [← univ_faceSharpnessSupport2D]
    exact Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simp [hs.ne']

/-- For EVERY real parameter `s : ℝ`, the untruncated signomial `faceSharpnessCoeff2D s` has NO
interior positive singular zero (`x_1 ∂_{x_1} h_s = x_1 > 0` on `posOrthant 2`). -/
theorem not_exists_isPositiveSingularZero_faceSharpnessCoeff2D (s : ℝ) :
    ¬ ∃ x : Fin 2 → ℝ,
      IsPositiveSingularZero faceSharpnessSupport2D (faceSharpnessCoeff2D s) x := by
  rintro ⟨x, hxpos, _, hxderiv⟩
  have hd1 := hxderiv 1
  rw [sum_faceSharpnessSupport2D, faceSharpnessCoeff2D_pt00, faceSharpnessCoeff2D_pt10,
    faceSharpnessCoeff2D_pt20, faceSharpnessCoeff2D_pt01] at hd1
  simp only [facePt00, facePt10, facePt20, facePt01, monomialRpow, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one] at hd1
  linarith [hxpos 1]

/-- At `s = 1`, `positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 1) = ∅`. -/
theorem positiveZeroLocus_faceSharpnessCoeff2D_one :
    positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 1) = ∅ := by
  ext x
  simp only [mem_positiveZeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  rw [signomialEval_faceSharpnessCoeff2D 1 hx]
  nlinarith [sq_nonneg (x 0 - 1 / 2), hx 1]

/-- At `s = 3`, `1 ∈ positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 3)`. -/
theorem positiveZeroLocus_faceSharpnessCoeff2D_three_nonempty :
    (positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 3)).Nonempty := by
  refine ⟨1, one_mem_posOrthant 2, ?_⟩
  rw [signomialEval_faceSharpnessCoeff2D 3 (one_mem_posOrthant 2)]
  norm_num

/-- The proper bottom exposed face `Γ = {y ∈ conv(faceSharpnessSupport2D) | y_1 = 0}` exposed by
`-proj_1`. -/
noncomputable def faceSharpnessBottomFace : Set (Fin 2 → ℝ) :=
  (-ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).toExposed
    (convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)))

/-- `faceSharpnessBottomFace` is a nonempty proper exposed face of `convexHull ℝ A`, and at `s = 2`
the truncated signomial has positive singular zero `1 = (1, 1) ∈ posOrthant 2`, placing
`faceSharpnessCoeff2D 2` in `positiveADiscriminantUnion faceSharpnessSupport2D`. -/
theorem faceSharpnessCoeff2D_two_mem_positiveADiscriminantUnion :
    IsExposed ℝ (convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)))
        faceSharpnessBottomFace ∧
      faceSharpnessBottomFace.Nonempty ∧
      faceSharpnessBottomFace ≠ convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)) ∧
      faceSharpnessCoeff2D 2 ∈
        truncatedSingularDiscriminant faceSharpnessSupport2D faceSharpnessBottomFace ∧
      faceSharpnessCoeff2D 2 ∈ positiveADiscriminantUnion faceSharpnessSupport2D := by
  have hExp : IsExposed ℝ (convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)))
      faceSharpnessBottomFace := ContinuousLinearMap.toExposed.isExposed
  have hconv_nonneg : Convex ℝ {y : Fin 2 → ℝ | 0 ≤ y 1} :=
    fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hy1_nonneg : ∀ y ∈ convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)), 0 ≤ y 1 := by
    refine convexHull_min ?_ hconv_nonneg
    intro a ha
    simp only [Finset.mem_coe, faceSharpnessSupport2D, Finset.mem_insert,
      Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  have hmem_iff : ∀ v ∈ faceSharpnessSupport2D,
      v ∈ faceSharpnessBottomFace ↔ v 1 = 0 := by
    intro v hv
    have hvP : v ∈ convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)) :=
      subset_convexHull ℝ _ hv
    have h00P : (![0, 0] : Fin 2 → ℝ) ∈
        convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)) :=
      subset_convexHull ℝ _ (by simp [faceSharpnessSupport2D])
    constructor
    · intro hvF
      have hle0 : (0 : ℝ) ≤ -v 1 := by simpa using hvF.2 ![0, 0] h00P
      linarith [hy1_nonneg v hvP]
    · intro hv0
      refine ⟨hvP, fun y hy ↦ ?_⟩
      simp only [neg_apply, ContinuousLinearMap.proj_apply, hv0, neg_zero, neg_nonpos]
      exact hy1_nonneg y hy
  have h00F : facePt00.val ∈ faceSharpnessBottomFace :=
    (hmem_iff ![0, 0] (by simp [faceSharpnessSupport2D])).mpr rfl
  have h10F : facePt10.val ∈ faceSharpnessBottomFace :=
    (hmem_iff ![1, 0] (by simp [faceSharpnessSupport2D])).mpr rfl
  have h20F : facePt20.val ∈ faceSharpnessBottomFace :=
    (hmem_iff ![2, 0] (by simp [faceSharpnessSupport2D])).mpr rfl
  have h01notF : facePt01.val ∉ faceSharpnessBottomFace := by
    change (![0, 1] : Fin 2 → ℝ) ∉ faceSharpnessBottomFace
    rw [hmem_iff ![0, 1] (by simp [faceSharpnessSupport2D])]
    norm_num
  have hproper : faceSharpnessBottomFace ≠
      convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)) := by
    intro heq
    have h01mem : facePt01.val ∈ faceSharpnessBottomFace :=
      heq ▸ subset_convexHull ℝ (faceSharpnessSupport2D : Set (Fin 2 → ℝ)) facePt01.property
    exact h01notF h01mem
  have htrunc : faceSharpnessCoeff2D 2 ∈
      truncatedSingularDiscriminant faceSharpnessSupport2D faceSharpnessBottomFace := by
    refine ⟨faceSharpnessCoeff2D_mem_nonzeroCoeffSpace (by norm_num), 1, one_mem_posOrthant 2,
      ?_, ?_⟩
    · rw [signomialEval_def, sum_faceSharpnessSupport2D,
        signomialTruncCoeff_of_mem _ h00F, signomialTruncCoeff_of_mem _ h10F,
        signomialTruncCoeff_of_mem _ h20F, signomialTruncCoeff_of_notMem _ h01notF,
        faceSharpnessCoeff2D_pt00, faceSharpnessCoeff2D_pt10, faceSharpnessCoeff2D_pt20]
      simp only [monomialRpow_one]
      norm_num
    · intro i
      rw [sum_faceSharpnessSupport2D,
        signomialTruncCoeff_of_mem _ h00F, signomialTruncCoeff_of_mem _ h10F,
        signomialTruncCoeff_of_mem _ h20F, signomialTruncCoeff_of_notMem _ h01notF,
        faceSharpnessCoeff2D_pt00, faceSharpnessCoeff2D_pt10, faceSharpnessCoeff2D_pt20]
      simp only [monomialRpow_one]
      fin_cases i
      · change 1 * 0 * 1 + -2 * 1 * 1 + 1 * 2 * 1 + 0 * 0 * 1 = (0 : ℝ)
        norm_num
      · change 1 * 0 * 1 + -2 * 0 * 1 + 1 * 0 * 1 + 0 * 1 * 1 = (0 : ℝ)
        norm_num
  exact ⟨hExp, ⟨![0, 0], h00F⟩, hproper, htrunc,
    mem_positiveADiscriminantUnion_iff.mpr ⟨faceSharpnessBottomFace, hExp, ⟨![0, 0], h00F⟩, htrunc⟩⟩

/-- **Sharpness counterexample 2 (necessity of proper face truncations)**: the continuous image of
`(0, ∞)` under `faceSharpnessCoeff2D` is a preconnected subset of `nonzeroCoeffSpace` on which NO
signomial has an interior positive singular zero, yet `faceSharpnessCoeff2D 1` and
`faceSharpnessCoeff2D 3` have non-homeomorphic positive zero loci (detected by the proper exposed
face truncation at `s = 2`). -/
theorem faceSharpnessCoeff2D_sharpness :
    let U := faceSharpnessCoeff2D '' Set.Ioi (0 : ℝ)
    IsPreconnected U ∧
      U ⊆ {c ∈ nonzeroCoeffSpace faceSharpnessSupport2D |
        ¬ ∃ x, IsPositiveSingularZero faceSharpnessSupport2D c x} ∧
      faceSharpnessCoeff2D 1 ∈ U ∧
      faceSharpnessCoeff2D 3 ∈ U ∧
      ¬ Nonempty
        (positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 1) ≃ₜ
          positiveZeroLocus faceSharpnessSupport2D (faceSharpnessCoeff2D 3)) := by
  refine ⟨(convex_Ioi (0 : ℝ)).isPreconnected.image _ continuous_faceSharpnessCoeff2D.continuousOn,
    ?_, ⟨1, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨faceSharpnessCoeff2D_mem_nonzeroCoeffSpace hs,
      not_exists_isPositiveSingularZero_faceSharpnessCoeff2D s⟩
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := positiveZeroLocus_faceSharpnessCoeff2D_three_nonempty
    obtain ⟨y, hy⟩ := e.symm ⟨x, hx⟩
    rw [positiveZeroLocus_faceSharpnessCoeff2D_one] at hy
    exact hy

end Signomial
