module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Entire $\varphi$-Function Power Series, Matrix API, and Exact Duhamel Equivalence

Unified entire $\varphi$-function power series theory over arbitrary topological and Banach
algebras (covering $\mathbb{R}$, $\mathbb{C}$, bounded operator algebras $X \to_L X$, and square
matrices $\mathrm{Matrix}\,\iota\,\iota\,R$ without exposing matrix norm instances in public
signatures), bridged to the Layer 3 $C_0$-semigroup operator
`TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator`, together with the exact two-way
Duhamel variation-of-constants equivalence and polynomial-forcing response formulas for matrix
semilinear ODEs $u'(t) = L u(t) + N(t, u(t))$.

## Main declarations

- `NumericalAnalysis.phiSeries`, `NumericalAnalysis.phiSeries_def`,
  `NumericalAnalysis.phiSeries_eq_tsum`, `NumericalAnalysis.phiSeries_zero`,
  `NumericalAnalysis.phiSeries_apply_zero`, `NumericalAnalysis.phiSeries_apply_zero_of_algebra`,
  `NumericalAnalysis.phiSeries_apply_zero_field`: entire $\varphi$-series
  $\varphi_j(a) = \sum_{k=0}^\infty \frac{1}{(k + j)!} a^k$, $\varphi_0(a) = \exp(a)$, and
  zero-argument evaluations.
- `NumericalAnalysis.norm_summable_phiSeries_term`, `NumericalAnalysis.summable_phiSeries_term`,
  `NumericalAnalysis.hasSum_phiSeries`, `NumericalAnalysis.commute_phiSeries`,
  `NumericalAnalysis.commute_phiSeries_self`, `NumericalAnalysis.mul_phiSeries_succ`,
  `NumericalAnalysis.phiSeries_succ_mul`, `NumericalAnalysis.phiSeries_succ_eq_inv_mul`,
  `NumericalAnalysis.phiSeries_succ_eq_mul_inv`, `NumericalAnalysis.phiSeries_succ_eq_div`:
  summability, commutation, invertibility-free recurrence, and unit/field quotient formulas.
- `NumericalAnalysis.phiSeries_succ_eq_integral`,
  `NumericalAnalysis.phiSeries_succ_eq_integral_sub`,
  `NumericalAnalysis.phiSeries_succ_apply_eq_integral`,
  `NumericalAnalysis.ofBounded_phiOperator_eq_phiSeries`: Bochner integral representations in real
  Banach algebras and exact bridge to `(ofBounded A).phiOperator j h` for $h \ge 0$.
- `NumericalAnalysis.summable_matrix_phiSeries_term`,
  `NumericalAnalysis.hasSum_matrix_phiSeries`, `NumericalAnalysis.matrix_phiSeries_zero`,
  `NumericalAnalysis.matrix_phiSeries_apply_zero`, `NumericalAnalysis.matrix_phiSeries_smul_zero`,
  `NumericalAnalysis.matrix_mul_phiSeries_succ`, `NumericalAnalysis.matrix_phiSeries_succ_mul`,
  `NumericalAnalysis.matrix_commute_phiSeries`, `NumericalAnalysis.matrix_phiSeries_entry_hasSum`,
  `NumericalAnalysis.matrix_phiSeries_mulVec_hasSum`,
  `NumericalAnalysis.matrix_phiSeries_succ_mulVec_eq_integral`,
  `NumericalAnalysis.matrix_phiSeries_succ_mulVec_eq_integral_sub`: norm-instance-free matrix
  $\varphi$-function API over the entrywise product topology.
- `NumericalAnalysis.IsSemilinearMatrixODESolution`,
  `NumericalAnalysis.isSemilinearMatrixODESolution_def`,
  `NumericalAnalysis.isSemilinearMatrixODESolution_iff`,
  `NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel`,
  `NumericalAnalysis.duhamelMonomialIntegral_eq`, `NumericalAnalysis.duhamelPolyForcing_eq`,
  `NumericalAnalysis.exists_phiSeries_ne_zero`,
  `NumericalAnalysis.exists_isSemilinearMatrixODESolution`,
  `NumericalAnalysis.exists_not_isSemilinearMatrixODESolution`: matrix semilinear ODE predicate,
  full `iff` Duhamel characterization, polynomial-forcing response, and nontrivial witnesses.

## References

* Gang Wu, Lu Zhang, Ting-ting Xu, *A framework of the harmonic Arnoldi method for evaluating
  $φ$-functions with applications to exponential integrators*, arXiv:1409.0349 (2014) (source
  licensed under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Matrix Topology

namespace NumericalAnalysis

/-! ### Unified Banach-Algebraic $\varphi$-Function Power Series -/

section Topological

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]

/-- Entire $\varphi$-function power series
$\varphi_j(a) = \sum_{k=0}^\infty \frac{1}{(k + j)!} a^k$ in a topological ring `𝔸`.
Following `NormedSpace.exp`, when `𝔸` carries a `ℚ`-algebra structure the series is summed using
the unique `ℚ`-algebra action; otherwise `phiSeries 0 a = 1` and `phiSeries (j + 1) a = 0`. -/
@[no_expose]
noncomputable def phiSeries (j : ℕ) (a : 𝔸) : 𝔸 := by
  classical
  exact if h : Nonempty (Algebra ℚ 𝔸) then
    let _ := h.some
    ∑' k : ℕ, (((k + j).factorial : ℚ)⁻¹) • a ^ k
  else if j = 0 then 1 else 0

/-- Power-series representation of `phiSeries` over any characteristic-zero field `𝕂` acting on
`𝔸`. -/
theorem phiSeries_eq_tsum (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] [Algebra 𝕂 𝔸]
    (j : ℕ) (a : 𝔸) :
    phiSeries j a = ∑' k : ℕ, (((k + j).factorial : 𝕂)⁻¹) • a ^ k := by
  unfold phiSeries
  have hne : Nonempty (Algebra ℚ 𝔸) := ⟨RestrictScalars.algebra ℚ 𝕂 𝔸⟩
  rw [dite_eq_left hne]
  let _ : Algebra ℚ 𝔸 := hne.some
  exact tsum_congr fun k ↦ (inv_natCast_smul_eq 𝕂 ℚ ((k + j).factorial) (a ^ k)).symm

/-- Definitional power-series formula for `phiSeries` over a `ℚ`-algebra `𝔸`. -/
theorem phiSeries_def [Algebra ℚ 𝔸] (j : ℕ) (a : 𝔸) :
    phiSeries j a = ∑' k : ℕ, (((k + j).factorial : ℚ)⁻¹) • a ^ k :=
  phiSeries_eq_tsum ℚ j a

/-- The zeroth $\varphi$-series agrees identically with the exponential map:
$\varphi_0(a) = \exp(a)$. -/
@[simp, grind =]
theorem phiSeries_zero [IsTopologicalRing 𝔸] (a : 𝔸) : phiSeries 0 a = NormedSpace.exp a := by
  obtain h | ⟨⟨_⟩⟩ := isEmpty_or_nonempty (Algebra ℚ 𝔸)
  · unfold phiSeries
    rw [dite_eq_right (not_nonempty_iff.mpr h), ite_eq_left rfl,
      NormedSpace.exp_of_isEmpty_algebra_rat]
  · rw [phiSeries_def, NormedSpace.exp_eq_tsum_rat]; simp

/-- Evaluation of `phiSeries` at $0$ over any characteristic-zero field `𝕂` acting on `𝔸`:
$\varphi_j(0) = \frac{1}{j!} \cdot 1$. -/
theorem phiSeries_apply_zero_of_algebra (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂] [Algebra 𝕂 𝔸]
    (j : ℕ) : phiSeries j (0 : 𝔸) = (((j.factorial : 𝕂)⁻¹)) • (1 : 𝔸) := by
  rw [phiSeries_eq_tsum 𝕂, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, smul_zero]

/-- Evaluation of `phiSeries` at $0$ in any topological `ℚ`-algebra:
$\varphi_j(0) = \frac{1}{j!} \cdot 1$. -/
@[simp, grind =]
theorem phiSeries_apply_zero [Algebra ℚ 𝔸] (j : ℕ) :
    phiSeries j (0 : 𝔸) = (((j.factorial : ℚ)⁻¹)) • (1 : 𝔸) :=
  phiSeries_apply_zero_of_algebra ℚ j

/-- Commutation preservation: if $a$ commutes with $b$ in a Hausdorff topological ring, then
$\varphi_j(a)$ commutes with $b$. -/
theorem commute_phiSeries [IsTopologicalRing 𝔸] [T2Space 𝔸] (j : ℕ) {a b : 𝔸}
    (h : Commute a b) : Commute (phiSeries j a) b := by
  obtain hempty | ⟨⟨_⟩⟩ := isEmpty_or_nonempty (Algebra ℚ 𝔸)
  · unfold phiSeries
    rw [dite_eq_right (not_nonempty_iff.mpr hempty)]
    split_ifs
    · exact Commute.one_left b
    · exact Commute.zero_left b
  · rw [phiSeries_def]
    exact Commute.tsum_left b fun k ↦ (h.pow_left k).smul_left _

/-- Every element $a$ of a Hausdorff topological ring commutes with $\varphi_j(a)$. -/
theorem commute_phiSeries_self [IsTopologicalRing 𝔸] [T2Space 𝔸] (j : ℕ) (a : 𝔸) :
    Commute (phiSeries j a) a :=
  commute_phiSeries j (Commute.refl a)

/-- Non-vanishing witness on any nontrivial topological `ℚ`-algebra: for every $j \in \mathbb{N}$,
there exists $a \in \mathbb{A}$ with $\varphi_j(a) \ne 0$. -/
theorem exists_phiSeries_ne_zero [Algebra ℚ 𝔸] [Nontrivial 𝔸] (j : ℕ) :
    ∃ a : 𝔸, phiSeries j a ≠ 0 := by
  refine ⟨0, ?_⟩
  rw [phiSeries_apply_zero, ← Algebra.algebraMap_eq_smul_one]
  exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap ℚ 𝔸))
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)))

end Topological

section FieldEval

/-- Scalar specialization of `phiSeries_apply_zero` in any topological field of characteristic
zero: $\varphi_j(0) = (j!)^{-1}$. -/
theorem phiSeries_apply_zero_field {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜]
    (j : ℕ) : phiSeries j (0 : 𝕜) = (j.factorial : 𝕜)⁻¹ := by
  rw [phiSeries_apply_zero_of_algebra 𝕜, smul_eq_mul, mul_one]

end FieldEval

section NormedRat

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- Absolute summability of the defining series of `phiSeries j a` in any normed `ℚ`-algebra. -/
theorem norm_summable_phiSeries_term (j : ℕ) (a : 𝔸) :
    Summable fun k : ℕ ↦ ‖(((k + j).factorial : ℚ)⁻¹) • a ^ k‖ := by
  refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) a).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_inv, norm_inv, ← Rat.norm_cast_real, ← Rat.norm_cast_real, Rat.cast_natCast,
    Rat.cast_natCast, Real.norm_natCast, Real.norm_natCast]
  exact inv_anti₀ (Nat.cast_pos.mpr k.factorial_pos)
    (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k j))

variable [CompleteSpace 𝔸]

/-- Summability of the defining series of `phiSeries j a` in any complete normed `ℚ`-algebra. -/
theorem summable_phiSeries_term (j : ℕ) (a : 𝔸) :
    Summable fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • a ^ k :=
  (norm_summable_phiSeries_term j a).of_norm

/-- The defining series of `phiSeries j a` has sum `phiSeries j a` in any complete normed
`ℚ`-algebra. -/
theorem hasSum_phiSeries (j : ℕ) (a : 𝔸) :
    HasSum (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • a ^ k) (phiSeries j a) := by
  rw [phiSeries_def]; exact (summable_phiSeries_term j a).hasSum

/-- Invertibility-free left algebraic recurrence for $\varphi$-functions:
$a \varphi_{j+1}(a) = \varphi_j(a) - \frac{1}{j!} \cdot 1$. -/
theorem mul_phiSeries_succ (j : ℕ) (a : 𝔸) :
    a * phiSeries (j + 1) a = phiSeries j a - (((j.factorial : ℚ)⁻¹)) • (1 : 𝔸) := by
  rw [phiSeries_def, phiSeries_def, ← (summable_phiSeries_term (j + 1) a).tsum_mul_left,
    (summable_phiSeries_term j a).tsum_eq_zero_add]
  simp only [zero_add, pow_zero, add_sub_cancel_left]
  refine tsum_congr fun k ↦ ?_
  rw [Algebra.mul_smul_comm, ← pow_succ', show k + 1 + j = k + (j + 1) by omega]

/-- Invertibility-free right algebraic recurrence for $\varphi$-functions:
$\varphi_{j+1}(a) a = \varphi_j(a) - \frac{1}{j!} \cdot 1$. -/
theorem phiSeries_succ_mul (j : ℕ) (a : 𝔸) :
    phiSeries (j + 1) a * a = phiSeries j a - (((j.factorial : ℚ)⁻¹)) • (1 : 𝔸) := by
  rw [(commute_phiSeries_self (j + 1) a).eq, mul_phiSeries_succ]

/-- Left-quotient recurrence for a unit $a \in \mathbb{A}^\times$:
$\varphi_{j+1}(a) = a^{-1} \left(\varphi_j(a) - \frac{1}{j!} \cdot 1\right)$. -/
theorem phiSeries_succ_eq_inv_mul (j : ℕ) (a : 𝔸ˣ) :
    phiSeries (j + 1) (a : 𝔸) =
      ((a⁻¹ : 𝔸ˣ) : 𝔸) * (phiSeries j (a : 𝔸) - (((j.factorial : ℚ)⁻¹)) • (1 : 𝔸)) := by
  rw [← mul_phiSeries_succ j (a : 𝔸), ← mul_assoc, Units.inv_mul, one_mul]

/-- Right-quotient recurrence for a unit $a \in \mathbb{A}^\times$:
$\varphi_{j+1}(a) = \left(\varphi_j(a) - \frac{1}{j!} \cdot 1\right) a^{-1}$. -/
theorem phiSeries_succ_eq_mul_inv (j : ℕ) (a : 𝔸ˣ) :
    phiSeries (j + 1) (a : 𝔸) =
      (phiSeries j (a : 𝔸) - (((j.factorial : ℚ)⁻¹)) • (1 : 𝔸)) * ((a⁻¹ : 𝔸ˣ) : 𝔸) := by
  rw [← phiSeries_succ_mul j (a : 𝔸), mul_assoc, Units.mul_inv, mul_one]

end NormedRat

section NormedField

/-- Scalar division recurrence in a complete normed field over `ℚ`: for $a \ne 0$,
$\varphi_{j+1}(a) = (\varphi_j(a) - (j!)^{-1}) / a$. -/
theorem phiSeries_succ_eq_div {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    (j : ℕ) {a : 𝕜} (ha : a ≠ 0) :
    phiSeries (j + 1) a = (phiSeries j a - (j.factorial : 𝕜)⁻¹) / a := by
  have hmul := phiSeries_succ_mul j a
  rw [← Algebra.algebraMap_eq_smul_one, map_inv₀, map_natCast] at hmul
  exact (eq_div_iff ha).mpr hmul

end NormedField

/-! ### Bochner Integral Representation and Semigroup Bridge -/

private theorem hasDerivAt_pow_div_factorial (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / ((m + 1).factorial : ℝ))
      (θ ^ m / (m.factorial : ℝ)) θ := by
  refine ((hasDerivAt_pow (m + 1) θ).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem integral_one_sub_pow_mul_pow_div_factorial (j k : ℕ) :
    ∫ θ in (0 : ℝ)..1,
        ((1 - θ) ^ j / (j.factorial : ℝ)) * (θ ^ k / (k.factorial : ℝ)) =
      (((k + j + 1).factorial : ℝ))⁻¹ := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero]
    rw [intervalIntegral.integral_div, integral_pow]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero, one_pow, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  | succ j ih =>
    let F : ℝ → ℝ := fun θ ↦
      ((1 - θ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (θ ^ (k + 1) / ((k + 1).factorial : ℝ))
    let f₁ : ℝ → ℝ := fun θ ↦
      ((1 - θ) ^ j / (j.factorial : ℝ)) * (θ ^ (k + 1) / ((k + 1).factorial : ℝ))
    let f₂ : ℝ → ℝ := fun θ ↦
      ((1 - θ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (θ ^ k / (k.factorial : ℝ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f₂ θ - f₁ θ) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (j + 1) / ((j + 1).factorial : ℝ))
          (-((1 - θ) ^ j / (j.factorial : ℝ))) θ := by
        simpa using (hasDerivAt_pow_div_factorial j (1 - θ)).comp_const_sub 1 θ
      exact (h1.mul (hasDerivAt_pow_div_factorial k θ)).congr_deriv (by dsimp [f₁, f₂]; ring)
    have hint1 : IntervalIntegrable f₁ volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable f₂ volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint2.sub hint1)
    rw [show F 1 = 0 by simp [F, zero_pow (Nat.succ_ne_zero j)],
      show F 0 = 0 by simp [F, zero_pow (Nat.succ_ne_zero k)], sub_self,
      intervalIntegral.integral_sub hint2 hint1] at hftc
    simpa only [f₂, f₁, show k + (j + 1) + 1 = k + 1 + j + 1 by omega] using
      (sub_eq_zero.mp hftc).trans (ih (k + 1))

section RealBanach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Bochner integral representation of $\varphi_{j+1}(a)$ in any real Banach algebra:
$\varphi_{j+1}(a) = \int_0^1 \frac{(1 - \theta)^j}{j!} \exp(\theta a)\,d\theta$. -/
theorem phiSeries_succ_eq_integral_sub (j : ℕ) (a : 𝔸) :
    phiSeries (j + 1) a =
      ∫ θ in (0 : ℝ)..1, ((1 - θ) ^ j / (j.factorial : ℝ)) • NormedSpace.exp (θ • a) := by
  let f : ℕ → C(ℝ, 𝔸) := fun k ↦
    ⟨fun θ ↦ (((1 - θ) ^ j / (j.factorial : ℝ)) * (θ ^ k / (k.factorial : ℝ))) • a ^ k,
      by fun_prop⟩
  have hsum : Summable fun k : ℕ ↦
      ‖(f k).restrict (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ ↦ ?_
    have hθ : (0 : ℝ) ≤ θ ∧ (θ : ℝ) ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using θ.property
    have h1θ_nn : (0 : ℝ) ≤ 1 - (θ : ℝ) := sub_nonneg.mpr hθ.2
    have h1θ : (1 - (θ : ℝ)) ^ j / (j.factorial : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr j.factorial_pos)).mpr
        ((pow_le_one₀ h1θ_nn (by linarith)).trans (by exact_mod_cast j.factorial_pos))
    have hprod_nn : 0 ≤ ((1 - (θ : ℝ)) ^ j / (j.factorial : ℝ)) *
        ((θ : ℝ) ^ k / (k.factorial : ℝ)) :=
      mul_nonneg (div_nonneg (pow_nonneg h1θ_nn j) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg hθ.1 k) (Nat.cast_nonneg _))
    simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk, norm_smul,
      Real.norm_of_nonneg hprod_nn,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k.factorial))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ((1 - (θ : ℝ)) ^ j / (j.factorial : ℝ)) * ((θ : ℝ) ^ k / (k.factorial : ℝ))
        ≤ 1 * (1 / (k.factorial : ℝ)) :=
          mul_le_mul h1θ (div_le_div_of_nonneg_right (pow_le_one₀ hθ.1 hθ.2) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg hθ.1 k) (Nat.cast_nonneg _)) zero_le_one
      _ = ((k.factorial : ℝ))⁻¹ := by rw [one_mul, one_div]
  have hint (k : ℕ) :
      ∫ θ in (0 : ℝ)..1, f k θ = (((k + (j + 1)).factorial : ℝ)⁻¹) • a ^ k := by
    simp only [f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_smul_const, integral_one_sub_pow_mul_pow_div_factorial,
      show k + j + 1 = k + (j + 1) by omega]
  rw [phiSeries_eq_tsum ℝ]
  calc ∑' k : ℕ, (((k + (j + 1)).factorial : ℝ)⁻¹) • a ^ k
      = ∑' k : ℕ, ∫ θ in (0 : ℝ)..1, f k θ := tsum_congr fun k ↦ (hint k).symm
    _ = ∫ θ in (0 : ℝ)..1, ∑' k : ℕ, f k θ :=
        intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum
    _ = ∫ θ in (0 : ℝ)..1, ((1 - θ) ^ j / (j.factorial : ℝ)) • NormedSpace.exp (θ • a) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hterm (k : ℕ) :
            f k θ = ((1 - θ) ^ j / (j.factorial : ℝ)) • (((k.factorial : ℝ)⁻¹) • (θ • a) ^ k) := by
          simp only [f, ContinuousMap.coe_mk, smul_pow, smul_smul]; congr 1; ring
        simp_rw [hterm]
        rw [(NormedSpace.expSeries_summable' (𝕂 := ℝ) (θ • a)).tsum_const_smul,
          NormedSpace.exp_eq_tsum ℝ]

/-- Bochner integral representation of $\varphi_{j+1}(a)$ in any real Banach algebra:
$\varphi_{j+1}(a) = \int_0^1 \frac{\theta^j}{j!} \exp((1 - \theta) a)\,d\theta$. -/
theorem phiSeries_succ_eq_integral (j : ℕ) (a : 𝔸) :
    phiSeries (j + 1) a =
      ∫ θ in (0 : ℝ)..1, (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • a) := by
  rw [phiSeries_succ_eq_integral_sub]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ ((1 - θ) ^ j / (j.factorial : ℝ)) • NormedSpace.exp (θ • a)) (1 : ℝ)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  exact hsub.symm

end RealBanach

section SemigroupBridge

/-- Bochner integral representation of $\varphi_{j+1}(A) v$ on a real Banach space $X$:
$\varphi_{j+1}(A) v = \int_0^1 \frac{\theta^j}{j!} \exp((1 - \theta) A) v\,d\theta$. -/
theorem phiSeries_succ_apply_eq_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (j : ℕ) (v : X) :
    phiSeries (j + 1) A v =
      ∫ θ in (0 : ℝ)..1, (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • A) v := by
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • A)) volume 0 1 :=
    Continuous.intervalIntegrable (((continuous_pow j).div_const _).smul
      ((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id))) 0 1
  change ContinuousLinearMap.apply ℝ X v (phiSeries (j + 1) A) = _
  rw [phiSeries_succ_eq_integral,
    ← (ContinuousLinearMap.apply ℝ X v).intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun θ _ ↦ rfl

/-- Bridge to Layer 3 $C_0$-semigroup $\varphi$-operators: for any bounded operator
$A \in \mathcal{L}(X)$ on a real Banach space $X$, any $j \in \mathbb{N}$, and any step size
$h \ge 0$, `(ofBounded A).phiOperator j h = phiSeries j (h • A)`. -/
theorem ofBounded_phiOperator_eq_phiSeries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).phiOperator j h =
      phiSeries j (h • A) := by
  cases j with
  | zero =>
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator_zero,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A hh,
      phiSeries_zero]
  | succ j =>
    ext v
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.phiOperator_succ_apply,
      phiSeries_succ_eq_integral]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (h • A)))
        volume 0 1 :=
      Continuous.intervalIntegrable
        (((continuous_pow j).div_const _).smul
          ((differentiable_exp_smul_const ℝ (h • A)).continuous.comp
            (continuous_const.sub continuous_id))) 0 1
    change _ = ContinuousLinearMap.apply ℝ X v
      (∫ θ in (0 : ℝ)..1, (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • (h • A)))
    rw [← (ContinuousLinearMap.apply ℝ X v).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A
      (mul_nonneg (sub_nonneg.mpr hθ.2) hh) v, mul_smul]
    simp

end SemigroupBridge

/-! ### Norm-Instance-Free Matrix $\varphi$-Function API -/

section MatrixTopological

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [TopologicalSpace R]

/-- The zeroth matrix $\varphi$-series is the matrix exponential: $\varphi_0(M) = \exp(M)$. -/
theorem matrix_phiSeries_zero [IsTopologicalRing R] (M : Matrix ι ι R) :
    phiSeries 0 M = NormedSpace.exp M :=
  phiSeries_zero M

/-- Evaluation of the matrix $\varphi$-series at the zero matrix:
$\varphi_j(0) = \frac{1}{j!} I$. -/
theorem matrix_phiSeries_apply_zero [Algebra ℚ R] (j : ℕ) :
    phiSeries j (0 : Matrix ι ι R) = (((j.factorial : ℚ)⁻¹)) • (1 : Matrix ι ι R) :=
  phiSeries_apply_zero j

/-- Evaluation of the matrix $\varphi$-series at a zero scalar multiple $0 \cdot M$:
$\varphi_j(0 \cdot M) = \frac{1}{j!} I$. -/
theorem matrix_phiSeries_smul_zero {S : Type*} [Zero S] [SMulWithZero S R] [Algebra ℚ R]
    (j : ℕ) (M : Matrix ι ι R) :
    phiSeries j ((0 : S) • M) = (((j.factorial : ℚ)⁻¹)) • (1 : Matrix ι ι R) := by
  have h0 : (0 : S) • M = 0 := by ext i k; simp
  rw [h0, phiSeries_apply_zero]

/-- If two matrices $M, N$ commute, then $\varphi_j(M)$ commutes with $N$. -/
theorem matrix_commute_phiSeries [IsTopologicalRing R] [T2Space R] (j : ℕ)
    {M N : Matrix ι ι R} (h : Commute M N) : Commute (phiSeries j M) N :=
  commute_phiSeries j h

end MatrixTopological

section MatrixNormedRat

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- Summability of the matrix $\varphi$-series in the standard entrywise product topology. -/
theorem summable_matrix_phiSeries_term (j : ℕ) (M : Matrix ι ι R) :
    Summable fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • M ^ k :=
  open scoped Matrix.Norms.Operator in summable_phiSeries_term j M

/-- Convergence of the matrix $\varphi$-series in the standard entrywise product topology. -/
theorem hasSum_matrix_phiSeries (j : ℕ) (M : Matrix ι ι R) :
    HasSum (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • M ^ k) (phiSeries j M) :=
  open scoped Matrix.Norms.Operator in hasSum_phiSeries j M

/-- Invertibility-free left matrix recurrence:
$M \varphi_{j+1}(M) = \varphi_j(M) - \frac{1}{j!} I$. -/
theorem matrix_mul_phiSeries_succ (j : ℕ) (M : Matrix ι ι R) :
    M * phiSeries (j + 1) M = phiSeries j M - (((j.factorial : ℚ)⁻¹)) • (1 : Matrix ι ι R) :=
  open scoped Matrix.Norms.Operator in mul_phiSeries_succ j M

/-- Invertibility-free right matrix recurrence:
$\varphi_{j+1}(M) M = \varphi_j(M) - \frac{1}{j!} I$. -/
theorem matrix_phiSeries_succ_mul (j : ℕ) (M : Matrix ι ι R) :
    phiSeries (j + 1) M * M = phiSeries j M - (((j.factorial : ℚ)⁻¹)) • (1 : Matrix ι ι R) :=
  open scoped Matrix.Norms.Operator in phiSeries_succ_mul j M

/-- Entrywise convergence of the matrix $\varphi$-series:
$\sum_{k=0}^\infty \frac{1}{(k + j)!} (M^k)_{r, c} = (\varphi_j(M))_{r, c}$. -/
theorem matrix_phiSeries_entry_hasSum (j : ℕ) (M : Matrix ι ι R) (r c : ι) :
    HasSum (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • (M ^ k) r c) (phiSeries j M r c) := by
  let e : Matrix ι ι R →+ R :=
    { toFun := fun A ↦ A r c, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact (hasSum_matrix_phiSeries j M).map e (continuous_id.matrix_elem r c)

/-- Action of the matrix $\varphi$-series on a vector $v$:
$\sum_{k=0}^\infty \frac{1}{(k + j)!} (M^k v) = \varphi_j(M) v$. -/
theorem matrix_phiSeries_mulVec_hasSum (j : ℕ) (M : Matrix ι ι R) (v : ι → R) :
    HasSum (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • ((M ^ k) *ᵥ v)) (phiSeries j M *ᵥ v) := by
  let f : Matrix ι ι R →+ (ι → R) :=
    { toFun := fun A ↦ A *ᵥ v, map_zero' := Matrix.zero_mulVec v,
      map_add' := fun A B ↦ Matrix.add_mulVec A B v }
  have hf : Continuous f := continuous_pi fun i ↦
    continuous_finsetSum _ fun l _ ↦ (continuous_id.matrix_elem i l).mul continuous_const
  simpa only [Function.comp_def, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mulVec] using
    (hasSum_matrix_phiSeries j M).map f hf

end MatrixNormedRat

section MatrixNormedReal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Bochner integral representation for matrix-vector products $\varphi_{j+1}(M) v$ in `ι → R`,
avoiding matrix norm instances in the public signature:
$\varphi_{j+1}(M) v = \int_0^1 \frac{\theta^j}{j!} \exp((1 - \theta) M) v\,d\theta$. -/
theorem matrix_phiSeries_succ_mulVec_eq_integral (j : ℕ) (M : Matrix ι ι R) (v : ι → R) :
    phiSeries (j + 1) M *ᵥ v =
      ∫ θ in (0 : ℝ)..1,
        (θ ^ j / (j.factorial : ℝ)) • (NormedSpace.exp ((1 - θ) • M) *ᵥ v) := by
  open scoped Matrix.Norms.Operator in
  let _ : ENormedAddMonoid (Matrix ι ι R) := NormedAddGroup.toENormedAddMonoid
  open scoped Matrix.Norms.Operator in
  let L : Matrix ι ι R →L[ℝ] (ι → R) :=
    { toLinearMap :=
        { toFun := fun A ↦ A *ᵥ v, map_add' := fun A B ↦ Matrix.add_mulVec A B v,
          map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ (continuous_id.matrix_elem i l).mul continuous_const }
  open scoped Matrix.Norms.Operator in
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • M)) volume 0 1 :=
    Continuous.intervalIntegrable
      (((continuous_pow j).div_const _).smul
        ((differentiable_exp_smul_const ℝ M).continuous.comp
          (continuous_const.sub continuous_id))) 0 1
  open scoped Matrix.Norms.Operator in
  calc phiSeries (j + 1) M *ᵥ v
      = L (∫ θ in (0 : ℝ)..1,
          (θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • M)) :=
        congrArg L (phiSeries_succ_eq_integral j M)
    _ = ∫ θ in (0 : ℝ)..1, L ((θ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • M)) :=
        (L.intervalIntegral_comp_comm hint).symm
    _ = ∫ θ in (0 : ℝ)..1, (θ ^ j / (j.factorial : ℝ)) • (NormedSpace.exp ((1 - θ) • M) *ᵥ v) :=
        intervalIntegral.integral_congr fun θ _ ↦ L.map_smul _ _

/-- Swapped-variable Bochner integral representation for matrix-vector products
$\varphi_{j+1}(M) v = \int_0^1 \frac{(1 - \theta)^j}{j!} \exp(\theta M) v\,d\theta$. -/
theorem matrix_phiSeries_succ_mulVec_eq_integral_sub (j : ℕ) (M : Matrix ι ι R) (v : ι → R) :
    phiSeries (j + 1) M *ᵥ v =
      ∫ θ in (0 : ℝ)..1,
        ((1 - θ) ^ j / (j.factorial : ℝ)) • (NormedSpace.exp (θ • M) *ᵥ v) := by
  rw [matrix_phiSeries_succ_mulVec_eq_integral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) • (NormedSpace.exp ((1 - θ) • M) *ᵥ v))
    (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  exact hsub.symm

end MatrixNormedReal

/-! ### Exact Matrix Semilinear ODE and Duhamel Variation-of-Constants Equivalence -/

section SemilinearODE

variable {ι : Type*} [Fintype ι]

/-- Classical solution predicate for the matrix semilinear ordinary differential equation
$u'(t) = L u(t) + N(t, u(t))$ on $\mathbb{R}$. -/
def IsSemilinearMatrixODESolution (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (u : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (L *ᵥ u t + N t (u t)) t

/-- Definitional unfolding of `IsSemilinearMatrixODESolution`. -/
theorem isSemilinearMatrixODESolution_def (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ))
    (u : ℝ → ι → ℝ) :
    IsSemilinearMatrixODESolution L N u =
      ∀ t : ℝ, HasDerivAt u (L *ᵥ u t + N t (u t)) t := rfl

/-- Characterization of `IsSemilinearMatrixODESolution` via pointwise Fréchet time derivatives. -/
@[simp, grind =]
theorem isSemilinearMatrixODESolution_iff {L : Matrix ι ι ℝ} {N : ℝ → (ι → ℝ) → (ι → ℝ)}
    {u : ℝ → ι → ℝ} :
    IsSemilinearMatrixODESolution L N u ↔ ∀ t : ℝ, HasDerivAt u (L *ᵥ u t + N t (u t)) t :=
  Iff.rfl

/-- Every classical solution of a matrix semilinear ODE is continuous on $\mathbb{R}$. -/
theorem IsSemilinearMatrixODESolution.continuous {L : Matrix ι ι ℝ} {N : ℝ → (ι → ℝ) → (ι → ℝ)}
    {u : ℝ → ι → ℝ} (hu : IsSemilinearMatrixODESolution L N u) : Continuous u :=
  Differentiable.continuous fun t ↦ (hu t).differentiableAt

/-- Positive separation witness on any nontrivial finite index type `ι`: there exist $L$, $N$,
and a non-constant trajectory $u$ satisfying `IsSemilinearMatrixODESolution L N u`. -/
theorem exists_isSemilinearMatrixODESolution [Nontrivial ι] :
    ∃ (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) (u : ℝ → ι → ℝ),
      u 1 ≠ u 0 ∧ IsSemilinearMatrixODESolution L N u := by
  refine ⟨0, fun _ _ _ ↦ 1, fun t _ ↦ t, ?_, fun t ↦ ?_⟩
  · intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact one_ne_zero (congr_fun h i)
  · rw [hasDerivAt_pi]; intro i
    simp only [Matrix.zero_mulVec, zero_add]
    exact hasDerivAt_id t

/-- Negative separation witness on any nontrivial finite index type `ι`: there exist $L$, $N$,
and a continuous trajectory $u$ failing `IsSemilinearMatrixODESolution L N u`. -/
theorem exists_not_isSemilinearMatrixODESolution [Nontrivial ι] :
    ∃ (L : Matrix ι ι ℝ) (N : ℝ → (ι → ℝ) → (ι → ℝ)) (u : ℝ → ι → ℝ),
      Continuous u ∧ ¬ IsSemilinearMatrixODESolution L N u := by
  refine ⟨0, fun _ _ _ ↦ 1, fun _ _ ↦ 0, continuous_const, fun h ↦ ?_⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h0 := (hasDerivAt_pi.mp (h 0)) i
  simp only [Matrix.zero_mulVec, zero_add] at h0
  exact one_ne_zero (h0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

variable [DecidableEq ι]

private theorem continuous_exp_smul_mulVec (L : Matrix ι ι ℝ) {g : ℝ → ι → ℝ} (hg : Continuous g) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ g s := by
  open scoped Matrix.Norms.Operator in
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • L) :=
    (differentiable_exp_smul_const ℝ L).continuous
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun l _ ↦ (hexp.matrix_elem i l).mul ((continuous_apply l).comp hg)

private theorem hasDerivAt_exp_smul_mulVec_apply (L : Matrix ι ι ℝ) {g : ℝ → ι → ℝ} {g' : ι → ℝ}
    {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ g s)
      (L *ᵥ (NormedSpace.exp (t • L) *ᵥ g t) + NormedSpace.exp (t • L) *ᵥ g') t := by
  open scoped Matrix.Norms.Operator in
  have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L)) (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' L t
  rw [hasDerivAt_pi] at hg ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp (s • L) i j * g s j)
      (∑ j : ι, ((L * NormedSpace.exp (t • L)) i j * g t j +
        NormedSpace.exp (t • L) i j * g' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hij : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) i j)
        ((L * NormedSpace.exp (t • L)) i j) t := by
      open scoped Matrix.Norms.Operator in
      let e : Matrix ι ι ℝ →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun M ↦ M i j
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := continuous_id.matrix_elem i j }
      exact e.hasFDerivAt.comp_hasDerivAt t hA
    exact hij.mul (hg j)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem hasDerivAt_exp_neg_smul_mulVec_apply (L : Matrix ι ι ℝ) {g : ℝ → ι → ℝ}
    {g' : ι → ℝ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • L) *ᵥ g s)
      (NormedSpace.exp ((-t) • L) *ᵥ (g' - L *ᵥ g t)) t := by
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((-s) • L) *ᵥ g s) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-L)) *ᵥ g s := by ext s i; simp [neg_smul, smul_neg]
  rw [heq]
  refine (hasDerivAt_exp_smul_mulVec_apply (-L) hg).congr_deriv ?_
  have hcomm : (-L) * NormedSpace.exp (t • (-L)) = NormedSpace.exp (t • (-L)) * (-L) :=
    ((Commute.refl (-L)).smul_right t).exp_right
  rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, smul_neg, ← neg_smul,
    Matrix.mulVec_sub, Matrix.mulVec_neg]
  abel

private theorem exp_smul_mul_exp_smul (L : Matrix ι ι ℝ) (a b : ℝ) :
    NormedSpace.exp (a • L) * NormedSpace.exp (b • L) = NormedSpace.exp ((a + b) • L) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • L) (b • L)
    (((Commute.refl L).smul_left a).smul_right b)).symm

private theorem exp_smul_mulVec_intervalIntegral (L : Matrix ι ι ℝ) (c a b : ℝ)
    {f : ℝ → ι → ℝ} (hf : IntervalIntegrable f volume a b) :
    NormedSpace.exp (c • L) *ᵥ (∫ s in a..b, f s) =
      ∫ s in a..b, NormedSpace.exp (c • L) *ᵥ f s := by
  let T : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (c • L))
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l) }
  exact (T.intervalIntegral_comp_comm hf).symm

/-- Full `iff` Duhamel variation-of-constants characterization for matrix semilinear ODEs:
when $s \mapsto N(s, u(s))$ is continuous on $\mathbb{R}$, $u$ solves
$u'(t) = L u(t) + N(t, u(t))$ everywhere iff $u$ is continuous and satisfies the exact Duhamel
formula $u(t + \tau) = \exp(\tau L) u(t) + \int_0^\tau \exp((\tau - s) L) N(t + s, u(t + s))\,ds$
for all $t, \tau \in \mathbb{R}$. -/
theorem isSemilinearMatrixODESolution_iff_duhamel {L : Matrix ι ι ℝ}
    {N : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} (hN : Continuous fun s ↦ N s (u s)) :
    IsSemilinearMatrixODESolution L N u ↔
      (Continuous u ∧ ∀ t τ : ℝ,
        u (t + τ) = NormedSpace.exp (τ • L) *ᵥ u t +
          ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • L) *ᵥ N (t + s) (u (t + s))) := by
  constructor
  · intro hu
    refine ⟨hu.continuous, fun t τ ↦ ?_⟩
    let F : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • L) *ᵥ u (t + s)
    let f : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • L) *ᵥ N (t + s) (u (t + s))
    have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (f s) s := fun s _ ↦ by
      refine (hasDerivAt_exp_neg_smul_mulVec_apply L
        ((hu (t + s)).comp_const_add t s)).congr_deriv ?_
      simp [f]
    have hf_cont : Continuous f := by
      have hg : Continuous fun s : ℝ ↦ N (t + s) (u (t + s)) :=
        hN.comp (continuous_const.add continuous_id)
      simpa only [f, neg_smul, ← smul_neg] using continuous_exp_smul_mulVec (-L) hg
    have hf_int : IntervalIntegrable f volume 0 τ := hf_cont.intervalIntegrable 0 τ
    have hmul := congrArg (fun v : ι → ℝ ↦ NormedSpace.exp (τ • L) *ᵥ v)
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int)
    rw [exp_smul_mulVec_intervalIntegral L τ 0 τ hf_int, Matrix.mulVec_sub] at hmul
    have hFτ : NormedSpace.exp (τ • L) *ᵥ F τ = u (t + τ) := by
      dsimp only [F]
      rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, Matrix.one_mulVec]
    have hint_eq : ∫ s in (0 : ℝ)..τ, NormedSpace.exp (τ • L) *ᵥ f s =
        ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • L) *ᵥ N (t + s) (u (t + s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [f]; rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
    rw [show F 0 = u t by simp [F], hFτ, hint_eq] at hmul
    exact eq_add_of_sub_eq' hmul.symm
  · rintro ⟨_, hduh⟩ t
    let f : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • L) *ᵥ N s (u s)
    have hf_cont : Continuous f := by
      simpa only [f, neg_smul, ← smul_neg] using continuous_exp_smul_mulVec (-L) hN
    let G : ℝ → ι → ℝ := fun r ↦ u 0 + ∫ s in (0 : ℝ)..r, f s
    have hG_deriv : HasDerivAt G (f t) t := by
      simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
        (hf_cont.intervalIntegrable 0 t)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add (u 0)
    have hu_eq : u = fun r : ℝ ↦ NormedSpace.exp (r • L) *ᵥ G r := by
      ext r i
      have hr := hduh 0 r; simp only [zero_add] at hr; rw [hr]
      dsimp only [G]
      rw [Matrix.mulVec_add,
        exp_smul_mulVec_intervalIntegral L r 0 r (hf_cont.intervalIntegrable 0 r)]
      have hcongr : ∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • L) *ᵥ N s (u s) =
          ∫ s in (0 : ℝ)..r, NormedSpace.exp (r • L) *ᵥ f s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [f]; rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
      rw [hcongr]
    rw [hu_eq]
    refine (hasDerivAt_exp_smul_mulVec_apply L hG_deriv).congr_deriv ?_
    dsimp only [f]
    rw [← congr_fun hu_eq t, Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Exact Duhamel integral response of a linear matrix operator $L$ to monomial forcing
$s \mapsto \frac{s^j}{j!} v$ over $[0, \Delta t]$ for every $\Delta t \in \mathbb{R}$:
$\int_0^{\Delta t} \exp((\Delta t - s) L) \left(\frac{s^j}{j!} v\right)\,ds =
(\Delta t)^{j+1} \varphi_{j+1}(\Delta t \cdot L) v$. -/
theorem duhamelMonomialIntegral_eq (L : Matrix ι ι ℝ) (j : ℕ) (dt : ℝ) (v : ι → ℝ) :
    ∫ s in (0 : ℝ)..dt, NormedSpace.exp ((dt - s) • L) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v) =
      (dt ^ (j + 1)) • (phiSeries (j + 1) (dt • L) *ᵥ v) := by
  by_cases hdt : dt = 0
  · subst hdt; simp [zero_pow (Nat.succ_ne_zero j)]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ NormedSpace.exp ((dt - s) • L) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := dt) hdt
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • L) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v) =
        dt • ∫ θ in (0 : ℝ)..1,
          NormedSpace.exp ((dt - dt * θ) • L) *ᵥ (((dt * θ) ^ j / (j.factorial : ℝ)) • v) := by
      rw [hcomp, smul_inv_smul₀ hdt]
    rw [hsubst, matrix_phiSeries_succ_mulVec_eq_integral, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1
    · rw [mul_pow, pow_succ']; ring
    · rw [show dt - dt * θ = (1 - θ) * dt by ring, mul_smul]

/-- Exact Duhamel integral response of a linear matrix operator $L$ to polynomial-in-time forcing
$s \mapsto \sum_{j=0}^{m-1} \frac{s^j}{j!} c_j$ over $[0, \Delta t]$ for every
$\Delta t \in \mathbb{R}$:
$\int_0^{\Delta t} \exp((\Delta t - s) L) \left(\sum_{j=0}^{m-1} \frac{s^j}{j!} c_j\right)\,ds =
\sum_{j=0}^{m-1} (\Delta t)^{j+1} \varphi_{j+1}(\Delta t \cdot L) c_j$. -/
theorem duhamelPolyForcing_eq (L : Matrix ι ι ℝ) (m : ℕ) (dt : ℝ) (c : Fin m → ι → ℝ) :
    ∫ s in (0 : ℝ)..dt,
        NormedSpace.exp ((dt - s) • L) *ᵥ
          (∑ j : Fin m, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) =
      ∑ j : Fin m, (dt ^ ((j : ℕ) + 1)) • (phiSeries ((j : ℕ) + 1) (dt • L) *ᵥ c j) := by
  have hrew : (fun s : ℝ ↦ NormedSpace.exp ((dt - s) • L) *ᵥ
        (∑ j : Fin m, (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j)) =
      fun s : ℝ ↦ ∑ j : Fin m,
        NormedSpace.exp ((dt - s) • L) *ᵥ ((s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) := by
    ext s i; simp [Matrix.mulVec_sum]
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ duhamelMonomialIntegral_eq L j dt (c j)
  · intro j _
    have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((dt - s) • L) := by
      open scoped Matrix.Norms.Operator in
      exact (differentiable_exp_smul_const ℝ L).continuous.comp
        (continuous_const.sub continuous_id)
    exact (continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
      (hexp.matrix_elem i l).mul
        ((((continuous_pow (j : ℕ)).div_const _).smul continuous_const).comp
          continuous_id)).intervalIntegrable 0 dt

end SemilinearODE

end NumericalAnalysis
