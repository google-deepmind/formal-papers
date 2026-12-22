module

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# $D$-Dimensional Isotropic and Decoupled Quantum Harmonic Oscillators

Spectral theory of the $D$-dimensional isotropic quantum harmonic oscillator Schrödinger operator
$-\frac{1}{2m} \Delta \psi(x) + \frac{1}{2} m \omega^2 \|x\|^2 \psi(x)$ on
`EuclideanSpace ℝ (Fin D)` and systems of $K$ decoupled $D$-dimensional isotropic oscillators on
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))`, extending
`PaperLib.Analysis.SpecialFunctions.HarmonicOscillator` under standard Lean axioms.

## Main declarations

* `Real.harmonicOscillatorCartesianFactor`, `Real.harmonicOscillatorQuantumFactor`: energy
  factors and mutual realization lemmas.
* `Real.isotropicHarmonicOscillatorOp`, `Real.isotropicHarmonicOscillatorEigenfun`,
  `Real.laplacian_euclideanSpace_prod`, `Real.isotropicHarmonicOscillatorOp_eigenfun`,
  `Real.exists_isotropicHarmonicOscillatorEigenfun`: $D$-dimensional isotropic spectral theory.
* `Real.decoupledHarmonicOscillatorOp`, `Real.decoupledHarmonicOscillatorEigenfun`,
  `Real.laplacian_piLp_prod`, `Real.decoupledHarmonicOscillatorOp_eigenfun`,
  `Real.exists_decoupledHarmonicOscillatorEigenfun`: $K$ decoupled $D$-dimensional oscillators.
* Ground-state non-vacuity witnesses for $D = 1$, $D = 3$, and $K = 2$.

## References

* Cintia T. Willemyns, Claude Semay, *Some specific solutions to the translation-invariant
  $N$-body harmonic oscillator Hamiltonian*, arXiv:2108.05171 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory

namespace Real

/-! ### 1. Quantum Energy Factors -/

/-- Cartesian multi-index energy factor `(∑ μ : Fin D, (ν μ : ℝ)) + (D : ℝ) / 2` for the
`D`-dimensional isotropic quantum harmonic oscillator. -/
noncomputable def harmonicOscillatorCartesianFactor {D : ℕ} (ν : Fin D → ℕ) : ℝ :=
  (∑ μ : Fin D, (ν μ : ℝ)) + (D : ℝ) / 2

/-- Defining equation for `Real.harmonicOscillatorCartesianFactor`. -/
theorem harmonicOscillatorCartesianFactor_def {D : ℕ} :
    (harmonicOscillatorCartesianFactor : (Fin D → ℕ) → ℝ) =
      fun ν ↦ (∑ μ : Fin D, (ν μ : ℝ)) + (D : ℝ) / 2 :=
  funext fun ν ↦ harmonicOscillatorCartesianFactor.eq_1 ν

/-- Evaluation formula for `Real.harmonicOscillatorCartesianFactor`. -/
@[simp, grind =]
theorem harmonicOscillatorCartesianFactor_apply {D : ℕ} (ν : Fin D → ℕ) :
    harmonicOscillatorCartesianFactor ν = (∑ μ : Fin D, (ν μ : ℝ)) + (D : ℝ) / 2 :=
  harmonicOscillatorCartesianFactor.eq_1 ν

/-- Ground-state value of `Real.harmonicOscillatorCartesianFactor`. -/
theorem harmonicOscillatorCartesianFactor_zero (D : ℕ) :
    harmonicOscillatorCartesianFactor (fun _ : Fin D ↦ 0) = (D : ℝ) / 2 := by simp

/-- Positivity of `Real.harmonicOscillatorCartesianFactor` in positive dimension `1 ≤ D`. -/
theorem harmonicOscillatorCartesianFactor_pos {D : ℕ} (hD : 1 ≤ D) (ν : Fin D → ℕ) :
    0 < harmonicOscillatorCartesianFactor ν := by
  rw [harmonicOscillatorCartesianFactor_apply]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (div_pos (Nat.cast_pos.mpr hD) zero_lt_two)

/-- Radial-angular quantum energy factor of the `D`-dimensional isotropic harmonic oscillator:
`n + 1 / 2` when `D = 1`, and `2 * n + l + D / 2` when `D ≠ 1`. -/
noncomputable def harmonicOscillatorQuantumFactor (D n l : ℕ) : ℝ :=
  if D = 1 then (n : ℝ) + 1 / 2 else 2 * (n : ℝ) + (l : ℝ) + (D : ℝ) / 2

/-- Defining equation for `Real.harmonicOscillatorQuantumFactor`. -/
theorem harmonicOscillatorQuantumFactor_def (D n l : ℕ) :
    harmonicOscillatorQuantumFactor D n l =
      if D = 1 then (n : ℝ) + 1 / 2 else 2 * (n : ℝ) + (l : ℝ) + (D : ℝ) / 2 :=
  harmonicOscillatorQuantumFactor.eq_1 D n l

/-- Specialization of `Real.harmonicOscillatorQuantumFactor` to `D = 1`. -/
@[simp, grind =]
theorem harmonicOscillatorQuantumFactor_one (n l : ℕ) :
    harmonicOscillatorQuantumFactor 1 n l = (n : ℝ) + 1 / 2 := by
  rw [harmonicOscillatorQuantumFactor_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

/-- Specialization of `Real.harmonicOscillatorQuantumFactor` to `D ≠ 1`. -/
theorem harmonicOscillatorQuantumFactor_of_ne_one {D : ℕ} (hD : D ≠ 1) (n l : ℕ) :
    harmonicOscillatorQuantumFactor D n l = 2 * (n : ℝ) + (l : ℝ) + (D : ℝ) / 2 := by
  rw [harmonicOscillatorQuantumFactor_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hD h)]

/-- Specialization of `Real.harmonicOscillatorQuantumFactor` to `2 ≤ D`. -/
@[simp, grind =]
theorem harmonicOscillatorQuantumFactor_of_two_le {D : ℕ} (hD : 2 ≤ D) (n l : ℕ) :
    harmonicOscillatorQuantumFactor D n l = 2 * (n : ℝ) + (l : ℝ) + (D : ℝ) / 2 :=
  harmonicOscillatorQuantumFactor_of_ne_one (by omega) n l

/-- Positivity of `Real.harmonicOscillatorQuantumFactor` in positive dimension `1 ≤ D`. -/
theorem harmonicOscillatorQuantumFactor_pos {D : ℕ} (hD : 1 ≤ D) (n l : ℕ) :
    0 < harmonicOscillatorQuantumFactor D n l := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [harmonicOscillatorQuantumFactor_def]; split_ifs <;> positivity

/-- Every 1D quantum energy factor is realized by a Cartesian multi-index `ν : Fin 1 → ℕ`. -/
theorem exists_cartesianFactor_eq_quantumFactor_one (n l : ℕ) :
    ∃ ν : Fin 1 → ℕ,
      harmonicOscillatorCartesianFactor ν = harmonicOscillatorQuantumFactor 1 n l :=
  ⟨fun _ ↦ n, by simp⟩

/-- Every higher-dimensional (`2 ≤ D`) quantum energy factor is realized by a Cartesian
multi-index `ν : Fin D → ℕ`. -/
theorem exists_cartesianFactor_eq_quantumFactor_of_two_le {D : ℕ} (hD : 2 ≤ D) (n l : ℕ) :
    ∃ ν : Fin D → ℕ,
      harmonicOscillatorCartesianFactor ν = harmonicOscillatorQuantumFactor D n l := by
  let i0 : Fin D := ⟨0, by omega⟩
  refine ⟨fun μ ↦ if μ = i0 then 2 * n + l else 0, ?_⟩
  rw [harmonicOscillatorCartesianFactor_apply, harmonicOscillatorQuantumFactor_of_two_le hD,
    Finset.sum_eq_single i0 (fun μ _ hμ ↦ by simp [hμ]) (fun h ↦ (h (Finset.mem_univ i0)).elim)]
  simp

/-- Every Cartesian multi-index energy factor in dimension `1 ≤ D` is realized by some radial and
angular quantum numbers `(n, l)`. -/
theorem exists_quantumFactor_eq_cartesianFactor {D : ℕ} (hD : 1 ≤ D) (ν : Fin D → ℕ) :
    ∃ n l : ℕ, harmonicOscillatorQuantumFactor D n l = harmonicOscillatorCartesianFactor ν := by
  by_cases h1 : D = 1
  · subst h1; exact ⟨∑ μ : Fin 1, ν μ, 0, by simp⟩
  · exact ⟨0, ∑ μ : Fin D, ν μ, by simp [harmonicOscillatorQuantumFactor_of_ne_one h1]⟩

/-! ### 2. $D$-Dimensional Isotropic Harmonic Oscillator -/

/-- The `D`-dimensional isotropic quantum harmonic oscillator Schrödinger operator
`ψ ↦ -(1 / (2 * m)) * Δ ψ + (1 / 2) * m * ω ^ 2 * ‖x‖ ^ 2 * ψ`. -/
noncomputable def isotropicHarmonicOscillatorOp {D : ℕ} (m ω : ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(1 / (2 * m)) * Δ ψ x + (1 / 2) * m * ω ^ 2 * ‖x‖ ^ 2 * ψ x

/-- Defining equation for `Real.isotropicHarmonicOscillatorOp`. -/
theorem isotropicHarmonicOscillatorOp_def {D : ℕ} (m ω : ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) :
    isotropicHarmonicOscillatorOp m ω ψ =
      fun x ↦ -(1 / (2 * m)) * Δ ψ x + (1 / 2) * m * ω ^ 2 * ‖x‖ ^ 2 * ψ x :=
  funext fun x ↦ isotropicHarmonicOscillatorOp.eq_1 m ω ψ x

/-- Pointwise evaluation formula for `Real.isotropicHarmonicOscillatorOp`. -/
@[simp, grind =]
theorem isotropicHarmonicOscillatorOp_apply {D : ℕ} (m ω : ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    isotropicHarmonicOscillatorOp m ω ψ x =
      -(1 / (2 * m)) * Δ ψ x + (1 / 2) * m * ω ^ 2 * ‖x‖ ^ 2 * ψ x :=
  isotropicHarmonicOscillatorOp.eq_1 m ω ψ x

/-- Product Hermite eigenfunction of the `D`-dimensional isotropic quantum harmonic oscillator
with mass `m`, frequency `ω`, and Cartesian multi-index `ν : Fin D → ℕ`. -/
noncomputable def isotropicHarmonicOscillatorEigenfun {D : ℕ} (m ω : ℝ) (ν : Fin D → ℕ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ μ : Fin D, harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν μ) (x μ)

/-- Defining equation for `Real.isotropicHarmonicOscillatorEigenfun`. -/
theorem isotropicHarmonicOscillatorEigenfun_def {D : ℕ} (m ω : ℝ) (ν : Fin D → ℕ) :
    isotropicHarmonicOscillatorEigenfun m ω ν =
      fun x ↦ ∏ μ : Fin D, harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν μ) (x μ) :=
  funext fun x ↦ isotropicHarmonicOscillatorEigenfun.eq_1 m ω ν x

/-- Pointwise evaluation formula for `Real.isotropicHarmonicOscillatorEigenfun`. -/
@[simp, grind =]
theorem isotropicHarmonicOscillatorEigenfun_apply {D : ℕ} (m ω : ℝ) (ν : Fin D → ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    isotropicHarmonicOscillatorEigenfun m ω ν x =
      ∏ μ : Fin D, harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν μ) (x μ) :=
  isotropicHarmonicOscillatorEigenfun.eq_1 m ω ν x

private lemma contDiff_finset_prod_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) (g : ι → E → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x : E ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ n (fun _ : E ↦ (1 : ℝ)))
  | @insert a s ha ih =>
    rw [show (fun x : E ↦ ∏ i ∈ insert a s, g i x) = fun x : E ↦ g a x * ∏ i ∈ s, g i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma contDiff_euclideanSpace_coord {D : ℕ} (μ : Fin D) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin D) ↦ x μ) :=
  (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff

/-- Smoothness (`C^∞`) of `D`-dimensional isotropic oscillator product eigenfunctions. -/
theorem contDiff_isotropicHarmonicOscillatorEigenfun {D : ℕ} (m ω : ℝ) (ν : Fin D → ℕ) :
    ContDiff ℝ ⊤ (isotropicHarmonicOscillatorEigenfun m ω ν) := by
  rw [isotropicHarmonicOscillatorEigenfun_def]
  exact contDiff_finset_prod_apply Finset.univ _ fun μ _ ↦
    (contDiff_harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν μ)).comp
      (contDiff_euclideanSpace_coord μ)

/-- Continuity of `D`-dimensional isotropic oscillator product eigenfunctions. -/
theorem continuous_isotropicHarmonicOscillatorEigenfun {D : ℕ} (m ω : ℝ) (ν : Fin D → ℕ) :
    Continuous (isotropicHarmonicOscillatorEigenfun m ω ν) :=
  (contDiff_isotropicHarmonicOscillatorEigenfun m ω ν).continuous

/-- Pointwise products of `D`-dimensional isotropic harmonic oscillator eigenfunctions are
Lebesgue integrable on `EuclideanSpace ℝ (Fin D)` for `0 < m` and `0 < ω`. -/
theorem integrable_isotropicHarmonicOscillatorEigenfun_mul {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ν₁ ν₂ : Fin D → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      isotropicHarmonicOscillatorEigenfun m ω ν₁ x *
        isotropicHarmonicOscillatorEigenfun m ω ν₂ x) := by
  have hκ : 0 < m ^ 2 * ω ^ 2 := by positivity
  have hpi : Integrable (fun y : Fin D → ℝ ↦ ∏ μ : Fin D,
      harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν₁ μ) (y μ) *
        harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν₂ μ) (y μ)) :=
    MeasureTheory.Integrable.fintype_prod fun μ ↦
      integrable_harmonicOscillatorEigenfun_mul hκ (ν₁ μ) (ν₂ μ)
  refine (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin D)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm.measurableEmbedding).mpr hpi).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [isotropicHarmonicOscillatorEigenfun_apply, ← Finset.prod_mul_distrib]; rfl

/-- Square-integrability of `D`-dimensional isotropic oscillator product eigenfunctions. -/
theorem integrable_isotropicHarmonicOscillatorEigenfun_sq {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ν : Fin D → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      (isotropicHarmonicOscillatorEigenfun m ω ν x) ^ 2) := by
  simpa only [pow_two] using integrable_isotropicHarmonicOscillatorEigenfun_mul hm hω ν ν

/-- `L²(ℝ^D)` membership of `D`-dimensional isotropic harmonic oscillator eigenfunctions. -/
theorem memLp_isotropicHarmonicOscillatorEigenfun {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ν : Fin D → ℕ) :
    MemLp (isotropicHarmonicOscillatorEigenfun m ω ν) 2 volume := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (continuous_isotropicHarmonicOscillatorEigenfun m ω ν).aestronglyMeasurable]
  exact integrable_isotropicHarmonicOscillatorEigenfun_sq hm hω ν

private lemma prod_ite_one_zero {ι α : Type*} [Fintype ι] [DecidableEq α] (a b : ι → α) :
    (∏ i : ι, (if a i = b i then (1 : ℝ) else 0)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h)]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun h ↦ False.elim (hi h))

/-- **`L²(ℝ^D)`-orthonormality.** For `0 < m` and `0 < ω`, product Hermite eigenfunctions of
the `D`-dimensional isotropic oscillator are orthonormal in `L²(EuclideanSpace ℝ (Fin D))`. -/
theorem integral_isotropicHarmonicOscillatorEigenfun_mul {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ν₁ ν₂ : Fin D → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin D),
        isotropicHarmonicOscillatorEigenfun m ω ν₁ x *
          isotropicHarmonicOscillatorEigenfun m ω ν₂ x =
      if ν₁ = ν₂ then 1 else 0 := by
  have hκ : 0 < m ^ 2 * ω ^ 2 := by positivity
  let e := (MeasurableEquiv.toLp 2 (Fin D → ℝ)).symm
  let h : Fin D → ℝ → ℝ := fun μ t ↦
    harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν₁ μ) t *
      harmonicOscillatorEigenfun (m ^ 2 * ω ^ 2) (ν₂ μ) t
  rw [show (fun x : EuclideanSpace ℝ (Fin D) ↦ isotropicHarmonicOscillatorEigenfun m ω ν₁ x *
        isotropicHarmonicOscillatorEigenfun m ω ν₂ x) = fun x ↦ ∏ μ : Fin D, h μ (e x μ) from
      funext fun x ↦ by
        simp only [isotropicHarmonicOscillatorEigenfun_apply, h, ← Finset.prod_mul_distrib]; rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin D)).integral_comp'
      (fun y : Fin D → ℝ ↦ ∏ μ : Fin D, h μ (y μ)),
    MeasureTheory.integral_fintype_prod_volume_eq_prod,
    Finset.prod_congr rfl fun μ _ ↦ integral_harmonicOscillatorEigenfun_mul hκ (ν₁ μ) (ν₂ μ)]
  exact prod_ite_one_zero ν₁ ν₂

/-- Every `D`-dimensional isotropic harmonic oscillator eigenfunction has unit `L²(ℝ^D)` norm. -/
theorem integral_isotropicHarmonicOscillatorEigenfun_sq {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ν : Fin D → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin D), (isotropicHarmonicOscillatorEigenfun m ω ν x) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using
    integral_isotropicHarmonicOscillatorEigenfun_mul hm hω ν ν

private lemma iteratedFDeriv_two_diag_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x y : E} (hf : ContDiff ℝ 2 f) :
    iteratedFDeriv ℝ 2 f x ![y, y] = deriv (deriv fun s : ℝ ↦ f (x + s • y)) 0 := by
  rw [iteratedFDeriv_two_apply]
  have h := (hf.contDiffAt (x := x + (0 : ℝ) • y)).deriv_deriv_comp_add_smul
  simpa only [zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm

private lemma deriv_deriv_const_mul {c : ℝ} {g : ℝ → ℝ} (t : ℝ) :
    deriv (deriv fun s : ℝ ↦ c * g s) t = c * deriv (deriv g) t := by
  rw [show deriv (fun s : ℝ ↦ c * g s) = fun s ↦ c * deriv g s from deriv_const_mul_field' c]
  exact deriv_const_mul_field c

private lemma deriv_deriv_add_const_zero (g : ℝ → ℝ) (a : ℝ) :
    deriv (deriv fun s : ℝ ↦ g (a + s)) 0 = deriv (deriv g) a := by
  rw [show (fun s : ℝ ↦ g (a + s)) = fun s ↦ g (s + a) from funext fun s ↦ by ring_nf,
    show deriv (fun s : ℝ ↦ g (s + a)) = fun s ↦ deriv g (s + a) from
      funext fun s ↦ deriv_comp_add_const g a s,
    deriv_comp_add_const (deriv g) a 0, zero_add]

/-- **Laplacian of a product of coordinate functions.** For `C²` coordinate factors
`f μ : ℝ → ℝ`, the Laplacian of `x ↦ ∏ μ, f μ (x μ)` on `EuclideanSpace ℝ (Fin D)` equals
`∑ μ, f μ'' (x μ) * ∏ η ≠ μ, f η (x η)`. -/
theorem laplacian_euclideanSpace_prod {D : ℕ} (f : Fin D → ℝ → ℝ)
    (hf : ∀ μ : Fin D, ContDiff ℝ 2 (f μ)) (x : EuclideanSpace ℝ (Fin D)) :
    Δ (fun y : EuclideanSpace ℝ (Fin D) ↦ ∏ μ : Fin D, f μ (y μ)) x =
      ∑ μ : Fin D, iteratedDeriv 2 (f μ) (x μ) *
        ∏ η ∈ Finset.univ.erase μ, f η (x η) := by
  let F : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ ∏ μ : Fin D, f μ (y μ)
  have hF : ContDiff ℝ 2 F := contDiff_finset_prod_apply Finset.univ _ fun μ _ ↦
    (hf μ).comp ((contDiff_euclideanSpace_coord μ).of_le le_top)
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F b) x]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [iteratedFDeriv_two_diag_eq_deriv_deriv hF]
  have hline : (fun s : ℝ ↦ F (x + s • b μ)) =
      fun s : ℝ ↦ (∏ η ∈ Finset.univ.erase μ, f η (x η)) * f μ (x μ + s) := by
    ext s
    rw [show F (x + s • b μ) = f μ ((x + s • b μ) μ) *
        ∏ η ∈ Finset.univ.erase μ, f η ((x + s • b μ) η) from
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)).symm,
      show (x + s • b μ) μ = x μ + s by
        simp only [b, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.single_eq_same, mul_one],
      Finset.prod_congr rfl fun η hη ↦ ?_, mul_comm]
    simp only [b, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_eq_of_ne 2 (Finset.mem_erase.mp hη).1, mul_zero, add_zero]
  rw [hline, deriv_deriv_const_mul, deriv_deriv_add_const_zero, mul_comm,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma rpow_half_sq_mul {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    (m ^ 2 * ω ^ 2) ^ (1 / 2 : ℝ) = m * ω := by
  rw [show m ^ 2 * ω ^ 2 = (m * ω) ^ 2 by ring, ← rpow_natCast (m * ω) 2,
    ← rpow_mul (mul_pos hm hω).le]; norm_num

/-- **Exact Schrödinger PDE eigenvalue equation.** For `0 < m` and `0 < ω`, the product Hermite
eigenfunction `isotropicHarmonicOscillatorEigenfun m ω ν` satisfies
`H ψ = ω * harmonicOscillatorCartesianFactor ν * ψ` pointwise on `EuclideanSpace ℝ (Fin D)`. -/
theorem isotropicHarmonicOscillatorOp_eigenfun {D : ℕ} {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ν : Fin D → ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    isotropicHarmonicOscillatorOp m ω (isotropicHarmonicOscillatorEigenfun m ω ν) x =
      (ω * harmonicOscillatorCartesianFactor ν) *
        isotropicHarmonicOscillatorEigenfun m ω ν x := by
  let κ : ℝ := m ^ 2 * ω ^ 2
  have hκ : 0 < κ := by positivity
  let w : Fin D → ℝ → ℝ := fun μ ↦ harmonicOscillatorEigenfun κ (ν μ)
  have hprod (μ : Fin D) : isotropicHarmonicOscillatorEigenfun m ω ν x =
      w μ (x μ) * ∏ η ∈ Finset.univ.erase μ, w η (x η) := by
    rw [isotropicHarmonicOscillatorEigenfun_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
  have hLap : Δ (isotropicHarmonicOscillatorEigenfun m ω ν) x =
      ∑ μ : Fin D, deriv (deriv (w μ)) (x μ) * ∏ η ∈ Finset.univ.erase μ, w η (x η) := by
    rw [isotropicHarmonicOscillatorEigenfun_def, laplacian_euclideanSpace_prod w
      (fun μ ↦ (contDiff_harmonicOscillatorEigenfun κ (ν μ)).of_le le_top) x]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hpot : (1 / 2) * m * ω ^ 2 * ‖x‖ ^ 2 * isotropicHarmonicOscillatorEigenfun m ω ν x =
      ∑ μ : Fin D, ((1 / 2) * m * ω ^ 2 * (x μ) ^ 2 * w μ (x μ)) *
        ∏ η ∈ Finset.univ.erase μ, w η (x η) := by
    rw [EuclideanSpace.real_norm_sq_eq x, mul_assoc ((1 / 2) * m * ω ^ 2), Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hprod μ]; ring
  rw [isotropicHarmonicOscillatorOp_apply, hLap, hpot, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm (μ : Fin D) :
      -(1 / (2 * m)) * (deriv (deriv (w μ)) (x μ) * ∏ η ∈ Finset.univ.erase μ, w η (x η)) +
        ((1 / 2) * m * ω ^ 2 * (x μ) ^ 2 * w μ (x μ)) *
          ∏ η ∈ Finset.univ.erase μ, w η (x η) =
      (ω * ((ν μ : ℝ) + 1 / 2)) * isotropicHarmonicOscillatorEigenfun m ω ν x := by
    have hode := harmonicOscillatorEigenfun_ode hκ (ν μ) (x μ)
    rw [harmonicOscillatorEigenvalue_def, rpow_half_sq_mul hm hω] at hode
    have hd2 : deriv (deriv (w μ)) (x μ) =
        κ * (x μ) ^ 2 * w μ (x μ) - m * ω * (2 * (ν μ : ℝ) + 1) * w μ (x μ) := by linarith
    have hm0 : m ≠ 0 := hm.ne'
    rw [← mul_assoc (-(1 / (2 * m))), ← add_mul, hd2, hprod μ]
    dsimp only [κ]; field_simp; ring
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.sum_mul,
    harmonicOscillatorCartesianFactor_apply]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma exists_cartesian_of_quantum {D : ℕ} (hD : 1 ≤ D) (n l : ℕ) :
    ∃ ν : Fin D → ℕ,
      harmonicOscillatorCartesianFactor ν = harmonicOscillatorQuantumFactor D n l := by
  by_cases h1 : D = 1
  · subst h1; exact exists_cartesianFactor_eq_quantumFactor_one n l
  · exact exists_cartesianFactor_eq_quantumFactor_of_two_le (by omega) n l

/-- Existence of a smooth, unit-`L²`-norm eigenfunction of `Real.isotropicHarmonicOscillatorOp`
with eigenvalue `ω * harmonicOscillatorQuantumFactor D n l` for every dimension `1 ≤ D` and
quantum numbers `n, l : ℕ`. -/
theorem exists_isotropicHarmonicOscillatorEigenfun {D : ℕ} (hD : 1 ≤ D)
    {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n l : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin D) → ℝ,
      ContDiff ℝ ⊤ ψ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (ψ x) ^ 2) ∧
      (∫ x : EuclideanSpace ℝ (Fin D), (ψ x) ^ 2 = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin D),
        isotropicHarmonicOscillatorOp m ω ψ x =
          (ω * harmonicOscillatorQuantumFactor D n l) * ψ x := by
  obtain ⟨ν, hν⟩ := exists_cartesian_of_quantum hD n l
  refine ⟨isotropicHarmonicOscillatorEigenfun m ω ν,
    contDiff_isotropicHarmonicOscillatorEigenfun m ω ν,
    integrable_isotropicHarmonicOscillatorEigenfun_sq hm hω ν,
    integral_isotropicHarmonicOscillatorEigenfun_sq hm hω ν, fun x ↦ ?_⟩
  rw [← hν]; exact isotropicHarmonicOscillatorOp_eigenfun hm hω ν x

/-! ### 3. Systems of $K$ Decoupled $D$-Dimensional Isotropic Harmonic Oscillators -/

/-- Schrödinger operator for a system of `K` decoupled `D`-dimensional isotropic harmonic
oscillators with common mass `m` and oscillator frequencies `ω : Fin K → ℝ`, acting on
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ`. -/
noncomputable def decoupledHarmonicOscillatorOp {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (Ψ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ)
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) : ℝ :=
  -(1 / (2 * m)) * Δ Ψ z + (∑ i : Fin K, (1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2) * Ψ z

/-- Defining equation for `Real.decoupledHarmonicOscillatorOp`. -/
theorem decoupledHarmonicOscillatorOp_def {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (Ψ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ) :
    decoupledHarmonicOscillatorOp m ω Ψ =
      fun z ↦ -(1 / (2 * m)) * Δ Ψ z +
        (∑ i : Fin K, (1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2) * Ψ z :=
  funext fun z ↦ decoupledHarmonicOscillatorOp.eq_1 m ω Ψ z

/-- Pointwise evaluation formula for `Real.decoupledHarmonicOscillatorOp`. -/
@[simp, grind =]
theorem decoupledHarmonicOscillatorOp_apply {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (Ψ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ)
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    decoupledHarmonicOscillatorOp m ω Ψ z =
      -(1 / (2 * m)) * Δ Ψ z + (∑ i : Fin K, (1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2) * Ψ z :=
  decoupledHarmonicOscillatorOp.eq_1 m ω Ψ z

/-- Product eigenfunction for a system of `K` decoupled `D`-dimensional isotropic harmonic
oscillators with mass `m`, frequencies `ω : Fin K → ℝ`, and multi-indices
`ν : Fin K → Fin D → ℕ`. -/
noncomputable def decoupledHarmonicOscillatorEigenfun {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (ν : Fin K → Fin D → ℕ) (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) : ℝ :=
  ∏ i : Fin K, isotropicHarmonicOscillatorEigenfun m (ω i) (ν i) (z i)

/-- Defining equation for `Real.decoupledHarmonicOscillatorEigenfun`. -/
theorem decoupledHarmonicOscillatorEigenfun_def {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (ν : Fin K → Fin D → ℕ) :
    decoupledHarmonicOscillatorEigenfun m ω ν =
      fun z ↦ ∏ i : Fin K, isotropicHarmonicOscillatorEigenfun m (ω i) (ν i) (z i) :=
  funext fun z ↦ decoupledHarmonicOscillatorEigenfun.eq_1 m ω ν z

/-- Pointwise evaluation formula for `Real.decoupledHarmonicOscillatorEigenfun`. -/
@[simp, grind =]
theorem decoupledHarmonicOscillatorEigenfun_apply {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (ν : Fin K → Fin D → ℕ) (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    decoupledHarmonicOscillatorEigenfun m ω ν z =
      ∏ i : Fin K, isotropicHarmonicOscillatorEigenfun m (ω i) (ν i) (z i) :=
  decoupledHarmonicOscillatorEigenfun.eq_1 m ω ν z

private lemma contDiff_piLp_coord {K D : ℕ} (i : Fin K) :
    ContDiff ℝ ⊤ (fun z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ↦ z i) :=
  (PiLp.proj 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) i : _ →L[ℝ] _).contDiff

/-- Smoothness (`C^∞`) of decoupled harmonic oscillator product eigenfunctions. -/
theorem contDiff_decoupledHarmonicOscillatorEigenfun {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (ν : Fin K → Fin D → ℕ) :
    ContDiff ℝ ⊤ (decoupledHarmonicOscillatorEigenfun m ω ν) := by
  rw [decoupledHarmonicOscillatorEigenfun_def]
  exact contDiff_finset_prod_apply Finset.univ _ fun i _ ↦
    (contDiff_isotropicHarmonicOscillatorEigenfun m (ω i) (ν i)).comp (contDiff_piLp_coord i)

/-- Continuity of decoupled harmonic oscillator product eigenfunctions. -/
theorem continuous_decoupledHarmonicOscillatorEigenfun {K D : ℕ} (m : ℝ) (ω : Fin K → ℝ)
    (ν : Fin K → Fin D → ℕ) :
    Continuous (decoupledHarmonicOscillatorEigenfun m ω ν) :=
  (contDiff_decoupledHarmonicOscillatorEigenfun m ω ν).continuous

/-- Pointwise products of decoupled harmonic oscillator eigenfunctions are Lebesgue integrable on
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))` when `0 < m` and `∀ i, 0 < ω i`. -/
theorem integrable_decoupledHarmonicOscillatorEigenfun_mul {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν₁ ν₂ : Fin K → Fin D → ℕ) :
    Integrable (fun z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ↦
      decoupledHarmonicOscillatorEigenfun m ω ν₁ z *
        decoupledHarmonicOscillatorEigenfun m ω ν₂ z) := by
  let F : Fin K → Type := fun _ ↦ EuclideanSpace ℝ (Fin D)
  have hpi : Integrable (fun y : Fin K → EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin K,
      isotropicHarmonicOscillatorEigenfun m (ω i) (ν₁ i) (y i) *
        isotropicHarmonicOscillatorEigenfun m (ω i) (ν₂ i) (y i)) :=
    MeasureTheory.Integrable.fintype_prod fun i ↦
      integrable_isotropicHarmonicOscillatorEigenfun_mul hm (hω i) (ν₁ i) (ν₂ i)
  refine (((PiLp.volume_preserving_symm_measurableEquiv_toLp F).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (∀ i : Fin K, F i)).symm.measurableEmbedding).mpr hpi).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [decoupledHarmonicOscillatorEigenfun_apply, ← Finset.prod_mul_distrib]; rfl

/-- Squares of decoupled harmonic oscillator eigenfunctions are Lebesgue integrable. -/
theorem integrable_decoupledHarmonicOscillatorEigenfun_sq {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν : Fin K → Fin D → ℕ) :
    Integrable (fun z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ↦
      (decoupledHarmonicOscillatorEigenfun m ω ν z) ^ 2) := by
  simpa only [pow_two] using integrable_decoupledHarmonicOscillatorEigenfun_mul hm hω ν ν

/-- `L²` membership for decoupled harmonic oscillator product eigenfunctions. -/
theorem memLp_decoupledHarmonicOscillatorEigenfun {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν : Fin K → Fin D → ℕ) :
    MemLp (decoupledHarmonicOscillatorEigenfun m ω ν) 2 volume := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (continuous_decoupledHarmonicOscillatorEigenfun m ω ν).aestronglyMeasurable]
  exact integrable_decoupledHarmonicOscillatorEigenfun_sq hm hω ν

/-- **`L²`-orthonormality for decoupled oscillator systems.** For `0 < m` and `∀ i, 0 < ω i`,
the product eigenfunctions `decoupledHarmonicOscillatorEigenfun m ω ν` are orthonormal in
`L²(PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)))`. -/
theorem integral_decoupledHarmonicOscillatorEigenfun_mul {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν₁ ν₂ : Fin K → Fin D → ℕ) :
    ∫ z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)),
        decoupledHarmonicOscillatorEigenfun m ω ν₁ z *
          decoupledHarmonicOscillatorEigenfun m ω ν₂ z =
      if ν₁ = ν₂ then 1 else 0 := by
  let F : Fin K → Type := fun _ ↦ EuclideanSpace ℝ (Fin D)
  let e := (MeasurableEquiv.toLp 2 (∀ i : Fin K, F i)).symm
  let h : Fin K → EuclideanSpace ℝ (Fin D) → ℝ := fun i x ↦
    isotropicHarmonicOscillatorEigenfun m (ω i) (ν₁ i) x *
      isotropicHarmonicOscillatorEigenfun m (ω i) (ν₂ i) x
  rw [show (fun z : PiLp 2 F ↦ decoupledHarmonicOscillatorEigenfun m ω ν₁ z *
        decoupledHarmonicOscillatorEigenfun m ω ν₂ z) = fun z ↦ ∏ i : Fin K, h i (e z i) from
      funext fun z ↦ by
        simp only [decoupledHarmonicOscillatorEigenfun_apply, h, ← Finset.prod_mul_distrib]; rfl,
    (PiLp.volume_preserving_symm_measurableEquiv_toLp F).integral_comp'
      (fun y : Fin K → EuclideanSpace ℝ (Fin D) ↦ ∏ i : Fin K, h i (y i)),
    MeasureTheory.integral_fintype_prod_volume_eq_prod,
    Finset.prod_congr rfl fun i _ ↦
      integral_isotropicHarmonicOscillatorEigenfun_mul hm (hω i) (ν₁ i) (ν₂ i)]
  exact prod_ite_one_zero ν₁ ν₂

/-- Every decoupled harmonic oscillator eigenfunction has unit `L²` norm. -/
theorem integral_decoupledHarmonicOscillatorEigenfun_sq {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν : Fin K → Fin D → ℕ) :
    ∫ z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)),
      (decoupledHarmonicOscillatorEigenfun m ω ν z) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_decoupledHarmonicOscillatorEigenfun_mul hm hω ν ν

/-- **Laplacian of a product function on a Euclidean product space.** For `C²` factor functions
`φ i : EuclideanSpace ℝ (Fin D) → ℝ`, the Laplacian of `z ↦ ∏ i, φ i (z i)` on
`PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))` equals
`∑ i, Δ (φ i) (z i) * ∏ j ≠ i, φ j (z j)`. -/
theorem laplacian_piLp_prod {K D : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ)
    (hφ : ∀ i : Fin K, ContDiff ℝ 2 (φ i))
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    Δ (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ↦ ∏ i : Fin K, φ i (y i)) z =
      ∑ i : Fin K, Δ (φ i) (z i) * ∏ j ∈ Finset.univ.erase i, φ j (z j) := by
  let Ψ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ :=
    fun y ↦ ∏ i : Fin K, φ i (y i)
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_finset_prod_apply Finset.univ _ fun i _ ↦
    (hφ i).comp ((contDiff_piLp_coord i).of_le le_top)
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  let B := Pi.orthonormalBasis (fun _ : Fin K ↦ b)
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Ψ B) z,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ i) b) (z i),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [iteratedFDeriv_two_diag_eq_deriv_deriv hΨ, iteratedFDeriv_two_diag_eq_deriv_deriv (hφ i)]
  have hB : B ⟨i, μ⟩ = PiLp.single 2 i (b μ) :=
    Pi.orthonormalBasis_apply (fun _ : Fin K ↦ b) ⟨i, μ⟩
  have hline : (fun s : ℝ ↦ Ψ (z + s • B ⟨i, μ⟩)) =
      fun s : ℝ ↦ (∏ j ∈ Finset.univ.erase i, φ j (z j)) * φ i (z i + s • b μ) := by
    ext s
    rw [show Ψ (z + s • B ⟨i, μ⟩) = φ i ((z + s • B ⟨i, μ⟩) i) *
        ∏ j ∈ Finset.univ.erase i, φ j ((z + s • B ⟨i, μ⟩) j) from
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm,
      show (z + s • B ⟨i, μ⟩) i = z i + s • b μ by
        simp only [hB, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same],
      Finset.prod_congr rfl fun j hj ↦ ?_, mul_comm]
    simp only [hB, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_eq_of_ne 2 (Finset.mem_erase.mp hj).1, smul_zero, add_zero]
  rw [hline, deriv_deriv_const_mul, mul_comm]

/-- **Exact Schrödinger PDE eigenvalue equation for decoupled systems.** For `0 < m` and
`∀ i, 0 < ω i`, `decoupledHarmonicOscillatorEigenfun m ω ν` is an eigenfunction of
`decoupledHarmonicOscillatorOp m ω` with eigenvalue
`∑ i : Fin K, ω i * harmonicOscillatorCartesianFactor (ν i)`. -/
theorem decoupledHarmonicOscillatorOp_eigenfun {K D : ℕ} {m : ℝ} {ω : Fin K → ℝ}
    (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (ν : Fin K → Fin D → ℕ)
    (z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D))) :
    decoupledHarmonicOscillatorOp m ω (decoupledHarmonicOscillatorEigenfun m ω ν) z =
      (∑ i : Fin K, ω i * harmonicOscillatorCartesianFactor (ν i)) *
        decoupledHarmonicOscillatorEigenfun m ω ν z := by
  let φ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun i ↦ isotropicHarmonicOscillatorEigenfun m (ω i) (ν i)
  have hprod (i : Fin K) : decoupledHarmonicOscillatorEigenfun m ω ν z =
      φ i (z i) * ∏ j ∈ Finset.univ.erase i, φ j (z j) := by
    rw [decoupledHarmonicOscillatorEigenfun_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hLap : Δ (decoupledHarmonicOscillatorEigenfun m ω ν) z =
      ∑ i : Fin K, Δ (φ i) (z i) * ∏ j ∈ Finset.univ.erase i, φ j (z j) := by
    rw [decoupledHarmonicOscillatorEigenfun_def, laplacian_piLp_prod φ
      (fun i ↦ (contDiff_isotropicHarmonicOscillatorEigenfun m (ω i) (ν i)).of_le le_top) z]
  have hpot : (∑ i : Fin K, (1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2) *
      decoupledHarmonicOscillatorEigenfun m ω ν z =
      ∑ i : Fin K, ((1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2 * φ i (z i)) *
        ∏ j ∈ Finset.univ.erase i, φ j (z j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hprod i]; ring
  rw [decoupledHarmonicOscillatorOp_apply, hLap, hpot, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm (i : Fin K) :
      -(1 / (2 * m)) * (Δ (φ i) (z i) * ∏ j ∈ Finset.univ.erase i, φ j (z j)) +
        ((1 / 2) * m * (ω i) ^ 2 * ‖z i‖ ^ 2 * φ i (z i)) *
          ∏ j ∈ Finset.univ.erase i, φ j (z j) =
      (ω i * harmonicOscillatorCartesianFactor (ν i)) *
        decoupledHarmonicOscillatorEigenfun m ω ν z := by
    have hpde := isotropicHarmonicOscillatorOp_eigenfun hm (hω i) (ν i) (z i)
    rw [isotropicHarmonicOscillatorOp_apply] at hpde
    rw [← mul_assoc (-(1 / (2 * m))), ← add_mul, hpde, hprod i]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]

/-- Existence of a smooth, unit-`L²`-norm eigenfunction of `Real.decoupledHarmonicOscillatorOp`
with radial-angular eigenvalue `∑ i : Fin K, ω i * harmonicOscillatorQuantumFactor D (n i) (l i)`
for every dimension `1 ≤ D` and quantum-number tuples `n, l : Fin K → ℕ`. -/
theorem exists_decoupledHarmonicOscillatorEigenfun {K D : ℕ} (hD : 1 ≤ D)
    {m : ℝ} {ω : Fin K → ℝ} (hm : 0 < m) (hω : ∀ i : Fin K, 0 < ω i) (n l : Fin K → ℕ) :
    ∃ Ψ : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) → ℝ,
      ContDiff ℝ ⊤ Ψ ∧
      Integrable (fun z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)) ↦ (Ψ z) ^ 2) ∧
      (∫ z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)), (Ψ z) ^ 2 = 1) ∧
      ∀ z : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin D)),
        decoupledHarmonicOscillatorOp m ω Ψ z =
          (∑ i : Fin K, ω i * harmonicOscillatorQuantumFactor D (n i) (l i)) * Ψ z := by
  choose ν hν using fun i ↦ exists_cartesian_of_quantum hD (n i) (l i)
  refine ⟨decoupledHarmonicOscillatorEigenfun m ω ν,
    contDiff_decoupledHarmonicOscillatorEigenfun m ω ν,
    integrable_decoupledHarmonicOscillatorEigenfun_sq hm hω ν,
    integral_decoupledHarmonicOscillatorEigenfun_sq hm hω ν, fun z ↦ ?_⟩
  simp_rw [← hν]
  exact decoupledHarmonicOscillatorOp_eigenfun hm hω ν z

/-! ### 4. Concrete Non-Vacuity Witnesses (`D = 1`, `D = 3`, `K = 2`) -/

private lemma isotropicHarmonicOscillatorEigenfun_ground_zero_pos {D : ℕ} {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) :
    0 < isotropicHarmonicOscillatorEigenfun (D := D) m ω (fun _ ↦ 0) 0 := by
  rw [isotropicHarmonicOscillatorEigenfun_apply]
  refine Finset.prod_pos fun _ _ ↦ ?_
  rw [PiLp.zero_apply, harmonicOscillatorEigenfun_def, mul_zero, TauCeti.hermiteFunction_zero]
  exact mul_pos (rpow_pos_of_pos (by positivity) _) (by positivity)

/-- Non-vacuity witness (`D = 1`): the 1D ground-state eigenfunction at `m = 1, ω = 1` is
strictly positive at the origin. -/
theorem isotropicHarmonicOscillatorEigenfun_one_ground_zero_pos :
    0 < isotropicHarmonicOscillatorEigenfun (D := 1) 1 1 (fun _ ↦ 0) 0 :=
  isotropicHarmonicOscillatorEigenfun_ground_zero_pos zero_lt_one zero_lt_one

/-- Non-vacuity witness (`D = 1`): the 1D ground-state eigenfunction at `m = 1, ω = 1` satisfies
the eigenvalue equation with ground-state energy `1 / 2` at the origin. -/
theorem isotropicHarmonicOscillatorOp_one_ground_zero :
    isotropicHarmonicOscillatorOp (D := 1) 1 1
        (isotropicHarmonicOscillatorEigenfun (D := 1) 1 1 (fun _ ↦ 0)) 0 =
      (1 / 2) * isotropicHarmonicOscillatorEigenfun (D := 1) 1 1 (fun _ ↦ 0) 0 := by
  simpa [harmonicOscillatorCartesianFactor_apply] using
    isotropicHarmonicOscillatorOp_eigenfun (D := 1) zero_lt_one zero_lt_one (fun _ ↦ 0) 0

/-- Non-vacuity witness (`D = 3`): the 3D ground-state eigenfunction at `m = 1, ω = 1` is
strictly positive at the origin. -/
theorem isotropicHarmonicOscillatorEigenfun_three_ground_zero_pos :
    0 < isotropicHarmonicOscillatorEigenfun (D := 3) 1 1 (fun _ ↦ 0) 0 :=
  isotropicHarmonicOscillatorEigenfun_ground_zero_pos zero_lt_one zero_lt_one

/-- Non-vacuity witness (`D = 3`): the 3D ground-state eigenfunction at `m = 1, ω = 1` satisfies
the eigenvalue equation with ground-state energy `3 / 2` at the origin. -/
theorem isotropicHarmonicOscillatorOp_three_ground_zero :
    isotropicHarmonicOscillatorOp (D := 3) 1 1
        (isotropicHarmonicOscillatorEigenfun (D := 3) 1 1 (fun _ ↦ 0)) 0 =
      (3 / 2) * isotropicHarmonicOscillatorEigenfun (D := 3) 1 1 (fun _ ↦ 0) 0 := by
  simpa [harmonicOscillatorCartesianFactor_apply] using
    isotropicHarmonicOscillatorOp_eigenfun (D := 3) zero_lt_one zero_lt_one (fun _ ↦ 0) 0

/-- Non-vacuity witness (`K = 2, D = 3`): the ground-state eigenfunction of two decoupled
3D oscillators with frequencies `![1, 2]` and mass `1` is strictly positive at the origin. -/
theorem decoupledHarmonicOscillatorEigenfun_two_three_ground_zero_pos :
    0 < decoupledHarmonicOscillatorEigenfun (K := 2) (D := 3) 1 ![1, 2] (fun _ _ ↦ 0) 0 := by
  rw [decoupledHarmonicOscillatorEigenfun_apply]
  exact Finset.prod_pos fun i _ ↦ isotropicHarmonicOscillatorEigenfun_ground_zero_pos
    zero_lt_one (by fin_cases i <;> norm_num)

/-- Non-vacuity witness (`K = 2, D = 3`): the ground-state eigenfunction of two decoupled
3D oscillators with frequencies `![1, 2]` and mass `1` satisfies the eigenvalue equation with
total energy `9 / 2` at the origin. -/
theorem decoupledHarmonicOscillatorOp_two_three_ground_zero :
    decoupledHarmonicOscillatorOp (K := 2) (D := 3) 1 ![1, 2]
        (decoupledHarmonicOscillatorEigenfun (K := 2) (D := 3) 1 ![1, 2] (fun _ _ ↦ 0)) 0 =
      (9 / 2) *
        decoupledHarmonicOscillatorEigenfun (K := 2) (D := 3) 1 ![1, 2] (fun _ _ ↦ 0) 0 := by
  have h := decoupledHarmonicOscillatorOp_eigenfun (K := 2) (D := 3) (ω := ![1, 2])
    zero_lt_one (fun i ↦ by fin_cases i <;> norm_num) (fun _ _ ↦ 0) 0
  rw [Fin.sum_univ_two] at h
  simpa [harmonicOscillatorCartesianFactor_apply] using h.trans (by norm_num)

end Real
