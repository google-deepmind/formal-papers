module

public import PaperLib.Order.PartialOrder.Northcott.Sublevel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Interval.Set.Nat

/-!
# Schnirelman Cesàro Variance and Simultaneous Density-One Quantum Ergodicity

For a complex Hilbert space `H` equipped with an orthonormal Hilbert basis `φ : HilbertBasis ℕ ℂ H`,
a monotone sequence of eigenvalues `lam : ℕ → ℝ` tending to `+∞`, and real propagation frequencies
`ν : ℕ → ℝ`, this module formalizes:
1. **Eigenvalue counting, modal propagator, and quantum variances**: `eigenvalueCount` (bridged to
   `PaperLib.Northcott.countingFunction` via `northcott_of_tendsto_atTop` and
   `eigenvalueCount_eq_countingFunction`), `modalPropagator`, `cesaroObservable`,
   `spectralQuantumVariance`, and `indexQuantumVariance`, with complete `@[simp]` and `_def` APIs.
2. **Schnirelman Cesàro variance inequality**: for every bounded observable `A : H →L[ℂ] H`,
   `c : ℂ`, `lam 0 ≤ Λ`, and `0 < T`,
   `V_Λ(A; c) ≤ N(Λ)⁻¹ * ∑_{lam j ≤ Λ} ‖(⟨A⟩_T - c • id) (φ j)‖ ^ 2`, together with the full
   `ℂ`-valued adjoint quadratic-form identity and its real-part projection.
3. **Weyl ratio asymptotics and spectral-vs-index variance equivalence**: if
   `Λ ^ (-α) * N(Λ) → κ` with `0 < α` and `0 < κ`, then `N(lam J) / (J + 1) → 1` (and
   `N(lam (J - 1)) / J → 1`); whenever `N(lam J) / (J + 1) → 1`, one has
   `V_Λ(A; c) → 0 ↔ W_{J+1}(A; c) → 0`.
4. **Simultaneous density-one Quantum Ergodicity**: for any separable subspace
   `A_sub : Submodule ℂ (H →L[ℂ] H)` and continuous linear functional `ω_L : A_sub →L[ℂ] ℂ` whose
   spectral variance `V_Λ(a; ω_L a)` vanishes on a dense subset `A₀ ⊆ A_sub`, there exists a single
   subset `S ⊆ ℕ` of both index density `1` and spectral density `1` along which
   `⟪φ j, a (φ j)⟫_ℂ → ω_L a` simultaneously for every `a ∈ A_sub`.

## Main declarations

- `HilbertBasis.eigenvalueCount`, `HilbertBasis.finite_le_of_tendsto_atTop`,
  `HilbertBasis.northcott_of_tendsto_atTop`, `HilbertBasis.toFinset_le_eq_sublevelFinset`,
  `HilbertBasis.eigenvalueCount_eq_countingFunction`, `HilbertBasis.eigenvalueCount_pos`,
  `HilbertBasis.setOf_le_eq_Iio`, `HilbertBasis.lt_eigenvalueCount_iff`,
  `HilbertBasis.tendsto_eigenvalueCount_atTop`: eigenvalue counting function and `Northcott` API.
- `HilbertBasis.spectralQuantumVariance`, `HilbertBasis.indexQuantumVariance`,
  `HilbertBasis.spectralQuantumVariance_eq_indexQuantumVariance`: spectral and index quantum
  variances.
- `HilbertBasis.modalPropagator`, `HilbertBasis.modalPropagator_apply_basis`,
  `HilbertBasis.hasSum_modalPropagator_apply`, `HilbertBasis.continuous_modalPropagator_apply`,
  `HilbertBasis.cesaroObservable`, `HilbertBasis.inner_cesaroObservable`,
  `HilbertBasis.inner_cesaroObservable_basis_self`: modal unitary propagator and quantum Cesàro
  time average.
- `HilbertBasis.schnirelman_spectralQuantumVariance_le`,
  `HilbertBasis.sum_norm_cesaroObservable_sub_sq_eq_sum_inner_adjoint`,
  `HilbertBasis.sum_norm_cesaroObservable_sub_sq_eq_sum_re_inner_adjoint`: Schnirelman Cesàro
  variance bound and `ℂ`-valued adjoint quadratic-form identity.
- `HilbertBasis.tendsto_eigenvalueCount_div_succ_of_weyl`,
  `HilbertBasis.tendsto_eigenvalueCount_div_of_weyl`,
  `HilbertBasis.tendsto_spectralQuantumVariance_iff_indexQuantumVariance`,
  `Set.ncard_inter_Iio_eq_card_filter_range`,
  `HilbertBasis.exists_density_one_quantum_ergodicity`: Weyl ratio asymptotics, variance
  equivalence, and simultaneous density-one Quantum Ergodicity.
- `HilbertBasis.exists_nontrivial_schnirelman_variance_zero`,
  `HilbertBasis.exists_nontrivial_schnirelman_variance_pos`: positive and negative `[Nontrivial]`
  quantum variance witnesses on `ℓ²(ℕ, ℂ)`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal ComplexConjugate lp

private lemma norm_exp_neg_I_mul_freq (ν : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ))‖ = 1 := by
  have hrew : -Complex.I * (t : ℂ) * (ν j : ℂ) = ((-(t * ν j) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma tendsto_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    simpa using (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bridge identifying `(S ∩ Iio n).ncard` with `((Finset.range n).filter (· ∈ S)).card` whenever
membership in `S` is decidable. -/
theorem Set.ncard_inter_Iio_eq_card_filter_range (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    (S ∩ Iio n).ncard = ((Finset.range n).filter (· ∈ S)).card := by
  have heq : S ∩ Iio n = (((Finset.range n).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext j; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

namespace HilbertBasis

/-! ### Eigenvalue counting function and quantum variances
-/

section Counting

/-- The eigenvalue counting function `N(Λ) = #{j ∈ ℕ : lam j ≤ Λ}`, defined via `Set.ncard`. -/
def eigenvalueCount (lam : ℕ → ℝ) (Λ : ℝ) : ℕ := {j : ℕ | lam j ≤ Λ}.ncard

/-- Definitional equality for `eigenvalueCount`. -/
theorem eigenvalueCount_def (lam : ℕ → ℝ) (Λ : ℝ) :
    eigenvalueCount lam Λ = {j : ℕ | lam j ≤ Λ}.ncard := (rfl)

/-- When `lam → +∞`, `{j : ℕ | lam j ≤ Λ}` is finite for every `Λ : ℝ`. -/
theorem finite_le_of_tendsto_atTop {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) (Λ : ℝ) :
    {j : ℕ | lam j ≤ Λ}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htend (Λ + 1)).exists_forall_of_atTop
  refine (finite_Iio N).subset fun j (hj : lam j ≤ Λ) ↦ ?_
  by_contra hjN; linarith [hN j (not_lt.1 hjN)]

/-- Identification of `eigenvalueCount lam Λ` with the `Finset.card` of `{j | lam j ≤ Λ}`. -/
theorem eigenvalueCount_eq_card_toFinset {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) (Λ : ℝ) :
    eigenvalueCount lam Λ = (finite_le_of_tendsto_atTop htend Λ).toFinset.card :=
  Set.ncard_eq_toFinset_card _ (finite_le_of_tendsto_atTop htend Λ)

/-- Any sequence `lam : ℕ → ℝ` tending to `+∞` satisfies the `Northcott` finite-sublevel
property. -/
theorem northcott_of_tendsto_atTop {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) :
    Northcott lam :=
  ⟨finite_le_of_tendsto_atTop htend⟩

/-- Agreement of the sublevel `toFinset` of `lam → +∞` with
`PaperLib.Northcott.sublevelFinset lam Λ`. -/
theorem toFinset_le_eq_sublevelFinset {lam : ℕ → ℝ} [Northcott lam]
    (htend : Tendsto lam atTop atTop) (Λ : ℝ) :
    (finite_le_of_tendsto_atTop htend Λ).toFinset = PaperLib.Northcott.sublevelFinset lam Λ := by
  ext j
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, PaperLib.Northcott.mem_sublevelFinset]

/-- Agreement of `eigenvalueCount lam` with `PaperLib.Northcott.countingFunction lam` for any
Northcott sequence `lam : ℕ → ℝ`. -/
theorem eigenvalueCount_eq_countingFunction (lam : ℕ → ℝ) [Northcott lam] (Λ : ℝ) :
    eigenvalueCount lam Λ = PaperLib.Northcott.countingFunction lam Λ := by
  rw [eigenvalueCount_def, PaperLib.Northcott.countingFunction_eq_ncard]

/-- Strict positivity `0 < eigenvalueCount lam Λ` for `lam 0 ≤ Λ` when `lam → +∞`. -/
theorem eigenvalueCount_pos {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) {Λ : ℝ}
    (hΛ : lam 0 ≤ Λ) : 0 < eigenvalueCount lam Λ :=
  (Set.ncard_pos (finite_le_of_tendsto_atTop htend Λ)).2 ⟨0, hΛ⟩

/-- For monotone `lam → +∞`, `{j : ℕ | lam j ≤ Λ} = Set.Iio (eigenvalueCount lam Λ)`. -/
theorem setOf_le_eq_Iio {lam : ℕ → ℝ} (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (Λ : ℝ) : {j : ℕ | lam j ≤ Λ} = Iio (eigenvalueCount lam Λ) := by
  let s := {j : ℕ | lam j ≤ Λ}
  have hs_fin : s.Finite := finite_le_of_tendsto_atTop htend Λ
  have hsub : Iio s.ncard ⊆ s := fun x (hx : x < s.ncard) ↦ by
    by_contra hxs
    have hs_sub : s ⊆ Iio x := fun j hj ↦ by
      by_contra hjx; exact hxs (le_trans (hmono (not_lt.1 hjx)) hj)
    have hcard : s.ncard ≤ x := by
      simpa [Set.ncard_Iio_nat] using Set.ncard_le_ncard hs_sub (finite_Iio x)
    exact not_lt.2 hcard hx
  exact (Set.eq_of_subset_of_ncard_le hsub (by simp [Set.ncard_Iio_nat]) hs_fin).symm

/-- For monotone `lam → +∞`, `{j | lam j ≤ Λ}.toFinset = Finset.range (eigenvalueCount lam Λ)`. -/
theorem toFinset_le_eq_range {lam : ℕ → ℝ} (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (Λ : ℝ) :
    (finite_le_of_tendsto_atTop htend Λ).toFinset = Finset.range (eigenvalueCount lam Λ) := by
  ext j; simp [setOf_le_eq_Iio hmono htend Λ]

/-- For monotone `lam → +∞`, an index `j` lies below `eigenvalueCount lam Λ` if and only if
`lam j ≤ Λ`. -/
@[simp] theorem lt_eigenvalueCount_iff {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop) {j : ℕ} {Λ : ℝ} :
    j < eigenvalueCount lam Λ ↔ lam j ≤ Λ := by
  simpa using (Set.ext_iff.1 (setOf_le_eq_Iio hmono htend Λ) j).symm

/-- Lower bound `j + 1 ≤ eigenvalueCount lam (lam j)` for monotone `lam → +∞`. -/
theorem le_eigenvalueCount_self {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop) (j : ℕ) : j + 1 ≤ eigenvalueCount lam (lam j) :=
  Nat.succ_le_of_lt ((lt_eigenvalueCount_iff hmono htend).2 le_rfl)

/-- Divergence `eigenvalueCount lam Λ → +∞` as `Λ → +∞` for monotone `lam → +∞`. -/
theorem tendsto_eigenvalueCount_atTop {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop) : Tendsto (eigenvalueCount lam) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  exact ⟨lam M, fun _ hΛ ↦ (Nat.le_succ M).trans
    (Nat.succ_le_of_lt ((lt_eigenvalueCount_iff hmono htend).2 hΛ))⟩

end Counting

section Variances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The spectral quantum variance `V_Λ(A; c)` at energy threshold `Λ`. -/
def spectralQuantumVariance (φ : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (htend : Tendsto lam atTop atTop)
    (A : H →L[ℂ] H) (c : ℂ) (Λ : ℝ) : ℝ :=
  (eigenvalueCount lam Λ : ℝ)⁻¹ *
    ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset, ‖⟪φ j, A (φ j)⟫_ℂ - c‖ ^ 2

/-- Definitional equality for `spectralQuantumVariance`. -/
theorem spectralQuantumVariance_def (φ : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ)
    (htend : Tendsto lam atTop atTop) (A : H →L[ℂ] H) (c : ℂ) (Λ : ℝ) :
    φ.spectralQuantumVariance lam htend A c Λ =
      (eigenvalueCount lam Λ : ℝ)⁻¹ *
        ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset, ‖⟪φ j, A (φ j)⟫_ℂ - c‖ ^ 2 := (rfl)

/-- Nonnegativity of `spectralQuantumVariance`. -/
theorem spectralQuantumVariance_nonneg (φ : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ)
    (htend : Tendsto lam atTop atTop) (A : H →L[ℂ] H) (c : ℂ) (Λ : ℝ) :
    0 ≤ φ.spectralQuantumVariance lam htend A c Λ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The index quantum variance `W_J(A; c)` across the first `J` basis modes. -/
def indexQuantumVariance (φ : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (c : ℂ) (J : ℕ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ‖⟪φ j, A (φ j)⟫_ℂ - c‖ ^ 2

/-- Definitional equality for `indexQuantumVariance`. -/
theorem indexQuantumVariance_def (φ : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (c : ℂ) (J : ℕ) :
    φ.indexQuantumVariance A c J =
      (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ‖⟪φ j, A (φ j)⟫_ℂ - c‖ ^ 2 := (rfl)

/-- Nonnegativity of `indexQuantumVariance`. -/
theorem indexQuantumVariance_nonneg (φ : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (c : ℂ) (J : ℕ) :
    0 ≤ φ.indexQuantumVariance A c J :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For monotone `lam → +∞`, `V_Λ(A; c) = W_{N(Λ)}(A; c)`. -/
theorem spectralQuantumVariance_eq_indexQuantumVariance (φ : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hmono : Monotone lam) (htend : Tendsto lam atTop atTop) (A : H →L[ℂ] H) (c : ℂ) (Λ : ℝ) :
    φ.spectralQuantumVariance lam htend A c Λ =
      φ.indexQuantumVariance A c (eigenvalueCount lam Λ) := by
  rw [spectralQuantumVariance_def, indexQuantumVariance_def, toFinset_le_eq_range hmono htend Λ]

end Variances

/-! ### Modal unitary propagator and quantum Cesàro time average -/

section Propagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def diagPhaseLP (ν : ℕ → ℝ) (t : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun j ↦ Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) * f j,
          Memℓp.mono' f.memℓp fun j ↦ by rw [norm_mul, norm_exp_neg_I_mul_freq ν, one_mul]⟩
      map_add' := fun f g ↦ by ext j; exact mul_add _ (f j) (g j)
      map_smul' := fun c f ↦ by ext j; simp [mul_left_comm] }
    1 fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      refine le_of_eq ?_
      congr 2 with j
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      change ‖Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) * f j‖ ^ (2 : ℝ) = ‖f j‖ ^ (2 : ℝ)
      rw [norm_mul, norm_exp_neg_I_mul_freq ν, one_mul]

private lemma diagPhaseLP_apply (ν : ℕ → ℝ) (t : ℝ) (f : ℓ²(ℕ, ℂ)) (j : ℕ) :
    diagPhaseLP ν t f j = Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) * f j := rfl

private lemma norm_diagPhaseLP_apply (ν : ℕ → ℝ) (t : ℝ) (f : ℓ²(ℕ, ℂ)) :
    ‖diagPhaseLP ν t f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 2 with j
  rw [diagPhaseLP_apply, norm_mul, norm_exp_neg_I_mul_freq ν, one_mul]

/-- The modal unitary propagator `U(t) : H →L[ℂ] H` acting by
`U(t) u = ∑' j, exp(-i t ν_j) ⟪φ j, u⟫ • φ j`. -/
def modalPropagator (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (t : ℝ) : H →L[ℂ] H :=
  φ.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagPhaseLP ν t).comp φ.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Basis coordinate characterization of `modalPropagator` (`_def` API). -/
theorem modalPropagator_def (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (t : ℝ) (u : H) (j : ℕ) :
    φ.repr (φ.modalPropagator ν t u) j =
      Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) * ⟪φ j, u⟫_ℂ := by
  simp [modalPropagator, diagPhaseLP_apply, φ.repr_apply_apply]

/-- Action of `φ.modalPropagator ν t` on each basis vector `φ j` by phase multiplication
`exp(-i t ν j) • φ j`. -/
@[simp] theorem modalPropagator_apply_basis (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    φ.modalPropagator ν t (φ j) = Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) • φ j := by
  apply φ.repr.injective; ext k
  rw [modalPropagator_def, map_smul, FunLike.coe_smul, Pi.smul_apply, φ.repr_apply_apply,
    smul_eq_mul]
  by_cases hkj : k = j
  · subst hkj; rfl
  · have horth : ⟪φ k, φ j⟫_ℂ = 0 := φ.orthonormal.2 hkj
    simp [horth]

/-- Unconditional `HasSum` expansion of `φ.modalPropagator ν t u` along `φ`. -/
theorem hasSum_modalPropagator_apply (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (t : ℝ) (u : H) :
    HasSum (fun j : ℕ ↦ (Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) * ⟪φ j, u⟫_ℂ) • φ j)
      (φ.modalPropagator ν t u) := by
  simpa only [modalPropagator_def] using φ.hasSum_repr (φ.modalPropagator ν t u)

/-- Norm preservation `‖φ.modalPropagator ν t u‖ = ‖u‖` for every `u : H`. -/
@[simp] theorem norm_modalPropagator_apply (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (t : ℝ) (u : H) :
    ‖φ.modalPropagator ν t u‖ = ‖u‖ := by simp [modalPropagator, norm_diagPhaseLP_apply]

/-- Strong continuity `t ↦ φ.modalPropagator ν t u` for every `u : H`. -/
theorem continuous_modalPropagator_apply (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (u : H) :
    Continuous fun t : ℝ ↦ φ.modalPropagator ν t u := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦ ‖φ.modalPropagator ν t u - φ.modalPropagator ν t₀ u‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have heq (t : ℝ) : ‖φ.modalPropagator ν t u - φ.modalPropagator ν t₀ u‖ ^ 2 =
        ∑' j : ℕ, ‖(Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) -
          Complex.exp (-Complex.I * (t₀ : ℂ) * (ν j : ℂ))) * ⟪φ j, u⟫_ℂ‖ ^ 2 := by
      rw [← φ.tsum_norm_inner_sq]; refine tsum_congr fun j ↦ ?_
      rw [← φ.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
        modalPropagator_def, modalPropagator_def, sub_mul]
    simp_rw [heq]
    have hzero : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence
      ((φ.summable_norm_inner_sq u).mul_left 4)
      (fun j ↦ ?_) (Eventually.of_forall fun t j ↦ ?_)
    · have hcont : Continuous fun t : ℝ ↦
          ‖(Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) -
            Complex.exp (-Complex.I * (t₀ : ℂ) * (ν j : ℂ))) * ⟪φ j, u⟫_ℂ‖ ^ 2 := by fun_prop
      simpa using hcont.tendsto t₀
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]; gcongr
      have htri : ‖Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) -
          Complex.exp (-Complex.I * (t₀ : ℂ) * (ν j : ℂ))‖ ≤ 2 := by
        calc
          _ ≤ ‖Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ))‖ +
              ‖Complex.exp (-Complex.I * (t₀ : ℂ) * (ν j : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_exp_neg_I_mul_freq ν, norm_exp_neg_I_mul_freq ν]; norm_num
      nlinarith [norm_nonneg (Complex.exp (-Complex.I * (t : ℂ) * (ν j : ℂ)) -
        Complex.exp (-Complex.I * (t₀ : ℂ) * (ν j : ℂ)))]
  have hsqrt := hsq.sqrt; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

end Propagator

section CesaroObservable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def cesaroSesqForm (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (A : H →L[ℂ] H) (T : ℝ) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun u ↦ ((T⁻¹ : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..T, ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ
          map_add' := fun u₁ u₂ ↦ by
            have hc (w : H) : Continuous fun t : ℝ ↦
                ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t w⟫_ℂ :=
              (A.continuous.comp (φ.continuous_modalPropagator_apply ν v)).inner
                (φ.continuous_modalPropagator_apply ν w)
            simp_rw [map_add, inner_add_right]
            rw [intervalIntegral.integral_add ((hc u₁).intervalIntegrable 0 T)
              ((hc u₂).intervalIntegrable 0 T), mul_add]
          map_smul' := fun c u ↦ by
            simp_rw [map_smul, inner_smul_right, smul_eq_mul]
            rw [intervalIntegral.integral_const_mul, RingHom.id_apply, mul_left_comm] }
      map_add' := fun v₁ v₂ ↦ by
        ext u; dsimp
        have hc (v : H) : Continuous fun t : ℝ ↦
            ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ :=
          (A.continuous.comp (φ.continuous_modalPropagator_apply ν v)).inner
            (φ.continuous_modalPropagator_apply ν u)
        simp_rw [map_add, inner_add_left]
        rw [intervalIntegral.integral_add ((hc v₁).intervalIntegrable 0 T)
          ((hc v₂).intervalIntegrable 0 T), mul_add]
      map_smul' := fun c v ↦ by
        ext u; dsimp
        simp_rw [map_smul, inner_smul_left, intervalIntegral.integral_const_mul]
        simp [mul_left_comm] }
    ‖A‖ fun v u ↦ by
      dsimp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (C := ‖A‖ * ‖v‖ * ‖u‖)
        (f := fun t ↦ ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ) fun t _ ↦ by
          calc
            ‖⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ‖ ≤
                ‖A (φ.modalPropagator ν t v)‖ * ‖φ.modalPropagator ν t u‖ := norm_inner_le_norm _ _
            _ ≤ (‖A‖ * ‖φ.modalPropagator ν t v‖) * ‖φ.modalPropagator ν t u‖ := by
              gcongr; exact A.le_opNorm _
            _ = ‖A‖ * ‖v‖ * ‖u‖ := by simp
      rw [sub_zero] at hb
      calc
        |T|⁻¹ * ‖∫ t in (0 : ℝ)..T, ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ‖ ≤
            |T|⁻¹ * (‖A‖ * ‖v‖ * ‖u‖ * |T|) := by gcongr
        _ = (|T|⁻¹ * |T|) * (‖A‖ * ‖v‖ * ‖u‖) := by ring
        _ ≤ 1 * (‖A‖ * ‖v‖ * ‖u‖) := by
          gcongr; by_cases hT0 : T = 0 <;> simp [hT0]
        _ = ‖A‖ * ‖v‖ * ‖u‖ := one_mul _

/-- The quantum Cesàro time average `⟨A⟩_T : H →L[ℂ] H` of a bounded observable `A`. -/
def cesaroObservable (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (A : H →L[ℂ] H) (T : ℝ) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (cesaroSesqForm φ ν A T)

/-- Sesquilinear matrix element formula for `cesaroObservable` (`_def` API). -/
theorem inner_cesaroObservable (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ) (A : H →L[ℂ] H) (T : ℝ)
    (u v : H) :
    ⟪u, φ.cesaroObservable ν A T v⟫_ℂ =
      (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, ⟪φ.modalPropagator ν t u, A (φ.modalPropagator ν t v)⟫_ℂ := by
  have hsymm : ⟪u, (InnerProductSpace.continuousLinearMapOfBilin (cesaroSesqForm φ ν A T)) v⟫_ℂ =
      conj ⟪(InnerProductSpace.continuousLinearMapOfBilin (cesaroSesqForm φ ν A T)) v, u⟫_ℂ :=
    (inner_conj_symm u _).symm
  rw [cesaroObservable, hsymm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change conj (((T⁻¹ : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..T, ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ) = _
  have hconj_int : conj (∫ t in (0 : ℝ)..T,
      ⟪A (φ.modalPropagator ν t v), φ.modalPropagator ν t u⟫_ℂ) =
      ∫ t in (0 : ℝ)..T, ⟪φ.modalPropagator ν t u, A (φ.modalPropagator ν t v)⟫_ℂ := by
    rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun _ _ ↦ inner_conj_symm _ _
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv, hconj_int]


/-- Diagonal expectation values on basis modes are preserved by the quantum Cesàro time average
`φ.cesaroObservable ν A T` for `0 < T`. -/
@[simp] theorem inner_cesaroObservable_basis_self (φ : HilbertBasis ℕ ℂ H) (ν : ℕ → ℝ)
    (A : H →L[ℂ] H) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    ⟪φ j, φ.cesaroObservable ν A T (φ j)⟫_ℂ = ⟪φ j, A (φ j)⟫_ℂ := by
  rw [φ.inner_cesaroObservable ν A T]
  have hconst (t : ℝ) :
      ⟪φ.modalPropagator ν t (φ j), A (φ.modalPropagator ν t (φ j))⟫_ℂ = ⟪φ j, A (φ j)⟫_ℂ := by
    rw [modalPropagator_apply_basis, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', norm_exp_neg_I_mul_freq ν]; simp
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hT.ne')]

/-- **Schnirelman Cesàro variance inequality**: for any bounded observable `A`, scalar `c`,
energy threshold `lam 0 ≤ Λ`, and averaging time `0 < T`, the spectral quantum variance
`V_Λ(A; c)` is bounded above by the average squared norm of `(⟨A⟩_T - c • id) (φ j)` over
`lam j ≤ Λ`. -/
theorem schnirelman_spectralQuantumVariance_le (φ : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (htend : Tendsto lam atTop atTop) (ν : ℕ → ℝ) (A : H →L[ℂ] H) (c : ℂ) {Λ : ℝ}
    (hΛ : lam 0 ≤ Λ) {T : ℝ} (hT : 0 < T) :
    φ.spectralQuantumVariance lam htend A c Λ ≤
      (eigenvalueCount lam Λ : ℝ)⁻¹ *
        ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset,
          ‖(φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H) (φ j)‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (eigenvalueCount lam Λ : ℝ) :=
    Nat.cast_pos.2 (eigenvalueCount_pos htend hΛ)
  rw [spectralQuantumVariance_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.2 hNpos.le)
  let B_T := φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H
  have hnorm1 : ‖φ j‖ = 1 := φ.orthonormal.1 j
  have hinner : ⟪φ j, B_T (φ j)⟫_ℂ = ⟪φ j, A (φ j)⟫_ℂ - c := by
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
      φ.inner_cesaroObservable_basis_self ν A hT j, inner_self_eq_norm_sq_to_K, hnorm1]; simp
  have hcs : ‖⟪φ j, A (φ j)⟫_ℂ - c‖ ≤ ‖B_T (φ j)‖ := by
    calc
      ‖⟪φ j, A (φ j)⟫_ℂ - c‖ = ‖⟪φ j, B_T (φ j)⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖φ j‖ * ‖B_T (φ j)‖ := norm_inner_le_norm _ _
      _ = ‖B_T (φ j)‖ := by rw [hnorm1, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Complex-valued adjoint quadratic-form identity for the RHS of Schnirelman's Cesàro variance
bound, asserting both equality of real parts and vanishing of the imaginary part. -/
theorem sum_norm_cesaroObservable_sub_sq_eq_sum_inner_adjoint (φ : HilbertBasis ℕ ℂ H)
    {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) (ν : ℕ → ℝ) (A : H →L[ℂ] H)
    (c : ℂ) (Λ T : ℝ) :
    (((eigenvalueCount lam Λ : ℝ)⁻¹ *
      ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset,
        ‖(φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H) (φ j)‖ ^ 2 : ℝ) : ℂ) =
      (eigenvalueCount lam Λ : ℂ)⁻¹ *
        ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset,
          ⟪φ j, (ContinuousLinearMap.adjoint
            (φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H) *
            (φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H)) (φ j)⟫_ℂ := by
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_pow, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  rfl

/-- Real-part projection of the adjoint quadratic-form identity for the RHS of Schnirelman's Cesàro
variance bound. -/
theorem sum_norm_cesaroObservable_sub_sq_eq_sum_re_inner_adjoint (φ : HilbertBasis ℕ ℂ H)
    {lam : ℕ → ℝ} (htend : Tendsto lam atTop atTop) (ν : ℕ → ℝ) (A : H →L[ℂ] H) (c : ℂ) (Λ T : ℝ) :
    ((eigenvalueCount lam Λ : ℝ)⁻¹ *
      ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset,
        ‖(φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H) (φ j)‖ ^ 2 : ℝ) =
      (eigenvalueCount lam Λ : ℝ)⁻¹ *
        ∑ j ∈ (finite_le_of_tendsto_atTop htend Λ).toFinset,
          (⟪φ j,
            (ContinuousLinearMap.adjoint
              (φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H) *
              (φ.cesaroObservable ν A T - c • ContinuousLinearMap.id ℂ H)) (φ j)⟫_ℂ).re := by
  have hre := congrArg Complex.re
    (φ.sum_norm_cesaroObservable_sub_sq_eq_sum_inner_adjoint htend ν A c Λ T)
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum] at hre
  exact hre

end CesaroObservable

/-! ### Weyl ratio asymptotics and simultaneous density-one Quantum Ergodicity
-/

section QuantumErgodicity

/-- **Weyl power-law ratio asymptotics** (`J + 1` form): if `Λ ^ (-α) * N(Λ) → κ` with `0 < α`
and `0 < κ`, then `N(lam J) / (J + 1) → 1`. -/
theorem tendsto_eigenvalueCount_div_succ_of_weyl {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop) {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hweyl : Tendsto (fun Λ : ℝ ↦ Λ ^ (-α) * (eigenvalueCount lam Λ : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun J : ℕ ↦ (eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont_pow : ContinuousAt (fun η : ℝ ↦ (1 - η) ^ (-α)) 0 :=
    ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt
      continuousAt_const (Or.inl (by norm_num))
  have hval0 : (1 - (0 : ℝ)) ^ (-α) = 1 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont_pow (ε / 2) (half_pos hε)
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1η_pos : 0 < 1 - η := sub_pos.2 hη_lt1
  have hη_dist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hpow_gt1 : 1 < (1 - η) ^ (-α) := by
    have hinv_gt1 : 1 < (1 - η)⁻¹ := (one_lt_inv₀ h1η_pos).2 (by linarith)
    rw [Real.rpow_neg h1η_pos.le, ← Real.inv_rpow h1η_pos.le]
    exact Real.one_lt_rpow hinv_gt1 hα
  have hpow_lt : (1 - η) ^ (-α) < 1 + ε / 2 := by
    have hd := hδ hη_dist; rw [hval0, Real.dist_eq] at hd
    linarith [(abs_lt.1 hd).2, hpow_gt1]
  have htend_scaled : Tendsto (fun J : ℕ ↦ (1 - η) * lam J) atTop atTop :=
    Tendsto.const_mul_atTop h1η_pos htend
  have hnum : Tendsto (fun J : ℕ ↦ (lam J) ^ (-α) * (eigenvalueCount lam (lam J) : ℝ))
      atTop (𝓝 κ) := hweyl.comp htend
  have hden : Tendsto
      (fun J : ℕ ↦ (lam J) ^ (-α) * (eigenvalueCount lam ((1 - η) * lam J) : ℝ))
      atTop (𝓝 ((1 - η) ^ α * κ)) := by
    refine ((hweyl.comp htend_scaled).const_mul ((1 - η) ^ α)).congr' ?_
    filter_upwards [htend.eventually_gt_atTop 0] with J hJpos
    dsimp
    have h1 : (1 - η) ^ α * ((1 - η) ^ (-α) * lam J ^ (-α)) = lam J ^ (-α) := by
      rw [← mul_assoc, ← Real.rpow_add h1η_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [Real.mul_rpow h1η_pos.le hJpos.le, ← mul_assoc, h1]
  have hden_ne : (1 - η) ^ α * κ ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos h1η_pos α).ne' hκ.ne'
  have hlim_eq : κ / ((1 - η) ^ α * κ) = (1 - η) ^ (-α) := by
    have h1 : κ / ((1 - η) ^ α * κ) = 1 / (1 - η) ^ α := by
      simpa using mul_div_mul_right 1 ((1 - η) ^ α) hκ.ne'
    rw [h1, one_div, ← Real.rpow_neg h1η_pos.le]
  have hquot : Tendsto
      (fun J : ℕ ↦ ((lam J) ^ (-α) * (eigenvalueCount lam (lam J) : ℝ)) /
        ((lam J) ^ (-α) * (eigenvalueCount lam ((1 - η) * lam J) : ℝ)))
      atTop (𝓝 ((1 - η) ^ (-α))) := hlim_eq ▸ hnum.div hden hden_ne
  have hev_lt := (tendsto_order.1 hquot).2 (1 + ε) (by linarith)
  obtain ⟨J₀, hJ₀⟩ := (htend.eventually_gt_atTop 0 |>.and
    (htend_scaled.eventually_ge_atTop (lam 0)) |>.and hev_lt).exists_forall_of_atTop
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨⟨hlam_pos, hscaled_ge0⟩, hq_lt⟩ := hJ₀ J hJ
  have hN_ge : ((J + 1 : ℝ)) ≤ (eigenvalueCount lam (lam J) : ℝ) := by
    exact_mod_cast le_eigenvalueCount_self hmono htend J
  have hlow : 1 ≤ (eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ)) :=
    (one_le_div (by positivity)).2 hN_ge
  have hN_lt : eigenvalueCount lam ((1 - η) * lam J) ≤ J := by
    by_contra hlt
    have hlam_le := (lt_eigenvalueCount_iff hmono htend).1 (not_le.1 hlt)
    nlinarith
  have hN_pos : 0 < (eigenvalueCount lam ((1 - η) * lam J) : ℝ) :=
    Nat.cast_pos.2 (eigenvalueCount_pos htend hscaled_ge0)
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hlam_pos (-α)).ne'] at hq_lt
  have hhigh : (eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ)) < 1 + ε :=
    lt_of_le_of_lt (by gcongr; exact_mod_cast Nat.le_succ_of_le hN_lt) hq_lt
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

/-- `J - 1` indexing variant of Weyl ratio asymptotics: `N(lam (J - 1)) / J → 1` as `J → +∞`. -/
theorem tendsto_eigenvalueCount_div_of_weyl {lam : ℕ → ℝ} (hmono : Monotone lam)
    (htend : Tendsto lam atTop atTop) {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hweyl : Tendsto (fun Λ : ℝ ↦ Λ ^ (-α) * (eigenvalueCount lam Λ : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun J : ℕ ↦ (eigenvalueCount lam (lam (J - 1)) : ℝ) / (J : ℝ)) atTop (𝓝 1) := by
  have hsucc := tendsto_eigenvalueCount_div_succ_of_weyl hmono htend hα hκ hweyl
  refine (hsucc.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with J hJ
  dsimp only [Function.comp_apply]
  have hcast : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by exact_mod_cast Nat.sub_add_cancel hJ
  rw [hcast]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Equivalence of spectral and index quantum variance vanishing**: whenever
`N(lam J) / (J + 1) → 1`, vanishing of `V_Λ(A; c)` as `Λ → +∞` is equivalent to vanishing of
`W_{J+1}(A; c)` as `J → ∞`. -/
theorem tendsto_spectralQuantumVariance_iff_indexQuantumVariance (φ : HilbertBasis ℕ ℂ H)
    {lam : ℕ → ℝ} (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (hratio : Tendsto (fun J : ℕ ↦ (eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1))
    (A : H →L[ℂ] H) (c : ℂ) :
    Tendsto (φ.spectralQuantumVariance lam htend A c) atTop (𝓝 0) ↔
      Tendsto (fun J : ℕ ↦ φ.indexQuantumVariance A c (J + 1)) atTop (𝓝 0) := by
  constructor
  · intro hV
    have hprod : Tendsto
        (fun J : ℕ ↦ ((eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ))) *
          φ.spectralQuantumVariance lam htend A c (lam J))
        atTop (𝓝 0) := by
      have hm := hratio.mul (hV.comp htend)
      rw [mul_zero] at hm
      exact hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun J ↦ φ.indexQuantumVariance_nonneg A c (J + 1))
      (Eventually.of_forall fun J ↦ ?_)
    have hNJ_ge : J + 1 ≤ eigenvalueCount lam (lam J) := le_eigenvalueCount_self hmono htend J
    have hNJ_pos : (0 : ℝ) < (eigenvalueCount lam (lam J) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos J) hNJ_ge
    rw [φ.spectralQuantumVariance_eq_indexQuantumVariance hmono htend A c (lam J),
      indexQuantumVariance_def, indexQuantumVariance_def, ← mul_assoc,
      div_mul_eq_mul_div, mul_inv_cancel₀ hNJ_pos.ne', one_div, Nat.cast_add, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNJ_ge) fun _ _ _ ↦ sq_nonneg _
  · intro hW
    have hW_all : Tendsto (φ.indexQuantumVariance A c) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).1 hW
    exact (hW_all.comp (tendsto_eigenvalueCount_atTop hmono htend)).congr fun Λ ↦
      (φ.spectralQuantumVariance_eq_indexQuantumVariance hmono htend A c Λ).symm

private lemma exists_seq_dense_in_sub {α : Type*} [PseudoMetricSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {s : Set α} (hs : Dense s) :
    ∃ a : ℕ → α, (∀ m, a m ∈ s) ∧ ∀ x : α, ∀ ε > 0, ∃ m, dist x (a m) < ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq α
  have hex (p : ℕ × ℕ) : ∃ y ∈ s, dist (u p.1) y < 1 / ((p.2 : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (hs (u p.1)) _ (by positivity)
  choose y hy_mem hy_dist using hex
  refine ⟨fun m ↦ y m.unpair, fun m ↦ hy_mem m.unpair, fun x ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ((k : ℝ) + 1) < ε / 2 := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨z, ⟨n, rfl⟩, hxz⟩ := Metric.mem_closure_iff.1 (hu x) (ε / 2) (half_pos hε)
  refine ⟨Nat.pair n k, ?_⟩
  dsimp only
  rw [Nat.unpair_pair]
  exact (dist_triangle x (u n) (y (n, k))).trans_lt
    ((add_lt_add hxz (hy_dist (n, k))).trans (by linarith))

private lemma dyadic_block_markov_ncard_le {N : ℕ → ℕ} (hN_strict : StrictMono N)
    {δ : ℕ → ℕ → ℝ} (hδ_nonneg : ∀ r j, 0 ≤ δ r j)
    (hN_bound : ∀ r L, N r ≤ L →
      (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, δ r j < (1 / 4 : ℝ) ^ (r + 1))
    (r K : ℕ) :
    (({j : ℕ | N r ≤ j ∧ j < N (r + 1) ∧ (1 / 2 : ℝ) ^ (r + 1) ≤ δ r j} ∩ Iio K).ncard : ℝ) ≤
      (1 / 2 : ℝ) ^ (r + 1) * (K : ℝ) := by
  classical
  let Bseg_r : Set ℕ := {j : ℕ | N r ≤ j ∧ j < N (r + 1) ∧ (1 / 2 : ℝ) ^ (r + 1) ≤ δ r j}
  rcases le_or_gt K (N r) with hKN | hKN
  · have hemp : Bseg_r ∩ Iio K = ∅ := by
      ext j
      simp only [Bseg_r, mem_inter_iff, mem_ofPred_eq, mem_Iio, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hj1, -⟩, hjK⟩; omega
    change ((Bseg_r ∩ Iio K).ncard : ℝ) ≤ _
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  · let L : ℕ := min K (N (r + 1))
    have hNr_lt_L : N r < L := lt_min hKN (hN_strict (Nat.lt_succ_self r))
    let F : Finset ℕ := (Finset.range L).filter fun j ↦ (1 / 2 : ℝ) ^ (r + 1) ≤ δ r j
    have hsub : Bseg_r ∩ Iio K ⊆ (F : Set ℕ) := fun j ⟨⟨_, hj2, hj3⟩, hjK⟩ ↦
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_min hjK hj2), hj3⟩)
    have hcard_le : ((Bseg_r ∩ Iio K).ncard : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hsub F.finite_toSet).trans (by simp)
    have hcheb : (F.card : ℝ) * (1 / 2 : ℝ) ^ (r + 1) ≤ ∑ j ∈ Finset.range L, δ r j := by
      calc
        (F.card : ℝ) * (1 / 2 : ℝ) ^ (r + 1) = ∑ _j ∈ F, (1 / 2 : ℝ) ^ (r + 1) := by simp
        _ ≤ ∑ j ∈ F, δ r j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.1 hj).2
        _ ≤ ∑ j ∈ Finset.range L, δ r j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            hδ_nonneg r j
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hNr_lt_L
    have hsum_lt : ∑ j ∈ Finset.range L, δ r j ≤ (1 / 4 : ℝ) ^ (r + 1) * (L : ℝ) := by
      have hb := (inv_mul_lt_iff₀ hL_pos).1 (hN_bound r L hNr_lt_L.le)
      linarith
    have hF_le : (F.card : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) * (L : ℝ) := by
      have hmul_eq : (1 / 4 : ℝ) ^ (r + 1) * (L : ℝ) =
          ((1 / 2 : ℝ) ^ (r + 1) * (L : ℝ)) * (1 / 2 : ℝ) ^ (r + 1) := by
        rw [mul_right_comm, ← mul_pow]; norm_num
      exact le_of_mul_le_mul_right (hcheb.trans (hmul_eq ▸ hsum_lt)) (by positivity)
    have hL_le_K : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast min_le_left K (N (r + 1))
    exact hcard_le.trans (hF_le.trans (by gcongr))

private lemma tendsto_ncard_badSet_div_zero {N : ℕ → ℕ} (hN_strict : StrictMono N)
    (hN_ge_succ : ∀ k, k + 1 ≤ N k) {Bseg : ℕ → Set ℕ}
    (hBseg_bounds : ∀ r j, j ∈ Bseg r → N r ≤ j ∧ j < N (r + 1))
    (hseg_markov : ∀ r K, ((Bseg r ∩ Iio K).ncard : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) * (K : ℝ)) :
    Tendsto (fun L : ℕ ↦
      (((Iio (N 0) ∪ ⋃ k : ℕ, Bseg k) ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
  let B : Set ℕ := Iio (N 0) ∪ ⋃ k : ℕ, Bseg k
  change Tendsto (fun L : ℕ ↦ ((B ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, (1 / 2 : ℝ) ^ r₀ < ε / 2 :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
  let Nr₀ : ℕ := N r₀
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (Nat.cast Nr₀ / (ε / 2))
  refine ⟨max L₀ 1, fun L hL ↦ ?_⟩
  have hL_ge1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
  have hdiv_lt : (Nat.cast Nr₀ : ℝ) / (L : ℝ) < ε / 2 := by
    refine (div_lt_iff₀ hL_pos).2 ?_
    have h1 : (Nat.cast Nr₀ : ℝ) < (L₀ : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).1 hL₀
    have h2 : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_left _ _).trans hL
    nlinarith
  have hcov : B ∩ Iio L ⊆ Iio Nr₀ ∪ ⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L) := by
    rintro j ⟨hjB, hjL⟩
    rcases hjB with hj0 | hjU
    · exact Or.inl (lt_of_lt_of_le hj0 (hN_strict.monotone (Nat.zero_le r₀)))
    · obtain ⟨r, hjr⟩ := mem_iUnion.1 hjU
      have hbds := hBseg_bounds r j hjr
      by_cases hrr₀ : r < r₀
      · exact Or.inl (lt_of_lt_of_le hbds.2 (hN_strict.monotone (Nat.succ_le_of_lt hrr₀)))
      · refine Or.inr (mem_iUnion₂.2 ⟨r, Finset.mem_Ico.2 ⟨not_lt.1 hrr₀, ?_⟩, hjr, hjL⟩)
        exact lt_of_le_of_lt ((Nat.le_of_succ_le (hN_ge_succ r)).trans hbds.1) hjL
  have hfin_u : (⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L)).Finite :=
    (Finset.Ico r₀ L).finite_toSet.biUnion fun _ _ ↦ (finite_Iio L).subset inter_subset_right
  have hncard_le : (B ∩ Iio L).ncard ≤
      Nr₀ + ∑ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L).ncard := by
    calc
      (B ∩ Iio L).ncard ≤ (Iio Nr₀ ∪ ⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L)).ncard :=
        Set.ncard_le_ncard hcov ((finite_Iio Nr₀).union hfin_u)
      _ ≤ (Iio Nr₀).ncard + (⋃ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L)).ncard :=
        Set.ncard_union_le _ _
      _ ≤ Nr₀ + ∑ r ∈ Finset.Ico r₀ L, (Bseg r ∩ Iio L).ncard := by
        rw [Set.ncard_Iio_nat]
        refine Nat.add_le_add_left ?_ _
        have hbi : ∀ t : Finset ℕ,
            (⋃ r ∈ t, (Bseg r ∩ Iio L)).ncard ≤ ∑ r ∈ t, (Bseg r ∩ Iio L).ncard := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert has]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        exact hbi (Finset.Ico r₀ L)
  have hgeom : ∑ r ∈ Finset.Ico r₀ L, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r₀ := by
    rcases lt_or_ge r₀ L with hlt | hge
    · have htel : ∀ m : ℕ, r₀ ≤ m →
          ∑ r ∈ Finset.Ico r₀ m, (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r₀ - (1 / 2 : ℝ) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      rw [htel L hlt.le]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L]
    · rw [Finset.Ico_eq_empty (not_lt.2 hge), Finset.sum_empty]; positivity
  have hB_real : ((B ∩ Iio L).ncard : ℝ) ≤ (Nat.cast Nr₀ : ℝ) + (1 / 2 : ℝ) ^ r₀ * (L : ℝ) := by
    have h1 : ((B ∩ Iio L).ncard : ℝ) ≤
        (Nat.cast Nr₀ : ℝ) + ∑ r ∈ Finset.Ico r₀ L, ((Bseg r ∩ Iio L).ncard : ℝ) := by
      exact_mod_cast hncard_le
    have h2 : ∑ r ∈ Finset.Ico r₀ L, ((Bseg r ∩ Iio L).ncard : ℝ) ≤
        (1 / 2 : ℝ) ^ r₀ * (L : ℝ) := by
      calc
        ∑ r ∈ Finset.Ico r₀ L, ((Bseg r ∩ Iio L).ncard : ℝ) ≤
            ∑ r ∈ Finset.Ico r₀ L, (1 / 2 : ℝ) ^ (r + 1) * (L : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ hseg_markov r L
        _ = (∑ r ∈ Finset.Ico r₀ L, (1 / 2 : ℝ) ^ (r + 1)) * (L : ℝ) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ r₀ * (L : ℝ) := by gcongr
    linarith
  have hquot_le : ((B ∩ Iio L).ncard : ℝ) / (L : ℝ) ≤
      (Nat.cast Nr₀ : ℝ) / (L : ℝ) + (1 / 2 : ℝ) ^ r₀ := by
    have hdiv := div_le_div_of_nonneg_right hB_real hL_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hdiv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

private lemma exists_density_one_of_cesaro_zero {d : ℕ → ℕ → ℝ} (hd_nonneg : ∀ m j, 0 ≤ d m j)
    (hd_cesaro : ∀ m,
      Tendsto (fun J : ℕ ↦ ((J + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (J + 1), d m j) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) ∧
      ∀ m : ℕ, Tendsto (fun j : S ↦ d m j.val) atTop (𝓝 0) := by
  let δ : ℕ → ℕ → ℝ := fun k j ↦ ∑ m ∈ Finset.range (k + 1), d m j
  have hδ_nonneg (k j : ℕ) : 0 ≤ δ k j := Finset.sum_nonneg fun m _ ↦ hd_nonneg m j
  have hδ_cesaro (k : ℕ) :
      Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, δ k j) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsum : Tendsto (fun J : ℕ ↦ ∑ m ∈ Finset.range (k + 1),
        (((J + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (J + 1), d m j)) atTop (𝓝 0) :=
      tendsto_sum_zero (Finset.range (k + 1)) fun m _ ↦ hd_cesaro m
    refine hsum.congr fun J ↦ ?_
    dsimp only [δ]; push_cast; rw [Finset.sum_comm, Finset.mul_sum]
  have hexM (k : ℕ) : ∃ M : ℕ, 1 ≤ M ∧ ∀ L ≥ M,
      (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, δ k j < (1 / 4 : ℝ) ^ (k + 1) := by
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
    obtain ⟨M₀, hM₀⟩ := ((tendsto_order.1 (hδ_cesaro k)).2 _ hpow_pos).exists_forall_of_atTop
    exact ⟨max M₀ 1, le_max_right _ _, fun L hL ↦ hM₀ L ((le_max_left _ _).trans hL)⟩
  choose M hM_ge1 hM_bound using hexM
  let N : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hN_ge_M (k : ℕ) : M k ≤ N k := by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hN_ge_succ (k : ℕ) : k + 1 ≤ N k := by
    induction k with
    | zero => exact hM_ge1 0
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN_strict (Nat.lt_succ_self k)))
  let Bseg : ℕ → Set ℕ :=
    fun k ↦ {j : ℕ | N k ≤ j ∧ j < N (k + 1) ∧ (1 / 2 : ℝ) ^ (k + 1) ≤ δ k j}
  let B : Set ℕ := Iio (N 0) ∪ ⋃ k : ℕ, Bseg k
  let S : Set ℕ := Bᶜ
  have hB_tendsto : Tendsto (fun L : ℕ ↦ ((B ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_ncard_badSet_div_zero hN_strict hN_ge_succ (fun _ _ hj ↦ ⟨hj.1, hj.2.1⟩)
      (dyadic_block_markov_ncard_le hN_strict hδ_nonneg fun r L hL ↦
        hM_bound r L ((hN_ge_M r).trans hL))
  have hS_dens : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun L : ℕ ↦ (1 : ℝ) - ((B ∩ Iio L).ncard : ℝ) / (L : ℝ))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hB_tendsto
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_pos : (L : ℝ) ≠ 0 := by positivity
    have hunion : (S ∩ Iio L) ∪ (B ∩ Iio L) = Iio L := by
      ext j
      simp only [S, mem_union, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hj ↦
        (Classical.em (j ∈ B)).elim (fun hjB ↦ Or.inr ⟨hjB, hj⟩) (fun hjB ↦ Or.inl ⟨hjB, hj⟩)⟩
    have hdisj : Disjoint (S ∩ Iio L) (B ∩ Iio L) :=
      disjoint_compl_left.mono inter_subset_left inter_subset_left
    have hsum_card : (S ∩ Iio L).ncard + (B ∩ Iio L).ncard = L := by
      rw [← Set.ncard_union_eq hdisj ((finite_Iio L).subset inter_subset_right)
        ((finite_Iio L).subset inter_subset_right), hunion, Set.ncard_Iio_nat]
    have hcast : ((S ∩ Iio L).ncard : ℝ) = (L : ℝ) - ((B ∩ Iio L).ncard : ℝ) :=
      eq_sub_of_add_eq (by exact_mod_cast hsum_card)
    rw [hcast, sub_div, div_self hL_pos]
  have hS_inf : S.Infinite := by
    intro hfin
    have hupper : Tendsto (fun L : ℕ ↦ (S.ncard : ℝ) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (S.ncard : ℝ)
    have hlim0 : Tendsto (fun L : ℕ ↦ ((S ∩ Iio L).ncard : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun L ↦ ?_)
      have hcard_le : ((S ∩ Iio L).ncard : ℝ) ≤ (S.ncard : ℝ) :=
        Nat.cast_le.2 (Set.ncard_le_ncard inter_subset_left hfin)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hcard_le (inv_nonneg.2 (Nat.cast_nonneg L))
    exact zero_ne_one (tendsto_nhds_unique hlim0 hS_dens)
  refine ⟨S, hS_dens, fun m ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 / 2 : ℝ) ^ r < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let k₀ : ℕ := max m r
  obtain ⟨s₀, hs₀S, hs₀_gt⟩ := hS_inf.exists_gt (N k₀)
  have : Nonempty S := ⟨⟨s₀, hs₀S⟩⟩
  refine eventually_atTop.2 ⟨⟨s₀, hs₀S⟩, fun j (hj : s₀ ≤ j.val) ↦ ?_⟩
  have hj_ge : N k₀ ≤ j.val := le_trans hs₀_gt.le hj
  have hj_ge0 : N 0 ≤ j.val := le_trans (hN_strict.monotone (Nat.zero_le k₀)) hj_ge
  have hex_k : ∃ k : ℕ, N k ≤ j.val ∧ j.val < N (k + 1) := by
    have hbd : ∀ n : ℕ, j.val < N n → ∃ k : ℕ, N k ≤ j.val ∧ j.val < N (k + 1) := by
      intro n
      induction n with
      | zero => intro hlt; exact absurd hlt (not_lt.2 hj_ge0)
      | succ n ih =>
        intro hlt
        rcases le_or_gt (N n) j.val with hle | hgt
        · exact ⟨n, hle, hlt⟩
        · exact ih hgt
    exact hbd (j.val + 1) (lt_of_lt_of_le (Nat.lt_succ_self j.val)
      ((Nat.le_succ _).trans (hN_ge_succ (j.val + 1))))
  obtain ⟨k, hk_spec, hk_lt⟩ := hex_k
  have hk₀_le_k : k₀ ≤ k :=
    Nat.lt_succ_iff.1 (hN_strict.lt_iff_lt.1 (lt_of_le_of_lt hj_ge hk_lt))
  have hm_le_k : m ≤ k := (le_max_left m r).trans hk₀_le_k
  have hr_le_k : r ≤ k := (le_max_right m r).trans hk₀_le_k
  have hj_not_Bseg : j.val ∉ Bseg k := fun hmem ↦ j.property (Or.inr (mem_iUnion.2 ⟨k, hmem⟩))
  have hδ_lt : δ k j.val < (1 / 2 : ℝ) ^ (k + 1) := by
    by_contra hge; exact hj_not_Bseg ⟨hk_spec, hk_lt, not_lt.1 hge⟩
  have hd_le_δ : d m j.val ≤ δ k j.val :=
    Finset.single_le_sum (fun n _ ↦ hd_nonneg n j.val)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm_le_k))
  have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hr_le_k.trans (Nat.le_succ k))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg m j.val)]
  exact lt_of_le_of_lt (le_trans (le_of_lt (lt_of_le_of_lt hd_le_δ hδ_lt)) hpow_le) hr

/-- **Simultaneous density-one Quantum Ergodicity**: for any separable subspace `A_sub` of bounded
observables and continuous linear functional `ω_L` whose spectral variance vanishes on a dense
subset `A₀ ⊆ A_sub`, there exists a single subset `S ⊆ ℕ` of index density `1` and spectral
density `1` along which `⟪φ j, a (φ j)⟫_ℂ → ω_L a` simultaneously for every `a ∈ A_sub`. -/
theorem exists_density_one_quantum_ergodicity (φ : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hmono : Monotone lam) (htend : Tendsto lam atTop atTop)
    (hratio : Tendsto (fun J : ℕ ↦ (eigenvalueCount lam (lam J) : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1))
    (A_sub : Submodule ℂ (H →L[ℂ] H)) [TopologicalSpace.SeparableSpace A_sub]
    (ω_L : A_sub →L[ℂ] ℂ) {A₀ : Set A_sub} (hA₀ : Dense A₀)
    (hV : ∀ a ∈ A₀, Tendsto (φ.spectralQuantumVariance lam htend a.val (ω_L a)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) / (eigenvalueCount lam Λ : ℝ))
        atTop (𝓝 1) ∧
      ∀ a : A_sub, Tendsto (fun j : S ↦ ⟪φ j.val, a.val (φ j.val)⟫_ℂ) atTop (𝓝 (ω_L a)) := by
  obtain ⟨a_seq, ha_mem, ha_approx⟩ := exists_seq_dense_in_sub hA₀
  let d : ℕ → ℕ → ℝ := fun m j ↦ ‖⟪φ j, (a_seq m).val (φ j)⟫_ℂ - ω_L (a_seq m)‖ ^ 2
  have hd_cesaro (m : ℕ) :
      Tendsto (fun J : ℕ ↦ ((J + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (J + 1), d m j) atTop (𝓝 0) := by
    have hW := (φ.tendsto_spectralQuantumVariance_iff_indexQuantumVariance hmono htend hratio
      (a_seq m).val (ω_L (a_seq m))).1 (hV (a_seq m) (ha_mem m))
    refine hW.congr fun J ↦ ?_
    simp [indexQuantumVariance_def, d, Nat.cast_add, Nat.cast_one]
  obtain ⟨S, hS_dens_L, hS_seq⟩ :=
    exists_density_one_of_cesaro_zero (fun _ _ ↦ sq_nonneg _) hd_cesaro
  have hS_idx :
      Tendsto (fun J : ℕ ↦ ((S ∩ Iio (J + 1)).ncard : ℝ) / ((J + 1 : ℝ))) atTop (𝓝 1) := by
    refine (hS_dens_L.comp (tendsto_add_atTop_nat 1)).congr fun J ↦ ?_
    dsimp only [Function.comp_apply]; push_cast; rfl
  have hS_spec :
      Tendsto (fun Λ : ℝ ↦ ((S ∩ {j : ℕ | lam j ≤ Λ}).ncard : ℝ) / (eigenvalueCount lam Λ : ℝ))
        atTop (𝓝 1) := by
    simp_rw [setOf_le_eq_Iio hmono htend]
    exact hS_dens_L.comp (tendsto_eigenvalueCount_atTop hmono htend)
  refine ⟨S, hS_idx, hS_spec, fun a ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := 1 + ‖ω_L‖
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg ω_L)
  obtain ⟨m, hm_dist⟩ := ha_approx a (ε / (2 * C)) (by positivity)
  rw [dist_eq_norm] at hm_dist
  have hseq_norm : Tendsto (fun j : S ↦ ‖⟪φ j.val, (a_seq m).val (φ j.val)⟫_ℂ - ω_L (a_seq m)‖)
      atTop (𝓝 0) := by
    have hsqrt := (hS_seq m).sqrt; rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
  filter_upwards [(tendsto_order.1 hseq_norm).2 (ε / 2) (half_pos hε)] with j hj
  rw [dist_eq_norm]
  have hsplit : ⟪φ j.val, a.val (φ j.val)⟫_ℂ - ω_L a =
      ⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ +
        (⟪φ j.val, (a_seq m).val (φ j.val)⟫_ℂ - ω_L (a_seq m)) -
        ω_L (a - a_seq m) := by
    rw [sub_apply, inner_sub_right, map_sub]; ring
  have h1 : ‖⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ‖ ≤ ‖a - a_seq m‖ := by
    calc
      ‖⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ‖ ≤
          ‖φ j.val‖ * ‖(a.val - (a_seq m).val) (φ j.val)‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ j.val‖ * (‖a.val - (a_seq m).val‖ * ‖φ j.val‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖a - a_seq m‖ := by rw [φ.orthonormal.1 j.val, mul_one, one_mul]; rfl
  have h2 : ‖ω_L (a - a_seq m)‖ ≤ ‖ω_L‖ * ‖a - a_seq m‖ := ω_L.le_opNorm _
  have hbound : ‖⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ‖ + ‖ω_L (a - a_seq m)‖ < ε / 2 := by
    calc
      _ ≤ ‖a - a_seq m‖ + ‖ω_L‖ * ‖a - a_seq m‖ := add_le_add h1 h2
      _ = C * ‖a - a_seq m‖ := by simp [C]; ring
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hm_dist hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  calc
    ‖⟪φ j.val, a.val (φ j.val)⟫_ℂ - ω_L a‖ ≤
        ‖⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ +
          (⟪φ j.val, (a_seq m).val (φ j.val)⟫_ℂ - ω_L (a_seq m))‖ + ‖ω_L (a - a_seq m)‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    _ ≤ ‖⟪φ j.val, (a.val - (a_seq m).val) (φ j.val)⟫_ℂ‖ +
          ‖⟪φ j.val, (a_seq m).val (φ j.val)⟫_ℂ - ω_L (a_seq m)‖ + ‖ω_L (a - a_seq m)‖ := by
      gcongr; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end QuantumErgodicity

/-! ### Non-vacuity witnesses for quantum variances -/

section VarianceWitnesses

/-- Positive quantum variance witness: on the nontrivial Hilbert space `ℓ²(ℕ, ℂ)` with
`lam j = j + 1`, the identity observable has vanishing spectral and index quantum variance around
`c = 1`. -/
theorem exists_nontrivial_schnirelman_variance_zero :
    Nontrivial ℓ²(ℕ, ℂ) ∧
      ∃ (φ : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (lam : ℕ → ℝ) (htend : Tendsto lam atTop atTop),
        Monotone lam ∧ (∀ j, 0 ≤ lam j) ∧
          Tendsto (φ.spectralQuantumVariance lam htend (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) 1)
            atTop (𝓝 0) ∧
          Tendsto (fun J : ℕ ↦
            φ.indexQuantumVariance (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) 1 (J + 1))
            atTop (𝓝 0) := by
  let φ : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
  let lam : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  have htend : Tendsto lam atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hmono : Monotone lam := fun _ _ hij ↦ by
    dsimp [lam]; exact_mod_cast Nat.add_le_add_right hij 1
  have hterm (j : ℕ) : ‖⟪φ j, ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) (φ j)⟫_ℂ - 1‖ ^ 2 = 0 := by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, φ.orthonormal.1 j]
    simp
  refine ⟨⟨⟨φ 0, 0, φ.orthonormal.ne_zero 0⟩⟩, φ, lam, htend, hmono, fun _ ↦ by positivity, ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun Λ ↦ ?_
    rw [spectralQuantumVariance_def]
    simp_rw [hterm, Finset.sum_const_zero, mul_zero]
  · refine tendsto_const_nhds.congr fun J ↦ ?_
    rw [indexQuantumVariance_def]
    simp_rw [hterm, Finset.sum_const_zero, mul_zero]

/-- Negative quantum variance witness: on the nontrivial Hilbert space `ℓ²(ℕ, ℂ)` with
`lam j = j + 1`, the identity observable does not have vanishing spectral quantum variance around
`c = 0` (`V_Λ(id; 0) = 1` for all `Λ ≥ 1`). -/
theorem exists_nontrivial_schnirelman_variance_pos :
    Nontrivial ℓ²(ℕ, ℂ) ∧
      ∃ (φ : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) (lam : ℕ → ℝ) (htend : Tendsto lam atTop atTop),
        Monotone lam ∧ (∀ j, 0 ≤ lam j) ∧
          ¬ Tendsto (φ.spectralQuantumVariance lam htend (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) 0)
            atTop (𝓝 0) := by
  let φ : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
  let lam : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  have htend : Tendsto lam atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hmono : Monotone lam := fun _ _ hij ↦ by
    dsimp [lam]; exact_mod_cast Nat.add_le_add_right hij 1
  have hterm (j : ℕ) : ‖⟪φ j, ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) (φ j)⟫_ℂ - 0‖ ^ 2 = 1 := by
    rw [sub_zero, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, φ.orthonormal.1 j]
    simp
  refine ⟨⟨⟨φ 0, 0, φ.orthonormal.ne_zero 0⟩⟩, φ, lam, htend, hmono, fun _ ↦ by positivity, ?_⟩
  intro hlim
  have hlim1 : Tendsto (φ.spectralQuantumVariance lam htend (ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) 0)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (lam 0)] with Λ hΛ
    have hpos : (eigenvalueCount lam Λ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (eigenvalueCount_pos htend hΛ).ne'
    rw [φ.spectralQuantumVariance_eq_indexQuantumVariance hmono htend, indexQuantumVariance_def]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hpos]
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

end VarianceWitnesses

end HilbertBasis
