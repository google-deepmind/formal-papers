module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.UnitaryDesign.SecondMomentExt

import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Average Gate Fidelity, Process Fidelity, and the Horodecki–Nielsen Formulas

Haar-averaged pure-state gate fidelity (`Matrix.averageGateFidelity`), entanglement/process
fidelity (`Matrix.processFidelity`), base-state independence and unitary conjugation invariance,
the Horodecki identity (`Matrix.averageGateFidelity_eq_processFidelity`,
`Matrix.IsTracePreservingMap.horodecki_averageGateFidelity`), and the
Nielsen--Magesan--Johnston--Kribs Kraus formulas (`Matrix.processFidelity_krausChannel`,
`Matrix.averageGateFidelity_krausChannel`).

## Main declarations

* `Matrix.averageGateFidelity`, `Matrix.averageGateFidelity_def`: average gate fidelity of a
  `ℂ`-linear superoperator relative to a target unitary.
* `Matrix.processFidelity`, `Matrix.processFidelity_def`: process (entanglement) fidelity via
  the maximally entangled state.
* `Matrix.averageGateFidelity_eq_processFidelity`,
  `Matrix.IsTracePreservingMap.horodecki_averageGateFidelity`: exact Horodecki relation linking
  average gate fidelity and process fidelity.
* `Matrix.averageGateFidelity_eq_integral`, `Matrix.averageGateFidelity_unitary_conj`:
  pure-state independence and unitary conjugation invariance of average gate fidelity.
* `Matrix.processFidelity_krausChannel`, `Matrix.averageGateFidelity_krausChannel`: exact
  Kraus operator formulas for process fidelity and average gate fidelity.

## References

* Denis Janković, Jean-Gabriel Hartmann, Mario Ruben, Paul-Antoine Hervieux, *Noisy Qudit vs
  Multiple Qubits : Conditions on Gate Efficiency for Enhancing Fidelity*, arXiv:2302.04543
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

section AverageGateFidelity

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The **average gate fidelity** `F̄(Φ, U)` of a `ℂ`-linear superoperator
`Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ` relative to a target unitary `U : Matrix.unitaryGroup d ℂ`,
defined as the Haar average over pure states `V |i₀⟩⟨i₀| Vᴴ` of
`Re Tr((U V |i₀⟩⟨i₀| Vᴴ Uᴴ) * Φ(V |i₀⟩⟨i₀| Vᴴ))` (independent of `i₀`, and `0` if `d` is empty). -/
def averageGateFidelity (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) : ℝ :=
  by
    classical
    exact if h : Nonempty d then
      let ρ₀ : Matrix d d ℂ := Matrix.single h.some h.some 1
      ∫ V : Matrix.unitaryGroup d ℂ,
        RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
    else 0

/-- Definitional expansion of `Matrix.averageGateFidelity`. -/
theorem averageGateFidelity_def (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    averageGateFidelity Φ U =
      by
        classical
        exact if h : Nonempty d then
          let ρ₀ : Matrix d d ℂ := Matrix.single h.some h.some 1
          ∫ V : Matrix.unitaryGroup d ℂ,
            RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
              (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
        else 0 := by rfl

/-- The **process (entanglement) fidelity** `F_p(Φ, U)` of a `ℂ`-linear map
`Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ` relative to a target unitary `U : Matrix.unitaryGroup d ℂ`,
defined via the maximally entangled state on `d × d`:
`|d|⁻² * Re ∑ i j, ((Uᴴ * Φ(single i j 1) * U) i j)` (and `0` if `d` is empty). -/
def processFidelity (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) : ℝ :=
  ((Fintype.card d : ℝ) ^ 2)⁻¹ *
    RCLike.re (∑ i : d, ∑ j : d,
      ((U : Matrix d d ℂ)ᴴ * Φ (Matrix.single i j 1) * (U : Matrix d d ℂ)) i j)

/-- Definitional expansion of `Matrix.processFidelity`. -/
theorem processFidelity_def (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    processFidelity Φ U =
      ((Fintype.card d : ℝ) ^ 2)⁻¹ *
        RCLike.re (∑ i : d, ∑ j : d,
          ((U : Matrix d d ℂ)ᴴ * Φ (Matrix.single i j 1) * (U : Matrix d d ℂ)) i j) := by rfl

private lemma continuous_linearMap_matrix {m n : Type*} [Finite m]
    {α : Type*} [TopologicalSpace α]
    (Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {f : α → Matrix m m ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ Ψ (f x)) := by
  classical
  have := Fintype.ofFinite m
  have heq : (fun x ↦ Ψ (f x)) =
      fun x ↦ ∑ a : m, ∑ b : m, (f x a b) • Ψ (Matrix.single a b 1) := by
    funext x
    conv_lhs => rw [matrix_eq_sum_single (f x), map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show Matrix.single a b (f x a b) = f x a b • Matrix.single a b 1 by simp [smul_single],
      map_smul]
  rw [heq]
  exact continuous_finsetSum _ fun a _ ↦
    continuous_finsetSum _ fun b _ ↦ (hf.matrix_elem a b).smul continuous_const

private lemma trace_mul_single_apply {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) (i j : m) :
    (X * Matrix.single j i (1 : ℂ)).trace = X i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · simp
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
  · simp

private lemma trace_single_mul_apply {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (i j : m) :
    (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · simp
  · intro a _ haj
    exact Finset.sum_eq_zero fun b _ ↦ by simp [haj.symm]
  · simp

private lemma matrix_eq_sum_trace_single_smul {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    X = ∑ i : m, ∑ j : m,
      (X * Matrix.single j i (1 : ℂ)).trace • Matrix.single i j (1 : ℂ) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_mul_single_apply]
  ext a b
  simp [Matrix.single_apply]

private lemma trace_pure_conj_linear_integral [Nonempty d]
    (Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρtr : ρ.trace = 1) (hρidem : ρ * ρ = ρ) :
    (∫ V : Matrix.unitaryGroup d ℂ,
        (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹ *
        ((Ψ 1).trace + ∑ i : d, ∑ j : d, Ψ (Matrix.single i j (1 : ℂ)) i j) := by
  rcases Nat.lt_trichotomy (Fintype.card d) 1 with h0 | h1 | hgt
  · exact absurd h0 (Nat.not_lt.mpr Fintype.card_pos)
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1
    have hρ1 : ρ = 1 := by
      ext i j
      rw [ha i, ha j]
      simp only [Matrix.one_apply, ↓reduceIte]
      have htr : ρ.trace = ρ a a := by
        simp only [trace, diag_apply]
        rw [Finset.sum_eq_single a]
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
      rw [← htr, hρtr]
    have hfun : (fun V : Matrix.unitaryGroup d ℂ ↦
        (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace) =
        fun _ ↦ (Ψ 1).trace := by
      funext V
      have hUU : (V : Matrix d d ℂ) * (V : Matrix d d ℂ)ᴴ = 1 := by
        rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.property]
      simp_rw [hρ1, Matrix.mul_one, hUU, Matrix.one_mul]
    rw [hfun, integral_const, probReal_univ, one_smul]
    have hsum : (∑ i : d, ∑ j : d, Ψ (Matrix.single i j (1 : ℂ)) i j) = (Ψ 1).trace := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · have hs1 : Matrix.single a a (1 : ℂ) = 1 := by
            ext i j; rw [ha i, ha j]; simp
          rw [hs1]
          simp only [trace, diag_apply]
          rw [Finset.sum_eq_single a]
          · intro b _ hba; exact False.elim (hba (ha b))
          · simp
        · intro b _ hba; exact False.elim (hba (ha b))
        · simp
      · intro b _ hba; exact False.elim (hba (ha b))
      · simp
    rw [h1, Nat.cast_one, hsum]
    norm_num
    ring
  · have hd2 : 2 ≤ Fintype.card d := Nat.succ_le_of_lt hgt
    have hfV : Continuous (fun V : Matrix.unitaryGroup d ℂ ↦
        (V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) :=
      (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.matrix_conjTranspose
    have hsplit (V : Matrix.unitaryGroup d ℂ) :
        (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace =
          ∑ i : d, ∑ j : d,
            ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace *
              ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ *
                Ψ (Matrix.single i j (1 : ℂ))).trace := by
      have hΨ : Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) =
          ∑ i : d, ∑ j : d,
            ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace •
              Ψ (Matrix.single i j (1 : ℂ)) := by
        conv_lhs =>
          rw [matrix_eq_sum_trace_single_smul ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ),
            map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ map_smul Ψ _ _
      rw [hΨ, Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    have hint_ij (i j : d) : Integrable (fun V : Matrix.unitaryGroup d ℂ ↦
        ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace *
          ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ *
            Ψ (Matrix.single i j (1 : ℂ))).trace)
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
      TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_,
        (hfV.mul continuous_const).matrix_trace.mul (hfV.mul continuous_const).matrix_trace⟩
    simp_rw [hsplit]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    have hinner (i : d) :
        (∫ V : Matrix.unitaryGroup d ℂ, ∑ j : d,
            ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace *
              ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ *
                Ψ (Matrix.single i j (1 : ℂ))).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
          ∑ j : d, ∫ V : Matrix.unitaryGroup d ℂ,
            ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace *
              ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ *
                Ψ (Matrix.single i j (1 : ℂ))).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) :=
      integral_finsetSum _ fun j _ ↦ hint_ij i j
    simp_rw [hinner]
    have hd_ne : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdp1_ne : (Fintype.card d : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card d : ℝ) + 1 := by positivity
      intro h; exact absurd (congrArg Complex.re h) (by simpa using this.ne')
    have hdm1_ne : (Fintype.card d : ℂ) - 1 ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd2
        linarith
      intro h; exact absurd (congrArg Complex.re h) (by simpa using this.ne')
    have hcoeff (A B : Matrix d d ℂ) :
        ((Fintype.card d : ℂ) ^ 2 - 1)⁻¹ *
            ((1 ^ 2 - (Fintype.card d : ℂ)⁻¹ * 1) * (A.trace * B.trace) +
              (1 - (Fintype.card d : ℂ)⁻¹ * 1 ^ 2) * (A * B).trace) =
          ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹ *
            (A.trace * B.trace + (A * B).trace) := by
      rw [show (Fintype.card d : ℂ) ^ 2 - 1 =
        ((Fintype.card d : ℂ) - 1) * ((Fintype.card d : ℂ) + 1) by ring]
      field_simp [hd_ne, hdp1_ne, hdm1_ne]
    have hterm (i j : d) :
        (∫ V : Matrix.unitaryGroup d ℂ,
            ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * Matrix.single j i (1 : ℂ)).trace *
              ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ *
                Ψ (Matrix.single i j (1 : ℂ))).trace
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
          ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹ *
            ((Matrix.single j i (1 : ℂ)).trace * (Ψ (Matrix.single i j (1 : ℂ))).trace +
              Ψ (Matrix.single i j (1 : ℂ)) i j) := by
      rw [integral_unitaryGroup_trace_conj_mul_sq hd2 ρ _ _, hρidem, hρtr, hcoeff,
        trace_single_mul_apply]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    congr 1
    have hdiag : (∑ i : d, ∑ j : d,
        (Matrix.single j i (1 : ℂ)).trace * (Ψ (Matrix.single i j (1 : ℂ))).trace) =
        ∑ i : d, (Ψ (Matrix.single i i (1 : ℂ))).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [trace, diag_apply]
      · intro j _ hji
        have htr0 : (Matrix.single j i (1 : ℂ)).trace = 0 := by
          simp only [trace, diag_apply, Matrix.single_apply]
          exact Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with h
            · exact False.elim (hji (h.1.trans h.2.symm))
            · rfl
        rw [htr0, zero_mul]
      · simp
    rw [hdiag, ← trace_sum, ← map_sum]
    have hones : (∑ i : d, Matrix.single i i (1 : ℂ)) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hones]

/-- **Exact Horodecki identity for arbitrary `ℂ`-linear superoperators:** for any nonempty finite
`d`, any `Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ`, and any target unitary `U : unitaryGroup d ℂ`,
`averageGateFidelity Φ U = (Re (Φ 1).trace + |d|^2 * processFidelity Φ U) / (|d| * (|d| + 1))`. -/
theorem averageGateFidelity_eq_processFidelity [Nonempty d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    averageGateFidelity Φ U =
      (RCLike.re (Φ 1).trace + (Fintype.card d : ℝ) ^ 2 * processFidelity Φ U) /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) := by
  let Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := (unitaryChannel (U : Matrix d d ℂ)ᴴ).comp Φ
  let h : Nonempty d := inferInstance
  let ρ₀ : Matrix d d ℂ := Matrix.single h.some h.some 1
  have hρ₀tr : ρ₀.trace = 1 := by simp [ρ₀]
  have hρ₀idem : ρ₀ * ρ₀ = ρ₀ := by
    ext i j
    simp only [ρ₀, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single h.some]
    · by_cases hi : h.some = i <;> by_cases hj : h.some = j <;> simp [hi, hj]
    · intro x _ hx; simp [hx.symm]
    · simp
  have hUUinv : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.property]
  have hconj : (fun V : Matrix.unitaryGroup d ℂ ↦
      (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace) =
      fun V : Matrix.unitaryGroup d ℂ ↦
        (((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace := by
    funext V
    simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose]
    rw [show (U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ)ᴴ * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) =
        (U : Matrix d d ℂ) * (((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          ((U : Matrix d d ℂ)ᴴ * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))) by
      simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hfV : Continuous (fun V : Matrix.unitaryGroup d ℂ ↦
      (V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) :=
    (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.matrix_conjTranspose
  have hint_c : Integrable (fun V : Matrix.unitaryGroup d ℂ ↦
      (((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
        Ψ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_,
      (hfV.mul (continuous_linearMap_matrix Ψ hfV)).matrix_trace⟩
  have hre : averageGateFidelity Φ U = Complex.re (∫ V : Matrix.unitaryGroup d ℂ,
      (((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
        Ψ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := by
    rw [averageGateFidelity_def, dite_eq_left_of_eq_true (eq_true h)]
    have hconjr : (fun V : Matrix.unitaryGroup d ℂ ↦
        RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace) =
        fun V : Matrix.unitaryGroup d ℂ ↦
          Complex.re (((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
            Ψ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace := funext fun V ↦ by
      rw [congrFun hconj V, RCLike.re_to_complex]
    dsimp only
    rw [hconjr]
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c
  rw [hre, trace_pure_conj_linear_integral Ψ hρ₀tr hρ₀idem]
  have hΨ1 : (Ψ 1).trace = (Φ 1).trace := by
    simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose]
    rw [trace_mul_cycle, hUUinv, Matrix.one_mul]
  have hΨsum : (∑ i : d, ∑ j : d, Ψ (Matrix.single i j 1) i j) =
      ∑ i : d, ∑ j : d,
        ((U : Matrix d d ℂ)ᴴ * Φ (Matrix.single i j 1) * (U : Matrix d d ℂ)) i j := by
    simp [Ψ]
  rw [hΨ1, hΨsum]
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hre_mul : Complex.re ((((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹) *
      ((Φ 1).trace + ∑ i : d, ∑ j : d,
        ((U : Matrix d d ℂ)ᴴ * Φ (Matrix.single i j 1) * (U : Matrix d d ℂ)) i j)) =
      ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ *
        (Complex.re (Φ 1).trace + Complex.re (∑ i : d, ∑ j : d,
          ((U : Matrix d d ℂ)ᴴ * Φ (Matrix.single i j 1) * (U : Matrix d d ℂ)) i j)) := by
    have hinv : (((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹) =
        (((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ : ℝ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, Complex.add_re]
  rw [hre_mul, processFidelity_def, div_eq_inv_mul]
  congr 1
  simp only [RCLike.re_to_complex]
  field_simp [hd_ne]

/-- **Independence of base state:** for any nonempty finite `d` and any idempotent matrix
`ρ : Matrix d d ℂ` (`ρ.trace = 1`, `ρ * ρ = ρ`), `averageGateFidelity Φ U` equals the Haar
integral `∫ V, Re Tr((U V ρ Vᴴ Uᴴ) * Φ(V ρ Vᴴ)) ∂haarProb`. -/
theorem averageGateFidelity_eq_integral [Nonempty d]
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρtr : ρ.trace = 1) (hρidem : ρ * ρ = ρ) :
    averageGateFidelity Φ U =
      ∫ V : Matrix.unitaryGroup d ℂ,
        RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  let Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := (unitaryChannel (U : Matrix d d ℂ)ᴴ).comp Φ
  have hconj : (fun V : Matrix.unitaryGroup d ℂ ↦
      (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace) =
      fun V : Matrix.unitaryGroup d ℂ ↦
        (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace := by
    funext V
    simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose]
    rw [show (U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ)ᴴ * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) =
        (U : Matrix d d ℂ) * (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          ((U : Matrix d d ℂ)ᴴ * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ))) by
      simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hfV : Continuous (fun V : Matrix.unitaryGroup d ℂ ↦
      (V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) :=
    (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.matrix_conjTranspose
  have hint_c : Integrable (fun V : Matrix.unitaryGroup d ℂ ↦
      (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
        Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_,
      (hfV.mul (continuous_linearMap_matrix Ψ hfV)).matrix_trace⟩
  have hre : (∫ V : Matrix.unitaryGroup d ℂ,
      RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      Complex.re (∫ V : Matrix.unitaryGroup d ℂ,
        (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := by
    have hconjr : (fun V : Matrix.unitaryGroup d ℂ ↦
        RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
          (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace) =
        fun V : Matrix.unitaryGroup d ℂ ↦
          Complex.re (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) *
            Ψ ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)).trace := funext fun V ↦ by
      rw [congrFun hconj V, RCLike.re_to_complex]
    rw [hconjr]
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c
  rw [hre, trace_pure_conj_linear_integral Ψ hρtr hρidem, averageGateFidelity_eq_processFidelity]
  have hUUinv : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.property]
  have hΨ1 : (Ψ 1).trace = (Φ 1).trace := by
    simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose]
    rw [trace_mul_cycle, hUUinv, Matrix.one_mul]
  rw [hΨ1]
  have hinv : (((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))⁻¹) =
      (((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ : ℝ) := by push_cast; rfl
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hinv, Complex.re_ofReal_mul, Complex.add_re, processFidelity_def, div_eq_inv_mul]
  congr 1
  simp only [RCLike.re_to_complex, Ψ, LinearMap.comp_apply, unitaryChannel_apply,
    conjTranspose_conjTranspose]
  field_simp [hd_ne]

/-- **Unitary conjugation invariance of average gate fidelity:** conjugating both the channel `Φ`
and the target unitary `U` by any unitary `R : Matrix.unitaryGroup d ℂ` preserves
`averageGateFidelity`. -/
theorem averageGateFidelity_unitary_conj (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U R : Matrix.unitaryGroup d ℂ) :
    averageGateFidelity
        ((unitaryChannel (R : Matrix d d ℂ)ᴴ).comp (Φ.comp (unitaryChannel (R : Matrix d d ℂ))))
        (R⁻¹ * U * R) =
      averageGateFidelity Φ U := by
  rcases isEmpty_or_nonempty d with hempty | hne
  · simp [averageGateFidelity_def, not_nonempty_iff.mpr hempty]
  · rw [averageGateFidelity_def, dite_eq_left_of_eq_true (eq_true hne)]
    dsimp only
    let ρ₀ : Matrix d d ℂ := Matrix.single hne.some hne.some 1
    have hρ₀tr : ρ₀.trace = 1 := by simp [ρ₀]
    have hρ₀idem : ρ₀ * ρ₀ = ρ₀ := by
      ext i j
      simp only [ρ₀, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single hne.some]
      · by_cases hi : hne.some = i <;> by_cases hj : hne.some = j <;> simp [hi, hj]
      · intro x _ hx; simp [hx.symm]
      · simp
    have hRU : ((R⁻¹ * U * R : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
        (R : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) * (R : Matrix d d ℂ) := by
      have hRinv : ((R⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) = (R : Matrix d d ℂ)ᴴ := by
        rw [← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose]
      simp [Submonoid.coe_mul, hRinv]
    have hRRinv : (R : Matrix d d ℂ) * (R : Matrix d d ℂ)ᴴ = 1 := by
      rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem R.property]
    have hfun : (fun V : Matrix.unitaryGroup d ℂ ↦
        RCLike.re ((((R⁻¹ * U * R : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) *
          ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          ((R⁻¹ * U * R : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) *
          ((unitaryChannel (R : Matrix d d ℂ)ᴴ).comp
            (Φ.comp (unitaryChannel (R : Matrix d d ℂ))))
            ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace) =
        fun V : Matrix.unitaryGroup d ℂ ↦
          RCLike.re (((U : Matrix d d ℂ) *
            (((R * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) * ρ₀ *
              ((R * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) *
            (U : Matrix d d ℂ)ᴴ) *
            Φ (((R * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) * ρ₀ *
              ((R * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ)).trace := by
      funext V
      simp only [LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose, hRU,
        conjTranspose_mul, Submonoid.coe_mul]
      congr 1
      let σ : Matrix d d ℂ :=
        (R : Matrix d d ℂ) * (V : Matrix d d ℂ) * ρ₀ * ((V : Matrix d d ℂ)ᴴ * (R : Matrix d d ℂ)ᴴ)
      have harg : (R : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          (R : Matrix d d ℂ)ᴴ = σ := by
        simp only [σ, Matrix.mul_assoc]
      have hl : (R : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) * (R : Matrix d d ℂ) *
          ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          ((R : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ)ᴴ * (R : Matrix d d ℂ))) =
          (R : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ) *
            (R : Matrix d d ℂ) := by
        simp only [σ, Matrix.mul_assoc]
      rw [harg, hl]
      calc
        ((R : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ) *
            (R : Matrix d d ℂ) * ((R : Matrix d d ℂ)ᴴ * Φ σ * (R : Matrix d d ℂ))).trace
          = (((R : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ)) *
              ((R : Matrix d d ℂ) * (R : Matrix d d ℂ)ᴴ) * Φ σ * (R : Matrix d d ℂ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((R : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ)) *
              Φ σ * (R : Matrix d d ℂ)).trace := by
              rw [hRRinv, Matrix.mul_one]
        _ = ((R : Matrix d d ℂ) * ((R : Matrix d d ℂ)ᴴ *
              (((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ) * Φ σ))).trace := by
              rw [trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (((R : Matrix d d ℂ) * (R : Matrix d d ℂ)ᴴ) *
              (((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ) * Φ σ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)ᴴ * Φ σ).trace := by
              rw [hRRinv, Matrix.one_mul]
    rw [hfun, integral_unitaryGroup_mul_left
      (fun V : Matrix.unitaryGroup d ℂ ↦
        RCLike.re (((U : Matrix d d ℂ) * ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
          (U : Matrix d d ℂ)ᴴ) * Φ ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace) R,
      ← averageGateFidelity_eq_integral Φ U hρ₀tr hρ₀idem]

/-- **Horodecki relation for trace-preserving superoperators:** for any nonempty finite `d` and any
trace-preserving linear map `Φ`,
`|d| * (1 - processFidelity Φ U) = (|d| + 1) * (1 - averageGateFidelity Φ U)`. -/
theorem IsTracePreservingMap.horodecki_averageGateFidelity [Nonempty d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : IsTracePreservingMap Φ)
    (U : Matrix.unitaryGroup d ℂ) :
    (Fintype.card d : ℝ) * (1 - processFidelity Φ U) =
      ((Fintype.card d : ℝ) + 1) * (1 - averageGateFidelity Φ U) := by
  rw [averageGateFidelity_eq_processFidelity Φ U, hΦ 1, trace_one, RCLike.re_to_complex,
    Complex.natCast_re]
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdp1_ne : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd_ne, hdp1_ne]
  ring

private lemma mul_single_mul_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (i j : m) :
    (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  have hL (y : m) : (A * Matrix.single i j (1 : ℂ)) i y = if j = y then A i i else 0 := by
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hjy : j = y <;> simp [hjy]
    · intro x _ hx; simp [hx.symm]
    · simp
  simp only [Matrix.mul_apply, hL, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- **Kraus representation of process fidelity:** for any finite family `E : ι → Matrix d d ℂ`
and target unitary `U`,
`processFidelity (krausChannel E) U = |d|⁻² * ∑ k, ‖((Uᴴ * E k)).trace‖ ^ 2`. -/
theorem processFidelity_krausChannel {ι : Type*} [Fintype ι]
    (E : ι → Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    processFidelity (krausChannel E) U =
      ((Fintype.card d : ℝ) ^ 2)⁻¹ * ∑ k : ι, ‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2 := by
  rw [processFidelity_def]
  congr 1
  simp only [krausChannel_apply, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  have hterm (k : ι) :
      (∑ i : d, ∑ j : d, ((U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ *
        (U : Matrix d d ℂ)) i j) =
        ‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2 := by
    have hmul (i j : d) :
        ((U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ * (U : Matrix d d ℂ)) i j =
          ((U : Matrix d d ℂ)ᴴ * E k) i i * star (((U : Matrix d d ℂ)ᴴ * E k) j j) := by
      have hassoc :
          (U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ * (U : Matrix d d ℂ) =
            ((U : Matrix d d ℂ)ᴴ * E k) * Matrix.single i j (1 : ℂ) *
              ((E k)ᴴ * (U : Matrix d d ℂ)) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, mul_single_mul_apply]
      congr 1
      have hct : ((E k)ᴴ * (U : Matrix d d ℂ)) = ((U : Matrix d d ℂ)ᴴ * E k)ᴴ := by
        simp [conjTranspose_mul]
      rw [hct, conjTranspose_apply]
    calc
      ∑ i : d, ∑ j : d, ((U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ *
          (U : Matrix d d ℂ)) i j
        = ∑ i : d, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ * E k) i i * star (((U : Matrix d d ℂ)ᴴ * E k) j j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hmul i j
      _ = ((U : Matrix d d ℂ)ᴴ * E k).trace * star (((U : Matrix d d ℂ)ᴴ * E k).trace) := by
            simp only [trace, diag_apply, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = (‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj']
  have hsum :
      (∑ i : d, ∑ j : d, ∑ k : ι,
        ((U : Matrix d d ℂ)ᴴ * (E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ) *
          (U : Matrix d d ℂ)) i j) =
        (∑ k : ι, (‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2 : ℂ)) := by
    calc
      ∑ i : d, ∑ j : d, ∑ k : ι,
          ((U : Matrix d d ℂ)ᴴ * (E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ) *
            (U : Matrix d d ℂ)) i j
        = ∑ i : d, ∑ k : ι, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ *
              (U : Matrix d d ℂ)) i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, ∑ i : d, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ * E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ *
              (U : Matrix d d ℂ)) i j := Finset.sum_comm
      _ = ∑ k : ι, (‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2 : ℂ) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum]
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]

/-- **Nielsen–Magesan–Johnston–Kribs Kraus formula for average gate fidelity:** for any nonempty
finite `d`, any trace-preserving Kraus channel `E : ι → Matrix d d ℂ` (`∑ k, (E k)ᴴ * E k = 1`),
and any target unitary `U`,
`averageGateFidelity (krausChannel E) U =`
`(|d| + ∑ k, ‖(Uᴴ * E k).trace‖ ^ 2) / (|d| * (|d| + 1))`. -/
theorem averageGateFidelity_krausChannel [Nonempty d] {ι : Type*} [Fintype ι]
    {E : ι → Matrix d d ℂ} (hE : ∑ k : ι, (E k)ᴴ * E k = 1) (U : Matrix.unitaryGroup d ℂ) :
    averageGateFidelity (krausChannel E) U =
      ((Fintype.card d : ℝ) + ∑ k : ι, ‖((U : Matrix d d ℂ)ᴴ * E k).trace‖ ^ 2) /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) := by
  have htp : IsTracePreservingMap (krausChannel E) :=
    (isQuantumChannel_krausChannel hE).isTracePreservingMap
  rw [averageGateFidelity_eq_processFidelity, processFidelity_krausChannel, htp 1, trace_one,
    RCLike.re_to_complex, Complex.natCast_re]
  have hd_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hd_ne]

end AverageGateFidelity

end Matrix
