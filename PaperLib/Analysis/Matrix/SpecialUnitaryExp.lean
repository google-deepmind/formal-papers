/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exponential Map, Lie–Trotter Formula, and Finite Generation of `SU(V)`

Exponential theory of `Matrix.specialUnitaryGroup V ℂ` for a finite index type `V`, connecting it
to `LieAlgebra.Unitary.u V` and `LieAlgebra.Unitary.su V`: exponential maps, surjectivity onto
`SU(V)`, conjugation derivatives, the Lie–Trotter product formula, Lie algebras of closed
subgroups, and finite-product generation of `SU(V)`.

## Main declarations

- **Exponential maps**: `Matrix.exp_mem_unitaryGroup_of_mem_u`,
  `Matrix.exp_mem_specialUnitaryGroup_of_mem_su`, `Matrix.expSU`, `Matrix.expSU_def`,
  `Matrix.coe_expSU`, `Matrix.continuous_expSU`, `Matrix.expSU_zero`, `Matrix.expSU_add_smul`,
  `Matrix.expSU_neg`, `Matrix.expSU_nsmul`, `Matrix.expSU_zsmul`, `Matrix.unitary_conj_mem_su`,
  `Matrix.exp_unitary_conj`.
- **Surjectivity**: `Matrix.exists_mem_su_exp_eq`, `Matrix.expSU_surjective`.
- **Conjugation derivatives**: `Matrix.hasDerivAt_exp_smul_mul`, `Matrix.deriv_exp_conj_zero`,
  `Matrix.deriv_deriv_exp_conj_zero`, `Matrix.iteratedDeriv_two_exp_conj_zero`,
  `Matrix.exp_conj_eq_self_of_commute`.
- **Lie–Trotter & closed-subgroup Lie algebras**: `Matrix.tendsto_exp_div_mul_exp_div_pow`,
  `Matrix.specialUnitaryLieAlgebra`, `Matrix.specialUnitaryLieAlgebra_def`,
  `Matrix.mem_specialUnitaryLieAlgebra_iff`, `Matrix.coe_mem_specialUnitaryLieAlgebra_iff`,
  `Matrix.specialUnitaryLieAlgebra_le_su`, `Matrix.specialUnitaryLieAlgebra_top`,
  `Matrix.specialUnitaryLieAlgebra_bot`, `Matrix.specialUnitaryLieAlgebra_mono`,
  `Matrix.exp_conj_mem_lieSubalgebra`.
- **Finite-product generation & `Fin 2` witnesses**: `Matrix.oneParamSubgroupClosure`,
  `Matrix.oneParamSubgroupClosure_def`, `Matrix.expSU_mem_oneParamSubgroupClosure`,
  `Matrix.oneParamSubgroupClosure_mono`, `Matrix.lie_mem_lieSpan_of_mem_specialUnitaryLieAlgebra`,
  `Matrix.oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su`,
  `Matrix.topologicalClosure_oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su`,
  `Matrix.expSU_pi_div_two_diagI_fin_two`, `Matrix.exists_mem_su_exp_eq_neg_one_fin_two`,
  `Matrix.oneParamSubgroupClosure_diagI_offDiagReal_fin_two`.

## References

* Gereon Koßmann, Lennart Binkowski, Lauritz van Luijk, Timo Ziegler, René Schwonnek,
  *Deep-Circuit QAOA*, arXiv:2210.12406 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open NormedSpace (exp)
open LieAlgebra.Unitary (u su)
open scoped Matrix

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private scalar, adjoint, and closed-subspace helpers -/

private lemma real_smul_eq_complex_smul {V : Type*} (r : ℝ) (A : Matrix V V ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma exp_smul_conjTranspose_of_mem_su {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A ∈ su V) (t : ℝ) : (exp (t • A))ᴴ = exp ((-t) • A) := by
  rw [← exp_conjTranspose, conjTranspose_smul, star_trivial,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hA, smul_neg, ← neg_smul]

private lemma mem_submodule_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) {γ : ℝ → E} {v : E}
    (hmem : ∀ s : ℝ, γ s ∈ W) (hderiv : HasDerivAt γ v 0) : v ∈ W :=
  hW.mem_of_tendsto (by simpa only [zero_add] using hderiv.tendsto_slope_zero_right) <|
    Eventually.of_forall fun s ↦ W.smul_mem s⁻¹ (W.sub_mem (hmem s) (hmem 0))

/-! ### Exponential maps into `U(V)` and `SU(V)` -/

section ExpMap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix exponential of a skew-Hermitian matrix `A ∈ u(V)` is unitary. -/
theorem exp_mem_unitaryGroup_of_mem_u {A : Matrix V V ℂ} (hA : A ∈ u V) :
    exp A ∈ unitaryGroup V ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← exp_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA, exp_neg_mul_exp]

/-- The matrix exponential of a traceless skew-Hermitian matrix `A ∈ su(V)` lies in `SU(V)`. -/
theorem exp_mem_specialUnitaryGroup_of_mem_su {A : Matrix V V ℂ} (hA : A ∈ su V) :
    exp A ∈ specialUnitaryGroup V ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u V hA), ?_⟩
  rw [det_exp, LieAlgebra.Unitary.trace_eq_zero_of_mem_su hA, NormedSpace.exp_zero]

/-- Exponential map `expSU : su(V) → SU(V)` sending `A ∈ su(V)` to `exp A ∈ SU(V)`. -/
def expSU (A : su V) : specialUnitaryGroup V ℂ :=
  ⟨exp (A : Matrix V V ℂ), exp_mem_specialUnitaryGroup_of_mem_su A.property⟩

/-- Definitional formula for `Matrix.expSU`. -/
theorem expSU_def (A : su V) :
    expSU A = ⟨exp (A : Matrix V V ℂ), exp_mem_specialUnitaryGroup_of_mem_su A.property⟩ := by rfl

/-- Coercion of `expSU A` to `Matrix V V ℂ` is `NormedSpace.exp A`. -/
@[simp, grind =]
theorem coe_expSU (A : su V) :
    ((expSU A : specialUnitaryGroup V ℂ) : Matrix V V ℂ) = exp (A : Matrix V V ℂ) := by rfl

/-- The exponential map `expSU : su(V) → SU(V)` is continuous. -/
theorem continuous_expSU : Continuous (expSU (V := V)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix V V ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix V V ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix V V ℂ)
  exact continuous_induced_rng.mpr <|
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp continuous_subtypeVal

/-- `expSU 0 = 1`. -/
@[simp]
theorem expSU_zero : expSU (0 : su V) = 1 :=
  Subtype.ext (by change exp (0 : Matrix V V ℂ) = 1; exact NormedSpace.exp_zero)

/-- One-parameter homomorphism law `expSU ((s + t) • A) = expSU (s • A) * expSU (t • A)`. -/
theorem expSU_add_smul (A : su V) (s t : ℝ) :
    expSU ((s + t) • A) = expSU (s • A) * expSU (t • A) := by
  apply Subtype.ext
  change exp ((s + t) • (A : Matrix V V ℂ)) =
    exp (s • (A : Matrix V V ℂ)) * exp (t • (A : Matrix V V ℂ))
  rw [add_smul]
  exact exp_add_of_commute _ _ (((Commute.refl (A : Matrix V V ℂ)).smul_left s).smul_right t)

/-- Inversion law `expSU (-A) = (expSU A)⁻¹`. -/
@[simp]
theorem expSU_neg (A : su V) : expSU (-A) = (expSU A)⁻¹ := by
  apply Subtype.ext
  change exp (-(A : Matrix V V ℂ)) = star (exp (A : Matrix V V ℂ))
  rw [star_eq_conjTranspose, ← exp_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su A.property]

/-- Natural-number scaling law `expSU (n • A) = expSU A ^ n`. -/
theorem expSU_nsmul (A : su V) (n : ℕ) : expSU (n • A) = expSU A ^ n :=
  Subtype.ext (exp_nsmul n (A : Matrix V V ℂ))

/-- Integer scaling law `expSU (z • A) = expSU A ^ z`. -/
theorem expSU_zsmul (A : su V) (z : ℤ) : expSU (z • A) = expSU A ^ z := by
  cases z with
  | ofNat n => simpa using expSU_nsmul A n
  | negSucc n => rw [negSucc_zsmul, zpow_negSucc, expSU_neg, expSU_nsmul]

/-- Conjugation by a unitary matrix preserves `LieAlgebra.Unitary.su V`. -/
theorem unitary_conj_mem_su (U : unitaryGroup V ℂ) {A : Matrix V V ℂ} (hA : A ∈ su V) :
    (U : Matrix V V ℂ) * A * (U : Matrix V V ℂ)ᴴ ∈ su V := by
  rw [LieAlgebra.Unitary.mem_su]
  exact ⟨by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hA, neg_mul, mul_neg, Matrix.mul_assoc],
    by rw [trace_mul_comm ((U : Matrix V V ℂ) * A) (U : Matrix V V ℂ)ᴴ, ← Matrix.mul_assoc,
      ← star_eq_conjTranspose, U.property.1, Matrix.one_mul,
      LieAlgebra.Unitary.trace_eq_zero_of_mem_su hA]⟩

/-- The matrix exponential commutes with conjugation by a unitary matrix. -/
theorem exp_unitary_conj (U : unitaryGroup V ℂ) (A : Matrix V V ℂ) :
    exp ((U : Matrix V V ℂ) * A * (U : Matrix V V ℂ)ᴴ) =
      (U : Matrix V V ℂ) * exp A * (U : Matrix V V ℂ)ᴴ := by
  simpa only [← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star,
    star_eq_conjTranspose] using exp_units_conj (Unitary.toUnits U) A

end ExpMap

/-! ### Surjectivity of `exp : su(V) → SU(V)` -/

section Surjectivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `U ∈ SU(V)` is the exponential of a traceless skew-Hermitian matrix `A ∈ su(V)`. -/
theorem exists_mem_su_exp_eq (U : specialUnitaryGroup V ℂ) :
    ∃ A ∈ su V, exp A = (U : Matrix V V ℂ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, (su V).zero_mem, Subsingleton.elim _ _⟩
  obtain ⟨i₀⟩ := hV
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom
    (⟨U.val, specialUnitaryGroup_le_unitaryGroup U.property⟩ : unitaryGroup V ℂ)
  obtain ⟨W, hW⟩ := isConj_iff.mp hz.symm
  have hW_val : (W : Matrix V V ℂ) * diagonal (fun i ↦ (z i : ℂ)) * (W : Matrix V V ℂ)ᴴ =
      U.val := by
    simpa only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
      TauCeti.coe_unitaryTorusHom] using congrArg Subtype.val hW
  choose θ hθ using fun i : V ↦ Circle.exp_surjective (z i)
  have hθ_coe (i : V) : Complex.exp ((θ i : ℂ) * Complex.I) = (z i : ℂ) := by
    simpa only [Circle.coe_exp] using congrArg (fun w : Circle ↦ (w : ℂ)) (hθ i)
  have hprod : ∏ i : V, (z i : ℂ) = 1 := by
    have hdet := congrArg det hW_val
    rwa [det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, ← star_eq_conjTranspose,
      W.property.2, det_one, one_mul, (mem_specialUnitaryGroup_iff.mp U.property).2] at hdet
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp <| show
      Complex.exp (((∑ i : V, θ i : ℝ) : ℂ) * Complex.I) = 1 by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]; simpa only [hθ_coe] using hprod
  have hsum_eq : ∑ i : V, θ i = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_inj.mp <| mul_right_cancel₀ Complex.I_ne_zero <| by rw [hk]; push_cast; ring
  let θ' : V → ℝ := Function.update θ i₀ (θ i₀ - (k : ℝ) * (2 * Real.pi))
  have hsum' : ∑ i : V, θ' i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i₀)
    rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]; linarith
  have hθ'_exp (i : V) : Complex.exp ((θ' i : ℂ) * Complex.I) = (z i : ℂ) := by
    by_cases hi : i = i₀
    · subst hi; simp only [θ', Function.update_self]
      rw [show (((θ i - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (θ i : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hθ_coe]
    · simp only [θ', Function.update_of_ne hi, hθ_coe]
  let D : Matrix V V ℂ := diagonal fun i ↦ (θ' i : ℂ) * Complex.I
  have hD_su : D ∈ su V := by
    rw [LieAlgebra.Unitary.mem_su]
    refine ⟨?_, by rw [trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum',
      Complex.ofReal_zero, zero_mul]⟩
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, diagonal_apply_ne, hij, Ne.symm hij]
  refine ⟨(W : Matrix V V ℂ) * D * (W : Matrix V V ℂ)ᴴ, unitary_conj_mem_su W hD_su, ?_⟩
  rw [exp_unitary_conj, ← hW_val]; congr 2; rw [exp_diagonal]; congr 1; funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, hθ'_exp]

/-- The exponential map `Matrix.expSU : su(V) → SU(V)` is surjective. -/
theorem expSU_surjective : Function.Surjective (expSU (V := V)) := fun U ↦ by
  obtain ⟨A, hA, hAU⟩ := exists_mem_su_exp_eq U; exact ⟨⟨A, hA⟩, Subtype.ext hAU⟩

end Surjectivity

/-! ### Private `ℓ²`-operator-norm analytic core -/

section L2PrivateCore

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private local instance instSpecialUnitaryExpL2NormedSpaceReal :
    NormedSpace ℝ (Matrix V V ℂ) :=
  Matrix.l2OpNormedAlgebraReal.toNormedSpace

private lemma hasDerivAt_exp_smul_mul_aux (A X : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A))
      (exp (t • A) * (A * X - X * A) * exp ((-t) • A)) t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ exp ((-s) • A)) ((-A) * exp ((-t) • A)) t := by
    simpa only [smul_neg, ← neg_smul] using hasDerivAt_exp_smul_const' (-A) t
  have h1X : HasDerivAt (fun s : ℝ ↦ exp (s • A) * X) (exp (t • A) * A * X) t := by
    simpa only [ContinuousLinearMap.mul_apply', map_zero, zero_add] using
      (ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
        (fun _ ↦ hasDerivAt_exp_smul_const A t) (fun _ ↦ hasDerivAt_const t X)
  exact ((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
    (fun _ ↦ h1X) (fun _ ↦ hneg)).congr_deriv
    (by simp only [ContinuousLinearMap.mul_apply']; noncomm_ring)

private lemma deriv_exp_conj_zero_aux (A X : Matrix V V ℂ) :
    deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A)) 0 = A * X - X * A := by
  simpa only [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] using
    (hasDerivAt_exp_smul_mul_aux A X 0).deriv

private lemma deriv_deriv_exp_conj_zero_aux (A X : Matrix V V ℂ) :
    deriv (deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A))) 0 =
      A * (A * X - X * A) - (A * X - X * A) * A := by
  rw [show deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A)) =
      fun t : ℝ ↦ exp (t • A) * (A * X - X * A) * exp ((-t) • A) from
    funext fun t ↦ (hasDerivAt_exp_smul_mul_aux A X t).deriv]
  exact deriv_exp_conj_zero_aux A (A * X - X * A)

private lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1)
    {X Y : R} {M : ℝ} (hM1 : 1 ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) :
    ∀ n : ℕ, ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * M ^ n * ‖X - Y‖
  | 0 => by simp
  | n + 1 => by
    have hM0 : 0 ≤ M := by linarith
    have hXn : ‖X ^ n‖ ≤ M ^ n := by
      cases n with
      | zero => simpa only [pow_zero] using h1
      | succ k => exact (norm_pow_le' X k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg X) hX _)
    have hdec : X ^ (n + 1) - Y ^ (n + 1) = (X - Y) * X ^ n + Y * (X ^ n - Y ^ n) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hpow : M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hM0 n) hM1
    calc ‖X ^ (n + 1) - Y ^ (n + 1)‖
        ≤ ‖X - Y‖ * ‖X ^ n‖ + ‖Y‖ * ‖X ^ n - Y ^ n‖ :=
          hdec ▸ (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖X - Y‖ * M ^ n + M * ((n : ℝ) * M ^ n * ‖X - Y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hXn (norm_nonneg _))
            (mul_le_mul hY (norm_pow_sub_pow_le h1 hM1 hX hY n) (norm_nonneg _) hM0)
      _ ≤ ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by
          have := mul_le_mul_of_nonneg_left hpow (norm_nonneg (X - Y))
          have h2 : M * ((n : ℝ) * M ^ n * ‖X - Y‖) = (n : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by
            rw [pow_succ']; ring
          push_cast; linarith

private lemma tendsto_exp_div_mul_exp_div_pow_aux (A B : Matrix V V ℂ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (exp ((t / (n : ℝ)) • A) * exp ((t / (n : ℝ)) • B)) ^ n)
      atTop (nhds (exp (t • (A + B)))) := by
  let f : ℝ → Matrix V V ℂ := fun s ↦ exp (s • A) * exp (s • B) - exp (s • (A + B))
  have hf_deriv : HasDerivAt f 0 0 :=
    (((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
        (fun _ ↦ by simpa using hasDerivAt_exp_smul_const A (0 : ℝ))
        (fun _ ↦ by simpa using hasDerivAt_exp_smul_const B (0 : ℝ))).sub
      (by simpa using hasDerivAt_exp_smul_const (A + B) (0 : ℝ))).congr_deriv (by
        simp only [ContinuousLinearMap.mul_apply', zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
          Matrix.mul_one, add_comm, sub_self])
  have hmul_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖f (t / (n : ℝ))‖) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨1, fun _ _ ↦ by simp [f, hε]⟩
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      (tendsto_const_div_atTop_nhds_zero_nat t).eventually <|
        (hasDerivAt_iff_isLittleO.mp hf_deriv).bound (div_pos hε (mul_pos two_pos ht_pos))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
    have hbd : ‖f (t / (n : ℝ))‖ ≤ (ε / (2 * ‖t‖)) * ‖t / (n : ℝ)‖ := by
      simpa only [f, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_self, sub_zero,
        smul_zero] using hN n (le_trans (le_max_left N 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hn_pos.le (norm_nonneg _))]
    calc (n : ℝ) * ‖f (t / (n : ℝ))‖
        ≤ (n : ℝ) * ((ε / (2 * ‖t‖)) * (‖t‖ / (n : ℝ))) := by
          simpa only [norm_div, Real.norm_of_nonneg hn_pos.le] using
            mul_le_mul_of_nonneg_left hbd hn_pos.le
      _ = ε / 2 := by have := hn_pos.ne'; have := ht_pos.ne'; field_simp
      _ < ε := half_lt_self hε
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using hmul_zero.const_mul (Real.exp (‖t‖ * (‖A‖ + ‖B‖))))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hYpow : exp ((t / (n : ℝ)) • (A + B)) ^ n = exp (t • (A + B)) := by
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn_pos.ne']
  rw [← hYpow, Real.norm_of_nonneg (norm_nonneg _)]
  let M : ℝ := Real.exp ((‖t‖ / (n : ℝ)) * (‖A‖ + ‖B‖))
  have hX : ‖exp ((t / (n : ℝ)) • A) * exp ((t / (n : ℝ)) • B)‖ ≤ M :=
    ((norm_mul_le _ _).trans <| mul_le_mul (TauCeti.norm_exp_smul_le l2_opNorm_one_le A _)
      (TauCeti.norm_exp_smul_le l2_opNorm_one_le B _) (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq <| by
        rw [← Real.exp_add, norm_div, Real.norm_of_nonneg hn_pos.le]; congr 1; ring
  have hY : ‖exp ((t / (n : ℝ)) • (A + B))‖ ≤ M :=
    (TauCeti.norm_exp_smul_le l2_opNorm_one_le (A + B) _).trans <| by
      rw [Real.exp_le_exp, norm_div, Real.norm_of_nonneg hn_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_add_le A B) (by positivity)
  have hstep := norm_pow_sub_pow_le l2_opNorm_one_le (Real.one_le_exp (by positivity)) hX hY n
  rw [show M ^ n = Real.exp (‖t‖ * (‖A‖ + ‖B‖)) by rw [← Real.exp_natCast_mul]; congr 1; field_simp]
    at hstep
  simpa only [f, mul_left_comm, mul_assoc] using hstep

private lemma lie_mem_closed_submodule_of_exp_conj {W : Submodule ℝ (Matrix V V ℂ)}
    {A B : Matrix V V ℂ} (hcurve : ∀ s : ℝ, exp (s • A) * B * exp ((-s) • A) ∈ W) :
    ⁅A, B⁆ ∈ W := by
  have h1X : HasDerivAt (fun s : ℝ ↦ exp (s • A) * B) (A * B) 0 := by
    simpa only [ContinuousLinearMap.mul_apply', zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      map_zero, zero_add] using (ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
        (fun _ ↦ hasDerivAt_exp_smul_const A (0 : ℝ)) (fun _ ↦ hasDerivAt_const (0 : ℝ) B)
  have hneg : HasDerivAt (fun s : ℝ ↦ exp ((-s) • A)) (-A) 0 := by
    simpa only [smul_neg, ← neg_smul, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one]
      using hasDerivAt_exp_smul_const' (-A) (0 : ℝ)
  exact mem_submodule_of_hasDerivAt W.isClosed_of_finiteDimensional hcurve <|
    ((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
      (fun _ ↦ h1X) (fun _ ↦ hneg)).congr_deriv (by
        simp only [ContinuousLinearMap.mul_apply', zero_smul, neg_zero, NormedSpace.exp_zero,
          Matrix.one_mul, Matrix.mul_one, Ring.lie_def]; noncomm_ring)

private lemma eq_zero_of_forall_exp_smul_eq_one {A : Matrix V V ℂ}
    (h : ∀ t : ℝ, exp (t • A) = 1) : A = 0 :=
  (by simpa using hasDerivAt_exp_smul_const A (0 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0).unique
    ((funext h).symm ▸ hasDerivAt_const (0 : ℝ) (1 : Matrix V V ℂ))

private lemma exp_conj_mem_lieSubalgebra_aux (L : LieSubalgebra ℝ (Matrix V V ℂ))
    {A Y : Matrix V V ℂ} (hA : A ∈ L) (hY : Y ∈ L) (t : ℝ) :
    exp (t • A) * Y * exp ((-t) • A) ∈ L := by
  let Lsub : Submodule ℝ (Matrix V V ℂ) := L.toSubmodule
  have : FiniteDimensional ℝ Lsub := Module.Finite.of_injective Lsub.subtype Subtype.val_injective
  have : CompleteSpace Lsub := FiniteDimensional.completeSpace ℝ Lsub
  let adL_lin : Lsub →ₗ[ℝ] Lsub :=
    { toFun := fun Z ↦ ⟨A * Z.val - Z.val * A, L.lie_mem hA Z.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub]) }
  let adL : Lsub →L[ℝ] Lsub := adL_lin.toContinuousLinearMap
  let γ : ℝ → Lsub := fun s ↦ exp (s • adL) ⟨Y, hY⟩
  have hγ_deriv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (γ r : Matrix V V ℂ))
      (A * (γ s : Matrix V V ℂ) - (γ s : Matrix V V ℂ) * A) s :=
    Lsub.subtypeL.hasFDerivAt.comp_hasDerivAt s <|
      (ContinuousLinearMap.apply ℝ Lsub (⟨Y, hY⟩ : Lsub)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_exp_smul_const' adL s)
  let h : ℝ → Matrix V V ℂ := fun s ↦ exp ((-s) • A) * (γ s : Matrix V V ℂ) * exp (s • A)
  have hh_deriv (s : ℝ) : HasDerivAt h 0 s :=
    ((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
      (fun _ ↦ (ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
        (fun _ ↦ by simpa only [smul_neg, ← neg_smul] using hasDerivAt_exp_smul_const (-A) s)
        (fun _ ↦ hγ_deriv s))
      (fun _ ↦ hasDerivAt_exp_smul_const' A s)).congr_deriv
      (by simp only [ContinuousLinearMap.mul_apply']; noncomm_ring)
  have hh_const : h t = Y := by
    simpa [h, γ, NormedSpace.exp_zero] using is_const_of_deriv_eq_zero
      (fun s ↦ (hh_deriv s).differentiableAt) (fun s ↦ (hh_deriv s).deriv) t 0
  have hγ_eq : (γ t : Matrix V V ℂ) = exp (t • A) * Y * exp ((-t) • A) := by
    rw [← hh_const]; simp only [h, Matrix.mul_assoc, neg_smul, exp_mul_exp_neg, Matrix.mul_one]
    rw [← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul]
  exact hγ_eq ▸ (γ t).property

private def projSULin : Matrix V V ℂ →ₗ[ℝ] su V where
  toFun M := ⟨LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (M - Mᴴ)),
    LieAlgebra.Unitary.tracelessProj_mem_su (by
      rw [LieAlgebra.Unitary.mem_u, conjTranspose_smul, star_trivial, conjTranspose_sub,
        conjTranspose_conjTranspose, ← smul_neg, neg_sub])⟩
  map_add' M₁ M₂ := Subtype.ext (by
    change LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (M₁ + M₂ - (M₁ + M₂)ᴴ)) =
      LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (M₁ - M₁ᴴ)) +
        LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (M₂ - M₂ᴴ))
    rw [conjTranspose_add, show M₁ + M₂ - (M₁ᴴ + M₂ᴴ) = (M₁ - M₁ᴴ) + (M₂ - M₂ᴴ) by abel,
      smul_add, LieAlgebra.Unitary.tracelessProj_add])
  map_smul' r M := Subtype.ext (by
    change LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (r • M - (r • M)ᴴ)) =
      r • LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • (M - Mᴴ))
    rw [conjTranspose_smul, star_trivial, ← smul_sub, smul_comm,
      LieAlgebra.Unitary.tracelessProj_smul_real])

private lemma projSULin_coe (A : su V) : projSULin (A : Matrix V V ℂ) = A := by
  apply Subtype.ext
  change LieAlgebra.Unitary.tracelessProj ((1 / 2 : ℝ) • ((A : Matrix V V ℂ) -
    (A : Matrix V V ℂ)ᴴ)) = (A : Matrix V V ℂ)
  rw [LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su A.property, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    LieAlgebra.Unitary.tracelessProj_eq_self_of_trace_eq_zero
      (LieAlgebra.Unitary.trace_eq_zero_of_mem_su A.property)]

private lemma list_prod_exp_hasStrictFDerivAt {D : ℕ} (v : Fin D → Matrix V V ℂ) :
    ∀ l : List (Fin D), (l.map fun k ↦ exp ((0 : Fin D → ℝ) k • v k)).prod = 1 ∧
      HasStrictFDerivAt (fun x : Fin D → ℝ ↦ (l.map fun k ↦ exp (x k • v k)).prod)
        ((l.map fun k ↦ (ContinuousLinearMap.proj (R := ℝ) k).smulRight (v k)).sum) 0
  | [] => ⟨rfl, hasStrictFDerivAt_const 1 0⟩
  | k :: tl => by
    obtain ⟨_, htl_deriv⟩ := list_prod_exp_hasStrictFDerivAt v tl
    let uk : (Fin D → ℝ) →L[ℝ] Matrix V V ℂ := (ContinuousLinearMap.proj (R := ℝ) k).smulRight (v k)
    have hfk : HasStrictFDerivAt (fun x : Fin D → ℝ ↦ exp (x k • v k)) uk 0 :=
      ((by simpa only [map_zero] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix V V ℂ)) :
          HasStrictFDerivAt (exp : Matrix V V ℂ → Matrix V V ℂ)
            (1 : Matrix V V ℂ →L[ℝ] Matrix V V ℂ) (uk 0)).comp
        (0 : Fin D → ℝ) uk.hasStrictFDerivAt).congr_fderiv (by ext1 x; rfl)
    exact ⟨by simp, ((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasStrictFDerivAt_of_bilinear
      hfk htl_deriv).congr_fderiv (by ext1 x; simp [uk, add_comm])⟩

private lemma eventually_localInverse_exp_mem_su
    (hexp0 : HasStrictFDerivAt (exp : Matrix V V ℂ → Matrix V V ℂ)
      (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ) : Matrix V V ℂ →L[ℝ] Matrix V V ℂ) 0) :
    ∀ᶠ M in 𝓝 (1 : Matrix V V ℂ), M ∈ specialUnitaryGroup V ℂ →
      hexp0.localInverse exp (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ)) 0 M ∈ su V ∧
        exp (hexp0.localInverse exp (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ)) 0 M) = M := by
  let logLocal := hexp0.localInverse exp (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ)) 0
  have hR : ∀ᶠ M in 𝓝 (1 : Matrix V V ℂ), exp (logLocal M) = M := by
    simpa only [logLocal, NormedSpace.exp_zero] using hexp0.eventually_right_inverse
  have hL : ∀ᶠ X in 𝓝 (0 : Matrix V V ℂ), logLocal (exp X) = X := hexp0.eventually_left_inverse
  have hlog_tend : Tendsto logLocal (𝓝 (1 : Matrix V V ℂ)) (𝓝 (0 : Matrix V V ℂ)) := by
    simpa only [logLocal, NormedSpace.exp_zero] using hexp0.localInverse_tendsto
  have hL_star : ∀ᶠ M in 𝓝 (1 : Matrix V V ℂ), logLocal (exp (logLocal M)ᴴ) = (logLocal M)ᴴ :=
    (((continuous_star.tendsto (0 : Matrix V V ℂ)).mono_right (by rw [star_zero])).comp
      hlog_tend).eventually hL
  have hL_neg : ∀ᶠ M in 𝓝 (1 : Matrix V V ℂ), logLocal (exp (-(logLocal M))) = -(logLocal M) :=
    (((continuous_neg.tendsto (0 : Matrix V V ℂ)).mono_right (by rw [neg_zero])).comp
      hlog_tend).eventually hL
  have htr_small : ∀ᶠ M in 𝓝 (1 : Matrix V V ℂ), ‖(logLocal M).trace‖ < 2 * Real.pi := by
    have htr_cont : Continuous (trace : Matrix V V ℂ → ℂ) :=
      (traceLinearMap V ℂ ℂ).continuous_of_finiteDimensional
    have h0 : Tendsto (trace ∘ logLocal) (𝓝 (1 : Matrix V V ℂ)) (𝓝 (0 : ℂ)) := by
      simpa only [trace_zero] using (htr_cont.tendsto 0).comp hlog_tend
    exact (by simpa only [Function.comp_def, norm_zero] using h0.norm :
      Tendsto (fun M ↦ ‖(logLocal M).trace‖) (𝓝 1) (𝓝 0)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))
  filter_upwards [hR, hL_star, hL_neg, htr_small] with M hRM hLsM hLnM htrM hMSU
  refine ⟨?_, hRM⟩
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · have hmul : M * exp (-(logLocal M)) = 1 := by
      nth_rw 1 [← hRM]; exact exp_mul_exp_neg (logLocal M)
    have hexp_neg : exp (-(logLocal M)) = Mᴴ := by
      calc exp (-(logLocal M)) = (Mᴴ * M) * exp (-(logLocal M)) := by
            rw [← star_eq_conjTranspose, (mem_specialUnitaryGroup_iff.mp hMSU).1.1, Matrix.one_mul]
        _ = Mᴴ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [← hLsM, exp_conjTranspose, hRM, ← hexp_neg, hLnM]
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp <| by
      rw [Complex.exp_eq_exp_ℂ, ← det_exp (logLocal M), hRM,
        (mem_specialUnitaryGroup_iff.mp hMSU).2]
    rw [hk] at htrM
    have hnorm_k : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      simpa only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, mul_assoc] using htrM
    have hk_lt : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rw [hk, Int.abs_lt_one_iff.mp hk_lt]; simp

private lemma subgroup_mem_nhds_one_of_basis_prod {H : Subgroup (specialUnitaryGroup V ℂ)}
    {D : ℕ} (b : Module.Basis (Fin D) ℝ (su V))
    (hfac : ∀ (x : Fin D → ℝ) (k : Fin D),
      ∃ U ∈ H, (U : Matrix V V ℂ) = exp (x k • (b k : Matrix V V ℂ))) :
    (H : Set (specialUnitaryGroup V ℂ)) ∈ 𝓝 (1 : specialUnitaryGroup V ℂ) := by
  let v : Fin D → Matrix V V ℂ := fun k ↦ (b k : Matrix V V ℂ)
  let Φ : (Fin D → ℝ) → Matrix V V ℂ := fun x ↦ ((List.finRange D).map fun k ↦ exp (x k • v k)).prod
  have hΦ_mem (x : Fin D → ℝ) : ∃ U ∈ H, (U : Matrix V V ℂ) = Φ x := by
    choose Uf hUf_mem hUf_eq using hfac x
    refine ⟨((List.finRange D).map Uf).prod, H.list_prod_mem fun u hu ↦ ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact hUf_mem k
    · suffices ∀ l : List (Fin D),
          (((l.map Uf).prod : specialUnitaryGroup V ℂ) : Matrix V V ℂ) =
            (l.map fun k ↦ exp (x k • v k)).prod from this (List.finRange D)
      intro l; induction l with | nil => simp | cons k tl ih => simp [ih, hUf_eq k, v]
  obtain ⟨hΦ0, hΦ_deriv⟩ := list_prod_exp_hasStrictFDerivAt v (List.finRange D)
  have hexp0 : HasStrictFDerivAt (exp : Matrix V V ℂ → Matrix V V ℂ)
      (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ) : Matrix V V ℂ →L[ℝ] Matrix V V ℂ) 0 :=
    hasStrictFDerivAt_exp_zero
  let logLocal := hexp0.localInverse exp (ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ)) 0
  have hlog1 : logLocal 1 = 0 := by
    simpa only [logLocal, NormedSpace.exp_zero] using hexp0.localInverse_apply_image
  have hlog_deriv : HasStrictFDerivAt logLocal
      ((ContinuousLinearEquiv.refl ℝ (Matrix V V ℂ)).symm : Matrix V V ℂ →L[ℝ] Matrix V V ℂ) 1 := by
    simpa only [logLocal, NormedSpace.exp_zero] using hexp0.to_localInverse
  let projSU : Matrix V V ℂ →L[ℝ] su V := projSULin.toContinuousLinearMap
  let Ψ : (Fin D → ℝ) → su V := fun x ↦ projSU (logLocal (Φ x))
  let E_b : (Fin D → ℝ) ≃L[ℝ] su V := b.equivFun.symm.toContinuousLinearEquiv
  have hΨ_deriv : HasStrictFDerivAt Ψ (E_b : (Fin D → ℝ) →L[ℝ] su V) 0 := by
    refine (projSU.hasStrictFDerivAt.comp (0 : Fin D → ℝ)
      ((hΦ0.symm ▸ hlog_deriv).comp (0 : Fin D → ℝ) hΦ_deriv)).congr_fderiv ?_
    ext1 x
    have hlist (l : List (Fin D)) :
        (l.map fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) k).smulRight (v k))).sum x =
          (l.map fun k ↦ x k • v k).sum := by
      induction l with | nil => simp | cons k tl ih => simp [ih]
    have hcoe_sum : ∑ k : Fin D, x k • v k = ((b.equivFun.symm x : su V) : Matrix V V ℂ) := by
      rw [Module.Basis.equivFun_symm_apply]; simp [v]
    change projSULin ((List.map (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) k).smulRight (v k))
      (List.finRange D)).sum x) = b.equivFun.symm x
    rw [hlist, ← Fin.sum_univ_def, hcoe_sum, projSULin_coe]
  obtain ⟨N_U, hNU_sub, hNU_open, h1_NU⟩ :=
    mem_nhds_iff.mp (eventually_localInverse_exp_mem_su hexp0)
  have hΨ0 : Ψ 0 = 0 := by dsimp only [Ψ]; rw [show Φ 0 = 1 from hΦ0, hlog1, map_zero]
  obtain ⟨W₀, hW₀_sub, hW₀_open, h0_W₀⟩ :=
    mem_nhds_iff.mp <| show Ψ '' (Φ ⁻¹' N_U) ∈ 𝓝 (0 : su V) by
    rw [← hΨ0, ← hΨ_deriv.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map <|
      hΦ_deriv.continuousAt.preimage_mem_nhds (hΦ0.symm ▸ hNU_open.mem_nhds h1_NU)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW₀_open
  have h0_O : (0 : Matrix V V ℂ) ∈ O := by simpa [← hO_eq] using h0_W₀
  have hlog_cont : ContinuousAt logLocal ((1 : specialUnitaryGroup V ℂ) : Matrix V V ℂ) := by
    simpa only [Submonoid.coe_one] using hlog_deriv.continuousAt
  refine Filter.mem_of_superset (Filter.inter_mem
    ((continuous_subtypeVal.continuousAt (x := (1 : specialUnitaryGroup V ℂ))).preimage_mem_nhds
      (by simpa only [Submonoid.coe_one] using hNU_open.mem_nhds h1_NU))
    ((hlog_cont.comp continuous_subtypeVal.continuousAt).preimage_mem_nhds
      (by simpa only [Function.comp_def, Submonoid.coe_one, hlog1] using hO_open.mem_nhds h0_O))) ?_
  rintro U ⟨hU_NU, hU_O⟩
  obtain ⟨hlogU_su, hexp_logU⟩ := hNU_sub hU_NU U.property
  obtain ⟨x, hx_U₀, hx_eq⟩ := hW₀_sub (hO_eq.symm ▸ hU_O :
    (⟨logLocal (U : Matrix V V ℂ), hlogU_su⟩ : su V) ∈ W₀)
  obtain ⟨g, hgH, hg_eq⟩ := hΦ_mem x
  obtain ⟨hlogΦ_su, hexp_logΦ⟩ := hNU_sub hx_U₀ (hg_eq ▸ g.property)
  have hUg : U = g := Subtype.ext <| calc
    (U : Matrix V V ℂ) = exp (logLocal (U : Matrix V V ℂ)) := hexp_logU.symm
    _ = exp (Ψ x : Matrix V V ℂ) := by rw [hx_eq]
    _ = exp (logLocal (Φ x)) := by
      change exp ((projSULin (⟨logLocal (Φ x), hlogΦ_su⟩ : su V) : su V) : Matrix V V ℂ) = _
      rw [projSULin_coe]
    _ = Φ x := hexp_logΦ
    _ = (g : Matrix V V ℂ) := hg_eq.symm
  exact hUg ▸ hgH

end L2PrivateCore

/-! ### Conjugation curves and derivatives -/

section ConjugationDerivatives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Derivative of `s ↦ exp(s • A) * X * exp((-s) • A)` at any real time `t`. -/
theorem hasDerivAt_exp_smul_mul (A X : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A))
      (exp (t • A) * (A * X - X * A) * exp ((-t) • A)) t :=
  hasDerivAt_exp_smul_mul_aux A X t

/-- First derivative at `0` of `s ↦ exp(s • A) * X * exp((-s) • A)` is `A * X - X * A`. -/
theorem deriv_exp_conj_zero (A X : Matrix V V ℂ) :
    deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A)) 0 = A * X - X * A :=
  deriv_exp_conj_zero_aux A X

/-- Second derivative `deriv (deriv _)` at `0` of `s ↦ exp(s • A) * X * exp((-s) • A)` is
`A * (A * X - X * A) - (A * X - X * A) * A`. -/
theorem deriv_deriv_exp_conj_zero (A X : Matrix V V ℂ) :
    deriv (deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A))) 0 =
      A * (A * X - X * A) - (A * X - X * A) * A :=
  deriv_deriv_exp_conj_zero_aux A X

/-- If `X` commutes with `A`, then conjugation by `exp(t • A)` leaves `X` fixed. -/
theorem exp_conj_eq_self_of_commute {A X : Matrix V V ℂ} (h : Commute X A) (t : ℝ) :
    exp (t • A) * X * exp ((-t) • A) = X := by
  open scoped Matrix.Norms.L2Operator in
  rw [((h.symm.smul_left t).exp_left).eq, Matrix.mul_assoc, neg_smul, exp_mul_exp_neg,
    Matrix.mul_one]

end ConjugationDerivatives

section IteratedDeriv

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasDerivAt_comp_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ ↦ f (s : ℂ)) f' t :=
  ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hasDerivAt_id t).ofReal_comp).congr_deriv
    (by simp)

/-- Second iterated derivative at `0` of `s ↦ exp(s • A) * X * exp((-s) • A)` (under the `ℓ²`
operator norm on `Matrix V V ℂ`) equals `A * (A * X - X * A) - (A * X - X * A) * A`. -/
theorem iteratedDeriv_two_exp_conj_zero (A X : Matrix V V ℂ) :
    iteratedDeriv 2 (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A)) 0 =
      A * (A * X - X * A) - (A * X - X * A) * A := by
  have hderiv (Y : Matrix V V ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ exp (s • A) * Y * exp ((-s) • A))
        (exp (t • A) * (A * Y - Y * A) * exp ((-t) • A)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ exp (s • A)) (exp (t • A) * A) t := by
      simpa only [← real_smul_eq_complex_smul] using
        hasDerivAt_comp_ofReal (hasDerivAt_exp_smul_const (𝕂 := ℂ) A (t : ℂ))
    have h2 : HasDerivAt (fun s : ℝ ↦ exp ((-s) • A)) ((-A) * exp ((-t) • A)) t := by
      simpa only [← real_smul_eq_complex_smul, smul_neg, ← neg_smul] using
        hasDerivAt_comp_ofReal (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-A) (t : ℂ))
    have h1Y : HasDerivAt (fun s : ℝ ↦ exp (s • A) * Y) (exp (t • A) * A * Y) t := by
      simpa only [ContinuousLinearMap.mul_apply', map_zero, zero_add] using
        (ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
          (fun _ ↦ h1) (fun _ ↦ hasDerivAt_const t Y)
    exact ((ContinuousLinearMap.mul ℝ (Matrix V V ℂ)).hasDerivAt_of_bilinear
      (fun _ ↦ h1Y) (fun _ ↦ h2)).congr_deriv
      (by simp only [ContinuousLinearMap.mul_apply']; noncomm_ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ exp (s • A) * X * exp ((-s) • A)) =
        fun t : ℝ ↦ exp (t • A) * (A * X - X * A) * exp ((-t) • A) from
      funext fun t ↦ (hderiv X t).deriv]
  simpa only [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] using
    (hderiv (A * X - X * A) 0).deriv

end IteratedDeriv

/-! ### Lie–Trotter product formula and closed-subgroup Lie algebras -/

section TrotterAndLieAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lie–Trotter product formula** for complex matrices: for any `A, B : Matrix V V ℂ` and `t : ℝ`,
`(exp ((t / n) • A) * exp ((t / n) • B)) ^ n → exp (t • (A + B))` as `n → ∞`. -/
theorem tendsto_exp_div_mul_exp_div_pow (A B : Matrix V V ℂ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (exp ((t / (n : ℝ)) • A) * exp ((t / (n : ℝ)) • B)) ^ n)
      atTop (nhds (exp (t • (A + B)))) :=
  tendsto_exp_div_mul_exp_div_pow_aux A B t

private def specialUnitaryLieSubmodule (G : Subgroup (specialUnitaryGroup V ℂ))
    (hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))) : Submodule ℝ (Matrix V V ℂ) where
  carrier := {A | ∃ hA : A ∈ su V, ∀ t : ℝ, expSU ⟨t • A, (su V).smul_mem t hA⟩ ∈ G}
  zero_mem' := ⟨(su V).zero_mem, fun t ↦ by
    rw [show (⟨t • (0 : Matrix V V ℂ), (su V).smul_mem t (su V).zero_mem⟩ : su V) = 0 from
      Subtype.ext (smul_zero t), expSU_zero]; exact G.one_mem⟩
  add_mem' {A B} hA hB := by
    obtain ⟨hA_su, hAG⟩ := hA; obtain ⟨hB_su, hBG⟩ := hB
    refine ⟨(su V).add_mem hA_su hB_su, fun t ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦
        (expSU ⟨(t / (n : ℝ)) • A, (su V).smul_mem _ hA_su⟩ *
          expSU ⟨(t / (n : ℝ)) • B, (su V).smul_mem _ hB_su⟩) ^ n) atTop
        (nhds (expSU ⟨t • (A + B), (su V).smul_mem t ((su V).add_mem hA_su hB_su)⟩)) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      simpa only [Function.comp_def, SubmonoidClass.coe_pow, Submonoid.coe_mul, coe_expSU]
        using tendsto_exp_div_mul_exp_div_pow A B t
    exact hG.mem_of_tendsto htend <| Eventually.of_forall fun n ↦
      G.pow_mem (G.mul_mem (hAG (t / (n : ℝ))) (hBG (t / (n : ℝ)))) n
  smul_mem' r {A} hA := by
    obtain ⟨hA_su, hAG⟩ := hA
    refine ⟨(su V).smul_mem r hA_su, fun t ↦ ?_⟩
    rw [show (⟨t • (r • A), (su V).smul_mem t ((su V).smul_mem r hA_su)⟩ : su V) =
        ⟨(t * r) • A, (su V).smul_mem (t * r) hA_su⟩ from Subtype.ext (smul_smul t r A)]
    exact hAG (t * r)

/-- The real Lie algebra of a closed subgroup `G ≤ SU(V)`, consisting of `A ∈ su(V)` whose
one-parameter subgroup `t ↦ expSU (t • A)` lies in `G`. -/
def specialUnitaryLieAlgebra (G : Subgroup (specialUnitaryGroup V ℂ))
    (hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))) : LieSubalgebra ℝ (Matrix V V ℂ) :=
  { specialUnitaryLieSubmodule G hG with
    lie_mem' := fun {A B} hA hB ↦ by
      obtain ⟨hA_su, hAG⟩ := hA; obtain ⟨hB_su, hBG⟩ := hB
      refine lie_mem_closed_submodule_of_exp_conj (W := specialUnitaryLieSubmodule G hG) fun s ↦ ?_
      let g : specialUnitaryGroup V ℂ := expSU ⟨s • A, (su V).smul_mem s hA_su⟩
      let gU : unitaryGroup V ℂ := ⟨g.val, specialUnitaryGroup_le_unitaryGroup g.property⟩
      have hconj : exp (s • A) * B * exp ((-s) • A) =
          (gU : Matrix V V ℂ) * B * (gU : Matrix V V ℂ)ᴴ := by
        change _ = exp (s • A) * B * (exp (s • A))ᴴ
        rw [exp_smul_conjTranspose_of_mem_su hA_su s]
      have hC_su := hconj ▸ unitary_conj_mem_su gU hB_su
      refine ⟨hC_su, fun t ↦ ?_⟩
      have hU_eq : expSU ⟨t • (exp (s • A) * B * exp ((-s) • A)), (su V).smul_mem t hC_su⟩ =
          g * expSU ⟨t • B, (su V).smul_mem t hB_su⟩ * g⁻¹ := by
        apply Subtype.ext
        change exp (t • (exp (s • A) * B * exp ((-s) • A))) =
          (g : Matrix V V ℂ) * exp (t • B) * star (g : Matrix V V ℂ)
        rw [hconj, ← smul_mul_assoc, ← mul_smul_comm, exp_unitary_conj, star_eq_conjTranspose]
      rw [hU_eq]; exact G.mul_mem (G.mul_mem (hAG s) (hBG t)) (G.inv_mem (hAG s)) }

/-- Definitional carrier characterization of `Matrix.specialUnitaryLieAlgebra`. -/
theorem specialUnitaryLieAlgebra_def (G : Subgroup (specialUnitaryGroup V ℂ))
    (hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))) :
    (specialUnitaryLieAlgebra G hG : Set (Matrix V V ℂ)) =
      {A : Matrix V V ℂ | ∃ hA : A ∈ su V, ∀ t : ℝ, expSU ⟨t • A, (su V).smul_mem t hA⟩ ∈ G} := by
  rfl

/-- Membership characterization for `Matrix.specialUnitaryLieAlgebra`. -/
@[simp]
theorem mem_specialUnitaryLieAlgebra_iff {G : Subgroup (specialUnitaryGroup V ℂ)}
    {hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))} {A : Matrix V V ℂ} :
    A ∈ specialUnitaryLieAlgebra G hG ↔
      ∃ hA : A ∈ su V, ∀ t : ℝ, expSU ⟨t • A, (su V).smul_mem t hA⟩ ∈ G := by rfl

/-- For `A : LieAlgebra.Unitary.su V`, membership in `specialUnitaryLieAlgebra G hG` is equivalent
to the entire one-parameter subgroup `t ↦ expSU (t • A)` lying in `G`. -/
theorem coe_mem_specialUnitaryLieAlgebra_iff {G : Subgroup (specialUnitaryGroup V ℂ)}
    {hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))} (A : su V) :
    (A : Matrix V V ℂ) ∈ specialUnitaryLieAlgebra G hG ↔ ∀ t : ℝ, expSU (t • A) ∈ G :=
  ⟨fun ⟨_, h⟩ t ↦ h t, fun h ↦ ⟨A.property, fun t ↦ h t⟩⟩

/-- The Lie algebra of every closed subgroup of `SU(V)` is contained in `su(V)`. -/
theorem specialUnitaryLieAlgebra_le_su (G : Subgroup (specialUnitaryGroup V ℂ))
    (hG : IsClosed (G : Set (specialUnitaryGroup V ℂ))) :
    specialUnitaryLieAlgebra G hG ≤ su V := fun _ hA ↦ hA.1

/-- Monotonicity of `Matrix.specialUnitaryLieAlgebra` with respect to subgroup inclusion. -/
theorem specialUnitaryLieAlgebra_mono {G₁ G₂ : Subgroup (specialUnitaryGroup V ℂ)}
    (hG₁ : IsClosed (G₁ : Set (specialUnitaryGroup V ℂ)))
    (hG₂ : IsClosed (G₂ : Set (specialUnitaryGroup V ℂ))) (hle : G₁ ≤ G₂) :
    specialUnitaryLieAlgebra G₁ hG₁ ≤ specialUnitaryLieAlgebra G₂ hG₂ :=
  fun _ ⟨hA, hAG⟩ ↦ ⟨hA, fun t ↦ hle (hAG t)⟩

/-- The Lie algebra of the full group `⊤ : Subgroup (SU(V))` is `su(V)`. -/
@[simp]
theorem specialUnitaryLieAlgebra_top :
    specialUnitaryLieAlgebra (⊤ : Subgroup (specialUnitaryGroup V ℂ)) isClosed_univ = su V := by
  ext A; simp

/-- The Lie algebra of the trivial subgroup `⊥ : Subgroup (SU(V))` is `⊥`. -/
@[simp]
theorem specialUnitaryLieAlgebra_bot :
    specialUnitaryLieAlgebra (⊥ : Subgroup (specialUnitaryGroup V ℂ)) isClosed_singleton = ⊥ := by
  ext A; rw [mem_specialUnitaryLieAlgebra_iff, LieSubalgebra.mem_bot]
  refine ⟨fun ⟨_, h⟩ ↦ eq_zero_of_forall_exp_smul_eq_one fun t ↦ by
      simpa only [coe_expSU, Submonoid.coe_one] using
        congrArg Subtype.val (Subgroup.mem_bot.mp (h t)),
    fun h ↦ h ▸ ⟨(su V).zero_mem, fun t ↦ by
      rw [show (⟨t • (0 : Matrix V V ℂ), (su V).smul_mem t (su V).zero_mem⟩ : su V) = 0 from
        Subtype.ext (smul_zero t), expSU_zero]; exact Subgroup.one_mem _⟩⟩

/-- Every real Lie subalgebra `L` of `Matrix V V ℂ` is invariant under conjugation by
`exp (t • A)` for all `A ∈ L` and `t : ℝ`. -/
theorem exp_conj_mem_lieSubalgebra (L : LieSubalgebra ℝ (Matrix V V ℂ)) {A Y : Matrix V V ℂ}
    (hA : A ∈ L) (hY : Y ∈ L) (t : ℝ) : exp (t • A) * Y * exp ((-t) • A) ∈ L :=
  exp_conj_mem_lieSubalgebra_aux L hA hY t

end TrotterAndLieAlgebra

/-! ### Finite-product generation of `SU(V)` -/

section FiniteGeneration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subgroup of `SU(V)` generated by `{exp(t • A) | A ∈ S, t ∈ ℝ}` for `S ⊆ su(V)`. -/
def oneParamSubgroupClosure (S : Set (Matrix V V ℂ)) (hS : S ⊆ su V) :
    Subgroup (specialUnitaryGroup V ℂ) :=
  Subgroup.closure
    {U | ∃ (A : Matrix V V ℂ) (hA : A ∈ S) (t : ℝ),
      U = expSU ⟨t • A, (su V).smul_mem t (hS hA)⟩}

/-- Definitional formula for `Matrix.oneParamSubgroupClosure`. -/
theorem oneParamSubgroupClosure_def (S : Set (Matrix V V ℂ)) (hS : S ⊆ su V) :
    oneParamSubgroupClosure S hS =
      Subgroup.closure {U | ∃ (A : Matrix V V ℂ) (hA : A ∈ S) (t : ℝ),
        U = expSU ⟨t • A, (su V).smul_mem t (hS hA)⟩} := by rfl

/-- Every one-parameter exponential `expSU (t • A)` with `A ∈ S` belongs to
`oneParamSubgroupClosure S hS`. -/
theorem expSU_mem_oneParamSubgroupClosure {S : Set (Matrix V V ℂ)} (hS : S ⊆ su V)
    {A : Matrix V V ℂ} (hA : A ∈ S) (t : ℝ) :
    expSU ⟨t • A, (su V).smul_mem t (hS hA)⟩ ∈ oneParamSubgroupClosure S hS :=
  Subgroup.subset_closure ⟨A, hA, t, rfl⟩

/-- Monotonicity of `Matrix.oneParamSubgroupClosure` in the generating set `S`. -/
theorem oneParamSubgroupClosure_mono {S₁ S₂ : Set (Matrix V V ℂ)}
    (hS₁ : S₁ ⊆ su V) (hS₂ : S₂ ⊆ su V) (hsub : S₁ ⊆ S₂) :
    oneParamSubgroupClosure S₁ hS₁ ≤ oneParamSubgroupClosure S₂ hS₂ :=
  Subgroup.closure_mono fun _ ⟨A, hA, t, hU⟩ ↦ ⟨A, hsub hA, t, hU⟩

/-- For any subset `S ⊆ su(V)`, `lieSpan ℝ (Matrix V V ℂ) S` is an ideal inside the Lie algebra
of `(oneParamSubgroupClosure S hS).topologicalClosure`. -/
theorem lie_mem_lieSpan_of_mem_specialUnitaryLieAlgebra {S : Set (Matrix V V ℂ)} (hS : S ⊆ su V)
    {X Y : Matrix V V ℂ}
    (hX : X ∈ specialUnitaryLieAlgebra (oneParamSubgroupClosure S hS).topologicalClosure
      (oneParamSubgroupClosure S hS).isClosed_topologicalClosure)
    (hY : Y ∈ LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S) :
    ⁅X, Y⁆ ∈ LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S := by
  let L : LieSubalgebra ℝ (Matrix V V ℂ) := LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S
  have hL_closed : IsClosed (L.toSubmodule : Set (Matrix V V ℂ)) := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix V V ℂ) := Matrix.l2OpNormedAlgebraReal
    exact L.toSubmodule.isClosed_of_finiteDimensional
  let K : Subgroup (specialUnitaryGroup V ℂ) :=
    { carrier := {g | (∀ Z ∈ L, (g : Matrix V V ℂ) * Z * (g : Matrix V V ℂ)ᴴ ∈ L) ∧
        (∀ Z ∈ L, (g : Matrix V V ℂ)ᴴ * Z * (g : Matrix V V ℂ) ∈ L)}
      one_mem' := ⟨fun Z hZ ↦ by simpa using hZ, fun Z hZ ↦ by simpa using hZ⟩
      mul_mem' := fun {g₁ g₂} ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦
        ⟨fun Z hZ ↦ by
          simpa only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc] using h₁ _ (h₂ Z hZ),
         fun Z hZ ↦ by
          simpa only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc] using
            h₂' _ (h₁' Z hZ)⟩
      inv_mem' := fun {g} ⟨h₁, h₂⟩ ↦ by
        have hgi : ((g⁻¹ : specialUnitaryGroup V ℂ) : Matrix V V ℂ) = (g : Matrix V V ℂ)ᴴ :=
          star_eq_conjTranspose _
        exact ⟨fun Z hZ ↦ by rw [hgi, conjTranspose_conjTranspose]; exact h₂ Z hZ,
          fun Z hZ ↦ by rw [hgi, conjTranspose_conjTranspose]; exact h₁ Z hZ⟩ }
  have hK_closed : IsClosed (K : Set (specialUnitaryGroup V ℂ)) := by
    have hK_eq : (K : Set (specialUnitaryGroup V ℂ)) =
        (⋂ Z : L, {g : specialUnitaryGroup V ℂ |
          (g : Matrix V V ℂ) * Z.val * (g : Matrix V V ℂ)ᴴ ∈ L.toSubmodule}) ∩
        (⋂ Z : L, {g : specialUnitaryGroup V ℂ |
          (g : Matrix V V ℂ)ᴴ * Z.val * (g : Matrix V V ℂ) ∈ L.toSubmodule}) := by
      ext g; simp [K, L]
    rw [hK_eq]
    exact (isClosed_iInter fun Z ↦ hL_closed.preimage
        ((continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.star)).inter
      (isClosed_iInter fun Z ↦ hL_closed.preimage
        ((continuous_subtypeVal.star.mul continuous_const).mul continuous_subtypeVal))
  have hle_K : oneParamSubgroupClosure S hS ≤ K := by
    rw [oneParamSubgroupClosure_def, Subgroup.closure_le]
    rintro _ ⟨A, hA, t, rfl⟩
    exact ⟨fun Z hZ ↦ by
        simpa only [coe_expSU, exp_smul_conjTranspose_of_mem_su (hS hA) t] using
          exp_conj_mem_lieSubalgebra L (LieSubalgebra.subset_lieSpan hA) hZ t,
      fun Z hZ ↦ by
        simpa only [coe_expSU, exp_smul_conjTranspose_of_mem_su (hS hA) t, neg_neg] using
          exp_conj_mem_lieSubalgebra L (LieSubalgebra.subset_lieSpan hA) hZ (-t)⟩
  have hcl_K := Subgroup.topologicalClosure_minimal _ hle_K hK_closed
  obtain ⟨hX_su, hXG⟩ := hX
  refine lie_mem_closed_submodule_of_exp_conj (W := L.toSubmodule) fun s ↦ ?_
  have hmem : exp (s • X) * Y * exp ((-s) • X) ∈ L := by
    simpa only [coe_expSU, exp_smul_conjTranspose_of_mem_su hX_su s] using (hcl_K (hXG s)).1 Y hY
  exact hmem

/-- **Finite-product generation of `SU(V)` (Jurdjevic–Sussmann / Agrachev–Sachkov)**: if
`S ⊆ su(V)` generates `su(V)` as a real Lie algebra, then `oneParamSubgroupClosure S hS = ⊤`. -/
theorem oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su {S : Set (Matrix V V ℂ)} (hS : S ⊆ su V)
    (hspan : LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S = su V) :
    oneParamSubgroupClosure S hS = ⊤ := by
  let H := oneParamSubgroupClosure S hS
  let T : Set (Matrix V V ℂ) :=
    {M | ∃ g ∈ H, ∃ A ∈ S, M = (g : Matrix V V ℂ) * A * (g : Matrix V V ℂ)ᴴ}
  let W : Submodule ℝ (Matrix V V ℂ) := Submodule.span ℝ T
  have hW_conj : ∀ g ∈ H, ∀ w ∈ W, (g : Matrix V V ℂ) * w * (g : Matrix V V ℂ)ᴴ ∈ W := by
    intro g hg w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [Matrix.mul_add, Matrix.add_mul]; exact W.add_mem hx hy)
      (fun r _ _ hx ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; exact W.smul_mem r hx) hw
    rintro M ⟨h, hh, A, hA, rfl⟩
    refine Submodule.subset_span ⟨g * h, H.mul_mem hg hh, A, hA, ?_⟩
    simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  let N : LieSubalgebra ℝ (Matrix V V ℂ) :=
    { carrier := {X | ∀ w ∈ W, ⁅X, w⁆ ∈ W}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {_ _} hX hY w hw ↦ by rw [add_lie]; exact W.add_mem (hX w hw) (hY w hw)
      smul_mem' := fun r {_} hX w hw ↦ by rw [smul_lie]; exact W.smul_mem r (hX w hw)
      lie_mem' := fun {_ _} hX hY w hw ↦ by
        rw [lie_lie]; exact W.sub_mem (hX _ (hY w hw)) (hY _ (hX w hw)) }
  have hspan_le_N : LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S ≤ N :=
    LieSubalgebra.lieSpan_le.mpr fun A hA w hw ↦ lie_mem_closed_submodule_of_exp_conj fun s ↦ by
      simpa only [coe_expSU, exp_smul_conjTranspose_of_mem_su (hS hA) s] using
        hW_conj _ (expSU_mem_oneParamSubgroupClosure hS hA s) w hw
  let LcapW : LieSubalgebra ℝ (Matrix V V ℂ) :=
    { carrier := {X | X ∈ LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S ∧ X ∈ W}
      zero_mem' := ⟨(LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S).zero_mem, W.zero_mem⟩
      add_mem' := fun {_ _} ⟨hX1, hX2⟩ ⟨hY1, hY2⟩ ↦
        ⟨(LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S).add_mem hX1 hY1, W.add_mem hX2 hY2⟩
      smul_mem' := fun r {_} ⟨hX1, hX2⟩ ↦
        ⟨(LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S).smul_mem r hX1, W.smul_mem r hX2⟩
      lie_mem' := fun {_ _} ⟨hX1, _⟩ ⟨hY1, hY2⟩ ↦
        ⟨(LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S).lie_mem hX1 hY1, hspan_le_N hX1 _ hY2⟩ }
  have hsu_le_W : (su V : Set (Matrix V V ℂ)) ⊆ (W : Set (Matrix V V ℂ)) :=
    fun X hX ↦ ((LieSubalgebra.lieSpan_le (K := LcapW)).mpr (fun A hA ↦
      ⟨LieSubalgebra.subset_lieSpan hA, Submodule.subset_span ⟨1, H.one_mem, A, hA, by simp⟩⟩)
      (hspan.symm ▸ hX)).2
  let T' : Set (su V) := {X | (X : Matrix V V ℂ) ∈ T}
  have hspan_T' : Submodule.span ℝ T' = ⊤ := by
    rw [eq_top_iff]; intro X _
    have hXW : (X : Matrix V V ℂ) ∈ Submodule.span ℝ T := hsu_le_W X.property
    have hT_eq : T = (su V).toSubmodule.subtype '' T' := by
      ext M; refine ⟨fun hM ↦ ?_, fun ⟨_, hM, hEq⟩ ↦ hEq ▸ hM⟩
      rcases hM with ⟨g, hg, A, hA, rfl⟩
      exact ⟨⟨_, unitary_conj_mem_su ⟨g.val, specialUnitaryGroup_le_unitaryGroup g.property⟩
          (hS hA)⟩,
        ⟨g, hg, A, hA, rfl⟩, rfl⟩
    rw [hT_eq, ← Submodule.map_span] at hXW
    obtain ⟨Y, hY, hYX⟩ := hXW; exact Subtype.ext hYX ▸ hY
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ T'
  rw [hspan_T'] at hs_span
  let : Fintype s := hs_li.setFinite.fintype
  let D : ℕ := Fintype.card s
  let eqv : Fin D ≃ s := (Fintype.equivFin s).symm
  let b : Module.Basis (Fin D) ℝ (su V) := Module.Basis.mk (hs_li.comp eqv eqv.injective) (by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq, hs_span])
  have hfac (x : Fin D → ℝ) (k : Fin D) :
      ∃ U ∈ H, (U : Matrix V V ℂ) = exp (x k • (b k : Matrix V V ℂ)) := by
    obtain ⟨g, hg, A, hA, hv⟩ : (b k : Matrix V V ℂ) ∈ T := by
      change b k ∈ T'; rw [Module.Basis.mk_apply]; exact hs_sub (eqv k).property
    refine ⟨g * expSU ⟨x k • A, (su V).smul_mem (x k) (hS hA)⟩ * g⁻¹,
      H.mul_mem (H.mul_mem hg (expSU_mem_oneParamSubgroupClosure hS hA (x k))) (H.inv_mem hg), ?_⟩
    change (g : Matrix V V ℂ) * exp (x k • A) * star (g : Matrix V V ℂ) =
      exp (x k • (b k : Matrix V V ℂ))
    rw [hv, ← smul_mul_assoc, ← mul_smul_comm, star_eq_conjTranspose]
    exact (exp_unitary_conj ⟨g.val, specialUnitaryGroup_le_unitaryGroup g.property⟩ (x k • A)).symm
  have hH_open := H.isOpen_of_mem_nhds (subgroup_mem_nhds_one_of_basis_prod b hfac)
  have hH_univ : (H : Set (specialUnitaryGroup V ℂ)) = Set.univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH_open, hH_open⟩ ⟨1, H.one_mem⟩
  ext U
  exact ⟨fun _ ↦ Subgroup.mem_top U, fun _ ↦ show U ∈ (H : Set _) by rw [hH_univ]; trivial⟩

/-- Corollary: if `S ⊆ su(V)` generates `su(V)` as a real Lie algebra, then the topological
closure of `oneParamSubgroupClosure S hS` is all of `SU(V)`. -/
theorem topologicalClosure_oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su
    {S : Set (Matrix V V ℂ)} (hS : S ⊆ su V)
    (hspan : LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) S = su V) :
    (oneParamSubgroupClosure S hS).topologicalClosure = ⊤ := by
  rw [oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su hS hspan]
  exact top_le_iff.mp (Subgroup.le_topologicalClosure ⊤)

end FiniteGeneration

/-! ### Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

private lemma exp_smul_diagI (r : ℝ) :
    exp (r • LieAlgebra.Unitary.diagI) =
      diagonal fun k : Fin 2 ↦ Complex.exp ((r : ℂ) * if k = 0 then Complex.I else -Complex.I) := by
  rw [real_smul_eq_complex_smul, LieAlgebra.Unitary.diagI_def, ← diagonal_smul, exp_diagonal]
  congr 1; funext k; simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- Concrete `Fin 2` evaluation: `expSU ((π / 2) • diagI)` has underlying matrix `diag(i, -i)`,
a non-identity element of `SU(2)`. -/
theorem expSU_pi_div_two_diagI_fin_two :
    (expSU ((Real.pi / 2) • ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩) :
        Matrix (Fin 2) (Fin 2) ℂ) = LieAlgebra.Unitary.diagI ∧
      expSU ((Real.pi / 2) • ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩) ≠ 1 := by
  have heval : (expSU ((Real.pi / 2) •
      ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩) : Matrix (Fin 2) (Fin 2) ℂ) =
      LieAlgebra.Unitary.diagI := by
    rw [coe_expSU]; change exp ((Real.pi / 2 : ℝ) • LieAlgebra.Unitary.diagI) = _
    rw [exp_smul_diagI, LieAlgebra.Unitary.diagI_def]; congr 1; funext k; fin_cases k
    · simp [Complex.exp_pi_div_two_mul_I]
    · change Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * (-Complex.I)) = -Complex.I
      rw [show ((Real.pi / 2 : ℝ) : ℂ) * -Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  refine ⟨heval, fun h ↦ ?_⟩
  have h00 :=
    congrArg (fun U : specialUnitaryGroup (Fin 2) ℂ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [heval] at h00
  simp only [LieAlgebra.Unitary.diagI_apply, ↓reduceIte, Submonoid.coe_one, one_apply_eq] at h00
  have hre := congrArg Complex.re h00; simp at hre

/-- Concrete `Fin 2` witness applying `exists_mem_su_exp_eq` to `-1 ∈ SU(2)`. -/
theorem exists_mem_su_exp_eq_neg_one_fin_two :
    ∃ (U : specialUnitaryGroup (Fin 2) ℂ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧ U ≠ 1 ∧
      ∃ A ∈ su (Fin 2), exp A = (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  let U : specialUnitaryGroup (Fin 2) ℂ :=
    expSU (Real.pi • ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩)
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [coe_expSU]; change exp (Real.pi • LieAlgebra.Unitary.diagI) = -1
    rw [exp_smul_diagI]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_pi_mul_I]
  refine ⟨U, hU, fun h ↦ ?_, exists_mem_su_exp_eq U⟩
  have h00 :=
    congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [hU] at h00; simp only [Matrix.neg_apply, one_apply_eq, Submonoid.coe_one] at h00
  norm_num at h00

/-- Concrete `Fin 2` witness for `oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su`: `{diagI,
offDiagReal}` generates `su(Fin 2)`, so its one-parameter subgroups generate all of `SU(2)`. -/
theorem oneParamSubgroupClosure_diagI_offDiagReal_fin_two :
    let S : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
      {LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.offDiagReal}
    have hS : S ⊆ su (Fin 2) := by
      rintro M (rfl | rfl)
      · exact LieAlgebra.Unitary.diagI_mem_su
      · exact LieAlgebra.Unitary.offDiagReal_mem_su
    oneParamSubgroupClosure S hS = ⊤ := by
  intro S hS; refine oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su hS ?_
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr hS) fun A hA ↦ ?_
  let L := LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℂ) S
  have hd : LieAlgebra.Unitary.diagI ∈ L := LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  have ho : LieAlgebra.Unitary.offDiagReal ∈ L :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmem := L.add_mem (L.add_mem (L.smul_mem (A 0 0).im hd) (L.smul_mem (A 0 1).re ho))
    (L.smul_mem ((A 0 1).im / 2) (L.lie_mem hd ho))
  have hA_eq : A = (A 0 0).im • LieAlgebra.Unitary.diagI +
      (A 0 1).re • LieAlgebra.Unitary.offDiagReal +
      ((A 0 1).im / 2) • ⁅LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.offDiagReal⁆ := by
    have hskew := LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u _ hA)
    have h00_re := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ hA) 0
    have h11_eq : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right <| by
      simpa [trace, Fin.sum_univ_two] using LieAlgebra.Unitary.trace_eq_zero_of_mem_su hA
    have h10_eq : A 1 0 = -star (A 0 1) := by simpa using congrArg star (hskew 0 1)
    have hbr_def : ⁅LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.offDiagReal⁆ =
        LieAlgebra.Unitary.diagI * LieAlgebra.Unitary.offDiagReal -
          LieAlgebra.Unitary.offDiagReal * LieAlgebra.Unitary.diagI := rfl
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [hbr_def, Matrix.mul_apply, Fin.sum_univ_two, LieAlgebra.Unitary.diagI_apply,
        LieAlgebra.Unitary.offDiagReal_apply, Complex.real_smul, h00_re, h11_eq, h10_eq]
  exact hA_eq ▸ hmem

end FinTwoWitnesses

end Matrix

end
