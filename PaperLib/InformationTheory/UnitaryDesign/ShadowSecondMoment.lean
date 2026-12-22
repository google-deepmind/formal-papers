module

public import PaperLib.InformationTheory.UnitaryDesign.CliffordThreeDesign
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Classical Shadow Second-Moment Formula and Sharp Bound

Exact `3`-copy Haar twirl trace identity for traceless observables, summed classical shadow
second-moment formula for arbitrary unitary `3`-designs, and the sharp `≤ 3 Re Tr(O²)` second-moment
upper bound against any density matrix and POVM.

## Main declarations
* `Matrix.trace_haarTensorTwirl_three_shadow`: exact rational formula for
  `Tr((E_{x,x} ⊗ E_{x,x} ⊗ A_x) Φ_{H,3}(O ⊗ O ⊗ ρ))` when `Tr(O) = 0` and `Tr(ρ) = 1`.
* `Matrix.shadow_second_moment_eq_of_isUnitaryDesign_three`: exact second-moment formula over any
  unitary `3`-design `S` and resolution of the identity `∑ x, A_x = 1`.
* `Matrix.shadow_second_moment_le_three_trace_sq`: sharp upper bound `≤ 3 Re Tr(O²)` for any
  unitary `3`-design `S`, traceless Hermitian `O`, density matrix `ρ`, and POVM `{A_x}`.

## References

* E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, et al., *Noise-mitigated
  randomized measurements and self-calibrating shadow estimation*, arXiv:2403.04751 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

section ShadowBound

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private lemma trace_conj_eq {m : Type*} [Fintype m] [DecidableEq m]
    {U A : Matrix m m ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ; decide

omit [DecidableEq d] in
private lemma sum_fin3_eq {M : Type*} [AddCommMonoid M] (f : (Fin 3 → d) → M) :
    (∑ x : Fin 3 → d, f x) = ∑ a : d, ∑ b : d, ∑ c : d, f ![a, b, c] := by
  let e : (Fin 3 → d) ≃ d × (d × d) :=
    { toFun := fun x ↦ (x 0, (x 1, x 2)), invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun x ↦ funext fun r ↦ by fin_cases r <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ f ![p.1, p.2.1, p.2.2])
    (fun x ↦ by dsimp [e]; congr 1; funext r; fin_cases r <;> rfl)]
  simp only [Fintype.sum_prod_type]

private lemma trace_V_conjTranspose_mul_kron (σ : Equiv.Perm (Fin 3)) (A B C : Matrix d d ℂ) :
    ((tensorPermMatrix d 3 σ)ᴴ * piKronecker ![A, B, C]).trace =
      ∑ x : Fin 3 → d, A (x (σ⁻¹ 0)) (x 0) * B (x (σ⁻¹ 1)) (x 1) * C (x (σ⁻¹ 2)) (x 2) := by
  rw [tensorPermMatrix_conjTranspose, Matrix.trace]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (x ∘ (σ⁻¹ : Equiv.Perm (Fin 3)))]
  · rw [tensorPermMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by funext r; simp) h),
      one_mul, piKronecker_apply, Fin.prod_univ_three]; rfl
  · intro z _ hz
    have hne : x ≠ z ∘ ((σ⁻¹)⁻¹ : Equiv.Perm (Fin 3)) :=
      fun h ↦ hz (by funext r; simpa using (congrFun h (σ⁻¹ r)).symm)
    rw [tensorPermMatrix_apply, ite_eq_right_iff.mpr (absurd · hne), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma trace_V_mul_kron (A B C : Matrix d d ℂ) :
    ((tensorPermMatrix d 3 1)ᴴ * piKronecker ![A, B, C]).trace = A.trace * B.trace * C.trace ∧
    ((tensorPermMatrix d 3 (Equiv.swap 0 1))ᴴ * piKronecker ![A, B, C]).trace =
      (A * B).trace * C.trace ∧
    ((tensorPermMatrix d 3 (Equiv.swap 0 2))ᴴ * piKronecker ![A, B, C]).trace =
      (A * C).trace * B.trace ∧
    ((tensorPermMatrix d 3 (Equiv.swap 1 2))ᴴ * piKronecker ![A, B, C]).trace =
      A.trace * (B * C).trace ∧
    ((tensorPermMatrix d 3 (Equiv.swap 0 1 * Equiv.swap 1 2))ᴴ * piKronecker ![A, B, C]).trace =
      (A * B * C).trace ∧
    ((tensorPermMatrix d 3 (Equiv.swap 1 2 * Equiv.swap 0 1))ᴴ * piKronecker ![A, B, C]).trace =
      (A * C * B).trace := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [trace_V_conjTranspose_mul_kron, sum_fin3_eq]
  · simp only [show ∀ r : Fin 3, ((1 : Equiv.Perm (Fin 3))⁻¹ : Equiv.Perm (Fin 3)) r = ![0, 1, 2] r
      by decide, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.trace, Matrix.diag_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  · simp only [show ∀ r : Fin 3,
      ((Equiv.swap (0 : Fin 3) 1)⁻¹ : Equiv.Perm (Fin 3)) r = ![1, 0, 2] r by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.mul_sum,
      ← Finset.sum_mul]; rw [Finset.sum_comm]
  · simp only [show ∀ r : Fin 3,
      ((Equiv.swap (0 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3)) r = ![2, 1, 0] r by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    calc ∑ a : d, ∑ b : d, ∑ c : d, A c a * B b b * C a c
        = ∑ a : d, ∑ b : d, (∑ c : d, A c a * C a c) * B b b :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ a : d, (∑ c : d, A c a * C a c) * ∑ b : d, B b b :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ c : d, ∑ a : d, A c a * C a c) * ∑ b : d, B b b := by
          rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm
  · simp only [show ∀ r : Fin 3,
      ((Equiv.swap (1 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3)) r = ![0, 2, 1] r by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
  · simp only [show ∀ r : Fin 3, ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ :
      Equiv.Perm (Fin 3)) r = ![2, 0, 1] r by decide, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.sum_mul]
    calc ∑ a, ∑ b, ∑ c, A c a * B a b * C b c
        = ∑ a, ∑ c, ∑ b, A c a * B a b * C b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, A c a * B a b * C b c := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, A c a * B a b * C b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · simp only [show ∀ r : Fin 3, ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ :
      Equiv.Perm (Fin 3)) r = ![1, 2, 0] r by decide, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma trace_V_three_vals :
    (tensorPermMatrix d 3 1).trace = (Fintype.card d : ℂ) ^ 3 ∧
    (tensorPermMatrix d 3 (Equiv.swap 0 1)).trace = (Fintype.card d : ℂ) ^ 2 ∧
    (tensorPermMatrix d 3 (Equiv.swap 0 2)).trace = (Fintype.card d : ℂ) ^ 2 ∧
    (tensorPermMatrix d 3 (Equiv.swap 1 2)).trace = (Fintype.card d : ℂ) ^ 2 ∧
    (tensorPermMatrix d 3 (Equiv.swap 0 1 * Equiv.swap 1 2)).trace = (Fintype.card d : ℂ) ∧
    (tensorPermMatrix d 3 (Equiv.swap 1 2 * Equiv.swap 0 1)).trace = (Fintype.card d : ℂ) := by
  have hone : piKronecker ![(1 : Matrix d d ℂ), 1, 1] = 1 := by
    rw [show ![(1 : Matrix d d ℂ), 1, 1] = fun _ : Fin 3 ↦ (1 : Matrix d d ℂ) by
      funext r; fin_cases r <;> rfl]; exact piKronecker_one
  have htr : ∀ τ : Equiv.Perm (Fin 3), (tensorPermMatrix d 3 τ).trace =
      ((tensorPermMatrix d 3 τ⁻¹)ᴴ * piKronecker ![(1 : Matrix d d ℂ), 1, 1]).trace := fun τ ↦ by
    rw [hone, Matrix.mul_one, tensorPermMatrix_conjTranspose, inv_inv]
  have hv := trace_V_mul_kron (1 : Matrix d d ℂ) 1 1
  have hc : (1 : Matrix d d ℂ).trace = (Fintype.card d : ℂ) := by simp [Matrix.trace]
  exact ⟨by rw [htr, inv_one, hv.1, hc]; ring,
    by rw [htr, show (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 by decide, hv.2.1,
      Matrix.mul_one, hc]; ring,
    by rw [htr, show (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 by decide, hv.2.2.1,
      Matrix.mul_one, hc]; ring,
    by rw [htr, show (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 by decide, hv.2.2.2.1,
      Matrix.mul_one, hc]; ring,
    by rw [htr, show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ =
      Equiv.swap 1 2 * Equiv.swap 0 1 by decide, hv.2.2.2.2.2, Matrix.mul_one, Matrix.mul_one, hc],
    by rw [htr, show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ =
      Equiv.swap 0 1 * Equiv.swap 1 2 by decide, hv.2.2.2.2.1, Matrix.mul_one, Matrix.mul_one, hc]⟩

private lemma trace_V_conjTranspose_mul_haarTensorTwirl_three (σ : Equiv.Perm (Fin 3))
    (X : Matrix (Fin 3 → d) (Fin 3 → d) ℂ) :
    ((tensorPermMatrix d 3 σ)ᴴ * haarTensorTwirl 3 X).trace =
      ((tensorPermMatrix d 3 σ)ᴴ * X).trace := by
  let L : Matrix (Fin 3 → d) (Fin 3 → d) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ((tensorPermMatrix d 3 σ)ᴴ * M).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, trace_add]
      map_smul' := fun c M ↦ by simp [trace_smul] }
  change L (haarTensorTwirl 3 X) = ((tensorPermMatrix d 3 σ)ᴴ * X).trace
  rw [haarTensorTwirl_def, ← L.integral_comp_comm (integrable_unitaryGroup_piKronecker_conj 3 X),
    show (fun U : unitaryGroup d ℂ ↦ L (piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)) * X *
      (piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)))ᴴ)) =
      fun _ ↦ ((tensorPermMatrix d 3 σ)ᴴ * X).trace from funext fun U ↦ by
    dsimp [L]
    have hU1 : (piKronecker (fun _ : Fin 3 ↦ U.val))ᴴ * piKronecker (fun _ : Fin 3 ↦ U.val) =
        1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      simp [show U.valᴴ * U.val = 1 from by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property]
    rw [tensorPermMatrix_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← piKronecker_mul_tensorPermMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ X, ← Matrix.mul_assoc, trace_conj_eq hU1],
    MeasureTheory.integral_const, MeasureTheory.measureReal_def, haarProb_unitaryGroup_univ,
    ENNReal.toReal_one, one_smul]

private lemma eq_of_mem_span_V_three_of_trace_eq {H Y : Matrix (Fin 3 → d) (Fin 3 → d) ℂ}
    (hH : H ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)))
    (hY : Y ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)))
    (htr : ∀ σ : Equiv.Perm (Fin 3),
      ((tensorPermMatrix d 3 σ)ᴴ * H).trace = ((tensorPermMatrix d 3 σ)ᴴ * Y).trace) :
    H = Y := by
  set D := H - Y
  have hD_orth : ∀ M ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)), (Mᴴ * D).trace = 0 :=
    fun M hM ↦ Submodule.span_induction (fun _ ⟨σ, hσ⟩ ↦ by
        subst hσ; rw [Matrix.mul_sub, trace_sub, htr σ, sub_self])
      (by simp) (fun _ _ _ _ h1 h2 ↦ by
        rw [conjTranspose_add, Matrix.add_mul, trace_add, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, h1, smul_zero]) hM
  have htr_re : Complex.re (Dᴴ * D).trace =
      ∑ x : Fin 3 → d, ∑ y : Fin 3 → d, Complex.normSq (D y x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hDD : ∑ x : Fin 3 → d, ∑ y : Fin 3 → d, Complex.normSq (D y x) = 0 := by
    rw [← htr_re, hD_orth D (Submodule.sub_mem _ hH hY), Complex.zero_re]
  exact sub_eq_zero.mp (by
    ext y x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ Complex.normSq_nonneg _).mp hDD x (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Complex.normSq_nonneg _).mp hx y (Finset.mem_univ y)))

/-- **Exact 3-copy Haar shadow trace formula:** for any finite dimension `2 ≤ Fintype.card d`,
any traceless `O : Matrix d d ℂ`, any unit-trace `ρ : Matrix d d ℂ`, any basis outcome `x : d`,
and any operator `Ax : Matrix d d ℂ`, the `3`-copy Haar twirl trace
`Tr((E_{x,x} ⊗ E_{x,x} ⊗ Ax) * Φ_3(O ⊗ O ⊗ ρ))` equals the closed-form rational combination of
`Tr(O²)`, `Tr(O² ρ)`, `Tr(Ax)`, and `Ax x x`. -/
theorem trace_haarTensorTwirl_three_shadow
    (hd : 2 ≤ Fintype.card d) {O ρ : Matrix d d ℂ} (hO_tr : O.trace = 0) (hρ_tr : ρ.trace = 1)
    (x : d) (Ax : Matrix d d ℂ) :
    (piKronecker ![Matrix.single x x 1, Matrix.single x x 1, Ax] *
      haarTensorTwirl 3 (piKronecker ![O, O, ρ])).trace =
    ((((Fintype.card d : ℂ) + 1) * (O * O).trace - 2 * (O * O * ρ).trace) * Ax.trace +
      (-2 * (O * O).trace + 2 * (Fintype.card d : ℂ) * (O * O * ρ).trace) * Ax x x) /
    ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1) * ((Fintype.card d : ℂ) + 2)) := by
  set H := haarTensorTwirl 3 (piKronecker ![O, O, ρ]); set A := (O * O).trace
  set B := (O * O * ρ).trace; set D : ℂ := (Fintype.card d : ℂ)
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hH_mem := haarTensorTwirl_three_mem_span_tensorPermMatrix (piKronecker ![O, O, ρ])
  have hV_mem : ∀ σ, tensorPermMatrix d 3 σ ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)) :=
    fun σ ↦ Submodule.subset_span ⟨σ, rfl⟩
  have htr_OOρ := trace_V_mul_kron O O ρ
  have hH_vals : ((tensorPermMatrix d 3 1)ᴴ * H).trace = 0 ∧
      ((tensorPermMatrix d 3 s01)ᴴ * H).trace = A ∧ ((tensorPermMatrix d 3 s02)ᴴ * H).trace = 0 ∧
      ((tensorPermMatrix d 3 s12)ᴴ * H).trace = 0 ∧ ((tensorPermMatrix d 3 c1)ᴴ * H).trace = B ∧
      ((tensorPermMatrix d 3 c2)ᴴ * H).trace = B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [trace_V_conjTranspose_mul_haarTensorTwirl_three]
    · rw [htr_OOρ.1, hO_tr]; simp
    · rw [htr_OOρ.2.1, hρ_tr]; simp [A]
    · rw [htr_OOρ.2.2.1, hO_tr]; simp
    · rw [htr_OOρ.2.2.2.1, hO_tr]; simp
    · exact htr_OOρ.2.2.2.2.1
    · rw [htr_OOρ.2.2.2.2.2, trace_mul_cycle]
  set E : Matrix d d ℂ := Matrix.single x x 1
  have hE_tr : E.trace = 1 := by simp [E, Matrix.trace]
  have hEE : E * E = E := by
    ext y z; simp only [E, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hy : x = y <;> by_cases hz : x = z <;> simp [hy, hz]
  have hEAx : (E * Ax).trace = Ax x x := by rw [trace_single_mul, one_smul]
  have hM_tr : ∀ τ : Equiv.Perm (Fin 3), (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 τ).trace =
      ((tensorPermMatrix d 3 τ⁻¹)ᴴ * piKronecker ![E, E, Ax]).trace :=
    fun τ ↦ by rw [trace_mul_comm, tensorPermMatrix_conjTranspose, inv_inv]
  have htr_E := trace_V_mul_kron E E Ax
  have hMV : (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 1).trace = Ax.trace ∧
      (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 s01).trace = Ax.trace ∧
      (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 s02).trace = Ax x x ∧
      (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 s12).trace = Ax x x ∧
      (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 c1).trace = Ax x x ∧
      (piKronecker ![E, E, Ax] * tensorPermMatrix d 3 c2).trace = Ax x x :=
    ⟨by rw [hM_tr, inv_one, htr_E.1, hE_tr]; ring,
     by rw [hM_tr, show s01⁻¹ = s01 by dsimp [s01], htr_E.2.1, hEE, hE_tr]; ring,
     by rw [hM_tr, show s02⁻¹ = s02 by dsimp [s02], htr_E.2.2.1, hEAx, hE_tr]; ring,
     by rw [hM_tr, show s12⁻¹ = s12 by dsimp [s12], htr_E.2.2.2.1, hE_tr, hEAx]; ring,
     by rw [hM_tr, show c1⁻¹ = c2 by dsimp [c1, c2]; decide,
       htr_E.2.2.2.2.2, trace_mul_cycle, hEE, hEAx],
     by rw [hM_tr, show c2⁻¹ = c1 by dsimp [c1, c2]; decide, htr_E.2.2.2.2.1, hEE, hEAx]⟩
  have hVV : ∀ σ τ : Equiv.Perm (Fin 3),
      ((tensorPermMatrix d 3 σ)ᴴ * tensorPermMatrix d 3 τ).trace =
        (tensorPermMatrix d 3 (σ⁻¹ * τ)).trace :=
    fun σ τ ↦ by rw [tensorPermMatrix_conjTranspose, tensorPermMatrix_mul]
  have htV : (tensorPermMatrix d 3 1).trace = D ^ 3 ∧
      (tensorPermMatrix d 3 s01).trace = D ^ 2 ∧ (tensorPermMatrix d 3 s02).trace = D ^ 2 ∧
      (tensorPermMatrix d 3 s12).trace = D ^ 2 ∧ (tensorPermMatrix d 3 c1).trace = D ∧
      (tensorPermMatrix d 3 c2).trace = D := trace_V_three_vals
  by_cases hd3 : 3 ≤ Fintype.card d
  · have hD3 : (3 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd3
    have hD0 : D ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hD1 : D ^ 2 - 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [D, sq] at this; nlinarith
    have hD4 : D ^ 2 - 4 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [D, sq] at this; nlinarith
    have hD2 : D + 2 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [D] at this; linarith
    let den : ℂ := D * (D ^ 2 - 1) * (D ^ 2 - 4)
    let u := (-D * A + 4 * B) / den; let v := ((D ^ 2 - 2) * A - 2 * D * B) / den
    let w := (2 * A - 2 * D * B) / den; let z := (-D * A + D ^ 2 * B) / den
    let Y := u • tensorPermMatrix d 3 1 + v • tensorPermMatrix d 3 s01 +
      w • tensorPermMatrix d 3 s02 + w • tensorPermMatrix d 3 s12 +
      z • tensorPermMatrix d 3 c1 + z • tensorPermMatrix d 3 c2
    have hY_mem : Y ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)) :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hV_mem _))
          (Submodule.smul_mem _ _ (hV_mem _)))
        (Submodule.smul_mem _ _ (hV_mem _)))
        (Submodule.smul_mem _ _ (hV_mem _)))
        (Submodule.smul_mem _ _ (hV_mem _)))
        (Submodule.smul_mem _ _ (hV_mem _))
    have hHY : H = Y := eq_of_mem_span_V_three_of_trace_eq hH_mem hY_mem fun σ ↦ by
      simp only [Y, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
      rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hH_vals.1]
        simp only [hVV, inv_one, one_mul, htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1,
          htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 1))ᴴ * H).trace = A from hH_vals.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 1)⁻¹ * 1 = s01 by dsimp [s01]; decide,
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * s01 = 1 by dsimp [s01]; decide,
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * s02 = c2 by dsimp [s01, s02, c2]; decide,
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * s12 = c1 by dsimp [s01, s12, c1],
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * c1 = s12 by dsimp [s01, c1, s12]; decide,
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * c2 = s02 by dsimp [s01, c2, s02]; decide,
          htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1, htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 2))ᴴ * H).trace = 0 from hH_vals.2.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 2)⁻¹ * 1 = s02 by dsimp [s02]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * s01 = c1 by dsimp [s02, s01, c1]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * s02 = 1 by dsimp [s02]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * s12 = c2 by dsimp [s02, s12, c2]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * c1 = s01 by dsimp [s02, c1, s01]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * c2 = s12 by dsimp [s02, c2, s12]; decide,
          htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1, htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 1 2))ᴴ * H).trace = 0 from hH_vals.2.2.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (1 : Fin 3) 2)⁻¹ * 1 = s12 by dsimp [s12]; decide,
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * s01 = c2 by dsimp [s12, s01, c2],
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * s02 = c1 by dsimp [s12, s02, c1]; decide,
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * s12 = 1 by dsimp [s12]; decide,
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * c1 = s02 by dsimp [s12, c1, s02]; decide,
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * c2 = s01 by dsimp [s12, c2, s01]; decide,
          htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1, htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 1 * Equiv.swap 1 2))ᴴ * H).trace = B from
          hH_vals.2.2.2.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * 1 = c2 by dsimp [c2]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * s01 = s12 by
            dsimp [s01, s12]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * s02 = s01 by
            dsimp [s02, s01]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * s12 = s02 by
            dsimp [s12, s02]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * c1 = 1 by dsimp [c1]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * c2 = c1 by
            dsimp [c1, c2]; decide,
          htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1, htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 1 2 * Equiv.swap 0 1))ᴴ * H).trace = B from
          hH_vals.2.2.2.2.2]
        simp only [hVV]
        rw [show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * 1 = c1 by dsimp [c1]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * s01 = s02 by
            dsimp [s01, s02]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * s02 = s12 by
            dsimp [s02, s12]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * s12 = s01 by
            dsimp [s12, s01]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * c1 = c2 by
            dsimp [c1, c2]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * c2 = 1 by dsimp [c2]; decide,
          htV.1, htV.2.1, htV.2.2.1, htV.2.2.2.1, htV.2.2.2.2.1, htV.2.2.2.2.2]
        dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4]; ring
    rw [hHY]; simp only [Y, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul,
      hMV.1, hMV.2.1, hMV.2.2.1, hMV.2.2.2.1, hMV.2.2.2.2.1, hMV.2.2.2.2.2]
    dsimp [u, v, w, z, den]; field_simp [hD0, hD1, hD4, hD2]; ring
  · have hd2 : Fintype.card d = 2 := by omega
    have hD_eq : D = 2 := by simp [D, hd2]
    let e : d ≃ Fin 2 := Fintype.equivFinOfCardEq hd2
    have hsum2 : ∀ f : d → ℂ, (∑ i : d, f i) = f (e.symm 0) + f (e.symm 1) := fun f ↦ by
      rw [Fintype.sum_equiv e f (fun k ↦ f (e.symm k)) (fun i ↦ by simp), Fin.sum_univ_two]
    have hO_diag : O (e.symm 1) (e.symm 1) = -O (e.symm 0) (e.symm 0) := by
      have ht := hO_tr
      simp only [Matrix.trace, Matrix.diag_apply, hsum2] at ht; linear_combination ht
    have hOO_eq : O * O = (A / 2) • (1 : Matrix d d ℂ) := by
      have hA_val : A = 2 * (O (e.symm 0) (e.symm 0) * O (e.symm 0) (e.symm 0) +
          O (e.symm 0) (e.symm 1) * O (e.symm 1) (e.symm 0)) := by
        dsimp [A]
        simp only [Matrix.trace, Matrix.diag_apply, hsum2, Matrix.mul_apply, hO_diag]; ring
      ext i j; obtain ⟨ki, rfl⟩ := e.symm.surjective i; obtain ⟨kj, rfl⟩ := e.symm.surjective j
      simp only [Matrix.mul_apply, hsum2, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        e.symm.injective.eq_iff, hA_val]; fin_cases ki <;> fin_cases kj <;> simp [hO_diag] <;> ring
    have hB_eq : B = A / 2 := by
      dsimp [B]
      rw [hOO_eq, Matrix.smul_mul, Matrix.one_mul, trace_smul, hρ_tr, smul_eq_mul, mul_one]
    let Y := (-A / 12) • tensorPermMatrix d 3 1 + (A / 6) • tensorPermMatrix d 3 s01
    have hY_mem : Y ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (hV_mem _)) (Submodule.smul_mem _ _ (hV_mem _))
    have hHY : H = Y := eq_of_mem_span_V_three_of_trace_eq hH_mem hY_mem fun σ ↦ by
      simp only [Y, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
      rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hH_vals.1]; simp only [hVV, inv_one, one_mul, htV.1, htV.2.1]
        rw [hD_eq]; norm_num; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 1))ᴴ * H).trace = A from hH_vals.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 1)⁻¹ * 1 = s01 by dsimp [s01]; decide,
          show (Equiv.swap (0 : Fin 3) 1)⁻¹ * s01 = 1 by dsimp [s01]; decide, htV.1, htV.2.1]
        rw [hD_eq]; norm_num; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 2))ᴴ * H).trace = 0 from hH_vals.2.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 2)⁻¹ * 1 = s02 by dsimp [s02]; decide,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ * s01 = c1 by dsimp [s01, c1]; decide,
          htV.2.2.1, htV.2.2.2.2.1]
        rw [hD_eq]; norm_num; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 1 2))ᴴ * H).trace = 0 from hH_vals.2.2.2.1]
        simp only [hVV]
        rw [show (Equiv.swap (1 : Fin 3) 2)⁻¹ * 1 = s12 by dsimp [s12]; decide,
          show (Equiv.swap (1 : Fin 3) 2)⁻¹ * s01 = c2 by dsimp [s01, c2],
          htV.2.2.2.1, htV.2.2.2.2.2]
        rw [hD_eq]; norm_num; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 0 1 * Equiv.swap 1 2))ᴴ * H).trace = B from
          hH_vals.2.2.2.2.1, hB_eq]
        simp only [hVV]
        rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * 1 = c2 by dsimp [c2]; decide,
          show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * s01 = s12 by
            dsimp [s01, s12]; decide,
          htV.2.2.2.2.2, htV.2.2.2.1]
        rw [hD_eq]; norm_num; ring
      · rw [show ((tensorPermMatrix d 3 (Equiv.swap 1 2 * Equiv.swap 0 1))ᴴ * H).trace = B from
          hH_vals.2.2.2.2.2, hB_eq]
        simp only [hVV]
        rw [show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * 1 = c1 by dsimp [c1]; decide,
          show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * s01 = s02 by
            dsimp [s01, s02]; decide,
          htV.2.2.2.2.1, htV.2.2.1]
        rw [hD_eq]; norm_num; ring
    rw [hHY]; simp only [Y, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul,
      hMV.1, hMV.2.1, hD_eq, hB_eq]; ring

omit [DecidableEq d] in
private lemma re_trace_mul_nonneg_of_posSemidef {P Q : Matrix d d ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ Complex.re (P * Q).trace := by
  classical
  let U : unitaryGroup d ℂ := hQ.isHermitian.eigenvectorUnitary
  let ev := hQ.isHermitian.eigenvalues
  have hspec : Q = U.val * diagonal (RCLike.ofReal ∘ ev) * U.valᴴ := by
    simpa [U, ev, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hQ.isHermitian.spectral_theorem
  rw [show (P * Q).trace = ∑ i : d, (U.valᴴ * P * U.val) i i * (ev i : ℂ) by
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, Matrix.mul_diagonal],
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag := Complex.le_def.mp (by
    simpa [star_eq_conjTranspose] using (hP.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg hdiag.1 (hQ.eigenvalues_nonneg i)

private lemma posSemidef_one_sub_of_isDensityMatrix {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ((1 : Matrix d d ℂ) - ρ).PosSemidef := by
  obtain ⟨hpsd, htr⟩ := isDensityMatrix_iff.mp hρ
  let U : unitaryGroup d ℂ := hpsd.isHermitian.eigenvectorUnitary
  let ev := hpsd.isHermitian.eigenvalues
  have hspec : ρ = U.val * diagonal (RCLike.ofReal ∘ ev) * U.valᴴ := by
    simpa [U, ev, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hpsd.isHermitian.spectral_theorem
  have hsum_ev : ∑ i : d, ev i = 1 := by
    have h1 : Complex.re ρ.trace = 1 := by rw [htr]; rfl
    rw [hspec, trace_conj_eq
        (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property),
      trace_diagonal, Complex.re_sum] at h1; simpa using h1
  have hle1 : ∀ i : d, ev i ≤ 1 := fun i ↦ hsum_ev ▸
    Finset.single_le_sum (fun j _ ↦ hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [show (1 : Matrix d d ℂ) - ρ = U.val * diagonal (fun i ↦ ((1 - ev i : ℝ) : ℂ)) * U.valᴴ by
    rw [hspec, show diagonal (fun i ↦ ((1 - ev i : ℝ) : ℂ)) =
        (1 : Matrix d d ℂ) - diagonal (RCLike.ofReal ∘ ev) by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show U.val * U.valᴴ =
          1 from by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property]]
  have hdiag : (diagonal (fun i ↦ ((1 - ev i : ℝ) : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; exact Complex.le_def.mpr ⟨by simp [hle1 i], by simp⟩
  simpa [conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same U.valᴴ

omit [DecidableEq d] in
private lemma im_trace_eq_zero_of_isHermitian_mul_eq {M : Matrix d d ℂ}
    (h : Mᴴ.trace = M.trace) : M.trace.im = 0 := by
  have h1 := congrArg Complex.im h
  rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1; linarith

/-- **Exact shadow second-moment formula for unitary 3-designs:** for any finite dimension
`2 ≤ Fintype.card d`, any unitary `3`-design `S`, any traceless Hermitian observable `O`, any
unit-trace Hermitian matrix `ρ`, and any resolution of the identity `∑ x, Ax x = 1`, the uniform
average of `((|d| + 1) Re((U O Uᴴ)_{x,x}))² Re Tr(Ax x · U ρ Uᴴ)` over `U ∈ S` and `x : d` equals
the exact rational combination of `Re Tr(O²)`, `Re Tr(O² ρ)`, and `∑ x, Re((Ax x)_{x,x})`. -/
theorem shadow_second_moment_eq_of_isUnitaryDesign_three
    (hd : 2 ≤ Fintype.card d) {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryDesign 3 S)
    {O ρ : Matrix d d ℂ} (hO : O.IsHermitian) (hO_tr : O.trace = 0)
    (hρ_herm : ρ.IsHermitian) (hρ_tr : ρ.trace = 1)
    (Ax : d → Matrix d d ℂ) (hAx_sum : ∑ x : d, Ax x = 1) :
    (S.card : ℝ)⁻¹ * ∑ U ∈ S, ∑ x : d,
        (((Fintype.card d : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2 *
          Complex.re (Ax x * (U * ρ * Uᴴ)).trace =
      ((Fintype.card d : ℝ) + 1) *
        ((((Fintype.card d : ℝ) + 1) * Complex.re (O * O).trace -
            2 * Complex.re (O * O * ρ).trace) * (Fintype.card d : ℝ) +
          (-2 * Complex.re (O * O).trace +
            2 * (Fintype.card d : ℝ) * Complex.re (O * O * ρ).trace) *
            ∑ x : d, Complex.re (Ax x x x)) /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) - 1) * ((Fintype.card d : ℝ) + 2)) := by
  obtain ⟨_, _, htwirl⟩ := (isUnitaryDesign_def 3 S).mp hS
  have hsumC : ((Fintype.card d : ℂ) + 1) ^ 2 *
      ((S.card : ℂ)⁻¹ * ∑ U ∈ S, ∑ x : d, ((U * O * Uᴴ) x x) ^ 2 * (Ax x * (U * ρ * Uᴴ)).trace) =
      ((Fintype.card d : ℂ) + 1) ^ 2 * ∑ x : d,
        ((((Fintype.card d : ℂ) + 1) * (O * O).trace - 2 * (O * O * ρ).trace) * (Ax x).trace +
          (-2 * (O * O).trace + 2 * (Fintype.card d : ℂ) * (O * O * ρ).trace) * Ax x x x) /
        ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1) * ((Fintype.card d : ℂ) + 2)) := by
    congr 1
    calc (S.card : ℂ)⁻¹ * ∑ U ∈ S, ∑ x : d, ((U * O * Uᴴ) x x) ^ 2 * (Ax x * (U * ρ * Uᴴ)).trace
        = ∑ x : d, (piKronecker ![Matrix.single x x 1, Matrix.single x x 1, Ax x] *
            empiricalTensorTwirl S 3 (piKronecker ![O, O, ρ])).trace := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [empiricalTensorTwirl_def, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum,
            trace_sum]; congr 1; refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul, piKronecker_mul,
            trace_piKronecker, Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, trace_single_mul, one_smul, sq]
      _ = ∑ x : d, (piKronecker ![Matrix.single x x 1, Matrix.single x x 1, Ax x] *
            haarTensorTwirl 3 (piKronecker ![O, O, ρ])).trace := by rw [htwirl _]
      _ = _ := Finset.sum_congr rfl fun x _ ↦ trace_haarTensorTwirl_three_shadow hd hO_tr hρ_tr x _
  have hre := congrArg Complex.re hsumC
  have hAx_tr : ∑ x : d, (Ax x).trace = (Fintype.card d : ℂ) := by
    rw [← trace_sum, hAx_sum]; simp [Matrix.trace]
  have hD_re : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  rw [show (S.card : ℝ)⁻¹ * ∑ U ∈ S, ∑ x : d,
      (((Fintype.card d : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2 *
        Complex.re (Ax x * (U * ρ * Uᴴ)).trace = Complex.re (((Fintype.card d : ℂ) + 1) ^ 2 *
      ((S.card : ℂ)⁻¹ * ∑ U ∈ S, ∑ x : d, ((U * O * Uᴴ) x x) ^ 2 *
        (Ax x * (U * ρ * Uᴴ)).trace)) from by
    symm; rw [mul_left_comm, Finset.mul_sum,
      show (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun U _ ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have him : ((U * O * Uᴴ) x x).im = 0 := by
      have h1 := congrArg Complex.im (congrFun₂ (show (U * O * Uᴴ)ᴴ = U * O * Uᴴ by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hO.eq,
          Matrix.mul_assoc]) x x)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h1; linarith
    set r : ℝ := (((Fintype.card d : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2
    conv_lhs =>
      rw [Complex.ext rfl (by simp [him]) (z := (U * O * Uᴴ) x x)
          (w := (Complex.re ((U * O * Uᴴ) x x) : ℂ)),
        show ((Fintype.card d : ℂ) + 1) ^ 2 *
          ((Complex.re ((U * O * Uᴴ) x x) : ℂ) ^ 2 * (Ax x * (U * ρ * Uᴴ)).trace) =
          (r : ℂ) * (Ax x * (U * ρ * Uᴴ)).trace by dsimp [r]; push_cast; ring,
        Complex.re_ofReal_mul],
    hre, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hAx_tr]
  set D : ℝ := (Fintype.card d : ℝ); set c : ℝ := (D + 1) / (D * (D - 1) * (D + 2))
  have hneR : ∀ t : ℝ, 0 < t → (t : ℂ) ≠ 0 := fun t ht h0 ↦
    ne_of_gt ht (by simpa using congrArg Complex.re h0)
  have hD_eq : (Fintype.card d : ℂ) = (D : ℂ) := by simp [D]
  have hcast : ∀ z : ℂ, ((Fintype.card d : ℂ) + 1) ^ 2 *
      (z / ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1) * ((Fintype.card d : ℂ) + 2))) =
      (c : ℂ) * z := fun z ↦ by
    rw [hD_eq]; dsimp [c]; push_cast
    have hD1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast hneR (D + 1) (by linarith)
    have hD_1 : (D : ℂ) - 1 ≠ 0 := by exact_mod_cast hneR (D - 1) (by linarith)
    have hD2 : (D : ℂ) + 2 ≠ 0 := by exact_mod_cast hneR (D + 2) (by linarith)
    have hD0 : (D : ℂ) ≠ 0 := hneR D (by linarith)
    have hDsq : (D : ℂ) ^ 2 - 1 ≠ 0 := by
      rw [show (D : ℂ) ^ 2 - 1 = ((D : ℂ) - 1) * ((D : ℂ) + 1) by ring]; exact mul_ne_zero hD_1 hD1
    field_simp [hD0, hD1, hD_1, hD2, hDsq]; ring
  rw [hcast, Complex.re_ofReal_mul]
  have hOO_real : (O * O).trace = (Complex.re (O * O).trace : ℂ) := Complex.ext rfl (by
    simp [im_trace_eq_zero_of_isHermitian_mul_eq (M := O * O)
      (by rw [conjTranspose_mul, hO.eq])])
  have hOOρ_real : (O * O * ρ).trace = (Complex.re (O * O * ρ).trace : ℂ) := Complex.ext rfl (by
    simp [im_trace_eq_zero_of_isHermitian_mul_eq (M := O * O * ρ)
      (by rw [conjTranspose_mul, hρ_herm.eq, conjTranspose_mul, hO.eq, trace_mul_comm])])
  set aR : ℝ := ((D + 1) * Complex.re (O * O).trace - 2 * Complex.re (O * O * ρ).trace) * D
  set bR : ℝ := -2 * Complex.re (O * O).trace + 2 * D * Complex.re (O * O * ρ).trace
  rw [show (((Fintype.card d : ℂ) + 1) * (O * O).trace - 2 * (O * O * ρ).trace) *
      (Fintype.card d : ℂ) + (-2 * (O * O).trace + 2 * (Fintype.card d : ℂ) * (O * O * ρ).trace) *
      ∑ x : d, Ax x x x = (aR : ℂ) + (bR : ℂ) * ∑ x : d, Ax x x x by
    rw [hOO_real, hOOρ_real, hD_eq]; dsimp [aR, bR]; push_cast; ring,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
  dsimp [aR, bR, c]; ring

/-- **Sharp classical shadow second-moment bound for unitary 3-designs:** for any finite dimension
`2 ≤ Fintype.card d`, any unitary `3`-design `S`, any traceless Hermitian observable `O`, any
density matrix `ρ`, and any POVM `Ax : d → Matrix d d ℂ` (`∀ x, (Ax x).PosSemidef` and
`∑ x, Ax x = 1`), the classical shadow second moment is at most `3 * Complex.re (O * O).trace`. -/
theorem shadow_second_moment_le_three_trace_sq
    (hd : 2 ≤ Fintype.card d) {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryDesign 3 S)
    {O ρ : Matrix d d ℂ} (hO : O.IsHermitian) (hO_tr : O.trace = 0) (hρ : ρ.IsDensityMatrix)
    (Ax : d → Matrix d d ℂ) (hAx_psd : ∀ x : d, (Ax x).PosSemidef)
    (hAx_sum : ∑ x : d, Ax x = 1) :
    (S.card : ℝ)⁻¹ * ∑ U ∈ S, ∑ x : d,
        (((Fintype.card d : ℝ) + 1) * Complex.re ((U * O * Uᴴ) x x)) ^ 2 *
          Complex.re (Ax x * (U * ρ * Uᴴ)).trace ≤
      3 * Complex.re (O * O).trace := by
  obtain ⟨hρ_psd, hρ_tr⟩ := isDensityMatrix_iff.mp hρ
  rw [shadow_second_moment_eq_of_isUnitaryDesign_three hd hS hO hO_tr hρ_psd.isHermitian hρ_tr
    Ax hAx_sum]
  set D : ℝ := (Fintype.card d : ℝ); set A : ℝ := Complex.re (O * O).trace
  set B : ℝ := Complex.re (O * O * ρ).trace; set Sdiag : ℝ := ∑ x : d, Complex.re (Ax x x x)
  have hD : 2 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hOO_psd : (O * O).PosSemidef := by simpa [hO.eq] using posSemidef_conjTranspose_mul_self O
  have hA0 : 0 ≤ A := by
    simpa [A] using re_trace_mul_nonneg_of_posSemidef hOO_psd (PosSemidef.one (R := ℂ))
  have hB0 : 0 ≤ B := re_trace_mul_nonneg_of_posSemidef hOO_psd hρ_psd
  have hBA : B ≤ A := by
    have h := re_trace_mul_nonneg_of_posSemidef hOO_psd (posSemidef_one_sub_of_isDensityMatrix hρ)
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at h; linarith
  have hS0 : 0 ≤ Sdiag := Finset.sum_nonneg fun x _ ↦
    (Complex.le_def.mp (by simpa using (hAx_psd x).diag_nonneg (i := x))).1
  have hSd : Sdiag ≤ D := by
    calc Sdiag ≤ ∑ _ : d, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          have hsub : ((1 : Matrix d d ℂ) - Ax x).PosSemidef := by
            rw [show (1 : Matrix d d ℂ) - Ax x = ∑ y ∈ Finset.univ.erase x, Ax y by
              rw [← hAx_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]]
            exact Finset.sum_induction _ (fun M : Matrix d d ℂ ↦ M.PosSemidef)
              (fun _ _ h1 h2 ↦ h1.add h2) PosSemidef.zero fun y _ ↦ hAx_psd y
          have hdiag := (Complex.le_def.mp (by simpa using hsub.diag_nonneg (i := x))).1
          simp only [Complex.one_re] at hdiag; linarith
      _ = D := by simp [D]
  rw [div_le_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))]
  by_cases hsign : -2 * A + 2 * D * B ≤ 0
  · have h1 := mul_nonpos_of_nonpos_of_nonneg hsign hS0
    nlinarith [mul_nonneg (show 0 ≤ 2 * D ^ 2 + D - 7 by nlinarith) hA0]
  · push Not at hsign
    have h1 := mul_le_mul_of_nonneg_left hSd hsign.le
    have h2 : (D + 1) * (((D + 1) * A - 2 * B) * D + (-2 * A + 2 * D * B) * Sdiag) ≤
        (D + 1) * (D * (D - 1) * (A + 2 * B)) := by nlinarith
    have h3 : (D + 1) * (D * (D - 1) * (A + 2 * B)) ≤ 3 * A * (D * (D - 1) * (D + 2)) := by
      have hDD : 0 ≤ D * (D - 1) := by nlinarith
      have hAB : (D + 1) * (A + 2 * B) ≤ 3 * A * (D + 2) := by nlinarith
      nlinarith
    linarith

end ShadowBound

end Matrix
