module

public import PaperLib.InformationTheory.UnitaryDesign.CliffordGroup
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.RepresentationTheory.Symmetric.TensorAction.SchurWeyl

/-!
# Multi-Qubit Clifford 3-Design Theorem (Webb--Zhu)

Tensor-factor permutation operators `Matrix.tensorPermMatrix`, unitary Schur--Weyl commutant
reduction on `k`-fold tensor powers, and the Webb--Zhu theorem that the multi-qubit Clifford group
`Matrix.cliffordFinset` forms a unitary `3`-design.

## Main declarations
* `Matrix.tensorPermMatrix`, `Matrix.tensorPermMatrix_def`, `Matrix.tensorPermMatrix_apply`,
  `Matrix.tensorPermMatrix_one`, `Matrix.tensorPermMatrix_mul`,
  `Matrix.tensorPermMatrix_conjTranspose`, `Matrix.piKronecker_mul_tensorPermMatrix`,
  `Matrix.unitary_piKronecker_conj_tensorPermMatrix`, `Matrix.haarTensorTwirl_tensorPermMatrix`,
  `Matrix.haarTensorTwirl_eq_self_of_mem_span_tensorPermMatrix`,
  `Matrix.haarTensorTwirl_empiricalTensorTwirl_of_unitary`,
  `Matrix.isUnitaryDesign_of_empiricalTensorTwirl_mem_span`,
  `Matrix.haarTensorTwirl_three_mem_span_tensorPermMatrix`: tensor permutation representation and
  unitary Schur--Weyl commutant reduction.
* `Matrix.commutant_clifford_three_le_span_tensorPermMatrix`,
  `Matrix.isUnitaryDesign_three_cliffordFinset`: the Webb--Zhu theorem proving that
  `Matrix.cliffordFinset ι` is a unitary `3`-design.

## References

* E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, et al., *Noise-mitigated
  randomized measurements and self-calibrating shadow estimation*, arXiv:2403.04751 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory QuantumCode
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder TensorProduct

namespace Matrix

/-! ### 1. Tensor permutation operators and unitary Schur--Weyl commutant reduction -/

section TensorPerm

/-- Permutation operator `V_σ` on the `k`-fold tensor space `(Fin k → d)` acting on basis
vectors by `e_x ↦ e_{x ∘ σ⁻¹}`. -/
def tensorPermMatrix (d : Type*) [DecidableEq d] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun y x ↦ if y = x ∘ (σ⁻¹ : Equiv.Perm (Fin k)) then 1 else 0

/-- Definitional expansion of `Matrix.tensorPermMatrix`. -/
theorem tensorPermMatrix_def (d : Type*) [DecidableEq d] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    tensorPermMatrix d k σ =
      Matrix.of fun y x ↦ if y = x ∘ (σ⁻¹ : Equiv.Perm (Fin k)) then 1 else 0 := by rfl

variable {d : Type*} [DecidableEq d]

/-- Entrywise evaluation of `Matrix.tensorPermMatrix`. -/
@[simp, grind =]
theorem tensorPermMatrix_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (y x : Fin k → d) :
    tensorPermMatrix d k σ y x = if y = x ∘ (σ⁻¹ : Equiv.Perm (Fin k)) then 1 else 0 := by rfl

/-- The identity permutation acts as the identity matrix `1`. -/
@[simp]
theorem tensorPermMatrix_one (k : ℕ) :
    tensorPermMatrix d k 1 = (1 : Matrix (Fin k → d) (Fin k → d) ℂ) := by
  ext y x
  simp [Matrix.one_apply]

/-- `tensorPermMatrix` is multiplicative: `V_σ * V_τ = V_{σ * τ}`. -/
theorem tensorPermMatrix_mul [Fintype d] (k : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    tensorPermMatrix d k σ * tensorPermMatrix d k τ = tensorPermMatrix d k (σ * τ) := by
  ext y x
  simp only [Matrix.mul_apply, tensorPermMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ (τ⁻¹ : Equiv.Perm (Fin k)))]
  · simp only [↓reduceIte, mul_one]
    have heq : (x ∘ (τ⁻¹ : Equiv.Perm (Fin k))) ∘ (σ⁻¹ : Equiv.Perm (Fin k)) =
        x ∘ ((σ * τ)⁻¹ : Equiv.Perm (Fin k)) := by
      funext r; simp [Function.comp, Equiv.Perm.mul_apply]
    rw [heq]
  · intro z _ hz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), mul_zero]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- The conjugate transpose of `V_σ` is `V_{σ⁻¹}`. -/
@[simp]
theorem tensorPermMatrix_conjTranspose (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (tensorPermMatrix d k σ)ᴴ = tensorPermMatrix d k σ⁻¹ := by
  ext y x
  simp only [conjTranspose_apply, tensorPermMatrix_apply]
  have hiff : x = y ∘ (σ⁻¹ : Equiv.Perm (Fin k)) ↔
      y = x ∘ ((σ⁻¹)⁻¹ : Equiv.Perm (Fin k)) := by
    constructor <;> intro h <;> funext r
    · have := congrFun h (σ r); simpa using this.symm
    · have := congrFun h (σ⁻¹ r); simpa using this.symm
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact star_zero ℂ

/-- A `k`-fold diagonal Kronecker power commutes with every tensor permutation operator. -/
theorem piKronecker_mul_tensorPermMatrix [Fintype d] (k : ℕ) (U : Matrix d d ℂ)
    (σ : Equiv.Perm (Fin k)) :
    piKronecker (fun _ : Fin k ↦ U) * tensorPermMatrix d k σ =
      tensorPermMatrix d k σ * piKronecker (fun _ : Fin k ↦ U) := by
  ext y x
  simp only [Matrix.mul_apply, piKronecker_apply, tensorPermMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ (σ⁻¹ : Equiv.Perm (Fin k))), Finset.sum_eq_single (y ∘ σ)]
  · have hy : y = (y ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin k)) := by
      funext r; simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hy h), mul_one, one_mul]
    exact (Equiv.prod_comp σ fun r ↦ U (y r) (x (σ⁻¹ r))).symm.trans
      (Finset.prod_congr rfl fun r _ ↦ by simp)
  · intro z _ hz
    have hne : y ≠ z ∘ (σ⁻¹ : Equiv.Perm (Fin k)) :=
      fun h ↦ hz (by funext r; simpa using (congrFun h (σ r)).symm)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  · intro hy; exact absurd (Finset.mem_univ _) hy
  · intro z _ hz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), mul_zero]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Conjugating `tensorPermMatrix d k σ` by the `k`-fold Kronecker power of a unitary matrix
fixes `tensorPermMatrix d k σ`. -/
theorem unitary_piKronecker_conj_tensorPermMatrix [Fintype d] (k : ℕ)
    {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (σ : Equiv.Perm (Fin k)) :
    piKronecker (fun _ : Fin k ↦ U) * tensorPermMatrix d k σ *
      (piKronecker (fun _ : Fin k ↦ U))ᴴ = tensorPermMatrix d k σ := by
  rw [piKronecker_mul_tensorPermMatrix, Matrix.mul_assoc, piKronecker_conjTranspose,
    piKronecker_mul]
  have h1 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  simp [h1]

/-- The `k`-fold Haar twirl fixes every tensor permutation operator `V_σ`. -/
theorem haarTensorTwirl_tensorPermMatrix [Fintype d] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    haarTensorTwirl k (tensorPermMatrix d k σ) = tensorPermMatrix d k σ := by
  rw [haarTensorTwirl_def]
  have hfun : (fun U : unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * tensorPermMatrix d k σ *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
      fun _ : unitaryGroup d ℂ ↦ tensorPermMatrix d k σ :=
    funext fun U ↦ unitary_piKronecker_conj_tensorPermMatrix k U.property σ
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- The `k`-fold Haar twirl acts as the identity on the linear span of tensor permutation
operators. -/
theorem haarTensorTwirl_eq_self_of_mem_span_tensorPermMatrix [Fintype d] (k : ℕ)
    {A : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d k))) :
    haarTensorTwirl k A = A := by
  refine Submodule.span_induction ?_ (by simp [haarTensorTwirl_def]) ?_ ?_ hA
  · rintro _ ⟨σ, rfl⟩; exact haarTensorTwirl_tensorPermMatrix k σ
  · intro x y _ _ hx hy
    simp only [haarTensorTwirl_def, mul_add, add_mul] at hx hy ⊢
    rw [integral_add (integrable_unitaryGroup_piKronecker_conj k x)
      (integrable_unitaryGroup_piKronecker_conj k y), hx, hy]
  · intro c x _ hx
    simp only [haarTensorTwirl_def, mul_smul_comm, smul_mul_assoc, integral_smul] at hx ⊢
    rw [hx]

/-- Composing the `k`-fold Haar twirl with the empirical `k`-fold twirl over a nonempty finite
unitary ensemble `S` recovers the `k`-fold Haar twirl. -/
theorem haarTensorTwirl_empiricalTensorTwirl_of_unitary [Fintype d] (k : ℕ)
    {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ unitaryGroup d ℂ) (X : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k (empiricalTensorTwirl S k X) = haarTensorTwirl k X := by
  have hsum : ∀ (s : Finset (Matrix d d ℂ)) (f : Matrix d d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ),
      haarTensorTwirl k (∑ a ∈ s, f a) = ∑ a ∈ s, haarTensorTwirl k (f a) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [haarTensorTwirl_def]
    | @insert a s has ih =>
      simp only [Finset.sum_insert has, haarTensorTwirl_def, mul_add, add_mul] at ih ⊢
      rw [integral_add (integrable_unitaryGroup_piKronecker_conj k (f a))
        (integrable_unitaryGroup_piKronecker_conj k (∑ b ∈ s, f b)), ih]
  rw [empiricalTensorTwirl_def, haarTensorTwirl_def]
  simp only [mul_smul_comm, smul_mul_assoc, integral_smul]
  rw [← haarTensorTwirl_def, hsum]
  have hterm : ∀ V ∈ S,
      haarTensorTwirl k (piKronecker (fun _ : Fin k ↦ V) * X *
        (piKronecker (fun _ : Fin k ↦ V))ᴴ) = haarTensorTwirl k X := fun V hV ↦ by
    let W : unitaryGroup d ℂ := ⟨V, hU V hV⟩
    rw [haarTensorTwirl_def, haarTensorTwirl_def]
    have hfun : (fun U : unitaryGroup d ℂ ↦
        piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) *
          (piKronecker (fun _ : Fin k ↦ V) * X * (piKronecker (fun _ : Fin k ↦ V))ᴴ) *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
        fun U : unitaryGroup d ℂ ↦
          piKronecker (fun _ : Fin k ↦ ((U * W : unitaryGroup d ℂ) : Matrix d d ℂ)) * X *
            (piKronecker (fun _ : Fin k ↦ ((U * W : unitaryGroup d ℂ) : Matrix d d ℂ)))ᴴ := by
      funext U; simp only [W, Submonoid.coe_mul, ← piKronecker_mul, piKronecker_conjTranspose,
        conjTranspose_mul, Matrix.mul_assoc]
    rw [hfun]
    exact integral_unitaryGroup_mul_right
      (fun U : unitaryGroup d ℂ ↦
        piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * X *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) W
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hS.card_ne_zero)]

/-- A nonempty finite unitary ensemble `S` is a unitary `k`-design whenever every `k`-fold
empirical twirl lies in the span of the tensor permutation operators `tensorPermMatrix d k`. -/
theorem isUnitaryDesign_of_empiricalTensorTwirl_mem_span [Fintype d] (k : ℕ)
    {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty) (hU : ∀ V ∈ S, V ∈ unitaryGroup d ℂ)
    (hspan : ∀ X : Matrix (Fin k → d) (Fin k → d) ℂ,
      empiricalTensorTwirl S k X ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d k))) :
    IsUnitaryDesign k S := by
  rw [isUnitaryDesign_def]; refine ⟨hS, hU, fun X ↦ ?_⟩
  rw [← haarTensorTwirl_eq_self_of_mem_span_tensorPermMatrix k (hspan X),
    haarTensorTwirl_empiricalTensorTwirl_of_unitary k hS hU X]

end TensorPerm

section UnitarySchurWeyl

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma trace_conj_eq {m : Type*} [Fintype m] [DecidableEq m]
    {U A : Matrix m m ℂ} (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma conj_mul_conj {m : Type*} [Fintype m] [DecidableEq m]
    {U A B : Matrix m m ℂ} (hU : Uᴴ * U = 1) :
    U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
  calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]

private lemma commute_piKronecker_diagonal_three {A : Matrix (Fin 3 → d) (Fin 3 → d) ℂ}
    (hA : ∀ U : unitaryGroup d ℂ, piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)) * A =
      A * piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ))) (v : d → ℂ) :
    piKronecker (fun _ : Fin 3 ↦ diagonal v) * A =
      A * piKronecker (fun _ : Fin 3 ↦ diagonal v) := by
  have hdiag_mul : ∀ (w : d → ℂ) (y x : Fin 3 → d),
      (piKronecker (fun _ : Fin 3 ↦ diagonal w) * A) y x = (∏ r, w (y r)) * A y x := fun w y x ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single y (fun z _ hzy ↦ by
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hzy.symm
      rw [show piKronecker (fun _ : Fin 3 ↦ diagonal w) y z = 0 by
        rw [piKronecker_apply]; exact Finset.prod_eq_zero (Finset.mem_univ r)
          (by simp [diagonal_apply_ne _ hr]), zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [piKronecker_apply]
  have hmul_diag : ∀ (w : d → ℂ) (y x : Fin 3 → d),
      (A * piKronecker (fun _ : Fin 3 ↦ diagonal w)) y x = A y x * ∏ r, w (x r) := fun w y x ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hzx ↦ by
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hzx
      rw [show piKronecker (fun _ : Fin 3 ↦ diagonal w) z x = 0 by
        rw [piKronecker_apply]; exact Finset.prod_eq_zero (Finset.mem_univ r)
          (by simp [diagonal_apply_ne _ hr]), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [piKronecker_apply]
  ext y x; rw [hdiag_mul, hmul_diag]; by_cases hAyx : A y x = 0
  · simp [hAyx]
  · have hcount : ∀ j : d, (Finset.univ.filter fun r : Fin 3 ↦ y r = j).card =
        (Finset.univ.filter fun r : Fin 3 ↦ x r = j).card := fun j ↦ by
      let w : d → ℂ := fun i ↦ if i = j then Complex.I else 1
      have hw_unit : diagonal w ∈ unitaryGroup d ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
          diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b
        · subst hab; by_cases haj : a = j
          · subst haj; simp [w]
          · simp [w, haj]
        · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
      have hcomm := congrFun₂ (hA ⟨diagonal w, hw_unit⟩) y x
      rw [hdiag_mul, hmul_diag] at hcomm
      have hprod_eq : (∏ r : Fin 3, w (y r)) = ∏ r : Fin 3, w (x r) :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcomm)).resolve_right hAyx)
      have hprod_pow : ∀ f : Fin 3 → d, (∏ r : Fin 3, w (f r)) =
          Complex.I ^ (Finset.univ.filter fun r : Fin 3 ↦ f r = j).card := fun f ↦ by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin 3 ↦ f r = j),
          Finset.prod_congr rfl (g := fun _ ↦ Complex.I)
            fun r hr ↦ by simp [w, (Finset.mem_filter.mp hr).2], Finset.prod_const,
          Finset.prod_eq_one fun r hr ↦ by simp [w, (Finset.mem_filter.mp hr).2], mul_one]
      rw [hprod_pow, hprod_pow] at hprod_eq
      set a := (Finset.univ.filter fun r : Fin 3 ↦ y r = j).card
      set b := (Finset.univ.filter fun r : Fin 3 ↦ x r = j).card
      have ha : a ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
      have hb : b ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
      interval_cases a <;> interval_cases b <;>
        first | rfl | norm_num [pow_succ, Complex.ext_iff] at hprod_eq
    have hdecomp : ∀ f : Fin 3 → d, (∏ r : Fin 3, v (f r)) =
        ∏ j : d, v j ^ (Finset.univ.filter fun r : Fin 3 ↦ f r = j).card := fun f ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2], Finset.prod_const]
    rw [hdecomp y, hdecomp x, Finset.prod_congr rfl fun j _ ↦ by rw [hcount j], mul_comm]

private lemma commute_piKronecker_three {A : Matrix (Fin 3 → d) (Fin 3 → d) ℂ}
    (hA : ∀ U : unitaryGroup d ℂ, piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)) * A =
      A * piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ))) (M : Matrix d d ℂ) :
    piKronecker (fun _ : Fin 3 ↦ M) * A = A * piKronecker (fun _ : Fin 3 ↦ M) := by
  have hherm : ∀ {H : Matrix d d ℂ}, H.IsHermitian →
      piKronecker (fun _ : Fin 3 ↦ H) * A = A * piKronecker (fun _ : Fin 3 ↦ H) := by
    intro H hH
    let U : unitaryGroup d ℂ := hH.eigenvectorUnitary
    let D : Matrix d d ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hspec : H = (U : Matrix d d ℂ) * D * (U : Matrix d d ℂ)ᴴ := by
      simpa [U, D, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hpiH : piKronecker (fun _ : Fin 3 ↦ H) =
        piKronecker (fun _ : Fin 3 ↦ U.val) * piKronecker (fun _ : Fin 3 ↦ D) *
          piKronecker (fun _ : Fin 3 ↦ (U⁻¹ : unitaryGroup d ℂ).val) := by
      rw [hspec, piKronecker_mul, piKronecker_mul]; simp_rw [coe_unitaryGroup_inv]
    have hD : piKronecker (fun _ : Fin 3 ↦ D) * A = A * piKronecker (fun _ : Fin 3 ↦ D) :=
      commute_piKronecker_diagonal_three hA (RCLike.ofReal ∘ hH.eigenvalues)
    rw [hpiH]
    calc piKronecker (fun _ ↦ U.val) * piKronecker (fun _ ↦ D) * piKronecker (fun _ ↦ (U⁻¹).val) * A
        = piKronecker (fun _ ↦ U.val) * (piKronecker (fun _ ↦ D) * A) *
            piKronecker (fun _ ↦ (U⁻¹).val) := by simp only [Matrix.mul_assoc, hA U⁻¹]
      _ = (piKronecker (fun _ ↦ U.val) * A) * piKronecker (fun _ ↦ D) *
            piKronecker (fun _ ↦ (U⁻¹).val) := by rw [hD]; simp only [Matrix.mul_assoc]
      _ = A * (piKronecker (fun _ ↦ U.val) * piKronecker (fun _ ↦ D) *
            piKronecker (fun _ ↦ (U⁻¹).val)) := by rw [hA U]; simp only [Matrix.mul_assoc]
  let H₁ : Matrix d d ℂ := (2 : ℂ)⁻¹ • (M + Mᴴ)
  let H₂ : Matrix d d ℂ := (2 * Complex.I)⁻¹ • (M - Mᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [IsHermitian]; dsimp only [H₁]
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; simp
  have hH₂ : H₂.IsHermitian := by
    rw [IsHermitian]; dsimp only [H₂]
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]; ext y x
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_inv₀, star_mul',
      Complex.star_def, Complex.conj_I, map_ofNat]; field_simp [Complex.I_ne_zero]; ring
  have hM : M = H₁ + Complex.I • H₂ := by
    ext y x; simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [Complex.I_ne_zero]; ring
  ext y x
  let p : Polynomial ℂ :=
    (∑ z : Fin 3 → d, (∏ r : Fin 3,
        (Polynomial.C (H₁ (y r) (z r)) + Polynomial.X * Polynomial.C (H₂ (y r) (z r)))) *
      Polynomial.C (A z x)) -
    (∑ z : Fin 3 → d, Polynomial.C (A y z) * (∏ r : Fin 3,
        (Polynomial.C (H₁ (z r) (x r)) + Polynomial.X * Polynomial.C (H₂ (z r) (x r)))))
  have heval : ∀ t : ℂ, p.eval t = (piKronecker (fun _ : Fin 3 ↦ H₁ + t • H₂) * A -
      A * piKronecker (fun _ : Fin 3 ↦ H₁ + t • H₂)) y x := fun t ↦ by
    change Polynomial.evalRingHom t p = _
    simp only [p, map_sub, map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Matrix.sub_apply, Matrix.mul_apply, piKronecker_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hp0 : p = 0 := by
    by_contra hp
    have hsub : Set.range (Nat.cast : ℕ → ℂ) ⊆ (p.roots.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
        Polynomial.IsRoot.def, heval]
      rw [hherm (IsHermitian.add hH₁ (by rw [IsHermitian, conjTranspose_smul, star_natCast,
        hH₂.eq])), sub_self, Matrix.zero_apply]
    exact Set.infinite_range_of_injective Nat.cast_injective ((Finset.finite_toSet _).subset hsub)
  have hI0 := congrArg (Polynomial.eval Complex.I) hp0
  rwa [heval, Polynomial.eval_zero, ← hM, Matrix.sub_apply, sub_eq_zero] at hI0

/-- For every finite index set `d` with decidable equality and every `3`-copy operator
`O : Matrix (Fin 3 → d) (Fin 3 → d) ℂ`, the `3`-copy Haar twirl `haarTensorTwirl 3 O` lies in the
`ℂ`-linear span of the tensor permutation operators `tensorPermMatrix d 3`. -/
theorem haarTensorTwirl_three_mem_span_tensorPermMatrix
    (O : Matrix (Fin 3 → d) (Fin 3 → d) ℂ) :
    haarTensorTwirl 3 O ∈ Submodule.span ℂ (Set.range (tensorPermMatrix d 3)) := by
  set A := haarTensorTwirl 3 O
  have hA : ∀ U : unitaryGroup d ℂ, piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)) * A =
      A * piKronecker (fun _ : Fin 3 ↦ (U : Matrix d d ℂ)) := fun V ↦ by
    have hU : (piKronecker (fun _ : Fin 3 ↦ V.val))ᴴ * piKronecker (fun _ : Fin 3 ↦ V.val) = 1 := by
      rw [piKronecker_conjTranspose, piKronecker_mul]
      simp [show V.valᴴ * V.val = 1 from by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property]
    calc piKronecker (fun _ ↦ V.val) * A
        = (piKronecker (fun _ ↦ V.val) * A * (piKronecker (fun _ ↦ V.val))ᴴ) *
            piKronecker (fun _ ↦ V.val) := by simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = A * piKronecker (fun _ ↦ V.val) := by rw [unitary_piKronecker_conj_haarTensorTwirl]
  let n := Fintype.card d; let e : d ≃ Fin n := Fintype.equivFin d
  let ek : (Fin 3 → d) ≃ (Fin 3 → Fin n) := Equiv.piCongrRight fun _ ↦ e
  let A' : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) ℂ := A.submatrix ek.symm ek.symm
  let b := TauCeti.tensorPowerBasis ℂ n 3
  let x : Module.End ℂ (⨂[ℂ] _ : Fin 3, Fin n → ℂ) := (LinearMap.toMatrix b b).symm A'
  have hx_mat : LinearMap.toMatrix b b x = A' := (LinearMap.toMatrix b b).apply_symm_apply A'
  have hcomm_x : ∀ f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      Commute x (PiTensorProduct.map fun _ : Fin 3 ↦ f) := fun f ↦ by
    let M' : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' f
    let M : Matrix d d ℂ := M'.submatrix e e
    have hM' : piKronecker (fun _ : Fin 3 ↦ M') * A' = A' * piKronecker (fun _ : Fin 3 ↦ M') := by
      have hsub := congrArg (fun X ↦ X.submatrix ek.symm ek.symm) (commute_piKronecker_three hA M)
      rw [← Matrix.submatrix_mul_equiv _ _ _ ek.symm, ← Matrix.submatrix_mul_equiv _ _ _ ek.symm]
        at hsub
      rwa [show (piKronecker (fun _ : Fin 3 ↦ M)).submatrix ek.symm ek.symm =
        piKronecker (fun _ : Fin 3 ↦ M') by
        ext y z; simp [submatrix_apply, piKronecker_apply, M, ek]] at hsub
    have hmap_mat : LinearMap.toMatrix b b (PiTensorProduct.map fun _ : Fin 3 ↦ f) =
        piKronecker (fun _ : Fin 3 ↦ M') := by
      rw [show f = M'.mulVecLin from (LinearMap.toMatrix'.symm_apply_apply f).symm,
        Matrix.toMatrix_piTensorProductMap_tensorPowerBasis]
      ext y z; simp [Matrix.kroneckerPower_apply, piKronecker_apply]
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, hx_mat, hmap_mat]; exact hM'.symm
  have hne : NeZero ((3 : ℕ).factorial : ℂ) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute x).mpr hcomm_x
  have ha' : TauCeti.permTensorActionAlgHom ℂ n 3 a = x := ha
  have hA'_eq : A' = ∑ σ : Equiv.Perm (Fin 3), a.coeff σ • tensorPermMatrix (Fin n) 3 σ := by
    rw [← hx_mat, ← ha', TauCeti.permTensorActionAlgHom_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul]; congr 1; ext y z
    rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis,
      b.repr_self, Finsupp.single_apply, tensorPermMatrix_apply]
    exact if_congr Iff.rfl rfl rfl
  have hA_eq : A = ∑ σ : Equiv.Perm (Fin 3), a.coeff σ • tensorPermMatrix d 3 σ := by
    have hback := congrArg (fun X ↦ X.submatrix ek ek) hA'_eq
    rw [show A'.submatrix ek ek = A by ext y z; simp [A']] at hback
    rw [hback]; ext y z
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      tensorPermMatrix_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [show (ek y = ek z ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) ↔
      y = z ∘ (σ⁻¹ : Equiv.Perm (Fin 3)) from
      ⟨fun h ↦ funext fun r ↦ e.injective (congrFun h r),
       fun h ↦ funext fun r ↦ congrArg e (congrFun h r)⟩]
  rw [hA_eq]
  exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end UnitarySchurWeyl

/-! ### 2. Webb--Zhu theorem: the multi-qubit Clifford group is a unitary 3-design -/

section WebbZhu

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev SymVec (ι : Type*) := (ι → ZMod 2) × (ι → ZMod 2)

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

private def pauliH (v : SymVec ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := pauliHermOp v.1 v.2

private def pauliTriple (T : Fin 3 → SymVec ι) :
    Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ :=
  piKronecker fun r : Fin 3 ↦ pauliH (T r)

private def hermMulPhase (v₁ v₂ : SymVec ι) : ℂ :=
  Complex.I ^ (∑ i : ι, (v₁.1 i * v₁.2 i).val) * Complex.I ^ (∑ i : ι, (v₂.1 i * v₂.2 i).val) *
    (-1 : ℂ) ^ (v₁.2 ⬝ᵥ v₂.1).val *
    (Complex.I ^ (∑ i : ι, ((v₁.1 + v₂.1) i * (v₁.2 + v₂.2) i).val))⁻¹

omit [DecidableEq ι] in
private lemma hermMulPhase_ne_zero (v₁ v₂ : SymVec ι) : hermMulPhase v₁ v₂ ≠ 0 := by
  dsimp [hermMulPhase]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (pow_ne_zero _ Complex.I_ne_zero)) (pow_ne_zero _ (by norm_num)))
    (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero))

private lemma pauliH_mul (v₁ v₂ : SymVec ι) :
    pauliH v₁ * pauliH v₂ = hermMulPhase v₁ v₂ • pauliH (v₁ + v₂) := by
  dsimp [pauliH, hermMulPhase]
  rw [pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp,
    smul_mul_smul_comm, pauliOp_mul, smul_smul, smul_smul]
  congr 1; simp only [Pi.add_apply]; field_simp [pow_ne_zero _ Complex.I_ne_zero]

private lemma pauliH_conj_pauliOp (u w : ι → ZMod 2) (v : SymVec ι) :
    pauliOp u w * pauliH v * (pauliOp u w)ᴴ =
      (-1 : ℂ) ^ (symplecticPairing u w v.1 v.2).val • pauliH v := by
  dsimp [pauliH]
  rw [pauliHermOp_eq_smul_pauliOp, Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul_comm u w v.1 v.2,
    Matrix.smul_mul, Matrix.mul_assoc, pauliOp_mul_conjTranspose_self, Matrix.mul_one, smul_comm]

private lemma trace_pauliTriple_mul (T T' : Fin 3 → SymVec ι) :
    (pauliTriple T * pauliTriple T').trace =
      if T = T' then ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ) else 0 := by
  rw [pauliTriple, pauliTriple, piKronecker_mul, trace_piKronecker]
  simp_rw [pauliH, trace_pauliHermOp_mul]
  by_cases h : T = T'
  · subst h
    simp only [and_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← pow_mul, mul_comm]
  · simp only [h, ↓reduceIte]; obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by
      simp [show ¬((T r).1 = (T' r).1 ∧ (T r).2 = (T' r).2) from
        fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1 h2)])

private lemma matrix_eq_sum_pauliTriple
    (A : Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ) :
    A = ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ)⁻¹ •
      ∑ T : Fin 3 → SymVec ι, (pauliTriple T * A).trace • pauliTriple T := by
  have hd : ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hli : LinearIndependent ℂ (fun T : Fin 3 → SymVec ι ↦ pauliTriple T) := by
    rw [Fintype.linearIndependent_iff]; intro g hg T
    have htr := congrArg (fun M ↦ (pauliTriple T * M).trace) hg
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_pauliTriple_mul,
      Matrix.mul_zero, trace_zero, smul_eq_mul] at htr
    rw [Finset.sum_eq_single T (fun T' _ hne ↦ by simp [Ne.symm hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at htr
    simpa [hd] using htr
  let b := Module.Basis.mk hli (by
    rw [hli.span_eq_top_of_card_eq_finrank (by
      simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring)])
  have hA : A = ∑ T, b.repr A T • pauliTriple T := by
    conv_lhs => rw [← b.sum_repr A]
    exact Finset.sum_congr rfl fun T _ ↦ by simp [b]
  have hcoeff : ∀ T, (pauliTriple T * A).trace =
      b.repr A T * ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ) := fun T ↦ by
    conv_lhs => rw [hA]
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_pauliTriple_mul,
      smul_eq_mul]
    rw [Finset.sum_eq_single T (fun T' _ hne ↦ by simp [Ne.symm hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  simp_rw [hcoeff, Finset.smul_sum, smul_smul]; conv_lhs => rw [hA]
  exact Finset.sum_congr rfl fun T _ ↦ by congr 1; field_simp [hd]

private def normTriple (v₁ v₂ : SymVec ι) :
    Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ :=
  (hermMulPhase v₁ v₂)⁻¹ • pauliTriple ![v₁, v₂, v₁ + v₂]

private def tripleCoeff (A : Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ)
    (v₁ v₂ : SymVec ι) : ℂ :=
  ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ)⁻¹ * hermMulPhase v₁ v₂ *
    (pauliTriple ![v₁, v₂, v₁ + v₂] * A).trace

private def CliffordPairRel (v₁ v₂ v₁' v₂' : SymVec ι) : Prop :=
  ∃ U ∈ cliffordGroup ι,
    (∃ s₁ : ℂ, s₁ ^ 2 = 1 ∧ U.val * pauliH v₁ * U.valᴴ = s₁ • pauliH v₁') ∧
    (∃ s₂ : ℂ, s₂ ^ 2 = 1 ∧ U.val * pauliH v₂ * U.valᴴ = s₂ • pauliH v₂')

private lemma cliffordPairRel_refl (v₁ v₂ : SymVec ι) : CliffordPairRel v₁ v₂ v₁ v₂ :=
  ⟨1, one_mem _, ⟨1, one_pow 2, by simp⟩, ⟨1, one_pow 2, by simp⟩⟩

private lemma cliffordPairRel_trans {v₁ v₂ w₁ w₂ u₁ u₂ : SymVec ι}
    (h1 : CliffordPairRel v₁ v₂ w₁ w₂) (h2 : CliffordPairRel w₁ w₂ u₁ u₂) :
    CliffordPairRel v₁ v₂ u₁ u₂ := by
  obtain ⟨U₁, hU₁, ⟨s₁, hs₁, h₁a⟩, ⟨s₂, hs₂, h₁b⟩⟩ := h1
  obtain ⟨U₂, hU₂, ⟨t₁, ht₁, h₂a⟩, ⟨t₂, ht₂, h₂b⟩⟩ := h2
  have hcomp : ∀ {v w u : SymVec ι} {s t : ℂ}, U₁.val * pauliH v * U₁.valᴴ = s • pauliH w →
      U₂.val * pauliH w * U₂.valᴴ = t • pauliH u →
      (U₂ * U₁).val * pauliH v * (U₂ * U₁).valᴴ = (s * t) • pauliH u := by
    intro v w u s t ha hb
    calc (U₂ * U₁).val * pauliH v * (U₂ * U₁).valᴴ
        = U₂.val * (U₁.val * pauliH v * U₁.valᴴ) * U₂.valᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = (s * t) • pauliH u := by
          rw [ha, Matrix.mul_smul, Matrix.smul_mul, hb, smul_smul]
  exact ⟨U₂ * U₁, mul_mem hU₂ hU₁,
    ⟨s₁ * t₁, by rw [mul_pow, hs₁, ht₁, one_mul], hcomp h₁a h₂a⟩,
    ⟨s₂ * t₂, by rw [mul_pow, hs₂, ht₂, one_mul], hcomp h₁b h₂b⟩⟩

private lemma cliffordPairRel_symm {v₁ v₂ w₁ w₂ : SymVec ι}
    (h : CliffordPairRel v₁ v₂ w₁ w₂) : CliffordPairRel w₁ w₂ v₁ v₂ := by
  obtain ⟨U, hU, ⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩ := h
  have hU1 : U.valᴴ * U.val = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hconj : ∀ {v w : SymVec ι} {s : ℂ}, s ^ 2 = 1 →
      U.val * pauliH v * U.valᴴ = s • pauliH w → (U⁻¹).val * pauliH w * (U⁻¹).valᴴ = s • pauliH v :=
    fun {v w s} hs heq ↦ by
      rw [coe_unitaryGroup_inv, conjTranspose_conjTranspose]
      have hmul := congrArg (fun M ↦ s • (U.valᴴ * M * U.val)) heq
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show s * s = 1 from by rw [← sq]; exact hs, one_smul] at hmul
      rw [show U.valᴴ * (U.val * pauliH v * U.valᴴ) * U.val = pauliH v by
        calc _ = (U.valᴴ * U.val) * pauliH v * (U.valᴴ * U.val) := by simp only [Matrix.mul_assoc]
          _ = pauliH v := by rw [hU1, Matrix.one_mul, Matrix.mul_one]] at hmul
      exact hmul.symm
  exact ⟨U⁻¹, inv_mem hU, ⟨s₁, hs₁, hconj hs₁ h₁⟩, ⟨s₂, hs₂, hconj hs₂ h₂⟩⟩

private lemma cliffordPairRel_preserves_pairing {v₁ v₂ v₁' v₂' : SymVec ι}
    (h : CliffordPairRel v₁ v₂ v₁' v₂') :
    symplecticPairing v₁'.1 v₁'.2 v₂'.1 v₂'.2 = symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2 := by
  obtain ⟨U, _, ⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩ := h
  have hU1 : U.valᴴ * U.val = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hcomm : ∀ a b : SymVec ι, pauliH a * pauliH b =
      (-1 : ℂ) ^ (symplecticPairing a.1 a.2 b.1 b.2).val • (pauliH b * pauliH a) := fun a b ↦ by
    dsimp [pauliH]; rw [pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp,
      smul_mul_smul_comm, smul_mul_smul_comm, pauliOp_mul_comm a.1 a.2 b.1 b.2, smul_smul,
      mul_comm (Complex.I ^ _), smul_smul, mul_comm ((-1 : ℂ) ^ _)]
  have hl : (s₁ * s₂) • (pauliH v₁' * pauliH v₂') =
      (-1 : ℂ) ^ (symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2).val •
        ((s₁ * s₂) • (pauliH v₂' * pauliH v₁')) := by
    calc (s₁ * s₂) • (pauliH v₁' * pauliH v₂') = U.val * (pauliH v₁ * pauliH v₂) * U.valᴴ := by
          rw [conj_mul_conj hU1, h₁, h₂, smul_mul_smul_comm]
      _ = (-1 : ℂ) ^ (symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2).val •
            ((s₁ * s₂) • (pauliH v₂' * pauliH v₁')) := by
          rw [hcomm v₁ v₂, Matrix.mul_smul, Matrix.smul_mul, conj_mul_conj hU1, h₁, h₂,
            smul_mul_smul_comm, mul_comm s₂ s₁]
  rw [hcomm v₁' v₂', smul_smul, smul_smul] at hl
  have hne : pauliH v₂' * pauliH v₁' ≠ 0 := fun h0 ↦ by
    rw [pauliH_mul] at h0
    have htr := congrArg (fun M ↦ (pauliH (v₂' + v₁') * M).trace) h0
    simp only [Matrix.mul_smul, trace_smul, pauliH, trace_pauliHermOp_mul, and_self, ↓reduceIte,
      Matrix.mul_zero, trace_zero, smul_eq_mul] at htr
    exact mul_ne_zero (hermMulPhase_ne_zero v₂' v₁')
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))) htr
  have hsc : s₁ * s₂ * (-1 : ℂ) ^ (symplecticPairing v₁'.1 v₁'.2 v₂'.1 v₂'.2).val =
      (-1 : ℂ) ^ (symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2).val * (s₁ * s₂) :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hl, sub_self])).resolve_right hne)
  have hsq : (s₁ * s₂) ^ 2 = 1 := by rw [mul_pow, hs₁, hs₂, one_mul]
  have hne_s : s₁ * s₂ ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
  have hpow : (-1 : ℂ) ^ (symplecticPairing v₁'.1 v₁'.2 v₂'.1 v₂'.2).val =
      (-1 : ℂ) ^ (symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2).val :=
    mul_left_cancel₀ hne_s (hsc.trans (mul_comm _ _))
  rcases zmod2_cases' (symplecticPairing v₁'.1 v₁'.2 v₂'.1 v₂'.2) with h1 | h1 <;>
    rcases zmod2_cases' (symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2) with h2 | h2 <;>
    rw [h1, h2] at hpow ⊢ <;> norm_num [show (1 : ZMod 2).val = 1 by rfl] at hpow

private lemma tripleCoeff_eq_of_cliffordPairRel
    {A : Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ}
    (hA : ∀ U ∈ cliffordFinset ι,
      piKronecker (fun _ : Fin 3 ↦ U) * A * (piKronecker (fun _ : Fin 3 ↦ U))ᴴ = A)
    {v₁ v₂ v₁' v₂' : SymVec ι} (hrel : CliffordPairRel v₁ v₂ v₁' v₂') :
    tripleCoeff A v₁' v₂' = tripleCoeff A v₁ v₂ := by
  obtain ⟨U, hU, ⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩ := hrel
  have hU1 : U.valᴴ * U.val = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have h₃ : U.val * pauliH (v₁ + v₂) * U.valᴴ =
      (s₁ * s₂ * hermMulPhase v₁' v₂' * (hermMulPhase v₁ v₂)⁻¹) • pauliH (v₁' + v₂') := by
    have hprod : U.val * (pauliH v₁ * pauliH v₂) * U.valᴴ =
        (s₁ * s₂ * hermMulPhase v₁' v₂') • pauliH (v₁' + v₂') := by
      rw [conj_mul_conj hU1, h₁, h₂, smul_mul_smul_comm, pauliH_mul, smul_smul]
    rw [pauliH_mul, Matrix.mul_smul, Matrix.smul_mul] at hprod
    have hinv := congrArg ((hermMulPhase v₁ v₂)⁻¹ • ·) hprod
    rw [smul_smul, inv_mul_cancel₀ (hermMulPhase_ne_zero v₁ v₂), one_smul, smul_smul] at hinv
    rw [hinv, mul_comm (hermMulPhase v₁ v₂)⁻¹]
  have hUmem : U.val ∈ cliffordFinset ι := by
    rw [cliffordFinset_def, mem_subgroupFinset]; exact ⟨U, hU, rfl⟩
  set UK := piKronecker (fun _ : Fin 3 ↦ U.val)
  have hUK : UKᴴ * UK = 1 := by
    dsimp [UK]; rw [piKronecker_conjTranspose, piKronecker_mul]; simp [hU1]
  have hconjT : UK * pauliTriple ![v₁, v₂, v₁ + v₂] * UKᴴ =
      (hermMulPhase v₁' v₂' * (hermMulPhase v₁ v₂)⁻¹) • pauliTriple ![v₁', v₂', v₁' + v₂'] := by
    dsimp [UK, pauliTriple]; rw [piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
    ext y x; simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h₁, h₂, h₃]
    have hs12 : s₁ * s₂ * (s₁ * s₂) = 1 := by linear_combination s₂ ^ 2 * hs₁ + hs₂
    linear_combination (hermMulPhase v₁' v₂' * (hermMulPhase v₁ v₂)⁻¹ *
      pauliH v₁' (y 0) (x 0) * pauliH v₂' (y 1) (x 1) * pauliH (v₁' + v₂') (y 2) (x 2)) * hs12
  dsimp [tripleCoeff]
  rw [show (pauliTriple ![v₁, v₂, v₁ + v₂] * A).trace =
      (hermMulPhase v₁' v₂' * (hermMulPhase v₁ v₂)⁻¹) *
        (pauliTriple ![v₁', v₂', v₁' + v₂'] * A).trace by
    rw [← trace_conj_eq hUK, conj_mul_conj hUK, hconjT, hA U.val hUmem, Matrix.smul_mul,
      trace_smul, smul_eq_mul]]
  field_simp [hermMulPhase_ne_zero v₁ v₂]

private lemma trace_pauliTriple_eq_zero_of_sum_ne_zero
    {A : Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ}
    (hA : ∀ U ∈ cliffordFinset ι,
      piKronecker (fun _ : Fin 3 ↦ U) * A * (piKronecker (fun _ : Fin 3 ↦ U))ᴴ = A)
    {T : Fin 3 → SymVec ι} (hT : T 0 + T 1 + T 2 ≠ 0) :
    (pauliTriple T * A).trace = 0 := by
  by_contra hne
  have h0 := symplecticPairing_nondegenerate (a := (T 0 + T 1 + T 2).1) (b := (T 0 + T 1 + T 2).2)
    fun u w ↦ by
      rw [symplecticPairing_comm]
      have hUmem : pauliOp u w ∈ cliffordFinset ι := by
        rw [cliffordFinset_def, mem_subgroupFinset]
        exact ⟨pauliOpUnitary u w, pauliOpUnitary_mem_cliffordGroup u w, rfl⟩
      set PK := piKronecker (fun _ : Fin 3 ↦ pauliOp u w)
      have hPK : PKᴴ * PK = 1 := by
        dsimp [PK]; rw [piKronecker_conjTranspose, piKronecker_mul]; simp
      have hconjT : PK * pauliTriple T * PKᴴ =
          (-1 : ℂ) ^ (symplecticPairing u w (T 0 + T 1 + T 2).1 (T 0 + T 1 + T 2).2).val •
            pauliTriple T := by
        dsimp [PK, pauliTriple]; rw [piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
        ext y x; simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_three,
          pauliH_conj_pauliOp]
        have hpow_add : ∀ a b : ZMod 2,
            (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val = (-1 : ℂ) ^ (a + b).val := fun a b ↦ by
          rcases zmod2_cases' a with rfl | rfl <;> rcases zmod2_cases' b with rfl | rfl <;>
            simp [show (1 : ZMod 2).val = 1 by rfl, show (1 : ZMod 2) + 1 = 0 by decide]
        have hlin : symplecticPairing u w (T 0).1 (T 0).2 + symplecticPairing u w (T 1).1 (T 1).2 +
            symplecticPairing u w (T 2).1 (T 2).2 =
            symplecticPairing u w ((T 0).1 + (T 1).1 + (T 2).1) ((T 0).2 + (T 1).2 + (T 2).2) := by
          simp only [symplecticPairing_def, dotProduct_add]; ring
        rw [← hlin, ← hpow_add, ← hpow_add]; ring
      have htr : (pauliTriple T * A).trace =
          (-1 : ℂ) ^ (symplecticPairing u w (T 0 + T 1 + T 2).1 (T 0 + T 1 + T 2).2).val *
            (pauliTriple T * A).trace := by
        conv_lhs => rw [← trace_conj_eq hPK, conj_mul_conj hPK, hconjT, hA _ hUmem,
          Matrix.smul_mul, trace_smul, smul_eq_mul]
      rcases zmod2_cases' (symplecticPairing u w (T 0 + T 1 + T 2).1 (T 0 + T 1 + T 2).2) with
        h0 | h1
      · exact h0
      · rw [h1, show (1 : ZMod 2).val = 1 by rfl, pow_one] at htr
        exact absurd ((mul_eq_zero.mp (by linear_combination htr :
          (2 : ℂ) * (pauliTriple T * A).trace = 0)).resolve_left two_ne_zero) hne
  exact hT (Prod.ext h0.1 h0.2)

private lemma hadamard_pairRel (i : ι) (v₁ v₂ : SymVec ι) :
    CliffordPairRel v₁ v₂ (Function.update v₁.1 i (v₁.2 i), Function.update v₁.2 i (v₁.1 i))
      (Function.update v₂.1 i (v₂.2 i), Function.update v₂.2 i (v₂.1 i)) :=
  ⟨hadamardGate i, hadamardGate_mem_cliffordGroup i,
    ⟨(-1 : ℂ) ^ (v₁.1 i * v₁.2 i).val, by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      hadamardGate_conj_pauliHermOp i v₁.1 v₁.2⟩,
    ⟨(-1 : ℂ) ^ (v₂.1 i * v₂.2 i).val, by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      hadamardGate_conj_pauliHermOp i v₂.1 v₂.2⟩⟩

private lemma phase_pairRel (i : ι) (v₁ v₂ : SymVec ι) :
    CliffordPairRel v₁ v₂ (v₁.1, Function.update v₁.2 i (v₁.2 i + v₁.1 i))
      (v₂.1, Function.update v₂.2 i (v₂.2 i + v₂.1 i)) :=
  ⟨phaseGate i, phaseGate_mem_cliffordGroup i,
    ⟨(-1 : ℂ) ^ (v₁.1 i * v₁.2 i).val, by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      phaseGate_conj_pauliHermOp i v₁.1 v₁.2⟩,
    ⟨(-1 : ℂ) ^ (v₂.1 i * v₂.2 i).val, by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      phaseGate_conj_pauliHermOp i v₂.1 v₂.2⟩⟩

private lemma cnot_pairRel {c t : ι} (h : c ≠ t) (v₁ v₂ : SymVec ι) :
    CliffordPairRel v₁ v₂
      (Function.update v₁.1 t (v₁.1 t + v₁.1 c), Function.update v₁.2 c (v₁.2 c + v₁.2 t))
      (Function.update v₂.1 t (v₂.1 t + v₂.1 c), Function.update v₂.2 c (v₂.2 c + v₂.2 t)) := by
  obtain ⟨s₁, hs₁, h₁⟩ := cnotGate_conj_pauliHermOp h v₁.1 v₁.2
  obtain ⟨s₂, hs₂, h₂⟩ := cnotGate_conj_pauliHermOp h v₂.1 v₂.2
  exact ⟨cnotGate h, cnotGate_mem_cliffordGroup h, ⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩

private lemma hadamard_fix_left (i : ι) {w : SymVec ι} (h1 : w.1 i = 0) (h2 : w.2 i = 0)
    (v : SymVec ι) :
    CliffordPairRel w v w (Function.update v.1 i (v.2 i), Function.update v.2 i (v.1 i)) := by
  simpa [show (Function.update w.1 i (w.2 i), Function.update w.2 i (w.1 i)) = w by
    ext k <;> by_cases hk : k = i <;> simp [hk, h1, h2]] using hadamard_pairRel i w v

private lemma phase_fix_left (i : ι) {w : SymVec ι} (h1 : w.1 i = 0) (h2 : w.2 i = 0)
    (v : SymVec ι) :
    CliffordPairRel w v w (v.1, Function.update v.2 i (v.2 i + v.1 i)) := by
  simpa [show (w.1, Function.update w.2 i (w.2 i + w.1 i)) = w by
    ext k <;> by_cases hk : k = i <;> simp [hk, h1, h2]] using phase_pairRel i w v

private lemma cnot_fix_left {c t : ι} (h : c ≠ t) {w : SymVec ι} (hc : w.1 c = 0) (ht : w.2 t = 0)
    (v : SymVec ι) :
    CliffordPairRel w v w
      (Function.update v.1 t (v.1 t + v.1 c), Function.update v.2 c (v.2 c + v.2 t)) := by
  simpa [show (Function.update w.1 t (w.1 t + w.1 c), Function.update w.2 c (w.2 c + w.2 t)) = w by
    ext k <;> by_cases hk : k = t <;> by_cases hkc : k = c <;> simp [hk, hkc, hc, ht]]
    using cnot_pairRel h w v

private lemma cliffordPairRel_clear_b_on (S : Finset ι) {w : SymVec ι}
    (hw : ∀ k ∈ S, w.1 k = 0 ∧ w.2 k = 0) (v : SymVec ι) :
    ∃ a' : ι → ZMod 2, (∀ k ∈ S, a' k ≠ 0 ↔ v.1 k ≠ 0 ∨ v.2 k ≠ 0) ∧
      CliffordPairRel w v w (a', fun k ↦ if k ∈ S then 0 else v.2 k) := by
  suffices h : ∀ (n : ℕ) (v : SymVec ι), (S.filter fun k ↦ v.2 k ≠ 0).card = n →
      ∃ a' : ι → ZMod 2, (∀ k ∈ S, a' k ≠ 0 ↔ v.1 k ≠ 0 ∨ v.2 k ≠ 0) ∧
        CliffordPairRel w v w (a', fun k ↦ if k ∈ S then 0 else v.2 k) from h _ v rfl
  intro n; induction n with
  | zero =>
    intro v hn
    have hb0 : ∀ k ∈ S, v.2 k = 0 := fun k hk ↦ by
      by_contra hne
      exact (Finset.card_eq_zero.mp hn ▸ Finset.notMem_empty k) (Finset.mem_filter.mpr ⟨hk, hne⟩)
    refine ⟨v.1, fun k hk ↦ by simp [hb0 k hk], ?_⟩
    rw [show (v.1, fun k ↦ if k ∈ S then 0 else v.2 k) = v by
      ext k; · rfl
      · by_cases hk : k ∈ S <;> simp [hk, hb0]]
    exact cliffordPairRel_refl w v
  | succ m ih =>
    intro v hn
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun k ↦ v.2 k ≠ 0).card)
    obtain ⟨hkS, hbk⟩ := Finset.mem_filter.mp hk
    have hbk1 : v.2 k = 1 := (zmod2_cases' (v.2 k)).resolve_left hbk
    have hstep : ∃ v' : SymVec ι, v'.1 k = 1 ∧ v'.2 k = 0 ∧
        (∀ j ≠ k, v'.1 j = v.1 j ∧ v'.2 j = v.2 j) ∧ CliffordPairRel w v w v' := by
      rcases zmod2_cases' (v.1 k) with hak0 | hak1
      · exact ⟨(Function.update v.1 k 1, Function.update v.2 k 0), by simp, by simp,
          fun j hj ↦ by simp [hj],
          by simpa [hbk1, hak0] using hadamard_fix_left k (hw k hkS).1 (hw k hkS).2 v⟩
      · exact ⟨(v.1, Function.update v.2 k 0), hak1, by simp, fun j hj ↦ by simp [hj],
          by simpa [hbk1, hak1, zmod2_add_self] using phase_fix_left k (hw k hkS).1 (hw k hkS).2 v⟩
    obtain ⟨v', hv'1, hv'2, hv'ne, hrel1⟩ := hstep
    obtain ⟨a', ha'in, hrel2⟩ := ih v' (by
      rw [show (S.filter fun j ↦ v'.2 j ≠ 0) = (S.filter fun j ↦ v.2 j ≠ 0).erase k by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]; by_cases hjk : j = k
        · subst hjk; simp [hv'2]
        · simp [hjk, (hv'ne j hjk).2], Finset.card_erase_of_mem hk, hn]; simp)
    refine ⟨a', fun j hj ↦ ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk; rw [ha'in j hj, hv'1, hv'2]; simp [hbk]
      · rw [ha'in j hj, (hv'ne j hjk).1, (hv'ne j hjk).2]
    · rw [show (fun j ↦ if j ∈ S then 0 else v.2 j) = fun j ↦ if j ∈ S then 0 else v'.2 j by
        funext j; by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, (hv'ne j (fun h : j = k ↦ hj (h ▸ hkS))).2]]
      exact cliffordPairRel_trans hrel1 hrel2

private lemma cliffordPairRel_reduce_a_on (S : Finset ι) {w : SymVec ι}
    (hw : ∀ k ∈ S, w.1 k = 0 ∧ w.2 k = 0) {j₀ : ι} (hj₀ : j₀ ∈ S)
    (a b : ι → ZMod 2) (hb : ∀ k ∈ S, b k = 0) (ha : ∃ k ∈ S, a k ≠ 0) :
    CliffordPairRel w (a, b) w (fun k ↦ if k ∈ S then (if k = j₀ then 1 else 0) else a k, b) := by
  have hsingle : ∀ (n : ℕ) (a : ι → ZMod 2) (j : ι), j ∈ S → a j = 1 →
      ((S.erase j).filter fun t ↦ a t ≠ 0).card = n →
      CliffordPairRel w (a, b) w (fun k ↦ if k ∈ S then (if k = j then 1 else 0) else a k, b) := by
    intro n; induction n with
    | zero =>
      intro a j hjS haj hn
      have ha0 : ∀ t ∈ S, t ≠ j → a t = 0 := fun t htS htj ↦ by
        by_contra hne
        exact (Finset.card_eq_zero.mp hn ▸ Finset.notMem_empty t)
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htj, htS⟩, hne⟩)
      rw [show (fun k ↦ if k ∈ S then (if k = j then 1 else 0) else a k) = a by
        funext k; by_cases hkS : k ∈ S
        · by_cases hkj : k = j <;> simp [hkS, hkj, haj, ha0 k hkS]
        · simp [hkS]]; exact cliffordPairRel_refl w (a, b)
    | succ m ih =>
      intro a j hjS haj hn
      obtain ⟨t, ht⟩ := Finset.card_pos.mp
        (by omega : 0 < ((S.erase j).filter fun t ↦ a t ≠ 0).card)
      obtain ⟨htE, hat⟩ := Finset.mem_filter.mp ht; obtain ⟨htj, htS⟩ := Finset.mem_erase.mp htE
      have hrel1 := cnot_fix_left htj.symm (hw j hjS).1 (hw t htS).2 (a, b)
      rw [show Function.update b j (b j + b t) = b by
        ext k; by_cases hkj : k = j <;> simp [hkj, hb t htS]] at hrel1
      let a' := Function.update a t (a t + a j)
      have ha't : a' t = 0 := by
        simp [a', (zmod2_cases' (a t)).resolve_left hat, haj, zmod2_add_self]
      have hrel2 := ih a' j hjS (by simp [a', htj.symm, haj]) (by
        rw [show ((S.erase j).filter fun k ↦ a' k ≠ 0) =
            ((S.erase j).filter fun k ↦ a k ≠ 0).erase t by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase]; by_cases hkt : k = t
          · subst hkt; simp [ha't]
          · simp [hkt, a'], Finset.card_erase_of_mem ht, hn]; simp)
      rw [show (fun k ↦ if k ∈ S then (if k = j then 1 else 0) else a' k) =
          (fun k ↦ if k ∈ S then (if k = j then 1 else 0) else a k) by
        funext k; by_cases hkS : k ∈ S
        · simp [hkS]
        · simp [hkS, a', Function.update_of_ne (fun h : k = t ↦ hkS (h ▸ htS))]] at hrel2
      exact cliffordPairRel_trans hrel1 hrel2
  obtain ⟨j, hjS, haj⟩ := ha
  have h1 := hsingle _ a j hjS ((zmod2_cases' (a j)).resolve_left haj) rfl
  by_cases hjj₀ : j = j₀
  · subst hjj₀; exact h1
  · let a₁ : ι → ZMod 2 := fun k ↦ if k ∈ S then (if k = j then 1 else 0) else a k
    let a₂ : ι → ZMod 2 := Function.update a₁ j₀ (a₁ j₀ + a₁ j)
    have hstep1 := cnot_fix_left hjj₀ (hw j hjS).1 (hw j₀ hj₀).2 (a₁, b)
    rw [show Function.update b j (b j + b j₀) = b by
      ext k; by_cases hkj : k = j <;> simp [hkj, hb j₀ hj₀]] at hstep1
    have hstep2 := cnot_fix_left (Ne.symm hjj₀) (hw j₀ hj₀).1 (hw j hjS).2 (a₂, b)
    rw [show Function.update b j₀ (b j₀ + b j) = b by
      ext k; by_cases hkj : k = j₀ <;> simp [hkj, hb j hjS]] at hstep2
    change CliffordPairRel w (a₂, b) w (Function.update a₂ j (a₂ j + a₂ j₀), b) at hstep2
    rw [show Function.update a₂ j (a₂ j + a₂ j₀) =
        fun k ↦ if k ∈ S then (if k = j₀ then 1 else 0) else a k by
      funext k; by_cases hkj : k = j
      · subst hkj; simp [a₂, a₁, hjS, hj₀, hjj₀, Ne.symm hjj₀, zmod2_add_self]
      · by_cases hkj₀ : k = j₀ <;> simp [a₂, a₁, hjS, hj₀, hkj, hkj₀, hjj₀, Ne.symm hjj₀]] at hstep2
    exact cliffordPairRel_trans h1 (cliffordPairRel_trans hstep1 hstep2)

private lemma cliffordPairRel_reduce_single {i₀ : ι} {v : SymVec ι} (hv : v ≠ 0) :
    CliffordPairRel 0 v 0 (Pi.single i₀ 1, 0) := by
  obtain ⟨a', ha'in, h1⟩ :=
    cliffordPairRel_clear_b_on Finset.univ (w := 0) (fun _ _ ↦ ⟨rfl, rfl⟩) v
  have ha'_ne : ∃ k ∈ (Finset.univ : Finset ι), a' k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (Prod.ext (funext fun k ↦ not_not.mp (not_or.mp ((ha'in k (Finset.mem_univ k)).not.mp
      (not_not.mpr (hall k (Finset.mem_univ k))))).1)
      (funext fun k ↦ not_not.mp (not_or.mp ((ha'in k (Finset.mem_univ k)).not.mp
        (not_not.mpr (hall k (Finset.mem_univ k))))).2))
  rw [show (fun k : ι ↦ if k ∈ (Finset.univ : Finset ι) then (0 : ZMod 2) else v.2 k) = 0 by
    funext k; simp] at h1
  have h2 := cliffordPairRel_reduce_a_on Finset.univ (w := 0) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (Finset.mem_univ i₀) a' 0 (fun _ _ ↦ rfl) ha'_ne
  rw [show (fun k : ι ↦ if k ∈ (Finset.univ : Finset ι) then (if k = i₀ then (1 : ZMod 2) else 0)
      else a' k) = Pi.single i₀ 1 by funext k; by_cases hk : k = i₀ <;> simp [hk]] at h2
  exact cliffordPairRel_trans h1 h2

private lemma symplecticPairing_single_left (i₀ : ι) (a b : ι → ZMod 2) :
    symplecticPairing (Pi.single i₀ 1) 0 a b = b i₀ := by
  simp only [symplecticPairing_def, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma cliffordPairRel_symplectic_one {i₀ : ι} {v₁ v₂ : SymVec ι}
    (hp : symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2 = 1) :
    CliffordPairRel v₁ v₂ (Pi.single i₀ 1, 0) (0, Pi.single i₀ 1) := by
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ by subst h0; simp at hp
  obtain ⟨U₀, hU₀, _, ⟨s₁, hs₁, hU₀_v₁⟩⟩ := cliffordPairRel_reduce_single (i₀ := i₀) hv₁
  obtain ⟨s₂, a₂, b₂, hs₂, hU₀_v₂⟩ := cliffordGroup_conj_pauliHermOp hU₀ v₂.1 v₂.2
  let e₀ : SymVec ι := (Pi.single i₀ 1, 0); let S : Finset ι := Finset.univ.erase i₀
  have hrel0 : CliffordPairRel v₁ v₂ e₀ (a₂, b₂) :=
    ⟨U₀, hU₀, ⟨s₁, hs₁, hU₀_v₁⟩, ⟨s₂, hs₂, hU₀_v₂⟩⟩
  have hb₂i₀ : b₂ i₀ = 1 :=
    (symplecticPairing_single_left i₀ a₂ b₂).symm.trans
      ((cliffordPairRel_preserves_pairing hrel0).trans hp)
  have he₀_S : ∀ k ∈ S, e₀.1 k = 0 ∧ e₀.2 k = 0 := fun k hk ↦
    ⟨by simp [e₀, (Finset.mem_erase.mp hk).1], rfl⟩
  obtain ⟨a', _, hrel1⟩ := cliffordPairRel_clear_b_on S he₀_S (a₂, b₂)
  rw [show (fun k : ι ↦ if k ∈ S then (0 : ZMod 2) else b₂ k) = Pi.single i₀ 1 by
    funext k; by_cases hk : k = i₀
    · subst hk; simp [S, hb₂i₀]
    · simp [S, hk]] at hrel1
  have hrel_single : CliffordPairRel e₀ (a', Pi.single i₀ 1) e₀
      (Pi.single i₀ (a' i₀), Pi.single i₀ 1) := by
    by_cases ha' : ∃ k ∈ S, a' k ≠ 0
    · obtain ⟨k, hkS, hak⟩ := ha'; have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp hkS).1
      have h2 := cliffordPairRel_reduce_a_on S he₀_S hkS a' (Pi.single i₀ 1)
        (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]) ⟨k, hkS, hak⟩
      let a₂' : ι → ZMod 2 := fun j ↦ if j ∈ S then (if j = k then 1 else 0) else a' j
      let b₀ : ι → ZMod 2 := Pi.single i₀ 1
      have h3 := hadamard_fix_left k (he₀_S k hkS).1 rfl (a₂', b₀)
      let v₃ : SymVec ι := (Function.update a₂' k (b₀ k), Function.update b₀ k (a₂' k))
      have h4 := cnot_fix_left hki₀ (he₀_S k hkS).1 rfl v₃
      rw [show (Function.update v₃.1 i₀ (v₃.1 i₀ + v₃.1 k),
          Function.update v₃.2 k (v₃.2 k + v₃.2 i₀)) = (Pi.single i₀ (a' i₀), b₀) by
        ext j
        · by_cases hji : j = i₀
          · subst hji; simp [v₃, a₂', b₀, S, hki₀, hki₀.symm]
          · by_cases hjk : j = k <;> simp [v₃, a₂', b₀, S, hji, hjk, hki₀, hki₀.symm]
        · by_cases hjk : j = k
          · subst hjk; simp [v₃, a₂', b₀, S, hki₀, hki₀.symm, zmod2_add_self]
          · by_cases hji : j = i₀ <;> simp [v₃, b₀, hjk, hji, hki₀.symm]] at h4
      exact cliffordPairRel_trans h2 (cliffordPairRel_trans h3 h4)
    · push Not at ha'
      rw [show Pi.single i₀ (a' i₀) = a' by
        funext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj, ha' j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]]
      exact cliffordPairRel_refl e₀ _
  have hrel01 := cliffordPairRel_trans hrel0 (cliffordPairRel_trans hrel1 hrel_single)
  rcases zmod2_cases' (a' i₀) with hu0 | hu1
  · rwa [hu0, Pi.single_zero (M := fun _ : ι ↦ ZMod 2) i₀] at hrel01
  · rw [hu1] at hrel01; let vA : SymVec ι := (0, Pi.single i₀ 1)
    let vB : SymVec ι := (Pi.single i₀ 1, Pi.single i₀ 1)
    have hr1 : CliffordPairRel e₀ vB vA vB := by
      simpa [show (Function.update e₀.1 i₀ (e₀.2 i₀), Function.update e₀.2 i₀ (e₀.1 i₀)) = vA by
        ext k <;> by_cases hk : k = i₀ <;> simp [e₀, vA, hk],
        show (Function.update vB.1 i₀ (vB.2 i₀), Function.update vB.2 i₀ (vB.1 i₀)) = vB by
        ext k <;> by_cases hk : k = i₀ <;> simp [vB, hk]] using hadamard_pairRel i₀ e₀ vB
    have hr2 : CliffordPairRel vA vB vA e₀ := by
      simpa [show (vA.1, Function.update vA.2 i₀ (vA.2 i₀ + vA.1 i₀)) = vA by
        ext k <;> by_cases hk : k = i₀ <;> simp [vA, hk],
        show (vB.1, Function.update vB.2 i₀ (vB.2 i₀ + vB.1 i₀)) = e₀ by
        ext k <;> by_cases hk : k = i₀ <;> simp [vB, e₀, hk, zmod2_add_self]]
        using phase_pairRel i₀ vA vB
    have hr3 : CliffordPairRel vA e₀ e₀ vA := by
      simpa [show (Function.update vA.1 i₀ (vA.2 i₀), Function.update vA.2 i₀ (vA.1 i₀)) = e₀ by
        ext k <;> by_cases hk : k = i₀ <;> simp [e₀, vA, hk],
        show (Function.update e₀.1 i₀ (e₀.2 i₀), Function.update e₀.2 i₀ (e₀.1 i₀)) = vA by
        ext k <;> by_cases hk : k = i₀ <;> simp [e₀, vA, hk]] using hadamard_pairRel i₀ vA e₀
    exact cliffordPairRel_trans hrel01 (cliffordPairRel_trans hr1 (cliffordPairRel_trans hr2 hr3))

private lemma cliffordPairRel_symplectic_zero {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) {v₁ v₂ : SymVec ι}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂)
    (hp : symplecticPairing v₁.1 v₁.2 v₂.1 v₂.2 = 0) :
    CliffordPairRel v₁ v₂ (Pi.single i₀ 1, 0) (Pi.single i₁ 1, 0) := by
  obtain ⟨U₀, hU₀, _, ⟨s₁, hs₁, hU₀_v₁⟩⟩ := cliffordPairRel_reduce_single (i₀ := i₀) hv₁
  obtain ⟨s₂, a₂, b₂, hs₂, hU₀_v₂⟩ := cliffordGroup_conj_pauliHermOp hU₀ v₂.1 v₂.2
  have hU₀_v₂' : U₀.val * pauliH v₂ * U₀.valᴴ = s₂ • pauliH (a₂, b₂) := hU₀_v₂
  have hU1 : U₀.valᴴ * U₀.val = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₀.property
  let e₀ : SymVec ι := (Pi.single i₀ 1, 0); let S : Finset ι := Finset.univ.erase i₀
  have hrel0 : CliffordPairRel v₁ v₂ e₀ (a₂, b₂) :=
    ⟨U₀, hU₀, ⟨s₁, hs₁, hU₀_v₁⟩, ⟨s₂, hs₂, hU₀_v₂'⟩⟩
  have hb₂i₀ : b₂ i₀ = 0 :=
    (symplecticPairing_single_left i₀ a₂ b₂).symm.trans
      ((cliffordPairRel_preserves_pairing hrel0).trans hp)
  have hpow0 : ((2 ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hv₂_ne0 : (a₂, b₂) ≠ 0 := fun h0 ↦ by
    rw [h0] at hU₀_v₂'
    have h1 : (pauliH v₂ * pauliH (0 : SymVec ι)).trace =
        s₂ * (pauliH (0 : SymVec ι) * pauliH (0 : SymVec ι)).trace := by
      simpa [show pauliH (0 : SymVec ι) = 1 from by simp [pauliH, pauliHermOp_eq_smul_pauliOp]]
        using (show (pauliH v₂).trace = s₂ * (pauliH (0 : SymVec ι)).trace by
          rw [← trace_conj_eq hU1, hU₀_v₂', trace_smul, smul_eq_mul])
    simp only [pauliH, trace_pauliHermOp_mul, and_self, ↓reduceIte] at h1
    rw [ite_eq_right_iff.mpr (fun ⟨h1', h2'⟩ ↦ absurd (Prod.ext h1' h2') hv₂)] at h1
    exact mul_ne_zero (fun h : s₂ = 0 ↦ by rw [h] at hs₂; norm_num at hs₂) hpow0 h1.symm
  have hv₂_ne_e₀ : (a₂, b₂) ≠ e₀ := fun heq ↦ by
    rw [heq] at hU₀_v₂'
    have htr : (pauliH v₁ * pauliH v₂).trace = (s₁ * s₂) * (pauliH e₀ * pauliH e₀).trace := by
      rw [← trace_conj_eq hU1, conj_mul_conj hU1, hU₀_v₁, hU₀_v₂', smul_mul_smul_comm, trace_smul,
        smul_eq_mul]
    simp only [pauliH, trace_pauliHermOp_mul, and_self, ↓reduceIte,
      show ¬(v₁.1 = v₂.1 ∧ v₁.2 = v₂.2) from fun ⟨h1', h2'⟩ ↦ hne (Prod.ext h1' h2')] at htr
    exact mul_ne_zero (fun h ↦ by
      have := congrArg (· ^ 2) h; rw [mul_pow, hs₁, hs₂] at this; norm_num at this) hpow0 htr.symm
  have he₀_S : ∀ k ∈ S, e₀.1 k = 0 ∧ e₀.2 k = 0 := fun k hk ↦
    ⟨by simp [e₀, (Finset.mem_erase.mp hk).1], rfl⟩
  obtain ⟨a', ha'in, hrel1⟩ := cliffordPairRel_clear_b_on S he₀_S (a₂, b₂)
  rw [show (fun k : ι ↦ if k ∈ S then (0 : ZMod 2) else b₂ k) = 0 by
    funext k; by_cases hk : k = i₀
    · subst hk; simp [S, hb₂i₀]
    · simp [S, hk]] at hrel1
  have ha'_ne : ∃ k ∈ S, a' k ≠ 0 := by
    by_contra hall; push Not at hall
    have hrest : ∀ k ≠ i₀, a₂ k = 0 ∧ b₂ k = 0 := fun k hki₀ ↦ by
      have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ k⟩
      have h0 := (ha'in k hkS).not.mp (not_not.mpr (hall k hkS)); push Not at h0; exact h0
    rcases zmod2_cases' (a₂ i₀) with ha0 | ha1
    · exact hv₂_ne0 (by ext k <;> (by_cases hk : k = i₀) <;>
        first | (subst hk; assumption) | exact (hrest k hk).1 | exact (hrest k hk).2)
    · exact hv₂_ne_e₀ (by ext k <;> (by_cases hk : k = i₀) <;>
        first | (subst hk; simp [e₀, ha1, hb₂i₀]) | simp [e₀, hk, (hrest k hk).1, (hrest k hk).2])
  have hrel2 := cliffordPairRel_reduce_a_on S he₀_S
    (Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ i₁⟩) a' 0 (fun _ _ ↦ rfl) ha'_ne
  let a₃ : ι → ZMod 2 := fun k ↦ if k ∈ S then (if k = i₁ then 1 else 0) else a' k
  have hrel12 : CliffordPairRel v₁ v₂ e₀ (a₃, 0) :=
    cliffordPairRel_trans hrel0 (cliffordPairRel_trans hrel1 hrel2)
  rcases zmod2_cases' (a' i₀) with ha'0 | ha'1
  · rwa [show a₃ = Pi.single i₁ 1 by
      funext k; by_cases hk : k = i₀
      · subst hk; simp [a₃, S, h01, ha'0]
      · by_cases hk1 : k = i₁ <;> simp [a₃, S, hk, hk1, h01.symm]] at hrel12
  · have hcnot := cnot_fix_left (Ne.symm h01) (w := e₀) (by simp [e₀, Ne.symm h01]) rfl (a₃, 0)
    change CliffordPairRel e₀ (a₃, 0) e₀
      (Function.update a₃ i₀ (a₃ i₀ + a₃ i₁), Function.update (0 : ι → ZMod 2) i₁ (0 + 0)) at hcnot
    rw [show Function.update a₃ i₀ (a₃ i₀ + a₃ i₁) = Pi.single i₁ 1 by
        funext k; by_cases hk0 : k = i₀
        · subst hk0; simp [a₃, S, h01, h01.symm, ha'1, zmod2_add_self]
        · by_cases hk1 : k = i₁ <;> simp [a₃, S, hk0, hk1, h01.symm],
      show Function.update (0 : ι → ZMod 2) i₁ (0 + 0) = 0 by
        ext k; by_cases hk1 : k = i₁ <;> simp [hk1]] at hcnot
    exact cliffordPairRel_trans hrel12 hcnot

private def orbitIdx (p : SymVec ι × SymVec ι) : Fin 6 :=
  if p.1 = 0 then (if p.2 = 0 then 0 else 1) else if p.2 = 0 then 2 else if p.2 = p.1 then 3
  else if symplecticPairing p.1.1 p.1.2 p.2.1 p.2.2 = 0 then 4 else 5

omit [DecidableEq ι] in
private lemma orbitIdx_ne_four_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (p : SymVec ι × SymVec ι) : orbitIdx p ≠ 4 := by
  intro h4; dsimp [orbitIdx] at h4; split_ifs at h4 with h1 h2 h3 h5 h6
  all_goals try exact absurd h4 (by decide)
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
    exact h1 (Prod.ext (funext fun i ↦ (IsEmpty.false i).elim)
      (funext fun i ↦ (IsEmpty.false i).elim))
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcpos
    have huniq : ∀ j : ι, j = i₀ := fun j ↦ by
      by_contra hne; have := Fintype.one_lt_card_iff.mpr ⟨j, i₀, hne⟩; omega
    have hpair : symplecticPairing p.1.1 p.1.2 p.2.1 p.2.2 =
        p.1.1 i₀ * p.2.2 i₀ + p.1.2 i₀ * p.2.1 i₀ := by
      simp only [symplecticPairing_def, dotProduct]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hpair] at h6
    have heq_c : ∀ u v : SymVec ι, u.1 i₀ = v.1 i₀ → u.2 i₀ = v.2 i₀ → u = v :=
      fun u v h1c h2c ↦ by ext k <;> rw [huniq k]; exacts [h1c, h2c]
    rcases zmod2_cases' (p.1.1 i₀) with ha1 | ha1 <;> rcases zmod2_cases' (p.1.2 i₀) with hb1 | hb1
      <;> rcases zmod2_cases' (p.2.1 i₀) with ha2 | ha2
      <;> rcases zmod2_cases' (p.2.2 i₀) with hb2 | hb2
    all_goals first
      | exact h1 (heq_c p.1 0 ha1 hb1) | exact h3 (heq_c p.2 0 ha2 hb2)
      | exact h5 (heq_c p.2 p.1 (ha2.trans ha1.symm) (hb2.trans hb1.symm))
      | (rw [ha1, hb1, ha2, hb2] at h6; exact absurd h6 (by decide))

private lemma cliffordPairRel_of_orbitIdx_eq {p q : SymVec ι × SymVec ι}
    (h : orbitIdx p = orbitIdx q) : CliffordPairRel p.1 p.2 q.1 q.2 := by
  have hsingle_eq : ∀ {v w : SymVec ι}, v ≠ 0 → w ≠ 0 → CliffordPairRel 0 v 0 w := fun hv hw ↦ by
    have hne : Nonempty ι := by
      by_contra hE; rw [not_nonempty_iff] at hE
      exact hv (Prod.ext (funext fun i ↦ (IsEmpty.false i).elim)
        (funext fun i ↦ (IsEmpty.false i).elim))
    obtain ⟨i₀⟩ := hne
    exact cliffordPairRel_trans (cliffordPairRel_reduce_single (i₀ := i₀) hv)
      (cliffordPairRel_symm (cliffordPairRel_reduce_single (i₀ := i₀) hw))
  have hspec : ∀ r : SymVec ι × SymVec ι,
      match orbitIdx r with
      | 0 => r.1 = 0 ∧ r.2 = 0 | 1 => r.1 = 0 ∧ r.2 ≠ 0 | 2 => r.1 ≠ 0 ∧ r.2 = 0
      | 3 => r.1 ≠ 0 ∧ r.2 = r.1
      | 4 => r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2 ∧ symplecticPairing r.1.1 r.1.2 r.2.1 r.2.2 = 0
      | 5 => symplecticPairing r.1.1 r.1.2 r.2.1 r.2.2 = 1 := fun r ↦ by
    dsimp [orbitIdx]; split_ifs with h1 h2 h3 h4 h5
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h3⟩
    · exact ⟨h1, h4⟩
    · exact ⟨h1, h3, Ne.symm h4, h5⟩
    · exact (zmod2_cases' _).resolve_left h5
  have hp := hspec p; have hq := hspec q; rw [← h] at hq
  generalize hm : orbitIdx p = m; rw [hm] at hp hq; fin_cases m <;> simp only at hp hq
  · rw [hp.1, hp.2, hq.1, hq.2]; exact cliffordPairRel_refl 0 0
  · rw [hp.1, hq.1]; exact hsingle_eq hp.2 hq.2
  · rw [hp.2, hq.2]; obtain ⟨U, hU, h0, h1⟩ := hsingle_eq hp.1 hq.1; exact ⟨U, hU, h1, h0⟩
  · rw [hp.2, hq.2]; obtain ⟨U, hU, _, h1⟩ := hsingle_eq hp.1 hq.1; exact ⟨U, hU, h1, h1⟩
  · have hlt : 1 < Fintype.card ι := by
      by_contra hle
      exact orbitIdx_ne_four_of_card_le_one (Nat.not_lt.mp hle) p hm
    obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp hlt
    exact cliffordPairRel_trans (cliffordPairRel_symplectic_zero h01 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
      (cliffordPairRel_symm (cliffordPairRel_symplectic_zero h01 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2))
  · obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have : symplecticPairing p.1.1 p.1.2 p.2.1 p.2.2 = 0 := by
        simp [symplecticPairing_def, dotProduct]
      rw [this] at hp; exact absurd hp (by decide)
    exact cliffordPairRel_trans (cliffordPairRel_symplectic_one (i₀ := i₀) hp)
      (cliffordPairRel_symm (cliffordPairRel_symplectic_one (i₀ := i₀) hq))

private lemma finrank_span_tensorPermMatrix_three_ge_five {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) :
    5 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (tensorPermMatrix d 3))) := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card d)
  let σ : Fin 5 → Equiv.Perm (Fin 3) :=
    ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2]
  have hli : LinearIndependent ℂ (fun i : Fin 5 ↦ tensorPermMatrix d 3 (σ i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hV : ∀ (i : Fin 5) (y x : Fin 3 → d), tensorPermMatrix d 3 (σ i) y x =
        if y 0 = x ((σ i)⁻¹ 0) ∧ y 1 = x ((σ i)⁻¹ 1) ∧ y 2 = x ((σ i)⁻¹ 2) then 1 else 0 := by
      intro i y x; rw [tensorPermMatrix_apply]; congr 1; apply propext
      exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
        fun ⟨h0, h1, h2⟩ ↦ funext fun r ↦ by fin_cases r <;> assumption⟩
    have hev : ∀ (y x : Fin 3 → d), ∑ i : Fin 5, g i * (if y 0 = x ((σ i)⁻¹ 0) ∧
        y 1 = x ((σ i)⁻¹ 1) ∧ y 2 = x ((σ i)⁻¹ 2) then (1 : ℂ) else 0) = 0 := fun y x ↦ by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hV, Matrix.zero_apply]
        using congrFun₂ hg y x
    have hσ0 : ∀ r : Fin 3, ((σ 0)⁻¹ : Equiv.Perm (Fin 3)) r = ![0, 1, 2] r := by decide
    have hσ1 : ∀ r : Fin 3, ((σ 1)⁻¹ : Equiv.Perm (Fin 3)) r = ![1, 0, 2] r := by decide
    have hσ2 : ∀ r : Fin 3, ((σ 2)⁻¹ : Equiv.Perm (Fin 3)) r = ![2, 1, 0] r := by decide
    have hσ3 : ∀ r : Fin 3, ((σ 3)⁻¹ : Equiv.Perm (Fin 3)) r = ![0, 2, 1] r := by decide
    have hσ4 : ∀ r : Fin 3, ((σ 4)⁻¹ : Equiv.Perm (Fin 3)) r = ![2, 0, 1] r := by decide
    have hg3 : g 3 = 0 := by
      have h := hev ![a, b, a] ![a, a, b]; rw [Fin.sum_univ_five] at h
      simpa [hσ0, hσ1, hσ2, hσ3, hσ4, hab, hab.symm] using h
    have hg1 : g 1 = 0 := by
      have h := hev ![b, a, a] ![a, b, a]; rw [Fin.sum_univ_five] at h
      simpa [hσ0, hσ1, hσ2, hσ3, hσ4, hab, hab.symm] using h
    have hg2 : g 2 = 0 := by
      have h := hev ![a, a, b] ![b, a, a]; rw [Fin.sum_univ_five] at h
      simpa [hσ0, hσ1, hσ2, hσ3, hσ4, hab, hab.symm] using h
    have hg0 : g 0 = 0 := by
      have h := hev ![a, a, b] ![a, a, b]; rw [Fin.sum_univ_five, hg1, hg2, hg3] at h
      simpa [hσ0, hσ4, hab, hab.symm] using h
    have hg4 : g 4 = 0 := by
      have h := hev ![b, a, a] ![a, a, b]; rw [Fin.sum_univ_five, hg0, hg1, hg2, hg3] at h
      simpa [hσ4] using h
    intro i; fin_cases i <;> assumption
  calc 5 = Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun i : Fin 5 ↦ tensorPermMatrix d 3 (σ i))) := by
        rw [finrank_span_eq_card hli]; simp
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (tensorPermMatrix d 3))) :=
        Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨σ i, rfl⟩))

private lemma finrank_span_tensorPermMatrix_three_ge_six {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 3 ≤ Fintype.card d) :
    6 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (tensorPermMatrix d 3))) := by
  let x : Fin 3 → d := fun r ↦ (Fintype.equivFin d).symm ⟨r.val, by omega⟩
  have hx_inj : Function.Injective x := fun r₁ r₂ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using (Fintype.equivFin d).symm.injective h)
  have hli : LinearIndependent ℂ (tensorPermMatrix d 3) := by
    rw [Fintype.linearIndependent_iff]; intro g hg σ
    have h := congrFun₂ hg (x ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPermMatrix_apply,
      Matrix.zero_apply] at h
    rw [Finset.sum_eq_single σ] at h
    · simpa using h
    · intro τ _ hne
      have hneq : x ∘ (σ⁻¹ : Equiv.Perm (Fin 3)) ≠ x ∘ (τ⁻¹ : Equiv.Perm (Fin 3)) := fun heq ↦
        hne (inv_injective (Equiv.ext fun r ↦ hx_inj (congrFun heq r))).symm
      rw [ite_eq_right_iff.mpr (absurd · hneq), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [finrank_span_eq_card hli]; decide

/-- **Webb--Zhu commutant theorem:** any `3`-copy operator on `(ι → ZMod 2)` invariant under
conjugation by `U^{⊗3}` for all multi-qubit Clifford unitaries `U ∈ cliffordFinset ι` lies in the
`ℂ`-linear span of the `6` tensor permutation operators `tensorPermMatrix (ι → ZMod 2) 3 σ`. -/
theorem commutant_clifford_three_le_span_tensorPermMatrix
    {A : Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ}
    (hA : ∀ U ∈ cliffordFinset ι,
      piKronecker (fun _ : Fin 3 ↦ U) * A * (piKronecker (fun _ : Fin 3 ↦ U))ᴴ = A) :
    A ∈ Submodule.span ℂ (Set.range (tensorPermMatrix (ι → ZMod 2) 3)) := by
  by_cases hc0 : Fintype.card ι = 0
  · have hE : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
    have huniq : ∀ x : Fin 3 → (ι → ZMod 2), x = 0 :=
      fun x ↦ funext fun _ ↦ funext fun i ↦ (IsEmpty.false i).elim
    rw [show A = A 0 0 • tensorPermMatrix (ι → ZMod 2) 3 1 by
      ext y x; rw [huniq y, huniq x]; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  let Comm : Submodule ℂ (Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ) :=
    { carrier := {M | ∀ U ∈ cliffordFinset ι,
        piKronecker (fun _ : Fin 3 ↦ U) * M * (piKronecker (fun _ : Fin 3 ↦ U))ᴴ = M}
      add_mem' := fun hM hN U hU ↦ by simp only [Matrix.mul_add, Matrix.add_mul, hM U hU, hN U hU]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun _ _ hM U hU ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, hM U hU] }
  let S_perm := Submodule.span ℂ (Set.range (tensorPermMatrix (ι → ZMod 2) 3))
  have hle : S_perm ≤ Comm := by
    rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩ U hU; rw [cliffordFinset_def] at hU
    exact unitary_piKronecker_conj_tensorPermMatrix 3 (mem_unitaryGroup_of_mem_subgroupFinset hU) σ
  let orbitSum : Fin 6 → Matrix (Fin 3 → (ι → ZMod 2)) (Fin 3 → (ι → ZMod 2)) ℂ := fun m ↦
    ∑ p ∈ Finset.univ.filter (fun p : SymVec ι × SymVec ι ↦ orbitIdx p = m), normTriple p.1 p.2
  have hdecomp : ∀ M ∈ Comm, ∃ c : Fin 6 → ℂ, M = ∑ m : Fin 6, c m • orbitSum m := by
    intro M hM
    have hM_sum : M = ∑ p : SymVec ι × SymVec ι, tripleCoeff M p.1 p.2 • normTriple p.1 p.2 := by
      conv_lhs => rw [matrix_eq_sum_pauliTriple M]
      rw [Finset.smul_sum, show ∑ T : Fin 3 → SymVec ι,
            ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ)⁻¹ • ((pauliTriple T * M).trace • pauliTriple T) =
          ∑ T ∈ Finset.univ.filter (fun T : Fin 3 → SymVec ι ↦ T 0 + T 1 + T 2 = 0),
            ((2 ^ (3 * Fintype.card ι) : ℕ) : ℂ)⁻¹ • ((pauliTriple T * M).trace • pauliTriple T) by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT ↦ ?_
        rw [trace_pauliTriple_eq_zero_of_sum_ne_zero hM (by simpa using hT)]; simp]
      refine (Finset.sum_bij (fun (p : SymVec ι × SymVec ι) _ ↦ ![p.1, p.2, p.1 + p.2])
        (fun p _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          ext k <;> simp [zmod2_add_self])
        (fun p q _ _ heq ↦ Prod.ext (congrFun heq 0) (congrFun heq 1))
        (fun T hT ↦ ⟨(T 0, T 1), Finset.mem_univ _, by
          have h0 : T 0 + T 1 + T 2 = 0 := (Finset.mem_filter.mp hT).2
          have hT2 : T 2 = T 0 + T 1 := by
            calc T 2 = (T 0 + T 1 + (T 0 + T 1)) + T 2 := by
                  rw [show T 0 + T 1 + (T 0 + T 1) = 0 by ext k <;> simp [zmod2_add_self], zero_add]
              _ = T 0 + T 1 := by rw [add_assoc, h0, add_zero]
          funext r; fin_cases r <;> simp [hT2]⟩)
        (fun p _ ↦ by
          dsimp [tripleCoeff, normTriple]; rw [smul_smul, smul_smul]; congr 1
          field_simp [hermMulPhase_ne_zero p.1 p.2])).symm
    let c : Fin 6 → ℂ := fun m ↦
      if h : ∃ p : SymVec ι × SymVec ι, orbitIdx p = m then tripleCoeff M h.choose.1 h.choose.2
      else 0
    refine ⟨c, ?_⟩
    rw [hM_sum, ← Finset.sum_fiberwise_of_maps_to (g := orbitIdx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : orbitIdx p = m := (Finset.mem_filter.mp hp).2
    have hex : ∃ q : SymVec ι × SymVec ι, orbitIdx q = m := ⟨p, hpm⟩
    simp only [c, hex, ↓reduceDIte]
    rw [tripleCoeff_eq_of_cliffordPairRel hM
      (cliffordPairRel_of_orbitIdx_eq (hex.choose_spec.trans hpm.symm))]
  have heq : S_perm = Comm := by
    refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
    by_cases hc1 : Fintype.card ι = 1
    · have hcomm_le : Comm ≤
          Submodule.span ℂ (Set.range fun m : {m : Fin 6 // m ≠ 4} ↦ orbitSum m.val) := by
        intro M hM; obtain ⟨c, rfl⟩ := hdecomp M hM
        have h4 : orbitSum 4 = 0 := by
          dsimp [orbitSum]; rw [Finset.filter_eq_empty_iff.mpr fun p _ ↦
            orbitIdx_ne_four_of_card_le_one (by omega) p, Finset.sum_empty]
        refine Submodule.sum_mem _ fun m _ ↦ ?_
        by_cases hm : m = 4
        · subst hm; simp [h4]
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
      exact ((Submodule.finrank_mono hcomm_le).trans ((finrank_span_le_card _).trans
        (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by decide)))).trans
        (finrank_span_tensorPermMatrix_three_ge_five (by
          rw [Fintype.card_fun, ZMod.card, hc1]; norm_num))
    · have hcomm_le : Comm ≤ Submodule.span ℂ (Set.range orbitSum) := fun M hM ↦ by
        obtain ⟨c, rfl⟩ := hdecomp M hM
        exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      exact ((Submodule.finrank_mono hcomm_le).trans ((finrank_span_le_card _).trans
        (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))).trans
        (finrank_span_tensorPermMatrix_three_ge_six (by
          rw [Fintype.card_fun, ZMod.card]
          exact (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
  change A ∈ S_perm; rw [heq]; exact hA

end WebbZhu

/-- **Webb--Zhu theorem:** for every finite qubit index set `ι`, the finite multi-qubit Clifford
ensemble `Matrix.cliffordFinset ι` is a unitary `3`-design. -/
theorem isUnitaryDesign_three_cliffordFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsUnitaryDesign 3 (cliffordFinset ι) := by
  refine isUnitaryDesign_of_empiricalTensorTwirl_mem_span 3
    (by rw [cliffordFinset_def]; exact subgroupFinset_nonempty _ cliffordGroup_finite)
    (fun V hV ↦ by
      rw [cliffordFinset_def] at hV; exact mem_unitaryGroup_of_mem_subgroupFinset hV)
    fun X ↦ commutant_clifford_three_le_span_tensorPermMatrix fun U hU ↦ ?_
  rw [cliffordFinset_def] at hU; obtain ⟨W, hW, rfl⟩ := (mem_subgroupFinset _ _ U).mp hU
  rw [empiricalTensorTwirl_def, cliffordFinset_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]; congr 1
  refine Finset.sum_bij (fun V _ ↦ W.val * V)
    (fun V hV ↦ by
      obtain ⟨V', hV', rfl⟩ := (mem_subgroupFinset _ _ V).mp hV
      exact (mem_subgroupFinset _ _ _).mpr ⟨W * V', mul_mem hW hV', rfl⟩)
    (fun V₁ _ V₂ _ heq ↦ by
      have hW1 : W.valᴴ * W.val = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp W.property
      calc V₁ = W.valᴴ * (W.val * V₁) := by rw [← Matrix.mul_assoc, hW1, Matrix.one_mul]
        _ = V₂ := by rw [heq, ← Matrix.mul_assoc, hW1, Matrix.one_mul])
    (fun V hV ↦ by
      obtain ⟨V', hV', rfl⟩ := (mem_subgroupFinset _ _ V).mp hV
      refine ⟨(W⁻¹ * V').val,
        (mem_subgroupFinset _ _ _).mpr ⟨W⁻¹ * V', mul_mem (inv_mem hW) hV', rfl⟩, ?_⟩
      change W.val * ((W⁻¹).val * V'.val) = V'.val
      rw [← Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
        Matrix.one_mul])
    (fun V _ ↦ by
      simp only [← piKronecker_mul, piKronecker_conjTranspose, conjTranspose_mul, Matrix.mul_assoc])

end Matrix
