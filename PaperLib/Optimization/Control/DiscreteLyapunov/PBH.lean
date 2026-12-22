module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Complex.Norm

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Real Popov–Belevitch–Hautus Spectral Criterion for Discrete-Time Detectability

This module establishes the real Popov–Belevitch–Hautus (PBH) spectral criterion characterizing
`Matrix.IsDetectable` for discrete-time linear pairs `(A, C)` over $\mathbb{R}$, together with
matrix permutation and similarity Schur-stability permanence lemmas and concrete `Fin 2` witnesses:

1. **Schur stability under permutation and similarity**:
   `Matrix.isSchurStable_submatrix_equiv` and `Matrix.isSchurStable_conj_of_isUnit`.
2. **Real PBH criterion for `Matrix.IsDetectable`**:
   `Matrix.isDetectable_iff_pbh` shows that `(A, C)` is detectable if and only if no nonzero
   complex eigenvector of `A` with eigenvalue `|z| ≥ 1` lies in the kernel of `C`, proved via
   Kalman's observable canonical decomposition (`exists_kalman_observable_decomposition`),
   `Matrix.isSchurStable_fromBlocks_zero₂₁`, and `Matrix.IsObservable.isDetectable`.
3. **`Fin 2` PBH detectability witnesses**:
   concrete positive and negative `Fin 2` witnesses exercising the unstable eigenvector kernel test.

## Main declarations

- `Matrix.isSchurStable_submatrix_equiv`: Schur stability is invariant under index-type
  relabeling.
- `Matrix.isSchurStable_conj_of_isUnit`: Schur stability is invariant under invertible similarity.
- `Matrix.isDetectable_iff_pbh`: real Popov–Belevitch–Hautus criterion for `Matrix.IsDetectable`.
- `Matrix.exists_isDetectable_unstable_pbh_fin_two`,
  `Matrix.exists_not_isDetectable_pbh_fin_two`: concrete `Fin 2` PBH detectability witnesses.

## References

* He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, et al., *Identifiability
  Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*,
  arXiv:2209.07104 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Matrix

/-! ### 1. Schur stability permanence under relabeling and similarity -/

section SchurStabilityPermanence

/-- Schur stability is preserved under symmetric index-type equivalence `A.submatrix e e`. -/
theorem isSchurStable_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) : (A.submatrix e e).IsSchurStable := by
  rw [isSchurStable_iff] at hA ⊢
  have hpow : ∀ k : ℕ, (A.submatrix e e) ^ k = (A ^ k).submatrix e e := fun k ↦ by
    induction k with
    | zero => simp [submatrix_one_equiv]
    | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]
  simp_rw [hpow]
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M.submatrix e e) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp (continuous_apply (e i))
  have h0 : (0 : Matrix n n ℝ).submatrix e e = 0 := rfl
  exact h0 ▸ (hcont.tendsto 0).comp hA

/-- Schur stability is invariant under conjugation by an invertible matrix `P`. -/
theorem isSchurStable_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} (hP : IsUnit P.det) (hA : (P * A * P⁻¹).IsSchurStable) :
    A.IsSchurStable := by
  rw [isSchurStable_iff] at hA ⊢
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hpow : ∀ k : ℕ, A ^ k = P⁻¹ * (P * A * P⁻¹) ^ k * P := fun k ↦ by
    induction k with
    | zero => simp [hPinvP]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc P⁻¹ * (P * A * P⁻¹) ^ k * P * A
          = P⁻¹ * (P * A * P⁻¹) ^ k * (P * A * (P⁻¹ * P)) := by
              rw [hPinvP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P⁻¹ * ((P * A * P⁻¹) ^ k * (P * A * P⁻¹)) * P := by
              simp only [Matrix.mul_assoc]
  simp_rw [hpow]
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ P⁻¹ * M * P) := by fun_prop
  simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using (hcont.tendsto 0).comp hA

end SchurStabilityPermanence

/-! ### 2. Real Popov–Belevitch–Hautus criterion for `Matrix.IsDetectable` -/

section PBHDetectability

private lemma fromBlocks_zero₂₁_pow_mulVec {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [CommRing R] (M₁ : Matrix m₁ m₁ R) (M₂ : Matrix m₁ m₂ R)
    (M₃ : Matrix m₂ m₂ R) (k : ℕ) (w : m₁ ⊕ m₂ → R) :
    ∀ j : m₂, ((fromBlocks M₁ M₂ 0 M₃) ^ k *ᵥ w) (Sum.inr j) =
      ((M₃ ^ k) *ᵥ (w ∘ Sum.inr)) j := by
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    rw [pow_succ', ← mulVec_mulVec, fromBlocks_mulVec, pow_succ', ← mulVec_mulVec]
    simp only [Sum.elim_inr, zero_mulVec, zero_add]
    congr 1
    ext l
    exact ih l

private lemma fromBlocks_zero₂₁_pow_mulVec_inl {m₁ m₂ R : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [CommRing R] (M₁ : Matrix m₁ m₁ R) (M₂ : Matrix m₁ m₂ R)
    (M₃ : Matrix m₂ m₂ R) (k : ℕ) (x₁ : m₁ → R) :
    (fromBlocks M₁ M₂ 0 M₃) ^ k *ᵥ Sum.elim x₁ 0 = Sum.elim ((M₁ ^ k) *ᵥ x₁) 0 := by
  induction k with
  | zero => ext (i | j) <;> simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, fromBlocks_mulVec]
    ext (i | j)
    · simp [pow_succ', ← mulVec_mulVec]
    · simp

private lemma isDetectable_of_pbh_fin {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {C : Matrix (Fin k) (Fin m) ℝ}
    (hpbh : ∀ (z : ℂ) (v : Fin m → ℂ), 1 ≤ ‖z‖ →
      (A.map Complex.ofRealHom) *ᵥ v = z • v → (C.map Complex.ofRealHom) *ᵥ v = 0 → v = 0) :
    IsDetectable A C := by
  set r := observabilityRank A C
  have hr : r ≤ m := by simpa [r] using observabilityRank_le A C
  let e : Fin (m - r) ⊕ Fin r ≃ Fin m := kalmanBlockEquiv hr
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hA_blk, hC_blk⟩ := exists_kalman_observable_decomposition A C
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  let Ablk : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) ℝ := fromBlocks M₁ M₂ 0 M₃
  let Cblk : Matrix (Fin k) (Fin (m - r) ⊕ Fin r) ℝ := fromCols 0 G₁
  have hA_eq : P * A * P⁻¹ = Ablk.submatrix e.symm e.symm := by
    have h := congrArg (fun M ↦ M.submatrix e.symm e.symm) hA_blk
    simpa [Ablk, e, submatrix_submatrix] using h
  have hC_eq : C * P⁻¹ = Cblk.submatrix id e.symm := by
    have h := congrArg (fun M ↦ M.submatrix id e.symm) hC_blk
    simpa [Cblk, e, submatrix_submatrix] using h
  have hA_conj : ∀ (t : ℕ) (w : Fin (m - r) ⊕ Fin r → ℝ),
      (A ^ t) *ᵥ (P⁻¹ *ᵥ (w ∘ e.symm)) = P⁻¹ *ᵥ ((Ablk ^ t *ᵥ w) ∘ e.symm) := by
    intro t
    induction t with
    | zero => intro w; simp
    | succ t ih =>
      intro w
      rw [pow_succ', ← mulVec_mulVec, ih, pow_succ', ← mulVec_mulVec]
      have hstep : A * P⁻¹ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by
        calc A * P⁻¹ = P⁻¹ * (P * A * P⁻¹) := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
          _ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by rw [hA_eq]
      rw [mulVec_mulVec, hstep, ← mulVec_mulVec]
      congr 1
      ext i
      simp only [Function.comp_apply, mulVec, dotProduct, submatrix_apply]
      exact Equiv.sum_comp e.symm (fun x ↦ Ablk (e.symm i) x * (Ablk ^ t *ᵥ w) x)
  have hC_conj : ∀ w : Fin (m - r) ⊕ Fin r → ℝ,
      C *ᵥ (P⁻¹ *ᵥ (w ∘ e.symm)) = Cblk *ᵥ w := fun w ↦ by
    rw [mulVec_mulVec, hC_eq]
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun x ↦ Cblk i x * w x)
  have hobs₃ : IsObservable M₃ G₁ := by
    let φ : (Fin (m - r) ⊕ Fin r → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun w ↦ P⁻¹ *ᵥ (w ∘ e.symm)
        invFun := fun v ↦ (P *ᵥ v) ∘ e
        map_add' := fun w₁ w₂ ↦ by
          change P⁻¹ *ᵥ ((w₁ ∘ e.symm) + (w₂ ∘ e.symm)) = _
          exact mulVec_add P⁻¹ _ _
        map_smul' := fun c w ↦ by
          change P⁻¹ *ᵥ (c • (w ∘ e.symm)) = _
          rw [mulVec_smul]; rfl
        left_inv := fun w ↦ by
          ext x
          simp only [Function.comp_apply, mulVec_mulVec, hPPinv, one_mulVec, Equiv.symm_apply_apply]
        right_inv := fun v ↦ by
          have : (fun i ↦ (P *ᵥ v) (e (e.symm i))) = P *ᵥ v := funext fun i ↦ by simp
          change P⁻¹ *ᵥ (fun i ↦ (P *ᵥ v) (e (e.symm i))) = v
          rw [this, mulVec_mulVec, hPinvP, one_mulVec] }
    have hmapU : (unobservableSubmodule Ablk Cblk).map φ.toLinearMap =
        unobservableSubmodule A C := by
      ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_unobservableSubmodule_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩ t
        rw [← mulVec_mulVec, show φ w = P⁻¹ *ᵥ (w ∘ e.symm) from rfl, hA_conj, hC_conj,
          mulVec_mulVec]
        exact hw t
      · intro hv
        refine ⟨φ.symm v, fun t ↦ ?_, φ.apply_symm_apply v⟩
        have hstep := hv t
        rw [← mulVec_mulVec, ← φ.apply_symm_apply v,
          show φ (φ.symm v) = P⁻¹ *ᵥ ((φ.symm v) ∘ e.symm) from rfl, hA_conj, hC_conj,
          mulVec_mulVec] at hstep
        exact hstep
    have hfinUblk : Module.finrank ℝ (unobservableSubmodule Ablk Cblk) = m - r := by
      rw [← φ.finrank_map_eq, hmapU]
      simpa [r] using finrank_unobservableSubmodule_eq_sub A C
    let U₁ : Submodule ℝ (Fin (m - r) ⊕ Fin r → ℝ) :=
      { carrier := {w | ∀ j : Fin r, w (Sum.inr j) = 0}
        add_mem' := fun ha hb j ↦ by simp [ha j, hb j]
        zero_mem' := fun _ ↦ rfl
        smul_mem' := fun c _ ha j ↦ by simp [ha j] }
    have hU₁_le : U₁ ≤ unobservableSubmodule Ablk Cblk := by
      intro w hw
      have hw_eq : w = Sum.elim (w ∘ Sum.inl) 0 := by
        ext (i | j)
        · rfl
        · exact hw j
      rw [mem_unobservableSubmodule_iff]
      intro t
      rw [← mulVec_mulVec, hw_eq, fromBlocks_zero₂₁_pow_mulVec_inl]
      ext i
      simp [Cblk, fromCols_mulVec]
    let eU₁ : (Fin (m - r) → ℝ) ≃ₗ[ℝ] U₁ :=
      { toFun := fun x ↦ ⟨Sum.elim x 0, fun _ ↦ rfl⟩
        invFun := fun w ↦ w.val ∘ Sum.inl
        map_add' := fun x y ↦ Subtype.ext (by ext (i | j) <;> simp)
        map_smul' := fun c x ↦ Subtype.ext (by ext (i | j) <;> simp)
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ Subtype.ext (by ext (i | j) <;> [rfl; exact (w.property j).symm]) }
    have hfinU₁ : Module.finrank ℝ U₁ = m - r := by
      rw [← eU₁.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hU₁_eq : U₁ = unobservableSubmodule Ablk Cblk :=
      Submodule.eq_of_le_of_finrank_eq hU₁_le (hfinU₁.trans hfinUblk.symm)
    rw [isObservable_iff_forall_eq_zero]
    intro x₃ hx₃
    have hmem : Sum.elim (0 : Fin (m - r) → ℝ) x₃ ∈ unobservableSubmodule Ablk Cblk := by
      rw [mem_unobservableSubmodule_iff]
      intro t
      rw [← mulVec_mulVec]
      ext i
      have hsub := fromBlocks_zero₂₁_pow_mulVec M₁ M₂ M₃ t (Sum.elim 0 x₃)
      have hCeq : (Cblk *ᵥ (Ablk ^ t *ᵥ Sum.elim 0 x₃)) i = (G₁ *ᵥ ((M₃ ^ t) *ᵥ x₃)) i := by
        simp only [Cblk, fromCols_mulVec, zero_mulVec, zero_add]
        congr 1
        ext j
        exact hsub j
      rw [hCeq, mulVec_mulVec]
      exact congrFun (hx₃ t) i
    rw [← hU₁_eq] at hmem
    ext j
    exact hmem j
  obtain ⟨L₃, hL₃⟩ := isDetectable_iff.mp hobs₃.isDetectable
  have hM₁_stab : M₁.IsSchurStable := by
    rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v₁, hv₁_ne, hM₁v⟩ := hμ
    let v_blk : Fin (m - r) ⊕ Fin r → ℂ := Sum.elim v₁ 0
    let v : Fin m → ℂ := (P⁻¹.map Complex.ofRealHom) *ᵥ (v_blk ∘ e.symm)
    have hPinvℂ_det : IsUnit (P⁻¹.map Complex.ofRealHom).det := by
      have hdet : (P⁻¹.map Complex.ofRealHom).det = Complex.ofRealHom P⁻¹.det :=
        (Complex.ofRealHom.map_det P⁻¹).symm
      rw [hdet]
      exact (isUnit_det_of_left_inverse hPPinv).map Complex.ofRealHom
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv_blk0 : v_blk ∘ e.symm = 0 :=
        Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hPinvℂ_det)
          (hv0.trans (mulVec_zero _).symm)
      apply hv₁_ne
      ext i
      have := congrFun hv_blk0 (e (Sum.inl i))
      simpa [v_blk] using this
    have hAblkℂ : (A.map Complex.ofRealHom) * (P⁻¹.map Complex.ofRealHom) =
        (P⁻¹.map Complex.ofRealHom) * ((Ablk.submatrix e.symm e.symm).map Complex.ofRealHom) := by
      have hreal : A * P⁻¹ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by
        calc A * P⁻¹ = P⁻¹ * (P * A * P⁻¹) := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
          _ = P⁻¹ * (Ablk.submatrix e.symm e.symm) := by rw [hA_eq]
      ext i j
      have hij := congrArg Complex.ofRealHom (congrFun (congrFun hreal i) j)
      simpa [Matrix.mul_apply] using hij
    have hAv : (A.map Complex.ofRealHom) *ᵥ v = μ • v := by
      dsimp only [v]
      rw [mulVec_mulVec, hAblkℂ, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext i
      have hstep : ((Ablk.submatrix e.symm e.symm).map Complex.ofRealHom *ᵥ (v_blk ∘ e.symm)) i =
          ((Ablk.map Complex.ofRealHom) *ᵥ v_blk) (e.symm i) := by
        simp only [mulVec, dotProduct, map_apply, submatrix_apply, Function.comp_apply]
        exact Equiv.sum_comp e.symm (fun x ↦ Complex.ofRealHom (Ablk (e.symm i) x) * v_blk x)
      rw [hstep]
      have hAblk_v : (Ablk.map Complex.ofRealHom) *ᵥ v_blk = μ • v_blk := by
        have hmap : Ablk.map Complex.ofRealHom =
            fromBlocks (M₁.map Complex.ofRealHom) (M₂.map Complex.ofRealHom) 0
              (M₃.map Complex.ofRealHom) := by
          ext (a | a) (b | b) <;> simp [Ablk]
        rw [hmap]
        ext (a | b)
        · simpa [v_blk, fromBlocks_mulVec] using congrFun hM₁v a
        · simp [v_blk, fromBlocks_mulVec]
      rw [hAblk_v]
      rfl
    have hCv : (C.map Complex.ofRealHom) *ᵥ v = 0 := by
      have hCℂ : (C.map Complex.ofRealHom) * (P⁻¹.map Complex.ofRealHom) =
          (Cblk.submatrix id e.symm).map Complex.ofRealHom := by
        ext i j
        have hij := congrArg Complex.ofRealHom (congrFun (congrFun hC_eq i) j)
        simpa [Matrix.mul_apply] using hij
      dsimp only [v]
      rw [mulVec_mulVec, hCℂ]
      ext i
      have hstep : ((Cblk.submatrix id e.symm).map Complex.ofRealHom *ᵥ (v_blk ∘ e.symm)) i =
          ((Cblk.map Complex.ofRealHom) *ᵥ v_blk) i := by
        simp only [mulVec, dotProduct, map_apply, submatrix_apply, id_eq, Function.comp_apply]
        exact Equiv.sum_comp e.symm (fun x ↦ Complex.ofRealHom (Cblk i x) * v_blk x)
      rw [hstep]
      have hCmap : Cblk.map Complex.ofRealHom = fromCols 0 (G₁.map Complex.ofRealHom) := by
        ext a (b | b) <;> simp [Cblk]
      rw [hCmap]
      simp [v_blk, fromCols_mulVec]
    by_contra! hge
    exact hv_ne (hpbh μ v hge hAv hCv)
  let Lblk : Matrix (Fin (m - r) ⊕ Fin r) (Fin k) ℝ := fromRows 0 L₃
  let L : Matrix (Fin m) (Fin k) ℝ := P⁻¹ * Lblk.submatrix e.symm id
  rw [isDetectable_iff]
  refine ⟨L, ?_⟩
  have hconj : (P * (A - L * C) * P⁻¹).submatrix e e =
      fromBlocks M₁ M₂ 0 (M₃ - L₃ * G₁) := by
    have hPLCP : (P * (L * C) * P⁻¹).submatrix e e = Lblk * Cblk := by
      calc (P * (L * C) * P⁻¹).submatrix e e
          = ((P * P⁻¹) * Lblk.submatrix e.symm id * (C * P⁻¹)).submatrix e e := by
              simp only [L, Matrix.mul_assoc]
        _ = (Lblk.submatrix e.symm id * (C * P⁻¹)).submatrix e e := by
              rw [hPPinv, Matrix.one_mul]
        _ = (Lblk.submatrix e.symm id).submatrix e id * (C * P⁻¹).submatrix id e := by
              ext i j; simp [Matrix.mul_apply]
        _ = Lblk * Cblk := by
              rw [submatrix_submatrix, hC_blk]; simp [Cblk]
    have hsub : (P * (A - L * C) * P⁻¹).submatrix e e =
        (P * A * P⁻¹).submatrix e e - (P * (L * C) * P⁻¹).submatrix e e := by
      ext i j
      simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub, hA_blk, hPLCP]
    ext (i | i) (j | j) <;> simp [Lblk, Cblk, fromRows_mul, Matrix.mul_apply]
  have hblk_stab : (P * (A - L * C) * P⁻¹).IsSchurStable := by
    have h1 := isSchurStable_submatrix_equiv e.symm
      (hconj ▸ (isSchurStable_fromBlocks_zero₂₁ M₁ M₂ (M₃ - L₃ * G₁)).mpr ⟨hM₁_stab, hL₃⟩)
    simpa [submatrix_submatrix] using h1
  exact isSchurStable_conj_of_isUnit hPdet hblk_stab

/-- **Real Popov–Belevitch–Hautus (PBH) criterion for discrete-time detectability**: a real pair
`(A, C)` is detectable if and only if no nonzero complex eigenvector of `A` with eigenvalue
`|z| ≥ 1` lies in the kernel of `C`. -/
theorem isDetectable_iff_pbh {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔
      ∀ (z : ℂ) (v : n → ℂ), 1 ≤ ‖z‖ →
        (A.map Complex.ofRealHom) *ᵥ v = z • v →
        (C.map Complex.ofRealHom) *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hdet z v hz hAv hCv ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
    by_contra hv_ne
    have hALC : ((A - L * C).map Complex.ofRealHom) *ᵥ v = z • v := by
      have hsub : (A - L * C).map Complex.ofRealHom =
          A.map Complex.ofRealHom - L.map Complex.ofRealHom * C.map Complex.ofRealHom := by
        ext i j; simp [Matrix.mul_apply]
      rw [hsub, sub_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, sub_zero]
      exact hAv
    have hlt : ‖z‖ < 1 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hL z
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hALC⟩)
    linarith
  · let eₙ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let eₚ : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
    let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ :=
      A.submatrix eₙ.symm eₙ.symm
    let C' : Matrix (Fin (Fintype.card p)) (Fin (Fintype.card n)) ℝ :=
      C.submatrix eₚ.symm eₙ.symm
    have hpbh' : ∀ (z : ℂ) (v : Fin (Fintype.card n) → ℂ), 1 ≤ ‖z‖ →
        (A'.map Complex.ofRealHom) *ᵥ v = z • v →
        (C'.map Complex.ofRealHom) *ᵥ v = 0 → v = 0 := by
      intro z v hz hAv hCv
      have hA_orig : (A.map Complex.ofRealHom) *ᵥ (v ∘ eₙ) = z • (v ∘ eₙ) := by
        ext i
        have hi := congrFun hAv (eₙ i)
        simp only [A', mulVec, dotProduct, map_apply, submatrix_apply, Equiv.symm_apply_apply,
          Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
        rw [← hi]
        simpa using Equiv.sum_comp eₙ fun x ↦ Complex.ofRealHom (A i (eₙ.symm x)) * v x
      have hC_orig : (C.map Complex.ofRealHom) *ᵥ (v ∘ eₙ) = 0 := by
        ext i
        have hi := congrFun hCv (eₚ i)
        simp only [C', mulVec, dotProduct, map_apply, submatrix_apply, Equiv.symm_apply_apply,
          Pi.zero_apply, Function.comp_apply] at hi ⊢
        rw [← hi]
        simpa using Equiv.sum_comp eₙ fun x ↦ Complex.ofRealHom (C i (eₙ.symm x)) * v x
      have hv0 := hpbh z (v ∘ eₙ) hz hA_orig hC_orig
      ext j
      simpa using congrFun hv0 (eₙ.symm j)
    obtain ⟨L', hL'⟩ := isDetectable_iff.mp (isDetectable_of_pbh_fin hpbh')
    rw [isDetectable_iff]
    refine ⟨L'.submatrix eₙ eₚ, ?_⟩
    have hre : (A' - L' * C').submatrix eₙ eₙ = A - L'.submatrix eₙ eₚ * C := by
      ext i j
      simp only [A', C', Matrix.sub_apply, submatrix_apply, Equiv.symm_apply_apply,
        Matrix.mul_apply]
      congr 1
      exact (Equiv.sum_comp eₚ fun y ↦ L' (eₙ i) y * C (eₚ.symm y) j).symm.trans (by simp)
    rw [← hre]
    exact isSchurStable_submatrix_equiv eₙ hL'

end PBHDetectability

/-! ### 3. Concrete `Fin 2` PBH detectability witnesses -/

section FinTwoWitnesses

/-- Positive `Fin 2` PBH witness: the unstable pair `(diagonal ![2, 1/2], ![1, 0])` has no
unstable eigenvector in `ker C` and is therefore detectable. -/
theorem exists_isDetectable_unstable_pbh_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ A.IsSchurStable ∧ IsDetectable A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 2]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hA_unstab : ¬ A.IsSchurStable := by
    rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    push Not
    refine ⟨2, ?_, by norm_num⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Pi.single 0 1, fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : IsDetectable A C := by
    rw [isDetectable_iff_pbh]
    intro z v hz hAv hCv
    have hv0 : v 0 = 0 := by simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hCv 0
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hAv 1
      simp only [A, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply_eq,
        map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul, hv0,
        mul_zero, zero_add] at h1
      have hdiag : (diagonal ![2, (1 / 2 : ℝ)] 1 1 : ℝ) = 1 / 2 := by simp
      have h1' : ((1 / 2 : ℝ) : ℂ) * v 1 = z * v 1 := by simpa using h1
      have hne : z - ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun heq ↦ by
        have hzn : ‖z‖ = 1 / 2 := by
          have : z = ((1 / 2 : ℝ) : ℂ) := sub_eq_zero.mp heq
          rw [this, Complex.norm_real]
          norm_num
        linarith
      exact (mul_eq_zero.mp (by linear_combination -h1')).resolve_left hne
    ext i; fin_cases i <;> [exact hv0; exact hv1]
  exact ⟨A, C, hA_unstab, hdet⟩

/-- Negative `Fin 2` PBH witness: `(diagonal ![2, 0], ![0, 1])` has an unstable eigenvector
`Pi.single 0 1` at `z = 2` in `ker C`, refuting `IsDetectable`. -/
theorem exists_not_isDetectable_pbh_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ), ¬ IsDetectable A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  refine ⟨A, C, fun hdet ↦ ?_⟩
  have hv0 := (isDetectable_iff_pbh.mp hdet) 2 (Pi.single 0 1) (by norm_num)
    (by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i; simp [C, mulVec, dotProduct])
  simpa using congrFun hv0 0

end FinTwoWitnesses

end Matrix
