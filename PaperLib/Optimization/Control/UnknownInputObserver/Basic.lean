module

public import PaperLib.Optimization.Control.UnknownInputObserver.GillijnsDeMoor
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.MulVec.IntegralRecovery
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Popov–Belevitch–Hautus Detectability Criteria and Unknown-Input Observer Foundations

Popov–Belevitch–Hautus (PBH) spectral criteria for discrete-time detectability and
stabilizability, deterministic unknown-input observer models, strong detectability notions,
rank-matching Rouché–Capelli decoupling, and Rosenbrock system-matrix rank characterizations
under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.unknownInputState`, `PaperLib.Matrix.unknownInputOutput`,
  `PaperLib.Matrix.uioState`, `PaperLib.Matrix.uioEst`,
  `PaperLib.Matrix.IsStrongObserver`, `PaperLib.Matrix.HasStrongObserver`,
  `PaperLib.Matrix.IsDarouachObserver`, `PaperLib.Matrix.IsFilterStronglyDetectable`,
  `PaperLib.Matrix.IsTrajectoryStronglyDetectable`, `PaperLib.Matrix.rankMatchingMatrix`,
  `PaperLib.Matrix.rosenbrockPencil`.

## Main results

- `PaperLib.Matrix.isSchurStable_mul_comm_iff`, `PaperLib.Matrix.isDetectable_real_iff_pbh`,
  `PaperLib.Matrix.isStabilizable_real_iff_pbh`.
- `PaperLib.Matrix.unknownInputState_sub_uioEst_succ_of_isDarouachObserver`,
  `PaperLib.Matrix.IsDarouachObserver.isStrongObserver`.
- `PaperLib.Matrix.rank_rankMatchingMatrix_le`,
  `PaperLib.Matrix.rank_rankMatchingMatrix_eq_iff_ker`,
  `PaperLib.Matrix.ker_rankMatching_iff_exists_decoupling`,
  `PaperLib.Matrix.rank_rankMatchingMatrix_eq_iff_exists_decoupling`,
  `PaperLib.Matrix.rank_fromRows_eq_card_of_rank_eq_card`,
  `PaperLib.Matrix.rank_rankMatchingMatrix_of_rank_eq_card`,
  `PaperLib.Matrix.rank_rosenbrockPencil_le`, `PaperLib.Matrix.rank_rosenbrockPencil_eq_iff`,
  `PaperLib.Matrix.isDetectable_of_forall_norm_ge_one_rosenbrockPencil_rank`.

## References

- M. L. J. Hautus, *Strong detectability and observers*, Linear Algebra and its Applications
  50:353–368 (1983), DOI `10.1016/0024-3795(83)90061-7`.
- M. L. J. Hautus and L. M. Silverman, *System structure and singular control*, Linear Algebra and
  its Applications 50:369–402 (1983), DOI `10.1016/0024-3795(83)90062-9`.
- T. Kailath, *Linear Systems*, Prentice-Hall (1980).
* He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Wei Xing Zheng, *The Noise
  Covariances of Linear Gaussian Systems with Unknown Inputs Are Not Uniquely Identifiable Using
  Autocovariance Least-squares*, arXiv:2202.04963 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Popov–Belevitch–Hautus spectral criteria for detectability and stabilizability -/

section PBHDetectable

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_sub {m n : Type*} (X Y : Matrix m n ℝ) :
    (X - Y).map Complex.ofRealHom = X.map Complex.ofRealHom - Y.map Complex.ofRealHom := by
  ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofRealHom = 1 := by ext i j; simp [Matrix.one_apply]

private lemma isSchurStable_of_charpoly_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    (h : (A.map Complex.ofRealHom).charpoly = (B.map Complex.ofRealHom).charpoly) :
    A.IsSchurStable ↔ B.IsSchurStable := by
  have hspec : spectrum ℂ (A.map Complex.ofRealHom) = spectrum ℂ (B.map Complex.ofRealHom) := by
    ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
  simp only [isSchurStable_iff_forall_mem_spectrum_norm_lt_one, hspec]

/-- **Commutativity of Schur stability for square matrix products**: `X * Y` is Schur stable if
and only if `Y * X` is Schur stable. -/
theorem isSchurStable_mul_comm_iff {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ} :
    (X * Y).IsSchurStable ↔ (Y * X).IsSchurStable :=
  isSchurStable_of_charpoly_eq <| by rw [map_ofReal_mul, map_ofReal_mul, Matrix.charpoly_mul_comm]

private lemma isSchurStable_reindex_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) {A : Matrix n n ℝ} :
    (reindex e e A).IsSchurStable ↔ A.IsSchurStable :=
  isSchurStable_of_charpoly_eq <| by
    change (reindex e e (A.map Complex.ofRealHom)).charpoly = _; exact Matrix.charpoly_reindex e _

private lemma isSchurStable_conj_units_iff {n : Type*} [Fintype n] [DecidableEq n]
    (u : (Matrix n n ℝ)ˣ) {A : Matrix n n ℝ} :
    (u.val * A * u⁻¹.val).IsSchurStable ↔ A.IsSchurStable :=
  isSchurStable_of_charpoly_eq <| by
    rw [map_ofReal_mul, map_ofReal_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      ← map_ofReal_mul, Units.inv_mul, map_ofReal_one, Matrix.one_mul]

private lemma isSchurStable_fromBlocks_zero₂₁_iff {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (M₁₁ : Matrix n₁ n₁ ℝ) (M₁₂ : Matrix n₁ n₂ ℝ) (M₂₂ : Matrix n₂ n₂ ℝ) :
    (fromBlocks M₁₁ M₁₂ 0 M₂₂).IsSchurStable ↔ M₁₁.IsSchurStable ∧ M₂₂.IsSchurStable := by
  have hmap : (fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofRealHom =
      fromBlocks (M₁₁.map Complex.ofRealHom) (M₁₂.map Complex.ofRealHom)
        0 (M₂₂.map Complex.ofRealHom) := by ext (i | i) (j | j) <;> simp
  have hspec : spectrum ℂ ((fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofRealHom) =
      spectrum ℂ (M₁₁.map Complex.ofRealHom) ∪ spectrum ℂ (M₂₂.map Complex.ofRealHom) := by
    ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hmap,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero,
      Set.mem_union]
  simp only [isSchurStable_iff_forall_mem_spectrum_norm_lt_one, hspec, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ h μ (Or.inl hμ), fun μ hμ ↦ h μ (Or.inr hμ)⟩,
    fun ⟨h₁, h₂⟩ μ hμ ↦ hμ.elim (h₁ μ) (h₂ μ)⟩

private lemma isDetectable_reindex_of_fin {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (en : n ≃ Fin (Fintype.card n)) (ep : p ≃ Fin (Fintype.card p))
    {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (h : IsDetectable (A.submatrix en.symm en.symm) (C.submatrix ep.symm en.symm)) :
    IsDetectable A C := by
  obtain ⟨L, hL⟩ := isDetectable_iff.mp h; refine isDetectable_iff.mpr ⟨L.submatrix en ep, ?_⟩
  have hsub : L.submatrix en ep * C = (L * C.submatrix ep.symm en.symm).submatrix en en := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_apply_apply]
    simpa using (ep.sum_comp fun k ↦ L (en i) k * C (ep.symm k) j)
  have hdiff : A - L.submatrix en ep * C = reindex en.symm en.symm
      (A.submatrix en.symm en.symm - L * C.submatrix ep.symm en.symm) := by ext i j; simp [hsub]
  rwa [hdiff, isSchurStable_reindex_iff]

private lemma pbh_detectable_fin_of_general {n p : Type*} [Fintype n] [Fintype p]
    (en : n ≃ Fin (Fintype.card n)) (ep : p ≃ Fin (Fintype.card p))
    {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hpbh : ∀ (z : ℂ) (v : n → ℂ), 1 ≤ ‖z‖ → v ≠ 0 →
      (A.map Complex.ofRealHom) *ᵥ v = z • v → (C.map Complex.ofRealHom) *ᵥ v ≠ 0) :
    ∀ (z : ℂ) (w : Fin (Fintype.card n) → ℂ), 1 ≤ ‖z‖ → w ≠ 0 →
      ((A.submatrix en.symm en.symm).map Complex.ofRealHom) *ᵥ w = z • w →
      ((C.submatrix ep.symm en.symm).map Complex.ofRealHom) *ᵥ w ≠ 0 := by
  intro z w hz hw hAw hCw; let v : n → ℂ := w ∘ en
  have hv_ne : v ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by simpa [v] using congr_fun h0 (en.symm i))
  have hAv : (A.map Complex.ofRealHom) *ᵥ v = z • v := by
    ext i; have hi := congr_fun hAw (en i)
    have hsum : ((A.map Complex.ofRealHom) *ᵥ v) i =
        (((A.submatrix en.symm en.symm).map Complex.ofRealHom) *ᵥ w) (en i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, v, Function.comp_apply]
      simpa using (en.symm.sum_comp fun j ↦ Complex.ofRealHom (A i j) * w (en j)).symm
    rw [hsum, hi]; rfl
  have hCv : (C.map Complex.ofRealHom) *ᵥ v = 0 := by
    ext k; have hk := congr_fun hCw (ep k)
    have hsum : ((C.map Complex.ofRealHom) *ᵥ v) k =
        (((C.submatrix ep.symm en.symm).map Complex.ofRealHom) *ᵥ w) (ep k) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, v, Function.comp_apply]
      simpa using (en.symm.sum_comp fun j ↦ Complex.ofRealHom (C k j) * w (en j)).symm
    rw [hsum, hk]; rfl
  exact hpbh z v hz hv_ne hAv hCv

private lemma isObservable_kalman_block {m p r : ℕ} (hr : r ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin p) (Fin m) ℝ}
    (hr_eq : observabilityRank M G = r) {P : Matrix (Fin m) (Fin m) ℝ}
    {M₁ : Matrix (Fin (m - r)) (Fin (m - r)) ℝ} {M₂ : Matrix (Fin (m - r)) (Fin r) ℝ}
    {M₃ : Matrix (Fin r) (Fin r) ℝ} {G₁ : Matrix (Fin p) (Fin r) ℝ} (hPdet : IsUnit P.det)
    (hM : (P * M * P⁻¹).submatrix (kalmanBlockEquiv hr) (kalmanBlockEquiv hr) =
      Matrix.fromBlocks M₁ M₂ 0 M₃)
    (hG : (G * P⁻¹).submatrix id (kalmanBlockEquiv hr) = Matrix.fromCols 0 G₁) :
    IsObservable M₃ G₁ := by
  let e := kalmanBlockEquiv hr
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  let P₁ := (P.submatrix e id).toRows₁; let P₂ := (P.submatrix e id).toRows₂
  let Q₁ := (P⁻¹.submatrix id e).toCols₁; let Q₂ := (P⁻¹.submatrix id e).toCols₂
  have hP_rows : P.submatrix e id = Matrix.fromRows P₁ P₂ := (fromRows_toRows _).symm
  have hQ_cols : P⁻¹.submatrix id e = Matrix.fromCols Q₁ Q₂ := (fromCols_toCols _).symm
  have hPQ : Matrix.fromBlocks (P₁ * Q₁) (P₁ * Q₂) (P₂ * Q₁) (P₂ * Q₂) = 1 := by
    rw [← fromRows_mul_fromCols, ← hP_rows, ← hQ_cols]
    calc P.submatrix e id * P⁻¹.submatrix id e = (P * P⁻¹).submatrix e e := by
          ext i j; simp [Matrix.mul_apply]
      _ = 1 := by rw [hPPinv]; exact submatrix_one_equiv e
  have hP₁Q₁ : P₁ * Q₁ = 1 := by
    ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hPQ (Sum.inl i)) (Sum.inl j)
  have hP₂Q₁ : P₂ * Q₁ = 0 := by
    ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hPQ (Sum.inr i)) (Sum.inl j)
  have hP₂Q₂ : P₂ * Q₂ = 1 := by
    ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hPQ (Sum.inr i)) (Sum.inr j)
  have hP₂M : P₂ * M = M₃ * P₂ := by
    have hmul : Matrix.fromRows P₁ P₂ * M =
        Matrix.fromBlocks M₁ M₂ 0 M₃ * Matrix.fromRows P₁ P₂ := by
      rw [← hP_rows, ← hM]
      calc P.submatrix e id * M = (P * M * P⁻¹ * P).submatrix e id := by
            rw [Matrix.mul_assoc (P * M), hPinvP, Matrix.mul_one]; ext i j; simp [Matrix.mul_apply]
        _ = (P * M * P⁻¹).submatrix e e * P.submatrix e id := by rw [submatrix_mul_equiv _ _ _ e]
    rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add] at hmul
    exact congrArg Matrix.toRows₂ hmul
  have hG_eq : G = G₁ * P₂ := by
    have hmul : G = Matrix.fromCols 0 G₁ * Matrix.fromRows P₁ P₂ := by
      rw [← hG, ← hP_rows, submatrix_mul_equiv _ _ _ e, Matrix.mul_assoc, hPinvP, Matrix.mul_one,
        submatrix_id_id]
    simpa [fromCols_mul_fromRows] using hmul
  have hpow : ∀ t : ℕ, G * M ^ t = (G₁ * M₃ ^ t) * P₂ := fun t ↦ by
    induction t with
    | zero => simp [hG_eq]
    | succ t ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hP₂M,
        ← Matrix.mul_assoc, Matrix.mul_assoc G₁ (M₃ ^ t) M₃, ← pow_succ]
  let S₁ := LinearMap.range Q₁.mulVecLin
  let S₂ := Submodule.map Q₂.mulVecLin (unobservableSubmodule M₃ G₁)
  have hS₁_le : S₁ ≤ unobservableSubmodule M G := by
    rintro _ ⟨v₁, rfl⟩; rw [mem_unobservableSubmodule_iff]; intro k
    have h1 : P₂ *ᵥ (Q₁ *ᵥ v₁) = 0 := by rw [mulVec_mulVec, hP₂Q₁, zero_mulVec]
    rw [hpow k, mulVecLin_apply, ← mulVec_mulVec, h1, mulVec_zero]
  have hS₂_le : S₂ ≤ unobservableSubmodule M G := by
    rintro _ ⟨v₃, hv₃, rfl⟩; rw [mem_unobservableSubmodule_iff]; intro k
    have h1 : P₂ *ᵥ (Q₂ *ᵥ v₃) = v₃ := by rw [mulVec_mulVec, hP₂Q₂, one_mulVec]
    rw [hpow k, mulVecLin_apply, ← mulVec_mulVec, h1]
    exact (mem_unobservableSubmodule_iff.mp hv₃) k
  have hinf : S₁ ⊓ S₂ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨v₁, rfl⟩, ⟨v₃, -, hv₃_eq⟩⟩
    have happly := congr_arg (P₂ *ᵥ ·) hv₃_eq
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, hP₂Q₂, hP₂Q₁,
      one_mulVec, zero_mulVec] at happly
    rw [← hv₃_eq, happly, map_zero, Submodule.mem_bot]
  have hQ₁_inj : Function.Injective Q₁.mulVecLin := fun x y hxy ↦ by
    simpa [mulVecLin_apply, mulVec_mulVec, hP₁Q₁] using congr_arg (P₁ *ᵥ ·) hxy
  have hQ₂_inj : Function.Injective Q₂.mulVecLin := fun x y hxy ↦ by
    simpa [mulVecLin_apply, mulVec_mulVec, hP₂Q₂] using congr_arg (P₂ *ᵥ ·) hxy
  have hdim_S₁ : Module.finrank ℝ S₁ = m - r := by
    rw [LinearMap.finrank_range_of_inj hQ₁_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hdim_S₂ : Module.finrank ℝ S₂ = Module.finrank ℝ (unobservableSubmodule M₃ G₁) := by
    let f : unobservableSubmodule M₃ G₁ →ₗ[ℝ] Fin m → ℝ :=
      Q₂.mulVecLin.comp (unobservableSubmodule M₃ G₁).subtype
    have hf_inj : Function.Injective f := hQ₂_inj.comp Subtype.val_injective
    have hrange : LinearMap.range f = S₂ := by ext x; simp [f, S₂, Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj hf_inj]
  have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hinf, finrank_bot, add_zero, hdim_S₁, hdim_S₂] at hsum_dim
  have hmono := Submodule.finrank_mono (sup_le hS₁_le hS₂_le)
  rw [hsum_dim, finrank_unobservableSubmodule_eq_sub M G, Fintype.card_fin, hr_eq] at hmono
  exact isObservable_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

private lemma isDetectable_fin_of_pbh {m p : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin p) (Fin m) ℝ}
    (hpbh : ∀ (z : ℂ) (v : Fin m → ℂ), 1 ≤ ‖z‖ → v ≠ 0 →
      (M.map Complex.ofRealHom) *ᵥ v = z • v → (G.map Complex.ofRealHom) *ᵥ v ≠ 0) :
    IsDetectable M G := by
  let r := observabilityRank M G
  have hr : r ≤ m := by simpa [r] using observabilityRank_le M G
  let e := kalmanBlockEquiv hr
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ := exists_kalman_observable_decomposition M G
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hM₁_schur : M₁.IsSchurStable := by
    rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; intro z hz; by_contra! hge
    obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    let vBlock : Fin (m - r) ⊕ Fin r → ℂ := Sum.elim v₁ 0
    let w : Fin m → ℂ := vBlock ∘ e.symm
    let v : Fin m → ℂ := (P⁻¹.map Complex.ofRealHom) *ᵥ w
    have hw_ne : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₁_ne
      exact fun hw0 ↦ hi₀ (by simpa [w, vBlock] using congr_fun hw0 (e (Sum.inl i₀)))
    have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne <| by
      have hPv : (P.map Complex.ofRealHom) *ᵥ v = w := by
        dsimp only [v]; rw [mulVec_mulVec, ← map_ofReal_mul, hPPinv, map_ofReal_one, one_mulVec]
      rw [hv0, mulVec_zero] at hPv; exact hPv.symm
    have hPMP_w : ((P * M * P⁻¹).map Complex.ofRealHom) *ᵥ w = z • w := by
      ext k; obtain ⟨s, rfl⟩ := e.surjective k
      have hsub : (((P * M * P⁻¹).submatrix e e).map Complex.ofRealHom *ᵥ vBlock) s =
          (((P * M * P⁻¹).map Complex.ofRealHom) *ᵥ w) (e s) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, w,
          Function.comp_apply]
        simpa using (e.sum_comp fun x ↦
          Complex.ofRealHom ((P * M * P⁻¹) (e s) x) * vBlock (e.symm x))
      have hfb : (fromBlocks M₁ M₂ 0 M₃).map Complex.ofRealHom =
          fromBlocks (M₁.map Complex.ofRealHom) (M₂.map Complex.ofRealHom)
            0 (M₃.map Complex.ofRealHom) := by ext (a | a) (b | b) <;> simp
      rw [← hsub, hM, hfb, fromBlocks_mulVec]
      cases s with
      | inl i => have h1 : w (e (Sum.inl i)) = v₁ i := by simp [w, vBlock]
                 simp [vBlock, hv₁_eig, h1]
      | inr j => have h1 : w (e (Sum.inr j)) = 0 := by simp [w, vBlock]
                 simp [vBlock, h1]
    have hMv : (M.map Complex.ofRealHom) *ᵥ v = z • v := by
      have h1 : (M * P⁻¹).map Complex.ofRealHom =
          P⁻¹.map Complex.ofRealHom * (P * M * P⁻¹).map Complex.ofRealHom := by
        rw [← map_ofReal_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
      dsimp only [v]
      rw [mulVec_mulVec, ← map_ofReal_mul, h1, ← mulVec_mulVec, hPMP_w, mulVec_smul]
    have hGv : (G.map Complex.ofRealHom) *ᵥ v = 0 := by
      dsimp only [v]; rw [mulVec_mulVec, ← map_ofReal_mul]; ext l
      have hsub : (((G * P⁻¹).submatrix id e).map Complex.ofRealHom *ᵥ vBlock) l =
          (((G * P⁻¹).map Complex.ofRealHom) *ᵥ w) l := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq, w,
          Function.comp_apply]
        simpa using (e.sum_comp fun x ↦
          Complex.ofRealHom ((G * P⁻¹) l x) * vBlock (e.symm x))
      have hfc : (fromCols (0 : Matrix (Fin p) (Fin (m - r)) ℝ) G₁).map Complex.ofRealHom =
          fromCols 0 (G₁.map Complex.ofRealHom) := by ext a (_ | _) <;> simp
      rw [← hsub, hG, hfc]; simp [vBlock]
    exact hpbh z v hge hv_ne hMv hGv
  obtain ⟨L₃, hL₃⟩ :=
    isDetectable_iff.mp (isObservable_kalman_block hr rfl hPdet hM hG).isDetectable
  let Lblock : Matrix (Fin (m - r) ⊕ Fin r) (Fin p) ℝ := Matrix.fromRows 0 L₃
  let L : Matrix (Fin m) (Fin p) ℝ := P⁻¹ * Lblock.submatrix e.symm id
  refine isDetectable_iff.mpr ⟨L, ?_⟩
  let uP : (Matrix (Fin m) (Fin m) ℝ)ˣ := Matrix.nonsingInvUnit P hPdet
  have huP_val : uP.val = P := rfl; have huP_inv : uP⁻¹.val = P⁻¹ := rfl
  rw [← isSchurStable_conj_units_iff uP, huP_val, huP_inv, ← isSchurStable_reindex_iff e.symm]
  have hconj : reindex e.symm e.symm (P * (M - L * G) * P⁻¹) =
      fromBlocks M₁ M₂ 0 (M₃ - L₃ * G₁) := by
    have hLG : (P * (L * G) * P⁻¹).submatrix e e = Lblock * (G * P⁻¹).submatrix id e := by
      have hPL : P * L = Lblock.submatrix e.symm id := by
        dsimp only [L]; rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
      rw [← Matrix.mul_assoc P L G, hPL, Matrix.mul_assoc]; ext i j; simp [Matrix.mul_apply]
    have hdiff : (P * (M - L * G) * P⁻¹).submatrix e e =
        (P * M * P⁻¹).submatrix e e - (P * (L * G) * P⁻¹).submatrix e e := by
      ext i j; simp [Matrix.mul_sub, Matrix.sub_mul]
    change (P * (M - L * G) * P⁻¹).submatrix e e = _
    rw [hdiff]; change (P * M * P⁻¹).submatrix (kalmanBlockEquiv hr) (kalmanBlockEquiv hr) -
        (P * (L * G) * P⁻¹).submatrix e e = _
    rw [hM, hLG, hG]; dsimp only [Lblock]; rw [fromRows_mul_fromCols]; ext (i | i) (j | j) <;> simp
  rw [hconj, isSchurStable_fromBlocks_zero₂₁_iff]; exact ⟨hM₁_schur, hL₃⟩

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Real Popov–Belevitch–Hautus (PBH) detectability criterion**: `(A, C)` is detectable if and
only if no complex eigenvector of `A` with `1 ≤ ‖z‖` lies in `ker C`. -/
theorem isDetectable_real_iff_pbh [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔ ∀ (z : ℂ) (v : n → ℂ), 1 ≤ ‖z‖ → v ≠ 0 →
      (A.map Complex.ofRealHom) *ᵥ v = z • v → (C.map Complex.ofRealHom) *ᵥ v ≠ 0 := by
  refine ⟨fun ⟨L, hL⟩ z v hz hv hAv hCv ↦ ?_, fun hpbh ↦ ?_⟩
  · have heig : ((A - L * C).map Complex.ofRealHom) *ᵥ v = z • v := by
      rw [map_ofReal_sub, map_ofReal_mul, sub_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, sub_zero,
        hAv]
    exact not_lt_of_ge hz (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hL z
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩))
  · exact isDetectable_reindex_of_fin (Fintype.equivFin n) (Fintype.equivFin p)
      (isDetectable_fin_of_pbh
        (pbh_detectable_fin_of_general (Fintype.equivFin n) (Fintype.equivFin p) hpbh))

/-- **Real Popov–Belevitch–Hautus (PBH) stabilizability criterion**: `(A, B)` is stabilizable if
and only if no complex left eigenvector with `1 ≤ ‖z‖` lies in `ker Bᵀ`. -/
theorem isStabilizable_real_iff_pbh [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔ ∀ (z : ℂ) (v : n → ℂ), 1 ≤ ‖z‖ → v ≠ 0 →
      (Aᵀ.map Complex.ofRealHom) *ᵥ v = z • v → (Bᵀ.map Complex.ofRealHom) *ᵥ v ≠ 0 := by
  rw [isStabilizable_iff_isDetectable_transpose, isDetectable_real_iff_pbh]

end PBHDetectable

/-! ### 2. Deterministic unknown-input system, observers, strong detectability, and pencils -/

section Definitions
section PlantAndObservers
variable {n p q r g : Type*} [Fintype n] [Fintype q]

/-- Deterministic state trajectory $x_{k+1} = A x_k + B d_k$ with initial state `x₀`. -/
def unknownInputState (A : Matrix n n ℝ) (B : Matrix n q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ unknownInputState A B x₀ d k + B *ᵥ d k

/-- Structural `Nat.rec` form of `Matrix.unknownInputState`. -/
theorem unknownInputState_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) :
    unknownInputState A B x₀ d = Nat.rec x₀ fun k xk ↦ A *ᵥ xk + B *ᵥ d k := by
  funext k; induction k with | zero => rfl | succ k ih => simp [unknownInputState, ih]

@[simp, grind =] theorem unknownInputState_zero (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (x₀ : n → ℝ) (d : ℕ → q → ℝ) : unknownInputState A B x₀ d 0 = x₀ := by rfl

@[simp, grind =] theorem unknownInputState_succ (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (x₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) :
    unknownInputState A B x₀ d (k + 1) = A *ᵥ unknownInputState A B x₀ d k + B *ᵥ d k := by rfl

@[simp, grind =] theorem noisyUnknownInputState_zero_noise [Fintype g] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (G : Matrix n g ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) :
    noisyUnknownInputState A B G x₀ d 0 = unknownInputState A B x₀ d := by
  funext k; induction k with | zero => simp | succ k ih => simp [ih]

/-- Deterministic output trajectory $y_k = C x_k + D d_k$ of the unknown-input system. -/
def unknownInputOutput (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) : p → ℝ :=
  C *ᵥ unknownInputState A B x₀ d k + D *ᵥ d k

/-- Definitional unfolding of `Matrix.unknownInputOutput`. -/
theorem unknownInputOutput_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) :
    unknownInputOutput A B C D x₀ d = fun k ↦ C *ᵥ unknownInputState A B x₀ d k + D *ᵥ d k := by rfl

@[simp, grind =] theorem unknownInputOutput_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) :
    unknownInputOutput A B C D x₀ d k = C *ᵥ unknownInputState A B x₀ d k + D *ᵥ d k := by rfl

@[simp, grind =] theorem noisyUnknownInputOutput_zero_noise [Fintype g] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (x₀ : n → ℝ) (d : ℕ → q → ℝ) :
    noisyUnknownInputOutput A B G C D x₀ d 0 0 = unknownInputOutput A B C D x₀ d := by
  funext k; simp

omit [Fintype n] [Fintype q] in
/-- Internal state trajectory $z_{k+1} = N z_k + J y_k$ of a causal linear observer. -/
def uioState [Fintype p] [Fintype r] (N : Matrix r r ℝ) (J : Matrix r p ℝ) (z₀ : r → ℝ)
    (y : ℕ → p → ℝ) : ℕ → r → ℝ
  | 0 => z₀
  | k + 1 => N *ᵥ uioState N J z₀ y k + J *ᵥ y k

omit [Fintype n] [Fintype q] in
/-- Structural `Nat.rec` form of `Matrix.uioState`. -/
theorem uioState_def [Fintype p] [Fintype r] (N : Matrix r r ℝ) (J : Matrix r p ℝ) (z₀ : r → ℝ)
    (y : ℕ → p → ℝ) : uioState N J z₀ y = Nat.rec z₀ fun k zk ↦ N *ᵥ zk + J *ᵥ y k := by
  funext k; induction k with | zero => rfl | succ k ih => simp [uioState, ih]

omit [Fintype n] [Fintype q] in
@[simp, grind =] theorem uioState_zero [Fintype p] [Fintype r] (N : Matrix r r ℝ)
    (J : Matrix r p ℝ) (z₀ : r → ℝ) (y : ℕ → p → ℝ) : uioState N J z₀ y 0 = z₀ := by rfl

omit [Fintype n] [Fintype q] in
@[simp, grind =] theorem uioState_succ [Fintype p] [Fintype r] (N : Matrix r r ℝ)
    (J : Matrix r p ℝ) (z₀ : r → ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    uioState N J z₀ y (k + 1) = N *ᵥ uioState N J z₀ y k + J *ᵥ y k := by rfl

omit [Fintype n] [Fintype q] in
/-- State estimate $\widehat{x}_k = M z_k + E y_k$ of a causal linear unknown-input observer. -/
def uioEst [Fintype p] [Fintype r] (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ)
    (E : Matrix n p ℝ) (z₀ : r → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  M *ᵥ uioState N J z₀ y k + E *ᵥ y k

omit [Fintype n] [Fintype q] in
/-- Definitional unfolding of `Matrix.uioEst`. -/
theorem uioEst_def [Fintype p] [Fintype r] (N : Matrix r r ℝ) (J : Matrix r p ℝ)
    (M : Matrix n r ℝ) (E : Matrix n p ℝ) (z₀ : r → ℝ) (y : ℕ → p → ℝ) :
    uioEst N J M E z₀ y = fun k ↦ M *ᵥ uioState N J z₀ y k + E *ᵥ y k := by rfl

omit [Fintype n] [Fintype q] in
@[simp, grind =] theorem uioEst_apply [Fintype p] [Fintype r] (N : Matrix r r ℝ)
    (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ) (z₀ : r → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : uioEst N J M E z₀ y k = M *ᵥ uioState N J z₀ y k + E *ᵥ y k := by rfl

/-- `(N, J, M, E)` is a **strong observer** for `(A, B, C, D)` if for every `x₀`, `z₀`, and `d`,
the estimation error $x_k - \widehat{x}_k$ converges to `0` as $k \to \infty$. -/
def IsStrongObserver [Fintype p] [Fintype r] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (N : Matrix r r ℝ) (J : Matrix r p ℝ)
    (M : Matrix n r ℝ) (E : Matrix n p ℝ) : Prop :=
  ∀ (x₀ : n → ℝ) (z₀ : r → ℝ) (d : ℕ → q → ℝ),
    Tendsto (fun k ↦ unknownInputState A B x₀ d k -
      uioEst N J M E z₀ (unknownInputOutput A B C D x₀ d) k) atTop (𝓝 0)

/-- Definitional unfolding of `Matrix.IsStrongObserver`. -/
theorem isStrongObserver_def [Fintype p] [Fintype r] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (N : Matrix r r ℝ) (J : Matrix r p ℝ)
    (M : Matrix n r ℝ) (E : Matrix n p ℝ) :
    IsStrongObserver A B C D N J M E = ∀ (x₀ : n → ℝ) (z₀ : r → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦ unknownInputState A B x₀ d k -
        uioEst N J M E z₀ (unknownInputOutput A B C D x₀ d) k) atTop (𝓝 0) := by rfl

@[grind =] theorem isStrongObserver_iff [Fintype p] [Fintype r] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} {N : Matrix r r ℝ}
    {J : Matrix r p ℝ} {M : Matrix n r ℝ} {E : Matrix n p ℝ} :
    IsStrongObserver A B C D N J M E ↔ ∀ (x₀ : n → ℝ) (z₀ : r → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦ unknownInputState A B x₀ d k -
        uioEst N J M E z₀ (unknownInputOutput A B C D x₀ d) k) atTop (𝓝 0) := by rfl

/-- `(A, B, C, D)` **admits a strong observer** if there exists a causal linear observer
`(N, J, M, E)` on `Fin r` satisfying `IsStrongObserver`. -/
def HasStrongObserver [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) : Prop :=
  ∃ (r : ℕ) (N : Matrix (Fin r) (Fin r) ℝ) (J : Matrix (Fin r) p ℝ)
    (M : Matrix n (Fin r) ℝ) (E : Matrix n p ℝ), IsStrongObserver A B C D N J M E

/-- Definitional unfolding of `PaperLib.Matrix.HasStrongObserver`. -/
theorem hasStrongObserver_def [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    HasStrongObserver A B C D = ∃ (r : ℕ) (N : Matrix (Fin r) (Fin r) ℝ) (J : Matrix (Fin r) p ℝ)
      (M : Matrix n (Fin r) ℝ) (E : Matrix n p ℝ), IsStrongObserver A B C D N J M E := by rfl

@[grind =] theorem hasStrongObserver_iff [Fintype p] {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongObserver A B C D ↔ ∃ (r : ℕ) (N : Matrix (Fin r) (Fin r) ℝ) (J : Matrix (Fin r) p ℝ)
      (M : Matrix n (Fin r) ℝ) (E : Matrix n p ℝ), IsStrongObserver A B C D N J M E := by rfl

end PlantAndObservers

section DarouachAndDetectability
variable {n p q : Type*} [Fintype n]

/-- **Full-order Darouach decoupled observer conditions** (`M = 1`): `E * D = 0`,
`(1 - E * C) * B = (J - N * E) * D`, `(1 - E * C) * A - (J - N * E) * C = N`, and
`N.IsSchurStable`. -/
def IsDarouachObserver [DecidableEq n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (N : Matrix n n ℝ) (J E : Matrix n p ℝ) : Prop :=
  E * D = 0 ∧ (1 - E * C) * B = (J - N * E) * D ∧
    (1 - E * C) * A - (J - N * E) * C = N ∧ N.IsSchurStable

/-- Definitional unfolding of `PaperLib.Matrix.IsDarouachObserver`. -/
theorem isDarouachObserver_def [DecidableEq n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (N : Matrix n n ℝ) (J E : Matrix n p ℝ) :
    IsDarouachObserver A B C D N J E = (E * D = 0 ∧ (1 - E * C) * B = (J - N * E) * D ∧
      (1 - E * C) * A - (J - N * E) * C = N ∧ N.IsSchurStable) := by rfl

@[grind =] theorem isDarouachObserver_iff [DecidableEq n] [Fintype p] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} {N : Matrix n n ℝ}
    {J E : Matrix n p ℝ} :
    IsDarouachObserver A B C D N J E ↔ E * D = 0 ∧ (1 - E * C) * B = (J - N * E) * D ∧
      (1 - E * C) * A - (J - N * E) * C = N ∧ N.IsSchurStable := by rfl

/-- **Exact Darouach error decoupling recursion**: $e_{k+1} = N e_k$. -/
theorem unknownInputState_sub_uioEst_succ_of_isDarouachObserver [DecidableEq n] [Fintype p]
    [Fintype q] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix n n ℝ} {J E : Matrix n p ℝ} (hD : IsDarouachObserver A B C D N J E)
    (x₀ z₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) :
    unknownInputState A B x₀ d (k + 1) -
        uioEst N J 1 E z₀ (unknownInputOutput A B C D x₀ d) (k + 1) =
      N *ᵥ (unknownInputState A B x₀ d k -
        uioEst N J 1 E z₀ (unknownInputOutput A B C D x₀ d) k) := by
  obtain ⟨hED, hB, hA, -⟩ := hD
  set x := unknownInputState A B x₀ d; set y := unknownInputOutput A B C D x₀ d
  set z := uioState N J z₀ y
  have hy_succ : E *ᵥ y (k + 1) = (E * C) *ᵥ (A *ᵥ x k + B *ᵥ d k) := by
    change E *ᵥ (C *ᵥ (A *ᵥ x k + B *ᵥ d k) + D *ᵥ d (k + 1)) = _
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hED, zero_mulVec, add_zero]
  have hz_eq : z k + E *ᵥ y k = uioEst N J 1 E z₀ y k := by simp [z]
  have h1 : x (k + 1) - uioEst N J 1 E z₀ y (k + 1) =
      ((1 - E * C) * A - (J - N * E) * C) *ᵥ x k +
        ((1 - E * C) * B - (J - N * E) * D) *ᵥ d k - N *ᵥ (z k + E *ᵥ y k) := by
    change (A *ᵥ x k + B *ᵥ d k) - (1 *ᵥ (N *ᵥ z k + J *ᵥ y k) + E *ᵥ y (k + 1)) = _
    rw [one_mulVec, hy_succ, show y k = C *ᵥ x k + D *ᵥ d k from rfl]
    simp only [mulVec_add, sub_mulVec, Matrix.sub_mul, Matrix.one_mul, mulVec_mulVec,
      Matrix.mul_assoc]; abel
  rw [h1, hA, hB, sub_self, zero_mulVec, add_zero, hz_eq, ← mulVec_sub]

/-- Every full-order Darouach observer `(N, J, 1, E)` is a strong observer. -/
theorem IsDarouachObserver.isStrongObserver [DecidableEq n] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix n n ℝ} {J E : Matrix n p ℝ} (hD : IsDarouachObserver A B C D N J E) :
    IsStrongObserver A B C D N J 1 E := by
  intro x₀ z₀ d
  let e₀ := unknownInputState A B x₀ d 0 - uioEst N J 1 E z₀ (unknownInputOutput A B C D x₀ d) 0
  have hpow : ∀ k : ℕ,
      unknownInputState A B x₀ d k - uioEst N J 1 E z₀ (unknownInputOutput A B C D x₀ d) k =
        (N ^ k) *ᵥ e₀ := fun k ↦ by
    induction k with
    | zero => simp [e₀]
    | succ k ih => rw [unknownInputState_sub_uioEst_succ_of_isDarouachObserver hD x₀ z₀ d k, ih,
        mulVec_mulVec, ← pow_succ']
  have hlim : Tendsto (fun k : ℕ ↦ (N ^ k) *ᵥ e₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mulVec] using
      ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ e₀).tendsto 0).comp
        (isSchurStable_iff.mp hD.2.2.2)
  exact hlim.congr fun k ↦ (hpow k).symm

/-- **Filter strong detectability**: for every bounded sequence `x₀ m` and inputs `d m` whose
outputs vanish on `0 ≤ t ≤ m`, `x_m → 0` as `m → ∞`. -/
def IsFilterStronglyDetectable [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  ∀ (x₀ : ℕ → n → ℝ) (d : ℕ → ℕ → q → ℝ), Bornology.IsBounded (Set.range x₀) →
    (∀ m, ∀ t ≤ m, unknownInputOutput A B C D (x₀ m) (d m) t = 0) →
    Tendsto (fun m ↦ unknownInputState A B (x₀ m) (d m) m) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsFilterStronglyDetectable`. -/
theorem isFilterStronglyDetectable_def [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsFilterStronglyDetectable A B C D = ∀ (x₀ : ℕ → n → ℝ) (d : ℕ → ℕ → q → ℝ),
      Bornology.IsBounded (Set.range x₀) →
      (∀ m, ∀ t ≤ m, unknownInputOutput A B C D (x₀ m) (d m) t = 0) →
      Tendsto (fun m ↦ unknownInputState A B (x₀ m) (d m) m) atTop (𝓝 0) := by rfl

@[grind =] theorem isFilterStronglyDetectable_iff [Fintype q] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsFilterStronglyDetectable A B C D ↔ ∀ (x₀ : ℕ → n → ℝ) (d : ℕ → ℕ → q → ℝ),
      Bornology.IsBounded (Set.range x₀) →
      (∀ m, ∀ t ≤ m, unknownInputOutput A B C D (x₀ m) (d m) t = 0) →
      Tendsto (fun m ↦ unknownInputState A B (x₀ m) (d m) m) atTop (𝓝 0) := by rfl

/-- **Trajectory strong detectability**: every trajectory `(x₀, d)` with `y_k = 0` for all `k`
satisfies `x_k → 0` as `k → ∞`. -/
def IsTrajectoryStronglyDetectable [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  ∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ), (∀ k, unknownInputOutput A B C D x₀ d k = 0) →
    Tendsto (fun k ↦ unknownInputState A B x₀ d k) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsTrajectoryStronglyDetectable`. -/
theorem isTrajectoryStronglyDetectable_def [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsTrajectoryStronglyDetectable A B C D = ∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
      (∀ k, unknownInputOutput A B C D x₀ d k = 0) →
      Tendsto (fun k ↦ unknownInputState A B x₀ d k) atTop (𝓝 0) := by rfl

@[grind =] theorem isTrajectoryStronglyDetectable_iff [Fintype q] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsTrajectoryStronglyDetectable A B C D ↔ ∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
      (∀ k, unknownInputOutput A B C D x₀ d k = 0) →
      Tendsto (fun k ↦ unknownInputState A B x₀ d k) atTop (𝓝 0) := by rfl

/-- Two-step **rank-matching block matrix** `[[C * B, D], [D, 0]]`. -/
def rankMatchingMatrix (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    Matrix (p ⊕ p) (q ⊕ q) ℝ := Matrix.fromBlocks (C * B) D D 0

/-- Definitional unfolding of `Matrix.rankMatchingMatrix`. -/
theorem rankMatchingMatrix_def (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    rankMatchingMatrix B C D = Matrix.fromBlocks (C * B) D D 0 := by rfl

omit [Fintype n] in
/-- Complex **Rosenbrock system pencil** `[[z • 1 - A, -B], [C, D]]` at `z : ℂ`. -/
def rosenbrockPencil [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (z : ℂ) : Matrix (n ⊕ p) (n ⊕ q) ℂ :=
  Matrix.fromBlocks (z • 1 - A.map Complex.ofRealHom) (-(B.map Complex.ofRealHom))
    (C.map Complex.ofRealHom) (D.map Complex.ofRealHom)

omit [Fintype n] in
/-- Definitional unfolding of `Matrix.rosenbrockPencil`. -/
theorem rosenbrockPencil_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) :
    rosenbrockPencil A B C D z =
      Matrix.fromBlocks (z • 1 - A.map Complex.ofRealHom) (-(B.map Complex.ofRealHom))
        (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) := by rfl

end DarouachAndDetectability
end Definitions

/-! ### 3. Rank-matching Rouché–Capelli and Rosenbrock pencil lemmas -/

section RankMatchingAndRosenbrock

private lemma ker_le_ker_iff_exists_mul {K α β γ : Type*} [Field K]
    [Fintype α] [Fintype β] (M : Matrix β α K) (N : Matrix γ α K) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin ↔ ∃ X : Matrix γ β K, X * M = N := by
  classical
  refine ⟨fun hker ↦ ?_, fun ⟨X, hX⟩ v hv ↦ ?_⟩
  · let qMap := Submodule.liftQ (LinearMap.ker M.mulVecLin) N.mulVecLin hker
    let gRange := qMap.comp M.mulVecLin.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _)
    let g : (β → K) →ₗ[K] (γ → K) := gRange.comp L; refine ⟨LinearMap.toMatrix' g, ?_⟩
    have hcomp : ∀ v : α → K, g (M.mulVecLin v) = N.mulVecLin v := fun v ↦ by
      have hLv : L (M.mulVecLin.rangeRestrict v) = M.mulVecLin.rangeRestrict v := by
        simpa [LinearMap.comp_apply] using DFunLike.congr_fun hL (M.mulVecLin.rangeRestrict v)
      have hsymm : M.mulVecLin.quotKerEquivRange.symm (M.mulVecLin.rangeRestrict v) =
          (LinearMap.ker M.mulVecLin).mkQ v :=
        M.mulVecLin.quotKerEquivRange_symm_apply_image v ⟨v, rfl⟩
      change qMap (M.mulVecLin.quotKerEquivRange.symm (L (M.mulVecLin.rangeRestrict v))) = _
      rw [hLv, hsymm]; simp [qMap]
    ext i j; have hij := congr_fun (hcomp (Pi.single j 1)) i
    have hlhs : (LinearMap.toMatrix' g * M) i j = g (M.mulVecLin (Pi.single j 1)) i := by
      have hmv := congr_fun (LinearMap.toMatrix'_mulVec g (M *ᵥ Pi.single j 1)) i
      rw [mulVec_mulVec] at hmv; simpa [mulVec_single] using hmv
    have hrhs : N.mulVecLin (Pi.single j 1) i = N i j := by simp [mulVec_single]
    rw [hlhs, hij, hrhs]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢; rw [← hX, ← mulVec_mulVec, hv, mulVec_zero]

section RankMatching
variable {n p q : Type*} [Fintype n]

private def rankMatchingKerEmb [Fintype q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) :
    LinearMap.ker (Matrix.fromRows B D).mulVecLin × LinearMap.ker D.mulVecLin →ₗ[ℝ]
      LinearMap.ker (rankMatchingMatrix B C D).mulVecLin where
  toFun u := ⟨Sum.elim u.1.val u.2.val, by
    have h1 := u.1.property; have h2 := u.2.property
    rw [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec] at h1
    have hBu : B *ᵥ u.1.val = 0 := funext fun i ↦ by simpa using congr_fun h1 (Sum.inl i)
    have hDu1 : D *ᵥ u.1.val = 0 := funext fun i ↦ by simpa using congr_fun h1 (Sum.inr i)
    have hDu2 : D *ᵥ u.2.val = 0 := h2
    rw [LinearMap.mem_ker, mulVecLin_apply, rankMatchingMatrix_def, fromBlocks_mulVec]
    simp [← mulVec_mulVec, hBu, hDu1, hDu2]⟩
  map_add' _ _ := by ext (j | j) <;> rfl
  map_smul' _ _ := by ext (j | j) <;> rfl

private lemma rankMatchingKerEmb_injective [Fintype q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) : Function.Injective (rankMatchingKerEmb B C D) := fun _ _ huv ↦
  have hval := congr_arg Subtype.val huv
  Prod.ext
    (Subtype.ext (funext fun j ↦ by simpa [rankMatchingKerEmb] using congr_fun hval (Sum.inl j)))
    (Subtype.ext (funext fun j ↦ by simpa [rankMatchingKerEmb] using congr_fun hval (Sum.inr j)))

/-- **Upper bound on the rank-matching block matrix**:
`rank [[C * B, D], [D, 0]] ≤ rank D + rank [B; D]`. -/
theorem rank_rankMatchingMatrix_le [Finite q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) :
    (rankMatchingMatrix B C D).rank ≤ D.rank + (Matrix.fromRows B D).rank := by
  have : Fintype q := Fintype.ofFinite q
  have hker_le : Module.finrank ℝ (LinearMap.ker (Matrix.fromRows B D).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker D.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (rankMatchingMatrix B C D).mulVecLin) := by
    rw [← Module.finrank_prod]
    exact LinearMap.finrank_le_finrank_of_injective (rankMatchingKerEmb_injective B C D)
  have hrn1 := (rankMatchingMatrix B C D).mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := (Matrix.fromRows B D).mulVecLin.finrank_range_add_finrank_ker
  have hrn3 := D.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hrn1
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrn2 hrn3; omega

/-- **Kernel characterization of rank matching**: `(rankMatchingMatrix B C D).rank =
D.rank + (fromRows B D).rank` if and only if `∀ d₀ d₁, D d₀ = 0 → C B d₀ + D d₁ = 0 → B d₀ = 0`. -/
theorem rank_rankMatchingMatrix_eq_iff_ker [Fintype q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) :
    (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank ↔
      ∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0 := by
  let emb := rankMatchingKerEmb B C D; have hinj := rankMatchingKerEmb_injective B C D
  have hrn1 := (rankMatchingMatrix B C D).mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := (Matrix.fromRows B D).mulVecLin.finrank_range_add_finrank_ker
  have hrn3 := D.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hrn1
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrn2 hrn3
  have hdim_dom : Module.finrank ℝ
      (LinearMap.ker (Matrix.fromRows B D).mulVecLin × LinearMap.ker D.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (Matrix.fromRows B D).mulVecLin) +
        Module.finrank ℝ (LinearMap.ker D.mulVecLin) := Module.finrank_prod
  refine ⟨fun hrank d₀ d₁ hDd₀ hCB ↦ ?_, fun hker ↦ ?_⟩
  · have hdim_eq : Module.finrank ℝ
        (LinearMap.ker (Matrix.fromRows B D).mulVecLin × LinearMap.ker D.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker (rankMatchingMatrix B C D).mulVecLin) := by omega
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
    have hmem : Sum.elim d₀ d₁ ∈ LinearMap.ker (rankMatchingMatrix B C D).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, rankMatchingMatrix_def, fromBlocks_mulVec]
      ext (i | i); · simpa using congr_fun hCB i
      · simpa using congr_fun hDd₀ i
    obtain ⟨wPair, heq⟩ := hsurj ⟨Sum.elim d₀ d₁, hmem⟩
    have hd₀ : wPair.1.val = d₀ := funext fun j ↦ by
      simpa [emb, rankMatchingKerEmb] using congr_fun (congr_arg Subtype.val heq) (Sum.inl j)
    have hu₀ := wPair.1.property; rw [← hd₀]
    rw [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec] at hu₀
    exact funext fun i ↦ by simpa using congr_fun hu₀ (Sum.inl i)
  · have hsurj : Function.Surjective emb := by
      rintro ⟨w, hw⟩; let d₀ : q → ℝ := w ∘ Sum.inl; let d₁ : q → ℝ := w ∘ Sum.inr
      rw [LinearMap.mem_ker, mulVecLin_apply, rankMatchingMatrix_def, fromBlocks_mulVec] at hw
      have hCB : (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 :=
        funext fun i ↦ by simpa [d₀, d₁] using congr_fun hw (Sum.inl i)
      have hDd₀ : D *ᵥ d₀ = 0 :=
        funext fun i ↦ by simpa [d₀, d₁] using congr_fun hw (Sum.inr i)
      have hBd₀ : B *ᵥ d₀ = 0 := hker d₀ d₁ hDd₀ hCB
      have hDd₁ : D *ᵥ d₁ = 0 := by simpa [← mulVec_mulVec, hBd₀] using hCB
      have hu₀ : d₀ ∈ LinearMap.ker (Matrix.fromRows B D).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec, hBd₀, hDd₀]; ext (i | i) <;> rfl
      refine ⟨(⟨d₀, hu₀⟩, ⟨d₁, hDd₁⟩), Subtype.ext ?_⟩; ext (j | j) <;> rfl
    have hdim_eq := (LinearEquiv.ofBijective emb ⟨hinj, hsurj⟩).finrank_eq; omega

/-- **Rouché–Capelli solvability equivalence for the Darouach algebraic decoupling equations**:
`∀ d₀ d₁, D d₀ = 0 → C B d₀ + D d₁ = 0 → B d₀ = 0` holds if and only if there exist `E, K₁`
solving `E * D = 0` and `(1 - E * C) * B = K₁ * D`. -/
theorem ker_rankMatching_iff_exists_decoupling [DecidableEq n] [Fintype p] [Fintype q]
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    (∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ↔
      ∃ E K₁ : Matrix n p ℝ, E * D = 0 ∧ (1 - E * C) * B = K₁ * D := by
  have hker_iff :
      (∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ↔
        LinearMap.ker (rankMatchingMatrix B C D).mulVecLin ≤
          LinearMap.ker (Matrix.fromCols B (0 : Matrix n q ℝ)).mulVecLin := by
    refine ⟨fun h w hw ↦ ?_, fun hle d₀ d₁ hDd₀ hCB ↦ ?_⟩
    · let d₀ : q → ℝ := w ∘ Sum.inl; let d₁ : q → ℝ := w ∘ Sum.inr
      rw [LinearMap.mem_ker, mulVecLin_apply, rankMatchingMatrix_def, fromBlocks_mulVec] at hw
      have hCB : (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 :=
        funext fun i ↦ by simpa [d₀, d₁] using congr_fun hw (Sum.inl i)
      have hDd₀ : D *ᵥ d₀ = 0 :=
        funext fun i ↦ by simpa [d₀, d₁] using congr_fun hw (Sum.inr i)
      rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec, h d₀ d₁ hDd₀ hCB, zero_mulVec,
        add_zero]
    · have hmem : Sum.elim d₀ d₁ ∈ LinearMap.ker (rankMatchingMatrix B C D).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, rankMatchingMatrix_def, fromBlocks_mulVec]
        ext (i | i); · simpa using congr_fun hCB i
        · simpa using congr_fun hDd₀ i
      have hout := hle hmem
      rwa [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec_sumElim, zero_mulVec,
        add_zero] at hout
  rw [hker_iff, ker_le_ker_iff_exists_mul]
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨X.toCols₁, X.toCols₂, ?_, ?_⟩,
    fun ⟨E, K₁, hED, hB⟩ ↦ ⟨Matrix.fromCols E K₁, ?_⟩⟩
  · have hcols : Matrix.fromCols X.toCols₁ X.toCols₂ * rankMatchingMatrix B C D =
        Matrix.fromCols B 0 := by rwa [fromCols_toCols]
    rw [rankMatchingMatrix_def, fromCols_mul_fromBlocks] at hcols
    ext i j; simpa using congr_fun (congr_fun hcols i) (Sum.inr j)
  · have hcols : Matrix.fromCols X.toCols₁ X.toCols₂ * rankMatchingMatrix B C D =
        Matrix.fromCols B 0 := by rwa [fromCols_toCols]
    rw [rankMatchingMatrix_def, fromCols_mul_fromBlocks] at hcols
    have h1 : X.toCols₁ * (C * B) + X.toCols₂ * D = B := by
      ext i j; simpa using congr_fun (congr_fun hcols i) (Sum.inl j)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; exact sub_eq_of_eq_add' h1.symm
  · rw [rankMatchingMatrix_def, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, hED]
    have h1 : E * (C * B) + K₁ * D = B := by
      have hsub : B - E * (C * B) = K₁ * D := by
        simpa [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hB
      rw [← hsub]; abel
    rw [h1]

/-- **Rank-matching Rouché–Capelli solvability equivalence**. -/
theorem rank_rankMatchingMatrix_eq_iff_exists_decoupling [DecidableEq n] [Fintype p] [Finite q]
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank ↔
      ∃ E K₁ : Matrix n p ℝ, E * D = 0 ∧ (1 - E * C) * B = K₁ * D := by
  have : Fintype q := Fintype.ofFinite q
  exact (rank_rankMatchingMatrix_eq_iff_ker B C D).trans
    (ker_rankMatching_iff_exists_decoupling B C D)

omit [Fintype n] in
/-- If `D` has full column rank `Fintype.card q`, then `fromRows B D` has rank `Fintype.card q`. -/
theorem rank_fromRows_eq_card_of_rank_eq_card [Fintype q] {B : Matrix n q ℝ} {D : Matrix p q ℝ}
    (hD : D.rank = Fintype.card q) : (Matrix.fromRows B D).rank = Fintype.card q := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective] at hD ⊢
  exact fun u v huv ↦ hD (funext fun i ↦ by simpa [fromRows_mulVec] using congr_fun huv (Sum.inr i))

/-- When `D` has full column rank `Fintype.card q`, rank matching holds automatically. -/
theorem rank_rankMatchingMatrix_of_rank_eq_card [Fintype q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    {D : Matrix p q ℝ} (hD : D.rank = Fintype.card q) :
    (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank := by
  rw [rank_rankMatchingMatrix_eq_iff_ker]
  have hinj : Function.Injective D.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective D).mp hD
  intro d₀ _ hDd₀ _; rw [hinj (hDd₀.trans (mulVec_zero D).symm), mulVec_zero]

end RankMatching

section RosenbrockPencil
variable {n p q : Type*} [Fintype n] [DecidableEq n]

private def rosenbrockKerEmb [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (z : ℂ) :
    LinearMap.ker ((Matrix.fromRows B D).map Complex.ofRealHom).mulVecLin →ₗ[ℂ]
      LinearMap.ker (rosenbrockPencil A B C D z).mulVecLin where
  toFun u := ⟨Sum.elim 0 u.val, by
    rcases u with ⟨u, hu⟩; have hu0 : (Matrix.fromRows B D).map Complex.ofRealHom *ᵥ u = 0 := hu
    have hmap : (Matrix.fromRows B D).map Complex.ofRealHom =
        Matrix.fromRows (B.map Complex.ofRealHom) (D.map Complex.ofRealHom) := by
      ext (i | i) j <;> rfl
    rw [hmap, fromRows_mulVec] at hu0
    have hBu : (B.map Complex.ofRealHom) *ᵥ u = 0 :=
      funext fun i ↦ by simpa using congr_fun hu0 (Sum.inl i)
    have hDu : (D.map Complex.ofRealHom) *ᵥ u = 0 :=
      funext fun i ↦ by simpa using congr_fun hu0 (Sum.inr i)
    rw [LinearMap.mem_ker, mulVecLin_apply, rosenbrockPencil_def, fromBlocks_mulVec]
    simp [neg_mulVec, hBu, hDu]⟩
  map_add' _ _ := by ext (j | j) <;> simp
  map_smul' _ _ := by ext (j | j) <;> simp

private lemma rosenbrockKerEmb_injective [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) :
    Function.Injective (rosenbrockKerEmb A B C D z) := fun _ _ huv ↦
  Subtype.ext (funext fun j ↦ by
    simpa [rosenbrockKerEmb] using congr_fun (congr_arg Subtype.val huv) (Sum.inr j))

/-- **Upper bound on the rank of the Rosenbrock system pencil**. -/
theorem rank_rosenbrockPencil_le [Finite p] [Finite q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) :
    (rosenbrockPencil A B C D z).rank ≤ Fintype.card n + (Matrix.fromRows B D).rank := by
  have : Fintype q := Fintype.ofFinite q
  have hker_le := LinearMap.finrank_le_finrank_of_injective (rosenbrockKerEmb_injective A B C D z)
  have hrn1 := (rosenbrockPencil A B C D z).mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := ((Matrix.fromRows B D).map Complex.ofRealHom).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hrn1
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_map, Module.finrank_fintype_fun_eq_card] at hrn2
  omega

/-- **Kernel characterization of full Rosenbrock pencil rank**. -/
theorem rank_rosenbrockPencil_eq_iff [Finite p] [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) :
    (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank ↔
      ∀ (v : n → ℂ) (w : q → ℂ),
        (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ v =
          (B.map Complex.ofRealHom) *ᵥ w →
        (C.map Complex.ofRealHom) *ᵥ v + (D.map Complex.ofRealHom) *ᵥ w = 0 → v = 0 := by
  let emb := rosenbrockKerEmb A B C D z; have hinj := rosenbrockKerEmb_injective A B C D z
  have hrn1 := (rosenbrockPencil A B C D z).mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := ((Matrix.fromRows B D).map Complex.ofRealHom).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hrn1
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_map, Module.finrank_fintype_fun_eq_card] at hrn2
  refine ⟨fun hrank v w hv hw ↦ ?_, fun hker ↦ ?_⟩
  · have hdim_eq :
        Module.finrank ℂ (LinearMap.ker ((Matrix.fromRows B D).map Complex.ofRealHom).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (rosenbrockPencil A B C D z).mulVecLin) := by omega
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
    have hmem : Sum.elim v w ∈ LinearMap.ker (rosenbrockPencil A B C D z).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, rosenbrockPencil_def, fromBlocks_mulVec]
      ext (i | i); · simp [hv, neg_mulVec]
      · simpa using congr_fun hw i
    obtain ⟨uSub, heq⟩ := hsurj ⟨Sum.elim v w, hmem⟩
    ext i; simpa [emb, rosenbrockKerEmb] using
      (congr_fun (congr_arg Subtype.val heq) (Sum.inl i)).symm
  · have hsurj : Function.Surjective emb := by
      rintro ⟨x, hx⟩; let v : n → ℂ := x ∘ Sum.inl; let w : q → ℂ := x ∘ Sum.inr
      rw [LinearMap.mem_ker, mulVecLin_apply, rosenbrockPencil_def, fromBlocks_mulVec] at hx
      have hv_eq : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ v =
          (B.map Complex.ofRealHom) *ᵥ w := by
        have h1 : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ v +
            (-(B.map Complex.ofRealHom)) *ᵥ w = 0 :=
          funext fun i ↦ by simpa [v, w] using congr_fun hx (Sum.inl i)
        rw [neg_mulVec] at h1; exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
      have hw_eq : (C.map Complex.ofRealHom) *ᵥ v + (D.map Complex.ofRealHom) *ᵥ w = 0 :=
        funext fun i ↦ by simpa [v, w] using congr_fun hx (Sum.inr i)
      have hv0 : v = 0 := hker v w hv_eq hw_eq
      have hBw : (B.map Complex.ofRealHom) *ᵥ w = 0 := by rw [← hv_eq, hv0, mulVec_zero]
      have hDw : (D.map Complex.ofRealHom) *ᵥ w = 0 := by simpa [hv0] using hw_eq
      have hw_ker : w ∈ LinearMap.ker ((Matrix.fromRows B D).map Complex.ofRealHom).mulVecLin := by
        have hmap : (Matrix.fromRows B D).map Complex.ofRealHom =
            Matrix.fromRows (B.map Complex.ofRealHom) (D.map Complex.ofRealHom) := by
          ext (i | i) j <;> rfl
        change (Matrix.fromRows B D).map Complex.ofRealHom *ᵥ w = 0
        rw [hmap, fromRows_mulVec, hBw, hDw]; ext (i | i) <;> rfl
      refine ⟨⟨w, hw_ker⟩, Subtype.ext ?_⟩; ext (i | j); · exact (congr_fun hv0 i).symm
      · rfl
    have hdim_eq := (LinearEquiv.ofBijective emb ⟨hinj, hsurj⟩).finrank_eq; omega

/-- Full Rosenbrock pencil rank for all `1 ≤ ‖z‖` implies `IsDetectable A C`. -/
theorem isDetectable_of_forall_norm_ge_one_rosenbrockPencil_rank [Fintype p] [Finite q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hros : ∀ z : ℂ, 1 ≤ ‖z‖ →
      (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank) :
    IsDetectable A C := by
  have : Fintype q := Fintype.ofFinite q
  rw [isDetectable_real_iff_pbh]; intro z v hz hv hAv hCv
  refine hv ((rank_rosenbrockPencil_eq_iff A B C D z).mp (hros z hz) v 0 ?_ ?_)
  · rw [sub_mulVec, smul_mulVec, one_mulVec, hAv, sub_self, mulVec_zero]
  · rw [hCv, mulVec_zero, add_zero]

end RosenbrockPencil
end RankMatchingAndRosenbrock

end PaperLib.Matrix
