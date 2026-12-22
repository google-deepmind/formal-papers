module

public import PaperLib.Analysis.Quaternion.SSpectrum
public import PaperLib.LinearAlgebra.Quaternion.BrennerSchur
public import PaperLib.LinearAlgebra.Quaternion.JordanChain

import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Wiegmann's Quaternionic Jordan Normal Form and Matrix $S$-Spectrum

This module establishes Wiegmann's quaternionic Jordan normal form theorem, the coincidence of the
matrix $S$-point spectrum and Colombo--Sabadini--Struppa algebraic $S$-spectrum with the right
spectrum, spectral mapping theorems for real polynomials and integer powers, and concrete
$2 \times 2$ non-vacuity and sharpness witnesses, while re-exporting Brenner's unitary
upper-triangularization and polymorphic Jordan blocks from
`PaperLib.LinearAlgebra.Quaternion.BrennerSchur` and
`PaperLib.LinearAlgebra.Quaternion.JordanChain`.

## Main declarations

* `Matrix.exists_isUnit_quat_conj_jordanForm`,
  `Matrix.exists_isUnit_quat_conj_jordanForm_inv`,
  `Matrix.exists_isUnit_quat_conj_jordanForm_of_fintype`: Wiegmann's quaternionic Jordan normal
  form theorem (`P * A * P⁻¹ = ...` and `P⁻¹ * A * P = ...` forms).
* `Matrix.sPointSpectrum`, `Matrix.sPointSpectrum_def`, `Matrix.mem_sPointSpectrum_iff`,
  `Matrix.sPointSpectrum_eq_sSpectrum`, `Matrix.sSpectrum_conj_of_mul_eq_one`,
  `Matrix.sSpectrum_conj`, `Matrix.sPointSpectrum_conj_of_mul_eq_one`,
  `Matrix.sPointSpectrum_conj`, `Matrix.sSpectrum_reindex`, `Matrix.sPointSpectrum_reindex`:
  matrix $S$-point spectrum, equality with algebraic $S$-spectrum, and similarity/reindexing
  invariance.
* `Quaternion.mem_sAxialSphere_iff_isQuatSimilar`, `Matrix.sSpectrum_eq_rightEigenvalues`,
  `Matrix.sPointSpectrum_eq_rightEigenvalues`: axial-sphere similarity characterization and exact
  coincidence $\sigma_{S,\mathrm{p}}(A) = \sigma_S(A) = \sigma_{\mathrm{R}}(A)$.
* `Matrix.rightEigenvalues_aeval_real`, `Matrix.sSpectrum_aeval_real`,
  `Matrix.rightEigenvalues_pow`, `Matrix.sSpectrum_pow`,
  `Matrix.ne_zero_of_mem_rightEigenvalues_units`, `Matrix.rightEigenvalues_units_inv`,
  `Matrix.rightEigenvalues_units_zpow`, `Matrix.sSpectrum_units_zpow`: real-polynomial,
  natural-power, and unit integer-power spectral mapping theorems.
* `Matrix.exists_quat_fin_two_jordanBlock_not_diagonalizable`,
  `Matrix.exists_quat_fin_two_jordan_not_unitary_similar`,
  `Matrix.exists_quat_fin_two_sSpectrum_sq_collapse`: concrete $2 \times 2$ non-vacuity and
  sharpness witnesses.

## References

* Cailing Yao, Bingzhe Hou, Xiaoqi Feng, *Some invariants of $U(1,1;\mathbb{H})$ and
  diagonalization*, arXiv:2306.12052 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### 1. Wiegmann's quaternionic Jordan normal form theorem -/

section WiegmannJordan

open _root_.Module Submodule

/-- **Wiegmann's quaternionic Jordan normal form theorem** (`P * A * P⁻¹` form): every square
quaternionic matrix `A : Matrix (Fin n) (Fin n) ℍ[ℝ]` is invertible-matrix similar over `ℍ[ℝ]` to
an embedded complex block-diagonal Jordan matrix `(Matrix.ringJordanMatrix μ s e).map
Quaternion.coeComplex` with eigenvalues `μ b : ℂ` in the closed upper half-plane `0 ≤ (μ b).im`
and positive block sizes `0 < s b`. -/
theorem exists_isUnit_quat_conj_jordanForm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ) (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
      (e : (Σ b : Fin r, Fin (s b)) ≃ Fin n),
      (∀ b : Fin r, 0 ≤ (μ b).im) ∧ (∀ b : Fin r, 0 < s b) ∧
      (P : Matrix (Fin n) (Fin n) ℍ[ℝ]) * A * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        (ringJordanMatrix μ s e).map Quaternion.coeComplex := by
  classical
  let f : Module.End ℂ (Fin n ⊕ Fin n → ℂ) := Matrix.toLin' A.quatToComplex
  obtain ⟨ι, hι_fin, ⟨d⟩⟩ := exists_quatJordanDecomp_invariant f (quatToComplex_comm_quatVecJ n A)
    (Module.finrank ℂ (Fin n ⊕ Fin n → ℂ)) ⊤ (finrank_top _ _)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
  let _ : Fintype ι := Fintype.ofFinite ι
  let r : ℕ := Fintype.card ι
  let eι : Fin r ≃ ι := (Fintype.equivFin ι).symm
  let μ : Fin r → ℂ := fun b ↦ d.eig (eι b)
  let s : Fin r → ℕ := fun b ↦ d.len (eι b)
  have hμ : ∀ b : Fin r, 0 ≤ (μ b).im := fun b ↦ d.im_nonneg (eι b)
  have hs : ∀ b : Fin r, 0 < s b := fun b ↦ d.len_pos (eι b)
  let eSig : (Σ b : Fin r, Fin (s b)) ≃ (Σ b : ι, Fin (d.len b)) :=
    { toFun := fun ⟨b, p⟩ ↦ ⟨eι b, p⟩
      invFun := fun ⟨b, p⟩ ↦ ⟨eι.symm b, p.cast (congrArg d.len (eι.apply_symm_apply b).symm)⟩
      left_inv := fun ⟨b, p⟩ ↦ by
        refine Sigma.ext (eι.symm_apply_apply b) ?_
        exact (Fin.heq_ext_iff (congrArg s (eι.symm_apply_apply b))).mpr rfl
      right_inv := fun ⟨b, p⟩ ↦ by
        refine Sigma.ext (eι.apply_symm_apply b) ?_
        exact (Fin.heq_ext_iff (congrArg d.len (eι.apply_symm_apply b))).mpr rfl }
  let B := Sum (Sigma fun b : ι ↦ Fin (d.len b)) (Sigma fun b : ι ↦ Fin (d.len b))
  let F : B → (Fin n ⊕ Fin n → ℂ) :=
    Sum.elim (fun x ↦ d.vec x.1 x.2) (fun x ↦ quatVecJ n (d.vec x.1 x.2))
  let bas : Module.Basis B ℂ (Fin n ⊕ Fin n → ℂ) :=
    Module.Basis.mk d.linearIndependent d.span_eq.ge
  have hcard_B : Fintype.card B = 2 * n := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at this
    omega
  have hcard_sig : Fintype.card (Σ b : Fin r, Fin (s b)) = n := by
    have h1 : Fintype.card B = 2 * Fintype.card (Σ b : ι, Fin (d.len b)) := by
      simp [B, Fintype.card_sum, two_mul]
    have h2 : Fintype.card (Σ b : Fin r, Fin (s b)) = Fintype.card (Σ b : ι, Fin (d.len b)) :=
      Fintype.card_congr eSig
    omega
  let e : (Σ b : Fin r, Fin (s b)) ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard_sig
  let colVec : Fin n → (Fin n → ℍ[ℝ]) := fun k ↦
    (Quaternion.vecToComplex (Fin n)).symm
      (d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2)
  let Q : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i k ↦ colVec k i
  have hQ_inj : Function.Injective Q.rightMulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : (∑ k : Fin n, fun i ↦ colVec k i * y k) = 0 := by
      rw [← hy]
      funext i
      simp [Matrix.rightMulVecLin_apply, Matrix.mulVec, dotProduct, Q]
    have hΦ := congrArg (Quaternion.vecToComplex (Fin n)) hy0
    rw [map_sum, map_zero] at hΦ
    have hterm : ∀ k : Fin n, Quaternion.vecToComplex (Fin n) (fun i ↦ colVec k i * y k) =
        Quaternion.cFst (y k) • d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2 +
          star (Quaternion.cSnd (y k)) •
            quatVecJ n (d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2) := fun k ↦ by
      rw [vecToComplex_mul_quat]
      simp [colVec]
    simp_rw [hterm, Finset.sum_add_distrib] at hΦ
    let g : B → ℂ := Sum.elim
      (fun x ↦ Quaternion.cFst (y (e (eSig.symm x))))
      (fun x ↦ star (Quaternion.cSnd (y (e (eSig.symm x)))))
    have hsum_F : ∑ x : B, g x • F x = 0 := by
      rw [Fintype.sum_sum_type]
      have hs1 : ∑ x : Σ b : ι, Fin (d.len b), g (Sum.inl x) • F (Sum.inl x) =
          ∑ k : Fin n, Quaternion.cFst (y k) •
            d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2 := by
        symm
        refine Fintype.sum_equiv (e.symm.trans eSig) _ _ fun k ↦ ?_
        simp [g, F]
      have hs2 : ∑ x : Σ b : ι, Fin (d.len b), g (Sum.inr x) • F (Sum.inr x) =
          ∑ k : Fin n, star (Quaternion.cSnd (y k)) •
            quatVecJ n (d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2) := by
        symm
        refine Fintype.sum_equiv (e.symm.trans eSig) _ _ fun k ↦ ?_
        simp [g, F]
      rw [hs1, hs2]
      exact hΦ
    have hg0 := Fintype.linearIndependent_iff.mp d.linearIndependent g hsum_F
    funext k
    have h1 : g (Sum.inl (eSig (e.symm k))) = 0 := hg0 _
    have h2 : g (Sum.inr (eSig (e.symm k))) = 0 := hg0 _
    simp only [g, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      star_eq_zero] at h1 h2
    exact Quaternion.ext_cFst_cSnd (by simpa using h1) (by simpa using h2)
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_injective_rightMulVecLin Q).mpr hQ_inj
  let Jmat : Matrix (Fin n) (Fin n) ℍ[ℝ] := (ringJordanMatrix μ s e).map Quaternion.coeComplex
  have hAQ : A * Q = Q * Jmat := by
    apply Matrix.ext
    intro i k
    have hmul_col : (A * Q).col k = A *ᵥ colVec k := by
      funext row; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hJ_col : (Q * Jmat).col k =
        (fun i' ↦ colVec k i' * (μ (e.symm k).1 : ℍ[ℝ])) +
          if hp : 0 < (e.symm k).2.val then
            colVec (e ⟨(e.symm k).1, ⟨(e.symm k).2.val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e.symm k).2.isLt⟩⟩)
          else 0 := by
      funext row
      rw [Matrix.col_apply, Matrix.mul_apply, Pi.add_apply]
      let b : Fin r := (e.symm k).1
      let p : Fin (s b) := (e.symm k).2
      have hk_eq : k = e ⟨b, p⟩ := (e.apply_symm_apply k).symm
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ Q row x * Jmat x k) (Finset.mem_univ k)]
      by_cases hp : 0 < p.val
      · let pprev : Fin (s b) := ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
        let kprev : Fin n := e ⟨b, pprev⟩
        have hkprev_ne : kprev ≠ k := fun h ↦ by
          have h1 := congrArg (fun z : Σ b : Fin r, Fin (s b) ↦ z.2.val)
            (e.injective (h.trans hk_eq))
          dsimp only [pprev] at h1; omega
        have hJkk : Jmat k k = (μ b : ℍ[ℝ]) := by
          conv_lhs => rw [hk_eq]
          dsimp only [Jmat]
          rw [Matrix.map_apply, ringJordanMatrix_apply_equiv, ringJordanBlock_apply_diag]
        have hJkprev : Jmat kprev k = 1 := by
          conv_lhs => rw [hk_eq]
          have hpsucc : pprev.val + 1 = p.val := by dsimp only [pprev]; omega
          dsimp only [Jmat, kprev]
          rw [Matrix.map_apply, ringJordanMatrix_apply_equiv,
            ringJordanBlock_apply_superdiag _ _ hpsucc]
          rfl
        have hsum_erase : (∑ x ∈ Finset.univ.erase k, Q row x * Jmat x k) =
            Q row kprev * Jmat kprev k := by
          refine Finset.sum_eq_single kprev ?_ ?_
          · intro l hl hlkprev
            rw [Finset.mem_erase] at hl
            have hJl : Jmat l k = 0 := by
              obtain ⟨⟨b', p'⟩, rfl⟩ := e.surjective l
              rw [hk_eq]
              by_cases hb' : b' = b
              · subst hb'
                have hne1 : p' ≠ p := fun heq ↦ hl.1 (by rw [hk_eq, heq])
                have hne2 : p'.val + 1 ≠ p.val := fun heq ↦ hlkprev (by
                  dsimp only [kprev]
                  congr 2
                  exact Fin.ext (by dsimp only [pprev]; omega))
                dsimp only [Jmat]
                rw [Matrix.map_apply, ringJordanMatrix_apply_equiv,
                  ringJordanBlock_apply_of_ne _ _ hne1 hne2]
                rfl
              · dsimp only [Jmat]
                rw [Matrix.map_apply, ringJordanMatrix_apply_equiv_of_ne _ _ _ hb']
                rfl
            simp [hJl]
          · intro hmem
            exfalso; apply hmem
            exact Finset.mem_erase.mpr ⟨hkprev_ne, Finset.mem_univ _⟩
        rw [hsum_erase, hJkk, hJkprev, mul_one]
        split_ifs with hp'
        · rfl
        · exact (hp' hp).elim
      · have hp0 : p.val = 0 := by omega
        have hJkk : Jmat k k = (μ b : ℍ[ℝ]) := by
          conv_lhs => rw [hk_eq]
          dsimp only [Jmat]
          rw [Matrix.map_apply, ringJordanMatrix_apply_equiv, ringJordanBlock_apply_diag]
        have hsum0 : (∑ x ∈ Finset.univ.erase k, Q row x * Jmat x k) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          rw [Finset.mem_erase] at hl
          have hJl : Jmat l k = 0 := by
            obtain ⟨⟨b', p'⟩, rfl⟩ := e.surjective l
            rw [hk_eq]
            by_cases hb' : b' = b
            · subst hb'
              have hne1 : p' ≠ p := fun heq ↦ hl.1 (by rw [hk_eq, heq])
              have hne2 : p'.val + 1 ≠ p.val := by omega
              dsimp only [Jmat]
              rw [Matrix.map_apply, ringJordanMatrix_apply_equiv,
                ringJordanBlock_apply_of_ne _ _ hne1 hne2]
              rfl
            · dsimp only [Jmat]
              rw [Matrix.map_apply, ringJordanMatrix_apply_equiv_of_ne _ _ _ hb']
              rfl
          simp [hJl]
        rw [hsum0, add_zero, hJkk]
        split_ifs with hp'
        · exact (hp hp').elim
        · rw [Pi.zero_apply, add_zero]
          rfl
    have hvec_eq : A *ᵥ colVec k =
        (fun i' ↦ colVec k i' * (μ (e.symm k).1 : ℍ[ℝ])) +
          if hp : 0 < (e.symm k).2.val then
            colVec (e ⟨(e.symm k).1, ⟨(e.symm k).2.val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e.symm k).2.isLt⟩⟩)
          else 0 := by
      apply (Quaternion.vecToComplex (Fin n)).injective
      rw [vecToComplex_mulVec]
      have hcol_vec : Quaternion.vecToComplex (Fin n) (colVec k) =
          d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2 := by
        simp [colVec]
      have heq_f := d.apply_vec (eSig (e.symm k)).1 (eSig (e.symm k)).2
      change Matrix.toLin' A.quatToComplex
        (d.vec (eSig (e.symm k)).1 (eSig (e.symm k)).2) = _ at heq_f
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← hcol_vec] at heq_f
      rw [heq_f, map_add]
      have hμ_eq : d.eig (eSig (e.symm k)).1 = μ (e.symm k).1 := by
        simp [eSig, μ]
      rw [hμ_eq]
      congr 1
      · have hcoe : (μ (e.symm k).1 : ℍ[ℝ]) = Quaternion.ofComplex (μ (e.symm k).1) := rfl
        simp_rw [hcoe]
        rw [Quaternion.vecToComplex_mul_ofComplex]
      · have hval_eq : (eSig (e.symm k)).2.val = (e.symm k).2.val := by simp [eSig]
        split_ifs with h1 h2 h2
        · simp only [colVec, LinearEquiv.apply_symm_apply]
          congr 1
          · simp [eSig]
          · exact Fin.heq_ext_iff (by simp [eSig]) |>.mpr (by
              simp only [eSig, Equiv.coe_fn_mk]
              have hsub : (e.symm (e ⟨(e.symm k).1, ⟨(e.symm k).2.val - 1,
                  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e.symm k).2.isLt⟩⟩)).2.val =
                  (e.symm k).2.val - 1 :=
                congrArg (fun x : Σ b : Fin r, Fin (s b) ↦ x.2.val) (e.symm_apply_apply _)
              rw [hsub])
        · exact (h2 (hval_eq ▸ h1)).elim
        · exact (h1 (hval_eq.symm ▸ h2)).elim
        · rw [map_zero]
    have hi := congr_fun hvec_eq i
    have h1 := congr_fun hmul_col i
    have h2 := congr_fun hJ_col i
    rw [Matrix.col_apply] at h1 h2
    rw [h1, hi, ← h2]
  obtain ⟨Qu, hQu⟩ := hQ_unit
  refine ⟨Qu⁻¹, r, μ, s, e, hμ, hs, ?_⟩
  have hAQ' : A * (Qu : Matrix (Fin n) (Fin n) ℍ[ℝ]) = Qu * Jmat := by simpa [hQu] using hAQ
  calc
    (↑Qu⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * A * Qu =
        ↑Qu⁻¹ * (A * Qu) := by simp only [Matrix.mul_assoc]
    _ = ↑Qu⁻¹ * (Qu * Jmat) := by rw [hAQ']
    _ = (↑Qu⁻¹ * Qu) * Jmat := by simp only [Matrix.mul_assoc]
    _ = Jmat := by rw [Units.inv_mul, Matrix.one_mul]

/-- **Wiegmann's quaternionic Jordan normal form theorem** (`P⁻¹ * A * P` form): every square
quaternionic matrix `A : Matrix (Fin n) (Fin n) ℍ[ℝ]` admits `P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ`
such that `P⁻¹ * A * P` is an embedded complex block-diagonal Jordan matrix with eigenvalues in the
closed upper half-plane and positive block sizes. -/
theorem exists_isUnit_quat_conj_jordanForm_inv (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ) (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
      (e : (Σ b : Fin r, Fin (s b)) ≃ Fin n),
      (∀ b : Fin r, 0 ≤ (μ b).im) ∧ (∀ b : Fin r, 0 < s b) ∧
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * A * (P : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        (ringJordanMatrix μ s e).map Quaternion.coeComplex := by
  obtain ⟨P, r, μ, s, e, hμ, hs, hP⟩ := exists_isUnit_quat_conj_jordanForm n A
  exact ⟨P⁻¹, r, μ, s, e, hμ, hs, by simpa using hP⟩

/-- **Wiegmann's quaternionic Jordan normal form theorem** over an arbitrary `[Fintype n]`
`[DecidableEq n]` index type `n`. -/
theorem exists_isUnit_quat_conj_jordanForm_of_fintype {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    ∃ (P : (Matrix n n ℍ[ℝ])ˣ) (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
      (e : (Σ b : Fin r, Fin (s b)) ≃ n),
      (∀ b : Fin r, 0 ≤ (μ b).im) ∧ (∀ b : Fin r, 0 < s b) ∧
      (P : Matrix n n ℍ[ℝ]) * A * (↑P⁻¹ : Matrix n n ℍ[ℝ]) =
        ((ringJordanMatrix μ s (e.trans (Fintype.equivFin n))).reindex
          (Fintype.equivFin n).symm (Fintype.equivFin n).symm).map Quaternion.coeComplex := by
  let σ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Afin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] := Matrix.reindex σ σ A
  obtain ⟨Pfin, r, μ, s, efin, hμ, hs, hPfin⟩ :=
    exists_isUnit_quat_conj_jordanForm (Fintype.card n) Afin
  let φ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] ≃+* Matrix n n ℍ[ℝ] :=
    Matrix.reindexRingEquiv ℍ[ℝ] σ.symm
  let P : (Matrix n n ℍ[ℝ])ˣ := Units.map φ.toMonoidHom Pfin
  have hA : A = φ Afin := by
    refine Matrix.ext fun i j ↦ ?_
    simp [φ, Afin, Matrix.reindexRingEquiv, Matrix.reindex_apply]
  let e : (Σ b : Fin r, Fin (s b)) ≃ n := efin.trans σ.symm
  have he_eq : e.trans σ = efin := by
    ext ⟨b, p⟩; simp [e]
  refine ⟨P, r, μ, s, e, hμ, hs, ?_⟩
  have hconj : (P : Matrix n n ℍ[ℝ]) * A * (↑P⁻¹ : Matrix n n ℍ[ℝ]) =
      φ ((Pfin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ]) * Afin *
        (↑Pfin⁻¹ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ])) := by
    rw [hA, map_mul, map_mul]
    simp [P]
  rw [hconj, hPfin, he_eq]
  refine Matrix.ext fun i j ↦ ?_
  rfl

end WiegmannJordan

end Matrix

/-! ### 2. Matrix $S$-spectrum, $S$-point spectrum, right spectrum, and spectral mapping -/

namespace Quaternion

/-- A quaternion `q` lies in the axial $2$-sphere `Quaternion.sAxialSphere p` if and only if
`p` and `q` are quaternion-similar (`Quaternion.IsQuatSimilar p q`). -/
theorem mem_sAxialSphere_iff_isQuatSimilar (p q : ℍ[ℝ]) :
    q ∈ sAxialSphere p ↔ IsQuatSimilar p q := by
  rw [mem_sAxialSphere_iff, isQuatSimilar_iff_re_eq_and_normSq_eq, eq_comm (a := p.re),
    Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h; rw [h]
  · intro h
    have hsq : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by rw [sq, sq]; exact h
    exact ((sq_eq_sq₀ (norm_nonneg p) (norm_nonneg q)).mp hsq).symm

end Quaternion

namespace Matrix

section MatrixSSpectrum

/-- The **matrix $S$-point spectrum** $\sigma_{S,\mathrm{p}}(A)$ of `A : Matrix n n ℍ[ℝ]`: the set
of quaternions `s : ℍ[ℝ]` for which `Quaternion.sQuadraticPencil s A *ᵥ v = 0` admits a nonzero
vector `v : n → ℍ[ℝ]`. -/
@[expose]
def sPointSpectrum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) : Set ℍ[ℝ] :=
  { s : ℍ[ℝ] | ∃ v : n → ℍ[ℝ], v ≠ 0 ∧ Quaternion.sQuadraticPencil s A *ᵥ v = 0 }

/-- Definitional unfolding of `Matrix.sPointSpectrum`. -/
theorem sPointSpectrum_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    sPointSpectrum A =
      { s : ℍ[ℝ] | ∃ v : n → ℍ[ℝ], v ≠ 0 ∧ Quaternion.sQuadraticPencil s A *ᵥ v = 0 } :=
  rfl

/-- Membership in `Matrix.sPointSpectrum A`. -/
theorem mem_sPointSpectrum_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (s : ℍ[ℝ]) :
    s ∈ A.sPointSpectrum ↔ ∃ v : n → ℍ[ℝ], v ≠ 0 ∧ Quaternion.sQuadraticPencil s A *ᵥ v = 0 :=
  Iff.rfl

/-- For every square quaternionic matrix `A`, the matrix $S$-point spectrum equals the algebraic
$S$-spectrum `Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A`. -/
theorem sPointSpectrum_eq_sSpectrum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    A.sPointSpectrum = Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  ext s
  rw [mem_sPointSpectrum_iff, Quaternion.mem_sSpectrum_iff, isUnit_iff_injective_rightMulVecLin,
    injective_iff_map_eq_zero]
  push Not
  simp only [rightMulVecLin_apply]
  exact ⟨fun ⟨v, h0, h⟩ ↦ ⟨v, h, h0⟩, fun ⟨v, h, h0⟩ ↦ ⟨v, h0, h⟩⟩

/-- Similarity invariance of `Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A` under `P * A * Q` whenever
`P * Q = 1` and `Q * P = 1`. -/
theorem sSpectrum_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (P * A * Q) =
      Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  let Φ : Matrix n n ℍ[ℝ] ≃ₐ[ℝ] Matrix n n ℍ[ℝ] :=
    { toFun := fun M ↦ P * M * Q
      invFun := fun M ↦ Q * M * P
      left_inv := fun M ↦ by
        calc
          Q * (P * M * Q) * P = (Q * P) * M * (Q * P) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M ↦ by
        calc
          P * (Q * M * P) * Q = (P * Q) * M * (P * Q) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun M N ↦ by
        calc
          P * (M * N) * Q = (P * M) * 1 * (N * Q) := by simp [Matrix.mul_assoc]
          _ = (P * M) * (Q * P) * (N * Q) := by rw [hQP]
          _ = (P * M * Q) * (P * N * Q) := by simp only [Matrix.mul_assoc]
      map_add' := fun M N ↦ by simp [Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun r M ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul] }
  exact Quaternion.sSpectrum_algEquiv Φ A

/-- Similarity invariance of `Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A` under an invertible matrix
`P` (`IsUnit P`). -/
theorem sSpectrum_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {P : Matrix n n ℍ[ℝ]} (hP : IsUnit P) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (P * A * (↑hP.unit⁻¹ : Matrix n n ℍ[ℝ])) =
      Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A :=
  sSpectrum_conj_of_mul_eq_one A (by simp) (by simp)

/-- Similarity invariance of `Matrix.sPointSpectrum` under `P * A * Q` whenever `P * Q = 1` and
`Q * P = 1`. -/
theorem sPointSpectrum_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P * A * Q).sPointSpectrum = A.sPointSpectrum := by
  rw [sPointSpectrum_eq_sSpectrum, sPointSpectrum_eq_sSpectrum,
    sSpectrum_conj_of_mul_eq_one A hPQ hQP]

/-- Similarity invariance of `Matrix.sPointSpectrum` under an invertible matrix `P` (`IsUnit P`). -/
theorem sPointSpectrum_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {P : Matrix n n ℍ[ℝ]} (hP : IsUnit P) :
    (P * A * (↑hP.unit⁻¹ : Matrix n n ℍ[ℝ])).sPointSpectrum = A.sPointSpectrum :=
  sPointSpectrum_conj_of_mul_eq_one A (by simp) (by simp)

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves
`Quaternion.sSpectrum`. -/
theorem sSpectrum_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℍ[ℝ]) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (Matrix.reindex e e A) =
      Quaternion.sSpectrum (Matrix m m ℍ[ℝ]) A := by
  let Φ : Matrix m m ℍ[ℝ] ≃ₐ[ℝ] Matrix n n ℍ[ℝ] :=
    AlgEquiv.ofCommutes (Matrix.reindexRingEquiv ℍ[ℝ] e) fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.reindexRingEquiv, Matrix.reindex_apply, Matrix.one_apply]
  exact Quaternion.sSpectrum_algEquiv Φ A

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves
`Matrix.sPointSpectrum`. -/
theorem sPointSpectrum_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℍ[ℝ]) :
    (Matrix.reindex e e A).sPointSpectrum = A.sPointSpectrum := by
  rw [sPointSpectrum_eq_sSpectrum, sPointSpectrum_eq_sSpectrum, sSpectrum_reindex e A]

private theorem quatToComplex_sQuadraticPencil {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (z : ℂ) :
    (Quaternion.sQuadraticPencil (z : ℍ[ℝ]) A).quatToComplex =
      (A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) *
        (A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
  have hre : (z : ℍ[ℝ]).re = z.re := rfl
  have hnorm : ‖(z : ℍ[ℝ])‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def', sq]
  have hsum : (z + star z : ℂ) = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hprod : (z * star z : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re]
      simp [sq]
    · rw [Complex.mul_im, Complex.ofReal_im]
      simp [mul_comm]
  have hq : Quaternion.sQuadraticPencil (z : ℍ[ℝ]) A =
      A ^ 2 - (2 * z.re) • A + (z.re ^ 2 + z.im ^ 2) • (1 : Matrix n n ℍ[ℝ]) := by
    rw [Quaternion.sQuadraticPencil_def, hre, hnorm]
  have hchi_sq : (A ^ 2).quatToComplex = A.quatToComplex ^ 2 := by
    rw [sq, sq, quatToComplex_mul]
  rw [hq, quatToComplex_add, quatToComplex_sub, quatToComplex_smul, quatToComplex_smul,
    quatToComplex_one, hchi_sq]
  have hsmul1 : ((2 * z.re : ℝ) • A.quatToComplex) =
      (z + star z) • A.quatToComplex := by
    rw [hsum]; ext i j; simp
  have hsmul2 : ((z.re ^ 2 + z.im ^ 2 : ℝ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) =
      (z * star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    rw [hprod]; ext i j; simp
  rw [hsmul1, hsmul2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, sq, add_smul]
  ext a b; simp; ring

/-- **Coincidence of matrix $S$-spectrum and right spectrum**: for every square quaternionic matrix
`A : Matrix n n ℍ[ℝ]`, the Colombo--Sabadini--Struppa $S$-spectrum
`Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A` coincides with `A.rightEigenvalues`. -/
theorem sSpectrum_eq_rightEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A = A.rightEigenvalues := by
  ext s
  let z : ℂ := Quaternion.stdUpperHalfRep s
  have hsim : Quaternion.IsQuatSimilar s (z : ℍ[ℝ]) :=
    Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep s
  have hs_sphere : (z : ℍ[ℝ]) ∈ Quaternion.sAxialSphere s :=
    (Quaternion.mem_sAxialSphere_iff_isQuatSimilar s (z : ℍ[ℝ])).mpr hsim
  have hS_eq : s ∈ Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A ↔
      (z : ℍ[ℝ]) ∈ Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
    rw [Quaternion.mem_sSpectrum_iff, Quaternion.mem_sSpectrum_iff,
      Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere hs_sphere A]
  rw [hS_eq, mem_rightEigenvalues_iff_of_isQuatSimilar A hsim, Quaternion.mem_sSpectrum_iff,
    ← isUnit_quatToComplex_iff, quatToComplex_sQuadraticPencil]
  have hcomm : Commute (A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ))
      (A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
    have hcz : Commute A.quatToComplex (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) z) :=
      Algebra.commute_algebraMap_right _ _
    have hcs : Commute A.quatToComplex (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (star z)) :=
      Algebra.commute_algebraMap_right _ _
    have hzs : Commute (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) z)
        (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (star z)) := by
      simp [Commute, SemiconjBy, ← map_mul, mul_comm]
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact ((Commute.refl _).sub_right hcs).sub_left (hcz.symm.sub_right hzs)
  rw [hcomm.isUnit_mul_iff, not_and_or]
  have h1 : ¬ IsUnit (A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) ↔
      ((z : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues := by
    rw [mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex,
      Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
    have heq : algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) z - A.quatToComplex =
        -(A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    have hlin : (Matrix.toLin' (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) z - A.quatToComplex)) =
        algebraMap ℂ (Module.End ℂ (n ⊕ n → ℂ)) z - Matrix.toLin' A.quatToComplex := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      ext v i; simp
    rw [← Matrix.isUnit_mulVecLin_iff, ← Matrix.toLin'_apply']
    have hmap : Matrix.toLin' (A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) =
        -(algebraMap ℂ (Module.End ℂ (n ⊕ n → ℂ)) z - Matrix.toLin' A.quatToComplex) := by
      have hsub : A.quatToComplex - z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
          -(algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) z - A.quatToComplex) := by
        rw [heq, neg_neg]
      rw [hsub, map_neg, hlin]
    rw [hmap, IsUnit.neg_iff]
  have h2 : ¬ IsUnit (A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) ↔
      ((star z : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues := by
    rw [mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex,
      Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
    have heq : algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (star z) - A.quatToComplex =
        -(A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    have hlin : (Matrix.toLin' (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (star z) -
          A.quatToComplex)) =
        algebraMap ℂ (Module.End ℂ (n ⊕ n → ℂ)) (star z) - Matrix.toLin' A.quatToComplex := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      ext v i; simp
    rw [← Matrix.isUnit_mulVecLin_iff, ← Matrix.toLin'_apply']
    have hmap : Matrix.toLin' (A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) =
        -(algebraMap ℂ (Module.End ℂ (n ⊕ n → ℂ)) (star z) - Matrix.toLin' A.quatToComplex) := by
      have hsub : A.quatToComplex - (star z) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
          -(algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ) (star z) - A.quatToComplex) := by
        rw [heq, neg_neg]
      rw [hsub, map_neg, hlin]
    rw [hmap, IsUnit.neg_iff]
  rw [h1, h2, coeComplex_star_mem_rightEigenvalues_iff, or_self]

/-- Coincidence of matrix $S$-point spectrum and right spectrum. -/
theorem sPointSpectrum_eq_rightEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    A.sPointSpectrum = A.rightEigenvalues :=
  (sPointSpectrum_eq_sSpectrum A).trans (sSpectrum_eq_rightEigenvalues A)

private theorem quatToComplex_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (p : Polynomial ℝ) :
    (Polynomial.aeval A p).quatToComplex =
      Polynomial.aeval A.quatToComplex (p.map (algebraMap ℝ ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, quatToComplex_add, hp, hq]
  | monomial k c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      quatToComplex_smul]
    have hpow : (A ^ k).quatToComplex = A.quatToComplex ^ k := by
      induction k with
      | zero => simp [quatToComplex_one]
      | succ k ih => rw [pow_succ, pow_succ, quatToComplex_mul, ih]
    rw [hpow]
    ext r s; simp

private theorem mulVec_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (p : Polynomial ℝ) {v : n → ℍ[ℝ]} {s : ℍ[ℝ]}
    (hv : A *ᵥ v = fun i ↦ v i * s) :
    Polynomial.aeval A p *ᵥ v = fun i ↦ v i * Polynomial.aeval s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, hp, hq, mul_add]
    rfl
  | monomial k c =>
    have hpow : ∀ m : ℕ, A ^ m *ᵥ v = fun i ↦ v i * s ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_mul_right_quat, hv]
        funext i; simp [pow_succ', mul_assoc]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow]
    funext i
    simp only [Pi.smul_apply, ← Quaternion.coe_mul_eq_smul]
    rw [Quaternion.coe_commutes, mul_assoc]
    congr 1
    exact (Quaternion.coe_commutes c (s ^ k)).symm

private theorem aeval_conj_of_ne_zero {u : ℍ[ℝ]} (hu : u ≠ 0) (s : ℍ[ℝ]) (p : Polynomial ℝ) :
    Polynomial.aeval (u⁻¹ * s * u) p = u⁻¹ * Polynomial.aeval s p * u := by
  let f : ℍ[ℝ] →ₐ[ℝ] ℍ[ℝ] :=
    { toFun := fun q ↦ u⁻¹ * q * u
      map_one' := by simp [hu]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, add_mul]
      map_mul' := fun x y ↦ by
        calc
          u⁻¹ * (x * y) * u = (u⁻¹ * x) * 1 * (y * u) := by simp [mul_assoc]
          _ = (u⁻¹ * x) * (u * u⁻¹) * (y * u) := by rw [mul_inv_cancel₀ hu]
          _ = (u⁻¹ * x * u) * (u⁻¹ * y * u) := by simp only [mul_assoc]
      commutes' := fun r ↦ by
        change u⁻¹ * (r : ℍ[ℝ]) * u = (r : ℍ[ℝ])
        rw [← Quaternion.coe_commutes r u⁻¹, mul_assoc, inv_mul_cancel₀ hu, mul_one] }
  change Polynomial.aeval (f s) p = f (Polynomial.aeval s p)
  exact Polynomial.aeval_algHom_apply f s p

/-- **Real-polynomial spectral mapping theorem for `rightEigenvalues`**: for every nonempty
finite index type `n`, `A : Matrix n n ℍ[ℝ]`, and real polynomial `p : Polynomial ℝ`,
`(Polynomial.aeval A p).rightEigenvalues = (fun s ↦ Polynomial.aeval s p) '' A.rightEigenvalues`.
(Also holds without `[Nonempty n]` whenever `0 < p.degree`.) -/
theorem rightEigenvalues_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (p : Polynomial ℝ) (hp : Nonempty n ∨ 0 < p.degree) :
    (Polynomial.aeval A p).rightEigenvalues =
      (fun s : ℍ[ℝ] ↦ Polynomial.aeval s p) '' A.rightEigenvalues := by
  refine Set.Subset.antisymm ?_ ?_
  · intro μ hμ
    let z : ℂ := Quaternion.stdUpperHalfRep μ
    have hsim : Quaternion.IsQuatSimilar μ (z : ℍ[ℝ]) :=
      Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep μ
    have hsim' := hsim.symm
    rw [Quaternion.isQuatSimilar_def] at hsim'
    obtain ⟨u, hu, hzu⟩ := hsim'
    have hz_eig : ((z : ℂ) : ℍ[ℝ]) ∈ (Polynomial.aeval A p).rightEigenvalues :=
      (mem_rightEigenvalues_iff_of_isQuatSimilar _ hsim).mp hμ
    rw [mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex,
      Module.End.hasEigenvalue_iff_mem_spectrum] at hz_eig
    let toLinAlg : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₐ[ℂ] Module.End ℂ (n ⊕ n → ℂ) :=
      { toFun := Matrix.mulVecLin
        map_one' := Matrix.mulVecLin_one
        map_mul' := fun X Y ↦ Matrix.mulVecLin_mul X Y
        map_zero' := map_zero Matrix.toLin'
        map_add' := fun X Y ↦ map_add Matrix.toLin' X Y
        commutes' := fun c ↦ by
          ext v i; simp [Algebra.algebraMap_eq_smul_one] }
    have hmap_lin : Matrix.toLin' (Polynomial.aeval A p).quatToComplex =
        Polynomial.aeval (Matrix.toLin' A.quatToComplex) (p.map (algebraMap ℝ ℂ)) := by
      rw [quatToComplex_aeval_real]
      exact (Polynomial.aeval_algHom_apply toLinAlg A.quatToComplex
        (p.map (algebraMap ℝ ℂ))).symm
    rw [hmap_lin] at hz_eig
    have hspec_C : z ∈ (fun w ↦ Polynomial.eval w (p.map (algebraMap ℝ ℂ))) ''
        spectrum ℂ (Matrix.toLin' A.quatToComplex) := by
      rcases hp with ⟨i₀⟩ | hdeg
      · have hne : (spectrum ℂ (Matrix.toLin' A.quatToComplex)).Nonempty := by
          obtain ⟨w, _, hw⟩ := exists_coeComplex_mem_rightEigenvalues A
          rw [mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex,
            Module.End.hasEigenvalue_iff_mem_spectrum] at hw
          exact ⟨w, hw⟩
        simpa only [← spectrum.map_polynomial_aeval_of_nonempty _ _ hne] using hz_eig
      · have hdegC : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
          rwa [Polynomial.degree_map_eq_of_injective (RingHom.injective _)]
        simpa only [← spectrum.map_polynomial_aeval_of_degree_pos _ _ hdegC] using hz_eig
    obtain ⟨w, hw_spec, hw_eval⟩ := hspec_C
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
      ← mem_rightEigenvalues_coeComplex_iff_hasEigenvalue_quatToComplex] at hw_spec
    let s : ℍ[ℝ] := u⁻¹ * (w : ℍ[ℝ]) * u
    have hs_sim : Quaternion.IsQuatSimilar (w : ℍ[ℝ]) s :=
      (Quaternion.isQuatSimilar_def _ _).mpr ⟨u, hu, rfl⟩
    have hs_eig : s ∈ A.rightEigenvalues :=
      (mem_rightEigenvalues_iff_of_isQuatSimilar A hs_sim).mp hw_spec
    refine ⟨s, hs_eig, ?_⟩
    have hpe : Polynomial.aeval (w : ℍ[ℝ]) p = (z : ℍ[ℝ]) := by
      have hC : Polynomial.eval w (p.map (algebraMap ℝ ℂ)) = z := hw_eval
      have halg : Polynomial.aeval (w : ℍ[ℝ]) p =
          ((Polynomial.eval w (p.map (algebraMap ℝ ℂ)) : ℂ) : ℍ[ℝ]) := by
        have hhom := Polynomial.aeval_algHom_apply (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]) w p
        change Polynomial.aeval (Quaternion.ofComplex w) p =
          Quaternion.ofComplex (Polynomial.aeval w p) at hhom
        have heval : Polynomial.eval w (p.map (algebraMap ℝ ℂ)) = Polynomial.aeval w p := by
          rw [Polynomial.eval_map, ← Polynomial.aeval_def]
        rw [heval]
        exact hhom
      rw [halg, hC]
    have hs_aeval : Polynomial.aeval s p = u⁻¹ * Polynomial.aeval (w : ℍ[ℝ]) p * u :=
      aeval_conj_of_ne_zero hu (w : ℍ[ℝ]) p
    change Polynomial.aeval s p = μ
    rw [hs_aeval, hpe, ← hzu]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨v, hv⟩ := (mem_rightEigenvalues_iff A s).mp hs
    have hv0 : v ≠ 0 := ((isRightEigenpair_iff A v s).mp hv).1
    have hAv : A *ᵥ v = fun i ↦ v i * s := ((isRightEigenpair_iff A v s).mp hv).2
    rw [mem_rightEigenvalues_iff]
    refine ⟨v, ?_⟩
    rw [isRightEigenpair_iff]
    exact ⟨hv0, mulVec_aeval_real A p hAv⟩

/-- **Real-polynomial spectral mapping theorem for `Quaternion.sSpectrum`**. -/
theorem sSpectrum_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (p : Polynomial ℝ) (hp : Nonempty n ∨ 0 < p.degree) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (Polynomial.aeval A p) =
      (fun s : ℍ[ℝ] ↦ Polynomial.aeval s p) '' Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  rw [sSpectrum_eq_rightEigenvalues, sSpectrum_eq_rightEigenvalues,
    rightEigenvalues_aeval_real A p hp]

/-- **Natural-power spectral mapping theorem for `rightEigenvalues`**: for all `[Fintype n]`
`[DecidableEq n]`, `A : Matrix n n ℍ[ℝ]`, and `k : ℕ`,
`(A ^ k).rightEigenvalues = (fun s : ℍ[ℝ] ↦ s ^ k) '' A.rightEigenvalues`. -/
theorem rightEigenvalues_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (k : ℕ) :
    (A ^ k).rightEigenvalues = (fun s : ℍ[ℝ] ↦ s ^ k) '' A.rightEigenvalues := by
  rcases isEmpty_or_nonempty n with hemp | hne
  · have hemp_set : ∀ B : Matrix n n ℍ[ℝ], B.rightEigenvalues = ∅ := fun B ↦ by
      ext s; simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro v hv0; exact (hv0 (funext fun i ↦ IsEmpty.elim hemp i)).elim
    rw [hemp_set (A ^ k), hemp_set A, Set.image_empty]
  · simpa only [Polynomial.aeval_X_pow] using
      rightEigenvalues_aeval_real A (Polynomial.X ^ k) (Or.inl hne)

/-- **Natural-power spectral mapping theorem for `Quaternion.sSpectrum`**. -/
theorem sSpectrum_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (k : ℕ) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (A ^ k) =
      (fun s : ℍ[ℝ] ↦ s ^ k) '' Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) A := by
  rw [sSpectrum_eq_rightEigenvalues, sSpectrum_eq_rightEigenvalues, rightEigenvalues_pow A k]

/-- Every right eigenvalue of an invertible matrix `U : (Matrix n n ℍ[ℝ])ˣ` is nonzero. -/
theorem ne_zero_of_mem_rightEigenvalues_units {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℍ[ℝ])ˣ) {s : ℍ[ℝ]}
    (hs : s ∈ (U : Matrix n n ℍ[ℝ]).rightEigenvalues) : s ≠ 0 := by
  intro hs0; subst hs0
  obtain ⟨v, hv⟩ := (mem_rightEigenvalues_iff (U : Matrix n n ℍ[ℝ]) 0).mp hs
  have hv0 : v ≠ 0 := ((isRightEigenpair_iff (U : Matrix n n ℍ[ℝ]) v 0).mp hv).1
  have hUv : (U : Matrix n n ℍ[ℝ]) *ᵥ v = fun i ↦ v i * 0 :=
    ((isRightEigenpair_iff (U : Matrix n n ℍ[ℝ]) v 0).mp hv).2
  have hv' : (U : Matrix n n ℍ[ℝ]) *ᵥ v = 0 := by
    funext i; exact (congr_fun hUv i).trans (mul_zero _)
  have hv_zero : v = 0 := by
    calc
      v = ((↑U⁻¹ : Matrix n n ℍ[ℝ]) * (U : Matrix n n ℍ[ℝ])) *ᵥ v := by simp
      _ = (↑U⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ ((U : Matrix n n ℍ[ℝ]) *ᵥ v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv', Matrix.mulVec_zero]
  exact hv0 hv_zero

/-- Right spectrum of the inverse of an invertible quaternionic matrix `U : (Matrix n n ℍ[ℝ])ˣ`. -/
theorem rightEigenvalues_units_inv {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℍ[ℝ])ˣ) :
    (↑U⁻¹ : Matrix n n ℍ[ℝ]).rightEigenvalues =
      Inv.inv '' (U : Matrix n n ℍ[ℝ]).rightEigenvalues := by
  have hsub : ∀ W : (Matrix n n ℍ[ℝ])ˣ,
      Inv.inv '' (W : Matrix n n ℍ[ℝ]).rightEigenvalues ⊆
        (↑W⁻¹ : Matrix n n ℍ[ℝ]).rightEigenvalues := by
    rintro W _ ⟨s, hs, rfl⟩
    have hs0 := ne_zero_of_mem_rightEigenvalues_units W hs
    obtain ⟨v, hv⟩ := (mem_rightEigenvalues_iff (W : Matrix n n ℍ[ℝ]) s).mp hs
    have hv0 : v ≠ 0 := ((isRightEigenpair_iff (W : Matrix n n ℍ[ℝ]) v s).mp hv).1
    have hWv : (W : Matrix n n ℍ[ℝ]) *ᵥ v = fun i ↦ v i * s :=
      ((isRightEigenpair_iff (W : Matrix n n ℍ[ℝ]) v s).mp hv).2
    rw [mem_rightEigenvalues_iff]
    refine ⟨v, ?_⟩
    rw [isRightEigenpair_iff]
    refine ⟨hv0, ?_⟩
    calc
      (↑W⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ v =
          (↑W⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ (fun i ↦ (v i * s) * s⁻¹) := by
        congr 1; funext i; rw [mul_assoc, mul_inv_cancel₀ hs0, mul_one]
      _ = (↑W⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ (fun i ↦ ((W : Matrix n n ℍ[ℝ]) *ᵥ v) i * s⁻¹) := by
        rw [hWv]
      _ = fun i ↦ ((↑W⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ ((W : Matrix n n ℍ[ℝ]) *ᵥ v)) i * s⁻¹ :=
        mulVec_mul_right_quat _ _ _
      _ = fun i ↦ v i * s⁻¹ := by
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  refine Set.Subset.antisymm ?_ (hsub U)
  have h2 := hsub U⁻¹
  rw [inv_inv] at h2
  rintro s hs
  exact ⟨s⁻¹, h2 ⟨s, hs, rfl⟩, inv_inv s⟩

/-- **Integer-power spectral mapping theorem for units** (`rightEigenvalues`): for every
`U : (Matrix n n ℍ[ℝ])ˣ` and `k : ℤ`,
`((U ^ k : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]).rightEigenvalues = (fun s ↦ s ^ k) ''
(U : Matrix n n ℍ[ℝ]).rightEigenvalues`. -/
theorem rightEigenvalues_units_zpow {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℍ[ℝ])ˣ) (k : ℤ) :
    ((U ^ k : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]).rightEigenvalues =
      (fun s : ℍ[ℝ] ↦ s ^ k) '' (U : Matrix n n ℍ[ℝ]).rightEigenvalues := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact rightEigenvalues_pow (U : Matrix n n ℍ[ℝ]) m
  | negSucc m =>
    simp only [zpow_negSucc]
    have hval : ((U ^ (m + 1))⁻¹ : (Matrix n n ℍ[ℝ])ˣ).val =
        ((↑U⁻¹ : Matrix n n ℍ[ℝ]) ^ (m + 1)) := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    rw [hval, rightEigenvalues_pow (↑U⁻¹ : Matrix n n ℍ[ℝ]) (m + 1),
      rightEigenvalues_units_inv U, Set.image_image]
    ext q
    simp [inv_pow]

/-- **Integer-power spectral mapping theorem for units** (`Quaternion.sSpectrum`). -/
theorem sSpectrum_units_zpow {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℍ[ℝ])ˣ) (k : ℤ) :
    Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) ((U ^ k : (Matrix n n ℍ[ℝ])ˣ) : Matrix n n ℍ[ℝ]) =
      (fun s : ℍ[ℝ] ↦ s ^ k) '' Quaternion.sSpectrum (Matrix n n ℍ[ℝ]) (U : Matrix n n ℍ[ℝ]) := by
  rw [sSpectrum_eq_rightEigenvalues, sSpectrum_eq_rightEigenvalues,
    rightEigenvalues_units_zpow U k]

end MatrixSSpectrum

/-! ### 3. Concrete `2 × 2` non-vacuity and sharpness witnesses -/

section Witnesses

private theorem jordanBlock_I_two_rightEigenvalues :
    ((ringJordanBlock Complex.I 2).map Quaternion.coeComplex).rightEigenvalues =
      Quaternion.imaginaryUnitSphere := by
  let J := (ringJordanBlock Complex.I 2).map Quaternion.coeComplex
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  ext q
  have hmem_iff : q ∈ Quaternion.imaginaryUnitSphere ↔ Quaternion.IsQuatSimilar i q := by
    rw [← Quaternion.sAxialSphere_imI_eq_imaginaryUnitSphere,
      Quaternion.mem_sAxialSphere_iff_isQuatSimilar]
  rw [hmem_iff]
  constructor
  · intro hq
    let z : ℂ := Quaternion.stdUpperHalfRep q
    have hsim : Quaternion.IsQuatSimilar q (z : ℍ[ℝ]) :=
      Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep q
    have hz_eig : ((z : ℂ) : ℍ[ℝ]) ∈ J.rightEigenvalues :=
      (mem_rightEigenvalues_iff_of_isQuatSimilar J hsim).mp hq
    rw [← sPointSpectrum_eq_rightEigenvalues, mem_sPointSpectrum_iff] at hz_eig
    obtain ⟨v, hv0, hQv⟩ := hz_eig
    have htwo : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
      rw [← one_add_one_eq_two]
      apply Quaternion.ext <;> simp
      norm_num
    have hJ2 : J ^ 2 = !![(-1 : ℍ[ℝ]), (2 : ℍ[ℝ]) * i; 0, (-1 : ℍ[ℝ])] := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
        simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two, ringJordanBlock_apply,
          Quaternion.coeComplex, i, htwo]
      norm_num
    have hQ : Quaternion.sQuadraticPencil (z : ℍ[ℝ]) J =
        !![(‖(z : ℍ[ℝ])‖ ^ 2 - 1 : ℝ) • (1 : ℍ[ℝ]) - (2 * z.re) • i,
          (2 : ℍ[ℝ]) * i - (2 * z.re) • (1 : ℍ[ℝ]);
          0, (‖(z : ℍ[ℝ])‖ ^ 2 - 1 : ℝ) • (1 : ℍ[ℝ]) - (2 * z.re) • i] := by
      rw [Quaternion.sQuadraticPencil_def, hJ2]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
        simp [J, ringJordanBlock_apply, Quaternion.coeComplex, i, htwo] <;> ring
    have hdiag_entry : ((‖(z : ℍ[ℝ])‖ ^ 2 - 1 : ℝ) • (1 : ℍ[ℝ]) - (2 * z.re) • i) = 0 := by
      have hrow1 := congr_fun hQv 1
      have hrow0 := congr_fun hQv 0
      rw [hQ] at hrow1 hrow0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, zero_add, Pi.zero_apply] at hrow1 hrow0
      by_cases hv1 : v 1 = 0
      · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun a ↦ by fin_cases a <;> simp [h0, hv1])
        rw [hv1, mul_zero, add_zero] at hrow0
        exact (mul_eq_zero.mp hrow0).resolve_right hv0'
      · exact (mul_eq_zero.mp hrow1).resolve_right hv1
    have hre_0 : z.re = 0 := by
      have himI := congrArg QuaternionAlgebra.imI hdiag_entry
      simp [i] at himI
      linarith
    have hnorm_1 : ‖(z : ℍ[ℝ])‖ ^ 2 = 1 := by
      have hre := congrArg QuaternionAlgebra.re hdiag_entry
      simp [i] at hre
      linarith
    have hzq : Quaternion.IsQuatSimilar i (z : ℍ[ℝ]) := by
      rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq, Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_eq_norm_mul_self]
      have hi_norm : ‖i‖ ^ 2 = 1 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
        simp [Quaternion.normSq_def', i]
      refine ⟨by simpa [i] using hre_0.symm, ?_⟩
      simpa [← sq, hi_norm] using hnorm_1.symm
    exact hzq.trans hsim.symm
  · intro hsim
    rw [← mem_rightEigenvalues_iff_of_isQuatSimilar J hsim, mem_rightEigenvalues_iff]
    refine ⟨(![1, 0] : Fin 2 → ℍ[ℝ]), ?_⟩
    rw [isRightEigenpair_iff]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 (0 : Fin 2), ?_⟩
    funext a; fin_cases a <;> apply Quaternion.ext <;>
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ringJordanBlock_apply,
        Quaternion.coeComplex, i]

/-- Concrete `2 × 2` quaternionic matrix `!![i, j; 0, -i]` conjugate to the single complex Jordan
block `(ringJordanBlock Complex.I 2).map Quaternion.coeComplex` via `diag(1, j)`, yet not similar
over `ℍ[ℝ]` to any diagonal matrix. -/
theorem exists_quat_fin_two_jordanBlock_not_diagonalizable :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![i, j; 0, -i]
    let Pm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; 0, j]
    let Qm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; 0, -j]
    Pm * Qm = 1 ∧ Qm * Pm = 1 ∧
      Pm * A * Qm = (ringJordanBlock Complex.I 2).map Quaternion.coeComplex ∧
      ¬ ∃ (G : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) (d : Fin 2 → ℍ[ℝ]),
        (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * A * (↑G⁻¹ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
          Matrix.diagonal d := by
  intro i j A Pm Qm
  have hPQ : Pm * Qm = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
      simp [Pm, Qm, j, Matrix.mul_apply, Fin.sum_univ_two]
  have hQP : Qm * Pm = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
      simp [Pm, Qm, j, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : Pm * A * Qm = (ringJordanBlock Complex.I 2).map Quaternion.coeComplex := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
      simp [Pm, A, Qm, i, j, Quaternion.coeComplex, Matrix.mul_apply, Fin.sum_univ_two,
        ringJordanBlock_apply]
  refine ⟨hPQ, hQP, hconj, ?_⟩
  rintro ⟨G, d, hGd⟩
  have heig : ∀ r : Fin 2, d r ∈ A.rightEigenvalues := fun r ↦ by
    rw [← rightEigenvalues_conj_of_mul_eq_one A G.mul_inv G.inv_mul, hGd, mem_rightEigenvalues_iff]
    refine ⟨(Pi.single r (1 : ℍ[ℝ]) : Fin 2 → ℍ[ℝ]), ?_⟩
    rw [isRightEigenpair_iff]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 r, ?_⟩
    funext k; by_cases hk : k = r <;> simp [hk, Matrix.mulVec_diagonal]
  have hA_eig : A.rightEigenvalues = Quaternion.imaginaryUnitSphere := by
    rw [← rightEigenvalues_conj_of_mul_eq_one A hPQ hQP, hconj]
    exact jordanBlock_I_two_rightEigenvalues
  have hd_sq : ∀ r : Fin 2, d r ^ 2 = -1 := fun r ↦ by
    have hr := heig r
    rw [hA_eig, Quaternion.mem_imaginaryUnitSphere_iff_sq_eq_neg_one] at hr
    exact hr
  have hdiag_sq : (Matrix.diagonal d) ^ 2 = -1 := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;> simp [← sq, hd_sq]
  have hA2 : A ^ 2 = -1 := by
    let Gm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := G
    let Hm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := ↑G⁻¹
    have hGH : Gm * Hm = 1 := G.mul_inv
    have hHG : Hm * Gm = 1 := G.inv_mul
    have hconj2 : Gm * (A ^ 2) * Hm = (Matrix.diagonal d) ^ 2 := by
      have hGd' : Gm * A * Hm = Matrix.diagonal d := hGd
      rw [← hGd']
      calc
        Gm * (A ^ 2) * Hm = Gm * (A * (1 * A)) * Hm := by rw [sq, Matrix.one_mul]
        _ = (Gm * A * Hm) * (Gm * A * Hm) := by rw [← hHG]; simp only [Matrix.mul_assoc]
        _ = (Gm * A * Hm) ^ 2 := (sq _).symm
    rw [hdiag_sq] at hconj2
    calc
      A ^ 2 = (Hm * Gm) * (A ^ 2) * (Hm * Gm) := by
        rw [hHG, Matrix.one_mul, Matrix.mul_one]
      _ = (Hm * (Gm * (A ^ 2) * Hm)) * Gm := by simp only [Matrix.mul_assoc]
      _ = (Hm * (-1)) * Gm := by rw [hconj2]
      _ = -1 := by simp [hHG]
  have h01 := congr_fun₂ hA2 0 1
  have hbad : (A ^ 2) 0 1 = ⟨0, 0, 0, 2⟩ := by
    apply Quaternion.ext <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, A, i, j]
    norm_num
  have hzero : (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) 0 1 = 0 := by simp
  rw [hbad, hzero] at h01
  have hk0 := congrArg QuaternionAlgebra.imK h01
  norm_num at hk0

private theorem mul_conjTranspose_self_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.val * U.valᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.property.2

/-- Concrete witness showing that Wiegmann's Jordan normal form theorem requires general invertible
(`GL_n(ℍ)`) similarity and cannot always be achieved by unitary (`U_n(ℍ)`) similarity:
`C = !![0, 2 * j; 0, 0]` is `GL_2(ℍ)`-similar to `ringJordanBlock 0 2`, yet `U.1ᴴ * C * U.1`
never equals `(ringJordanMatrix μ s e).map coeComplex` for any `U ∈ unitary (Matrix (Fin 2)
(Fin 2) ℍ[ℝ])`, `μ`, `s`, `e` with `∀ b, 0 < s b`. -/
theorem exists_quat_fin_two_jordan_not_unitary_similar :
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let C : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![0, (2 : ℍ[ℝ]) * j; 0, 0]
    let Pm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![(2⁻¹ : ℍ[ℝ]), 0; 0, j]
    let Qm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![(2 : ℍ[ℝ]), 0; 0, -j]
    Pm * Qm = 1 ∧ Qm * Pm = 1 ∧
      Pm * C * Qm = (ringJordanBlock (0 : ℂ) 2).map Quaternion.coeComplex ∧
      ¬ ∃ (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
          (e : (Σ b : Fin r, Fin (s b)) ≃ Fin 2),
          (∀ b : Fin r, 0 < s b) ∧
          U.valᴴ * C * U.val = (ringJordanMatrix μ s e).map Quaternion.coeComplex := by
  intro j C Pm Qm
  have htwo : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
    rw [← one_add_one_eq_two]
    apply Quaternion.ext <;> simp
    norm_num
  have htwo_ne : (2 : ℍ[ℝ]) ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    rw [htwo] at hre
    norm_num at hre
  have hj_neg_j : j * (-j) = 1 := by apply Quaternion.ext <;> simp [j]
  have hneg_j_j : (-j) * j = 1 := by apply Quaternion.ext <;> simp [j]
  have hj2 : j * j = -1 := by apply Quaternion.ext <;> simp [j]
  have hPQ : Pm * Qm = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b
    · simpa [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two] using inv_mul_cancel₀ htwo_ne
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two, hj2]
  have hQP : Qm * Pm = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b
    · simpa [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two] using mul_inv_cancel₀ htwo_ne
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Pm, Qm, Matrix.mul_apply, Fin.sum_univ_two, hj2]
  have hconj : Pm * C * Qm = (ringJordanBlock (0 : ℂ) 2).map Quaternion.coeComplex := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b
    · apply Quaternion.ext <;> simp [Pm, C, Qm, Matrix.mul_apply, Fin.sum_univ_two,
        ringJordanBlock_apply]
    · simp only [Pm, C, Qm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
        ringJordanBlock_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
      change (2⁻¹ : ℍ[ℝ]) * ((2 : ℍ[ℝ]) * j) * (-j) = (1 : ℍ[ℝ])
      calc
        (2⁻¹ : ℍ[ℝ]) * ((2 : ℍ[ℝ]) * j) * (-j) = ((2⁻¹ : ℍ[ℝ]) * 2) * (j * (-j)) := by
          simp only [mul_assoc]
        _ = 1 := by rw [inv_mul_cancel₀ htwo_ne, hj_neg_j, mul_one]
    · apply Quaternion.ext <;> simp [Pm, C, Qm, Matrix.mul_apply, Fin.sum_univ_two,
        ringJordanBlock_apply]
    · apply Quaternion.ext <;> simp [Pm, C, Qm, Matrix.mul_apply, Fin.sum_univ_two,
        ringJordanBlock_apply]
  refine ⟨hPQ, hQP, hconj, ?_⟩
  rintro ⟨U, r, μ, s, e, hs, hUJ⟩
  have hC2 : C ^ 2 = 0 := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, C]
  have hJ2 : ((ringJordanMatrix μ s e).map Quaternion.coeComplex) ^ 2 = 0 := by
    rw [← hUJ]
    have h1 : (U.valᴴ * C * U.val) ^ 2 = U.valᴴ * C ^ 2 * U.val := by
      simp only [sq, Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc U.val U.valᴴ, mul_conjTranspose_self_unitary U, Matrix.one_mul]
    rw [h1, hC2, Matrix.mul_zero, Matrix.zero_mul]
  have hdiag0 : ∀ b : Fin r, μ b = 0 := fun b ↦ by
    let p0 : Fin (s b) := ⟨0, hs b⟩
    have hentry := congr_fun₂ hJ2 (e ⟨b, p0⟩) (e ⟨b, p0⟩)
    rw [sq, Matrix.mul_apply, Matrix.zero_apply] at hentry
    have hsum0 : ∑ k : Fin 2,
        ((ringJordanMatrix μ s e).map Quaternion.coeComplex) (e ⟨b, p0⟩) k *
        ((ringJordanMatrix μ s e).map Quaternion.coeComplex) k (e ⟨b, p0⟩) =
        ((μ b : ℍ[ℝ])) ^ 2 := by
      rw [Finset.sum_eq_single (e ⟨b, p0⟩)]
      · simp [ringJordanBlock_apply, sq]
      · intro k _ hk
        obtain ⟨⟨b', p'⟩, rfl⟩ := e.surjective k
        by_cases hb' : b' = b
        · subst hb'
          have hp'_ne : p' ≠ p0 := fun heq ↦ hk (by rw [heq])
          have h0 : ((ringJordanMatrix μ s e).map Quaternion.coeComplex) (e ⟨b', p'⟩)
              (e ⟨b', p0⟩) = 0 := by
            simp only [Matrix.map_apply, ringJordanMatrix_apply_equiv, ringJordanBlock_apply]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hp'_ne h).elim),
              ite_eq_right_iff.mpr (fun h ↦ by simp [p0] at h)]
            rfl
          rw [h0, mul_zero]
        · have h0 : ((ringJordanMatrix μ s e).map Quaternion.coeComplex) (e ⟨b', p'⟩)
              (e ⟨b, p0⟩) = 0 := by
            rw [Matrix.map_apply, ringJordanMatrix_apply_equiv_of_ne _ _ _ hb']
            rfl
          rw [h0, mul_zero]
      · simp
    rw [hsum0] at hentry
    have hsq0 : ((μ b : ℍ[ℝ])) ^ 2 = 0 := hentry
    have hcoe0 : (μ b : ℍ[ℝ]) = 0 := sq_eq_zero_iff.mp hsq0
    exact Complex.ext (congrArg QuaternionAlgebra.re hcoe0) (congrArg QuaternionAlgebra.imI hcoe0)
  have hfrob : (∑ a : Fin 2, ∑ b : Fin 2, Quaternion.normSq
      (((ringJordanMatrix μ s e).map Quaternion.coeComplex) a b)) =
      ∑ a : Fin 2, ∑ b : Fin 2, Quaternion.normSq (C a b) := by
    have hsum_tr : ∀ M : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
        (∑ a : Fin 2, ∑ b : Fin 2, Quaternion.normSq (M a b)) =
        (Matrix.trace (Mᴴ * M)).re := fun M ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, QuaternionAlgebra.re_add]
      have hre : ∀ x : ℍ[ℝ], (star x * x).re = Quaternion.normSq x := fun x ↦ by
        simp [Quaternion.normSq_def']; ring
      simp_rw [hre]
      ring
    have htr_conj : ∀ M : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
        (Matrix.trace ((U.valᴴ * M * U.val)ᴴ * (U.valᴴ * M * U.val))).re =
          (Matrix.trace (Mᴴ * M)).re := fun M ↦ by
      have hconj_eq : (U.valᴴ * M * U.val)ᴴ * (U.valᴴ * M * U.val) =
          U.valᴴ * (Mᴴ * M) * U.val := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc U.val U.valᴴ, mul_conjTranspose_self_unitary U, Matrix.one_mul]
      rw [hconj_eq]
      have hcyc : ∀ X Y : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
          (Matrix.trace (X * Y)).re = (Matrix.trace (Y * X)).re := fun X Y ↦ by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul]
        ring
      rw [hcyc (U.valᴴ * (Mᴴ * M)) U.val, ← Matrix.mul_assoc U.val U.valᴴ (Mᴴ * M),
        mul_conjTranspose_self_unitary U, Matrix.one_mul]
    rw [hsum_tr, hsum_tr, ← hUJ, htr_conj]
  have hfrob_C : (∑ a : Fin 2, ∑ b : Fin 2, Quaternion.normSq (C a b)) = 4 := by
    have hnorm : Quaternion.normSq ((2 : ℍ[ℝ]) * j) = 4 := by
      rw [htwo]
      have hmul : (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) * j = ⟨0, 0, 2, 0⟩ := by
        apply Quaternion.ext <;> simp [j]
      rw [hmul, Quaternion.normSq_def']
      norm_num
    simp [Fin.sum_univ_two, C, hnorm]
  have hfrob_J : (∑ a : Fin 2, ∑ b : Fin 2, Quaternion.normSq
      (((ringJordanMatrix μ s e).map Quaternion.coeComplex) a b)) ≤ 2 := by
    have hent : ∀ a b : Fin 2, Quaternion.normSq
        (((ringJordanMatrix μ s e).map Quaternion.coeComplex) a b) =
        if a ≠ b ∧ (((e.symm a).1 = (e.symm b).1) ∧
          (e.symm a).2.val + 1 = (e.symm b).2.val) then 1 else 0 := by
      intro a b
      rw [Matrix.map_apply]
      obtain ⟨⟨b1, p1⟩, ha⟩ := e.surjective a
      obtain ⟨⟨b2, p2⟩, hb⟩ := e.surjective b
      subst ha hb
      by_cases h1 : b1 = b2
      · subst h1
        rw [ringJordanMatrix_apply_equiv, ringJordanBlock_apply]
        by_cases h2 : p1 = p2
        · subst h2; simp [hdiag0]
        · have hab : e ⟨b1, p1⟩ ≠ e ⟨b1, p2⟩ := fun heq ↦ h2 (by
            have := e.injective heq
            exact eq_of_heq (Sigma.ext_iff.mp this).2)
          have h1eq : (e.symm (e ⟨b1, p1⟩)).2.val = p1.val :=
            congrArg (fun x : Σ b : Fin r, Fin (s b) ↦ x.2.val) (e.symm_apply_apply ⟨b1, p1⟩)
          have h2eq : (e.symm (e ⟨b1, p2⟩)).2.val = p2.val :=
            congrArg (fun x : Σ b : Fin r, Fin (s b) ↦ x.2.val) (e.symm_apply_apply ⟨b1, p2⟩)
          rw [h1eq, h2eq]
          by_cases h3 : p1.val + 1 = p2.val
          · simp [h2, hab, h3]
          · simp [h2, h3]
      · rw [ringJordanMatrix_apply_equiv_of_ne _ _ _ h1]
        simp [h1]
    have hsum_row : ∀ a : Fin 2, (∑ b : Fin 2, Quaternion.normSq
        (((ringJordanMatrix μ s e).map Quaternion.coeComplex) a b)) ≤ 1 := by
      intro a
      by_cases hhit : ∃ b₀ : Fin 2, a ≠ b₀ ∧ (e.symm a).1 = (e.symm b₀).1 ∧
          (e.symm a).2.val + 1 = (e.symm b₀).2.val
      · obtain ⟨b₀, hne, hb, hp⟩ := hhit
        have huniq : ∀ b : Fin 2, b ≠ b₀ → Quaternion.normSq
            (((ringJordanMatrix μ s e).map Quaternion.coeComplex) a b) = 0 := by
          intro b hbb₀
          rw [hent a b, ite_eq_right_iff]
          rintro ⟨_, hb', hp'⟩
          exfalso; apply hbb₀; apply e.symm.injective
          rcases h1 : e.symm b with ⟨r1, q1⟩
          rcases h2 : e.symm b₀ with ⟨r2, q2⟩
          rw [h1] at hb' hp'; rw [h2] at hb hp
          have hr : r1 = r2 := hb'.symm.trans hb
          subst hr
          refine Sigma.ext rfl ?_
          rw [heq_iff_eq]
          exact Fin.ext (by dsimp only at hp' hp; omega)
        rw [Finset.sum_eq_single b₀ (fun b _ hb' ↦ huniq b hb') (by simp), hent a b₀,
          ite_eq_left_iff.mpr (fun h ↦ (h ⟨hne, hb, hp⟩).elim)]
      · push Not at hhit
        rw [Finset.sum_eq_zero]
        · norm_num
        · intro b _
          rw [hent a b, ite_eq_right_iff]
          rintro ⟨hne, hb, hp⟩
          exact (hhit b hne hb hp).elim
    rw [Fin.sum_univ_two]
    exact (add_le_add (hsum_row 0) (hsum_row 1)).trans (by norm_num)
  linarith

/-- Concrete `2 × 2` witness illustrating spherical collapse under `sSpectrum_pow`: for
`A = !![i, j; 0, -i]`, `sSpectrum A = imaginaryUnitSphere`, whereas `A ^ 2 = !![-1, 2 * k; 0, -1]`
has `sSpectrum (A ^ 2) = {-1}`. -/
theorem exists_quat_fin_two_sSpectrum_sq_collapse :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![i, j; 0, -i]
    Quaternion.sSpectrum (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) A = Quaternion.imaginaryUnitSphere ∧
      A ^ 2 = !![(-1 : ℍ[ℝ]), (2 : ℍ[ℝ]) * k; 0, (-1 : ℍ[ℝ])] ∧
      Quaternion.sSpectrum (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (A ^ 2) = {(-1 : ℍ[ℝ])} := by
  intro i j k A
  have htwo : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
    rw [← one_add_one_eq_two]
    apply Quaternion.ext <;> simp
    norm_num
  have hA2 : A ^ 2 = !![(-1 : ℍ[ℝ]), (2 : ℍ[ℝ]) * k; 0, (-1 : ℍ[ℝ])] := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, A, i, j, k, htwo]
    norm_num
  have hS_A : Quaternion.sSpectrum (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) A =
      Quaternion.imaginaryUnitSphere := by
    let Pm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; 0, j]
    let Qm : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; 0, -j]
    have hPQ : Pm * Qm = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
        simp [Pm, Qm, j, Matrix.mul_apply, Fin.sum_univ_two]
    have hQP : Qm * Pm = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
        simp [Pm, Qm, j, Matrix.mul_apply, Fin.sum_univ_two]
    have hconj : Pm * A * Qm = (ringJordanBlock Complex.I 2).map Quaternion.coeComplex := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> apply Quaternion.ext <;>
        simp [Pm, A, Qm, i, j, Quaternion.coeComplex, Matrix.mul_apply, Fin.sum_univ_two,
          ringJordanBlock_apply]
    rw [sSpectrum_eq_rightEigenvalues, ← rightEigenvalues_conj_of_mul_eq_one A hPQ hQP, hconj]
    exact jordanBlock_I_two_rightEigenvalues
  have hS_A2 : Quaternion.sSpectrum (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (A ^ 2) = {(-1 : ℍ[ℝ])} := by
    rw [sSpectrum_pow, hS_A]
    ext q
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Quaternion.mem_imaginaryUnitSphere_iff_sq_eq_neg_one.mp hs)
    · rintro rfl
      exact ⟨i, Quaternion.imI_mem_imaginaryUnitSphere, by apply Quaternion.ext <;> simp [sq, i]⟩
  exact ⟨hS_A, hA2, hS_A2⟩

end Witnesses

end Matrix
