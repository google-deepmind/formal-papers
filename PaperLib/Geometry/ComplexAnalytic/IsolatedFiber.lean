module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Complex.Weierstrass

/-!
# Compact Complex-Analytic Sets and Isolated Holomorphic Fibers

Establishes two finite-dimensional complex-analytic rigidity theorems under standard Lean axioms:

1. **Finiteness of compact complex-analytic sets**
   (`ComplexAnalytic.isComplexAnalyticSetIn_finite_of_isCompact`,
   `ComplexAnalytic.isComplexAnalyticSet_finite_of_isCompact`): every compact subset of a
   finite-dimensional complex normed space `E` that is complex-analytic in an open neighborhood (or
   globally) is finite.
2. **Derivative injectivity near isolated holomorphic fibers**
   (`AnalyticAt.exists_injective_fderiv_of_isolated_fiber`,
   `AnalyticAt.exists_ne_and_apply_eq_of_not_injective_fderiv`,
   `AnalyticAt.exists_ne_and_apply_eq_of_finrank_range_fderiv_lt`,
   `AnalyticAt.finrank_le_of_isolated_fiber`): if a holomorphic map `f : E → F` between
   finite-dimensional complex normed spaces has `z₀` isolated in `f ⁻¹' {f z₀}`, then every
   neighborhood of `z₀` contains a point where `fderiv ℂ f z` is injective (hence
   `Module.finrank ℂ E ≤ Module.finrank ℂ F`).

## Main declarations

* `ComplexAnalytic.isComplexAnalyticSetIn_finite_of_isCompact`,
  `ComplexAnalytic.isComplexAnalyticSet_finite_of_isCompact`
* `AnalyticAt.exists_injective_fderiv_of_isolated_fiber`,
  `AnalyticAt.exists_ne_and_apply_eq_of_not_injective_fderiv`,
  `AnalyticAt.exists_ne_and_apply_eq_of_finrank_range_fderiv_lt`,
  `AnalyticAt.finrank_le_of_isolated_fiber`
* Concrete witnesses: `ComplexAnalytic.sqPair_isolated_fiber_zero`,
  `ComplexAnalytic.fderiv_sqPair_zero`, `ComplexAnalytic.exists_injective_fderiv_sqPair`,
  `ComplexAnalytic.finrank_range_fderiv_sumCoord_lt`,
  `ComplexAnalytic.exists_ne_and_sumCoord_eq_zero`,
  `ComplexAnalytic.not_isComplexAnalyticSet_closedBall`

## References

* Antoine Legat, Julien M. Hendrickx, *Combinatorial Characterization for Global Identifiability
  of Separable Networks with Partial Excitation and Measurement*, arXiv:2309.14892 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric PaperLib.Geometry.Complex.Analytic Set TauCeti Topology

namespace ComplexAnalytic

/-! ### Companion matrix, minor elimination, and Cauchy root bound -/

section CompanionElimination

open scoped Matrix

private noncomputable def companionMat {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = d then -c j else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

private lemma companionMat_mulVec_vandermonde {d : ℕ} (c : Fin d → ℂ) (w : ℂ)
    (hw : (TauCeti.Polynomial.monicOfCoeff c).eval w = 0) :
    companionMat c *ᵥ (fun j : Fin d ↦ w ^ (j : ℕ)) = w • (fun i : Fin d ↦ w ^ (i : ℕ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hid : (i : ℕ) + 1 = d
  · simp only [hid, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
    rw [TauCeti.Polynomial.eval_monicOfCoeff] at hw
    rw [eq_neg_of_add_eq_zero_right hw, neg_neg, ← pow_succ', hid]
  · simp only [hid, ↓reduceIte]; let i' : Fin d := ⟨(i : ℕ) + 1, lt_of_le_of_ne i.isLt hid⟩
    rw [Finset.sum_eq_single i' (fun j _ hj ↦ by
      simp [show (i : ℕ) + 1 ≠ j.val from fun h ↦ hj (Fin.ext (by simp [i', h]))]) (by simp)]
    simp [i', pow_succ']

private lemma aeval_mulVec_of_mulVec_eq_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {v : Fin d → ℂ} {w : ℂ} (hAv : A *ᵥ v = w • v) (S : Polynomial ℂ) :
    Polynomial.aeval A S *ᵥ v = S.eval w • v := by
  refine Polynomial.induction_on S (fun a ↦ ?_) (fun p q hp hq ↦ ?_) fun p i hp ↦ ?_
  · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Polynomial.eval_C]
  · rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, hAv,
      Matrix.mulVec_smul, hp, smul_smul,
      Polynomial.eval_mul (p := Polynomial.C i * Polynomial.X ^ p) (q := Polynomial.X),
      Polynomial.eval_X, mul_comm w]

private lemma eval_eq_zero_of_companionMat_mulVec_eq_smul {d : ℕ} (hd : 0 < d) (c : Fin d → ℂ)
    {v : Fin d → ℂ} (hv : v ≠ 0) {w : ℂ} (hcv : companionMat c *ᵥ v = w • v) :
    (TauCeti.Polynomial.monicOfCoeff c).eval w = 0 := by
  have hpow : ∀ k (hk : k < d), v ⟨k, hk⟩ = w ^ k * v ⟨0, hd⟩ := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1; have hk : k < d := Nat.lt_of_succ_lt hk1; have hrow := congrFun hcv ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, companionMat, Matrix.of_apply, hk1.ne, ↓reduceIte,
        Pi.smul_apply, smul_eq_mul] at hrow
      let k' : Fin d := ⟨k + 1, hk1⟩
      rw [Finset.sum_eq_single k' (fun j _ hj ↦ by
        simp [show k + 1 ≠ j.val from fun h ↦ hj (Fin.ext (by simp [k', h]))]) (by simp),
        ite_eq_left rfl, one_mul, ih hk] at hrow
      rw [hrow, ← mul_assoc, ← pow_succ']
  have hv0 : v ⟨0, hd⟩ ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by
    rw [show j = ⟨j.val, j.isLt⟩ from rfl, hpow j.val j.isLt, h0, mul_zero]; rfl)
  have hdn : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have hlast := congrFun hcv ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  simp only [Matrix.mulVec, dotProduct, companionMat, Matrix.of_apply, hdn, ↓reduceIte, neg_mul,
    Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul] at hlast
  have hsum : (∑ j : Fin d, c j * v j) = v ⟨0, hd⟩ * ∑ j : Fin d, c j * w ^ (j : ℕ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show v j = v ⟨j.val, j.isLt⟩ from rfl, hpow j.val j.isLt]; ring
  rw [hsum, hpow (d - 1) (Nat.sub_lt hd Nat.zero_lt_one)] at hlast
  have hpowd : w * (w ^ (d - 1) * v ⟨0, hd⟩) = v ⟨0, hd⟩ * w ^ d := by
    calc _ = v ⟨0, hd⟩ * (w ^ (d - 1) * w) := by ring
      _ = _ := by rw [← pow_succ, hdn]
  rw [TauCeti.Polynomial.eval_monicOfCoeff]
  exact (mul_eq_zero.1 (show v ⟨0, hd⟩ * (w ^ d + ∑ j : Fin d, c j * w ^ (j : ℕ)) = 0 by
    linear_combination -(hlast.trans hpowd))).resolve_left hv0

private lemma exists_mulVec_eq_zero_iff_forall_submatrix_det_eq_zero {ι : Type*} [Finite ι]
    {d : ℕ} (M : Matrix ι (Fin d) ℂ) :
    (∃ v ≠ 0, M *ᵥ v = 0) ↔ ∀ σ : Fin d → ι, (M.submatrix σ id).det = 0 := by
  classical
  have := Fintype.ofFinite ι; constructor
  · rintro ⟨v, hv, hMv⟩ σ; by_contra hdet
    exact hv ((Matrix.mulVec_injective_of_det_ne_zero hdet) (by
      rw [Matrix.mulVec_zero]; ext i; simpa [Matrix.mulVec, dotProduct] using congrFun hMv (σ i)))
  · intro hdet; by_contra hno; push Not at hno
    let S : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range M.row)
    have hS : S = ⊤ := by
      by_contra hlt
      obtain ⟨φ, hφ0, hker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hlt)
      let v : Fin d → ℂ := fun j ↦ φ (Pi.single j 1)
      have hv : v ≠ 0 := fun hv0 ↦ hφ0 (LinearMap.ext fun x ↦ by
        have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℂ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [LinearMap.zero_apply, hx, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, show φ (Pi.single j 1) = v j from rfl, hv0, Pi.zero_apply, smul_zero])
      refine hno v hv (funext fun i ↦ ?_)
      have hri := hker (Submodule.subset_span (Set.mem_range_self i)); rw [LinearMap.mem_ker] at hri
      have hrow_eq : M.row i = ∑ j : Fin d, M i j • Pi.single j (1 : ℂ) := by
        ext j; simp [Matrix.row_apply, Finset.sum_apply, Pi.single_apply]
      rw [hrow_eq, map_sum] at hri; simpa [Matrix.mulVec, dotProduct, v, smul_eq_mul] using hri
    obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℂ M.row
    have : Finite κ := Finite.of_injective a ha_inj; have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = d := by simpa [Module.finrank_fin_fun] using
      (Module.finrank_eq_card_basis (Module.Basis.mk ha_li (ha_span.trans hS).ge)).symm
    let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    exact absurd (hdet (a ∘ e))
      (Matrix.nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row (ha_li.comp e e.injective)))

private lemma exists_common_root_monicOfCoeff_iff {d m : ℕ} (hd : 0 < d) (c : Fin d → ℂ)
    (S : Fin m → Polynomial ℂ) :
    (∃ w : ℂ, (TauCeti.Polynomial.monicOfCoeff c).eval w = 0 ∧
      ∀ ℓ : Fin m, (S ℓ).eval w = 0) ↔
      ∀ σ : Fin d → Fin m × Fin d,
        ((Matrix.of fun (p : Fin m × Fin d) (j : Fin d) ↦
          (Polynomial.aeval (companionMat c) (S p.1)) p.2 j).submatrix σ id).det = 0 := by
  let M : Matrix (Fin m × Fin d) (Fin d) ℂ :=
    Matrix.of fun p j ↦ (Polynomial.aeval (companionMat c) (S p.1)) p.2 j
  rw [← exists_mulVec_eq_zero_iff_forall_submatrix_det_eq_zero M]
  constructor
  · rintro ⟨w, hPw, hSw⟩; let v : Fin d → ℂ := fun j ↦ w ^ (j : ℕ)
    refine ⟨v, fun h0 ↦ by simpa [v] using congrFun h0 ⟨0, hd⟩, funext fun ⟨ℓ, i⟩ ↦ ?_⟩
    have hcomp := aeval_mulVec_of_mulVec_eq_smul (companionMat c)
      (companionMat_mulVec_vandermonde c w hPw) (S ℓ)
    change ((Polynomial.aeval (companionMat c) (S ℓ)) *ᵥ v) i = 0
    rw [hcomp, hSw ℓ, zero_smul, Pi.zero_apply]
  · rintro ⟨v, hv, hMv⟩
    let K : Submodule ℂ (Fin d → ℂ) := LinearMap.ker M.mulVecLin
    have : Nontrivial K := ⟨⟨⟨v, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hMv⟩,
      0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
    have hinv : ∀ u ∈ K, (companionMat c).mulVecLin u ∈ K := by
      intro u hu; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢; ext ⟨ℓ, i⟩
      have hℓ : (Polynomial.aeval (companionMat c) (S ℓ)) *ᵥ u = 0 :=
        funext fun r ↦ congrFun hu (ℓ, r)
      have hcomm : Polynomial.aeval (companionMat c) (S ℓ) * companionMat c =
          companionMat c * Polynomial.aeval (companionMat c) (S ℓ) := by
        calc _ = Polynomial.aeval (companionMat c) (S ℓ * Polynomial.X) := by
              rw [map_mul, Polynomial.aeval_X]
          _ = Polynomial.aeval (companionMat c) (Polynomial.X * S ℓ) := by rw [mul_comm]
          _ = _ := by rw [map_mul, Polynomial.aeval_X]
      exact congrFun (by rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hℓ,
        Matrix.mulVec_zero] : (Polynomial.aeval (companionMat c) (S ℓ)) *ᵥ
        (companionMat c *ᵥ u) = 0) i
    obtain ⟨w, hw⟩ := Module.End.exists_eigenvalue ((companionMat c).mulVecLin.restrict hinv)
    obtain ⟨u, hu⟩ := hw.exists_hasEigenvector
    have hu_val : u.val ≠ 0 := fun h ↦ hu.2 (Subtype.ext h)
    have hCu : companionMat c *ᵥ u.val = w • u.val := by
      simpa [LinearMap.restrict_apply, Matrix.mulVecLin_apply] using
        congrArg Subtype.val hu.apply_eq_smul
    refine ⟨w, eval_eq_zero_of_companionMat_mulVec_eq_smul hd c hu_val hCu, fun ℓ ↦ ?_⟩
    have hK0 : (Polynomial.aeval (companionMat c) (S ℓ)) *ᵥ u.val = 0 := funext fun i ↦ by
      have hmem := u.property; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      exact congrFun hmem (ℓ, i)
    have hsmul := aeval_mulVec_of_mulVec_eq_smul (companionMat c) hCu (S ℓ)
    rw [hK0] at hsmul; exact (smul_eq_zero.1 hsmul.symm).resolve_right hu_val

private lemma analyticOnNhd_companionMat_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {c : Fin d → E → ℂ} {U : Set E} (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) :
    ∀ k : ℕ, ∀ a b : Fin d, AnalyticOnNhd ℂ (fun x ↦ ((companionMat (fun i ↦ c i x) ^ k) a b)) U
  | 0, _, _ => by simp only [pow_zero, Matrix.one_apply]; exact analyticOnNhd_const
  | k + 1, a, b => by
    simp only [pow_succ, Matrix.mul_apply]
    refine Finset.analyticOnNhd_fun_sum _ fun l _ ↦ (analyticOnNhd_companionMat_pow hc k a l).mul ?_
    simp only [companionMat, Matrix.of_apply]
    split_ifs <;> [exact (hc b).neg; exact analyticOnNhd_const; exact analyticOnNhd_const]

private lemma analyticOnNhd_aeval_companionMat_det {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d m : ℕ} {c : Fin d → E → ℂ} {r : Fin m → Fin d → E → ℂ} {U : Set E}
    (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) (hr : ∀ ℓ i, AnalyticOnNhd ℂ (r ℓ i) U)
    (σ : Fin d → Fin m × Fin d) :
    AnalyticOnNhd ℂ (fun x ↦ ((Matrix.of fun (p : Fin m × Fin d) (j : Fin d) ↦
      (Polynomial.aeval (companionMat fun i ↦ c i x)
        (∑ i : Fin d, Polynomial.C (r p.1 i x) * Polynomial.X ^ (i : ℕ))) p.2 j).submatrix
      σ id).det) U := by
  have hentry (p : Fin m × Fin d) (j : Fin d) : AnalyticOnNhd ℂ (fun x ↦
      (Polynomial.aeval (companionMat fun i ↦ c i x)
        (∑ i : Fin d, Polynomial.C (r p.1 i x) * Polynomial.X ^ (i : ℕ))) p.2 j) U := by
    have heq : (fun x ↦ (Polynomial.aeval (companionMat fun i ↦ c i x)
        (∑ i : Fin d, Polynomial.C (r p.1 i x) * Polynomial.X ^ (i : ℕ))) p.2 j) =
        fun x ↦ ∑ i : Fin d, r p.1 i x * (companionMat (fun k ↦ c k x) ^ (i : ℕ)) p.2 j := by
      ext x; simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [heq]; exact Finset.analyticOnNhd_fun_sum _ fun i _ ↦
      (hr p.1 i).mul (analyticOnNhd_companionMat_pow hc (i : ℕ) p.2 j)
  have hdet : (fun x ↦ ((Matrix.of fun (p : Fin m × Fin d) (j : Fin d) ↦
      (Polynomial.aeval (companionMat fun i ↦ c i x)
        (∑ i : Fin d, Polynomial.C (r p.1 i x) * Polynomial.X ^ (i : ℕ))) p.2 j).submatrix
      σ id).det) = fun x ↦ ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℂ) *
        ∏ i : Fin d, (Polynomial.aeval (companionMat fun k ↦ c k x)
          (∑ k : Fin d, Polynomial.C (r (σ (π i)).1 k x) * Polynomial.X ^ (k : ℕ)))
            (σ (π i)).2 i := by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]; exact Finset.analyticOnNhd_fun_sum _ fun π _ ↦ analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hentry (σ (π i)) i)

private lemma norm_lt_of_eval_monicOfCoeff_eq_zero {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {c : Fin d → ℂ} (hc : ∑ i : Fin d, ‖c i‖ < ε ^ d)
    {w : ℂ} (hw : (TauCeti.Polynomial.monicOfCoeff c).eval w = 0) : ‖w‖ < ε := by
  by_contra! hle; rw [TauCeti.Polynomial.eval_monicOfCoeff, add_eq_zero_iff_eq_neg] at hw
  have hnorm : ‖w‖ ^ d ≤ ∑ i : Fin d, ‖c i‖ * ‖w‖ ^ (i : ℕ) := by
    rw [← norm_pow, hw, norm_neg]
    simpa [norm_pow] using norm_sum_le Finset.univ fun i : Fin d ↦ c i * w ^ (i : ℕ)
  rcases le_or_gt 1 ‖w‖ with hw1 | hw1
  · have hnorm' : ‖w‖ * ‖w‖ ^ (d - 1) ≤ (∑ i : Fin d, ‖c i‖) * ‖w‖ ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
      exact hnorm.trans ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw1 (Nat.le_pred_of_lt i.isLt)) (norm_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm)
    have hle1 : ‖w‖ ≤ ∑ i : Fin d, ‖c i‖ :=
      le_of_mul_le_mul_right hnorm' (pow_pos (lt_of_lt_of_le zero_lt_one hw1) _)
    linarith [pow_le_one₀ (n := d) hε0.le hε1]
  · have hnorm' : ε ^ d ≤ ∑ i : Fin d, ‖c i‖ :=
      (pow_le_pow_left₀ hε0.le hle d).trans (hnorm.trans (by
        simpa using Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) hw1.le) (norm_nonneg _)))
    linarith

private lemma continuousAt_finset_sum_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {c : Fin d → E → ℂ} {x₀ : E} (hc : ∀ i, AnalyticAt ℂ (c i) x₀) :
    ContinuousAt (fun x ↦ ∑ i : Fin d, ‖c i x‖) x₀ := by
  classical
  exact Finset.induction_on (Finset.univ : Finset (Fin d)) continuousAt_const fun i s hi ih ↦ by
    have heq : (fun x ↦ ∑ j ∈ insert i s, ‖c j x‖) = fun x ↦ ‖c i x‖ + ∑ j ∈ s, ‖c j x‖ :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]; exact ((hc i).continuousAt.norm).add ih

end CompanionElimination

/-! ### Compact complex-analytic sets are finite -/

section CompactFinite

private def finSuccCLE (k : ℕ) : (Fin (k + 1) → ℂ) ≃L[ℂ] ((Fin k → ℂ) × ℂ) where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  map_add' _ _ := Prod.ext (funext fun _ ↦ by simp) (by simp)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by simp) (by simp)
  left_inv x := Fin.snoc_init_self x
  right_inv p := by ext i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i ↦
    Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i

private lemma isComplexAnalyticSetIn_image_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) {s U : Set E} (hs : IsComplexAnalyticSetIn s U) :
    IsComplexAnalyticSetIn (e '' s) (e '' U) := by
  have hs' := isComplexAnalyticSetIn_iff.1 hs
  refine isComplexAnalyticSetIn_iff.2 ⟨image_mono hs'.1, fun y ⟨x, hxU, hy⟩ ↦ ?_⟩; subst hy
  have hpre : e '' s = e.symm ⁻¹' s := e.toEquiv.image_eq_preimage_symm s
  rw [hpre]
  exact (show ComplexAnalyticAt s (e.symm (e x)) by simpa using hs'.2 x hxU).preimage
    (e.symm.analyticAt (e x))

private lemma interior_eq_empty_of_isComplexAnalyticSetIn_complex
    {s U : Set ℂ} (hs : IsComplexAnalyticSetIn s U) (hc : IsCompact s) : interior s = ∅ := by
  by_contra hne; have hs' := isComplexAnalyticSetIn_iff.1 hs
  have hnu : interior s ≠ univ := fun hu ↦ by
    obtain ⟨R, hR⟩ := (hu ▸ hc.isBounded.subset interior_subset).subset_ball 0
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := hR (mem_univ _)
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hmem
    linarith [le_abs_self (max R 0 + 1), le_max_left R 0, le_max_right R 0]
  have hfr : (frontier (interior s)).Nonempty := by
    by_contra hfr0; rw [not_nonempty_iff_eq_empty] at hfr0
    have hcl : IsClosed (interior s) := closure_subset_iff_isClosed.1 fun z hz ↦ by
      by_contra hzi; have : z ∈ frontier (interior s) := ⟨hz, by rwa [interior_interior]⟩
      rw [hfr0] at this; exact this
    rcases isClopen_iff.1 ⟨hcl, isOpen_interior⟩ with h0 | hu
    · exact hne h0
    · exact hnu hu
  obtain ⟨w, hw_cl, hw_int⟩ := hfr; rw [interior_interior] at hw_int
  have hws : w ∈ s := hc.isClosed.closure_subset (closure_mono interior_subset hw_cl)
  obtain ⟨W, hWo, hwW, m, f, hf, hsW⟩ := (hs'.2 w (hs'.1 hws)).exists_isOpen
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo w hwW
  obtain ⟨p, hp_int, hp_ball⟩ := Metric.mem_closure_iff.1 hw_cl r hr; rw [dist_comm] at hp_ball
  have hp_ev (i : Fin m) : f i =ᶠ[𝓝 p] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hp_int, isOpen_ball.mem_nhds hp_ball] with y hyi hyb
    have hyW : y ∈ s ∩ W := ⟨interior_subset hyi, hrW hyb⟩; rw [hsW] at hyW; exact hyW.1 i
  have hall (i : Fin m) : EqOn (f i) 0 (ball w r) :=
    ((hf i).mono hrW).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball w r).isPreconnected hp_ball (hp_ev i)
  have hball_sub : ball w r ⊆ s := fun y hy ↦ by
    have hyW : y ∈ {z | ∀ i, f i z = 0} ∩ W := ⟨fun i ↦ hall i hy, hrW hy⟩
    rw [← hsW] at hyW; exact hyW.1
  exact hw_int (mem_interior.2 ⟨ball w r, hball_sub, isOpen_ball, mem_ball_self hr⟩)

private lemma finite_of_isComplexAnalyticSetIn_complex
    {s U : Set ℂ} (hs : IsComplexAnalyticSetIn s U) (hc : IsCompact s) : s.Finite := by
  classical
  have hs' := isComplexAnalyticSetIn_iff.1 hs
  have hint := interior_eq_empty_of_isComplexAnalyticSetIn_complex hs hc
  have hloc : ∀ z : s, ∃ V, IsOpen V ∧ z.val ∈ V ∧ s ∩ V = {z.val} := fun z ↦ by
    obtain ⟨W, hWo, hzW, m, f, hf, hsW⟩ := (hs'.2 z.val (hs'.1 z.property)).exists_isOpen
    have hnot : ∃ i₀ : Fin m, ¬ ∀ᶠ y in 𝓝 z.val, f i₀ y = 0 := by
      by_contra! hall
      have hnhds : s ∈ 𝓝 z.val := by
        filter_upwards [hWo.mem_nhds hzW, eventually_all.2 hall] with y hyW hyf
        have hymem : y ∈ {w | ∀ i, f i w = 0} ∩ W := ⟨hyf, hyW⟩
        rw [← hsW] at hymem; exact hymem.1
      have hz_int : z.val ∈ interior s := mem_interior_iff_mem_nhds.2 hnhds
      rw [hint] at hz_int; exact hz_int
    obtain ⟨i₀, hi₀⟩ := hnot
    obtain ⟨V₀, hV₀, hV₀o, hzV₀⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((hf i₀ z.val hzW).eventually_eq_zero_or_eventually_ne_zero.resolve_left hi₀))
    refine ⟨W ∩ V₀, hWo.inter hV₀o, ⟨hzW, hzV₀⟩, ?_⟩
    ext y; refine ⟨fun ⟨hys, hyW, hyV₀⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [mem_singleton_iff]; by_contra hne_z
      have hy0 : y ∈ s ∩ W := ⟨hys, hyW⟩; rw [hsW] at hy0; exact hV₀ hyV₀ hne_z (hy0.1 i₀)
    · rw [mem_singleton_iff.1 hy]; exact ⟨z.property, hzW, hzV₀⟩
  choose V hVo hzV hsV using hloc
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hVo fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hzV ⟨x, hx⟩⟩
  refine (t.image Subtype.val).finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hxt, hyV⟩ := mem_iUnion₂.1 (ht hy)
  exact Finset.mem_coe.2
    (Finset.mem_image.2 ⟨x, hxt, (hsV x ▸ ⟨hy, hyV⟩ : y ∈ ({x.val} : Set ℂ)).symm⟩)

private lemma infinite_ball_complex (t : ℂ) {ε : ℝ} (hε : 0 < ε) : (ball t ε).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ t + ((ε / (n + 2 : ℝ) : ℝ) : ℂ))
    (fun m n hmn ↦ ?_) fun n ↦ ?_
  · have hmul := (div_eq_div_iff (by positivity : (m : ℝ) + 2 ≠ 0)
      (by positivity : (n : ℝ) + 2 ≠ 0)).1 (Complex.ofReal_injective (add_left_cancel hmn))
    have hsub : ε * ((n : ℝ) + 2 - ((m : ℝ) + 2)) = 0 := by linear_combination hmul
    exact_mod_cast (by linarith [(mul_eq_zero.1 hsub).resolve_left hε.ne'] : (m : ℝ) = n)
  · rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by positivity)), div_lt_iff₀ (by positivity)]; nlinarith

private lemma finite_of_isComplexAnalyticSetIn_fin :
    ∀ n : ℕ, ∀ {s U : Set (Fin n → ℂ)},
      IsComplexAnalyticSetIn s U → IsCompact s → s.Finite
  | 0, s, _, _, _ => Set.toFinite s
  | k + 1, s, U, hs, hc => by
    classical
    let e := finSuccCLE k; let s' : Set ((Fin k → ℂ) × ℂ) := e '' s
    let U' : Set ((Fin k → ℂ) × ℂ) := e '' U
    have hs' := isComplexAnalyticSetIn_iff.1
      (isComplexAnalyticSetIn_image_continuousLinearEquiv e hs)
    have hc' : IsCompact s' := hc.image e.continuous
    have hslice_fin : ∀ x₀ : Fin k → ℂ, {t : ℂ | (x₀, t) ∈ s'}.Finite := fun x₀ ↦ by
      have hsx_an : IsComplexAnalyticSetIn {t : ℂ | (x₀, t) ∈ s'} {t : ℂ | (x₀, t) ∈ U'} :=
        isComplexAnalyticSetIn_iff.2 ⟨fun t ht ↦ hs'.1 ht, fun t ht ↦
          (hs'.2 (x₀, t) ht).preimage (analyticAt_const.prod analyticAt_id)⟩
      have hsx_bd : Bornology.IsBounded {t : ℂ | (x₀, t) ∈ s'} := by
        obtain ⟨R, hR⟩ := hc'.isBounded.subset_ball 0
        exact isBounded_iff_subset_ball 0 |>.2 ⟨R, fun t ht ↦
          (le_max_right (dist x₀ 0) (dist t 0)).trans_lt (hR ht)⟩
      exact finite_of_isComplexAnalyticSetIn_complex hsx_an (Metric.isCompact_of_isClosed_isBounded
        (hc'.isClosed.preimage (continuous_const.prodMk continuous_id)) hsx_bd)
    let π₁ : Set (Fin k → ℂ) := Prod.fst '' s'
    have hπ₁_comp : IsCompact π₁ := hc'.image continuous_fst
    have hπ₁_an : IsComplexAnalyticSet π₁ := by
      rw [isComplexAnalyticSet_iff_isClosed_and_forall_mem]
      refine ⟨hπ₁_comp.isClosed, fun x₀ _ ↦ ?_⟩
      let T : Finset ℂ := (hslice_fin x₀).toFinset
      have hT_mem (t : ℂ) : t ∈ T ↔ (x₀, t) ∈ s' := (hslice_fin x₀).mem_toFinset
      have hT_piece : ∀ t : T, ∃ (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ ∃ A : Set (Fin k → ℂ),
          ComplexAnalyticAt A x₀ ∧ ∀ x ∈ ball x₀ δ, (x ∈ A ↔ ∃ w ∈ ball t.val ε, (x, w) ∈ s') := by
        rintro ⟨t, htT⟩
        obtain ⟨W₀, hW₀o, hxtW₀, m, F, hF, hs'W₀⟩ :=
          (hs'.2 (x₀, t) (hs'.1 ((hT_mem t).1 htT))).exists_isOpen
        have hnot_all : ∃ ℓ₀ : Fin m, ¬ ∀ᶠ w in 𝓝 t, F ℓ₀ (x₀, w) = 0 := by
          by_contra! hall
          obtain ⟨r, hr, hrW₀⟩ := Metric.isOpen_iff.1 hW₀o (x₀, t) hxtW₀
          obtain ⟨ρ, hρ, hρev⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 hall)
          let ε₀ := min r ρ / 2; have hε₀ : 0 < ε₀ := half_pos (lt_min hr hρ)
          have hsub : ball t ε₀ ⊆ {w : ℂ | (x₀, w) ∈ s'} := fun w hw ↦ by
            have hwt : dist w t < ε₀ := mem_ball.1 hw
            have hw_r : dist w t < r :=
              hwt.trans_le ((half_le_self (lt_min hr hρ).le).trans (min_le_left _ _))
            have hmem' : (x₀, w) ∈ {p | ∀ ℓ, F ℓ p = 0} ∩ W₀ := ⟨fun ℓ ↦ hρev
              (hwt.trans_le ((half_le_self (lt_min hr hρ).le).trans (min_le_right _ _))) ℓ,
              hrW₀ (mem_ball.2 (by simpa [Prod.dist_eq] using hw_r))⟩
            rw [← hs'W₀] at hmem'; exact hmem'.1
          exact (infinite_ball_complex t hε₀).not_finite ((hslice_fin x₀).subset hsub)
        obtain ⟨ℓ₀, hℓ₀⟩ := hnot_all
        have hFℓ₀_an : AnalyticAt ℂ (F ℓ₀) (x₀, t) := hF ℓ₀ (x₀, t) hxtW₀
        let d : ℕ := analyticOrderNatAt (fun w ↦ F ℓ₀ (x₀, w)) t
        have hord_eq : analyticOrderAt (fun w ↦ F ℓ₀ (x₀, w)) t = d :=
          (Nat.cast_analyticOrderNatAt fun htop ↦ hℓ₀ (analyticOrderAt_eq_top.1 htop)).symm
        have hd_pos : 0 < d := by
          by_contra hd0; rw [Nat.eq_zero_of_not_pos hd0, Nat.cast_zero,
            (hFℓ₀_an.curry_right).analyticOrderAt_eq_zero] at hord_eq
          have hmem : (x₀, t) ∈ s' ∩ W₀ := ⟨(hT_mem t).1 htT, hxtW₀⟩
          rw [hs'W₀] at hmem; exact hord_eq (hmem.1 ℓ₀)
        obtain ⟨c, u, hc_an, hc0, hu_an, hu0, hprep⟩ :=
          hFℓ₀_an.exists_weierstrassPreparation hord_eq
        choose q r hq_an hr_an hdiv_eq using fun ℓ : Fin m ↦
          (hF ℓ (x₀, t) hxtW₀).exists_weierstrassDivision_monicOfCoeff hc_an hc0
        have hnhds_prod : W₀ ∩ {p | u p ≠ 0} ∩ {p | F ℓ₀ p =
            (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i p.1).eval (p.2 - t) * u p} ∩
            {p | ∀ ℓ : Fin m, F ℓ p =
              (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i p.1).eval (p.2 - t) * q ℓ p +
                ∑ i : Fin d, r ℓ i p.1 * (p.2 - t) ^ (i : ℕ)} ∈ 𝓝 (x₀, t) :=
          inter_mem (inter_mem (inter_mem (hW₀o.mem_nhds hxtW₀)
            (hu_an.continuousAt.eventually_ne hu0)) hprep) (eventually_all.2 hdiv_eq)
        rw [nhds_prod_eq] at hnhds_prod
        obtain ⟨A₁, hA₁, B₁, hB₁, hsub₁⟩ := Filter.mem_prod_iff.1 hnhds_prod
        obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.1 hB₁
        let ε : ℝ := min ε₁ 1; have hε0 : 0 < ε := lt_min hε₁ one_pos
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem hA₁
          (eventually_all.2 fun i ↦ (hc_an i).eventually_analyticAt))
          (eventually_all.2 fun ℓ ↦ eventually_all.2 fun i ↦ (hr_an ℓ i).eventually_analyticAt))
          ((continuousAt_finset_sum_norm hc_an).eventually
            (gt_mem_nhds (by simpa [hc0] using pow_pos hε0 d))))
        let detFun (σ : Fin d → Fin m × Fin d) (x : Fin k → ℂ) : ℂ :=
          ((Matrix.of fun (p : Fin m × Fin d) (j : Fin d) ↦
            (Polynomial.aeval (companionMat fun i ↦ c i x)
              (∑ i : Fin d, Polynomial.C (r p.1 i x) * Polynomial.X ^ (i : ℕ))) p.2 j).submatrix
            σ id).det
        let A : Set (Fin k → ℂ) := {x | ∀ σ : Fin d → Fin m × Fin d, detFun σ x = 0}
        have hA_an : ComplexAnalyticAt A x₀ := by
          rw [complexAnalyticAt_def]; let eσ := Fintype.equivFin (Fin d → Fin m × Fin d)
          refine ⟨ball x₀ δ, ball_mem_nhds x₀ hδ, Fintype.card (Fin d → Fin m × Fin d),
            fun idx ↦ detFun (eσ.symm idx), fun idx ↦ analyticOnNhd_aeval_companionMat_det
              (fun i x hx ↦ (hδ_sub hx).1.1.2 i) (fun ℓ i x hx ↦ (hδ_sub hx).1.2 ℓ i) _, ?_⟩
          ext x; simp only [mem_inter_iff, mem_ofPred_eq, A]
          exact ⟨fun ⟨hxA, hxb⟩ ↦ ⟨fun idx ↦ hxA (eσ.symm idx), hxb⟩,
            fun ⟨hσ, hxb⟩ ↦ ⟨fun σ ↦ by simpa using hσ (eσ σ), hxb⟩⟩
        refine ⟨δ, ε, hδ, hε0, A, hA_an, fun x hxδ ↦ ?_⟩
        change (∀ σ : Fin d → Fin m × Fin d, detFun σ x = 0) ↔ _
        rw [(exists_common_root_monicOfCoeff_iff hd_pos (fun i ↦ c i x)
          (fun ℓ ↦ ∑ i : Fin d, Polynomial.C (r ℓ i x) * Polynomial.X ^ (i : ℕ))).symm]
        have hbox_mem {y : ℂ} (hy : y ∈ ball t ε) :=
          hsub₁ (Set.mk_mem_prod (hδ_sub hxδ).1.1.1
            (hε₁_sub (mem_ball.2 ((mem_ball.1 hy).trans_le (min_le_left _ _)))))
        constructor
        · rintro ⟨w, hPw, hSw⟩
          have hw_ball : t + w ∈ ball t ε := by
            simpa [mem_ball, dist_eq_norm] using norm_lt_of_eval_monicOfCoeff_eq_zero hd_pos hε0
              (min_le_right _ _) (hδ_sub hxδ).2 hPw
          refine ⟨t + w, hw_ball, ?_⟩
          have hmem : (x, t + w) ∈ {p | ∀ ℓ, F ℓ p = 0} ∩ W₀ := ⟨fun ℓ ↦ by
            rw [(hbox_mem hw_ball).2 ℓ, add_sub_cancel_left, hPw, zero_mul, zero_add]
            have hsw := hSw ℓ; rw [← Polynomial.coe_evalRingHom, map_sum] at hsw
            simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X] using hsw, (hbox_mem hw_ball).1.1.1⟩
          rw [← hs'W₀] at hmem; exact hmem.1
        · rintro ⟨y, hy_ball, hxy⟩
          have hmem : (x, y) ∈ s' ∩ W₀ := ⟨hxy, (hbox_mem hy_ball).1.1.1⟩; rw [hs'W₀] at hmem
          have hPy : (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x).eval (y - t) = 0 :=
            (mul_eq_zero.1 ((hbox_mem hy_ball).1.2 ▸ hmem.1 ℓ₀)).resolve_right
              (hbox_mem hy_ball).1.1.2
          refine ⟨y - t, hPy, fun ℓ ↦ ?_⟩
          have h0 := hmem.1 ℓ; rw [(hbox_mem hy_ball).2 ℓ, hPy, zero_mul, zero_add] at h0
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X] using h0
      choose δ ε hδ hε A hA_an hA_eq using hT_piece
      let Ucov : Set ((Fin k → ℂ) × ℂ) := univ ×ˢ ⋃ t : T, ball t.val (ε t)
      have hK'_closed : IsClosed (Prod.fst '' (s' \ Ucov)) := ((hc'.of_isClosed_subset
        (hc'.isClosed.sdiff (isOpen_univ.prod (isOpen_iUnion fun t ↦ isOpen_ball)))
        sdiff_subset).image continuous_fst).isClosed
      have hx₀_not_K' : x₀ ∉ Prod.fst '' (s' \ Ucov) := by
        rintro ⟨⟨x, y⟩, ⟨hys, hnot⟩, rfl⟩
        exact hnot ⟨mem_univ _, mem_iUnion.2 ⟨⟨y, (hT_mem y).2 hys⟩, mem_ball_self (hε _)⟩⟩
      obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.1 hK'_closed.isOpen_compl x₀ hx₀_not_K'
      refine (ComplexAnalyticAt.biUnion (Finset.finite_toSet (Finset.univ : Finset T))
        fun t _ ↦ hA_an t).congr ?_
      filter_upwards [inter_mem (ball_mem_nhds x₀ hδ')
        (iInter_mem.2 fun t ↦ ball_mem_nhds x₀ (hδ t))] with x ⟨hxδ', hx_inter⟩
      simp only [mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, hxt⟩; obtain ⟨y, _, hys'⟩ := (hA_eq t x (mem_iInter.1 hx_inter t)).1 hxt
        exact ⟨(x, y), hys', rfl⟩
      · rintro ⟨⟨x', y⟩, hys', rfl⟩
        have hy_cov : (x', y) ∈ Ucov := by
          by_contra hnot; exact hδ'_sub hxδ' ⟨(x', y), ⟨hys', hnot⟩, rfl⟩
        obtain ⟨t, ht⟩ := mem_iUnion.1 hy_cov.2
        exact ⟨t, (hA_eq t x' (mem_iInter.1 hx_inter t)).2 ⟨y, ht, hys'⟩⟩
    have hπ₁_fin : π₁.Finite := finite_of_isComplexAnalyticSetIn_fin k
      (isComplexAnalyticSetIn_univ_iff.2 hπ₁_an) hπ₁_comp
    have hs'_sub : s' ⊆ ⋃ x ∈ π₁, (fun t ↦ (x, t)) '' {t : ℂ | (x, t) ∈ s'} :=
      fun ⟨x, y⟩ hxy ↦ mem_biUnion ⟨(x, y), hxy, rfl⟩ ⟨y, hxy, rfl⟩
    exact ((hπ₁_fin.biUnion fun x _ ↦ (hslice_fin x).image _).subset hs'_sub).of_finite_image
      e.injective.injOn

/-- Every compact subset of a finite-dimensional complex normed space `E` that is complex-analytic
in an open neighborhood `U` is finite. -/
theorem isComplexAnalyticSetIn_finite_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {s U : Set E} (hs : IsComplexAnalyticSetIn s U) (hU : IsOpen U) (hc : IsCompact s) :
    s.Finite := by
  have _ : IsOpen U := hU
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact (finite_of_isComplexAnalyticSetIn_fin (Module.finrank ℂ E)
    (isComplexAnalyticSetIn_image_continuousLinearEquiv e hs)
    (hc.image e.continuous)).of_finite_image e.injective.injOn

/-- Every compact global complex-analytic subset of a finite-dimensional complex normed space `E`
is finite. -/
theorem isComplexAnalyticSet_finite_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {s : Set E} (hs : IsComplexAnalyticSet s) (hc : IsCompact s) : s.Finite :=
  isComplexAnalyticSetIn_finite_of_isCompact (isComplexAnalyticSetIn_univ_iff.2 hs)
    isOpen_univ hc

end CompactFinite

/-! ### Analytic function ring on a ball and Schur-complement derivative injectivity -/

section IsolatedFiberHelpers

private def analyticBallSubring (k : ℕ) (r : ℝ) :
    Subring (Metric.ball (0 : Fin k → ℂ) r → ℂ) where
  carrier := {φ | ∃ f : (Fin k → ℂ) → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 r) ∧ ∀ x, φ x = f x.val}
  mul_mem' := by
    rintro _ _ ⟨_, hf, hfe⟩ ⟨_, hg, hge⟩; exact ⟨_, hf.mul hg, fun x ↦ by simp [hfe, hge]⟩
  one_mem' := ⟨fun _ ↦ 1, analyticOnNhd_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, hf, hfe⟩ ⟨_, hg, hge⟩; exact ⟨_, hf.add hg, fun x ↦ by simp [hfe, hge]⟩
  zero_mem' := ⟨fun _ ↦ 0, analyticOnNhd_const, fun _ ↦ rfl⟩
  neg_mem' := by rintro _ ⟨_, hf, hfe⟩; exact ⟨_, hf.neg, fun x ↦ by simp [hfe]⟩

private def AnalyticBallRing (k : ℕ) (r : ℝ) : Type := ↥(analyticBallSubring k r)

private instance instCommRingAnalyticBallRing (k : ℕ) (r : ℝ) : CommRing (AnalyticBallRing k r) :=
  inferInstanceAs (CommRing ↥(analyticBallSubring k r))

private def analyticBallEval (k : ℕ) (r : ℝ) (x : Metric.ball (0 : Fin k → ℂ) r) :
    AnalyticBallRing k r →+* ℂ where
  toFun φ := φ.val x; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private lemma analyticBallRing_eqOn_zero_of_mul_eq_zero {k : ℕ} {r : ℝ}
    (a b : AnalyticBallRing k r) (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hx₀ : ∃ x : Metric.ball (0 : Fin k → ℂ) r, a.val x ≠ 0 := by
      by_contra! h0; exact ha (Subtype.ext (funext h0))
    obtain ⟨x₀, hx₀⟩ := hx₀; obtain ⟨fa, hfa, hfa_eq⟩ := a.property; obtain ⟨fb, hfb, hfb_eq⟩ :=
        b.property
    have hev : fb =ᶠ[𝓝 x₀.val] 0 := by
      filter_upwards [inter_mem ((hfa x₀.val x₀.property).continuousAt.eventually_ne
        (by simpa [hfa_eq x₀] using hx₀)) (isOpen_ball.mem_nhds x₀.property)] with x ⟨hxfa, hxb⟩
      have h0 : a.val ⟨x, hxb⟩ * b.val ⟨x, hxb⟩ = 0 := congrFun (congrArg Subtype.val hab) ⟨x, hxb⟩
      rw [hfa_eq ⟨x, hxb⟩, hfb_eq ⟨x, hxb⟩] at h0; exact (mul_eq_zero.1 h0).resolve_left hxfa
    exact Subtype.ext (funext fun x ↦ by
      rw [hfb_eq x]; exact hfb.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 r).isPreconnected x₀.property hev x.property)

private instance instNoZeroDivisorsAnalyticBallRing (k : ℕ) (r : ℝ) :
    NoZeroDivisors (AnalyticBallRing k r) := ⟨analyticBallRing_eqOn_zero_of_mul_eq_zero _ _⟩

private instance instIsDomainAnalyticBallRing (k : ℕ) (r : ℝ) [hr : Fact (0 < r)] :
    IsDomain (AnalyticBallRing k r) := by
  have : Nontrivial (AnalyticBallRing k r) := ⟨⟨1, 0, fun h ↦
    one_ne_zero (congrFun (congrArg Subtype.val h) ⟨0, mem_ball_self hr.out⟩)⟩⟩
  exact NoZeroDivisors.to_isDomain _

private instance instCharZeroAnalyticBallRing (k : ℕ) (r : ℝ) [hr : Fact (0 < r)] :
    CharZero (AnalyticBallRing k r) :=
  charZero_of_inj_zero fun n hn ↦ by
    have h0 : analyticBallEval k r ⟨0, mem_ball_self hr.out⟩ (n : AnalyticBallRing k r) = 0 := by
      rw [hn, map_zero]
    rw [map_natCast] at h0; exact_mod_cast h0

private lemma exists_ne_zero_injective_fderiv_of_shear {k a : ℕ} (ha : 1 ≤ a) {x₂ : Fin k → ℂ}
    {H₁ : (Fin k → ℂ) × ℂ → Fin k → ℂ} {H₂ : (Fin k → ℂ) × ℂ → ℂ} {h : (Fin k → ℂ) × ℂ → ℂ}
    (hH₁ : AnalyticAt ℂ H₁ (x₂, 0)) (hH₂ : AnalyticAt ℂ H₂ (x₂, 0)) (hh : AnalyticAt ℂ h (x₂, 0))
    (hh0 : h (x₂, 0) ≠ 0) (hH₂_eq : H₂ =ᶠ[𝓝 (x₂, 0)] fun p ↦ p.2 ^ a * h p)
    (hA₀ : Function.Injective ((fderiv ℂ H₁ (x₂, 0)).comp (.inl ℂ (Fin k → ℂ) ℂ)))
    {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) :
    ∃ w ∈ W, w ≠ 0 ∧ AnalyticAt ℂ H₁ (x₂, w) ∧ AnalyticAt ℂ H₂ (x₂, w) ∧
      Function.Injective (fderiv ℂ (fun p ↦ (H₁ p, H₂ p)) (x₂, w)) := by
  let E := Fin k → ℂ
  let A : ℂ → E →L[ℂ] E := fun w ↦ (fderiv ℂ H₁ (x₂, w)).comp (.inl ℂ E ℂ)
  let b : ℂ → E := fun w ↦ fderiv ℂ H₁ (x₂, w) (0, 1)
  let ctilde : ℂ → E →L[ℂ] ℂ := fun w ↦ (fderiv ℂ h (x₂, w)).comp (.inl ℂ E ℂ)
  let dtilde : ℂ → ℂ := fun w ↦ (a : ℂ) * h (x₂, w) + w * fderiv ℂ h (x₂, w) (0, 1)
  have hA₀_bij : Function.Bijective (A 0).toLinearMap :=
    ⟨hA₀, LinearMap.injective_iff_surjective.1 hA₀⟩
  let E₀ : E ≃L[ℂ] E :=
    { LinearEquiv.ofBijective (A 0).toLinearMap hA₀_bij with
      continuous_toFun := (A 0).continuous
      continuous_invFun := LinearMap.continuous_of_finiteDimensional
        (LinearEquiv.ofBijective (A 0).toLinearMap hA₀_bij).symm.toLinearMap }
  let u₀ : (E →L[ℂ] E)ˣ :=
    { val := A 0, inv := E₀.symm.toContinuousLinearMap,
      val_inv := ContinuousLinearMap.ext fun v ↦ E₀.apply_symm_apply v,
      inv_val := ContinuousLinearMap.ext fun v ↦ E₀.symm_apply_apply v }
  have hxw : ContinuousAt (fun w : ℂ ↦ (x₂, w)) 0 := continuousAt_const.prodMk continuousAt_id
  have hA_cont : ContinuousAt A 0 := ((ContinuousLinearMap.compL ℂ E (E × ℂ) E).flip
    (.inl ℂ E ℂ)).continuous.continuousAt.comp (hH₁.fderiv.continuousAt.comp hxw)
  have hb_cont : ContinuousAt b 0 :=
    (ContinuousLinearMap.apply ℂ E ((0 : E), (1 : ℂ))).continuous.continuousAt.comp
      (hH₁.fderiv.continuousAt.comp hxw)
  have hc_cont : ContinuousAt ctilde 0 := ((ContinuousLinearMap.compL ℂ E (E × ℂ) ℂ).flip
    (.inl ℂ E ℂ)).continuous.continuousAt.comp (hh.fderiv.continuousAt.comp hxw)
  have hd_cont : ContinuousAt dtilde 0 := (continuousAt_const.mul (hh.continuousAt.comp hxw)).add
    (continuousAt_id.mul (((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ)) :
      (E × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ).continuous.continuousAt).comp (hh.fderiv.continuousAt.comp hxw)))
  let S : ℂ → ℂ := fun w ↦ dtilde w - w * ctilde w (Ring.inverse (A w) (b w))
  have hS_cont : ContinuousAt S 0 := hd_cont.sub (continuousAt_id.mul
    (hc_cont.clm_apply (((NormedRing.inverse_continuousAt u₀).comp_of_eq hA_cont rfl).clm_apply
      hb_cont)))
  have hS0 : S 0 ≠ 0 := by
    simpa [S, dtilde] using mul_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)) hh0
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem hW
    ((hA_cont.eventually (Units.isOpen.mem_nhds ⟨u₀, rfl⟩)).and ((hS_cont.eventually_ne hS0).and
    (((continuousAt_const.prodMk continuousAt_id).eventually hH₁.eventually_analyticAt).and
    (((continuousAt_const.prodMk continuousAt_id).eventually hH₂.eventually_analyticAt).and
    (((continuousAt_const.prodMk continuousAt_id).eventually hh.eventually_analyticAt).and
    ((continuousAt_const.prodMk continuousAt_id).eventually (hH₂_eq.fderiv (𝕜 := ℂ)))))))))
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hw_ne : w ≠ 0 := by simp [w, hr.ne']
  obtain ⟨hwW, hw_unit, hSw, hH₁w, hH₂w, hhw, hfd_eq⟩ := hr_sub hw_ball
  simp only [id_eq] at hH₁w hH₂w hhw hfd_eq
  refine ⟨w, hwW, hw_ne, hH₁w, hH₂w, ?_⟩; rw [injective_iff_map_eq_zero]; intro ⟨dx, dw⟩ hzero
  rw [(hH₁w.differentiableAt.hasFDerivAt.prodMk hH₂w.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.prod_apply] at hzero
  have hsplit : (dx, dw) = ContinuousLinearMap.inl ℂ E ℂ dx + dw • ((0 : E), (1 : ℂ)) :=
    Prod.ext (by simp) (by simp)
  have h1 : A w dx + dw • b w = 0 := by
    have hfst := congrArg Prod.fst hzero; rwa [hsplit, map_add, map_smul] at hfst
  have hdx : dx = - (dw • Ring.inverse (A w) (b w)) := by
    obtain ⟨uw, huw⟩ := hw_unit
    have hinv_mul : Ring.inverse (A w) (A w dx) = dx := by
      simpa using congrArg (fun T : E →L[ℂ] E ↦ T dx)
        (by rw [← huw, Ring.inverse_unit, uw.inv_mul] : Ring.inverse (A w) * A w = 1)
    have hinv_eq := congrArg (fun v : E ↦ Ring.inverse (A w) v) h1
    rw [map_add, map_smul, map_zero, hinv_mul] at hinv_eq; exact eq_neg_of_add_eq_zero_left hinv_eq
  have h2 : fderiv ℂ H₂ (x₂, w) (dx, dw) = 0 := congrArg Prod.snd hzero
  have hpow_w := (hasFDerivAt_pow a : HasFDerivAt (fun t : ℂ ↦ t ^ a) _ w).comp (x₂, w)
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (.snd ℂ E ℂ) (x₂, w))
  have hmul_deriv : HasFDerivAt (fun p : E × ℂ ↦ p.2 ^ a * h p)
      ((x₂, w).2 ^ a • fderiv ℂ h (x₂, w) +
        h (x₂, w) • ((a • w ^ (a - 1)) • ContinuousLinearMap.snd ℂ E ℂ)) (x₂, w) :=
    hpow_w.mul hhw.differentiableAt.hasFDerivAt
  rw [hfd_eq, hmul_deriv.fderiv] at h2
  have h2_calc : w ^ (a - 1) * S w * dw = 0 := by
    have hw_pow : w ^ a = w ^ (a - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel ha]
    have hfh : fderiv ℂ h (x₂, w) (dx, dw) = ctilde w dx + dw * fderiv ℂ h (x₂, w) (0, 1) := by
      rw [show fderiv ℂ h (x₂, w) (dx, dw) =
        fderiv ℂ h (x₂, w) (ContinuousLinearMap.inl ℂ E ℂ dx + dw • ((0 : E), (1 : ℂ))) from
        congrArg _ hsplit, map_add, map_smul, smul_eq_mul]; rfl
    have h2' : w ^ a * (ctilde w dx + dw * fderiv ℂ h (x₂, w) (0, 1)) +
        h (x₂, w) * ((a : ℂ) * w ^ (a - 1) * dw) = 0 := by
      simpa [hfh, smul_eq_mul, mul_assoc] using h2
    rw [hdx, map_neg, map_smul, smul_eq_mul, hw_pow] at h2'; linear_combination h2'
  have hdw : dw = 0 := (mul_eq_zero.1 h2_calc).resolve_left (mul_ne_zero (pow_ne_zero _ hw_ne) hSw)
  rw [hdw, zero_smul, neg_zero] at hdx; simp [hdx, hdw]

private lemma exists_monic_weierstrass_factor_data {k d : ℕ} (hd : 0 < d) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂_le : r₂ ≤ 1) {c : Fin d → (Fin k → ℂ) → ℂ}
    (hc_on : ∀ i : Fin d, AnalyticOnNhd ℂ (c i) (ball 0 r₁))
    (hroot_sum : ∀ x ∈ ball (0 : Fin k → ℂ) r₁, ∑ i : Fin d, ‖c i x‖ < r₂ ^ d) :
    ∃ (a d_Q d_S : ℕ) (sFun : (Fin k → ℂ) → ℂ)
      (qCoeff : Fin (d_Q + 1) → (Fin k → ℂ) → ℂ)
      (sCoeff : Fin (d_S + 1) → (Fin k → ℂ) → ℂ) (x₁ : Fin k → ℂ) (t₁ : ℂ),
      1 ≤ a ∧ AnalyticOnNhd ℂ sFun (ball 0 r₁) ∧
      (∀ i, AnalyticOnNhd ℂ (qCoeff i) (ball 0 r₁)) ∧
      (∀ i, AnalyticOnNhd ℂ (sCoeff i) (ball 0 r₁)) ∧
      x₁ ∈ ball (0 : Fin k → ℂ) r₁ ∧ t₁ ∈ ball (0 : ℂ) r₂ ∧ sFun x₁ ≠ 0 ∧
      (∑ i : Fin (d_Q + 1), qCoeff i x₁ * t₁ ^ (i : ℕ)) = 0 ∧
      (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x₁).eval t₁ = 0 ∧
      (∑ i : Fin (d_S + 1), sCoeff i x₁ * t₁ ^ (i : ℕ)) ≠ 0 ∧
      (∑ i : Fin (d_Q + 1), qCoeff i x₁ * ((i : ℕ) * t₁ ^ ((i : ℕ) - 1))) ≠ 0 ∧
      ∀ x ∈ ball (0 : Fin k → ℂ) r₁, ∀ t : ℂ,
        sFun x ^ (a + 1) * (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x).eval t =
          (∑ i : Fin (d_Q + 1), qCoeff i x * t ^ (i : ℕ)) ^ a *
            (∑ i : Fin (d_S + 1), sCoeff i x * t ^ (i : ℕ)) := by
  classical
  have : Fact (0 < r₁) := ⟨hr₁⟩
  let R := AnalyticBallRing k r₁; let K := FractionRing R
  let cR : Fin d → R := fun i ↦ ⟨fun x ↦ c i x.val, c i, hc_on i, fun _ ↦ rfl⟩
  let P_R : Polynomial R := TauCeti.Polynomial.monicOfCoeff cR
  let P_K : Polynomial K := P_R.map (algebraMap R K)
  have hP_K_monic : P_K.Monic := (TauCeti.Polynomial.monic_monicOfCoeff cR).map _
  have hP_K_deg : P_K.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K),
      TauCeti.Polynomial.natDegree_monicOfCoeff]
  obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega) hP_K_monic.ne_zero
  let Q : Polynomial K := Polynomial.C Q₀.leadingCoeff⁻¹ * Q₀
  have hQ₀_lc : Q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ₀_irr.ne_zero
  have hQ_assoc : Associated Q₀ Q :=
    ⟨(Polynomial.isUnit_C.2 (inv_ne_zero hQ₀_lc).isUnit).unit, mul_comm _ _⟩
  have hQ_irr : Irreducible Q := hQ_assoc.irreducible hQ₀_irr
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hQ₀_lc]
  have hQ_deg : 1 ≤ Q.natDegree := by
    by_contra! hlt; exact hQ_irr.not_isUnit
      (Polynomial.eq_one_of_monic_natDegree_zero hQ_monic (Nat.lt_one_iff.1 hlt) ▸ isUnit_one)
  have hndvd_top : ¬ Q ^ (d + 1) ∣ P_K := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_K_monic.ne_zero
    rw [hP_K_deg, Polynomial.natDegree_pow] at hle; nlinarith
  let expSet : Finset ℕ := (Finset.range (d + 1)).filter fun n ↦ Q ^ n ∣ P_K
  have h1_mem : 1 ∈ expSet := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    by simpa using hQ_assoc.symm.dvd.trans hQ₀_dvd⟩
  let a : ℕ := expSet.max' ⟨1, h1_mem⟩
  have ha_pos : 1 ≤ a := Finset.le_max' expSet 1 h1_mem
  have ha_ndvd : ¬ Q ^ (a + 1) ∣ P_K := fun hdvd ↦ by
    have ha_lt : a < d := by
      by_contra! hle
      exact hndvd_top (le_antisymm (Nat.lt_succ_iff.1 (Finset.mem_range.1
        (Finset.mem_filter.1 (Finset.max'_mem _ _)).1)) hle ▸ hdvd)
    exact Nat.not_succ_le_self a (Finset.le_max' expSet (a + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hdvd⟩))
  obtain ⟨S_rem, hP_fac⟩ := (Finset.mem_filter.1 (Finset.max'_mem _ ⟨1, h1_mem⟩)).2
  have hndvd_S : ¬ Q ∣ S_rem := fun ⟨T, hT⟩ ↦ ha_ndvd ⟨T, by rw [hP_fac, hT]; ring⟩
  have hndvd_dQ : ¬ Q ∣ Polynomial.derivative Q := fun hq ↦ hQ_irr.not_isUnit <| by
    obtain ⟨u, v, huv⟩ := (Polynomial.separable_def Q).1 hQ_irr.separable
    obtain ⟨w, hw⟩ := hq; exact isUnit_of_dvd_one ⟨u + v * w, by rw [← huv, hw]; ring⟩
  obtain ⟨U, V, hbez⟩ := hQ_irr.coprime_iff_not_dvd.2
    (mt hQ_irr.prime.dvd_or_dvd (not_or.2 ⟨hndvd_S, hndvd_dQ⟩))
  let d_max : ℕ := max (max Q.natDegree S_rem.natDegree) (max U.natDegree V.natDegree)
  let polys : Fin 4 → Polynomial K := ![Q, S_rem, U, V]
  obtain ⟨s, hs_int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun idx : Fin 4 × Fin (d_max + 1) ↦ (polys idx.1).coeff idx.2.val)
  choose α hα using hs_int
  let mkPoly (t : Fin 4) : Polynomial R :=
    ∑ i : Fin (d_max + 1), Polynomial.C (α (t, i)) * Polynomial.X ^ (i : ℕ)
  let Q_R := mkPoly 0; let S_R := mkPoly 1; let U_R := mkPoly 2; let V_R := mkPoly 3
  have hmk_map (t : Fin 4) (ht_deg : (polys t).natDegree ≤ d_max) :
      (mkPoly t).map (algebraMap R K) = Polynomial.C (algebraMap R K s.val) * polys t := by
    ext n; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hn : n < d_max + 1
    · have hcoeff : (mkPoly t).coeff n = α (t, ⟨n, hn⟩) := by
        simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single ⟨n, hn⟩ (fun i _ hi ↦
          ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hi) (by simp)]; simp
      rw [hcoeff]; simpa [Algebra.smul_def] using hα (t, ⟨n, hn⟩)
    · have hcoeff0 : (mkPoly t).coeff n = 0 := by
        simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd h (by omega)
      rw [hcoeff0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ht_deg (by omega)), mul_zero]
  have hQ_map := hmk_map 0 (by simp [d_max, polys])
  have hS_map := hmk_map 1 (by simp [d_max, polys])
  have hU_map := hmk_map 2 (by simp [d_max, polys])
  have hV_map := hmk_map 3 (by simp [d_max, polys])
  rw [show polys 0 = Q from rfl] at hQ_map; rw [show polys 1 = S_rem from rfl] at hS_map
  rw [show polys 2 = U from rfl] at hU_map; rw [show polys 3 = V from rfl] at hV_map
  have hP_rel : Polynomial.C s.val ^ (a + 1) * P_R = Q_R ^ a * S_R :=
    Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) <| by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
      rw [hQ_map, hS_map, show P_R.map (algebraMap R K) = P_K from rfl, hP_fac]; ring
  have hbez_R : (Polynomial.C s.val * U_R) * Q_R +
      V_R * S_R * Polynomial.derivative Q_R = Polynomial.C (s.val ^ 3) :=
    Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) <| by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      rw [hU_map, hQ_map, hV_map, hS_map, ← Polynomial.derivative_map, hQ_map,
        show Polynomial.derivative (Polynomial.C (algebraMap R K s.val) * Q) =
          Polynomial.C (algebraMap R K s.val) * Polynomial.derivative Q by simp]
      calc _ = Polynomial.C (algebraMap R K s.val) ^ 3 *
          (U * Q + V * (S_rem * Polynomial.derivative Q)) := by ring
        _ = Polynomial.C (algebraMap R K (s.val ^ 3)) := by
          rw [hbez, mul_one, map_pow, ← Polynomial.C_pow]
  let d_Q := Q.natDegree
  have hQ_R_lead : Q_R.coeff d_Q = s.val := IsFractionRing.injective R K <| by
    rw [← Polynomial.coeff_map, hQ_map, Polynomial.coeff_C_mul, hQ_monic.coeff_natDegree, mul_one]
  have hQ_R_hi : ∀ j, d_Q < j → Q_R.coeff j = 0 := fun j hj ↦ IsFractionRing.injective R K <| by
    rw [← Polynomial.coeff_map, hQ_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero, map_zero]
  obtain ⟨x₁, hx₁_ne⟩ : ∃ x₁ : ball (0 : Fin k → ℂ) r₁, s.val.val x₁ ≠ 0 := by
    by_contra! h0; exact (nonZeroDivisors.coe_ne_zero s) (Subtype.ext (funext h0))
  obtain ⟨sFun, hsFun_an, hsFun_eq⟩ := s.val.property
  choose qCoeff hqCoeff_an hqCoeff_eq using fun i : Fin (d_Q + 1) ↦ (Q_R.coeff i.val).property
  choose sCoeff hsCoeff_an hsCoeff_eq using fun i : Fin (d_max + 1) ↦ (S_R.coeff i.val).property
  let ev₁ := analyticBallEval k r₁ x₁; let Q_x₁ : Polynomial ℂ := Q_R.map ev₁
  have hQ_x₁_deg : Q_x₁.natDegree = d_Q := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ by
      rw [Polynomial.coeff_map, hQ_R_hi j hj, map_zero])
    (by rw [Polynomial.coeff_map, hQ_R_lead]; exact hx₁_ne)
  obtain ⟨t₁, ht₁_root⟩ := IsAlgClosed.exists_root Q_x₁ (by
    have hne0 : Q_x₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hQ_x₁_deg]; exact hQ_deg)
    rw [Polynomial.degree_eq_natDegree hne0, hQ_x₁_deg]; exact Nat.cast_ne_zero.2 (by omega))
  have hQ_eval (x : Fin k → ℂ) (hx : x ∈ ball (0 : Fin k → ℂ) r₁) (t : ℂ) :
      (∑ i : Fin (d_Q + 1), qCoeff i x * t ^ (i : ℕ)) =
        (Q_R.map (analyticBallEval k r₁ ⟨x, hx⟩)).eval t := by
    have hdeg_le : (Q_R.map (analyticBallEval k r₁ ⟨x, hx⟩)).natDegree ≤ d_Q :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ by
        rw [Polynomial.coeff_map, hQ_R_hi j hj, map_zero]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Polynomial.coeff_map]
    change qCoeff i x * t ^ (i : ℕ) = (Q_R.coeff (i : ℕ)).val ⟨x, hx⟩ * t ^ (i : ℕ)
    rw [hqCoeff_eq i ⟨x, hx⟩]
  have hS_eval (x : Fin k → ℂ) (hx : x ∈ ball (0 : Fin k → ℂ) r₁) (t : ℂ) :
      (∑ i : Fin (d_max + 1), sCoeff i x * t ^ (i : ℕ)) =
        (S_R.map (analyticBallEval k r₁ ⟨x, hx⟩)).eval t := by
    have hdeg_le : (S_R.map (analyticBallEval k r₁ ⟨x, hx⟩)).natDegree ≤ d_max :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ by
        rw [Polynomial.coeff_map]; have hj0 : S_R.coeff j = 0 := by
          simp only [S_R, mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd h (by omega)
        rw [hj0, map_zero]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Polynomial.coeff_map]
    change sCoeff i x * t ^ (i : ℕ) = (S_R.coeff (i : ℕ)).val ⟨x, hx⟩ * t ^ (i : ℕ)
    rw [hsCoeff_eq i ⟨x, hx⟩]
  have hrel_eval (x : Fin k → ℂ) (hx : x ∈ ball (0 : Fin k → ℂ) r₁) (t : ℂ) :
      sFun x ^ (a + 1) * (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x).eval t =
        (∑ i : Fin (d_Q + 1), qCoeff i x * t ^ (i : ℕ)) ^ a *
          (∑ i : Fin (d_max + 1), sCoeff i x * t ^ (i : ℕ)) := by
    let ev := analyticBallEval k r₁ ⟨x, hx⟩
    have h0 := congrArg (fun P : Polynomial R ↦ (P.map ev).eval t) hP_rel
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C] at h0
    have hPR_eq : P_R.map ev = TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x := by
      rw [TauCeti.Polynomial.map_monicOfCoeff]; congr 1
    rw [hPR_eq, show ev s.val = sFun x from hsFun_eq ⟨x, hx⟩] at h0
    rw [hQ_eval x hx t, hS_eval x hx t]; exact h0
  have hP_x₁_root : (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x₁.val).eval t₁ = 0 := by
    have h0 := hrel_eval x₁.val x₁.property t₁
    rw [hQ_eval x₁.val x₁.property t₁, show (Q_R.map ev₁).eval t₁ = 0 from ht₁_root,
      zero_pow (by omega), zero_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left
      (pow_ne_zero _ (by simpa [hsFun_eq x₁] using hx₁_ne))
  have ht₁_ball : t₁ ∈ ball (0 : ℂ) r₂ := by
    rw [mem_ball_zero_iff]
    exact norm_lt_of_eval_monicOfCoeff_eq_zero hd hr₂ hr₂_le
        (hroot_sum x₁.val x₁.property) hP_x₁_root
  have hprod_ne : (S_R.map ev₁).eval t₁ * (Polynomial.derivative Q_x₁).eval t₁ ≠ 0 := by
    have h0 := congrArg (fun P : Polynomial R ↦ (P.map ev₁).eval t₁) hbez_R
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at h0
    rw [show (Q_R.map ev₁).eval t₁ = 0 from ht₁_root, mul_zero, zero_add] at h0; intro hmul0
    have h0' : (V_R.map ev₁).eval t₁ *
        ((S_R.map ev₁).eval t₁ * (Polynomial.derivative Q_x₁).eval t₁) = ev₁ (s.val ^ 3) := by
      simpa [Q_x₁, mul_assoc] using h0
    rw [hmul0, mul_zero, map_pow] at h0'; exact pow_ne_zero 3 hx₁_ne h0'.symm
  have hder_eq : (∑ i : Fin (d_Q + 1), qCoeff i x₁.val * ((i : ℕ) * t₁ ^ ((i : ℕ) - 1))) =
      (Polynomial.derivative Q_x₁).eval t₁ := by
    have hQ_sum : Q_x₁ =
        ∑ i : Fin (d_Q + 1), Polynomial.C (Q_x₁.coeff i.val) * Polynomial.X ^ (i : ℕ) := by
      conv_lhs => rw [Polynomial.as_sum_range' Q_x₁ (d_Q + 1) (Nat.lt_succ_of_le hQ_x₁_deg.le)]
      simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]; rw [Finset.sum_range]
    conv_rhs => rw [hQ_sum, Polynomial.derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← hqCoeff_eq i x₁, mul_assoc,
      Polynomial.coeff_map]; rfl
  refine ⟨a, d_Q, d_max, sFun, qCoeff, sCoeff, x₁.val, t₁, ha_pos, hsFun_an, hqCoeff_an, hsCoeff_an,
    x₁.property, ht₁_ball, by simpa [hsFun_eq x₁] using hx₁_ne,
    by simpa [hQ_eval x₁.val x₁.property t₁] using ht₁_root, hP_x₁_root,
    by simpa [hS_eval x₁.val x₁.property t₁] using left_ne_zero_of_mul hprod_ne,
    hder_eq ▸ right_ne_zero_of_mul hprod_ne, hrel_eval⟩

end IsolatedFiberHelpers
end ComplexAnalytic

/-! ### Derivative injectivity near isolated holomorphic fibers -/

namespace AnalyticAt
open ComplexAnalytic
open scoped Matrix

private lemma exists_shear_point_of_branch {k M d a d_Q : ℕ} (ha : 1 ≤ a) (j₀ : Fin (M + 1))
    {r₁ r₂ : ℝ} {W_Q : Set (Fin k → ℂ)} (hWQ_open : IsOpen W_Q)
    {F₀ : (Fin k → ℂ) × ℂ → Fin (M + 1) → ℂ} {ψ sFun : (Fin k → ℂ) → ℂ}
    {u : (Fin k → ℂ) × ℂ → ℂ} {c : Fin d → (Fin k → ℂ) → ℂ}
    {qCoeff : Fin (d_Q + 1) → (Fin k → ℂ) → ℂ} {Q_func S_func q₁ : (Fin k → ℂ) × ℂ → ℂ}
    (hq₁_def : q₁ = fun p ↦ ∑ i : Fin (d_Q + 1), qCoeff i p.1 *
      ∑ r ∈ Finset.range (i : ℕ), (ψ p.1 + p.2) ^ r * (ψ p.1) ^ ((i : ℕ) - 1 - r))
    (hsFun_an : AnalyticOnNhd ℂ sFun (ball 0 r₁))
    (hqCoeff_an : ∀ i, AnalyticOnNhd ℂ (qCoeff i) (ball 0 r₁))
    (hS_an : AnalyticOnNhd ℂ S_func (ball (0 : Fin k → ℂ) r₁ ×ˢ univ))
    (hWQ_sub : W_Q ⊆ {x | Q_func (x, ψ x) = 0})
    (hq₁_fac : ∀ x w, Q_func (x, ψ x + w) - Q_func (x, ψ x) = w * q₁ (x, w))
    (hbox_on : ∀ p ∈ ball (0 : Fin k → ℂ) r₁ ×ˢ ball (0 : ℂ) r₂,
      AnalyticAt ℂ F₀ p ∧ AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      F₀ p j₀ = (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i p.1).eval p.2 * u p)
    (hrel_eval : ∀ x ∈ ball (0 : Fin k → ℂ) r₁, ∀ t : ℂ,
      sFun x ^ (a + 1) * (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i x).eval t =
        Q_func (x, t) ^ a * S_func (x, t))
    {x₂ : Fin k → ℂ} (hx₂_ball : x₂ ∈ ball (0 : Fin k → ℂ) r₁)
    (hψ_ball : ψ x₂ ∈ ball (0 : ℂ) r₂) (hψ_an : AnalyticAt ℂ ψ x₂) (hx₂_WQ : x₂ ∈ W_Q)
    (hsFun_x₂ : sFun x₂ ≠ 0) (hS_x₂ : S_func (x₂, ψ x₂) ≠ 0) (hq₁_x₂ : q₁ (x₂, 0) ≠ 0)
    (hf_hat_an2 : AnalyticAt ℂ (fun x i ↦ F₀ (x, ψ x) (j₀.succAbove i)) x₂)
    (hf_hat_inj : Function.Injective (fderiv ℂ (fun x i ↦ F₀ (x, ψ x) (j₀.succAbove i)) x₂)) :
    ∃ w : ℂ, (x₂, ψ x₂ + w) ∈ ball (0 : Fin k → ℂ) r₁ ×ˢ ball (0 : ℂ) r₂ ∧
      Function.Injective (fderiv ℂ F₀ (x₂, ψ x₂ + w)) := by
  let f_hat : (Fin k → ℂ) → (Fin M → ℂ) := fun x i ↦ F₀ (x, ψ x) (j₀.succAbove i)
  let M_hat : Matrix (Fin M) (Fin k) ℂ :=
    Matrix.of fun i j ↦ fderiv ℂ f_hat x₂ (Pi.single j 1) i
  have hM_hat_ker : ¬ ∃ v ≠ 0, M_hat *ᵥ v = 0 := by
    rintro ⟨v, hv, hMv⟩
    have hv_eq : v = ∑ j : Fin k, v j • Pi.single j (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hzero : fderiv ℂ f_hat x₂ v = 0 := by
      ext i; conv_lhs => rw [hv_eq]; rw [map_sum]
      simpa [Matrix.mulVec, dotProduct, M_hat, Finset.sum_apply, smul_eq_mul, mul_comm] using
        congrFun hMv i
    exact hv (hf_hat_inj (hzero.trans (map_zero (fderiv ℂ f_hat x₂)).symm))
  have hnot_all_det : ¬ ∀ σ : Fin k → Fin M, (M_hat.submatrix σ id).det = 0 := by
    rwa [← exists_mulVec_eq_zero_iff_forall_submatrix_det_eq_zero M_hat]
  push Not at hnot_all_det; obtain ⟨σ, hσ_det⟩ := hnot_all_det
  let H₁ : (Fin k → ℂ) × ℂ → Fin k → ℂ := fun p i ↦ F₀ (p.1, ψ p.1 + p.2) (j₀.succAbove (σ i))
  let H₂ : (Fin k → ℂ) × ℂ → ℂ := fun p ↦ F₀ (p.1, ψ p.1 + p.2) j₀
  let h : (Fin k → ℂ) × ℂ → ℂ := fun p ↦
    (q₁ p ^ a * S_func (p.1, ψ p.1 + p.2) * u (p.1, ψ p.1 + p.2)) / sFun p.1 ^ (a + 1)
  have hΦ_an : AnalyticAt ℂ (fun p : (Fin k → ℂ) × ℂ ↦ (p.1, ψ p.1 + p.2)) (x₂, 0) :=
    analyticAt_fst.prod ((hψ_an.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)
  have hF₀_x₂ := hbox_on (x₂, ψ x₂) ⟨hx₂_ball, hψ_ball⟩
  have hH₁_an : AnalyticAt ℂ H₁ (x₂, 0) := AnalyticAt.pi fun i ↦
    analyticAt_pi_iff.1 (hF₀_x₂.1.comp_of_eq hΦ_an (by simp)) (j₀.succAbove (σ i))
  have hH₂_an : AnalyticAt ℂ H₂ (x₂, 0) :=
    analyticAt_pi_iff.1 (hF₀_x₂.1.comp_of_eq hΦ_an (by simp)) j₀
  have hq₁_x₂_an : AnalyticAt ℂ q₁ (x₂, 0) := by
    rw [hq₁_def]; exact Finset.analyticAt_fun_sum _ fun i _ ↦
      ((hqCoeff_an i x₂ hx₂_ball).comp_of_eq analyticAt_fst rfl).mul
        (Finset.analyticAt_fun_sum _ fun r _ ↦
          (((hψ_an.comp_of_eq analyticAt_fst rfl).add analyticAt_snd).pow _).mul
            ((hψ_an.comp_of_eq analyticAt_fst rfl).pow _))
  have hh_an : AnalyticAt ℂ h (x₂, 0) :=
    (((hq₁_x₂_an.pow a).mul ((hS_an (x₂, ψ x₂) ⟨hx₂_ball, mem_univ _⟩).comp_of_eq
      hΦ_an (by simp))).mul (hF₀_x₂.2.1.comp_of_eq hΦ_an (by simp))).div
      (((hsFun_an x₂ hx₂_ball).comp_of_eq (analyticAt_fst (p := (x₂, (0 : ℂ)))) rfl).pow _)
      (pow_ne_zero _ hsFun_x₂)
  have hh0 : h (x₂, 0) ≠ 0 := by
    simp only [h, add_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq₁_x₂) hS_x₂) hF₀_x₂.2.2.1)
      (pow_ne_zero _ hsFun_x₂)
  have hH₂_eq : H₂ =ᶠ[𝓝 (x₂, 0)] fun p ↦ p.2 ^ a * h p := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hx₂_ball),
      ((hψ_an.continuousAt.comp continuousAt_fst).add continuousAt_snd).preimage_mem_nhds
        (by simpa using isOpen_ball.mem_nhds hψ_ball),
      continuousAt_fst.preimage_mem_nhds (hWQ_open.mem_nhds hx₂_WQ),
      continuousAt_fst.preimage_mem_nhds
        ((hsFun_an x₂ hx₂_ball).continuousAt.eventually_ne hsFun_x₂)] with ⟨x, w⟩ hxb hwb hxWQ hxs
    have hQ_xw : Q_func (x, ψ x + w) = w * q₁ (x, w) := by
      have := hq₁_fac x w; rw [hWQ_sub hxWQ, sub_zero] at this; exact this
    have h0 := hrel_eval x hxb (ψ x + w); rw [hQ_xw, mul_pow] at h0
    have hs_pow : sFun x ^ (a + 1) ≠ 0 := pow_ne_zero _ hxs
    change F₀ (x, ψ x + w) j₀ =
      w ^ a * ((q₁ (x, w) ^ a * S_func (x, ψ x + w) * u (x, ψ x + w)) / sFun x ^ (a + 1))
    rw [(hbox_on (x, ψ x + w) ⟨hxb, hwb⟩).2.2.2]; field_simp [hs_pow]
    linear_combination u (x, ψ x + w) * h0
  have hA₀ : Function.Injective ((fderiv ℂ H₁ (x₂, 0)).comp (.inl ℂ (Fin k → ℂ) ℂ)) := by
    let πσ : (Fin M → ℂ) →L[ℂ] (Fin k → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)
    have hcomp_eq : H₁ ∘ (fun x : Fin k → ℂ ↦ (x, (0 : ℂ))) = πσ ∘ f_hat := by
      ext x i; simp [H₁, πσ, f_hat]
    have h_inl : HasFDerivAt (fun x : Fin k → ℂ ↦ (x, (0 : ℂ)))
        (.inl ℂ (Fin k → ℂ) ℂ) x₂ := hasFDerivAt_prodMk_left x₂ (0 : ℂ)
    have hfd₁ : HasFDerivAt (H₁ ∘ fun x : Fin k → ℂ ↦ (x, (0 : ℂ)))
        ((fderiv ℂ H₁ (x₂, 0)).comp (.inl ℂ (Fin k → ℂ) ℂ)) x₂ :=
      HasFDerivAt.comp (g := H₁) x₂ hH₁_an.differentiableAt.hasFDerivAt h_inl
    have hf_hat_der : HasFDerivAt f_hat (fderiv ℂ f_hat x₂) x₂ :=
      (hf_hat_an2 : AnalyticAt ℂ f_hat x₂).differentiableAt.hasFDerivAt
    have h_eq_fd : (fderiv ℂ H₁ (x₂, 0)).comp (.inl ℂ (Fin k → ℂ) ℂ) =
        πσ.comp (fderiv ℂ f_hat x₂) :=
      (hcomp_eq ▸ hfd₁).unique (πσ.hasFDerivAt.comp x₂ hf_hat_der)
    rw [h_eq_fd, injective_iff_map_eq_zero]
    intro dx hdx0
    have hdx_eq : dx = ∑ j : Fin k, dx j • Pi.single j (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hmul0 : (M_hat.submatrix σ id) *ᵥ dx = 0 := by
      ext i; have hi := congrFun hdx0 i
      simp only [ContinuousLinearMap.comp_apply, πσ, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Pi.zero_apply] at hi
      have hi' : ∑ j : Fin k, dx j * fderiv ℂ f_hat x₂ (Pi.single j 1) (σ i) = 0 := by
        simpa [map_sum, Finset.sum_apply, smul_eq_mul, hi] using
          (congrFun (congrArg (fderiv ℂ f_hat x₂) hdx_eq) (σ i)).symm
      simpa [Matrix.mulVec, dotProduct, M_hat, mul_comm] using hi'
    exact Matrix.mulVec_injective_of_det_ne_zero hσ_det (hmul0.trans (Matrix.mulVec_zero _).symm)
  have hW_w : {w | (x₂, ψ x₂ + w) ∈ ball (0 : Fin k → ℂ) r₁ ×ˢ ball (0 : ℂ) r₂} ∈ 𝓝 (0 : ℂ) :=
    (continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)).preimage_mem_nhds
      ((isOpen_ball.prod isOpen_ball).mem_nhds (by simpa using And.intro hx₂_ball hψ_ball))
  obtain ⟨w, hw_mem, _, _, _, hH_inj⟩ := exists_ne_zero_injective_fderiv_of_shear ha
    hH₁_an hH₂_an hh_an hh0 hH₂_eq hA₀ hW_w
  refine ⟨w, hw_mem, ?_⟩
  let Φ : (Fin k → ℂ) × ℂ → (Fin k → ℂ) × ℂ := fun p ↦ (p.1, ψ p.1 + p.2)
  let π_full : (Fin (M + 1) → ℂ) →L[ℂ] (Fin k → ℂ) × ℂ :=
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (j₀.succAbove (σ i))).prod
      (ContinuousLinearMap.proj j₀)
  have hcomp_full : (fun p ↦ (H₁ p, H₂ p)) = π_full ∘ F₀ ∘ Φ := by
    ext p <;> simp [H₁, H₂, π_full, Φ]
  have hΦ_an_w : AnalyticAt ℂ Φ (x₂, w) :=
    analyticAt_fst.prod ((hψ_an.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)
  have hΦ_deriv : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ (Fin k → ℂ) ℂ).prod
      ((fderiv ℂ ψ x₂).comp (.fst ℂ (Fin k → ℂ) ℂ) + .snd ℂ (Fin k → ℂ) ℂ)) (x₂, w) :=
    hasFDerivAt_fst.prodMk
      ((hψ_an.differentiableAt.hasFDerivAt.comp (x₂, w) hasFDerivAt_fst).add hasFDerivAt_snd)
  have hchain : fderiv ℂ (fun p ↦ (H₁ p, H₂ p)) (x₂, w) =
      π_full.comp ((fderiv ℂ F₀ (x₂, ψ x₂ + w)).comp (fderiv ℂ Φ (x₂, w))) := by
    have h1 := π_full.hasFDerivAt.comp (x₂, w)
      ((hbox_on _ hw_mem).1.differentiableAt.hasFDerivAt.comp (x₂, w)
        hΦ_an_w.differentiableAt.hasFDerivAt)
    rw [← hcomp_full] at h1; exact h1.fderiv
  rw [hchain] at hH_inj
  have hΦ_surj : Function.Surjective (fderiv ℂ Φ (x₂, w)) := fun ⟨u, v⟩ ↦
    ⟨(u, v - fderiv ℂ ψ x₂ u), by rw [hΦ_deriv.fderiv]; ext <;> simp⟩
  intro a b hab; obtain ⟨a', rfl⟩ := hΦ_surj a; obtain ⟨b', rfl⟩ := hΦ_surj b
  exact congrArg (fderiv ℂ Φ (x₂, w)) (hH_inj (by simp [hab]))

private lemma exists_injective_fderiv_of_isolated_fiber_fin :
    ∀ m : ℕ, ∀ {N : ℕ} {f : (Fin m → ℂ) → (Fin N → ℂ)} {V : Set (Fin m → ℂ)},
      AnalyticAt ℂ f 0 → f 0 = 0 → (∀ᶠ z in 𝓝 0, f z = 0 → z = 0) → V ∈ 𝓝 0 →
      ∃ z ∈ V, AnalyticAt ℂ f z ∧ Function.Injective (fderiv ℂ f z)
  | 0, _, _, _, hf, _, _, hV => ⟨0, mem_of_mem_nhds hV, hf, Function.injective_of_subsingleton _⟩
  | k + 1, N, f, V, hf, hf0, hiso, hV => by
    classical
    obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.1
      (inter_mem (inter_mem hV hf.eventually_analyticAt) hiso)
    let δ : ℝ := δ' / 2; have hδ : 0 < δ := half_pos hδ'
    have hclosed_sub : closedBall (0 : Fin (k + 1) → ℂ) δ ⊆ ball 0 δ' :=
      closedBall_subset_ball (half_lt_self hδ')
    have hf_closed : AnalyticOnNhd ℂ f (closedBall 0 δ) := fun z hz ↦ (hδ'_sub (hclosed_sub hz)).1.2
    have hf_only : ∀ z ∈ closedBall (0 : Fin (k + 1) → ℂ) δ, f z = 0 → z = 0 :=
      fun z hz ↦ (hδ'_sub (hclosed_sub hz)).2
    have hsphere_ne : ∀ z ∈ sphere (0 : Fin (k + 1) → ℂ) δ, f z ≠ 0 := fun z hz hfz ↦ by
      rw [hf_only z (sphere_subset_closedBall hz) hfz, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact hδ.ne' hz.symm
    obtain ⟨η, hη, hη_bound⟩ := TauCeti.exists_pos_le_norm_of_mem_sphere
      (hf_closed.continuousOn.mono sphere_subset_closedBall) hsphere_ne
    have hfiber_iso : ∀ z₁ ∈ ball (0 : Fin (k + 1) → ℂ) δ, ‖f z₁‖ < η →
        ∀ᶠ z in 𝓝 z₁, f z = f z₁ → z = z₁ := fun z₁ hz₁ hfz₁ ↦ by
      let K₁ : Set (Fin (k + 1) → ℂ) := closedBall 0 δ ∩ f ⁻¹' {f z₁}
      have hK₁_sub : K₁ ⊆ ball 0 δ := fun z ⟨hz_cb, hfz⟩ ↦ by
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz_cb) with heq | hlt
        · have : η ≤ ‖f z₁‖ := by
            simpa [mem_preimage, mem_singleton_iff.1 hfz] using
              hη_bound z (by simpa [mem_sphere_zero_iff_norm])
          linarith
        · exact mem_ball_zero_iff.2 hlt
      have hK₁_an : IsComplexAnalyticSetIn K₁ (ball 0 δ) := by
        refine isComplexAnalyticSetIn_iff.2 ⟨hK₁_sub, fun z hz ↦ complexAnalyticAt_def.2 ?_⟩
        refine ⟨ball 0 δ, isOpen_ball.mem_nhds hz, N, fun j y ↦ f y j - f z₁ j,
          fun j y hy ↦ (analyticAt_pi_iff.1 (hf_closed y (ball_subset_closedBall hy)) j).sub
            analyticAt_const, ?_⟩
        ext y; simp only [mem_inter_iff, K₁, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          sub_eq_zero, funext_iff]
        exact ⟨fun ⟨⟨_, hyf⟩, hyb⟩ ↦ ⟨hyf, hyb⟩,
          fun ⟨hyf, hyb⟩ ↦ ⟨⟨ball_subset_closedBall hyb, hyf⟩, hyb⟩⟩
      have hcl_diff : IsClosed (K₁ \ {z₁}) :=
        ((isComplexAnalyticSetIn_finite_of_isCompact hK₁_an isOpen_ball
        ((isCompact_closedBall 0 δ).of_isClosed_subset
          (hf_closed.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall
            isClosed_singleton) inter_subset_left)).subset sdiff_subset).isClosed
      filter_upwards [inter_mem (isOpen_ball.mem_nhds hz₁)
        (hcl_diff.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)] with z ⟨hzb, hnot⟩ hfz
      by_contra hne; exact hnot ⟨⟨ball_subset_closedBall hzb, hfz⟩, hne⟩
    let e := finSuccCLE k; let F₀ : (Fin k → ℂ) × ℂ → Fin N → ℂ := fun p ↦ f (e.symm p)
    have hF₀_cont : ContinuousAt F₀ (0, 0) :=
      (hf.continuousAt.comp_of_eq e.symm.continuousAt (map_zero e.symm)).congr EventuallyEq.rfl
    have he0 : e.symm (0, 0) = 0 := map_zero e.symm
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (e.symm.continuous.continuousAt.preimage_mem_nhds
        (by rw [he0]; exact ball_mem_nhds (0 : Fin (k + 1) → ℂ) hδ))
      (hF₀_cont.norm.eventually (gt_mem_nhds (show ‖F₀ (0, 0)‖ < η by
        simpa [F₀, he0, hf0] using hη))))
    let t₀ : ℂ := ((δ₀ / 2 : ℝ) : ℂ)
    have ht₀_ball : t₀ ∈ ball (0 : ℂ) δ₀ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ₀)]
      exact half_lt_self hδ₀
    have ht₀_mem : ((0 : Fin k → ℂ), t₀) ∈ ball ((0 : Fin k → ℂ), (0 : ℂ)) δ₀ := by
      simpa [mem_ball, Prod.dist_eq] using ht₀_ball
    have ht₀_ne : e.symm (0, t₀) ≠ 0 := fun h0 ↦ (half_pos hδ₀).ne' (Complex.ofReal_eq_zero.1 <| by
      simpa [e.apply_symm_apply, t₀] using congrArg (fun q ↦ (e q).2) h0)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 (fun h0 ↦
      ht₀_ne (hf_only _ (ball_subset_closedBall (hδ₀_sub ht₀_mem).1) h0))
    cases N with
    | zero => exact Fin.elim0 j₀
    | succ M =>
      have hj₀' : F₀ (0, t₀) j₀ ≠ 0 := hj₀; let g₀ : (Fin k → ℂ) × ℂ → ℂ := fun p ↦ F₀ p j₀
      have hg₀_an : AnalyticAt ℂ g₀ (0, 0) :=
        analyticAt_pi_iff.1 (hf.comp_of_eq (e.symm.analyticAt (0, 0)) (map_zero e.symm)) j₀
      have hg₀_not_ev : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g₀ (0, t) = 0 := fun hev ↦ hj₀' <| by
        have hslice_an : AnalyticOnNhd ℂ (fun t ↦ g₀ (0, t)) (ball 0 δ₀) := fun t ht ↦ by
          have hmem : ((0 : Fin k → ℂ), t) ∈ ball ((0 : Fin k → ℂ), (0 : ℂ)) δ₀ := by
            simpa [mem_ball, Prod.dist_eq] using ht
          exact (analyticAt_pi_iff.1
            ((hf_closed _ (ball_subset_closedBall (hδ₀_sub hmem).1)).comp_of_eq
              (e.symm.analyticAt (0, t)) rfl) j₀).comp (analyticAt_const.prod analyticAt_id)
        exact hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 δ₀).isPreconnected (mem_ball_self hδ₀) hev ht₀_ball
      let d : ℕ := analyticOrderNatAt (fun t ↦ g₀ (0, t)) 0
      have hord_eq : analyticOrderAt (fun t ↦ g₀ (0, t)) 0 = d :=
        (Nat.cast_analyticOrderNatAt fun htop ↦ hg₀_not_ev (analyticOrderAt_eq_top.1 htop)).symm
      have hd_pos : 0 < d := by
        by_contra hd0; rw [Nat.eq_zero_of_not_pos hd0, Nat.cast_zero,
          (hg₀_an.curry_right).analyticOrderAt_eq_zero] at hord_eq
        exact hord_eq (show f (e.symm (0, 0)) j₀ = 0 by rw [he0, hf0]; rfl)
      obtain ⟨c, u, hc_an, hc0, hu_an, hu0, hprep⟩ := hg₀_an.exists_weierstrassPreparation hord_eq
      have hbox : ∃ r₁ > 0, ∃ r₂ > 0, r₂ ≤ 1 ∧
          (∀ p ∈ ball (0 : Fin k → ℂ) r₁ ×ˢ ball (0 : ℂ) r₂,
            p ∈ ball ((0 : Fin k → ℂ), (0 : ℂ)) δ₀ ∧ AnalyticAt ℂ F₀ p ∧
            AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
            g₀ p = (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i p.1).eval p.2 * u p) ∧
          (∀ i : Fin d, AnalyticOnNhd ℂ (c i) (ball 0 r₁)) ∧
          (∀ x ∈ ball (0 : Fin k → ℂ) r₁, ∑ i : Fin d, ‖c i x‖ < r₂ ^ d) := by
        have hF₀_an0 : AnalyticAt ℂ F₀ (0, 0) := hf.comp_of_eq (e.symm.analyticAt (0, 0)) he0
        have hprod_nhds := inter_mem (inter_mem (inter_mem (inter_mem (ball_mem_nhds _ hδ₀)
            hF₀_an0.eventually_analyticAt) hu_an.eventually_analyticAt)
            (hu_an.continuousAt.eventually_ne hu0)) (hprep.mono fun p hp ↦ by simpa using hp)
        rw [nhds_prod_eq] at hprod_nhds
        obtain ⟨A₁, hA₁, B₁, hB₁, hsub₁⟩ := Filter.mem_prod_iff.1 hprod_nhds
        obtain ⟨r₂', hr₂', hr₂'_sub⟩ := Metric.mem_nhds_iff.1 hB₁
        let r₂ : ℝ := min r₂' 1; have hr₂ : 0 < r₂ := lt_min hr₂' one_pos
        obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hA₁
          (eventually_all.2 fun i ↦ (hc_an i).eventually_analyticAt))
          ((continuousAt_finset_sum_norm hc_an).eventually
            (gt_mem_nhds (by simpa [hc0] using pow_pos hr₂ d))))
        refine ⟨r₁, hr₁, r₂, hr₂, min_le_right _ _, fun p hp ↦ ?_,
          fun i x hx ↦ (hr₁_sub hx).1.2 i, fun x hx ↦ (hr₁_sub hx).2⟩
        have hmem := hsub₁ ⟨(hr₁_sub hp.1).1.1,
          hr₂'_sub (mem_ball.2 ((mem_ball.1 hp.2).trans_le (min_le_left _ _)))⟩
        exact ⟨hmem.1.1.1.1, hmem.1.1.1.2, hmem.1.1.2, hmem.1.2, hmem.2⟩
      obtain ⟨r₁, hr₁, r₂, hr₂, hr₂_le, hbox_on, hc_on, hroot_sum⟩ := hbox
      obtain ⟨a, d_Q, d_S, sFun, qCoeff, sCoeff, x₁, t₁, ha_pos, hsFun_an, hqCoeff_an,
        hsCoeff_an, hx₁_ball, ht₁_ball, hx₁_ne, hQ₁_zero, hP_x₁_root, hS₁_ne, hQ₁_der_ne,
        hrel_eval⟩ :=
        exists_monic_weierstrass_factor_data hd_pos hr₁ hr₂ hr₂_le hc_on hroot_sum
      have hp₁_mem : (x₁, t₁) ∈ ball (0 : Fin k → ℂ) r₁ ×ˢ ball (0 : ℂ) r₂ := ⟨hx₁_ball, ht₁_ball⟩
      have hF₀_iso : ∀ᶠ p in 𝓝 (x₁, t₁), F₀ p = F₀ (x₁, t₁) → p = (x₁, t₁) := by
        have hz₁ := hδ₀_sub (hbox_on _ hp₁_mem).1
        filter_upwards [(e.symm.continuous.continuousAt.congr EventuallyEq.rfl).eventually
          (hfiber_iso _ hz₁.1 hz₁.2)] with p hp hfp
        exact e.symm.injective (hp hfp)
      let Q_func : (Fin k → ℂ) × ℂ → ℂ :=
        fun p ↦ ∑ i : Fin (d_Q + 1), qCoeff i p.1 * p.2 ^ (i : ℕ)
      let S_func : (Fin k → ℂ) × ℂ → ℂ :=
        fun p ↦ ∑ i : Fin (d_S + 1), sCoeff i p.1 * p.2 ^ (i : ℕ)
      have hQ_func_an : AnalyticOnNhd ℂ Q_func (ball (0 : Fin k → ℂ) r₁ ×ˢ univ) := fun p hp ↦
        Finset.analyticAt_fun_sum _ fun i _ ↦
          ((hqCoeff_an i p.1 hp.1).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)
      have hS_func_an : AnalyticOnNhd ℂ S_func (ball (0 : Fin k → ℂ) r₁ ×ˢ univ) := fun p hp ↦
        Finset.analyticAt_fun_sum _ fun i _ ↦
          ((hsCoeff_an i p.1 hp.1).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)
      have hQ_deriv : deriv (fun t ↦ Q_func (x₁, t)) t₁ ≠ 0 := by
        have hsum_deriv : HasDerivAt (fun t ↦ Q_func (x₁, t))
            (∑ i : Fin (d_Q + 1), qCoeff i x₁ * ((i : ℕ) * t₁ ^ ((i : ℕ) - 1))) t₁ := by
          simpa [Q_func] using HasDerivAt.fun_sum
            fun (i : Fin (d_Q + 1)) (_ : i ∈ Finset.univ) ↦
              (hasDerivAt_pow (i : ℕ) t₁).const_mul (qCoeff i x₁)
        rw [hsum_deriv.deriv]; exact hQ₁_der_ne
      obtain ⟨ψ, hψ_an, hψ_val, hψ_zero, _⟩ :=
        (hQ_func_an (x₁, t₁) ⟨hx₁_ball, mem_univ _⟩).exists_analyticAt_eventually_eq_zero_iff
          hQ₁_zero hQ_deriv
      obtain ⟨W_Q, hWQ_sub, hWQ_open, hx₁_WQ⟩ := _root_.mem_nhds_iff.1 hψ_zero
      let q₁ : (Fin k → ℂ) × ℂ → ℂ := fun p ↦ ∑ i : Fin (d_Q + 1), qCoeff i p.1 *
        ∑ r ∈ Finset.range (i : ℕ), (ψ p.1 + p.2) ^ r * (ψ p.1) ^ ((i : ℕ) - 1 - r)
      have hq₁_an : AnalyticAt ℂ q₁ (x₁, 0) :=
        Finset.analyticAt_fun_sum _ fun i _ ↦
          ((hqCoeff_an i x₁ hx₁_ball).comp_of_eq analyticAt_fst rfl).mul
            (Finset.analyticAt_fun_sum _ fun r _ ↦
              (((hψ_an.comp_of_eq (analyticAt_fst (p := (x₁, (0 : ℂ)))) rfl).add
                analyticAt_snd).pow _).mul
                ((hψ_an.comp_of_eq (analyticAt_fst (p := (x₁, (0 : ℂ)))) rfl).pow _))
      have hq₁_at0 : q₁ (x₁, 0) =
          ∑ i : Fin (d_Q + 1), qCoeff i x₁ * ((i : ℕ) * t₁ ^ ((i : ℕ) - 1)) := by
        simp only [q₁, hψ_val]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases hi : (i : ℕ) with
        | zero => simp
        | succ n =>
          simp only [add_zero, Nat.add_sub_cancel]
          have hterm : ∀ r ∈ Finset.range (n + 1), t₁ ^ r * t₁ ^ (n - r) = t₁ ^ n := fun r hr ↦ by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hr))]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hq₁_fac (x : Fin k → ℂ) (w : ℂ) :
          Q_func (x, ψ x + w) - Q_func (x, ψ x) = w * q₁ (x, w) := by
        simp only [Q_func, q₁, ← Finset.sum_sub_distrib]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgeom := geom_sum₂_mul (ψ x + w) (ψ x) (i : ℕ); rw [add_sub_cancel_left] at hgeom
        calc qCoeff i x * (ψ x + w) ^ (i : ℕ) - qCoeff i x * ψ x ^ (i : ℕ)
            = qCoeff i x * ((ψ x + w) ^ (i : ℕ) - ψ x ^ (i : ℕ)) := by ring
          _ = qCoeff i x * ((∑ r ∈ Finset.range (i : ℕ),
                (ψ x + w) ^ r * ψ x ^ ((i : ℕ) - 1 - r)) * w) := by rw [← hgeom]
          _ = w * (qCoeff i x * ∑ r ∈ Finset.range (i : ℕ),
                (ψ x + w) ^ r * ψ x ^ ((i : ℕ) - 1 - r)) := by ring
      let GoodX : Set (Fin k → ℂ) := {x | x ∈ ball (0 : Fin k → ℂ) r₁ ∧ ψ x ∈ ball (0 : ℂ) r₂ ∧
        AnalyticAt ℂ ψ x ∧ x ∈ W_Q ∧ sFun x ≠ 0 ∧ S_func (x, ψ x) ≠ 0 ∧ q₁ (x, 0) ≠ 0}
      have hψ_x₁_ball : ψ x₁ ∈ ball (0 : ℂ) r₂ := by rw [hψ_val]; exact ht₁_ball
      have hS_comp : AnalyticAt ℂ (fun x ↦ S_func (x, ψ x)) x₁ :=
        (hS_func_an (x₁, t₁) ⟨hx₁_ball, mem_univ _⟩).comp_of_eq (analyticAt_id.prod hψ_an)
          (by simp [hψ_val])
      have hq₁_comp : AnalyticAt ℂ (fun x ↦ q₁ (x, 0)) x₁ :=
        hq₁_an.comp_of_eq (analyticAt_id.prod (analyticAt_const (x := x₁))) rfl
      have hW₁ : GoodX ∈ 𝓝 x₁ := by
        filter_upwards [isOpen_ball.mem_nhds hx₁_ball,
          hψ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hψ_x₁_ball),
          hψ_an.eventually_analyticAt, hWQ_open.mem_nhds hx₁_WQ,
          (hsFun_an x₁ hx₁_ball).continuousAt.eventually_ne hx₁_ne,
          hS_comp.continuousAt.eventually_ne (by simpa [hψ_val] using hS₁_ne),
          hq₁_comp.continuousAt.eventually_ne (hq₁_at0 ▸ hQ₁_der_ne)] with
          x hx1 hx2 hx3 hx4 hx5 hx6 hx7
        exact ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
      let f_hat : (Fin k → ℂ) → (Fin M → ℂ) := fun x i ↦ F₀ (x, ψ x) (j₀.succAbove i)
      let f_hat_shift : (Fin k → ℂ) → (Fin M → ℂ) := fun dx ↦ f_hat (x₁ + dx) - f_hat x₁
      have hf_hat_shift_an : AnalyticAt ℂ f_hat_shift 0 := by
        have hshift0 : AnalyticAt ℂ (fun dx : Fin k → ℂ ↦ x₁ + dx) 0 :=
          (analyticAt_const (x := (0 : Fin k → ℂ))).add analyticAt_id
        have hψ_shift : AnalyticAt ℂ (fun dx : Fin k → ℂ ↦ ψ (x₁ + dx)) 0 :=
          hψ_an.comp_of_eq hshift0 (add_zero x₁)
        have hF_shift : AnalyticAt ℂ (fun dx : Fin k → ℂ ↦ F₀ (x₁ + dx, ψ (x₁ + dx))) 0 :=
          (hbox_on _ ⟨hx₁_ball, hψ_x₁_ball⟩).2.1.comp_of_eq (hshift0.prod hψ_shift)
            (Prod.ext (add_zero x₁) (by rw [add_zero]))
        exact (AnalyticAt.pi fun i ↦
          (analyticAt_pi_iff.1 hF_shift (j₀.succAbove i))).sub analyticAt_const
      have hV_dx : {dx | x₁ + dx ∈ GoodX} ∈ 𝓝 (0 : Fin k → ℂ) :=
        (continuousAt_const (y := x₁) |>.add continuousAt_id).preimage_mem_nhds
          (by simpa using hW₁)
      have hf_hat_iso : ∀ᶠ dx in 𝓝 (0 : Fin k → ℂ), f_hat_shift dx = 0 → dx = 0 := by
        have hshift_cont : ContinuousAt (fun dx : Fin k → ℂ ↦ x₁ + dx) 0 :=
          continuousAt_const.add continuousAt_id
        have hF_tend :
            Tendsto (fun dx : Fin k → ℂ ↦ (x₁ + dx, ψ (x₁ + dx))) (𝓝 0) (𝓝 (x₁, t₁)) :=
          (hshift_cont.prodMk (hψ_an.continuousAt.comp_of_eq hshift_cont
            (add_zero x₁))).tendsto.mono_right (le_of_eq (by simp [hψ_val]))
        filter_upwards [hV_dx, hF_tend.eventually hF₀_iso] with dx hdx_mem hdx_iso hshift
        obtain ⟨hdx1, hdx2, -, hdxWQ, hdxs, -⟩ := hdx_mem
        have hhat_eq : f_hat (x₁ + dx) = f_hat x₁ := sub_eq_zero.1 hshift
        have hP0 : (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (x₁ + dx)).eval
            (ψ (x₁ + dx)) = 0 := by
          have h0 := hrel_eval (x₁ + dx) hdx1 (ψ (x₁ + dx))
          have hQ0 : Q_func (x₁ + dx, ψ (x₁ + dx)) = 0 := hWQ_sub hdxWQ
          change sFun (x₁ + dx) ^ (a + 1) * _ = Q_func (x₁ + dx, ψ (x₁ + dx)) ^ a * _ at h0
          rw [hQ0, zero_pow (by omega), zero_mul] at h0
          exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hdxs)
        have hF_eq : F₀ (x₁ + dx, ψ (x₁ + dx)) = F₀ (x₁, t₁) := by
          ext j; rcases eq_or_ne j j₀ with rfl | hne
          · have hg1 := (hbox_on (x₁ + dx, ψ (x₁ + dx)) ⟨hdx1, hdx2⟩).2.2.2.2
            have hg2 := (hbox_on (x₁, t₁) hp₁_mem).2.2.2.2
            change g₀ (x₁ + dx, ψ (x₁ + dx)) = g₀ (x₁, t₁)
            rw [hg1, hg2, hP0, hP_x₁_root, zero_mul, zero_mul]
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
            simpa [f_hat, hψ_val, hi] using congrFun hhat_eq i
        simpa using congrArg Prod.fst (hdx_iso hF_eq)
      obtain ⟨dx₂, hdx₂_mem, hf_hat_shift_an2, hf_hat_shift_inj⟩ :=
        exists_injective_fderiv_of_isolated_fiber_fin k hf_hat_shift_an
          (by simp [f_hat_shift]) hf_hat_iso hV_dx
      let x₂ := x₁ + dx₂
      have hf_hat_an2 : AnalyticAt ℂ f_hat x₂ := by
        have heq : f_hat = fun x ↦ f_hat_shift (x - x₁) + f_hat x₁ := by
          ext x i; simp [f_hat_shift]
        rw [heq]; exact (hf_hat_shift_an2.comp_of_eq (analyticAt_id.sub analyticAt_const)
          (by simp [x₂])).add analyticAt_const
      have hf_hat_inj : Function.Injective (fderiv ℂ f_hat x₂) := by
        have haff : HasFDerivAt (fun dx : Fin k → ℂ ↦ x₁ + dx)
            (0 + ContinuousLinearMap.id ℂ (Fin k → ℂ)) dx₂ :=
          (hasFDerivAt_const x₁ dx₂).add (hasFDerivAt_id dx₂)
        rw [zero_add] at haff
        have h1 : HasFDerivAt (fun dx ↦ f_hat (x₁ + dx) - f_hat x₁)
            ((fderiv ℂ f_hat x₂).comp (ContinuousLinearMap.id ℂ (Fin k → ℂ))) dx₂ :=
          (hf_hat_an2.differentiableAt.hasFDerivAt.comp dx₂ haff).sub_const _
        have hcomp : fderiv ℂ f_hat_shift dx₂ = fderiv ℂ f_hat x₂ := by simpa [x₂] using h1.fderiv
        rwa [← hcomp]
      obtain ⟨w, hw_mem, hF₀_inj⟩ := exists_shear_point_of_branch ha_pos j₀ hWQ_open rfl
        hsFun_an hqCoeff_an hS_func_an hWQ_sub hq₁_fac (fun p hp ↦ (hbox_on p hp).2)
        hrel_eval hdx₂_mem.1 hdx₂_mem.2.1 hdx₂_mem.2.2.1 hdx₂_mem.2.2.2.1 hdx₂_mem.2.2.2.2.1
        hdx₂_mem.2.2.2.2.2.1 hdx₂_mem.2.2.2.2.2.2 hf_hat_an2 hf_hat_inj
      have hz_ball := (hδ₀_sub (hbox_on _ hw_mem).1).1
      have hz_V := (hδ'_sub (hclosed_sub (ball_subset_closedBall hz_ball))).1.1
      have hz_an := (hδ'_sub (hclosed_sub (ball_subset_closedBall hz_ball))).1.2
      refine ⟨e.symm (x₂, ψ x₂ + w), hz_V, hz_an, ?_⟩
      have hF₀_chain : fderiv ℂ F₀ (x₂, ψ x₂ + w) =
          (fderiv ℂ f (e.symm (x₂, ψ x₂ + w))).comp e.symm.toContinuousLinearMap :=
        (hz_an.differentiableAt.hasFDerivAt.comp (x₂, ψ x₂ + w) e.symm.hasFDerivAt).fderiv
      rw [hF₀_chain] at hF₀_inj
      intro a b hab
      obtain ⟨a', rfl⟩ := e.symm.surjective a; obtain ⟨b', rfl⟩ := e.symm.surjective b
      exact congrArg e.symm (hF₀_inj hab)

/-- If a holomorphic map `f : E → F` between finite-dimensional complex normed spaces has `z₀`
isolated in its fiber `f ⁻¹' {f z₀}`, then every neighborhood of `z₀` contains a point `z` where
`f` is analytic and `fderiv ℂ f z` is injective. -/
theorem exists_injective_fderiv_of_isolated_fiber
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (hiso : ∀ᶠ z in 𝓝 z₀, f z = f z₀ → z = z₀) {V : Set E} (hV : V ∈ 𝓝 z₀) :
    ∃ z ∈ V, AnalyticAt ℂ f z ∧ Function.Injective (fderiv ℂ f z) := by
  let e₁ : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let e₂ : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let g : (Fin (Module.finrank ℂ E) → ℂ) → (Fin (Module.finrank ℂ F) → ℂ) :=
    fun x ↦ e₂ (f (z₀ + e₁.symm x) - f z₀)
  have hg_an : AnalyticAt ℂ g 0 := (e₂.analyticAt (0 : F)).comp_of_eq
    ((hf.comp_of_eq ((analyticAt_const (x := (0 : Fin (Module.finrank ℂ E) → ℂ))).add
      (e₁.symm.analyticAt 0)) (by simp)).sub
      (analyticAt_const (x := (0 : Fin (Module.finrank ℂ E) → ℂ)))) (by simp)
  have hcont : ContinuousAt (fun x : Fin (Module.finrank ℂ E) → ℂ ↦ z₀ + e₁.symm x) 0 :=
    continuousAt_const.add e₁.symm.continuous.continuousAt
  have hg_iso : ∀ᶠ x in 𝓝 (0 : Fin (Module.finrank ℂ E) → ℂ), g x = 0 → x = 0 := by
    have htend : Tendsto (fun x : Fin (Module.finrank ℂ E) → ℂ ↦ z₀ + e₁.symm x) (𝓝 0) (𝓝 z₀) := by
      simpa using hcont.tendsto
    filter_upwards [htend.eventually hiso] with x hx hgx
    have hfx : f (z₀ + e₁.symm x) = f z₀ := sub_eq_zero.1 (e₂.injective (by simpa [g] using hgx))
    exact e₁.symm.injective (by simpa using add_left_cancel ((hx hfx).trans (add_zero z₀).symm))
  have hV' : {x | z₀ + e₁.symm x ∈ V} ∈ 𝓝 (0 : Fin (Module.finrank ℂ E) → ℂ) :=
    hcont.preimage_mem_nhds (by simpa using hV)
  obtain ⟨x, hxV, hgx_an, hgx_inj⟩ := exists_injective_fderiv_of_isolated_fiber_fin
    (Module.finrank ℂ E) hg_an (by simp [g]) hg_iso hV'
  let z := z₀ + e₁.symm x
  have hfz_eq : f = fun y ↦ e₂.symm (g (e₁ (y - z₀))) + f z₀ := by ext y; simp [g]
  have hfz_an : AnalyticAt ℂ f z := by
    rw [hfz_eq]
    have hsub : AnalyticAt ℂ (fun y ↦ e₁ (y - z₀)) z :=
      (e₁.analyticAt (z - z₀)).comp_of_eq (analyticAt_id.sub (analyticAt_const (x := z))) rfl
    exact ((e₂.symm.analyticAt _).comp_of_eq
      (hgx_an.comp_of_eq hsub (by simp [z])) rfl).add (analyticAt_const (x := z))
  refine ⟨z, hxV, hfz_an, ?_⟩
  have haff : HasFDerivAt (fun y : Fin (Module.finrank ℂ E) → ℂ ↦ z₀ + e₁.symm y)
      e₁.symm.toContinuousLinearMap x := by
    convert ((hasFDerivAt_const z₀ x).add e₁.symm.hasFDerivAt) using 1; exact (zero_add _).symm
  have hchain : fderiv ℂ g x =
      e₂.toContinuousLinearMap.comp ((fderiv ℂ f z).comp e₁.symm.toContinuousLinearMap) :=
    (e₂.hasFDerivAt.comp x
      ((hfz_an.differentiableAt.hasFDerivAt.comp x haff).sub_const (f z₀))).fderiv
  rw [hchain] at hgx_inj; intro a b hab
  obtain ⟨a', rfl⟩ := e₁.symm.surjective a; obtain ⟨b', rfl⟩ := e₁.symm.surjective b
  exact congrArg e₁.symm (hgx_inj (congrArg e₂ hab))

/-- Contrapositive of `AnalyticAt.exists_injective_fderiv_of_isolated_fiber`: if `fderiv ℂ f z`
fails to be injective on a neighborhood of `z₀`, then every neighborhood of `z₀` contains a point
`z ≠ z₀` with `f z = f z₀`. -/
theorem exists_ne_and_apply_eq_of_not_injective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (hnot : ∀ᶠ z in 𝓝 z₀, ¬ Function.Injective (fderiv ℂ f z)) {V : Set E} (hV : V ∈ 𝓝 z₀) :
    ∃ z ∈ V, z ≠ z₀ ∧ f z = f z₀ := by
  by_contra! hno
  have hiso : ∀ᶠ z in 𝓝 z₀, f z = f z₀ → z = z₀ := by
    filter_upwards [hV] with z hzV hfz; by_contra hne; exact hno z hzV hne hfz
  obtain ⟨z, ⟨_, hnot_inj⟩, _, hinj⟩ :=
    hf.exists_injective_fderiv_of_isolated_fiber hiso (inter_mem hV hnot)
  exact hnot_inj hinj

/-- Rank-drop criterion for non-isolated holomorphic fibers: if
`Module.finrank ℂ (LinearMap.range (fderiv ℂ f z : E →ₗ[ℂ] F))` is strictly less than
`Module.finrank ℂ E` on a neighborhood of `z₀`, then every neighborhood of `z₀` contains
`z ≠ z₀` with `f z = f z₀`. -/
theorem exists_ne_and_apply_eq_of_finrank_range_fderiv_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (hrank : ∀ᶠ z in 𝓝 z₀,
      Module.finrank ℂ (LinearMap.range (fderiv ℂ f z : E →ₗ[ℂ] F)) < Module.finrank ℂ E)
    {V : Set E} (hV : V ∈ 𝓝 z₀) : ∃ z ∈ V, z ≠ z₀ ∧ f z = f z₀ :=
  hf.exists_ne_and_apply_eq_of_not_injective_fderiv (hrank.mono fun _ hlt hinj ↦ by
    have heq := (LinearEquiv.ofInjective _ hinj).finrank_eq; omega) hV

/-- Dimension bound for isolated holomorphic fibers: if `f : E → F` is analytic at `z₀` and `z₀`
is isolated in `f ⁻¹' {f z₀}`, then `Module.finrank ℂ E ≤ Module.finrank ℂ F`. -/
theorem finrank_le_of_isolated_fiber
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (hiso : ∀ᶠ z in 𝓝 z₀, f z = f z₀ → z = z₀) :
    Module.finrank ℂ E ≤ Module.finrank ℂ F := by
  obtain ⟨z, _, _, hinj⟩ := hf.exists_injective_fderiv_of_isolated_fiber hiso univ_mem
  exact (LinearEquiv.ofInjective (fderiv ℂ f z).toLinearMap hinj).finrank_eq ▸
    Submodule.finrank_le _

end AnalyticAt

namespace ComplexAnalytic

/-! ### Concrete witnesses -/

/-- The quadratic coordinate map `z ↦ (z₀², z₁²)` on `ℂ²` has an isolated fiber at `0`, even
though its derivative vanishes at `0`. -/
theorem sqPair_isolated_fiber_zero :
    ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), (fun i ↦ z i ^ 2) = (0 : Fin 2 → ℂ) → z = 0 :=
  Eventually.of_forall fun _ hz ↦ funext fun i ↦ sq_eq_zero_iff.1 (congrFun hz i)

/-- The Fréchet derivative of `z ↦ (z₀², z₁²)` at `0` vanishes identically and is not injective. -/
theorem fderiv_sqPair_zero :
    fderiv ℂ (fun z : Fin 2 → ℂ ↦ fun i ↦ z i ^ 2) 0 = 0 ∧
      ¬ Function.Injective (fderiv ℂ (fun z : Fin 2 → ℂ ↦ fun i ↦ z i ^ 2) 0) := by
  have hfd_i : ∀ i : Fin 2, HasFDerivAt (fun z : Fin 2 → ℂ ↦ z i ^ 2) 0 0 := fun i ↦ by
    have h0 := (hasFDerivAt_pow 2 : HasFDerivAt (fun t : ℂ ↦ t ^ 2) _ 0).comp (0 : Fin 2 → ℂ)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).hasFDerivAt
    simpa [Function.comp_def] using h0
  have hfd : fderiv ℂ (fun z : Fin 2 → ℂ ↦ fun i ↦ z i ^ 2) 0 = 0 := by
    rw [(hasFDerivAt_pi.2 hfd_i).fderiv]; ext v i; simp
  refine ⟨hfd, fun hinj ↦ ?_⟩
  have h01 : (fun _ : Fin 2 ↦ (1 : ℂ)) = (0 : Fin 2 → ℂ) := hinj (by simp [hfd])
  exact one_ne_zero (congrFun h01 0)

/-- By `AnalyticAt.exists_injective_fderiv_of_isolated_fiber`, every neighborhood of `0` contains
a point where `z ↦ (z₀², z₁²)` has an injective Fréchet derivative. -/
theorem exists_injective_fderiv_sqPair {V : Set (Fin 2 → ℂ)} (hV : V ∈ 𝓝 0) :
    ∃ z ∈ V, AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ fun i ↦ w i ^ 2) z ∧
      Function.Injective (fderiv ℂ (fun w : Fin 2 → ℂ ↦ fun i ↦ w i ^ 2) z) :=
  AnalyticAt.exists_injective_fderiv_of_isolated_fiber
    (AnalyticAt.pi fun i ↦
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt 0).pow 2)
    (sqPair_isolated_fiber_zero.mono fun _ hz h0 ↦ hz (funext fun i ↦ by simpa using congrFun h0 i))
    hV

/-- The linear sum `(z₀, z₁) ↦ z₀ + z₁` from `ℂ²` to `ℂ` has derivative range rank strictly below
`2` everywhere. -/
theorem finrank_range_fderiv_sumCoord_lt (z : Fin 2 → ℂ) :
    Module.finrank ℂ (LinearMap.range
      (fderiv ℂ (fun w : Fin 2 → ℂ ↦ w 0 + w 1) z : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) <
      Module.finrank ℂ (Fin 2 → ℂ) := by
  have hle := (Submodule.finrank_le (LinearMap.range
    (fderiv ℂ (fun w : Fin 2 → ℂ ↦ w 0 + w 1) z : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))).trans_eq
    (Module.finrank_self ℂ)
  rw [Module.finrank_fin_fun ℂ]; omega

/-- Because its derivative rank is strictly below `2`, every neighborhood of `0` contains a nonzero
point in the kernel of `(z₀, z₁) ↦ z₀ + z₁`. -/
theorem exists_ne_and_sumCoord_eq_zero {V : Set (Fin 2 → ℂ)} (hV : V ∈ 𝓝 0) :
    ∃ z ∈ V, z ≠ 0 ∧ z 0 + z 1 = 0 := by
  simpa using AnalyticAt.exists_ne_and_apply_eq_of_finrank_range_fderiv_lt
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0).add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0))
    (Eventually.of_forall finrank_range_fderiv_sumCoord_lt) hV

/-- The closed unit disc in `ℂ` is compact and infinite, hence not a global complex-analytic
set. -/
theorem not_isComplexAnalyticSet_closedBall : ¬ IsComplexAnalyticSet (closedBall (0 : ℂ) 1) :=
  fun h ↦ ((infinite_ball_complex 0 one_pos).mono ball_subset_closedBall).not_finite
    (isComplexAnalyticSet_finite_of_isCompact h (isCompact_closedBall 0 1))
end ComplexAnalytic
