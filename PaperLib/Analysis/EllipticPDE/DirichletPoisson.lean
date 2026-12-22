module

public import PaperLib.Analysis.EllipticPDE.DirichletOperator

import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior.Families
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.Localization
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Global `H²` Dirichlet Solvability for the Poisson Equation on Bounded `C^{1,1}` Domains

This module establishes global `W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)` solvability for the Poisson equation
`strongNonDivergenceOp (fun _ ↦ 1) 0 0 u = f` on any bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* Weak solvability of `-Δu = -f` in `H¹₀(Ω)` via Lax–Milgram / Poincaré on an enclosing ball.
* Interior local `H²` regularity via `UniformlyEllipticOn.exists_lowerOrder_eq_restrictL`.
* Boundary local `H²` regularity via `C^{1,1}` flattening, change of variables in the weak
  energy form, and `UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace`.
* Finite gluing via `Wkp.exists_glue` and strong-vs-weak Laplacian identification via
  `Wkp.forall_integral_laplacian_smul_value_eq_iff`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace Distributions Laplacian

namespace TauCeti.PDE.DirichletW2p

/-! ### Lipschitz and determinant helpers for flattened divergence-form coefficients -/

section FlattenedLipschitz

private lemma lipschitzOnWith_finset_sum {E ι : Type*} [PseudoMetricSpace E]
    {s : Set E} (t : Finset ι) {f : ι → E → ℝ} {K : ι → ℝ≥0}
    (hf : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, K i) (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lipschitzOnWith_mul_of_bdd {E : Type*} [PseudoMetricSpace E]
    {s : Set E} {f g : E → ℝ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Kf * Mg + Mf * Kg) (fun x ↦ f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf hg ⊢
  intro x hx y hy
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [hsplit]
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * dist x y) * Mg + Mf * (Kg * dist x y) :=
        add_le_add (mul_le_mul h1 (hMg x hx) (abs_nonneg _) (by positivity))
          (mul_le_mul (hMf y hy) h2 (abs_nonneg _) Mf.coe_nonneg)
    _ = ((Kf * Mg + Mf * Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzOnWith_finset_prod_of_bdd {E ι : Type*} [PseudoMetricSpace E]
    {s : Set E} (t : Finset ι) {f : ι → E → ℝ} {K M : ι → ℝ≥0}
    (hf : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s)
    (hM : ∀ i ∈ t, ∀ x ∈ s, |f i x| ≤ M i) :
    ∃ Kp : ℝ≥0, LipschitzOnWith Kp (fun x ↦ ∏ i ∈ t, f i x) s ∧
      ∀ x ∈ s, |∏ i ∈ t, f i x| ≤ ∏ i ∈ t, (M i : ℝ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun _ _ ↦ by simp⟩
    simp
  | insert a t ha ih =>
    obtain ⟨Kp, hKp, hMp⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
    have hMp_nn : ∀ x ∈ s, |∏ i ∈ t, f i x| ≤ (∏ i ∈ t, M i : ℝ≥0) := by
      intro x hx
      simpa using hMp x hx
    refine ⟨K a * (∏ i ∈ t, M i) + M a * Kp, ?_, fun x hx ↦ ?_⟩
    · simpa [Finset.prod_insert ha] using
        lipschitzOnWith_mul_of_bdd (hf a (Finset.mem_insert_self a t)) hKp
          (hM a (Finset.mem_insert_self a t)) hMp_nn
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul]
      exact mul_le_mul (hM a (Finset.mem_insert_self a t) x hx) (hMp x hx)
        (abs_nonneg _) (M a).coe_nonneg

private lemma det_clm_eq_matrix_det {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    A.det = Matrix.det
      (Matrix.of fun i j : Fin n ↦
        ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [Matrix.of_apply, LinearMap.toMatrix_apply]
  dsimp only [b]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (A (EuclideanSpace.single j 1)) i = _
  simp [EuclideanSpace.inner_single_right]

private lemma abs_det_clm_le {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {L : ℝ} (hA : ‖A‖ ≤ L) :
    |A.det| ≤ (Nat.factorial n : ℝ) * L ^ n := by
  rw [det_clm_eq_matrix_det, Matrix.det_apply]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hentry : ∀ i j : Fin n,
      |⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ| ≤ L := fun i j ↦ by
    calc |⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ|
        ≤ ‖A (EuclideanSpace.single j 1)‖ *
            ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ *
            ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
          gcongr; exact A.le_opNorm _
      _ = ‖A‖ := by simp
      _ ≤ L := hA
  calc |∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single (σ i) 1⟫_ℝ|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single (σ i) 1⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), L ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin n, |⟪A (EuclideanSpace.single i 1), EuclideanSpace.single (σ i) 1⟫_ℝ|
            ≤ ∏ _i : Fin n, L :=
              Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hentry (σ i) i)
          _ = L ^ n := by simp
    _ = (Nat.factorial n : ℝ) * L ^ n := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma lipschitzOnWith_inner_clm {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hF : LipschitzOnWith K F s) (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    LipschitzOnWith K (fun y ↦ ⟪F y u, v⟫_ℝ) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hF ⊢
  intro x hx y hy
  rw [Real.dist_eq, ← inner_sub_left, ← sub_apply]
  calc |⟪(F x - F y) u, v⟫_ℝ|
      ≤ ‖(F x - F y) u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖F x - F y‖ * ‖u‖) * ‖v‖ := by gcongr; exact (F x - F y).le_opNorm _
    _ ≤ (‖F x - F y‖ * 1) * 1 := by gcongr
    _ = dist (F x) (F y) := by simp [dist_eq_norm]
    _ ≤ K * dist x y := hF x hx y hy

private lemma lipschitzOnWith_abs_det_fderiv {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : s ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ Kd : ℝ≥0, LipschitzOnWith Kd (fun y ↦ |(fderiv ℝ ch.Ψ y).det|) s := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he : ∀ i : Fin n, ‖e i‖ ≤ 1 := fun i ↦ by simp [e]
  have hF : LipschitzOnWith ch.K (fderiv ℝ ch.Ψ) s := ch.lipschitz_fderiv_Ψ.mono hs
  have hEntryLip : ∀ i j : Fin n,
      LipschitzOnWith ch.K (fun y ↦ ⟪fderiv ℝ ch.Ψ y (e j), e i⟫_ℝ) s :=
    fun i j ↦ lipschitzOnWith_inner_clm hF (e j) (e i) (he j) (he i)
  let Lnn : ℝ≥0 := Real.toNNReal ch.L
  have hLnn : (Lnn : ℝ) = ch.L := Real.coe_toNNReal _ ch.L_pos.le
  have hEntryBdd : ∀ i j : Fin n, ∀ y ∈ s,
      |⟪fderiv ℝ ch.Ψ y (e j), e i⟫_ℝ| ≤ (Lnn : ℝ) := fun i j y hy ↦ by
    rw [hLnn]
    have h1 : ‖fderiv ℝ ch.Ψ y‖ * ‖e j‖ ≤ ch.L * 1 :=
      mul_le_mul (ch.norm_fderiv_Ψ_le y (hs hy)) (he j) (norm_nonneg _) ch.L_pos.le
    calc |⟪fderiv ℝ ch.Ψ y (e j), e i⟫_ℝ|
        ≤ ‖fderiv ℝ ch.Ψ y (e j)‖ * ‖e i‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ ch.Ψ y‖ * ‖e j‖) * ‖e i‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ ch.Ψ y).le_opNorm _) (norm_nonneg _)
      _ ≤ (ch.L * 1) * 1 :=
          mul_le_mul h1 (he i) (norm_nonneg _) (by linarith [ch.L_pos])
      _ = ch.L := by ring
  have hterm : ∀ σ : Equiv.Perm (Fin n), ∃ Kσ : ℝ≥0,
      LipschitzOnWith Kσ
        (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, ⟪fderiv ℝ ch.Ψ y (e i), e (σ i)⟫_ℝ)
        s := fun σ ↦ by
    obtain ⟨Kp, hKp, -⟩ := lipschitzOnWith_finset_prod_of_bdd (Finset.univ : Finset (Fin n))
      (f := fun i y ↦ ⟪fderiv ℝ ch.Ψ y (e i), e (σ i)⟫_ℝ)
      (K := fun _ ↦ ch.K) (M := fun _ ↦ Lnn)
      (fun i _ ↦ hEntryLip (σ i) i) (fun i _ y hy ↦ hEntryBdd (σ i) i y hy)
    refine ⟨Kp, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hKp ⊢
    intro x hx y hy
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [Real.dist_eq, ← mul_sub, abs_mul, hsign, one_mul]
    simpa [Real.dist_eq] using hKp x hx y hy
  choose Kσ hKσ using hterm
  refine ⟨∑ σ : Equiv.Perm (Fin n), Kσ σ, ?_⟩
  have hdet_eq : (fun y ↦ (fderiv ℝ ch.Ψ y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, ⟪fderiv ℝ ch.Ψ y (e i), e (σ i)⟫_ℝ := by
    ext y
    rw [det_clm_eq_matrix_det, Matrix.det_apply]
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, e]
  have hdet_lip : LipschitzOnWith (∑ σ : Equiv.Perm (Fin n), Kσ σ)
      (fun y ↦ (fderiv ℝ ch.Ψ y).det) s := by
    rw [hdet_eq]
    exact lipschitzOnWith_finset_sum Finset.univ fun σ _ ↦ hKσ σ
  rw [lipschitzOnWith_iff_dist_le_mul] at hdet_lip ⊢
  intro x hx y hy
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa [Real.dist_eq] using hdet_lip x hx y hy)

private lemma lipschitzOnWith_matrixBilinearForm_scaled_pushed {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {y₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hBV : ball y₀ R ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun y ↦ matrixBilinearForm (|(fderiv ℝ ch.Ψ y).det| • pushedMatrix ch (fun _ ↦ 1) y))
      (ball y₀ R) := by
  let Lnn : ℝ≥0 := Real.toNNReal ch.L
  have hLnn : (Lnn : ℝ) = ch.L := Real.coe_toNNReal _ ch.L_pos.le
  have hΨ_lip : LipschitzOnWith Lnn ch.Ψ (ball y₀ R) := by
    refine (convex_ball y₀ R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun y ↦ fderiv ℝ ch.Ψ y) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · exact ((ch.contDiffOn_Ψ.differentiableOn one_ne_zero y (hBV hy)).differentiableAt
        (ch.V.isOpen.mem_nhds (hBV hy))).hasFDerivAt.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, hLnn]
      exact ch.norm_fderiv_Ψ_le y (hBV hy)
  have hDΦΨ_lip : LipschitzOnWith (ch.K * Lnn) (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y)) (ball y₀ R) :=
    ch.lipschitz_fderiv_Φ.comp hΨ_lip (ch.mapsTo_Ψ.mono_left hBV)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he : ∀ i : Fin n, ‖e i‖ ≤ 1 := fun i ↦ by simp [e]
  have hEntryBdd : ∀ i k : Fin n, ∀ y ∈ ball y₀ R,
      |⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ| ≤ (Lnn : ℝ) := fun i k y hy ↦ by
    rw [hLnn]
    have h1 : ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖e i‖ ≤ ch.L * 1 :=
      mul_le_mul (ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ (hBV hy))) (he i) (norm_nonneg _) ch.L_pos.le
    calc |⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ|
        ≤ ‖fderiv ℝ ch.Φ (ch.Ψ y) (e i)‖ * ‖e k‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖e i‖) * ‖e k‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ ch.Φ (ch.Ψ y)).le_opNorm _) (norm_nonneg _)
      _ ≤ (ch.L * 1) * 1 :=
          mul_le_mul h1 (he k) (norm_nonneg _) (by linarith [ch.L_pos])
      _ = ch.L := by ring
  obtain ⟨Kd, hKd⟩ := lipschitzOnWith_abs_det_fderiv ch hBV
  let Mdet : ℝ≥0 := Real.toNNReal ((Nat.factorial n : ℝ) * ch.L ^ n)
  have hMdet_coe : (Mdet : ℝ) = (Nat.factorial n : ℝ) * ch.L ^ n :=
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ch.L_pos.le n))
  have hdet_bdd : ∀ y ∈ ball y₀ R, |(|(fderiv ℝ ch.Ψ y).det|)| ≤ (Mdet : ℝ) := fun y hy ↦ by
    rw [abs_abs, hMdet_coe]
    exact abs_det_clm_le _ (ch.norm_fderiv_Ψ_le y (hBV hy))
  have hentry_lip : ∀ k l : Fin n, ∃ Kkl : ℝ≥0,
      LipschitzOnWith Kkl
        (fun y ↦ |(fderiv ℝ ch.Ψ y).det| * pushedMatrix ch (fun _ ↦ 1) y k l) (ball y₀ R) := by
    intro k l
    have hpushed_eq : ∀ y, pushedMatrix ch (fun _ ↦ 1) y k l =
        ∑ i : Fin n, ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ *
          ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e l⟫_ℝ := fun y ↦ by
      rw [pushedMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.one_apply, e]
    have hterm_lip : ∀ i : Fin n,
        LipschitzOnWith ((ch.K * Lnn) * Lnn + Lnn * (ch.K * Lnn))
          (fun y ↦ ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ *
            ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e l⟫_ℝ) (ball y₀ R) := fun i ↦
      lipschitzOnWith_mul_of_bdd
        (lipschitzOnWith_inner_clm hDΦΨ_lip (e i) (e k) (he i) (he k))
        (lipschitzOnWith_inner_clm hDΦΨ_lip (e i) (e l) (he i) (he l))
        (hEntryBdd i k) (hEntryBdd i l)
    have hp_lip : LipschitzOnWith (∑ _i : Fin n, ((ch.K * Lnn) * Lnn + Lnn * (ch.K * Lnn)))
        (fun y ↦ pushedMatrix ch (fun _ ↦ 1) y k l) (ball y₀ R) := by
      simpa only [hpushed_eq] using
        lipschitzOnWith_finset_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ hterm_lip i
    let Mp : ℝ≥0 := (n : ℝ≥0) * Lnn ^ 2
    have hp_bdd : ∀ y ∈ ball y₀ R, |pushedMatrix ch (fun _ ↦ 1) y k l| ≤ (Mp : ℝ) := fun y hy ↦ by
      rw [hpushed_eq y]
      calc |∑ i : Fin n, ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ *
              ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e l⟫_ℝ|
          ≤ ∑ i : Fin n, |⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e k⟫_ℝ *
              ⟪fderiv ℝ ch.Φ (ch.Ψ y) (e i), e l⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (Lnn : ℝ) * (Lnn : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hEntryBdd i k y hy) (hEntryBdd i l y hy)
              (abs_nonneg _) Lnn.coe_nonneg
        _ = (Mp : ℝ) := by simp [Mp, sq]
    exact ⟨_, lipschitzOnWith_mul_of_bdd hKd hp_lip hdet_bdd hp_bdd⟩
  choose Kkl hKkl using hentry_lip
  refine ⟨∑ k : Fin n, ∑ l : Fin n, Kkl k l, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have hsub : ((matrixBilinearForm (|(fderiv ℝ ch.Ψ y).det| • pushedMatrix ch (fun _ ↦ 1) y) -
      matrixBilinearForm (|(fderiv ℝ ch.Ψ z).det| • pushedMatrix ch (fun _ ↦ 1) z)) η) ξ =
      ∑ k : Fin n, ∑ l : Fin n,
        (|(fderiv ℝ ch.Ψ y).det| * pushedMatrix ch (fun _ ↦ 1) y k l -
          |(fderiv ℝ ch.Ψ z).det| * pushedMatrix ch (fun _ ↦ 1) z k l) * (η k * ξ l) := by
    simp only [sub_apply, matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Real.norm_eq_abs, hsub]
  have hη : ∀ k : Fin n, |η k| ≤ ‖η‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η k
  have hξ : ∀ l : Fin n, |ξ l| ≤ ‖ξ‖ := fun l ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ l
  calc |∑ k : Fin n, ∑ l : Fin n,
          (|(fderiv ℝ ch.Ψ y).det| * pushedMatrix ch (fun _ ↦ 1) y k l -
            |(fderiv ℝ ch.Ψ z).det| * pushedMatrix ch (fun _ ↦ 1) z k l) * (η k * ξ l)|
      ≤ ∑ k : Fin n, ∑ l : Fin n,
          |( |(fderiv ℝ ch.Ψ y).det| * pushedMatrix ch (fun _ ↦ 1) y k l -
            |(fderiv ℝ ch.Ψ z).det| * pushedMatrix ch (fun _ ↦ 1) z k l) * (η k * ξ l)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k : Fin n, ∑ l : Fin n, ((Kkl k l : ℝ) * dist y z) * (‖η‖ * ‖ξ‖) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hkl := (lipschitzOnWith_iff_dist_le_mul.1 (hKkl k l)) y hy z hz
        rw [Real.dist_eq] at hkl
        exact mul_le_mul hkl
          (mul_le_mul (hη k) (hξ l) (abs_nonneg _) (norm_nonneg _))
          (by positivity) (by positivity)
    _ = ((∑ k : Fin n, ∑ l : Fin n, Kkl k l : ℝ≥0) : ℝ) * dist y z * ‖η‖ * ‖ξ‖ := by
        push_cast
        simp only [← Finset.sum_mul]
        ring

private lemma fderiv_Ψ_comp_fderiv_Φ {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    (fderiv ℝ ch.Ψ y).comp (fderiv ℝ ch.Φ (ch.Ψ y)) = ContinuousLinearMap.id ℝ _ := by
  have hx : ch.Ψ y ∈ (ch.U : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Ψ hy
  have hΨ : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) (ch.Φ (ch.Ψ y)) := by
    rw [ch.phi_psi hy]
    exact ((ch.contDiffOn_Ψ.differentiableOn one_ne_zero _ hy).differentiableAt
      (ch.V.isOpen.mem_nhds hy)).hasFDerivAt
  have hΦ : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
    ((ch.contDiffOn_Φ.differentiableOn one_ne_zero _ hx).differentiableAt
      (ch.U.isOpen.mem_nhds hx)).hasFDerivAt
  have hcomp : HasFDerivAt (ch.Ψ ∘ ch.Φ) ((fderiv ℝ ch.Ψ y).comp (fderiv ℝ ch.Φ (ch.Ψ y)))
      (ch.Ψ y) := hΨ.comp (ch.Ψ y) hΦ
  have hev : id =ᶠ[nhds (ch.Ψ y)] (ch.Ψ ∘ ch.Φ) :=
    Filter.eventually_of_mem (ch.U.isOpen.mem_nhds hx) fun z hz ↦ (ch.leftInvOn hz).symm
  exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id (ch.Ψ y))

end FlattenedLipschitz

/-! ### Local `H²` regularity near boundary points of a `C^{1,1}` domain -/

section BoundaryH2

private lemma boundary_h2_pullback_integrals {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))}
    {f_tilde : Lp ℝ 2 (volume.restrict (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))))}
    (hf_tilde_ae : (f_tilde : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (ch.flatSlice : Set _)] fun y ↦ |(fderiv ℝ ch.Ψ y).det| * (-f (ch.Ψ y)))
    (u_dom : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice 2)
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice 2) :
    let hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
      (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
    let hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
    let hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
      fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
    let hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
      fun y hy ↦ ch.le_abs_det_Ψ y hy.2
    let hΦ_diff : DifferentiableOn ℝ ch.Φ ch.domainSlice :=
      (ch.contDiffOn_Φ.mono inf_le_right).differentiableOn one_ne_zero
    let hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
    let hΦ_L : ∀ x ∈ (ch.domainSlice : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L :=
      fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2
    let hΦ_det : ∀ x ∈ (ch.domainSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| :=
      fun x hx ↦ ch.le_abs_det_Φ x hx.2
    let v₁ := W1p.compL ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
      hΨ_L ch.c_pos hΨ_det u_dom
    let w_dom := W1p.compL ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice
      hΦ_L ch.c_pos hΦ_det w
    (∫ x in (ch.domainSlice : Set _), W1p.gradient w_dom x ⬝ᵥ W1p.gradient u_dom x =
      energyFormH1 (fun y ↦ |(fderiv ℝ ch.Ψ y).det| • pushedMatrix ch (fun _ ↦ 1) y)
        0 0 v₁ w) ∧
    (∫ x in (ch.domainSlice : Set _), (-f x) * W1p.value w_dom x =
      ∫ y in (ch.flatSlice : Set _), f_tilde y * W1p.value w y) := by
  intro hΨ_diff hΨ_inj hΨ_L hΨ_det hΦ_diff hΦ_inj hΦ_L hΦ_det v₁ w_dom
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous hΨ_aem
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  have himg : ch.Ψ '' (ch.flatSlice : Set _) = (ch.domainSlice : Set _) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ch.mapsTo_Ψ_slice hy
    · intro hx; exact ⟨ch.Φ x, ch.mapsTo_Φ_slice hx, ch.psi_phi hx.2⟩
  have hΨ_fderiv : ∀ y ∈ (ch.flatSlice : Set _),
      HasFDerivWithinAt ch.Ψ (fderiv ℝ ch.Ψ y) ch.flatSlice y := fun y hy ↦
    ((hΨ_diff y hy).differentiableAt
      (ch.flatSlice.isOpen.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
  constructor
  · let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      W1p.gradient w_dom x ⬝ᵥ W1p.gradient u_dom x
    have hset₁ : ∫ x in (ch.domainSlice : Set _), g₁ x =
        ∫ x in ch.Ψ '' (ch.flatSlice : Set _), g₁ x := by rw [himg]
    change ∫ x in (ch.domainSlice : Set _), g₁ x = _
    rw [hset₁,
      integral_image_eq_integral_abs_det_fderiv_smul volume ch.flatSlice.isOpen.measurableSet
        hΨ_fderiv hΨ_inj,
      energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [haeΨ (W1p.gradient_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj
        ch.mapsTo_Φ_slice hΦ_L ch.c_pos hΦ_det w),
      W1p.gradient_compL_ae ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
        hΨ_L ch.c_pos hΨ_det u_dom,
      ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hwg hvg hy
    have hu_eq : (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint (W1p.gradient v₁ y) =
        W1p.gradient u_dom (ch.Ψ y) := by
      have hid := congrArg ContinuousLinearMap.adjoint (fderiv_Ψ_comp_fderiv_Φ ch hy.2)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hid
      rw [hvg]
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun T ↦ T (W1p.gradient u_dom (ch.Ψ y))) hid
    dsimp only [g₁]
    rw [hwg, ch.phi_psi hy.2, ← hu_eq, smul_eq_mul,
      matrixBilinearForm_smul_apply, pushedMatrix_bilinear, matrixBilinearForm_apply,
      Matrix.one_mulVec]
  · let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (-f x) * W1p.value w_dom x
    have hset₂ : ∫ x in (ch.domainSlice : Set _), g₂ x =
        ∫ x in ch.Ψ '' (ch.flatSlice : Set _), g₂ x := by rw [himg]
    change ∫ x in (ch.domainSlice : Set _), g₂ x = _
    rw [hset₂,
      integral_image_eq_integral_abs_det_fderiv_smul volume ch.flatSlice.isOpen.measurableSet
        hΨ_fderiv hΨ_inj]
    refine integral_congr_ae ?_
    filter_upwards [haeΨ (W1p.value_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj
        ch.mapsTo_Φ_slice hΦ_L ch.c_pos hΦ_det w),
      hf_tilde_ae,
      ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hvw hft hy
    dsimp only [g₂]
    rw [hvw, ch.phi_psi hy.2, smul_eq_mul]
    conv_rhs => rw [hft]
    ring

private lemma boundary_h2_weak_flat {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))}
    {u₁ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2}
    (hweak : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ
          W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (-f x) * W1p.value (φ : W1p volume Omega 2) x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (ch : C11Chart hn Omega x₀) :
    ∃ (v₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice 2)
      (f_tilde : Lp ℝ 2 (volume.restrict (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))))),
      ((W1p.value v₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
        fun y ↦ W1p.value (u₁ : W1p volume Omega 2) (ch.Ψ y)) ∧
      ∀ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice 2,
        energyFormH1 (fun y ↦ |(fderiv ℝ ch.Ψ y).det| • pushedMatrix ch (fun _ ↦ 1) y)
          0 0 v₁ (w : W1p volume ch.flatSlice 2) =
          ∫ y in (ch.flatSlice : Set _),
            f_tilde y * W1p.value (w : W1p volume ch.flatSlice 2) y := by
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
    fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
  have hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
    fun y hy ↦ ch.le_abs_det_Ψ y hy.2
  have hΦ_diff : DifferentiableOn ℝ ch.Φ ch.domainSlice :=
    (ch.contDiffOn_Φ.mono inf_le_right).differentiableOn one_ne_zero
  have hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
  have hΦ_L : ∀ x ∈ (ch.domainSlice : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L :=
    fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2
  have hΦ_det : ∀ x ∈ (ch.domainSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| :=
    fun x hx ↦ ch.le_abs_det_Φ x hx.2
  let u_dom : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice 2 :=
    W1p.restrictL hdom (u₁ : W1p volume Omega 2)
  let v₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice 2 :=
    W1p.compL ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice hΨ_L ch.c_pos hΨ_det u_dom
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous hΨ_aem
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  have hv₁_u₁ : (W1p.value v₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ W1p.value (u₁ : W1p volume Omega 2) (ch.Ψ y) := by
    filter_upwards [W1p.value_compL_ae ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
        hΨ_L ch.c_pos hΨ_det u_dom,
      haeΨ (W1p.value_restrictL_ae hdom (u₁ : W1p volume Omega 2))] with y h1 h2
    exact h1.trans h2
  let f_tilde_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ |(fderiv ℝ ch.Ψ y).det| * (-f (ch.Ψ y))
  have hdet_cont : ContinuousOn (fun y ↦ |(fderiv ℝ ch.Ψ y).det|) ch.flatSlice := by
    obtain ⟨Kd, hKd⟩ := lipschitzOnWith_abs_det_fderiv ch
      (s := (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))) (fun _ hy ↦ hy.2)
    exact hKd.continuousOn
  have hf_dom_mem : MemLp (f : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (ch.domainSlice : Set _)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hdom) le_rfl)
  have hf_comp_mem : MemLp (fun y ↦ -f (ch.Ψ y)) 2 (volume.restrict (ch.flatSlice : Set _)) := by
    have h1 : MemLp ((f : EuclideanSpace ℝ (Fin n) → ℝ) ∘ ch.Ψ) 2
        (volume.restrict (ch.flatSlice : Set _)) :=
      (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 <|
        (eLpNorm_comp_le_of_map_le_smul (g := (f : _ → ℝ)) hΨ_aem hmapΨ 2).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
            (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ch.c_pos).ne')) hf_dom_mem.eLpNorm_lt_top)
    exact h1.neg
  have hf_tilde_mem : MemLp f_tilde_fn 2 (volume.restrict (ch.flatSlice : Set _)) := by
    refine (hf_comp_mem.const_mul ((Nat.factorial n : ℝ) * ch.L ^ n)).of_le
      ((hdet_cont.aestronglyMeasurable ch.flatSlice.isOpen.measurableSet).mul
        hf_comp_mem.aestronglyMeasurable) ?_
    have hfac : |((Nat.factorial n : ℝ) * ch.L ^ n)| = (Nat.factorial n : ℝ) * ch.L ^ n :=
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ch.L_pos.le n))
    filter_upwards [ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hy
    simp only [f_tilde_fn, Real.norm_eq_abs]
    rw [abs_mul, abs_abs, abs_mul, hfac]
    exact mul_le_mul_of_nonneg_right
      (abs_det_clm_le _ (ch.norm_fderiv_Ψ_le y hy.2)) (abs_nonneg _)
  let f_tilde : Lp ℝ 2 (volume.restrict (ch.flatSlice : Set _)) := hf_tilde_mem.toLp f_tilde_fn
  have hf_tilde_ae : (f_tilde : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (ch.flatSlice : Set _)] f_tilde_fn := hf_tilde_mem.coeFn_toLp
  refine ⟨v₁, f_tilde, hv₁_u₁, fun w ↦ ?_⟩
  let w_dom : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice 2 :=
    W1p.compL ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice hΦ_L ch.c_pos hΦ_det
      (w : W1p volume ch.flatSlice 2)
  have hw_dom0 : w_dom ∈ w1p0Submodule volume ch.domainSlice 2 :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj
      ch.mapsTo_Φ_slice hΦ_L ch.c_pos hΦ_det (ch.contDiffOn_Ψ.continuousOn.mono inf_le_right)
      ch.mapsTo_Ψ_slice (ch.leftInvOn.mono inf_le_right) w.property
  let φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 :=
    W1p0.extendByZeroL hdom ⟨w_dom, hw_dom0⟩
  have hφ_eq := hweak φ
  have hφ_val_ind : (W1p.value (φ : W1p volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Omega]
        (ch.domainSlice : Set _).indicator (W1p.value w_dom : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ ch.domainSlice.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hdom) (W1p.value w_dom)
  have hφ_grad_ind : (W1p.gradient (φ : W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict Omega]
        (ch.domainSlice : Set _).indicator
          (W1p.gradient w_dom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    rw [W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ ch.domainSlice.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hdom) (W1p.gradient w_dom)
  have hlhs_dom : ∫ x in (Omega : Set _),
      W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (ch.domainSlice : Set _),
        W1p.gradient w_dom x ⬝ᵥ W1p.gradient u_dom x := by
    have h1 : ∫ x in (Omega : Set _),
        W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ W1p.gradient (u₁ : W1p volume Omega 2) x =
        ∫ x in (Omega : Set _), (ch.domainSlice : Set _).indicator
          (fun x ↦ W1p.gradient w_dom x ⬝ᵥ W1p.gradient (u₁ : W1p volume Omega 2) x) x := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_grad_ind] with x hx
      by_cases hxd : x ∈ (ch.domainSlice : Set _)
      · simp [hx, hxd]
      · simp [hx, hxd]
    rw [h1, setIntegral_indicator ch.domainSlice.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hdom)]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hdom (u₁ : W1p volume Omega 2)] with x hx
    rw [hx]
  have hrhs_dom : ∫ x in (Omega : Set _),
      (-f x) * W1p.value (φ : W1p volume Omega 2) x =
      ∫ x in (ch.domainSlice : Set _), (-f x) * W1p.value w_dom x := by
    have h1 : ∫ x in (Omega : Set _),
        (-f x) * W1p.value (φ : W1p volume Omega 2) x =
        ∫ x in (Omega : Set _), (ch.domainSlice : Set _).indicator
          (fun x ↦ (-f x) * W1p.value w_dom x) x := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_val_ind] with x hx
      by_cases hxd : x ∈ (ch.domainSlice : Set _)
      · simp [hx, hxd]
      · simp [hx, hxd]
    rw [h1, setIntegral_indicator ch.domainSlice.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hdom)]
  obtain ⟨hlhs_flat, hrhs_flat⟩ :=
    boundary_h2_pullback_integrals ch hf_tilde_ae u_dom (w : W1p volume ch.flatSlice 2)
  rw [← hlhs_flat, ← hlhs_dom, hφ_eq, hrhs_dom, hrhs_flat]

private lemma exists_boundary_h2_local {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))}
    {u₁ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2}
    (hweak : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ
          W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (-f x) * W1p.value (φ : W1p volume Omega 2) x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (ch : C11Chart hn Omega x₀) :
    ∃ (N : Opens (EuclideanSpace ℝ (Fin n))), x₀ ∈ (N : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ W : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ N) 2 2,
        (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ N : Opens _) : Set _)]
            W1p.value (u₁ : W1p volume Omega 2) := by
  have hy₀V : ch.Φ x₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  obtain ⟨R, hRpos, hBV⟩ := Metric.isOpen_iff.1 ch.V.isOpen (ch.Φ x₀) hy₀V
  let r : ℝ := R / 2
  have hrpos : 0 < r := half_pos hRpos
  let U_B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball (ch.Φ x₀) (2 * r), isOpen_ball⟩
  let V_B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball (ch.Φ x₀) r, isOpen_ball⟩
  have hUB_sub_V : (U_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ ch.V := by
    have h2r : 2 * r = R := by dsimp only [r]; ring
    simpa only [U_B, Opens.coe_mk, h2r] using hBV
  obtain ⟨v₁, f_tilde, hv₁_u₁, hweak_flat⟩ := boundary_h2_weak_flat hweak ch
  let a_tilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ |(fderiv ℝ ch.Ψ y).det| • pushedMatrix ch (fun _ ↦ 1) y
  -- Check uniform ellipticity and Lipschitz continuity of `a_tilde` on `ch.flatSlice ∩ U_B`.
  have ha_pushed := pushedMatrix_uniformlyEllipticOn ch
    (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin n))))
  have ha_tilde_ell : UniformlyEllipticOn ((ch.flatSlice : Set _) ∩ U_B) a_tilde
      (ch.c * (1 / ch.L ^ 2)) (((Nat.factorial n : ℝ) * ch.L ^ n) * (1 * ch.L ^ 2)) := by
    have hMdet_pos : 0 < (Nat.factorial n : ℝ) * ch.L ^ n :=
      mul_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) (pow_pos ch.L_pos n)
    rw [uniformlyEllipticOn_iff] at ha_pushed ⊢
    rcases ha_pushed with ⟨hlam_p, hle_p, hpt_p⟩
    refine ⟨mul_pos ch.c_pos hlam_p, ?_, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · have hdet_le_M : ch.c ≤ (Nat.factorial n : ℝ) * ch.L ^ n :=
        (ch.le_abs_det_Ψ _ hy₀V).trans (abs_det_clm_le _ (ch.norm_fderiv_Ψ_le _ hy₀V))
      exact mul_le_mul hdet_le_M hle_p hlam_p.le hMdet_pos.le
    · have hq := (hpt_p hy.1).1 ξ
      have hd := ch.le_abs_det_Ψ y hy.1.2
      rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← Matrix.toQuadraticForm'_apply]
      calc ch.c * (1 / ch.L ^ 2) * ‖ξ‖ ^ 2
          = ch.c * (1 / ch.L ^ 2 * ‖ξ‖ ^ 2) := by ring
        _ ≤ |(fderiv ℝ ch.Ψ y).det| * (pushedMatrix ch (fun _ ↦ 1) y).toQuadraticForm' ξ :=
            mul_le_mul hd hq (by positivity) (abs_nonneg _)
    · have hu := (hpt_p hy.1).2 η ξ
      have hd_le := abs_det_clm_le _ (ch.norm_fderiv_Ψ_le y hy.1.2)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_abs]
      calc |(fderiv ℝ ch.Ψ y).det| * |η ⬝ᵥ (pushedMatrix ch (fun _ ↦ 1) y).mulVec ξ|
          ≤ ((Nat.factorial n : ℝ) * ch.L ^ n) * (1 * ch.L ^ 2 * ‖η‖ * ‖ξ‖) :=
            mul_le_mul hd_le hu (abs_nonneg _) hMdet_pos.le
        _ = (Nat.factorial n : ℝ) * ch.L ^ n * (1 * ch.L ^ 2) * ‖η‖ * ‖ξ‖ := by ring
  obtain ⟨Ka, hKa⟩ := lipschitzOnWith_matrixBilinearForm_scaled_pushed ch hUB_sub_V
  -- Verify `hu0` (cutoff zero-trace preservation on `U_B`) via `exists_flat_w1p0_mul_of_mem_w1p0`.
  have hu0 : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (U_B : Set _) →
      ∃ w : W1p0 volume ch.flatSlice 2,
        W1p.value (w : W1p volume ch.flatSlice 2) =ᵐ[volume.restrict ch.flatSlice]
          fun y ↦ ψ y * W1p.value v₁ y := fun ψ hψ hψc hψs ↦
    exists_flat_w1p0_mul_of_mem_w1p0 ch ENNReal.ofNat_ne_top
        (u₁ : W1p volume Omega 2) u₁.property v₁
      hv₁_u₁ hψ hψc (hψs.trans hUB_sub_V)
  -- Apply flat-boundary `H²` regularity on `ch.flatSlice ⊓ V_B`.
  let ν : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hν : ν ≠ 0 := by
    intro h0
    have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h0
    simp [ν] at this
  have hH_iff : ∀ y, y ∈ upperHalfSpace hn ↔ (0 : ℝ) < ⟪y, ν⟫_ℝ := fun y ↦ by
    change y ∈ (upperHalfSpace hn : Set _) ↔ _
    rw [mem_upperHalfSpace]
    dsimp only [ν]
    rw [EuclideanSpace.inner_single_right]
    simp
  have hΩU : (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ∩
        (U_B : Set (EuclideanSpace ℝ (Fin n))) =
      (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩
        (U_B : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y; exact ⟨fun hy ↦ ⟨hy.1.1, hy.2⟩, fun hy ↦ ⟨⟨hy.1, hUB_sub_V hy.2⟩, hy.2⟩⟩
  have hVB_cl : closure (V_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (U_B : Set _) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hVB_cpt : IsCompact (closure (V_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall (ch.Φ x₀) r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  obtain ⟨W_flat, hW_flat⟩ :=
    ha_tilde_ell.exists_lowerOrder_eq_restrictL_of_halfSpace (H := upperHalfSpace hn) (c₀ := 0)
      hν hH_iff hΩU (hKa.mono inter_subset_right)
      (memLp_top_const (0 : EuclideanSpace ℝ (Fin n))) (memLp_top_const (0 : ℝ))
      hweak_flat hu0 hVB_cpt hVB_cl
  -- Pull `W_flat ∈ W^{2,2}(ch.flatSlice ⊓ V_B)` back along `ch.Φ` to `Omega ⊓ N`.
  let N : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(ch.U : Set _) ∩ ch.Φ ⁻¹' (V_B : Set _),
      ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen V_B.isOpen⟩
  have hx₀N : x₀ ∈ (N : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨ch.mem_U, show ch.Φ x₀ ∈ ball (ch.Φ x₀) r from mem_ball_self hrpos⟩
  have hS_sub_dom : ((Omega ⊓ N : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) ⊆ (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hΦ_maps_SV : MapsTo ch.Φ ((Omega ⊓ N : Opens _) : Set _)
      ((ch.flatSlice ⊓ V_B : Opens _) : Set _) := fun x hx ↦
    ⟨ch.mapsTo_Φ_slice ⟨hx.1, hx.2.1⟩, hx.2.2⟩
  obtain ⟨W_dom, -, hW_val, -, -, -⟩ :=
    exists_wkp2_comp_c11 (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (ch.contDiffOn_Φ.mono (hS_sub_dom.trans inf_le_right))
      (ch.injOn_Φ.mono (hS_sub_dom.trans inf_le_right))
      hΦ_maps_SV ch.L_pos.le (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2.1)
      ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2.1)
      (ch.lipschitz_fderiv_Φ.mono (hS_sub_dom.trans inf_le_right)) W_flat
  have hmapΦ_S : (volume.restrict ((Omega ⊓ N : Opens _) : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict ((ch.flatSlice ⊓ V_B : Opens _) : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume (Omega ⊓ N).isOpen
      ((ch.contDiffOn_Φ.mono (hS_sub_dom.trans inf_le_right)).differentiableOn one_ne_zero)
      (ch.injOn_Φ.mono (hS_sub_dom.trans inf_le_right)) hΦ_maps_SV ch.c_pos
      (fun x hx ↦ ch.le_abs_det_Φ x hx.2.1)
  have haeΦ_S : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ y ∂volume.restrict ((ch.flatSlice ⊓ V_B : Opens _) : Set _), P y) →
        ∀ᵐ x ∂volume.restrict ((Omega ⊓ N : Opens _) : Set _), P (ch.Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      ((ch.contDiffOn_Φ.continuousOn.mono (hS_sub_dom.trans inf_le_right)).aemeasurable
        (Omega ⊓ N).isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΦ_S) hP
  have hW_flat_val : (Wkp.value 2 W_flat : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ((ch.flatSlice ⊓ V_B : Opens _) : Set _)] W1p.value v₁ := by
    have h1 : Wkp.value 2 W_flat =
        W1p.value (W1p.restrictL (inf_le_left : ch.flatSlice ⊓ V_B ≤ _) v₁) := by
      have h0 : Wkp.value 1 (Wkp.lowerOrder 1 W_flat) = W1p.value (Wkp.lowerOrder 1 W_flat) :=
        Wkp.value_one (Wkp.lowerOrder 1 W_flat)
      rw [Wkp.value_succ 1 W_flat, h0, hW_flat]
    rw [h1]
    exact W1p.value_restrictL_ae (inf_le_left : ch.flatSlice ⊓ V_B ≤ ch.flatSlice) v₁
  refine ⟨N, hx₀N, W_dom, ?_⟩
  filter_upwards [hW_val, haeΦ_S hW_flat_val,
    haeΦ_S (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : ch.flatSlice ⊓ V_B ≤ ch.flatSlice)) hv₁_u₁),
    ae_restrict_mem (Omega ⊓ N).isOpen.measurableSet] with x h1 h2 h3 hx
  rw [h1, h2, h3, ch.psi_phi hx.2.1]

end BoundaryH2

/-! ### Global `H²` Poisson solver -/

section PoissonSolver

private lemma strongNonDivergenceOp_one_zero_zero_eq_trace {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    strongNonDivergenceOp (fun _ ↦ 1) 0 0 u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Wkp.iteratedGradient 1 u x) := by
  have hid : matrixToCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
    ext v i
    simp [matrixToCLM_apply, Matrix.one_apply]
  have htr := traceCLM_matrixToCLM_comp (1 : Matrix (Fin n) (Fin n) ℝ)
    (Wkp.iteratedGradient 1 u x)
  rw [hid, ContinuousLinearMap.id_comp, TauCeti.traceCLM_apply] at htr
  rw [strongNonDivergenceOp_apply, ← htr]
  simp

private lemma exists_interior_h2_local {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))}
    {u₁ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2}
    (hweak_energy : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume Omega 2) (φ : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), (-f : Lp ℝ 2 (volume.restrict Omega)) x *
          W1p.value (φ : W1p volume Omega 2) x)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ N : Opens (EuclideanSpace ℝ (Fin n)), x ∈ (N : Set _) ∧
      ∃ W : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ N) 2 2,
        (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ N : Opens _) : Set _)]
            W1p.value (u₁ : W1p volume Omega 2) := by
  obtain ⟨r, hrpos, hrΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hxΩ
  let N : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x (r / 2), isOpen_ball⟩
  have hN_cl : closure (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega :=
    closure_ball_subset_closedBall.trans
      ((closedBall_subset_ball (half_lt_self hrpos)).trans hrΩ)
  have hN_cpt : IsCompact (closure (N : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hA : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) ξ) := by
    intro ξ
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (lam := 1) one_pos hA
    (memLp_top_const (0 : EuclideanSpace ℝ (Fin n))) (memLp_top_const (0 : ℝ))
    hweak_energy hN_cpt hN_cl
  have hON_le : Omega ⊓ N ≤ N := inf_le_right
  refine ⟨N, show x ∈ ball x (r / 2) from mem_ball_self (half_pos hrpos),
    Wkp.restrictL hON_le 2 U, ?_⟩
  have hU_val : Wkp.value 2 U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hN_cl))
        (u₁ : W1p volume Omega 2)) := by
    have h0 : Wkp.value 1 (Wkp.lowerOrder 1 U) = W1p.value (Wkp.lowerOrder 1 U) :=
      Wkp.value_one (Wkp.lowerOrder 1 U)
    rw [Wkp.value_succ 1 U, h0, hU]
  have hU_ae : (Wkp.value 2 U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (N : Set _)] W1p.value (u₁ : W1p volume Omega 2) := by
    rw [hU_val]
    exact W1p.value_restrictL_ae
      (SetLike.coe_subset_coe.mp (subset_closure.trans hN_cl)) (u₁ : W1p volume Omega 2)
  filter_upwards [Wkp.value_restrictL_ae hON_le 2 U,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hON_le) hU_ae] with y h1 h2
  exact h1.trans h2

private lemma hasWeakFDerivOn_value_of_firstOrder_eq {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2}
    {u₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2 2}
    (hu₂_fo : Wkp.firstOrder 1 u₂ = u₁) :
    HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega
      (Wkp.value 2 u₂) (fun x ↦ innerSL ℝ (W1p.gradient u₁ x)) := by
  have h0 := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u₂)
  rw [← Wkp.value_succ 1 u₂] at h0
  have hgrad_eq : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u₂) = W1p.gradient u₁ :=
    (Wkp.gradient_firstOrder_one u₂).symm.trans (congrArg W1p.gradient hu₂_fo)
  exact h0.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hgrad_eq])

private lemma integral_inner_gradient_testFunction_eq_setIntegral_dotProduct {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, W1p.gradient u₁ x⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x ⬝ᵥ W1p.gradient u₁ x := by
  have hgrad_zero : ∀ x ∉ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, W1p.gradient u₁ x⟫_ℝ = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      fun ht ↦ hx (φ.tsupport_subset ht)
    have hzero_nbhd : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[nhds x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hnot
    have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
      rw [hzero_nbhd.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    simp [gradient, hfd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgrad_zero]
  refine integral_congr_ae ?_
  have hgφ : (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      =ᵐ[volume.restrict Omega] _root_.gradient (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  filter_upwards [hgφ] with x hx
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma integral_neg_mul_value_testFunction_eq {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-f x) * W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x =
      -∫ x, (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • f x := by
  have hval_zero : ∀ x ∉ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • f x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      fun ht ↦ hx (φ.tsupport_subset ht)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hval_zero, ← integral_neg]
  refine integral_congr_ae ?_
  have hvφ : (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Omega] (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    rw [W1p.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae 2 φ
  filter_upwards [hvφ] with x hx
  rw [hx, smul_eq_mul]
  ring

private lemma strong_trace_eq_of_weak_poisson {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))}
    {u₁ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2}
    {u₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2 2}
    (hu₂_fo : Wkp.firstOrder 1 u₂ = (u₁ : W1p volume Omega 2))
    (hweak_dot : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ
          W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-f x) * W1p.value (φ : W1p volume Omega 2) x) :
    strongNonDivergenceOp (fun _ ↦ 1) 0 0 u₂ =ᵐ[volume.restrict Omega] f := by
  have hw_val := hasWeakFDerivOn_value_of_firstOrder_eq hu₂_fo
  have htr_ae : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (Wkp.iteratedGradient 1 u₂ x)) =ᵐ[volume.restrict Omega] f := by
    rw [← Wkp.forall_integral_laplacian_smul_value_eq_iff u₂
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).locallyIntegrable (by norm_num)))]
    intro φ
    rw [hw_val.integral_laplacian_smul_eq_neg_integral_inner φ,
      integral_inner_gradient_testFunction_eq_setIntegral_dotProduct (u₁ : W1p volume Omega 2) φ]
    let vφ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2 :=
      ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have htest : ∫ x in (Omega : Set _),
        W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x ⬝ᵥ
          W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (Omega : Set _), (-f x) * W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x :=
      hweak_dot vφ
    rw [htest, integral_neg_mul_value_testFunction_eq f φ, neg_neg]
  filter_upwards [htr_ae] with x hx
  rw [strongNonDivergenceOp_one_zero_zero_eq_trace, hx]

/-- **Global `H²` Dirichlet solvability for the Poisson equation on bounded `C^{1,1}` domains.**
For every bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) and every `f ∈ L²(Ω)`, there exists
`u ∈ ZeroTraceW2p volume Omega 2` solving `strongNonDivergenceOp (fun _ ↦ 1) 0 0 u = f`
almost everywhere on `Ω`. -/
theorem exists_poisson_h2_solution {n : ℕ} (hn : 0 < n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2,
      strongNonDivergenceOp (fun _ ↦ 1) 0 0 u.val =ᵐ[volume.restrict Omega] f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨R, -, hball⟩ := hΩ.isBounded.subset_ball_lt 0 0
  obtain ⟨u₁, hu₁_weak, -⟩ :=
    existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball (-f)
  have hweak_dot : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        W1p.gradient (φ : W1p volume Omega 2) x ⬝ᵥ
          W1p.gradient (u₁ : W1p volume Omega 2) x =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (-f x) * W1p.value (φ : W1p volume Omega 2) x := by
    intro φ
    have h := (isWeakSolutionDirichlet_one_zero_zero_iff (-f) u₁).1 hu₁_weak φ
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply]
  have hweak_energy : ∀ φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume Omega 2) (φ : W1p volume Omega 2) =
        ∫ x in (Omega : Set _), (-f : Lp ℝ 2 (volume.restrict Omega)) x *
          W1p.value (φ : W1p volume Omega 2) x :=
    (isWeakSolutionDirichlet_iff (-f) u₁).1 hu₁_weak
  -- Construct local `H²` representatives around every point of `closure Ω`.
  have hloc : ∀ x : closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∃ N : Opens (EuclideanSpace ℝ (Fin (m + 1))),
        (x : EuclideanSpace ℝ (Fin (m + 1))) ∈ (N : Set _) ∧
        ∃ W : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (Omega ⊓ N) 2 2,
          (Wkp.value 2 W : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            =ᵐ[volume.restrict ((Omega ⊓ N : Opens _) : Set _)]
              W1p.value (u₁ : W1p volume Omega 2) := by
    intro ⟨x, hxcl⟩
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))
    · exact exists_interior_h2_local hweak_energy hxΩ
    · have hxfr : x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [frontier, Omega.isOpen.interior_eq]; exact ⟨hxcl, hxΩ⟩
      obtain ⟨ch⟩ := exists_c11Chart hn hΩ hxfr
      exact exists_boundary_h2_local hweak_dot ch
  choose N hN_mem W hW_val using hloc
  -- Extract a finite open cover of compact `closure Ω` and glue local `H²` solutions on `Ω`.
  have hcl_cpt : IsCompact (closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    hΩ.isBounded.isCompact_closure
  obtain ⟨d, hd_cov⟩ := hcl_cpt.elim_finite_subcover
    (fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↦
      (N x : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (fun x ↦ (N x).isOpen)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hN_mem ⟨x, hx⟩⟩)
  have hcov : Omega ≤ ⨆ i : d, Omega ⊓ N i.val := by
    intro x hx
    have hmem := hd_cov (subset_closure hx)
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨i, hi, hxN⟩
    exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hx, hxN⟩
  obtain ⟨u₂, hu₂_val, -, -⟩ := Wkp.exists_glue (V := fun i : d ↦ Omega ⊓ N i.val)
    (fun _ ↦ inf_le_left) hcov 2 (fun i : d ↦ W i.val) (fun i : d ↦ hW_val i.val)
  have hu₂_fo : Wkp.firstOrder 1 u₂ = (u₁ : W1p volume Omega 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_firstOrder]
    exact hu₂_val
  have hu₂_zero : u₂ ∈ zeroTraceW2pSubmodule volume Omega 2 :=
    mem_zeroTraceW2pSubmodule.2 (hu₂_fo ▸ u₁.property)
  exact ⟨⟨u₂, hu₂_zero⟩, strong_trace_eq_of_weak_poisson hu₂_fo hweak_dot⟩

end PoissonSolver

end TauCeti.PDE.DirichletW2p
