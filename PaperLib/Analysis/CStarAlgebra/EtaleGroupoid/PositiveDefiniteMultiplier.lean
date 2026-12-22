/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.ReducedCStar
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Positive-Definite Multipliers and Conditionally Negative Definite Functions

Given a twist `E : Twist G` over a locally compact Hausdorff étale groupoid `G`, this module
formalizes positive-definite functions and Schur multipliers on $C_r^*(\Sigma; G)$, complete
positivity and exact operator norm formulas for Schur multipliers, reduced-norm convergence on
compactly supported sections, and Schoenberg's exponential criterion for conditionally negative
definite functions:

1. **Positive-definite functions on groupoids (`IsGroupoidPositiveDefinite`)**:
   Hermitian symmetry `conj_ginv`, unit non-negativity `unit_nonneg`, geometric-mean bounds
   `norm_sq_le_unit_mul_unit`, `norm_le_max_unit`, `norm_le_of_forall_unit_le`, and
   `norm_le_one_of_unit_eq_one`, and closure under sums, non-negative scalars, and Hadamard
   pointwise products.
2. **Schur multipliers and complete positivity (`schurMultiplier`, `schurMultiplierCP`)**:
   bounded continuous positive-definite functions $k \colon G \to \mathbb{C}$ induce completely
   positive bounded linear Schur multipliers $M_k \colon C_r^*(\Sigma; G) \to C_r^*(\Sigma; G)$
   intertwining `fourierCoeff`, mapping into $C_c(\Sigma; G)$ when $k$ is compactly supported,
   and satisfying $\|M_k\| = \sup_{x \in G^{(0)}} |k(x)| = \sup_{\gamma \in G} |k(\gamma)|$.
3. **Convergence on $C_c(\Sigma; G)$ and Schoenberg's criterion
   (`tendsto_schurMultiplier_toReducedGroupoidCStar`, `IsGroupoidConditionallyNegDef`,
   `isGroupoidPositiveDefinite_exp_neg`)**.

## Main declarations

* `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite`,
  `CStarAlgebra.EtaleGroupoid.isGroupoidPositiveDefinite_one`,
  `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite.mul`,
  `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite.norm_sq_le_unit_mul_unit`,
  `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite.norm_le_max_unit`,
  `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite.norm_le_of_forall_unit_le`,
  `CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite.norm_le_one_of_unit_eq_one`
* `CStarAlgebra.EtaleGroupoid.CompactlySupportedSection.smulFun`,
  `CStarAlgebra.EtaleGroupoid.VanishingAtInfinitySection.smulFun`,
  `CStarAlgebra.EtaleGroupoid.VanishingAtInfinitySection.compactlySupportedSmul`
* `CStarAlgebra.EtaleGroupoid.schurMultiplier`, `CStarAlgebra.EtaleGroupoid.schurMultiplierCP`,
  `CStarAlgebra.EtaleGroupoid.fourierCoeff_schurMultiplier`,
  `CStarAlgebra.EtaleGroupoid.schurMultiplier_eq_toReducedGroupoidCStar_of_hasCompactSupport`,
  `CStarAlgebra.EtaleGroupoid.norm_schurMultiplier_eq_iSup_unit`,
  `CStarAlgebra.EtaleGroupoid.norm_schurMultiplier_eq_iSup`,
  `CStarAlgebra.EtaleGroupoid.tendsto_schurMultiplier_toReducedGroupoidCStar`
* `CStarAlgebra.EtaleGroupoid.IsGroupoidConditionallyNegDef`,
  `CStarAlgebra.EtaleGroupoid.isGroupoidPositiveDefinite_exp_neg`

## References

* B. K. Kwaśniewski, X. Li, and A. Skalski, *The Haagerup property for twisted groupoid dynamical
  systems*, J. Funct. Anal. 283 (2022), no. 6, Paper No. 109584, Proposition 3.6 and Lemma 4.5.
* I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. 44
  (1938), no. 3, 522–536.
* C. Berg, J. P. R. Christensen, and P. Ressel, *Harmonic Analysis on Semigroups*, Graduate Texts
  in Mathematics 100, Springer, 1984.
* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology InnerProductSpace ComplexOrder CStarAlgebra
open Filter CategoryTheory Matrix

namespace CStarAlgebra.EtaleGroupoid

/-! ### Positive-Definite Functions on Groupoids -/

section PositiveDefiniteDefinitions

variable {G : Type*} [Category G] [IsGroupoid G]

/-- A function $k \colon G \to \mathbb{C}$ is *positive-definite* on the groupoid $G$ if for
every $x \in G^{(0)}$ and every finite tuple $\gamma_1, \dots, \gamma_n \in G_x$, the matrix
$[k(\gamma_i \gamma_j^{-1})]_{1 \le i,j \le n}$ is positive semidefinite. -/
def IsGroupoidPositiveDefinite (k : Quiver.Total G → ℂ) : Prop :=
  ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x),
    Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦
      k (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property, (γ j).property])))

/-- Definitional formula for `IsGroupoidPositiveDefinite`. -/
theorem isGroupoidPositiveDefinite_def (k : Quiver.Total G → ℂ) :
    IsGroupoidPositiveDefinite k ↔ ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x),
      Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦
        k (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
            (γ j).property]))) := by rfl

/-- Characterization of `IsGroupoidPositiveDefinite`. -/
@[simp] theorem isGroupoidPositiveDefinite_iff (k : Quiver.Total G → ℂ) :
    IsGroupoidPositiveDefinite k ↔ ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x),
      Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦
        k (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
            (γ j).property]))) := by rfl

/-- Positive semidefiniteness of the kernel matrix associated with a positive-definite function. -/
theorem IsGroupoidPositiveDefinite.posSemidef {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x) :
    Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦
      k (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
          (γ j).property]))) := hk x n γ

/-- The constant function `0` is positive-definite on every groupoid. -/
theorem isGroupoidPositiveDefinite_zero :
    IsGroupoidPositiveDefinite (fun _ : Quiver.Total G ↦ (0 : ℂ)) := fun _ _ _ ↦ .zero

/-- The constant function `1` is positive-definite on every groupoid. -/
theorem isGroupoidPositiveDefinite_one :
    IsGroupoidPositiveDefinite (fun _ : Quiver.Total G ↦ (1 : ℂ)) := fun _ n _ ↦ by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun v ↦ ?_⟩
  have hsum : star v ⬝ᵥ (Matrix.of fun _ _ : Fin n ↦ (1 : ℂ)) *ᵥ v =
      star (∑ i : Fin n, v i) * (∑ j : Fin n, v j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, one_mul]; rw [Finset.sum_comm]
  rw [hsum]; exact star_mul_self_nonneg _

/-- Pointwise sums of positive-definite functions are positive-definite. -/
theorem IsGroupoidPositiveDefinite.add {k₁ k₂ : Quiver.Total G → ℂ}
    (h₁ : IsGroupoidPositiveDefinite k₁) (h₂ : IsGroupoidPositiveDefinite k₂) :
    IsGroupoidPositiveDefinite (fun γ ↦ k₁ γ + k₂ γ) := fun x n γ ↦ (h₁ x n γ).add (h₂ x n γ)

/-- Non-negative real scalar multiples of positive-definite functions are positive-definite. -/
theorem IsGroupoidPositiveDefinite.smul_of_nonneg {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) {c : ℝ} (hc : 0 ≤ c) :
    IsGroupoidPositiveDefinite (fun γ ↦ (c : ℂ) * k γ) :=
  fun x n γ ↦ (hk x n γ).smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

/-- Pointwise products of positive-definite functions are positive-definite by the Schur product
theorem. -/
theorem IsGroupoidPositiveDefinite.mul {k₁ k₂ : Quiver.Total G → ℂ}
    (h₁ : IsGroupoidPositiveDefinite k₁) (h₂ : IsGroupoidPositiveDefinite k₂) :
    IsGroupoidPositiveDefinite (fun γ ↦ k₁ γ * k₂ γ) := fun x n γ ↦ (h₁ x n γ).hadamard (h₂ x n γ)

private lemma gmul_gunit_ginv_gunit (x : G) :
    gmul (gunit x) (ginv (gunit x)) (by rw [ginv_right, gunit_left]) = gunit x :=
  (gmul_congr rfl (ginv_gunit x) _ (by rw [gunit_right, gunit_left])).trans
    (gmul_gunit (gunit x) (gunit_left x))

private lemma exists_posSemidef_factor {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (x : G) {ι : Type*} [Fintype ι]
    (α : ι → SourceFiber G x) :
    ∃ b : Fin (Fintype.card ι) → ι → ℂ, ∀ i j : ι,
      k (gmul (α i).val (ginv (α j).val) (by rw [ginv_right, (α i).property, (α j).property])) =
        ∑ m : Fin (Fintype.card ι), b m i * star (b m j) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hK_psd := hkpd x (Fintype.card ι) (α ∘ e)
  let U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    hK_psd.isHermitian.eigenvectorUnitary
  refine ⟨fun m i ↦ U (e.symm i) m *
    ((Real.sqrt (hK_psd.isHermitian.eigenvalues m) : ℝ) : ℂ), fun i j ↦ ?_⟩
  have hspec := congrFun (congrFun hK_psd.isHermitian.spectral_theorem (e.symm i)) (e.symm j)
  simp only [Matrix.of_apply, Function.comp_apply, Equiv.apply_symm_apply] at hspec
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_diagonal]
  have hsqrt : ((Real.sqrt (hK_psd.isHermitian.eigenvalues m) : ℝ) : ℂ) *
      ((Real.sqrt (hK_psd.isHermitian.eigenvalues m) : ℝ) : ℂ) =
      ((hK_psd.isHermitian.eigenvalues m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hK_psd.eigenvalues_nonneg m)]
  change U (e.symm i) m * ((hK_psd.isHermitian.eigenvalues m : ℝ) : ℂ) * (star U) m (e.symm j) = _
  rw [← hsqrt, Matrix.star_apply, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring

/-- Hermitian inversion symmetry $k(\gamma^{-1}) = \overline{k(\gamma)}$ of a positive-definite
function. -/
theorem IsGroupoidPositiveDefinite.conj_ginv {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (γ : Quiver.Total G) : k (ginv γ) = star (k γ) := by
  let x := γ.left
  let η : Fin 2 → SourceFiber G x := ![⟨gunit x, gunit_left x⟩, ⟨γ, rfl⟩]
  have h01 := congrFun (congrFun (hk x 2 η).isHermitian 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, η, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  have h1 : gmul (gunit x) (ginv γ) (by rw [ginv_right, gunit_left]) = ginv γ :=
    gunit_gmul (ginv γ) (ginv_right γ)
  have h2 : gmul γ (ginv (gunit x)) (by rw [ginv_right, gunit_left]) = γ :=
    (gmul_congr rfl (ginv_gunit x) _ (by rw [gunit_right])).trans (gmul_gunit γ rfl)
  rw [h1, h2] at h01; exact h01.symm

/-- Every positive-definite function takes non-negative real values on the unit space. -/
theorem IsGroupoidPositiveDefinite.unit_nonneg {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (x : G) : 0 ≤ k (gunit x) := by
  let η : Fin 2 → SourceFiber G x := ![⟨gunit x, gunit_left x⟩, ⟨gunit x, gunit_left x⟩]
  have h0 := (hk x 2 η).diag_nonneg (i := 0)
  simp only [η, Matrix.of_apply, Matrix.cons_val_zero] at h0
  rwa [gmul_gunit_ginv_gunit x] at h0

/-- Cauchy–Schwarz inequality $|k(\gamma)|^2 \le |k(s(\gamma))| \, |k(r(\gamma))|$ for a
positive-definite function on a groupoid. -/
theorem IsGroupoidPositiveDefinite.norm_sq_le_unit_mul_unit {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (γ : Quiver.Total G) :
    ‖k γ‖ ^ 2 ≤ ‖k (gunit γ.left)‖ * ‖k (gunit γ.right)‖ := by
  let x := γ.left
  let η : Fin 2 → SourceFiber G x := ![⟨gunit x, gunit_left x⟩, ⟨γ, rfl⟩]
  obtain ⟨b, hb⟩ := exists_posSemidef_factor hk x η
  have h10 : k γ = ∑ m : Fin (Fintype.card (Fin 2)), b m 1 * star (b m 0) := by
    have h := hb 1 0; simp only [η, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have harg : gmul γ (ginv (gunit x)) (by rw [ginv_right, gunit_left]) = γ :=
      (gmul_congr rfl (ginv_gunit x) _ (by rw [gunit_right])).trans (gmul_gunit γ rfl)
    rwa [harg] at h
  have hdiag : ∀ i : Fin 2, ∑ m : Fin (Fintype.card (Fin 2)), ‖b m i‖ ^ 2 ≤
      ‖k (gunit (η i).val.right)‖ := fun i ↦ by
    have h := hb i i; rw [gmul_ginv_cancel] at h
    have hre : (∑ m, b m i * star (b m i)).re = ∑ m, ‖b m i‖ ^ 2 := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hre, ← h]; exact Complex.re_le_norm _
  calc ‖k γ‖ ^ 2 = ‖∑ m, b m 1 * star (b m 0)‖ ^ 2 := by rw [h10]
    _ ≤ (∑ m, ‖b m 1 * star (b m 0)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ m, ‖b m 1‖ * ‖b m 0‖) ^ 2 := by simp only [norm_mul, norm_star]
    _ ≤ (∑ m, ‖b m 1‖ ^ 2) * (∑ m, ‖b m 0‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖k (gunit γ.right)‖ * ‖k (gunit x)‖ :=
        mul_le_mul (by simpa [η] using hdiag 1) (by simpa [η, gunit_right] using hdiag 0)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg _)
    _ = ‖k (gunit γ.left)‖ * ‖k (gunit γ.right)‖ := mul_comm _ _

/-- Every positive-definite function is bounded at $\gamma$ by the maximum of its values at
$s(\gamma)$ and $r(\gamma)$. -/
theorem IsGroupoidPositiveDefinite.norm_le_max_unit {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (γ : Quiver.Total G) :
    ‖k γ‖ ≤ max ‖k (gunit γ.left)‖ ‖k (gunit γ.right)‖ := by
  let M := max ‖k (gunit γ.left)‖ ‖k (gunit γ.right)‖
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hsq : ‖k γ‖ ^ 2 ≤ M ^ 2 := (hk.norm_sq_le_unit_mul_unit γ).trans
    ((mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hM0).trans (sq M).symm.le)
  nlinarith [norm_nonneg (k γ)]

/-- Uniform bound on $G$ from a uniform bound on the unit space $G^{(0)}$. -/
theorem IsGroupoidPositiveDefinite.norm_le_of_forall_unit_le {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) {M : ℝ} (hM : ∀ x : G, ‖k (gunit x)‖ ≤ M)
    (γ : Quiver.Total G) : ‖k γ‖ ≤ M :=
  (hk.norm_le_max_unit γ).trans (max_le (hM γ.left) (hM γ.right))

/-- Every normalized positive-definite function ($k|_{G^{(0)}} = 1$) satisfies $|k(\gamma)| \le 1$
for all $\gamma \in G$. -/
theorem IsGroupoidPositiveDefinite.norm_le_one_of_unit_eq_one {k : Quiver.Total G → ℂ}
    (hk : IsGroupoidPositiveDefinite k) (hunit : ∀ x : G, k (gunit x) = 1)
    (γ : Quiver.Total G) : ‖k γ‖ ≤ 1 :=
  hk.norm_le_of_forall_unit_le (fun x ↦ by simp [hunit x]) γ

end PositiveDefiniteDefinitions

/-! ### Pointwise Scalar Multiplication on Sections -/

section SectionScalarMul

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] {E : Twist G}

/-- Pointwise multiplication of a compactly supported section `f ∈ C_c(Σ; G)` by a continuous
scalar function `k : G → ℂ`. -/
noncomputable def CompactlySupportedSection.smulFun (k : Quiver.Total G → ℂ) (hk : Continuous k)
    (f : CompactlySupportedSection E) : CompactlySupportedSection E :=
  CompactlySupportedSection.smulContinuousMap ⟨k, hk⟩ f

/-- Definitional formula for `CompactlySupportedSection.smulFun`. -/
theorem CompactlySupportedSection.smulFun_def (k : Quiver.Total G → ℂ) (hk : Continuous k)
    (f : CompactlySupportedSection E) :
    f.smulFun k hk = CompactlySupportedSection.smulContinuousMap ⟨k, hk⟩ f := by rfl

@[simp] theorem CompactlySupportedSection.smulFun_apply (k : Quiver.Total G → ℂ)
    (hk : Continuous k) (f : CompactlySupportedSection E) (γ : Quiver.Total G) :
    f.smulFun k hk γ = k γ • f γ := by rfl

/-- Pointwise multiplication of a $C_0$-section `f ∈ C_0(Σ; G)` by a bounded continuous scalar
function `k : G → ℂ`. -/
noncomputable def VanishingAtInfinitySection.smulFun (k : Quiver.Total G → ℂ) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C)
    (f : VanishingAtInfinitySection E) : VanishingAtInfinitySection E where
  toFun γ := k γ • f γ
  continuous_toFun := IsContinuousSection.smul_continuousMap ⟨k, hk⟩ f.continuous_toFun
  tendsto_norm_cocompact := by
    obtain ⟨C, hC⟩ := hkbdd; let M := max C 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun γ ↦ ha.trans_le (norm_nonneg _),
      fun ε hε ↦ ?_⟩
    filter_upwards [f.tendsto_norm_cocompact (Iio_mem_nhds (div_pos hε hM))] with γ hγ
    rw [norm_smul]
    exact ((mul_le_mul_of_nonneg_right ((hC γ).trans (le_max_left C 1)) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hγ hM)).trans_eq (mul_div_cancel₀ ε hM.ne')

@[simp] theorem VanishingAtInfinitySection.smulFun_apply (k : Quiver.Total G → ℂ)
    (hk : Continuous k) (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C)
    (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    f.smulFun k hk hkbdd γ = k γ • f γ := by rfl

/-- Pointwise multiplication of a $C_0$-section `f ∈ C_0(Σ; G)` by a compactly supported
continuous scalar function `k ∈ C_c(G)` produces a compactly supported section in `C_c(Σ; G)`. -/
noncomputable def VanishingAtInfinitySection.compactlySupportedSmul (k : Quiver.Total G → ℂ)
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (f : VanishingAtInfinitySection E) : CompactlySupportedSection E where
  toFun γ := k γ • f γ
  continuous_toFun := IsContinuousSection.smul_continuousMap ⟨k, hk⟩ f.continuous_toFun
  hasCompactSupport_toFun := hkc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun γ hγ ↦ by
      by_contra hγK; apply hγ; change k γ • f γ = 0
      rw [image_eq_zero_of_notMem_tsupport hγK, zero_smul]) (isClosed_tsupport k))

@[simp] theorem VanishingAtInfinitySection.compactlySupportedSmul_apply
    (k : Quiver.Total G → ℂ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (f : VanishingAtInfinitySection E) (γ : Quiver.Total G) :
    f.compactlySupportedSmul k hk hkc γ = k γ • f γ := by rfl

theorem VanishingAtInfinitySection.sectionOpenSupport_compactlySupportedSmul_subset
    (k : Quiver.Total G → ℂ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (f : VanishingAtInfinitySection E) :
    sectionOpenSupport E (f.compactlySupportedSmul k hk hkc).toFun ⊆
      sectionOpenSupport E f.toFun := fun γ hγ hf0 ↦
  hγ (by change k γ • f γ = 0; simp [hf0])

private lemma fiberSingle_smul (E : Twist G) {x : G} (η : SourceFiber G x)
    (c : ℂ) (v : LineFiber E η.val) : fiberSingle E η (c • v) = c • fiberSingle E η v := by
  refine lp.ext (funext fun ζ ↦ ?_)
  by_cases h : ζ = η
  · subst h; simp [fiberSingle_apply_self]
  · simp [fiberSingle_apply_ne E h]

private lemma fiberSingle_eq_lpSingle (E : Twist G) {x : G} (η : SourceFiber G x)
    (v : LineFiber E η.val) : fiberSingle E η v =
      (by classical exact lp.single (E := fun ζ : SourceFiber G x ↦ LineFiber E ζ.val) 2 η v) := by
  classical
  refine lp.ext (funext fun ζ ↦ ?_)
  by_cases h : ζ = η
  · subst h; simp [fiberSingle_apply_self]
  · rw [fiberSingle_apply_ne E h,
      lp.single_apply_ne (E := fun ζ : SourceFiber G x ↦ LineFiber E ζ.val) 2 η v h]

private lemma fiberSingle_sum_apply {x : G} [DecidableEq (SourceFiber G x)]
    (F : Finset (SourceFiber G x)) (g : ∀ η : SourceFiber G x, LineFiber E η.val)
    (ζ : SourceFiber G x) :
    (∑ η ∈ F, fiberSingle E η (g η)) ζ = if ζ ∈ F then g ζ else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F' ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    by_cases hζa : ζ = a
    · subst hζa
      rw [fiberSingle_apply_self, ite_eq_right_iff.mpr fun h ↦ (ha h).elim, add_zero,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_insert_self _ _)).elim]
    · rw [fiberSingle_apply_ne E hζa, zero_add]; simp [hζa]

private lemma fiberSingle_finset_sum_norm_sq_le {x : G} (F : Finset (SourceFiber G x))
    (u : SourceFiber G x → ℂ) (ξ : FiberL2 E x) :
    ‖∑ η ∈ F, fiberSingle E η (u η • ξ η)‖ ^ 2 ≤ ∑ η ∈ F, ‖u η‖ ^ 2 * ‖ξ η‖ ^ 2 := by
  classical
  let s : FiberL2 E x := ∑ η ∈ F, fiberSingle E η (u η • ξ η)
  have hs_apply : ∀ ζ : SourceFiber G x, s ζ = if ζ ∈ F then u ζ • ξ ζ else 0 :=
    fiberSingle_sum_apply F (fun η ↦ u η • ξ η)
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have hnorm_sq := lp.norm_rpow_eq_tsum hpos s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_sq
  rw [hnorm_sq, tsum_eq_sum (s := F) fun ζ hζ ↦ by simp [hs_apply ζ, hζ]]
  exact le_of_eq (Finset.sum_congr rfl fun η hη ↦ by simp [hs_apply η, hη, norm_smul, mul_pow])

private lemma finset_sum_norm_sq_le_norm_sq {x : G} (F : Finset (SourceFiber G x))
    (ξ : FiberL2 E x) : ∑ η ∈ F, ‖ξ η‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have hnorm_sq := lp.norm_rpow_eq_tsum hpos ξ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_sq; rw [hnorm_sq]
  exact (((lp.memℓp ξ).summable hpos).congr fun _ ↦ by simp).sum_le_tsum F fun _ _ ↦ sq_nonneg _

private lemma gram_vec_sum_norm_sq_le {x : G} {d : ℕ} (F : Finset (SourceFiber G x))
    (c : Fin d → F → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ η : F, ∑ m : Fin d, ‖c m η‖ ^ 2 ≤ M) (v : FiberL2 E x) :
    ∑ m : Fin d, ‖∑ η ∈ F.attach, fiberSingle E η.val (star (c m η) • v η.val)‖ ^ 2 ≤
      M * ‖v‖ ^ 2 := by
  classical
  have hterm : ∀ m : Fin d,
      ‖∑ η ∈ F.attach, fiberSingle E η.val (star (c m η) • v η.val)‖ ^ 2 ≤
        ∑ η ∈ F.attach, ‖c m η‖ ^ 2 * ‖v η.val‖ ^ 2 := fun m ↦ by
    have heq : ∑ η ∈ F.attach, fiberSingle E η.val (star (c m η) • v η.val) =
        ∑ η ∈ F, fiberSingle E η ((if h : η ∈ F then star (c m ⟨η, h⟩) else 0) • v η) := by
      rw [← Finset.sum_attach (s := F)]; exact Finset.sum_congr rfl fun η _ ↦ by simp [η.property]
    rw [heq]; refine (fiberSingle_finset_sum_norm_sq_le F _ v).trans (le_of_eq ?_)
    rw [← Finset.sum_attach (s := F)]; exact Finset.sum_congr rfl fun η _ ↦ by simp [η.property]
  calc ∑ m : Fin d, ‖∑ η ∈ F.attach, fiberSingle E η.val (star (c m η) • v η.val)‖ ^ 2
      ≤ ∑ m : Fin d, ∑ η ∈ F.attach, ‖c m η‖ ^ 2 * ‖v η.val‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = ∑ η ∈ F.attach, (∑ m : Fin d, ‖c m η‖ ^ 2) * ‖v η.val‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ η ∈ F.attach, M * ‖v η.val‖ ^ 2 :=
        Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_right (hc η) (sq_nonneg _)
    _ = M * ∑ η ∈ F, ‖v η‖ ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_attach (s := F)]
    _ ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (finset_sum_norm_sq_le_norm_sq F v) hM0

end SectionScalarMul

/-! ### Schur Multipliers on $C_r^*(\Sigma; G)$ -/

section SchurMultipliers

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma iNorm_le_of_forall_fiber_le (f : CompactlySupportedSection E) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x : G, CompactlySupportedSection.sourceL1Norm f x ≤ C)
    (hr : ∀ x : G, CompactlySupportedSection.rangeL1Norm f x ≤ C) : f.iNorm ≤ C := by
  rw [CompactlySupportedSection.iNorm_def]
  by_cases hG : Nonempty G
  · have := hG; exact max_le (ciSup_le hs) (ciSup_le hr)
  · simp [not_nonempty_iff.mp hG, hC]

private lemma finite_schur_pairing_le {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : G, ‖k (gunit x)‖ ≤ M) (f : CompactlySupportedSection E) (x : G)
    (F_out F_in : Finset (SourceFiber G x)) (w ξ : FiberL2 E x) :
    ‖∑ η ∈ F_out, ∑ ζ ∈ F_in,
      k (gmul η.val (ginv ζ.val) (by rw [ginv_right, η.property, ζ.property])) *
        ⟪fiberSingle E η (w η), fiberRepCLM f x (fiberSingle E ζ (ξ ζ))⟫_ℂ‖ ≤
      M * f.reducedNorm * ‖w‖ * ‖ξ‖ := by
  classical
  let ι := F_out ⊕ F_in
  let α : ι → SourceFiber G x := Sum.elim Subtype.val Subtype.val
  obtain ⟨b, hK_factor⟩ := exists_posSemidef_factor hkpd x α
  have hstar_conj : ∀ z : ℂ, (starRingEnd ℂ) (star z) = z := fun z ↦ by simp
  have hb_diag : ∀ i : ι, ∑ m : Fin (Fintype.card ι), ‖b m i‖ ^ 2 ≤ M := fun i ↦ by
    have hdiag := hK_factor i i; rw [gmul_ginv_cancel] at hdiag
    have hsum_re : (∑ m, b m i * star (b m i)).re = ∑ m, ‖b m i‖ ^ 2 := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hsum_re, ← hdiag]; exact (Complex.re_le_norm _).trans (hM (α i).val.right)
  let w_m : Fin (Fintype.card ι) → FiberL2 E x := fun m ↦
    ∑ η ∈ F_out.attach, fiberSingle E η.val (star (b m (Sum.inl η)) • w η.val)
  let ξ_m : Fin (Fintype.card ι) → FiberL2 E x := fun m ↦
    ∑ ζ ∈ F_in.attach, fiberSingle E ζ.val (star (b m (Sum.inr ζ)) • ξ ζ.val)
  have hsum_inner :
      (∑ η ∈ F_out, ∑ ζ ∈ F_in,
        k (gmul η.val (ginv ζ.val) (by rw [ginv_right, η.property, ζ.property])) *
          ⟪fiberSingle E η (w η), fiberRepCLM f x (fiberSingle E ζ (ξ ζ))⟫_ℂ) =
      ∑ m : Fin (Fintype.card ι), ⟪w_m m, fiberRepCLM f x (ξ_m m)⟫_ℂ := by
    rw [← Finset.sum_attach (s := F_out)]; simp_rw [← Finset.sum_attach (s := F_in)]
    have hterm : ∀ (η : F_out) (ζ : F_in),
        k (gmul η.val.val (ginv ζ.val.val) (by rw [ginv_right, η.val.property, ζ.val.property])) *
          ⟪fiberSingle E η.val (w η.val), fiberRepCLM f x (fiberSingle E ζ.val (ξ ζ.val))⟫_ℂ =
        ∑ m : Fin (Fintype.card ι),
          ⟪fiberSingle E η.val (star (b m (Sum.inl η)) • w η.val),
            fiberRepCLM f x (fiberSingle E ζ.val (star (b m (Sum.inr ζ)) • ξ ζ.val))⟫_ℂ :=
                fun η ζ ↦ by
      change k (gmul (α (Sum.inl η)).val (ginv (α (Sum.inr ζ)).val) _) * _ = _
      rw [hK_factor (Sum.inl η) (Sum.inr ζ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fiberSingle_smul, fiberSingle_smul, map_smul, inner_smul_left, inner_smul_right,
        hstar_conj, mul_assoc]
    simp_rw [hterm]
    trans ∑ η ∈ F_out.attach, ∑ m : Fin (Fintype.card ι), ∑ ζ ∈ F_in.attach,
        ⟪fiberSingle E η.val (star (b m (Sum.inl η)) • w η.val),
          fiberRepCLM f x (fiberSingle E ζ.val (star (b m (Sum.inr ζ)) • ξ ζ.val))⟫_ℂ
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [w_m, ξ_m, sum_inner, map_sum, inner_sum]; exact Finset.sum_comm
  rw [hsum_inner]
  have h1 : ‖∑ m : Fin (Fintype.card ι), ⟪w_m m, fiberRepCLM f x (ξ_m m)⟫_ℂ‖ ≤
      f.reducedNorm * ∑ m : Fin (Fintype.card ι), ‖w_m m‖ * ‖ξ_m m‖ := by
    calc ‖∑ m, ⟪w_m m, fiberRepCLM f x (ξ_m m)⟫_ℂ‖
        ≤ ∑ m, ‖w_m m‖ * ‖fiberRepCLM f x (ξ_m m)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ norm_inner_le_norm _ _)
      _ ≤ ∑ m, ‖w_m m‖ * (f.reducedNorm * ‖ξ_m m‖) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (((fiberRepCLM f x).le_opNorm _).trans
              (by rw [← fiberRepOfCStar_toReducedGroupoidCStar]
                  exact mul_le_mul_of_nonneg_right (norm_fiberRepOfCStar_le x _) (norm_nonneg _)))
            (norm_nonneg _)
      _ = f.reducedNorm * ∑ m, ‖w_m m‖ * ‖ξ_m m‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs : ∑ m : Fin (Fintype.card ι), ‖w_m m‖ * ‖ξ_m m‖ ≤
      Real.sqrt (∑ m, ‖w_m m‖ ^ 2) * Real.sqrt (∑ m, ‖ξ_m m‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hsqrt_w : Real.sqrt (∑ m, ‖w_m m‖ ^ 2) ≤ Real.sqrt M * ‖w‖ :=
    (Real.sqrt_le_sqrt (gram_vec_sum_norm_sq_le F_out (fun m η ↦ b m (Sum.inl η))
      hM0 (fun η ↦ hb_diag (Sum.inl η)) w)).trans_eq
      (by rw [Real.sqrt_mul hM0, Real.sqrt_sq (norm_nonneg w)])
  have hsqrt_ξ : Real.sqrt (∑ m, ‖ξ_m m‖ ^ 2) ≤ Real.sqrt M * ‖ξ‖ :=
    (Real.sqrt_le_sqrt (gram_vec_sum_norm_sq_le F_in (fun m ζ ↦ b m (Sum.inr ζ))
      hM0 (fun ζ ↦ hb_diag (Sum.inr ζ)) ξ)).trans_eq
      (by rw [Real.sqrt_mul hM0, Real.sqrt_sq (norm_nonneg ξ)])
  calc ‖∑ m : Fin (Fintype.card ι), ⟪w_m m, fiberRepCLM f x (ξ_m m)⟫_ℂ‖
      ≤ f.reducedNorm * ((Real.sqrt M * ‖w‖) * (Real.sqrt M * ‖ξ‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul hsqrt_w hsqrt_ξ (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))))
          (CompactlySupportedSection.reducedNorm_nonneg f))
    _ = M * f.reducedNorm * ‖w‖ * ‖ξ‖ := by
        have hMM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
        calc f.reducedNorm * ((Real.sqrt M * ‖w‖) * (Real.sqrt M * ‖ξ‖))
            = (Real.sqrt M * Real.sqrt M) * f.reducedNorm * ‖w‖ * ‖ξ‖ := by ring
          _ = M * f.reducedNorm * ‖w‖ * ‖ξ‖ := by rw [hMM]

private lemma fiberRepCLM_smulFun_norm_le {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : G, ‖k (gunit x)‖ ≤ M)
    (f : CompactlySupportedSection E) (x : G) (ξ : FiberL2 E x) :
    ‖fiberRepCLM (f.smulFun k hk) x ξ‖ ≤ M * f.reducedNorm * ‖ξ‖ := by
  classical
  let g := f.smulFun k hk; set w := fiberRepCLM g x ξ
  suffices hinner : ‖⟪w, w⟫_ℂ‖ ≤ M * f.reducedNorm * ‖w‖ * ‖ξ‖ by
    have hnorm_w : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; change ‖((‖w‖ : ℝ) : ℂ) ^ 2‖ = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_w] at hinner
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact mul_nonneg (mul_nonneg hM0 f.reducedNorm_nonneg) (norm_nonneg ξ)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0); nlinarith
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have hsumm_real : Summable fun η : SourceFiber G x ↦ ‖w η‖ ^ 2 :=
    ((lp.memℓp w).summable hpos).congr fun _ ↦ by simp
  have hsumm : Summable fun η : SourceFiber G x ↦ ⟪w η, w η⟫_ℂ :=
    (Complex.summable_ofReal.mpr hsumm_real).congr
      fun η ↦ by rw [inner_self_eq_norm_sq_to_K]; exact Complex.ofReal_pow ‖w η‖ 2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F_out, hF_out⟩ := (hsumm.hasSum).eventually
    (Metric.ball_mem_nhds (∑' η, ⟪w η, w η⟫_ℂ) hε) |>.exists
  rw [← lp.inner_eq_tsum w w, dist_eq_norm] at hF_out
  let F_in : Finset (SourceFiber G x) :=
    F_out.biUnion fun η ↦ (CompactlySupportedSection.rangeSupportFinset g η.val.right).image
      fun α ↦ ⟨gmul (ginv α.val) η.val (by simp [α.property]), by simp [η.property]⟩
  let w_F : FiberL2 E x := ∑ η ∈ F_out, fiberSingle E η (w η)
  let ξ_F : FiberL2 E x := ∑ ζ ∈ F_in, fiberSingle E ζ (ξ ζ)
  have hw_eq_F : ∀ η ∈ F_out, (fiberRepCLM g x ξ_F) η = w η := fun η hη ↦ by
    rw [show w η = (fiberRepCLM g x ξ) η from rfl,
      fiberRepCLM_apply, fiberRepCLM_apply, fiberRepFun_def, fiberRepFun_def]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    let ζ : SourceFiber G x :=
        ⟨gmul (ginv α.val) η.val (by simp [α.property]), by simp [η.property]⟩
    have hζ_mem : ζ ∈ F_in := Finset.mem_biUnion.mpr ⟨η, hη, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
    rw [show ξ_F ζ = if ζ ∈ F_in then ξ ζ else 0 from fiberSingle_sum_apply F_in ξ ζ,
      ite_eq_left_iff.mpr fun h ↦ (h hζ_mem).elim]
  have hsum_eq_pairing : ∑ η ∈ F_out, ⟪w η, w η⟫_ℂ = ∑ η ∈ F_out, ∑ ζ ∈ F_in,
      k (gmul η.val (ginv ζ.val) (by rw [ginv_right, η.property, ζ.property])) *
        ⟪fiberSingle E η (w η), fiberRepCLM f x (fiberSingle E ζ (ξ ζ))⟫_ℂ := by
    have h1 : ∑ η ∈ F_out, ⟪w η, w η⟫_ℂ = ⟪w_F, fiberRepCLM g x ξ_F⟫_ℂ := by
      dsimp [w_F]; rw [sum_inner]
      exact Finset.sum_congr rfl fun η hη ↦ by rw [inner_fiberSingle_left, hw_eq_F η hη]
    rw [h1]; dsimp [w_F, ξ_F]; simp only [sum_inner, map_sum, inner_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [inner_fiberRepCLM_single, inner_fiberRepCLM_single]
    simp only [g, CompactlySupportedSection.smulFun_apply, LineFiber.fiberMul_smul_left,
      LineFiber.fiberCast_smul, inner_smul_right]
  have hfin_le : ‖∑ η ∈ F_out, ⟪w η, w η⟫_ℂ‖ ≤ M * f.reducedNorm * ‖w‖ * ‖ξ‖ := by
    rw [hsum_eq_pairing]; exact finite_schur_pairing_le hkpd hM0 hM f x F_out F_in w ξ
  calc ‖⟪w, w⟫_ℂ‖
      = ‖(∑ η ∈ F_out, ⟪w η, w η⟫_ℂ - ⟪w, w⟫_ℂ) - ∑ η ∈ F_out, ⟪w η, w η⟫_ℂ‖ := by
        rw [norm_sub_rev]; congr 1; ring
    _ ≤ ‖∑ η ∈ F_out, ⟪w η, w η⟫_ℂ - ⟪w, w⟫_ℂ‖ + ‖∑ η ∈ F_out, ⟪w η, w η⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ M * f.reducedNorm * ‖w‖ * ‖ξ‖ + ε := by linarith [hF_out.le]

private lemma smulFun_reducedNorm_le {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : G, ‖k (gunit x)‖ ≤ M)
    (f : CompactlySupportedSection E) : (f.smulFun k hk).reducedNorm ≤ M * f.reducedNorm := by
  rw [CompactlySupportedSection.reducedNorm_def]
  refine norm_le_of_forall_norm_fiberRepOfCStar_le
    (mul_nonneg hM0 (CompactlySupportedSection.reducedNorm_nonneg f)) fun x ↦ ?_
  rw [fiberRepOfCStar_toReducedGroupoidCStar]
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM0 (CompactlySupportedSection.reducedNorm_nonneg f))
    (fiberRepCLM_smulFun_norm_le hkpd hk hM0 hM f x)

private lemma toReducedGroupoidCStar_smulFun_congr {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) {f₁ f₂ : CompactlySupportedSection E}
    (heq : toReducedGroupoidCStar E f₁ = toReducedGroupoidCStar E f₂) :
    toReducedGroupoidCStar E (f₁.smulFun k hk) = toReducedGroupoidCStar E (f₂.smulFun k hk) := by
  obtain ⟨C, hC⟩ := hkbdd; let M := max C 0
  have hM : ∀ x : G, ‖k (gunit x)‖ ≤ M := fun x ↦ (hC (gunit x)).trans (le_max_left C 0)
  rw [← sub_eq_zero] at heq ⊢; rw [← norm_le_zero_iff]
  have hsub1 : toReducedGroupoidCStar E f₁ - toReducedGroupoidCStar E f₂ =
      toReducedGroupoidCStar E (f₁ - f₂) := (map_sub (toReducedGroupoidCStar E) f₁ f₂).symm
  have hsub2 : toReducedGroupoidCStar E (f₁.smulFun k hk) -
      toReducedGroupoidCStar E (f₂.smulFun k hk) =
      toReducedGroupoidCStar E ((f₁ - f₂).smulFun k hk) := by
    rw [← map_sub (toReducedGroupoidCStar E)]; congr 1; ext γ; simp [smul_sub]
  rw [hsub1] at heq; rw [hsub2, ← CompactlySupportedSection.reducedNorm_def]
  have h0 : (f₁ - f₂).reducedNorm = 0 := by
    rw [CompactlySupportedSection.reducedNorm_def, heq, norm_zero]
  exact (smulFun_reducedNorm_le hkpd hk (le_max_right C 0) hM (f₁ - f₂)).trans
    (by rw [h0, mul_zero])

private noncomputable def toReducedLinearMap (E : Twist G) :
    CompactlySupportedSection E →ₗ[ℂ] ReducedGroupoidCStar E where
  toFun := toReducedGroupoidCStar E
  map_add' := map_add _
  map_smul' := map_smul _

private noncomputable def denseSectionSubmodule (E : Twist G) :
    Submodule ℂ (ReducedGroupoidCStar E) := LinearMap.range (toReducedLinearMap E)

private noncomputable def schurMultiplierBaseCLM (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    denseSectionSubmodule E →L[ℂ] ReducedGroupoidCStar E := by
  classical
  let C := Classical.choose hkbdd
  have hC : ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C := Classical.choose_spec hkbdd
  let M := max C 0
  have hM : ∀ x : G, ‖k (gunit x)‖ ≤ M := fun x ↦ (hC (gunit x)).trans (le_max_left C 0)
  let T_lin : denseSectionSubmodule E →ₗ[ℂ] ReducedGroupoidCStar E :=
    { toFun := fun y ↦ toReducedGroupoidCStar E ((Classical.choose y.property).smulFun k hk)
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨f₁, hf₁⟩ := y₁.property; obtain ⟨f₂, hf₂⟩ := y₂.property
        have hs1 : toReducedGroupoidCStar E (Classical.choose y₁.property) =
            toReducedGroupoidCStar E f₁ := (Classical.choose_spec y₁.property).trans hf₁.symm
        have hs2 : toReducedGroupoidCStar E (Classical.choose y₂.property) =
            toReducedGroupoidCStar E f₂ := (Classical.choose_spec y₂.property).trans hf₂.symm
        have hs12 : toReducedGroupoidCStar E (Classical.choose (y₁ + y₂).property) =
            toReducedGroupoidCStar E (f₁ + f₂) :=
          (Classical.choose_spec (y₁ + y₂).property).trans
            (by change y₁.val + y₂.val = _; rw [← hf₁, ← hf₂]; exact (map_add _ _ _).symm)
        rw [toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hs12,
          toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hs1,
          toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hs2,
          ← map_add (toReducedGroupoidCStar E)]
        congr 1; ext γ; simp [smul_add]
      map_smul' := fun c y ↦ by
        obtain ⟨f, hf⟩ := y.property
        have hs1 : toReducedGroupoidCStar E (Classical.choose y.property) =
            toReducedGroupoidCStar E f := (Classical.choose_spec y.property).trans hf.symm
        have hsc : toReducedGroupoidCStar E (Classical.choose (c • y).property) =
            toReducedGroupoidCStar E (c • f) :=
          (Classical.choose_spec (c • y).property).trans
            (by change c • y.val = _; rw [← hf]; exact (map_smul _ _ _).symm)
        rw [toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hsc,
          toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hs1,
          RingHom.id_apply, ← map_smul (toReducedGroupoidCStar E)]
        congr 1; ext γ
        simp only [CompactlySupportedSection.smulFun_apply, CompactlySupportedSection.smul_apply]
        exact smul_comm (k γ) c (f γ) }
  exact T_lin.mkContinuous M fun y ↦ by
    obtain ⟨f, hf⟩ := y.property
    have hs1 : toReducedGroupoidCStar E (Classical.choose y.property) =
        toReducedGroupoidCStar E f :=
      (Classical.choose_spec y.property).trans hf.symm
    change ‖toReducedGroupoidCStar E ((Classical.choose y.property).smulFun k hk)‖ ≤ M * ‖y.val‖
    rw [toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd hs1,
      show y.val = toReducedGroupoidCStar E f from hf.symm,
      ← CompactlySupportedSection.reducedNorm_def, ← CompactlySupportedSection.reducedNorm_def]
    exact smulFun_reducedNorm_le hkpd hk (le_max_right C 0) hM f

/-- The bounded linear Schur multiplier $M_k \colon C_r^*(\Sigma; G) \to C_r^*(\Sigma; G)$
associated with a bounded continuous positive-definite function $k \colon G \to \mathbb{C}$,
extending pointwise multiplication $f \mapsto k f$ on $C_c(\Sigma; G)$. -/
noncomputable def schurMultiplier (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ReducedGroupoidCStar E →L[ℂ] ReducedGroupoidCStar E :=
  (schurMultiplierBaseCLM E k hkpd hk hkbdd).extend (denseSectionSubmodule E).subtypeL

@[simp] theorem schurMultiplier_toReducedGroupoidCStar (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (f : CompactlySupportedSection E) :
    schurMultiplier E k hkpd hk hkbdd (toReducedGroupoidCStar E f) =
      toReducedGroupoidCStar E (f.smulFun k hk) := by
  classical
  let y : denseSectionSubmodule E := ⟨toReducedGroupoidCStar E f, ⟨f, rfl⟩⟩
  have hdense : DenseRange (denseSectionSubmodule E).subtypeL :=
    Dense.denseRange_subtypeVal (denseRange_toReducedGroupoidCStar E)
  have hu : IsUniformInducing (denseSectionSubmodule E).subtypeL :=
    Isometry.isUniformInducing (fun _ _ ↦ rfl)
  have hext := ContinuousLinearMap.extend_eq
    (schurMultiplierBaseCLM E k hkpd hk hkbdd) hdense hu y
  change (schurMultiplier E k hkpd hk hkbdd) ((denseSectionSubmodule E).subtypeL y) = _
  rw [schurMultiplier, hext]
  exact toReducedGroupoidCStar_smulFun_congr hkpd hk hkbdd (Classical.choose_spec y.property)

/-- Every Schur multiplier associated with a positive-definite function preserves the adjoint. -/
theorem schurMultiplier_star (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (a : ReducedGroupoidCStar E) :
    schurMultiplier E k hkpd hk hkbdd (star a) = star (schurMultiplier E k hkpd hk hkbdd a) := by
  refine congrFun ((denseRange_toReducedGroupoidCStar E).equalizer
    ((schurMultiplier E k hkpd hk hkbdd).continuous.comp continuous_star)
    (continuous_star.comp (schurMultiplier E k hkpd hk hkbdd).continuous) ?_) a
  funext f; simp only [Function.comp_apply, ← map_star (toReducedGroupoidCStar E),
    schurMultiplier_toReducedGroupoidCStar]
  congr 1; ext γ; simp only [CompactlySupportedSection.smulFun_apply,
    CompactlySupportedSection.star_apply, LineFiber.fiberStar_smul, LineFiber.fiberCast_smul,
    hkpd.conj_ginv γ, star_star]

/-- The Fourier coefficient section of $M_k(a)$ is $k \cdot j(a)$ for all
$a \in C_r^*(\Sigma; G)$. -/
theorem fourierCoeff_schurMultiplier (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (a : ReducedGroupoidCStar E) :
    fourierCoeff (schurMultiplier E k hkpd hk hkbdd a) =
      (fourierCoeff a).smulFun k hk hkbdd := by
  obtain ⟨C, hC⟩ := hkbdd; let M := max C 0; have hM0 : 0 ≤ M := le_max_right C 0
  let multCLM : VanishingAtInfinitySection E →L[ℂ] VanishingAtInfinitySection E :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.smulFun k hk ⟨C, hC⟩
        map_add' := fun f₁ f₂ ↦ by ext γ; simp [smul_add]
        map_smul' := fun c f ↦ by
          ext γ; simp only [VanishingAtInfinitySection.smulFun_apply,
            VanishingAtInfinitySection.smul_apply, RingHom.id_apply]
          exact smul_comm (k γ) c (f γ) }
      M fun f ↦ VanishingAtInfinitySection.norm_le_of_forall_apply_le
        (mul_nonneg hM0 (norm_nonneg f)) fun γ ↦ by
          change ‖k γ • f γ‖ ≤ M * ‖f‖; rw [norm_smul]
          exact mul_le_mul ((hC γ).trans (le_max_left C 0))
            (VanishingAtInfinitySection.norm_apply_le f γ) (norm_nonneg _) hM0
  exact congrFun ((denseRange_toReducedGroupoidCStar E).equalizer
    ((fourierCoeff (E := E)).continuous.comp (schurMultiplier E k hkpd hk ⟨C, hC⟩).continuous)
    (multCLM.continuous.comp (fourierCoeff (E := E)).continuous)
    (by funext f; ext γ; simp [multCLM])) a

/-- If $k \in C_c(G)$ is compactly supported, continuous, and positive-definite, then $M_k(a)$
lies in the image of $C_c(\Sigma; G)$ and equals $\Pi(k \cdot j(a))$. -/
theorem schurMultiplier_eq_toReducedGroupoidCStar_of_hasCompactSupport
    (E : Twist G) (k : Quiver.Total G → ℂ) (hkpd : IsGroupoidPositiveDefinite k)
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (a : ReducedGroupoidCStar E) :
    schurMultiplier E k hkpd hk hkbdd a =
      toReducedGroupoidCStar E ((fourierCoeff a).compactlySupportedSmul k hk hkc) := by
  apply fourierCoeff_injective
  rw [fourierCoeff_schurMultiplier, fourierCoeff_toReducedGroupoidCStar]; ext γ; rfl

/-! ### Complete Positivity of Schur Multipliers -/

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private noncomputable def matrixCoordEval (E : Twist G) (m : ℕ) (p : Fin m) :
    lp (fun _ : Fin m ↦ GroupoidL2 E) 2 →L[ℂ] GroupoidL2 E where
  toFun Ξ := Ξ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (lp.lipschitzWith_one_eval 2 p).continuous

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private noncomputable def matrixCoordIncl (E : Twist G) (m : ℕ) (p : Fin m) :
    GroupoidL2 E →L[ℂ] lp (fun _ : Fin m ↦ GroupoidL2 E) 2 := (matrixCoordEval E m p).adjoint

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma matrixCoordIncl_apply (E : Twist G) (m : ℕ) (p q : Fin m) (v : GroupoidL2 E) :
    (matrixCoordIncl E m q v) p = if p = q then v else 0 := by
  have heq : matrixCoordIncl E m q v = lp.single 2 q v := ext_inner_right ℂ fun Ξ ↦ by
    rw [matrixCoordIncl, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_single_left (G := fun _ : Fin m ↦ GroupoidL2 E) q v Ξ]; rfl
  rw [heq]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hpq h).elim,
      lp.single_apply_ne (E := fun _ : Fin m ↦ GroupoidL2 E) 2 q v hpq]

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma star_matrixCoordBlock (E : Twist G) (m : ℕ) (p q : Fin m)
    (T : GroupoidL2 E →L[ℂ] GroupoidL2 E) :
    star ((matrixCoordIncl E m p).comp (T.comp (matrixCoordEval E m q))) =
      (matrixCoordIncl E m q).comp ((star T).comp (matrixCoordEval E m p)) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    matrixCoordIncl, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

private noncomputable def cstarMatrixGroupoidRepCLM (E : Twist G) (m : ℕ)
    (M : CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E)) :
    lp (fun _ : Fin m ↦ GroupoidL2 E) 2 →L[ℂ] lp (fun _ : Fin m ↦ GroupoidL2 E) 2 :=
  ∑ i : Fin m, ∑ j : Fin m,
    (matrixCoordIncl E m i).comp
      ((M i j : GroupoidL2 E →L[ℂ] GroupoidL2 E).comp (matrixCoordEval E m j))

private lemma cstarMatrixGroupoidRepCLM_apply (E : Twist G) (m : ℕ)
    (M : CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E))
    (Ξ : lp (fun _ : Fin m ↦ GroupoidL2 E) 2) (p : Fin m) :
    (cstarMatrixGroupoidRepCLM E m M Ξ) p =
      ∑ q : Fin m, (M p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q) := by
  change matrixCoordEval E m p (cstarMatrixGroupoidRepCLM E m M Ξ) = _
  dsimp [cstarMatrixGroupoidRepCLM]; simp only [sum_apply, map_sum]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (matrixCoordIncl E m p ((M p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q))) p = _
    simp [matrixCoordIncl_apply]
  · intro i _ hip; refine Finset.sum_eq_zero fun q _ ↦ ?_
    change (matrixCoordIncl E m i ((M i q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q))) p = 0
    simp [matrixCoordIncl_apply, Ne.symm hip]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private noncomputable def cstarMatrixGroupoidRep (E : Twist G) (m : ℕ) :
    CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E) →⋆ₙₐ[ℂ]
      (lp (fun _ : Fin m ↦ GroupoidL2 E) 2 →L[ℂ] lp (fun _ : Fin m ↦ GroupoidL2 E) 2) where
  toFun := cstarMatrixGroupoidRepCLM E m
  map_zero' := by
    simp only [cstarMatrixGroupoidRepCLM, CStarMatrix.zero_apply, ReducedGroupoidCStar.coe_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, Finset.sum_const_zero]
  map_add' M₁ M₂ := by
    simp only [cstarMatrixGroupoidRepCLM, CStarMatrix.add_apply, ReducedGroupoidCStar.coe_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [cstarMatrixGroupoidRepCLM, CStarMatrix.smul_apply, ReducedGroupoidCStar.coe_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, Finset.smul_sum]; rfl
  map_mul' M₁ M₂ := by
    have hcoe_sum : ∀ s : Finset (Fin m), ∀ g : Fin m → ReducedGroupoidCStar E,
        ((∑ r ∈ s, g r : ReducedGroupoidCStar E) : GroupoidL2 E →L[ℂ] GroupoidL2 E) =
          ∑ r ∈ s, (g r : GroupoidL2 E →L[ℂ] GroupoidL2 E) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert r s' hr ih =>
        rw [Finset.sum_insert hr, ReducedGroupoidCStar.coe_add, ih, Finset.sum_insert hr]
    refine ContinuousLinearMap.ext fun Ξ ↦ lp.ext (funext fun p ↦ ?_)
    change (cstarMatrixGroupoidRepCLM E m (M₁ * M₂) Ξ) p =
      (cstarMatrixGroupoidRepCLM E m M₁ (cstarMatrixGroupoidRepCLM E m M₂ Ξ)) p
    rw [cstarMatrixGroupoidRepCLM_apply, cstarMatrixGroupoidRepCLM_apply]
    calc ∑ q : Fin m, ((M₁ * M₂) p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q)
        = ∑ q : Fin m, ∑ r : Fin m, (M₁ p r : GroupoidL2 E →L[ℂ] GroupoidL2 E)
            ((M₂ r q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [CStarMatrix.mul_apply, hcoe_sum, sum_apply, ReducedGroupoidCStar.coe_mul,
            mul_apply_eq_comp]
      _ = ∑ r : Fin m, (M₁ p r : GroupoidL2 E →L[ℂ] GroupoidL2 E)
            (∑ q : Fin m, (M₂ r q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (map_sum _ _ _).symm
      _ = ∑ r : Fin m, (M₁ p r : GroupoidL2 E →L[ℂ] GroupoidL2 E)
            ((cstarMatrixGroupoidRepCLM E m M₂ Ξ) r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [cstarMatrixGroupoidRepCLM_apply]
  map_star' M := by
    simp only [cstarMatrixGroupoidRepCLM, star_sum, star_matrixCoordBlock]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [CStarMatrix.star_apply, ReducedGroupoidCStar.coe_star]

private lemma cstarMatrixGroupoidRep_injective (E : Twist G) (m : ℕ) :
    Function.Injective (cstarMatrixGroupoidRep E m) := fun M₁ M₂ hM ↦
  CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun p q ↦ ReducedGroupoidCStar.ext <|
    ContinuousLinearMap.ext fun v ↦ by
      have h := congrArg (fun T : lp (fun _ : Fin m ↦ GroupoidL2 E) 2 →L[ℂ] _ ↦
        (T (matrixCoordIncl E m q v)) p) hM
      have heval : ∀ M : CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E),
          (cstarMatrixGroupoidRep E m M (matrixCoordIncl E m q v)) p =
            (M p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) v := fun M ↦ by
        change (cstarMatrixGroupoidRepCLM E m M (matrixCoordIncl E m q v)) p = _
        rw [cstarMatrixGroupoidRepCLM_apply, Finset.sum_eq_single q]
        · simp [matrixCoordIncl_apply]
        · intro j _ hjq; simp [matrixCoordIncl_apply, hjq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      exact (heval M₁).symm.trans (h.trans (heval M₂)))

private lemma inner_cstarMatrixGroupoidRep (E : Twist G) (m : ℕ)
    (M : CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E))
    (Ξ : lp (fun _ : Fin m ↦ GroupoidL2 E) 2) :
    ⟪cstarMatrixGroupoidRep E m M Ξ, Ξ⟫_ℂ =
      ∑ p : Fin m, ∑ q : Fin m, ⟪(M p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q), Ξ p⟫_ℂ := by
  change ⟪cstarMatrixGroupoidRepCLM E m M Ξ, Ξ⟫_ℂ = _
  dsimp [cstarMatrixGroupoidRepCLM]
  simp only [sum_apply, sum_inner, ContinuousLinearMap.comp_apply, matrixCoordIncl,
    ContinuousLinearMap.adjoint_inner_left]; rfl

private noncomputable def evalGroupoidL2CLM (Ξ : GroupoidL2 E) :
    ReducedGroupoidCStar E →L[ℂ] GroupoidL2 E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ (a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ
      map_add' := fun a b ↦ by rw [ReducedGroupoidCStar.coe_add, add_apply]
      map_smul' := fun c a ↦ by rw [ReducedGroupoidCStar.coe_smul, smul_apply, RingHom.id_apply] }
    ‖Ξ‖ fun a ↦ by
      change ‖(a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ‖ ≤ ‖Ξ‖ * ‖a‖
      have hpos : 0 < (2 : ENNReal).toReal := by norm_num
      have h1 := lp.norm_rpow_eq_tsum hpos ((a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ)
      have h2 := lp.norm_rpow_eq_tsum hpos Ξ
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      have hs1 : Summable fun x : G ↦ ‖((a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ) x‖ ^ 2 :=
        ((lp.memℓp ((a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ)).summable hpos).congr fun _ ↦ by simp
      have hs2 : Summable fun x : G ↦ ‖a‖ ^ 2 * ‖Ξ x‖ ^ 2 :=
        (((lp.memℓp Ξ).summable hpos).congr fun _ ↦ by simp).mul_left (‖a‖ ^ 2)
      have hsq : ‖(a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ‖ ^ 2 ≤ (‖a‖ * ‖Ξ‖) ^ 2 := by
        rw [h1, mul_pow, h2, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun x ↦ ?_) hs1 hs2
        rw [coe_reducedGroupoidCStar_apply, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((fiberRepOfCStar E x a).le_opNorm (Ξ x)).trans
            (mul_le_mul_of_nonneg_right (norm_fiberRepOfCStar_le x a) (norm_nonneg _))) 2
      have hle : ‖(a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ‖ ≤ ‖a‖ * ‖Ξ‖ := by
        nlinarith [norm_nonneg ((a : GroupoidL2 E →L[ℂ] GroupoidL2 E) Ξ),
          mul_nonneg (norm_nonneg a) (norm_nonneg Ξ)]
      exact hle.trans_eq (mul_comm _ _)

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma fiber_single_sum_smulFun_eq {k : Quiver.Total G → ℂ} (hk : Continuous k)
    (g : CompactlySupportedSection E) (x : G) (S : Finset (SourceFiber G x))
    {ι : Type*} [Fintype ι] (b : ι → S → ℂ)
    (hb : ∀ η ζ : S, k (gmul η.val.val (ginv ζ.val.val)
        (by rw [ginv_right, η.val.property, ζ.val.property])) =
      ∑ d : ι, b d η * star (b d ζ))
    (ξ₁ ξ₂ : FiberL2 E x) :
    ⟪∑ η ∈ S, fiberSingle E η (ξ₁ η),
      fiberRepCLM (g.smulFun k hk) x (∑ ζ ∈ S, fiberSingle E ζ (ξ₂ ζ))⟫_ℂ =
      ∑ d : ι, ⟪∑ η ∈ S.attach, fiberSingle E η.val (star (b d η) • ξ₁ η.val),
        fiberRepCLM g x (∑ ζ ∈ S.attach, fiberSingle E ζ.val (star (b d ζ) • ξ₂ ζ.val))⟫_ℂ := by
  have hstar_conj : ∀ z : ℂ, (starRingEnd ℂ) (star z) = z := fun z ↦ by simp
  conv_lhs =>
    rw [← Finset.sum_attach (s := S), ← Finset.sum_attach (s := S), sum_inner]
    simp only [map_sum, inner_sum]
  have hterm : ∀ η ζ : S, ⟪fiberSingle E η.val (ξ₁ η.val),
      fiberRepCLM (g.smulFun k hk) x (fiberSingle E ζ.val (ξ₂ ζ.val))⟫_ℂ =
      ∑ d : ι, ⟪fiberSingle E η.val (star (b d η) • ξ₁ η.val),
        fiberRepCLM g x (fiberSingle E ζ.val (star (b d ζ) • ξ₂ ζ.val))⟫_ℂ := fun η ζ ↦ by
    rw [inner_fiberRepCLM_single]
    simp only [CompactlySupportedSection.smulFun_apply, LineFiber.fiberMul_smul_left,
      LineFiber.fiberCast_smul, inner_smul_right, hb η ζ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [fiberSingle_smul, fiberSingle_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_fiberRepCLM_single, hstar_conj, mul_assoc]
  simp_rw [hterm]
  trans ∑ η ∈ S.attach, ∑ d : ι, ∑ ζ ∈ S.attach,
      ⟪fiberSingle E η.val (star (b d η) • ξ₁ η.val),
        fiberRepCLM g x (fiberSingle E ζ.val (star (b d ζ) • ξ₂ ζ.val))⟫_ℂ
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [sum_inner, map_sum, inner_sum]
    exact Finset.sum_comm

private lemma inner_fiberRepCLM_sum_star_mul {m : ℕ}
    (F : Matrix (Fin m) (Fin m) (CompactlySupportedSection E)) (x : G) (p q : Fin m)
    (v₁ v₂ : FiberL2 E x) :
    ⟪v₁, fiberRepCLM (∑ r : Fin m, star (F r p) * F r q) x v₂⟫_ℂ =
      ∑ r : Fin m, ⟪fiberRepCLM (F r p) x v₁, fiberRepCLM (F r q) x v₂⟫_ℂ := by
  have hrep : fiberRepCLM (∑ r : Fin m, star (F r p) * F r q) x =
      ∑ r : Fin m, (fiberRepCLM (F r p) x).adjoint.comp (fiberRepCLM (F r q) x) := by
    rw [← fiberRepOfCStar_toReducedGroupoidCStar, ← fiberRepStarAlgHom_apply,
      map_sum (toReducedGroupoidCStar E), map_sum (fiberRepStarAlgHom E x)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, map_star, map_star, fiberRepStarAlgHom_apply,
      fiberRepStarAlgHom_apply, fiberRepOfCStar_toReducedGroupoidCStar,
      fiberRepOfCStar_toReducedGroupoidCStar, ContinuousLinearMap.star_eq_adjoint]
    rfl
  rw [hrep, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private lemma fiber_matrix_schur_re_nonneg {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    {m : ℕ} (F : Matrix (Fin m) (Fin m) (CompactlySupportedSection E))
    (x : G) (ξ : Fin m → FiberL2 E x) :
    0 ≤ (∑ p : Fin m, ∑ q : Fin m,
      ⟪ξ p, fiberRepCLM ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x (ξ q)⟫_ℂ).re := by
  classical
  have hsingle_lim : ∀ p : Fin m,
      Tendsto (fun S : Finset (SourceFiber G x) ↦ ∑ η ∈ S, fiberSingle E η (ξ p η))
        atTop (𝓝 (ξ p)) := fun p ↦ by
    have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (ξ p)).congr fun S ↦
      Finset.sum_congr rfl fun η _ ↦ (fiberSingle_eq_lpSingle E η _).symm
  have htendsto : Tendsto (fun S : Finset (SourceFiber G x) ↦ (∑ p : Fin m, ∑ q : Fin m,
      ⟪∑ η ∈ S, fiberSingle E η (ξ p η),
        fiberRepCLM ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x
          (∑ ζ ∈ S, fiberSingle E ζ (ξ q ζ))⟫_ℂ).re) atTop
      (𝓝 ((∑ p : Fin m, ∑ q : Fin m,
        ⟪ξ p, fiberRepCLM ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x
          (ξ q)⟫_ℂ).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦
        Filter.Tendsto.inner (hsingle_lim p)
          ((fiberRepCLM _ x).continuous.tendsto _ |>.comp (hsingle_lim q)))
  refine ge_of_tendsto' htendsto fun S ↦ ?_
  obtain ⟨b, hK_factor⟩ := exists_posSemidef_factor hkpd x (Subtype.val : S → SourceFiber G x)
  let u : Fin (Fintype.card S) → Fin m → FiberL2 E x := fun d p ↦
    ∑ η ∈ S.attach, fiberSingle E η.val (star (b d η) • ξ p η.val)
  have hentry : ∀ p q : Fin m, ⟪∑ η ∈ S, fiberSingle E η (ξ p η),
      fiberRepCLM ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x
        (∑ ζ ∈ S, fiberSingle E ζ (ξ q ζ))⟫_ℂ =
      ∑ d : Fin (Fintype.card S), ∑ r : Fin m,
        ⟪fiberRepCLM (F r p) x (u d p), fiberRepCLM (F r q) x (u d q)⟫_ℂ := fun p q ↦
    (fiber_single_sum_smulFun_eq hk (∑ r : Fin m, star (F r p) * F r q) x S b hK_factor
      (ξ p) (ξ q)).trans (Finset.sum_congr rfl fun d _ ↦
        inner_fiberRepCLM_sum_star_mul F x p q (u d p) (u d q))
  simp_rw [hentry]
  have hswap : (∑ p, ∑ q, ∑ d, ∑ r,
      ⟪fiberRepCLM (F r p) x (u d p), fiberRepCLM (F r q) x (u d q)⟫_ℂ) =
      ∑ d, ∑ r, ⟪∑ p, fiberRepCLM (F r p) x (u d p),
        ∑ q, fiberRepCLM (F r q) x (u d q)⟫_ℂ := by
    calc ∑ p, ∑ q, ∑ d, ∑ r, ⟪fiberRepCLM (F r p) x (u d p), fiberRepCLM (F r q) x (u d q)⟫_ℂ
        = ∑ p, ∑ d, ∑ q, ∑ r, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ d, ∑ p, ∑ q, ∑ r, _ := Finset.sum_comm
      _ = ∑ d, ∑ p, ∑ r, ∑ q, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ d, ∑ r, ∑ p, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (inner_sum _ _ _).symm
  rw [hswap, Complex.re_sum]; refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_nonneg fun r _ ↦ ?_
  change 0 ≤ RCLike.re ⟪∑ p, fiberRepCLM (F r p) x (u d p),
    ∑ q, fiberRepCLM (F r q) x (u d q)⟫_ℂ
  rw [inner_self_eq_norm_sq]; exact sq_nonneg _

private lemma groupoid_matrix_schur_re_nonneg {k : Quiver.Total G → ℂ}
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    {m : ℕ} (F : Matrix (Fin m) (Fin m) (CompactlySupportedSection E))
    (Ξ : lp (fun _ : Fin m ↦ GroupoidL2 E) 2) :
    0 ≤ (∑ p : Fin m, ∑ q : Fin m,
      ⟪(toReducedGroupoidCStar E ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) :
        GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q), Ξ p⟫_ℂ).re := by
  have hsymm_re : (∑ p, ∑ q, ⟪(toReducedGroupoidCStar E
      ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) :
      GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q), Ξ p⟫_ℂ).re =
      ∑ p, ∑ q, (⟪Ξ p, directSumRepCLM
        ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) (Ξ q)⟫_ℂ).re := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coe_toReducedGroupoidCStar]; exact inner_re_symm (𝕜 := ℂ) _ _
  rw [hsymm_re]
  have hsumm_c : ∀ p q : Fin m, Summable fun x : G ↦
      ⟪(Ξ p) x, (directSumRepCLM
        ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) (Ξ q)) x⟫_ℂ := fun p q ↦ by
    set g := (∑ r : Fin m, star (F r p) * F r q).smulFun k hk
    have hpos : 0 < (2 : ENNReal).toReal := by norm_num
    have h1 : Summable fun x : G ↦ ‖(Ξ p) x‖ ^ 2 :=
      ((lp.memℓp (Ξ p)).summable hpos).congr fun _ ↦ by simp
    have h2 : Summable fun x : G ↦ ‖directSumRepCLM g (Ξ q) x‖ ^ 2 :=
      ((lp.memℓp (directSumRepCLM g (Ξ q))).summable hpos).congr fun _ ↦ by simp
    refine Summable.of_norm_bounded ((h1.add h2).mul_left (1 / 2)) fun x ↦
      (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖(Ξ p) x‖ - ‖directSumRepCLM g (Ξ q) x‖)]
  have hsumm_pq : ∀ p q : Fin m, Summable fun x : G ↦
      (⟪(Ξ p) x, fiberRepCLM
        ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x ((Ξ q) x)⟫_ℂ).re := fun p q ↦
    (Complex.reCLM.summable (hsumm_c p q)).congr fun x ↦ by simp [directSumRepCLM_apply]
  have htsum_pq : ∀ p q : Fin m, (⟪Ξ p, directSumRepCLM
      ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) (Ξ q)⟫_ℂ).re =
      ∑' x : G, (⟪(Ξ p) x, fiberRepCLM
        ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x ((Ξ q) x)⟫_ℂ).re := fun p q ↦ by
    rw [lp.inner_eq_tsum, Complex.re_tsum (hsumm_c p q)]
    exact tsum_congr fun x ↦ by rw [directSumRepCLM_apply]
  simp_rw [htsum_pq]
  have hsum_tsum : (∑ p, ∑ q, ∑' x : G, (⟪(Ξ p) x, fiberRepCLM
      ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x ((Ξ q) x)⟫_ℂ).re) =
      ∑' x : G, ∑ p, ∑ q, (⟪(Ξ p) x, fiberRepCLM
        ((∑ r : Fin m, star (F r p) * F r q).smulFun k hk) x ((Ξ q) x)⟫_ℂ).re :=
    (Finset.sum_congr rfl fun p _ ↦ (Summable.tsum_finsetSum fun q _ ↦ hsumm_pq p q).symm).trans
      (Summable.tsum_finsetSum fun p _ ↦ summable_sum fun q _ ↦ hsumm_pq p q).symm
  rw [hsum_tsum]
  refine tsum_nonneg fun x ↦ (fiber_matrix_schur_re_nonneg hkpd hk F x fun p ↦ (Ξ p) x).trans_eq ?_
  rw [Complex.re_sum]; exact Finset.sum_congr rfl fun p _ ↦ Complex.re_sum _ _

private lemma map_cstarMatrix_star_mul_self_nonneg
    (M_op : ReducedGroupoidCStar E →L[ℂ] ReducedGroupoidCStar E)
    (k : Quiver.Total G → ℂ) (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hM_star : ∀ a, M_op (star a) = star (M_op a))
    (hM_cstar : ∀ f, M_op (toReducedGroupoidCStar E f) = toReducedGroupoidCStar E (f.smulFun k hk))
    (m : ℕ) (B : CStarMatrix (Fin m) (Fin m) (ReducedGroupoidCStar E)) :
    0 ≤ (star B * B).map M_op := by
  set N := (star B * B).map M_op
  have hsa : IsSelfAdjoint (cstarMatrixGroupoidRep E m N) := by
    rw [IsSelfAdjoint, ← map_star]; congr 1
    refine CStarMatrix.ofMatrix.symm.injective (Matrix.ext fun p q ↦ ?_)
    have hbb : star (star B * B) = star B * B := by rw [star_mul, star_star]
    change (star N) p q = N p q
    calc (star N) p q = star (N q p) := by simp [CStarMatrix.star_apply]
      _ = M_op (star ((star B * B) q p)) := (hM_star _).symm
      _ = M_op ((star (star B * B)) p q) := by simp [CStarMatrix.star_apply]
      _ = N p q := by rw [hbb]; rfl
  rw [← (NonUnitalStarAlgHom.map_le_map_iff (cstarMatrixGroupoidRep E m)
    (cstarMatrixGroupoidRep_injective E m)), map_zero,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨hsa, fun Ξ ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · rw [inner_cstarMatrixGroupoidRep]
    have hex : ∀ (n : ℕ) (r p : Fin m), ∃ f : CompactlySupportedSection E,
        dist (toReducedGroupoidCStar E f) (B r p) < 1 / ((n : ℝ) + 1) := fun n r p ↦ by
      obtain ⟨y, ⟨f, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
        (denseRange_toReducedGroupoidCStar E (B r p)) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨f, by rwa [dist_comm]⟩
    choose F hF using hex
    have hF_lim : ∀ r p, Tendsto (fun n ↦ toReducedGroupoidCStar E (F n r p)) atTop (𝓝 (B r p)) :=
      fun r p ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
        ⟨N₀, fun n hn ↦ (hF n r p).trans_le
          ((by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1)).trans hN₀.le)⟩
    have hlim : Tendsto (fun n : ℕ ↦ (∑ p : Fin m, ∑ q : Fin m,
        ⟪(toReducedGroupoidCStar E ((∑ r, star (F n r p) * F n r q).smulFun k hk) :
          GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q), Ξ p⟫_ℂ).re) atTop
        (𝓝 ((∑ p, ∑ q, ⟪(N p q : GroupoidL2 E →L[ℂ] GroupoidL2 E) (Ξ q), Ξ p⟫_ℂ).re)) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦ ?_)
      have hentry_lim : Tendsto (fun n ↦ M_op (toReducedGroupoidCStar E
          (∑ r, star (F n r p) * F n r q))) atTop (𝓝 (N p q)) := by
        have hprod_lim : Tendsto (fun n ↦ ∑ r, star (toReducedGroupoidCStar E (F n r p)) *
            toReducedGroupoidCStar E (F n r q)) atTop (𝓝 ((star B * B) p q)) := by
          rw [show (star B * B) p q = ∑ r, star (B r p) * B r q by
            simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]]
          exact tendsto_finsetSum _ fun r _ ↦
            ((continuous_star.tendsto _).comp (hF_lim r p)).mul (hF_lim r q)
        exact ((M_op.continuous.tendsto _).comp hprod_lim).congr fun n ↦ by
          simp only [Function.comp_apply, map_sum, map_mul, map_star]
      exact Filter.Tendsto.inner
        ((((evalGroupoidL2CLM (Ξ q)).continuous.tendsto _).comp hentry_lim).congr
          fun n ↦ by simp only [Function.comp_apply, hM_cstar]; rfl) tendsto_const_nhds
    exact ge_of_tendsto' hlim fun n ↦ groupoid_matrix_schur_re_nonneg hkpd hk (F n) Ξ
  · refine (Complex.conj_eq_iff_im.mp ?_).symm
    calc (starRingEnd ℂ) ⟪cstarMatrixGroupoidRep E m N Ξ, Ξ⟫_ℂ
        = ⟪Ξ, cstarMatrixGroupoidRep E m N Ξ⟫_ℂ := inner_conj_symm _ _
      _ = ⟪(cstarMatrixGroupoidRep E m N).adjoint Ξ, Ξ⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪cstarMatrixGroupoidRep E m N Ξ, Ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]

/-- The Schur multiplier $M_k \colon C_r^*(\Sigma; G) \to C_r^*(\Sigma; G)$ associated with a
bounded continuous positive-definite function $k \colon G \to \mathbb{C}$ is completely positive
(Kwaśniewski–Li–Skalski, Proposition 3.6). -/
noncomputable def schurMultiplierCP (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ReducedGroupoidCStar E →CP ReducedGroupoidCStar E where
  toLinearMap := (schurMultiplier E k hkpd hk hkbdd).toLinearMap
  map_cstarMatrix_nonneg' m M hM := by
    let φ := (schurMultiplier E k hkpd hk hkbdd).toLinearMap
    change 0 ≤ CStarMatrix.mapₗ φ M
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨B, rfl⟩ := hx
      exact map_cstarMatrix_star_mul_self_nonneg (schurMultiplier E k hkpd hk hkbdd) k hkpd hk
        (schurMultiplier_star E k hkpd hk hkbdd)
        (schurMultiplier_toReducedGroupoidCStar E k hkpd hk hkbdd) m B
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

@[simp] theorem schurMultiplierCP_apply (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (a : ReducedGroupoidCStar E) :
    schurMultiplierCP E k hkpd hk hkbdd a = schurMultiplier E k hkpd hk hkbdd a := by rfl

/-! ### Exact Operator Norm and Approximation on $C_c(\Sigma; G)$ -/

/-- Operator norm upper bound $\|M_k\| \le M$ whenever $\sup_{x \in G^{(0)}} |k(x)| \le M$. -/
theorem norm_schurMultiplier_le (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : G, ‖k (gunit x)‖ ≤ M) :
    ‖schurMultiplier E k hkpd hk hkbdd‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun a ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K_op := ‖schurMultiplier E k hkpd hk hkbdd‖ + M + 1
  have hK_pos : 0 < K_op := by positivity
  obtain ⟨y, ⟨f, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_toReducedGroupoidCStar E a) (ε / K_op) (div_pos hε hK_pos)
  rw [dist_eq_norm] at hy_dist
  have h1 : ‖schurMultiplier E k hkpd hk hkbdd (toReducedGroupoidCStar E f)‖ ≤
      M * ‖toReducedGroupoidCStar E f‖ := by
    rw [schurMultiplier_toReducedGroupoidCStar, ← CompactlySupportedSection.reducedNorm_def,
      ← CompactlySupportedSection.reducedNorm_def]
    exact smulFun_reducedNorm_le hkpd hk hM0 hM f
  have h2 : ‖toReducedGroupoidCStar E f‖ ≤ ‖a‖ + ‖a - toReducedGroupoidCStar E f‖ :=
    (congrArg norm (show toReducedGroupoidCStar E f = a - (a - toReducedGroupoidCStar E f)
      by abel)).le.trans (norm_sub_le _ _)
  calc ‖schurMultiplier E k hkpd hk hkbdd a‖
      = ‖schurMultiplier E k hkpd hk hkbdd (a - toReducedGroupoidCStar E f) +
          schurMultiplier E k hkpd hk hkbdd (toReducedGroupoidCStar E f)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖schurMultiplier E k hkpd hk hkbdd‖ * ‖a - toReducedGroupoidCStar E f‖ +
          M * (‖a‖ + ‖a - toReducedGroupoidCStar E f‖) :=
        (norm_add_le _ _).trans (add_le_add ((schurMultiplier E k hkpd hk hkbdd).le_opNorm _)
          (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)))
    _ = M * ‖a‖ + (‖schurMultiplier E k hkpd hk hkbdd‖ + M) *
          ‖a - toReducedGroupoidCStar E f‖ := by ring
    _ ≤ M * ‖a‖ + K_op * (ε / K_op) := add_le_add le_rfl
        (mul_le_mul (by dsimp [K_op]; linarith) hy_dist.le (norm_nonneg _) hK_pos.le)
    _ = M * ‖a‖ + ε := by rw [mul_div_cancel₀ ε hK_pos.ne']

/-- Lower bound $\|k(x_0)\| \le \|M_k\|$ for every unit $x_0 \in G^{(0)}$. -/
theorem norm_unit_le_norm_schurMultiplier (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (x₀ : G) :
    ‖k (gunit x₀)‖ ≤ ‖schurMultiplier E k hkpd hk hkbdd‖ := by
  classical
  obtain ⟨U, S, hU, hx₀U, hS, hproj⟩ := E.locallyTrivial (gunit x₀)
  obtain ⟨V, hV, hx₀V, _, hVsub⟩ := exists_compact_closure_isOpenBisection_subset
    (isOpenBisection_unitSpace.inter hU).isOpen ⟨⟨x₀, rfl⟩, hx₀U⟩
  obtain ⟨L, hLc, hx₀L, hLV⟩ := exists_compact_between
    (isCompact_singleton (x := gunit x₀)) hV.isOpen (Set.singleton_subset_iff.mpr hx₀V)
  obtain ⟨χ_real, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isCompact'
    (isCompact_singleton (x := gunit x₀)) isOpen_interior.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr hx₀L)
  have hsupp_χ : Function.support (fun γ : Quiver.Total G ↦ (χ_real γ : ℂ)) ⊆ L := by
    intro γ hγ; by_contra hγL; exact hγ (by simp [hχ0 fun h ↦ hγL (interior_subset h)])
  let χ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ :=
    { toFun := fun γ ↦ (χ_real γ : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp χ_real.continuous
      hasCompactSupport' :=
        hLc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupp_χ hLc.isClosed) }
  have hχ_tsupp : tsupport χ ⊆ L := closure_minimal hsupp_χ hLc.isClosed
  have hχU : tsupport χ ⊆ U :=
    hχ_tsupp.trans (hLV.trans (subset_closure.trans (hVsub.trans Set.inter_subset_right)))
  let f := CompactlySupportedSection.bisectionSection U S hU hS hproj χ hχU
  have hf_supp_unit : sectionSupport E f.toFun ⊆ unitSpace G :=
    (CompactlySupportedSection.sectionSupport_bisectionSection_subset).trans
      (hχ_tsupp.trans (hLV.trans (subset_closure.trans (hVsub.trans Set.inter_subset_left))))
  have hf_norm_le : ∀ γ : Quiver.Total G, ‖f γ‖ ≤ 1 := fun γ ↦ by
    by_cases hγU : γ ∈ U
    · rw [CompactlySupportedSection.bisectionSection_apply_of_mem (hγ := hγU), LineFiber.norm_mk]
      change ‖(χ_real γ : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ01 γ).1]; exact (hχ01 γ).2
    · rw [CompactlySupportedSection.bisectionSection_apply_of_notMem (hγ := hγU), norm_zero]
      exact zero_le_one
  have hf_red : f.reducedNorm ≤ 1 := by
    refine (CompactlySupportedSection.reducedNorm_le_iNorm f).trans
      (iNorm_le_of_forall_fiber_le f zero_le_one (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [CompactlySupportedSection.sourceL1Norm_def]
      have hsub : CompactlySupportedSection.sourceSupportFinset f x ⊆ {⟨gunit x, gunit_left x⟩} :=
        fun η hη ↦ by
          rcases hf_supp_unit (CompactlySupportedSection.mem_sourceSupportFinset_iff.mp hη) with
            ⟨y, hy⟩
          have hyx : y = x := by simpa [η.property] using congrArg Quiver.Total.left hy
          subst hyx; exact Finset.mem_singleton.mpr (Subtype.ext hy.symm)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
        (by simpa using hf_norm_le (gunit x))
    · rw [CompactlySupportedSection.rangeL1Norm_def]
      have hsub : CompactlySupportedSection.rangeSupportFinset f x ⊆ {⟨gunit x, gunit_right x⟩} :=
        fun α hα ↦ by
          rcases hf_supp_unit (CompactlySupportedSection.mem_rangeSupportFinset_iff.mp hα) with
            ⟨y, hy⟩
          have hyx : y = x := by simpa [α.property] using congrArg Quiver.Total.right hy
          subst hyx; exact Finset.mem_singleton.mpr (Subtype.ext hy.symm)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
        (by simpa using hf_norm_le (gunit x))
  have hfx₀ : ‖f (gunit x₀)‖ = 1 := by
    rw [CompactlySupportedSection.bisectionSection_apply_of_mem (hγ := hx₀U), LineFiber.norm_mk]
    change ‖(χ_real (gunit x₀) : ℂ)‖ = 1
    rw [hχ1 (Set.mem_singleton _), Pi.one_apply, Complex.ofReal_one, norm_one]
  calc ‖k (gunit x₀)‖ = ‖(f.smulFun k hk) (gunit x₀)‖ := by
        rw [CompactlySupportedSection.smulFun_apply, norm_smul, hfx₀, mul_one]
    _ ≤ (f.smulFun k hk).reducedNorm :=
        (CompactlySupportedSection.norm_apply_le_supNorm _ _).trans
          (CompactlySupportedSection.supNorm_le_reducedNorm _)
    _ = ‖schurMultiplier E k hkpd hk hkbdd (toReducedGroupoidCStar E f)‖ := by
        rw [schurMultiplier_toReducedGroupoidCStar, CompactlySupportedSection.reducedNorm_def]
    _ ≤ ‖schurMultiplier E k hkpd hk hkbdd‖ * f.reducedNorm := by
        rw [CompactlySupportedSection.reducedNorm_def]
        exact (schurMultiplier E k hkpd hk hkbdd).le_opNorm _
    _ ≤ ‖schurMultiplier E k hkpd hk hkbdd‖ := by
        nlinarith [norm_nonneg (schurMultiplier E k hkpd hk hkbdd)]

/-- Exact operator norm formula $\|M_k\| = \sup_{x \in G^{(0)}} |k(x)|$ on any non-empty étale
groupoid (Kwaśniewski–Li–Skalski, Proposition 3.6). -/
theorem norm_schurMultiplier_eq_iSup_unit [Nonempty G] (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ‖schurMultiplier E k hkpd hk hkbdd‖ = ⨆ x : G, ‖k (gunit x)‖ := by
  obtain ⟨C, hC⟩ := hkbdd
  have hbdd_unit : BddAbove (Set.range fun x : G ↦ ‖k (gunit x)‖) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC (gunit x)⟩
  obtain ⟨x₀⟩ := ‹Nonempty G›
  refine le_antisymm
    (norm_schurMultiplier_le E k hkpd hk ⟨C, hC⟩
      ((norm_nonneg _).trans (le_ciSup hbdd_unit x₀)) fun x ↦ le_ciSup hbdd_unit x)
    (ciSup_le fun x ↦ norm_unit_le_norm_schurMultiplier E k hkpd hk ⟨C, hC⟩ x)

/-- Exact operator norm formula $\|M_k\| = \sup_{\gamma \in G} |k(\gamma)|$ on any non-empty étale
groupoid. -/
theorem norm_schurMultiplier_eq_iSup [Nonempty G] (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ‖schurMultiplier E k hkpd hk hkbdd‖ = ⨆ γ : Quiver.Total G, ‖k γ‖ := by
  rw [norm_schurMultiplier_eq_iSup_unit E k hkpd hk hkbdd]
  obtain ⟨C, hC⟩ := hkbdd
  have hbdd_unit : BddAbove (Set.range fun x : G ↦ ‖k (gunit x)‖) :=
    ⟨C, by rintro _ ⟨x, rfl⟩; exact hC (gunit x)⟩
  have hbdd_all : BddAbove (Set.range fun γ : Quiver.Total G ↦ ‖k γ‖) :=
    ⟨C, by rintro _ ⟨γ, rfl⟩; exact hC γ⟩
  have : Nonempty (Quiver.Total G) := let ⟨x₀⟩ := ‹Nonempty G›; ⟨gunit x₀⟩
  refine le_antisymm (ciSup_le fun x ↦ le_ciSup hbdd_all (gunit x))
    (ciSup_le fun γ ↦ hkpd.norm_le_of_forall_unit_le (fun x ↦ le_ciSup hbdd_unit x) γ)

/-- Reduced-norm convergence $M_{k_i}(\Pi(f)) \to \Pi(f)$ on $C_c(\Sigma; G)$ whenever a net
$(k_i)_{i \in I}$ of bounded continuous positive-definite functions converges uniformly to $1$ on
compact subsets of $G$ (Kwaśniewski–Li–Skalski, Lemma 4.5). -/
theorem tendsto_schurMultiplier_toReducedGroupoidCStar {I : Type*} [Preorder I]
    (E : Twist G) (k : I → Quiver.Total G → ℂ)
    (hkpd : ∀ i : I, IsGroupoidPositiveDefinite (k i)) (hk : ∀ i : I, Continuous (k i))
    (hkbdd : ∀ i : I, ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k i γ‖ ≤ C)
    (hunif : ∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K)
    (f : CompactlySupportedSection E) :
    Tendsto (fun i : I ↦ schurMultiplier E (k i) (hkpd i) (hk i) (hkbdd i)
      (toReducedGroupoidCStar E f)) atTop (𝓝 (toReducedGroupoidCStar E f)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hdenom : 0 < f.iNorm + 1 := add_pos_of_nonneg_of_pos f.iNorm_nonneg zero_lt_one
  let δ := ε / (f.iNorm + 1); have hδ : 0 < δ := div_pos hε hdenom
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hunif (sectionSupport E f.toFun) f.hasCompactSupport_toFun) δ hδ] with i hi
  rw [dist_eq_norm, schurMultiplier_toReducedGroupoidCStar, ← map_sub (toReducedGroupoidCStar E),
    ← CompactlySupportedSection.reducedNorm_def]
  have hsupp : sectionSupport E (f.smulFun (k i) (hk i) - f).toFun ⊆ sectionSupport E f.toFun :=
    closure_minimal (fun γ hγ ↦ sectionOpenSupport_subset_sectionSupport f.toFun fun hf0 ↦
      hγ (by change k i γ • f γ - f γ = 0; simp [hf0])) isClosed_closure
  have hpt : ∀ γ ∈ sectionSupport E f.toFun, ‖(f.smulFun (k i) (hk i) - f) γ‖ ≤ δ * ‖f γ‖ :=
    fun γ hγ ↦ by
      have hdiff : (f.smulFun (k i) (hk i) - f) γ = (k i γ - 1) • f γ := by
        change k i γ • f γ - f γ = (k i γ - 1) • f γ; rw [sub_smul, one_smul]
      rw [hdiff, norm_smul]; have hki := hi γ hγ; rw [dist_comm, dist_eq_norm] at hki
      exact mul_le_mul_of_nonneg_right hki.le (norm_nonneg _)
  have hiNorm_le : (f.smulFun (k i) (hk i) - f).iNorm ≤ δ * f.iNorm := by
    refine iNorm_le_of_forall_fiber_le _ (mul_nonneg hδ.le f.iNorm_nonneg)
      (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [CompactlySupportedSection.sourceL1Norm_def]
      exact ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun η hη ↦ CompactlySupportedSection.mem_sourceSupportFinset_iff.mpr
            (hsupp (CompactlySupportedSection.mem_sourceSupportFinset_iff.mp hη)))
          fun _ _ _ ↦ norm_nonneg _).trans
        (Finset.sum_le_sum fun η hη ↦ hpt η.val
          (CompactlySupportedSection.mem_sourceSupportFinset_iff.mp hη))).trans
        (by rw [← Finset.mul_sum, ← CompactlySupportedSection.sourceL1Norm_def]
            exact mul_le_mul_of_nonneg_left
              (CompactlySupportedSection.sourceL1Norm_le_iNorm f x) hδ.le)
    · rw [CompactlySupportedSection.rangeL1Norm_def]
      exact ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun α hα ↦ CompactlySupportedSection.mem_rangeSupportFinset_iff.mpr
            (hsupp (CompactlySupportedSection.mem_rangeSupportFinset_iff.mp hα)))
          fun _ _ _ ↦ norm_nonneg _).trans
        (Finset.sum_le_sum fun α hα ↦ hpt α.val
          (CompactlySupportedSection.mem_rangeSupportFinset_iff.mp hα))).trans
        (by rw [← Finset.mul_sum, ← CompactlySupportedSection.rangeL1Norm_def]
            exact mul_le_mul_of_nonneg_left
              (CompactlySupportedSection.rangeL1Norm_le_iNorm f x) hδ.le)
  exact ((CompactlySupportedSection.reducedNorm_le_iNorm _).trans hiNorm_le).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hδ).trans_eq (div_mul_cancel₀ ε hdenom.ne'))

end SchurMultipliers

/-! ### Conditionally Negative Definite Functions and Schoenberg's Criterion -/

section ConditionallyNegativeDefinite

variable {G : Type*} [Category G] [IsGroupoid G]

/-- A symmetric function $\psi \colon G \to \mathbb{R}$ is *conditionally negative definite* on
the groupoid $G$ if for every $x \in G^{(0)}$, $\gamma_1, \dots, \gamma_n \in G_x$, and real
weights $c_1, \dots, c_n \in \mathbb{R}$ with $\sum_{i=1}^n c_i = 0$,
$\sum_{i,j=1}^n c_i c_j \psi(\gamma_i \gamma_j^{-1}) \le 0$. -/
structure IsGroupoidConditionallyNegDef (ψ : Quiver.Total G → ℝ) : Prop where
  /-- Inversion symmetry $\psi(\gamma^{-1}) = \psi(\gamma)$. -/
  symm : ∀ γ : Quiver.Total G, ψ (ginv γ) = ψ γ
  /-- Non-positivity on zero-sum weight vectors along each source fiber. -/
  cnd : ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x) (c : Fin n → ℝ),
    (∑ i : Fin n, c i = 0) → ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * ψ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
          (γ j).property])) ≤ 0

/-- Definitional formula for `IsGroupoidConditionallyNegDef`. -/
theorem isGroupoidConditionallyNegDef_def (ψ : Quiver.Total G → ℝ) :
    IsGroupoidConditionallyNegDef ψ ↔ (∀ γ : Quiver.Total G, ψ (ginv γ) = ψ γ) ∧
      ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x) (c : Fin n → ℝ), (∑ i : Fin n, c i = 0) →
        ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * ψ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property])) ≤ 0 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `IsGroupoidConditionallyNegDef`. -/
@[simp] theorem isGroupoidConditionallyNegDef_iff (ψ : Quiver.Total G → ℝ) :
    IsGroupoidConditionallyNegDef ψ ↔ (∀ γ : Quiver.Total G, ψ (ginv γ) = ψ γ) ∧
      ∀ (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x) (c : Fin n → ℝ), (∑ i : Fin n, c i = 0) →
        ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * ψ (gmul (γ i).val (ginv (γ j).val) (by rw [ginv_right, (γ i).property,
              (γ j).property])) ≤ 0 :=
  isGroupoidConditionallyNegDef_def ψ

/-- Pointwise sums of conditionally negative definite functions are conditionally negative
definite. -/
theorem IsGroupoidConditionallyNegDef.add {ψ₁ ψ₂ : Quiver.Total G → ℝ}
    (h₁ : IsGroupoidConditionallyNegDef ψ₁) (h₂ : IsGroupoidConditionallyNegDef ψ₂) :
    IsGroupoidConditionallyNegDef (fun γ ↦ ψ₁ γ + ψ₂ γ) where
  symm γ := by rw [h₁.symm γ, h₂.symm γ]
  cnd x n γ c hc := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_nonpos (h₁.cnd x n γ c hc) (h₂.cnd x n γ c hc)

/-- Every normalized conditionally negative definite function is non-negative everywhere. -/
theorem IsGroupoidConditionallyNegDef.nonneg {ψ : Quiver.Total G → ℝ}
    (hψ : IsGroupoidConditionallyNegDef ψ) (hunit : ∀ x : G, ψ (gunit x) = 0)
    (γ : Quiver.Total G) : 0 ≤ ψ γ := by
  let x := γ.left
  let η : Fin 2 → SourceFiber G x := ![⟨gunit x, gunit_left x⟩, ⟨γ, rfl⟩]
  let c : Fin 2 → ℝ := ![1, -1]
  have hle := hψ.cnd x 2 η c (by simp [c])
  have h01 : gmul (gunit x) (ginv γ) (by rw [ginv_right, gunit_left]) = ginv γ :=
    gunit_gmul (ginv γ) (ginv_right γ)
  have h10 : gmul γ (ginv (gunit x)) (by rw [ginv_right, gunit_left]) = γ :=
    (gmul_congr rfl (ginv_gunit x) _ (by rw [gunit_right])).trans (gmul_gunit γ rfl)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, η, c,
    gmul_gunit_ginv_gunit x, h01, h10, gmul_ginv_cancel γ, hunit, hψ.symm γ] at hle
  linarith

/-- **Schoenberg's exponential criterion on groupoids**: if $\psi \colon G \to \mathbb{R}$ is
conditionally negative definite and $t \ge 0$, then $\gamma \mapsto \mathrm{e}^{-t \psi(\gamma)}$
is positive-definite on $G$. -/
theorem isGroupoidPositiveDefinite_exp_neg {ψ : Quiver.Total G → ℝ}
    (hψ : IsGroupoidConditionallyNegDef ψ) {t : ℝ} (ht : 0 ≤ t) :
    IsGroupoidPositiveDefinite (fun γ : Quiver.Total G ↦ (Real.exp (-t * ψ γ) : ℂ)) := by
  intro x n γ
  let K : SourceFiber G x → SourceFiber G x → ℝ :=
    fun η ζ ↦ ψ (gmul η.val (ginv ζ.val) (by rw [ginv_right, η.property, ζ.property]))
  have hK : TauCeti.IsConditionallyNegDef K := by
    rw [TauCeti.isConditionallyNegDef_iff]
    refine ⟨fun η ζ ↦ ?_, fun m η' c hc ↦ hψ.cnd x m η' c hc⟩
    dsimp [K]
    have hinv : ginv (gmul η.val (ginv ζ.val) (by rw [ginv_right, η.property, ζ.property])) =
        gmul ζ.val (ginv η.val) (by rw [ginv_right, ζ.property, η.property]) :=
      (ginv_gmul η.val (ginv ζ.val) _).trans (gmul_congr (ginv_ginv ζ.val) rfl _ _)
    rw [← hinv, hψ.symm]
  convert (hK.posSemidef_exp_of_nonneg ht).submatrix γ using 1
  ext i j
  dsimp [Matrix.submatrix, K]
  simp [neg_mul, Complex.ofReal_exp]

end ConditionallyNegativeDefinite

end CStarAlgebra.EtaleGroupoid
