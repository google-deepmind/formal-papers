module

public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Affine-Transformation and Basis Invariance of Weak Marcinkiewicz–Zygmund Constants

Establishes orthogonal basis invariance and pushforward / Euclidean affine-transformation invariance
of weak $L^2(\mu)$ Marcinkiewicz–Zygmund (MZ) constants and Gram condition numbers:

1. **Orthogonal basis invariance (`Quadrature`)**: for any two $L^2(\mu)$-orthonormal families
   $\Phi = \{\phi_j\}_{j \in \iota}$ and $\Psi = \{\psi_r\}_{r \in \iota'}$ spanning the same
   subspace $\mathrm{span}_{\mathbb{R}}(\Phi) = \mathrm{span}_{\mathbb{R}}(\Psi)$, the spectral
   weak MZ constants `mzLowerConst`, `mzUpperConst`, `mzRelConst`, positive definiteness of
   `massMatrix`, and the Euclidean spectral condition number `(massMatrix w x Φ).l2CondNumber` are
   basis-independent.
2. **Measurable-equivalence pushforward and positive scaling invariance (`Quadrature`)**: along a
   measurable equivalence $T : \alpha \simeq^m \alpha'$ and scaling factor $c > 0$, transporting
   $\nu = c \cdot T_*\mu$, $w'_l = c\,w_l$, $x'_l = T(x_l)$, and
   $\phi'_j = c^{-1/2}(\phi_j \circ T^{-1})$ preserves `IsL2Orthonormal`, `massMatrix` identically,
   all spectral weak MZ constants, positive definiteness, and `l2CondNumber`.
3. **Invertible Euclidean affine invariance on $\mathbb{R}^d$ and $\Pi_n(\mathbb{R}^d)$**:
   constructing `affineMeasEquiv A b` for $y \mapsto A y + b$ ($A \in \mathrm{GL}_d(\mathbb{R})$,
   $b \in \mathbb{R}^d$), proving the restricted Lebesgue pushforward law
   $|\det A| \cdot T_*(\mathrm{vol}|_\Omega) = \mathrm{vol}|_{T(\Omega)}$ on arbitrary subsets
   $\Omega \subseteq \mathbb{R}^d$, proving $\Pi_n(\mathbb{R}^d)$-invariance under precomposition
   with $T^{-1}$, and deducing invariance of all weak MZ constants and `l2CondNumber` across any
   pair of $L^2$-orthonormal polynomial bases of $\Pi_n(\mathbb{R}^d)$ on $\Omega$ and $T(\Omega)$.
4. **Explicit 1D affine interval transfer and non-vacuity witnesses**: specialization to the
   canonical affine map between $[-1, 1]$ and $[a, b]$ ($a < b$), together with concrete
   `[-1, 1] → [0, 1]` and orthogonal-rotation `EuclideanSpace ℝ (Fin 1)` degree-one polynomial
   witnesses attaining $A^* = 1$, $B^* = 3$, $\eta^* = 2$, and $\mathrm{cond}_2 = 3$.

## Main declarations

* `Quadrature.linearIndependent_of_isL2Orthonormal`, `Quadrature.mzLowerConst_eq_of_span_eq`,
  `Quadrature.mzUpperConst_eq_of_span_eq`, `Quadrature.mzRelConst_eq_of_span_eq`,
  `Quadrature.posDef_massMatrix_iff_of_span_eq`,
  `Quadrature.l2CondNumber_massMatrix_eq_of_span_eq`.
* `Quadrature.isL2Orthonormal_comp_measEquiv`, `Quadrature.quadInner_comp_measEquiv`,
  `Quadrature.massMatrix_comp_measEquiv`, `Quadrature.mzLowerConst_comp_measEquiv`,
  `Quadrature.mzUpperConst_comp_measEquiv`, `Quadrature.mzRelConst_comp_measEquiv`,
  `Quadrature.posDef_massMatrix_iff_comp_measEquiv`,
  `Quadrature.l2CondNumber_massMatrix_comp_measEquiv`.
* `Quadrature.affineMeasEquiv`, `Quadrature.map_affineMeasEquiv_volume`,
  `Quadrature.smul_map_affineMeasEquiv_restrict_volume`,
  `Quadrature.isL2Orthonormal_comp_affineMeasEquiv`,
  `Quadrature.massMatrix_comp_affineMeasEquiv`, `Quadrature.mzLowerConst_comp_affineMeasEquiv`,
  `Quadrature.mzUpperConst_comp_affineMeasEquiv`, `Quadrature.mzRelConst_comp_affineMeasEquiv`,
  `Quadrature.posDef_massMatrix_iff_comp_affineMeasEquiv`,
  `Quadrature.l2CondNumber_massMatrix_comp_affineMeasEquiv`,
  `Quadrature.comp_affineMeasEquiv_symm_mem_euclideanPolySubspace`,
  `Quadrature.span_comp_affineMeasEquiv_symm_eq`,
  `Quadrature.mzLowerConst_eq_of_affineMeasEquiv_poly`,
  `Quadrature.mzUpperConst_eq_of_affineMeasEquiv_poly`,
  `Quadrature.mzRelConst_eq_of_affineMeasEquiv_poly`,
  `Quadrature.posDef_massMatrix_iff_of_affineMeasEquiv_poly`,
  `Quadrature.l2CondNumber_massMatrix_eq_of_affineMeasEquiv_poly`.
* `Quadrature.realAffineMeasEquiv`, `Quadrature.intervalAffineMeasEquiv`,
  `Quadrature.intervalAffineMeasEquiv_image_Icc`,
  `Quadrature.smul_map_intervalAffineMeasEquiv_restrict_volume`,
  `Quadrature.isL2Orthonormal_comp_intervalAffineMeasEquiv`,
  `Quadrature.mzLowerConst_comp_intervalAffineMeasEquiv`,
  `Quadrature.mzUpperConst_comp_intervalAffineMeasEquiv`,
  `Quadrature.mzRelConst_comp_intervalAffineMeasEquiv`,
  `Quadrature.l2CondNumber_massMatrix_comp_intervalAffineMeasEquiv`,
  `Quadrature.weakMZ_intervalAffine_negOne_one_to_zero_one_witness`,
  `Quadrature.weakMZ_euclideanPoly_finOne_affine_witness`.

## References

* Congpei An, Alvise Sommariva, Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
  constants in polynomial approximation by orthogonal bases*, arXiv:2601.04708 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace Quadrature

/-! ### 1. Orthogonal Basis Invariance (`prop:approx-mz-affine-invariance`(i)) -/

section BasisInvariance

variable {α κ ι ι' : Type*} [Fintype κ] [MeasurableSpace α]

/-- Every finite $L^2(\mu)$-orthonormal family is $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_of_isL2Orthonormal [Finite ι] {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) : LinearIndependent ℝ Φ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hzero : ∀ a, (∑ k : ι, c k * Φ k a) = 0 := fun a ↦ by
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc a
  have hint : ∫ a, (∑ k : ι, c k * Φ k a) ^ 2 ∂μ = 0 := by simp [hzero]
  rw [integral_sq_sum_smul hΦ c, dotProduct] at hint
  have hterm : c j * c j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (c k)).mp hint j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hterm

private lemma integral_sum_smul_mul_sum_smul [Fintype ι] {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (c d : ι → ℝ) :
    ∫ a, (∑ j : ι, c j * Φ j a) * (∑ k : ι, d k * Φ k a) ∂μ = c ⬝ᵥ d := by
  let p : α → ℝ := fun a ↦ ∑ j : ι, c j * Φ j a
  let q : α → ℝ := fun a ↦ ∑ j : ι, d j * Φ j a
  have hpq : ∀ a, p a + q a = ∑ j : ι, (c + d) j * Φ j a := fun a ↦ by
    simp only [p, q, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpol : (fun a ↦ p a * q a) =
      fun a ↦ (1 / 2 : ℝ) * (((p a + q a) ^ 2 - p a ^ 2) - q a ^ 2) := by
    ext a; ring
  have hint_pq : Integrable (fun a ↦ (p a + q a) ^ 2) μ := by
    simpa only [hpq] using integrable_sq_sum_smul hΦ (c + d)
  have hint_p : Integrable (fun a ↦ p a ^ 2) μ := integrable_sq_sum_smul hΦ c
  have hint_q : Integrable (fun a ↦ q a ^ 2) μ := integrable_sq_sum_smul hΦ d
  have hI_pq : ∫ a, (p a + q a) ^ 2 ∂μ = (c + d) ⬝ᵥ (c + d) := by
    simpa only [hpq] using integral_sq_sum_smul hΦ (c + d)
  have hI_p : ∫ a, p a ^ 2 ∂μ = c ⬝ᵥ c := integral_sq_sum_smul hΦ c
  have hI_q : ∫ a, q a ^ 2 ∂μ = d ⬝ᵥ d := integral_sq_sum_smul hΦ d
  calc ∫ a, p a * q a ∂μ
      = (1 / 2 : ℝ) * ∫ a, ((p a + q a) ^ 2 - p a ^ 2) - q a ^ 2 ∂μ := by
          rw [hpol, integral_const_mul]
    _ = (1 / 2 : ℝ) * (∫ a, (p a + q a) ^ 2 - p a ^ 2 ∂μ - ∫ a, q a ^ 2 ∂μ) := by
          congr 1; exact integral_sub (hint_pq.sub hint_p) hint_q
    _ = (1 / 2 : ℝ) * (((c + d) ⬝ᵥ (c + d) - c ⬝ᵥ c) - d ⬝ᵥ d) := by
          rw [integral_sub hint_pq hint_p, hI_pq, hI_p, hI_q]
    _ = c ⬝ᵥ d := by
          rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm d c]
          ring

private lemma l2_opNorm_submatrix_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) (σ : m ≃ n) :
    ‖B.submatrix σ σ‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun k ↦ x.ofLp (σ.symm k)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv σ.symm (fun k ↦ y.ofLp k ^ 2) (fun j ↦ x.ofLp j ^ 2)
      fun k ↦ by simp [y]
  have hmul (i : m) : ((B.submatrix σ σ) *ᵥ x.ofLp) i = (B *ᵥ y.ofLp) (σ i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv σ (fun j ↦ B (σ i) (σ j) * x.ofLp j)
      (fun k ↦ B (σ i) k * y.ofLp k) fun j ↦ by simp [y]
  have hL : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (B.submatrix σ σ)) x = WithLp.toLp 2 ((B.submatrix σ σ) *ᵥ x.ofLp) := by
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hBx_norm : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (B.submatrix σ σ)) x‖ = ‖(EuclideanSpace.equiv n ℝ).symm (B *ᵥ y.ofLp)‖ := by
    rw [hL]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [hmul]
    exact Fintype.sum_equiv σ (fun i ↦ (B *ᵥ y.ofLp) (σ i) ^ 2)
      (fun k ↦ ((EuclideanSpace.equiv n ℝ).symm (B *ᵥ y.ofLp)).ofLp k ^ 2)
      fun _ ↦ rfl
  rw [hBx_norm, ← hy_norm]
  exact B.l2_opNorm_mulVec y

private lemma l2_opNorm_submatrix_equiv [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (A : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_le A e) ?_
  have hsub : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  simpa only [hsub] using l2_opNorm_submatrix_le (A.submatrix e e) e.symm

private lemma l2CondNumber_submatrix_equiv [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (A : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    (A.submatrix e e).l2CondNumber = A.l2CondNumber := by
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, Matrix.inv_submatrix_equiv,
    l2_opNorm_submatrix_equiv, l2_opNorm_submatrix_equiv]

/-- **Basis invariance of `mzLowerConst`** ( (i)):
two finite $L^2(\mu)$-orthonormal families spanning the same subspace share the same optimal
lower weak MZ constant. -/
theorem mzLowerConst_eq_of_span_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} {Ψ : ι' → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hΨ : IsL2Orthonormal μ Ψ)
    (hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Ψ)) :
    mzLowerConst w x Φ = mzLowerConst w x Ψ := by
  have hMZ_Φ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
      (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
    (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hMZ_Ψ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Ψ))
      (mzLowerConst w x Ψ) (mzUpperConst w x Ψ) :=
    (hasWeakMZBounds_span_iff hΨ).mpr ⟨le_rfl, le_rfl⟩
  rw [hspan] at hMZ_Φ
  rw [← hspan] at hMZ_Ψ
  exact le_antisymm ((hasWeakMZBounds_span_iff hΨ).mp hMZ_Φ).1
    ((hasWeakMZBounds_span_iff hΦ).mp hMZ_Ψ).1

/-- **Basis invariance of `mzUpperConst`** ( (i)):
two finite $L^2(\mu)$-orthonormal families spanning the same subspace share the same optimal
upper weak MZ constant. -/
theorem mzUpperConst_eq_of_span_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} {Ψ : ι' → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hΨ : IsL2Orthonormal μ Ψ)
    (hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Ψ)) :
    mzUpperConst w x Φ = mzUpperConst w x Ψ := by
  have hMZ_Φ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
      (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
    (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hMZ_Ψ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Ψ))
      (mzLowerConst w x Ψ) (mzUpperConst w x Ψ) :=
    (hasWeakMZBounds_span_iff hΨ).mpr ⟨le_rfl, le_rfl⟩
  rw [hspan] at hMZ_Φ
  rw [← hspan] at hMZ_Ψ
  exact le_antisymm ((hasWeakMZBounds_span_iff hΦ).mp hMZ_Ψ).2
    ((hasWeakMZBounds_span_iff hΨ).mp hMZ_Φ).2

/-- **Basis invariance of `mzRelConst`** ( (i)):
two finite $L^2(\mu)$-orthonormal families spanning the same subspace share the same optimal
weak MZ relative quadrature error constant. -/
theorem mzRelConst_eq_of_span_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} {Ψ : ι' → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hΨ : IsL2Orthonormal μ Ψ)
    (hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Ψ)) :
    mzRelConst w x Φ = mzRelConst w x Ψ := by
  rw [mzRelConst_def, mzRelConst_def,
    mzLowerConst_eq_of_span_eq w x hΦ hΨ hspan,
    mzUpperConst_eq_of_span_eq w x hΦ hΨ hspan]

/-- **Basis invariance of positive definiteness** ( (i)):
two finite $L^2(\mu)$-orthonormal families spanning the same subspace yield positive-definite
cubature mass matrices simultaneously. -/
theorem posDef_massMatrix_iff_of_span_eq [Finite ι] [Nonempty ι] [Finite ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} {Ψ : ι' → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hΨ : IsL2Orthonormal μ Ψ)
    (hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Ψ)) :
    (massMatrix w x Φ).PosDef ↔ (massMatrix w x Ψ).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite ι'
  rw [posDef_massMatrix_iff_mzLowerConst_pos, posDef_massMatrix_iff_mzLowerConst_pos,
    mzLowerConst_eq_of_span_eq w x hΦ hΨ hspan]

/-- **Basis invariance of `l2CondNumber`** ( (i)):
two finite $L^2(\mu)$-orthonormal families spanning the same subspace have identical Gram
condition numbers `(massMatrix w x Φ).l2CondNumber = (massMatrix w x Ψ).l2CondNumber`. -/
theorem l2CondNumber_massMatrix_eq_of_span_eq [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι']
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} {Ψ : ι' → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hΨ : IsL2Orthonormal μ Ψ)
    (hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Ψ)) :
    (massMatrix w x Φ).l2CondNumber = (massMatrix w x Ψ).l2CondNumber := by
  classical
  let V := Submodule.span ℝ (Set.range Φ)
  let bΦ := Module.Basis.span (linearIndependent_of_isL2Orthonormal hΦ)
  let bΨ := (Module.Basis.span (linearIndependent_of_isL2Orthonormal hΨ)).map
    (LinearEquiv.ofEq _ _ hspan.symm)
  have hcard : Fintype.card ι' = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis bΨ, Module.finrank_eq_card_basis bΦ]
  let e : ι' ≃ ι := Fintype.equivOfCardEq hcard
  let Φ' : ι' → α → ℝ := Φ ∘ e
  have hΦ' : IsL2Orthonormal μ Φ' := hΦ.comp_injective e.injective
  have hrange : Set.range Φ' = Set.range Φ := by
    ext g
    simp only [Set.mem_range, Φ', Function.comp_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, hr⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  have hspan' : Submodule.span ℝ (Set.range Φ') = Submodule.span ℝ (Set.range Ψ) := by
    rw [hrange, hspan]
  let bΦ' := Module.Basis.span (linearIndependent_of_isL2Orthonormal hΦ')
  let U : Matrix ι' ι' ℝ := Matrix.of fun k r ↦
    bΦ'.repr ⟨Ψ r, hspan' ▸ Submodule.subset_span ⟨r, rfl⟩⟩ k
  have hΨ_expand (r : ι') : Ψ r = fun a ↦ ∑ k : ι', U k r * Φ' k a := by
    have hrep : (⟨Ψ r, hspan' ▸ Submodule.subset_span ⟨r, rfl⟩⟩ :
        Submodule.span ℝ (Set.range Φ')) =
        ∑ k : ι', U k r • bΦ' k := (bΦ'.sum_repr _).symm
    have hval := congrArg Subtype.val hrep
    ext a
    have ha := congrFun hval a
    simpa [U, bΦ', Module.Basis.span_apply, Finset.sum_apply, smul_eq_mul] using ha
  have hU_mem : U ∈ Matrix.unitaryGroup ι' ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
    simp_rw [Matrix.conjTranspose_apply, star_trivial]
    have hint : ∫ a, Ψ r a * Ψ s a ∂μ = ∑ k : ι', U k r * U k s := by
      simp_rw [hΨ_expand r, hΨ_expand s]
      exact integral_sum_smul_mul_sum_smul hΦ' (fun k ↦ U k r) (fun k ↦ U k s)
    have hdelta : ∫ a, Ψ r a * Ψ s a ∂μ = if r = s then 1 else 0 :=
      hΨ.integral_mul_eq_ite r s
    rw [← hint, hdelta]
  have hG_eq : massMatrix w x Ψ = star U * massMatrix w x Φ' * U := by
    ext r s
    rw [massMatrix_apply, hΨ_expand r, hΨ_expand s]
    have hfun_r : (fun a ↦ ∑ k : ι', U k r * Φ' k a) = ∑ k : ι', U k r • Φ' k := by
      ext a; simp [Finset.sum_apply, smul_eq_mul]
    have hfun_s : (fun a ↦ ∑ k : ι', U k s * Φ' k a) = ∑ k : ι', U k s • Φ' k := by
      ext a; simp [Finset.sum_apply, smul_eq_mul]
    rw [hfun_r, hfun_s, quadInner_sum_left]
    simp_rw [quadInner_sum_right, quadInner_smul_left, quadInner_smul_right]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, massMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hΦ'_sub : massMatrix w x Φ' = (massMatrix w x Φ).submatrix e e := by
    ext r s; simp [massMatrix_apply, Φ']
  rw [hG_eq, Matrix.l2CondNumber_unitary_mul_mul _ (Unitary.star_mem hU_mem) hU_mem, hΦ'_sub,
    l2CondNumber_submatrix_equiv]

end BasisInvariance

/-! ### 2. Pushforward and Scaling Invariance (`prop:approx-mz-affine-invariance`(ii)) -/

section MeasEquivInvariance

private lemma eigenvalues₀_congr_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B)
    (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

section OrthonormalAndMatrix

variable {α α' κ ι : Type*} [MeasurableSpace α] [MeasurableSpace α']

/-- **Pushforward and positive-scaling invariance of `IsL2Orthonormal`**
( (ii)): if `Φ` is $L^2(\mu)$-orthonormal and `0 < c`,
then `a' ↦ √(c⁻¹) * Φ j (T.symm a')` is $L^2(c \cdot T_*\mu)$-orthonormal. -/
theorem isL2Orthonormal_comp_measEquiv (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) :
    IsL2Orthonormal ((ENNReal.ofReal c) • Measure.map T μ)
      (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) := by
  have hsq : Real.sqrt c⁻¹ * Real.sqrt c⁻¹ = c⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hc.le)
  have hprod (i j : ι) :
      (fun a' ↦ (Real.sqrt c⁻¹ * Φ i (T.symm a')) * (Real.sqrt c⁻¹ * Φ j (T.symm a'))) =
        fun a' ↦ c⁻¹ * (Φ i (T.symm a') * Φ j (T.symm a')) := by
    ext a'
    calc (Real.sqrt c⁻¹ * Φ i (T.symm a')) * (Real.sqrt c⁻¹ * Φ j (T.symm a'))
        = (Real.sqrt c⁻¹ * Real.sqrt c⁻¹) * (Φ i (T.symm a') * Φ j (T.symm a')) := by ring
      _ = c⁻¹ * (Φ i (T.symm a') * Φ j (T.symm a')) := by rw [hsq]
  have hint (i j : ι) :
      Integrable (fun a' ↦ (Real.sqrt c⁻¹ * Φ i (T.symm a')) *
        (Real.sqrt c⁻¹ * Φ j (T.symm a'))) ((ENNReal.ofReal c) • Measure.map T μ) := by
    rw [hprod i j]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_equiv T]
    simpa [Function.comp_def, T.symm_apply_apply] using (hΦ.integrable_mul i j).const_mul c⁻¹
  have heval (i j : ι) :
      ∫ a', (Real.sqrt c⁻¹ * Φ i (T.symm a')) * (Real.sqrt c⁻¹ * Φ j (T.symm a'))
          ∂((ENNReal.ofReal c) • Measure.map T μ) =
        ∫ a, Φ i a * Φ j a ∂μ := by
    rw [hprod i j, integral_smul_measure, ENNReal.toReal_ofReal hc.le, integral_map_equiv T]
    simp_rw [T.symm_apply_apply]
    rw [integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  refine ⟨hint, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; rw [heval i i, hΦ.integral_self i]
  · dsimp only; rw [heval i j, hΦ.integral_ne hij]

/-- Scaling weights by `c > 0`, transporting nodes by `T`, and rescaling functions by
`√(c⁻¹) * (· ∘ T.symm)` preserves `quadInner` identically. -/
theorem quadInner_comp_measEquiv [Fintype κ] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (u v : α → ℝ) :
    quadInner (fun l ↦ c * w l) (T ∘ x)
        (fun a' ↦ Real.sqrt c⁻¹ * u (T.symm a'))
        (fun a' ↦ Real.sqrt c⁻¹ * v (T.symm a')) =
      quadInner w x u v := by
  have hsq : Real.sqrt c⁻¹ * Real.sqrt c⁻¹ = c⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hc.le)
  rw [quadInner_apply, quadInner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Function.comp_apply, T.symm_apply_apply]
  calc (c * w l) * (Real.sqrt c⁻¹ * u (x l)) * (Real.sqrt c⁻¹ * v (x l))
      = (c * (Real.sqrt c⁻¹ * Real.sqrt c⁻¹)) * (w l * u (x l) * v (x l)) := by ring
    _ = w l * u (x l) * v (x l) := by rw [hsq, mul_inv_cancel₀ hc.ne', one_mul]

/-- **Gram mass matrix invariance** ( (ii)):
`massMatrix (fun l ↦ c * w l) (T ∘ x) (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) =
massMatrix w x Φ`. -/
theorem massMatrix_comp_measEquiv [Fintype κ] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    massMatrix (fun l ↦ c * w l) (T ∘ x) (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) =
      massMatrix w x Φ := by
  ext i j
  exact quadInner_comp_measEquiv T hc w x (Φ j) (Φ i)

/-- Invariance of mass-matrix positive definiteness under measurable-equivalence transport and
positive scaling. -/
theorem posDef_massMatrix_iff_comp_measEquiv [Fintype κ] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (massMatrix (fun l ↦ c * w l) (T ∘ x)
        (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a'))).PosDef ↔
      (massMatrix w x Φ).PosDef := by
  rw [massMatrix_comp_measEquiv T hc w x Φ]

end OrthonormalAndMatrix

section SpectralMeasEquiv

variable {α α' κ ι : Type*} [MeasurableSpace α] [MeasurableSpace α'] [Fintype κ] [Fintype ι]
  [DecidableEq ι]

/-- Invariance of `mzLowerConst` under measurable-equivalence transport and positive scaling. -/
theorem mzLowerConst_comp_measEquiv [Nonempty ι] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzLowerConst (fun l ↦ c * w l) (T ∘ x)
        (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) =
      mzLowerConst w x Φ := by
  rw [mzLowerConst_def, mzLowerConst_def]
  exact eigenvalues₀_congr_matrix _ _ (massMatrix_comp_measEquiv T hc w x Φ) _

/-- Invariance of `mzUpperConst` under measurable-equivalence transport and positive scaling. -/
theorem mzUpperConst_comp_measEquiv [Nonempty ι] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzUpperConst (fun l ↦ c * w l) (T ∘ x)
        (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) =
      mzUpperConst w x Φ := by
  rw [mzUpperConst_def, mzUpperConst_def]
  exact eigenvalues₀_congr_matrix _ _ (massMatrix_comp_measEquiv T hc w x Φ) _

/-- Invariance of `mzRelConst` under measurable-equivalence transport and positive scaling. -/
theorem mzRelConst_comp_measEquiv [Nonempty ι] (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzRelConst (fun l ↦ c * w l) (T ∘ x)
        (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a')) =
      mzRelConst w x Φ := by
  rw [mzRelConst_def, mzRelConst_def,
    mzLowerConst_comp_measEquiv T hc w x Φ,
    mzUpperConst_comp_measEquiv T hc w x Φ]

/-- Invariance of `l2CondNumber` under measurable-equivalence transport and positive scaling. -/
theorem l2CondNumber_massMatrix_comp_measEquiv (T : α ≃ᵐ α') {c : ℝ} (hc : 0 < c)
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (massMatrix (fun l ↦ c * w l) (T ∘ x)
        (fun j a' ↦ Real.sqrt c⁻¹ * Φ j (T.symm a'))).l2CondNumber =
      (massMatrix w x Φ).l2CondNumber := by
  rw [massMatrix_comp_measEquiv T hc w x Φ]

end SpectralMeasEquiv

end MeasEquivInvariance

/-! ### 3. Invertible Euclidean Affine Invariance on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanAffine

/-- Invertible Euclidean affine map $y \mapsto A y + b$ on `EuclideanSpace ℝ (Fin d)` as a
measurable equivalence. -/
def affineMeasEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (A.toHomeomorph.trans (Homeomorph.addRight b)).toMeasurableEquiv

theorem affineMeasEquiv_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    affineMeasEquiv A b =
      (A.toHomeomorph.trans (Homeomorph.addRight b)).toMeasurableEquiv := rfl

@[simp, grind =]
theorem affineMeasEquiv_apply {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b y : EuclideanSpace ℝ (Fin d)) :
    affineMeasEquiv A b y = A y + b := rfl

@[simp, grind =]
theorem affineMeasEquiv_symm_apply {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b y : EuclideanSpace ℝ (Fin d)) :
    (affineMeasEquiv A b).symm y = A.symm (y - b) := by
  rw [sub_eq_add_neg]; rfl

/-- The determinant absolute value `|det A|` of a continuous linear equivalence on
`EuclideanSpace ℝ (Fin d)` is strictly positive. -/
theorem abs_det_pos_of_continuousLinearEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| :=
  abs_pos.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

/-- Global Lebesgue pushforward law under `affineMeasEquiv A b`:
`Measure.map (affineMeasEquiv A b) volume = ENNReal.ofReal |(det A)⁻¹| • volume`. -/
theorem map_affineMeasEquiv_volume {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    Measure.map (affineMeasEquiv A b) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal
          |(LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹| •
        volume := by
  have hdet_ne :
      LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hcomp :
      ⇑(affineMeasEquiv A b) =
        (⇑(Homeomorph.addRight b)) ∘
          ⇑(A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
  have hA_meas :
      Measurable ⇑(A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    A.continuous.measurable
  rw [hcomp, ← Measure.map_map (Homeomorph.addRight b).continuous.measurable hA_meas]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    Measure.map_smul _ (Homeomorph.addRight b).continuous.measurable.aemeasurable]
  congr 1
  rw [show (⇑(Homeomorph.addRight b)) = (· + b) from rfl, map_add_right_eq_self volume b]

/-- **Restricted Lebesgue pushforward identity under `affineMeasEquiv A b`** on any subset
`Ω ⊆ EuclideanSpace ℝ (Fin d)`:
`ENNReal.ofReal |det A| • Measure.map (affineMeasEquiv A b) (volume.restrict Ω) =
volume.restrict ((affineMeasEquiv A b) '' Ω)`. -/
theorem smul_map_affineMeasEquiv_restrict_volume {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
        Measure.map (affineMeasEquiv A b) (volume.restrict Ω) =
      volume.restrict ((affineMeasEquiv A b) '' Ω) := by
  set T := affineMeasEquiv A b
  set detA := LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hdet_ne : detA ≠ 0 := (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hrestrict :
      Measure.map T (volume.restrict Ω) = (Measure.map T volume).restrict (T '' Ω) := by
    rw [T.restrict_map volume (T '' Ω), T.injective.preimage_image Ω]
  rw [hrestrict, map_affineMeasEquiv_volume A b, Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg detA), abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), ENNReal.ofReal_one, one_smul]

section AffineMZ

variable {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (b : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  {κ ι : Type*} [Fintype κ]

/-- `IsL2Orthonormal` transfers between `volume.restrict Ω` and
`volume.restrict ((affineMeasEquiv A b) '' Ω)` with Jacobian factor `|det A|`. -/
theorem isL2Orthonormal_comp_affineMeasEquiv {Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ) :
    IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω))
      (fun j y ↦
        Real.sqrt
            |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
          Φ j ((affineMeasEquiv A b).symm y)) := by
  rw [← smul_map_affineMeasEquiv_restrict_volume A b Ω]
  exact isL2Orthonormal_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) hΦ

/-- The cubature mass matrix is invariant under `affineMeasEquiv A b` with weight scaling
`|det A|` and basis rescaling `|det A|⁻¹/²`. -/
theorem massMatrix_comp_affineMeasEquiv (w : κ → ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    massMatrix (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y)) =
      massMatrix w x Φ :=
  massMatrix_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

/-- Invariance of mass-matrix positive definiteness under `affineMeasEquiv A b`. -/
theorem posDef_massMatrix_iff_comp_affineMeasEquiv (w : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    (massMatrix (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y))).PosDef ↔
      (massMatrix w x Φ).PosDef :=
  posDef_massMatrix_iff_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

variable [Fintype ι] [DecidableEq ι]

/-- Invariance of `mzLowerConst` under `affineMeasEquiv A b`. -/
theorem mzLowerConst_comp_affineMeasEquiv [Nonempty ι] (w : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    mzLowerConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y)) =
      mzLowerConst w x Φ :=
  mzLowerConst_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

/-- Invariance of `mzUpperConst` under `affineMeasEquiv A b`. -/
theorem mzUpperConst_comp_affineMeasEquiv [Nonempty ι] (w : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    mzUpperConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y)) =
      mzUpperConst w x Φ :=
  mzUpperConst_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

/-- Invariance of `mzRelConst` under `affineMeasEquiv A b`. -/
theorem mzRelConst_comp_affineMeasEquiv [Nonempty ι] (w : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    mzRelConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y)) =
      mzRelConst w x Φ :=
  mzRelConst_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

/-- Invariance of `l2CondNumber` under `affineMeasEquiv A b`. -/
theorem l2CondNumber_massMatrix_comp_affineMeasEquiv (w : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    (massMatrix (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x)
        (fun j y ↦
          Real.sqrt
              |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
            Φ j ((affineMeasEquiv A b).symm y))).l2CondNumber =
      (massMatrix w x Φ).l2CondNumber :=
  l2CondNumber_massMatrix_comp_measEquiv (affineMeasEquiv A b)
    (abs_det_pos_of_continuousLinearEquiv A) w x Φ

end AffineMZ

section PolySubspaceInvariance

variable {d n : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (b : EuclideanSpace ℝ (Fin d))

/-- **Polynomial subspace invariance under `affineMeasEquiv`**: precomposition with
`(affineMeasEquiv A b).symm` preserves `RadialBasis.euclideanPolySubspace d n`. -/
theorem comp_affineMeasEquiv_symm_mem_euclideanPolySubspace
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace d n) :
    (fun y ↦ p ((affineMeasEquiv A b).symm y)) ∈ RadialBasis.euclideanPolySubspace d n := by
  have hrew : (fun y ↦ p ((affineMeasEquiv A b).symm y)) =
      fun y ↦ p ((A.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) y +
        (-A.symm b)) := by
    ext y
    rw [affineMeasEquiv_symm_apply, map_sub, sub_eq_add_neg]
    rfl
  rw [hrew]
  exact RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp _ _

/-- Equivalence form of `comp_affineMeasEquiv_symm_mem_euclideanPolySubspace`. -/
theorem comp_affineMeasEquiv_symm_mem_euclideanPolySubspace_iff
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    (fun y ↦ p ((affineMeasEquiv A b).symm y)) ∈ RadialBasis.euclideanPolySubspace d n ↔
      p ∈ RadialBasis.euclideanPolySubspace d n := by
  refine ⟨fun h ↦ ?_, comp_affineMeasEquiv_symm_mem_euclideanPolySubspace A b⟩
  have hcomp := RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace h
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) b
  have hrew : (fun x ↦ p ((affineMeasEquiv A b).symm
      ((A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) x + b))) = p := by
    ext x
    change p ((affineMeasEquiv A b).symm (affineMeasEquiv A b x)) = p x
    rw [(affineMeasEquiv A b).symm_apply_apply]
  rwa [hrew] at hcomp

/-- Transporting and rescaling any spanning family of `RadialBasis.euclideanPolySubspace d n`
along `affineMeasEquiv A b` again spans `RadialBasis.euclideanPolySubspace d n`. -/
theorem span_comp_affineMeasEquiv_symm_eq {ι : Type*}
    {Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hspan : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n) :
    Submodule.span ℝ (Set.range fun j y ↦
        Real.sqrt
            |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ *
          Φ j ((affineMeasEquiv A b).symm y)) =
      RadialBasis.euclideanPolySubspace d n := by
  set α : ℝ := Real.sqrt
    |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹
  have hα_pos : 0 < α :=
    Real.sqrt_pos.mpr (inv_pos.mpr (abs_det_pos_of_continuousLinearEquiv A))
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hj : Φ j ∈ RadialBasis.euclideanPolySubspace d n :=
      hspan ▸ Submodule.subset_span ⟨j, rfl⟩
    have hmem := comp_affineMeasEquiv_symm_mem_euclideanPolySubspace A b hj
    simpa [α, Pi.smul_def, smul_eq_mul] using
      (RadialBasis.euclideanPolySubspace d n).smul_mem α hmem
  · have hlift : ∀ u ∈ Submodule.span ℝ (Set.range Φ),
        (fun y ↦ u ((affineMeasEquiv A b).symm y)) ∈
          Submodule.span ℝ (Set.range fun j y ↦ α * Φ j ((affineMeasEquiv A b).symm y)) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        have hgen : (fun y ↦ α * Φ j ((affineMeasEquiv A b).symm y)) ∈
            Submodule.span ℝ (Set.range fun j y ↦ α * Φ j ((affineMeasEquiv A b).symm y)) :=
          Submodule.subset_span ⟨j, rfl⟩
        have hscale := (Submodule.span ℝ
            (Set.range fun j y ↦ α * Φ j ((affineMeasEquiv A b).symm y))).smul_mem α⁻¹ hgen
        have heq : α⁻¹ • (fun y ↦ α * Φ j ((affineMeasEquiv A b).symm y)) =
            fun y ↦ Φ j ((affineMeasEquiv A b).symm y) := by
          ext y
          simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne']
        rwa [heq] at hscale
      | zero => exact Submodule.zero_mem _
      | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
      | smul c u _ hu => exact Submodule.smul_mem _ c hu
    intro q hq
    let p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ q (A x + b)
    have hp_poly : p ∈ RadialBasis.euclideanPolySubspace d n :=
      RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hq _ b
    rw [← hspan] at hp_poly
    have hq_mem := hlift p hp_poly
    have hq_eq : (fun y ↦ p ((affineMeasEquiv A b).symm y)) = q := by
      ext y
      simp only [p, ← affineMeasEquiv_apply A b, (affineMeasEquiv A b).apply_symm_apply]
    rwa [hq_eq] at hq_mem

end PolySubspaceInvariance

section AffinePolyComparison

variable {d n : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (b : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  {κ ι ι' : Type*} [Fintype κ]
  (w : κ → ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
  {Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {Ψ : ι' → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Full affine + basis invariance of mass-matrix positive definiteness on
$\Pi_n(\mathbb{R}^d)$**. -/
theorem posDef_massMatrix_iff_of_affineMeasEquiv_poly [Finite ι] [Nonempty ι]
    [Finite ι'] [Nonempty ι']
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    (massMatrix (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x) Ψ).PosDef ↔
      (massMatrix w x Φ).PosDef := by
  have hΦ'_orth := isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ
  have hΦ'_span := span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  rw [← posDef_massMatrix_iff_of_span_eq _ _ hΦ'_orth hΨ (hΦ'_span.trans hΨ_span.symm)]
  exact posDef_massMatrix_iff_comp_affineMeasEquiv A b w x Φ

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **Full affine + basis invariance of `l2CondNumber` on $\Pi_n(\mathbb{R}^d)$**. -/
theorem l2CondNumber_massMatrix_eq_of_affineMeasEquiv_poly
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    (massMatrix (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x) Ψ).l2CondNumber =
      (massMatrix w x Φ).l2CondNumber := by
  have hΦ'_orth := isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ
  have hΦ'_span := span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  rw [← l2CondNumber_massMatrix_eq_of_span_eq _ _ hΦ'_orth hΨ (hΦ'_span.trans hΨ_span.symm)]
  exact l2CondNumber_massMatrix_comp_affineMeasEquiv A b w x Φ

variable [Nonempty ι] [Nonempty ι']

/-- **Full affine + basis invariance of `mzLowerConst` on $\Pi_n(\mathbb{R}^d)$**: any
$L^2(\Omega)$-orthonormal basis `Φ` of `euclideanPolySubspace d n` and any
$L^2(T(\Omega))$-orthonormal basis `Ψ` of `euclideanPolySubspace d n` share the same optimal
lower weak MZ constant under the affinely transported rule `(fun l ↦ |det A| * w l, T ∘ x)`. -/
theorem mzLowerConst_eq_of_affineMeasEquiv_poly
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    mzLowerConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x) Ψ =
      mzLowerConst w x Φ := by
  have hΦ'_orth := isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ
  have hΦ'_span := span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  rw [← mzLowerConst_eq_of_span_eq _ _ hΦ'_orth hΨ (hΦ'_span.trans hΨ_span.symm)]
  exact mzLowerConst_comp_affineMeasEquiv A b w x Φ

/-- **Full affine + basis invariance of `mzUpperConst` on $\Pi_n(\mathbb{R}^d)$**. -/
theorem mzUpperConst_eq_of_affineMeasEquiv_poly
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    mzUpperConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x) Ψ =
      mzUpperConst w x Φ := by
  have hΦ'_orth := isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ
  have hΦ'_span := span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  rw [← mzUpperConst_eq_of_span_eq _ _ hΦ'_orth hΨ (hΦ'_span.trans hΨ_span.symm)]
  exact mzUpperConst_comp_affineMeasEquiv A b w x Φ

/-- **Full affine + basis invariance of `mzRelConst` on $\Pi_n(\mathbb{R}^d)$**. -/
theorem mzRelConst_eq_of_affineMeasEquiv_poly
    (hΦ : IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : IsL2Orthonormal (volume.restrict ((affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    mzRelConst (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        ((affineMeasEquiv A b) ∘ x) Ψ =
      mzRelConst w x Φ := by
  have hΦ'_orth := isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ
  have hΦ'_span := span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  rw [← mzRelConst_eq_of_span_eq _ _ hΦ'_orth hΨ (hΦ'_span.trans hΨ_span.symm)]
  exact mzRelConst_comp_affineMeasEquiv A b w x Φ

end AffinePolyComparison

end EuclideanAffine

/-! ### 4. Explicit 1D Affine Interval Transfer and Non-Vacuity Witnesses -/

section IntervalTransfer

/-- Invertible 1D affine map $y \mapsto s\,y + t$ ($s \ne 0$) on $\mathbb{R}$ as a measurable
equivalence. -/
noncomputable def realAffineMeasEquiv (s : ℝ) (hs : s ≠ 0) (t : ℝ) : ℝ ≃ᵐ ℝ :=
  ((Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addRight t)).toMeasurableEquiv

theorem realAffineMeasEquiv_def (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    realAffineMeasEquiv s hs t =
      ((Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addRight t)).toMeasurableEquiv := rfl

@[simp, grind =]
theorem realAffineMeasEquiv_apply (s : ℝ) (hs : s ≠ 0) (t y : ℝ) :
    realAffineMeasEquiv s hs t y = s * y + t := rfl

@[simp, grind =]
theorem realAffineMeasEquiv_symm_apply (s : ℝ) (hs : s ≠ 0) (t z : ℝ) :
    (realAffineMeasEquiv s hs t).symm z = s⁻¹ * (z - t) := by
  rw [sub_eq_add_neg]; rfl

/-- Restricted Lebesgue pushforward law on $\mathbb{R}$ under `realAffineMeasEquiv s hs t`:
`ENNReal.ofReal |s| • Measure.map (realAffineMeasEquiv s hs t) (volume.restrict Ω) =
volume.restrict ((realAffineMeasEquiv s hs t) '' Ω)`. -/
theorem smul_map_realAffineMeasEquiv_restrict_volume (s : ℝ) (hs : s ≠ 0) (t : ℝ)
    (Ω : Set ℝ) :
    ENNReal.ofReal |s| • Measure.map (realAffineMeasEquiv s hs t) (volume.restrict Ω) =
      volume.restrict ((realAffineMeasEquiv s hs t) '' Ω) := by
  set T := realAffineMeasEquiv s hs t
  have hrestrict :
      Measure.map T (volume.restrict Ω) = (Measure.map T volume).restrict (T '' Ω) := by
    rw [T.restrict_map volume (T '' Ω), T.injective.preimage_image Ω]
  have hmap : Measure.map T (volume : Measure ℝ) = ENNReal.ofReal |s⁻¹| • volume := by
    have hcomp : ⇑T = (⇑(Homeomorph.addRight t)) ∘ (fun y : ℝ ↦ s • y) := rfl
    rw [hcomp, ← Measure.map_map (Homeomorph.addRight t).continuous.measurable
      (measurable_const_smul s), Measure.map_addHaar_smul volume hs,
      Module.finrank_self ℝ, pow_one,
      Measure.map_smul _ (Homeomorph.addRight t).continuous.measurable.aemeasurable,
      show (⇑(Homeomorph.addRight t)) = (· + t) from rfl,
      map_add_right_eq_self volume t]
  rw [hrestrict, hmap, Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg s), abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hs), ENNReal.ofReal_one, one_smul]

/-- Canonical affine measurable equivalence transferring `[-1, 1]` onto `[a, b]` (`a < b`) via
$y \mapsto \frac{b - a}{2} y + \frac{a + b}{2}$. -/
noncomputable def intervalAffineMeasEquiv {a b : ℝ} (hab : a < b) : ℝ ≃ᵐ ℝ :=
  realAffineMeasEquiv ((b - a) / 2) (by linarith) ((a + b) / 2)

theorem intervalAffineMeasEquiv_def {a b : ℝ} (hab : a < b) :
    intervalAffineMeasEquiv hab =
      realAffineMeasEquiv ((b - a) / 2) (by linarith) ((a + b) / 2) := rfl

@[simp, grind =]
theorem intervalAffineMeasEquiv_apply {a b : ℝ} (hab : a < b) (y : ℝ) :
    intervalAffineMeasEquiv hab y = ((b - a) / 2) * y + (a + b) / 2 := rfl

@[simp, grind =]
theorem intervalAffineMeasEquiv_symm_apply {a b : ℝ} (hab : a < b) (z : ℝ) :
    (intervalAffineMeasEquiv hab).symm z = ((b - a) / 2)⁻¹ * (z - (a + b) / 2) := by
  simp [intervalAffineMeasEquiv]

/-- The affine map `intervalAffineMeasEquiv hab` maps `Set.Icc (-1) 1` bijectively onto
`Set.Icc a b`. -/
@[simp, grind =]
theorem intervalAffineMeasEquiv_image_Icc {a b : ℝ} (hab : a < b) :
    (intervalAffineMeasEquiv hab) '' Set.Icc (-1 : ℝ) 1 = Set.Icc a b := by
  ext z
  simp only [Set.mem_image, Set.mem_Icc, intervalAffineMeasEquiv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨hz1, hz2⟩
    refine ⟨((b - a) / 2)⁻¹ * (z - (a + b) / 2), ⟨?_, ?_⟩, ?_⟩
    · have hden : 0 < (b - a) / 2 := by linarith
      rw [le_inv_mul_iff₀ hden]; linarith
    · have hden : 0 < (b - a) / 2 := by linarith
      rw [inv_mul_le_iff₀ hden]; linarith
    · have hne : (b - a) / 2 ≠ 0 := by linarith
      field_simp [hne]; ring

/-- Restricted Lebesgue pushforward law from `[-1, 1]` to `[a, b]` (`a < b`). -/
theorem smul_map_intervalAffineMeasEquiv_restrict_volume {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal ((b - a) / 2) •
        Measure.map (intervalAffineMeasEquiv hab) (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      volume.restrict (Set.Icc a b) := by
  have hpos : 0 < (b - a) / 2 := by linarith
  have h1 : ENNReal.ofReal |(b - a) / 2| •
      Measure.map (intervalAffineMeasEquiv hab) (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
    volume.restrict ((intervalAffineMeasEquiv hab) '' Set.Icc (-1 : ℝ) 1) :=
    smul_map_realAffineMeasEquiv_restrict_volume ((b - a) / 2) hpos.ne' ((a + b) / 2)
      (Set.Icc (-1 : ℝ) 1)
  rwa [abs_of_pos hpos, intervalAffineMeasEquiv_image_Icc hab] at h1

section IntervalMZ

variable {a b : ℝ} (hab : a < b) {κ ι : Type*} [Fintype κ]

/-- $L^2([-1, 1])$-orthonormality transfers to $L^2([a, b])$-orthonormality under
`intervalAffineMeasEquiv hab` with scaling factor `((b - a) / 2)⁻¹/²`. -/
theorem isL2Orthonormal_comp_intervalAffineMeasEquiv {Φ : ι → ℝ → ℝ}
    (hΦ : IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) Φ) :
    IsL2Orthonormal (volume.restrict (Set.Icc a b))
      (fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z)) := by
  rw [← smul_map_intervalAffineMeasEquiv_restrict_volume hab]
  exact isL2Orthonormal_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) hΦ

/-- Mass matrix invariance under the 1D affine transfer from `[-1, 1]` to `[a, b]`. -/
theorem massMatrix_comp_intervalAffineMeasEquiv (w : κ → ℝ) (x : κ → ℝ) (Φ : ι → ℝ → ℝ) :
    massMatrix (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z)) =
      massMatrix w x Φ :=
  massMatrix_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

/-- Invariance of mass-matrix positive definiteness under the 1D affine transfer from `[-1, 1]`
to `[a, b]`. -/
theorem posDef_massMatrix_iff_comp_intervalAffineMeasEquiv (w : κ → ℝ) (x : κ → ℝ)
    (Φ : ι → ℝ → ℝ) :
    (massMatrix (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦
          Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z))).PosDef ↔
      (massMatrix w x Φ).PosDef :=
  posDef_massMatrix_iff_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

variable [Fintype ι] [DecidableEq ι]

/-- Invariance of `mzLowerConst` under the 1D affine transfer from `[-1, 1]` to `[a, b]`. -/
theorem mzLowerConst_comp_intervalAffineMeasEquiv [Nonempty ι] (w : κ → ℝ) (x : κ → ℝ)
    (Φ : ι → ℝ → ℝ) :
    mzLowerConst (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z)) =
      mzLowerConst w x Φ :=
  mzLowerConst_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

/-- Invariance of `mzUpperConst` under the 1D affine transfer from `[-1, 1]` to `[a, b]`. -/
theorem mzUpperConst_comp_intervalAffineMeasEquiv [Nonempty ι] (w : κ → ℝ) (x : κ → ℝ)
    (Φ : ι → ℝ → ℝ) :
    mzUpperConst (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z)) =
      mzUpperConst w x Φ :=
  mzUpperConst_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

/-- Invariance of `mzRelConst` under the 1D affine transfer from `[-1, 1]` to `[a, b]`. -/
theorem mzRelConst_comp_intervalAffineMeasEquiv [Nonempty ι] (w : κ → ℝ) (x : κ → ℝ)
    (Φ : ι → ℝ → ℝ) :
    mzRelConst (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z)) =
      mzRelConst w x Φ :=
  mzRelConst_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

/-- Invariance of `l2CondNumber` under the 1D affine transfer from `[-1, 1]` to `[a, b]`. -/
theorem l2CondNumber_massMatrix_comp_intervalAffineMeasEquiv (w : κ → ℝ) (x : κ → ℝ)
    (Φ : ι → ℝ → ℝ) :
    (massMatrix (fun l ↦ ((b - a) / 2) * w l) ((intervalAffineMeasEquiv hab) ∘ x)
        (fun j z ↦
          Real.sqrt ((b - a) / 2)⁻¹ * Φ j ((intervalAffineMeasEquiv hab).symm z))).l2CondNumber =
      (massMatrix w x Φ).l2CondNumber :=
  l2CondNumber_massMatrix_comp_measEquiv (intervalAffineMeasEquiv hab) (by linarith) w x Φ

end IntervalMZ

end IntervalTransfer

section Witnesses

private noncomputable def legendreOneBasis : Fin 2 → ℝ → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 2
  | 1 => fun y ↦ Real.sqrt (3 / 2) * y

private lemma legendreOneBasis_isL2Orthonormal :
    IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) legendreOneBasis := by
  refine IsL2Orthonormal.of_ite (fun i j ↦ ?_) (fun i j ↦ ?_)
  · refine (Continuous.continuousOn ?_).integrableOn_Icc
    fin_cases i <;> fin_cases j <;> dsimp [legendreOneBasis] <;> fun_prop
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    fin_cases i <;> fin_cases j <;> dsimp [legendreOneBasis]
    · have hconst : (fun _ : ℝ ↦ (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) = fun _ ↦ (1 / 2 : ℝ) := by
        ext y
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [div_mul_div_comm, one_mul, ← sq, h2]
      rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; norm_num
    · have hmul : (fun y : ℝ ↦ (1 / Real.sqrt 2) * (Real.sqrt (3 / 2) * y)) =
          fun y ↦ ((1 / Real.sqrt 2) * Real.sqrt (3 / 2)) * y := by ext y; ring
      rw [hmul, intervalIntegral.integral_const_mul, integral_id]; norm_num
    · have hmul : (fun y : ℝ ↦ (Real.sqrt (3 / 2) * y) * (1 / Real.sqrt 2)) =
          fun y ↦ (Real.sqrt (3 / 2) * (1 / Real.sqrt 2)) * y := by ext y; ring
      rw [hmul, intervalIntegral.integral_const_mul, integral_id]; norm_num
    · have hmul : (fun y : ℝ ↦ (Real.sqrt (3 / 2) * y) * (Real.sqrt (3 / 2) * y)) =
          fun y ↦ (3 / 2 : ℝ) * y ^ 2 := by
        ext y
        calc (Real.sqrt (3 / 2) * y) * (Real.sqrt (3 / 2) * y)
            = (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * y ^ 2 := by ring
          _ = (3 / 2 : ℝ) * y ^ 2 := by rw [Real.mul_self_sqrt (by norm_num)]
      rw [hmul, intervalIntegral.integral_const_mul, integral_pow]; norm_num

private lemma quadInner_diag_one_three_bounds {α κ : Type*} [Fintype κ] [MeasurableSpace α]
    {μ : Measure α} {w : κ → ℝ} {x : κ → α} {Φ : Fin 2 → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (hM : massMatrix w x Φ = Matrix.diagonal ![1, 3]) :
    mzLowerConst w x Φ = 1 ∧ mzUpperConst w x Φ = 3 ∧ mzRelConst w x Φ = 2 ∧
      (massMatrix w x Φ).PosDef ∧ (massMatrix w x Φ).l2CondNumber = 3 := by
  have hbounds : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) 1 3 := by
    intro p hp
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, rfl⟩ := hp
    have hp_eq : (∑ i : Fin 2, c i • Φ i) = fun a ↦ ∑ i : Fin 2, c i * Φ i a := by
      ext a; simp [Finset.sum_apply, smul_eq_mul]
    rw [hp_eq]
    have hI : ∫ a, (∑ i : Fin 2, c i * Φ i a) ^ 2 ∂μ = c 0 ^ 2 + c 1 ^ 2 := by
      rw [integral_sq_sum_smul hΦ c, dotProduct, Fin.sum_univ_two]; ring
    have hQ : quadInner w x (fun a ↦ ∑ i : Fin 2, c i * Φ i a)
        (fun a ↦ ∑ i : Fin 2, c i * Φ i a) = c 0 ^ 2 + 3 * c 1 ^ 2 := by
      rw [quadInner_sum_smul_self, hM, dotProduct]
      simp [Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
    refine ⟨integrable_sq_sum_smul hΦ c, ?_, ?_⟩
    · rw [hI, hQ]; nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    · rw [hI, hQ]; nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  obtain ⟨hle1, hle3⟩ := (hasWeakMZBounds_span_iff hΦ).mp hbounds
  have hopt : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
      (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
    (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have h0_mem : Φ 0 ∈ Submodule.span ℝ (Set.range Φ) := Submodule.subset_span ⟨0, rfl⟩
  have h1_mem : Φ 1 ∈ Submodule.span ℝ (Set.range Φ) := Submodule.subset_span ⟨1, rfl⟩
  have h0_quad : quadInner w x (Φ 0) (Φ 0) = 1 := by
    simpa [massMatrix_apply] using congrFun (congrFun hM 0) 0
  have h1_quad : quadInner w x (Φ 1) (Φ 1) = 3 := by
    simpa [massMatrix_apply] using congrFun (congrFun hM 1) 1
  have hlow1 : mzLowerConst w x Φ = 1 := by
    have h := hopt.lower_le h0_mem
    rw [hΦ.integral_sq_self 0, h0_quad, mul_one] at h
    exact le_antisymm h hle1
  have hup3 : mzUpperConst w x Φ = 3 := by
    have h := hopt.le_upper h1_mem
    rw [hΦ.integral_sq_self 1, h1_quad, mul_one] at h
    exact le_antisymm hle3 h
  have hrel2 : mzRelConst w x Φ = 2 := by
    rw [mzRelConst_def, hlow1, hup3]; norm_num
  have hpd : (massMatrix w x Φ).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos w x Φ).mpr (by rw [hlow1]; norm_num)
  have hcond3 : (massMatrix w x Φ).l2CondNumber = 3 := by
    rw [l2CondNumber_massMatrix_eq_div w x Φ (by rw [hlow1]; norm_num), hlow1, hup3]; norm_num
  exact ⟨hlow1, hup3, hrel2, hpd, hcond3⟩

private lemma massMatrix_trapezoidal_legendre_diag {α : Type*} (coord : α → ℝ)
    (x : Fin 2 → α) (hx0 : coord (x 0) = -1) (hx1 : coord (x 1) = 1) :
    massMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) x (fun k y ↦ legendreOneBasis k (coord y)) =
      Matrix.diagonal ![1, 3] := by
  ext i j
  rw [massMatrix_apply, quadInner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp [legendreOneBasis] <;> (try rw [hx0]) <;> (try rw [hx1])
  · simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv : 1 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        1 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) =
        2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by ring
    rw [hinv, h2]; norm_num
  · simp only [Fin.isValue, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    ring
  · simp only [Fin.isValue, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    ring
  · simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h32 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    have hsum : 1 * (Real.sqrt (3 / 2) * -1) * (Real.sqrt (3 / 2) * -1) +
        1 * (Real.sqrt (3 / 2) * 1) * (Real.sqrt (3 / 2) * 1) =
        2 * (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) := by ring
    rw [hsum, h32]; norm_num

/-- **Concrete 1D affine transfer witness (`[-1, 1] → [0, 1]` via `y ↦ (1 / 2) * y + 1 / 2`)**:
transfers the 2-point trapezoidal rule `(w, x) = ((1, 1), (-1, 1))` and normalized degree-1
Legendre basis `{1 / √2, √(3 / 2) * y}` on `[-1, 1]` to `((1/2, 1/2), (0, 1))` and
`{1, √3 * (2z - 1)}` on `[0, 1]`, preserving `mzLowerConst = 1`, `mzUpperConst = 3`,
`mzRelConst = 2`, positive definiteness, and `l2CondNumber = 3`. -/
theorem weakMZ_intervalAffine_negOne_one_to_zero_one_witness :
    let T := intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1)
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let x : Fin 2 → ℝ := fun l ↦ if l = 0 then -1 else 1
    let Φ : Fin 2 → ℝ → ℝ := fun k y ↦ if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y
    let w' : Fin 2 → ℝ := fun l ↦ (1 / 2 : ℝ) * w l
    let x' : Fin 2 → ℝ := T ∘ x
    let Φ' : Fin 2 → ℝ → ℝ := fun k z ↦ Real.sqrt (1 / 2 : ℝ)⁻¹ * Φ k (T.symm z)
    (∀ y : ℝ, T y = (1 / 2 : ℝ) * y + 1 / 2) ∧
      T '' Set.Icc (-1 : ℝ) 1 = Set.Icc (0 : ℝ) 1 ∧
      IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) Φ ∧
      IsL2Orthonormal (volume.restrict (Set.Icc (0 : ℝ) 1)) Φ' ∧
      massMatrix w' x' Φ' = massMatrix w x Φ ∧
      mzLowerConst w' x' Φ' = mzLowerConst w x Φ ∧ mzLowerConst w x Φ = 1 ∧
      mzUpperConst w' x' Φ' = mzUpperConst w x Φ ∧ mzUpperConst w x Φ = 3 ∧
      mzRelConst w' x' Φ' = mzRelConst w x Φ ∧ mzRelConst w x Φ = 2 ∧
      (massMatrix w' x' Φ').PosDef ∧ (massMatrix w x Φ).PosDef ∧
      (massMatrix w' x' Φ').l2CondNumber = (massMatrix w x Φ).l2CondNumber ∧
      (massMatrix w x Φ).l2CondNumber = 3 := by
  dsimp only
  let T := intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1)
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun l ↦ if l = 0 then -1 else 1
  let Φ : Fin 2 → ℝ → ℝ := fun k y ↦ if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y
  let w' : Fin 2 → ℝ := fun l ↦ (1 / 2 : ℝ) * w l
  let x' : Fin 2 → ℝ := T ∘ x
  let Φ' : Fin 2 → ℝ → ℝ := fun k z ↦ Real.sqrt (1 / 2 : ℝ)⁻¹ * Φ k (T.symm z)
  have hT_formula : ∀ y : ℝ, T y = (1 / 2 : ℝ) * y + 1 / 2 := fun y ↦ by
    simp [T, intervalAffineMeasEquiv_apply]
  have hT_img : T '' Set.Icc (-1 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
    intervalAffineMeasEquiv_image_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hΦ_eq : Φ = legendreOneBasis := by ext k y; fin_cases k <;> rfl
  have hΦ_orth : IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) Φ :=
    hΦ_eq ▸ legendreOneBasis_isL2Orthonormal
  have hhalf : ((1 - 0 : ℝ) / 2) = 1 / 2 := by norm_num
  have hΦ'_orth : IsL2Orthonormal (volume.restrict (Set.Icc (0 : ℝ) 1)) Φ' := by
    simpa [T, Φ', hhalf] using
      isL2Orthonormal_comp_intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1) hΦ_orth
  have hM_diag : massMatrix w x Φ = Matrix.diagonal ![1, 3] := by
    rw [hΦ_eq]
    exact massMatrix_trapezoidal_legendre_diag id x (by simp [x]) (by simp [x])
  obtain ⟨hlow1, hup3, hrel2, hpd, hcond3⟩ := quadInner_diag_one_three_bounds hΦ_orth hM_diag
  have hM_eq : massMatrix w' x' Φ' = massMatrix w x Φ := by
    simpa [T, w', x', Φ', hhalf] using
      massMatrix_comp_intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1) w x Φ
  have hlow_eq : mzLowerConst w' x' Φ' = mzLowerConst w x Φ := by
    simpa [T, w', x', Φ', hhalf] using
      mzLowerConst_comp_intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1) w x Φ
  have hup_eq : mzUpperConst w' x' Φ' = mzUpperConst w x Φ := by
    simpa [T, w', x', Φ', hhalf] using
      mzUpperConst_comp_intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1) w x Φ
  have hrel_eq : mzRelConst w' x' Φ' = mzRelConst w x Φ := by
    simpa [T, w', x', Φ', hhalf] using
      mzRelConst_comp_intervalAffineMeasEquiv (zero_lt_one : (0 : ℝ) < 1) w x Φ
  have hpd' : (massMatrix w' x' Φ').PosDef := by rwa [hM_eq]
  have hcond_eq : (massMatrix w' x' Φ').l2CondNumber = (massMatrix w x Φ).l2CondNumber := by
    rw [hM_eq]
  exact ⟨hT_formula, hT_img, hΦ_orth, hΦ'_orth, hM_eq, hlow_eq, hlow1, hup_eq, hup3, hrel_eq,
    hrel2, hpd', hpd, hcond_eq, hcond3⟩

private noncomputable def finOneCoordMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ)

private lemma measurePreserving_finOneCoordMeasEquiv :
    MeasurePreserving finOneCoordMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma span_legendreOne_eucl_eq :
    Submodule.span ℝ (Set.range fun k (y : EuclideanSpace ℝ (Fin 1)) ↦ legendreOneBasis k (y 0)) =
      RadialBasis.euclideanPolySubspace 1 1 := by
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k y ↦ legendreOneBasis k (y 0)
  have h1_mem : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) ∈
      Submodule.span ℝ (Set.range Φ) := by
    have hsm : (Real.sqrt 2) • Φ 0 = fun _ ↦ (1 : ℝ) := by
      ext y; simp [Φ, legendreOneBasis]
    exact hsm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hy_mem : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∈ Submodule.span ℝ (Set.range Φ) := by
    have hsm : (Real.sqrt (3 / 2))⁻¹ • Φ 1 = fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := by
      ext y; simp [Φ, legendreOneBasis, ← mul_assoc]
    exact hsm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · simpa [Φ, legendreOneBasis] using
        RadialBasis.const_mem_euclideanPolySubspace 1 1 (1 / Real.sqrt 2)
    · have hcoord_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
          RadialBasis.euclideanMonomial 1 (Pi.single 0 1) := by
        ext y; simp [RadialBasis.euclideanMonomial_single_one]
      have hcoord : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∈
          RadialBasis.euclideanPolySubspace 1 1 := by
        rw [hcoord_eq]
        exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
      simpa [Φ, legendreOneBasis, Pi.smul_def, smul_eq_mul] using
        (RadialBasis.euclideanPolySubspace 1 1).smul_mem (Real.sqrt (3 / 2)) hcoord
  · rintro _ ⟨α, rfl⟩
    dsimp only
    have hle : α.val 0 ≤ 1 := by simpa using α.property
    have hmono : RadialBasis.euclideanMonomial 1 α.val = fun y ↦ (y 0) ^ (α.val 0) := by
      ext y; simp [RadialBasis.euclideanMonomial_def]
    rw [hmono]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simpa [h0] using h1_mem
    · simpa [h1] using hy_mem

/-- **Concrete `EuclideanSpace ℝ (Fin 1)` affine and basis witness on $\Pi_1(\mathbb{R})$**:
under $T(y) = \frac{1}{2} y + \frac{1}{2}$, comparing the degree-1 Legendre basis on $[-1, 1]$
against a `(3/5, 4/5)` orthogonal rotation `Ψ` of the transferred basis on `[0, 1]` changes the
mass matrix from diagonal `diag(1, 3)` to dense `massMatrix w' x' Ψ` (nonzero off-diagonal
`24/25`), while preserving `mzLowerConst = 1`, `mzUpperConst = 3`, `mzRelConst = 2`, positive
definiteness, and `l2CondNumber = 3`. -/
theorem weakMZ_euclideanPoly_finOne_affine_witness :
    let A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun y ↦ (1 / 2 : ℝ) • y
        invFun := fun y ↦ (2 : ℝ) • y
        left_inv := fun y ↦ by ext i; simp
        right_inv := fun y ↦ by ext i; simp
        map_add' := fun u v ↦ smul_add (1 / 2 : ℝ) u v
        map_smul' := fun r u ↦ smul_comm (1 / 2 : ℝ) r u
        continuous_toFun := continuous_const_smul (1 / 2 : ℝ)
        continuous_invFun := continuous_const_smul (2 : ℝ) }
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 2
    let T := affineMeasEquiv A b
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun l ↦ WithLp.toLp 2 fun _ ↦ if l = 0 then -1 else 1
    let Φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k y ↦ if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y 0
    let Φ' : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k z ↦ Real.sqrt (1 / 2 : ℝ)⁻¹ * Φ k (T.symm z)
    let Ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k z ↦ if k = 0 then (3 / 5 : ℝ) * Φ' 0 z + (4 / 5 : ℝ) * Φ' 1 z
        else -(4 / 5 : ℝ) * Φ' 0 z + (3 / 5 : ℝ) * Φ' 1 z
    let w' : Fin 2 → ℝ :=
      fun l ↦ |LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))| * w l
    let x' : Fin 2 → EuclideanSpace ℝ (Fin 1) := T ∘ x
    IsL2Orthonormal (volume.restrict Ω) Φ ∧
      IsL2Orthonormal (volume.restrict (T '' Ω)) Ψ ∧
      massMatrix w' x' Ψ 0 1 = 24 / 25 ∧
      mzLowerConst w' x' Ψ = mzLowerConst w x Φ ∧ mzLowerConst w x Φ = 1 ∧
      mzUpperConst w' x' Ψ = mzUpperConst w x Φ ∧ mzUpperConst w x Φ = 3 ∧
      mzRelConst w' x' Ψ = mzRelConst w x Φ ∧ mzRelConst w x Φ = 2 ∧
      ((massMatrix w' x' Ψ).PosDef ↔ (massMatrix w x Φ).PosDef) ∧
      (massMatrix w' x' Ψ).l2CondNumber = (massMatrix w x Φ).l2CondNumber ∧
      (massMatrix w x Φ).l2CondNumber = 3 := by
  dsimp only
  let A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun y ↦ (1 / 2 : ℝ) • y
      invFun := fun y ↦ (2 : ℝ) • y
      left_inv := fun y ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun u v ↦ smul_add (1 / 2 : ℝ) u v
      map_smul' := fun r u ↦ smul_comm (1 / 2 : ℝ) r u
      continuous_toFun := continuous_const_smul (1 / 2 : ℝ)
      continuous_invFun := continuous_const_smul (2 : ℝ) }
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 2
  set T := affineMeasEquiv A b
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun l ↦ WithLp.toLp 2 fun _ ↦ if l = 0 then -1 else 1
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k y ↦ if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y 0
  let Φ' : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k z ↦ Real.sqrt (1 / 2 : ℝ)⁻¹ * Φ k (T.symm z)
  let Ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k z ↦ if k = 0 then (3 / 5 : ℝ) * Φ' 0 z + (4 / 5 : ℝ) * Φ' 1 z
      else -(4 / 5 : ℝ) * Φ' 0 z + (3 / 5 : ℝ) * Φ' 1 z
  have hdetA : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      1 / 2 := by
    have hlin : (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (1 / 2 : ℝ) • LinearMap.id := by
      ext y i; simp [A, smul_eq_mul]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one]
  have habs_det :
      |LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))| = 1 / 2 := by
    rw [hdetA]; norm_num
  have hΦ_eq : Φ = fun k y ↦ legendreOneBasis k (y 0) := by
    ext k y; fin_cases k <;> rfl
  have hmeas_eq : Measure.map finOneCoordMeasEquiv.symm (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      volume.restrict Ω := by
    have hpre : finOneCoordMeasEquiv.symm ⁻¹' Ω = Set.Icc (-1 : ℝ) 1 := rfl
    rw [← hpre, ← finOneCoordMeasEquiv.symm.restrict_map volume Ω,
      measurePreserving_finOneCoordMeasEquiv.symm.map_eq]
  have hΦ_orth : IsL2Orthonormal (volume.restrict Ω) Φ := by
    have h1 := isL2Orthonormal_comp_measEquiv finOneCoordMeasEquiv.symm one_pos
      legendreOneBasis_isL2Orthonormal
    simp only [inv_one, Real.sqrt_one, one_mul, ENNReal.ofReal_one, one_smul,
      MeasurableEquiv.symm_symm] at h1
    rw [hmeas_eq] at h1
    have h1_eq : (fun j a ↦ legendreOneBasis j (finOneCoordMeasEquiv a)) = Φ := by
      ext j a; rw [hΦ_eq]; rfl
    rwa [h1_eq] at h1
  have hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace 1 1 := by
    rw [hΦ_eq]; exact span_legendreOne_eucl_eq
  have hΦ'_orth : IsL2Orthonormal (volume.restrict (T '' Ω)) Φ' := by
    simpa [T, Φ', habs_det] using isL2Orthonormal_comp_affineMeasEquiv A b Ω hΦ_orth
  have hΦ'_span : Submodule.span ℝ (Set.range Φ') = RadialBasis.euclideanPolySubspace 1 1 := by
    simpa [T, Φ', habs_det] using span_comp_affineMeasEquiv_symm_eq A b hΦ_span
  have hΨ_orth : IsL2Orthonormal (volume.restrict (T '' Ω)) Ψ := by
    refine IsL2Orthonormal.of_ite (fun i j ↦ ?_) (fun i j ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp [Ψ]
      · refine (((hΦ'_orth.integrable_mul 0 0).const_mul (9 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 0 1).const_mul (12 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 1 0).const_mul (12 / 25 : ℝ)).add
          ((hΦ'_orth.integrable_mul 1 1).const_mul (16 / 25 : ℝ))))).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp [Pi.add_apply]; ring)
      · refine (((hΦ'_orth.integrable_mul 0 0).const_mul (-12 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 0 1).const_mul (9 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 1 0).const_mul (-16 / 25 : ℝ)).add
          ((hΦ'_orth.integrable_mul 1 1).const_mul (12 / 25 : ℝ))))).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp [Pi.add_apply]; ring)
      · refine (((hΦ'_orth.integrable_mul 0 0).const_mul (-12 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 0 1).const_mul (-16 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 1 0).const_mul (9 / 25 : ℝ)).add
          ((hΦ'_orth.integrable_mul 1 1).const_mul (12 / 25 : ℝ))))).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp [Pi.add_apply]; ring)
      · refine (((hΦ'_orth.integrable_mul 0 0).const_mul (16 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 0 1).const_mul (-12 / 25 : ℝ)).add
          (((hΦ'_orth.integrable_mul 1 0).const_mul (-12 / 25 : ℝ)).add
          ((hΦ'_orth.integrable_mul 1 1).const_mul (9 / 25 : ℝ))))).congr
          (Filter.Eventually.of_forall fun z ↦ by dsimp [Pi.add_apply]; ring)
    · have hint_cross (a₀ a₁ b₀ b₁ : ℝ) :
          ∫ z, (a₀ * Φ' 0 z + a₁ * Φ' 1 z) * (b₀ * Φ' 0 z + b₁ * Φ' 1 z)
              ∂volume.restrict (T '' Ω) = a₀ * b₀ + a₁ * b₁ := by
        have h := integral_sum_smul_mul_sum_smul hΦ'_orth ![a₀, a₁] ![b₀, b₁]
        simpa [Fin.sum_univ_two, dotProduct] using h
      fin_cases i <;> fin_cases j <;> dsimp [Ψ]
      · rw [hint_cross]; norm_num
      · rw [hint_cross]; norm_num
      · rw [hint_cross]; norm_num
      · rw [hint_cross]; norm_num
  have hΨ0 : Ψ 0 = (3 / 5 : ℝ) • Φ' 0 + (4 / 5 : ℝ) • Φ' 1 := by ext z; simp [Ψ]
  have hΨ1 : Ψ 1 = (-(4 / 5 : ℝ)) • Φ' 0 + (3 / 5 : ℝ) • Φ' 1 := by ext z; simp [Ψ]
  have hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace 1 1 := by
    rw [← hΦ'_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      have h0' : Φ' 0 ∈ Submodule.span ℝ (Set.range Φ') := Submodule.subset_span ⟨0, rfl⟩
      have h1' : Φ' 1 ∈ Submodule.span ℝ (Set.range Φ') := Submodule.subset_span ⟨1, rfl⟩
      fin_cases k
      · exact hΨ0 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h0') (Submodule.smul_mem _ _ h1')
      · exact hΨ1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h0') (Submodule.smul_mem _ _ h1')
    · rintro _ ⟨k, rfl⟩
      have h0 : Ψ 0 ∈ Submodule.span ℝ (Set.range Ψ) := Submodule.subset_span ⟨0, rfl⟩
      have h1 : Ψ 1 ∈ Submodule.span ℝ (Set.range Ψ) := Submodule.subset_span ⟨1, rfl⟩
      fin_cases k
      · have hid : (3 / 5 : ℝ) • Ψ 0 + (-(4 / 5 : ℝ)) • Ψ 1 = Φ' 0 := by
          ext z; simp [Ψ]; ring
        exact hid ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
      · have hid : (4 / 5 : ℝ) • Ψ 0 + (3 / 5 : ℝ) • Ψ 1 = Φ' 1 := by
          ext z; simp [Ψ]; ring
        exact hid ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have hM_diag : massMatrix w x Φ = Matrix.diagonal ![1, 3] := by
    rw [hΦ_eq]
    exact massMatrix_trapezoidal_legendre_diag (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x
      (by simp [x]) (by simp [x])
  have hM'_diag : massMatrix (fun l ↦ (1 / 2 : ℝ) * w l) (T ∘ x) Φ' =
      Matrix.diagonal ![1, 3] := by
    have hcomp := massMatrix_comp_affineMeasEquiv A b w x Φ
    simpa [T, Φ', habs_det, hM_diag] using hcomp
  have hoff : massMatrix (fun l ↦
        |LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))| * w l)
      (T ∘ x) Ψ 0 1 = 24 / 25 := by
    have h00 : quadInner (fun l ↦ (1 / 2 : ℝ) * w l) (T ∘ x) (Φ' 0) (Φ' 0) = 1 := by
      simpa [massMatrix_apply] using congrFun (congrFun hM'_diag 0) 0
    have h01 : quadInner (fun l ↦ (1 / 2 : ℝ) * w l) (T ∘ x) (Φ' 0) (Φ' 1) = 0 := by
      simpa [massMatrix_apply] using congrFun (congrFun hM'_diag 1) 0
    have h10 : quadInner (fun l ↦ (1 / 2 : ℝ) * w l) (T ∘ x) (Φ' 1) (Φ' 0) = 0 := by
      simpa [massMatrix_apply] using congrFun (congrFun hM'_diag 0) 1
    have h11 : quadInner (fun l ↦ (1 / 2 : ℝ) * w l) (T ∘ x) (Φ' 1) (Φ' 1) = 3 := by
      simpa [massMatrix_apply] using congrFun (congrFun hM'_diag 1) 1
    rw [habs_det, massMatrix_apply, hΨ0, hΨ1, quadInner_add_left, quadInner_add_right,
      quadInner_add_right, quadInner_smul_left, quadInner_smul_left, quadInner_smul_left,
      quadInner_smul_left, quadInner_smul_right, quadInner_smul_right, quadInner_smul_right,
      quadInner_smul_right, h00, h01, h10, h11]
    norm_num
  obtain ⟨hlow1, hup3, hrel2, _, hcond3⟩ := quadInner_diag_one_three_bounds hΦ_orth hM_diag
  exact ⟨hΦ_orth, hΨ_orth, hoff,
    mzLowerConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ_orth hΦ_span hΨ_orth hΨ_span, hlow1,
    mzUpperConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ_orth hΦ_span hΨ_orth hΨ_span, hup3,
    mzRelConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ_orth hΦ_span hΨ_orth hΨ_span, hrel2,
    posDef_massMatrix_iff_of_affineMeasEquiv_poly A b Ω w x hΦ_orth hΦ_span hΨ_orth hΨ_span,
    l2CondNumber_massMatrix_eq_of_affineMeasEquiv_poly A b Ω w x hΦ_orth hΦ_span hΨ_orth hΨ_span,
    hcond3⟩

end Witnesses

end Quadrature

end
