/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Cellular.GraphSheaf
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Filter.Extr

import PaperLib.Analysis.ODE.InclusionLaSalle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Linear

/-!
# Cellular Sheaf Heat Flow, Spectral Gaps, and Subspace-Restricted Diffusion

Heat diffusion on finite cellular sheaves over oriented graphs, spectral-gap exponential
convergence to global sections, subspace-restricted sheaf Laplacians, harmonic extensions, and the
vertex-subset specialization (Hansen–Ghrist 2019, 2021), verified under standard Lean axioms.

## Main definitions

- `CellularSheaf.Sheaf.heatFlow`: continuous-time sheaf heat semigroup `exp(-(α t) L_F)`.
- `CellularSheaf.Sheaf.spectralGap`: Rayleigh infimum spectral gap on `H⁰(G; F)ᗮ`.
- `CellularSheaf.Sheaf.restrictedCoboundary`, `Sheaf.restrictedLaplacianOp`,
  `Sheaf.SubspaceRelativeCohomologyZero`, `Sheaf.restrictedLaplacianEquiv`,
  `Sheaf.restrictedSpectralGap`: subspace-restricted operators and spectral gap.
- `CellularSheaf.Sheaf.IsSubspaceHarmonicExtension`, `Sheaf.subspaceHarmonicShift`,
  `Sheaf.subspaceHarmonicExtension`, `Sheaf.restrictedFlow`: subspace harmonic extension and flow.
- `CellularSheaf.vertexFreeSubspace`, `Sheaf.RelativeCohomologyZero`,
  `Sheaf.IsHarmonicExtension`, `Sheaf.harmonicExtension`: vertex-subset Dirichlet specialization.

## Main results

- `CellularSheaf.Sheaf.hasDerivAt_heatFlow`, `Sheaf.eq_heatFlow_of_hasDerivWithinAt`,
  `Sheaf.norm_heatFlow_sub_starProjection_le`, `Sheaf.discord_heatFlow_le`,
  `CellularSheaf.Sheaf.tendsto_heatFlow_starProjection`: ODE characterization and exponential
  convergence of unrestricted sheaf diffusion.
- `CellularSheaf.Sheaf.restrictedLaplacianOp_bijective`,
  `CellularSheaf.Sheaf.exists_pos_inner_restrictedLaplacianOp`,
  `CellularSheaf.Sheaf.restrictedSpectralGap_pos`: coercivity and invertibility under
  `SubspaceRelativeCohomologyZero`.
- `CellularSheaf.Sheaf.isSubspaceHarmonicExtension_iff_isMinOn_discord`,
  `CellularSheaf.Sheaf.existsUnique_isSubspaceHarmonicExtension`,
  `CellularSheaf.Sheaf.tendsto_restrictedFlow_subspaceHarmonicExtension`: variational harmonic
  extension and exponential convergence of subspace-restricted diffusion.
- `CellularSheaf.Sheaf.existsUnique_isHarmonicExtension_of_relativeCohomologyZero`,
  `CellularSheaf.Sheaf.tendsto_vertexRestrictedFlow_harmonicExtension`: vertex-subset harmonic
  extension and diffusion convergence.

## References

- J. Hansen and R. Ghrist, *Toward a spectral theory of cellular sheaves*,
  J. Appl. Comput. Topol. **3** (2019), 315–358, doi:10.1007/s41468-019-00038-7.
- J. Hansen and R. Ghrist, *Opinion dynamics on discourse sheaves*,
  SIAM J. Appl. Math. **81** (2021), no. 5, 2033–2060, doi:10.1137/20M1341088.
- J. Curry, *Sheaves, Cosheaves and Applications*, arXiv:1303.3255 (2014),
  doi:10.48550/arXiv.1303.3255.
* Vicente Bosca, Robert Ghrist, *Neural Networks as Local-to-Global Computations*,
  arXiv:2603.14831 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace Pointwise

universe u v w₁ w₂

namespace CellularSheaf

section SpectralHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private noncomputable def opSpectralGap {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) : ℝ :=
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ H = Module.finrank ℝ H)
  let S := Finset.univ.filter (fun i ↦ 0 < ev i)
  if hS : S.Nonempty then (S.image ev).min' (hS.image _) else 0

private lemma opSpectralGap_nonneg {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) :
    0 ≤ opSpectralGap hT := by
  dsimp only [opSpectralGap]; split_ifs with hS
  · exact le_of_lt ((Finset.lt_min'_iff _ _).mpr fun μ hμ ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hμ; exact (Finset.mem_filter.mp hi).2)
  · exact le_rfl

private lemma eigenvalues_nonneg {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) {n : ℕ} (hn : Module.finrank ℝ H = n) (i : Fin n) :
    0 ≤ hT.eigenvalues hn i :=
  eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues hn i) fun x ↦ by simpa using hPSD x

private lemma eigenvectorBasis_mem_ker_iff {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ H = n) (i : Fin n) :
    hT.eigenvectorBasis hn i ∈ LinearMap.ker (T : H →ₗ[ℝ] H) ↔ hT.eigenvalues hn i = 0 := by
  rw [LinearMap.mem_ker, hT.apply_eigenvectorBasis hn i]
  exact ⟨fun h ↦ (smul_eq_zero.mp h).resolve_right
    ((hT.eigenvectorBasis hn).orthonormal.ne_zero i), fun h ↦ by simp [h]⟩

private lemma opSpectralGap_le_eigenvalues {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) (i : Fin (Module.finrank ℝ H))
    (hi : hT.eigenvalues rfl i ≠ 0) : opSpectralGap hT ≤ hT.eigenvalues rfl i := by
  have hiS : i ∈ Finset.univ.filter (fun j ↦ 0 < hT.eigenvalues rfl j) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, lt_of_le_of_ne (eigenvalues_nonneg hT hPSD rfl i) hi.symm⟩
  dsimp only [opSpectralGap]; split_ifs with hS <;>
    [exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS); exact absurd ⟨i, hiS⟩ hS]

private lemma exists_pos_eigenvalue_of_ne_zero {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) (hne : T ≠ 0) :
    (Finset.univ.filter (fun i ↦ 0 < hT.eigenvalues rfl i)).Nonempty := by
  by_contra hS; rw [Finset.not_nonempty_iff_eq_empty] at hS
  have hev0 : ∀ i, hT.eigenvalues rfl i = 0 := fun i ↦ le_antisymm (not_lt.mp fun hgt ↦ by
    have hi : i ∈ Finset.univ.filter (fun j ↦ 0 < hT.eigenvalues rfl j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
    simp [hS] at hi) (eigenvalues_nonneg hT hPSD rfl i)
  apply hne; ext x; let b := hT.eigenvectorBasis rfl
  rw [← b.sum_repr x, map_sum, zero_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hbi : T (b i) = 0 := by
    change (T : H →ₗ[ℝ] H) (b i) = 0
    dsimp only [b]; rw [hT.apply_eigenvectorBasis rfl i, hev0 i, RCLike.ofReal_zero, zero_smul]
  simp [map_smul, hbi]

private lemma opSpectralGap_pos_of_ne_zero {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) (hne : T ≠ 0) :
    0 < opSpectralGap hT := by
  have hS := exists_pos_eigenvalue_of_ne_zero hT hPSD hne
  dsimp only [opSpectralGap]; split_ifs with hS'
  · exact (Finset.lt_min'_iff _ _).mpr fun μ hμ ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hμ; exact (Finset.mem_filter.mp hi).2
  · exact absurd hS hS'

private lemma inner_self_eq_sum_eigenvalues {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (x : H) :
    inner ℝ x (T x) = ∑ i : Fin (Module.finrank ℝ H),
      hT.eigenvalues rfl i * ((hT.eigenvectorBasis rfl).repr x i) ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  rw [← b.repr.inner_map_map x (T x), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (b.repr (T x)) i = hT.eigenvalues rfl i * b.repr x i from
    hT.eigenvectorBasis_apply_self_apply rfl x i]; ring

private lemma opSpectralGap_mul_norm_sq_le {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {z : H} (hz : z ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ) :
    opSpectralGap hT * ‖z‖ ^ 2 ≤ inner ℝ z (T z) := by
  let b := hT.eigenvectorBasis rfl
  have hnorm : ‖z‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ H), (b.repr z i) ^ 2 := by
    rw [← b.repr.norm_map z, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, Finset.mul_sum, inner_self_eq_sum_eigenvalues hT z]
  refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases hi : hT.eigenvalues rfl i = 0
  · have hiz : b.repr z i = 0 := by
      rw [b.repr_apply_apply]; exact hz (b i) ((eigenvectorBasis_mem_ker_iff hT rfl i).mpr hi)
    simp [b, hiz]
  · exact mul_le_mul_of_nonneg_right (opSpectralGap_le_eigenvalues hT hPSD i hi) (sq_nonneg _)

private lemma opSpectralGap_mul_inner_le_norm_sq {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) (x : H) :
    opSpectralGap hT * inner ℝ x (T x) ≤ ‖T x‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  have hnorm : ‖T x‖ ^ 2 = ∑ i, (hT.eigenvalues rfl i * b.repr x i) ^ 2 := by
    rw [← b.repr.norm_map (T x), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (b.repr (T x)).ofLp i = hT.eigenvalues rfl i * (b.repr x).ofLp i := by
      simpa [b] using hT.eigenvectorBasis_apply_self_apply rfl x i
    rw [Real.norm_eq_abs, sq_abs, ← hev]
  rw [inner_self_eq_sum_eigenvalues hT x, Finset.mul_sum, hnorm]
  refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases hi : hT.eigenvalues rfl i = 0
  · simp [hi]
  · have hle := opSpectralGap_le_eigenvalues hT hPSD i hi
    have hnn := eigenvalues_nonneg hT hPSD rfl i
    calc opSpectralGap hT * (hT.eigenvalues rfl i * (b.repr x i) ^ 2)
        = (opSpectralGap hT * hT.eigenvalues rfl i) * (b.repr x i) ^ 2 := by ring
      _ ≤ (hT.eigenvalues rfl i * hT.eigenvalues rfl i) * (b.repr x i) ^ 2 := by gcongr
      _ = (hT.eigenvalues rfl i * b.repr x i) ^ 2 := by ring

private lemma sInf_rayleigh_eq_opSpectralGap {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x)) :
    sInf {μ : ℝ | ∃ z ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ,
      ‖z‖ = 1 ∧ inner ℝ z (T z) = μ} = opSpectralGap hT := by
  by_cases hT0 : T = 0
  · subst hT0
    have hempty : {μ : ℝ | ∃ z ∈ (LinearMap.ker ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H))ᗮ,
        ‖z‖ = 1 ∧ inner ℝ z ((0 : H →L[ℝ] H) z) = μ} = ∅ := by
      ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz hnorm; have hz0 : z = 0 := by
        have hker : LinearMap.ker ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊤ := by simp
        rwa [hker, Submodule.top_orthogonal_eq_bot] at hz
      simp [hz0] at hnorm
    rw [hempty, Real.sInf_empty]; by_contra hne
    have hS : (Finset.univ.filter (fun i ↦ 0 < hT.eigenvalues rfl i)).Nonempty := by
      dsimp only [opSpectralGap] at hne
      split_ifs at hne with hS' <;> [exact hS'; exact absurd rfl hne]
    obtain ⟨i, hi⟩ := hS; have hvec := hT.apply_eigenvectorBasis rfl i
    simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply] at hvec
    have h0 : hT.eigenvalues rfl i = 0 := by
      simpa using (smul_eq_zero.mp hvec.symm).resolve_right
        ((hT.eigenvectorBasis rfl).orthonormal.ne_zero i)
    linarith [(Finset.mem_filter.mp hi).2]
  · have hS := exists_pos_eigenvalue_of_ne_zero hT hPSD hT0
    have hmin : opSpectralGap hT ∈ (Finset.univ.filter (fun i ↦ 0 < hT.eigenvalues rfl i)).image
        (hT.eigenvalues rfl) := by
      dsimp only [opSpectralGap]
      split_ifs with hS' <;> [exact Finset.min'_mem _ (hS'.image _); exact absurd hS hS']
    obtain ⟨i, hiS, hi_eq⟩ := Finset.mem_image.mp hmin
    have hi_pos : 0 < hT.eigenvalues rfl i := (Finset.mem_filter.mp hiS).2
    let v : H := hT.eigenvectorBasis rfl i
    have hiv : T v = (opSpectralGap hT) • v := by
      dsimp only [v]; rw [← hi_eq]; exact hT.apply_eigenvectorBasis rfl i
    have hv_mem : v ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ := fun w hw ↦ by
      have hw0 : T w = 0 := by simpa [LinearMap.mem_ker] using hw
      have h0 : opSpectralGap hT * inner ℝ w v = 0 := by
        rw [← inner_smul_right, ← hiv, ← hT.apply_clm w v, hw0, inner_zero_left]
      exact (mul_eq_zero.mp h0).resolve_left (by linarith)
    refine IsLeast.csInf_eq ⟨⟨v, hv_mem, (hT.eigenvectorBasis rfl).orthonormal.1 i, ?_⟩, ?_⟩
    · rw [hiv, inner_smul_right, real_inner_self_eq_norm_sq,
        (hT.eigenvectorBasis rfl).orthonormal.1 i, one_pow, mul_one]
    · rintro μ ⟨z, hz, hz1, rfl⟩; simpa [hz1] using opSpectralGap_mul_norm_sq_le hT hPSD hz

private lemma norm_exp_neg_smul_le {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) {z : H} (hz : z ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ) :
    ‖NormedSpace.exp (-(α * t) • T) z‖ ≤ Real.exp (-α * opSpectralGap hT * t) * ‖z‖ := by
  let b := hT.eigenvectorBasis rfl
  rw [show NormedSpace.exp (-(α * t) • T) z = (-T).flow (α * t) z by
    rw [ContinuousLinearMap.flow_apply, smul_neg, neg_smul]]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg z))
  have hnorm_b : ∀ y : H, ‖y‖ ^ 2 = ∑ i, (b.toBasis.repr y i) ^ 2 := fun y ↦ by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, b.coe_toBasis_repr_apply]
  rw [hnorm_b, mul_pow, hnorm_b z, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [LinearMap.IsSymmetric.eigenvectorBasis_repr_flow_neg_apply hT rfl (α * t) z i, mul_pow]
  by_cases hi : hT.eigenvalues rfl i = 0
  · have hiz : b.toBasis.repr z i = 0 := by
      rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
      exact hz (b i) ((eigenvectorBasis_mem_ker_iff hT rfl i).mpr hi)
    simp [b, hiz]
  · have hgap := opSpectralGap_le_eigenvalues hT hPSD i hi
    have hαt : 0 ≤ α * t := mul_nonneg hα ht
    have hexp : Real.exp (-(α * t * hT.eigenvalues rfl i)) ≤
        Real.exp (-α * opSpectralGap hT * t) := Real.exp_le_exp.mpr (by
      rw [show -α * opSpectralGap hT * t = -(α * t * opSpectralGap hT) by ring]; nlinarith)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by
      linarith [Real.exp_pos (-(α * t * hT.eigenvalues rfl i)),
        Real.exp_pos (-α * opSpectralGap hT * t)]) hexp) (sq_nonneg _)

private lemma tendsto_exp_neg_smul_zero {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {α : ℝ} (hα : 0 < α) {z : H} (hz : z ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (-(α * t) • T) z) atTop (𝓝 0) := by
  by_cases hT0 : T = 0
  · have hker : LinearMap.ker (T : H →ₗ[ℝ] H) = ⊤ := by simp [hT0]
    rw [hker, Submodule.top_orthogonal_eq_bot] at hz; subst hz; simp
  · have hneg : -α * opSpectralGap hT < 0 := by
      nlinarith [opSpectralGap_pos_of_ne_zero hT hPSD hT0]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * opSpectralGap hT * t) * ‖z‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).mul_const ‖z‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hexp (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ norm_exp_neg_smul_le hT hPSD hα.le ht hz))

private lemma hasDerivAt_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (α t : ℝ) (x₀ : E) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(α * s) • T) x₀)
      (-(α • T (NormedSpace.exp (-(α * t) • T) x₀))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(α * s)) (-α) t := by
    simpa [neg_mul] using ((hasDerivAt_id t).const_mul (-α)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [neg_mul])
  have h2 := (hasDerivAt_exp_smul_const' T (-(α * t))).scomp t h1
  exact ((ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt t h2).congr_deriv
    (by simp [neg_smul])

private lemma pl_decay_quadratic {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (hPSD : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (z : H) :
    inner ℝ (NormedSpace.exp (-(α * t) • T) z) (T (NormedSpace.exp (-(α * t) • T) z)) ≤
      Real.exp (-2 * α * opSpectralGap hT * t) * inner ℝ z (T z) := by
  let V : H → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ x (T x)
  have hgrad : ∀ x : H, HasGradientAt V (T x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((HasFDerivAt.inner ℝ (hasFDerivAt_id x) T.hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext y; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, id_eq]
    rw [← hT.apply_clm x y, real_inner_comm y (T x)]; ring
  let γ : ℝ → H := fun s ↦ NormedSpace.exp (-(α * s) • T) z
  have hcont : Continuous γ := ((differentiable_exp_smul_const ℝ T).continuous.comp
    (continuous_const.mul continuous_id).neg).clm_apply continuous_const
  have hsol : ODE.IsDiffInclusionSol (fun x ↦ α • ({T x} : Set H)) γ := by
    rw [ODE.isDiffInclusionSol_iff]
    refine ⟨hcont.continuousOn, fun T₀ _ ↦ ⟨fun s ↦ -(α • T (γ s)),
      ((T.continuous.comp hcont).const_smul α).neg.intervalIntegrable 0 T₀, fun u _ ↦ ?_,
      Eventually.of_forall fun _ ↦ by simp⟩⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_neg_mul_smul T α s z)
      (((T.continuous.comp hcont).const_smul α).neg.intervalIntegrable 0 u)]; simp [γ]
  have hPL : ∀ x : H, ∀ ξ ∈ ({T x} : Set H), 2 * opSpectralGap hT * (V x - V 0) ≤ ‖ξ‖ ^ 2 := by
    intro x ξ hξ; rw [Set.mem_singleton_iff.mp hξ]; have hV0 : V 0 = 0 := by simp [V]
    rw [hV0, sub_zero, show 2 * opSpectralGap hT * V x = opSpectralGap hT * inner ℝ x (T x) by
      dsimp only [V]; ring]
    exact opSpectralGap_mul_inner_le_norm_sq hT hPSD x
  have hdecay := ODE.le_exp_mul_of_isConservativeField_pl
    (ODE.isMarchaudMap_singleton_of_continuous T.continuous).isLocallyBounded
    (ODE.isConservativeField_of_hasGradientAt hgrad T.continuous) hα hPL hsol t ht
  have hV0 : V 0 = 0 := by simp [V]
  have hγ0 : γ 0 = z := by simp [γ]
  rw [hV0, sub_zero, hγ0] at hdecay; dsimp only [V] at hdecay; linarith

end SpectralHelpers

namespace Sheaf

section HeatFlowDef

variable {V : Type u} {E : Type v} {G : OrientedGraph V E} {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [Fintype V] [Fintype E] [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]

/-- Spectral gap of `F`: infimum of `F.discord z` on unit vectors `z ∈ H⁰(G; F)ᗮ`. -/
noncomputable def spectralGap (F : Sheaf G Fv Fe) : ℝ :=
  sInf {μ : ℝ | ∃ z ∈ F.globalSectionsᗮ, ‖z‖ = 1 ∧ F.discord z = μ}

theorem spectralGap_def (F : Sheaf G Fv Fe) :
    F.spectralGap = sInf {μ : ℝ | ∃ z ∈ F.globalSectionsᗮ, ‖z‖ = 1 ∧ F.discord z = μ} := by rfl

/-- Sheaf coboundary restricted to `Ω ⊆ ZeroCochain Fv`. -/
noncomputable def restrictedCoboundary (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) : Ω →L[ℝ] OneCochain Fe := F.coboundary.comp Ω.subtypeL

theorem restrictedCoboundary_def (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.restrictedCoboundary Ω = F.coboundary.comp Ω.subtypeL := by rfl

@[simp] theorem restrictedCoboundary_apply (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (ω : Ω) :
    F.restrictedCoboundary Ω ω = F.coboundary (ω : ZeroCochain Fv) := by rfl

/-- Vanishing relative zeroth cohomology `H⁰(G, Ωᗮ; F) = 0`: `ker(δ_Ω) = ⊥`. -/
def SubspaceRelativeCohomologyZero (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) : Prop :=
  LinearMap.ker (F.restrictedCoboundary Ω : Ω →ₗ[ℝ] OneCochain Fe) = ⊥

/-- Elementwise characterization of `SubspaceRelativeCohomologyZero`. -/
theorem subspaceRelativeCohomologyZero_iff (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.SubspaceRelativeCohomologyZero Ω ↔ ∀ ω ∈ Ω, F.coboundary ω = 0 → ω = 0 := by
  rw [SubspaceRelativeCohomologyZero, Submodule.eq_bot_iff]
  exact ⟨fun h ω hω hδ ↦ congrArg Subtype.val (h ⟨ω, hω⟩ (by simpa [LinearMap.mem_ker] using hδ)),
    fun h ⟨ω, hω⟩ hδ ↦ Subtype.ext (h ω hω (by simpa [LinearMap.mem_ker] using hδ))⟩

/-- Equivalence of `H⁰(G, Ωᗮ; F) = 0` with `Disjoint H⁰(G; F) Ω`. -/
theorem subspaceRelativeCohomologyZero_iff_disjoint (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.SubspaceRelativeCohomologyZero Ω ↔ Disjoint F.globalSections Ω := by
  rw [F.subspaceRelativeCohomologyZero_iff Ω, disjoint_iff, Submodule.eq_bot_iff]
  exact ⟨fun h x hx ↦ h x hx.2 ((F.mem_globalSections_iff x).mp hx.1),
    fun h ω hω hδ ↦ h ω ⟨(F.mem_globalSections_iff ω).mpr hδ, hω⟩⟩

end HeatFlowDef

section HeatFlowAndSubspace

variable {V : Type u} {E : Type v} {G : OrientedGraph V E} {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [Fintype V] [Fintype E] [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)] [∀ e, NormedAddCommGroup (Fe e)]
variable [∀ e, InnerProductSpace ℝ (Fe e)] [∀ e, CompleteSpace (Fe e)]

/-- Continuous-time sheaf heat flow `x(t) = exp(-(α t) L_F) x₀`. -/
noncomputable def heatFlow (F : Sheaf G Fv Fe) (α t : ℝ) (x₀ : ZeroCochain Fv) : ZeroCochain Fv :=
  NormedSpace.exp (-(α * t) • F.laplacian) x₀

theorem heatFlow_def (F : Sheaf G Fv Fe) (α t : ℝ) (x₀ : ZeroCochain Fv) :
    F.heatFlow α t x₀ = NormedSpace.exp (-(α * t) • F.laplacian) x₀ := by rfl

@[simp] theorem heatFlow_zero (F : Sheaf G Fv Fe) (α : ℝ) (x₀ : ZeroCochain Fv) :
    F.heatFlow α 0 x₀ = x₀ := by simp [heatFlow_def]

/-- Semigroup composition law for the cellular sheaf heat flow. -/
theorem heatFlow_add (F : Sheaf G Fv Fe) (α s t : ℝ) (x₀ : ZeroCochain Fv) :
    F.heatFlow α (s + t) x₀ = F.heatFlow α s (F.heatFlow α t x₀) := by
  rw [heatFlow_def, heatFlow_def, heatFlow_def,
    show -(α * (s + t)) = -(α * s) + -(α * t) by ring, ContinuousLinearMap.exp_add_smul_apply]

/-- The sheaf heat flow solves `dx/dt = -α L_F x`. -/
theorem hasDerivAt_heatFlow (F : Sheaf G Fv Fe) (α t : ℝ) (x₀ : ZeroCochain Fv) :
    HasDerivAt (fun s ↦ F.heatFlow α s x₀) (-(α • F.laplacian (F.heatFlow α t x₀))) t :=
  hasDerivAt_exp_neg_mul_smul F.laplacian α t x₀

/-- Forward uniqueness for `dx/dt = -α L_F x`. -/
theorem eq_heatFlow_of_hasDerivWithinAt (F : Sheaf G Fv Fe) {α : ℝ}
    {γ : ℝ → ZeroCochain Fv} (hcont : ContinuousOn γ (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (-(α • F.laplacian (γ t))) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : γ t = F.heatFlow α t (γ 0) := by
  rw [heatFlow_def]
  have h := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := -(α • F.laplacian))
    hcont (fun s hs ↦ by
      simpa only [neg_apply, FunLike.coe_smul, Pi.smul_apply] using hderiv s hs) ht
  simpa [smul_neg, neg_smul, smul_smul, mul_comm] using h

/-- Global sections are stationary points of the sheaf heat flow. -/
theorem heatFlow_eq_of_mem_globalSections (F : Sheaf G Fv Fe) (α t : ℝ)
    {x₀ : ZeroCochain Fv} (hx₀ : x₀ ∈ F.globalSections) : F.heatFlow α t x₀ = x₀ := by
  rw [heatFlow_def]; exact ContinuousLinearMap.exp_apply_of_apply_eq_zero
    (by simp [(F.mem_globalSections_iff_laplacian_eq_zero x₀).mp hx₀])

/-- Subtracting orthogonal projection onto `H⁰(G; F)` commutes with `heatFlow`. -/
theorem heatFlow_sub_starProjection (F : Sheaf G Fv Fe) (α t : ℝ) (x₀ : ZeroCochain Fv) :
    F.heatFlow α t x₀ - F.globalSections.starProjection x₀ =
      F.heatFlow α t (x₀ - F.globalSections.starProjection x₀) := by
  have hp := F.heatFlow_eq_of_mem_globalSections α t (F.globalSections.starProjection_apply_mem x₀)
  conv_lhs => rw [heatFlow_def, ← hp, heatFlow_def, ← map_sub]
  rfl

/-- Every eigenvalue of `L_F` is nonnegative. -/
theorem nonneg_eigenvalues_laplacian (F : Sheaf G Fv Fe) {n : ℕ}
    (hn : Module.finrank ℝ (ZeroCochain Fv) = n) (i : Fin n) :
    0 ≤ F.isSymmetric_laplacian.eigenvalues hn i :=
  eigenvalues_nonneg F.isSymmetric_laplacian F.inner_laplacian_self_nonneg hn i

/-- Eigenvector of `L_F` lies in `H⁰(G; F)` iff its eigenvalue vanishes. -/
theorem eigenvectorBasis_mem_globalSections_iff (F : Sheaf G Fv Fe) {n : ℕ}
    (hn : Module.finrank ℝ (ZeroCochain Fv) = n) (i : Fin n) :
    F.isSymmetric_laplacian.eigenvectorBasis hn i ∈ F.globalSections ↔
      F.isSymmetric_laplacian.eigenvalues hn i = 0 := by
  rw [← F.ker_laplacian_eq_globalSections]
  exact eigenvectorBasis_mem_ker_iff F.isSymmetric_laplacian hn i

private lemma spectralGap_eq_opSpectralGap (F : Sheaf G Fv Fe) :
    F.spectralGap = opSpectralGap F.isSymmetric_laplacian := by
  rw [spectralGap_def, ← F.ker_laplacian_eq_globalSections]; simp_rw [← F.inner_laplacian_self]
  exact sInf_rayleigh_eq_opSpectralGap F.isSymmetric_laplacian F.inner_laplacian_self_nonneg

/-- Nonnegativity of `spectralGap`. -/
theorem spectralGap_nonneg (F : Sheaf G Fv Fe) : 0 ≤ F.spectralGap := by
  rw [F.spectralGap_eq_opSpectralGap]; exact opSpectralGap_nonneg F.isSymmetric_laplacian

/-- `0 < F.spectralGap` iff `F.laplacian ≠ 0`. -/
theorem spectralGap_pos_iff (F : Sheaf G Fv Fe) : 0 < F.spectralGap ↔ F.laplacian ≠ 0 := by
  rw [F.spectralGap_eq_opSpectralGap]
  refine ⟨fun hpos h0 ↦ ?_,
    opSpectralGap_pos_of_ne_zero F.isSymmetric_laplacian F.inner_laplacian_self_nonneg⟩
  have hker : F.globalSections = ⊤ := by rw [← F.ker_laplacian_eq_globalSections, h0]; simp
  have hempty : {μ : ℝ | ∃ z ∈ F.globalSectionsᗮ, ‖z‖ = 1 ∧ F.discord z = μ} = ∅ := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro z hz hnorm; rw [hker, Submodule.top_orthogonal_eq_bot] at hz
    have hz0 : z = 0 := hz; simp [hz0] at hnorm
  have hzero : opSpectralGap F.isSymmetric_laplacian = 0 := by
    rw [← F.spectralGap_eq_opSpectralGap, spectralGap_def, hempty, Real.sInf_empty]
  linarith

/-- Strict positivity of `spectralGap` when `L_F ≠ 0`. -/
theorem spectralGap_pos_of_laplacian_ne_zero (F : Sheaf G Fv Fe) (hL : F.laplacian ≠ 0) :
    0 < F.spectralGap := F.spectralGap_pos_iff.mpr hL

/-- Strict positivity of `spectralGap` when `δ_F ≠ 0`. -/
theorem spectralGap_pos_of_coboundary_ne_zero (F : Sheaf G Fv Fe) (hδ : F.coboundary ≠ 0) :
    0 < F.spectralGap := F.spectralGap_pos_of_laplacian_ne_zero fun hL ↦ hδ
  (by rwa [laplacian_def, ContinuousLinearMap.adjoint_comp_self_eq_zero_iff] at hL)

/-- Rayleigh lower bound `λ₁ ‖z‖² ≤ discord_F(z)` on `H⁰(G; F)ᗮ`. -/
theorem spectralGap_mul_norm_sq_le_discord (F : Sheaf G Fv Fe) {z : ZeroCochain Fv}
    (hz : z ∈ F.globalSectionsᗮ) : F.spectralGap * ‖z‖ ^ 2 ≤ F.discord z := by
  rw [F.spectralGap_eq_opSpectralGap, ← F.inner_laplacian_self z]
  rw [← F.ker_laplacian_eq_globalSections] at hz
  exact opSpectralGap_mul_norm_sq_le F.isSymmetric_laplacian F.inner_laplacian_self_nonneg hz

/-- Global Polyak–Łojasiewicz bound `λ₁ · discord_F(x) ≤ ‖L_F x‖²`. -/
theorem spectralGap_mul_discord_le_norm_laplacian_sq (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.spectralGap * F.discord x ≤ ‖F.laplacian x‖ ^ 2 := by
  rw [F.spectralGap_eq_opSpectralGap, ← F.inner_laplacian_self x]
  exact opSpectralGap_mul_inner_le_norm_sq F.isSymmetric_laplacian F.inner_laplacian_self_nonneg x

/-- Exponential `L²` convergence rate for the unrestricted sheaf heat flow. -/
theorem norm_heatFlow_sub_starProjection_le (F : Sheaf G Fv Fe) {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (x₀ : ZeroCochain Fv) :
    ‖F.heatFlow α t x₀ - F.globalSections.starProjection x₀‖ ≤
      Real.exp (-α * F.spectralGap * t) * ‖x₀ - F.globalSections.starProjection x₀‖ := by
  rw [F.heatFlow_sub_starProjection α t x₀, heatFlow_def, F.spectralGap_eq_opSpectralGap]
  refine norm_exp_neg_smul_le F.isSymmetric_laplacian F.inner_laplacian_self_nonneg hα ht ?_
  rw [F.ker_laplacian_eq_globalSections]
  exact F.globalSections.sub_starProjection_mem_orthogonal x₀

/-- Exponential Dirichlet discord decay along the unrestricted sheaf heat flow. -/
theorem discord_heatFlow_le (F : Sheaf G Fv Fe) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (x₀ : ZeroCochain Fv) :
    F.discord (F.heatFlow α t x₀) ≤ Real.exp (-2 * α * F.spectralGap * t) * F.discord x₀ := by
  rw [← F.inner_laplacian_self, ← F.inner_laplacian_self x₀, heatFlow_def,
    F.spectralGap_eq_opSpectralGap]
  exact pl_decay_quadratic F.isSymmetric_laplacian F.inner_laplacian_self_nonneg hα ht x₀

/-- Asymptotic convergence of `heatFlow` to orthogonal projection onto `H⁰(G; F)`. -/
theorem tendsto_heatFlow_starProjection (F : Sheaf G Fv Fe) {α : ℝ} (hα : 0 < α)
    (x₀ : ZeroCochain Fv) :
    Tendsto (fun t ↦ F.heatFlow α t x₀) atTop (𝓝 (F.globalSections.starProjection x₀)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hfun : (fun t ↦ F.heatFlow α t x₀ - F.globalSections.starProjection x₀) =
      fun t ↦ NormedSpace.exp (-(α * t) • F.laplacian)
        (x₀ - F.globalSections.starProjection x₀) := by
    ext t; rw [F.heatFlow_sub_starProjection α t x₀, heatFlow_def]
  rw [hfun]; refine tendsto_exp_neg_smul_zero F.isSymmetric_laplacian
    F.inner_laplacian_self_nonneg hα ?_
  rw [F.ker_laplacian_eq_globalSections]
  exact F.globalSections.sub_starProjection_mem_orthogonal x₀

/-- Subspace-restricted sheaf Laplacian `L_Ω := δ_Ω^* ∘ δ_Ω : Ω →L[ℝ] Ω`. -/
noncomputable def restrictedLaplacianOp (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) : Ω →L[ℝ] Ω :=
  (F.restrictedCoboundary Ω).adjoint.comp (F.restrictedCoboundary Ω)

theorem restrictedLaplacianOp_def (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.restrictedLaplacianOp Ω =
      (F.restrictedCoboundary Ω).adjoint.comp (F.restrictedCoboundary Ω) := by rfl

/-- `L_Ω ω` equals the orthogonal projection of `L_F ω` onto `Ω`. -/
theorem restrictedLaplacianOp_eq (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) (ω : Ω) :
    F.restrictedLaplacianOp Ω ω =
      Ω.orthogonalProjectionOnto (F.laplacian (ω : ZeroCochain Fv)) := by
  rw [restrictedLaplacianOp_def, restrictedCoboundary_def, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, laplacian_def]

/-- Ambient cochain expression `(L_Ω ω : ZeroCochain Fv) = P_Ω (L_F ω)`. -/
theorem restrictedLaplacianOp_apply (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (ω : Ω) : (F.restrictedLaplacianOp Ω ω : ZeroCochain Fv) =
      Ω.starProjection (F.laplacian (ω : ZeroCochain Fv)) := by
  rw [F.restrictedLaplacianOp_eq Ω ω, Submodule.coe_orthogonalProjectionOnto_apply]

@[simp] theorem restrictedLaplacianOp_adjoint (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) :
    (F.restrictedLaplacianOp Ω).adjoint = F.restrictedLaplacianOp Ω := by
  rw [restrictedLaplacianOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Symmetry of `restrictedLaplacianOp` on `Ω`. -/
theorem isSymmetric_restrictedLaplacianOp (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω).IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, restrictedLaplacianOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity `⟪ω, L_Ω ω⟫_Ω = discord_F(ω)`. -/
theorem inner_restrictedLaplacianOp_self (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (ω : Ω) : inner ℝ ω (F.restrictedLaplacianOp Ω ω) = F.discord (ω : ZeroCochain Fv) := by
  rw [restrictedLaplacianOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, restrictedCoboundary_apply,
    real_inner_self_eq_norm_sq, discord_def]

private lemma inner_restrictedLaplacianOp_self_nonneg (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (ω : Ω) :
    0 ≤ inner ℝ ω (F.restrictedLaplacianOp Ω ω) := by
  rw [F.inner_restrictedLaplacianOp_self Ω ω]; exact F.discord_nonneg (ω : ZeroCochain Fv)

/-- Kernel identification `ker(L_Ω) = ker(δ_Ω)`. -/
theorem ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) :
    LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω) =
      LinearMap.ker (F.restrictedCoboundary Ω : Ω →ₗ[ℝ] OneCochain Fe) :=
  ContinuousLinearMap.ker_adjoint_comp_self (F.restrictedCoboundary Ω)

/-- Bijectivity of `L_Ω` under `SubspaceRelativeCohomologyZero F Ω`. -/
theorem restrictedLaplacianOp_bijective (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) :
    Function.Bijective (F.restrictedLaplacianOp Ω) := by
  have hinj : Function.Injective (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω) :=
    LinearMap.ker_eq_bot.mp ((F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω).trans h)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous linear automorphism `L_Ω : Ω ≃L[ℝ] Ω` when `H⁰(G, Ωᗮ; F) = 0`. -/
noncomputable def restrictedLaplacianEquiv (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) : Ω ≃L[ℝ] Ω :=
  (LinearEquiv.ofBijective (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω)
    (F.restrictedLaplacianOp_bijective Ω h)).toContinuousLinearEquiv

@[simp] theorem restrictedLaplacianEquiv_apply (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) (ω : Ω) :
    F.restrictedLaplacianEquiv Ω h ω = F.restrictedLaplacianOp Ω ω := by rfl

@[simp] theorem restrictedLaplacianEquiv_apply_symm (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) (η : Ω) :
    F.restrictedLaplacianOp Ω ((F.restrictedLaplacianEquiv Ω h).symm η) = η :=
  (F.restrictedLaplacianEquiv Ω h).apply_symm_apply η

@[simp] theorem restrictedLaplacianEquiv_symm_apply (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) (ω : Ω) :
    (F.restrictedLaplacianEquiv Ω h).symm (F.restrictedLaplacianOp Ω ω) = ω :=
  (F.restrictedLaplacianEquiv Ω h).symm_apply_apply ω

/-- Strict coercivity of `L_Ω` on `Ω` under `SubspaceRelativeCohomologyZero F Ω`. -/
theorem exists_pos_inner_restrictedLaplacianOp (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) :
    ∃ μ > 0, ∀ ω : Ω, μ * ‖ω‖ ^ 2 ≤ inner ℝ ω (F.restrictedLaplacianOp Ω ω) := by
  have hpos : (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω).IsPositive :=
    (LinearMap.isPositive_iff (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω)).mpr
      ⟨F.isSymmetric_restrictedLaplacianOp Ω, fun ω ↦ by
        rw [real_inner_comm]; exact F.inner_restrictedLaplacianOp_self_nonneg Ω ω⟩
  obtain ⟨μ, hμ, hle⟩ := hpos.exists_pos_mul_norm_sq_le_re_inner
    ((F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω).trans h)
  exact ⟨μ, hμ, fun ω ↦ by simpa [real_inner_comm] using hle ω⟩

/-- Spectral gap of `restrictedLaplacianOp`. -/
noncomputable def restrictedSpectralGap (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) : ℝ :=
  sInf {μ : ℝ | ∃ ω : Ω, ω ∈ (LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ ∧
    ‖ω‖ = 1 ∧ inner ℝ ω (F.restrictedLaplacianOp Ω ω) = μ}

theorem restrictedSpectralGap_def (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.restrictedSpectralGap Ω =
      sInf {μ : ℝ | ∃ ω : Ω, ω ∈ (LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ ∧
        ‖ω‖ = 1 ∧ inner ℝ ω (F.restrictedLaplacianOp Ω ω) = μ} := by rfl

private lemma restrictedSpectralGap_eq_opSpectralGap (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) :
    F.restrictedSpectralGap Ω = opSpectralGap (F.isSymmetric_restrictedLaplacianOp Ω) := by
  rw [restrictedSpectralGap_def]
  exact sInf_rayleigh_eq_opSpectralGap (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω)

/-- Nonnegativity of `restrictedSpectralGap`. -/
theorem restrictedSpectralGap_nonneg (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv)) :
    0 ≤ F.restrictedSpectralGap Ω := by
  rw [F.restrictedSpectralGap_eq_opSpectralGap Ω]
  exact opSpectralGap_nonneg (F.isSymmetric_restrictedLaplacianOp Ω)

/-- Strict positivity of `restrictedSpectralGap` when `H⁰(G, Ωᗮ; F) = 0` and `Nontrivial Ω`. -/
theorem restrictedSpectralGap_pos (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (h : F.SubspaceRelativeCohomologyZero Ω) [Nontrivial Ω] : 0 < F.restrictedSpectralGap Ω := by
  rw [F.restrictedSpectralGap_eq_opSpectralGap Ω]
  refine opSpectralGap_pos_of_ne_zero (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω) fun h0 ↦ ?_
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω)
  exact hω ((F.restrictedLaplacianOp_bijective Ω h).1 (by simp [h0]))

/-- Coercivity of `discord` on `Ω` under `SubspaceRelativeCohomologyZero F Ω`. -/
theorem restrictedSpectralGap_mul_norm_sq_le (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω) (ω : Ω) :
    F.restrictedSpectralGap Ω * ‖ω‖ ^ 2 ≤ F.discord (ω : ZeroCochain Fv) := by
  rw [F.restrictedSpectralGap_eq_opSpectralGap Ω, ← F.inner_restrictedLaplacianOp_self Ω ω]
  refine opSpectralGap_mul_norm_sq_le (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω) ?_
  rw [F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω, h, Submodule.bot_orthogonal_eq_top]
  trivial

/-- Polyak–Łojasiewicz inequality for `L_Ω` on `Ω`. -/
theorem restrictedSpectralGap_mul_inner_le_norm_sq (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (ω : Ω) :
    F.restrictedSpectralGap Ω * inner ℝ ω (F.restrictedLaplacianOp Ω ω) ≤
      ‖F.restrictedLaplacianOp Ω ω‖ ^ 2 := by
  rw [F.restrictedSpectralGap_eq_opSpectralGap Ω]
  exact opSpectralGap_mul_inner_le_norm_sq (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω) ω

/-- `x` is an `Ω`-harmonic extension of `u` when `x - u ∈ Ω` and `P_Ω(L_F x) = 0`. -/
def IsSubspaceHarmonicExtension (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (u x : ZeroCochain Fv) : Prop := x - u ∈ Ω ∧ Ω.starProjection (F.laplacian x) = 0

theorem isSubspaceHarmonicExtension_def (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u x : ZeroCochain Fv) :
    F.IsSubspaceHarmonicExtension Ω u x ↔ x - u ∈ Ω ∧ Ω.starProjection (F.laplacian x) = 0 :=
  Iff.rfl

/-- Variational characterization of `IsSubspaceHarmonicExtension` via `IsMinOn F.discord`. -/
theorem isSubspaceHarmonicExtension_iff_isMinOn_discord (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u x : ZeroCochain Fv) :
    F.IsSubspaceHarmonicExtension Ω u x ↔
      x - u ∈ Ω ∧ IsMinOn F.discord {y : ZeroCochain Fv | y - u ∈ Ω} x := by
  rw [isSubspaceHarmonicExtension_def]; refine and_congr_right fun hxu ↦ ?_
  have hexpand : ∀ ω : ZeroCochain Fv,
      F.discord (x + ω) = F.discord x + 2 * inner ℝ (F.laplacian x) ω + F.discord ω := fun ω ↦ by
    rw [← F.inner_laplacian_self, ← F.inner_laplacian_self x, ← F.inner_laplacian_self ω, map_add,
      inner_add_left, inner_add_right, inner_add_right,
      ← F.isSymmetric_laplacian.apply_clm x ω, real_inner_comm ω (F.laplacian x)]; ring
  refine ⟨fun hproj y hy ↦ ?_, fun hmin ↦ ?_⟩
  · have hω : y - x ∈ Ω := by
      rw [show y - x = (y - u) - (x - u) by abel]; exact Ω.sub_mem hy hxu
    have hmem : F.laplacian x ∈ Ωᗮ := by rw [← Submodule.ker_starProjection Ω]; exact hproj
    change F.discord x ≤ F.discord y
    rw [show y = x + (y - x) by abel, hexpand (y - x), inner_eq_zero_symm.mp (hmem (y - x) hω)]
    linarith [F.discord_nonneg (y - x)]
  · let ω₀ := Ω.starProjection (F.laplacian x); have hω₀ : ω₀ ∈ Ω := Ω.starProjection_apply_mem _
    have hproj_in : inner ℝ (F.laplacian x) ω₀ = ‖ω₀‖ ^ 2 := by
      have hdiff := Ω.starProjection_inner_eq_zero (F.laplacian x) ω₀ hω₀
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hdiff; linarith
    by_contra hne
    let c := F.discord ω₀ + 1; have hc : 0 < c := by linarith [F.discord_nonneg ω₀]
    let t := -(‖ω₀‖ ^ 2) / c
    have hm : F.discord x ≤ F.discord (x + t • ω₀) := hmin (by
      change (x + t • ω₀) - u ∈ Ω; rw [show (x + t • ω₀) - u = (x - u) + t • ω₀ by abel]
      exact Ω.add_mem hxu (Ω.smul_mem t hω₀))
    rw [hexpand (t • ω₀), inner_smul_right, hproj_in, F.discord_smul] at hm
    have hcalc : F.discord x + 2 * (t * ‖ω₀‖ ^ 2) + t ^ 2 * F.discord ω₀ =
        F.discord x - (‖ω₀‖ ^ 2) ^ 2 * (c + 1) / c ^ 2 := by
      dsimp only [t]; field_simp [hc.ne']; ring
    have hpos : 0 < (‖ω₀‖ ^ 2) ^ 2 * (c + 1) / c ^ 2 := by positivity
    rw [hcalc] at hm; linarith

/-- `-P_Ω(L_F u)` always lies in `range(L_Ω)`. -/
theorem neg_orthogonalProjectionOnto_laplacian_mem_range (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u : ZeroCochain Fv) :
    -Ω.orthogonalProjectionOnto (F.laplacian u) ∈
      LinearMap.range (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω) := by
  rw [show LinearMap.range (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω) =
      (LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ by
    rw [ContinuousLinearMap.orthogonal_ker, F.restrictedLaplacianOp_adjoint,
      Submodule.topologicalClosure_eq_self]]
  intro ω hω
  rw [F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, restrictedCoboundary_apply] at hω
  rw [inner_neg_right, Ω.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← F.isSymmetric_laplacian.apply_clm (ω : ZeroCochain Fv) u,
    (F.laplacian_eq_zero_iff (ω : ZeroCochain Fv)).mpr hω, inner_zero_left, neg_zero]

/-- Canonical minimum-norm shift `ω* ∈ (ker L_Ω)ᗮ` solving `L_Ω ω* = -P_Ω(L_F u)`. -/
noncomputable def subspaceHarmonicShift (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (u : ZeroCochain Fv) : Ω :=
  ((LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ).starProjection
    (Classical.choose (F.neg_orthogonalProjectionOnto_laplacian_mem_range Ω u))

/-- Defining equation `L_Ω(ω*) = -P_Ω(L_F u)` for `subspaceHarmonicShift`. -/
theorem restrictedLaplacianOp_subspaceHarmonicShift (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u : ZeroCochain Fv) :
    F.restrictedLaplacianOp Ω (F.subspaceHarmonicShift Ω u) =
      -Ω.orthogonalProjectionOnto (F.laplacian u) := by
  let K := LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω)
  let ω₁ := Classical.choose (F.neg_orthogonalProjectionOnto_laplacian_mem_range Ω u)
  have hω₁ : F.restrictedLaplacianOp Ω ω₁ = -Ω.orthogonalProjectionOnto (F.laplacian u) :=
    Classical.choose_spec (F.neg_orthogonalProjectionOnto_laplacian_mem_range Ω u)
  have hdiff : ω₁ - Kᗮ.starProjection ω₁ ∈ K := by
    rw [K.starProjection_orthogonal_val, sub_sub_cancel]; exact K.starProjection_apply_mem ω₁
  have hL : F.restrictedLaplacianOp Ω (ω₁ - Kᗮ.starProjection ω₁) = 0 := hdiff
  rw [map_sub, sub_eq_zero] at hL; rw [subspaceHarmonicShift, ← hL, hω₁]

/-- Under `SubspaceRelativeCohomologyZero F Ω`, `subspaceHarmonicShift = (L_Ω)⁻¹(-P_Ω(L_F u))`. -/
theorem subspaceHarmonicShift_eq_symm (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (h : F.SubspaceRelativeCohomologyZero Ω) (u : ZeroCochain Fv) :
    F.subspaceHarmonicShift Ω u =
      (F.restrictedLaplacianEquiv Ω h).symm (-Ω.orthogonalProjectionOnto (F.laplacian u)) :=
  (F.restrictedLaplacianOp_bijective Ω h).1 (by
    rw [F.restrictedLaplacianOp_subspaceHarmonicShift Ω u, F.restrictedLaplacianEquiv_apply_symm])

/-- Canonical `Ω`-harmonic extension `u + ω*` of `u`. -/
noncomputable def subspaceHarmonicExtension (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u : ZeroCochain Fv) : ZeroCochain Fv :=
  u + (F.subspaceHarmonicShift Ω u : ZeroCochain Fv)

theorem subspaceHarmonicExtension_def (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (u : ZeroCochain Fv) :
    F.subspaceHarmonicExtension Ω u = u + (F.subspaceHarmonicShift Ω u : ZeroCochain Fv) := by rfl

/-- `F.subspaceHarmonicExtension Ω u` is an `Ω`-harmonic extension of `u`. -/
theorem isSubspaceHarmonicExtension_subspaceHarmonicExtension (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u : ZeroCochain Fv) :
    F.IsSubspaceHarmonicExtension Ω u (F.subspaceHarmonicExtension Ω u) := by
  rw [isSubspaceHarmonicExtension_def]; refine ⟨by simp [subspaceHarmonicExtension_def], ?_⟩
  rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_eq_zero,
    subspaceHarmonicExtension_def, map_add, map_add,
    ← F.restrictedLaplacianOp_eq Ω (F.subspaceHarmonicShift Ω u),
    F.restrictedLaplacianOp_subspaceHarmonicShift Ω u, add_neg_cancel]

/-- Uniqueness of the `Ω`-harmonic extension under `SubspaceRelativeCohomologyZero F Ω`. -/
theorem unique_isSubspaceHarmonicExtension (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (h : F.SubspaceRelativeCohomologyZero Ω) {u x : ZeroCochain Fv}
    (hx : F.IsSubspaceHarmonicExtension Ω u x) : x = F.subspaceHarmonicExtension Ω u := by
  rw [isSubspaceHarmonicExtension_def] at hx; let ω : Ω := ⟨x - u, hx.1⟩
  have hproj0 : Ω.orthogonalProjectionOnto (F.laplacian x) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, ← Submodule.ker_starProjection Ω]
    exact hx.2
  have hLω : F.restrictedLaplacianOp Ω ω = -Ω.orthogonalProjectionOnto (F.laplacian u) := by
    rw [F.restrictedLaplacianOp_eq Ω ω, show (ω : ZeroCochain Fv) = x - u from rfl,
      map_sub, map_sub, hproj0, zero_sub]
  have hω_eq := (F.restrictedLaplacianOp_bijective Ω h).1
    (hLω.trans (F.restrictedLaplacianOp_subspaceHarmonicShift Ω u).symm)
  calc x = u + (ω : ZeroCochain Fv) := by simp [ω]
    _ = F.subspaceHarmonicExtension Ω u := by rw [hω_eq, subspaceHarmonicExtension_def]

/-- Existence and uniqueness of the `Ω`-harmonic extension under `H⁰(G, Ωᗮ; F) = 0`. -/
theorem existsUnique_isSubspaceHarmonicExtension (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω)
    (u : ZeroCochain Fv) : ∃! x : ZeroCochain Fv, F.IsSubspaceHarmonicExtension Ω u x :=
  ⟨F.subspaceHarmonicExtension Ω u, F.isSubspaceHarmonicExtension_subspaceHarmonicExtension Ω u,
    fun _ hx ↦ F.unique_isSubspaceHarmonicExtension Ω h hx⟩

/-- Any global section extending `u` along `Ω` equals `F.subspaceHarmonicExtension Ω u`. -/
theorem subspaceHarmonicExtension_eq_of_coboundary_eq_zero (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω)
    {u x : ZeroCochain Fv} (hx : F.coboundary x = 0) (hxu : x - u ∈ Ω) :
    x = F.subspaceHarmonicExtension Ω u :=
  F.unique_isSubspaceHarmonicExtension Ω h ⟨hxu, by simp [(F.laplacian_eq_zero_iff x).mpr hx]⟩

/-- Subspace-restricted sheaf diffusion flow on `Ω` with boundary forcing `u`. -/
noncomputable def restrictedFlow (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (α t : ℝ) (u : ZeroCochain Fv) (ω₀ : Ω) : Ω :=
  F.subspaceHarmonicShift Ω u +
    NormedSpace.exp (-(α * t) • F.restrictedLaplacianOp Ω) (ω₀ - F.subspaceHarmonicShift Ω u)

theorem restrictedFlow_def (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (α t : ℝ) (u : ZeroCochain Fv) (ω₀ : Ω) :
    F.restrictedFlow Ω α t u ω₀ = F.subspaceHarmonicShift Ω u +
      NormedSpace.exp (-(α * t) • F.restrictedLaplacianOp Ω)
        (ω₀ - F.subspaceHarmonicShift Ω u) := by rfl

@[simp] theorem restrictedFlow_zero (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (α : ℝ) (u : ZeroCochain Fv) (ω₀ : Ω) : F.restrictedFlow Ω α 0 u ω₀ = ω₀ := by
  simp [restrictedFlow_def]

/-- Semigroup property for `restrictedFlow`. -/
theorem restrictedFlow_add (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (α s t : ℝ) (u : ZeroCochain Fv) (ω₀ : Ω) :
    F.restrictedFlow Ω α (s + t) u ω₀ = F.restrictedFlow Ω α s u (F.restrictedFlow Ω α t u ω₀) := by
  rw [restrictedFlow_def, restrictedFlow_def, restrictedFlow_def, add_sub_cancel_left,
    show -(α * (s + t)) = -(α * s) + -(α * t) by ring, ContinuousLinearMap.exp_add_smul_apply]

private lemma restrictedLaplacianOp_sub_shift (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (u : ZeroCochain Fv) (ω : Ω) :
    F.restrictedLaplacianOp Ω (ω - F.subspaceHarmonicShift Ω u) =
      Ω.orthogonalProjectionOnto (F.laplacian (u + (ω : ZeroCochain Fv))) := by
  rw [map_sub, F.restrictedLaplacianOp_subspaceHarmonicShift Ω u, sub_neg_eq_add,
    F.restrictedLaplacianOp_eq Ω, map_add, map_add, add_comm]

/-- `restrictedFlow` solves `dω/dt = -α P_Ω(L_F(u + ω(t)))`. -/
theorem hasDerivAt_restrictedFlow (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (α t : ℝ) (u : ZeroCochain Fv) (ω₀ : Ω) :
    HasDerivAt (fun s ↦ F.restrictedFlow Ω α s u ω₀)
      (-(α • Ω.orthogonalProjectionOnto
        (F.laplacian (u + (F.restrictedFlow Ω α t u ω₀ : ZeroCochain Fv))))) t := by
  let ωStar := F.subspaceHarmonicShift Ω u
  let y : ℝ → Ω := fun s ↦ NormedSpace.exp (-(α * s) • F.restrictedLaplacianOp Ω) (ω₀ - ωStar)
  have hsum : HasDerivAt (fun s ↦ ωStar + y s)
      (0 + -(α • F.restrictedLaplacianOp Ω (y t))) t := (hasDerivAt_const t ωStar).add
    (hasDerivAt_exp_neg_mul_smul (F.restrictedLaplacianOp Ω) α t (ω₀ - ωStar))
  refine (hsum.congr_deriv (zero_add _)).congr_deriv ?_
  rw [show y t = F.restrictedFlow Ω α t u ω₀ - ωStar by simp [y, ωStar, restrictedFlow_def],
    F.restrictedLaplacianOp_sub_shift Ω u]

/-- Forward uniqueness for `dω/dt = -α P_Ω(L_F(u + ω(t)))`. -/
theorem eq_restrictedFlow_of_hasDerivWithinAt (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) {α : ℝ} (u : ZeroCochain Fv) {γ : ℝ → Ω}
    (hcont : ContinuousOn γ (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ
      (-(α • Ω.orthogonalProjectionOnto (F.laplacian (u + (γ t : ZeroCochain Fv)))))
      (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : γ t = F.restrictedFlow Ω α t u (γ 0) := by
  let ωStar := F.subspaceHarmonicShift Ω u; let z : ℝ → Ω := fun s ↦ γ s - ωStar
  have hz_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z ((-(α • F.restrictedLaplacianOp Ω)) (z s)) (Set.Ici s) s := fun s hs ↦ by
    refine ((hderiv s hs).sub (hasDerivWithinAt_const s (Set.Ici s) ωStar)).congr_deriv ?_
    rw [sub_zero, ← F.restrictedLaplacianOp_sub_shift Ω u (γ s)]; simp [z, ωStar]
  have huniq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := -(α • F.restrictedLaplacianOp Ω)) (hcont.sub continuousOn_const) hz_deriv ht
  have heq : z t = NormedSpace.exp (-(α * t) • F.restrictedLaplacianOp Ω) (γ 0 - ωStar) := by
    simpa [z, smul_neg, neg_smul, smul_smul, mul_comm] using huniq
  rw [show γ t = ωStar + z t by simp [z], heq, restrictedFlow_def]

/-- Exponential `L²` convergence rate of `restrictedFlow` to `subspaceHarmonicShift`. -/
theorem norm_restrictedFlow_sub_le (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    (h : F.SubspaceRelativeCohomologyZero Ω) {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (u : ZeroCochain Fv) (ω₀ : Ω) :
    ‖F.restrictedFlow Ω α t u ω₀ - F.subspaceHarmonicShift Ω u‖ ≤
      Real.exp (-α * F.restrictedSpectralGap Ω * t) * ‖ω₀ - F.subspaceHarmonicShift Ω u‖ := by
  rw [restrictedFlow_def, add_sub_cancel_left, F.restrictedSpectralGap_eq_opSpectralGap Ω]
  refine norm_exp_neg_smul_le (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω) hα ht ?_
  rw [F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω, h, Submodule.bot_orthogonal_eq_top]
  trivial

/-- Ambient cochain exponential convergence rate to `subspaceHarmonicExtension`. -/
theorem norm_add_restrictedFlow_sub_subspaceHarmonicExtension_le (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω)
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) (u : ZeroCochain Fv) (ω₀ : Ω) :
    ‖u + (F.restrictedFlow Ω α t u ω₀ : ZeroCochain Fv) - F.subspaceHarmonicExtension Ω u‖ ≤
      Real.exp (-α * F.restrictedSpectralGap Ω * t) *
        ‖(u + (ω₀ : ZeroCochain Fv)) - F.subspaceHarmonicExtension Ω u‖ := by
  have h1 : u + (F.restrictedFlow Ω α t u ω₀ : ZeroCochain Fv) - F.subspaceHarmonicExtension Ω u =
      ((F.restrictedFlow Ω α t u ω₀ - F.subspaceHarmonicShift Ω u : Ω) : ZeroCochain Fv) := by
    rw [subspaceHarmonicExtension_def, Submodule.coe_sub]; abel
  have h2 : (u + (ω₀ : ZeroCochain Fv)) - F.subspaceHarmonicExtension Ω u =
      ((ω₀ - F.subspaceHarmonicShift Ω u : Ω) : ZeroCochain Fv) := by
    rw [subspaceHarmonicExtension_def, Submodule.coe_sub]; abel
  rw [h1, h2, Submodule.norm_coe, Submodule.norm_coe]
  exact F.norm_restrictedFlow_sub_le Ω h hα ht u ω₀

/-- Exponential excess-discord decay along `restrictedFlow`. -/
theorem discord_restrictedFlow_sub_le (F : Sheaf G Fv Fe) (Ω : Submodule ℝ (ZeroCochain Fv))
    {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (u : ZeroCochain Fv) (ω₀ : Ω) :
    F.discord (u + (F.restrictedFlow Ω α t u ω₀ : ZeroCochain Fv)) -
        F.discord (F.subspaceHarmonicExtension Ω u) ≤
      Real.exp (-2 * α * F.restrictedSpectralGap Ω * t) *
        (F.discord (u + (ω₀ : ZeroCochain Fv)) -
          F.discord (F.subspaceHarmonicExtension Ω u)) := by
  have hdiff_discord : ∀ ω : Ω,
      F.discord (u + (ω : ZeroCochain Fv)) - F.discord (F.subspaceHarmonicExtension Ω u) =
        inner ℝ (ω - F.subspaceHarmonicShift Ω u)
          (F.restrictedLaplacianOp Ω (ω - F.subspaceHarmonicShift Ω u)) := fun ω ↦ by
    let xStar := F.subspaceHarmonicExtension Ω u; let d : Ω := ω - F.subspaceHarmonicShift Ω u
    have hx_eq : u + (ω : ZeroCochain Fv) = xStar + (d : ZeroCochain Fv) := by
      simp [xStar, d, subspaceHarmonicExtension_def]
    have hperp : inner ℝ (d : ZeroCochain Fv) (F.laplacian xStar) = 0 := by
      have hmem : F.laplacian xStar ∈ Ωᗮ := by
        rw [← Submodule.ker_starProjection Ω]
        exact (F.isSubspaceHarmonicExtension_subspaceHarmonicExtension Ω u).2
      exact hmem (d : ZeroCochain Fv) d.property
    rw [hx_eq, ← F.inner_laplacian_self (xStar + (d : ZeroCochain Fv)),
      ← F.inner_laplacian_self xStar, map_add, inner_add_left, inner_add_right, inner_add_right,
      ← F.isSymmetric_laplacian.apply_clm xStar (d : ZeroCochain Fv),
      real_inner_comm (d : ZeroCochain Fv) (F.laplacian xStar), hperp,
      F.inner_restrictedLaplacianOp_self Ω d, ← F.inner_laplacian_self (d : ZeroCochain Fv)]; ring
  rw [hdiff_discord (F.restrictedFlow Ω α t u ω₀), hdiff_discord ω₀,
    restrictedFlow_def, add_sub_cancel_left, F.restrictedSpectralGap_eq_opSpectralGap Ω]
  exact pl_decay_quadratic (F.isSymmetric_restrictedLaplacianOp Ω)
    (F.inner_restrictedLaplacianOp_self_nonneg Ω) hα ht (ω₀ - F.subspaceHarmonicShift Ω u)

/-- Convergence of `u + ω(t)` to `subspaceHarmonicExtension` under `H⁰(G, Ωᗮ; F) = 0`. -/
theorem tendsto_restrictedFlow_subspaceHarmonicExtension (F : Sheaf G Fv Fe)
    (Ω : Submodule ℝ (ZeroCochain Fv)) (h : F.SubspaceRelativeCohomologyZero Ω)
    {α : ℝ} (hα : 0 < α) (u : ZeroCochain Fv) (ω₀ : Ω) :
    Tendsto (fun t ↦ u + (F.restrictedFlow Ω α t u ω₀ : ZeroCochain Fv)) atTop
      (𝓝 (F.subspaceHarmonicExtension Ω u)) := by
  have hshift : Tendsto (fun t ↦ F.restrictedFlow Ω α t u ω₀) atTop
      (𝓝 (F.subspaceHarmonicShift Ω u)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have hfun : (fun t ↦ F.restrictedFlow Ω α t u ω₀ - F.subspaceHarmonicShift Ω u) =
        fun t ↦ NormedSpace.exp (-(α * t) • F.restrictedLaplacianOp Ω)
          (ω₀ - F.subspaceHarmonicShift Ω u) := by
      ext t; rw [restrictedFlow_def, add_sub_cancel_left]
    rw [hfun]; refine tendsto_exp_neg_smul_zero (F.isSymmetric_restrictedLaplacianOp Ω)
      (F.inner_restrictedLaplacianOp_self_nonneg Ω) hα ?_
    rw [F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω, h,
      Submodule.bot_orthogonal_eq_top]; trivial
  rw [subspaceHarmonicExtension_def]
  exact tendsto_const_nhds.add (continuous_subtypeVal.continuousAt.tendsto.comp hshift)

end HeatFlowAndSubspace

end Sheaf

section VertexSubset

variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable (Fv : V → Type w₁) {Fe : E → Type w₂}
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]

/-- Subspace of `0`-cochains vanishing on a boundary vertex set `U ⊆ V`. -/
noncomputable def vertexFreeSubspace (U : Set V) : Submodule ℝ (ZeroCochain Fv) where
  carrier := {x : ZeroCochain Fv | ∀ v ∈ U, x v = 0}
  add_mem' hx hy v hv := by simp [hx v hv, hy v hv]
  zero_mem' _ _ := rfl
  smul_mem' c x hx v hv := by simp [hx v hv]

theorem vertexFreeSubspace_def (U : Set V) :
    (vertexFreeSubspace Fv U : Set (ZeroCochain Fv)) =
      {x : ZeroCochain Fv | ∀ v ∈ U, x v = 0} := by rfl

@[simp] theorem mem_vertexFreeSubspace_iff (U : Set V) (x : ZeroCochain Fv) :
    x ∈ vertexFreeSubspace Fv U ↔ ∀ v ∈ U, x v = 0 := Iff.rfl

/-- Orthogonal complement of `vertexFreeSubspace Fv U` consists of cochains supported on `U`. -/
theorem mem_orthogonal_vertexFreeSubspace_iff [Fintype V] (U : Set V) (x : ZeroCochain Fv) :
    x ∈ (vertexFreeSubspace Fv U)ᗮ ↔ ∀ v ∉ U, x v = 0 := by
  classical
  refine ⟨fun hx v hv ↦ ?_, fun hx y hy ↦ ?_⟩
  · let y : ZeroCochain Fv := WithLp.toLp 2 (Pi.single v (x v))
    have hy : y ∈ vertexFreeSubspace Fv U := fun w hw ↦ by
      have hwv : w ≠ v := fun hweq ↦ hv (hweq ▸ hw)
      simp [y, Pi.single_eq_of_ne hwv]
    have hinner := hx y hy; rw [ZeroCochain.inner_eq_sum] at hinner
    have hsingle : (∑ w : V, inner ℝ (y w) (x w)) = inner ℝ (x v) (x v) :=
      (Finset.sum_eq_single v (fun w _ hw ↦ by simp [y, Pi.single_eq_of_ne hw])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [y, Pi.single_eq_same])
    rwa [hsingle, inner_self_eq_zero] at hinner
  · rw [ZeroCochain.inner_eq_sum]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ U <;> [simp [hy v hv]; simp [hx v hv]]

/-- Orthogonal projection onto `vertexFreeSubspace Fv U` vanishes on `U`. -/
theorem starProjection_vertexFreeSubspace_apply_of_mem [Fintype V]
    [∀ v, FiniteDimensional ℝ (Fv v)] (U : Set V) (x : ZeroCochain Fv) {v : V} (hv : v ∈ U) :
    ((vertexFreeSubspace Fv U).starProjection x) v = 0 :=
  (vertexFreeSubspace Fv U).starProjection_apply_mem x v hv

/-- Orthogonal projection onto `vertexFreeSubspace Fv U` fixes values outside `U`. -/
theorem starProjection_vertexFreeSubspace_apply_of_not_mem [Fintype V]
    [∀ v, FiniteDimensional ℝ (Fv v)] (U : Set V) (x : ZeroCochain Fv) {v : V} (hv : v ∉ U) :
    ((vertexFreeSubspace Fv U).starProjection x) v = x v := by
  have hsub := (vertexFreeSubspace Fv U).sub_starProjection_mem_orthogonal x
  rw [mem_orthogonal_vertexFreeSubspace_iff] at hsub; exact (sub_eq_zero.mp (hsub v hv)).symm

variable {Fv}

namespace Sheaf

section VertexCohomology

variable [Fintype V] [Fintype E] [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]

/-- Vanishing relative zeroth cohomology `H⁰(G, U; F) = 0` relative to `U ⊆ V`. -/
def RelativeCohomologyZero (F : Sheaf G Fv Fe) (U : Set V) : Prop :=
  F.SubspaceRelativeCohomologyZero (vertexFreeSubspace Fv U)

/-- Elementwise characterization of `RelativeCohomologyZero`. -/
theorem relativeCohomologyZero_iff (F : Sheaf G Fv Fe) (U : Set V) :
    F.RelativeCohomologyZero U ↔
      ∀ x : ZeroCochain Fv, F.coboundary x = 0 → (∀ v ∈ U, x v = 0) → x = 0 := by
  rw [RelativeCohomologyZero, F.subspaceRelativeCohomologyZero_iff]
  exact ⟨fun h x hx hU ↦ h x hU hx, fun h x hU hx ↦ h x hx hU⟩

end VertexCohomology

section VertexHarmonic

variable [Fintype V] [Fintype E] [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
variable [∀ e, CompleteSpace (Fe e)]

/-- Harmonic extension of `u` from `U ⊆ V`: `x|_U = u|_U` and `(L_F x)_v = 0` for `v ∉ U`. -/
def IsHarmonicExtension (F : Sheaf G Fv Fe) (U : Set V) (u x : ZeroCochain Fv) : Prop :=
  (∀ v ∈ U, x v = u v) ∧ ∀ v ∉ U, (F.laplacian x) v = 0

theorem isHarmonicExtension_def (F : Sheaf G Fv Fe) (U : Set V) (u x : ZeroCochain Fv) :
    F.IsHarmonicExtension U u x ↔ (∀ v ∈ U, x v = u v) ∧ ∀ v ∉ U, (F.laplacian x) v = 0 := Iff.rfl

/-- Equivalence between vertex-subset and `vertexFreeSubspace` harmonic extensions. -/
theorem isHarmonicExtension_iff_isSubspaceHarmonicExtension (F : Sheaf G Fv Fe) (U : Set V)
    (u x : ZeroCochain Fv) :
    F.IsHarmonicExtension U u x ↔ F.IsSubspaceHarmonicExtension (vertexFreeSubspace Fv U) u x := by
  rw [isHarmonicExtension_def, isSubspaceHarmonicExtension_def, mem_vertexFreeSubspace_iff,
    ← mem_orthogonal_vertexFreeSubspace_iff Fv U,
    ← Submodule.ker_starProjection (vertexFreeSubspace Fv U), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  exact and_congr (forall₂_congr fun v _ ↦ by simp [sub_eq_zero]) Iff.rfl

/-- Variational characterization of vertex-subset harmonic extensions. -/
theorem isHarmonicExtension_iff_isMinOn_discord (F : Sheaf G Fv Fe) (U : Set V)
    (u x : ZeroCochain Fv) :
    F.IsHarmonicExtension U u x ↔
      (∀ v ∈ U, x v = u v) ∧ IsMinOn F.discord {y : ZeroCochain Fv | ∀ v ∈ U, y v = u v} x := by
  rw [F.isHarmonicExtension_iff_isSubspaceHarmonicExtension U u x,
    F.isSubspaceHarmonicExtension_iff_isMinOn_discord, mem_vertexFreeSubspace_iff,
    show {y : ZeroCochain Fv | y - u ∈ vertexFreeSubspace Fv U} =
      {y : ZeroCochain Fv | ∀ v ∈ U, y v = u v} by
      ext y; simp only [Set.mem_ofPred_eq, mem_vertexFreeSubspace_iff, PiLp.sub_apply, sub_eq_zero]]
  exact and_congr (forall₂_congr fun v _ ↦ by simp [sub_eq_zero]) Iff.rfl

/-- Canonical harmonic extension of `u` from `U ⊆ V`. -/
noncomputable def harmonicExtension (F : Sheaf G Fv Fe) (U : Set V) (u : ZeroCochain Fv) :
    ZeroCochain Fv := F.subspaceHarmonicExtension (vertexFreeSubspace Fv U) u

theorem harmonicExtension_def (F : Sheaf G Fv Fe) (U : Set V) (u : ZeroCochain Fv) :
    F.harmonicExtension U u = F.subspaceHarmonicExtension (vertexFreeSubspace Fv U) u := by rfl

/-- `F.harmonicExtension U u` is a harmonic extension of `u` from `U`. -/
theorem isHarmonicExtension_harmonicExtension (F : Sheaf G Fv Fe) (U : Set V)
    (u : ZeroCochain Fv) : F.IsHarmonicExtension U u (F.harmonicExtension U u) :=
  (F.isHarmonicExtension_iff_isSubspaceHarmonicExtension U u _).mpr
    (F.isSubspaceHarmonicExtension_subspaceHarmonicExtension (vertexFreeSubspace Fv U) u)

/-- Uniqueness of the harmonic extension from `U` when `H⁰(G, U; F) = 0`. -/
theorem unique_isHarmonicExtension (F : Sheaf G Fv Fe) (U : Set V)
    (h : F.RelativeCohomologyZero U) {u x : ZeroCochain Fv}
    (hx : F.IsHarmonicExtension U u x) : x = F.harmonicExtension U u :=
  F.unique_isSubspaceHarmonicExtension (vertexFreeSubspace Fv U) h
    ((F.isHarmonicExtension_iff_isSubspaceHarmonicExtension U u x).mp hx)

/-- Existence and uniqueness of the harmonic extension from `U` under `H⁰(G, U; F) = 0`. -/
theorem existsUnique_isHarmonicExtension_of_relativeCohomologyZero (F : Sheaf G Fv Fe)
    (U : Set V) (h : F.RelativeCohomologyZero U) (u : ZeroCochain Fv) :
    ∃! x : ZeroCochain Fv, F.IsHarmonicExtension U u x :=
  ⟨F.harmonicExtension U u, F.isHarmonicExtension_harmonicExtension U u,
    fun _ hx ↦ F.unique_isHarmonicExtension U h hx⟩

/-- Any global section agreeing with `u` on `U` equals `F.harmonicExtension U u`. -/
theorem harmonicExtension_eq_of_coboundary_eq_zero (F : Sheaf G Fv Fe) (U : Set V)
    (h : F.RelativeCohomologyZero U) {u x : ZeroCochain Fv}
    (hx : F.coboundary x = 0) (hxU : ∀ v ∈ U, x v = u v) : x = F.harmonicExtension U u :=
  F.subspaceHarmonicExtension_eq_of_coboundary_eq_zero (vertexFreeSubspace Fv U) h hx
    (fun v hv ↦ sub_eq_zero.mpr (hxU v hv))

/-- Boundary coordinates stay fixed at `u` along the vertex-restricted heat flow. -/
theorem add_restrictedFlow_vertexFreeSubspace_apply_of_mem (F : Sheaf G Fv Fe) (U : Set V)
    (α t : ℝ) (u : ZeroCochain Fv) (ω₀ : vertexFreeSubspace Fv U) {v : V} (hv : v ∈ U) :
    (u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv)) v = u v := by
  simp [(F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀).property v hv]

/-- Free-vertex coordinates evolve by `d/dt x_v(t) = -α (L_F x(t))_v` for `v ∉ U`. -/
theorem hasDerivAt_add_restrictedFlow_vertexFreeSubspace_of_not_mem (F : Sheaf G Fv Fe)
    (U : Set V) (α t : ℝ) (u : ZeroCochain Fv) (ω₀ : vertexFreeSubspace Fv U) {v : V}
    (hv : v ∉ U) : HasDerivAt
      (fun s ↦ (u + (F.restrictedFlow (vertexFreeSubspace Fv U) α s u ω₀ : ZeroCochain Fv)) v)
      (-(α • (F.laplacian
        (u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv))) v)) t := by
  let evalCLM : ZeroCochain Fv →L[ℝ] Fv v := (ContinuousLinearMap.proj (R := ℝ) (φ := Fv) v).comp
    (WithLp.linearEquiv 2 ℝ (∀ w, Fv w)).toContinuousLinearEquiv.toContinuousLinearMap
  have hamb := (hasDerivAt_const t u).add
    ((vertexFreeSubspace Fv U).subtypeL.hasFDerivAt.comp_hasDerivAt t
      (F.hasDerivAt_restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀))
  refine (evalCLM.hasFDerivAt.comp_hasDerivAt t hamb).congr_deriv ?_
  have hproj := starProjection_vertexFreeSubspace_apply_of_not_mem Fv U
    (F.laplacian (u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv))) hv
  simpa [evalCLM, Submodule.coe_orthogonalProjectionOnto_apply] using
    congrArg (fun z : Fv v ↦ -(α • z)) hproj

/-- Hansen–Ghrist convergence of vertex-subset restricted diffusion to `harmonicExtension`. -/
theorem tendsto_vertexRestrictedFlow_harmonicExtension (F : Sheaf G Fv Fe) (U : Set V)
    (h : F.RelativeCohomologyZero U) {α : ℝ} (hα : 0 < α) (u : ZeroCochain Fv)
    (ω₀ : vertexFreeSubspace Fv U) :
    Tendsto (fun t ↦ u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv))
      atTop (𝓝 (F.harmonicExtension U u)) :=
  F.tendsto_restrictedFlow_subspaceHarmonicExtension (vertexFreeSubspace Fv U) h hα u ω₀

end VertexHarmonic

end Sheaf

end VertexSubset

section Witnesses

/-- On `twoVertexConstantSheaf`, fixing vertex `0` kills relative zeroth cohomology. -/
theorem twoVertexConstantSheaf_relativeCohomologyZero :
    twoVertexConstantSheaf.RelativeCohomologyZero ({0} : Set (Fin 2)) := by
  rw [Sheaf.relativeCohomologyZero_iff]; intro x hx hx0
  have hmem := (mem_globalSections_twoVertexConstantSheaf_iff x).mp
    ((twoVertexConstantSheaf.mem_globalSections_iff x).mpr hx)
  have h0 : x 0 = 0 := hx0 0 (Set.mem_singleton 0)
  ext i; fin_cases i <;> [exact h0; exact hmem.symm.trans h0]

/-- Characterization of harmonic extensions on `twoVertexConstantSheaf` relative to `{0}`. -/
theorem isHarmonicExtension_twoVertexConstantSheaf_iff
    (u x : ZeroCochain (fun _ : Fin 2 ↦ ℝ)) :
    twoVertexConstantSheaf.IsHarmonicExtension ({0} : Set (Fin 2)) u x ↔
      x 0 = u 0 ∧ x 1 = u 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have h0 : x 0 = u 0 := hx.1 0 (Set.mem_singleton 0)
    have h1 : (twoVertexConstantSheaf.laplacian x) 1 = 0 := hx.2 1 (by simp)
    rw [twoVertexConstantSheaf.laplacian_apply, Fintype.sum_unique] at h1
    have hid : (LinearMap.id (R := ℝ) (M := ℝ)).toContinuousLinearMap.adjoint =
        ContinuousLinearMap.id ℝ ℝ := by
      ext; refine ext_inner_left ℝ fun w ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]; rfl
    have hs : twoVertexConstantSheaf.srcIncMap 1 () = 0 :=
      twoVertexConstantSheaf.srcIncMap_of_ne (by rw [twoVertexGraph_src]; decide)
    have ht : twoVertexConstantSheaf.tgtIncMap 1 () =
        (LinearMap.id (R := ℝ) (M := ℝ)).toContinuousLinearMap := by
      rw [← twoVertexGraph_tgt (), Sheaf.tgtIncMap_tgt, twoVertexConstantSheaf_tgtMap]
    simp only [hs, ht, map_zero, zero_apply, sub_zero, hid, ContinuousLinearMap.id_apply,
      Sheaf.coboundary_apply, twoVertexGraph_tgt, twoVertexGraph_src,
      twoVertexConstantSheaf_tgtMap, twoVertexConstantSheaf_srcMap, LinearMap.id_apply,
      sub_eq_zero] at h1
    exact ⟨h0, h1.trans h0⟩
  · have hLx : twoVertexConstantSheaf.laplacian x = 0 :=
      (twoVertexConstantSheaf.mem_globalSections_iff_laplacian_eq_zero x).mp
        ((mem_globalSections_twoVertexConstantSheaf_iff x).mpr (h0.trans h1.symm))
    exact ⟨fun v hv ↦ by rw [Set.mem_singleton_iff.mp hv, h0], fun v _ ↦ by simp [hLx]⟩

/-- Explicit coordinates of the canonical harmonic extension on `twoVertexConstantSheaf`. -/
theorem twoVertexConstantSheaf_harmonicExtension_apply (u : ZeroCochain (fun _ : Fin 2 ↦ ℝ)) :
    (twoVertexConstantSheaf.harmonicExtension ({0} : Set (Fin 2)) u) 0 = u 0 ∧
      (twoVertexConstantSheaf.harmonicExtension ({0} : Set (Fin 2)) u) 1 = u 0 :=
  (isHarmonicExtension_twoVertexConstantSheaf_iff u _).mp
    (twoVertexConstantSheaf.isHarmonicExtension_harmonicExtension ({0} : Set (Fin 2)) u)

/-- Exact spectral gap `λ₁ = 2` for `twoVertexConstantSheaf`. -/
theorem twoVertexConstantSheaf_spectralGap_eq : twoVertexConstantSheaf.spectralGap = 2 := by
  let z₀ : ZeroCochain (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2))
  have hz₀_mem : z₀ ∈ twoVertexConstantSheaf.globalSectionsᗮ := fun x hx ↦ by
    rw [mem_globalSections_twoVertexConstantSheaf_iff] at hx
    rw [ZeroCochain.inner_eq_sum, Fin.sum_univ_two]; simp [z₀, hx]
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z₀) zero_le_one, one_pow, ZeroCochain.norm_sq_eq_sum,
      Fin.sum_univ_two]
    simp [z₀, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hz₀_disc : twoVertexConstantSheaf.discord z₀ = 2 := by
    rw [Sheaf.discord_eq_sum, Fintype.sum_unique]
    simp only [Sheaf.coboundary_apply, twoVertexGraph_tgt, twoVertexGraph_src,
      twoVertexConstantSheaf_tgtMap, twoVertexConstantSheaf_srcMap, LinearMap.id_apply, z₀,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsqrt]; norm_num
  have hset : {μ : ℝ | ∃ z ∈ twoVertexConstantSheaf.globalSectionsᗮ,
      ‖z‖ = 1 ∧ twoVertexConstantSheaf.discord z = μ} = {2} := by
    ext μ; refine ⟨?_, fun hμ ↦ ?_⟩
    · rintro ⟨z, hz, hz1, rfl⟩
      have hsum0 : z 0 + z 1 = 0 := by
        have hi := hz (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
          ((mem_globalSections_twoVertexConstantSheaf_iff _).mpr rfl)
        rw [ZeroCochain.inner_eq_sum, Fin.sum_univ_two] at hi; simpa using hi
      have hz_sq : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by
        have hn := congrArg (· ^ 2) hz1; rw [ZeroCochain.norm_sq_eq_sum, Fin.sum_univ_two] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      rw [Set.mem_singleton_iff, Sheaf.discord_eq_sum, Fintype.sum_unique]
      simp only [Sheaf.coboundary_apply, twoVertexGraph_tgt, twoVertexGraph_src,
        twoVertexConstantSheaf_tgtMap, twoVertexConstantSheaf_srcMap, LinearMap.id_apply,
        Real.norm_eq_abs, sq_abs]; nlinarith
    · rw [Set.mem_singleton_iff.mp hμ]; exact ⟨z₀, hz₀_mem, hz₀_norm, hz₀_disc⟩
  rw [Sheaf.spectralGap_def, hset, csInf_singleton]

/-- Exact restricted spectral gap `λ₁(Ω) = 1` for `twoVertexConstantSheaf` relative to `{0}`. -/
theorem twoVertexConstantSheaf_restrictedSpectralGap_eq :
    twoVertexConstantSheaf.restrictedSpectralGap
      (vertexFreeSubspace (fun _ : Fin 2 ↦ ℝ) ({0} : Set (Fin 2))) = 1 := by
  let Ω := vertexFreeSubspace (fun _ : Fin 2 ↦ ℝ) ({0} : Set (Fin 2))
  let ω₁ : Ω := ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1),
    fun v hv ↦ by simp [Set.mem_singleton_iff.mp hv]⟩
  have hω₁_mem : ω₁ ∈
      (LinearMap.ker (twoVertexConstantSheaf.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ := by
    rw [twoVertexConstantSheaf.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω,
      twoVertexConstantSheaf_relativeCohomologyZero, Submodule.bot_orthogonal_eq_top]; trivial
  have hω₁_norm : ‖ω₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg ω₁) zero_le_one, one_pow, ← Submodule.norm_coe ω₁,
      ZeroCochain.norm_sq_eq_sum, Fin.sum_univ_two]; simp [ω₁]
  have hω₁_inner : inner ℝ ω₁ (twoVertexConstantSheaf.restrictedLaplacianOp Ω ω₁) = 1 := by
    rw [twoVertexConstantSheaf.inner_restrictedLaplacianOp_self Ω ω₁, Sheaf.discord_eq_sum,
      Fintype.sum_unique]; simp [ω₁]
  have hset : {μ : ℝ | ∃ ω : Ω,
      ω ∈ (LinearMap.ker (twoVertexConstantSheaf.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ ∧
        ‖ω‖ = 1 ∧ inner ℝ ω (twoVertexConstantSheaf.restrictedLaplacianOp Ω ω) = μ} = {1} := by
    ext μ; refine ⟨?_, fun hμ ↦ ?_⟩
    · rintro ⟨ω, _, hω1, rfl⟩
      rw [Set.mem_singleton_iff, twoVertexConstantSheaf.inner_restrictedLaplacianOp_self Ω ω,
        Sheaf.discord_eq_sum, Fintype.sum_unique]
      have h0 : (ω : ZeroCochain (fun _ : Fin 2 ↦ ℝ)) 0 = 0 := ω.property 0 (Set.mem_singleton 0)
      have hsq : ((ω : ZeroCochain (fun _ : Fin 2 ↦ ℝ)) 1) ^ 2 = 1 := by
        have hn := congrArg (· ^ 2) hω1
        rw [← Submodule.norm_coe ω, ZeroCochain.norm_sq_eq_sum, Fin.sum_univ_two, h0] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      simp [h0, hsq]
    · rw [Set.mem_singleton_iff.mp hμ]; exact ⟨ω₁, hω₁_mem, hω₁_norm, hω₁_inner⟩
  rw [Sheaf.restrictedSpectralGap_def, hset, csInf_singleton]

/-- Combined non-vacuity witness on `twoVertexConstantSheaf`. -/
theorem exists_twoVertexConstantSheaf_diffusion_witness
    (u : ZeroCochain (fun _ : Fin 2 ↦ ℝ))
    (ω₀ : vertexFreeSubspace (fun _ : Fin 2 ↦ ℝ) ({0} : Set (Fin 2))) :
    0 < twoVertexConstantSheaf.spectralGap ∧
      0 < twoVertexConstantSheaf.restrictedSpectralGap
        (vertexFreeSubspace (fun _ : Fin 2 ↦ ℝ) ({0} : Set (Fin 2))) ∧
      Tendsto (fun t ↦ twoVertexConstantSheaf.heatFlow 1 t u) atTop
        (𝓝 (twoVertexConstantSheaf.globalSections.starProjection u)) ∧
      Tendsto (fun t ↦ u + (twoVertexConstantSheaf.restrictedFlow
          (vertexFreeSubspace (fun _ : Fin 2 ↦ ℝ) ({0} : Set (Fin 2))) 1 t u ω₀ :
            ZeroCochain (fun _ : Fin 2 ↦ ℝ)))
        atTop (𝓝 (twoVertexConstantSheaf.harmonicExtension ({0} : Set (Fin 2)) u)) :=
  ⟨by rw [twoVertexConstantSheaf_spectralGap_eq]; norm_num,
    by rw [twoVertexConstantSheaf_restrictedSpectralGap_eq]; norm_num,
    twoVertexConstantSheaf.tendsto_heatFlow_starProjection zero_lt_one u,
    twoVertexConstantSheaf.tendsto_vertexRestrictedFlow_harmonicExtension
      ({0} : Set (Fin 2)) twoVertexConstantSheaf_relativeCohomologyZero zero_lt_one u ω₀⟩

end Witnesses

end CellularSheaf
