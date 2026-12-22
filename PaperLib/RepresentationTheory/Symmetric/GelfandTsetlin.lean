module

public import PaperLib.RepresentationTheory.Symmetric.Alternating
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Unitary

/-!
# Orthogonal Realizations, Gelfand–Tsetlin Eigenbases, and Content-Sum Bounds

This module constructs orthogonal Euclidean realizations of finite-dimensional real representations
of finite groups, establishes canonical spectral and Rayleigh-quotient invariance for symmetric
group-algebra averages across orthogonal realizations, constructs the **Gelfand–Tsetlin orthonormal
eigenbasis** of the real Specht module `TauCeti.spechtModuleℝ` diagonalizing all Jucys–Murphy
elements $J_0, \dots, J_{n-1}$, and proves the Frobenius complete-graph content-sum bound for
arbitrary Young diagrams.

## Main declarations

* `Representation.exists_orthogonal_euclideanSpace`: Weyl-averaged orthogonal realization of any
  finite-dimensional real representation of a finite group on `EuclideanSpace ℝ (Fin d)`
  (`d = Module.finrank ℝ V`).
* `Representation.isSymmetric_sum_of_orthogonal`,
  `Representation.hasEigenvalue_sum_iff_of_equiv`,
  `Representation.sSup_rayleigh_sum_eq_of_equiv`,
  `Representation.sInf_rayleigh_sum_eq_of_equiv`: symmetry of inversion-invariant real group-algebra
  averages and canonical invariance of eigenvalues and extremal unit-sphere Rayleigh quotients
  across equivariant orthogonal realizations.
* `TauCeti.asAlgebraHom_transpositionSum_spechtModuleℝ`,
  `Equiv.Perm.jucysMurphy_last_eq_transpositionSum_sub`: real scalar action of the central
  transposition sum $T_n$ on `TauCeti.spechtModuleℝ` and the inductive Jucys–Murphy difference
  identity $J_{n} = T_{n+1} - \iota_n(T_n)$.
* `TauCeti.exists_gelfandTsetlin_orthonormalBasis`,
  `TauCeti.exists_spechtOrthogonalRep_gelfandTsetlin`,
  `TauCeti.spechtOrthogonalRep`,
  `TauCeti.spechtOrthogonalRep_isOrthogonal`,
  `TauCeti.nonempty_equiv_spechtOrthogonalRep`,
  `TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun`,
  `TauCeti.spechtOrthogonalRep_asAlgebraHom_linearComb_jucysMurphy_basisFun`: Gelfand–Tsetlin
  orthonormal eigenbasis of any orthogonal realization of `TauCeti.spechtModuleℝ` and canonical
  orthogonal model on `EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))`
  simultaneously diagonalizing all Jucys–Murphy elements with eigenvalues given by cell contents
  $c(T^{-1}(k))$.
* `YoungDiagram.two_mul_contentSum_le_card_mul_rowLen_sub_one`,
  `YoungDiagram.card_mul_sub_rowLen_le_two_mul_choose_sub_contentSum`,
  `YoungDiagram.card_mul_sub_rowLen_div_two_le_choose_sub_contentSum`: Frobenius complete-graph
  content-sum bounds for all Young diagrams (including `⊥`).
* `TauCeti.jucysMurphy_eigenvalues_singletonSecondRow_one`: concrete separation witness on $S_3$
  for $\lambda = (2, 1)$, exhibiting the two standard Young tableaux with distinct Jucys–Murphy
  content vectors $(0, 1, -1)$ and $(0, -1, 1)$.
-/

public section

open scoped BigOperators InnerProductSpace MonoidAlgebra

/-! ### Part 1: Orthogonal Realizations and Canonical Spectral Invariance -/

namespace Representation

section OrthogonalRealization

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Weyl-averaged orthogonal realization on Euclidean space.** Every finite-dimensional real
representation `ρ` of a finite group `G` is equivalent to an orthogonal representation `σ` on
`EuclideanSpace ℝ (Fin (Module.finrank ℝ V))`. -/
theorem exists_orthogonal_euclideanSpace (ρ : Representation ℝ G V) :
    ∃ (σ : Representation ℝ G (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))))
      (e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      (∀ g x y, ⟪σ g x, σ g y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      (∀ g x, e (ρ g x) = σ g (e x)) := by
  let b := Module.finBasis ℝ V
  let e₀ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  let π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    ContRepresentation.ofMonoidHom
      { toFun g := LinearMap.toContinuousLinearMap (e₀.conj (ρ g))
        map_one' := by ext x; simp
        map_mul' g h := by ext x; simp }
  obtain ⟨u, hu⟩ := π.exists_isUnitary_congr_of_finite
  let σCont := ContinuousLinearEquiv.congr u π
  refine ⟨σCont.toRepresentation, e₀.trans u.toLinearEquiv, fun g x y ↦ hu.inner_map_map g x y,
    fun g x ↦ ?_⟩
  change u (e₀ (ρ g x)) = (ContinuousLinearEquiv.congr u π g) (u (e₀ x))
  rw [ContinuousLinearEquiv.congr_apply, u.symm_apply_apply]
  change u (e₀ (ρ g x)) = u (e₀ (ρ g (e₀.symm (e₀ x))))
  rw [e₀.symm_apply_apply]

end OrthogonalRealization

section SymmetricOperatorInvariance

variable {G E₁ E₂ : Type*} [Group G] [Fintype G]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- For an orthogonal real representation `ρ` of a finite group `G` and symmetric weights
`c : G → ℝ` (`c g⁻¹ = c g`), the weighted group average `∑ g, c g • ρ g` is a symmetric linear
operator. -/
theorem isSymmetric_sum_of_orthogonal (ρ : Representation ℝ G E₁)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (c : G → ℝ) (hc : ∀ g, c g⁻¹ = c g) :
    (∑ g : G, c g • ρ g).IsSymmetric := by
  let a : ℝ[G] := ∑ g : G, MonoidAlgebra.single g (c g)
  have ha : ∀ g : G, a.coeff g⁻¹ = star (a.coeff g) := fun g ↦ by
    classical
    simp [a, MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, hc g]
  have hsum : ∑ g : G, c g • ρ g = ρ.asAlgebraHom a := by
    simp [a, map_sum, Representation.asAlgebraHom_single]
  rw [hsum]
  exact ρ.isSymmetric_asAlgebraHom hρ ha

/-- Two equivariant real representations produce conjugate weighted averages `∑ g, c g • ρ g`,
hence identical eigenvalues for every weight function `c : G → ℝ`. -/
theorem hasEigenvalue_sum_iff_of_equiv {ρ₁ : Representation ℝ G E₁} {ρ₂ : Representation ℝ G E₂}
    (e : E₁ ≃ₗ[ℝ] E₂) (he : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x)) (c : G → ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (∑ g : G, c g • ρ₁ g) μ ↔
      Module.End.HasEigenvalue (∑ g : G, c g • ρ₂ g) μ := by
  have hconj : ∀ x : E₁, e ((∑ g : G, c g • ρ₁ g) x) = (∑ g : G, c g • ρ₂ g) (e x) := fun x ↦ by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, he]
  constructor
  · intro hμ
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨?_, by simp [hv_ne]⟩
    rw [Module.End.mem_eigenspace_iff, ← hconj v, hv_eig, map_smul]
  · intro hμ
    obtain ⟨w, hw_eig, hw_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hw_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm w) ⟨?_, by simp [hw_ne]⟩
    rw [Module.End.mem_eigenspace_iff]
    apply e.injective
    rw [hconj, e.apply_symm_apply, hw_eig, map_smul, e.apply_symm_apply]

private theorem sSup_unit_rayleigh_eq_sSup_eigenvalues [FiniteDimensional ℝ E₁] [Nontrivial E₁]
    {T : E₁ →ₗ[ℝ] E₁} (hT : T.IsSymmetric) :
    sSup ((fun v : E₁ ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere 0 1) =
      sSup {μ : ℝ | Module.End.HasEigenvalue T μ} := by
  let T' : E₁ →L[ℝ] E₁ := LinearMap.toContinuousLinearMap T
  have hT'_eq : ∀ v : E₁, T' v = T v := fun _ ↦ rfl
  have hset : (fun v : E₁ ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere 0 1 =
      T'.rayleighQuotient '' Metric.sphere 0 1 := by
    ext r
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
    refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hT'_eq, hv, real_inner_comm]
  have hbdd_sph : BddAbove (T'.rayleighQuotient '' Metric.sphere 0 1) := by
    refine ⟨‖T'‖, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    exact (le_abs_self _).trans (T'.rayleighQuotient_le_norm v)
  have hbdd_eig : BddAbove {μ : ℝ | Module.End.HasEigenvalue T μ} := by
    refine ⟨‖T'‖, fun μ hμ ↦ ?_⟩
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    have hray : T'.rayleighQuotient v = μ := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hT'_eq, hv_eig, inner_smul_left, hnorm]
    rw [← hray]
    exact (le_abs_self _).trans (T'.rayleighQuotient_le_norm v)
  rw [hset]
  apply le_antisymm
  · have heig := hT.hasEigenvalue_iSup_of_finiteDimensional
    have hiSup : (⨆ x : {x : E₁ // x ≠ 0}, RCLike.re ⟪T x, x⟫_ℝ / ‖(x : E₁)‖ ^ 2) =
        sSup (T'.rayleighQuotient '' Metric.sphere 0 1) := by
      have h1 : (⨆ x : {x : E₁ // x ≠ 0}, RCLike.re ⟪T x, x⟫_ℝ / ‖(x : E₁)‖ ^ 2) =
          ⨆ x : {x : E₁ // x ≠ 0}, T'.rayleighQuotient x := rfl
      rw [h1, T'.iSup_rayleigh_eq_iSup_rayleigh_sphere zero_lt_one, ← sSup_image']
    rw [← hiSup]
    exact le_csSup hbdd_eig heig
  · refine csSup_le ⟨_, hT.hasEigenvalue_iSup_of_finiteDimensional⟩ fun μ hμ ↦ ?_
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    let u : E₁ := ‖v‖⁻¹ • v
    have hu_sph : u ∈ Metric.sphere (0 : E₁) 1 := by
      simp [u, norm_smul, hv_ne]
    have hTu : T u = μ • u := by
      rw [show T u = ‖v‖⁻¹ • T v from map_smul T ‖v‖⁻¹ v, hv_eig, smul_comm]
    have hnormu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_val : T'.rayleighQuotient u = μ := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hT'_eq, hTu, inner_smul_left, hnormu]
    rw [← hu_val]
    exact le_csSup hbdd_sph ⟨u, hu_sph, rfl⟩

private theorem sInf_unit_rayleigh_eq_sInf_eigenvalues [FiniteDimensional ℝ E₁] [Nontrivial E₁]
    {T : E₁ →ₗ[ℝ] E₁} (hT : T.IsSymmetric) :
    sInf ((fun v : E₁ ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere 0 1) =
      sInf {μ : ℝ | Module.End.HasEigenvalue T μ} := by
  let T' : E₁ →L[ℝ] E₁ := LinearMap.toContinuousLinearMap T
  have hT'_eq : ∀ v : E₁, T' v = T v := fun _ ↦ rfl
  have hset : (fun v : E₁ ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere 0 1 =
      T'.rayleighQuotient '' Metric.sphere 0 1 := by
    ext r
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
    refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hT'_eq, hv, real_inner_comm]
  have hbdd_sph : BddBelow (T'.rayleighQuotient '' Metric.sphere 0 1) := by
    refine ⟨-‖T'‖, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    exact neg_le_of_abs_le (T'.rayleighQuotient_le_norm v)
  have hbdd_eig : BddBelow {μ : ℝ | Module.End.HasEigenvalue T μ} := by
    refine ⟨-‖T'‖, fun μ hμ ↦ ?_⟩
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    have hray : T'.rayleighQuotient v = μ := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hT'_eq, hv_eig, inner_smul_left, hnorm]
    rw [← hray]
    exact neg_le_of_abs_le (T'.rayleighQuotient_le_norm v)
  rw [hset]
  apply le_antisymm
  · refine le_csInf ⟨_, hT.hasEigenvalue_iInf_of_finiteDimensional⟩ fun μ hμ ↦ ?_
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    let u : E₁ := ‖v‖⁻¹ • v
    have hu_sph : u ∈ Metric.sphere (0 : E₁) 1 := by
      simp [u, norm_smul, hv_ne]
    have hTu : T u = μ • u := by
      rw [show T u = ‖v‖⁻¹ • T v from map_smul T ‖v‖⁻¹ v, hv_eig, smul_comm]
    have hnormu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_val : T'.rayleighQuotient u = μ := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hT'_eq, hTu, inner_smul_left, hnormu]
    rw [← hu_val]
    exact csInf_le hbdd_sph ⟨u, hu_sph, rfl⟩
  · have heig := hT.hasEigenvalue_iInf_of_finiteDimensional
    have hiInf : (⨅ x : {x : E₁ // x ≠ 0}, RCLike.re ⟪T x, x⟫_ℝ / ‖(x : E₁)‖ ^ 2) =
        sInf (T'.rayleighQuotient '' Metric.sphere 0 1) := by
      have h1 : (⨅ x : {x : E₁ // x ≠ 0}, RCLike.re ⟪T x, x⟫_ℝ / ‖(x : E₁)‖ ^ 2) =
          ⨅ x : {x : E₁ // x ≠ 0}, T'.rayleighQuotient x := rfl
      rw [h1, T'.iInf_rayleigh_eq_iInf_rayleigh_sphere zero_lt_one, ← sInf_image']
    rw [← hiInf]
    exact csInf_le hbdd_eig heig

/-- **Canonical invariance of the maximum Rayleigh quotient across orthogonal realizations.**
If `ρ₁` and `ρ₂` are equivariant finite-dimensional orthogonal real representations of a finite
group `G`, then for any symmetric weight function `c : G → ℝ` (`c g⁻¹ = c g`), the operators
`∑ g, c g • ρ₁ g` and `∑ g, c g • ρ₂ g` have the same supremum Rayleigh quotient on the unit
sphere. -/
theorem sSup_rayleigh_sum_eq_of_equiv [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {ρ₁ : Representation ℝ G E₁} {ρ₂ : Representation ℝ G E₂}
    (hρ₁ : ∀ g x y, ⟪ρ₁ g x, ρ₁ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hρ₂ : ∀ g x y, ⟪ρ₂ g x, ρ₂ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (e : E₁ ≃ₗ[ℝ] E₂) (he : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x))
    (c : G → ℝ) (hc : ∀ g, c g⁻¹ = c g) :
    sSup ((fun v : E₁ ↦ ⟪v, (∑ g : G, c g • ρ₁ g) v⟫_ℝ) '' Metric.sphere 0 1) =
      sSup ((fun v : E₂ ↦ ⟪v, (∑ g : G, c g • ρ₂ g) v⟫_ℝ) '' Metric.sphere 0 1) := by
  rcases subsingleton_or_nontrivial E₁ with hsub | hnt
  · have : Subsingleton E₂ := e.symm.toEquiv.subsingleton
    have h1 : Metric.sphere (0 : E₁) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    have h2 : Metric.sphere (0 : E₂) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    simp [h1, h2]
  · have : Nontrivial E₂ := e.injective.nontrivial
    rw [sSup_unit_rayleigh_eq_sSup_eigenvalues (isSymmetric_sum_of_orthogonal ρ₁ hρ₁ c hc),
      sSup_unit_rayleigh_eq_sSup_eigenvalues (isSymmetric_sum_of_orthogonal ρ₂ hρ₂ c hc)]
    congr 1; ext μ
    exact hasEigenvalue_sum_iff_of_equiv e he c μ

/-- **Canonical invariance of the minimum Rayleigh quotient across orthogonal realizations.**
If `ρ₁` and `ρ₂` are equivariant finite-dimensional orthogonal real representations of a finite
group `G`, then for any symmetric weight function `c : G → ℝ` (`c g⁻¹ = c g`), the operators
`∑ g, c g • ρ₁ g` and `∑ g, c g • ρ₂ g` have the same infimum Rayleigh quotient on the unit
sphere. -/
theorem sInf_rayleigh_sum_eq_of_equiv [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {ρ₁ : Representation ℝ G E₁} {ρ₂ : Representation ℝ G E₂}
    (hρ₁ : ∀ g x y, ⟪ρ₁ g x, ρ₁ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hρ₂ : ∀ g x y, ⟪ρ₂ g x, ρ₂ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (e : E₁ ≃ₗ[ℝ] E₂) (he : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x))
    (c : G → ℝ) (hc : ∀ g, c g⁻¹ = c g) :
    sInf ((fun v : E₁ ↦ ⟪v, (∑ g : G, c g • ρ₁ g) v⟫_ℝ) '' Metric.sphere 0 1) =
      sInf ((fun v : E₂ ↦ ⟪v, (∑ g : G, c g • ρ₂ g) v⟫_ℝ) '' Metric.sphere 0 1) := by
  rcases subsingleton_or_nontrivial E₁ with hsub | hnt
  · have : Subsingleton E₂ := e.symm.toEquiv.subsingleton
    have h1 : Metric.sphere (0 : E₁) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    have h2 : Metric.sphere (0 : E₂) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    simp [h1, h2]
  · have : Nontrivial E₂ := e.injective.nontrivial
    rw [sInf_unit_rayleigh_eq_sInf_eigenvalues (isSymmetric_sum_of_orthogonal ρ₁ hρ₁ c hc),
      sInf_unit_rayleigh_eq_sInf_eigenvalues (isSymmetric_sum_of_orthogonal ρ₂ hρ₂ c hc)]
    congr 1; ext μ
    exact hasEigenvalue_sum_iff_of_equiv e he c μ

end SymmetricOperatorInvariance

end Representation

/-! ### Part 2: Jucys–Murphy Difference Identity and Real Specht Transposition Action -/

namespace Equiv.Perm

/-- **Jucys–Murphy inductive difference identity**: in $R[S_{n+1}]$ over any commutative ring $R$,
the last Jucys–Murphy element $J_n$ equals $T_{n+1} - \iota_n(T_n)$. -/
theorem jucysMurphy_last_eq_transpositionSum_sub (R : Type*) [CommRing R] (n : ℕ) :
    jucysMurphy R (Fin.last n) =
      transpositionSum R (n + 1) -
        MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n) (transpositionSum R n) := by
  rw [← sum_jucysMurphy_eq_transpositionSum R (n + 1), ← sum_jucysMurphy_eq_transpositionSum R n,
    Fin.sum_univ_castSucc, map_sum]
  have hsum : ∑ k : Fin n, MonoidAlgebra.mapDomainAlgHom R R (finCastSuccHom n) (jucysMurphy R k) =
      ∑ k : Fin n, jucysMurphy R k.castSucc :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [finCastSuccHom_def, TauCeti.mapDomainAlgHom_finSumPerm_jucysMurphy]
  rw [hsum, add_sub_cancel_left]

end Equiv.Perm

namespace TauCeti

private theorem asAlgebraHom_baseChange_transpositionSum {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (ρ : Representation ℚ (Equiv.Perm (Fin n)) V) (ω : ℚ)
    (hρ : ρ.asAlgebraHom (Equiv.Perm.transpositionSum ℚ n) = ω • LinearMap.id) :
    Representation.asAlgebraHom (FDRep.of (Representation.baseChange ℝ ρ)).ρ
        (Equiv.Perm.transpositionSum ℝ n) =
      algebraMap ℚ ℝ ω • LinearMap.id := by
  have hmap : ∀ x : MonoidAlgebra ℚ (Equiv.Perm (Fin n)),
      (Representation.baseChange ℝ ρ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℝ) x) =
      (ρ.asAlgebraHom x).baseChange ℝ := fun x ↦
    MonoidAlgebra.induction_linear x (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
      (fun g r ↦ by
        rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single, Algebra.ofId_apply,
          Representation.baseChange_apply, LinearMap.baseChange_smul,
          IsScalarTower.algebraMap_smul])
  change (Representation.baseChange ℝ ρ).asAlgebraHom (Equiv.Perm.transpositionSum ℝ n) =
      algebraMap ℚ ℝ ω • LinearMap.id
  rw [← mapAlgHom_transpositionSum ℚ n, hmap, hρ, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, IsScalarTower.algebraMap_smul ℝ ω LinearMap.id]

/-- **Scalar action of the all-transpositions sum on the real Specht module**: for every partition
$\lambda \vdash n$, $T_n \in \mathbb{R}[S_n]$ acts on `TauCeti.spechtModuleℝ lam` as scalar
multiplication by the total cell content `((YoungDiagram.ofPartition lam).contentSum : ℝ)`. -/
theorem asAlgebraHom_transpositionSum_spechtModuleℝ {n : ℕ} (lam : n.Partition) :
    Representation.asAlgebraHom (spechtModuleℝ lam).ρ (Equiv.Perm.transpositionSum ℝ n) =
      ((YoungDiagram.ofPartition lam).contentSum : ℝ) • LinearMap.id := by
  suffices ∀ X : FDRep ℝ (Equiv.Perm (Fin n)),
      X = FDRep.of (Representation.baseChange ℝ (spechtModule (R := ℚ) lam).ρ) →
      Representation.asAlgebraHom X.ρ (Equiv.Perm.transpositionSum ℝ n) =
        ((YoungDiagram.ofPartition lam).contentSum : ℝ) • LinearMap.id from
    this (spechtModuleℝ lam) (spechtModuleℝ_def lam)
  rintro _ rfl
  simpa using asAlgebraHom_baseChange_transpositionSum (spechtModule (R := ℚ) lam).ρ
    ((YoungDiagram.ofPartition lam).contentSum : ℚ)
    (asAlgebraHom_transpositionSum_spechtModule lam)

/-! ### Part 3: Gelfand–Tsetlin Orthonormal Eigenbasis of Real Specht Modules -/

section GelfandTsetlinHelpers

private theorem asAlgebraHom_equiv_apply {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {ρ : Representation ℝ G V} {σ : Representation ℝ G W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ g x, e (ρ g x) = σ g (e x)) (a : ℝ[G]) (x : V) :
    e (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (e x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single g r => simp [Representation.asAlgebraHom_single, map_smul, he]

private theorem asAlgebraHom_comp_mapDomainAlgHom {G H V : Type*} [Monoid G] [Monoid H]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ H V) (φ : G →* H) (a : ℝ[G]) :
    ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℝ ℝ φ a) =
      Representation.asAlgebraHom (ρ.comp φ : Representation ℝ G V) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g r =>
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
      Representation.asAlgebraHom_single]

private theorem inner_eq_zero_of_isEmpty_equiv_subrep {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : Representation ℝ G E} (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (W₁ W₂ : Subrepresentation ρ) [W₁.toRepresentation.IsIrreducible]
    [W₂.toRepresentation.IsIrreducible]
    (hne : IsEmpty (W₁.toRepresentation.Equiv W₂.toRepresentation))
    {x y : E} (hx : x ∈ W₁.toSubmodule) (hy : y ∈ W₂.toSubmodule) :
    ⟪x, y⟫_ℝ = 0 := by
  let π : ContRepresentation ℝ G E := ContRepresentation.ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (ρ g)
      map_one' := by ext z; simp
      map_mul' g h := by ext z; simp }
  have hπ : π.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g v ↦
    (LinearMap.norm_map_iff_inner_map_map (ρ g)).mpr (hρ g) v
  let P := W₂.toSubmodule.starProjection
  have hP_comm : ∀ g v, P (ρ g v) = ρ g (P v) := fun g v ↦
    hπ.starProjection_apply_comm (fun g' _ hu ↦ W₂.apply_mem_toSubmodule g' hu) g v
  let f : Representation.IntertwiningMap W₁.toRepresentation W₂.toRepresentation :=
    { toLinearMap :=
        { toFun u := ⟨P u.val, W₂.toSubmodule.starProjection_apply_mem u.val⟩
          map_add' u v := Subtype.ext (map_add P u.val v.val)
          map_smul' r u := Subtype.ext (map_smul P r u.val) }
      isIntertwining' g := LinearMap.ext fun u ↦ Subtype.ext (hP_comm g u.val) }
  have hf0 : f = 0 := by
    refine (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left fun hbij ↦
      hne.false (f.ofBijective hbij)
  have hPx : P x = 0 := congrArg Subtype.val (DFunLike.congr_fun hf0 ⟨x, hx⟩)
  have hsub : x - P x ∈ W₂.toSubmoduleᗮ := W₂.toSubmodule.sub_starProjection_mem_orthogonal x
  rw [hPx, sub_zero] at hsub
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal W₂.toSubmodule x).mp hsub y hy

private theorem isEmpty_equiv_spechtModuleℝ {n : ℕ} {μ ν : n.Partition} (h : μ ≠ ν) :
    IsEmpty (Representation.Equiv (spechtModuleℝ μ).ρ (spechtModuleℝ ν).ρ) := by
  refine ⟨fun e ↦ h ?_⟩
  have hchar : (spechtModuleℂ μ).character = (spechtModuleℂ ν).character := by
    ext σ
    have hre : (spechtModuleℝ μ).character σ = (spechtModuleℝ ν).character σ := by
      rw [← FDRep.character_ρ, ← FDRep.character_ρ, Representation.character,
        Representation.character]
      have hconj : (spechtModuleℝ ν).ρ σ = e.toLinearEquiv.conj ((spechtModuleℝ μ).ρ σ) := by
        ext y
        simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply]
        have happ := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm y)
        change e.toLinearEquiv ((spechtModuleℝ μ).ρ σ (e.toLinearEquiv.symm y)) =
          (spechtModuleℝ ν).ρ σ (e.toLinearEquiv (e.toLinearEquiv.symm y)) at happ
        rw [e.toLinearEquiv.apply_symm_apply] at happ
        exact happ.symm
      rw [hconj, LinearMap.trace_conj']
    rw [character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast] at hre
    have hint : spechtChar μ σ = spechtChar ν σ := Int.cast_injective hre
    rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast, hint]
  exact spechtModuleℂ_character_injective hchar

private theorem contentSum_sub_erase {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    D.contentSum - (D.erase c).contentSum = YoungDiagram.cellContent c := by
  rw [YoungDiagram.contentSum_def, YoungDiagram.contentSum_def]
  have hcells : D.cells = insert c (D.erase c).cells := by
    ext d
    simp only [YoungDiagram.mem_cells, Finset.mem_insert, hc.mem_erase_iff]
    constructor
    · intro hd
      by_cases hdc : d = c
      · exact Or.inl hdc
      · exact Or.inr ⟨hd, hdc⟩
    · rintro (rfl | ⟨hd, -⟩)
      · exact hc.mem
      · exact hd
  have hnotmem : c ∉ (D.erase c).cells := by
    rw [YoungDiagram.mem_cells, hc.mem_erase_iff]
    exact fun h ↦ h.2 rfl
  rw [hcells, Finset.sum_insert hnotmem, add_sub_cancel_right]

private theorem nonempty_iso_res_spechtModuleℝ_finCastSuccHom {n : ℕ} (lam : (n + 1).Partition) :
    Nonempty (((Action.res (FGModuleCat ℝ) (Equiv.Perm.finCastSuccHom n)).obj
      (spechtModuleℝ lam)) ≅ FDRep.of (Representation.directSum
        fun mu : {mu : n.Partition // YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition lam} ↦
          (spechtModuleℝ mu.val).ρ)) := by
  have hsp : ∀ {m : ℕ}, (@spechtModuleℝ m) = spechtModuleBaseChange ℝ := funext fun p ↦ by
    rw [spechtModuleℝ_def, spechtModuleBaseChange_def]
  rw [hsp, hsp]
  exact nonempty_iso_res_spechtModuleBaseChange_finCastSuccHom ℝ lam

private theorem exists_gelfandTsetlin_zero (lam : Nat.Partition 0)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : Representation ℝ (Equiv.Perm (Fin 0)) E)
    (heq : Nonempty (ρ.Equiv (spechtModuleℝ lam).ρ)) :
    ∃ b : OrthonormalBasis (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ E,
      ∀ (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin 0),
        ρ.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k) (b T) =
          (YoungDiagram.cellContent
            (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
            b T := by
  obtain ⟨e⟩ := heq
  have hbot : YoungDiagram.ofPartition lam = ⊥ := by
    have hcard0 : (YoungDiagram.ofPartition lam).cells.card = 0 := YoungDiagram.card_ofPartition lam
    ext c
    simp [Finset.card_eq_zero.mp hcard0]
  have huniq : Unique (StandardYoungTableau (YoungDiagram.ofPartition lam)) := by
    rw [hbot]
    have _ : IsEmpty ↥(⊥ : YoungDiagram).cells := ⟨fun c ↦ YoungDiagram.notMem_bot c.val c.property⟩
    have hcard_bot : (⊥ : YoungDiagram).card = 0 := rfl
    have _ : IsEmpty (Fin (⊥ : YoungDiagram).card) := ⟨fun k ↦ by
      have hk := k.isLt; omega⟩
    exact
      { default :=
          { toTableau := Equiv.equivOfIsEmpty _ _
            row_strict' := fun _ hcell ↦ absurd hcell (YoungDiagram.notMem_bot _)
            col_strict' := fun _ hcell ↦ absurd hcell (YoungDiagram.notMem_bot _) }
        uniq := fun T ↦ StandardYoungTableau.ext fun c ↦ absurd c.property
            (YoungDiagram.notMem_bot _) }
  have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.ofPartition lam)) = 1 :=
    Fintype.card_unique
  have hdim : Module.finrank ℝ E = 1 := by
    rw [e.toLinearEquiv.finrank_eq, finrank_spechtModuleℝ, finrank_spechtModule,
      standardCount_def, hcard]
  let b₀ : OrthonormalBasis (Fin 1) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let eT : Fin 1 ≃ StandardYoungTableau (YoungDiagram.ofPartition lam) :=
    Fintype.equivOfCardEq (by simp)
  exact ⟨b₀.reindex eT, fun _ k ↦ k.elim0⟩

private theorem syt_eq_of_partOf_restOf {n : ℕ} {lam : (n + 1).Partition}
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hDpos : 0 < (YoungDiagram.ofPartition lam).card)
    (h1 : (T₁.isCorner_maxCell hDpos).erasePartition = (T₂.isCorner_maxCell hDpos).erasePartition)
    (h2 : cast (congrArg StandardYoungTableau
        (YoungDiagram.ofPartition_erasePartition (T₁.isCorner_maxCell hDpos)).symm)
        (T₁.restrict (T₁.isCorner_maxCell hDpos) (T₁.apply_maxCell hDpos)) =
      cast (congrArg (fun p : n.Partition ↦ StandardYoungTableau (YoungDiagram.ofPartition p))
        h1.symm)
        (cast (congrArg StandardYoungTableau
          (YoungDiagram.ofPartition_erasePartition (T₂.isCorner_maxCell hDpos)).symm)
          (T₂.restrict (T₂.isCorner_maxCell hDpos) (T₂.apply_maxCell hDpos)))) :
    T₁ = T₂ := by
  let D := YoungDiagram.ofPartition lam
  let c₁ := T₁.maxCell hDpos
  let c₂ := T₂.maxCell hDpos
  let hc₁ : D.IsCorner c₁ := T₁.isCorner_maxCell hDpos
  let hc₂ : D.IsCorner c₂ := T₂.isCorner_maxCell hDpos
  have hDcard : D.card = n + 1 := YoungDiagram.card_ofPartition lam
  have hdiag : D.erase c₁ = D.erase c₂ := by
    have hp := congrArg YoungDiagram.ofPartition h1
    rwa [YoungDiagram.ofPartition_erasePartition, YoungDiagram.ofPartition_erasePartition] at hp
  have hc_eq : c₁ = c₂ := by
    have huniq := (YoungDiagram.le_iff_existsUnique_corner_erase
      (by rw [hDcard, hc₁.card_erase]; omega : D.card = (D.erase c₁).card + 1)).mp
      (YoungDiagram.erase_le D _)
    exact huniq.unique ⟨YoungDiagram.mem_corners.mpr hc₁, rfl⟩
      ⟨YoungDiagram.mem_corners.mpr hc₂, hdiag⟩
  apply StandardYoungTableau.ext
  intro d
  by_cases hd : d.val = c₁
  · apply Fin.ext
    have h1' : (T₁ d).val + 1 = D.card := by
      have : d = ⟨c₁, hc₁.mem⟩ := Subtype.ext hd
      rw [this]; exact T₁.apply_maxCell hDpos
    have h2' : (T₂ d).val + 1 = D.card := by
      have : d = ⟨c₂, hc₂.mem⟩ := Subtype.ext (hd.trans hc_eq)
      rw [this]; exact T₂.apply_maxCell hDpos
    omega
  · have hd1 : d.val ∈ D.erase c₁ := hc₁.mem_erase_iff.mpr ⟨d.property, hd⟩
    have hd2 : d.val ∈ D.erase c₂ := hc₂.mem_erase_iff.mpr ⟨d.property, hc_eq ▸ hd⟩
    have hval_cast : ∀ {A B : YoungDiagram} (hAB : A = B) (S : StandardYoungTableau A)
        (x : ℕ × ℕ) (hxA : x ∈ A) (hxB : x ∈ B),
        ((cast (congrArg StandardYoungTableau hAB) S) ⟨x, hxB⟩).val = (S ⟨x, hxA⟩).val := by
      rintro A _ rfl S x hxA _; rfl
    have hval_cast_p : ∀ {p₁ p₂ : n.Partition} (hp : p₁ = p₂)
        (S : StandardYoungTableau (YoungDiagram.ofPartition p₁))
        (x : ℕ × ℕ) (hx1 : x ∈ YoungDiagram.ofPartition p₁)
        (hx2 : x ∈ YoungDiagram.ofPartition p₂),
        ((cast (congrArg (fun p : n.Partition ↦ StandardYoungTableau (YoungDiagram.ofPartition p))
          hp) S) ⟨x, hx2⟩).val = (S ⟨x, hx1⟩).val := by
      rintro p _ rfl S x hx1 _; rfl
    have hd1p : d.val ∈ YoungDiagram.ofPartition hc₁.erasePartition := by
      rwa [YoungDiagram.ofPartition_erasePartition]
    have hd2p : d.val ∈ YoungDiagram.ofPartition hc₂.erasePartition := by
      rwa [YoungDiagram.ofPartition_erasePartition]
    have hpt := congrArg
      (fun S : StandardYoungTableau (YoungDiagram.ofPartition hc₁.erasePartition) ↦
        (S ⟨d.val, hd1p⟩).val) h2
    rw [hval_cast (YoungDiagram.ofPartition_erasePartition hc₁).symm _ d.val hd1 hd1p,
      hval_cast_p h1.symm _ d.val hd2p hd1p,
      hval_cast (YoungDiagram.ofPartition_erasePartition hc₂).symm _ d.val hd2 hd2p,
      StandardYoungTableau.restrict_apply_val, StandardYoungTableau.restrict_apply_val] at hpt
    exact Fin.ext hpt

private theorem exists_gelfandTsetlin_aux : ∀ (n : ℕ) (lam : n.Partition)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : Representation ℝ (Equiv.Perm (Fin n)) E),
    (∀ g x y, ⟪ρ g x, ρ g y⟫_ℝ = ⟪x, y⟫_ℝ) →
    Nonempty (ρ.Equiv (spechtModuleℝ lam).ρ) →
    ∃ b : OrthonormalBasis (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ E,
      ∀ (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n),
        ρ.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k) (b T) =
          (YoungDiagram.cellContent
            (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
            b T := by
  intro n
  induction n with
  | zero =>
    intro lam E _ _ _ ρ _ heq
    exact exists_gelfandTsetlin_zero lam E ρ heq
  | succ n ih =>
    intro lam E _ _ _ ρ hρ ⟨e⟩
    classical
    let D := YoungDiagram.ofPartition lam
    have hDcard : D.card = n + 1 := YoungDiagram.card_ofPartition lam
    have hDpos : 0 < D.card := by omega
    let ρRes : Representation ℝ (Equiv.Perm (Fin n)) E := ρ.comp (Equiv.Perm.finCastSuccHom n)
    have hρRes : ∀ g x y, ⟪ρRes g x, ρRes g y⟫_ℝ = ⟪x, y⟫_ℝ := fun g x y ↦ hρ _ x y
    obtain ⟨iso⟩ := nonempty_iso_res_spechtModuleℝ_finCastSuccHom lam
    let idxType := {μ : n.Partition // YoungDiagram.ofPartition μ ≤ D}
    let eDir : Representation.Equiv ρRes
        (Representation.directSum fun μ : idxType ↦ (spechtModuleℝ μ.val).ρ) :=
      { toLinearEquiv := e.toLinearEquiv.trans (FDRep.isoToEquiv iso).toLinearEquiv
        isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦ by
          change (FDRep.isoToEquiv iso).toLinearEquiv (e.toLinearEquiv
            (ρ (Equiv.Perm.finCastSuccHom n σ) x)) =
            (Representation.directSum fun μ : idxType ↦ (spechtModuleℝ μ.val).ρ) σ
              ((FDRep.isoToEquiv iso).toLinearEquiv (e.toLinearEquiv x))
          have h1 : e.toLinearEquiv (ρ (Equiv.Perm.finCastSuccHom n σ) x) =
              (spechtModuleℝ lam).ρ (Equiv.Perm.finCastSuccHom n σ) (e.toLinearEquiv x) :=
            LinearMap.congr_fun (e.isIntertwining' (Equiv.Perm.finCastSuccHom n σ)) x
          rw [h1]
          exact LinearMap.congr_fun ((FDRep.isoToEquiv iso).isIntertwining' σ) (e.toLinearEquiv x) }
    let incl (μ : idxType) :
        Representation.IntertwiningMap (spechtModuleℝ μ.val).ρ ρRes :=
      { toLinearMap := eDir.symm.toLinearEquiv.toLinearMap.comp
          (DirectSum.lof ℝ idxType (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ)
        isIntertwining' := fun σ ↦ LinearMap.ext fun v ↦ by
          change eDir.symm.toLinearEquiv (DirectSum.lof ℝ idxType
            (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ ((spechtModuleℝ μ.val).ρ σ v)) =
            ρRes σ (eDir.symm.toLinearEquiv (DirectSum.lof ℝ idxType
              (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ v))
          have hdir : (Representation.directSum fun ν : idxType ↦ (spechtModuleℝ ν.val).ρ) σ
              (DirectSum.lof ℝ idxType (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ v) =
              DirectSum.lof ℝ idxType (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ
                ((spechtModuleℝ μ.val).ρ σ v) := by
            ext ν
            simp only [Representation.directSum_apply, DirectSum.lmap_apply,
              DirectSum.lof_eq_of, DirectSum.of_apply]
            split_ifs with h
            · subst h; rfl
            · simp
          rw [← hdir]
          exact LinearMap.congr_fun (eDir.symm.isIntertwining' σ)
            (DirectSum.lof ℝ idxType (fun ν ↦ (spechtModuleℝ ν.val : Type)) μ v) }
    let W (μ : idxType) : Subrepresentation ρRes :=
      { toSubmodule := LinearMap.range (incl μ).toLinearMap
        apply_mem_toSubmodule := fun σ _ ⟨v, hv⟩ ↦
          ⟨(spechtModuleℝ μ.val).ρ σ v, by
            rw [← hv]
            simpa using LinearMap.congr_fun ((incl μ).isIntertwining' σ) v⟩ }
    have hWequiv : ∀ μ : idxType,
        Nonempty ((W μ).toRepresentation.Equiv (spechtModuleℝ μ.val).ρ) := by
      intro μ
      have hinj : Function.Injective (incl μ).toLinearMap :=
        eDir.symm.injective.comp (DirectSum.of_injective μ)
      let eW : (spechtModuleℝ μ.val : Type) ≃ₗ[ℝ] (W μ).toSubmodule :=
        LinearEquiv.ofInjective (incl μ).toLinearMap hinj
      refine ⟨{ toLinearEquiv := eW.symm
                isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦ ?_ }⟩
      apply eW.injective
      change eW (eW.symm ((W μ).toRepresentation σ x)) = eW ((spechtModuleℝ μ.val).ρ σ (eW.symm x))
      rw [eW.apply_symm_apply]
      apply Subtype.ext
      change ρRes σ x.val = (incl μ).toLinearMap ((spechtModuleℝ μ.val).ρ σ (eW.symm x))
      have hint := LinearMap.congr_fun ((incl μ).isIntertwining' σ) (eW.symm x)
      simp only [LinearMap.coe_comp, Function.comp_apply] at hint
      rw [hint]
      have hx : (incl μ).toLinearMap (eW.symm x) = x.val :=
        congrArg Subtype.val (eW.apply_symm_apply x)
      rw [hx]
    have hWirr : ∀ μ : idxType, (W μ).toRepresentation.IsIrreducible := fun μ ↦ by
      obtain ⟨eW⟩ := hWequiv μ
      have hsp : Representation.IsIrreducible (spechtModuleℝ μ.val).ρ :=
        FDRep.isIrreducible_of_simple (spechtModuleℝ μ.val)
      exact Representation.isIrreducible_of_linearEquiv eW.symm.toLinearEquiv
        (fun g v ↦ by simpa using LinearMap.congr_fun (eW.symm.isIntertwining' g) v) hsp
    have hWorth : ∀ μ₁ μ₂ : idxType, μ₁ ≠ μ₂ →
        ∀ x ∈ (W μ₁).toSubmodule, ∀ y ∈ (W μ₂).toSubmodule, ⟪x, y⟫_ℝ = 0 := by
      intro μ₁ μ₂ hne x hx y hy
      have _ := hWirr μ₁
      have _ := hWirr μ₂
      obtain ⟨e₁⟩ := hWequiv μ₁
      obtain ⟨e₂⟩ := hWequiv μ₂
      have hempty : IsEmpty ((W μ₁).toRepresentation.Equiv (W μ₂).toRepresentation) :=
        ⟨fun φ ↦ (isEmpty_equiv_spechtModuleℝ (Subtype.coe_ne_coe.mpr hne)).false
          (e₁.symm.trans (φ.trans e₂))⟩
      exact inner_eq_zero_of_isEmpty_equiv_subrep hρRes (W μ₁) (W μ₂) hempty hx hy
    have hWbasis : ∀ μ : idxType,
        ∃ bμ : OrthonormalBasis (StandardYoungTableau (YoungDiagram.ofPartition μ.val)) ℝ
          (W μ).toSubmodule,
        ∀ (T' : StandardYoungTableau (YoungDiagram.ofPartition μ.val)) (k : Fin n),
          (W μ).toRepresentation.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k) (bμ T') =
            (YoungDiagram.cellContent
              (T'.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition μ.val).symm k)).val : ℝ) •
              bμ T' := fun μ ↦ by
      have hWρ : ∀ g (x y : (W μ).toSubmodule),
          ⟪(W μ).toRepresentation g x, (W μ).toRepresentation g y⟫_ℝ = ⟪x, y⟫_ℝ :=
        fun g x y ↦ hρRes g x.val y.val
      exact ih μ.val (W μ).toSubmodule (W μ).toRepresentation hWρ (hWequiv μ)
    choose bW hbW using hWbasis
    let cornerOf (T : StandardYoungTableau D) : ℕ × ℕ := T.maxCell hDpos
    have hcorner_is (T : StandardYoungTableau D) : D.IsCorner (cornerOf T) :=
      T.isCorner_maxCell hDpos
    let partOf (T : StandardYoungTableau D) : idxType :=
      ⟨(hcorner_is T).erasePartition,
        by rw [YoungDiagram.ofPartition_erasePartition]; exact YoungDiagram.erase_le D _⟩
    let restOf (T : StandardYoungTableau D) :
        StandardYoungTableau (YoungDiagram.ofPartition (partOf T).val) :=
      cast (congrArg StandardYoungTableau (YoungDiagram.ofPartition_erasePartition _).symm)
        (T.restrict (hcorner_is T) (T.apply_maxCell hDpos))
    let v : StandardYoungTableau D → E := fun T ↦ (bW (partOf T) (restOf T)).val
    have hT_inj : ∀ (T₁ T₂ : StandardYoungTableau D) (hp : partOf T₁ = partOf T₂),
        restOf T₁ = cast (congrArg (fun μ : idxType ↦
          StandardYoungTableau (YoungDiagram.ofPartition μ.val)) hp.symm) (restOf T₂) →
        T₁ = T₂ := by
      intro T₁ T₂ hp hr
      have hcast_sub : ∀ {μ₁ μ₂ : idxType} (hμ : μ₁ = μ₂)
          (S : StandardYoungTableau (YoungDiagram.ofPartition μ₂.val)),
          cast (congrArg (fun μ : idxType ↦ StandardYoungTableau (YoungDiagram.ofPartition μ.val))
            hμ.symm) S =
          cast (congrArg (fun p : n.Partition ↦ StandardYoungTableau (YoungDiagram.ofPartition p))
            (congrArg Subtype.val hμ).symm) S := by
        rintro _ _ rfl S; rfl
      rw [hcast_sub hp] at hr
      exact syt_eq_of_partOf_restOf T₁ T₂ hDpos (congrArg Subtype.val hp) hr
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro T₁ T₂
      by_cases hp : partOf T₁ = partOf T₂
      · have hinner_eq : ∀ {μ₁ μ₂ : idxType} (hμ : μ₁ = μ₂)
            (S₁ : StandardYoungTableau (YoungDiagram.ofPartition μ₁.val))
            (S₂ : StandardYoungTableau (YoungDiagram.ofPartition μ₂.val)),
            ⟪(bW μ₁ S₁).val, (bW μ₂ S₂).val⟫_ℝ =
              if S₁ = cast (congrArg (fun μ : idxType ↦
                StandardYoungTableau (YoungDiagram.ofPartition μ.val)) hμ.symm) S₂
              then 1 else 0 := by
          rintro μ _ rfl S₁ S₂
          simpa using (orthonormal_iff_ite.mp (bW μ).orthonormal) S₁ S₂
        rw [show ⟪v T₁, v T₂⟫_ℝ = ⟪(bW (partOf T₁) (restOf T₁)).val,
            (bW (partOf T₂) (restOf T₂)).val⟫_ℝ from rfl, hinner_eq hp]
        by_cases hT : T₁ = T₂
        · subst hT; simp
        · rw [ite_eq_right hT, ite_eq_right (fun hr ↦ hT (hT_inj T₁ T₂ hp hr))]
      · have hT : T₁ ≠ T₂ := fun h ↦ hp (congrArg partOf h)
        rw [ite_eq_right hT]
        exact hWorth (partOf T₁) (partOf T₂) hp _ (bW (partOf T₁) (restOf T₁)).property _
          (bW (partOf T₂) (restOf T₂)).property
    have hcard_eq : Fintype.card (StandardYoungTableau D) = Module.finrank ℝ E := by
      rw [e.toLinearEquiv.finrank_eq, finrank_spechtModuleℝ, finrank_spechtModule,
        standardCount_def]
    have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hv_orth.linearIndependent, hcard_eq]
    let b : OrthonormalBasis (StandardYoungTableau D) ℝ E :=
      OrthonormalBasis.mk hv_orth (le_of_eq hspan_top.symm)
    have hb_apply : ∀ T : StandardYoungTableau D, b T = v T := fun T ↦ by
      simp [b]
    refine ⟨b, fun T k ↦ ?_⟩
    rw [hb_apply T]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Equiv.Perm.jucysMurphy_last_eq_transpositionSum_sub ℝ n, map_sub, LinearMap.sub_apply]
      have hTn1 : ρ.asAlgebraHom (Equiv.Perm.transpositionSum ℝ (n + 1)) (v T) =
          (D.contentSum : ℝ) • v T := by
        apply e.injective
        rw [asAlgebraHom_equiv_apply e.toLinearEquiv
          (fun g x ↦ by simpa using LinearMap.congr_fun (e.isIntertwining' g) x),
          asAlgebraHom_transpositionSum_spechtModuleℝ lam, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul]
      have hTn : ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (Equiv.Perm.finCastSuccHom n)
          (Equiv.Perm.transpositionSum ℝ n)) (v T) =
          ((YoungDiagram.ofPartition (partOf T).val).contentSum : ℝ) • v T := by
        rw [asAlgebraHom_comp_mapDomainAlgHom]
        change ρRes.asAlgebraHom (Equiv.Perm.transpositionSum ℝ n) (bW (partOf T)
            (restOf T)).val = _
        rw [← Subrepresentation.coe_toRepresentation_asAlgebraHom_apply (W (partOf T))]
        obtain ⟨eW⟩ := hWequiv (partOf T)
        have hact : (W (partOf T)).toRepresentation.asAlgebraHom (Equiv.Perm.transpositionSum ℝ n)
            (bW (partOf T) (restOf T)) =
            ((YoungDiagram.ofPartition (partOf T).val).contentSum : ℝ) •
              bW (partOf T) (restOf T) := by
          apply eW.injective
          rw [asAlgebraHom_equiv_apply eW.toLinearEquiv
            (fun g x ↦ by simpa using LinearMap.congr_fun (eW.isIntertwining' g) x),
            asAlgebraHom_transpositionSum_spechtModuleℝ (partOf T).val, LinearMap.smul_apply,
            LinearMap.id_apply, map_smul]
        rw [hact]
        rfl
      rw [hTn1, hTn, ← sub_smul]
      congr 1
      have hsub : (D.contentSum : ℝ) - ((YoungDiagram.ofPartition (partOf T).val).contentSum : ℝ) =
          (YoungDiagram.cellContent (cornerOf T) : ℝ) := by
        have h1 : YoungDiagram.ofPartition (partOf T).val = D.erase (cornerOf T) :=
          YoungDiagram.ofPartition_erasePartition (hcorner_is T)
        rw [h1]
        exact_mod_cast contentSum_sub_erase (hcorner_is T)
      rw [hsub]
      congr 2
      have hlast : Fin.cast hDcard.symm (Fin.last n) = ⟨D.card - 1, Nat.sub_lt hDpos Nat.one_pos⟩ :=
        Fin.ext (by simp [hDcard])
      rw [hlast]
      have hcell_eq : (T.toTableau.symm ⟨D.card - 1, Nat.sub_lt hDpos Nat.one_pos⟩).val =
          cornerOf T := by
        refine ((T.maxCell_eq_iff hDpos (T.toTableau.symm _).property).mpr ?_).symm
        have hval := T.toTableau.apply_symm_apply ⟨D.card - 1, Nat.sub_lt hDpos Nat.one_pos⟩
        have hv : (T ⟨(T.toTableau.symm ⟨D.card - 1, Nat.sub_lt hDpos Nat.one_pos⟩).val,
            (T.toTableau.symm ⟨D.card - 1, Nat.sub_lt hDpos Nat.one_pos⟩).property⟩).val =
                D.card - 1 :=
          congrArg Fin.val hval
        omega
      exact hcell_eq.symm
    · have hjm : Equiv.Perm.jucysMurphy ℝ j.castSucc =
          MonoidAlgebra.mapDomainAlgHom ℝ ℝ (Equiv.Perm.finCastSuccHom n)
            (Equiv.Perm.jucysMurphy ℝ j) := by
        rw [Equiv.Perm.finCastSuccHom_def, TauCeti.mapDomainAlgHom_finSumPerm_jucysMurphy]
      rw [hjm, asAlgebraHom_comp_mapDomainAlgHom]
      change ρRes.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ j) (bW (partOf T) (restOf T)).val = _
      rw [← Subrepresentation.coe_toRepresentation_asAlgebraHom_apply (W (partOf T)),
        hbW (partOf T) (restOf T) j]
      change ((YoungDiagram.cellContent ((restOf T).toTableau.symm
          (Fin.cast (YoungDiagram.card_ofPartition (partOf T).val).symm j)).val : ℝ) • v T) = _
      congr 3
      have hcast_symm : ∀ {A B : YoungDiagram} (hAB : A = B) (S : StandardYoungTableau A)
          (m : Fin B.card),
          ((cast (congrArg StandardYoungTableau hAB) S).toTableau.symm m).val =
            (S.toTableau.symm (Fin.cast (congrArg YoungDiagram.card hAB).symm m)).val := by
        rintro A _ rfl S m; rfl
      dsimp only [restOf]
      rw [hcast_symm (YoungDiagram.ofPartition_erasePartition (hcorner_is T)).symm]
      have hcard_er : n = (D.erase (cornerOf T)).card := by
        have := (hcorner_is T).card_erase
        omega
      set c₀ := ((T.restrict (hcorner_is T) (T.apply_maxCell hDpos)).toTableau.symm
        (Fin.cast hcard_er j))
      have hval : (T ⟨c₀.val, YoungDiagram.mem_of_mem_erase c₀.property⟩).val = j.val := by
        have h1 := StandardYoungTableau.restrict_apply_val
          (hcorner_is T) T (T.apply_maxCell hDpos) c₀
        rw [← h1]
        have h2 := (T.restrict (hcorner_is T) (T.apply_maxCell hDpos)).toTableau.apply_symm_apply
          (Fin.cast hcard_er j)
        exact congrArg Fin.val h2
      have hTeq : T ⟨c₀.val, YoungDiagram.mem_of_mem_erase c₀.property⟩ =
          Fin.cast hDcard.symm j.castSucc := Fin.ext (by simpa using hval)
      have hcell : (⟨c₀.val, YoungDiagram.mem_of_mem_erase c₀.property⟩ : ↥D.cells) =
          T.toTableau.symm (Fin.cast hDcard.symm j.castSucc) :=
        T.injective
          (hTeq.trans (T.toTableau.apply_symm_apply (Fin.cast hDcard.symm j.castSucc)).symm)
      exact congrArg Subtype.val hcell

end GelfandTsetlinHelpers

/-- **Gelfand–Tsetlin orthonormal eigenbasis theorem.** On any orthogonal real inner product space
`E` carrying a representation `ρ` of $S_n$ equivalent to the real Specht module
`TauCeti.spechtModuleℝ lam`, there exists an orthonormal basis `b` indexed by standard Young
tableaux `T : StandardYoungTableau (YoungDiagram.ofPartition lam)` simultaneously diagonalizing
all Jucys–Murphy elements $J_0, \dots, J_{n-1}$ with eigenvalues equal to the cell contents
`cellContent (T⁻¹(k))`. -/
theorem exists_gelfandTsetlin_orthonormalBasis {n : ℕ} (lam : n.Partition)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : Representation ℝ (Equiv.Perm (Fin n)) E)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℝ = ⟪x, y⟫_ℝ)
    (heq : Nonempty (ρ.Equiv (spechtModuleℝ lam).ρ)) :
    ∃ b : OrthonormalBasis (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ E,
      ∀ (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n),
        ρ.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k) (b T) =
          (YoungDiagram.cellContent
            (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
            b T :=
  exists_gelfandTsetlin_aux n lam E ρ hρ heq

/-- **Existence of an orthogonal Gelfand–Tsetlin realization on `EuclideanSpace`.** For every
partition `lam` of `n`, there exists an orthogonal representation of $S_n$ on
`EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))` equivalent to
`TauCeti.spechtModuleℝ lam` on which the standard basis vectors `EuclideanSpace.basisFun` are
simultaneous eigenvectors of all Jucys–Murphy elements $J_k$ with eigenvalues
`cellContent (T⁻¹(k))`. -/
theorem exists_spechtOrthogonalRep_gelfandTsetlin {n : ℕ} (lam : n.Partition) :
    ∃ ρ : Representation ℝ (Equiv.Perm (Fin n))
        (EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))),
      (∀ g x y, ⟪ρ g x, ρ g y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      Nonempty (ρ.Equiv (spechtModuleℝ lam).ρ) ∧
      ∀ (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n),
        ρ.asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k)
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
          (YoungDiagram.cellContent
            (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
            EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T := by
  classical
  obtain ⟨σ, e, hσ, he⟩ := Representation.exists_orthogonal_euclideanSpace (spechtModuleℝ lam).ρ
  have heq : Nonempty (σ.Equiv (spechtModuleℝ lam).ρ) :=
    ⟨{ toLinearEquiv := e.symm
       isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
         apply e.injective
         simp [he] }⟩
  obtain ⟨b, hb⟩ := exists_gelfandTsetlin_orthonormalBasis lam σ hσ heq
  let U := b.repr
  let ρ : Representation ℝ (Equiv.Perm (Fin n))
      (EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :=
    { toFun g := U.toLinearEquiv.conj (σ g)
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp }
  have hU_inter : ∀ g x, U.toLinearEquiv (σ g x) = ρ g (U.toLinearEquiv x) := fun g x ↦ by
    simp [ρ]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro g x y
    change ⟪U (σ g (U.symm x)), U (σ g (U.symm y))⟫_ℝ = ⟪x, y⟫_ℝ
    rw [U.inner_map_map, hσ, U.symm.inner_map_map]
  · refine ⟨{ toLinearEquiv := U.symm.toLinearEquiv.trans e.symm
              isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ ?_ }⟩
    apply e.injective
    change e (e.symm (U.symm (ρ g x))) = e ((spechtModuleℝ lam).ρ g (e.symm (U.symm x)))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    simp [ρ]
  · intro T k
    have hbasis :
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T =
          U.toLinearEquiv (b T) := by
      rw [EuclideanSpace.basisFun_apply]
      exact (b.repr_self T).symm
    rw [hbasis, ← asAlgebraHom_equiv_apply U.toLinearEquiv hU_inter, hb T k, map_smul]

/-- Canonical orthogonal Gelfand–Tsetlin representation of $S_n$ on
`EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))`, equivalent to
`TauCeti.spechtModuleℝ lam` and diagonalizing all Jucys–Murphy elements in the standard basis. -/
noncomputable def spechtOrthogonalRep {n : ℕ} (lam : n.Partition) :
    Representation ℝ (Equiv.Perm (Fin n))
      (EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :=
  (exists_spechtOrthogonalRep_gelfandTsetlin lam).choose

/-- Every permutation acts as an orthogonal isometry in `TauCeti.spechtOrthogonalRep lam`. -/
@[simp]
theorem spechtOrthogonalRep_isOrthogonal {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n))
    (x y : EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    ⟪spechtOrthogonalRep lam g x, spechtOrthogonalRep lam g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (exists_spechtOrthogonalRep_gelfandTsetlin lam).choose_spec.1 g x y

/-- `TauCeti.spechtOrthogonalRep lam` is equivalent to the real Specht module
`TauCeti.spechtModuleℝ lam`. -/
theorem nonempty_equiv_spechtOrthogonalRep {n : ℕ} (lam : n.Partition) :
    Nonempty ((spechtOrthogonalRep lam).Equiv (spechtModuleℝ lam).ρ) :=
  (exists_spechtOrthogonalRep_gelfandTsetlin lam).choose_spec.2.1

/-- On the standard basis vector `e_T` indexed by a standard Young tableau `T`, the $k$-th
Jucys–Murphy element acts in `TauCeti.spechtOrthogonalRep lam` by scalar multiplication by the
content `cellContent (T⁻¹(k))`. -/
theorem spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun {n : ℕ} (lam : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n) :
    (spechtOrthogonalRep lam).asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k)
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
      (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T :=
  (exists_spechtOrthogonalRep_gelfandTsetlin lam).choose_spec.2.2 T k

@[simp]
theorem spechtOrthogonalRep_asAlgebraHom_jucysMurphy_single {n : ℕ}
    (lam : n.Partition) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n) :
    (spechtOrthogonalRep lam).asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k)
        (EuclideanSpace.single T (1 : ℝ)) =
      (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ) •
        EuclideanSpace.single T (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply] using
    spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T k

/-- Any real linear combination $\sum_k a_k J_k$ of Jucys–Murphy elements acts diagonally on the
standard basis `EuclideanSpace.basisFun` of `TauCeti.spechtOrthogonalRep lam`, with exact
eigenvalue $\sum_k a_k \, c(T^{-1}(k))$ at the standard Young tableau `T`. -/
theorem spechtOrthogonalRep_asAlgebraHom_linearComb_jucysMurphy_basisFun {n : ℕ}
    (lam : n.Partition) (a : Fin n → ℝ)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (∑ k : Fin n, a k • (spechtOrthogonalRep lam).asAlgebraHom (Equiv.Perm.jucysMurphy ℝ k))
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T) =
      (∑ k : Fin n, a k * (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).val : ℝ)) •
        EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ T := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun, smul_smul, Finset.sum_smul]

end TauCeti

/-! ### Part 4: Frobenius Complete-Graph Content-Sum Bound -/

namespace YoungDiagram

/-- **Frobenius content-sum upper bound**: for every Young diagram `μ` (including `⊥`),
$2\, c(\mu) \le |\mu| (\mu_0 - 1)$. -/
theorem two_mul_contentSum_le_card_mul_rowLen_sub_one (μ : YoungDiagram) :
    2 * μ.contentSum ≤ (μ.card : ℤ) * ((μ.rowLen 0 : ℤ) - 1) := by
  rw [two_mul_contentSum_eq_sum_range (N := μ.colLen 0) le_rfl,
    card_eq_sum_range_rowLen μ (N := μ.colLen 0) le_rfl, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (μ.rowLen i : ℤ) ≤ (μ.rowLen 0 : ℤ) :=
    Nat.cast_le.mpr (μ.rowLen_anti 0 i (Nat.zero_le i))
  have hnn : (0 : ℤ) ≤ (μ.rowLen i : ℤ) := Nat.cast_nonneg _
  have hi : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  nlinarith

/-- **Frobenius complete-graph content-sum lower bound (integer form)**: for every Young diagram
`μ` (including `⊥`), $|\mu|(|\mu| - \mu_0) \le 2\bigl(\binom{|\mu|}{2} - c(\mu)\bigr)$. -/
theorem card_mul_sub_rowLen_le_two_mul_choose_sub_contentSum (μ : YoungDiagram) :
    (μ.card : ℤ) * ((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) ≤
      2 * ((μ.card.choose 2 : ℤ) - μ.contentSum) := by
  have h1 := two_mul_contentSum_le_card_mul_rowLen_sub_one μ
  have h2 : 2 * (μ.card.choose 2 : ℤ) = (μ.card : ℤ) * ((μ.card : ℤ) - 1) := by
    have hnat := Nat.choose_two_right μ.card
    have heven : 2 ∣ μ.card * (μ.card - 1) := Nat.even_mul_pred_self μ.card |>.two_dvd
    have hmul : 2 * μ.card.choose 2 = μ.card * (μ.card - 1) := by
      rw [hnat, Nat.mul_div_cancel' heven]
    cases hcard : μ.card with
    | zero => simp
    | succ m =>
      rw [hcard] at hmul
      have hcast := congrArg (Nat.cast (R := ℤ)) hmul
      push_cast at hcast ⊢
      linarith
  linarith

/-- **Frobenius complete-graph content-sum lower bound (real form)**: for every Young diagram `μ`
(including `⊥`), $\frac{|\mu|(|\mu| - \mu_0)}{2} \le \binom{|\mu|}{2} - c(\mu)$. -/
theorem card_mul_sub_rowLen_div_two_le_choose_sub_contentSum (μ : YoungDiagram) :
    (μ.card : ℝ) * ((μ.card : ℝ) - (μ.rowLen 0 : ℝ)) / 2 ≤
      (μ.card.choose 2 : ℝ) - (μ.contentSum : ℝ) := by
  have hle : ((μ.card : ℤ) * ((μ.card : ℤ) - (μ.rowLen 0 : ℤ)) : ℝ) ≤
      (2 * ((μ.card.choose 2 : ℤ) - μ.contentSum) : ℝ) := by
    exact_mod_cast card_mul_sub_rowLen_le_two_mul_choose_sub_contentSum μ
  push_cast at hle
  linarith

end YoungDiagram

/-! ### Part 5: Concrete Separating Witness on $S_3$ for $\lambda = (2, 1)$ -/

namespace TauCeti

/-- **Concrete Gelfand–Tsetlin witness on $S_3$ for $\lambda = (2, 1)$.** There exist two distinct
standard Young tableaux $T_1, T_2$ of shape $(2, 1)$ whose Jucys–Murphy eigenvalue triples
$(c(T^{-1}(0)), c(T^{-1}(1)), c(T^{-1}(2)))$ in `TauCeti.spechtOrthogonalRep` are $(0, 1, -1)$
and $(0, -1, 1)$, respectively. -/
theorem jucysMurphy_eigenvalues_singletonSecondRow_one :
    ∃ T₁ T₂ : StandardYoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow 1)),
      T₁ ≠ T₂ ∧
      (∀ k : Fin 3, (spechtOrthogonalRep (Nat.Partition.singletonSecondRow 1)).asAlgebraHom
          (Equiv.Perm.jucysMurphy ℝ k)
          (EuclideanSpace.basisFun _ ℝ T₁) =
        ((![0, 1, -1] : Fin 3 → ℝ) k) • EuclideanSpace.basisFun _ ℝ T₁) ∧
      (∀ k : Fin 3, (spechtOrthogonalRep (Nat.Partition.singletonSecondRow 1)).asAlgebraHom
          (Equiv.Perm.jucysMurphy ℝ k)
          (EuclideanSpace.basisFun _ ℝ T₂) =
        ((![0, -1, 1] : Fin 3 → ℝ) k) • EuclideanSpace.basisFun _ ℝ T₂) := by
  set lam := Nat.Partition.singletonSecondRow 1
  set D := YoungDiagram.ofPartition lam
  have hcard : D.card = 3 := YoungDiagram.card_ofPartition lam
  have hrow0 : D.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hrow1 : D.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hcol0 : D.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.singletonSecondRow_parts]; simp
  have hmem : ∀ c : ℕ × ℕ, c ∈ D ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
    rintro ⟨i, j⟩
    rw [YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · intro h
      have hi : i < 2 := by
        by_contra hge
        have hcol : D.colLen 0 ≤ i := by omega
        have h0 : D.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr hcol
        omega
      interval_cases i
      · rw [hrow0] at h; interval_cases j <;> simp
      · rw [hrow1] at h; interval_cases j; simp
    · rintro (h | h | h) <;> cases h <;> simp [hrow0, hrow1]
  have h00 : (0, 0) ∈ D := (hmem _).mpr (.inl rfl)
  have h01 : (0, 1) ∈ D := (hmem _).mpr (.inr (.inl rfl))
  have h10 : (1, 0) ∈ D := (hmem _).mpr (.inr (.inr rfl))
  let f₁ : ↥D.cells → Fin D.card := fun c ↦
    if c.val = (0, 0) then Fin.cast hcard.symm 0
    else if c.val = (0, 1) then Fin.cast hcard.symm 1
    else Fin.cast hcard.symm 2
  let g₁ : Fin D.card → ↥D.cells := fun k ↦
    if k.val = 0 then ⟨(0, 0), h00⟩
    else if k.val = 1 then ⟨(0, 1), h01⟩
    else ⟨(1, 0), h10⟩
  let e₁ : YoungTableau D :=
    { toFun := f₁
      invFun := g₁
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases (hmem c).mp hc with rfl | rfl | rfl <;> simp [f₁, g₁]
      right_inv := fun k ↦ by
        apply Fin.ext
        have hk : k.val < 3 := by omega
        interval_cases hkv : k.val <;> simp [f₁, g₁, hkv] }
  let T₁ : StandardYoungTableau D :=
    { toTableau := e₁
      row_strict' := fun {i j₁ j₂} hj hcell ↦ by
        rcases (hmem (i, j₂)).mp hcell with h | h | h <;> cases h
        · omega
        · have hj₁ : j₁ = 0 := by omega
          subst hj₁
          change (f₁ ⟨(0, 0), h00⟩).val < (f₁ ⟨(0, 1), hcell⟩).val
          simp [f₁]
        · omega
      col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
        rcases (hmem (i₂, j)).mp hcell with h | h | h <;> cases h
        · omega
        · omega
        · have hi₁ : i₁ = 0 := by omega
          subst hi₁
          change (f₁ ⟨(0, 0), h00⟩).val < (f₁ ⟨(1, 0), hcell⟩).val
          simp [f₁] }
  let f₂ : ↥D.cells → Fin D.card := fun c ↦
    if c.val = (0, 0) then Fin.cast hcard.symm 0
    else if c.val = (1, 0) then Fin.cast hcard.symm 1
    else Fin.cast hcard.symm 2
  let g₂ : Fin D.card → ↥D.cells := fun k ↦
    if k.val = 0 then ⟨(0, 0), h00⟩
    else if k.val = 1 then ⟨(1, 0), h10⟩
    else ⟨(0, 1), h01⟩
  let e₂ : YoungTableau D :=
    { toFun := f₂
      invFun := g₂
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases (hmem c).mp hc with rfl | rfl | rfl <;> simp [f₂, g₂]
      right_inv := fun k ↦ by
        apply Fin.ext
        have hk : k.val < 3 := by omega
        interval_cases hkv : k.val <;> simp [f₂, g₂, hkv] }
  let T₂ : StandardYoungTableau D :=
    { toTableau := e₂
      row_strict' := fun {i j₁ j₂} hj hcell ↦ by
        rcases (hmem (i, j₂)).mp hcell with h | h | h <;> cases h
        · omega
        · have hj₁ : j₁ = 0 := by omega
          subst hj₁
          change (f₂ ⟨(0, 0), h00⟩).val < (f₂ ⟨(0, 1), hcell⟩).val
          simp [f₂]
        · omega
      col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
        rcases (hmem (i₂, j)).mp hcell with h | h | h <;> cases h
        · omega
        · omega
        · have hi₁ : i₁ = 0 := by omega
          subst hi₁
          change (f₂ ⟨(0, 0), h00⟩).val < (f₂ ⟨(1, 0), hcell⟩).val
          simp [f₂] }
  refine ⟨T₁, T₂, ?_, ?_, ?_⟩
  · intro h
    have hv : (f₁ ⟨(0, 1), h01⟩).val = (f₂ ⟨(0, 1), h01⟩).val :=
      congrArg (fun T : StandardYoungTableau D ↦ (T ⟨(0, 1), h01⟩).val) h
    simp [f₁, f₂] at hv
  · intro k
    rw [spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T₁ k]
    fin_cases k <;> simp [T₁, e₁, g₁, YoungDiagram.cellContent_mk]
  · intro k
    rw [spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T₂ k]
    fin_cases k <;> simp [T₂, e₂, g₂, YoungDiagram.cellContent_mk]

end TauCeti
