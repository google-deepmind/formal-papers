module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

import PaperLib.Analysis.Convex.ArrangementOrder
import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Isospectral Ensembles, Gross–Oliveira–Kohn Variational Principle, and Entropy Majorization

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the convex geometry of isospectral and spectrally majorized Hermitian ensembles, the
Gross–Oliveira–Kohn (GOK) ensemble variational principle for trace pairings, and the Schur-concavity
of von Neumann entropy under spectral majorization.

## References

* Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling,
  *Solving one-body ensemble N-representability problems with spin*, arXiv:2412.01805 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

section IsospectralAndMajorized

/-- The set of `m × m` Hermitian matrices over `𝕜` whose sorted eigenvalues equal `decSort w`. -/
def isoSpectralHermitianSet (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (w : Fin (Fintype.card m) → ℝ) : Set (Matrix m m 𝕜) :=
  {Γ | ∃ hΓ : Γ.IsHermitian, hΓ.eigenvalues₀ = TauCeti.decSort w}

/-- The set of `m × m` Hermitian matrices over `𝕜` whose sorted spectrum is majorized by `w`. -/
def majorizedHermitianSet (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (w : Fin (Fintype.card m) → ℝ) : Set (Matrix m m 𝕜) :=
  {Γ | ∃ hΓ : Γ.IsHermitian, TauCeti.MajorizedBy hΓ.eigenvalues₀ w}

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Definitional expansion of `Matrix.isoSpectralHermitianSet`. -/
theorem isoSpectralHermitianSet_def (w : Fin (Fintype.card m) → ℝ) :
    isoSpectralHermitianSet 𝕜 m w =
      {Γ | ∃ hΓ : Γ.IsHermitian, hΓ.eigenvalues₀ = TauCeti.decSort w} := by rfl

@[simp, grind =]
theorem mem_isoSpectralHermitianSet_iff {Γ : Matrix m m 𝕜} {w : Fin (Fintype.card m) → ℝ} :
    Γ ∈ isoSpectralHermitianSet 𝕜 m w ↔
      ∃ hΓ : Γ.IsHermitian, hΓ.eigenvalues₀ = TauCeti.decSort w := by rfl

/-- Membership in `isoSpectralHermitianSet` for an already-known Hermitian matrix. -/
theorem IsHermitian.mem_isoSpectralHermitianSet_iff {Γ : Matrix m m 𝕜} (hΓ : Γ.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} :
    Γ ∈ isoSpectralHermitianSet 𝕜 m w ↔ hΓ.eigenvalues₀ = TauCeti.decSort w :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΓ, h⟩⟩

/-- When `w` is antitone, `isoSpectralHermitianSet 𝕜 m w` consists of Hermitian matrices with
`eigenvalues₀ = w`. -/
theorem mem_isoSpectralHermitianSet_iff_of_antitone {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    Γ ∈ isoSpectralHermitianSet 𝕜 m w ↔ ∃ hΓ : Γ.IsHermitian, hΓ.eigenvalues₀ = w := by
  simp only [mem_isoSpectralHermitianSet_iff, TauCeti.decSort_eq_self_of_antitone hw]

@[simp, grind =]
theorem isoSpectralHermitianSet_comp_perm (w : Fin (Fintype.card m) → ℝ)
    (σ : Equiv.Perm (Fin (Fintype.card m))) :
    isoSpectralHermitianSet 𝕜 m (w ∘ σ) = isoSpectralHermitianSet 𝕜 m w := by
  ext Γ; simp only [mem_isoSpectralHermitianSet_iff, TauCeti.decSort_comp_perm]

/-- Definitional expansion of `Matrix.majorizedHermitianSet`. -/
theorem majorizedHermitianSet_def (w : Fin (Fintype.card m) → ℝ) :
    majorizedHermitianSet 𝕜 m w =
      {Γ | ∃ hΓ : Γ.IsHermitian, TauCeti.MajorizedBy hΓ.eigenvalues₀ w} := by rfl

@[simp, grind =]
theorem mem_majorizedHermitianSet_iff {Γ : Matrix m m 𝕜} {w : Fin (Fintype.card m) → ℝ} :
    Γ ∈ majorizedHermitianSet 𝕜 m w ↔
      ∃ hΓ : Γ.IsHermitian, TauCeti.MajorizedBy hΓ.eigenvalues₀ w := by rfl

/-- Membership in `majorizedHermitianSet` for an already-known Hermitian matrix. -/
theorem IsHermitian.mem_majorizedHermitianSet_iff {Γ : Matrix m m 𝕜} (hΓ : Γ.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} :
    Γ ∈ majorizedHermitianSet 𝕜 m w ↔ TauCeti.MajorizedBy hΓ.eigenvalues₀ w :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΓ, h⟩⟩

@[simp, grind =]
theorem majorizedHermitianSet_comp_perm (w : Fin (Fintype.card m) → ℝ)
    (σ : Equiv.Perm (Fin (Fintype.card m))) :
    majorizedHermitianSet 𝕜 m (w ∘ σ) = majorizedHermitianSet 𝕜 m w := by
  ext Γ; simp only [mem_majorizedHermitianSet_iff]
  exact ⟨fun ⟨hΓ, h⟩ ↦ ⟨hΓ, by simpa using h.comp_perm_right σ⁻¹⟩,
    fun ⟨hΓ, h⟩ ↦ ⟨hΓ, h.comp_perm_right σ⟩⟩

/-- Every matrix in `isoSpectralHermitianSet 𝕜 m w` belongs to `majorizedHermitianSet 𝕜 m w`. -/
theorem isoSpectralHermitianSet_subset_majorizedHermitianSet (w : Fin (Fintype.card m) → ℝ) :
    isoSpectralHermitianSet 𝕜 m w ⊆ majorizedHermitianSet 𝕜 m w := by
  rintro Γ ⟨hΓ, heq⟩; obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort w
  exact ⟨hΓ, by rw [heq, hσ]; exact (TauCeti.MajorizedBy.refl w).comp_perm_left σ⟩

omit [Fintype m] in
private lemma isHermitian_diagonal_ofReal_local (d : m → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

private lemma eigenvalues₀_congr_local {A B : Matrix m m 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma eigenvalues₀_diagonal_eq_decSort (d : m → ℝ) :
    (isHermitian_diagonal_ofReal_local (𝕜 := 𝕜) d).eigenvalues₀ =
      TauCeti.decSort (d ∘ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let σ := Tuple.sortDesc (d ∘ e)
  let b := (EuclideanSpace.basisFun m 𝕜).reindex (e.symm.trans σ.symm)
  have hb : ∀ j, (diagonal fun i ↦ (d i : 𝕜)).toEuclideanLin (b j) =
      ((TauCeti.decSort (d ∘ e) j : ℝ) : 𝕜) • b j := fun j ↦ by
    rw [show b j = EuclideanSpace.single (e (σ j)) (1 : 𝕜) by
      simp [b, EuclideanSpace.basisFun_apply], EuclideanSpace.single]
    ext a
    simp only [toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      diagonal_mulVec_single, mul_one, Pi.single_apply, TauCeti.decSort_eq_comp_sortDesc,
      Function.comp_apply, σ]
    split_ifs <;> simp
  exact LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_ofReal_local d))
    finrank_euclideanSpace b.toBasis (TauCeti.decSort_antitone (d ∘ e)) hb

private lemma eigenvalues₀_unitary_conj {A B Q : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hQ : Q ∈ unitaryGroup m 𝕜) (hconj : A = Q * B * star Q) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hchar : A.charpoly = B.charpoly := by
    rw [hconj, charpoly_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hQ, Matrix.one_mul]
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

private lemma unitary_conj_diagonal_mem_isoSpectral {U : Matrix m m 𝕜}
    (hU : U ∈ unitaryGroup m 𝕜) (w : Fin (Fintype.card m) → ℝ) :
    U * diagonal (fun i ↦
      (w ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm i) : 𝕜)) * star U ∈
      isoSpectralHermitianSet 𝕜 m w := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let D : Matrix m m 𝕜 := diagonal fun i ↦ (w (e.symm i) : 𝕜)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal_local _
  have hconj : (U * D * star U).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
  refine ⟨hconj, ?_⟩
  rw [eigenvalues₀_unitary_conj hconj hD hU rfl, eigenvalues₀_diagonal_eq_decSort]
  congr 1; ext k; simp [e]

private lemma sum_eigenvalues₀_eq_re_trace {M : Matrix m m 𝕜} (hM : M.IsHermitian) :
    ∑ k, hM.eigenvalues₀ k = RCLike.re M.trace := by
  rw [hM.trace_eq_sum_eigenvalues, map_sum,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))]
  simp only [RCLike.ofReal_re, hM.eigenvalues_apply_equivOfCardEq]

/-- **Unitary orbit characterization**: `Γ ∈ isoSpectralHermitianSet 𝕜 m w` if and only if `Γ`
is unitarily conjugate to the diagonal matrix of `w`. -/
theorem mem_isoSpectralHermitianSet_iff_exists_unitaryGroup {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} :
    Γ ∈ isoSpectralHermitianSet 𝕜 m w ↔
      ∃ U ∈ unitaryGroup m 𝕜,
        Γ = U * diagonal (fun i ↦
          (w ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm i) : 𝕜)) *
          star U := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  refine ⟨fun ⟨hΓ, heq⟩ ↦ ?_, fun ⟨U, hU, hΓ⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort w
    let π : Equiv.Perm m := e.permCongr σ
    let P : Matrix m m 𝕜 := π.permMatrix 𝕜
    have hP : P ∈ unitaryGroup m 𝕜 := by
      rw [mem_unitaryGroup_iff]; ext i j
      simp [P, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, eq_comm]
    have hP_entry (a b : m) : P a b = if π a = b then (1 : 𝕜) else 0 := by simp [P, eq_comm]
    refine ⟨hΓ.eigenvectorUnitary * P, Submonoid.mul_mem _ hΓ.eigenvectorUnitary.property hP, ?_⟩
    have hdiag : diagonal (fun i ↦ (hΓ.eigenvalues i : 𝕜)) =
        P * diagonal (fun i ↦ (w (e.symm i) : 𝕜)) * star P := by
      ext i j
      have hval : hΓ.eigenvalues i = w (e.symm (π i)) := by
        rw [← e.apply_symm_apply i, hΓ.eigenvalues_apply_equivOfCardEq, e.apply_symm_apply, heq,
          hσ]
        simp [π, Equiv.permCongr_apply]
      simp only [Matrix.mul_apply, Matrix.star_apply, hP_entry]
      rw [Finset.sum_eq_single (π i)]
      · by_cases hij : i = j
        · subst hij; simp [hval]
        · simp [diagonal_apply_ne _ hij, Ne.symm (π.injective.ne hij)]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hs := hΓ.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    conv_lhs => rw [hs]
    rw [Function.comp_def, show (fun i ↦ RCLike.ofReal (hΓ.eigenvalues i)) =
      fun i ↦ (hΓ.eigenvalues i : 𝕜) from rfl, hdiag, star_mul]
    simp only [Matrix.mul_assoc]; rfl
  · subst hΓ; exact unitary_conj_diagonal_mem_isoSpectral hU w

/-- `Matrix.isoSpectralHermitianSet 𝕜 m w` is always nonempty. -/
theorem isoSpectralHermitianSet_nonempty (w : Fin (Fintype.card m) → ℝ) :
    (isoSpectralHermitianSet 𝕜 m w).Nonempty :=
  ⟨_, unitary_conj_diagonal_mem_isoSpectral (1 : unitaryGroup m 𝕜).property w⟩

/-- `Matrix.majorizedHermitianSet 𝕜 m w` is always nonempty. -/
theorem majorizedHermitianSet_nonempty (w : Fin (Fintype.card m) → ℝ) :
    (majorizedHermitianSet 𝕜 m w).Nonempty :=
  (isoSpectralHermitianSet_nonempty w).mono (isoSpectralHermitianSet_subset_majorizedHermitianSet w)

/-- Every matrix in `majorizedHermitianSet 𝕜 m w` has real trace equal to `∑ i, w i`. -/
theorem re_trace_eq_of_mem_majorizedHermitianSet {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w) :
    RCLike.re Γ.trace = ∑ i, w i := by
  rcases hΓ with ⟨hΓ, hmaj⟩; rw [← sum_eigenvalues₀_eq_re_trace hΓ, hmaj.sum_eq]

/-- If all entries of `w` are nonnegative, every matrix in `majorizedHermitianSet 𝕜 m w` is
positive semidefinite. -/
theorem posSemidef_of_mem_majorizedHermitianSet {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w) (hw : ∀ i, 0 ≤ w i) :
    Γ.PosSemidef := by
  rcases hΓ with ⟨hΓ, hmaj⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  rw [hΓ.posSemidef_iff_eigenvalues_nonneg]
  intro i; rw [← e.apply_symm_apply i, hΓ.eigenvalues_apply_equivOfCardEq]
  exact hmaj.mem_of_convex (convex_Ici (0 : ℝ)) hw (e.symm i)

/-- If `w` is a probability vector (`0 ≤ w` and `∑ w = 1`), every matrix in
`majorizedHermitianSet 𝕜 m w` is a quantum density matrix. -/
theorem isDensityMatrix_of_mem_majorizedHermitianSet {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : Γ.IsDensityMatrix := by
  rw [isDensityMatrix_iff]; refine ⟨posSemidef_of_mem_majorizedHermitianSet hΓ hw0, ?_⟩
  rcases hΓ with ⟨hΓ, hmaj⟩
  rw [hΓ.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))]
  simp only [hΓ.eigenvalues_apply_equivOfCardEq, hmaj.sum_eq, hw1, RCLike.ofReal_one]

end IsospectralAndMajorized

section ConvexHullOrbit

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Ky Fan prefix-sum convexity / subadditivity** for nonnegative linear combinations of
Hermitian matrices. -/
theorem IsHermitian.prefixSum_eigenvalues₀_smul_add_le {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    TauCeti.prefixSum k ((hA.smul (IsSelfAdjoint.all a)).add
      (hB.smul (IsSelfAdjoint.all b))).eigenvalues₀ ≤
      a * TauCeti.prefixSum k hA.eigenvalues₀ + b * TauCeti.prefixSum k hB.eigenvalues₀ := by
  let r := min k (Fintype.card m)
  let C : Matrix m m 𝕜 := a • A + b • B
  have hC : C.IsHermitian := (hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let u : Fin r → EuclideanSpace 𝕜 m :=
    fun i ↦ hC.eigenvectorBasis (e (Fin.castLE (min_le_right k _) i))
  have hu : Orthonormal 𝕜 u :=
    hC.eigenvectorBasis.orthonormal.comp _
      (e.injective.comp (Fin.castLE_injective (min_le_right k _)))
  have hre_C : ∑ i : Fin r, RCLike.re ⟪C.toEuclideanLin (u i), u i⟫_𝕜 =
      TauCeti.prefixSum k hC.eigenvalues₀ := by
    have hterm (i : Fin r) : RCLike.re ⟪C.toEuclideanLin (u i), u i⟫_𝕜 =
        hC.eigenvalues₀ (Fin.castLE (min_le_right k _) i) := by
      have hnn : ⟪u i, u i⟫_𝕜 = 1 := by
        simp [u, inner_self_eq_norm_sq_to_K, hC.eigenvectorBasis.orthonormal.1]
      dsimp only [u]
      rw [hC.toEuclideanLin_eigenvectorBasis, inner_smul_left, hnn, mul_one,
        RCLike.conj_ofReal, RCLike.ofReal_re]
      exact hC.eigenvalues_apply_equivOfCardEq (Fin.castLE (min_le_right k _) i)
    simp_rw [hterm, ← TauCeti.prefixSum_min k, TauCeti.prefixSum_def]
    exact Finset.sum_bij (fun i _ ↦ Fin.castLE (min_le_right k _) i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsplit_smul (M : Matrix m m 𝕜) (c : ℝ) (i : Fin r) :
      RCLike.re ⟪(c • M).toEuclideanLin (u i), u i⟫_𝕜 =
        c * RCLike.re ⟪M.toEuclideanLin (u i), u i⟫_𝕜 := by
    rw [show c • M = (c : 𝕜) • M from by ext p q; simp [RCLike.real_smul_eq_coe_mul],
      map_smul, LinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  have hky (M : Matrix m m 𝕜) (hM : M.IsHermitian) :
      ∑ i : Fin r, RCLike.re ⟪M.toEuclideanLin (u i), u i⟫_𝕜 ≤
        TauCeti.prefixSum k hM.eigenvalues₀ := by
    have hle := (isSymmetric_toEuclideanLin_iff.mpr hM).sum_re_inner_apply_self_le_sum_eigenvalues
      finrank_euclideanSpace hu
    rw [Fintype.card_fin] at hle
    simpa only [← TauCeti.prefixSum_min k, TauCeti.prefixSum_def, IsHermitian.eigenvalues₀] using
      hle
  rw [← hre_C]
  simp only [C, map_add, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib, hsplit_smul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hky A hA) ha)
    (mul_le_mul_of_nonneg_left (hky B hB) hb)

/-- **Ky Fan prefix-sum subadditivity** for Hermitian matrices. -/
theorem IsHermitian.prefixSum_eigenvalues₀_add_le {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    TauCeti.prefixSum k (hA.add hB).eigenvalues₀ ≤
      TauCeti.prefixSum k hA.eigenvalues₀ + TauCeti.prefixSum k hB.eigenvalues₀ := by
  have h1 := hA.prefixSum_eigenvalues₀_smul_add_le hB zero_le_one zero_le_one k
  have hcongr := congrArg (TauCeti.prefixSum k) (eigenvalues₀_congr_local (by simp : (1 : ℝ) • A +
    (1 : ℝ) • B = A + B) ((hA.smul (IsSelfAdjoint.all 1)).add (hB.smul (IsSelfAdjoint.all 1)))
    (hA.add hB))
  simpa only [one_mul, hcongr] using h1

/-- `Matrix.majorizedHermitianSet 𝕜 m w` is convex over `ℝ`. -/
theorem convex_majorizedHermitianSet (w : Fin (Fintype.card m) → ℝ) :
    Convex ℝ (majorizedHermitianSet 𝕜 m w) := by
  rintro Γ₁ ⟨hΓ₁, hmaj₁⟩ Γ₂ ⟨hΓ₂, hmaj₂⟩ a b ha hb hab
  have hΓ : (a • Γ₁ + b • Γ₂).IsHermitian :=
    (hΓ₁.smul (IsSelfAdjoint.all a)).add (hΓ₂.smul (IsSelfAdjoint.all b))
  refine ⟨hΓ, ?_⟩
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hΓ.eigenvalues₀_antitone]
    have h1 := TauCeti.weaklySubmajorizedBy_iff.mp hmaj₁.weaklySubmajorizedBy k
    have h2 := TauCeti.weaklySubmajorizedBy_iff.mp hmaj₂.weaklySubmajorizedBy k
    rw [TauCeti.decSort_eq_self_of_antitone hΓ₁.eigenvalues₀_antitone] at h1
    rw [TauCeti.decSort_eq_self_of_antitone hΓ₂.eigenvalues₀_antitone] at h2
    calc TauCeti.prefixSum k hΓ.eigenvalues₀
        ≤ a * TauCeti.prefixSum k hΓ₁.eigenvalues₀ + b * TauCeti.prefixSum k hΓ₂.eigenvalues₀ :=
          hΓ₁.prefixSum_eigenvalues₀_smul_add_le hΓ₂ ha hb k
      _ ≤ a * TauCeti.prefixSum k (TauCeti.decSort w) +
            b * TauCeti.prefixSum k (TauCeti.decSort w) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = TauCeti.prefixSum k (TauCeti.decSort w) := by rw [← add_mul, hab, one_mul]
  · rw [sum_eigenvalues₀_eq_re_trace hΓ, trace_add, trace_smul, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, map_add, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul, ← sum_eigenvalues₀_eq_re_trace hΓ₁,
      ← sum_eigenvalues₀_eq_re_trace hΓ₂, hmaj₁.sum_eq, hmaj₂.sum_eq, ← add_mul, hab, one_mul]

/-- **Convex hull of the isospectral Hermitian orbit**: the real convex hull of
`isoSpectralHermitianSet 𝕜 m w` coincides with `majorizedHermitianSet 𝕜 m w`. -/
theorem convexHull_isoSpectralHermitianSet_eq (w : Fin (Fintype.card m) → ℝ) :
    convexHull ℝ (isoSpectralHermitianSet 𝕜 m w) = majorizedHermitianSet 𝕜 m w := by
  refine subset_antisymm (convexHull_min (isoSpectralHermitianSet_subset_majorizedHermitianSet w)
    (convex_majorizedHermitianSet w)) ?_
  rintro Γ ⟨hΓ, hmaj⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let U₀ : Matrix m m 𝕜 := (hΓ.eigenvectorUnitary : Matrix m m 𝕜)
  let L : (Fin (Fintype.card m) → ℝ) →ₗ[ℝ] Matrix m m 𝕜 :=
    { toFun := fun d ↦ U₀ * diagonal (fun i ↦ (d (e.symm i) : 𝕜)) * star U₀
      map_add' := fun d₁ d₂ ↦ by
        rw [show (diagonal fun i ↦ (((d₁ + d₂) (e.symm i) : ℝ) : 𝕜)) =
          diagonal (fun i ↦ (d₁ (e.symm i) : 𝕜)) + diagonal (fun i ↦ (d₂ (e.symm i) : 𝕜))
          from by ext i j; by_cases hij : i = j <;> simp [hij], mul_add, add_mul]
      map_smul' := fun c d ↦ by
        rw [show (diagonal fun i ↦ (((c • d) (e.symm i) : ℝ) : 𝕜)) =
          c • diagonal (fun i ↦ (d (e.symm i) : 𝕜)) from by
            ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul],
          Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hL_eig : L hΓ.eigenvalues₀ = Γ := by
    have hev : (fun i ↦ (hΓ.eigenvalues₀ (e.symm i) : 𝕜)) = RCLike.ofReal ∘ hΓ.eigenvalues := by
      ext i; change ((hΓ.eigenvalues₀ (e.symm i) : ℝ) : 𝕜) = ((hΓ.eigenvalues i : ℝ) : 𝕜)
      rw [← hΓ.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
    have hs := hΓ.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    change U₀ * diagonal (fun i ↦ (hΓ.eigenvalues₀ (e.symm i) : 𝕜)) * star U₀ = Γ
    rw [hev]; exact hs.symm
  have hL_image : L '' Set.range (fun σ : Equiv.Perm (Fin (Fintype.card m)) ↦ w ∘ σ) ⊆
      isoSpectralHermitianSet 𝕜 m w := by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, isoSpectralHermitianSet_comp_perm] using
      unitary_conj_diagonal_mem_isoSpectral hΓ.eigenvectorUnitary.property (w ∘ σ)
  rw [← hL_eig]
  exact convexHull_mono hL_image (L.image_convexHull _ ▸ Set.mem_image_of_mem L
    (TauCeti.majorizedBy_iff_mem_convexHull_perm.mp hmaj))

end ConvexHullOrbit

section TraceVariational

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma sum_mul_doublyStochastic_bounds {N : ℕ} (x y : Fin N → ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin N)) :
    ∑ i, TauCeti.incSort x i * TauCeti.decSort y i ≤ ∑ i, x i * (P *ᵥ y) i ∧
      ∑ i, x i * (P *ᵥ y) i ≤ ∑ i, TauCeti.decSort x i * TauCeti.decSort y i := by
  let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ i, x i * u i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  let S : Set (Fin N → ℝ) := Set.range fun σ : Equiv.Perm (Fin N) ↦ y ∘ σ
  have hmem : P *ᵥ y ∈ convexHull ℝ S := Matrix.mulVec_mem_convexHull_range_comp_perm hP y
  have hlo : S ⊆ φ ⁻¹' Set.Ici (∑ i, TauCeti.incSort x i * TauCeti.decSort y i) := by
    rintro _ ⟨σ, rfl⟩
    simpa only [Set.mem_preimage, Set.mem_Ici, φ, LinearMap.coe_mk, AddHom.coe_mk,
      TauCeti.decSort_comp_perm] using TauCeti.sum_mul_incSort_decSort_le x (y ∘ σ)
  have hhi : S ⊆ φ ⁻¹' Set.Iic (∑ i, TauCeti.decSort x i * TauCeti.decSort y i) := by
    rintro _ ⟨σ, rfl⟩
    have h1 := TauCeti.sum_mul_le_incSort_incSort x (y ∘ σ)
    rw [TauCeti.incSort_comp_perm, TauCeti.incSort_eq_decSort_rev x,
      TauCeti.incSort_eq_decSort_rev y] at h1
    exact Set.mem_preimage.mpr (Set.mem_Iic.mpr (h1.trans_eq
      (Equiv.sum_comp Fin.revPerm (fun i ↦ TauCeti.decSort x i * TauCeti.decSort y i))))
  exact ⟨convexHull_min hlo ((convex_Ici _).linear_preimage φ) hmem,
    convexHull_min hhi ((convex_Iic _).linear_preimage φ) hmem⟩

private lemma re_trace_mul_eq_sum_eigenvalues₀_mulVec {H Γ : Matrix m m 𝕜}
    (hH : H.IsHermitian) (hΓ : Γ.IsHermitian) :
    ∃ P ∈ doublyStochastic ℝ (Fin (Fintype.card m)),
      RCLike.re (H * Γ).trace = ∑ a, hH.eigenvalues₀ a * (P *ᵥ hΓ.eigenvalues₀) a := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let U : Matrix m m 𝕜 := star (hH.eigenvectorUnitary : Matrix m m 𝕜) * hΓ.eigenvectorUnitary
  have hQ : (of fun i j ↦ ‖⟪hH.eigenvectorBasis i, hΓ.eigenvectorBasis j⟫_𝕜‖ ^ 2) ∈
      doublyStochastic ℝ m := by
    have h := of_norm_sq_mem_doublyStochastic
      (Submonoid.mul_mem _
          (Unitary.star_mem hH.eigenvectorUnitary.property) hΓ.eigenvectorUnitary.property)
    simpa only [U, hH.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hΓ] using h
  refine ⟨(of fun i j ↦ ‖⟪hH.eigenvectorBasis i, hΓ.eigenvectorBasis j⟫_𝕜‖ ^ 2).reindex
    e.symm e.symm, reindex_mem_doublyStochastic hQ, ?_⟩
  have hcfc := hH.re_trace_cfc_mul_cfc hΓ _root_.id _root_.id
  rw [cfc_id (R := ℝ) (a := H) hH.isSelfAdjoint,
    cfc_id (R := ℝ) (a := Γ) hΓ.isSelfAdjoint, ← Equiv.sum_comp e] at hcfc
  rw [hcfc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp e, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm, id_eq, e,
    hH.eigenvalues_apply_equivOfCardEq, hΓ.eigenvalues_apply_equivOfCardEq, mul_assoc]
  rw [mul_comm (hΓ.eigenvalues₀ b)]

/-- **Lower Hermitian trace-pairing inequality** (opposite eigenvalue order). -/
theorem IsHermitian.sum_eigenvaluesInc_mul_eigenvalues₀_le_re_trace_mul {H Γ : Matrix m m 𝕜}
    (hH : H.IsHermitian) (hΓ : Γ.IsHermitian) :
    ∑ k, hH.eigenvaluesInc k * hΓ.eigenvalues₀ k ≤ RCLike.re (H * Γ).trace := by
  obtain ⟨P, hP, htr⟩ := re_trace_mul_eq_sum_eigenvalues₀_mulVec hH hΓ
  have hlo := (sum_mul_doublyStochastic_bounds hH.eigenvalues₀ hΓ.eigenvalues₀ hP).1
  have hinc : TauCeti.incSort hH.eigenvalues₀ = hH.eigenvaluesInc := by
    rw [TauCeti.incSort_eq_decSort_rev,
      TauCeti.decSort_eq_self_of_antitone hH.eigenvalues₀_antitone]
    ext k; simp [IsHermitian.eigenvaluesInc_def]
  rw [hinc, TauCeti.decSort_eq_self_of_antitone hΓ.eigenvalues₀_antitone] at hlo
  linarith

/-- **Upper Hermitian trace-pairing inequality** (same eigenvalue order). -/
theorem IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul_eigenvalues₀ {H Γ : Matrix m m 𝕜}
    (hH : H.IsHermitian) (hΓ : Γ.IsHermitian) :
    RCLike.re (H * Γ).trace ≤ ∑ k, hH.eigenvalues₀ k * hΓ.eigenvalues₀ k := by
  obtain ⟨P, hP, htr⟩ := re_trace_mul_eq_sum_eigenvalues₀_mulVec hH hΓ
  have hhi := (sum_mul_doublyStochastic_bounds hH.eigenvalues₀ hΓ.eigenvalues₀ hP).2
  rw [TauCeti.decSort_eq_self_of_antitone hH.eigenvalues₀_antitone,
    TauCeti.decSort_eq_self_of_antitone hΓ.eigenvalues₀_antitone] at hhi
  linarith

/-- **Lower GOK trace bound on majorized ensembles**. -/
theorem IsHermitian.sum_eigenvaluesInc_mul_decSort_le_re_trace_mul {H Γ : Matrix m m 𝕜}
    (hH : H.IsHermitian) {w : Fin (Fintype.card m) → ℝ}
    (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w) :
    ∑ k, hH.eigenvaluesInc k * TauCeti.decSort w k ≤ RCLike.re (H * Γ).trace := by
  rcases hΓ with ⟨hΓ, hmaj⟩
  obtain ⟨D, hD, hDeq⟩ := TauCeti.majorizedBy_iff_exists_doublyStochastic.mp hmaj
  have hlo := (sum_mul_doublyStochastic_bounds hH.eigenvaluesInc w hD).1
  rw [TauCeti.incSort_eq_self_of_monotone hH.eigenvaluesInc_mono, ← hDeq] at hlo
  exact hlo.trans (hH.sum_eigenvaluesInc_mul_eigenvalues₀_le_re_trace_mul hΓ)

/-- **Upper GOK trace bound on majorized ensembles**. -/
theorem IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul_decSort {H Γ : Matrix m m 𝕜}
    (hH : H.IsHermitian) {w : Fin (Fintype.card m) → ℝ}
    (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w) :
    RCLike.re (H * Γ).trace ≤ ∑ k, hH.eigenvalues₀ k * TauCeti.decSort w k := by
  rcases hΓ with ⟨hΓ, hmaj⟩
  obtain ⟨D, hD, hDeq⟩ := TauCeti.majorizedBy_iff_exists_doublyStochastic.mp hmaj
  have hhi := (sum_mul_doublyStochastic_bounds hH.eigenvalues₀ w hD).2
  rw [TauCeti.decSort_eq_self_of_antitone hH.eigenvalues₀_antitone, ← hDeq] at hhi
  exact (hH.re_trace_mul_le_sum_eigenvalues₀_mul_eigenvalues₀ hΓ).trans hhi

private lemma exists_mem_isoSpectral_trace_eq_of_perm {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (w : Fin (Fintype.card m) → ℝ) (σ : Equiv.Perm (Fin (Fintype.card m))) :
    ∃ Γ ∈ isoSpectralHermitianSet 𝕜 m w,
      RCLike.re (H * Γ).trace = ∑ k, hH.eigenvalues₀ k * TauCeti.decSort w (σ k) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let U₀ : Matrix m m 𝕜 := (hH.eigenvectorUnitary : Matrix m m 𝕜)
  let Γ : Matrix m m 𝕜 :=
    U₀ * diagonal (fun i ↦ ((TauCeti.decSort w (σ (e.symm i)) : ℝ) : 𝕜)) * star U₀
  refine ⟨Γ, ?_, ?_⟩
  · have hmem := unitary_conj_diagonal_mem_isoSpectral hH.eigenvectorUnitary.property
      (TauCeti.decSort w ∘ σ)
    simpa only [Γ, Function.comp_apply, isoSpectralHermitianSet_comp_perm,
      mem_isoSpectralHermitianSet_iff, TauCeti.decSort_decSort] using hmem
  · have hHspec : H = U₀ * diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) * star U₀ := by
      have hs := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U₀, Function.comp_def] using hs
    have hUU : star U₀ * U₀ = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hmul : H * Γ = U₀ * (diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) *
        diagonal (fun i ↦ ((TauCeti.decSort w (σ (e.symm i)) : ℝ) : 𝕜))) * star U₀ := by
      conv_lhs => rw [hHspec]
      calc U₀ * diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) * star U₀ * Γ
          = U₀ * (diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) * (star U₀ * U₀) *
              diagonal (fun i ↦ ((TauCeti.decSort w (σ (e.symm i)) : ℝ) : 𝕜))) * star U₀ := by
            simp only [Γ, Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.mul_one]
    rw [hmul, trace_mul_cycle, hUU, one_mul, diagonal_mul_diagonal, trace_diagonal, map_sum,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [e, hH.eigenvalues_apply_equivOfCardEq, Equiv.symm_apply_apply,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Exact attainment of the minimum trace pairing on `isoSpectralHermitianSet 𝕜 m w`. -/
theorem IsHermitian.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_min {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) :
    ∃ Γ ∈ isoSpectralHermitianSet 𝕜 m w,
      RCLike.re (H * Γ).trace = ∑ k, hH.eigenvaluesInc k * TauCeti.decSort w k := by
  obtain ⟨Γ, hΓ, htr⟩ := exists_mem_isoSpectral_trace_eq_of_perm hH w Fin.revPerm
  refine ⟨Γ, hΓ, ?_⟩
  rw [htr, ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Fin.revPerm_apply, Fin.rev_rev, IsHermitian.eigenvaluesInc_def]

/-- Exact attainment of the maximum trace pairing on `isoSpectralHermitianSet 𝕜 m w`. -/
theorem IsHermitian.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_max {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) :
    ∃ Γ ∈ isoSpectralHermitianSet 𝕜 m w,
      RCLike.re (H * Γ).trace = ∑ k, hH.eigenvalues₀ k * TauCeti.decSort w k :=
  exists_mem_isoSpectral_trace_eq_of_perm hH w 1

private lemma sInf_re_trace_mul_between {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (w : Fin (Fintype.card m) → ℝ) {S : Set (Matrix m m 𝕜)}
    (hlo : isoSpectralHermitianSet 𝕜 m w ⊆ S) (hhi : S ⊆ majorizedHermitianSet 𝕜 m w) :
    sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' S) =
      ∑ k, hH.eigenvaluesInc k * TauCeti.decSort w k := by
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨Γ, hΓ, htr⟩ ↦
    htr ▸ hH.sum_eigenvaluesInc_mul_decSort_le_re_trace_mul (hhi hΓ)⟩
  obtain ⟨Γ, hΓ, htr⟩ := hH.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_min w
  exact ⟨Γ, hlo hΓ, htr⟩

private lemma sSup_re_trace_mul_between {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) {S : Set (Matrix m m 𝕜)}
    (hlo : isoSpectralHermitianSet 𝕜 m w ⊆ S) (hhi : S ⊆ majorizedHermitianSet 𝕜 m w) :
    sSup ((fun Γ ↦ RCLike.re (H * Γ).trace) '' S) = ∑ k, w k * hH.eigenvalues₀ k := by
  have hmax : IsGreatest ((fun Γ ↦ RCLike.re (H * Γ).trace) '' S)
      (∑ k, hH.eigenvalues₀ k * TauCeti.decSort w k) := by
    refine ⟨?_, fun _ ⟨Γ, hΓ, htr⟩ ↦
      htr ▸ hH.re_trace_mul_le_sum_eigenvalues₀_mul_decSort (hhi hΓ)⟩
    obtain ⟨Γ, hΓ, htr⟩ := hH.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_max w
    exact ⟨Γ, hlo hΓ, htr⟩
  rw [hmax.csSup_eq, TauCeti.decSort_eq_self_of_antitone hw]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Gross–Oliveira–Kohn (GOK) variational principle** on `isoSpectralHermitianSet` (general
weight tuple `w`). -/
theorem IsHermitian.sInf_re_trace_mul_isoSpectralHermitianSet {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) :
    sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' isoSpectralHermitianSet 𝕜 m w) =
      ∑ k, hH.eigenvaluesInc k * TauCeti.decSort w k :=
  sInf_re_trace_mul_between hH w Set.Subset.rfl
    (isoSpectralHermitianSet_subset_majorizedHermitianSet w)

/-- **Gross–Oliveira–Kohn (GOK) variational principle** on `majorizedHermitianSet` (general
weight tuple `w`). -/
theorem IsHermitian.sInf_re_trace_mul_majorizedHermitianSet {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (w : Fin (Fintype.card m) → ℝ) :
    sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' majorizedHermitianSet 𝕜 m w) =
      ∑ k, hH.eigenvaluesInc k * TauCeti.decSort w k :=
  sInf_re_trace_mul_between hH w (isoSpectralHermitianSet_subset_majorizedHermitianSet w)
    Set.Subset.rfl

/-- **Gross–Oliveira–Kohn (GOK) variational principle** on `isoSpectralHermitianSet` for antitone
ensemble weights `w`. -/
theorem IsHermitian.sInf_re_trace_mul_isoSpectral {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' isoSpectralHermitianSet 𝕜 m w) =
      ∑ k, w k * hH.eigenvaluesInc k := by
  rw [hH.sInf_re_trace_mul_isoSpectralHermitianSet w, TauCeti.decSort_eq_self_of_antitone hw]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Gross–Oliveira–Kohn (GOK) variational principle** on `majorizedHermitianSet` for antitone
ensemble weights `w`. -/
theorem IsHermitian.sInf_re_trace_mul_majorized {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' majorizedHermitianSet 𝕜 m w) =
      ∑ k, w k * hH.eigenvaluesInc k := by
  rw [hH.sInf_re_trace_mul_majorizedHermitianSet w, TauCeti.decSort_eq_self_of_antitone hw]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Maximum trace variational identity** on `isoSpectralHermitianSet` for antitone weights `w`.
-/
theorem IsHermitian.sSup_re_trace_mul_isoSpectral {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    sSup ((fun Γ ↦ RCLike.re (H * Γ).trace) '' isoSpectralHermitianSet 𝕜 m w) =
      ∑ k, w k * hH.eigenvalues₀ k :=
  sSup_re_trace_mul_between hH hw Set.Subset.rfl
    (isoSpectralHermitianSet_subset_majorizedHermitianSet w)

/-- **Maximum trace variational identity** on `majorizedHermitianSet` for antitone weights `w`. -/
theorem IsHermitian.sSup_re_trace_mul_majorized {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {w : Fin (Fintype.card m) → ℝ} (hw : Antitone w) :
    sSup ((fun Γ ↦ RCLike.re (H * Γ).trace) '' majorizedHermitianSet 𝕜 m w) =
      ∑ k, w k * hH.eigenvalues₀ k :=
  sSup_re_trace_mul_between hH hw (isoSpectralHermitianSet_subset_majorizedHermitianSet w)
    Set.Subset.rfl

end TraceVariational

section EntropyMajorization

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The von Neumann entropy of a Hermitian matrix expressed via `hΓ.eigenvalues₀`. -/
theorem IsHermitian.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ {Γ : Matrix m m 𝕜}
    (hΓ : Γ.IsHermitian) :
    Γ.vonNeumannEntropy = ∑ k, Real.negMulLog (hΓ.eigenvalues₀ k) := by
  rw [hΓ.vonNeumannEntropy_eq_sum_negMulLog,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))]
  simp only [hΓ.eigenvalues_apply_equivOfCardEq]

/-- **Schur-concavity of von Neumann entropy (Hermitian form)**. -/
theorem IsHermitian.vonNeumannEntropy_le_of_majorizedBy {Γ Γ' : Matrix m m 𝕜}
    (hΓ : Γ.IsHermitian) (hΓ' : Γ'.IsHermitian) (hnn : ∀ i, 0 ≤ hΓ'.eigenvalues₀ i)
    (hmaj : TauCeti.MajorizedBy hΓ.eigenvalues₀ hΓ'.eigenvalues₀) :
    Γ'.vonNeumannEntropy ≤ Γ.vonNeumannEntropy := by
  rw [hΓ.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀,
    hΓ'.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀]
  exact hmaj.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog hnn

/-- **Schur-concavity of von Neumann entropy (PSD form)**. -/
theorem PosSemidef.vonNeumannEntropy_le_of_majorizedBy {Γ Γ' : Matrix m m 𝕜}
    (hΓ : Γ.PosSemidef) (hΓ' : Γ'.PosSemidef)
    (hmaj : TauCeti.MajorizedBy hΓ.isHermitian.eigenvalues₀ hΓ'.isHermitian.eigenvalues₀) :
    Γ'.vonNeumannEntropy ≤ Γ.vonNeumannEntropy :=
  hΓ.isHermitian.vonNeumannEntropy_le_of_majorizedBy hΓ'.isHermitian hΓ'.eigenvalues₀_nonneg hmaj

/-- Every matrix in `isoSpectralHermitianSet 𝕜 m w` has von Neumann entropy
`∑ i, Real.negMulLog (w i)`. -/
theorem vonNeumannEntropy_eq_of_mem_isoSpectralHermitianSet {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hΓ : Γ ∈ isoSpectralHermitianSet 𝕜 m w) :
    Γ.vonNeumannEntropy = ∑ i, Real.negMulLog (w i) := by
  rcases hΓ with ⟨hΓ, heq⟩; obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort w
  rw [hΓ.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀, heq, hσ]
  exact Equiv.sum_comp σ (fun i ↦ Real.negMulLog (w i))

/-- Every matrix in `majorizedHermitianSet 𝕜 m w` (`0 ≤ w`) has entropy at least
`∑ i, Real.negMulLog (w i)`. -/
theorem le_vonNeumannEntropy_of_mem_majorizedHermitianSet {Γ : Matrix m m 𝕜}
    {w : Fin (Fintype.card m) → ℝ} (hΓ : Γ ∈ majorizedHermitianSet 𝕜 m w)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i, Real.negMulLog (w i) ≤ Γ.vonNeumannEntropy := by
  rcases hΓ with ⟨hΓ, hmaj⟩; rw [hΓ.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀]
  exact hmaj.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog hw

/-- The infimum of `vonNeumannEntropy` over `majorizedHermitianSet 𝕜 m w` (`0 ≤ w`) equals
`∑ i, Real.negMulLog (w i)`. -/
theorem sInf_vonNeumannEntropy_majorizedHermitianSet {w : Fin (Fintype.card m) → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    sInf (vonNeumannEntropy '' majorizedHermitianSet 𝕜 m w) = ∑ i, Real.negMulLog (w i) := by
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨Γ, hΓ, h⟩ ↦
    h ▸ le_vonNeumannEntropy_of_mem_majorizedHermitianSet hΓ hw⟩
  obtain ⟨Γ, hΓ⟩ := isoSpectralHermitianSet_nonempty (𝕜 := 𝕜) (m := m) w
  exact ⟨Γ, isoSpectralHermitianSet_subset_majorizedHermitianSet w hΓ,
    vonNeumannEntropy_eq_of_mem_isoSpectralHermitianSet hΓ⟩

end EntropyMajorization

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two_pair (a b : ℝ) (hab : b ≤ a) :
    (isHermitian_diagonal_ofReal_local (𝕜 := ℂ)
      (fun i : Fin 2 ↦ if i.val = 0 then a else b)).eigenvalues₀ =
      fun i : Fin (Fintype.card (Fin 2)) ↦ if i.val = 0 then a else b := by
  rw [eigenvalues₀_diagonal_eq_decSort]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c := finCongr (Fintype.card_fin 2)
  have hcomp : (fun i : Fin 2 ↦ if i.val = 0 then a else b) ∘ e =
      (fun i : Fin (Fintype.card (Fin 2)) ↦ if i.val = 0 then a else b) ∘ (e.trans c.symm) := by
    ext i; dsimp only [c]; simp only [Function.comp_apply, Equiv.trans_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast]
  rw [hcomp, TauCeti.decSort_comp_perm]
  exact TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all

/-- **Non-commuting two-level Pauli-X witness**: for `w = (3 / 4, 1 / 4)` and the Pauli-X
Hamiltonian `H` on `Fin 2` over `ℂ`, the GOK infimum over both `isoSpectralHermitianSet` and
`majorizedHermitianSet` equals `-(1 / 2)`, an interior diagonal density matrix `Γ₁` fails to
commute with `H` and has strictly larger trace energy and von Neumann entropy than `Γ_w`. -/
theorem exists_ensembleVariational_witness_fin_two :
    ∃ (H Γ_min Γ₁ Γ_w : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℝ),
      H.IsHermitian ∧ Antitone w ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      Γ_min ∈ isoSpectralHermitianSet ℂ (Fin 2) w ∧
      Γ_w ∈ isoSpectralHermitianSet ℂ (Fin 2) w ∧
      Γ₁ ∈ majorizedHermitianSet ℂ (Fin 2) w ∧
      Γ₁ ∉ isoSpectralHermitianSet ℂ (Fin 2) w ∧
      Γ₁.IsDensityMatrix ∧ H * Γ₁ ≠ Γ₁ * H ∧
      RCLike.re (H * Γ_min).trace = -(1 / 2 : ℝ) ∧
      RCLike.re (H * Γ₁).trace = 0 ∧
      sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' isoSpectralHermitianSet ℂ (Fin 2) w) =
        -(1 / 2 : ℝ) ∧
      sInf ((fun Γ ↦ RCLike.re (H * Γ).trace) '' majorizedHermitianSet ℂ (Fin 2) w) =
        -(1 / 2 : ℝ) ∧
      Γ_w.vonNeumannEntropy < Γ₁.vonNeumannEntropy := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let w : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.val = 0 then 3 / 4 else 1 / 4
  let d₁ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 5 / 8 else 3 / 8
  let Γ₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d₁ i : ℂ)
  let Γ_w : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (w i : ℂ)
  let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
  let i1 : Fin (Fintype.card (Fin 2)) :=
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsum2 (f : Fin (Fintype.card (Fin 2)) → ℝ) : ∑ k, f k = f i0 + f i1 := by
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two]; rfl
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; simp [i0, i1, Fintype.card_fin] at this
  have hsplit (i : Fin (Fintype.card (Fin 2))) : i = i0 ∨ i = i1 := by
    have := i.isLt.trans_eq (Fintype.card_fin 2)
    simp only [Fin.ext_iff, i0, i1, Fintype.card_fin]; omega
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hw_anti : Antitone w := fun i j hij ↦ by
    dsimp only [w]; split_ifs <;> norm_num
    have := Fin.le_def.mp hij; omega
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw1 : ∑ i, w i = 1 := by rw [hsum2]; dsimp only [w, i0, i1]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH_det : H.det = -1 := by rw [Matrix.det_fin_two]; simp [H]
  have hH_tr : H.trace = 0 := by rw [Matrix.trace_fin_two]; simp [H]
  have hH_inc0 : hH.eigenvaluesInc i0 = -1 := by
    have h := hH.minEigenvalue_fin_two; rw [hH_tr, hH_det] at h; norm_num [hsqrt4] at h
    simpa [IsHermitian.minEigenvalue_def, i0] using h
  have hH_inc1 : hH.eigenvaluesInc i1 = 1 := by
    have h := hH.maxEigenvalue_fin_two; rw [hH_tr, hH_det] at h; norm_num [hsqrt4] at h
    simpa [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last, i1] using h
  have hsum_val : (∑ k : Fin (Fintype.card (Fin 2)), w k * hH.eigenvaluesInc k) =
      -(1 / 2 : ℝ) := by
    rw [hsum2, hH_inc0, hH_inc1]; dsimp only [w, i0, i1]; norm_num
  obtain ⟨Γ_min, hΓ_min_mem, hΓ_min_tr⟩ :=
    hH.exists_mem_isoSpectralHermitianSet_re_trace_mul_eq_min w
  have hΓ_min_val : RCLike.re (H * Γ_min).trace = -(1 / 2 : ℝ) := by
    rw [hΓ_min_tr, TauCeti.decSort_eq_self_of_antitone hw_anti]
    simpa only [mul_comm] using hsum_val
  have hΓ₁_herm : Γ₁.IsHermitian := isHermitian_diagonal_ofReal_local _
  have hΓ₁_eig : hΓ₁_herm.eigenvalues₀ =
      fun i : Fin (Fintype.card (Fin 2)) ↦ if i.val = 0 then 5 / 8 else 3 / 8 :=
    eigenvalues₀_diagonal_fin_two_pair (5 / 8) (3 / 8) (by norm_num)
  have hΓ₁_maj : Γ₁ ∈ majorizedHermitianSet ℂ (Fin 2) w := by
    refine ⟨hΓ₁_herm, TauCeti.majorizedBy_iff_mem_convexHull_perm.mpr ?_⟩
    let S : Set (Fin (Fintype.card (Fin 2)) → ℝ) :=
      Set.range fun σ : Equiv.Perm (Fin (Fintype.card (Fin 2))) ↦ w ∘ σ
    have heq : hΓ₁_herm.eigenvalues₀ =
        (3 / 4 : ℝ) • (w ∘ (1 : Equiv.Perm (Fin (Fintype.card (Fin 2))))) +
          (1 / 4 : ℝ) • (w ∘ Equiv.swap i0 i1) := by
      ext i; rw [hΓ₁_eig]
      rcases hsplit i with rfl | rfl <;>
        simp [w, i0, i1, Fintype.card_fin] <;> norm_num
    rw [heq]
    exact (convex_convexHull ℝ S) (a := (3 / 4 : ℝ)) (b := (1 / 4 : ℝ))
      (subset_convexHull ℝ S ⟨(1 : Equiv.Perm (Fin (Fintype.card (Fin 2)))), rfl⟩)
      (subset_convexHull ℝ S ⟨Equiv.swap i0 i1, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  have hΓ₁_not_iso : Γ₁ ∉ isoSpectralHermitianSet ℂ (Fin 2) w := by
    rintro ⟨hΓ₁', heq⟩
    have h0 := congrFun ((hΓ₁_eig.symm.trans (eigenvalues₀_congr_local rfl hΓ₁_herm hΓ₁')).trans
      (heq.trans (TauCeti.decSort_eq_self_of_antitone hw_anti))) i0
    dsimp only [w, i0] at h0; norm_num at h0
  have hΓ_w_herm : Γ_w.IsHermitian := isHermitian_diagonal_ofReal_local _
  have hΓ_w_mem : Γ_w ∈ isoSpectralHermitianSet ℂ (Fin 2) w := by
    refine ⟨hΓ_w_herm, ?_⟩
    rw [TauCeti.decSort_eq_self_of_antitone hw_anti]
    exact eigenvalues₀_diagonal_fin_two_pair (3 / 4) (1 / 4) (by norm_num)
  have hcomm : H * Γ₁ ≠ Γ₁ * H := fun h ↦ by
    have h01 := congr_fun₂ h 0 1; simp [H, Γ₁, d₁, Matrix.mul_apply] at h01
  have htr₁ : RCLike.re (H * Γ₁).trace = 0 := by
    have htrc : (H * Γ₁).trace = 0 := by
      rw [Matrix.trace_fin_two]; simp [H, Γ₁, Matrix.mul_apply]
    simp [htrc]
  have hent_lt : Γ_w.vonNeumannEntropy < Γ₁.vonNeumannEntropy := by
    rw [vonNeumannEntropy_eq_of_mem_isoSpectralHermitianSet hΓ_w_mem,
      hΓ₁_herm.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀, hΓ₁_eig, hsum2, hsum2]
    dsimp only [w, i0, i1]
    have hsc := Real.strictConcaveOn_negMulLog.2 (show (3 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num)
    have hsc' := Real.strictConcaveOn_negMulLog.2 (show (1 / 4 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (3 / 4 : ℝ) ∈ Set.Ici 0 by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num)
    simp only [smul_eq_mul] at hsc hsc'
    norm_num [Fintype.card_fin] at hsc hsc' ⊢; linarith
  exact ⟨H, Γ_min, Γ₁, Γ_w, w, hH, hw_anti, hw0, hw1, hΓ_min_mem, hΓ_w_mem, hΓ₁_maj,
    hΓ₁_not_iso, isDensityMatrix_of_mem_majorizedHermitianSet hΓ₁_maj hw0 hw1, hcomm,
    hΓ_min_val, htr₁, (hH.sInf_re_trace_mul_isoSpectral hw_anti).trans hsum_val,
    (hH.sInf_re_trace_mul_majorized hw_anti).trans hsum_val, hent_lt⟩

end Witnesses

end Matrix
