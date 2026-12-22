/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.LinearAlgebra.Matrix.IsospectralStaircase
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.Topology.Separation.HausdorffQuotient
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Hessenberg Varieties and Twin Unitary Quotients

Reusable theory of Hessenberg varieties $\mathrm{Hess}(A, h)$ on complete flags
`Module.CompleteFlag` over division rings and fields, matrix and unitary staircase
characterizations, the compact unitary model $H_h(\Lambda) \subseteq U(n) / T^n$, and
Cherepanov's twin orbit-space homeomorphism $H_h(\Lambda) / T^n \simeq_t M_h(\Lambda) / T^n$
for injective real spectra $\Lambda$, all under standard Lean axioms.

## Main declarations

* **General Hessenberg varieties & matrix characterizations** (`PaperLib.Module`):
  `IsHessenbergFlag`, `hessenbergVariety`, `hessenbergVariety_mono`,
  `hessenbergVariety_fullHessenberg`, `mem_hessenbergVariety_diagonalHessenberg_iff`,
  `mapEquiv_mem_hessenbergVariety_iff`, `stdCompleteFlag_mem_hessenbergVariety_mulVecLin_iff`,
  `smul_stdCompleteFlag_mem_hessenbergVariety_iff`, `unitaryFlagEquivCompleteFlag`,
  `unitary_smul_stdCompleteFlag_mem_hessenbergVariety_iff`.
* **Twin unitary quotients & Cherepanov homeomorphism** (`PaperLib.AlgebraicGeometry.FlagVariety`):
  `unitarySpectralMap`, `unitarySpectralMap_eq_iff`, `unitaryHessenbergLift`,
  `unitaryHessenbergSet`, `unitaryHessenbergSetEquiv`, `hessenbergFlagQuotientHomeomorph`,
  `staircaseQuotientHomeomorph`, `HessenbergFlagOrbit`, `StaircaseOrbit`, `DoubleTorusOrbit`,
  `doubleHomeomorphHessenbergFlagOrbit`, `doubleHomeomorphStaircaseOrbit`,
  `twinOrbitSpaceHomeomorph`, `staircaseOrbitDiagReal_twinOrbitSpaceHomeomorph`.

## References

* F. De Mari, C. Procesi, M. A. Shayman, *Hessenberg Varieties*, Trans. Amer. Math. Soc. 332
  (1992), 529–534.
* J. S. Tymoczko, *Linear conditions imposed on flag varieties*, Amer. J. Math. 128 (2006),
  1587–1604.
* P. Brosnan, T. Y. Chow, *Unit interval orders and the dot action on the cohomology of regular
  semisimple Hessenberg varieties*, Adv. Math. 329 (2018), 955–1001.
* S. Kumar, *Kac-Moody Groups, their Flag Varieties and Representation Theory*, Progress in
  Mathematics 204, Birkhäuser, 2002.
-/

public section

open scoped Matrix

/-! ### 1. General Hessenberg varieties on complete flags -/

namespace PaperLib.Module

open _root_.Module (CompleteFlag stdCompleteFlag mem_stdCompleteFlag_subspace_iff)

section GeneralHessenberg

variable {K : Type*} [DivisionRing K] {n : ℕ} {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A complete flag $F \in \mathrm{Fl}_n(V)$ satisfies the **Hessenberg condition** for
$h : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ and $A \in \mathrm{End}_K(V)$ if
$A(F_{i+1}) \le F_{h(i)+1}$ for every $0 \le i < n$. -/
def IsHessenbergFlag (h : Fin n → Fin n) (A : V →ₗ[K] V) (F : CompleteFlag K n V) : Prop :=
  ∀ i : Fin n, (F.subspace i.succ).map A ≤ F.subspace (h i).succ

theorem isHessenbergFlag_iff {h : Fin n → Fin n} {A : V →ₗ[K] V} {F : CompleteFlag K n V} :
    IsHessenbergFlag h A F ↔
      ∀ i : Fin n, (F.subspace i.succ).map A ≤ F.subspace (h i).succ := Iff.rfl

/-- The **Hessenberg variety** $\mathrm{Hess}(A, h) \subseteq \mathrm{Fl}_n(V)$. -/
def hessenbergVariety (h : Fin n → Fin n) (A : V →ₗ[K] V) : Set (CompleteFlag K n V) :=
  {F | IsHessenbergFlag h A F}

@[grind =]
theorem mem_hessenbergVariety_iff {h : Fin n → Fin n} {A : V →ₗ[K] V} {F : CompleteFlag K n V} :
    F ∈ hessenbergVariety h A ↔
      ∀ i : Fin n, (F.subspace i.succ).map A ≤ F.subspace (h i).succ := Iff.rfl

/-- Monotonicity of `PaperLib.Module.hessenbergVariety` in `h`. -/
theorem hessenbergVariety_mono {h₁ h₂ : Fin n → Fin n} (hle : h₁ ≤ h₂) (A : V →ₗ[K] V) :
    hessenbergVariety h₁ A ⊆ hessenbergVariety h₂ A := fun F hF i ↦
  (hF i).trans (F.mono (Fin.succ_le_succ_iff.mpr (hle i)))

/-- For `Matrix.fullHessenberg n`, the Hessenberg variety is all of $\mathrm{Fl}_n(V)$. -/
theorem hessenbergVariety_fullHessenberg (A : V →ₗ[K] V) :
    hessenbergVariety (Matrix.fullHessenberg n) A = Set.univ := by
  ext F; refine ⟨fun _ ↦ trivial, fun _ i ↦ ?_⟩
  have hlast : (Matrix.fullHessenberg n i).succ = Fin.last n := Fin.ext (by
    have := i.isLt; simp only [Fin.val_succ, Matrix.fullHessenberg_apply_val, Fin.val_last]; omega)
  rw [hlast, F.subspace_last]; exact le_top

/-- For `Matrix.diagonalHessenberg n`, a flag lies in $\mathrm{Hess}(A, \mathrm{id})$ iff every
subspace $F_i$ ($0 \le i \le n$) is $A$-invariant. -/
theorem mem_hessenbergVariety_diagonalHessenberg_iff (A : V →ₗ[K] V) (F : CompleteFlag K n V) :
    F ∈ hessenbergVariety (Matrix.diagonalHessenberg n) A ↔
      ∀ i : Fin (n + 1), (F.subspace i).map A ≤ F.subspace i :=
  ⟨fun hF i ↦ Fin.cases (by rw [F.subspace_zero, Submodule.map_bot]) (fun j ↦ hF j) i,
    fun hF i ↦ hF i.succ⟩

/-- The Hessenberg variety of the zero endomorphism is all of $\mathrm{Fl}_n(V)$. -/
theorem hessenbergVariety_zero (h : Fin n → Fin n) :
    hessenbergVariety h (0 : V →ₗ[K] V) = Set.univ := by
  ext F; simp [mem_hessenbergVariety_iff]

/-- Conjugation equivariance of membership in `PaperLib.Module.hessenbergVariety`. -/
theorem mapEquiv_mem_hessenbergVariety_iff (e : V ≃ₗ[K] W) (h : Fin n → Fin n)
    (A : V →ₗ[K] V) (F : CompleteFlag K n V) :
    CompleteFlag.mapEquiv e F ∈
        hessenbergVariety h (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap) ↔
      F ∈ hessenbergVariety h A := by
  refine forall_congr' fun i ↦ ?_
  have hmap : ((CompleteFlag.mapEquiv e F).subspace i.succ).map
      (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap) =
      ((F.subspace i.succ).map A).map e.toLinearMap := by
    rw [CompleteFlag.mapEquiv_subspace, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; ext v; simp
  rw [hmap, CompleteFlag.mapEquiv_subspace]
  exact ⟨fun hle x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := hle (Submodule.mem_map_of_mem hx); exact e.injective hyx ▸ hy,
    Submodule.map_mono⟩

/-- The image of $\mathrm{Hess}(A, h)$ under `CompleteFlag.mapEquiv e` is
$\mathrm{Hess}(e \circ A \circ e^{-1}, h)$. -/
theorem image_mapEquiv_hessenbergVariety (e : V ≃ₗ[K] W) (h : Fin n → Fin n) (A : V →ₗ[K] V) :
    CompleteFlag.mapEquiv e '' hessenbergVariety h A =
      hessenbergVariety h (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap) := by
  ext F; constructor
  · rintro ⟨G, hG, rfl⟩; exact (mapEquiv_mem_hessenbergVariety_iff e h A G).mpr hG
  · intro hF
    have hid : CompleteFlag.mapEquiv e (CompleteFlag.mapEquiv e.symm F) = F :=
      (CompleteFlag.mapEquiv e).apply_symm_apply F
    refine ⟨CompleteFlag.mapEquiv e.symm F, ?_, hid⟩
    rw [← mapEquiv_mem_hessenbergVariety_iff e h A, hid]; exact hF

end GeneralHessenberg

section MatrixCharacterization

variable {K : Type*} [Field K] {n : ℕ}
private lemma single_mem_stdCompleteFlag_succ (c i : Fin n) (hci : c ≤ i) :
    (Pi.single c (1 : K) : Fin n → K) ∈ (stdCompleteFlag K n).subspace i.succ :=
  mem_stdCompleteFlag_subspace_iff.mpr fun _ hj ↦
    Pi.single_eq_of_ne (ne_of_gt (lt_of_le_of_lt hci (Fin.succ_le_castSucc_iff.mp hj))) 1

/-- Unconditional necessity: `stdCompleteFlag K n ∈ hessenbergVariety h M.mulVecLin` implies
`Matrix.IsHessenbergMatrix h M` without requiring monotonicity of `h`. -/
theorem isHessenbergMatrix_of_stdCompleteFlag_mem_hessenbergVariety {h : Fin n → Fin n}
    {M : Matrix (Fin n) (Fin n) K}
    (hM : stdCompleteFlag K n ∈ hessenbergVariety h M.mulVecLin) :
    Matrix.IsHessenbergMatrix h M := fun i j hij ↦ by
  have himg := hM i (Submodule.mem_map_of_mem (single_mem_stdCompleteFlag_succ i i le_rfl))
  simpa [Matrix.mulVec_single_one] using
    mem_stdCompleteFlag_subspace_iff.mp himg j (Fin.succ_le_castSucc_iff.mpr hij)

/-- **Basis characterization at the standard flag.** For monotone `h`, the standard flag lies in
`hessenbergVariety h M.mulVecLin` iff `Matrix.IsHessenbergMatrix h M`. -/
theorem stdCompleteFlag_mem_hessenbergVariety_mulVecLin_iff {h : Fin n → Fin n} (hh : Monotone h)
    (M : Matrix (Fin n) (Fin n) K) :
    stdCompleteFlag K n ∈ hessenbergVariety h M.mulVecLin ↔ Matrix.IsHessenbergMatrix h M := by
  refine ⟨isHessenbergMatrix_of_stdCompleteFlag_mem_hessenbergVariety, fun hM i ↦ ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv' := mem_stdCompleteFlag_subspace_iff.mp hv
  refine mem_stdCompleteFlag_subspace_iff.mpr fun r hr ↦ ?_
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c ≤ i
  · rw [hM c r (lt_of_le_of_lt (hh hc) (Fin.succ_le_castSucc_iff.mp hr)), zero_mul]
  · rw [hv' c (Fin.succ_le_castSucc_iff.mpr (not_le.mp hc)), mul_zero]

/-- Sharpness of monotonicity: for `n = 3` and non-monotone `h = ![1, 0, 2]`,
`M = single 1 0 1` satisfies `IsHessenbergMatrix h M`, yet
`stdCompleteFlag ℚ 3 ∉ hessenbergVariety h M.mulVecLin`. -/
theorem exists_not_monotone_isHessenbergMatrix_not_mem :
    ∃ (h : Fin 3 → Fin 3) (M : Matrix (Fin 3) (Fin 3) ℚ),
      ¬ Monotone h ∧ Matrix.IsHessenbergMatrix h M ∧
        stdCompleteFlag ℚ 3 ∉ hessenbergVariety h M.mulVecLin := by
  let h : Fin 3 → Fin 3 := ![1, 0, 2]
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 1 0 1
  refine ⟨h, M, fun hm ↦ absurd (hm (by decide : (0 : Fin 3) ≤ 1)) (by decide),
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [h, M] at hij ⊢, fun hmem ↦ ?_⟩
  have himg := hmem 1 (Submodule.mem_map_of_mem (single_mem_stdCompleteFlag_succ 0 1 (by decide)))
  have h0 := mem_stdCompleteFlag_subspace_iff.mp himg 1 (by decide)
  have h1 : (M.mulVecLin (Pi.single (0 : Fin 3) (1 : ℚ))) 1 = 1 := by simp [M]
  rw [h1] at h0; norm_num at h0

/-- **GL-orbit characterization of Hessenberg varieties.** For monotone `h` and invertible
`g ∈ GL_n(K)`, `g • stdCompleteFlag K n ∈ hessenbergVariety h A.mulVecLin` iff
`g⁻¹ * A * g` is a Hessenberg matrix for `h`. -/
theorem smul_stdCompleteFlag_mem_hessenbergVariety_iff {h : Fin n → Fin n} (hh : Monotone h)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    g • stdCompleteFlag K n ∈ hessenbergVariety h A.mulVecLin ↔
      Matrix.IsHessenbergMatrix h
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
          (g : Matrix (Fin n) (Fin n) K)) := by
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  let G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K)
  let Ginv : Matrix (Fin n) (Fin n) K :=
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hmul : G * Ginv = 1 := by exact_mod_cast Units.mul_inv g
  have hconj : e.toLinearMap ∘ₗ (Ginv * A * G).mulVecLin ∘ₗ e.symm.toLinearMap = A.mulVecLin := by
    refine LinearMap.ext fun v ↦ ?_
    change G *ᵥ ((Ginv * A * G) *ᵥ (Ginv *ᵥ v)) = A *ᵥ v
    have hc : G * Ginv * A * G * Ginv = A := by
      rw [hmul, Matrix.one_mul, Matrix.mul_assoc A G Ginv, hmul, Matrix.mul_one]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc]
  have heq : g • stdCompleteFlag K n = CompleteFlag.mapEquiv e (stdCompleteFlag K n) := rfl
  rw [heq, ← hconj, mapEquiv_mem_hessenbergVariety_iff,
    stdCompleteFlag_mem_hessenbergVariety_mulVecLin_iff hh]

/-- A unitary matrix fixes `stdCompleteFlag ℂ n` iff it lies in `TauCeti.unitaryTorus (Fin n)`. -/
theorem unitary_smul_stdCompleteFlag_eq_iff (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Unitary.toUnits U • stdCompleteFlag ℂ n = stdCompleteFlag ℂ n ↔
      U ∈ TauCeti.unitaryTorus (Fin n) := by
  rw [CompleteFlag.smul_stdCompleteFlag_eq_iff, ← TauCeti.UpperTriangularGroup.mem_iff,
    ← Subgroup.mem_comap, TauCeti.comap_toUnits_upperTriangularGroup_eq_unitaryTorus]

/-- A unitary matrix is upper triangular iff it belongs to `TauCeti.unitaryTorus (Fin n)`. -/
theorem isUpperTriangular_unitary_iff_mem_torus (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular ↔ U ∈ TauCeti.unitaryTorus (Fin n) := by
  have hcoe : ((Unitary.toUnits U : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [← hcoe, ← CompleteFlag.smul_stdCompleteFlag_eq_iff (Unitary.toUnits U),
    unitary_smul_stdCompleteFlag_eq_iff]

/-- The canonical $U(n)$-equivariant bijection
$U(n) / T^n \xrightarrow{\sim} \mathrm{Fl}_n(\mathbb{C}^n)$. -/
noncomputable def unitaryFlagEquivCompleteFlag (n : ℕ) :
    (Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) ≃
      CompleteFlag ℂ n (Fin n → ℂ) :=
  (TauCeti.unitaryTorusQuotientHomeomorph (Fin n)).toEquiv.trans
    CompleteFlag.equivQuotientUpperTriangular

@[simp] theorem unitaryFlagEquivCompleteFlag_mk (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryFlagEquivCompleteFlag n
        (U : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) =
      Unitary.toUnits U • stdCompleteFlag ℂ n := by simp [unitaryFlagEquivCompleteFlag]

theorem unitaryFlagEquivCompleteFlag_smul (U : Matrix.unitaryGroup (Fin n) ℂ)
    (q : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) :
    unitaryFlagEquivCompleteFlag n (U • q) =
      Unitary.toUnits U • unitaryFlagEquivCompleteFlag n q := by
  induction q using QuotientGroup.induction_on with
  | H V =>
    change unitaryFlagEquivCompleteFlag n ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : _) = _
    simp [mul_smul]

/-- **Unitary characterization of Hessenberg flags.** For monotone `h`, `U ∈ U(n)`, and real
spectrum `Λ`, `U • stdCompleteFlag ℂ n` lies in `hessenbergVariety h (diagonal Λ)` iff
`star U * diagonal Λ * U ∈ Matrix.IsospectralStaircase h Λ`. -/
theorem unitary_smul_stdCompleteFlag_mem_hessenbergVariety_iff {h : Fin n → Fin n}
    (hh : Monotone h) (U : Matrix.unitaryGroup (Fin n) ℂ) (Λ : Fin n → ℝ) :
    Unitary.toUnits U • stdCompleteFlag ℂ n ∈
        hessenbergVariety h (Matrix.diagonal fun i ↦ (Λ i : ℂ)).mulVecLin ↔
      star (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.IsospectralStaircase h Λ := by
  have hinv : (((Unitary.toUnits U)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = star (U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hspec : star (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
      (U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.IsospectralHermitian Λ :=
    ⟨U⁻¹, by rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star]⟩
  rw [smul_stdCompleteFlag_mem_hessenbergVariety_iff hh, hinv, Matrix.mem_isospectralStaircase_iff]
  exact ⟨fun hH ↦ ⟨hspec, hH⟩, fun hS ↦ hS.2⟩

end MatrixCharacterization

end PaperLib.Module

/-! ### 2. Twin unitary quotients and the Cherepanov diamond homeomorphism -/

namespace PaperLib.AlgebraicGeometry.FlagVariety

open PaperLib.Module
open PaperLib.TopologicalSpace (homeoQuotientOfLift homeoQuotientOfLift_mk)

section TwinHomeomorphism

variable {n : ℕ}
/-- The spectral conjugation map $U \mapsto U^* \mathrm{diag}(\Lambda) U$ from $U(n)$ onto
`Matrix.IsospectralHermitian Λ`. -/
@[expose] def unitarySpectralMap (Λ : Fin n → ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  star (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
    (U : Matrix (Fin n) (Fin n) ℂ)

theorem unitarySpectralMap_def (Λ : Fin n → ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitarySpectralMap Λ U =
      star (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem continuous_unitarySpectralMap (Λ : Fin n → ℝ) : Continuous (unitarySpectralMap Λ) :=
  (continuous_subtypeVal.star.mul continuous_const).mul continuous_subtypeVal

theorem unitarySpectralMap_mem_isospectralHermitian (Λ : Fin n → ℝ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitarySpectralMap Λ U ∈ Matrix.IsospectralHermitian Λ :=
  ⟨U⁻¹, by rw [unitarySpectralMap_def, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]⟩

theorem exists_unitarySpectralMap_eq_of_mem_isospectralHermitian {Λ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ Matrix.IsospectralHermitian Λ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, unitarySpectralMap Λ U = A := by
  obtain ⟨V, rfl⟩ := hA
  exact ⟨V⁻¹, by rw [unitarySpectralMap_def, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]⟩

private lemma coe_torus_star (t : Fin n → Circle) :
    star (TauCeti.unitaryTorusHom (Fin n) t : Matrix (Fin n) (Fin n) ℂ) =
      (TauCeti.unitaryTorusHom (Fin n) t⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

@[simp] theorem unitarySpectralMap_torus_mul (Λ : Fin n → ℝ) (t : Fin n → Circle)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    unitarySpectralMap Λ (TauCeti.unitaryTorusHom (Fin n) t * U) = unitarySpectralMap Λ U := by
  have hmid : star (TauCeti.unitaryTorusHom (Fin n) t : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
      (TauCeti.unitaryTorusHom (Fin n) t : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i ↦ (Λ i : ℂ)) := by
    rw [coe_torus_star, TauCeti.coe_unitaryTorusHom, TauCeti.coe_unitaryTorusHom,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp only [Pi.inv_apply, Circle.coe_inv_eq_conj]
    have hmul : (starRingEnd ℂ) (t i : ℂ) * (t i : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj]; norm_cast; simp
    linear_combination (Λ i : ℂ) * hmul
  rw [unitarySpectralMap_def, unitarySpectralMap_def, Submonoid.coe_mul, star_mul]
  calc _ = star (U : Matrix (Fin n) (Fin n) ℂ) *
            (star (TauCeti.unitaryTorusHom (Fin n) t : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
              (TauCeti.unitaryTorusHom (Fin n) t : Matrix (Fin n) (Fin n) ℂ)) *
            (U : Matrix (Fin n) (Fin n) ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmid]

@[simp] theorem unitarySpectralMap_mul_torus (Λ : Fin n → ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (s : Fin n → Circle) :
    unitarySpectralMap Λ (U * TauCeti.unitaryTorusHom (Fin n) s) =
      Matrix.diagTorusConj s⁻¹ (unitarySpectralMap Λ U) := by
  rw [unitarySpectralMap_def, Matrix.diagTorusConj_def, unitarySpectralMap_def, Submonoid.coe_mul,
    star_mul, ← coe_torus_star, star_star]; simp only [Matrix.mul_assoc]

/-- **Regular fiber theorem.** For injective `Λ : Fin n → ℝ`, the fibers of
`unitarySpectralMap Λ` are precisely the left `T^n`-orbits. -/
theorem unitarySpectralMap_eq_iff {Λ : Fin n → ℝ} (hΛ : Function.Injective Λ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitarySpectralMap Λ U = unitarySpectralMap Λ V ↔
      ∃ t : Fin n → Circle, TauCeti.unitaryTorusHom (Fin n) t * U = V := by
  refine ⟨fun hEq ↦ ?_, fun ⟨t, ht⟩ ↦ by rw [← ht, unitarySpectralMap_torus_mul]⟩
  have hcomm : Commute (Matrix.diagonal fun i ↦ (Λ i : ℂ))
      ((V * U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Commute, SemiconjBy, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    have hUU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.property
    have hVV : (V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.property
    calc _ = (V : Matrix (Fin n) (Fin n) ℂ) * unitarySpectralMap Λ V *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by
            simp only [unitarySpectralMap_def, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℂ), hVV, Matrix.one_mul]
      _ = (V : Matrix (Fin n) (Fin n) ℂ) * unitarySpectralMap Λ U *
              star (U : Matrix (Fin n) (Fin n) ℂ) := by rw [← hEq]
      _ = _ := by simp only [unitarySpectralMap_def, Matrix.mul_assoc, hUU, Matrix.mul_one]
  obtain ⟨t, ht⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp
    (TauCeti.mem_unitaryTorus_iff.mpr
      (TauCeti.isDiag_of_commute_diagonal (Complex.ofReal_injective.comp hΛ) hcomm))
  exact ⟨t, by rw [ht]; exact inv_mul_cancel_right V U⟩

/-- The **unitary Hessenberg lift** $\widetilde{X}_h(\Lambda) \subseteq U(n)$. -/
@[expose] def unitaryHessenbergLift (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Set (Matrix.unitaryGroup (Fin n) ℂ) :=
  {U | Matrix.IsHessenbergMatrix h (unitarySpectralMap Λ U)}

@[simp] theorem mem_unitaryHessenbergLift_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    {U : Matrix.unitaryGroup (Fin n) ℂ} :
    U ∈ unitaryHessenbergLift h Λ ↔ Matrix.IsHessenbergMatrix h (unitarySpectralMap Λ U) := Iff.rfl

theorem isClosed_unitaryHessenbergLift (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsClosed (unitaryHessenbergLift h Λ) :=
  (Matrix.isClosed_isHessenbergMatrix h).preimage (continuous_unitarySpectralMap Λ)

theorem isCompact_unitaryHessenbergLift (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsCompact (unitaryHessenbergLift h Λ) := (isClosed_unitaryHessenbergLift h Λ).isCompact

/-- Compactness of `unitaryHessenbergLift h Λ`. -/
instance instCompactSpaceUnitaryHessenbergLift (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (unitaryHessenbergLift h Λ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryHessenbergLift h Λ)

theorem unitaryHessenbergLift_torus_mul_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (t : Fin n → Circle) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    TauCeti.unitaryTorusHom (Fin n) t * U ∈ unitaryHessenbergLift h Λ ↔
      U ∈ unitaryHessenbergLift h Λ := by
  simp only [mem_unitaryHessenbergLift_iff, unitarySpectralMap_torus_mul]

theorem unitaryHessenbergLift_mul_torus_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (s : Fin n → Circle) :
    U * TauCeti.unitaryTorusHom (Fin n) s ∈ unitaryHessenbergLift h Λ ↔
      U ∈ unitaryHessenbergLift h Λ := by
  simp only [mem_unitaryHessenbergLift_iff, unitarySpectralMap_mul_torus,
    Matrix.isHessenbergMatrix_diagTorusConj_iff]

theorem one_mem_unitaryHessenbergLift {h : Fin n → Fin n} (hh : ∀ i, i ≤ h i) (Λ : Fin n → ℝ) :
    (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ unitaryHessenbergLift h Λ := by
  simp only [mem_unitaryHessenbergLift_iff, unitarySpectralMap_def, Submonoid.coe_one, star_one,
    Matrix.one_mul, Matrix.mul_one]
  exact Matrix.isHessenbergMatrix_of_isDiag hh (Matrix.isDiag_diagonal _)

/-- Hausdorffness of the compact flag manifold `U(n) ⧸ T^n`. -/
local instance instT2SpaceUnitaryFlag (n : ℕ) :
    T2Space (Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) :=
  (TauCeti.unitaryTorusQuotientHomeomorph (Fin n)).symm.t2Space

/-- The **compact unitary Hessenberg flag space** $H_h(\Lambda) \subseteq U(n) / T^n$. -/
@[expose] noncomputable def unitaryHessenbergSet (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Set (Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) :=
  (QuotientGroup.mk : Matrix.unitaryGroup (Fin n) ℂ → _) '' unitaryHessenbergLift h Λ

@[simp] theorem mem_unitaryHessenbergSet_mk_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) ∈
        unitaryHessenbergSet h Λ ↔ U ∈ unitaryHessenbergLift h Λ := by
  refine ⟨?_, fun hU ↦ ⟨U, hU, rfl⟩⟩
  rintro ⟨V, hV, hmk⟩
  obtain ⟨s, hs⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp (QuotientGroup.eq.mp hmk)
  have hU : U = V * TauCeti.unitaryTorusHom (Fin n) s := by rw [hs, mul_inv_cancel_left]
  rw [hU, unitaryHessenbergLift_mul_torus_iff]; exact hV

theorem isCompact_unitaryHessenbergSet (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsCompact (unitaryHessenbergSet h Λ) :=
  (isCompact_unitaryHessenbergLift h Λ).image continuous_quotient_mk'

theorem isClosed_unitaryHessenbergSet (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsClosed (unitaryHessenbergSet h Λ) := (isCompact_unitaryHessenbergSet h Λ).isClosed

/-- Compactness of `unitaryHessenbergSet h Λ`. -/
instance instCompactSpaceUnitaryHessenbergSet (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (unitaryHessenbergSet h Λ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryHessenbergSet h Λ)

theorem torus_smul_mem_unitaryHessenbergSet_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (t : Fin n → Circle) (q : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) :
    TauCeti.unitaryTorusHom (Fin n) t • q ∈ unitaryHessenbergSet h Λ ↔
      q ∈ unitaryHessenbergSet h Λ := by
  induction q using QuotientGroup.induction_on with
  | H U =>
    change ((TauCeti.unitaryTorusHom (Fin n) t * U : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) ∈
        unitaryHessenbergSet h Λ ↔ _
    rw [mem_unitaryHessenbergSet_mk_iff, mem_unitaryHessenbergSet_mk_iff,
      unitaryHessenbergLift_torus_mul_iff]

/-- Under `unitaryFlagEquivCompleteFlag n`, `unitaryHessenbergSet h Λ` maps onto
`hessenbergVariety h (diagonal Λ)` for monotone `h`. -/
theorem image_unitaryFlagEquivCompleteFlag_unitaryHessenbergSet {h : Fin n → Fin n}
    (hh : Monotone h) (Λ : Fin n → ℝ) :
    unitaryFlagEquivCompleteFlag n '' unitaryHessenbergSet h Λ =
      hessenbergVariety h (Matrix.diagonal fun i ↦ (Λ i : ℂ)).mulVecLin := by
  ext F; constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H U =>
      rw [unitaryFlagEquivCompleteFlag_mk,
        unitary_smul_stdCompleteFlag_mem_hessenbergVariety_iff hh]
      exact ⟨unitarySpectralMap_mem_isospectralHermitian Λ U,
        (mem_unitaryHessenbergSet_mk_iff U).mp hq⟩
  · intro hF
    obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective ((unitaryFlagEquivCompleteFlag n).symm F)
    have hFq : Unitary.toUnits U • _root_.Module.stdCompleteFlag ℂ n = F := by
      rw [← unitaryFlagEquivCompleteFlag_mk, hU, Equiv.apply_symm_apply]
    refine ⟨(U : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)), ?_,
      by rw [unitaryFlagEquivCompleteFlag_mk, hFq]⟩
    rw [mem_unitaryHessenbergSet_mk_iff, mem_unitaryHessenbergLift_iff]
    exact ((unitary_smul_stdCompleteFlag_mem_hessenbergVariety_iff hh U Λ).mp (hFq.symm ▸ hF)).2

/-- Canonical bijection between `unitaryHessenbergSet h Λ` and `hessenbergVariety h (diagonal Λ)`
for monotone `h`. -/
noncomputable def unitaryHessenbergSetEquiv {h : Fin n → Fin n} (hh : Monotone h)
    (Λ : Fin n → ℝ) :
    unitaryHessenbergSet h Λ ≃
      hessenbergVariety h (Matrix.diagonal fun i ↦ (Λ i : ℂ)).mulVecLin where
  toFun q := ⟨unitaryFlagEquivCompleteFlag n q.val, by
    rw [← image_unitaryFlagEquivCompleteFlag_unitaryHessenbergSet hh Λ]; exact ⟨q.val, q.property,
        rfl⟩⟩
  invFun F := ⟨(unitaryFlagEquivCompleteFlag n).symm F.val, by
    have hmem : F.val ∈ unitaryFlagEquivCompleteFlag n '' unitaryHessenbergSet h Λ :=
      (image_unitaryFlagEquivCompleteFlag_unitaryHessenbergSet hh Λ).symm ▸ F.property
    obtain ⟨q, hq, hqF⟩ := hmem
    rwa [← hqF, Equiv.symm_apply_apply]⟩
  left_inv q := Subtype.ext ((unitaryFlagEquivCompleteFlag n).symm_apply_apply q.val)
  right_inv F := Subtype.ext ((unitaryFlagEquivCompleteFlag n).apply_symm_apply F.val)

/-- Right `T^n`-orbit equivalence relation on `unitaryHessenbergLift h Λ`. -/
@[expose] def unitaryHessenbergRightSetoid (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Setoid (unitaryHessenbergLift h Λ) where
  r U V := ∃ s : Fin n → Circle, U.val * TauCeti.unitaryTorusHom (Fin n) s = V.val
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨s, hs⟩ ↦ ⟨s⁻¹, by rw [← hs, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩,
    fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ⟨s * t, by rw [map_mul, ← mul_assoc, hs, ht]⟩⟩

/-- Left `T^n`-orbit equivalence relation on `unitaryHessenbergLift h Λ`. -/
@[expose] def unitaryHessenbergLeftSetoid (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Setoid (unitaryHessenbergLift h Λ) where
  r U V := ∃ t : Fin n → Circle, TauCeti.unitaryTorusHom (Fin n) t * U.val = V.val
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨t, ht⟩ ↦ ⟨t⁻¹, by rw [← ht, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
    fun ⟨t, ht⟩ ⟨s, hs⟩ ↦ ⟨s * t, by rw [map_mul, mul_assoc, ht, hs]⟩⟩

/-- Left upper projection $\pi_H \colon \widetilde{X}_h(\Lambda) \to H_h(\Lambda)$. -/
noncomputable def hessenbergFlagProj (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (U : unitaryHessenbergLift h Λ) : unitaryHessenbergSet h Λ :=
  ⟨QuotientGroup.mk U.val, ⟨U.val, U.property, rfl⟩⟩

theorem continuous_hessenbergFlagProj (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Continuous (hessenbergFlagProj h Λ) :=
  (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _

theorem surjective_hessenbergFlagProj (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Function.Surjective (hessenbergFlagProj h Λ) := fun ⟨_, U, hU, rfl⟩ ↦ ⟨⟨U, hU⟩, rfl⟩

theorem hessenbergFlagProj_eq_iff (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (U V : unitaryHessenbergLift h Λ) :
    hessenbergFlagProj h Λ U = hessenbergFlagProj h Λ V ↔
      (unitaryHessenbergRightSetoid h Λ).r U V := by
  constructor
  · intro heq
    obtain ⟨s, hs⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp
      (QuotientGroup.eq.mp (congrArg Subtype.val heq))
    exact ⟨s, by rw [hs, mul_inv_cancel_left]⟩
  · rintro ⟨s, hs⟩; apply Subtype.ext
    change (U.val : Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) = V.val
    rw [QuotientGroup.eq, TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom]
    exact ⟨s, by rw [← hs, inv_mul_cancel_left]⟩

/-- Right upper projection $\pi_M \colon \widetilde{X}_h(\Lambda) \to M_h(\Lambda)$. -/
def staircaseProj (h : Fin n → Fin n) (Λ : Fin n → ℝ) (U : unitaryHessenbergLift h Λ) :
    Matrix.IsospectralStaircase h Λ :=
  ⟨unitarySpectralMap Λ U.val, unitarySpectralMap_mem_isospectralHermitian Λ U.val, U.property⟩

theorem continuous_staircaseProj (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Continuous (staircaseProj h Λ) :=
  ((continuous_unitarySpectralMap Λ).comp continuous_subtypeVal).subtype_mk _

theorem surjective_staircaseProj (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Function.Surjective (staircaseProj h Λ) := fun ⟨A, hA⟩ ↦ by
  obtain ⟨U, hU⟩ := exists_unitarySpectralMap_eq_of_mem_isospectralHermitian hA.1
  exact ⟨⟨U, by rw [mem_unitaryHessenbergLift_iff, hU]; exact hA.2⟩, Subtype.ext hU⟩

theorem staircaseProj_eq_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ} (hΛ : Function.Injective Λ)
    (U V : unitaryHessenbergLift h Λ) :
    staircaseProj h Λ U = staircaseProj h Λ V ↔ (unitaryHessenbergLeftSetoid h Λ).r U V := by
  rw [Subtype.ext_iff]; exact unitarySpectralMap_eq_iff hΛ U.val V.val

/-- Upper left homeomorphism $\widetilde{X}_h(\Lambda) /_R T^n \simeq_t H_h(\Lambda)$. -/
noncomputable def hessenbergFlagQuotientHomeomorph (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Quotient (unitaryHessenbergRightSetoid h Λ) ≃ₜ unitaryHessenbergSet h Λ :=
  homeoQuotientOfLift _ (hessenbergFlagProj h Λ) (continuous_hessenbergFlagProj h Λ)
    (surjective_hessenbergFlagProj h Λ) (hessenbergFlagProj_eq_iff h Λ)

/-- Upper right homeomorphism $T^n \backslash \widetilde{X}_h(\Lambda) \simeq_t M_h(\Lambda)$
for injective $\Lambda$. -/
noncomputable def staircaseQuotientHomeomorph {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) :
    Quotient (unitaryHessenbergLeftSetoid h Λ) ≃ₜ Matrix.IsospectralStaircase h Λ :=
  homeoQuotientOfLift _ (staircaseProj h Λ) (continuous_staircaseProj h Λ)
    (surjective_staircaseProj h Λ) (staircaseProj_eq_iff hΛ)

/-- Left `T^n`-orbit relation on `unitaryHessenbergSet h Λ`. -/
@[expose] def hessenbergOrbitSetoid (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Setoid (unitaryHessenbergSet h Λ) where
  r x y := ∃ t : Fin n → Circle, TauCeti.unitaryTorusHom (Fin n) t • x.val = y.val
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨t, ht⟩ ↦ ⟨t⁻¹, by rw [← ht, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩,
    fun ⟨t, ht⟩ ⟨s, hs⟩ ↦ ⟨s * t, by rw [map_mul, mul_smul, ht, hs]⟩⟩

/-- The orbit space $H_h(\Lambda) / T^n$. -/
abbrev HessenbergFlagOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) : Type :=
  Quotient (hessenbergOrbitSetoid h Λ)

/-- Diagonal torus conjugation orbit relation on `Matrix.IsospectralStaircase h Λ`. -/
@[expose] def staircaseOrbitSetoid (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Setoid (Matrix.IsospectralStaircase h Λ) where
  r A B := ∃ s : Fin n → Circle, Matrix.diagTorusConj s A.val = B.val
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨s, hs⟩ ↦ ⟨s⁻¹, by rw [← hs, ← Matrix.diagTorusConj_mul, inv_mul_cancel,
      Matrix.diagTorusConj_one]⟩,
    fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ⟨t * s, by rw [Matrix.diagTorusConj_mul, hs, ht]⟩⟩

/-- The orbit space $M_h(\Lambda) / T^n$. -/
abbrev StaircaseOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) : Type :=
  Quotient (staircaseOrbitSetoid h Λ)

/-- Double-coset relation $T^n \backslash \widetilde{X}_h(\Lambda) / T^n$. -/
@[expose] def doubleTorusSetoid (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Setoid (unitaryHessenbergLift h Λ) where
  r U V := ∃ t s : Fin n → Circle,
    TauCeti.unitaryTorusHom (Fin n) t * U.val * TauCeti.unitaryTorusHom (Fin n) s = V.val
  iseqv := ⟨fun _ ↦ ⟨1, 1, by simp⟩,
    fun ⟨t, s, hts⟩ ↦ ⟨t⁻¹, s⁻¹, by
      rw [← hts, mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
    fun ⟨t₁, s₁, h₁⟩ ⟨t₂, s₂, h₂⟩ ↦ ⟨t₂ * t₁, s₁ * s₂, by rw [map_mul, map_mul, ← h₂, ← h₁]; group⟩⟩

/-- The double-coset space $T^n \backslash \widetilde{X}_h(\Lambda) / T^n$. -/
abbrev DoubleTorusOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) : Type :=
  Quotient (doubleTorusSetoid h Λ)

/-- Compactness of `DoubleTorusOrbit h Λ`. -/
instance instCompactSpaceDoubleTorusOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (DoubleTorusOrbit h Λ) := Quotient.compactSpace

/-- Compactness of `HessenbergFlagOrbit h Λ`. -/
instance instCompactSpaceHessenbergFlagOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (HessenbergFlagOrbit h Λ) := Quotient.compactSpace

/-- Compactness of `StaircaseOrbit h Λ`. -/
instance instCompactSpaceStaircaseOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (StaircaseOrbit h Λ) := Quotient.compactSpace

private theorem t2Space_quotient_of_compact_action {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (s : Setoid X) (act : G → X → X) (hact_cont : Continuous fun p : G × X ↦ act p.1 p.2)
    (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hact_one : ∀ x, act 1 x = x) (hrel : ∀ x y, s.r x y ↔ ∃ g : G, act g x = y) :
    T2Space (Quotient s) := by
  have hopen : IsOpenMap (Quotient.mk s) := fun U hU ↦ by
    change IsOpen ((Quotient.mk s) ⁻¹' (Quotient.mk s '' U))
    have hpre : (Quotient.mk s) ⁻¹' (Quotient.mk s '' U) = ⋃ g : G, act g ⁻¹' U := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      refine ⟨fun ⟨y, hyU, hyx⟩ ↦ ?_, fun ⟨g, hgx⟩ ↦ ⟨act g x, hgx, Quotient.sound
        ((hrel _ _).mpr ⟨g⁻¹, by rw [← hact_mul, inv_mul_cancel, hact_one]⟩)⟩⟩
      obtain ⟨g, rfl⟩ := (hrel y x).mp (Quotient.exact hyx)
      exact ⟨g⁻¹, by rwa [← hact_mul, inv_mul_cancel, hact_one]⟩
    rw [hpre]
    exact isOpen_iUnion fun g ↦ hU.preimage (hact_cont.comp (continuous_const.prodMk continuous_id))
  refine (t2Space_iff_of_isOpenQuotientMap (Y := Quotient s)
    ⟨Quotient.mk_surjective, continuous_quot_mk, hopen⟩).mpr ?_
  have hdiag : {q : X × X | Quotient.mk s q.1 = Quotient.mk s q.2} =
      Set.range (fun p : G × X ↦ (p.2, act p.1 p.2)) := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun h ↦ by obtain ⟨g, hg⟩ := (hrel x y).mp (Quotient.exact h); exact ⟨(g, x), rfl, hg⟩,
      fun ⟨⟨g, z⟩, h1, h2⟩ ↦ by subst h1; exact Quotient.sound ((hrel _ _).mpr ⟨g, h2⟩)⟩
  rw [hdiag]; exact (isCompact_range (continuous_snd.prodMk hact_cont)).isClosed

/-- Hausdorffness of `HessenbergFlagOrbit h Λ`. -/
instance instT2SpaceHessenbergFlagOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    T2Space (HessenbergFlagOrbit h Λ) :=
  t2Space_quotient_of_compact_action (hessenbergOrbitSetoid h Λ)
    (fun t x ↦ ⟨TauCeti.unitaryTorusHom (Fin n) t • x.val,
      (torus_smul_mem_unitaryHessenbergSet_iff t x.val).mpr x.property⟩)
    (((TauCeti.continuous_unitaryTorusHom.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)
    (fun t₁ t₂ x ↦ Subtype.ext (by simp only [map_mul, mul_smul]))
    (fun x ↦ Subtype.ext (by simp))
    (fun _ _ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, congrArg Subtype.val ht⟩⟩)

/-- Hausdorffness of `StaircaseOrbit h Λ`. -/
instance instT2SpaceStaircaseOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    T2Space (StaircaseOrbit h Λ) :=
  @t2Space_quotient_of_compact_action (Fin n → Circle) (Matrix.IsospectralStaircase h Λ)
    _ _ _ _ (Matrix.instCompactSpaceIsospectralStaircase h Λ) _ (staircaseOrbitSetoid h Λ)
    (fun s A ↦ ⟨Matrix.diagTorusConj s A.val,
      (Matrix.diagTorusConj_mem_isospectralStaircase_iff s).mpr A.property⟩)
    ((Matrix.continuous_diagTorusConj.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _)
    (fun s₁ s₂ A ↦ Subtype.ext (Matrix.diagTorusConj_mul s₁ s₂ A.val))
    (fun A ↦ Subtype.ext (Matrix.diagTorusConj_one A.val))
    (fun _ _ ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, congrArg Subtype.val hs⟩⟩)

/-- Lower left homeomorphism
$T^n \backslash \widetilde{X}_h(\Lambda) / T^n \simeq_t H_h(\Lambda) / T^n$ (unconditional). -/
noncomputable def doubleHomeomorphHessenbergFlagOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    DoubleTorusOrbit h Λ ≃ₜ HessenbergFlagOrbit h Λ :=
  homeoQuotientOfLift _
    (fun U ↦ Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U))
    (continuous_quot_mk.comp (continuous_hessenbergFlagProj h Λ))
    (fun q ↦ Quotient.inductionOn q fun x ↦
      let ⟨U, hU⟩ := surjective_hessenbergFlagProj h Λ x
      ⟨U, congrArg (Quotient.mk _) hU⟩)
    (fun U V ↦ by
      rw [Quotient.eq]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, s, hts⟩ ↦ ⟨t, ?_⟩⟩
      · have hq : ((TauCeti.unitaryTorusHom (Fin n) t * U.val : Matrix.unitaryGroup (Fin n) ℂ) :
            Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) = V.val := ht
        obtain ⟨s, hs⟩ :=
          TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp (QuotientGroup.eq.mp hq)
        exact ⟨t, s, by rw [hs, mul_inv_cancel_left]⟩
      · change ((TauCeti.unitaryTorusHom (Fin n) t * U.val : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix.unitaryGroup (Fin n) ℂ ⧸ TauCeti.unitaryTorus (Fin n)) = V.val
        rw [QuotientGroup.eq, TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom]
        exact ⟨s, by rw [← hts, inv_mul_cancel_left]⟩)

/-- Hausdorffness of `DoubleTorusOrbit h Λ`. -/
instance instT2SpaceDoubleTorusOrbit (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    T2Space (DoubleTorusOrbit h Λ) := (doubleHomeomorphHessenbergFlagOrbit h Λ).symm.t2Space

@[simp] theorem doubleHomeomorphHessenbergFlagOrbit_mk (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (U : unitaryHessenbergLift h Λ) :
    doubleHomeomorphHessenbergFlagOrbit h Λ (Quotient.mk (doubleTorusSetoid h Λ) U) =
      Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U) :=
  homeoQuotientOfLift_mk _ _ _ _ _ U

/-- Lower right homeomorphism
$T^n \backslash \widetilde{X}_h(\Lambda) / T^n \simeq_t M_h(\Lambda) / T^n$ for injective `Λ`. -/
noncomputable def doubleHomeomorphStaircaseOrbit {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) :
    DoubleTorusOrbit h Λ ≃ₜ StaircaseOrbit h Λ :=
  homeoQuotientOfLift _
    (fun U ↦ Quotient.mk (staircaseOrbitSetoid h Λ) (staircaseProj h Λ U))
    (continuous_quot_mk.comp (continuous_staircaseProj h Λ))
    (fun q ↦ Quotient.inductionOn q fun A ↦
      let ⟨U, hU⟩ := surjective_staircaseProj h Λ A
      ⟨U, congrArg (Quotient.mk _) hU⟩)
    (fun U V ↦ by
      rw [Quotient.eq]
      refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨t, s, hts⟩ ↦ ⟨s⁻¹, ?_⟩⟩
      · have hspec : unitarySpectralMap Λ (U.val * TauCeti.unitaryTorusHom (Fin n) s⁻¹) =
            unitarySpectralMap Λ V.val := by rw [unitarySpectralMap_mul_torus, inv_inv]; exact hs
        obtain ⟨t, ht⟩ := (unitarySpectralMap_eq_iff hΛ _ _).mp hspec
        exact ⟨t, s⁻¹, by rwa [mul_assoc]⟩
      · change Matrix.diagTorusConj s⁻¹ (unitarySpectralMap Λ U.val) = unitarySpectralMap Λ V.val
        rw [← unitarySpectralMap_mul_torus, ← unitarySpectralMap_torus_mul Λ t, ← mul_assoc, hts])

@[simp] theorem doubleHomeomorphStaircaseOrbit_mk {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) (U : unitaryHessenbergLift h Λ) :
    doubleHomeomorphStaircaseOrbit hΛ (Quotient.mk (doubleTorusSetoid h Λ) U) =
      Quotient.mk (staircaseOrbitSetoid h Λ) (staircaseProj h Λ U) :=
  homeoQuotientOfLift_mk _ _ _ _ _ U

/-- **Twin orbit-space homeomorphism.** For any `h : Fin n → Fin n` and injective `Λ : Fin n → ℝ`,
the torus orbit spaces `H_h(Λ) / T^n` and `M_h(Λ) / T^n` are canonically homeomorphic. -/
noncomputable def twinOrbitSpaceHomeomorph {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) :
    HessenbergFlagOrbit h Λ ≃ₜ StaircaseOrbit h Λ :=
  (doubleHomeomorphHessenbergFlagOrbit h Λ).symm.trans (doubleHomeomorphStaircaseOrbit hΛ)

@[simp] theorem twinOrbitSpaceHomeomorph_mk {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) (U : unitaryHessenbergLift h Λ) :
    twinOrbitSpaceHomeomorph hΛ
        (Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U)) =
      Quotient.mk (staircaseOrbitSetoid h Λ) (staircaseProj h Λ U) := by
  have hsym : (doubleHomeomorphHessenbergFlagOrbit h Λ).symm
      (Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U)) =
      Quotient.mk (doubleTorusSetoid h Λ) U :=
    (doubleHomeomorphHessenbergFlagOrbit h Λ).symm_apply_eq.mpr
      (doubleHomeomorphHessenbergFlagOrbit_mk h Λ U).symm
  rw [twinOrbitSpaceHomeomorph, Homeomorph.trans_apply, hsym, doubleHomeomorphStaircaseOrbit_mk]

/-- The orbital diagonal projection `H_h(Λ) / T^n → (Fin n → ℝ)`. -/
noncomputable def hessenbergFlagOrbitDiagReal (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    HessenbergFlagOrbit h Λ → (Fin n → ℝ) :=
  (Quotient.lift (s := doubleTorusSetoid h Λ)
    (fun U ↦ Matrix.diagReal (unitarySpectralMap Λ U.val))
    (fun U V ⟨t, s, hts⟩ ↦ by
      rw [← hts, unitarySpectralMap_mul_torus, unitarySpectralMap_torus_mul,
        Matrix.diagReal_diagTorusConj])) ∘
    (doubleHomeomorphHessenbergFlagOrbit h Λ).symm

@[simp] theorem hessenbergFlagOrbitDiagReal_mk (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (U : unitaryHessenbergLift h Λ) :
    hessenbergFlagOrbitDiagReal h Λ
        (Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U)) =
      Matrix.diagReal (unitarySpectralMap Λ U.val) := by
  have hsym : (doubleHomeomorphHessenbergFlagOrbit h Λ).symm
      (Quotient.mk (hessenbergOrbitSetoid h Λ) (hessenbergFlagProj h Λ U)) =
      Quotient.mk (doubleTorusSetoid h Λ) U :=
    (doubleHomeomorphHessenbergFlagOrbit h Λ).symm_apply_eq.mpr
      (doubleHomeomorphHessenbergFlagOrbit_mk h Λ U).symm
  change Quotient.lift _ _ ((doubleHomeomorphHessenbergFlagOrbit h Λ).symm _) = _; rw [hsym]; rfl

/-- The orbital diagonal projection `M_h(Λ) / T^n → (Fin n → ℝ)`. -/
@[expose] def staircaseOrbitDiagReal (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    StaircaseOrbit h Λ → (Fin n → ℝ) :=
  Quotient.lift (fun A ↦ Matrix.diagReal A.val) fun _ _ ⟨_, hs⟩ ↦ by
    rw [← hs, Matrix.diagReal_diagTorusConj]

@[simp] theorem staircaseOrbitDiagReal_mk (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (A : Matrix.IsospectralStaircase h Λ) :
    staircaseOrbitDiagReal h Λ (Quotient.mk (staircaseOrbitSetoid h Λ) A) =
      Matrix.diagReal A.val := rfl

private lemma continuous_diagReal_matrix :
    Continuous (Matrix.diagReal : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℝ)) :=
  continuous_pi fun i ↦ Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))

theorem continuous_hessenbergFlagOrbitDiagReal (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Continuous (hessenbergFlagOrbitDiagReal h Λ) :=
  (continuous_quot_lift _ (continuous_diagReal_matrix.comp
    ((continuous_unitarySpectralMap Λ).comp continuous_subtypeVal))).comp
    (doubleHomeomorphHessenbergFlagOrbit h Λ).symm.continuous

theorem continuous_staircaseOrbitDiagReal (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Continuous (staircaseOrbitDiagReal h Λ) :=
  continuous_quot_lift _ (continuous_diagReal_matrix.comp continuous_subtypeVal)

theorem hessenbergFlagOrbitDiagReal_mem_permutohedron (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (q : HessenbergFlagOrbit h Λ) :
    hessenbergFlagOrbitDiagReal h Λ q ∈ Matrix.permutohedron Λ := by
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨U, rfl⟩ := surjective_hessenbergFlagProj h Λ x
    rw [hessenbergFlagOrbitDiagReal_mk, ← Matrix.image_diagReal_isospectralHermitian]
    exact ⟨unitarySpectralMap Λ U.val, unitarySpectralMap_mem_isospectralHermitian Λ U.val, rfl⟩

theorem staircaseOrbitDiagReal_mem_permutohedron (h : Fin n → Fin n) (Λ : Fin n → ℝ)
    (q : StaircaseOrbit h Λ) :
    staircaseOrbitDiagReal h Λ q ∈ Matrix.permutohedron Λ := by
  induction q using Quotient.inductionOn with
  | h A =>
    rw [staircaseOrbitDiagReal_mk, ← Matrix.image_diagReal_isospectralHermitian]
    exact ⟨A.val, A.property.1, rfl⟩

/-- **Commutativity of the twin diamond diagram**: `twinOrbitSpaceHomeomorph` commutes on the
nose with the orbital diagonal projections into `Matrix.permutohedron Λ`. -/
theorem staircaseOrbitDiagReal_twinOrbitSpaceHomeomorph {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) (q : HessenbergFlagOrbit h Λ) :
    staircaseOrbitDiagReal h Λ (twinOrbitSpaceHomeomorph hΛ q) =
      hessenbergFlagOrbitDiagReal h Λ q := by
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨U, rfl⟩ := surjective_hessenbergFlagProj h Λ x
    rw [twinOrbitSpaceHomeomorph_mk, staircaseOrbitDiagReal_mk, hessenbergFlagOrbitDiagReal_mk]; rfl

/-- **Sharpness of injectivity of `Λ`**: for `n = 2`, `h = fullHessenberg 2`, and `Λ = 0`,
`StaircaseOrbit h 0` is `Subsingleton`, whereas `HessenbergFlagOrbit h 0` is `Nontrivial`. -/
theorem subsingleton_staircaseOrbit_zero_and_nontrivial_flagOrbit :
    Subsingleton (StaircaseOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ)) ∧
    Nontrivial (HessenbergFlagOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ)) ∧
    IsEmpty (HessenbergFlagOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ) ≃
      StaircaseOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ)) := by
  have hsub : Subsingleton (StaircaseOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun A B ↦ by
      obtain ⟨_, hU⟩ := A.property.1; obtain ⟨_, hV⟩ := B.property.1
      exact Quotient.sound ⟨1, by simp [show A.val = 0 by rw [hU]; simp,
        show B.val = 0 by rw [hV]; simp]⟩⟩
  have hnt : Nontrivial (HessenbergFlagOrbit (Matrix.fullHessenberg 2) (0 : Fin 2 → ℝ)) := by
    let U₁ : unitaryHessenbergLift (Matrix.fullHessenberg 2) 0 :=
      ⟨1, Matrix.isHessenbergMatrix_fullHessenberg _⟩
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let U₂ : unitaryHessenbergLift (Matrix.fullHessenberg 2) 0 :=
      ⟨⟨σ.permMatrix ℂ, Matrix.permMatrix_mem_unitary σ⟩,
        Matrix.isHessenbergMatrix_fullHessenberg _⟩
    refine ⟨Quotient.mk _ (hessenbergFlagProj _ _ U₁),
      Quotient.mk _ (hessenbergFlagProj _ _ U₂), fun heq ↦ ?_⟩
    obtain ⟨t, ht⟩ := Quotient.exact heq
    have hq : ((TauCeti.unitaryTorusHom (Fin 2) t * U₁.val : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix.unitaryGroup (Fin 2) ℂ ⧸ TauCeti.unitaryTorus (Fin 2)) = U₂.val := ht
    obtain ⟨s, hs⟩ :=
      TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp (QuotientGroup.eq.mp hq)
    have h00 := congr_fun₂ (congrArg Subtype.val (by rw [hs, mul_inv_cancel_left] :
      TauCeti.unitaryTorusHom (Fin 2) t * U₁.val * TauCeti.unitaryTorusHom (Fin 2) s = U₂.val)) 0 0
    have hrhs : (σ.permMatrix ℂ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      have hm := congrFun (Matrix.permMatrix_mulVec (v := (Pi.single (0 : Fin 2) (1 : ℂ) :
        Fin 2 → ℂ)) (σ := σ)) 0
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at hm; rw [hm]; simp [σ]
    simp only [U₁, U₂, Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_one,
      TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      hrhs] at h00
    exact mul_ne_zero (Circle.coe_ne_zero (t 0)) (Circle.coe_ne_zero (s 0)) h00
  exact ⟨hsub, hnt, ⟨fun e ↦ let ⟨x, y, hxy⟩ := hnt
    hxy (e.injective (Subsingleton.elim (e x) (e y)))⟩⟩

end TwinHomeomorphism

end PaperLib.AlgebraicGeometry.FlagVariety
