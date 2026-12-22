/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralSmoothness.Basic

import PaperLib.Analysis.Matrix.SpectralSmoothness.JordanWielandt
import PaperLib.Analysis.Matrix.SpectralSmoothness.SilhavyBound
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Sylvester–Šilhavý–Sendov Spectral Smoothness Theorem and Singular-Value Corollaries

This module proves the Sylvester–Šilhavý–Sendov finite-$C^p$ spectral smoothness theorem on
$\mathcal{S}_n(\mathbb{R})$ unconditionally under standard Lean axioms, and deduces its global,
arbitrary-index, local stabilizer-invariant, norm-agnostic continuous-linear-equivalence, and
rectangular singular-value consequences by combining
`PaperLib.Analysis.Matrix.SpectralSmoothness.Basic`,
`PaperLib.Analysis.Matrix.SpectralSmoothness.JordanWielandt`, and
`PaperLib.Analysis.Matrix.SpectralSmoothness.SilhavyBound`:

1. **Sylvester–Šilhavý–Sendov $C^p$ spectral smoothness theorem**:
   `PaperLib.Matrix.contDiff_comp_eigenvalues_of_perm_invariant` proves that for $n, p \in
   \mathbb{N}$, every $S_n$-invariant $g \in C^p(\mathbb{R}^n, \mathbb{R})$ composes with the
   ordered eigenvalue map on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` to a $C^p$ function.
2. **Global $C^p$ ($p \in \mathbb{N} \cup \{\infty\}$) and arbitrary-`Fintype` spectral transfer**:
   `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues_nat`,
   `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues`, and
   `PaperLib.Matrix.contDiff_comp_eigenvalues₀_of_perm_invariant`.
3. **Local $C^p$ spectral smoothness equivalence and continuous-linear-equivalence transfer**:
   `PaperLib.Matrix.exists_contDiffOn_comp_selfAdjointEigenvalues`,
   `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues`,
   `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues_iff`, and
   `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues_equiv_iff`.
4. **Šilhavý's global and local $C^p$ singular-value smoothness theorems ($m \le n$)**:
   `PaperLib.Matrix.contDiff_comp_singularValueVec`,
   `PaperLib.Matrix.exists_contDiffOn_comp_singularValueVec`,
   `PaperLib.Matrix.contDiffAt_comp_singularValueVec`,
   `PaperLib.Matrix.contDiffAt_comp_singularValueVec_iff`, and
   `PaperLib.Matrix.contDiffAt_comp_singularValueVec_equiv_iff`, deduced via the Jordan–Wielandt
   symmetric block dilation and hyperoctahedral-to-symmetric $C^p$ extension from
   `JordanWielandt.lean`.

## Main results

- `PaperLib.Matrix.contDiff_comp_eigenvalues_of_perm_invariant`: Sylvester–Šilhavý–Sendov
  finite-$C^p$ spectral smoothness theorem.
- `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues_nat`,
  `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues`,
  `PaperLib.Matrix.contDiff_comp_eigenvalues₀_of_perm_invariant`: global $C^p$ spectral smoothness
  on `Fin n` and arbitrary `Fintype` index sets.
- `PaperLib.Matrix.exists_contDiffOn_comp_selfAdjointEigenvalues`,
  `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues`,
  `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues_iff`,
  `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues_equiv_iff`: local stabilizer-invariant
  and norm-agnostic $C^p$ spectral smoothness equivalences.
- `PaperLib.Matrix.contDiff_comp_singularValueVec`,
  `PaperLib.Matrix.exists_contDiffOn_comp_singularValueVec`,
  `PaperLib.Matrix.contDiffAt_comp_singularValueVec`,
  `PaperLib.Matrix.contDiffAt_comp_singularValueVec_iff`,
  `PaperLib.Matrix.contDiffAt_comp_singularValueVec_equiv_iff`: Šilhavý's global and local $C^p$
  singular-value smoothness theorems for $m \le n$.

## References

- J. Sylvester, "On the differentiability of $O(n)$ invariant functions of symmetric matrices",
  *Duke Math. J.* 52(2) (1985), 475–483 (DOI: `10.1215/s0012-7094-85-05223-8`).
- M. Šilhavý, "Differentiability properties of isotropic functions", *Duke Math. J.* 104(3) (2000),
  367–373 (DOI: `10.1215/s0012-7094-00-10431-0`).
- A. S. Lewis and H. S. Sendov, "Twice Differentiable Spectral Functions", *SIAM J. Matrix Anal.
  Appl.* 23(2) (2001), 368–386 (DOI: `10.1137/s089547980036838x`).
- H. S. Sendov, "The higher-order derivatives of spectral functions", *Linear Algebra Appl.*
  424 (2007), 240–281 (DOI: `10.1016/j.laa.2006.12.013`).
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace PaperLib.Matrix

/-! ### Section 1: Sylvester–Šilhavý–Sendov $C^p$ Spectral Smoothness Theorem -/

/-- **Sylvester–Šilhavý–Sendov $C^p$ spectral smoothness theorem** (J. Sylvester, *Duke Math. J.*
52 (1985), 475–483; M. Šilhavý, *Duke Math. J.* 104 (2000), 367–373; H. S. Sendov,
*Linear Algebra Appl.* 424 (2007), 240–281): for every $n, p \in \mathbb{N}$ and every
$S_n$-invariant function $g \in C^p(\mathbb{R}^n, \mathbb{R})$, the spectral composition
$A \mapsto g(\lambda_1(A), \dots, \lambda_n(A))$ on $\mathcal{S}_n(\mathbb{R})$ belongs to
$C^p(\mathcal{S}_n(\mathbb{R}), \mathbb{R})$. -/
theorem contDiff_comp_eigenvalues_of_perm_invariant
    (n p : ℕ) (g : (Fin n → ℝ) → ℝ)
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), g (x ∘ σ) = g x)
    (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      g (fun i : Fin n ↦
        (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i))) := by
  rw [show (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      g (fun i : Fin n ↦
        (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i))) =
      g ∘ selfAdjointEigenvalues (n := n) from
    funext fun A ↦ congr_arg g (selfAdjointEigenvalues_def A).symm]
  rw [contDiff_iff_contDiffAt]; intro A₀
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let act (σ : Equiv.Perm (Fin n)) :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  obtain ⟨gExt₀, hinv₀, hdiff₀, hsupp₀, heq₀⟩ :=
    exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds act
      (fun x ↦ by ext i; rfl) (fun _ _ x ↦ by ext i; rfl)
      (x₀ := e.symm (selfAdjointEigenvalues A₀)) (g := g ∘ e) (p := (p : ℕ∞))
      ⟨Set.univ, Filter.univ_mem, (hg.comp e.contDiff).contDiffOn⟩
      (Eventually.of_forall fun x σ _ ↦ h_perm σ.symm (e x))
  let gExt : (Fin n → ℝ) → ℝ := gExt₀ ∘ e.symm
  have hgExt_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : gExt (x ∘ σ) = gExt x := by
    have hperm_eq : e.symm (x ∘ σ) = act σ.symm (e.symm x) := by ext i; rfl
    dsimp only [gExt, Function.comp_apply]; rw [hperm_eq]; exact hinv₀ σ.symm (e.symm x)
  have hgExt_diff : ContDiff ℝ p gExt := hdiff₀.comp e.symm.contDiff
  have hgExt_supp : HasCompactSupport gExt := hsupp₀.comp_homeomorph e.symm.toHomeomorph
  have hev_pi : gExt =ᶠ[𝓝 (selfAdjointEigenvalues A₀)] g :=
    Filter.Eventually.mono ((e.symm.continuous.tendsto (selfAdjointEigenvalues A₀)).eventually heq₀)
      fun x hx ↦ by simpa [gExt, Function.comp_apply, e.apply_symm_apply] using hx
  have hev : gExt ∘ selfAdjointEigenvalues =ᶠ[𝓝 A₀] g ∘ selfAdjointEigenvalues :=
    Filter.Eventually.mono ((continuous_selfAdjointEigenvalues.tendsto A₀).eventually hev_pi)
      fun _ hA ↦ hA
  exact (contDiff_comp_selfAdjointEigenvalues_of_hasCompactSupport hgExt_perm hgExt_diff
    hgExt_supp).contDiffAt.congr_of_eventuallyEq hev.symm

/-! ### Section 2: Global and Arbitrary-Index $C^p$ Spectral Smoothness -/

section GlobalSpectralSmoothness

/-- Finite-order ($p \in \mathbb{N}$) global $C^p$ smoothness of `g ∘ selfAdjointEigenvalues` for
any $S_n$-invariant $g \in C^p(\mathbb{R}^n, \mathbb{R})$. -/
theorem contDiff_comp_selfAdjointEigenvalues_nat {n p : ℕ} {g : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), g (x ∘ σ) = g x)
    (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (g ∘ selfAdjointEigenvalues (n := n)) := by
  rw [show g ∘ selfAdjointEigenvalues (n := n) =
      fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ g (fun i ↦
        (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i)) from
    funext fun A ↦ congr_arg g (selfAdjointEigenvalues_def A)]
  exact contDiff_comp_eigenvalues_of_perm_invariant n p g h_perm hg

/-- Global $C^p$ ($p \in \mathbb{N} \cup \{\infty\}$) smoothness of `g ∘ selfAdjointEigenvalues`
for any $S_n$-invariant $g \in C^p(\mathbb{R}^n, \mathbb{R})$, lifting finite orders to $p = \infty$
via `contDiff_infty`. -/
theorem contDiff_comp_selfAdjointEigenvalues {n : ℕ} {p : ℕ∞} {g : (Fin n → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), g (x ∘ σ) = g x)
    (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (g ∘ selfAdjointEigenvalues (n := n)) := by
  cases p using WithTop.recTopCoe with
  | top =>
    exact contDiff_infty.mpr fun k ↦
      contDiff_comp_selfAdjointEigenvalues_nat h_perm (contDiff_infty.mp hg k)
  | coe k => exact contDiff_comp_selfAdjointEigenvalues_nat h_perm hg

private noncomputable def reindexSelfAdjointCLM {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) :
    selfAdjoint (Matrix ι ι ℝ) →L[ℝ]
      selfAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) where
  toFun A := ⟨(A : Matrix ι ι ℝ).reindex e e, isSelfAdjoint_iff.mpr <| by
    have hA : (A : Matrix ι ι ℝ)ᵀ = A := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        isSelfAdjoint_iff.mp A.property
    ext i j; exact congr_fun₂ hA (e.symm i) (e.symm j)⟩
  map_add' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  cont := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp
      continuous_subtypeVal)) _

private lemma eigenvalues₀_eq_selfAdjointEigenvalues_reindex {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : ι ≃ Fin (Fintype.card ι)) (A : selfAdjoint (Matrix ι ι ℝ)) :
    (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀ =
      selfAdjointEigenvalues (reindexSelfAdjointCLM e A) := by
  let hA := isHermitian_iff_isSelfAdjoint.mpr A.property
  let B := reindexSelfAdjointCLM e A
  let hB := isHermitian_iff_isSelfAdjoint.mpr B.property
  have hB_val : (B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) =
      (A : Matrix ι ι ℝ).reindex e e := rfl
  have hchar : (A : Matrix ι ι ℝ).charpoly =
      (B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ).charpoly := by
    rw [hB_val, Matrix.charpoly_reindex]
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  ext i
  have hget := congr_arg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiB : i.val < Fintype.card (Fin (Fintype.card ι)) := by
    rw [Fintype.card_fin]; exact i.isLt
  have hh : hA.eigenvalues₀ ⟨i.val, i.isLt⟩ = hB.eigenvalues₀ ⟨i.val, hiB⟩ :=
    Option.some.inj (by simpa only [List.getElem?_ofFn, i.isLt, hiB, ↓reduceDIte] using hget)
  exact hh.trans (selfAdjointEigenvalues_apply B i).symm

/-- Global $C^p$ ($p \in \mathbb{N} \cup \{\infty\}$) smoothness of symmetric spectral functions on
`selfAdjoint (Matrix ι ι ℝ)` for any finite index type `ι`. -/
theorem contDiff_comp_eigenvalues₀_of_perm_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ∞} {g : (Fin (Fintype.card ι) → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin (Fintype.card ι))) (x : Fin (Fintype.card ι) → ℝ),
      g (x ∘ σ) = g x)
    (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (fun A : selfAdjoint (Matrix ι ι ℝ) ↦
      g (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [show (fun A : selfAdjoint (Matrix ι ι ℝ) ↦
      g (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀) =
    (g ∘ selfAdjointEigenvalues) ∘ reindexSelfAdjointCLM e from
    funext fun A ↦ congr_arg g (eigenvalues₀_eq_selfAdjointEigenvalues_reindex e A)]
  exact (contDiff_comp_selfAdjointEigenvalues h_perm hg).comp (reindexSelfAdjointCLM e).contDiff

end GlobalSpectralSmoothness

/-! ### Section 3: Local Stabilizer-Invariant & Norm-Agnostic $C^p$ Spectral Equivalence -/

section LocalSpectralSmoothness

/-- **Single-neighborhood local $C^p$ spectral transfer**: if $g$ is locally invariant under the
permutation stabilizer of $\lambda(A_0)$ and $C^p$ ($p \in \mathbb{N} \cup \{\infty\}$) on a
neighborhood of $\lambda(A_0)$, then `g ∘ selfAdjointEigenvalues` is $C^p$ on a neighborhood of
$A_0$. -/
theorem exists_contDiffOn_comp_selfAdjointEigenvalues {n : ℕ} {p : ℕ∞}
    {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg_sym : ∀ᶠ x in 𝓝 (selfAdjointEigenvalues A₀), ∀ σ : Equiv.Perm (Fin n),
      selfAdjointEigenvalues A₀ ∘ σ = selfAdjointEigenvalues A₀ → g (x ∘ σ) = g x)
    (hg : ∃ U ∈ 𝓝 (selfAdjointEigenvalues A₀), ContDiffOn ℝ p g U) :
    ∃ V ∈ 𝓝 A₀, ContDiffOn ℝ p (g ∘ selfAdjointEigenvalues) V := by
  obtain ⟨gExt, h_perm, hdiff, heq⟩ := exists_perm_invariant_contDiff_eq_nhds hg hg_sym
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp heq
  exact ⟨selfAdjointEigenvalues ⁻¹' W,
    (hW_open.preimage continuous_selfAdjointEigenvalues).mem_nhds hW_mem,
    (contDiff_comp_selfAdjointEigenvalues h_perm hdiff).contDiffOn.congr
      fun _ hA ↦ (hW_sub hA).symm⟩

/-- **Pointwise forward $C^p$ spectral transfer**: if $g$ is locally invariant under the
permutation stabilizer of $\lambda(A_0)$ and $C^p$ ($p \in \mathbb{N} \cup \{\infty\}$) at
$\lambda(A_0)$, then `g ∘ selfAdjointEigenvalues` is $C^p$ at $A_0$. -/
theorem contDiffAt_comp_selfAdjointEigenvalues {n : ℕ} {p : ℕ∞}
    {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg_sym : ∀ᶠ x in 𝓝 (selfAdjointEigenvalues A₀), ∀ σ : Equiv.Perm (Fin n),
      selfAdjointEigenvalues A₀ ∘ σ = selfAdjointEigenvalues A₀ → g (x ∘ σ) = g x)
    (hg : ContDiffAt ℝ p g (selfAdjointEigenvalues A₀)) :
    ContDiffAt ℝ p (g ∘ selfAdjointEigenvalues) A₀ := by
  have hfin : ∀ k : ℕ, ContDiffAt ℝ (k : ℕ∞) g (selfAdjointEigenvalues A₀) →
      ContDiffAt ℝ (k : ℕ∞) (g ∘ selfAdjointEigenvalues) A₀ := fun k hk ↦ by
    obtain ⟨V, hV, hVdiff⟩ := exists_contDiffOn_comp_selfAdjointEigenvalues hg_sym
      (hk.contDiffOn le_rfl (by simp))
    exact hVdiff.contDiffAt hV
  cases p using WithTop.recTopCoe with
  | top => exact contDiffAt_infty.mpr fun k ↦ hfin k (contDiffAt_infty.mp hg k)
  | coe k => exact hfin k hg

/-- **Local $C^p$ spectral smoothness equivalence**: under local invariance of $g$ with respect to
the permutation stabilizer of $\lambda(A_0)$, `g ∘ selfAdjointEigenvalues` is $C^p$
($p \in \mathbb{N} \cup \{\infty\}$) at $A_0$ if and only if $g$ is $C^p$ at $\lambda(A_0)$. -/
theorem contDiffAt_comp_selfAdjointEigenvalues_iff {n : ℕ} {p : ℕ∞}
    {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg_sym : ∀ᶠ x in 𝓝 (selfAdjointEigenvalues A₀), ∀ σ : Equiv.Perm (Fin n),
      selfAdjointEigenvalues A₀ ∘ σ = selfAdjointEigenvalues A₀ → g (x ∘ σ) = g x) :
    ContDiffAt ℝ p (g ∘ selfAdjointEigenvalues) A₀ ↔
      ContDiffAt ℝ p g (selfAdjointEigenvalues A₀) :=
  ⟨contDiffAt_of_comp_selfAdjointEigenvalues hg_sym,
    contDiffAt_comp_selfAdjointEigenvalues hg_sym⟩

/-- **Norm-agnostic continuous-linear-equivalence $C^p$ spectral smoothness transfer**: for
arbitrary real normed spaces `E` and `F` equipped with continuous linear equivalences
`Φ : E ≃L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` and `Ψ : F ≃L[ℝ] (Fin n → ℝ)` (such as
Frobenius-normed symmetric matrices and `EuclideanSpace ℝ (Fin n)`), pointwise $C^p$
($p \in \mathbb{N} \cup \{\infty\}$) smoothness of
`X ↦ g (Ψ.symm (selfAdjointEigenvalues (Φ X)))` at `X₀` is equivalent to $C^p$ smoothness of `g` at
`Ψ.symm (selfAdjointEigenvalues (Φ X₀))`. -/
theorem contDiffAt_comp_selfAdjointEigenvalues_equiv_iff {n : ℕ} {p : ℕ∞} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) (Ψ : F ≃L[ℝ] (Fin n → ℝ))
    {X₀ : E} {g : F → ℝ}
    (hg_sym : ∀ᶠ y in 𝓝 (Ψ.symm (selfAdjointEigenvalues (Φ X₀))), ∀ σ : Equiv.Perm (Fin n),
      selfAdjointEigenvalues (Φ X₀) ∘ σ = selfAdjointEigenvalues (Φ X₀) →
      g (Ψ.symm (Ψ y ∘ σ)) = g y) :
    ContDiffAt ℝ p (fun X : E ↦ g (Ψ.symm (selfAdjointEigenvalues (Φ X)))) X₀ ↔
      ContDiffAt ℝ p g (Ψ.symm (selfAdjointEigenvalues (Φ X₀))) := by
  let x₀ := selfAdjointEigenvalues (Φ X₀)
  let g' : (Fin n → ℝ) → ℝ := g ∘ Ψ.symm
  have hg'_sym : ∀ᶠ x in 𝓝 x₀, ∀ σ : Equiv.Perm (Fin n), x₀ ∘ σ = x₀ → g' (x ∘ σ) = g' x := by
    filter_upwards [Ψ.symm.continuous.tendsto x₀ hg_sym] with x hx σ hfix
    simpa only [g', Function.comp_apply, Ψ.apply_symm_apply] using hx σ hfix
  have hiff := contDiffAt_comp_selfAdjointEigenvalues_iff (p := p) hg'_sym
  constructor
  · intro hcomp
    have hcomp' : ContDiffAt ℝ p ((g' ∘ selfAdjointEigenvalues) ∘ Φ) (Φ.symm (Φ X₀)) := by
      rw [Φ.symm_apply_apply]; exact hcomp
    have hΦX₀ : ContDiffAt ℝ p (g' ∘ selfAdjointEigenvalues) (Φ X₀) := by
      simpa only [Function.comp_def, Φ.apply_symm_apply] using
        ContDiffAt.comp (Φ X₀) hcomp' Φ.symm.contDiff.contDiffAt
    have hg' : ContDiffAt ℝ p g' (Ψ (Ψ.symm x₀)) := by
      rw [Ψ.apply_symm_apply]; exact hiff.mp hΦX₀
    simpa only [g', Function.comp_def, Ψ.symm_apply_apply] using
      ContDiffAt.comp (Ψ.symm x₀) hg' Ψ.contDiff.contDiffAt
  · intro hg
    have hg' : ContDiffAt ℝ p g' x₀ := hg.comp x₀ Ψ.symm.contDiff.contDiffAt
    exact (hiff.mpr hg').comp X₀ Φ.contDiff.contDiffAt

end LocalSpectralSmoothness

/-! ### Section 4: Šilhavý's Global and Local $C^p$ Singular-Value Smoothness Theorems -/

section SingularValueSmoothness

/-- **Šilhavý's global $C^p$ singular-value smoothness theorem** (M. Šilhavý, *Duke Math. J.* 104
(2000), 367–373): for $m \le n$, $p \in \mathbb{N} \cup \{\infty\}$, and any globally
$B_m$-invariant $h \in C^p(\mathbb{R}^m, \mathbb{R})$, `h ∘ singularValueVec` belongs to
$C^p(\mathbb{R}^{n \times m}, \mathbb{R})$. -/
theorem contDiff_comp_singularValueVec {n m : ℕ} (hmn : m ≤ n) {p : ℕ∞} {h : (Fin m → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), h (y ∘ σ) = h y)
    (h_sign : ∀ (ε : Fin m → ℤˣ) (y : Fin m → ℝ), h (fun j ↦ (ε j : ℝ) * y j) = h y)
    (hh : ContDiff ℝ p h) :
    ContDiff ℝ p (h ∘ singularValueVec (n := n)) := by
  obtain ⟨G, hG_perm, hG_diff, hG_eval⟩ :=
    exists_perm_invariant_contDiff_comp_jordanWielandtCLM hmn h_perm h_sign hh
  rw [show h ∘ singularValueVec (n := n) = (G ∘ selfAdjointEigenvalues) ∘ jordanWielandtCLM n m from
    funext fun X ↦ (hG_eval X).symm]
  exact (contDiff_comp_selfAdjointEigenvalues hG_perm hG_diff).comp (jordanWielandtCLM n m).contDiff

/-- **Single-neighborhood local $C^p$ singular-value transfer**: for $m \le n$ and
$p \in \mathbb{N} \cup \{\infty\}$, if $h$ is locally invariant under the hyperoctahedral
stabilizer of $\sigma(X_0)$ and $C^p$ on a neighborhood of $\sigma(X_0)$, then
`h ∘ singularValueVec` is $C^p$ on a neighborhood of $X_0$. -/
theorem exists_contDiffOn_comp_singularValueVec {n m : ℕ} (hmn : m ≤ n) {p : ℕ∞}
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {h : (Fin m → ℝ) → ℝ}
    (hh_sym : ∀ᶠ y in 𝓝 (singularValueVec X₀), ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * singularValueVec X₀ (σ j)) = singularValueVec X₀ →
      h (fun j ↦ (ε j : ℝ) * y (σ j)) = h y)
    (hh : ∃ U ∈ 𝓝 (singularValueVec X₀), ContDiffOn ℝ p h U) :
    ∃ V ∈ 𝓝 X₀, ContDiffOn ℝ p (h ∘ singularValueVec) V := by
  obtain ⟨hExt, h_perm, h_sign, hdiff, heq⟩ :=
    exists_signedPerm_invariant_contDiff_eq_nhds hh hh_sym
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp heq
  exact ⟨singularValueVec ⁻¹' W,
    (hW_open.preimage continuous_singularValueVec).mem_nhds hW_mem,
    (contDiff_comp_singularValueVec hmn h_perm h_sign hdiff).contDiffOn.congr
      fun _ hX ↦ (hW_sub hX).symm⟩

/-- **Pointwise forward $C^p$ singular-value transfer**: for $m \le n$ and
$p \in \mathbb{N} \cup \{\infty\}$, if $h$ is locally invariant under the hyperoctahedral
stabilizer of $\sigma(X_0)$ and $C^p$ at $\sigma(X_0)$, then `h ∘ singularValueVec` is $C^p$ at
$X_0$. -/
theorem contDiffAt_comp_singularValueVec {n m : ℕ} (hmn : m ≤ n) {p : ℕ∞}
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {h : (Fin m → ℝ) → ℝ}
    (hh_sym : ∀ᶠ y in 𝓝 (singularValueVec X₀), ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * singularValueVec X₀ (σ j)) = singularValueVec X₀ →
      h (fun j ↦ (ε j : ℝ) * y (σ j)) = h y)
    (hh : ContDiffAt ℝ p h (singularValueVec X₀)) :
    ContDiffAt ℝ p (h ∘ singularValueVec) X₀ := by
  have hfin : ∀ k : ℕ, ContDiffAt ℝ (k : ℕ∞) h (singularValueVec X₀) →
      ContDiffAt ℝ (k : ℕ∞) (h ∘ singularValueVec) X₀ := fun k hk ↦ by
    obtain ⟨V, hV, hVdiff⟩ := exists_contDiffOn_comp_singularValueVec hmn hh_sym
      (hk.contDiffOn le_rfl (by simp))
    exact hVdiff.contDiffAt hV
  cases p using WithTop.recTopCoe with
  | top => exact contDiffAt_infty.mpr fun k ↦ hfin k (contDiffAt_infty.mp hh k)
  | coe k => exact hfin k hh

/-- **Local $C^p$ singular-value smoothness equivalence**: for $m \le n$ and
$p \in \mathbb{N} \cup \{\infty\}$, under local hyperoctahedral stabilizer invariance around
$\sigma(X_0)$, `h ∘ singularValueVec` is $C^p$ at $X_0$ if and only if $h$ is $C^p$ at
$\sigma(X_0)$. -/
theorem contDiffAt_comp_singularValueVec_iff {n m : ℕ} (hmn : m ≤ n) {p : ℕ∞}
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {h : (Fin m → ℝ) → ℝ}
    (hh_sym : ∀ᶠ y in 𝓝 (singularValueVec X₀), ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * singularValueVec X₀ (σ j)) = singularValueVec X₀ →
      h (fun j ↦ (ε j : ℝ) * y (σ j)) = h y) :
    ContDiffAt ℝ p (h ∘ singularValueVec) X₀ ↔
      ContDiffAt ℝ p h (singularValueVec X₀) :=
  ⟨contDiffAt_of_comp_singularValueVec hmn hh_sym,
    contDiffAt_comp_singularValueVec hmn hh_sym⟩

/-- **Norm-agnostic continuous-linear-equivalence $C^p$ singular-value smoothness transfer**: for
$m \le n$, $p \in \mathbb{N} \cup \{\infty\}$, and arbitrary real normed spaces `E` and `F` equipped
with continuous linear equivalences `Φ : E ≃L[ℝ] Matrix (Fin n) (Fin m) ℝ` and
`Ψ : F ≃L[ℝ] (Fin m → ℝ)`, pointwise $C^p$ smoothness of `X ↦ h (Ψ.symm (singularValueVec (Φ X)))`
at `X₀` is equivalent to $C^p$ smoothness of `h` at `Ψ.symm (singularValueVec (Φ X₀))`. -/
theorem contDiffAt_comp_singularValueVec_equiv_iff {n m : ℕ} (hmn : m ≤ n) {p : ℕ∞} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃L[ℝ] Matrix (Fin n) (Fin m) ℝ) (Ψ : F ≃L[ℝ] (Fin m → ℝ))
    {X₀ : E} {h : F → ℝ}
    (hh_sym : ∀ᶠ z in 𝓝 (Ψ.symm (singularValueVec (Φ X₀))),
      ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
        (fun j ↦ (ε j : ℝ) * singularValueVec (Φ X₀) (σ j)) = singularValueVec (Φ X₀) →
        h (Ψ.symm (fun j ↦ (ε j : ℝ) * Ψ z (σ j))) = h z) :
    ContDiffAt ℝ p (fun X : E ↦ h (Ψ.symm (singularValueVec (Φ X)))) X₀ ↔
      ContDiffAt ℝ p h (Ψ.symm (singularValueVec (Φ X₀))) := by
  let y₀ := singularValueVec (Φ X₀)
  let h' : (Fin m → ℝ) → ℝ := h ∘ Ψ.symm
  have hh'_sym : ∀ᶠ y in 𝓝 y₀, ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * y₀ (σ j)) = y₀ → h' (fun j ↦ (ε j : ℝ) * y (σ j)) = h' y := by
    filter_upwards [Ψ.symm.continuous.tendsto y₀ hh_sym] with y hy ε σ hfix
    simpa only [h', Function.comp_apply, Ψ.apply_symm_apply] using hy ε σ hfix
  have hiff := contDiffAt_comp_singularValueVec_iff hmn (p := p) hh'_sym
  constructor
  · intro hcomp
    have hcomp' : ContDiffAt ℝ p ((h' ∘ singularValueVec) ∘ Φ) (Φ.symm (Φ X₀)) := by
      rw [Φ.symm_apply_apply]; exact hcomp
    have hΦX₀ : ContDiffAt ℝ p (h' ∘ singularValueVec) (Φ X₀) := by
      simpa only [Function.comp_def, Φ.apply_symm_apply] using
        ContDiffAt.comp (Φ X₀) hcomp' Φ.symm.contDiff.contDiffAt
    have hh' : ContDiffAt ℝ p h' (Ψ (Ψ.symm y₀)) := by
      rw [Ψ.apply_symm_apply]; exact hiff.mp hΦX₀
    simpa only [h', Function.comp_def, Ψ.symm_apply_apply] using
      ContDiffAt.comp (Ψ.symm y₀) hh' Ψ.contDiff.contDiffAt
  · intro hh
    have hh' : ContDiffAt ℝ p h' y₀ := hh.comp y₀ Ψ.symm.contDiff.contDiffAt
    exact (hiff.mpr hh').comp X₀ Φ.contDiff.contDiffAt

end SingularValueSmoothness

end PaperLib.Matrix
