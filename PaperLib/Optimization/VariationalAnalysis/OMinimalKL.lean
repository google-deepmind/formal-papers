/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
public import PaperLib.Optimization.VariationalAnalysis.DefinableEReal
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL

import PaperLib.Optimization.VariationalAnalysis.DefinableKL

/-!
# Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem

This module exposes the `VariationalAnalysis` namespace interface for the **Bolte–Daniilidis–Lewis
Nonsmooth O-Minimal Kurdyka–Łojasiewicz (`KL`) Theorem** by aliasing the canonical carrier
`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal` from
`PaperLib.Optimization.VariationalAnalysis.DefinableEReal` and delegating the general nonsmooth
o-minimal KL theorem to `PaperLib.Optimization.VariationalAnalysis.DefinableKL` (all under standard
Lean axioms), together with semialgebraic inclusion into arbitrary geometric o-minimal structures,
corollaries specialized to `Real.anExpOMinimalStructure` ($\mathbb{R}_{\mathrm{an}, \exp}$), and
non-vacuity / sharpness witnesses.

## Main declarations

- `VariationalAnalysis.IsDefinableEReal`, `VariationalAnalysis.isDefinableEReal_def`,
  `VariationalAnalysis.isDefinableEReal_iff`, `VariationalAnalysis.isDefinableEReal_coe`,
  `VariationalAnalysis.isDefinableEReal_const`, `VariationalAnalysis.isDefinableEReal_mvPolynomial`,
  `VariationalAnalysis.isDefinableEReal_charIndicator`, `VariationalAnalysis.isDefinableEReal_add`,
  `VariationalAnalysis.isDefinableEReal_comp_linearMap`,
  `VariationalAnalysis.isDefinableEReal_comp_linearEquiv`,
  `VariationalAnalysis.isDefinableEReal_preimage_coord`,
  `VariationalAnalysis.isDefinableEReal_of_le`,
  `VariationalAnalysis.isDefinable_of_isSemialgebraic`,
  `VariationalAnalysis.isDefinableEReal_of_isSemialgebraicEReal`.
- `VariationalAnalysis.exists_desingularizing_subdiffKL_of_isDefinableEReal`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_of_isDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isDefinableEReal_comp`,
  `VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal`,
  `VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal_comp`.
- `VariationalAnalysis.exists_nontrivial_isDefinableEReal`,
  `VariationalAnalysis.exists_nontrivial_isDefinableEReal_anExp`,
  `VariationalAnalysis.exists_nontrivial_not_isDefinableEReal`.

## References

- L. van den Dries, *Tame Topology and O-Minimal Structures*, Cambridge University Press, 1998,
  ISBN 0-521-59838-9.
- K. Kurdyka, *On gradients of functions definable in o-minimal structures*, Ann. Inst. Fourier
  **48** (1998), 769–783, DOI 10.5802/aif.1638.
- J. Bolte, A. Daniilidis, and A. S. Lewis, *The Łojasiewicz inequality for nonsmooth subanalytic
  functions with applications to subgradient dynamical systems*, SIAM J. Optim. **17** (2007),
  1205–1223, DOI 10.1137/050644641.
- J. Bolte, A. Daniilidis, A. S. Lewis, and M. Shiota, *Clarke subgradients of stratifiable
  functions*, SIAM J. Optim. **18** (2007), 556–572, DOI 10.1137/060670080.
* Paul Zheng, Emilie Chouzenoux, Laurent Duval, *PENDANTSS: PEnalized Norm-ratios Disentangling
  Additive Noise, Trend and Sparse Spikes*, arXiv:2301.01514 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Real.OMinimalStructure
open scoped Topology

namespace VariationalAnalysis

/-! ### Definable Extended-Real Functionals -/

section DefinableERealDefs

/-- Compatibility alias for the canonical o-minimal definable extended-real functional predicate
`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`: `φ : (Fin n → ℝ) → EReal` never takes
`⊥` and its finite real graph `{(x, t) ∈ ℝ^n × ℝ | φ x = t}` is definable in
`D : Real.OMinimalStructure`. -/
abbrev IsDefinableEReal (D : Real.OMinimalStructure) {n : ℕ} (φ : (Fin n → ℝ) → EReal) : Prop :=
  OMinimalDefinable.IsDefinableEReal D φ

/-- Definitional unfolding of `VariationalAnalysis.IsDefinableEReal`. -/
theorem isDefinableEReal_def (D : Real.OMinimalStructure) {n : ℕ} (φ : (Fin n → ℝ) → EReal) :
    IsDefinableEReal D φ = ((∀ x, φ x ≠ ⊥) ∧
      D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}) := rfl

/-- Characterization of `VariationalAnalysis.IsDefinableEReal`. -/
theorem isDefinableEReal_iff {D : Real.OMinimalStructure} {n : ℕ} {φ : (Fin n → ℝ) → EReal} :
    IsDefinableEReal D φ ↔ (∀ x, φ x ≠ ⊥) ∧
      D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} := Iff.rfl

/-- Every globally definable scalar function `f : (Fin n → ℝ) → ℝ` is definable as an
extended-real functional `x ↦ (f x : EReal)`. -/
theorem isDefinableEReal_coe {D : Real.OMinimalStructure} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun Set.univ f) : IsDefinableEReal D (fun x ↦ (f x : EReal)) :=
  OMinimalDefinable.isDefinableEReal_coe hf

/-- Every constant real function is definable as an extended-real functional in `D`. -/
theorem isDefinableEReal_const (D : Real.OMinimalStructure) {n : ℕ} (c : ℝ) :
    IsDefinableEReal D (fun _ : Fin n → ℝ ↦ (c : EReal)) :=
  OMinimalDefinable.isDefinableEReal_const D c

/-- Every real multivariate polynomial is definable as an extended-real functional in `D`. -/
theorem isDefinableEReal_mvPolynomial (D : Real.OMinimalStructure) {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) :
    IsDefinableEReal D (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x P : EReal)) :=
  OMinimalDefinable.isDefinableEReal_mvPolynomial D P

/-- The characteristic indicator `charIndicator S` of a `D`-definable set `S` is definable in `D`.
-/
theorem isDefinableEReal_charIndicator {D : Real.OMinimalStructure} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) : IsDefinableEReal D (charIndicator S) :=
  OMinimalDefinable.isDefinableEReal_charIndicator hS

/-- Pointwise extended-real sum of two `D`-definable functionals is `D`-definable. -/
theorem isDefinableEReal_add {D : Real.OMinimalStructure} {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → EReal}
    (h₁ : IsDefinableEReal D φ₁) (h₂ : IsDefinableEReal D φ₂) :
    IsDefinableEReal D (fun x ↦ φ₁ x + φ₂ x) :=
  OMinimalDefinable.isDefinableEReal_add h₁ h₂

/-- Precomposition of a `D`-definable extended-real functional with a linear map is `D`-definable.
-/
theorem isDefinableEReal_comp_linearMap {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (fun x ↦ φ (L x)) :=
  OMinimalDefinable.isDefinableEReal_comp_linearMap hφ L

/-- Precomposition of a `D`-definable extended-real functional with a linear equivalence is
`D`-definable. -/
theorem isDefinableEReal_comp_linearEquiv {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (fun x ↦ φ (e x)) :=
  OMinimalDefinable.isDefinableEReal_comp_linearEquiv hφ e

/-- Coordinate reindexing of a `D`-definable extended-real functional is `D`-definable. -/
theorem isDefinableEReal_preimage_coord {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (σ : Fin n → Fin m) :
    IsDefinableEReal D (fun x : Fin m → ℝ ↦ φ (x ∘ σ)) :=
  OMinimalDefinable.isDefinableEReal_preimage_coord hφ σ

/-- Enlarging the o-minimal structure preserves definability of extended-real functionals. -/
theorem isDefinableEReal_of_le {D₁ D₂ : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (h : D₁ ≤ D₂) (hφ : IsDefinableEReal D₁ φ) :
    IsDefinableEReal D₂ φ :=
  hφ.mono_structure h

/-- Every real semialgebraic set is definable in every geometric o-minimal structure `D` on `ℝ`. -/
theorem isDefinable_of_isSemialgebraic (D : Real.OMinimalStructure) {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) : D.IsDefinable S :=
  hS.induction (motive := fun A ↦ D.IsDefinable A)
    (fun p ↦ IsDefinable.poly_zero D p)
    (fun p ↦ (IsDefinable.poly_le D p 0).compl.of_eq (Set.ext fun x ↦ by simp))
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂)

/-- Every semialgebraic extended-real functional is definable in every geometric o-minimal
structure `D` on `ℝ`. -/
theorem isDefinableEReal_of_isSemialgebraicEReal (D : Real.OMinimalStructure) {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsSemialgebraicEReal φ) : IsDefinableEReal D φ :=
  ⟨hφ.1, isDefinable_of_isSemialgebraic D hφ.2⟩

end DefinableERealDefs

/-! ### Nonsmooth O-Minimal KL Theorem and $\mathbb{R}_{\mathrm{an}, \exp}$ Corollaries -/

section MainTheorem

/-- **Bolte–Daniilidis–Lewis Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem**: every
`D`-definable extended-real functional `φ : (Fin n → ℝ) → EReal` (in an arbitrary geometric
o-minimal structure `D` on `ℝ`) admits a local concave desingularizing function `ψ` satisfying
the subdifferential KL inequality near every point `x₀` at level `(φ x₀).toReal`. -/
theorem exists_desingularizing_subdiffKL_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ (η : ℝ) (ψ : ℝ → ℝ),
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ :=
  let ⟨U, hU, η, _, ψ, hkl⟩ := OMinimalDefinable.exists_subdiffKL_of_isDefinableEReal hφ x₀
  ⟨U, hU, η, ψ, hkl⟩

/-- Every `D`-definable extended-real functional `φ : (Fin n → ℝ) → EReal` satisfies
`HasLocalSubdiffKLAt φ x₀` at every finite point `x₀` (`φ x₀ ≠ ⊤`). -/
theorem hasLocalSubdiffKLAt_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) {x₀ : Fin n → ℝ} (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt φ x₀ :=
  OMinimalDefinable.hasLocalSubdiffKLAt_of_isDefinableEReal hφ htop

/-- **Bolte–Daniilidis–Lewis Nonsmooth O-Minimal KL Theorem**: every `D`-definable extended-real
functional `φ : (Fin n → ℝ) → EReal` is a subdifferential KL function. -/
theorem isSubdiffKLFun_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) : IsSubdiffKLFun φ :=
  OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal hφ

/-- Coordinate-free finite-dimensional nonsmooth o-minimal KL theorem: if `φ : E → EReal` on a
real normed space `E` pulls back to a `D`-definable functional along a continuous linear
equivalence `e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isDefinableEReal_comp {D : Real.OMinimalStructure} {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsDefinableEReal D (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal_comp e hφ

/-- Specialization to $\mathbb{R}_{\mathrm{an}, \exp}$: every extended-real functional definable
in `Real.anExpOMinimalStructure` is a subdifferential KL function. -/
theorem isSubdiffKLFun_of_isAnExpDefinableEReal {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal Real.anExpOMinimalStructure φ) :
    IsSubdiffKLFun φ :=
  OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal hφ

/-- Coordinate-free finite-dimensional specialization to $\mathbb{R}_{\mathrm{an}, \exp}$:
if `φ : E → EReal` pulls back to an `Real.anExpOMinimalStructure`-definable functional along
`e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isAnExpDefinableEReal_comp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E)
    (hφ : IsDefinableEReal Real.anExpOMinimalStructure (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  OMinimalDefinable.isSubdiffKLFun_of_isDefinableEReal_comp e hφ

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness under standard Lean axioms: for every geometric o-minimal
structure `D` on `ℝ`, the quadratic polynomial `x ↦ (x 0) ^ 2` on `Fin 1 → ℝ` is `D`-definable
and hence `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isDefinableEReal (D : Real.OMinimalStructure) :
    ∃ φ : (Fin 1 → ℝ) → EReal, IsDefinableEReal D φ ∧ IsSubdiffKLFun φ := by
  have h := isDefinableEReal_mvPolynomial D (MvPolynomial.X (0 : Fin 1) ^ 2)
  exact ⟨_, h, isSubdiffKLFun_of_isDefinableEReal h⟩

/-- `[Nontrivial]` non-semialgebraic positive witness in $\mathbb{R}_{\mathrm{an}, \exp}$: the
exponential functional `x ↦ (Real.exp (x 0) : EReal)` on `Fin 1 → ℝ` is definable in
`Real.anExpOMinimalStructure`, fails `IsSemialgebraicEReal` (since `Real.exp` is not
polynomially bounded), and satisfies `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isDefinableEReal_anExp :
    ∃ φ : (Fin 1 → ℝ) → EReal,
      IsDefinableEReal Real.anExpOMinimalStructure φ ∧
        ¬ IsSemialgebraicEReal φ ∧ IsSubdiffKLFun φ :=
  let ⟨_, ⟨hdef, hkl, hnot_sa⟩, _⟩ :=
    OMinimalDefinable.isDefinableEReal_exp_and_log_of_isExpansion_exp
      Real.isExpansion_exp_anExpOMinimalStructure
  ⟨_, hdef, hnot_sa, hkl⟩

/-- `[Nontrivial]` negative witness: the characteristic indicator of `ℤ` in `Fin 1 → ℝ` is not
`IsDefinableEReal` in any geometric o-minimal structure `D` on `ℝ` (since `ℤ` is not o-minimal). -/
theorem exists_nontrivial_not_isDefinableEReal :
    ∃ φ : (Fin 1 → ℝ) → EReal,
      (∀ x, φ x ≠ ⊥) ∧ ∀ D : Real.OMinimalStructure, ¬ IsDefinableEReal D φ := by
  let Z : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
  refine ⟨charIndicator Z, fun x ↦ charIndicator_ne_bot Z x, fun D h ↦ ?_⟩
  refine Real.OMinimalStructure.not_isDefinable_intCast D
    (h.2.exists_snoc.of_eq (Set.ext fun x ↦ ?_))
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  change (∃ t : ℝ, charIndicator Z x = (t : EReal)) ↔ x ∈ Z
  by_cases hx : x ∈ Z
  · rw [charIndicator_of_mem hx]; exact ⟨fun _ ↦ hx, fun _ ↦ ⟨0, EReal.coe_zero.symm⟩⟩
  · rw [charIndicator_of_notMem hx]
    exact ⟨fun ⟨t, ht⟩ ↦ absurd ht.symm (EReal.coe_ne_top t), fun h ↦ absurd h hx⟩

end Witnesses

end VariationalAnalysis
