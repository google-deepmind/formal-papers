/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.Approximation.DiscreteWronskian
public import PaperLib.Analysis.Approximation.HaarSubspace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Tchebychev Systems, Haar Subspaces, and Classical Witnesses

Continuous Tchebychev ($T$-)systems and positively oriented $T$-systems on subsets of $\mathbb{R}$,
factored directly onto `Real.IsTSystemOn` and `Real.discreteWronskian` from
`PaperLib.Analysis.Approximation.DiscreteWronskian`, bridges to finite-dimensional Haar subspaces of
`C(Set.Icc a b, ℝ)` and Extended Complete Chebyshev (ECT) systems, zero-counting bounds, and
concrete positive $T$-system witnesses for monomials, exponentials, and shifted Gaussians.

## Main declarations

* `Real.IsTchebychevSystemOn`, `Real.IsPosTchebychevSystemOn` (`_def`, `_iff`,
  `_iff_isTSystemOn`, `_iff_discreteWronskian_ne_zero`, `_iff_discreteWronskian_pos`,
  `.isTSystemOn`, `.discreteWronskian_ne_zero`, `.discreteWronskian_pos`, `.mono`,
  `.isTchebychevSystemOn`, `.isPosTchebychevSystemOn_or_update_neg`): continuous $T$-systems and
  positively oriented $T$-systems on `s : Set ℝ`.
* `Real.IsTchebychevSystemOn.isHaarSubspace`,
  `ContinuousMap.isHaarSubspace_iff_exists_isTchebychevSystemOn`: equivalence between
  $M$-dimensional Haar subspaces of `C(Set.Icc a b, ℝ)` and continuous $T$-systems on
  `Set.Icc a b`.
* `Real.IsTchebychevSystemOn.linearIndependent`, `Real.IsTchebychevSystemOn.card_zeros_lt`,
  `Real.IsTchebychevSystemOn.finite_zeros`: linear independence and strict `< M` zero bound.
* `Real.IsECTSystemOn.isPosTchebychevSystemOn`: every ECT system on a convex set `s : Set ℝ` is a
  positively oriented $T$-system on `s`.
* `Real.isPosTchebychevSystemOn_monomial`, `Real.isPosTchebychevSystemOn_exp`,
  `Real.isPosTchebychevSystemOn_gaussian`: concrete positive $T$-system witnesses.

## References

* Bakytzhan Kurmanbek, Elina Robeva, *Multivariate Super-Resolution without Separation*,
  arXiv:2210.09979 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped BigOperators Matrix

namespace Real

/-! ### 1. Continuous Tchebychev Systems and Positively Oriented Tchebychev Systems -/

section Defs

/-- A tuple `φ : Fin M → ℝ → ℝ` is a **continuous Tchebychev (`T`-)system** on `s : Set ℝ` if each
`φ m` is continuous on `s` and `φ` is a `T`-system (`Real.IsTSystemOn`) on `s` (equivalently,
`Real.discreteWronskian φ t ≠ 0` for every strictly increasing tuple `t : Fin M → ℝ` in `s`). -/
@[expose] def IsTchebychevSystemOn {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ m, ContinuousOn (φ m) s) ∧ IsTSystemOn φ s

/-- Definitional characterization of `Real.IsTchebychevSystemOn`. -/
theorem isTchebychevSystemOn_def {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) :
    IsTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          (Matrix.of fun j m ↦ φ m (t j)).det ≠ 0 := by
  simp only [IsTchebychevSystemOn, isTSystemOn_iff_discreteWronskian_ne_zero,
    discreteWronskian_apply]
  exact and_congr_right fun _ ↦ ⟨fun h t ht hts ↦ h t hts ht, fun h t hts ht ↦ h t ht hts⟩

/-- Characterization of `Real.IsTchebychevSystemOn`. -/
@[grind =]
theorem isTchebychevSystemOn_iff {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ} :
    IsTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          (Matrix.of fun j m ↦ φ m (t j)).det ≠ 0 :=
  isTchebychevSystemOn_def φ s

/-- Characterization of `Real.IsTchebychevSystemOn` directly in terms of `Real.IsTSystemOn`. -/
theorem isTchebychevSystemOn_iff_isTSystemOn {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ} :
    IsTchebychevSystemOn φ s ↔ (∀ m, ContinuousOn (φ m) s) ∧ IsTSystemOn φ s :=
  Iff.rfl

/-- Characterization of `Real.IsTchebychevSystemOn` in terms of `Real.discreteWronskian`. -/
theorem isTchebychevSystemOn_iff_discreteWronskian_ne_zero {M : ℕ} {φ : Fin M → ℝ → ℝ}
    {s : Set ℝ} :
    IsTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) → discreteWronskian φ t ≠ 0 := by
  simp only [IsTchebychevSystemOn, isTSystemOn_iff_discreteWronskian_ne_zero]
  exact and_congr_right fun _ ↦ ⟨fun h t ht hts ↦ h t hts ht, fun h t hts ht ↦ h t ht hts⟩

/-- Every continuous `T`-system on `s` is a `T`-system (`Real.IsTSystemOn`) on `s`. -/
theorem IsTchebychevSystemOn.isTSystemOn {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) : IsTSystemOn φ s :=
  hφ.2

/-- Nonvanishing of `Real.discreteWronskian φ t` on strictly increasing tuples in `s` for a
continuous `T`-system. -/
theorem IsTchebychevSystemOn.discreteWronskian_ne_zero {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) {t : Fin M → ℝ} (ht : StrictMono t) (hts : ∀ k, t k ∈ s) :
    discreteWronskian φ t ≠ 0 :=
  isTSystemOn_iff_discreteWronskian_ne_zero.mp hφ.2 t hts ht

/-- A tuple `φ : Fin M → ℝ → ℝ` is a **positively oriented continuous `T`-system** on `s : Set ℝ`
if each `φ m` is continuous on `s` and `0 < Real.discreteWronskian φ t` for every strictly
increasing tuple `t : Fin M → ℝ` in `s`. -/
@[expose] def IsPosTchebychevSystemOn {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ m, ContinuousOn (φ m) s) ∧
    ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) → 0 < discreteWronskian φ t

/-- Definitional characterization of `Real.IsPosTchebychevSystemOn`. -/
theorem isPosTchebychevSystemOn_def {M : ℕ} (φ : Fin M → ℝ → ℝ) (s : Set ℝ) :
    IsPosTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          0 < (Matrix.of fun j m ↦ φ m (t j)).det := by
  simp only [IsPosTchebychevSystemOn, discreteWronskian_apply]

/-- Characterization of `Real.IsPosTchebychevSystemOn`. -/
@[grind =]
theorem isPosTchebychevSystemOn_iff {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ} :
    IsPosTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) →
          0 < (Matrix.of fun j m ↦ φ m (t j)).det :=
  isPosTchebychevSystemOn_def φ s

/-- Characterization of `Real.IsPosTchebychevSystemOn` in terms of `Real.discreteWronskian`. -/
theorem isPosTchebychevSystemOn_iff_discreteWronskian_pos {M : ℕ} {φ : Fin M → ℝ → ℝ}
    {s : Set ℝ} :
    IsPosTchebychevSystemOn φ s ↔
      (∀ m, ContinuousOn (φ m) s) ∧
        ∀ t : Fin M → ℝ, StrictMono t → (∀ k, t k ∈ s) → 0 < discreteWronskian φ t :=
  Iff.rfl

/-- Strict positivity of `Real.discreteWronskian φ t` on strictly increasing tuples in `s` for a
positively oriented continuous `T`-system. -/
theorem IsPosTchebychevSystemOn.discreteWronskian_pos {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsPosTchebychevSystemOn φ s) {t : Fin M → ℝ} (ht : StrictMono t) (hts : ∀ k, t k ∈ s) :
    0 < discreteWronskian φ t :=
  hφ.2 t ht hts

/-- Every positively oriented continuous `T`-system on `s` is a continuous `T`-system on `s`. -/
theorem IsPosTchebychevSystemOn.isTchebychevSystemOn {M : ℕ} {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsPosTchebychevSystemOn φ s) : IsTchebychevSystemOn φ s :=
  ⟨hφ.1, isTSystemOn_iff_discreteWronskian_ne_zero.mpr fun t hts ht ↦ (hφ.2 t ht hts).ne'⟩

/-- Restriction of a continuous `T`-system on `s` to a subset `t ⊆ s`. -/
theorem IsTchebychevSystemOn.mono {M : ℕ} {φ : Fin M → ℝ → ℝ} {s t : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) (hts : t ⊆ s) : IsTchebychevSystemOn φ t :=
  ⟨fun m ↦ (hφ.1 m).mono hts, hφ.2.mono hts⟩

/-- Restriction of a positively oriented continuous `T`-system on `s` to a subset `t ⊆ s`. -/
theorem IsPosTchebychevSystemOn.mono {M : ℕ} {φ : Fin M → ℝ → ℝ} {s t : Set ℝ}
    (hφ : IsPosTchebychevSystemOn φ s) (hts : t ⊆ s) : IsPosTchebychevSystemOn φ t :=
  ⟨fun m ↦ (hφ.1 m).mono hts, fun u hu hut ↦ hφ.2 u hu fun k ↦ hts (hut k)⟩

private lemma discreteWronskian_update_neg {M : ℕ} [NeZero M] (φ : Fin M → ℝ → ℝ)
    (t : Fin M → ℝ) :
    discreteWronskian (Function.update φ 0 (-φ 0)) t = -discreteWronskian φ t := by
  classical
  let c : Fin M → ℝ := fun m ↦ if m = 0 then -1 else 1
  rw [show Function.update φ 0 (-φ 0) = fun m x ↦ c m * φ m x by
      ext m x; by_cases hm : m = 0 <;> simp [c, hm],
    discreteWronskian_mul_const, Finset.prod_eq_single 0
      (fun m _ hm ↦ by simp [c, hm]) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
  simp [c]

/-- Every continuous `T`-system on a convex set `s : Set ℝ` (with `M ≥ 1`) is either positively
oriented or becomes positively oriented upon negating `φ 0`. -/
theorem IsTchebychevSystemOn.isPosTchebychevSystemOn_or_update_neg
    {M : ℕ} [NeZero M] {φ : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hφ : IsTchebychevSystemOn φ s) (hs : Convex ℝ s) :
    IsPosTchebychevSystemOn φ s ∨ IsPosTchebychevSystemOn (Function.update φ 0 (-φ 0)) s := by
  have hcont_neg : ∀ m, ContinuousOn (Function.update φ 0 (-φ 0) m) s := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simpa using (hφ.1 0).neg
    · simpa [hm] using hφ.1 m
  obtain ⟨σ, hσ, hsign⟩ := discreteWronskian_constant_sign_of_continuous hs.isPreconnected hφ.1
    (isTSystemOn_iff_discreteWronskian_ne_zero.mp hφ.2)
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨hφ.1, fun t ht hts ↦ by simpa using hsign t hts ht⟩
  · exact Or.inr ⟨hcont_neg, fun t ht hts ↦ by
      rw [discreteWronskian_update_neg]; simpa using hsign t hts ht⟩

end Defs

/-! ### 2. Bridges to Haar Subspaces and ECT Systems -/

section Bridges

/-- Any tuple `φ` forming a continuous `T`-system on `Set.Icc a b` (`a < b`) is `ℝ`-linearly
independent on `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.linearIndependent {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b) :
    LinearIndependent ℝ (fun m (x : Set.Icc a b) ↦ φ m x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hc0
  obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.Ioo_infinite hab).exists_subset_card_eq M
  have hlt := (isTSystemOn_iff.mp hφ.2) c (fun h ↦ hc0 (congrFun h)) Z
    (hZ_sub.trans Set.Ioo_subset_Icc_self) fun x hx ↦ by
      simpa [smul_eq_mul] using congrFun hc ⟨x, Set.Ioo_subset_Icc_self (hZ_sub hx)⟩
  omega

/-- For `a < b`, the span of the restrictions of a continuous `T`-system `φ` on `Set.Icc a b` is
an `M`-dimensional Haar subspace of `C(Set.Icc a b, ℝ)`. -/
theorem IsTchebychevSystemOn.isHaarSubspace {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b) :
    ContinuousMap.IsHaarSubspace
      (Submodule.span ℝ (Set.range fun m ↦
        (⟨fun x : Set.Icc a b ↦ φ m x,
          continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ))))
      M := by
  set f : Fin M → C(Set.Icc a b, ℝ) := fun m ↦
    ⟨fun x : Set.Icc a b ↦ φ m x, continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : ∑ m : Fin M, c m • (fun x : Set.Icc a b ↦ φ m x) = 0 := funext fun x ↦ by
      have hx := DFunLike.congr_fun hc x
      simp only [f, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, zero_apply] at hx
      change (∑ m : Fin M, c m * φ m x.val) = 0 at hx
      simpa [smul_eq_mul] using hx
    exact Fintype.linearIndependent_iff.mp (hφ.linearIndependent hab) c hc'
  let bas : Module.Basis (Fin M) ℝ (Submodule.span ℝ (Set.range f)) := Module.Basis.span hli
  rw [ContinuousMap.isHaarSubspace_iff_det_haarMatrix_ne_zero bas]; intro x hx
  have hmat : ContinuousMap.haarMatrix (fun k ↦ (bas k : C(Set.Icc a b, ℝ))) x =
      discreteWronskianMatrix φ (fun j ↦ (x j : ℝ)) := by
    ext j k
    rw [ContinuousMap.haarMatrix_apply, discreteWronskianMatrix_apply]
    change (Module.Basis.span hli k : C(Set.Icc a b, ℝ)) (x j) = φ k (x j : ℝ)
    rw [Module.Basis.span_apply]; rfl
  rw [hmat, ← discreteWronskian_def]
  exact hφ.2.discreteWronskian_ne_zero_of_injective (fun j ↦ (x j).property)
    (Subtype.val_injective.comp hx)

/-- Every nonzero linear combination of a continuous `T`-system of order `M` on `Set.Icc a b`
(`a < b`) has strictly fewer than `M` zeros in `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.card_zeros_lt {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (_hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) {Z : Finset ℝ} (hZ : ↑Z ⊆ Set.Icc a b)
    (hzero : ∀ x ∈ Z, (∑ m, c m * φ m x) = 0) : Z.card < M :=
  (isTSystemOn_iff.mp hφ.2) c hc Z hZ hzero

/-- Every nonzero linear combination of a continuous `T`-system on `Set.Icc a b` (`a < b`) has
finitely many zeros in `Set.Icc a b`. -/
theorem IsTchebychevSystemOn.finite_zeros {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) : {x ∈ Set.Icc a b | (∑ m, c m * φ m x) = 0}.Finite := by
  by_contra hinf
  obtain ⟨Z, hZ_sub, _⟩ := (Set.Infinite.exists_subset_card_eq hinf M)
  have hlt := hφ.card_zeros_lt hab hc (fun x hx ↦ (hZ_sub hx).1) (fun x hx ↦ (hZ_sub hx).2)
  omega

private lemma det_updateRow_deriv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n)
    (g : Fin n → ℝ → ℝ) {x : ℝ} (hg : ∀ m, DifferentiableAt ℝ (g m) x) :
    HasDerivAt (fun t ↦ (A.updateRow r (fun m ↦ g m t)).det)
      ((A.updateRow r (fun m ↦ deriv (g m) x)).det) x := by
  classical
  have hdecomp : ∀ (s : Finset (Fin n)) (u : Fin n → ℝ),
      (A.updateRow r (∑ m ∈ s, u m • Pi.single m (1 : ℝ))).det =
        ∑ m ∈ s, u m * (A.updateRow r (Pi.single m 1)).det := by
    intro s u; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero r fun m ↦ by simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih]
  have hu_eq : ∀ u : Fin n → ℝ, u = ∑ m : Fin n, u m • Pi.single m (1 : ℝ) := fun u ↦ by
    ext k; simp [Pi.single_apply]
  have hfun : (fun t ↦ (A.updateRow r (fun m ↦ g m t)).det) =
      fun t ↦ ∑ m : Fin n, g m t * (A.updateRow r (Pi.single m 1)).det := funext fun t ↦ by
    conv_lhs => rw [hu_eq (fun m ↦ g m t), hdecomp Finset.univ (fun m ↦ g m t)]
  have hderiv_eq : (A.updateRow r (fun m ↦ deriv (g m) x)).det =
      ∑ m : Fin n, deriv (g m) x * (A.updateRow r (Pi.single m 1)).det := by
    conv_lhs => rw [hu_eq (fun m ↦ deriv (g m) x), hdecomp Finset.univ (fun m ↦ deriv (g m) x)]
  rw [hfun, hderiv_eq]; exact HasDerivAt.fun_sum fun m _ ↦ (hg m).hasDerivAt.mul_const _

private def finPredClamp {n : ℕ} (m : Fin (n + 2)) : Fin (n + 1) :=
  ⟨m.val - 1, Nat.lt_succ_iff.mpr (Nat.pred_le_pred (Nat.lt_succ_iff.mp m.isLt))⟩

private lemma ect_induction_step {n : ℕ}
    (ih : ∀ {w : Fin (n + 1) → ℝ → ℝ} {s : Set ℝ}, IsECTSystemOn w s → Convex ℝ s →
      ∀ r : Fin (n + 1) → ℝ, StrictMono r → (∀ k, r k ∈ s) →
        0 < (Matrix.of fun i m ↦ w m (r i)).det)
    {u : Fin (n + 2) → ℝ → ℝ} {s : Set ℝ} (hu : IsECTSystemOn u s) (hs : Convex ℝ s)
    (t : Fin (n + 2) → ℝ) (ht : StrictMono t) (hts : ∀ k, t k ∈ s) :
    0 < (Matrix.of fun j m ↦ u m (t j)).det := by
  have hu0_pos : ∀ x ∈ s, 0 < u 0 x := fun x hx ↦ by simpa using hu.2 1 (by omega) x hx
  let v : Fin (n + 2) → ℝ → ℝ := fun m x ↦ u m x / u 0 x
  let w : Fin (n + 1) → ℝ → ℝ := quotientDerivSystem u
  have hv_diff : ∀ m (x : ℝ), x ∈ s → DifferentiableAt ℝ (v m) x := fun m x hx ↦
    ((hu.1 m x hx).div (hu.1 0 x hx) (hu0_pos x hx).ne').differentiableAt
      (by exact_mod_cast (by omega : n + 2 - 1 ≠ 0))
  have hderiv_v0 : ∀ x ∈ s, deriv (v 0) x = 0 := fun x hx ↦ by
    have hev : v 0 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(hu.1 0 x hx).continuousAt.eventually_ne (hu0_pos x hx).ne'] with y hy
      simp [v, div_self hy]
    rw [hev.deriv_eq, deriv_const]
  let M_step : ℕ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun k ξ ↦
    Matrix.of fun (j m : Fin (n + 2)) ↦
      if j.val ≤ n + 1 - k then v m (t j)
      else if m = 0 then 0 else w (finPredClamp m) (ξ (finPredClamp j))
  have hstep : ∀ (d k : ℕ) (hk : k ≤ n + 1), n + 1 - k = d → ∀ ξ : Fin (n + 1) → ℝ,
      StrictMono (fun i : Fin k ↦ ξ ⟨n + 1 - k + i.val, by omega⟩) →
      (∀ hk_pos : 0 < k, t ⟨n + 1 - k, by omega⟩ < ξ ⟨n + 1 - k, by omega⟩) →
      (∀ i : Fin k, ξ ⟨n + 1 - k + i.val, by omega⟩ ∈ s) → 0 < (M_step k ξ).det := by
    intro d; induction d with
    | zero =>
      intro k hk hdk ξ hξ_mono _ hξ_mem
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hsub_eq : (M_step (n + 1) ξ).submatrix Fin.succ Fin.succ =
          Matrix.of fun (i m' : Fin (n + 1)) ↦ w m' (ξ i) := by
        ext i m'; simp [M_step, finPredClamp]
      have hv00 : M_step (n + 1) ξ 0 0 = 1 := by
        simp [M_step, v, div_self (hu0_pos (t 0) (hts 0)).ne']
      have hcol0 : ∀ i : Fin (n + 1), M_step (n + 1) ξ i.succ 0 = 0 := fun i ↦ by simp [M_step]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero (fun i _ ↦ by simp [hcol0 i]), add_zero, hv00]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]; rw [hsub_eq]
      exact ih hu.quotientDerivSystem hs ξ
        (fun i₁ i₂ hi ↦ by simpa using hξ_mono hi) (fun i ↦ by simpa using hξ_mem i)
    | succ d ih_d =>
      intro k hk hdk ξ hξ_mono hξ_gt hξ_mem
      have hk_lt : k < n + 1 := by omega
      have hr1 : (n - k) + 1 = n + 1 - k := by omega
      let j_row : Fin (n + 2) := ⟨(n - k) + 1, by omega⟩
      let j_prev : Fin (n + 2) := ⟨n - k, by omega⟩
      have ht_lt : t j_prev < t j_row := ht (by simp [j_prev, j_row])
      have hIcc_sub : Set.Icc (t j_prev) (t j_row) ⊆ s :=
        hs.ordConnected.out (hts j_prev) (hts j_row)
      let F : ℝ → ℝ := fun x ↦ ((M_step k ξ).updateRow j_row (fun m ↦ v m x)).det
      have hF_right : F (t j_row) = (M_step k ξ).det := by
        dsimp [F]; congr 1; ext j m
        by_cases hj : j = j_row
        · subst hj; simp [M_step, j_row, hr1]
        · simp [hj]
      have hF_left : F (t j_prev) = 0 := Matrix.det_zero_of_row_eq
        (show j_prev ≠ j_row by simp [Fin.ext_iff, j_prev, j_row]) (funext fun m ↦ by
          have hj_ne : j_prev ≠ j_row := by simp [Fin.ext_iff, j_prev, j_row]
          have hj_le : j_prev.val ≤ n + 1 - k := by simp [j_prev]; omega
          simp [hj_ne, M_step, hj_le])
      have hF_diff : ∀ x ∈ Set.Icc (t j_prev) (t j_row), DifferentiableAt ℝ F x := fun x hx ↦
        (det_updateRow_deriv_eq (M_step k ξ) j_row v
          fun m ↦ hv_diff m x (hIcc_sub hx)).differentiableAt
      obtain ⟨η, hη_oo, hη_slope⟩ := exists_deriv_eq_slope F ht_lt
        (fun x hx ↦ (hF_diff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hF_diff x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
      have hη_s : η ∈ s := hIcc_sub (Set.Ioo_subset_Icc_self hη_oo)
      have hderiv_F : deriv F η = ((M_step k ξ).updateRow j_row (fun m ↦ deriv (v m) η)).det :=
        (det_updateRow_deriv_eq (M_step k ξ) j_row v fun m ↦ hv_diff m η hη_s).deriv
      let ξ' : Fin (n + 1) → ℝ := Function.update ξ ⟨n - k, by omega⟩ η
      have hmat_eq : (M_step k ξ).updateRow j_row (fun m ↦ deriv (v m) η) = M_step (k + 1) ξ' := by
        ext j m; have hr_eq : n + 1 - (k + 1) = n - k := by omega
        by_cases hj : j = j_row
        · subst hj; have hnot_le : ¬ (j_row.val ≤ n - k) := by simp [j_row]
          simp only [Matrix.updateRow_self, M_step, Matrix.of_apply, hr_eq, hnot_le, ↓reduceIte]
          by_cases hm : m = 0
          · subst hm; simp [hderiv_v0 η hη_s]
          · simp only [hm, ↓reduceIte, ξ']
            have hidx : finPredClamp j_row = ⟨n - k, by omega⟩ := by ext; simp [finPredClamp, j_row]
            rw [hidx, Function.update_self]; obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hm; rfl
        · rw [Matrix.updateRow_ne hj]
          have hj_val : j.val ≠ (n - k) + 1 := fun h ↦ hj (Fin.ext h)
          by_cases hj_le : j.val ≤ n - k
          · have hj_le2 : j.val ≤ n + 1 - k := by omega
            simp [M_step, hr_eq, hj_le, hj_le2]
          · have hj_gt2 : ¬ (j.val ≤ n + 1 - k) := by omega
            simp only [M_step, Matrix.of_apply, hr_eq, hj_le, hj_gt2, ↓reduceIte]
            by_cases hm : m = 0
            · simp [hm]
            · simp only [hm, ↓reduceIte, ξ']
              have hidx_ne : finPredClamp j ≠ ⟨n - k, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp [finPredClamp] at this; omega
              rw [Function.update_of_ne hidx_ne]
      have hF_eq : (M_step k ξ).det = (t j_row - t j_prev) * (M_step (k + 1) ξ').det := by
        rw [← hF_right, ← hmat_eq, ← hderiv_F, hη_slope, hF_left, sub_zero,
          mul_div_cancel₀ _ (sub_pos.mpr ht_lt).ne']
      have hidx0 : ∀ (h : n + 1 - (k + 1) + 0 < n + 1),
          (⟨n + 1 - (k + 1) + 0, h⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ := fun _ ↦ Fin.ext (by simp)
      have hidxS : ∀ (m : ℕ) (hm : m < k) (h : n + 1 - (k + 1) + (m + 1) < n + 1),
          (⟨n + 1 - (k + 1) + (m + 1), h⟩ : Fin (n + 1)) = ⟨n + 1 - k + m, by omega⟩ :=
        fun m hm _ ↦ Fin.ext (by simp; omega)
      have hneS : ∀ (m : ℕ) (hm : m < k),
          (⟨n + 1 - k + m, by omega⟩ : Fin (n + 1)) ≠ ⟨n - k, by omega⟩ :=
        fun m hm h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [hF_eq]
      refine mul_pos (sub_pos.mpr ht_lt) (ih_d (k + 1) (by omega) (by omega) ξ' ?_ ?_ ?_)
      · intro i₁ i₂ hi
        rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨i₁', rfl⟩
        · obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hi)
          have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact i₂'.elim0
          dsimp only; simp only [Fin.val_zero, Fin.val_succ]; rw [hidx0, hidxS i₂'.val i₂'.isLt]
          simp only [ξ', Function.update_self, Function.update_of_ne (hneS i₂'.val i₂'.isLt)]
          have hle_ξ :
              ξ ⟨n + 1 - k, by omega⟩ ≤ ξ ⟨n + 1 - k + i₂'.val, by have := i₂'.isLt; omega⟩ :=
            hξ_mono.monotone
              (show (⟨0, hk_pos⟩ : Fin k) ≤ i₂' from Fin.mk_le_mk.mpr (Nat.zero_le _))
          have hj_eq : j_row = ⟨n + 1 - k, by omega⟩ := Fin.ext hr1
          exact (hj_eq ▸ hη_oo.2).trans ((hξ_gt hk_pos).trans_le hle_ξ)
        · obtain ⟨i₂', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hi)
          dsimp only; simp only [Fin.val_succ]; rw [hidxS i₁'.val i₁'.isLt, hidxS i₂'.val i₂'.isLt]
          simp only [ξ', Function.update_of_ne (hneS i₁'.val i₁'.isLt),
            Function.update_of_ne (hneS i₂'.val i₂'.isLt)]
          exact hξ_mono (Fin.succ_lt_succ_iff.mp hi)
      · intro _
        have hlt_sub : n + 1 - (k + 1) < n + 1 := Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos k)
        have hidx : (⟨n + 1 - (k + 1), hlt_sub⟩ : Fin (n + 1)) = ⟨n - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj_eq : j_prev = ⟨n + 1 - (k + 1), by have := j_prev.isLt; omega⟩ :=
          Fin.ext (by dsimp [j_prev]; omega)
        rw [hidx]; simp only [ξ', Function.update_self]; exact hj_eq ▸ hη_oo.1
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp only [Fin.val_zero]; rw [hidx0]; simp [ξ', hη_s]
        · simp only [Fin.val_succ]; rw [hidxS i'.val i'.isLt]
          simp only [ξ', Function.update_of_ne (hneS i'.val i'.isLt)]; exact hξ_mem i'
  have hM0 := hstep (n + 1) 0 (Nat.zero_le _) (Nat.sub_zero _) (fun i ↦ t i.succ)
    (fun i _ ↦ i.elim0) (fun h ↦ (lt_irrefl 0 h).elim) (fun i ↦ i.elim0)
  have hA_eq : (Matrix.of fun j m ↦ u m (t j)) =
      Matrix.of fun j m ↦ u 0 (t j) * M_step 0 (fun i ↦ t i.succ) j m := by
    ext j m; have hne := (hu0_pos (t j) (hts j)).ne'
    simp [M_step, show j.val ≤ n + 1 by omega, v, mul_div_cancel₀ _ hne]
  rw [hA_eq, Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos fun j _ ↦ hu0_pos (t j) (hts j)) hM0

/-- Every Extended Complete Chebyshev (ECT) system on a convex set `s : Set ℝ` is a positively
oriented continuous `T`-system on `s`. -/
theorem IsECTSystemOn.isPosTchebychevSystemOn {M : ℕ} {u : Fin M → ℝ → ℝ} {s : Set ℝ}
    (hu : IsECTSystemOn u s) (hs : Convex ℝ s) : IsPosTchebychevSystemOn u s := by
  refine ⟨fun m x hx ↦ (hu.1 m x hx).continuousAt.continuousWithinAt, ?_⟩
  induction M generalizing s with
  | zero => intro t _ _; simp
  | succ n ih =>
    rcases n with _ | m
    · intro t _ hts; rw [discreteWronskian_one]; simpa using hu.2 1 le_rfl (t 0) (hts 0)
    · intro t ht hts
      rw [discreteWronskian_apply]
      exact ect_induction_step (fun hu' hs' r hr hrs ↦ by
        simpa [discreteWronskian_apply] using ih hu' hs' r hr hrs) hu hs t ht hts

end Bridges

end Real

namespace ContinuousMap

/-- For `a < b`, a subspace `V : Submodule ℝ C(Set.Icc a b, ℝ)` is an `M`-dimensional Haar
subspace if and only if it is spanned by the restrictions of a continuous `T`-system on
`Set.Icc a b`. -/
theorem isHaarSubspace_iff_exists_isTchebychevSystemOn {a b : ℝ} (hab : a < b)
    (V : Submodule ℝ C(Set.Icc a b, ℝ)) (M : ℕ) :
    IsHaarSubspace V M ↔
      ∃ (φ : Fin M → ℝ → ℝ) (hφ : Real.IsTchebychevSystemOn φ (Set.Icc a b)),
        V = Submodule.span ℝ (Set.range fun m ↦
          (⟨fun x : Set.Icc a b ↦ φ m x,
            continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ))) := by
  constructor
  · rintro ⟨⟨e⟩, hHaar⟩
    let bas : Module.Basis (Fin M) ℝ V := Module.Basis.ofEquivFun e
    let clamp : ℝ → Set.Icc a b := fun x ↦
      ⟨max a (min x b), ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    have hclamp_eq : ∀ x : Set.Icc a b, clamp x.val = x := fun x ↦ by
      ext; simp [clamp, min_eq_left x.property.2, max_eq_right x.property.1]
    let φ : Fin M → ℝ → ℝ := fun m x ↦ (bas m : C(Set.Icc a b, ℝ)) (clamp x)
    have hφ_cont : ∀ m, ContinuousOn (φ m) (Set.Icc a b) := fun m ↦
      ((bas m : C(Set.Icc a b, ℝ)).continuous.comp hclamp_cont).continuousOn
    have hφ : Real.IsTchebychevSystemOn φ (Set.Icc a b) := by
      refine ⟨hφ_cont, Real.isTSystemOn_iff_discreteWronskian_ne_zero.mpr fun t hts ht ↦ ?_⟩
      let x : Fin M → Set.Icc a b := fun j ↦ ⟨t j, hts j⟩
      have hx : Function.Injective x := fun j k hjk ↦ ht.injective (congrArg Subtype.val hjk)
      have hdet := (isHaarSubspace_iff_det_haarMatrix_ne_zero bas).mp ⟨⟨e⟩, hHaar⟩ x hx
      rw [Real.discreteWronskian_def]
      convert hdet using 2; ext j m
      simp [Real.discreteWronskianMatrix_apply, φ, hclamp_eq ⟨t j, hts j⟩, x]
    refine ⟨φ, hφ, ?_⟩
    have hsub_eq : (fun m ↦ (bas m : C(Set.Icc a b, ℝ))) = fun m ↦
        (⟨fun x : Set.Icc a b ↦ φ m x,
          continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩ : C(Set.Icc a b, ℝ)) := by
      ext m x; exact (congrArg (bas m : C(Set.Icc a b, ℝ)) (hclamp_eq x)).symm
    rw [← hsub_eq]
    have hmap := congrArg (Submodule.map V.subtype) bas.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap; exact hmap.symm
  · rintro ⟨φ, hφ, rfl⟩; exact hφ.isHaarSubspace hab

end ContinuousMap

namespace Real

/-! ### 3. Concrete Positive Tchebychev System Witnesses -/

section Witnesses

/-- For every `M : ℕ` and `s : Set ℝ`, the monomial tuple `fun m x ↦ x ^ (m : ℕ)` is a
positively oriented continuous `T`-system on `s`. -/
theorem isPosTchebychevSystemOn_monomial (M : ℕ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun (m : Fin M) (x : ℝ) ↦ x ^ (m : ℕ)) s :=
  ((isECTSystemOn_monomial M).isPosTchebychevSystemOn convex_univ).mono (Set.subset_univ s)

/-- For every strictly increasing frequency tuple `μ : Fin M → ℝ` and every `s : Set ℝ`, the
exponential tuple `fun m x ↦ Real.exp (μ m * x)` is a positively oriented continuous
`T`-system on `s`. -/
theorem isPosTchebychevSystemOn_exp {M : ℕ} {μ : Fin M → ℝ} (hμ : StrictMono μ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun m x ↦ Real.exp (μ m * x)) s :=
  ((isECTSystemOn_exp hμ Set.univ).isPosTchebychevSystemOn convex_univ).mono (Set.subset_univ s)

/-- For every width parameter `c > 0`, strictly increasing center tuple `μ : Fin M → ℝ`, and
`s : Set ℝ`, the shifted Gaussian tuple `fun m x ↦ Real.exp (-c * (x - μ m) ^ 2)` is a
positively oriented continuous `T`-system on `s`. -/
theorem isPosTchebychevSystemOn_gaussian {M : ℕ} {c : ℝ} (hc : 0 < c)
    {μ : Fin M → ℝ} (hμ : StrictMono μ) (s : Set ℝ) :
    IsPosTchebychevSystemOn (fun m x ↦ Real.exp (-c * (x - μ m) ^ 2)) s := by
  refine ⟨fun m ↦ (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn,
    fun t ht _ ↦ ?_⟩
  have hfun : (fun m x ↦ Real.exp (-c * (x - μ m) ^ 2)) =
      fun m x ↦ Real.exp (-c * x ^ 2) *
        (Real.exp (-c * (μ m) ^ 2) * Real.exp ((2 * c * μ m) * x)) := by
    ext m x; simp only [← Real.exp_add]; congr 1; ring
  rw [hfun, discreteWronskian_mul_weight, discreteWronskian_mul_const]
  have hμ_scaled : StrictMono (fun m ↦ 2 * c * μ m) := fun i j hij ↦
    mul_lt_mul_of_pos_left (hμ hij) (by positivity)
  exact mul_pos (Finset.prod_pos fun j _ ↦ Real.exp_pos _)
    (mul_pos (Finset.prod_pos fun m _ ↦ Real.exp_pos _)
      ((isPosTchebychevSystemOn_exp hμ_scaled Set.univ).2 t ht (fun _ ↦ Set.mem_univ _)))

end Witnesses

end Real
