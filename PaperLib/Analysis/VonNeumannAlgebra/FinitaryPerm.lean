/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.PropertyGamma
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Finite

/-!
# Finitely Supported Permutations and the AFD Group Factor $L(S_\infty)$

This module specializes the finitary symmetric subgroup `Equiv.Perm.finitary ℕ` to
`FinitaryPerm` ($S_\infty$), proves that $S_\infty$ is countable, infinite, discrete amenable (as a
directed union of finite symmetric subgroups $S_k$), and has infinite conjugacy classes (ICC), and
deduces directly that the group von Neumann algebra $L(S_\infty)$ is an injective, approximately
finite-dimensional (`IsAFD`, proved directly from the finite group algebras $\mathbb{C}[S_k]$ under
standard Lean axioms) concrete Type $\mathrm{II}_1$ factor with faithful tracial vector state
$\tau_{S_\infty}$.

## Main declarations

* `Equiv.Perm.FinitaryPerm`, `Equiv.Perm.finitaryPermLevel`,
  `Equiv.Perm.countable_finitaryPerm`, `Equiv.Perm.infinite_finitaryPerm`,
  `Equiv.Perm.amenable_finitaryPerm`, `Equiv.Perm.icc_finitaryPerm`: countable infinite amenable
  ICC structure of $S_\infty$.
* `VonNeumannAlgebra.finitaryPermVNA`, `VonNeumannAlgebra.finitaryPermTrace`,
  `VonNeumannAlgebra.isAFD_finitaryPermVNA`,
  `VonNeumannAlgebra.isInjective_finitaryPermVNA`,
  `VonNeumannAlgebra.isTypeII1Factor_finitaryPermVNA`: explicit separable injective AFD
  Type $\mathrm{II}_1$ factor $L(S_\infty)$ with faithful tracial state.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace

namespace Equiv.Perm

/-- The group $S_\infty$ of finitely supported permutations of $\mathbb{N}$. -/
abbrev FinitaryPerm : Type := finitary ℕ

/-- Every element of `FinitaryPerm` fixes all natural numbers from some threshold `N` onward. -/
lemma exists_bound_of_mem_finitaryPerm (σ : FinitaryPerm) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → σ.val n = n :=
  TauCeti.eventually_eq_self_of_finite_compl_fixedBy (mem_finitary.mp σ.property)

/-- The finite symmetric subgroup $S_k \le S_\infty$ of permutations fixing all `n ≥ k`. -/
def finitaryPermLevel (k : ℕ) : Subgroup FinitaryPerm where
  carrier := {σ : FinitaryPerm | ∀ n : ℕ, k ≤ n → σ.val n = n}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ n hn := by
    change σ.val (τ.val n) = n
    rw [hτ n hn, hσ n hn]
  inv_mem' {σ} hσ n hn := by
    change σ.val⁻¹ n = n
    exact σ.val.symm_apply_eq.mpr (hσ n hn).symm

/-- Definitional unfolding of `Equiv.Perm.finitaryPermLevel`. -/
lemma finitaryPermLevel_def (k : ℕ) :
    (finitaryPermLevel k : Set FinitaryPerm) =
      {σ : FinitaryPerm | ∀ n : ℕ, k ≤ n → σ.val n = n} := rfl

/-- Membership characterization for `Equiv.Perm.finitaryPermLevel`. -/
@[simp, grind =]
lemma mem_finitaryPermLevel_iff {k : ℕ} {σ : FinitaryPerm} :
    σ ∈ finitaryPermLevel k ↔ ∀ n : ℕ, k ≤ n → σ.val n = n := Iff.rfl

/-- The level subgroups `finitaryPermLevel k` are monotone in `k`. -/
lemma monotone_finitaryPermLevel : Monotone finitaryPermLevel := by
  intro k m hkm σ hσ n hn
  exact hσ n (hkm.trans hn)

/-- The level subgroups `finitaryPermLevel k` exhaust `FinitaryPerm`. -/
lemma iSup_finitaryPermLevel_eq_top : ⨆ k : ℕ, finitaryPermLevel k = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  obtain ⟨N, hN⟩ := exists_bound_of_mem_finitaryPerm σ
  exact Subgroup.mem_iSup_of_mem N (mem_finitaryPermLevel_iff.mpr hN)

/-- Each level subgroup `finitaryPermLevel k` is finite (bounded by `Fin k → Fin k`). -/
instance instFiniteFinitaryPermLevel (k : ℕ) : Finite (finitaryPermLevel k) := by
  let emb : finitaryPermLevel k → (Fin k → Fin k) := fun σ i ↦
    ⟨σ.val.val i.val, by
      by_contra hlt
      have hge : k ≤ σ.val.val i.val := Nat.le_of_not_lt hlt
      have hfix : σ.val.val (σ.val.val i.val) = σ.val.val i.val := σ.property _ hge
      have hi : σ.val.val i.val = i.val := σ.val.val.injective hfix
      omega⟩
  refine Finite.of_injective emb fun σ τ h ↦ ?_
  apply Subtype.ext; apply Subtype.ext; ext n
  by_cases hn : n < k
  · exact congrArg Fin.val (congrFun h ⟨n, hn⟩)
  · have hge : k ≤ n := Nat.le_of_not_lt hn
    exact (σ.property n hge).trans (τ.property n hge).symm

/-- The finitary permutation group $S_\infty$ is countable. -/
theorem countable_finitaryPerm : Countable FinitaryPerm := inferInstance

private lemma swap_mem_finitary (a b : ℕ) : Equiv.swap a b ∈ finitary ℕ := by
  rw [mem_finitary]
  refine (Set.finite_singleton a |>.insert b).subset fun k hk ↦ ?_
  have hne : Equiv.swap a b k ≠ k := by
    simpa [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hk
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hne (Equiv.swap_apply_of_ne_of_ne hnot.2 hnot.1)

/-- The finitary permutation group $S_\infty$ is infinite. -/
theorem infinite_finitaryPerm : Infinite FinitaryPerm := by
  let f : ℕ → FinitaryPerm := fun n ↦ ⟨Equiv.swap 0 (n + 1), swap_mem_finitary 0 (n + 1)⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hval := congrArg (fun σ : FinitaryPerm ↦ σ.val 0) hmn
  dsimp [f] at hval
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at hval
  omega

/-- Under every group topology, the finitary permutation group $S_\infty$ is amenable. -/
theorem amenable_finitaryPerm {t : TopologicalSpace FinitaryPerm}
    [let _ := t; IsTopologicalGroup FinitaryPerm] :
    let _ := t; TauCeti.Amenable FinitaryPerm := by
  let _ := t
  exact TauCeti.Amenable.of_directed_of_iSup_eq_top
    monotone_finitaryPermLevel.directed_le iSup_finitaryPermLevel_eq_top

/-- Every nontrivial element of $S_\infty$ has an infinite conjugacy class (ICC). -/
theorem icc_finitaryPerm (σ : FinitaryPerm) (hσ : σ ≠ 1) :
    Set.Infinite {τ * σ * τ⁻¹ | τ : FinitaryPerm} := by
  have hne_pt : ∃ a : ℕ, σ.val a ≠ a := by
    by_contra hall; push Not at hall
    exact hσ (Subtype.ext (Equiv.ext hall))
  obtain ⟨a, ha⟩ := hne_pt
  obtain ⟨N, hN⟩ := exists_bound_of_mem_finitaryPerm σ
  let M : ℕ := max N (max (a + 1) (σ.val a + 1))
  let conj : ℕ → FinitaryPerm := fun k ↦
    let τ : FinitaryPerm := ⟨Equiv.swap (σ.val a) (M + k), swap_mem_finitary (σ.val a) (M + k)⟩
    τ * σ * τ⁻¹
  have hconj_at : ∀ k : ℕ, (conj k).val a = M + k := fun k ↦ by
    have hM_ne_a : M + k ≠ a := by omega
    change (Equiv.swap (σ.val a) (M + k)) (σ.val ((Equiv.swap (σ.val a) (M + k)).symm a)) = M + k
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne ha.symm hM_ne_a.symm,
      Equiv.swap_apply_left]
  have hinj : Function.Injective conj := fun k₁ k₂ hk ↦ by
    have hval := congrArg (fun g : FinitaryPerm ↦ g.val a) hk
    rw [hconj_at k₁, hconj_at k₂] at hval
    omega
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩)

end Equiv.Perm

namespace VonNeumannAlgebra

open Equiv.Perm

/-- The group von Neumann algebra $L(S_\infty)$ acting on $\ell^2(S_\infty)$. -/
noncomputable def finitaryPermVNA : VonNeumannAlgebra (lp (fun _ : FinitaryPerm ↦ ℂ) 2) :=
  groupVonNeumannAlgebra FinitaryPerm

/-- Definitional unfolding of `VonNeumannAlgebra.finitaryPermVNA`. -/
lemma finitaryPermVNA_def :
    finitaryPermVNA = groupVonNeumannAlgebra FinitaryPerm := rfl

/-- The canonical faithful normal tracial vector state $\tau_{S_\infty}$ on $L(S_\infty)$. -/
noncomputable def finitaryPermTrace : finitaryPermVNA →ₚ[ℂ] ℂ :=
  groupTrace FinitaryPerm

/-- Definitional unfolding of `VonNeumannAlgebra.finitaryPermTrace`. -/
lemma finitaryPermTrace_def :
    finitaryPermTrace = groupTrace FinitaryPerm := rfl

/-- Evaluation formula $\tau_{S_\infty}(x) = \langle \delta_1, x\delta_1 \rangle$. -/
lemma finitaryPermTrace_apply (x : finitaryPermVNA) :
    finitaryPermTrace x =
        ⟪groupDelta (1 : FinitaryPerm), x.val (groupDelta (1 : FinitaryPerm))⟫_ℂ :=
  rfl

/-- `finitaryPermTrace` is a tracial state on $L(S_\infty)$. -/
theorem isTracialState_finitaryPermTrace : finitaryPermTrace.IsTracialState :=
  isTracialState_groupTrace FinitaryPerm

/-- `finitaryPermTrace` is faithful on $L(S_\infty)$. -/
theorem isFaithful_finitaryPermTrace : finitaryPermTrace.IsFaithful :=
  isFaithful_groupTrace FinitaryPerm

/-- The group von Neumann algebra $L(S_\infty)$ is approximately finite-dimensional (`IsAFD`) via
the increasing finite group algebras $\mathbb{C}[S_k]$, proved under standard Lean axioms. -/
theorem isAFD_finitaryPermVNA : finitaryPermVNA.IsAFD := by
  let H := lp (fun _ : FinitaryPerm ↦ ℂ) 2
  let S : ℕ → Set (H →L[ℂ] H) := fun k ↦
    (fun σ : finitaryPermLevel k ↦ leftRegularCLM FinitaryPerm σ.val) '' Set.univ
  let F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H) := fun k ↦
    { carrier := (Submodule.span ℂ (S k) : Set (H →L[ℂ] H))
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      one_mem' := by
        refine Submodule.subset_span ⟨1, Set.mem_univ _, ?_⟩
        exact leftRegularCLM_one FinitaryPerm
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ x * b ∈ Submodule.span ℂ (S k))
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact SMulMemClass.smul_mem c hx) ha
        intro x hx
        refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ Submodule.span ℂ (S k))
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
          (fun c _ _ hy ↦ by rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy) hb
        intro y hy
        obtain ⟨σ, _, rfl⟩ := hx
        obtain ⟨τ, _, rfl⟩ := hy
        rw [← leftRegularCLM_mul]
        exact Submodule.subset_span ⟨σ * τ, Set.mem_univ _, rfl⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        refine SMulMemClass.smul_mem c (Submodule.subset_span ⟨1, Set.mem_univ _, ?_⟩)
        exact leftRegularCLM_one FinitaryPerm
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ star x ∈ Submodule.span ℂ (S k))
          ?_ (by rw [star_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ by
            rw [ContinuousLinearMap.star_eq_adjoint, map_add, ← ContinuousLinearMap.star_eq_adjoint,
              ← ContinuousLinearMap.star_eq_adjoint]
            exact add_mem h₁ h₂)
          (fun c _ _ hx ↦ by
            rw [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
              ← ContinuousLinearMap.star_eq_adjoint]
            exact SMulMemClass.smul_mem _ hx) ha
        rintro x ⟨σ, _, rfl⟩
        rw [star_leftRegularCLM]
        exact Submodule.subset_span ⟨σ⁻¹, Set.mem_univ _, rfl⟩ }
  refine ⟨F, fun k m hkm ↦ Submodule.span_mono ?_, fun k ↦ ?_, ?_⟩
  · rintro _ ⟨σ, _, rfl⟩
    exact ⟨⟨σ.val, monotone_finitaryPermLevel hkm σ.property⟩, Set.mem_univ _, rfl⟩
  · have hfinS : (S k).Finite :=
      (Set.finite_univ : (Set.univ : Set (finitaryPermLevel k)).Finite).image _
    exact FiniteDimensional.span_of_finite ℂ hfinS
  · apply le_antisymm
    · rw [adjoin_le_iff]
      rintro T hT
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
      have hSk_le :
          S k ≤ (finitaryPermVNA.toStarSubalgebra.toSubmodule : Submodule ℂ (H →L[ℂ] H)) := by
        rintro _ ⟨σ, _, rfl⟩
        exact leftRegularCLM_mem_groupVonNeumannAlgebra σ.val
      exact Submodule.span_le.mpr hSk_le hk
    · rw [finitaryPermVNA_def, groupVonNeumannAlgebra_def, adjoin_le_iff]
      rintro _ ⟨σ, rfl⟩
      obtain ⟨k, hk⟩ := exists_bound_of_mem_finitaryPerm σ
      exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨k, Submodule.subset_span
        ⟨⟨σ, mem_finitaryPermLevel_iff.mpr hk⟩, Set.mem_univ _, rfl⟩⟩)

/-- The group von Neumann algebra $L(S_\infty)$ is injective. -/
theorem isInjective_finitaryPermVNA : finitaryPermVNA.IsInjective := by
  let _ : TopologicalSpace FinitaryPerm := ⊥
  have _ : DiscreteTopology FinitaryPerm := ⟨rfl⟩
  have _ : IsTopologicalGroup FinitaryPerm := ⟨⟩
  have _ : TauCeti.Amenable FinitaryPerm := amenable_finitaryPerm
  exact isInjective_groupVonNeumannAlgebra_of_amenable

/-- The group von Neumann algebra $(L(S_\infty), D_{S_\infty})$ is a concrete
Type $\mathrm{II}_1$ factor. -/
theorem isTypeII1Factor_finitaryPermVNA :
    StarProjection.IsTypeII1Factor finitaryPermVNA
      (fun x ↦ ENNReal.ofReal (finitaryPermTrace x).re) := by
  have _ : Infinite FinitaryPerm := infinite_finitaryPerm
  exact isTypeII1Factor_groupVonNeumannAlgebra_of_icc icc_finitaryPerm

end VonNeumannAlgebra
