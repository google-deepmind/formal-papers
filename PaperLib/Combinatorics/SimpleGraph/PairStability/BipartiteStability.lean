/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.SigmaAut

/-!
# Bipartite Double Cover Decomposition, Odd Cycles, and Asymmetric Witness

This module characterizes the canonical double cover and stability of bipartite graphs, proves the
complete stability dichotomy for cycle graphs `cycleGraph m` (`3 ≤ m`), and constructs an explicit
`18`-vertex `3`-regular connected twin-free bipartite asymmetric graph
`SimpleGraph.bipartite18Asymmetric` witnessing the failure of non-bipartite / diagonal rigidity
when the left factor is bipartite and stable.

## Main declarations

* `SimpleGraph.bipartiteDoubleCoverIsoSumSelf`,
  `SimpleGraph.bipartiteDoubleCoverIsoSumSelf_inl`,
  `SimpleGraph.bipartiteDoubleCoverIsoSumSelf_inr`,
  `SimpleGraph.bipartiteDoubleCoverIsoSumSelf_symm_inl`,
  `SimpleGraph.bipartiteDoubleCoverIsoSumSelf_symm_inr`:
  canonical isomorphism `G.bipartiteDoubleCover ≃g G ⊕g G` induced by a `Bool`-coloring of a
  bipartite graph `G`.
* `SimpleGraph.subsingleton_aut_of_isStable_of_isBipartite`,
  `SimpleGraph.isStable_iff_subsingleton_aut_of_isBipartite`:
  a connected bipartite graph `G` is stable if and only if `Aut(G)` is trivial.
* `SimpleGraph.not_isStable_cycleGraph_even`, `SimpleGraph.isStable_cycleGraph_odd`,
  `SimpleGraph.isStable_cycleGraph_iff`:
  for `3 ≤ m`, `cycleGraph m` is stable if and only if `m` is odd.
* `SimpleGraph.bipartite18RightTriple`, `SimpleGraph.bipartite18AdjBool`,
  `SimpleGraph.bipartite18Asymmetric`, `SimpleGraph.bipartite18Asymmetric_adj_iff`,
  `SimpleGraph.bipartite18Asymmetric_isBipartite`,
  `SimpleGraph.bipartite18Asymmetric_isRegularOfDegree`,
  `SimpleGraph.bipartite18Asymmetric_connected`,
  `SimpleGraph.bipartite18Asymmetric_isTwinFree`,
  `SimpleGraph.bipartite18Asymmetric_subsingleton_aut`,
  `SimpleGraph.bipartite18Asymmetric_isStable`:
  `18`-vertex connected `3`-regular twin-free asymmetric bipartite graph, which is therefore stable.
* `SimpleGraph.exists_nontrivial_unstable_bipartite_stable_pair`:
  concrete witness `(bipartite18Asymmetric, fin12Circulant)` certifying a nontrivially unstable
  coprime regular pair whose left factor is bipartite and stable while its right factor is
  vertex-transitive and non-bipartite and every `fin12Circulant`-automorphism is diagonal.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Bipartite Double Cover Decomposition and Stability Criterion -/

section BipartiteStability

variable {V : Type*} {G : SimpleGraph V}

/-- Canonical isomorphism `G.bipartiteDoubleCover ≃g G ⊕g G` induced by a `2`-coloring
`c : G.Coloring Bool`. -/
def bipartiteDoubleCoverIsoSumSelf (G : SimpleGraph V) (c : G.Coloring Bool) :
    G.bipartiteDoubleCover ≃g G ⊕g G where
  toFun
    | .inl v => if c v then .inl v else .inr v
    | .inr v => if c v then .inr v else .inl v
  invFun
    | .inl v => if c v then .inl v else .inr v
    | .inr v => if c v then .inr v else .inl v
  left_inv x := by rcases x with v | v <;> cases h : c v <;> simp [h]
  right_inv x := by rcases x with v | v <;> cases h : c v <;> simp [h]
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> cases hu : c u <;> cases hv : c v <;>
      simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceIte, Bool.false_eq_true, sum_adj]
    all_goals first
      | exact Iff.rfl
      | exact ⟨fun h ↦ absurd (hu.trans hv.symm) (c.valid h), False.elim⟩
      | exact ⟨False.elim, fun h ↦ absurd (hu.trans hv.symm) (c.valid h)⟩

@[simp, grind =]
theorem bipartiteDoubleCoverIsoSumSelf_inl (G : SimpleGraph V) (c : G.Coloring Bool) (v : V) :
    G.bipartiteDoubleCoverIsoSumSelf c (.inl v) = if c v then .inl v else .inr v := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoSumSelf_inr (G : SimpleGraph V) (c : G.Coloring Bool) (v : V) :
    G.bipartiteDoubleCoverIsoSumSelf c (.inr v) = if c v then .inr v else .inl v := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoSumSelf_symm_inl (G : SimpleGraph V) (c : G.Coloring Bool) (v : V) :
    (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inl v) = if c v then .inl v else .inr v := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoSumSelf_symm_inr (G : SimpleGraph V) (c : G.Coloring Bool) (v : V) :
    (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inr v) = if c v then .inr v else .inl v := rfl

/-- Any stable bipartite graph has a trivial automorphism group (`Subsingleton (G ≃g G)`). -/
theorem subsingleton_aut_of_isStable_of_isBipartite (hbip : G.IsBipartite) (hstab : G.IsStable) :
    Subsingleton (G ≃g G) := by
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  let φ : G ≃g G := φ₁⁻¹ * φ₂
  suffices h1 : φ = 1 from by rw [← mul_one φ₁, ← h1, mul_inv_cancel_left]
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : V, φ x ≠ x := by
    by_contra hall
    push Not at hall
    exact hne (RelIso.ext hall)
  obtain ⟨c'⟩ := hbip
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c'
  let e := G.bipartiteDoubleCoverIsoSumSelf c
  let ψ : G ⊕g G ≃g G ⊕g G :=
    { toEquiv := Equiv.sumCongr (Equiv.refl V) φ.toEquiv
      map_rel_iff' := by rintro (u | u) (v | v) <;> simp [φ.map_rel_iff] }
  let σ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover := (e.trans ψ).trans e.symm
  obtain ⟨α, hα | hα⟩ := (G.mem_canonicalDoubleCoverAut_iff σ).mp ((isStable_iff.mp hstab) σ)
  · cases hcx : c x
    · have h1 := congrArg (Sum.elim id id) (DFunLike.congr_fun hα (.inr x))
      have h2 := congrArg (Sum.elim id id) (DFunLike.congr_fun hα (.inl x))
      have hl : σ (.inr x) = .inr x := by
        change e.symm (ψ (e (.inr x))) = .inr x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inr, hcx, Bool.false_eq_true, ↓reduceIte]
        change (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inl x) = .inr x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcx, Bool.false_eq_true, ↓reduceIte]
      have hr : Sum.elim id id (σ (.inl x)) = φ x := by
        change Sum.elim id id (e.symm (ψ (e (.inl x)))) = φ x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inl, hcx, Bool.false_eq_true, ↓reduceIte]
        change Sum.elim id id ((G.bipartiteDoubleCoverIsoSumSelf c).symm (.inr (φ x))) = φ x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inr]
        split_ifs <;> rfl
      have hα1 : Sum.elim id id (G.autToBipartiteDoubleCover α (.inr x)) = α x := rfl
      have hα2 : Sum.elim id id (G.autToBipartiteDoubleCover α (.inl x)) = α x := rfl
      have heq1 : x = α x := by
        have h1' : Sum.elim id id (σ (.inr x)) =
            Sum.elim id id (G.autToBipartiteDoubleCover α (.inr x)) := h1
        rw [hl, hα1] at h1'
        exact h1'
      have heq2 : φ x = α x := by
        rw [hr, hα2] at h2
        exact h2
      exact hx (heq2.trans heq1.symm)
    · have h1 := congrArg (Sum.elim id id) (DFunLike.congr_fun hα (.inl x))
      have h2 := congrArg (Sum.elim id id) (DFunLike.congr_fun hα (.inr x))
      have hl : σ (.inl x) = .inl x := by
        change e.symm (ψ (e (.inl x))) = .inl x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inl, hcx, ↓reduceIte]
        change (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inl x) = .inl x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcx, ↓reduceIte]
      have hr : Sum.elim id id (σ (.inr x)) = φ x := by
        change Sum.elim id id (e.symm (ψ (e (.inr x)))) = φ x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inr, hcx, ↓reduceIte]
        change Sum.elim id id ((G.bipartiteDoubleCoverIsoSumSelf c).symm (.inr (φ x))) = φ x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inr]
        split_ifs <;> rfl
      have hα1 : Sum.elim id id (G.autToBipartiteDoubleCover α (.inl x)) = α x := rfl
      have hα2 : Sum.elim id id (G.autToBipartiteDoubleCover α (.inr x)) = α x := rfl
      have heq1 : x = α x := by
        have h1' : Sum.elim id id (σ (.inl x)) =
            Sum.elim id id (G.autToBipartiteDoubleCover α (.inl x)) := h1
        rw [hl, hα1] at h1'
        exact h1'
      have heq2 : φ x = α x := by
        rw [hr, hα2] at h2
        exact h2
      exact hx (heq2.trans heq1.symm)
  · cases hcx : c x
    · have h1 := DFunLike.congr_fun hα (.inr x)
      have hl : σ (.inr x) = .inr x := by
        change e.symm (ψ (e (.inr x))) = .inr x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inr, hcx, Bool.false_eq_true, ↓reduceIte]
        change (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inl x) = .inr x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcx, Bool.false_eq_true, ↓reduceIte]
      rw [hl] at h1
      change Sum.inr x = Sum.inl (α x) at h1
      exact Sum.inr_ne_inl h1
    · have h1 := DFunLike.congr_fun hα (.inl x)
      have hl : σ (.inl x) = .inl x := by
        change e.symm (ψ (e (.inl x))) = .inl x
        simp only [e, bipartiteDoubleCoverIsoSumSelf_inl, hcx, ↓reduceIte]
        change (G.bipartiteDoubleCoverIsoSumSelf c).symm (.inl x) = .inl x
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcx, ↓reduceIte]
      rw [hl] at h1
      change Sum.inl x = Sum.inr (α x) at h1
      exact Sum.inl_ne_inr h1

private lemma sum_reachable_isLeft_eq {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    {x y : A ⊕ B} (h : (X ⊕g Y).Reachable x y) : x.isLeft = y.isLeft := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have hstep : a.isLeft = b.isLeft := by
      rcases a with u | u <;> rcases b with v | v <;> simp_all [sum_adj]
    exact hstep.trans ih

private lemma aut_sum_self_id_of_subsingleton {V : Type*} {G : SimpleGraph V}
    (hsub : Subsingleton (G ≃g G)) (ψ : G ⊕g G ≃g G ⊕g G)
    (hinl : ∀ v : V, (ψ (.inl v)).isLeft) (hinr : ∀ v : V, (ψ (.inr v)).isRight) :
    ∀ y : V ⊕ V, ψ y = y := by
  have hsym_inl : ∀ v : V, (ψ.symm (.inl v)).isLeft := fun v ↦ by
    by_contra hn
    have hr : (ψ.symm (.inl v)).isRight := by
      cases hq : ψ.symm (.inl v) <;> simp_all
    have h' : (ψ (ψ.symm (.inl v))).isRight := by
      cases hq : ψ.symm (.inl v) with
      | inl u => simp [hq] at hr
      | inr u => simpa [hq] using hinr u
    rw [ψ.apply_symm_apply] at h'
    simp at h'
  have hsym_inr : ∀ v : V, (ψ.symm (.inr v)).isRight := fun v ↦ by
    by_contra hn
    have hl : (ψ.symm (.inr v)).isLeft := by
      cases hq : ψ.symm (.inr v) <;> simp_all
    have h' : (ψ (ψ.symm (.inr v))).isLeft := by
      cases hq : ψ.symm (.inr v) with
      | inl u => simpa [hq] using hinl u
      | inr u => simp [hq] at hl
    rw [ψ.apply_symm_apply] at h'
    simp at h'
  let α₁ : G ≃g G :=
    { toFun := fun v ↦ (ψ (.inl v)).getLeft (hinl v)
      invFun := fun v ↦ (ψ.symm (.inl v)).getLeft (hsym_inl v)
      left_inv := fun v ↦ Sum.inl.inj
        (by rw [Sum.inl_getLeft, Sum.inl_getLeft, ψ.symm_apply_apply])
      right_inv := fun v ↦ Sum.inl.inj
        (by rw [Sum.inl_getLeft, Sum.inl_getLeft, ψ.apply_symm_apply])
      map_rel_iff' := fun {u v} ↦ by
        have h1 : ψ (.inl u) = .inl ((ψ (.inl u)).getLeft (hinl u)) :=
          (Sum.inl_getLeft _ (hinl u)).symm
        have h2 : ψ (.inl v) = .inl ((ψ (.inl v)).getLeft (hinl v)) :=
          (Sum.inl_getLeft _ (hinl v)).symm
        have hadj := ψ.map_rel_iff (a := .inl u) (b := .inl v)
        rw [h1, h2] at hadj
        exact hadj }
  let α₂ : G ≃g G :=
    { toFun := fun v ↦ (ψ (.inr v)).getRight (hinr v)
      invFun := fun v ↦ (ψ.symm (.inr v)).getRight (hsym_inr v)
      left_inv := fun v ↦ Sum.inr.inj
        (by rw [Sum.inr_getRight, Sum.inr_getRight, ψ.symm_apply_apply])
      right_inv := fun v ↦ Sum.inr.inj
        (by rw [Sum.inr_getRight, Sum.inr_getRight, ψ.apply_symm_apply])
      map_rel_iff' := fun {u v} ↦ by
        have h1 : ψ (.inr u) = .inr ((ψ (.inr u)).getRight (hinr u)) :=
          (Sum.inr_getRight _ (hinr u)).symm
        have h2 : ψ (.inr v) = .inr ((ψ (.inr v)).getRight (hinr v)) :=
          (Sum.inr_getRight _ (hinr v)).symm
        have hadj := ψ.map_rel_iff (a := .inr u) (b := .inr v)
        rw [h1, h2] at hadj
        exact hadj }
  have hα₁ : α₁ = 1 := hsub.elim α₁ 1
  have hα₂ : α₂ = 1 := hsub.elim α₂ 1
  rintro (v | v)
  · have h1 : ψ (.inl v) = .inl (α₁ v) := (Sum.inl_getLeft _ (hinl v)).symm
    rw [h1, hα₁]; rfl
  · have h2 : ψ (.inr v) = .inr (α₂ v) := (Sum.inr_getRight _ (hinr v)).symm
    rw [h2, hα₂]; rfl

/-- A connected bipartite graph `G` is stable if and only if its automorphism group is trivial
(`Subsingleton (G ≃g G)`). -/
theorem isStable_iff_subsingleton_aut_of_isBipartite (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.IsStable ↔ Subsingleton (G ≃g G) := by
  refine ⟨subsingleton_aut_of_isStable_of_isBipartite hbip, fun hsub ↦ ?_⟩
  obtain ⟨c'⟩ := hbip
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c'
  let e := G.bipartiteDoubleCoverIsoSumSelf c
  rw [isStable_iff]
  intro φ
  let ψ : G ⊕g G ≃g G ⊕g G := (e.symm.trans φ).trans e
  have hφ_eq : φ = (e.trans ψ).trans e.symm := RelIso.ext fun x ↦ by
    change φ x = e.symm (e (φ (e.symm (e x))))
    simp only [RelIso.symm_apply_apply]
  obtain ⟨v₀⟩ := hconn.nonempty
  let inlHom : G →g G ⊕g G := ⟨Sum.inl, fun h ↦ h⟩
  let inrHom : G →g G ⊕g G := ⟨Sum.inr, fun h ↦ h⟩
  have hL : ∀ v : V, (ψ (.inl v)).isLeft = (ψ (.inl v₀)).isLeft := fun v ↦ by
    have hreach : (G ⊕g G).Reachable (.inl v₀) (.inl v) := (hconn.preconnected v₀ v).map inlHom
    exact (sum_reachable_isLeft_eq (hreach.map ψ.toHom)).symm
  have hR : ∀ v : V, (ψ (.inr v)).isLeft = (ψ (.inr v₀)).isLeft := fun v ↦ by
    have hreach : (G ⊕g G).Reachable (.inr v₀) (.inr v) := (hconn.preconnected v₀ v).map inrHom
    exact (sum_reachable_isLeft_eq (hreach.map ψ.toHom)).symm
  have hLR : (ψ (.inl v₀)).isLeft ≠ (ψ (.inr v₀)).isLeft := by
    intro heq
    rcases h1 : ψ (.inl v₀) with u₁ | u₁ <;> rcases h2 : ψ (.inr v₀) with u₂ | u₂
    · have hr : (G ⊕g G).Reachable (.inl u₁) (.inl u₂) := (hconn.preconnected u₁ u₂).map inlHom
      have hr' := hr.map ψ.symm.toHom
      change (G ⊕g G).Reachable (ψ.symm (.inl u₁)) (ψ.symm (.inl u₂)) at hr'
      rw [← h1, ← h2, ψ.symm_apply_apply, ψ.symm_apply_apply] at hr'
      exact absurd (sum_reachable_isLeft_eq hr') (by simp)
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · have hr : (G ⊕g G).Reachable (.inr u₁) (.inr u₂) := (hconn.preconnected u₁ u₂).map inrHom
      have hr' := hr.map ψ.symm.toHom
      change (G ⊕g G).Reachable (ψ.symm (.inr u₁)) (ψ.symm (.inr u₂)) at hr'
      rw [← h1, ← h2, ψ.symm_apply_apply, ψ.symm_apply_apply] at hr'
      exact absurd (sum_reachable_isLeft_eq hr') (by simp)
  rw [G.mem_canonicalDoubleCoverAut_iff]
  cases hψ0 : (ψ (.inl v₀)).isLeft
  · have hψ1 : (ψ (.inr v₀)).isLeft = true := by
      cases h' : (ψ (.inr v₀)).isLeft
      · exact absurd (hψ0.trans h'.symm) hLR
      · rfl
    have hinl : ∀ v : V, (ψ (.inl v)).isRight := fun v ↦ by
      have hv := (hL v).trans hψ0
      cases hx : ψ (.inl v) <;> simp_all
    have hinr : ∀ v : V, (ψ (.inr v)).isLeft := fun v ↦ (hR v).trans hψ1
    let τSum : G ⊕g G ≃g G ⊕g G :=
      { toEquiv := Equiv.sumComm V V
        map_rel_iff' := by rintro (u | u) (v | v) <;> simp }
    have hτ := aut_sum_self_id_of_subsingleton hsub (ψ.trans τSum)
      (fun v ↦ by have hv := hinl v; cases hx : ψ (.inl v) <;> simp_all [τSum])
      (fun v ↦ by have hv := hinr v; cases hx : ψ (.inr v) <;> simp_all [τSum])
    have hψ_inl : ∀ v : V, ψ (.inl v) = .inr v := fun v ↦ by
      simpa [τSum] using congrArg τSum.symm (hτ (.inl v))
    have hψ_inr : ∀ v : V, ψ (.inr v) = .inl v := fun v ↦ by
      simpa [τSum] using congrArg τSum.symm (hτ (.inr v))
    refine ⟨1, Or.inr ?_⟩
    rw [hφ_eq, map_one, mul_one]
    ext (v | v)
    · change e.symm (ψ (e (.inl v))) = G.bipartiteDoubleCoverSwap (.inl v)
      cases hcv : c v
      · simp only [e, bipartiteDoubleCoverIsoSumSelf_inl, hcv, Bool.false_eq_true, ↓reduceIte]
        rw [hψ_inr]
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcv, Bool.false_eq_true, ↓reduceIte,
          bipartiteDoubleCoverSwap_inl]
      · simp only [e, bipartiteDoubleCoverIsoSumSelf_inl, hcv, ↓reduceIte]
        rw [hψ_inl]
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inr, hcv, ↓reduceIte,
          bipartiteDoubleCoverSwap_inl]
    · change e.symm (ψ (e (.inr v))) = G.bipartiteDoubleCoverSwap (.inr v)
      cases hcv : c v
      · simp only [e, bipartiteDoubleCoverIsoSumSelf_inr, hcv, Bool.false_eq_true, ↓reduceIte]
        rw [hψ_inl]
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inr, hcv, Bool.false_eq_true, ↓reduceIte,
          bipartiteDoubleCoverSwap_inr]
      · simp only [e, bipartiteDoubleCoverIsoSumSelf_inr, hcv, ↓reduceIte]
        rw [hψ_inr]
        simp only [bipartiteDoubleCoverIsoSumSelf_symm_inl, hcv, ↓reduceIte,
          bipartiteDoubleCoverSwap_inr]
  · have hψ1 : (ψ (.inr v₀)).isLeft = false := by
      cases h' : (ψ (.inr v₀)).isLeft
      · rfl
      · exact absurd (hψ0.trans h'.symm) hLR
    have hinl : ∀ v : V, (ψ (.inl v)).isLeft := fun v ↦ (hL v).trans hψ0
    have hinr : ∀ v : V, (ψ (.inr v)).isRight := fun v ↦ by
      have hv := (hR v).trans hψ1
      cases hx : ψ (.inr v) <;> simp_all
    have hψ_id := aut_sum_self_id_of_subsingleton hsub ψ hinl hinr
    refine ⟨1, Or.inl ?_⟩
    rw [hφ_eq, map_one]
    ext x
    change e.symm (ψ (e x)) = x
    rw [hψ_id, e.symm_apply_apply]

end BipartiteStability

/-! ### 2. Stability Dichotomy for Cycle Graphs -/

section CycleStability

/-- Every even cycle `cycleGraph m` (`3 ≤ m`, so `m ≥ 4`) is unstable. -/
theorem not_isStable_cycleGraph_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) :
    ¬ (cycleGraph m).IsStable := fun hstab ↦ by
  have hbip : (cycleGraph m).IsBipartite := isBipartite_cycleGraph_iff.mpr (Or.inl heven)
  have hsub : Subsingleton (cycleGraph m ≃g cycleGraph m) :=
    subsingleton_aut_of_isStable_of_isBipartite hbip hstab
  exact not_subsingleton_iff_nontrivial.mpr (nontrivial_aut_cycleGraph hm) hsub

private lemma two_fin_eq {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (2 : Fin m) = 1 + 1 := by
  ext
  change 2 % m = (1 % m + 1 % m) % m
  simp only [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]

private lemma four_fin_eq {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (4 : Fin m) = 2 + 2 := by
  ext
  change 4 % m = (2 % m + 2 % m) % m
  simp only [Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 4 < m)]

private lemma two_ne_zero_fin {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (2 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma four_ne_zero_fin {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (4 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 4 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_pairAut_step {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    {g₁ g₂ : Equiv.Perm (Fin m)} (hp : (cycleGraph m).IsDoubleCoverPairAut g₁ g₂) (u : Fin m) :
    g₁ (u + 2) = g₁ u + 2 ∨ g₁ u = g₁ (u + 2) + 2 := by
  have hm3 : 3 ≤ m := by omega
  have hadj1 : (cycleGraph m).Adj (g₁ u) (g₂ (u + 1)) :=
    (hp u (u + 1)).mpr (TauCeti.cycleGraph_adj_add_one hm3 u)
  have hadj2 : (cycleGraph m).Adj (g₁ (u + 1 + 1)) (g₂ (u + 1)) :=
    (hp (u + 1 + 1) (u + 1)).mpr ((TauCeti.cycleGraph_adj_add_one hm3 (u + 1)).symm)
  rw [add_assoc, ← two_fin_eq hm] at hadj2
  have hne : g₁ (u + 2) ≠ g₁ u := fun h ↦ by
    have heq := g₁.injective h
    have hsub : (2 : Fin m) = 0 := by
      have h0 : u + 2 - u = u - u := congrArg (· - u) heq
      simpa using h0
    exact two_ne_zero_fin hm hsub
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj1 with h1 | h1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj2 with h2 | h2
  · exact absurd (add_right_cancel (h2.symm.trans h1)) hne
  · left
    calc
      g₁ (u + 2) = g₂ (u + 1) + 1 := h2
      _ = (g₁ u + 1) + 1 := by rw [h1]
      _ = g₁ u + (1 + 1) := by abel
      _ = g₁ u + 2 := by rw [← two_fin_eq hm]
  · right
    calc
      g₁ u = g₂ (u + 1) + 1 := h1
      _ = (g₁ (u + 2) + 1) + 1 := by rw [h2]
      _ = g₁ (u + 2) + (1 + 1) := by abel
      _ = g₁ (u + 2) + 2 := by rw [← two_fin_eq hm]
  · exact absurd (h1.trans h2.symm) hne.symm

private lemma cycleGraph_pairAut_step_iff {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    {g₁ g₂ : Equiv.Perm (Fin m)} (hp : (cycleGraph m).IsDoubleCoverPairAut g₁ g₂) (u : Fin m) :
    g₁ (u + 2) = g₁ u + 2 ↔ g₁ (u + 2 + 2) = g₁ (u + 2) + 2 := by
  have h4 : g₁ (u + 2 + 2) ≠ g₁ u := fun h ↦ by
    have heq := g₁.injective h
    have hsub : (4 : Fin m) = 0 := by
      have h0 : u + 2 + 2 - u = u - u := congrArg (· - u) heq
      rw [add_assoc, ← four_fin_eq hm] at h0
      simpa using h0
    exact four_ne_zero_fin hm hsub
  constructor
  · intro h1
    rcases cycleGraph_pairAut_step hm hp (u + 2) with h2 | h2
    · exact h2
    · exfalso
      have heq : g₁ (u + 2 + 2) + 2 = g₁ u + 2 := h2.symm.trans h1
      exact h4 (add_right_cancel heq)
  · intro h2
    rcases cycleGraph_pairAut_step hm hp u with h1 | h1
    · exact h1
    · exfalso
      have heq : g₁ u = g₁ (u + 2 + 2) := by
        calc
          g₁ u = g₁ (u + 2) + 2 := h1
          _ = g₁ (u + 2 + 2) := h2.symm
      exact h4 heq.symm

private lemma cycleGraph_pairAut_const_dir {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    {g₁ g₂ : Equiv.Perm (Fin m)} (hp : (cycleGraph m).IsDoubleCoverPairAut g₁ g₂)
    (hodd : Odd m) :
    (∀ x : Fin m, g₁ x = g₁ 0 + x) ∨ (∀ x : Fin m, g₁ x = g₁ 0 - x) := by
  let f : ℕ → Fin m := fun n ↦ ⟨n % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hf0 : f (2 * 0) = 0 := by ext; simp [f]
  have hf_step : ∀ k : ℕ, f (2 * (k + 1)) = f (2 * k) + 2 := fun k ↦ by
    ext
    rw [Fin.val_add]
    change (2 * (k + 1)) % m = ((2 * k) % m + 2 % m) % m
    rw [← Nat.add_mod, mul_add]
  have hex : ∀ x : Fin m, ∃ k : ℕ, f (2 * k) = x := fun x ↦ by
    rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k, ?_⟩
      ext
      change (2 * k) % m = x.val
      rw [show 2 * k = x.val by omega, Nat.mod_eq_of_lt x.isLt]
    · obtain ⟨j, hj⟩ := hodd
      refine ⟨k + j + 1, ?_⟩
      ext
      change (2 * (k + j + 1)) % m = x.val
      have hsum : 2 * (k + j + 1) = x.val + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  rcases cycleGraph_pairAut_step hm hp 0 with hpos | hneg
  · left
    have hall : ∀ k : ℕ,
        g₁ (f (2 * k)) = g₁ 0 + f (2 * k) ∧
        g₁ (f (2 * k) + 2) = g₁ (f (2 * k)) + 2 := fun k ↦ by
      induction k with
      | zero => rw [hf0]; exact ⟨by simp, by simpa using hpos⟩
      | succ k ih =>
        rw [hf_step k]
        refine ⟨?_, (cycleGraph_pairAut_step_iff hm hp _).mp ih.2⟩
        rw [ih.2, ih.1, add_assoc]
    intro x
    obtain ⟨k, hk⟩ := hex x
    rw [← hk]
    exact (hall k).1
  · right
    have hall : ∀ k : ℕ,
        g₁ (f (2 * k)) = g₁ 0 - f (2 * k) ∧
        g₁ (f (2 * k)) = g₁ (f (2 * k) + 2) + 2 := fun k ↦ by
      induction k with
      | zero => rw [hf0]; exact ⟨by simp, by simpa using hneg⟩
      | succ k ih =>
        rw [hf_step k]
        have hstep_next : g₁ (f (2 * k) + 2) = g₁ (f (2 * k)) - 2 :=
          eq_sub_of_add_eq ih.2.symm
        have hdir : g₁ (f (2 * k) + 2) = g₁ (f (2 * k) + 2 + 2) + 2 := by
          rcases cycleGraph_pairAut_step hm hp (f (2 * k) + 2) with hbad | hgood
          · exfalso
            have hprev := (cycleGraph_pairAut_step_iff hm hp (f (2 * k))).mpr hbad
            have h2k := ih.2
            rw [hprev] at h2k
            have h2z : (2 : Fin m) + 2 = 0 := by
              have hc := congrArg (· - g₁ (f (2 * k))) h2k
              simpa [add_assoc] using hc.symm
            rw [← four_fin_eq hm] at h2z
            exact four_ne_zero_fin hm h2z
          · exact hgood
        refine ⟨?_, hdir⟩
        rw [hstep_next, ih.1, sub_sub]
    intro x
    obtain ⟨k, hk⟩ := hex x
    rw [← hk]
    exact (hall k).1

/-- Every odd cycle `cycleGraph m` (`3 ≤ m`) is stable. -/
theorem isStable_cycleGraph_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (cycleGraph m).IsStable := by
  rcases eq_or_ne m 3 with rfl | hne3
  · rw [cycleGraph_three_eq_top]
    exact isStable_completeGraph (Fin 3) ⟨0, 1, 2, by decide, by decide, by decide⟩
  · have hm4 : m ≠ 4 := fun h4 ↦ by subst h4; exact Nat.not_odd_iff_even.mpr (by decide) hodd
    have hm5 : 5 ≤ m := by omega
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hconn : (cycleGraph (n + 2)).Connected := connected_cycleGraph_add_one
    have hnb : ¬ (cycleGraph (n + 2)).IsBipartite := fun hb ↦
      (isBipartite_cycleGraph_iff.mp hb).elim (Nat.not_even_iff_odd.mpr hodd) (by omega)
    by_contra hns
    obtain ⟨g₁, g₂, hne, hp⟩ := (not_isStable_iff_exists_pairAut hconn hnb).mp hns
    have hiso : ∃ ψ : cycleGraph (n + 2) ≃g cycleGraph (n + 2), ψ.toEquiv = g₁ := by
      rcases cycleGraph_pairAut_const_dir hm5 hp hodd with hpos | hneg
      · refine ⟨⟨Equiv.addLeft (g₁ 0), ?_⟩, Equiv.ext fun x ↦ (hpos x).symm⟩
        intro a b
        simp [cycleGraph_adj, add_sub_add_left_eq_sub]
      · refine ⟨⟨Equiv.subLeft (g₁ 0), ?_⟩, Equiv.ext fun x ↦ (hneg x).symm⟩
        intro a b
        simp [cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]
    exact hp.not_isTwinFree_of_exists_iso hne (Or.inl hiso) ((isTwinFree_cycleGraph_iff hm).mpr hm4)

/-- For `3 ≤ m`, `cycleGraph m` is stable if and only if `m` is odd. -/
theorem isStable_cycleGraph_iff {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsStable ↔ Odd m :=
  ⟨fun hstab ↦ by
    by_contra hno
    exact not_isStable_cycleGraph_even hm (Nat.not_odd_iff_even.mp hno) hstab,
   isStable_cycleGraph_odd hm⟩

end CycleStability

/-! ### 3. Asymmetric 18-Vertex Cubic Bipartite Witness -/

section Bipartite18Witness

/-- Right-side neighbor triple `(j₀, j₁, j₂)` of vertex `Sum.inl i` in `bipartite18Asymmetric`. -/
def bipartite18RightTriple : Fin 9 → Fin 9 × Fin 9 × Fin 9
  | 0 => (2, 8, 3) | 1 => (6, 1, 0) | 2 => (5, 7, 8)
  | 3 => (1, 0, 5) | 4 => (8, 6, 1) | 5 => (3, 5, 7)
  | 6 => (4, 3, 2) | 7 => (7, 2, 4) | 8 => (0, 4, 6)

/-- Computable Boolean adjacency predicate for `bipartite18Asymmetric`. -/
def bipartite18AdjBool : Fin 9 ⊕ Fin 9 → Fin 9 ⊕ Fin 9 → Bool
  | .inl i, .inr j =>
      let r := bipartite18RightTriple i
      j == r.1 || j == r.2.1 || j == r.2.2
  | .inr j, .inl i =>
      let r := bipartite18RightTriple i
      j == r.1 || j == r.2.1 || j == r.2.2
  | _, _ => false

/-- Explicit `18`-vertex connected `3`-regular twin-free bipartite asymmetric graph on
`Fin 9 ⊕ Fin 9`. -/
def bipartite18Asymmetric : SimpleGraph (Fin 9 ⊕ Fin 9) where
  Adj u v := bipartite18AdjBool u v = true
  symm := ⟨fun u v h ↦ by
    rcases u with i | j <;> rcases v with k | l <;> simp_all [bipartite18AdjBool]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> simp [bipartite18AdjBool] at h⟩

/-- Decidable adjacency instance for `SimpleGraph.bipartite18Asymmetric`. -/
instance : DecidableRel bipartite18Asymmetric.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (bipartite18AdjBool u v = true))

/-- Adjacency characterization for `SimpleGraph.bipartite18Asymmetric`. -/
theorem bipartite18Asymmetric_adj_iff (u v : Fin 9 ⊕ Fin 9) :
    bipartite18Asymmetric.Adj u v ↔
      (∃ i j, u = .inl i ∧ v = .inr j ∧
          let r := bipartite18RightTriple i
          j = r.1 ∨ j = r.2.1 ∨ j = r.2.2) ∨
        (∃ i j, u = .inr j ∧ v = .inl i ∧
          let r := bipartite18RightTriple i
          j = r.1 ∨ j = r.2.1 ∨ j = r.2.2) := by
  rcases u with i | j <;> rcases v with k | l <;>
    simp [bipartite18Asymmetric, bipartite18AdjBool, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- `bipartite18Asymmetric` is bipartite (`Sum.inl` vs `Sum.inr`). -/
theorem bipartite18Asymmetric_isBipartite : bipartite18Asymmetric.IsBipartite :=
  ⟨Coloring.mk (fun x ↦ match x with | .inl _ => 0 | .inr _ => 1) fun {u v} hadj ↦ by
    rcases u with i | j <;> rcases v with k | l
    · exact absurd hadj (by simp [bipartite18Asymmetric, bipartite18AdjBool])
    · exact Fin.zero_ne_one
    · exact Fin.zero_ne_one.symm
    · exact absurd hadj (by simp [bipartite18Asymmetric, bipartite18AdjBool])⟩

/-- `bipartite18Asymmetric` is `3`-regular. -/
theorem bipartite18Asymmetric_isRegularOfDegree : bipartite18Asymmetric.IsRegularOfDegree 3 := by
  intro v
  rw [← bipartite18Asymmetric.card_neighborFinset_eq_degree]
  have hcard : ∀ x : Fin 9 ⊕ Fin 9,
      (Finset.univ.filter (bipartite18Asymmetric.Adj x)).card = 3 := by decide
  have heq : bipartite18Asymmetric.neighborFinset v =
      Finset.univ.filter (bipartite18Asymmetric.Adj v) := by
    ext y; simp [mem_neighborFinset]
  rw [heq, hcard v]

private lemma b18_reach_inl (i : Fin 9) :
    bipartite18Asymmetric.Reachable (.inl 0) (.inl i) := by
  have h02 : bipartite18Asymmetric.Reachable (.inl 0) (.inl 2) :=
    (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 0) (.inr 8))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 8) (.inl 2)))
  have h04 : bipartite18Asymmetric.Reachable (.inl 0) (.inl 4) :=
    (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 0) (.inr 8))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 8) (.inl 4)))
  have h01 : bipartite18Asymmetric.Reachable (.inl 0) (.inl 1) :=
    h04.trans ((Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 4) (.inr 1))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 1) (.inl 1))))
  fin_cases i
  · exact .refl _
  · exact h01
  · exact h02
  · exact h04.trans ((Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 4) (.inr 1))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 1) (.inl 3))))
  · exact h04
  · exact h02.trans ((Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 2) (.inr 5))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 5) (.inl 5))))
  · exact (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 0) (.inr 2))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 2) (.inl 6)))
  · exact (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 0) (.inr 2))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 2) (.inl 7)))
  · exact h01.trans ((Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inl 1) (.inr 0))).trans
      (Adj.reachable (by decide : bipartite18Asymmetric.Adj (.inr 0) (.inl 8))))

/-- `bipartite18Asymmetric` is connected. -/
theorem bipartite18Asymmetric_connected : bipartite18Asymmetric.Connected := by
  refine connected_iff _ |>.mpr ⟨fun u v ↦ ?_, ⟨.inl 0⟩⟩
  have hreach : ∀ x : Fin 9 ⊕ Fin 9, bipartite18Asymmetric.Reachable (.inl 0) x := fun x ↦ by
    rcases x with i | j
    · exact b18_reach_inl i
    · have hex : ∃ i : Fin 9, bipartite18Asymmetric.Adj (.inl i) (.inr j) := by
        fin_cases j <;> first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨6, by decide⟩
          | exact ⟨2, by decide⟩
      obtain ⟨i, hij⟩ := hex
      exact (b18_reach_inl i).trans (Adj.reachable hij)
  exact (hreach u).symm.trans (hreach v)

/-- `bipartite18Asymmetric` is twin-free (`R`-thin). -/
theorem bipartite18Asymmetric_isTwinFree : bipartite18Asymmetric.IsTwinFree := by
  rw [isTwinFree_iff]
  have hll : ∀ i₁ i₂ : Fin 9,
      (∀ j : Fin 9, bipartite18Asymmetric.Adj (.inl i₁) (.inr j) ↔
        bipartite18Asymmetric.Adj (.inl i₂) (.inr j)) → i₁ = i₂ := by decide
  have hrr : ∀ j₁ j₂ : Fin 9,
      (∀ i : Fin 9, bipartite18Asymmetric.Adj (.inr j₁) (.inl i) ↔
        bipartite18Asymmetric.Adj (.inr j₂) (.inl i)) → j₁ = j₂ := by decide
  intro u v huv
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · exact congrArg Sum.inl (hll i₁ i₂ fun j ↦ by
      simpa [mem_neighborSet] using Set.ext_iff.mp huv (.inr j))
  · exfalso
    have hadj : bipartite18Asymmetric.Adj (.inl i₁) (.inr (bipartite18RightTriple i₁).1) := by
      simp [bipartite18Asymmetric, bipartite18AdjBool]
    have hbad := (Set.ext_iff.mp huv (.inr (bipartite18RightTriple i₁).1)).mp hadj
    exact absurd hbad (by simp [bipartite18Asymmetric, bipartite18AdjBool])
  · exfalso
    have hadj : bipartite18Asymmetric.Adj (.inl i₂) (.inr (bipartite18RightTriple i₂).1) := by
      simp [bipartite18Asymmetric, bipartite18AdjBool]
    have hbad := (Set.ext_iff.mp huv (.inr (bipartite18RightTriple i₂).1)).mpr hadj
    exact absurd hbad (by simp [bipartite18Asymmetric, bipartite18AdjBool])
  · exact congrArg Sum.inr (hrr j₁ j₂ fun i ↦ by
      simpa [mem_neighborSet] using Set.ext_iff.mp huv (.inl i))

private def cnCard {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u v : W) : ℕ :=
  (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card

private lemma cnCard_map {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (φ : G ≃g G) (u v : W) :
    cnCard G (φ u) (φ v) = cnCard G u v := by
  symm
  refine Finset.card_bij (fun w _ ↦ φ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨φ.map_rel_iff.mpr hw.1, φ.map_rel_iff.mpr hw.2⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa using φ.symm.map_rel_iff.mpr hy.1,
      by simpa using φ.symm.map_rel_iff.mpr hy.2⟩

private lemma cnCard_apply_fixed {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (φ : G ≃g G) {x y : W} (hy : φ y = y) :
    cnCard G (φ x) y = cnCard G x y := by
  conv_lhs => rw [← hy]
  exact cnCard_map φ x y

private def cnTwoCount {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) : ℕ :=
  (Finset.univ.filter fun u ↦ u ≠ v ∧ cnCard G v u = 2).card

private lemma cnTwoCount_map {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (φ : G ≃g G) (v : W) :
    cnTwoCount G (φ v) = cnTwoCount G v := by
  symm
  refine Finset.card_bij (fun u _ ↦ φ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨fun h ↦ hu.1 (φ.injective h), by rw [cnCard_map, hu.2]⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ hy.1 (by simpa using congrArg φ h), ?_⟩
    rw [← cnCard_map φ v (φ.symm y), φ.apply_symm_apply, hy.2]

private def nbrCnTwoCount {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) : ℕ :=
  (Finset.univ.filter fun u ↦ G.Adj v u ∧ cnTwoCount G u = 2).card

private lemma nbrCnTwoCount_map {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (φ : G ≃g G) (v : W) :
    nbrCnTwoCount G (φ v) = nbrCnTwoCount G v := by
  symm
  refine Finset.card_bij (fun u _ ↦ φ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨φ.map_rel_iff.mpr hu.1, by rw [cnTwoCount_map, hu.2]⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa using φ.symm.map_rel_iff.mpr hy.1,
      by rw [← cnTwoCount_map φ (φ.symm y), φ.apply_symm_apply, hy.2]⟩

private def b18CnTwoTable : Fin 9 ⊕ Fin 9 → ℕ
  | .inl 0 => 1 | .inl 1 => 3 | .inl 2 => 1 | .inl 3 => 1 | .inl 4 => 1
  | .inl 5 => 1 | .inl 6 => 2 | .inl 7 => 1 | .inl 8 => 1
  | .inr 0 => 2 | .inr 1 => 2 | .inr 2 => 2 | .inr 3 => 1 | .inr 4 => 1
  | .inr 5 => 1 | .inr 6 => 2 | .inr 7 => 1 | .inr 8 => 0

private lemma b18_cnTwoCount_eq (v : Fin 9 ⊕ Fin 9) :
    cnTwoCount bipartite18Asymmetric v = b18CnTwoTable v := by
  revert v
  decide

private lemma b18_nbrCnTwoCount_eq (v : Fin 9 ⊕ Fin 9) :
    nbrCnTwoCount bipartite18Asymmetric v =
      (Finset.univ.filter fun u ↦ bipartite18Asymmetric.Adj v u ∧ b18CnTwoTable u = 2).card := by
  simp only [nbrCnTwoCount, b18_cnTwoCount_eq]

/-- `bipartite18Asymmetric` has a trivial automorphism group (`Subsingleton`). -/
theorem bipartite18Asymmetric_subsingleton_aut :
    Subsingleton (bipartite18Asymmetric ≃g bipartite18Asymmetric) := by
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  let φ : bipartite18Asymmetric ≃g bipartite18Asymmetric := φ₁⁻¹ * φ₂
  suffices h1 : φ = 1 from by rw [← mul_one φ₁, ← h1, mul_inv_cancel_left]
  have hφ_inl1 : φ (.inl 1) = .inl 1 := by
    have h := (cnTwoCount_map φ (.inl 1)).trans (b18_cnTwoCount_eq (.inl 1))
    rw [b18_cnTwoCount_eq] at h
    have huniq : ∀ v : Fin 9 ⊕ Fin 9, b18CnTwoTable v = 3 → v = .inl 1 := by decide
    exact huniq _ h
  have hφ_inr8 : φ (.inr 8) = .inr 8 := by
    have h := (cnTwoCount_map φ (.inr 8)).trans (b18_cnTwoCount_eq (.inr 8))
    rw [b18_cnTwoCount_eq] at h
    have huniq : ∀ v : Fin 9 ⊕ Fin 9, b18CnTwoTable v = 0 → v = .inr 8 := by decide
    exact huniq _ h
  have hfix_nbr8 : ∀ (k : Fin 9),
      bipartite18Asymmetric.Adj (.inr 8) (.inl k) →
      (∀ v : Fin 9 ⊕ Fin 9, bipartite18Asymmetric.Adj (.inr 8) v ∧
        (Finset.univ.filter fun u ↦ bipartite18Asymmetric.Adj v u ∧ b18CnTwoTable u = 2).card =
          (Finset.univ.filter fun u ↦
            bipartite18Asymmetric.Adj (.inl k) u ∧ b18CnTwoTable u = 2).card →
        v = .inl k) →
      φ (.inl k) = .inl k := fun k hkadj huniq ↦ by
    have hadj : bipartite18Asymmetric.Adj (.inr 8) (φ (.inl k)) := by
      conv_lhs => rw [← hφ_inr8]
      exact φ.map_rel_iff.mpr hkadj
    have hnbr := nbrCnTwoCount_map φ (.inl k)
    rw [b18_nbrCnTwoCount_eq, b18_nbrCnTwoCount_eq] at hnbr
    exact huniq _ ⟨hadj, hnbr⟩
  have hφ_inl0 : φ (.inl 0) = .inl 0 := hfix_nbr8 0 (by decide) (by decide)
  have hφ_inl2 : φ (.inl 2) = .inl 2 := hfix_nbr8 2 (by decide) (by decide)
  have hφ_inl4 : φ (.inl 4) = .inl 4 := hfix_nbr8 4 (by decide) (by decide)
  have hφ_inl6 : φ (.inl 6) = .inl 6 := by
    have huniq : ∀ v : Fin 9 ⊕ Fin 9,
        cnCard bipartite18Asymmetric v (.inl 0) =
          cnCard bipartite18Asymmetric (.inl 6) (.inl 0) → v = .inl 6 := by decide
    exact huniq _ (cnCard_apply_fixed φ hφ_inl0)
  have hφ_inl5 : φ (.inl 5) = .inl 5 := by
    have huniq : ∀ v : Fin 9 ⊕ Fin 9,
        cnCard bipartite18Asymmetric v (.inl 2) =
          cnCard bipartite18Asymmetric (.inl 5) (.inl 2) → v = .inl 5 := by decide
    exact huniq _ (cnCard_apply_fixed φ hφ_inl2)
  have hφ_inl7 : φ (.inl 7) = .inl 7 := by
    have huniq : ∀ v : Fin 9 ⊕ Fin 9,
        cnCard bipartite18Asymmetric v (.inl 0) =
            cnCard bipartite18Asymmetric (.inl 7) (.inl 0) ∧
          cnCard bipartite18Asymmetric v (.inl 2) =
            cnCard bipartite18Asymmetric (.inl 7) (.inl 2) ∧
          cnCard bipartite18Asymmetric v (.inl 4) =
            cnCard bipartite18Asymmetric (.inl 7) (.inl 4) → v = .inl 7 := by decide
    exact huniq _
      ⟨cnCard_apply_fixed φ hφ_inl0, cnCard_apply_fixed φ hφ_inl2, cnCard_apply_fixed φ hφ_inl4⟩
  have hφ_inl3 : φ (.inl 3) = .inl 3 := by
    have huniq : ∀ v : Fin 9 ⊕ Fin 9,
        cnCard bipartite18Asymmetric v (.inl 0) =
            cnCard bipartite18Asymmetric (.inl 3) (.inl 0) ∧
          cnCard bipartite18Asymmetric v (.inl 1) =
            cnCard bipartite18Asymmetric (.inl 3) (.inl 1) ∧
          cnCard bipartite18Asymmetric v (.inl 2) =
            cnCard bipartite18Asymmetric (.inl 3) (.inl 2) → v = .inl 3 := by decide
    exact huniq _
      ⟨cnCard_apply_fixed φ hφ_inl0, cnCard_apply_fixed φ hφ_inl1, cnCard_apply_fixed φ hφ_inl2⟩
  have hφ_inl8 : φ (.inl 8) = .inl 8 := by
    have huniq : ∀ v : Fin 9 ⊕ Fin 9,
        cnCard bipartite18Asymmetric v (.inl 1) =
            cnCard bipartite18Asymmetric (.inl 8) (.inl 1) ∧
          cnCard bipartite18Asymmetric v (.inl 2) =
            cnCard bipartite18Asymmetric (.inl 8) (.inl 2) ∧
          cnCard bipartite18Asymmetric v (.inl 4) =
            cnCard bipartite18Asymmetric (.inl 8) (.inl 4) → v = .inl 8 := by decide
    exact huniq _
      ⟨cnCard_apply_fixed φ hφ_inl1, cnCard_apply_fixed φ hφ_inl2, cnCard_apply_fixed φ hφ_inl4⟩
  have hfix_inl : ∀ i : Fin 9, φ (.inl i) = .inl i := fun i ↦ by
    fin_cases i
    · exact hφ_inl0
    · exact hφ_inl1
    · exact hφ_inl2
    · exact hφ_inl3
    · exact hφ_inl4
    · exact hφ_inl5
    · exact hφ_inl6
    · exact hφ_inl7
    · exact hφ_inl8
  have hfix_inr : ∀ j : Fin 9, φ (.inr j) = .inr j := fun j ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin 9, φ (.inr j) = .inr k := by
      cases hx : φ (.inr j) with
      | inl i =>
        exfalso
        exact Sum.inr_ne_inl (φ.injective (hx.trans (hfix_inl i).symm))
      | inr k => exact ⟨k, rfl⟩
    refine hk.trans (bipartite18Asymmetric_isTwinFree ?_)
    ext (i | l)
    · simp only [mem_neighborSet, ← hk]
      conv_lhs => rw [← hfix_inl i]
      exact φ.map_rel_iff
    · simp only [mem_neighborSet, bipartite18Asymmetric, bipartite18AdjBool]
  ext (i | j)
  · exact hfix_inl i
  · exact hfix_inr j

/-- Because `bipartite18Asymmetric` is connected, bipartite, and asymmetric, it is stable. -/
theorem bipartite18Asymmetric_isStable : bipartite18Asymmetric.IsStable :=
  (isStable_iff_subsingleton_aut_of_isBipartite bipartite18Asymmetric_connected
    bipartite18Asymmetric_isBipartite).mpr bipartite18Asymmetric_subsingleton_aut

/-- Counterexample witness: `(bipartite18Asymmetric, fin12Circulant)` is a nontrivially unstable
pair of connected regular graphs with coprime valencies `(3, 5)` and vertex-transitive
non-bipartite `fin12Circulant`, yet `bipartite18Asymmetric` is stable and every
`fin12Circulant`-automorphism of `bipartite18Asymmetric` is diagonal. -/
theorem exists_nontrivial_unstable_bipartite_stable_pair :
    bipartite18Asymmetric.IsNontriviallyUnstable fin12Circulant ∧
      bipartite18Asymmetric.IsRegularOfDegree 3 ∧
      fin12Circulant.IsRegularOfDegree 5 ∧
      Nat.Coprime 3 5 ∧
      fin12Circulant.IsVertexTransitive ∧
      ¬ fin12Circulant.IsBipartite ∧
      bipartite18Asymmetric.IsStable ∧
      (∀ α : Fin 12 → Equiv.Perm (Fin 9 ⊕ Fin 9),
        bipartite18Asymmetric.IsSigmaAut fin12Circulant α → ∀ w₁ w₂ : Fin 12, α w₁ = α w₂) := by
  have hcop : PaperLib.SimpleGraph.AreCoprime bipartite18Asymmetric fin12Circulant :=
    PaperLib.SimpleGraph.areCoprime_of_isRegularOfDegree_coprime
      bipartite18Asymmetric_isRegularOfDegree fin12Circulant_isRegularOfDegree (by decide)
      bipartite18Asymmetric_connected fin12Circulant_connected
      (Or.inr fin12Circulant_not_isBipartite)
  have hns : ¬ bipartite18Asymmetric.IsPairStable fin12Circulant := by
    rw [isPairStable_comm]
    obtain ⟨c'⟩ := bipartite18Asymmetric_isBipartite
    let c : bipartite18Asymmetric.Coloring Bool :=
      bipartite18Asymmetric.recolorOfEquiv finTwoEquiv c'
    obtain ⟨hp, hne⟩ := fin12Circulant_isDoubleCoverPairAut
    let α : Fin 9 ⊕ Fin 9 → Equiv.Perm (Fin 12) := fun u ↦
      if c u then fin12PairPermLeft else fin12PairPermRight
    refine not_isPairStable_of_exists_nonDiagonal_isSigmaAut
      ⟨α, IsSigmaAut.of_isBipartite c hp, .inl 0, .inr 2, fun heq ↦ ?_⟩
    have hadj : bipartite18Asymmetric.Adj (.inl 0) (.inr 2) := by decide
    have hvalid : c (.inl 0) ≠ c (.inr 2) := c.valid hadj
    cases h0 : c (.inl 0) <;> cases h2 : c (.inr 2)
    · exact absurd (h0.trans h2.symm) hvalid
    · simp only [α, h0, h2, ↓reduceIte, Bool.false_eq_true] at heq
      exact hne heq.symm
    · simp only [α, h0, h2, ↓reduceIte, Bool.false_eq_true] at heq
      exact hne heq
    · exact absurd (h0.trans h2.symm) hvalid
  have hdiag : ∀ α : Fin 12 → Equiv.Perm (Fin 9 ⊕ Fin 9),
      bipartite18Asymmetric.IsSigmaAut fin12Circulant α → ∀ w₁ w₂ : Fin 12, α w₁ = α w₂ := by
    intro α hα w₁ w₂
    by_contra hne
    exact not_exists_nonDiagonal_isSigmaAut_of_not_isBipartite
      fin12Circulant_connected fin12Circulant_not_isBipartite
      bipartite18Asymmetric_isTwinFree ⟨α, hα, w₁, w₂, hne⟩
  exact ⟨(isNontriviallyUnstable_iff).mpr
      ⟨hns, bipartite18Asymmetric_connected, fin12Circulant_connected, hcop,
        bipartite18Asymmetric_isTwinFree, fin12Circulant_isTwinFree,
        Or.inr fin12Circulant_not_isBipartite⟩,
    bipartite18Asymmetric_isRegularOfDegree, fin12Circulant_isRegularOfDegree,
    by decide, fin12Circulant_isVertexTransitive, fin12Circulant_not_isBipartite,
    bipartite18Asymmetric_isStable, hdiag⟩

end Bipartite18Witness

end SimpleGraph
