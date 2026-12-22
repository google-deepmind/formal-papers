module

public import PaperLib.GroupTheory.Coxeter.Center.Component
public import PaperLib.GroupTheory.Coxeter.DominanceOrder

import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.TitsCone

/-!
# Positive-Semidefinite / Affine Coxeter Matrices and Dominance Chains

For an arbitrary Coxeter matrix `M : CoxeterMatrix B` and Coxeter system `cs : CoxeterSystem M W`
(with no finiteness assumptions on `B` or `W`), this module develops positive-semidefinite and
affine Coxeter matrices, the radical orthogonal decomposition of `M.geometricForm`, the
comparability of positive roots strictly dominated by a common root (Dyer--Fishel--Hohlweg--Mark,
`cor:Para`), and the dominance chain extraction lemma (`thm:MainB2` / `thm:Main3`).

## Main declarations

* `CoxeterMatrix.IsPosSemidef`, `CoxeterMatrix.isPosSemidef_def`, `CoxeterMatrix.isPosSemidef_iff`:
  positive semidefiniteness of `M.geometricForm` on `B →₀ ℝ`.
* `CoxeterMatrix.IsIrreducibleAffine`, `CoxeterMatrix.isIrreducibleAffine_def`: irreducible
  positive-semidefinite Coxeter matrices admitting a nonzero isotropic vector.
* `CoxeterMatrix.IsAffine`, `CoxeterMatrix.isAffine_def`,
  `CoxeterMatrix.IsIrreducibleAffine.isAffine`, `CoxeterMatrix.IsAffine.isPosSemidef`: affine
  Coxeter matrices (every connected component is irreducible affine) and the orthogonal
  component decomposition proving `M.IsAffine → M.IsPosSemidef`.
* `CoxeterMatrix.IsPosSemidef.geometricForm_eq_zero_of_self_eq_zero`: Cauchy--Schwarz radical
  lemma for positive-semidefinite Coxeter matrices.
* `CoxeterSystem.geometricForm_eq_one_of_dominates_of_isPosSemidef`: `cs.Dominates α β` in a
  positive-semidefinite Coxeter system forces `M.geometricForm α β = 1` and
  `M.geometricForm (β - α) (β - α) = 0`.
* `CoxeterSystem.strictDominates_or_strictDominates_of_isPosSemidef`,
  `CoxeterSystem.strictDominates_or_strictDominates_of_isAffine`: dominance comparability
  (`cor:Para`) in positive-semidefinite and affine Coxeter systems.
* `CoxeterSystem.dominates_of_domDepth_eq_zero_of_strictDominates_of_isPosSemidef`,
  `CoxeterSystem.exists_strictDominates_chain_of_isPosSemidef`: dominance chain extraction along
  strictly dominated positive roots of positive dominance-depth.
* `CoxeterMatrix.isIrreducibleAffine_infiniteDihedral`,
  `CoxeterSystem.affineDominance_infiniteDihedral_witness`: proved under standard Lean axioms,
  non-vacuity witnesses on
  `CoxeterMatrix.infiniteDihedral`.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CoxeterMatrix

section PosSemidefAndAffine

variable {B : Type*}

/-- A Coxeter matrix `M : CoxeterMatrix B` is positive semidefinite if its canonical symmetric
bilinear form `M.geometricForm` satisfies `0 ≤ M.geometricForm v v` for all `v : B →₀ ℝ`. -/
def IsPosSemidef (M : CoxeterMatrix B) : Prop :=
  ∀ v : B →₀ ℝ, 0 ≤ M.geometricForm v v

theorem isPosSemidef_def (M : CoxeterMatrix B) :
    M.IsPosSemidef = ∀ v : B →₀ ℝ, 0 ≤ M.geometricForm v v := (rfl)

@[simp, grind =]
theorem isPosSemidef_iff {M : CoxeterMatrix B} :
    M.IsPosSemidef ↔ ∀ v : B →₀ ℝ, 0 ≤ M.geometricForm v v := Iff.rfl

/-- A Coxeter matrix `M : CoxeterMatrix B` is irreducible affine if it is irreducible, positive
semidefinite, and admits a nonzero isotropic vector `v : B →₀ ℝ` with `M.geometricForm v v = 0`. -/
def IsIrreducibleAffine (M : CoxeterMatrix B) : Prop :=
  M.IsIrreducible ∧ M.IsPosSemidef ∧ ∃ v : B →₀ ℝ, v ≠ 0 ∧ M.geometricForm v v = 0

theorem isIrreducibleAffine_def (M : CoxeterMatrix B) :
    M.IsIrreducibleAffine =
      (M.IsIrreducible ∧ M.IsPosSemidef ∧ ∃ v : B →₀ ℝ, v ≠ 0 ∧ M.geometricForm v v = 0) :=
  (rfl)

/-- A Coxeter matrix `M : CoxeterMatrix B` is affine if its restriction to every connected
component `C` of `M.graph` is irreducible affine. -/
def IsAffine (M : CoxeterMatrix B) : Prop :=
  ∀ C : M.graph.ConnectedComponent,
    (M.comap (f := (Subtype.val : C.supp → B)) Subtype.val_injective).IsIrreducibleAffine

theorem isAffine_def (M : CoxeterMatrix B) :
    M.IsAffine = ∀ C : M.graph.ConnectedComponent,
      (M.comap (f := (Subtype.val : C.supp → B)) Subtype.val_injective).IsIrreducibleAffine :=
  (rfl)

private lemma geometricForm_mapDomain_subtype {M : CoxeterMatrix B} (J : Set B)
    (u v : J →₀ ℝ) :
    M.geometricForm (u.mapDomain Subtype.val) (v.mapDomain Subtype.val) =
      (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).geometricForm u v :=
  (CoxeterMatrix.geometricForm_mapDomain_mapDomain
    (M := M.comap (f := (Subtype.val : J → B)) Subtype.val_injective)
    (M' := M) (f := (Subtype.val : J → B)) (fun i j ↦ CoxeterMatrix.comap_apply M _ i j) u v)

private lemma eq_zero_of_isIrreducible_of_mem_graph_supp {M : CoxeterMatrix B}
    (hM : M.IsIrreducible) {C : M.graph.ConnectedComponent} (hsupp : C.supp ≠ Set.univ) :
    False := by
  have hno : ∀ i ∈ C.supp, ∀ j ∉ C.supp, ¬ M.graph.Adj i j :=
    fun _ hi _ hj hadj ↦ hj (C.mem_supp_of_adj_mem_supp hi hadj)
  rcases (isIrreducible_iff_nonempty_and_forall_not_adj.mp hM).2 C.supp hno with h0 | huniv
  · exact C.nonempty_supp.ne_empty h0
  · exact hsupp huniv

/-- An irreducible affine Coxeter matrix is affine: `M.graph` has a single connected component
whose support is `Set.univ`, and restricting along `Subtype.val : C.supp → B` preserves
irreducibility, positive semidefiniteness, and the existence of a nonzero isotropic vector. -/
theorem IsIrreducibleAffine.isAffine {M : CoxeterMatrix B} (hM : M.IsIrreducibleAffine) :
    M.IsAffine := by
  intro C
  rcases hM with ⟨hirr, hpsd, v, hv0, hvv⟩
  refine ⟨M.isIrreducible_comap_supp C, ?_, ?_⟩
  · intro u
    rw [← geometricForm_mapDomain_subtype]
    exact hpsd _
  · refine ⟨v.subtypeDomain (· ∈ C.supp), fun hvsub ↦ hv0 ?_, ?_⟩
    · ext i
      have hi : i ∈ C.supp := by
        by_contra hi
        exact eq_zero_of_isIrreducible_of_mem_graph_supp hirr
          (fun huniv ↦ hi (huniv ▸ Set.mem_univ i))
      have h0 := DFunLike.congr_fun hvsub ⟨i, hi⟩
      simpa using h0
    · have hmap : (v.subtypeDomain (· ∈ C.supp)).mapDomain Subtype.val = v := by
        ext i
        by_cases hi : i ∈ C.supp
        · have h1 := Finsupp.mapDomain_apply_of_injective
            (Subtype.val_injective : Function.Injective (Subtype.val : C.supp → B))
            (v.subtypeDomain (· ∈ C.supp)) ⟨i, hi⟩
          simpa using h1
        · exfalso
          exact eq_zero_of_isIrreducible_of_mem_graph_supp hirr
            (fun huniv ↦ hi (huniv ▸ Set.mem_univ i))
      rw [← geometricForm_mapDomain_subtype, hmap, hvv]

private lemma geometricForm_single_single_eq_zero_of_connectedComponent_ne {M : CoxeterMatrix B}
    {i j : B} (hcc : M.graph.connectedComponentMk i ≠ M.graph.connectedComponentMk j) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
  have hij : i ≠ j := fun h ↦ hcc (h ▸ rfl)
  have hnot : ¬ M.graph.Adj i j := fun hadj ↦
    hcc (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
  have h2 : M i j = 2 := by
    rw [M.graph_adj, not_and, not_not] at hnot
    exact hnot hij
  simp [M.geometricForm_single_single, h2, Real.cos_pi_div_two]

private lemma geometricForm_eq_zero_of_disjoint_component {M : CoxeterMatrix B}
    {C₁ C₂ : M.graph.ConnectedComponent} (hne : C₁ ≠ C₂) {u v : B →₀ ℝ}
    (hu : ∀ i ∈ u.support, M.graph.connectedComponentMk i = C₁)
    (hv : ∀ j ∈ v.support, M.graph.connectedComponentMk j = C₂) :
    M.geometricForm u v = 0 := by
  have hu_sum : u = ∑ i ∈ u.support, u i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single u]
    simp [Finsupp.sum]
  have hv_sum : v = ∑ j ∈ v.support, v j • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    simp [Finsupp.sum]
  rw [hu_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hv_sum, map_sum]
  have hinner : ∑ j ∈ v.support,
      M.geometricForm (Finsupp.single i 1) (v j • Finsupp.single j 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_smul, smul_eq_mul,
      geometricForm_single_single_eq_zero_of_connectedComponent_ne
        (by rw [hu i hi, hv j hj]; exact hne),
      mul_zero]
  rw [hinner, mul_zero]

private lemma geometricForm_eq_sum_connectedComponent (M : CoxeterMatrix B) (v : B →₀ ℝ) :
    ∃ s : Finset M.graph.ConnectedComponent,
      M.geometricForm v v = ∑ C ∈ s,
        (M.comap (f := (Subtype.val : C.supp → B)) Subtype.val_injective).geometricForm
          (v.subtypeDomain (· ∈ C.supp)) (v.subtypeDomain (· ∈ C.supp)) := by
  classical
  let s : Finset M.graph.ConnectedComponent := v.support.image M.graph.connectedComponentMk
  let f : M.graph.ConnectedComponent → (B →₀ ℝ) :=
    fun C ↦ (v.subtypeDomain (· ∈ C.supp)).mapDomain Subtype.val
  have hf_eq : ∀ C i, f C i = if i ∈ C.supp then v i else 0 := fun C i ↦ by
    by_cases hi : i ∈ C.supp
    · have h1 := Finsupp.mapDomain_apply_of_injective
        (Subtype.val_injective : Function.Injective (Subtype.val : C.supp → B))
        (v.subtypeDomain (· ∈ C.supp)) ⟨i, hi⟩
      simpa [f, hi] using h1
    · have hnot_range : i ∉ Set.range (Subtype.val : C.supp → B) := by simpa using hi
      simp [f, hi, Finsupp.mapDomain_of_notMem_range _ _ hnot_range]
  have hf_supp : ∀ C i, i ∈ (f C).support → M.graph.connectedComponentMk i = C := by
    intro C i hi
    have hne0 := Finsupp.mem_support_iff.mp hi
    rw [hf_eq C i] at hne0
    by_cases hiC : i ∈ C.supp
    · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hiC
    · simp [hiC] at hne0
  have hv_sum : v = ∑ C ∈ s, f C := by
    ext i
    rw [sum_apply]
    by_cases hi : v i = 0
    · rw [hi, eq_comm]
      exact Finset.sum_eq_zero fun C _ ↦ by
        rw [hf_eq C i]; split_ifs <;> [exact hi; rfl]
    · have hmem : M.graph.connectedComponentMk i ∈ s :=
        Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hi)
      rw [Finset.sum_eq_single (M.graph.connectedComponentMk i)]
      · rw [hf_eq]
        simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
      · intro C _ hCne
        rw [hf_eq, ite_eq_right]
        intro hmem_supp
        exfalso
        exact hCne ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem_supp).symm
      · intro hnot; exact absurd hmem hnot
  have hdiag : ∀ C : M.graph.ConnectedComponent,
      M.geometricForm (f C) (f C) =
        (M.comap (f := (Subtype.val : C.supp → B)) Subtype.val_injective).geometricForm
          (v.subtypeDomain (· ∈ C.supp)) (v.subtypeDomain (· ∈ C.supp)) := fun C ↦
    geometricForm_mapDomain_subtype C.supp (v.subtypeDomain (· ∈ C.supp))
      (v.subtypeDomain (· ∈ C.supp))
  refine ⟨s, ?_⟩
  conv_lhs => rw [hv_sum]
  rw [map_sum]
  simp_rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rw [Finset.sum_eq_single C]
  · exact hdiag C
  · intro C' _ hC'ne
    exact geometricForm_eq_zero_of_disjoint_component hC'ne (hf_supp C') (hf_supp C)
  · intro hnot; exact absurd hC hnot

/-- Every affine Coxeter matrix is positive semidefinite: `M.geometricForm` decomposes
orthogonally across the connected components of `M.graph`, where each restricted form is positive
semidefinite. -/
theorem IsAffine.isPosSemidef {M : CoxeterMatrix B} (hM : M.IsAffine) : M.IsPosSemidef := by
  intro v
  obtain ⟨s, hs⟩ := geometricForm_eq_sum_connectedComponent M v
  rw [hs]
  exact Finset.sum_nonneg fun C _ ↦ (hM C).2.1 (v.subtypeDomain (· ∈ C.supp))

/-- Cauchy--Schwarz radical lemma for positive-semidefinite Coxeter matrices: if `M.IsPosSemidef`
and `M.geometricForm u u = 0`, then `M.geometricForm u v = 0` for all `v : B →₀ ℝ`. -/
theorem IsPosSemidef.geometricForm_eq_zero_of_self_eq_zero {M : CoxeterMatrix B}
    (hM : M.IsPosSemidef) {u : B →₀ ℝ} (hu : M.geometricForm u u = 0) (v : B →₀ ℝ) :
    M.geometricForm u v = 0 := by
  by_contra hne
  have hpoly : ∀ t : ℝ,
      0 ≤ M.geometricForm v v + 2 * t * M.geometricForm u v := fun t ↦ by
    have h0 := hM (v + t • u)
    have hcomm : M.geometricForm v u = M.geometricForm u v := M.geometricForm_comm v u
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu,
      mul_zero, add_zero, hcomm] at h0
    linarith
  have hbad := hpoly (-(M.geometricForm v v + 1) / (2 * M.geometricForm u v))
  have h2 : 2 * M.geometricForm u v ≠ 0 := mul_ne_zero two_ne_zero hne
  have heq : 2 * (-(M.geometricForm v v + 1) / (2 * M.geometricForm u v)) * M.geometricForm u v =
      -(M.geometricForm v v + 1) := by
    field_simp
  linarith

end PosSemidefAndAffine

end CoxeterMatrix

namespace CoxeterSystem

section AffineDominance

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- In a positive-semidefinite Coxeter system, if `α, β ∈ cs.posGeometricRoots` satisfy
`cs.Dominates α β`, then `M.geometricForm α β = 1` and `M.geometricForm (β - α) (β - α) = 0`. -/
theorem geometricForm_eq_one_of_dominates_of_isPosSemidef (hM : M.IsPosSemidef)
    {α β : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hdom : cs.Dominates α β) :
    M.geometricForm α β = 1 ∧ M.geometricForm (β - α) (β - α) = 0 := by
  have hαg := (cs.mem_posGeometricRoots.mp hα).1
  have hβg := (cs.mem_posGeometricRoots.mp hβ).1
  have hαα := cs.geometricForm_self_of_mem_geometricRoots hαg
  have hββ := cs.geometricForm_self_of_mem_geometricRoots hβg
  have hge : 1 ≤ M.geometricForm α β :=
    ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα hβ).mp hdom).2
  have hnn : 0 ≤ M.geometricForm (β - α) (β - α) := hM (β - α)
  have hdiff : M.geometricForm (β - α) (β - α) = 2 - 2 * M.geometricForm α β := by
    simp only [map_sub, LinearMap.sub_apply, hαα, hββ, M.geometricForm_comm β α]
    ring
  have h1 : M.geometricForm α β = 1 := by linarith
  exact ⟨h1, by rw [hdiff, h1]; ring⟩

/-- **Dominance comparability (`cor:Para`)** for positive-semidefinite Coxeter systems: if
`α, β, γ` are positive roots with `α ≠ β`, `cs.StrictDominates α γ`, and
`cs.StrictDominates β γ`, then either `cs.StrictDominates α β ∧ cs.StrictDominates β γ` or
`cs.StrictDominates β α ∧ cs.StrictDominates α γ`. -/
theorem strictDominates_or_strictDominates_of_isPosSemidef (hM : M.IsPosSemidef)
    {α β γ : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ cs.posGeometricRoots) (hne : α ≠ β)
    (hαγ : cs.StrictDominates α γ) (hβγ : cs.StrictDominates β γ) :
    (cs.StrictDominates α β ∧ cs.StrictDominates β γ) ∨
      (cs.StrictDominates β α ∧ cs.StrictDominates α γ) := by
  obtain ⟨-, hγα⟩ := cs.geometricForm_eq_one_of_dominates_of_isPosSemidef hM hα hγ hαγ.1
  obtain ⟨-, hγβ⟩ := cs.geometricForm_eq_one_of_dominates_of_isPosSemidef hM hβ hγ hβγ.1
  have hrad₁ := hM.geometricForm_eq_zero_of_self_eq_zero hγα α
  have hrad₂ := hM.geometricForm_eq_zero_of_self_eq_zero hγβ α
  have hαα := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hα).1
  have h1 : M.geometricForm α β = 1 := by
    rw [M.geometricForm_comm, map_sub, hαα] at hrad₁
    rw [M.geometricForm_comm, map_sub] at hrad₂
    linarith
  rcases (cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.mem_posGeometricRoots.mp hα).1 (cs.mem_posGeometricRoots.mp hβ).1).mpr
      (le_of_eq h1.symm) with hαβ | hβα
  · exact Or.inl ⟨⟨hαβ, hne⟩, hβγ⟩
  · exact Or.inr ⟨⟨hβα, hne.symm⟩, hαγ⟩

/-- **Dominance comparability (`cor:Para`)** for affine Coxeter systems: if `M.IsAffine`,
`α, β, γ` are positive roots with `α ≠ β`, `cs.StrictDominates α γ`, and
`cs.StrictDominates β γ`, then either `cs.StrictDominates α β ∧ cs.StrictDominates β γ` or
`cs.StrictDominates β α ∧ cs.StrictDominates α γ`. -/
theorem strictDominates_or_strictDominates_of_isAffine (hM : M.IsAffine)
    {α β γ : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ cs.posGeometricRoots) (hne : α ≠ β)
    (hαγ : cs.StrictDominates α γ) (hβγ : cs.StrictDominates β γ) :
    (cs.StrictDominates α β ∧ cs.StrictDominates β γ) ∨
      (cs.StrictDominates β α ∧ cs.StrictDominates α γ) :=
  cs.strictDominates_or_strictDominates_of_isPosSemidef hM.isPosSemidef hα hβ hγ hne hαγ hβγ

/-- In a positive-semidefinite Coxeter system, if `α₀` has dominance-depth `0` and both `α₀` and
`β` strictly dominate `γ`, then `cs.Dominates α₀ β`. -/
theorem dominates_of_domDepth_eq_zero_of_strictDominates_of_isPosSemidef (hM : M.IsPosSemidef)
    {α₀ β γ : B →₀ ℝ} (hα₀ : α₀ ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ cs.posGeometricRoots) (hα₀γ : cs.StrictDominates α₀ γ)
    (hβγ : cs.StrictDominates β γ) (hα₀_depth : cs.domDepth α₀ = 0) :
    cs.Dominates α₀ β := by
  by_cases heq : α₀ = β
  · exact heq ▸ cs.dominates_refl (cs.mem_posGeometricRoots.mp hα₀).1
  · rcases cs.strictDominates_or_strictDominates_of_isPosSemidef hM hα₀ hβ hγ heq hα₀γ hβγ with
        ⟨hα₀β, _⟩ | ⟨hβα₀, _⟩
    · exact hα₀β.1
    · exfalso
      have hmem : β ∈ {α ∈ cs.posGeometricRoots | cs.StrictDominates α α₀} := ⟨hβ, hβα₀⟩
      have hne0 : ({α ∈ cs.posGeometricRoots | cs.StrictDominates α α₀}).ncard ≠ 0 :=
        Set.ncard_ne_zero_of_mem hmem (cs.finite_setOf_strictDominates hα₀)
      exact hne0 (by rwa [← cs.domDepth_def])

/-- Dominance chain extraction for `thm:MainB2`: in a positive-semidefinite Coxeter system, if
`α₀ ∈ cs.posGeometricRoots` has `cs.domDepth α₀ = 0` and strictly dominates `γ` with
`cs.domDepth γ = m + 1`, then there is a strictly dominance-increasing chain
`f : Fin (m + 1) → (B →₀ ℝ)` of positive roots starting at `f 0 = α₀` and all strictly dominating
`γ`. -/
theorem exists_strictDominates_chain_of_isPosSemidef (hM : M.IsPosSemidef)
    {α₀ γ : B →₀ ℝ} {m : ℕ} (hγ : γ ∈ cs.posGeometricRoots) (hα₀ : α₀ ∈ cs.posGeometricRoots)
    (hα₀γ : cs.StrictDominates α₀ γ) (hα₀_depth : cs.domDepth α₀ = 0)
    (hγ_depth : cs.domDepth γ = m + 1) :
    ∃ f : Fin (m + 1) → (B →₀ ℝ),
      f 0 = α₀ ∧
      (∀ k, f k ∈ cs.posGeometricRoots) ∧
      (∀ k, cs.StrictDominates (f k) γ) ∧
      (∀ i j : Fin (m + 1), i < j → cs.StrictDominates (f i) (f j)) := by
  classical
  let S : Set (B →₀ ℝ) := {δ ∈ cs.posGeometricRoots | cs.StrictDominates δ γ}
  have hS_fin : S.Finite := cs.finite_setOf_strictDominates hγ
  let F : Finset (B →₀ ℝ) := hS_fin.toFinset
  have hF_card : F.card = m + 1 := by
    rw [← Set.ncard_eq_toFinset_card S hS_fin, ← cs.domDepth_def, hγ_depth]
  have hF_mem : ∀ {δ}, δ ∈ F ↔ δ ∈ cs.posGeometricRoots ∧ cs.StrictDominates δ γ := by
    intro δ
    simp [F, S]
  have hcard_lt : ∀ x ∈ F, ∀ y ∈ F, cs.StrictDominates x y →
      cs.domDepth x < cs.domDepth y := fun x hx y hy hxy ↦ by
    have hsub : {α ∈ cs.posGeometricRoots | cs.StrictDominates α x} ⊂
        {α ∈ cs.posGeometricRoots | cs.StrictDominates α y} := by
      refine ⟨fun α ⟨hα, hαx⟩ ↦ ⟨hα, cs.strictDominates_trans hαx hxy⟩, fun hsub ↦ ?_⟩
      have hx_in : x ∈ {α ∈ cs.posGeometricRoots | cs.StrictDominates α y} :=
        ⟨(hF_mem.mp hx).1, hxy⟩
      exact cs.strictDominates_irrefl x (hsub hx_in).2
    rw [cs.domDepth_def, cs.domDepth_def]
    exact Set.ncard_lt_ncard hsub (cs.finite_setOf_strictDominates (hF_mem.mp hy).1)
  have hdep_inj : Set.InjOn cs.domDepth (F : Set (B →₀ ℝ)) := fun x hx y hy heq ↦ by
    by_contra hne
    rcases cs.strictDominates_or_strictDominates_of_isPosSemidef hM (hF_mem.mp hx).1
        (hF_mem.mp hy).1 hγ hne (hF_mem.mp hx).2 (hF_mem.mp hy).2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact (hcard_lt x hx y hy h).ne heq
    · exact (hcard_lt y hy x hx h).ne heq.symm
  let D : Finset ℕ := F.image cs.domDepth
  have hD_card : D.card = m + 1 := by
    rw [Finset.card_image_of_injOn hdep_inj, hF_card]
  let g : Fin (m + 1) ≃o D := D.orderIsoOfFin hD_card
  have hmem_D : ∀ k : Fin (m + 1), (g k : ℕ) ∈ D := fun k ↦ (g k).property
  have hex : ∀ k : Fin (m + 1), ∃! δ ∈ F, cs.domDepth δ = (g k : ℕ) := fun k ↦ by
    obtain ⟨δ, hδF, hδd⟩ := Finset.mem_image.mp (hmem_D k)
    exact ⟨δ, ⟨hδF, hδd⟩, fun δ' ⟨hδ'F, hδ'd⟩ ↦ hdep_inj hδ'F hδF (hδ'd.trans hδd.symm)⟩
  let f : Fin (m + 1) → (B →₀ ℝ) := fun k ↦ (hex k).choose
  have hf_spec : ∀ k : Fin (m + 1), f k ∈ F ∧ cs.domDepth (f k) = (g k : ℕ) :=
    fun k ↦ (hex k).choose_spec.1
  have hα₀F : α₀ ∈ F := hF_mem.mpr ⟨hα₀, hα₀γ⟩
  have hf0 : f 0 = α₀ := by
    have h0D : 0 ∈ D := Finset.mem_image.mpr ⟨α₀, hα₀F, hα₀_depth⟩
    have hg0 : (g 0 : ℕ) = 0 := by
      have hle : g 0 ≤ (⟨0, h0D⟩ : D) := by
        simpa using g.monotone (Fin.zero_le (g.symm ⟨0, h0D⟩))
      exact Nat.eq_zero_of_le_zero hle
    have h0_spec := hf_spec 0
    exact hdep_inj h0_spec.1 hα₀F (h0_spec.2.trans (hg0.trans hα₀_depth.symm))
  refine ⟨f, hf0, fun k ↦ (hF_mem.mp (hf_spec k).1).1, fun k ↦ (hF_mem.mp (hf_spec k).1).2,
    fun i j hij ↦ ?_⟩
  have hlt_d : cs.domDepth (f i) < cs.domDepth (f j) := by
    rw [(hf_spec i).2, (hf_spec j).2]
    exact g.strictMono hij
  have hne_ij : f i ≠ f j := fun heq ↦ hlt_d.ne (congrArg cs.domDepth heq)
  rcases cs.strictDominates_or_strictDominates_of_isPosSemidef hM
      (hF_mem.mp (hf_spec i).1).1 (hF_mem.mp (hf_spec j).1).1 hγ hne_ij
      (hF_mem.mp (hf_spec i).1).2 (hF_mem.mp (hf_spec j).1).2 with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exfalso
    exact lt_asymm hlt_d (hcard_lt (f j) (hf_spec j).1 (f i) (hf_spec i).1 h)

end AffineDominance

end CoxeterSystem

/-! ### Non-vacuity witnesses on `CoxeterMatrix.infiniteDihedral` -/

namespace CoxeterMatrix

/-- `CoxeterMatrix.infiniteDihedral` is irreducible affine (hence affine and positive
semidefinite), witnessed by the nonzero isotropic vector `α₀ + α₁`. -/
theorem isIrreducibleAffine_infiniteDihedral :
    CoxeterMatrix.infiniteDihedral.IsIrreducibleAffine := by
  have hirr : CoxeterMatrix.infiniteDihedral.IsIrreducible := by
    rw [CoxeterMatrix.isIrreducible_iff, SimpleGraph.connected_iff]
    refine ⟨fun i j ↦ ?_, ⟨0⟩⟩
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by simp [CoxeterMatrix.graph_adj])
    · exact SimpleGraph.Adj.reachable (by simp [CoxeterMatrix.graph_adj])
    · exact SimpleGraph.Reachable.refl 1
  have hpsd : CoxeterMatrix.infiniteDihedral.IsPosSemidef := fun v ↦ by
    have hv : v = v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hv]
    have h01 : CoxeterMatrix.infiniteDihedral.geometricForm
        (Finsupp.single 0 1) (Finsupp.single 1 1) = -1 := by
      simp [CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
    have h10 : CoxeterMatrix.infiniteDihedral.geometricForm
        (Finsupp.single 1 1) (Finsupp.single 0 1) = -1 := by
      rw [CoxeterMatrix.geometricForm_comm, h01]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      CoxeterMatrix.geometricForm_single_self, h01, h10]
    nlinarith [sq_nonneg (v 0 - v 1)]
  refine ⟨hirr, hpsd, Finsupp.single 0 1 + Finsupp.single 1 1, ?_, ?_⟩
  · intro h
    have := DFunLike.congr_fun h 0
    simp at this
  · have h01 : CoxeterMatrix.infiniteDihedral.geometricForm
        (Finsupp.single 0 1) (Finsupp.single 1 1) = -1 := by
      simp [CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
    have h10 : CoxeterMatrix.infiniteDihedral.geometricForm
        (Finsupp.single 1 1) (Finsupp.single 0 1) = -1 := by
      rw [CoxeterMatrix.geometricForm_comm, h01]
    simp only [map_add, LinearMap.add_apply, CoxeterMatrix.geometricForm_single_self, h01, h10]
    norm_num

end CoxeterMatrix

namespace CoxeterSystem

/-- Under standard Lean axioms, non-vacuity witness on `CoxeterMatrix.infiniteDihedral`: for `α =
α₀`,
`β = s₀(α₁)`, and `γ = s₀(s₁(α₀))`, we have `α, β, γ ∈ cs.posGeometricRoots`, `α ≠ β`,
`cs.StrictDominates α β`, `cs.StrictDominates β γ`, `cs.StrictDominates α γ`, `cs.domDepth α = 0`,
and `cs.domDepth γ = 2`, exercising `strictDominates_or_strictDominates_of_isAffine` and
`exists_strictDominates_chain_of_isPosSemidef`. -/
theorem affineDominance_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let α : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let β : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0) (Finsupp.single 1 1)
    let γ : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0 * cs.simple 1) α
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      CoxeterMatrix.infiniteDihedral.IsAffine ∧
      α ∈ cs.posGeometricRoots ∧ β ∈ cs.posGeometricRoots ∧ γ ∈ cs.posGeometricRoots ∧
      α ≠ β ∧ cs.domDepth α = 0 ∧ cs.domDepth γ = 2 ∧
      ((cs.StrictDominates α β ∧ cs.StrictDominates β γ) ∨
        (cs.StrictDominates β α ∧ cs.StrictDominates α γ)) ∧
      ∃ f : Fin 2 → (Fin 2 →₀ ℝ),
        f 0 = α ∧ (∀ k, f k ∈ cs.posGeometricRoots) ∧
        (∀ k, cs.StrictDominates (f k) γ) ∧
        (∀ i j : Fin 2, i < j → cs.StrictDominates (f i) (f j)) := by
  intro cs α β γ
  have haff : CoxeterMatrix.infiniteDihedral.IsAffine :=
    CoxeterMatrix.isIrreducibleAffine_infiniteDihedral.isAffine
  have hpsd : CoxeterMatrix.infiniteDihedral.IsPosSemidef := haff.isPosSemidef
  have hα : α ∈ cs.posGeometricRoots := cs.single_mem_posGeometricRoots 0
  have hα₁ : Finsupp.single (1 : Fin 2) 1 ∈ cs.posGeometricRoots :=
    cs.single_mem_posGeometricRoots 1
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ α := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp [α] at this
  have hmapβ := (cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo ⟨hα₁, hne01⟩
  rw [← cs.geometricRepresentation_simple] at hmapβ
  have hβ : β ∈ cs.posGeometricRoots := hmapβ.1
  have hαβ_ne : α ≠ β := Ne.symm (by simpa [β] using hmapβ.2)
  have hγ₁ : cs.geometricRepresentation (cs.simple 1) α ∈ cs.posGeometricRoots := by
    have hmap1 := (cs.bijOn_simple_posGeometricRoots_sdiff 1).mapsTo ⟨hα, hne01.symm⟩
    rw [← cs.geometricRepresentation_simple] at hmap1
    exact hmap1.1
  have hne_s1α_α₀ : cs.geometricRepresentation (cs.simple 1) α ≠ α := fun h ↦ by
    have h01 : CoxeterMatrix.infiniteDihedral.geometricForm
        (Finsupp.single 1 1) α = -1 := by
      simp [α, CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
    have h1 := DFunLike.congr_fun h 1
    simp [α, cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
      h01] at h1
  have hmapγ := (cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo ⟨hγ₁, hne_s1α_α₀⟩
  rw [← cs.geometricRepresentation_simple, ← mul_apply_eq_comp, ← map_mul] at hmapγ
  have hγ : γ ∈ cs.posGeometricRoots := hmapγ.1
  have hform01 : CoxeterMatrix.infiniteDihedral.geometricForm
      (Finsupp.single 0 1) (Finsupp.single 1 1) = -1 := by
    simp [CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
  have hform10 : CoxeterMatrix.infiniteDihedral.geometricForm
      (Finsupp.single 1 1) (Finsupp.single 0 1) = -1 := by
    rw [CoxeterMatrix.geometricForm_comm, hform01]
  have hs0_form : ∀ x : Fin 2 →₀ ℝ,
      CoxeterMatrix.infiniteDihedral.geometricForm α
          (cs.geometricRepresentation (cs.simple 0) x) =
        -CoxeterMatrix.infiniteDihedral.geometricForm α x := fun x ↦ by
    have horth := cs.geometricForm_geometricRepresentation (cs.simple 0) α x
    have hact : cs.geometricRepresentation (cs.simple 0) α = -α := by
      rw [cs.geometricRepresentation_simple]
      exact CoxeterMatrix.geometricReflection_apply_single_self _ 0
    rw [hact, map_neg, LinearMap.neg_apply] at horth
    linarith
  have hs1_form : ∀ x : Fin 2 →₀ ℝ,
      CoxeterMatrix.infiniteDihedral.geometricForm (Finsupp.single 1 1)
          (cs.geometricRepresentation (cs.simple 1) x) =
        -CoxeterMatrix.infiniteDihedral.geometricForm (Finsupp.single 1 1) x := fun x ↦ by
    have horth := cs.geometricForm_geometricRepresentation (cs.simple 1) (Finsupp.single 1 1) x
    have hact : cs.geometricRepresentation (cs.simple 1) (Finsupp.single 1 1) =
        -Finsupp.single 1 1 := by
      rw [cs.geometricRepresentation_simple]
      exact CoxeterMatrix.geometricReflection_apply_single_self _ 1
    rw [hact, map_neg, LinearMap.neg_apply] at horth
    linarith
  have hdep_s1α : cs.domDepth (cs.geometricRepresentation (cs.simple 1) α) = 1 := by
    have h := cs.domDepth_simple_action_of_le_neg_one hα hne01.symm (by rw [hform10])
    rwa [cs.domDepth_single] at h
  have hform_s0_s1α : CoxeterMatrix.infiniteDihedral.geometricForm α
      (cs.geometricRepresentation (cs.simple 1) α) = -1 := by
    have hs1α : cs.geometricRepresentation (cs.simple 1) α =
        α + (2 : ℝ) • Finsupp.single 1 1 := by
      rw [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply, hform10]
      module
    rw [hs1α, map_add, map_smul, smul_eq_mul,
      CoxeterMatrix.geometricForm_single_self, hform01]
    ring
  have hdep_γ : cs.domDepth γ = 2 := by
    have h := cs.domDepth_simple_action_of_le_neg_one hγ₁ hne_s1α_α₀ (by rw [hform_s0_s1α])
    rw [← mul_apply_eq_comp, ← map_mul] at h
    rwa [hdep_s1α] at h
  have hγ_eq : γ = cs.geometricRepresentation (cs.simple 0)
      (cs.geometricRepresentation (cs.simple 1) α) := by
    simp [γ, map_mul, mul_apply_eq_comp]
  have hform_αγ : CoxeterMatrix.infiniteDihedral.geometricForm α γ = 1 := by
    rw [hγ_eq, hs0_form, hform_s0_s1α]
    norm_num
  have hform_βγ : CoxeterMatrix.infiniteDihedral.geometricForm β γ = 1 := by
    rw [show β = cs.geometricRepresentation (cs.simple 0) (Finsupp.single 1 1) from rfl,
      hγ_eq, cs.geometricForm_geometricRepresentation, hs1_form, hform10]
    norm_num
  have hαγ : cs.StrictDominates α γ := by
    have hle : cs.rootDepth α ≤ cs.rootDepth γ := by
      rw [cs.rootDepth_single]
      exact Nat.zero_le _
    refine ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα hγ).mpr
      ⟨hle, by rw [hform_αγ]⟩, fun h ↦ ?_⟩
    have := congrArg cs.domDepth h
    rw [cs.domDepth_single, hdep_γ] at this
    omega
  have hβ_dep : cs.rootDepth β = 1 := by
    have h := cs.rootDepth_simple_action_of_neg hα₁ hne01 (by rw [hform01]; norm_num)
    rwa [cs.rootDepth_single] at h
  have hγ_root_dep : cs.rootDepth γ = 2 := by
    have hs1_root_dep : cs.rootDepth (cs.geometricRepresentation (cs.simple 1) α) = 1 := by
      have h := cs.rootDepth_simple_action_of_neg hα hne01.symm (by rw [hform10]; norm_num)
      rwa [cs.rootDepth_single] at h
    have h := cs.rootDepth_simple_action_of_neg hγ₁ hne_s1α_α₀ (by rw [hform_s0_s1α]; norm_num)
    rw [← mul_apply_eq_comp, ← map_mul] at h
    rwa [hs1_root_dep] at h
  have hβγ : cs.StrictDominates β γ := by
    refine ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hβ hγ).mpr
      ⟨by rw [hβ_dep, hγ_root_dep]; omega, by rw [hform_βγ]⟩, fun h ↦ ?_⟩
    have := congrArg cs.rootDepth h
    rw [hβ_dep, hγ_root_dep] at this
    omega
  refine ⟨inferInstance, haff, hα, hβ, hγ, hαβ_ne, cs.domDepth_single 0, hdep_γ,
    cs.strictDominates_or_strictDominates_of_isAffine haff hα hβ hγ hαβ_ne hαγ hβγ,
    cs.exists_strictDominates_chain_of_isPosSemidef hpsd hγ hα hαγ (cs.domDepth_single 0) hdep_γ⟩

end CoxeterSystem

end
