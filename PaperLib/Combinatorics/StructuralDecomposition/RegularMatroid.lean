/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Regular, Graphic, and Cographic Matroids, $R_{10}$, and the Fano Matroid $F_7$

Theory (under standard Lean axioms) of regular matroids (`Matroid.IsRegular`), graphic and cographic
matroids
(`Matroid.IsGraphic`, `Matroid.IsCographic`), totally unimodular integer representations, the
self-dual regular matroid $R_{10}$ (`Matroid.matroidR10`), and the Fano matroid $F_7$
(`Matroid.fanoMatroid`).

## Main declarations

- Regularity & TU bridge: `Matroid.IsRegular`,
  `Matroid.vectorMatroid_int_eq_of_isTotallyUnimodular`,
  `Matroid.isRegular_vectorMatroid_of_isTotallyUnimodular`, `Matroid.not_isRegular_unif_two_four`.
- Graphic & cographic: `Matroid.IsGraphic`, `Matroid.IsCographic`,
  `Matroid.IsGraphic.of_cycleMatroid`, `Matroid.IsCographic.of_bondMatroid`,
  `Matroid.cycleMatroid_isRegular`, `Matroid.bondMatroid_isRegular`,
  `Matroid.IsGraphic.isRegular`, `Matroid.IsCographic.isRegular`.
- $R_{10}$ & $F_7$: `Matroid.matroidR10Block`, `Matroid.matroidR10Matrix`, `Matroid.matroidR10`,
  `Matroid.isTotallyUnimodular_matroidR10Block`, `Matroid.isTotallyUnimodular_matroidR10Matrix`,
  `Matroid.isRegular_matroidR10`, `Matroid.matroidR10_rank`,
  `Matroid.matroidR10_indep_of_ncard_le_three`, `Matroid.matroidR10SelfDualIso`,
  `Matroid.not_isGraphic_matroidR10`, `Matroid.not_isCographic_matroidR10`, `Matroid.fanoVec`,
  `Matroid.fanoMatroid`, `Matroid.fanoMatroid_connected`,
  `Matroid.fanoMatroid_rk_add_rk_compl_ge_five`, `Matroid.not_isRepresentableOver_rat_fanoMatroid`,
  `Matroid.not_isRegular_fanoMatroid`.
-/

@[expose] public section

open Set Function Submodule Matrix
open scoped Graph

namespace Matroid

/-! ### 1. Regular Matroids and the Totally Unimodular Representation Bridge -/

section Regular

variable {α β : Type*}

/-- A matroid `M : Matroid α` is *regular* if it is linearly representable over every field `K`. -/
def IsRegular (M : Matroid α) : Prop := ∀ (K : Type) [Field K], M.IsRepresentableOver K

/-- Unfolded definition of `Matroid.IsRegular`. -/
theorem isRegular_def (M : Matroid α) :
    M.IsRegular = ∀ (K : Type) [Field K], M.IsRepresentableOver K := rfl

/-- Characterization of `Matroid.IsRegular` as representability over every field `K : Type`. -/
theorem isRegular_iff {M : Matroid α} :
    M.IsRegular ↔ ∀ (K : Type) [Field K], M.IsRepresentableOver K := Iff.rfl

/-- A regular matroid is linearly representable over any field `K : Type`. -/
theorem IsRegular.isRepresentableOver {M : Matroid α} (hM : M.IsRegular) (K : Type) [Field K] :
    M.IsRepresentableOver K := hM K

/-- Every regular matroid is binary (representable over `ZMod 2`). -/
theorem IsRegular.isBinary {M : Matroid α} (hM : M.IsRegular) : M.IsBinary := hM (ZMod 2)

/-- Every regular matroid is finitary. -/
theorem IsRegular.finitary {M : Matroid α} (hM : M.IsRegular) : M.Finitary := hM.isBinary.finitary

/-- The dual of a finite regular matroid is regular. -/
theorem IsRegular.dual {M : Matroid α} [M.Finite] (hM : M.IsRegular) : M✶.IsRegular :=
  fun K _ ↦ (hM K).dual

/-- A finite matroid `M` is regular if and only if its dual `M✶` is regular. -/
@[simp]
theorem isRegular_dual_iff {M : Matroid α} [M.Finite] : M✶.IsRegular ↔ M.IsRegular :=
  ⟨fun h ↦ M.dual_dual ▸ h.dual, IsRegular.dual⟩

/-- Restricting a regular matroid `M` to a subset `R ⊆ M.E` preserves regularity. -/
theorem IsRegular.restrict {M : Matroid α} {R : Set α} (hR : R ⊆ M.E) (hM : M.IsRegular) :
    (M ↾ R).IsRegular := fun K _ ↦ (hM K).restrict hR

/-- Deleting any set `D` from a regular matroid preserves regularity. -/
theorem IsRegular.delete {M : Matroid α} (hM : M.IsRegular) (D : Set α) : (M ＼ D).IsRegular :=
  fun K _ ↦ (hM K).delete D

/-- Contracting any set `C` in a regular matroid preserves regularity. -/
theorem IsRegular.contract {M : Matroid α} (hM : M.IsRegular) (C : Set α) : (M ／ C).IsRegular :=
  fun K _ ↦ (hM K).contract C

/-- Every minor of a regular matroid is regular. -/
theorem IsRegular.minor {M N : Matroid α} (hNM : N ≤m M) (hM : M.IsRegular) : N.IsRegular :=
  fun K _ ↦ (hM K).minor hNM

/-- Bundled matroid isomorphisms preserve regularity. -/
theorem Iso.isRegular_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsRegular ↔ N.IsRegular := forall₂_congr fun _ _ ↦ e.isRepresentableOver_iff

/-- Propositional matroid isomorphism (`IsIso`) preserves regularity. -/
theorem IsIso.isRegular_iff {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsRegular ↔ N.IsRegular := let ⟨e⟩ := h; e.isRegular_iff

/-- Disjoint direct sums of regular matroids are regular. -/
theorem IsRegular.disjointSum {M N : Matroid α} (h : Disjoint M.E N.E)
    (hM : M.IsRegular) (hN : N.IsRegular) : (M.disjointSum N h).IsRegular :=
  fun K _ ↦ (hM K).disjointSum h (hN K)

/-- Every free matroid `freeOn E` is regular. -/
@[simp]
theorem isRegular_freeOn (E : Set α) : (freeOn E).IsRegular :=
  fun K _ ↦ isRepresentableOver_freeOn K E

/-- The four-point line `unif 2 4` ($U_{2,4}$) is not regular. -/
theorem not_isRegular_unif_two_four : ¬ (unif 2 4).IsRegular := fun h ↦
  not_isBinary_unif_two_four h.isBinary

end Regular

section TotallyUnimodularBridge

private lemma linearIndependent_cols_iff_exists_submatrix_det_ne_zero
    {m K : Type*} [Finite m] [Field K] {k : ℕ} (B : Matrix m (Fin k) K) :
    LinearIndependent K (fun j : Fin k ↦ fun i : m ↦ B i j) ↔
      ∃ f : Fin k → m, (B.submatrix f id).det ≠ 0 := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  refine ⟨fun hli ↦ ?_, fun ⟨f, hdet⟩ ↦ LinearIndependent.of_comp
    ({ toFun := fun v p ↦ v (f p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (m → K) →ₗ[K] (Fin k → K)) (Matrix.linearIndependent_cols_of_det_ne_zero hdet)⟩
  let S : Submodule K (Fin k → K) := Submodule.span K (Set.range B.row)
  have hS : S = ⊤ := by_contra fun hne ↦ by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top] at hlt
    have hco := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    have : Nontrivial ↥S.dualAnnihilator :=
      Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K ↥S.dualAnnihilator by omega)
    obtain ⟨⟨φ, hφ_mem⟩, hφ_ne⟩ := exists_ne (0 : ↥S.dualAnnihilator)
    let u : Fin k → K := fun j ↦ φ (Pi.single j 1)
    have hbasis_exp : ∀ x : Fin k → K, x = ∑ j : Fin k, x j • Pi.single j (1 : K) :=
      fun x ↦ funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    have hu_ne : u ≠ 0 := fun hu ↦ hφ_ne <| Subtype.ext <| LinearMap.ext fun x ↦ by
      conv_lhs => rw [hbasis_exp x]
      simp [map_sum, map_smul, show ∀ j, φ (Pi.single j 1) = 0 from fun j ↦ congr_fun hu j]
    have hsum : ∑ j : Fin k, u j • (fun i : m ↦ B i j) = 0 := by
      ext i
      have hφi := (Submodule.mem_dualAnnihilator φ).mp hφ_mem _ (subset_span ⟨i, rfl⟩)
      rw [hbasis_exp (B.row i), map_sum] at hφi; simpa [Finset.sum_apply, u, mul_comm] using hφi
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
    exact hj₀ (linearIndependent_iff'.mp hli Finset.univ u hsum j₀ (Finset.mem_univ j₀))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range B.row)
  let b : Module.Basis s K (Fin k → K) := Module.Basis.mk hs_li (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact (hs_span.trans hS).ge)
  have : Finite s := Module.Finite.finite_basis b; let _ : Fintype s := Fintype.ofFinite s
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq
    (by simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm)).symm
  choose f hf using fun p : Fin k ↦ hs_sub (e p).property
  refine ⟨f, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ?_))⟩
  rw [show (B.submatrix f id).row = fun p : Fin k ↦ (e p : Fin k → K) from
    funext fun p ↦ funext fun j ↦ congr_fun (hf p) j]
  exact hs_li.comp e e.injective

private lemma intCast_det_ne_zero_iff_of_isTotallyUnimodular
    {m α : Type*} (K : Type*) [Field K] {A : Matrix m α ℤ} (hA : A.IsTotallyUnimodular)
    {k : ℕ} (f : Fin k → m) (g : Fin k → α) :
    (((A.submatrix f g).map (Int.cast : ℤ → K)).det ≠ 0) ↔ (A.submatrix f g).det ≠ 0 := by
  change ((Int.castRingHom K).mapMatrix (A.submatrix f g)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff A).mp hA k f g
  rw [← hs]; cases s <;> simp

private lemma linearIndependent_intCast_iff_of_isTotallyUnimodular
    {m α F : Type*} [Finite m] [Field F] {A : Matrix m α ℤ} (hA : A.IsTotallyUnimodular)
    (I : Set α) :
    LinearIndependent F (fun x : I ↦ fun i : m ↦ (A i x.val : F)) ↔
      ∀ (k : ℕ) (g : Fin k → I), g.Injective →
        ∃ f : Fin k → m, (A.submatrix f (fun j ↦ (g j).val)).det ≠ 0 := by
  classical
  refine ⟨fun hli k g hg ↦ ?_, fun h ↦ linearIndependent_iff'.mpr fun s c hsum x hx ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (linearIndependent_cols_iff_exists_submatrix_det_ne_zero
      (Matrix.of fun i (j : Fin k) ↦ (A i (g j).val : F))).mp (hli.comp g hg)
    exact ⟨f, (intCast_det_ne_zero_iff_of_isTotallyUnimodular F hA f (fun j ↦ (g j).val)).mp
      (by simpa [Matrix.submatrix, Matrix.map] using hf)⟩
  · let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hg : Injective (fun j ↦ (e j).val) := fun _ _ hab ↦ e.injective (Subtype.ext hab)
    obtain ⟨f, hf⟩ := h s.card (fun j ↦ (e j).val) hg
    have hli' := (linearIndependent_cols_iff_exists_submatrix_det_ne_zero
      (Matrix.of fun i (j : Fin s.card) ↦ (A i (e j).val.val : F))).mpr
      ⟨f, by simpa [Matrix.submatrix, Matrix.map] using
        (intCast_det_ne_zero_iff_of_isTotallyUnimodular F hA f (fun j ↦ (e j).val.val)).mpr hf⟩
    have hsum' : ∑ j : Fin s.card, c (e j).val • (fun i : m ↦ (A i (e j).val.val : F)) = 0 := by
      rw [← hsum]
      exact Finset.sum_bij (fun j _ ↦ (e j).val) (fun j _ ↦ (e j).property) (fun _ _ _ _ h ↦ hg h)
        (fun y hy ↦ ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    simpa using linearIndependent_iff'.mp hli' Finset.univ (fun j ↦ c (e j).val) hsum'
      (e.symm ⟨x, hx⟩) (Finset.mem_univ _)

/-- **Totally Unimodular Representation Bridge**: a totally unimodular integer matrix
`A : Matrix m α ℤ` with finite row index `m` defines the same vector matroid on `E : Set α` over
`ℚ` and over every field `K`. -/
theorem vectorMatroid_int_eq_of_isTotallyUnimodular {m α : Type*} [Finite m]
    {A : Matrix m α ℤ} (hA : A.IsTotallyUnimodular) (E : Set α) (K : Type*) [Field K] :
    vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) E =
      vectorMatroid K (fun e i ↦ (A i e : K)) E := by
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE,
    linearIndependent_intCast_iff_of_isTotallyUnimodular hA I,
    linearIndependent_intCast_iff_of_isTotallyUnimodular hA I]

/-- Every vector matroid represented over `ℚ` by a totally unimodular integer matrix with finitely
many rows is regular. -/
theorem isRegular_vectorMatroid_of_isTotallyUnimodular {m α : Type*} [Finite m]
    {A : Matrix m α ℤ} (hA : A.IsTotallyUnimodular) (E : Set α) :
    (vectorMatroid ℚ (fun e i ↦ (A i e : ℚ)) E).IsRegular := fun K _ ↦ by
  rw [vectorMatroid_int_eq_of_isTotallyUnimodular hA E K]
  exact vectorMatroid_isRepresentableOver K _ E

end TotallyUnimodularBridge

/-! ### 2. Graphic and Cographic Matroids and Regularity of Cycle and Bond Matroids -/

section GraphicAndCographic

variable {α β : Type*}

/-- A matroid `M : Matroid β` is *graphic* if it equals the cycle matroid of a multigraph on
canonical vertex carrier `β × Bool` and edge carrier `β`. -/
def IsGraphic (M : Matroid β) : Prop := ∃ G : Graph (β × Bool) β, M = G.cycleMatroid

/-- Unfolded definition of `Matroid.IsGraphic`. -/
theorem isGraphic_def (M : Matroid β) :
    M.IsGraphic ↔ ∃ G : Graph (β × Bool) β, M = G.cycleMatroid := Iff.rfl

/-- A matroid `M : Matroid β` is *cographic* if its dual `M✶` is graphic. -/
def IsCographic (M : Matroid β) : Prop := M✶.IsGraphic

/-- Unfolded definition of `Matroid.IsCographic`. -/
theorem isCographic_def (M : Matroid β) : M.IsCographic ↔ M✶.IsGraphic := Iff.rfl

/-- A matroid `M` is graphic if and only if its dual `M✶` is cographic. -/
@[simp]
theorem isCographic_dual_iff {M : Matroid β} : M✶.IsCographic ↔ M.IsGraphic := by
  rw [isCographic_def, dual_dual]

/-- A matroid `M` is cographic if and only if its dual `M✶` is graphic. -/
@[simp]
theorem isGraphic_dual_iff {M : Matroid β} : M✶.IsGraphic ↔ M.IsCographic := Iff.rfl

/-- A matroid `M : Matroid β` is cographic if and only if it equals the bond matroid of a
multigraph on `β × Bool`. -/
theorem isCographic_iff_exists_bondMatroid {M : Matroid β} :
    M.IsCographic ↔ ∃ G : Graph (β × Bool) β, M = G.bondMatroid :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨G, by rw [Graph.bondMatroid_def, ← hG, dual_dual]⟩,
    fun ⟨G, hG⟩ ↦ ⟨G, by rw [hG, Graph.bondMatroid_dual]⟩⟩

private lemma finite_active_vertices (G : Graph α β) {t : Set β} (ht_sub : t ⊆ E(G))
    (ht_fin : t.Finite) : {v ∈ V(G) | ∃ e ∈ t, G.Inc e v}.Finite := by
  have : Finite t := ht_fin.to_subtype
  choose x y hxy using fun e : t ↦ G.exists_isLink_of_mem_edgeSet (ht_sub e.property)
  exact (finite_iUnion fun e : t ↦ (finite_singleton (y e)).insert (x e)).subset
    fun v ⟨_, e, het, hv⟩ ↦
      mem_iUnion.mpr ⟨⟨e, het⟩, by simpa using hv.eq_or_eq_of_isLink (hxy ⟨e, het⟩)⟩

private lemma edgeSet_induce_active (G : Graph α β) :
    E(G.induce {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}) = E(G) := by
  ext e; simp only [Graph.edgeSet_induce, mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem, fun he ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨x, y, hxy, ⟨hxy.left_mem, e, he, hxy.inc_left⟩,
    ⟨hxy.right_mem, e, he, hxy.inc_right⟩⟩

private lemma induce_active_cycleMatroid_eq (G : Graph α β) :
    (G.induce {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}).cycleMatroid = G.cycleMatroid := by
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph α β := G.induce W
  have hEH : E(H) = E(G) := edgeSet_induce_active G
  refine ext_indep (by rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground, hEH])
    fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground, hEH] at hIE
  rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, hEH,
    and_iff_right hIE, and_iff_right hIE]
  have hle : H.restrict I ≤ G.restrict I :=
    Graph.restrict_mono_left (Graph.induce_le (X := W) fun _ h ↦ h.1) I
  refine ⟨fun hF ↦ Graph.isForest_def.mpr fun _ p hp ↦ ?_, fun hF ↦ hF.anti hle⟩
  have hpH : ∀ e, e ∈ p.edges → e ∈ E(H.restrict I) := fun e he ↦ by
    rw [Graph.edgeSet_restrict, hEH]; exact p.edges_subset_edgeSet he
  exact Graph.isForest_def.mp hF (p.transfer hle hpH)
    ((Graph.Walk.isCycle_transfer hle p hpH).mpr hp)

private lemma map_cycleMatroid_eq_of_injOn {α' : Type*} (G : Graph α β) (f : α → α')
    (hf : InjOn f V(G)) : (G.map f).cycleMatroid = G.cycleMatroid := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground, Graph.edgeSet_map] at hIE
  rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, Graph.edgeSet_map,
    and_iff_right hIE, and_iff_right hIE]
  exact (
    { vertexEquiv := Equiv.Set.imageOfInjOn f V(G) hf
      edgeEquiv := Equiv.refl _
      map_isLink_iff := fun e u v ↦ by
        simp only [Graph.restrict_isLink, Graph.map_isLink, Relation.map_apply]
        exact ⟨fun ⟨heI, x, y, hxy, hfx, hfy⟩ ↦
            ⟨heI, hf hxy.left_mem u.property hfx ▸ hf hxy.right_mem v.property hfy ▸ hxy⟩,
          fun ⟨heI, huv⟩ ↦ ⟨heI, u.val, v.val, huv, rfl, rfl⟩⟩ } :
    Graph.Iso (G.restrict I) ((G.map f).restrict I)).isForest_iff

/-- **Universe-polymorphic bridge for graphic matroids**: the cycle matroid of any multigraph
`G : Graph α β` (on any vertex carrier `α`) satisfies `G.cycleMatroid.IsGraphic`. -/
theorem IsGraphic.of_cycleMatroid (G : Graph α β) : G.cycleMatroid.IsGraphic := by
  classical
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph α β := G.induce W
  rw [← induce_active_cycleMatroid_eq G]
  by_cases hE : E(G).Nonempty
  · obtain ⟨e₀, _⟩ := hE
    choose x y hxy using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
    let p : E(G) × Bool → W := fun q ↦
      if q.2 then ⟨y q.1, (hxy q.1).right_mem, q.1.val, q.1.property, (hxy q.1).inc_right⟩
      else ⟨x q.1, (hxy q.1).left_mem, q.1.val, q.1.property, (hxy q.1).inc_left⟩
    have hp : Surjective p := fun ⟨_, _, e, he, hv⟩ ↦
      (hv.eq_or_eq_of_isLink (hxy ⟨e, he⟩)).elim
        (fun h ↦ ⟨(⟨e, he⟩, false), Subtype.ext h.symm⟩)
        (fun h ↦ ⟨(⟨e, he⟩, true), Subtype.ext h.symm⟩)
    let emb : α → β × Bool := fun a ↦
      if ha : a ∈ W then let q := Function.surjInv hp ⟨a, ha⟩; (q.1.val, q.2) else (e₀, false)
    have hemb : InjOn emb V(H) := fun u hu v hv huv ↦ by
      simp only [emb, show u ∈ W from hu, show v ∈ W from hv, ↓reduceDIte,
        Prod.mk.injEq] at huv
      have hpu := congr_arg p (Prod.ext (Subtype.ext huv.1) huv.2 :
        Function.surjInv hp ⟨u, hu⟩ = Function.surjInv hp ⟨v, hv⟩)
      rw [Function.surjInv_eq hp, Function.surjInv_eq hp] at hpu
      exact congr_arg Subtype.val hpu
    exact ⟨H.map emb, (map_cycleMatroid_eq_of_injOn H emb hemb).symm⟩
  · have hEH : E(H) = ∅ := (edgeSet_induce_active G).trans (not_nonempty_iff_eq_empty.mp hE)
    refine ⟨Graph.noEdge ∅ β, ext_indep
      (by rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground, Graph.edgeSet_noEdge, hEH])
      fun I hI ↦ ?_⟩
    rw [Graph.cycleMatroid_ground, hEH] at hI
    obtain rfl : I = ∅ := subset_empty_iff.mp hI
    exact iff_of_true (empty_indep _) (empty_indep _)

/-- **Universe-polymorphic bridge for cographic matroids**: the bond matroid of any multigraph
`G : Graph α β` satisfies `G.bondMatroid.IsCographic`. -/
theorem IsCographic.of_bondMatroid (G : Graph α β) : G.bondMatroid.IsCographic := by
  rw [isCographic_def, Graph.bondMatroid_dual]; exact IsGraphic.of_cycleMatroid G

private lemma isGraphic_of_iso {M : Matroid α} {N : Matroid β} (e : M.Iso N) (hM : M.IsGraphic) :
    N.IsGraphic := by
  obtain ⟨G, rfl⟩ := hM
  let H : Graph (α × Bool) β :=
    { vertexSet := V(G), edgeSet := N.E
      IsLink := fun b u v ↦ ∃ hb : b ∈ N.E, G.IsLink (e.toEquiv.symm ⟨b, hb⟩).val u v
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨hb, h⟩ ↦ ⟨hb, h.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.left_eq_or_eq h₂
      edge_mem_iff_exists_isLink := fun b ↦ ⟨fun hb ↦ by
        obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet
          (by rw [← G.cycleMatroid_ground]; exact (e.toEquiv.symm ⟨b, hb⟩).property)
        exact ⟨u, v, hb, huv⟩, fun ⟨_, _, hb, _⟩ ↦ hb⟩
      left_mem_of_isLink := fun _ _ _ ⟨_, h⟩ ↦ h.left_mem }
  suffices hN : N = H.cycleMatroid from hN ▸ IsGraphic.of_cycleMatroid H
  refine ext_indep (by rw [Graph.cycleMatroid_ground]) fun J hJN ↦ ?_
  rw [← e.symm.indep_image_iff hJN, Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff,
    and_iff_right (G.cycleMatroid_ground ▸ e.symm.image_subset_ground J), and_iff_right hJN]
  have hmemJ : ∀ x : E(G.restrict (e.symm.image J)),
      (e.toEquiv ⟨x.val, G.cycleMatroid_ground.symm ▸ x.property.1⟩).val ∈ J := fun x ↦ by
    obtain ⟨_, ⟨⟨b, hbN⟩, hbJ, rfl⟩, hxval⟩ := x.property.2
    simpa [show (⟨x.val, G.cycleMatroid_ground.symm ▸ x.property.1⟩ : G.cycleMatroid.E) =
      e.toEquiv.symm ⟨b, hbN⟩ from Subtype.ext hxval.symm] using hbJ
  exact ({ vertexEquiv := Equiv.refl _
           edgeEquiv :=
             { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.val, G.cycleMatroid_ground.symm ▸ x.property.1⟩).val,
                 (e.toEquiv ⟨x.val, G.cycleMatroid_ground.symm ▸ x.property.1⟩).property, hmemJ x⟩
               invFun := fun y ↦ ⟨(e.toEquiv.symm ⟨y.val, y.property.1⟩).val,
                 G.cycleMatroid_ground ▸ (e.toEquiv.symm ⟨y.val, y.property.1⟩).property, by
                   rw [Iso.image_def, Iso.symm_toEquiv]
                   exact ⟨e.toEquiv.symm ⟨y.val, y.property.1⟩, ⟨⟨y.val, y.property.1⟩,
                       y.property.2, rfl⟩, rfl⟩⟩
               left_inv := fun _ ↦ Subtype.ext (by simp)
               right_inv := fun _ ↦ Subtype.ext (by simp) }
           map_isLink_iff := fun x u v ↦ by
             simp only [Graph.restrict_isLink, Equiv.coe_fn_mk, H]
             have hback : (e.toEquiv.symm ⟨(e.toEquiv ⟨x.val, G.cycleMatroid_ground.symm ▸
                 x.property.1⟩).val,
                 (e.toEquiv ⟨x.val, G.cycleMatroid_ground.symm ▸ x.property.1⟩).property⟩).val =
                     x.val :=
               congr_arg Subtype.val (e.toEquiv.symm_apply_apply _)
             exact ⟨fun ⟨_, _, hlink⟩ ↦ ⟨x.property.2, hback ▸ hlink⟩,
               fun ⟨_, hlink⟩ ↦ ⟨hmemJ x, (e.toEquiv _).property, hback.symm ▸ hlink⟩⟩ } :
    Graph.Iso (G.restrict (e.symm.image J)) (H.restrict J)).isForest_iff.symm

/-- Bundled matroid isomorphisms preserve being graphic. -/
theorem Iso.isGraphic_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsGraphic ↔ N.IsGraphic := ⟨isGraphic_of_iso e, isGraphic_of_iso e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves being graphic. -/
theorem IsIso.isGraphic_iff {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsGraphic ↔ N.IsGraphic := let ⟨e⟩ := h; e.isGraphic_iff

/-- Bundled matroid isomorphisms preserve being cographic. -/
theorem Iso.isCographic_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsCographic ↔ N.IsCographic := e.dual.isGraphic_iff

/-- Propositional matroid isomorphism (`IsIso`) preserves being cographic. -/
theorem IsIso.isCographic_iff {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsCographic ↔ N.IsCographic := let ⟨e⟩ := h; e.isCographic_iff

/-- Every free matroid `freeOn E` is graphic (realized by a disjoint matching of edges). -/
@[simp] theorem isGraphic_freeOn (E : Set β) : (freeOn E).IsGraphic := by
  let G : Graph (β × Bool) β :=
    { vertexSet := {p : β × Bool | p.1 ∈ E}, edgeSet := E
      IsLink := fun e u v ↦
        e ∈ E ∧ ((u = (e, false) ∧ v = (e, true)) ∨ (u = (e, true) ∧ v = (e, false)))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨he, h⟩ ↦
        ⟨he, h.elim (fun p ↦ Or.inr p.symm) (fun p ↦ Or.inl p.symm)⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun he ↦ ⟨(e, false), (e, true), he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
      left_mem_of_isLink := fun _ _ _ ⟨he, h⟩ ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact he }
  refine ⟨G, ext_indep (by rw [freeOn_ground, Graph.cycleMatroid_ground]) fun I hIE ↦ ?_⟩
  rw [freeOn_ground] at hIE; rw [freeOn_indep_iff, Graph.cycleMatroid_indep_iff, and_iff_right hIE]
  refine iff_of_true hIE (Graph.isForest_iff_forall_isBridge.mpr fun e heI ↦
    Graph.isBridge_iff_exists_not_reachable_deleteEdges.mpr
      ⟨(e, false), (e, true), ⟨heI.2, hIE heI.2, Or.inl ⟨rfl, rfl⟩⟩, fun hreach ↦ ?_⟩)
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  cases p with
  | cons f hf _ =>
    rcases hf.1.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hf.2 (by simp [show f = e from congr_arg Prod.fst h1.symm])
    · exact Bool.false_ne_true (congr_arg Prod.snd h1)

/-- Every free matroid `freeOn E` is cographic (its dual `loopyOn E` is the cycle matroid of an
all-loop bouquet on a single vertex). -/
@[simp] theorem isCographic_freeOn (E : Set β) : (freeOn E).IsCographic := by
  rw [isCographic_def, freeOn_dual_eq]
  let G : Graph Unit β :=
    { vertexSet := Set.univ, edgeSet := E, IsLink := fun e _ _ ↦ e ∈ E
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ _ _ ↦ Or.inl rfl
      edge_mem_iff_exists_isLink := fun _ ↦ ⟨fun h ↦ ⟨(), (), h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  suffices h : loopyOn E = G.cycleMatroid from h ▸ IsGraphic.of_cycleMatroid G
  refine ext_indep (by rw [loopyOn_ground, Graph.cycleMatroid_ground]) fun I hIE ↦ ?_
  rw [loopyOn_ground] at hIE; rw [loopyOn_indep_iff]
  refine ⟨fun h ↦ h ▸ empty_indep _, fun hI ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨e, heI⟩ := ne_empty_iff_nonempty.mp hne
  exact (Graph.cycleMatroid_indep_iff.mp hI).2.loopless.not_isLoopAt e () ⟨heI, hIE heI⟩

/-! #### Signed Vertex–Edge Incidence Matrix and Regularity of Graphic Matroids -/

private lemma neg_one_pow_mem_signType (n : ℕ) :
    ((-1 : ℤ) ^ n) ∈ Set.range (SignType.cast : SignType → ℤ) :=
  (Nat.even_or_odd n).elim (fun h ↦ ⟨1, by simp [h.neg_one_pow]⟩)
    (fun h ↦ ⟨-1, by simp [h.neg_one_pow]⟩)

private lemma det_eq_zero_of_sum_col_eq_zero {k : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin k) ℤ)
    (hsum : ∀ j : Fin k, ∑ i : Fin k, B i j = 0) : B.det = 0 := by
  apply Int.cast_injective (α := ℚ); change (Int.castRingHom ℚ) B.det = 0; rw [RingHom.map_det]
  refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli ↦ ?_
  have h0 : ∑ i : Fin k, (1 : ℚ) • (B.map (Int.cast : ℤ → ℚ)).row i = 0 := by
    ext j; simp only [Finset.sum_apply, one_smul, Pi.zero_apply, Matrix.row_apply, Matrix.map_apply]
    simpa using congr_arg (Int.cast : ℤ → ℚ) (hsum j)
  exact one_ne_zero
    (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0 ⟨0, hk⟩ (Finset.mem_univ _))

private lemma isTotallyUnimodular_of_col_eq_zero_or_single_sub_single {m n : Type*} [DecidableEq m]
    (A : Matrix m n ℤ)
    (hcol : ∀ j : n, (∀ i, A i j = 0) ∨
      ∃ u v : m, u ≠ v ∧ ∀ i, A i j = (if i = u then 1 else 0) - (if i = v then 1 else 0)) :
    A.IsTotallyUnimodular := by
  intro k; induction k with
  | zero => intro _ _ _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix f g
    by_cases hzero : ∃ j : Fin (k + 1), ∀ i : Fin (k + 1), B i j = 0
    · obtain ⟨j, hj⟩ := hzero
      exact ⟨0, by simpa using (Matrix.det_eq_zero_of_column_eq_zero j hj).symm⟩
    · by_cases hone : ∃ j i : Fin (k + 1),
          (B i j = 1 ∨ B i j = -1) ∧ ∀ i' : Fin (k + 1), i' ≠ i → B i' j = 0
      · obtain ⟨j, i, hBij, hrest⟩ := hone
        rw [Matrix.det_succ_column B j, Finset.sum_eq_single i
          (fun i' _ hi' ↦ by simp [hrest i' hi']) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        have hih := ih (f ∘ i.succAbove) (g ∘ j.succAbove)
          (hf.comp i.succAbove_right_injective) (hg.comp j.succAbove_right_injective)
        have hsign : B i j ∈ Set.range (SignType.cast : SignType → ℤ) :=
          hBij.elim (fun h ↦ ⟨1, by simp [h]⟩) (fun h ↦ ⟨-1, by simp [h]⟩)
        change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        exact mul_mem (mul_mem (neg_one_pow_mem_signType ((i : ℕ) + (j : ℕ))) hsign) hih
      · refine ⟨0, ?_⟩; rw [SignType.coe_zero, eq_comm]
        refine det_eq_zero_of_sum_col_eq_zero (Nat.succ_pos k) B fun j ↦ ?_
        rcases hcol (g j) with hall0 | ⟨u, v, huv, hgj⟩
        · exact (hzero ⟨j, fun i ↦ hall0 (f i)⟩).elim
        · have hfind : ∀ (w w' : m) (s : ℤ), (s = 1 ∨ s = -1) → w ≠ w' →
              (∀ i, B i j = s * ((if f i = w then 1 else 0) - (if f i = w' then 1 else 0))) →
              ∃ i, f i = w := fun w w' s hs hww hB ↦ by
            by_contra hnw; push Not at hnw
            by_cases hw' : ∃ i, f i = w'
            · obtain ⟨iw, hiw⟩ := hw'
              exact hone ⟨j, iw, hs.elim (fun h ↦ Or.inr (by simp [hB, hiw, hww.symm, h]))
                (fun h ↦ Or.inl (by simp [hB, hiw, hww.symm, h])), fun i' hi' ↦ by
                  simp [hB, hnw i', show f i' ≠ w' from fun h ↦ hi' (hf (h.trans hiw.symm))]⟩
            · push Not at hw'; exact hzero ⟨j, fun i ↦ by simp [hB, hnw i, hw' i]⟩
          obtain ⟨iu, hiu⟩ := hfind u v 1 (Or.inl rfl) huv (fun i ↦ by simp [B, hgj])
          obtain ⟨iv, hiv⟩ := hfind v u (-1) (Or.inr rfl) huv.symm
            (fun i ↦ by change A (f i) (g j) = _; rw [hgj]; ring)
          have hterm : ∀ i, B i j =
              (if i = iu then (1 : ℤ) else 0) - (if i = iv then 1 else 0) := fun i ↦ by
            have h1 : f i = u ↔ i = iu := ⟨fun h ↦ hf (h.trans hiu.symm), (· ▸ hiu)⟩
            have h2 : f i = v ↔ i = iv := ⟨fun h ↦ hf (h.trans hiv.symm), (· ▸ hiv)⟩
            change A (f i) (g j) = _; rw [hgj, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
          simp [hterm]

private lemma walk_incidence_combination [DecidableEq α] [DecidableEq β]
    {W : Set α} {H : Graph α β} [DecidablePred (· ∈ E(H))] {I : Set β} (hIE : I ⊆ E(H))
    (hd tl : E(H) → W) (hlink : ∀ e : E(H), H.IsLink e.val (tl e).val (hd e).val)
    {a b : α} (p : (H.restrict I).Walk a b) (hp : p.IsTrail) :
    ∃ c : β → ℚ, (∀ e ∈ p.edges, c e = 1 ∨ c e = -1) ∧
      ∀ v : W, ∑ e ∈ p.edges.toFinset,
        c e * (if he : e ∈ E(H) then
          (if v = hd ⟨e, he⟩ then (1 : ℚ) else 0) - (if v = tl ⟨e, he⟩ then 1 else 0)
        else 0) = (if v.val = b then 1 else 0) - (if v.val = a then 1 else 0) := by
  induction p with
  | nil => exact ⟨0, fun _ h ↦ by simp at h, fun _ ↦ by simp⟩
  | @cons a x b f hf q ih =>
    have hfE : f ∈ E(H) := hIE hf.1
    have hnodup : (f :: q.edges).Nodup := by
      simpa only [Graph.Walk.edges_cons] using (Graph.Walk.isTrail_def _).mp hp
    have hf_not_q : f ∉ q.edges := (List.nodup_cons.mp hnodup).1
    obtain ⟨cq, hcq_mem, hcq_sum⟩ :=
      ih ((Graph.Walk.isTrail_def _).mpr (List.nodup_cons.mp hnodup).2)
    let sg : ℚ := if a = (tl ⟨f, hfE⟩).val ∧ x = (hd ⟨f, hfE⟩).val then 1 else -1
    have hsg_val : ∀ v : W,
        sg * ((if v = hd ⟨f, hfE⟩ then (1 : ℚ) else 0) -
          (if v = tl ⟨f, hfE⟩ then 1 else 0)) =
        (if v.val = x then 1 else 0) - (if v.val = a then 1 else 0) := fun v ↦ by
      have hiff : ∀ (u : W) (z : α), z = u.val → ((v = u) ↔ v.val = z) := fun u z h ↦
        h ▸ Subtype.ext_iff
      by_cases hcond : a = (tl ⟨f, hfE⟩).val ∧ x = (hd ⟨f, hfE⟩).val
      · simp only [sg, hcond, and_self, ↓reduceIte, one_mul,
          if_congr (hiff _ _ hcond.2) rfl rfl, if_congr (hiff _ _ hcond.1) rfl rfl]
      · rcases hf.2.eq_and_eq_or_eq_and_eq (hlink ⟨f, hfE⟩) with h | ⟨ha, hx⟩
        · exact (hcond h).elim
        · simp only [sg, hcond, ↓reduceIte, neg_mul, one_mul, neg_sub,
            if_congr (hiff _ _ ha) rfl rfl, if_congr (hiff _ _ hx) rfl rfl]
    refine ⟨fun e ↦ if e = f then sg else cq e, fun e he ↦ ?_, fun v ↦ ?_⟩
    · rcases List.mem_cons.mp (by simpa using he) with rfl | heq
      · simp only [↓reduceIte, sg]; split_ifs <;> simp
      · simpa [show e ≠ f from fun h ↦ hf_not_q (h ▸ heq)] using hcq_mem e heq
    · rw [Graph.Walk.edges_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hf_not_q),
        (Finset.sum_congr rfl fun e he ↦ by
          simp [show e ≠ f from fun h ↦ hf_not_q (h ▸ List.mem_toFinset.mp he)]).trans
          (hcq_sum v)]
      simp only [↓reduceIte, hfE, ↓reduceDIte]; rw [hsg_val v]; ring

private lemma exists_unique_inc_of_finite_forest {H : Graph α β} {t : Set β}
    (ht_sub : t ⊆ E(H)) (ht_fin : t.Finite) (ht_ne : t.Nonempty) (hF : (H.restrict t).IsForest) :
    ∃ v ∈ V(H), ∃! e, e ∈ t ∧ H.Inc e v := by
  classical
  let W : Set α := {v ∈ V(H) | ∃ e ∈ t, H.Inc e v}
  have hWfin : W.Finite := finite_active_vertices H ht_sub ht_fin
  let K : Graph α β := (H.restrict t).induce W
  have hEK : E(K) = t := by
    ext e; simp only [K, Graph.edgeSet_induce, Graph.restrict_isLink, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, ⟨het, _⟩, _, _⟩ ↦ het, fun het ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (ht_sub het)
    exact ⟨x, y, ⟨het, hxy⟩, ⟨hxy.left_mem, e, het, hxy.inc_left⟩,
      ⟨hxy.right_mem, e, het, hxy.inc_right⟩⟩
  have hK_for : K.IsForest := hF.anti (Graph.induce_le fun _ h ↦ h.1)
  have : Finite V(K) := hWfin.to_subtype; have : Finite E(K) := (hEK ▸ ht_fin).to_subtype
  let _ : Fintype V(K) := hWfin.fintype
  have hc_pos : 1 ≤ K.componentCount := by
    obtain ⟨e, het⟩ := ht_ne
    obtain ⟨x, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet (ht_sub het)
    have : Nonempty K.toSimpleGraph.ConnectedComponent :=
      ⟨K.toSimpleGraph.connectedComponentMk ⟨x, hxy.left_mem, e, het, hxy.inc_left⟩⟩
    have : Finite K.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ K.connectedComponentEquiv
    rw [Graph.componentCount_eq_natCard_toSimpleGraph]; exact Nat.card_pos
  have hfor_eq := hK_for.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hsum := K.sum_degree_eq_two_mul_ncard_edgeSet
  have hcardV : Fintype.card V(K) = V(K).ncard := Set.fintypeCard_eq_ncard V(K)
  obtain ⟨v, hv_lt⟩ : ∃ v : V(K), K.degree v.val < 2 := by_contra fun hall ↦ by
    push Not at hall
    have hge : 2 * Fintype.card V(K) ≤ ∑ v : V(K), K.degree v.val :=
      (by simp [mul_comm] : 2 * Fintype.card V(K) = ∑ _v : V(K), 2).trans_le
        (Finset.sum_le_sum fun v _ ↦ hall v)
    omega
  have hinc_iff : ∀ e, K.Inc e v.val ↔ e ∈ t ∧ H.Inc e v.val := fun e ↦
    ⟨fun ⟨w, ⟨het, hvw⟩, _, _⟩ ↦ ⟨het, w, hvw⟩, fun ⟨het, w, hvw⟩ ↦
      ⟨w, ⟨het, hvw⟩, v.property, ⟨hvw.right_mem, e, het, hvw.inc_right⟩⟩⟩
  have hinc_fin : (K.incidenceSet v.val).Finite := (hEK ▸ ht_fin).subset fun _ h ↦ h.edge_mem
  have hdeg_ne0 : K.degree v.val ≠ 0 := fun h0 ↦ by
    rw [K.degree_eq_zero_iff hinc_fin] at h0; obtain ⟨-, e₀, he₀t, he₀v⟩ := v.property
    exact notMem_empty e₀ (h0 ▸ (hinc_iff e₀).mpr ⟨he₀t, he₀v⟩)
  obtain ⟨⟨e₀, he₀_inc, he₀_uniq⟩, _⟩ :=
    Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp
      ((K.isLeaf_iff_degree_eq_one hinc_fin).mpr (by omega))
  exact ⟨v.val, v.property.1, e₀, (hinc_iff e₀).mp he₀_inc,
    fun e he ↦ he₀_uniq e ((hinc_iff e).mpr he)⟩

/-- **Regularity of Graphic Matroids**: the cycle matroid of any multigraph `G` with finitely many
edges is regular (realized by a totally unimodular signed vertex--edge incidence matrix). -/
theorem cycleMatroid_isRegular (G : Graph α β) [Finite E(G)] : G.cycleMatroid.IsRegular := by
  classical
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph α β := G.induce W
  rw [← induce_active_cycleMatroid_eq G]
  have : Finite W := (finite_active_vertices G Subset.rfl (Set.toFinite E(G))).to_subtype
  choose tl hd hlink using fun e : E(H) ↦
    let ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.property
    (⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy⟩ : ∃ x y : W, H.IsLink e.val x.val y.val)
  let A : Matrix W β ℤ := Matrix.of fun v e ↦
    if he : e ∈ E(H) then
      (if v = hd ⟨e, he⟩ then 1 else 0) - (if v = tl ⟨e, he⟩ then 1 else 0)
    else 0
  have hTU : A.IsTotallyUnimodular :=
    isTotallyUnimodular_of_col_eq_zero_or_single_sub_single A fun e ↦ by
      by_cases he : e ∈ E(H)
      · by_cases hloop : hd ⟨e, he⟩ = tl ⟨e, he⟩
        · exact Or.inl fun v ↦ by simp [A, he, hloop]
        · exact Or.inr ⟨hd ⟨e, he⟩, tl ⟨e, he⟩, hloop, fun v ↦ by simp [A, he]⟩
      · exact Or.inl fun v ↦ by simp [A, he]
  suffices hEq : H.cycleMatroid = vectorMatroid ℚ (fun e v ↦ (A v e : ℚ)) E(H) by
    rw [hEq]; exact isRegular_vectorMatroid_of_isTotallyUnimodular hTU E(H)
  refine ext_indep (by rw [Graph.cycleMatroid_ground, vectorMatroid_ground]) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground] at hIE
  rw [Graph.cycleMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun hF ↦ linearIndependent_iff'.mpr fun s c hsum e₀ he₀s ↦
      by_contra fun hc₀ ↦ ?_, fun hli ↦ Graph.isForest_def.mpr fun _ p hp ↦ ?_⟩
  · let supp : Finset I := s.filter fun e ↦ c e ≠ 0
    let t : Set β := (↑) '' (supp : Set I)
    have ht_for : (H.restrict t).IsForest :=
      hF.anti (H.restrict_mono_right (by rintro _ ⟨e, -, rfl⟩; exact e.property))
    obtain ⟨v, hvW, e₁, ⟨⟨x₁, hx₁_supp, rfl⟩, he₁_inc⟩, he₁_uniq⟩ :=
      exists_unique_inc_of_finite_forest (by rintro _ ⟨e, -, rfl⟩; exact hIE e.property)
        (supp.finite_toSet.image Subtype.val)
        ⟨e₀.val, e₀, Finset.mem_filter.mpr ⟨he₀s, hc₀⟩, rfl⟩ ht_for
    have hval := congr_fun hsum ⟨v, hvW⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hsum_supp : ∑ e ∈ supp, c e * (A ⟨v, hvW⟩ e.val : ℚ) = 0 := by
      have h0 : ∑ e ∈ s.filter (fun e ↦ ¬ c e ≠ 0), c e * (A ⟨v, hvW⟩ e.val : ℚ) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by rw [not_not.mp (Finset.mem_filter.mp he).2, zero_mul]
      rw [← hval, ← Finset.sum_filter_add_sum_filter_not s (fun e ↦ c e ≠ 0), h0, add_zero]
    rw [Finset.sum_eq_single x₁ (fun e he hne ↦ by
      have heH : e.val ∈ E(H) := hIE e.property
      have hni : ¬ H.Inc e.val v :=
        fun hinc ↦ hne (Subtype.ext (he₁_uniq e.val ⟨⟨e, he, rfl⟩, hinc⟩))
      simp [A, heH,
        show (⟨v, hvW⟩ : W) ≠ hd ⟨e.val, heH⟩ from fun h ↦
          hni (by rw [show v =
              _ from congr_arg Subtype.val h]; exact (hlink ⟨e.val, heH⟩).inc_right),
        show (⟨v, hvW⟩ : W) ≠ tl ⟨e.val, heH⟩ from fun h ↦
          hni (by rw [show v =
              _ from congr_arg Subtype.val h]; exact (hlink ⟨e.val, heH⟩).inc_left)])
      (fun h ↦ (h hx₁_supp).elim), mul_eq_zero] at hsum_supp
    have hA0 : (A ⟨v, hvW⟩ x₁.val : ℚ) = 0 :=
      hsum_supp.resolve_left (Finset.mem_filter.mp hx₁_supp).2
    have hx₁H : x₁.val ∈ E(H) := hIE x₁.property
    have hnl : hd ⟨x₁.val, hx₁H⟩ ≠ tl ⟨x₁.val, hx₁H⟩ := fun heq ↦
      ht_for.loopless.not_isLoopAt x₁.val _ ⟨⟨x₁, hx₁_supp, rfl⟩, heq ▸ hlink _⟩
    rcases he₁_inc.eq_or_eq_of_isLink (hlink ⟨x₁.val, hx₁H⟩) with hv_tl | hv_hd
    · simp [A, hx₁H, show (⟨v, hvW⟩ : W) = tl _ from Subtype.ext hv_tl, hnl.symm] at hA0
    · simp [A, hx₁H, show (⟨v, hvW⟩ : W) = hd _ from Subtype.ext hv_hd, hnl] at hA0
  · obtain ⟨c, hc_mem, hc_sum⟩ := walk_incidence_combination hIE hd tl hlink p hp.isTrail
    let sp : Finset I := p.edges.toFinset.subtype (· ∈ I)
    have hsum0 : ∑ e ∈ sp, c e.val • (fun v : W ↦ (A v e.val : ℚ)) = 0 := by
      ext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← (by simpa [A, sub_self, apply_dite (Int.cast : ℤ → ℚ)] using hc_sum v :
        ∑ e ∈ p.edges.toFinset, c e * (A v e : ℚ) = 0)]
      exact Finset.sum_bij (fun e _ ↦ e.val) (fun e he ↦ Finset.mem_subtype.mp he)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (p.edges_subset_edgeSet (List.mem_toFinset.mp he)).2⟩,
          Finset.mem_subtype.mpr he, rfl⟩) (fun _ _ ↦ rfl)
    obtain ⟨f, hf_edges⟩ := List.exists_mem_of_ne_nil p.edges fun hnil ↦
      hp.not_nil (Graph.Walk.length_eq_zero_iff.mp (by simpa using congr_arg List.length hnil))
    have hcf0 : c f = 0 := linearIndependent_iff'.mp hli sp (fun e ↦ c e.val) hsum0
      ⟨f, (p.edges_subset_edgeSet hf_edges).2⟩
      (Finset.mem_subtype.mpr (List.mem_toFinset.mpr hf_edges))
    rcases hc_mem f hf_edges with h1 | h1 <;> linarith

/-- **Regularity of Cographic Matroids**: the bond matroid of any multigraph `G` with finitely many
edges is regular. -/
theorem bondMatroid_isRegular (G : Graph α β) [Finite E(G)] : G.bondMatroid.IsRegular := by
  rw [Graph.bondMatroid_def]; exact (cycleMatroid_isRegular G).dual

/-- Every finite graphic matroid is regular. -/
theorem IsGraphic.isRegular {M : Matroid β} [M.Finite] (hM : M.IsGraphic) : M.IsRegular := by
  obtain ⟨G, rfl⟩ := hM
  have : Finite E(G) := (G.cycleMatroid_ground ▸ ‹G.cycleMatroid.Finite›.ground_finite).to_subtype
  exact cycleMatroid_isRegular G

/-- Every finite cographic matroid is regular. -/
theorem IsCographic.isRegular {M : Matroid β} [M.Finite] (hM : M.IsCographic) : M.IsRegular :=
  isRegular_dual_iff.mp (IsGraphic.isRegular hM)

end GraphicAndCographic

/-! ### 3. The 10-Element Regular Matroid $R_{10}$ -/

section MatroidR10

/-- The symmetric `5 × 5` circulant integer block of the standard representation `[I₅ | B]` of
the 10-element regular matroid $R_{10}$. -/
def matroidR10Block : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ if i = j then -1 else if j = i + 1 ∨ i = j + 1 then 1 else 0

/-- The standard `5 × 10` totally unimodular integer matrix `[I₅ | matroidR10Block]` of $R_{10}$. -/
def matroidR10Matrix : Matrix (Fin 5) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    if h : j.val < 5 then if i.val =
        j.val then 1 else 0 else matroidR10Block i ⟨j.val - 5, by omega⟩

private def fin5Pairs : Fin 10 → Fin 2 → Fin 5
  | 0 => ![0, 1] | 1 => ![0, 2] | 2 => ![0, 3] | 3 => ![0, 4] | 4 => ![1, 2]
  | 5 => ![1, 3] | 6 => ![1, 4] | 7 => ![2, 3] | 8 => ![2, 4] | 9 => ![3, 4]

private def fin5Triples : Fin 10 → Fin 3 → Fin 5
  | 0 => ![0, 1, 2] | 1 => ![0, 1, 3] | 2 => ![0, 1, 4] | 3 => ![0, 2, 3] | 4 => ![0, 2, 4]
  | 5 => ![0, 3, 4] | 6 => ![1, 2, 3] | 7 => ![1, 2, 4] | 8 => ![1, 3, 4] | 9 => ![2, 3, 4]

private def fin5Quads : Fin 5 → Fin 4 → Fin 5
  | 0 => ![1, 2, 3, 4] | 1 => ![0, 2, 3, 4] | 2 => ![0, 1, 3, 4]
  | 3 => ![0, 1, 2, 4] | 4 => ![0, 1, 2, 3]

private lemma det_submatrix_perm_mem_signType {k : ℕ} {A : Matrix (Fin 5) (Fin 5) ℤ}
    {f g : Fin k → Fin 5} (σ τ : Equiv.Perm (Fin k))
    (h : (A.submatrix (f ∘ σ) (g ∘ τ)).det ∈ Set.range (SignType.cast : SignType → ℤ)) :
    (A.submatrix f g).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  change (((A.submatrix f g).submatrix σ id).submatrix id τ).det ∈ _ at h
  rw [Matrix.det_permute', Matrix.det_permute] at h; obtain ⟨s, hs⟩ := h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
    first | exact ⟨s, by simpa [h1, h2] using hs⟩ | exact ⟨-s, by simp [hs, h1, h2]⟩

private lemma exists_perm_strictMono {k : ℕ} {f : Fin k → Fin 5} (hf : f.Injective) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  let S : Finset (Fin 5) := Finset.univ.image f
  let o : Fin k ≃o S :=
    S.orderIsoOfFin (by rw [Finset.card_image_of_injective _ hf, Finset.card_fin])
  choose g hg using fun i : Fin k ↦ (Finset.mem_image.mp (o i).property).imp fun _ h ↦ h.2
  have hginj : g.Injective := fun a b hab ↦
    o.injective (Subtype.ext (by rw [← hg a, ← hg b, hab]))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun a b hab ↦ by
    change f (g a) < f (g b); rw [hg a, hg b]; exact o.strictMono hab⟩

/-- The `5 × 5` circulant block `matroidR10Block` of $R_{10}$ is totally unimodular. -/
theorem isTotallyUnimodular_matroidR10Block : matroidR10Block.IsTotallyUnimodular := by
  intro k f g hf hg
  have hk : k ≤ 5 := by simpa using Fintype.card_le_of_injective f hf
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono hf
  obtain ⟨τ, hτ⟩ := exists_perm_strictMono hg
  refine det_submatrix_perm_mem_signType σ τ ?_
  rw [show ∀ z : ℤ,
      z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ z = -1 ∨ z = 0 ∨ z = 1 from
    fun z ↦ ⟨fun ⟨s, hs⟩ ↦ hs ▸ by cases s <;> simp, fun h ↦ by
      rcases h with rfl | rfl | rfl <;> [exact ⟨-1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩]
  match k with
  | 0 => simp
  | 1 =>
    simpa [Matrix.det_fin_one] using (by
      intro a b; simp only [matroidR10Block, Matrix.of_apply]; revert a b; decide : ∀ a b : Fin 5,
        matroidR10Block a b = -1 ∨ matroidR10Block a b = 0 ∨ matroidR10Block a b = 1)
      ((f ∘ σ) 0) ((g ∘ τ) 0)
  | 2 =>
    have hsm : ∀ h : Fin 2 → Fin 5, StrictMono h → ∃ p : Fin 10, h = fin5Pairs p :=
      fun h hh ↦ by
        obtain ⟨p, h0, h1⟩ := (by decide : ∀ a b : Fin 5, a < b → ∃ p : Fin 10,
          fin5Pairs p 0 = a ∧ fin5Pairs p 1 = b) _ _ (hh (by decide : (0 : Fin 2) < 1))
        exact ⟨p, funext fun i ↦ by fin_cases i <;> [exact h0.symm; exact h1.symm]⟩
    obtain ⟨p, hp⟩ := hsm _ hσ; obtain ⟨q, hq⟩ := hsm _ hτ; rw [hp, hq]
    exact (by
      intro a b; rw [Matrix.det_fin_two]
      simp only [matroidR10Block, Matrix.submatrix_apply, Matrix.of_apply]; revert a b; decide :
      ∀ a b : Fin 10, let d := (matroidR10Block.submatrix (fin5Pairs a) (fin5Pairs b)).det
        d = -1 ∨ d = 0 ∨ d = 1) p q
  | 3 =>
    have hsm : ∀ h : Fin 3 → Fin 5, StrictMono h → ∃ p : Fin 10, h = fin5Triples p :=
      fun h hh ↦ by
        obtain ⟨p, h0, h1, h2⟩ := (by decide : ∀ a b c : Fin 5, a < b → b < c →
          ∃ p : Fin 10, fin5Triples p 0 = a ∧ fin5Triples p 1 = b ∧ fin5Triples p 2 = c)
          _ _ _ (hh (by decide : (0 : Fin 3) < 1)) (hh (by decide : (1 : Fin 3) < 2))
        exact ⟨p, funext fun i ↦ by
          fin_cases i <;> [exact h0.symm; exact h1.symm; exact h2.symm]⟩
    obtain ⟨p, hp⟩ := hsm _ hσ; obtain ⟨q, hq⟩ := hsm _ hτ; rw [hp, hq]
    exact (by
      intro a b; rw [Matrix.det_fin_three]
      simp only [matroidR10Block, Matrix.submatrix_apply, Matrix.of_apply]; revert a b; decide :
      ∀ a b : Fin 10, let d := (matroidR10Block.submatrix (fin5Triples a) (fin5Triples b)).det
        d = -1 ∨ d = 0 ∨ d = 1) p q
  | 4 =>
    have hsm : ∀ h : Fin 4 → Fin 5, StrictMono h → ∃ r : Fin 5, h = fin5Quads r :=
      fun h hh ↦ by
        have := hh (by decide : (0 : Fin 4) < 1); have := hh (by decide : (1 : Fin 4) < 2)
        have := hh (by decide : (2 : Fin 4) < 3); have := (h 3).isLt
        obtain ⟨r, hr⟩ : ∃ r : Fin 5, r.val =
            10 - ((h 0).val + (h 1).val + (h 2).val + (h 3).val) :=
          ⟨⟨10 - ((h 0).val + (h 1).val + (h 2).val + (h 3).val), by omega⟩, rfl⟩
        exact ⟨r, funext fun i ↦ Fin.ext (by
          fin_cases r <;> fin_cases i <;> simp [fin5Quads] at hr ⊢ <;> omega)⟩
    obtain ⟨r, hr⟩ := hsm _ hσ; obtain ⟨c, hc⟩ := hsm _ hτ; rw [hr, hc]
    exact (by
      intro r c; dsimp only; rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
        Fin.val_two, Matrix.det_fin_three, Matrix.submatrix_apply, matroidR10Block, Matrix.of_apply]
      revert r c; decide :
      ∀ r c : Fin 5, let d := (matroidR10Block.submatrix (fin5Quads r) (fin5Quads c)).det
        d = -1 ∨ d = 0 ∨ d = 1) r c
  | 5 =>
    have hsm : ∀ h : Fin 5 → Fin 5, StrictMono h → h = id := fun h hh ↦ funext fun i ↦ by
      have := hh (by decide : (0 : Fin 5) < 1); have := hh (by decide : (1 : Fin 5) < 2)
      have := hh (by decide : (2 : Fin 5) < 3); have := hh (by decide : (3 : Fin 5) < 4)
      have := (h 4).isLt; fin_cases i <;> exact Fin.ext (by dsimp; omega)
    rw [hsm _ hσ, hsm _ hτ, Matrix.submatrix_id_id, show matroidR10Block.det = 1 by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
        Fin.val_two, matroidR10Block, Matrix.of_apply, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      decide]
    exact Or.inr (Or.inr rfl)
  | n + 6 => omega

/-- The `5 × 10` representation matrix `matroidR10Matrix = [I₅ | matroidR10Block]` of $R_{10}$ is
totally unimodular. -/
theorem isTotallyUnimodular_matroidR10Matrix : matroidR10Matrix.IsTotallyUnimodular := by
  let e10 : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
    { toFun := Sum.elim (fun k ↦ ⟨k.val, by omega⟩) (fun k ↦ ⟨k.val + 5, by omega⟩)
      invFun := fun j ↦
        if h : j.val < 5 then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - 5, by omega⟩
      left_inv := fun x ↦ by cases x <;> simp [show ∀ k : Fin 5, ¬(k.val + 5 < 5) by omega]
      right_inv := fun j ↦ by
        by_cases hj : j.val < 5 <;> [simp [hj]; exact Fin.ext (by simp [hj]; omega)] }
  have heq : matroidR10Matrix =
      (Matrix.fromCols (1 : Matrix (Fin 5) (Fin 5) ℤ) matroidR10Block).reindex
        (Equiv.refl (Fin 5)) e10 := by
    ext i j; simp only [matroidR10Matrix, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, e10, Equiv.coe_fn_symm_mk]
    by_cases hj : j.val < 5 <;> simp [hj, Matrix.one_apply, Fin.ext_iff]
  rw [heq]; exact isTotallyUnimodular_matroidR10Block.one_fromCols.reindex _ _

/-- The canonical 10-element regular matroid $R_{10}$ on `Fin 10`, represented over `ℚ` (and hence
over every field) by the totally unimodular matrix `matroidR10Matrix`. -/
noncomputable def matroidR10 : Matroid (Fin 10) :=
  vectorMatroid ℚ (fun e i ↦ (matroidR10Matrix i e : ℚ)) Set.univ

/-- The ground set of `matroidR10` is `Set.univ`. -/
@[simp, grind =]
theorem matroidR10_ground : matroidR10.E = Set.univ := rfl

/-- The matroid $R_{10}$ is regular. -/
theorem isRegular_matroidR10 : matroidR10.IsRegular :=
  isRegular_vectorMatroid_of_isTotallyUnimodular isTotallyUnimodular_matroidR10Matrix Set.univ

/-- The matroid $R_{10}$ is binary. -/
theorem isBinary_matroidR10 : matroidR10.IsBinary := isRegular_matroidR10.isBinary

private lemma matroidR10_eq_zmod2 :
    matroidR10 = vectorMatroid (ZMod 2) (fun e i ↦ (matroidR10Matrix i e : ZMod 2)) Set.univ :=
  vectorMatroid_int_eq_of_isTotallyUnimodular isTotallyUnimodular_matroidR10Matrix Set.univ (ZMod 2)

/-- The matroid $R_{10}$ has rank `5`. -/
theorem matroidR10_rank : matroidR10.rank = 5 := by
  have hspan : Submodule.span ℚ ((fun e i ↦ (matroidR10Matrix i e : ℚ)) '' Set.univ) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      rw [show v = ∑ k : Fin 5,
          v k • (fun i : Fin 5 ↦ (matroidR10Matrix i ⟨k.val, by omega⟩ : ℚ)) by
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matroidR10Matrix,
          Matrix.of_apply, Fin.is_lt, ↓reduceDIte]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Fin.ext_iff.not.mp hki.symm])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k.val, by omega⟩, trivial, rfl⟩)
  rw [matroidR10, vectorMatroid_rank_eq_finrank, hspan, finrank_top, Module.finrank_fin_fun]

/-- Every subset of `Fin 10` of cardinality at most `3` is independent in $R_{10}$ (in particular,
$R_{10}$ has no loops, parallel pairs, or 3-circuits). -/
theorem matroidR10_indep_of_ncard_le_three {I : Set (Fin 10)} (hI : I.ncard ≤ 3) :
    matroidR10.Indep I := by
  classical
  rw [matroidR10_eq_zmod2, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  let v : Fin 10 → Fin 5 → ZMod 2 := fun e i ↦ (matroidR10Matrix i e : ZMod 2)
  refine linearIndependent_iff'.mpr fun s c hsum x₀ hx₀ ↦ by_contra fun hc₀ ↦ ?_
  let supp : Finset I := s.filter fun x ↦ c x ≠ 0
  have hsum_supp : ∑ x ∈ supp, v x.val = 0 := by
    have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ c x ≠ 0), c x • v x.val = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
    rw [← (by rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ c x ≠ 0), h0,
      add_zero] : ∑ x ∈ supp, c x • v x.val = 0)]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (c x) (Finset.mem_filter.mp hx).2,
        one_smul]
  have hcard_le : supp.card ≤ 3 := by
    let _ : Fintype I := (Set.toFinite I).fintype
    have h1 := Finset.card_le_univ supp; rw [Set.fintypeCard_eq_ncard] at h1; omega
  have hcard_pos : 1 ≤ supp.card :=
    Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hc₀⟩⟩
  have hcol_sum : ∀ e : Fin 10, ∑ i : Fin 5, v e i = 1 := by
    intro e; simp only [v, matroidR10Matrix, matroidR10Block, Matrix.of_apply]; revert e; decide
  have hparity : (supp.card : ZMod 2) = 0 := by
    have h0 : ∑ i : Fin 5, (∑ x ∈ supp, v x.val) i = 0 := by rw [hsum_supp]; simp
    simp only [Finset.sum_apply] at h0; rw [Finset.sum_comm] at h0
    exact (by rw [Finset.sum_congr rfl fun x _ ↦ hcol_sum x.val, Finset.sum_const, nsmul_eq_mul,
      mul_one] : ∑ x ∈ supp, ∑ i : Fin 5, v x.val i = (supp.card : ZMod 2)).symm.trans h0
  have hcard_eq : supp.card = 2 := by
    have : supp.card ≠ 1 := fun h ↦ by rw [h] at hparity; exact one_ne_zero hparity
    have : supp.card ≠ 3 := fun h ↦ by
      rw [h] at hparity; exact (by decide : (3 : ZMod 2) ≠ 0) hparity
    omega
  obtain ⟨a, b, hab, hsupp_eq⟩ := Finset.card_eq_two.mp hcard_eq
  rw [hsupp_eq, Finset.sum_pair hab] at hsum_supp
  have hv_inj : ∀ x y : Fin 10, (∀ i : Fin 5, v x i + v y i = 0) → x = y := by
    intro x y; simp only [v, matroidR10Matrix, matroidR10Block, Matrix.of_apply]; revert x y; decide
  exact hab (Subtype.ext (hv_inj a.val b.val fun i ↦ by simpa using congr_fun hsum_supp i))

private lemma matroidR10_circuit_four {a b c d : Fin 10}
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ i : Fin 5, (matroidR10Matrix i a : ZMod 2) + matroidR10Matrix i b +
        matroidR10Matrix i c + matroidR10Matrix i d = 0) :
    matroidR10.IsCircuit ({a, b, c, d} : Set (Fin 10)) := by
  let C : Set (Fin 10) := {a, b, c, d}
  have hCcard : C.ncard ≤ 4 := (ncard_insert_le _ _).trans <| Nat.add_le_add_right
    ((ncard_insert_le _ _).trans <|
      Nat.add_le_add_right ((ncard_insert_le _ _).trans (by simp)) 1) 1
  change matroidR10.IsCircuit C; rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨?_, fun e heC ↦ matroidR10_indep_of_ncard_le_three (by
    have := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) (Set.toFinite _)
    rw [insert_sdiff_singleton, insert_eq_of_mem heC] at this; omega)⟩
  rw [dep_iff, matroidR10_ground, and_iff_left (subset_univ C), matroidR10_eq_zmod2,
    vectorMatroid_indep_iff, and_iff_right (subset_univ C)]
  intro hli; obtain ⟨hab, hac, had, hbc, hbd, hcd, hsum⟩ := h
  let s : Finset C :=
    {⟨a, by simp [C]⟩, ⟨b, by simp [C]⟩, ⟨c, by simp [C]⟩, ⟨d, by simp [C]⟩}
  have hsum0 :
      ∑ x ∈ s, (1 : ZMod 2) • (fun i : Fin 5 ↦ (matroidR10Matrix i x.val : ZMod 2)) = 0 := by
    simp only [s, one_smul]; rw [Finset.sum_insert (by simp [Subtype.ext_iff, hab, hac, had]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hbc, hbd]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hcd]), Finset.sum_singleton]
    ext i; simpa [add_assoc] using hsum i
  exact one_ne_zero
    (linearIndependent_iff'.mp hli s (fun _ ↦ 1) hsum0 ⟨a, by simp [C]⟩ (by simp [s]))

/-- The matroid $R_{10}$ is connected (`2`-connected). -/
theorem matroidR10_connected : matroidR10.Connected := by
  have : matroidR10.Finitary := isRegular_matroidR10.finitary
  have hC : ∀ a b c d : Fin 10,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ i : Fin 5, (matroidR10Matrix i a : ZMod 2) + matroidR10Matrix i b +
          matroidR10Matrix i c + matroidR10Matrix i d = 0) →
      matroidR10.IsCircuit {a, b, c, d} := fun _ _ _ _ h ↦ matroidR10_circuit_four h
  have hC0 := hC 5 0 1 4 (by simp only [matroidR10Matrix, matroidR10Block, of_apply]; decide)
  have hC1 := hC 6 1 2 0 (by simp only [matroidR10Matrix, matroidR10Block, of_apply]; decide)
  have hC2 := hC 7 2 3 1 (by simp only [matroidR10Matrix, matroidR10Block, of_apply]; decide)
  have hC3 := hC 8 3 4 2 (by simp only [matroidR10Matrix, matroidR10Block, of_apply]; decide)
  have hC4 := hC 9 4 0 3 (by simp only [matroidR10Matrix, matroidR10Block, of_apply]; decide)
  have hrel0 : ∀ e : Fin 10, matroidR10.CircuitRel 0 e
    | 0 => circuitRel_refl (mem_univ 0)
    | 1 | 4 | 5 => hC0.circuitRel (by simp) (by simp)
    | 2 | 6 => hC1.circuitRel (by simp) (by simp)
    | 3 | 9 => hC4.circuitRel (by simp) (by simp)
    | 7 => (hC0.circuitRel (f := 1) (by simp) (by simp)).trans
      (hC2.circuitRel (by simp) (by simp))
    | 8 => (hC1.circuitRel (f := 2) (by simp) (by simp)).trans
      (hC3.circuitRel (by simp) (by simp))
  exact connected_of_forall_circuitRel fun e _ f _ ↦ (hrel0 e).symm.trans (hrel0 f)

private lemma linearIndepOn_compl_of_mul_transpose_eq_zero
    {A B : Matrix (Fin 5) (Fin 10) (ZMod 2)} (hAB : A * Bᵀ = 0)
    (hA_surj : LinearMap.range A.mulVecLin = ⊤) (hB_surj : LinearMap.range B.mulVecLin = ⊤)
    {S : Set (Fin 10)} (hScard : S.ncard = 5) (hSA : LinearIndepOn (ZMod 2) A.col S) :
    LinearIndepOn (ZMod 2) B.col (Set.univ \ S) := by
  classical
  have hAT_inj : Injective Aᵀ.mulVecLin := fun x y hxy ↦ by
    have hdiff : Aᵀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hdot : ∀ v : Fin 5 → ZMod 2, dotProduct v (x - y) = 0 := fun v ↦ by
      obtain ⟨w, hw⟩ := (eq_top_iff.mp hA_surj) (mem_top : v ∈ (⊤ : Submodule (ZMod 2) _))
      rw [← hw, Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hdiff, zero_dotProduct]
    ext k; simpa [dotProduct_single, sub_eq_zero] using hdot (Pi.single k 1)
  have hrange_eq : LinearMap.range Aᵀ.mulVecLin = LinearMap.ker B.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        show B * Aᵀ = 0 by rw [← B.transpose_transpose, ← Matrix.transpose_mul, hAB,
          Matrix.transpose_zero], Matrix.zero_mulVec]) ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hB_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    have h2 := LinearMap.finrank_range_of_inj hAT_inj; rw [Module.finrank_fin_fun] at h2; omega
  let _ : Fintype ↑(Set.univ \ S) := (Set.toFinite _).fintype
  refine Fintype.linearIndependent_iff.mpr fun c hsum x₀ ↦ ?_
  let u : Fin 10 → ZMod 2 := fun j ↦ if hj : j ∈ Set.univ \ S then c ⟨j, hj⟩ else 0
  have hu_ker : u ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i
    have hi := congr_fun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    have h0 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin 10 ↦ j ∉ Set.univ \ S), B i j * u j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [u, dite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hj).2 h).elim,
          mul_zero]
    rw [← hi, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin 10 ↦ j ∈ Set.univ \ S), h0, add_zero]
    exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun x _ ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩, Subtype.ext rfl⟩)
      fun j hj ↦ by simp only [u, (Finset.mem_filter.mp hj).2, ↓reduceDIte, mul_comm, col_apply]
  obtain ⟨y, hy⟩ := hrange_eq.symm ▸ hu_ker
  let _ : Fintype S := (Set.toFinite S).fintype
  let eS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, hScard])).symm
  let AS : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of fun i p ↦ A i (eS p).val
  have hAS_inj : Injective ASᵀ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_col_iff_isUnit.mp (hSA.comp eS eS.injective))))
  have hy0 : y = 0 := hAS_inj (by
    ext p; have hp := congr_fun hy (eS p).val
    simp only [Matrix.mulVecLin_apply, u, mem_sdiff, mem_univ, true_and, (eS p).property,
      not_true_eq_false, ↓reduceDIte] at hp
    simpa [AS, Matrix.mulVec, dotProduct] using hp)
  simpa [u, x₀.property.2] using congr_fun (by rw [← hy, hy0, map_zero] : u = 0) x₀.val

/-- The involution on `Fin 10` swapping the identity block `{0, …, 4}` with `{5, …, 9}`. -/
def matroidR10Swap : Fin 10 ≃ Fin 10 where
  toFun j := if h : j.val < 5 then ⟨j.val + 5, by omega⟩ else ⟨j.val - 5, by omega⟩
  invFun j := if h : j.val < 5 then ⟨j.val + 5, by omega⟩ else ⟨j.val - 5, by omega⟩
  left_inv j := by fin_cases j <;> decide
  right_inv j := by fin_cases j <;> decide

/-- Transporting $R_{10}$ along `matroidR10Swap` yields its dual matroid `matroidR10✶`. -/
theorem matroidR10_mapEquiv_swap_eq_dual :
    matroidR10.mapEquiv matroidR10Swap = matroidR10✶ := by
  let M : Matrix (Fin 5) (Fin 10) (ZMod 2) := matroidR10Matrix.map (Int.cast : ℤ → ZMod 2)
  let N : Matrix (Fin 5) (Fin 10) (ZMod 2) := M.submatrix id matroidR10Swap
  have hMN : M * Nᵀ = 0 := by
    ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, N, M,
      Matrix.submatrix_apply, Matrix.map_apply, id_eq, matroidR10Swap, Equiv.coe_fn_mk,
      matroidR10Matrix, matroidR10Block, Matrix.of_apply]; revert i k; decide
  have hNM : N * Mᵀ = 0 := by
    rw [← Matrix.transpose_transpose N, ← Matrix.transpose_mul, hMN, Matrix.transpose_zero]
  have hM_surj : LinearMap.range M.mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦
    ⟨fun j ↦ if h : j.val < 5 then v ⟨j.val, h⟩ else 0, by
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.map_apply,
        matroidR10Matrix, Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin 10) (fun j _ hji ↦ by
        by_cases hj : j.val < 5 <;> simp [hj, show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)])
        (fun hi ↦ (hi (Finset.mem_univ _)).elim)]; simp⟩
  have hN_surj : LinearMap.range N.mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    obtain ⟨w, hw⟩ := (eq_top_iff.mp hM_surj) (mem_top : v ∈ (⊤ : Submodule (ZMod 2) _))
    exact ⟨w ∘ matroidR10Swap, by
      rw [← hw]; ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, N,
        Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact Fintype.sum_equiv matroidR10Swap _ _ fun _ ↦ rfl⟩
  have hM_eq : matroidR10 = vectorMatroid (ZMod 2) M.col Set.univ := matroidR10_eq_zmod2
  have hmap_eq : matroidR10.mapEquiv matroidR10Swap = vectorMatroid (ZMod 2) N.col Set.univ := by
    refine ext_indep (by simp) fun I _ ↦ ?_
    rw [mapEquiv_indep_iff, hM_eq, vectorMatroid_indep_iff, vectorMatroid_indep_iff,
      and_iff_right (subset_univ _), and_iff_right (subset_univ _)]
    let eI : ↑(matroidR10Swap.symm '' I) ≃ I :=
      { toFun := fun x ↦ ⟨matroidR10Swap x.val, by
          obtain ⟨y, hy, hyx⟩ := x.property; rw [← hyx, matroidR10Swap.apply_symm_apply]; exact hy⟩
        invFun := fun y ↦ ⟨matroidR10Swap.symm y.val, ⟨y.val, y.property, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (matroidR10Swap.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (matroidR10Swap.apply_symm_apply y.val) }
    rw [← linearIndependent_equiv eI]
    convert Iff.rfl using 2
    ext x i; exact congr_arg (M i) (matroidR10Swap.left_inv x.val)
  rw [hmap_eq]; refine ext_isBase rfl fun B _ ↦ ?_
  have hN_rk5 : (vectorMatroid (ZMod 2) N.col Set.univ).rank = 5 := by
    rw [← hmap_eq, (Iso.ofEquiv (M := matroidR10) (f := matroidR10Swap) rfl).rank_eq.symm,
      matroidR10_rank]
  have hcomp_card : ∀ S : Set (Fin 10), S.ncard = 5 → (Set.univ \ S).ncard = 5 := by
    intro S hS
    have h1 : S.ncard + (Set.univ \ S).ncard = 10 := by
      rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
        union_sdiff_cancel (subset_univ S), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hisBase_card : ∀ (P : Matroid (Fin 10)), P.rank = 5 → ∀ S : Set (Fin 10),
      P.IsBase S ↔ P.Indep S ∧ S.ncard = 5 := fun P hrk S ↦
    ⟨fun h ↦ ⟨h.indep, h.ncard_eq_rank.trans hrk⟩, fun ⟨hI, hcard⟩ ↦
      hI.isBase_of_maximal fun J hJ hSJ ↦ eq_of_subset_of_ncard_le hSJ
        (by have h1 := P.rk_le_rank J; rw [hJ.rk_eq_ncard, hrk] at h1; omega) (Set.toFinite J)⟩
  rw [dual_isBase_iff (subset_univ B), matroidR10_ground, hisBase_card _ hN_rk5 B,
    hisBase_card matroidR10 matroidR10_rank (Set.univ \ B), hM_eq, vectorMatroid_indep_iff,
    vectorMatroid_indep_iff, and_iff_right (subset_univ _), and_iff_right (subset_univ _)]
  refine ⟨fun ⟨hB_li, hB_card⟩ ↦
      ⟨linearIndepOn_compl_of_mul_transpose_eq_zero hNM hN_surj hM_surj hB_card hB_li,
        hcomp_card B hB_card⟩,
    fun ⟨hc_li, hc_card⟩ ↦ ⟨by
      have hli := linearIndepOn_compl_of_mul_transpose_eq_zero hMN hM_surj hN_surj hc_card hc_li
      rwa [sdiff_sdiff_cancel_left (subset_univ B)] at hli, by
      simpa [sdiff_sdiff_cancel_left (subset_univ B)] using hcomp_card (Set.univ \ B) hc_card⟩⟩

/-- The matroid $R_{10}$ is self-dual (`matroidR10 ≅ matroidR10✶`), via `matroidR10Swap`. -/
noncomputable def matroidR10SelfDualIso : matroidR10.Iso matroidR10✶ :=
  Iso.ofEquiv matroidR10_mapEquiv_swap_eq_dual

/-- The matroid $R_{10}$ is not graphic (a graphic realization on active vertices must be connected,
simple, and triangle-free on `6` vertices, contradicting Mantel's bound `10 ≤ 9`). -/
theorem not_isGraphic_matroidR10 : ¬ matroidR10.IsGraphic := by
  classical
  rintro ⟨G, hG⟩
  let W : Set (Fin 10 × Bool) := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  let H : Graph (Fin 10 × Bool) (Fin 10) := G.induce W
  have hH_mat : H.cycleMatroid = matroidR10 := (induce_active_cycleMatroid_eq G).trans hG.symm
  have hEH : E(H) = Set.univ := by rw [← Graph.cycleMatroid_ground, hH_mat, matroidR10_ground]
  have hEfin : Finite E(H) := by rw [hEH]; infer_instance
  have hWfin : W.Finite := finite_active_vertices G Subset.rfl (Set.toFinite _)
  have hVfin : Finite V(H) := hWfin.to_subtype; let _ : Fintype V(H) := hWfin.fintype
  have hVne : V(H).Nonempty :=
    let ⟨x, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hEH ▸ mem_univ (0 : Fin 10))
    ⟨x, hxy.left_mem⟩
  have hH_reach : ∀ x ∈ V(H), ∀ y ∈ V(H), H.Reachable x y := by
    obtain ⟨v₀, hv₀⟩ := hVne
    let S : Set (Fin 10 × Bool) := {v ∈ V(H) | H.Reachable v₀ v}
    let X : Set (Fin 10) := {e ∈ E(H) | ∃ v ∈ S, H.Inc e v}
    have hX_sep : H.cycleMatroid.IsSeparator X := by
      rw [isSeparator_iff_forall_isCircuit]
      refine ⟨fun _ he ↦ Graph.cycleMatroid_ground (G := H) ▸ he.1, fun C hC ↦ ?_⟩
      obtain ⟨u, hu, p, _, rfl⟩ := Graph.cycleMatroid_isCircuit_iff.mp hC
      by_cases huS : u ∈ S
      · refine Or.inl fun e he ↦ ⟨p.edges_subset_edgeSet he, ?_⟩
        obtain ⟨a, _, hab, q, -, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
        exact ⟨a, ⟨hab.left_mem, huS.2.trans (q.reachable hu)⟩, hab.inc_left⟩
      · refine Or.inr (disjoint_left.mpr fun e he ⟨_, v, hvS, hv_inc⟩ ↦ ?_)
        obtain ⟨_, _, hab, q, -, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
        rcases hv_inc.eq_or_eq_of_isLink hab with rfl | rfl
        · exact huS ⟨hu, hvS.2.trans (q.reachable hu).symm⟩
        · exact huS ⟨hu, hvS.2.trans (hab.symm.reachable.trans (q.reachable hu).symm)⟩
    have hX_univ : X = E(H) := by
      rw [hH_mat] at hX_sep; have := matroidR10_connected
      rcases hX_sep.eq_empty_or_eq_ground with hemp | hgr
      · obtain ⟨e₀, he₀G, w, hvw⟩ := hv₀.2
        exact (notMem_empty e₀ (hemp ▸ ⟨hEH ▸ mem_univ e₀, v₀,
          ⟨hv₀, Graph.Reachable.refl hv₀⟩, w, hvw, hv₀,
          ⟨hvw.right_mem, e₀, he₀G, hvw.inc_right⟩⟩)).elim
      · rw [matroidR10_ground] at hgr; exact hgr.trans hEH.symm
    have hall : ∀ v ∈ V(H), H.Reachable v₀ v := fun v hv ↦ by
      obtain ⟨e, heG, z, hvz⟩ := hv.2
      obtain ⟨-, w, hwS, hw_inc⟩ : e ∈ X := hX_univ ▸ (hEH ▸ mem_univ e)
      have hlinkH : H.IsLink e v z := ⟨hvz, hv, ⟨hvz.right_mem, e, heG, hvz.inc_right⟩⟩
      rcases hw_inc.eq_or_eq_of_isLink hlinkH with rfl | rfl
      · exact hwS.2
      · exact hwS.2.trans hlinkH.symm.reachable
    exact fun x hx y hy ↦ (hall x hx).symm.trans (hall y hy)
  have hcomp1 : H.componentCount = 1 := by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph]
    have : Unique H.toSimpleGraph.ConnectedComponent :=
      ⟨⟨H.toSimpleGraph.connectedComponentMk ⟨hVne.some, hVne.some_mem⟩⟩,
        fun C ↦ C.ind fun v ↦
          Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
              (hH_reach v.val v.property _ hVne.some_mem)⟩
    exact Nat.card_unique
  have hVcard : V(H).ncard = 6 := by
    have h := H.cycleMatroid_rank_add_componentCount; rw [hH_mat, matroidR10_rank, hcomp1] at h
    omega
  have hH_loopless : H.Loopless := ⟨fun e x hl ↦
    (singleton_isCircuit.mpr (hH_mat ▸ Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
      ⟨x, hl⟩)).not_indep (matroidR10_indep_of_ncard_le_three (by simp))⟩
  have hH_no_par : ∀ e f x y, H.IsLink e x y → H.IsLink f x y → e = f :=
    fun e f x y he hf ↦ by_contra fun hne ↦ by
      have hxy : x ≠ y := fun h ↦ hH_loopless.not_isLoopAt e x (h ▸ he)
      exact (show matroidR10.IsCircuit {e, f} from hH_mat ▸ Graph.cycleMatroid_isCircuit_iff.mpr
        ⟨x, he.left_mem, Graph.Walk.cons e he hf.symm.toWalk,
          (Graph.Walk.cons_isCycle_iff _ _ _).mpr
            ⟨hf.symm.isPath_toWalk_iff.mpr hxy.symm, by simp [hne]⟩,
          by ext d; simp [or_comm]⟩).not_indep
        (matroidR10_indep_of_ncard_le_three ((ncard_insert_le _ _).trans (by simp)))
  have hH_no_tri : ∀ u v w, H.Adj u v → H.Adj v w → ¬ H.Adj w u := by
    rintro u v w ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨e₃, h₃⟩
    have huv : u ≠ v := fun h ↦ hH_loopless.not_isLoopAt e₁ u (h ▸ h₁)
    have hvw : v ≠ w := fun h ↦ hH_loopless.not_isLoopAt e₂ v (h ▸ h₂)
    have hwu : w ≠ u := fun h ↦ hH_loopless.not_isLoopAt e₃ w (h ▸ h₃)
    have h12 : e₁ ≠ e₂ := fun h ↦ hwu (h₁.symm.right_unique (h ▸ h₂)).symm
    have h13 : e₁ ≠ e₃ := fun h ↦ hvw (h₁.symm.left_unique (h ▸ h₃))
    exact (show matroidR10.IsCircuit {e₁, e₂, e₃} from
      hH_mat ▸ Graph.cycleMatroid_isCircuit_iff.mpr
        ⟨u, h₁.left_mem, Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ h₃.toWalk),
          (Graph.Walk.cons_isCycle_iff _ _ _).mpr
            ⟨(Graph.Walk.isPath_cons _ _ _).mpr ⟨h₃.isPath_toWalk_iff.mpr hwu,
              by simp [huv.symm, hvw]⟩, by simp [h12, h13]⟩, by ext d; simp⟩).not_indep
      (matroidR10_indep_of_ncard_le_three ((ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by simp)) 1)))
  have hdeg_inc : ∀ x : V(H),
      H.degree x.val = (Finset.univ.filter fun e : Fin 10 ↦ H.Inc e x.val).card := fun x ↦ by
    rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def,
      ncard_eq_toFinset_card _ (Set.toFinite _)]; congr 1; ext e; simp
  have hdeg_eq_adj : ∀ v : V(H),
      H.degree v.val = (Finset.univ.filter fun w : V(H) ↦ H.Adj v.val w.val).card := fun v ↦ by
    rw [hdeg_inc v]
    choose nb hnb using fun e (he : e ∈ Finset.univ.filter fun e : Fin 10 ↦ H.Inc e v.val) ↦
      let ⟨w, hvw⟩ := (Finset.mem_filter.mp he).2
      (⟨⟨w, hvw.right_mem⟩, hvw⟩ : ∃ w : V(H), H.IsLink e v.val w.val)
    refine Finset.card_bij nb
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hnb e he⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ hH_no_par e₁ e₂ v.val (nb e₁ he₁).val (hnb e₁ he₁)
        (heq ▸ hnb e₂ he₂)) fun w hw ↦ ?_
    obtain ⟨e, hew⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.val, hew⟩,
      Subtype.ext ((hnb e _).right_unique hew)⟩
  choose eu ev heuv using fun e : Fin 10 ↦
    let ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hEH ▸ mem_univ e)
    (⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy⟩ : ∃ u v : V(H), H.IsLink e u.val v.val)
  have hdeg_add_le : ∀ e : Fin 10, H.degree (eu e).val + H.degree (ev e).val ≤ 6 := fun e ↦ by
    rw [hdeg_eq_adj (eu e), hdeg_eq_adj (ev e)]
    have hle := Finset.card_le_univ ((Finset.univ.filter fun w : V(H) ↦ H.Adj (eu e).val w.val) ∪
      (Finset.univ.filter fun w : V(H) ↦ H.Adj (ev e).val w.val))
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun w _ h1 h2 ↦
      hH_no_tri _ _ _ ⟨e, heuv e⟩ h2 h1.symm), Set.fintypeCard_eq_ncard, hVcard] at hle
  have hsum_deg_sq : ∑ e : Fin 10, (H.degree (eu e).val + H.degree (ev e).val) =
      ∑ x : V(H), H.degree x.val ^ 2 := by
    have h1 : ∀ e : Fin 10, H.degree (eu e).val + H.degree (ev e).val =
        ∑ x : V(H), if H.Inc e x.val then H.degree x.val else 0 := fun e ↦ by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun x : V(H) ↦ H.Inc e x.val) =
          {eu e, ev e} from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun hx ↦ (hx.eq_or_eq_of_isLink (heuv e)).imp Subtype.ext Subtype.ext,
          fun h ↦ h.elim (· ▸ (heuv e).inc_left) (· ▸ (heuv e).inc_right)⟩,
        Finset.sum_pair (show eu e ≠ ev e from fun h ↦
          hH_loopless.not_isLoopAt e (eu e).val (h ▸ heuv e))]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, sq,
        ← hdeg_inc x]
  have hsum_le : ∑ x : V(H), H.degree x.val ^ 2 ≤ 60 :=
    hsum_deg_sq ▸ (Finset.sum_le_sum fun e _ ↦ hdeg_add_le e).trans (by simp)
  have hsum_deg : ∑ x : V(H), H.degree x.val = 20 := by
    simpa [hEH, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
      H.sum_degree_eq_two_mul_ncard_edgeSet
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V(H)))
    (f := fun x ↦ (H.degree x.val : ℤ))
  zify at hsum_deg hsum_le
  rw [Finset.card_univ, Set.fintypeCard_eq_ncard, hVcard, hsum_deg] at hcs
  push_cast at hcs; linarith

/-- The matroid $R_{10}$ is not cographic (by self-duality and non-graphicity of $R_{10}$). -/
theorem not_isCographic_matroidR10 : ¬ matroidR10.IsCographic :=
  fun h ↦ not_isGraphic_matroidR10 (matroidR10SelfDualIso.isGraphic_iff.mpr h)

end MatroidR10

/-! ### 4. The Fano Matroid $F_7$ -/

section FanoMatroid

/-- The 7 nonzero vectors of `Fin 3 → ZMod 2`, representing the Fano matroid $F_7$. -/
def fanoVec : Fin 7 → Fin 3 → ZMod 2
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 1
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1

/-- The 7-element binary Fano matroid $F_7$ on `Fin 7`. -/
noncomputable def fanoMatroid : Matroid (Fin 7) := vectorMatroid (ZMod 2) fanoVec Set.univ

/-- The ground set of `fanoMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem fanoMatroid_ground : fanoMatroid.E = Set.univ := rfl

/-- The Fano matroid $F_7$ is binary. -/
theorem isBinary_fanoMatroid : fanoMatroid.IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) fanoVec Set.univ

private lemma fanoVec_ne_zero (i : Fin 7) : fanoVec i ≠ 0 := fun h0 ↦
  let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i
  hj (congr_fun h0 j)

private lemma fanoVec_injective : Injective fanoVec := fun a b hab ↦
  (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
    (fun j ↦ congr_fun hab j)

private lemma fanoMatroid_indep_of_ncard_le_two {I : Set (Fin 7)} (hI : I.ncard ≤ 2) :
    fanoMatroid.Indep I := by
  classical
  rw [fanoMatroid, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  rcases le_or_gt I.ncard 1 with h1 | h2
  · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact linearIndependent_empty_type
    · rw [Set.Subsingleton.eq_singleton_of_mem ((Set.ncard_le_one (Set.toFinite I)).mp h1) ha]
      exact LinearIndepOn.singleton (fanoVec_ne_zero a)
  · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp (by omega : I.ncard = 2)
    change LinearIndepOn (ZMod 2) fanoVec {a, b}
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
    refine ⟨LinearIndepOn.singleton (fanoVec_ne_zero b), fun hmem ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · exact fanoVec_ne_zero a (by simpa using hc.symm)
    · exact hab (fanoVec_injective (by simpa using hc.symm))

private lemma fanoMatroid_isCircuit_triple {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hsum : fanoVec a + fanoVec b + fanoVec c = 0) :
    fanoMatroid.IsCircuit ({a, b, c} : Set (Fin 7)) := by
  classical
  let C : Set (Fin 7) := {a, b, c}
  have hCcard : C.ncard = 3 := by rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
  change fanoMatroid.IsCircuit C; rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨?_, fun e heC ↦ fanoMatroid_indep_of_ncard_le_two (by
    have := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) (Set.toFinite _)
    rw [insert_sdiff_singleton, insert_eq_of_mem heC, hCcard] at this; omega)⟩
  rw [dep_iff, fanoMatroid_ground, and_iff_left (subset_univ C), fanoMatroid,
    vectorMatroid_indep_iff, and_iff_right (subset_univ C)]
  intro hli
  let s : Finset C := {⟨a, by simp [C]⟩, ⟨b, by simp [C]⟩, ⟨c, by simp [C]⟩}
  have h0 : ∑ x ∈ s, (1 : ZMod 2) • fanoVec x.val = 0 := by
    simp only [s, one_smul]; rw [Finset.sum_insert (by simp [Subtype.ext_iff, hab, hac]),
      Finset.sum_insert (by simp [Subtype.ext_iff, hbc]), Finset.sum_singleton]
    simpa [add_assoc] using hsum
  exact one_ne_zero
    (linearIndependent_iff'.mp hli s (fun _ ↦ 1) h0 ⟨a, by simp [C]⟩ (by simp [s]))

/-- The Fano matroid $F_7$ has rank `3`. -/
theorem fanoMatroid_rank : fanoMatroid.rank = 3 := by
  have hspan : Submodule.span (ZMod 2) (fanoVec '' Set.univ) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = v 0 • fanoVec 0 + v 1 • fanoVec 1 + v 2 • fanoVec 2 by
      ext i; fin_cases i <;> simp [fanoVec]]
    exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨0, trivial, rfl⟩))
      (smul_mem _ _ (subset_span ⟨1, trivial, rfl⟩)))
      (smul_mem _ _ (subset_span ⟨2, trivial, rfl⟩))
  rw [fanoMatroid, vectorMatroid_rank_eq_finrank, hspan, finrank_top, Module.finrank_fin_fun]

/-- The Fano matroid $F_7$ is connected (`2`-connected). -/
theorem fanoMatroid_connected : fanoMatroid.Connected := by
  have : fanoMatroid.Finitary := isBinary_fanoMatroid.finitary
  have hC : ∀ a b c : Fin 7,
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i, fanoVec a i + fanoVec b i + fanoVec c i = 0) →
      fanoMatroid.IsCircuit ({a, b, c} : Set (Fin 7)) := fun _ _ _ h ↦
    fanoMatroid_isCircuit_triple h.1 h.2.1 h.2.2.1 (funext h.2.2.2)
  have hC013 := hC 0 1 3 (by decide); have hC025 := hC 0 2 5 (by decide)
  have hC046 := hC 0 4 6 (by decide)
  have hrel0 : ∀ e : Fin 7, fanoMatroid.CircuitRel 0 e
    | 0 => circuitRel_refl (mem_univ 0)
    | 1 | 3 => hC013.circuitRel (by simp) (by simp)
    | 2 | 5 => hC025.circuitRel (by simp) (by simp)
    | 4 | 6 => hC046.circuitRel (by simp) (by simp)
  exact connected_of_forall_circuitRel fun e _ f _ ↦ (hrel0 e).symm.trans (hrel0 f)

private lemma fanoMatroid_two_le_rk_of_two_le_ncard {S : Set (Fin 7)} (hS : 2 ≤ S.ncard) :
    2 ≤ fanoMatroid.rk S := by
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite S)).mp (by omega : 1 < S.ncard)
  exact (ncard_pair hab).symm.trans_le
    ((fanoMatroid_indep_of_ncard_le_two (I := {a, b}) (by rw [ncard_pair hab])).rk_eq_ncard.symm
      |>.trans_le (fanoMatroid.rk_mono (pair_subset ha hb)))

private lemma fanoMatroid_three_le_rk_of_four_le_ncard {S : Set (Fin 7)} (hS : 4 ≤ S.ncard) :
    3 ≤ fanoMatroid.rk S := by
  classical
  by_contra hlt
  let W := Submodule.span (ZMod 2) (fanoVec '' S)
  have hrk : Module.finrank (ZMod 2) ↥W ≤ 2 := by
    have h1 := vectorMatroid_rk_eq_finrank (ZMod 2) fanoVec Set.univ S
    rw [inter_univ] at h1; change fanoMatroid.rk S = Module.finrank (ZMod 2) ↥W at h1; omega
  have hcardW : Fintype.card W ≤ 4 := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by omega) hrk).trans (by norm_num)
  let _ : Fintype S := (Set.toFinite S).fintype
  have hle := Fintype.card_le_of_injective (fun x : S ↦ (⟨⟨fanoVec x.val,
      Submodule.subset_span ⟨x.val, x.property, rfl⟩⟩,
      fun h ↦ fanoVec_ne_zero x.val (congr_arg Subtype.val h)⟩ : {w : W // w ≠ 0}))
    fun _ _ hxy ↦ Subtype.ext
      (fanoVec_injective (congr_arg (fun z : {w : W // w ≠ 0} ↦ z.val.val) hxy))
  rw [Set.fintypeCard_eq_ncard, Fintype.card_subtype_compl,
    (Fintype.card_unique : Fintype.card {w : W // w = 0} = 1)] at hle; omega

/-- Every bipartition `(A, Set.univ \ A)` of `Fin 7` with both sides of size at least `2` has
`5 ≤ fanoMatroid.rk A + fanoMatroid.rk (Set.univ \ A)` (reflecting `3`-connectivity of $F_7$). -/
theorem fanoMatroid_rk_add_rk_compl_ge_five {A : Set (Fin 7)}
    (hA : 2 ≤ A.ncard) (hB : 2 ≤ (Set.univ \ A).ncard) :
    5 ≤ fanoMatroid.rk A + fanoMatroid.rk (Set.univ \ A) := by
  have hsum : A.ncard + (Set.univ \ A).ncard = 7 := by
    rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
      union_sdiff_cancel (subset_univ A), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases le_or_gt 4 A.ncard with h4 | hlt
  · exact Nat.add_le_add (fanoMatroid_three_le_rk_of_four_le_ncard h4)
      (fanoMatroid_two_le_rk_of_two_le_ncard hB)
  · exact Nat.add_le_add (fanoMatroid_two_le_rk_of_two_le_ncard hA)
      (fanoMatroid_three_le_rk_of_four_le_ncard (by omega))

private lemma rat_circuit_triple_eq {V : Type*} [AddCommGroup V] [Module ℚ V] {v : Fin 7 → V}
    (hv : fanoMatroid = vectorMatroid ℚ v Set.univ)
    {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : fanoVec a + fanoVec b + fanoVec c = 0) :
    ∃ r s : ℚ, r ≠ 0 ∧ s ≠ 0 ∧ v c = r • v a + s • v b := by
  have hdiff : ({a, b, c} : Set (Fin 7)) \ {c} = {a, b} := by
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxc⟩ ↦ hx.elim Or.inl fun h ↦ h.elim Or.inr fun hc ↦ (hxc hc).elim,
      fun hx ↦ ⟨hx.elim Or.inl (fun h ↦ Or.inr (Or.inl h)),
        hx.elim (· ▸ hac) (· ▸ hbc)⟩⟩
  have hcl : c ∈ (vectorMatroid ℚ v Set.univ).closure ({a, b} : Set (Fin 7)) := by
    have hC := hv ▸ fanoMatroid_isCircuit_triple hab hac hbc hsum
    exact hdiff ▸ hC.mem_closure_sdiff_singleton_of_mem (by simp)
  rw [mem_vectorMatroid_closure_iff, inter_univ, image_pair] at hcl
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hcl.2
  have hnot_dep : ∀ {p q : Fin 7}, p ≠ q → ∀ t : ℚ, v p ≠ t • v q := by
    intro p q hpq t hEq
    have hclq : p ∈ (vectorMatroid ℚ v Set.univ).closure {q} :=
      mem_vectorMatroid_closure_iff.mpr ⟨trivial, by
        rw [inter_univ, image_singleton, Submodule.mem_span_singleton]; exact ⟨t, hEq.symm⟩⟩
    have hind : (vectorMatroid ℚ v Set.univ).Indep ({p, q} : Set (Fin 7)) :=
      hv ▸ fanoMatroid_indep_of_ncard_le_two (by rw [ncard_pair hpq])
    exact hpq (mem_singleton_iff.mp
      (((hind.subset (singleton_subset_iff.mpr (by simp))).mem_closure_iff.mp hclq).resolve_left
        fun h ↦ h.not_indep (by simpa [pair_comm] using hind)))
  refine ⟨r, s, ?_, ?_, hrs.symm⟩
  · rintro rfl; rw [zero_smul, zero_add] at hrs; exact hnot_dep hbc.symm s hrs.symm
  · rintro rfl; rw [zero_smul, add_zero] at hrs; exact hnot_dep hac.symm r hrs.symm

/-- The Fano matroid $F_7$ is not representable over `ℚ` (since its 7 three-point lines force
`2 = 0` in any ground field). -/
theorem not_isRepresentableOver_rat_fanoMatroid : ¬ fanoMatroid.IsRepresentableOver ℚ := by
  rintro ⟨v, hv⟩
  have hv' : fanoMatroid = vectorMatroid ℚ v Set.univ := hv
  let e : Fin 3 ≃ ({0, 1, 2} : Set (Fin 7)) :=
    { toFun := fun | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩ | 2 => ⟨2, by simp⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by rcases hx with rfl | rfl | rfl <;> decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, hx⟩ ↦ by rcases hx with rfl | rfl | rfl <;> rfl }
  have h012_li : LinearIndependent ℚ (fun i : Fin 3 ↦ v (e i).val) := by
    have hind : (vectorMatroid ℚ v Set.univ).Indep ({0, 1, 2} : Set (Fin 7)) := by
      rw [← hv', fanoMatroid, vectorMatroid_indep_iff, and_iff_right (subset_univ _),
        ← linearIndependent_equiv e]
      refine Fintype.linearIndependent_iff.mpr fun c hsum i ↦ ?_
      have hi := congr_fun hsum i; fin_cases i <;> simpa [Fin.sum_univ_three, e, fanoVec] using hi
    exact hind.2.comp e e.injective
  have hcoeff_eq : ∀ {x₀ x₁ x₂ y₀ y₁ y₂ : ℚ},
      x₀ • v 0 + x₁ • v 1 + x₂ • v 2 = y₀ • v 0 + y₁ • v 1 + y₂ • v 2 →
      x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := fun {x₀ x₁ x₂ y₀ y₁ y₂} heq ↦ by
    let c : Fin 3 → ℚ := fun | 0 => x₀ - y₀ | 1 => x₁ - y₁ | 2 => x₂ - y₂
    have h := Fintype.linearIndependent_iff.mp h012_li c (by
      rw [Fin.sum_univ_three]; change (x₀ - y₀) • v 0 + (x₁ - y₁) • v 1 + (x₂ - y₂) • v 2 = 0
      simp only [sub_smul]; rw [← sub_eq_zero.mpr heq]; abel)
    exact ⟨sub_eq_zero.mp (h 0), sub_eq_zero.mp (h 1), sub_eq_zero.mp (h 2)⟩
  have htri : ∀ a b c : Fin 7,
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i, fanoVec a i + fanoVec b i + fanoVec c i = 0) →
      ∃ r s : ℚ, r ≠ 0 ∧ s ≠ 0 ∧ v c = r • v a + s • v b := fun _ _ _ h ↦
    rat_circuit_triple_eq hv' h.1 h.2.1 h.2.2.1 (funext h.2.2.2)
  obtain ⟨a₁, b₁, _, _, hv3⟩ := htri 0 1 3 (by decide)
  obtain ⟨a₂, b₂, ha₂, _, hv4⟩ := htri 1 2 4 (by decide)
  obtain ⟨a₃, b₃, ha₃, hb₃, hv5⟩ := htri 0 2 5 (by decide)
  obtain ⟨c₁, d₁, _, _, hv6_1⟩ := htri 0 4 6 (by decide)
  obtain ⟨c₂, d₂, _, hd₂, hv6_2⟩ := htri 1 5 6 (by decide)
  obtain ⟨c₃, d₃, _, _, hv6_3⟩ := htri 2 3 6 (by decide)
  obtain ⟨e₁, e₂, he₁, _, hv5_rel⟩ := htri 3 4 5 (by decide)
  obtain ⟨h12_0, _, h12_2⟩ := hcoeff_eq
    (show c₁ • v 0 + (d₁ * a₂) • v 1 + (d₁ * b₂) • v 2 =
        (d₂ * a₃) • v 0 + c₂ • v 1 + (d₂ * b₃) • v 2 by
      have h6 := hv6_1.symm.trans hv6_2; rw [hv4, hv5, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul] at h6; rw [add_assoc, h6]; abel)
  obtain ⟨h13_0, h13_1, _⟩ := hcoeff_eq
    (show c₁ • v 0 + (d₁ * a₂) • v 1 + (d₁ * b₂) • v 2 =
        (d₃ * a₁) • v 0 + (d₃ * b₁) • v 1 + c₃ • v 2 by
      have h6 := hv6_1.symm.trans hv6_3; rw [hv4, hv3, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul] at h6; rw [add_assoc, h6]; abel)
  obtain ⟨h5_0, h5_1, h5_2⟩ := hcoeff_eq
    (show (e₁ * a₁) • v 0 + (e₁ * b₁ + e₂ * a₂) • v 1 + (e₂ * b₂) • v 2 =
        a₃ • v 0 + (0 : ℚ) • v 1 + b₃ • v 2 by
      have h5 := hv5_rel.symm.trans hv5; rw [hv3, hv4, smul_add, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul] at h5; rw [add_smul, zero_smul, add_zero, ← h5]; abel)
  have hrel1 : d₃ = e₁ * d₂ := by
    have h : (e₁ * d₂ - d₃) * a₃ = 0 := by
      linear_combination e₁ * (h12_0.symm.trans h13_0) + d₃ * h5_0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha₃)).symm
  have hrel2 : e₂ * d₃ = -(e₁ * d₁) := by
    have h : (e₁ * d₁ + e₂ * d₃) * a₂ = 0 := by linear_combination e₁ * h13_1 + d₃ * h5_1
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_right ha₂)
  have hzero : 2 * (d₂ * b₃) = 0 := (mul_eq_zero.mp (show e₁ * (2 * (d₂ * b₃)) = 0 by
    linear_combination -d₃ * h5_2 + b₂ * hrel2 - e₁ * h12_2 - b₃ * hrel1)).resolve_left he₁
  exact mul_ne_zero (by norm_num) (mul_ne_zero hd₂ hb₃) hzero

/-- The Fano matroid $F_7$ is not regular. -/
theorem not_isRegular_fanoMatroid : ¬ fanoMatroid.IsRegular :=
  fun h ↦ not_isRepresentableOver_rat_fanoMatroid (h ℚ)

end FanoMatroid

end Matroid
