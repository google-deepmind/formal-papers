/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Sachs.PermBridge
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Sachs' Coefficient Theorem and Odd-Cycle Characteristic Polynomial Formulas

This module proves Sachs' coefficient theorem for both the reversed and monic adjacency
characteristic polynomials over an arbitrary commutative ring `R`, together with the first
nonvanishing odd-cycle coefficient formula `-2 * G.cycleCount m`.

## Main declarations

* `SimpleGraph.exists_sachsSubgraph_of_perm`,
  `SimpleGraph.exists_perm_of_sachsSubgraph`.
* `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_sachs`,
  `SimpleGraph.coeff_charpoly_adjMatrix_eq_sum_sachs`,
  `SimpleGraph.coeff_signedAdjCharpoly_eq_sum_sachs`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_one`.
* `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount`,
  `SimpleGraph.coeff_charpoly_adjMatrix_eq_neg_two_mul_cycleCount`,
  `SimpleGraph.coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount`,
  `SimpleGraph.coeff_charpoly_adjMatrix_oddGirth`.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen **11** (1964), 119–134.
* D. M. Cvetković, M. Doob, and H. Sachs, *Spectra of Graphs: Theory and Applications*,
  Academic Press, 1980.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, 2014.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph
open PaperLib.SimpleGraph.Sachs

section SachsProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private def validPerms (G : SimpleGraph V) (k : ℕ) [DecidableRel G.Adj] :
    Finset (Equiv.Perm V) :=
  Finset.univ.filter fun σ : Equiv.Perm V ↦ #σ.supportFinset = k ∧
      ∀ u ∈ σ.supportFinset, G.Adj u (σ u)

private theorem mem_validPerms_iff {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    {σ : Equiv.Perm V} :
    σ ∈ validPerms G k ↔ #σ.supportFinset = k ∧ ∀ u ∈ σ.supportFinset, G.Adj u (σ u) := by
  simp [validPerms]

private theorem sum_minors_adjMatrix_eq_sum_validPerms (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] (k : ℕ) :
    ∑ s ∈ Finset.univ.powersetCard k,
        ((G.adjMatrix R).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ ∈ validPerms G k, ((Equiv.Perm.sign σ : ℤ) : R) := by
  classical
  have hsingle : ∀ s ∈ Finset.univ.powersetCard k,
      ((G.adjMatrix R).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (validPerms G k).filter (fun σ ↦ σ.supportFinset = s),
          ((Equiv.Perm.sign σ : ℤ) : R) := fun s hs ↦ by
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [transpose_apply, submatrix_apply]
    let T : Finset (Equiv.Perm s) := Finset.univ.filter fun τ ↦ ∀ x : s, G.Adj x.val (τ x).val
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.supportFinset = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_supportFinset_iff]
      by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, (G.ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    have hrestrict :
        (∑ τ : Equiv.Perm s, Equiv.Perm.sign τ • ∏ x : s, G.adjMatrix R x.val (τ x).val) =
          ∑ τ ∈ T, ((Equiv.Perm.sign τ : ℤ) : R) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Equiv.Perm s ↦
        ∀ x : s, G.Adj x.val (τ x).val)]
      have h1 : (∑ τ ∈ T, Equiv.Perm.sign τ • ∏ x : s, G.adjMatrix R x.val (τ x).val) =
          ∑ τ ∈ T, ((Equiv.Perm.sign τ : ℤ) : R) :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          have hprod : ∏ x : s, G.adjMatrix R x.val (τ x).val = 1 :=
            Finset.prod_eq_one fun x _ ↦ by
              simp [adjMatrix_apply, (Finset.mem_filter.mp hτ).2 x]
          rw [hprod, Units.smul_def, zsmul_one]
      have h2 : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm s ↦
          ¬ ∀ x : s, G.Adj x.val (τ x).val),
          Equiv.Perm.sign τ • ∏ x : s, G.adjMatrix R x.val (τ x).val) = 0 :=
        Finset.sum_eq_zero fun τ hτ ↦ by
          have hnot := (Finset.mem_filter.mp hτ).2
          push Not at hnot
          obtain ⟨x, hx⟩ := hnot
          have hz : G.adjMatrix R x.val (τ x).val = 0 := by simp [adjMatrix_apply, hx]
          rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, smul_zero]
      change (∑ τ ∈ T, Equiv.Perm.sign τ • ∏ x : s, G.adjMatrix R x.val (τ x).val) +
        (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm s ↦ ¬ ∀ x : s, G.Adj x.val (τ x).val),
          Equiv.Perm.sign τ • ∏ x : s, G.adjMatrix R x.val (τ x).val) =
        ∑ τ ∈ T, ((Equiv.Perm.sign τ : ℤ) : R)
      rw [h1, h2, add_zero]
    rw [hrestrict]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_validPerms_iff.mpr ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by
          rw [hsupp_of τ hτ] at hu; rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
          exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] using
          congrFun (congrArg DFunLike.coe hEq) x.val)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_supportFinset],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_validPerms_iff.mp hval).2 x.val
                (hsuppσ ▸ x.property)⟩), Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_supportFinset_iff.mp (hsuppσ ▸ hx)).symm)
      (fun τ _ ↦ by rw [Equiv.Perm.sign_ofSubtype])
  rw [Finset.sum_congr rfl hsingle]
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_validPerms_iff.mp hσ).1⟩) _

private theorem support_eq_biUnion_cycleFactorsFinset (σ : Equiv.Perm V) :
    σ.supportFinset = σ.cycleFactorsFinset.biUnion Equiv.Perm.supportFinset :=
  Finset.ext fun _ ↦ by
    rw [Finset.mem_biUnion,
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]

private theorem neg_one_pow_mul_sign_eq_neg_one_pow_card_cycleFactorsFinset
    (R : Type*) [CommRing R] (σ : Equiv.Perm V) :
    (-1 : R) ^ #σ.supportFinset * ((Equiv.Perm.sign σ : ℤ) : R) =
      (-1 : R) ^ #σ.cycleFactorsFinset := by
  have hcard : #σ.supportFinset = ∑ c ∈ σ.cycleFactorsFinset, #c.supportFinset := by
    rw [support_eq_biUnion_cycleFactorsFinset, Finset.card_biUnion]
    intro c₁ hc₁ c₂ hc₂ hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne).disjoint_supportFinset
  let φ : Equiv.Perm V →* R :=
    ((Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) =
      ∏ c ∈ σ.cycleFactorsFinset, ((Equiv.Perm.sign c : ℤ) : R) := by
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    simpa [φ] using h1.symm
  rw [hcard, ← Finset.prod_pow_eq_pow_sum, hsign, ← Finset.prod_mul_distrib]
  have hterm : ∀ c ∈ σ.cycleFactorsFinset,
      (-1 : R) ^ #c.supportFinset * ((Equiv.Perm.sign c : ℤ) : R) = (-1 : R) := fun c hc ↦ by
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have h2 := hc_cyc.two_le_card_supportFinset
    rw [hc_cyc.sign, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    push_cast
    calc (-1 : R) ^ #c.supportFinset * -(-1 : R) ^ #c.supportFinset
        = -((-1 : R) ^ #c.supportFinset * (-1 : R) ^ #c.supportFinset) := by ring
      _ = -((-1 : R) ^ (#c.supportFinset + #c.supportFinset)) := by rw [pow_add]
      _ = -((-1 : R) ^ (2 * #c.supportFinset)) := by
        rw [show #c.supportFinset + #c.supportFinset = 2 * #c.supportFinset by omega]
      _ = -(((-1 : R) ^ 2) ^ #c.supportFinset) := by rw [pow_mul]
      _ = -1 := by norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

private theorem isDicycle_of_mem_cycleFactorsFinset {G : SimpleGraph V} {k : ℕ}
    [DecidableRel G.Adj] {σ : Equiv.Perm V} (hσ : σ ∈ validPerms G k) {c : Equiv.Perm V}
    (hc : c ∈ σ.cycleFactorsFinset) (h3 : 3 ≤ #c.supportFinset) : IsDicycle G c := by
  have hadj := (mem_validPerms_iff.mp hσ).2
  refine isDicycle_iff.mpr ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1, h3, fun u hu ↦ ?_⟩
  rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
  exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hc hu)

private noncomputable def sachsEdgesOfPerm (σ : Equiv.Perm V) : Finset (Sym2 V) :=
  (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
    (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u)))

private noncomputable def sachsCyclesOfPerm {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k) : Finset (SimpleCycle G) :=
  let F₃ := σ.cycleFactorsFinset.filter (fun c : Equiv.Perm V ↦ 3 ≤ #c.supportFinset)
  F₃.attach.image fun (c : {c : Equiv.Perm V // c ∈ F₃}) ↦
    toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ (Finset.mem_filter.mp c.property).1
      (Finset.mem_filter.mp c.property).2)

private theorem mem_sachsCyclesOfPerm_iff {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    {σ : Equiv.Perm V} (hσ : σ ∈ validPerms G k) {γ : SimpleCycle G} :
    γ ∈ sachsCyclesOfPerm σ hσ ↔
      ∃ (c : Equiv.Perm V) (hc : c ∈ σ.cycleFactorsFinset) (hc3 : 3 ≤ #c.supportFinset),
        toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ hc hc3) = γ := by
  unfold sachsCyclesOfPerm
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, _, rfl⟩
    exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, rfl⟩
  · rintro ⟨c, hc, hc3, rfl⟩
    exact ⟨⟨c, Finset.mem_filter.mpr ⟨hc, hc3⟩⟩, Finset.mem_attach _ _, rfl⟩

private theorem swapOfEdge_eq_of_card_support_eq_two {c : Equiv.Perm V}
    (hcard : #c.supportFinset = 2) {u : V} (hu : u ∈ c.supportFinset) :
    swapOfEdge s(u, c u) = c :=
  (swapOfEdge_mk u (c u)).trans (eq_swap_of_card_support_eq_two hcard hu).symm

private noncomputable def toSachsSubgraph {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k) : SachsSubgraph G k := by
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)
  let edges := sachsEdgesOfPerm σ
  let cycles := sachsCyclesOfPerm σ hσ
  have hadj := (mem_validPerms_iff.mp hσ).2
  have hedge_iff : ∀ e : Sym2 V, e ∈ edges ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ F₂ := fun e ↦ by
    simp only [edges, sachsEdgesOfPerm, Finset.mem_biUnion, Finset.mem_image, F₂, Finset.mem_filter]
    refine ⟨?_, fun ⟨hnd, hswap⟩ ↦ ?_⟩
    · rintro ⟨c, ⟨hmc, h2⟩, u, hu, rfl⟩
      have hcu : c u ≠ u := Equiv.Perm.mem_supportFinset_iff.mp hu
      have hswap : swapOfEdge s(u, c u) = c := swapOfEdge_eq_of_card_support_eq_two h2 hu
      exact ⟨by simpa [Sym2.mk_isDiag_iff] using hcu.symm, hswap.symm ▸ ⟨hmc, h2⟩⟩
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by rw [card_support_swapOfEdge hnd]; decide : 0 < #(swapOfEdge e).supportFinset)
      refine ⟨swapOfEdge e, hswap, u, hu, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hu' : u ∈ ({a, b} : Finset V) := by
          rw [support_swapOfEdge hnd, Sym2.toFinset_mk_eq] at hu
          exact hu
        rcases Finset.mem_insert.mp hu' with rfl | hb
        · simp [swapOfEdge_mk]
        · rw [Finset.mem_singleton.mp hb, swapOfEdge_mk, Equiv.swap_apply_right, Sym2.eq_swap]
  have hcyc_iff : ∀ γ : SimpleCycle G, γ ∈ cycles ↔
      ∃ (c : Equiv.Perm V) (hc : c ∈ σ.cycleFactorsFinset) (hc3 : 3 ≤ #c.supportFinset),
        toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ hc hc3) = γ :=
    fun γ ↦ mem_sachsCyclesOfPerm_iff hσ
  have hmem_e : ∀ ⦃e⦄, e ∈ edges → e ∈ G.edgeSet := fun e he ↦ by
    obtain ⟨hnd, hF₂⟩ := (hedge_iff e).mp he
    have hmc := (Finset.mem_filter.mp hF₂).1
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [card_support_swapOfEdge hnd]; decide : 0 < #(swapOfEdge e).supportFinset)
    have h_eq : e = s(u, swapOfEdge e u) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hu' : u ∈ ({a, b} : Finset V) := by
          rw [support_swapOfEdge hnd, Sym2.toFinset_mk_eq] at hu
          exact hu
        rcases Finset.mem_insert.mp hu' with rfl | hb
        · simp [swapOfEdge_mk]
        · rw [Finset.mem_singleton.mp hb, swapOfEdge_mk, Equiv.swap_apply_right, Sym2.eq_swap]
    rw [h_eq, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_supportFinset_le hmc hu)
  have hdisj_e : ∀ ⦃e₁⦄, e₁ ∈ edges → ∀ ⦃e₂⦄, e₂ ∈ edges → e₁ ≠ e₂ →
      Disjoint e₁.toFinset e₂.toFinset := fun e₁ h₁ e₂ h₂ hne ↦ by
    obtain ⟨hnd₁, hF₁⟩ := (hedge_iff e₁).mp h₁
    obtain ⟨hnd₂, hF₂⟩ := (hedge_iff e₂).mp h₂
    rw [← support_swapOfEdge hnd₁, ← support_swapOfEdge hnd₂]
    refine (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
      (Finset.mem_filter.mp hF₁).1
          (Finset.mem_filter.mp hF₂).1 fun h ↦ hne ?_).disjoint_supportFinset
    exact sym2_eq_of_toFinset_eq hnd₁ hnd₂
      ((support_swapOfEdge hnd₁).symm.trans (h ▸ support_swapOfEdge hnd₂))
  have hdisj_c : ∀ ⦃γ₁⦄, γ₁ ∈ cycles → ∀ ⦃γ₂⦄, γ₂ ∈ cycles → γ₁ ≠ γ₂ →
      Disjoint γ₁.verts γ₂.verts := fun γ₁ h₁ γ₂ h₂ hne ↦ by
    obtain ⟨c₁, hmc₁, h3₁, rfl⟩ := (hcyc_iff γ₁).mp h₁
    obtain ⟨c₂, hmc₂, h3₂, rfl⟩ := (hcyc_iff γ₂).mp h₂
    rw [verts_toSimpleCycle, verts_toSimpleCycle]
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hmc₁ hmc₂ fun h ↦ hne <| by
      subst h; rfl).disjoint_supportFinset
  have hdisj_ec : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃γ⦄, γ ∈ cycles → Disjoint e.toFinset γ.verts :=
    fun e he γ hγ ↦ by
      obtain ⟨hnd, hF₂⟩ := (hedge_iff e).mp he
      obtain ⟨hmc₁, h2⟩ := Finset.mem_filter.mp hF₂
      obtain ⟨c₂, hmc₂, h3, rfl⟩ := (hcyc_iff γ).mp hγ
      rw [← support_swapOfEdge hnd, verts_toSimpleCycle]
      exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hmc₁ hmc₂ fun h ↦ by
        rw [h] at h2; omega).disjoint_supportFinset
  have hsupp_union : edges.biUnion Sym2.toFinset ∪ cycles.biUnion SimpleCycle.verts =
      σ.supportFinset := by
    ext u
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion,
      Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]
    refine ⟨?_, fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    · rintro (⟨e, he, hu⟩ | ⟨γ, hγ, hu⟩)
      · obtain ⟨hnd, hF₂⟩ := (hedge_iff e).mp he
        exact ⟨swapOfEdge e, (Finset.mem_filter.mp hF₂).1, (support_swapOfEdge hnd).symm ▸ hu⟩
      · obtain ⟨c, hmc, h3, rfl⟩ := (hcyc_iff γ).mp hγ
        exact ⟨c, hmc,
          (verts_toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ hmc h3)).symm ▸ hu⟩
    · have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1.two_le_card_supportFinset
      by_cases h2 : #c.supportFinset = 2
      · have hsw : swapOfEdge s(u, c u) = c := swapOfEdge_eq_of_card_support_eq_two h2 hu
        refine Or.inl ⟨s(u, c u), (hedge_iff _).mpr ⟨?_, ?_⟩, by simp⟩
        · simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm
        · have hmem_sw : swapOfEdge s(u, c u) ∈ σ.cycleFactorsFinset := hsw.symm ▸ hmc
          have hcard_sw : #(swapOfEdge s(u, c u)).supportFinset = 2 := hsw.symm ▸ h2
          exact Finset.mem_filter.mpr ⟨hmem_sw, hcard_sw⟩
      · have h3 : 3 ≤ #c.supportFinset := by omega
        exact Or.inr ⟨toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ hmc h3),
          (hcyc_iff _).mpr ⟨c, hmc, h3, rfl⟩,
          (verts_toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ hmc h3)).symm ▸ hu⟩
  exact ⟨edges, cycles, hmem_e, hdisj_e, hdisj_c, hdisj_ec,
    (isSachsSubgraphPair_iff.mp (isSachsSubgraphPair_iff_card_union.mpr
      ⟨hmem_e, hdisj_e, hdisj_c, hdisj_ec,
        by rw [hsupp_union, (mem_validPerms_iff.mp hσ).1]⟩)).2.2.2.2⟩

private theorem toSachsSubgraph_edges {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k) :
    (toSachsSubgraph σ hσ).edges = sachsEdgesOfPerm σ :=
  rfl

private theorem toSachsSubgraph_cycles {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k) :
    (toSachsSubgraph σ hσ).cycles = sachsCyclesOfPerm σ hσ :=
  rfl

private theorem toSachsSubgraph_componentCount {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k) :
    (toSachsSubgraph σ hσ).componentCount = #σ.cycleFactorsFinset := by
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)
  let F₃ := σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₃ := by
    ext c; simp only [F₂, F₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_supportFinset
    by_cases h2 : #c.supportFinset = 2
    · exact Or.inl ⟨hc, h2⟩
    · exact Or.inr ⟨hc, by omega⟩
  have hdisj : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun c h₂ h₃ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₃).2; omega
  have hcardE : #(toSachsSubgraph σ hσ).edges = #F₂ := by
    by_cases hneV : Nonempty V
    · let g : Equiv.Perm V → Sym2 V := fun c ↦
        if h : #c.supportFinset = 2 then
          let u := (Finset.card_pos.mp (by omega : 0 < #c.supportFinset)).choose
          s(u, c u)
        else s(hneV.some, hneV.some)
      symm
      refine Finset.card_nbij g (fun c hc ↦ ?_) (fun c₁ h₁ c₂ h₂ hEq ↦ ?_) (fun e he ↦ ?_)
      · have h2 : #c.supportFinset = 2 := (Finset.mem_filter.mp hc).2
        have hu := (Finset.card_pos.mp (by omega : 0 < #c.supportFinset)).choose_spec
        simp only [g, h2, ↓reduceDIte, Finset.mem_coe, toSachsSubgraph_edges, sachsEdgesOfPerm]
        exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨_, hu, rfl⟩⟩
      · have h2₁ : #c₁.supportFinset = 2 := (Finset.mem_filter.mp h₁).2
        have h2₂ : #c₂.supportFinset = 2 := (Finset.mem_filter.mp h₂).2
        simp only [g, h2₁, h2₂, ↓reduceDIte] at hEq
        have hu₁ := (Finset.card_pos.mp (by omega : 0 < #c₁.supportFinset)).choose_spec
        have hu₂ := (Finset.card_pos.mp (by omega : 0 < #c₂.supportFinset)).choose_spec
        have hsw₁ := swapOfEdge_eq_of_card_support_eq_two h2₁ hu₁
        have hsw₂ := swapOfEdge_eq_of_card_support_eq_two h2₂ hu₂
        calc c₁ = swapOfEdge s(_, c₁ _) := hsw₁.symm
          _ = swapOfEdge s(_, c₂ _) := congrArg swapOfEdge hEq
          _ = c₂ := hsw₂
      · rw [Finset.mem_coe, toSachsSubgraph_edges, sachsEdgesOfPerm] at he
        obtain ⟨c, hc, hce⟩ := Finset.mem_biUnion.mp he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hce
        have h2 : #c.supportFinset = 2 := (Finset.mem_filter.mp hc).2
        refine ⟨c, Finset.mem_coe.mpr hc, ?_⟩
        simp only [g, h2, ↓reduceDIte]
        let u' := (Finset.card_pos.mp (by omega : 0 < #c.supportFinset)).choose
        have hu' : u' ∈ c.supportFinset :=
            (Finset.card_pos.mp (by omega : 0 < #c.supportFinset)).choose_spec
        have hnd1 : ¬ s(u', c u').IsDiag := by
          simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu').symm
        have hnd2 : ¬ s(u, c u).IsDiag := by
          simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm
        refine sym2_eq_of_toFinset_eq hnd1 hnd2 ?_
        rw [← support_swapOfEdge hnd1, ← support_swapOfEdge hnd2,
          swapOfEdge_eq_of_card_support_eq_two h2 hu',
          swapOfEdge_eq_of_card_support_eq_two h2 hu]
    · have hem : IsEmpty V := not_nonempty_iff.mp hneV
      have hE : (toSachsSubgraph σ hσ).edges = ∅ :=
        Finset.eq_empty_of_forall_notMem fun e _ ↦
          Sym2.ind (fun u _ ↦ hem.elim u) e
      have hF : F₂ = ∅ :=
        Finset.eq_empty_of_forall_notMem fun c hc ↦ by
          have h2 : #c.supportFinset = 2 := (Finset.mem_filter.mp hc).2
          obtain ⟨u, _⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
          exact hem.elim u
      rw [hE, hF]
      rfl
  have hcardC : #(toSachsSubgraph σ hσ).cycles = #F₃ := by
    rw [toSachsSubgraph_cycles, sachsCyclesOfPerm, Finset.card_image_of_injOn, Finset.card_attach]
    intro c₁ _ c₂ _ hEq
    apply Subtype.ext
    have hc₁ := isDicycle_of_mem_cycleFactorsFinset hσ
      (Finset.mem_filter.mp c₁.property).1 (Finset.mem_filter.mp c₁.property).2
    have hc₂ := isDicycle_of_mem_cycleFactorsFinset hσ
      (Finset.mem_filter.mp c₂.property).1 (Finset.mem_filter.mp c₂.property).2
    rcases hc₁.eq_or_eq_inv_of_toSimpleCycle_eq hc₂ hEq with h | h
    · exact h
    · exfalso
      have hdisj_s := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
        (Finset.mem_filter.mp c₁.property).1 (Finset.mem_filter.mp c₂.property).1 (fun hne ↦ by
          rw [hne] at h
          exact hc₂.inv_ne_self h.symm)).disjoint_supportFinset
      rw [h, Equiv.Perm.supportFinset_inv] at hdisj_s
      have h3 := hc₂.three_le_card_support
      have hnon : c₂.val.supportFinset.Nonempty := Finset.card_pos.mp (by omega)
      exact hnon.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
        (Finset.disjoint_left.mp hdisj_s hx hx))
  rw [SachsSubgraph.componentCount_def, hcardE, hcardC,
    ← Finset.card_union_of_disjoint hdisj, ← hpart]

private theorem exists_validPerm_of_sachsSubgraph {G : SimpleGraph V} {k : ℕ}
    [DecidableRel G.Adj] (H : SachsSubgraph G k) (orient : SimpleCycle G → Equiv.Perm V)
    (horient : ∀ γ ∈ H.cycles, ∃ hc : IsDicycle G (orient γ), toSimpleCycle hc = γ) :
    ∃ (σ : Equiv.Perm V) (hσ : σ ∈ validPerms G k),
      σ.cycleFactorsFinset = H.edges.image swapOfEdge ∪ H.cycles.image orient ∧
        toSachsSubgraph σ hσ = H := by
  let s : Finset (Equiv.Perm V) := H.edges.image swapOfEdge ∪ H.cycles.image orient
  have hnd : ∀ e ∈ H.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he)
  have hsw : ∀ e ∈ H.edges, (swapOfEdge e).supportFinset = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ γ ∈ H.cycles, (orient γ).supportFinset = γ.verts := fun γ hγ ↦ by
    obtain ⟨hc, hEq⟩ := horient γ hγ
    calc (orient γ).supportFinset = (toSimpleCycle hc).verts := (verts_toSimpleCycle hc).symm
      _ = γ.verts := by rw [hEq]
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨γ, hγ, rfl⟩
    · exact isCycle_swapOfEdge (hnd e he)
    · exact (horient γ hγ).choose.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨γ₁, hγ₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨γ₂, hγ₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact H.disjoint_edges he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs γ₂ hγ₂]; exact H.disjoint_edges_cycles he₁ hγ₂
    · rw [hcs γ₁ hγ₁, hsw e₂ he₂]; exact (H.disjoint_edges_cycles he₂ hγ₁).symm
    · rw [hcs γ₁ hγ₁, hcs γ₂ hγ₂]; exact H.disjoint_cycles hγ₁ hγ₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.supportFinset = H.verts := by
    rw [SachsSubgraph.verts_def]
    ext u
    rw [Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset, hcf]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨γ, hγ, hEq⟩ ↦ Or.inr ⟨γ, hγ, hcs γ hγ ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨γ, hγ, hu⟩ ↦ ⟨orient γ, Or.inr ⟨γ, hγ, rfl⟩, (hcs γ hγ).symm ▸ hu⟩)⟩
  have hσ : σ ∈ validPerms G k := mem_validPerms_iff.mpr ⟨by rw [hsupp, H.card_verts], fun u hu ↦ by
    obtain ⟨c, hc, huc⟩ :=
        Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]
    rw [hcf] at hc; simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨γ, hγ, rfl⟩
    · exact adj_swapOfEdge (H.mem_edgeSet he) huc
    · exact (horient γ hγ).choose.adj huc⟩
  refine ⟨σ, hσ, hcf, SachsSubgraph.ext ?_ ?_⟩
  · ext e
    rw [toSachsSubgraph_edges, sachsEdgesOfPerm]
    refine ⟨?_, fun he ↦ ?_⟩
    · intro hmem
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨c, hmc, hce⟩ := hmem
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hce
      obtain ⟨hm, h2⟩ := Finset.mem_filter.mp hmc
      have hswap : swapOfEdge s(u, c u) = c := swapOfEdge_eq_of_card_support_eq_two h2 hu
      rw [hcf] at hm; simp only [s, Finset.mem_union, Finset.mem_image] at hm
      rcases hm with ⟨e', he', hEq⟩ | ⟨γ, hγ, hEq⟩
      · have hnd_u : ¬ s(u, c u).IsDiag := by
          simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_supportFinset_iff.mp hu).symm
        have hfin : s(u, c u).toFinset = e'.toFinset := by
          rw [← support_swapOfEdge hnd_u, hswap, ← hEq, hsw e' he']
        exact (sym2_eq_of_toFinset_eq (hnd e' he') hnd_u hfin.symm) ▸ he'
      · have h3 := (horient γ hγ).choose.three_le_card_support; rw [hEq] at h3; omega
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by rw [hsw e he, Sym2.card_toFinset_of_not_isDiag e (hnd e he)]; decide :
          0 < #(swapOfEdge e).supportFinset)
      have h_eq : e = s(u, swapOfEdge e u) := by
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd s(a, b) he
          have hu' : u ∈ ({a, b} : Finset V) := by
            rw [hsw s(a, b) he, Sym2.toFinset_mk_eq] at hu
            exact hu
          rcases Finset.mem_insert.mp hu' with rfl | hb
          · simp [swapOfEdge_mk]
          · rw [Finset.mem_singleton.mp hb, swapOfEdge_mk, Equiv.swap_apply_right, Sym2.eq_swap]
      rw [h_eq]
      refine Finset.mem_biUnion.mpr ⟨swapOfEdge e, Finset.mem_filter.mpr
        ⟨by rw [hcf]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩),
          card_support_swapOfEdge (hnd e he)⟩, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  · ext γ
    rw [toSachsSubgraph_cycles, mem_sachsCyclesOfPerm_iff hσ]
    refine ⟨?_, fun hγ ↦ ?_⟩
    · rintro ⟨c, hmc, h3, hEq⟩
      rw [hcf] at hmc; simp only [s, Finset.mem_union, Finset.mem_image] at hmc
      rcases hmc with ⟨e, he, rfl⟩ | ⟨γ', hγ', rfl⟩
      · have h2 := card_support_swapOfEdge (hnd e he); omega
      · obtain ⟨hc', hEq'⟩ := horient γ' hγ'
        have hEq'' : toSimpleCycle (isDicycle_of_mem_cycleFactorsFinset hσ
            (by rw [hcf]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨γ', hγ', rfl⟩))
            h3) = toSimpleCycle hc' :=
          SimpleCycle.ext (by simp)
        rwa [← hEq, hEq'', hEq']
    · obtain ⟨hc', hEq'⟩ := horient γ hγ
      have hmem_s : orient γ ∈ σ.cycleFactorsFinset := by
        rw [hcf]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨γ, hγ, rfl⟩)
      exact ⟨orient γ, hmem_s, hc'.three_le_card_support, hEq'⟩

/-- Every permutation `σ` supported on `k` vertices whose arcs lie in `G` induces a
`k`-vertex Sachs subgraph `H : SachsSubgraph G k` whose isolated edges come from `2`-cycles of
`σ` and whose simple cycles correspond to directed-cycle factors of length at least `3` of `σ`. -/
theorem exists_sachsSubgraph_of_perm {G : SimpleGraph V} {k : ℕ}
    {σ : Equiv.Perm V} (hcard : #σ.supportFinset = k)
    (hadj : ∀ u ∈ σ.supportFinset, G.Adj u (σ u)) :
    ∃ H : SachsSubgraph G k,
      H.edges = (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
        (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u))) ∧
      (∀ c ∈ σ.cycleFactorsFinset, 3 ≤ #c.supportFinset →
        ∃ hc : IsDicycle G c, toSimpleCycle hc ∈ H.cycles) ∧
      (∀ γ ∈ H.cycles, ∃ (c : Equiv.Perm V) (_ : c ∈ σ.cycleFactorsFinset)
        (_ : 3 ≤ #c.supportFinset) (hc : IsDicycle G c), toSimpleCycle hc = γ) := by
  classical
  have hσ : σ ∈ validPerms G k := mem_validPerms_iff.mpr ⟨hcard, hadj⟩
  refine ⟨toSachsSubgraph σ hσ, toSachsSubgraph_edges σ hσ, fun c hc hc3 ↦ ?_, fun γ hγ ↦ ?_⟩
  · exact ⟨isDicycle_of_mem_cycleFactorsFinset hσ hc hc3,
      (mem_sachsCyclesOfPerm_iff hσ).mpr ⟨c, hc, hc3, rfl⟩⟩
  · obtain ⟨c, hc, hc3, hEq⟩ := (mem_sachsCyclesOfPerm_iff hσ).mp hγ
    exact ⟨c, hc, hc3, isDicycle_of_mem_cycleFactorsFinset hσ hc hc3, hEq⟩

/-- Every `k`-vertex Sachs subgraph `H : SachsSubgraph G k` equipped with an orientation
`orient γ` for each cycle `γ ∈ H.cycles` is realized by a permutation `σ : Equiv.Perm V`
supported on `k` vertices whose cycle factors are `{swapOfEdge e | e ∈ H.edges}` together with
`{orient γ | γ ∈ H.cycles}`. -/
theorem exists_perm_of_sachsSubgraph {G : SimpleGraph V} {k : ℕ}
    (H : SachsSubgraph G k) (orient : SimpleCycle G → Equiv.Perm V)
    (horient : ∀ γ ∈ H.cycles, ∃ hc : IsDicycle G (orient γ), toSimpleCycle hc = γ) :
    ∃ σ : Equiv.Perm V, #σ.supportFinset = k ∧ (∀ u ∈ σ.supportFinset, G.Adj u (σ u)) ∧
      σ.cycleFactorsFinset = H.edges.image swapOfEdge ∪ H.cycles.image orient := by
  classical
  obtain ⟨σ, hσ, hcf, _⟩ := exists_validPerm_of_sachsSubgraph H orient horient
  exact ⟨σ, (mem_validPerms_iff.mp hσ).1, (mem_validPerms_iff.mp hσ).2, hcf⟩

private theorem card_fiber_toSachsSubgraph {G : SimpleGraph V} {k : ℕ} [DecidableRel G.Adj]
    (H : SachsSubgraph G k) :
    #((validPerms G k).attach.filter fun p ↦ toSachsSubgraph p.val p.property = H) =
      2 ^ H.cycleComponentCount := by
  let base : SimpleCycle G → Equiv.Perm V := fun γ ↦
    (exists_isDicycle_of_simpleCycle γ).choose
  have hbase : ∀ γ : SimpleCycle G,
      ∃ hc : IsDicycle G (base γ), toSimpleCycle hc = γ := fun γ ↦
    (exists_isDicycle_of_simpleCycle γ).choose_spec
  let orientA : Finset (SimpleCycle G) → SimpleCycle G → Equiv.Perm V :=
    fun A γ ↦ if γ ∈ A then (base γ)⁻¹ else base γ
  have horientA : ∀ A, ∀ γ ∈ H.cycles,
      ∃ hc : IsDicycle G (orientA A γ), toSimpleCycle hc = γ := fun A γ _ ↦ by
    by_cases hγA : γ ∈ A
    · simp only [orientA, hγA, ↓reduceIte]
      obtain ⟨hc, hEq⟩ := hbase γ
      exact ⟨hc.inv, (toSimpleCycle_inv hc).trans hEq⟩
    · simp only [orientA, hγA, ↓reduceIte]
      exact hbase γ
  let build : Finset (SimpleCycle G) → {σ : Equiv.Perm V // σ ∈ validPerms G k} := fun A ↦
    let hex := exists_validPerm_of_sachsSubgraph H (orientA A) (horientA A)
    ⟨hex.choose, hex.choose_spec.choose⟩
  have hbuild : ∀ A,
      (build A).val.cycleFactorsFinset = H.edges.image swapOfEdge ∪ H.cycles.image (orientA A) ∧
        toSachsSubgraph (build A).val (build A).property = H := fun A ↦
    (exists_validPerm_of_sachsSubgraph H (orientA A) (horientA A)).choose_spec.choose_spec
  rw [SachsSubgraph.cycleComponentCount_def, ← Finset.card_powerset H.cycles]
  symm
  refine Finset.card_nbij build
    (fun A _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hbuild A).2⟩) ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hmem_iff : ∀ A, ∀ γ ∈ H.cycles,
        (base γ)⁻¹ ∈ (build A).val.cycleFactorsFinset ↔ γ ∈ A := fun A γ hγ ↦ by
      rw [(hbuild A).1]
      simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hγA ↦ Or.inr ⟨γ, hγ, by simp [orientA, hγA]⟩⟩
      rintro (⟨e, he, hE⟩ | ⟨γ', hγ', hE⟩)
      · have h2 := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he))
        have h3 := (hbase γ).choose.three_le_card_support
        rw [hE, Equiv.Perm.supportFinset_inv] at h2
        omega
      · have hγeq : γ' = γ := by
          by_contra hne
          have hd := H.disjoint_cycles hγ' hγ hne
          obtain ⟨hc', hEq'⟩ := horientA A γ' hγ'
          obtain ⟨hc, hEq''⟩ := hbase γ
          have h1 : γ'.verts = (orientA A γ').supportFinset := by
            calc γ'.verts = (toSimpleCycle hc').verts := by rw [hEq']
              _ = (orientA A γ').supportFinset := verts_toSimpleCycle hc'
          have h2 : γ.verts = (base γ)⁻¹.supportFinset := by
            calc γ.verts = (toSimpleCycle hc).verts := by rw [hEq'']
              _ = (base γ).supportFinset := verts_toSimpleCycle hc
              _ = (base γ)⁻¹.supportFinset := (Equiv.Perm.supportFinset_inv (base γ)).symm
          rw [h1, h2, hE] at hd
          have h3 := hc.three_le_card_support
          have hnon : (base γ)⁻¹.supportFinset.Nonempty :=
            Finset.card_pos.mp (by rw [Equiv.Perm.supportFinset_inv]; omega)
          exact hnon.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
            (Finset.disjoint_left.mp hd hx hx))
        rcases hγeq with rfl
        by_contra hnot
        simp only [orientA, hnot, ↓reduceIte] at hE
        exact (hbase γ').choose.inv_ne_self hE.symm
    ext γ
    by_cases hγ : γ ∈ H.cycles
    · rw [← hmem_iff A₁ γ hγ, ← hmem_iff A₂ γ hγ, congrArg Subtype.val hEq]
    · simp [show γ ∉ A₁ from fun h ↦ hγ (Finset.mem_powerset.mp hA₁ h),
        show γ ∉ A₂ from fun h ↦ hγ (Finset.mem_powerset.mp hA₂ h)]
  · intro ⟨σ, hσ⟩ hp
    have hto : toSachsSubgraph σ hσ = H := (Finset.mem_filter.mp hp).2
    let A := H.cycles.filter (fun γ ↦ (base γ)⁻¹ ∈ σ.cycleFactorsFinset)
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), Subtype.ext ?_⟩
    have hcf_eq : (build A).val.cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [(hbuild A).1]
      ext c
      simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hc ↦ ?_⟩
      · rintro (⟨e, he, rfl⟩ | ⟨γ, hγ, rfl⟩)
        · have he' : e ∈ (toSachsSubgraph σ hσ).edges := hto ▸ he
          rw [toSachsSubgraph_edges, sachsEdgesOfPerm] at he'
          obtain ⟨c', hmc', hce'⟩ := Finset.mem_biUnion.mp he'
          obtain ⟨u, hu, hEu⟩ := Finset.mem_image.mp hce'
          obtain ⟨_, h2'⟩ := Finset.mem_filter.mp hmc'
          have hswap : swapOfEdge s(u, c' u) = c' :=
            swapOfEdge_eq_of_card_support_eq_two h2' hu
          rwa [← hEu, hswap]
        · by_cases hγA : γ ∈ A
          · simp only [orientA, hγA, ↓reduceIte]; exact (Finset.mem_filter.mp hγA).2
          · simp only [orientA, hγA, ↓reduceIte]
            have hγ' : γ ∈ (toSachsSubgraph σ hσ).cycles := hto ▸ hγ
            rw [toSachsSubgraph_cycles, mem_sachsCyclesOfPerm_iff hσ] at hγ'
            obtain ⟨c', hmc', h3', hEqc⟩ := hγ'
            have hsc1 := isDicycle_of_mem_cycleFactorsFinset hσ hmc' h3'
            obtain ⟨hc_b, hEq_b⟩ := hbase γ
            have hto_eq : toSimpleCycle hsc1 = toSimpleCycle hc_b := hEqc.trans hEq_b.symm
            rcases hsc1.eq_or_eq_inv_of_toSimpleCycle_eq hc_b hto_eq with h1 | h1
            · rwa [← h1]
            · exact (hγA (Finset.mem_filter.mpr ⟨hγ, h1 ▸ hmc'⟩)).elim
      · have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have h2le := hc_cyc.two_le_card_supportFinset
        by_cases h2 : #c.supportFinset = 2
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
          have hswap : swapOfEdge s(u, c u) = c :=
            swapOfEdge_eq_of_card_support_eq_two h2 hu
          have he_mem : s(u, c u) ∈ H.edges := by
            rw [← hto, toSachsSubgraph_edges, sachsEdgesOfPerm]
            exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, h2⟩,
              Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
          exact Or.inl ⟨s(u, c u), he_mem, hswap⟩
        · have h3 : 3 ≤ #c.supportFinset := by omega
          let hc_di := isDicycle_of_mem_cycleFactorsFinset hσ hc h3
          let γ := toSimpleCycle hc_di
          have hγ : γ ∈ H.cycles := by
            rw [← hto, toSachsSubgraph_cycles, mem_sachsCyclesOfPerm_iff hσ]
            exact ⟨c, hc, h3, rfl⟩
          refine Or.inr ⟨γ, hγ, ?_⟩
          obtain ⟨hc_b, hEq_b⟩ := hbase γ
          have hto_eq : toSimpleCycle hc_di = toSimpleCycle hc_b := hEq_b.symm
          rcases hc_di.eq_or_eq_inv_of_toSimpleCycle_eq hc_b hto_eq with h1 | h1
          · have hnot : γ ∉ A := fun hm' ↦ by
              have hinv : (base γ)⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm').2
              have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
                hinv hc (by rw [← h1]; exact hc_di.inv_ne_self)).disjoint_supportFinset
              rw [Equiv.Perm.supportFinset_inv, ← h1] at hd
              have hnon : c.supportFinset.Nonempty := Finset.card_pos.mp (by omega)
              exact hnon.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
                (Finset.disjoint_left.mp hd hx hx))
            simp only [orientA, hnot, ↓reduceIte]; exact h1.symm
          · have hmemA : γ ∈ A := Finset.mem_filter.mpr ⟨hγ, h1 ▸ hc⟩
            simp only [orientA, hmemA, ↓reduceIte]
            exact h1.symm
    change (build A).val = σ
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A).val,
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]
    congr 1

/-- **Sachs' Coefficient Theorem** (for the reversed characteristic polynomial `det (1 - X A(G))`
over an arbitrary commutative ring `R`): for every `k : ℕ`, the `k`-th coefficient of
`(G.adjMatrix R).charpolyRev` equals
`∑ H ∈ G.sachsSubgraphs k, (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount`. -/
theorem coeff_charpolyRev_adjMatrix_eq_sum_sachs (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] (k : ℕ) :
    (G.adjMatrix R).charpolyRev.coeff k =
      ∑ H ∈ G.sachsSubgraphs k,
        (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount := by
  classical
  rw [Matrix.coeff_charpolyRev, sum_minors_adjMatrix_eq_sum_validPerms, Finset.mul_sum]
  have hwt : ∀ σ ∈ validPerms G k,
      (-1 : R) ^ k * ((Equiv.Perm.sign σ : ℤ) : R) =
        (-1 : R) ^ #σ.cycleFactorsFinset := fun σ hσ ↦ by
    rw [← (mem_validPerms_iff.mp hσ).1]
    exact neg_one_pow_mul_sign_eq_neg_one_pow_card_cycleFactorsFinset R σ
  rw [Finset.sum_congr rfl hwt, ← Finset.sum_attach (validPerms G k)
      (fun σ ↦ (-1 : R) ^ #σ.cycleFactorsFinset)]
  rw [← Finset.sum_fiberwise_of_maps_to (g :=
      fun p : validPerms G k ↦ toSachsSubgraph p.val p.property)
      (t := G.sachsSubgraphs k) (fun p _ ↦ mem_sachsSubgraphs _)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hterm :
      ∀ p ∈ (validPerms G k).attach.filter (fun p ↦ toSachsSubgraph p.val p.property = H),
        (-1 : R) ^ #p.val.cycleFactorsFinset = (-1 : R) ^ H.componentCount := fun p hp ↦ by
    rw [← toSachsSubgraph_componentCount p.val p.property, (Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fiber_toSachsSubgraph H, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- **Sachs' Coefficient Theorem** (for the monic characteristic polynomial `charpoly (A(G))`
over an arbitrary commutative ring `R`): for every `k ≤ Fintype.card V`, the coefficient of
`X ^ (Fintype.card V - k)` in `(G.adjMatrix R).charpoly` equals
`∑ H ∈ G.sachsSubgraphs k, (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount`. -/
theorem coeff_charpoly_adjMatrix_eq_sum_sachs (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) =
      ∑ H ∈ G.sachsSubgraphs k,
        (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount := by
  nontriviality R
  have hrev : (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) =
      (G.adjMatrix R).charpolyRev.coeff k := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hk]
  exact hrev.trans (G.coeff_charpolyRev_adjMatrix_eq_sum_sachs R k)

/-- **Sachs' Coefficient Theorem** for the signed adjacency characteristic polynomial
`G.signedAdjCharpoly R = det (A(G) - X · I)`: for every `k ≤ Fintype.card V`, the coefficient of
`X ^ (Fintype.card V - k)` equals `(-1) ^ (Fintype.card V)` times the Sachs sum. -/
theorem coeff_signedAdjCharpoly_eq_sum_sachs (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    (G.signedAdjCharpoly R).coeff (Fintype.card V - k) =
      (-1 : R) ^ Fintype.card V *
        ∑ H ∈ G.sachsSubgraphs k,
          (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly,
    show (-1 : R[X]) ^ Fintype.card V = Polynomial.C ((-1 : R) ^ Fintype.card V) by simp,
    Polynomial.coeff_C_mul, G.coeff_charpoly_adjMatrix_eq_sum_sachs R hk]

/-- The `1`-st coefficient of `(G.adjMatrix R).charpolyRev` equals `0` (as `G` is loopless). -/
theorem coeff_charpolyRev_adjMatrix_one (G : SimpleGraph V) (R : Type*) [CommRing R]
    [DecidableRel G.Adj] :
    (G.adjMatrix R).charpolyRev.coeff 1 = 0 := by
  rw [coeff_charpolyRev_adjMatrix_eq_sum_sachs]
  simp

/-- **First nonvanishing odd-cycle coefficient formula** (reversed characteristic polynomial):
if `Odd m` and `G` has no odd simple cycle of length strictly less than `m`, then
`coeff ((G.adjMatrix R).charpolyRev) m = -2 * (G.cycleCount m : R)`. -/
theorem coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {m : ℕ} (hm : Odd m)
    (hmin : ∀ j, Odd j → j < m → G.cycleCount j = 0) :
    (G.adjMatrix R).charpolyRev.coeff m = -2 * (G.cycleCount m : R) := by
  rw [G.coeff_charpolyRev_adjMatrix_eq_sum_sachs R m]
  have hterm : ∀ H ∈ G.sachsSubgraphs m,
      (-1 : R) ^ H.componentCount * (2 : R) ^ H.cycleComponentCount = (-2 : R) := fun H _ ↦ by
    rw [H.componentCount_eq_one_of_min_odd hm hmin, H.cycleComponentCount_eq_one_of_min_odd hm hmin]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    G.card_sachsSubgraphs_eq_cycleCount_of_min_odd hm hmin]
  ring

/-- **First nonvanishing odd-cycle coefficient formula** (monic characteristic polynomial):
if `Odd m`, `m ≤ Fintype.card V`, and `G` has no odd simple cycle of length strictly less than `m`,
then `(G.adjMatrix R).charpoly.coeff (Fintype.card V - m) = -2 * (G.cycleCount m : R)`. -/
theorem coeff_charpoly_adjMatrix_eq_neg_two_mul_cycleCount (G : SimpleGraph V) (R : Type*)
    [CommRing R] [DecidableRel G.Adj] {m : ℕ} (hm : Odd m) (hle : m ≤ Fintype.card V)
    (hmin : ∀ j, Odd j → j < m → G.cycleCount j = 0) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - m) = -2 * (G.cycleCount m : R) := by
  nontriviality R
  have hrev : (G.adjMatrix R).charpoly.coeff (Fintype.card V - m) =
      (G.adjMatrix R).charpolyRev.coeff m := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hle]
  exact hrev.trans (G.coeff_charpolyRev_adjMatrix_eq_neg_two_mul_cycleCount R hm hmin)

/-- Integer specialization of the first nonvanishing odd-cycle coefficient formula for `charpoly`:
if `Odd m`, `m ≤ Fintype.card V`, and `G` has no odd simple cycle shorter than `m`, then
`(G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - m) = -2 * (G.cycleCount m : ℤ)`. -/
theorem coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : Odd m) (hle : m ≤ Fintype.card V)
    (hmin : ∀ j, Odd j → j < m → G.cycleCount j = 0) :
    (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - m) = -2 * (G.cycleCount m : ℤ) :=
  G.coeff_charpoly_adjMatrix_eq_neg_two_mul_cycleCount ℤ hm hle hmin

/-- In any nonbipartite finite simple graph `G`, the `(Fintype.card V - G.oddGirth)`-th
coefficient of `(G.adjMatrix R).charpoly` equals `-2 * (G.cycleCount G.oddGirth : R)`. -/
theorem coeff_charpoly_adjMatrix_oddGirth {G : SimpleGraph V} (R : Type*) [CommRing R]
    [DecidableRel G.Adj] (hnb : ¬ G.IsBipartite) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - G.oddGirth) =
      -2 * (G.cycleCount G.oddGirth : R) :=
  G.coeff_charpoly_adjMatrix_eq_neg_two_mul_cycleCount R (odd_oddGirth hnb) (oddGirth_le_card hnb)
    fun _ hj hlt ↦ cycleCount_eq_zero_of_odd_lt_oddGirth hj hlt

end SachsProof

end SimpleGraph
