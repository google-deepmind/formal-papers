/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Planar 5-Degeneracy Orderings and the Cox--Martin Cycle Reduction

Develops planar $5$-degeneracy orderings, $K_{3,3}$-freeness of topologically planar graphs, and
a self-contained proof under standard Lean axioms of Cox--Martin's even-cycle reduction lemma:
every $n$-vertex topologically planar simple graph contains at most
$\beta(k)\,n^k + o(n^k)$ unlabelled copies of $C_{2k}$ for every $k \ge 3$.

## Main declarations
* `SimpleGraph.IsTopologicallyPlanar.exists_outDegree_le_five_order`,
  `SimpleGraph.IsTopologicallyPlanar.completeBipartiteGraph_fin3_free`: planar $5$-degeneracy
  bijection and $K_{3,3}$-freeness.
* `SimpleGraph.coxMartin_cycle_reduction`: Cox--Martin's even-cycle reduction lemma on finite
  topologically planar simple graphs (`3 ≤ k`).

## References

* Zequn Lv, Ervin Győri, Zhen He, Nika Salia, Casey Tompkins, et al., *The maximum number of
  copies of an even cycle in a planar graph*, arXiv:2205.15810 (2022) (source licensed under CC
  BY 4.0).
-/
@[expose] public section
open Filter Finset Function
open scoped Topology
namespace SimpleGraph
/-! ### Planar 5-Degeneracy Orderings and $K_{3,3}$-Freeness -/
section PlanarStructure
variable {V : Type*}
private lemma exists_degree_le_five [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) :
    ∃ v : V, G.degree v ≤ 5 := by
  by_contra hnot
  push Not at hnot
  have hsum_gt : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    have hle : ∑ _v : V, 6 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hnot v
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
  rw [G.sum_degrees_eq_twice_card_edges] at hsum_gt
  by_cases hcard3 : 3 ≤ Fintype.card V
  · have hEuler := (hpl.euler_edge_bounds).1 (by rwa [Nat.card_eq_fintype_card])
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hEuler
    omega
  · have hv0 : V := Classical.arbitrary V
    have hle : G.degree hv0 ≤ Fintype.card V - 1 := Nat.le_pred_of_lt (G.degree_lt_card_verts hv0)
    have h6 := hnot hv0
    omega

private lemma exists_outDegree_le_five_order_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar →
      ∃ rk : V ≃ Fin n,
        ∀ v : V, (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ rk v < rk w).card ≤ 5 := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ hcard _
    have hem : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty V (Fin 0), fun v ↦ isEmptyElim v⟩
  | succ n ih =>
    intro V _ G _ hcard hpl
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_degree_le_five hpl
    let S : Set V := {v | v ≠ v₀}
    let _ : DecidablePred (· ∈ S) := fun v ↦ inferInstanceAs (Decidable (v ≠ v₀))
    have hScard : Fintype.card S = n := by
      have hsub : (Finset.univ.filter (· ∈ S)) = Finset.univ.erase v₀ := by
        ext v; simp [S]
      rw [Fintype.card_ofFinset (Finset.univ.filter (· ∈ S)) (fun _ ↦ by simp [S]), hsub,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
      omega
    obtain ⟨rk', hrk'⟩ := ih (G := G.induce S) hScard (hpl.induce S)
    let rk : V ≃ Fin (n + 1) :=
      { toFun := fun v ↦ if hv : v = v₀ then 0 else (rk' ⟨v, hv⟩).succ
        invFun := Fin.cases v₀ (fun j ↦ (rk'.symm j).val)
        left_inv := fun v ↦ by
          by_cases hv : v = v₀
          · subst hv; simp
          · simp [hv]
        right_inv := fun j ↦ by
          refine Fin.cases ?_ ?_ j
          · simp
          · intro j'
            have hne' : (rk'.symm j').val ≠ v₀ := (rk'.symm j').property
            simp [hne'] }
    refine ⟨rk, fun v ↦ ?_⟩
    rcases eq_or_ne v v₀ with rfl | hv
    · refine (Finset.card_le_card (fun w hw ↦ ?_)).trans hv₀
      rw [Finset.mem_filter] at hw
      exact (G.mem_neighborFinset v w).mpr hw.2.1
    · let T := Finset.univ.filter fun w : V ↦ G.Adj v w ∧ rk v < rk w
      let T' := Finset.univ.filter fun w : S ↦ (G.induce S).Adj ⟨v, hv⟩ w ∧ rk' ⟨v, hv⟩ < rk' w
      have hle_map : T.card ≤ T'.card := by
        have hfun : ∀ w ∈ T, w ≠ v₀ := by
          intro w hw hweq
          rw [Finset.mem_filter] at hw
          have hlt := hw.2.2
          subst hweq
          have h0 : rk w = 0 := by simp [rk]
          rw [h0] at hlt
          exact Nat.not_lt_zero _ hlt
        let f : V → S := fun w ↦ if hw : w = v₀ then ⟨v, hv⟩ else ⟨w, hw⟩
        refine Finset.card_le_card_of_injOn f (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
        · rw [Finset.mem_coe] at hw ⊢
          have hw0 := hfun w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp [f, hw0, hw.2.1]
          · have hlt := hw.2.2
            dsimp [rk] at hlt
            rw [dite_eq_right (fun h ↦ (hv h).elim),
              dite_eq_right (fun h ↦ (hw0 h).elim)] at hlt
            simpa [f, hw0] using Fin.succ_lt_succ_iff.mp hlt
        · rw [Finset.mem_coe] at hw₁ hw₂
          have hw₁0 := hfun w₁ hw₁
          have hw₂0 := hfun w₂ hw₂
          simp only [f, hw₁0, hw₂0, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      exact hle_map.trans (hrk' ⟨v, hv⟩)

/-- Every finite topologically planar simple graph admits a $5$-degeneracy ordering
`rk : V ≃ Fin (Fintype.card V)` in which every vertex has at most `5` higher-ranked neighbors. -/
theorem IsTopologicallyPlanar.exists_outDegree_le_five_order [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) :
    ∃ rk : V ≃ Fin (Fintype.card V),
      ∀ v : V,
        (by classical exact (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ rk v < rk w).card) ≤
          5 := by
  classical
  exact exists_outDegree_le_five_order_aux (Fintype.card V) rfl hpl

/-- Every topologically planar simple graph is $K_{3,3}$-free. -/
theorem IsTopologicallyPlanar.completeBipartiteGraph_fin3_free {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := fun ⟨f⟩ ↦
  not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (f.isTopologicallyPlanar hpl)

private lemma sym2_toFinset_inj_of_not_isDiag [DecidableEq V] {e₁ e₂ : Sym2 V}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have ha : a = c ∨ a = d := by
    have : a ∈ s(c, d).toFinset := heq ▸ (by simp : a ∈ s(a, b).toFinset)
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ s(c, d).toFinset := heq ▸ (by simp : b ∈ s(a, b).toFinset)
    simpa using this
  have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h₁
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hab rfl).elim

private lemma commonNeighbors_pair_card_le_two_of_free [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G)
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (by classical exact (Finset.univ.filter fun v : V ↦
      (∀ u ∈ e₁, G.Adj v u) ∧ (∀ u ∈ e₂, G.Adj v u)).card) ≤ 2 := by
  classical
  let C := Finset.univ.filter fun v : V ↦ (∀ u ∈ e₁, G.Adj v u) ∧ (∀ u ∈ e₂, G.Adj v u)
  let U := e₁.toFinset ∪ e₂.toFinset
  have hU : 3 ≤ U.card := by
    by_contra hlt
    have hc1 : e₁.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₁ h₁
    have hc2 : e₂.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₂ h₂
    have he1 : e₁.toFinset = U := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have he2 : e₂.toFinset = U :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hne (sym2_toFinset_inj_of_not_isDiag h₁ h₂ (he1.trans he2.symm))
  by_contra hCgt
  have hC3 : 3 ≤ C.card := by change ¬ C.card ≤ 2 at hCgt; omega
  obtain ⟨U₃, hU₃_sub, hU₃_card⟩ := Finset.exists_subset_card_eq hU
  obtain ⟨C₃, hC₃_sub, hC₃_card⟩ := Finset.exists_subset_card_eq hC3
  let u : Fin 3 → V := fun i ↦ ((U₃.equivFinOfCardEq hU₃_card).symm i).val
  let v : Fin 3 → V := fun j ↦ ((C₃.equivFinOfCardEq hC₃_card).symm j).val
  have hu_inj : Injective u := fun _ _ h ↦
    (U₃.equivFinOfCardEq hU₃_card).symm.injective (Subtype.ext h)
  have hv_inj : Injective v := fun _ _ h ↦
    (C₃.equivFinOfCardEq hC₃_card).symm.injective (Subtype.ext h)
  have hadj : ∀ i j : Fin 3, G.Adj (u i) (v j) := fun i j ↦ by
    have hui : u i ∈ U := hU₃_sub ((U₃.equivFinOfCardEq hU₃_card).symm i).property
    have hvj : v j ∈ C := hC₃_sub ((C₃.equivFinOfCardEq hC₃_card).symm j).property
    rw [Finset.mem_filter] at hvj
    rw [Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_toFinset] at hui
    exact hui.elim (fun h ↦ (hvj.2.1 _ h).symm) (fun h ↦ (hvj.2.2 _ h).symm)
  have hdisj : ∀ i j : Fin 3, u i ≠ v j := fun i j ↦ G.ne_of_adj (hadj i j)
  let f : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
    { toHom :=
        { toFun := Sum.elim u v
          map_rel' := by
            rintro (i₁ | j₁) (i₂ | j₂) h
            · simp at h
            · exact hadj i₁ j₂
            · exact (hadj i₂ j₁).symm
            · simp at h }
      injective' := by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congrArg Sum.inl (hu_inj h)
        · exact (hdisj i₁ j₂ h).elim
        · exact (hdisj i₂ j₁ h.symm).elim
        · exact congrArg Sum.inr (hv_inj h) }
  exact hfree ⟨f⟩
end PlanarStructure
/-! ### Cox--Martin Even-Cycle Reduction Lemma -/
section CoxMartinReduction
private lemma indep_cycleGraph_card_le_and_eq_even_or_odd {k : ℕ} (hk : 3 ≤ k)
    (I : Finset (Fin (2 * k)))
    (hindep : ∀ ⦃i j : Fin (2 * k)⦄, i ∈ I → j ∈ I → ¬ (cycleGraph (2 * k)).Adj i j) :
    I.card ≤ k ∧
      (I.card = k →
        I = (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 0) ∨
        I = (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1)) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → ℕ := fun i ↦ (if i ∈ I then 1 else 0) + (if i + 1 ∈ I then 1 else 0)
  have hf_le : ∀ i : Fin (2 * k), f i ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ I <;> by_cases hi1 : i + 1 ∈ I
    · exact absurd (TauCeti.cycleGraph_adj_add_one (by omega) i) (hindep hi hi1)
    · simp [f, hi, hi1]
    · simp [f, hi, hi1]
    · simp [f, hi, hi1]
  have hf_sum : ∑ i : Fin (2 * k), f i = 2 * I.card := by
    have h1 : ∑ i : Fin (2 * k), (if i ∈ I then 1 else 0) = I.card := by simp
    have h2 : ∑ i : Fin (2 * k), (if i + 1 ∈ I then 1 else 0) = I.card :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * k)))
        (fun j : Fin (2 * k) ↦ if j ∈ I then 1 else 0)).trans (by simp)
    rw [Finset.sum_add_distrib, h1, h2]; ring
  have hle_sum : ∑ i : Fin (2 * k), f i ≤ 2 * k :=
    (Finset.sum_le_sum fun i _ ↦ hf_le i).trans (by simp)
  refine ⟨by omega, fun hcard_eq ↦ ?_⟩
  have hfeq : ∀ i : Fin (2 * k), f i = 1 := fun i ↦ by
    by_contra hne
    have hlt : f i < 1 := Nat.lt_of_le_of_ne (hf_le i) hne
    have hsum_lt : ∑ j : Fin (2 * k), f j < ∑ _j : Fin (2 * k), 1 :=
      Finset.sum_lt_sum (fun j _ ↦ hf_le j) ⟨i, Finset.mem_univ i, hlt⟩
    simp at hsum_lt; omega
  have hstep : ∀ i : Fin (2 * k), i + 1 ∈ I ↔ i ∉ I := fun i ↦ by
    have hfi := hfeq i; dsimp [f] at hfi
    by_cases hi : i ∈ I <;> by_cases hi1 : i + 1 ∈ I <;> simp_all
  have hpar : ∀ m : ℕ, (hm : m < 2 * k) →
      (⟨m, hm⟩ ∈ I ↔ (if m % 2 = 0 then (0 : Fin (2 * k)) ∈ I else (0 : Fin (2 * k)) ∉ I)) := by
    intro m
    induction m with
    | zero => intro _; simp [show (⟨0, _⟩ : Fin (2 * k)) = 0 from rfl]
    | succ m ihm =>
      intro hm
      have hm' : m < 2 * k := by omega
      have h1_2k : (1 : Fin (2 * k)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hsucc : (⟨m + 1, hm⟩ : Fin (2 * k)) = ⟨m, hm'⟩ + 1 := by
        ext
        rw [Fin.val_add, h1_2k, Nat.mod_eq_of_lt hm]
      rw [hsucc, hstep ⟨m, hm'⟩, ihm hm']
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.add_mod, h]
  by_cases h0 : (0 : Fin (2 * k)) ∈ I
  · left; ext i
    have h := hpar i.val i.isLt
    simp only [Fin.eta, h0] at h
    simpa [Finset.mem_filter] using h
  · right; ext i
    have h := hpar i.val i.isLt
    simp only [Fin.eta, h0] at h
    simpa [Finset.mem_filter] using h

private def copySources {n k : ℕ} {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n)
    (f : Copy (cycleGraph (2 * k)) G) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i ↦ ∀ j, (cycleGraph (2 * k)).Adj i j → rk (f i) < rk (f j)

private lemma copySources_indep {n k : ℕ} {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n)
    (f : Copy (cycleGraph (2 * k)) G) :
    ∀ ⦃i j : Fin (2 * k)⦄, i ∈ copySources rk f → j ∈ copySources rk f →
      ¬ (cycleGraph (2 * k)).Adj i j := fun i j hi hj hadj ↦ by
  rw [copySources, Finset.mem_filter] at hi hj
  exact lt_asymm (hi.2 j hadj) (hj.2 i hadj.symm)

private noncomputable def sortPermOfCopy {n k : ℕ} {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n)
    (f : Copy (cycleGraph (2 * k)) G) : Equiv.Perm (Fin (2 * k)) :=
  let S := Finset.univ.image (fun i : Fin (2 * k) ↦ rk (f i))
  have hinj : Injective (fun i : Fin (2 * k) ↦ rk (f i)) := rk.injective.comp f.injective
  have hS : S.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let eS := S.orderIsoOfFin hS
  let eDom : Fin (2 * k) ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨rk (f i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        exact ⟨i, Subtype.ext hi⟩⟩
  eS.toEquiv.trans eDom.symm

private lemma strictMono_sortPermOfCopy {n k : ℕ} {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n)
    (f : Copy (cycleGraph (2 * k)) G) :
    StrictMono (fun p : Fin (2 * k) ↦ rk (f (sortPermOfCopy rk f p))) := by
  intro p₁ p₂ hp
  let S := Finset.univ.image (fun i : Fin (2 * k) ↦ rk (f i))
  have hinj : Injective (fun i : Fin (2 * k) ↦ rk (f i)) := rk.injective.comp f.injective
  have hS : S.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let eS := S.orderIsoOfFin hS
  let eDom : Fin (2 * k) ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨rk (f i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        exact ⟨i, Subtype.ext hi⟩⟩
  have heq : ∀ p, rk (f (sortPermOfCopy rk f p)) = (eS p).val := fun p ↦
    congrArg Subtype.val (eDom.apply_symm_apply (eS p))
  dsimp
  rw [heq p₁, heq p₂]
  exact eS.strictMono hp

private def permSources (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i ↦ ∀ j, (cycleGraph (2 * k)).Adj i j → π.symm i < π.symm j

private lemma copySources_eq_permSources {n k : ℕ} {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n)
    (f : Copy (cycleGraph (2 * k)) G) :
    copySources rk f = permSources k (sortPermOfCopy rk f) := by
  ext i
  simp only [copySources, permSources, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsm := strictMono_sortPermOfCopy rk f
  refine forall₂_congr fun j _ ↦ ?_
  have hi : sortPermOfCopy rk f ((sortPermOfCopy rk f).symm i) = i :=
    (sortPermOfCopy rk f).apply_symm_apply i
  have hj : sortPermOfCopy rk f ((sortPermOfCopy rk f).symm j) = j :=
    (sortPermOfCopy rk f).apply_symm_apply j
  conv_lhs => rw [← hi, ← hj]
  exact hsm.lt_iff_lt

private lemma card_fiber_sortPerm_le {n k : ℕ} (_hk : 3 ≤ k) (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (rk : Fin n ≃ Fin n)
    (hrk : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w).card) ≤ 5)
    (π : Equiv.Perm (Fin (2 * k))) (hπ : (permSources k π).card ≤ k - 1) :
    (by classical exact (Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
      sortPermOfCopy rk f = π).card) ≤ 5 ^ (2 * k) * n ^ (k - 1) := by
  classical
  let fiber := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦ sortPermOfCopy rk f = π
  let prefImage (m : ℕ) (hm : m ≤ 2 * k) : Finset (Fin m → Fin n) :=
    fiber.image fun f (t : Fin m) ↦ f (π ⟨t.val, by omega⟩)
  have hind : ∀ m : ℕ, (hm : m ≤ 2 * k) →
      (prefImage m hm).card ≤
        n ^ ((Finset.univ.filter fun t : Fin m ↦ π ⟨t.val, by omega⟩ ∈ permSources k π).card) *
        5 ^ ((Finset.univ.filter fun t : Fin m ↦ π ⟨t.val, by omega⟩ ∉ permSources k π).card) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hcard : (prefImage 0 hm).card ≤ 1 :=
        (Finset.card_le_univ _).trans_eq (by simp)
      simpa using hcard
    | succ m ih =>
      intro hm
      have hm0 : m ≤ 2 * k := by omega
      let S := prefImage (m + 1) hm
      let T := prefImage m hm0
      let proj : (Fin (m + 1) → Fin n) → (Fin m → Fin n) := fun v t ↦ v ⟨t.val, by omega⟩
      have hmaps : ∀ v ∈ S, proj v ∈ T := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
        exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
      have hfib_sum : S.card = ∑ u ∈ T, (S.filter fun v ↦ proj v = u).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := T) (g := proj),
          Finset.filter_eq_self.mpr hmaps]
      let idxM : Fin (2 * k) := ⟨m, hm⟩
      have hfib_bound : ∀ u ∈ T, (S.filter fun v ↦ proj v = u).card ≤
          (if π idxM ∈ permSources k π then n else 5) := by
        intro u _
        let evalM : (Fin (m + 1) → Fin n) → Fin n := fun v ↦ v ⟨m, Nat.lt_succ_self m⟩
        have hinjM : Set.InjOn evalM (S.filter fun v ↦ proj v = u) := by
          intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
          ext t
          by_cases ht : t.val < m
          · have h1 := congrArg (fun g : Fin m → Fin n ↦ (g ⟨t.val, ht⟩).val) hv₁.2
            have h2 := congrArg (fun g : Fin m → Fin n ↦ (g ⟨t.val, ht⟩).val) hv₂.2
            exact h1.trans h2.symm
          · have htm : t = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (by have := t.isLt; dsimp; omega)
            rw [htm]
            exact congrArg Fin.val heq
        by_cases hsrc : π idxM ∈ permSources k π
        · simp only [hsrc, ↓reduceIte]
          exact (Finset.card_le_card_of_injOn evalM (fun _ _ ↦ Finset.mem_univ _) hinjM).trans
            (by simp)
        · simp only [hsrc, ↓reduceIte]
          have hex_prev : ∃ q : Fin m,
              (cycleGraph (2 * k)).Adj (π idxM) (π ⟨q.val, by omega⟩) := by
            simp only [permSources, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_lt] at hsrc
            obtain ⟨j, hadj, hle⟩ := hsrc
            have hj_ne : π.symm j ≠ idxM := fun h ↦ by
              have : j = π idxM := by rw [← h, π.apply_symm_apply]
              rw [this] at hadj
              exact (cycleGraph (2 * k)).ne_of_adj hadj rfl
            have hj_lt : (π.symm j).val < m := by
              have hval : (π.symm j).val ≤ m := by simpa [Fin.le_def, idxM] using hle
              have hne : (π.symm j).val ≠ m := fun h ↦ hj_ne (Fin.ext h)
              omega
            refine ⟨⟨(π.symm j).val, hj_lt⟩, ?_⟩
            simpa using hadj
          obtain ⟨q, hq_adj⟩ := hex_prev
          refine (Finset.card_le_card_of_injOn evalM (fun v hv ↦ ?_) hinjM).trans (hrk (u q))
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          rcases Finset.mem_image.mp hv.1 with ⟨f, hf, rfl⟩
          have hf' : sortPermOfCopy rk f = π := (Finset.mem_filter.mp hf).2
          have hsm : StrictMono (fun p ↦ rk (f (π p))) := by
            rw [← hf']; exact strictMono_sortPermOfCopy rk f
          have huq : u q = f (π ⟨q.val, by omega⟩) := by
            have := congrArg (fun g : Fin m → Fin n ↦ g q) hv.2
            exact this.symm
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [huq]
            exact f.toHom.map_rel hq_adj.symm
          · rw [huq]
            exact hsm (Fin.lt_def.mpr (by simp [q.isLt]))
      have hcard_le : S.card ≤ T.card * (if π idxM ∈ permSources k π then n else 5) := by
        rw [hfib_sum]
        calc
          ∑ u ∈ T, (S.filter fun v ↦ proj v = u).card
            ≤ ∑ _u ∈ T, (if π idxM ∈ permSources k π then n else 5) :=
                Finset.sum_le_sum hfib_bound
          _ = T.card * (if π idxM ∈ permSources k π then n else 5) := by
                rw [Finset.sum_const, smul_eq_mul]
      have hfilt_true :
          (Finset.univ.filter fun t : Fin (m + 1) ↦ π ⟨t.val, by omega⟩ ∈ permSources k π).card =
          (Finset.univ.filter fun t : Fin m ↦ π ⟨t.val, by omega⟩ ∈ permSources k π).card +
            (if π idxM ∈ permSources k π then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp [idxM]
      have hfilt_false :
          (Finset.univ.filter fun t : Fin (m + 1) ↦ π ⟨t.val, by omega⟩ ∉ permSources k π).card =
          (Finset.univ.filter fun t : Fin m ↦ π ⟨t.val, by omega⟩ ∉ permSources k π).card +
            (if π idxM ∈ permSources k π then 0 else 1) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp [idxM]
      rw [hfilt_true, hfilt_false]
      by_cases hsrc : π idxM ∈ permSources k π
      · simp only [hsrc, ↓reduceIte, add_zero, pow_succ] at hcard_le ⊢
        calc S.card ≤ T.card * n := hcard_le
          _ ≤ (n ^ _ * 5 ^ _) * n := Nat.mul_le_mul_right n (ih hm0)
          _ = n ^ _ * n * 5 ^ _ := by ring
      · simp only [hsrc, ↓reduceIte, add_zero, pow_succ] at hcard_le ⊢
        calc S.card ≤ T.card * 5 := hcard_le
          _ ≤ (n ^ _ * 5 ^ _) * 5 := Nat.mul_le_mul_right 5 (ih hm0)
          _ = n ^ _ * (5 ^ _ * 5) := by ring
  have h2k := hind (2 * k) le_rfl
  have hcard_eq : fiber.card = (prefImage (2 * k) le_rfl).card := by
    refine (Finset.card_image_of_injective fiber fun f₁ f₂ h ↦ ?_).symm
    ext i : 1
    have := congrArg (fun g : Fin (2 * k) → Fin n ↦ g (π.symm i)) h
    simpa [π.apply_symm_apply] using this
  have hsrc_card :
      (Finset.univ.filter fun t : Fin (2 * k) ↦ π ⟨t.val, t.isLt⟩ ∈ permSources k π).card =
        (permSources k π).card := by
    have heq : (Finset.univ.filter fun t : Fin (2 * k) ↦
        π ⟨t.val, t.isLt⟩ ∈ permSources k π) =
        (permSources k π).map π.symm.toEmbedding := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨π t, h, by simp⟩, fun ⟨s, hs, hst⟩ ↦ by subst hst; simpa using hs⟩
    rw [heq, Finset.card_map]
  have hnon_card :
      (Finset.univ.filter fun t : Fin (2 * k) ↦
        π ⟨t.val, t.isLt⟩ ∉ permSources k π).card ≤ 2 * k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * k))
  rw [hsrc_card] at h2k
  rw [hcard_eq]
  exact h2k.trans (by
    rw [mul_comm (5 ^ (2 * k))]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hn hπ) (Nat.pow_le_pow_right (by omega) hnon_card))

private lemma card_small_sources_le {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (rk : Fin n ≃ Fin n)
    (hrk : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w).card) ≤ 5) :
    (by classical exact (Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
      (copySources rk f).card ≤ k - 1).card) ≤
      (2 * k).factorial * 5 ^ (2 * k) * n ^ (k - 1) := by
  classical
  let Csmall := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
    (copySources rk f).card ≤ k - 1
  let P := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k)))).filter
    fun π ↦ (permSources k π).card ≤ k - 1
  have hmaps : ∀ f ∈ Csmall, sortPermOfCopy rk f ∈ P := fun f hf ↦ by
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, by rw [← copySources_eq_permSources]; exact hf.2⟩
  have hsum : Csmall.card = ∑ π ∈ P, (Csmall.filter fun f ↦ sortPermOfCopy rk f = π).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Csmall) (t := P) (g := sortPermOfCopy rk),
      Finset.filter_eq_self.mpr hmaps]
  rw [hsum]
  calc
    ∑ π ∈ P, (Csmall.filter fun f ↦ sortPermOfCopy rk f = π).card
      ≤ ∑ π ∈ P, (Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
          sortPermOfCopy rk f = π).card :=
          Finset.sum_le_sum fun π _ ↦ Finset.card_le_card (fun f hf ↦ by
            rw [Finset.mem_filter] at hf ⊢; exact ⟨Finset.mem_univ _, hf.2⟩)
    _ ≤ ∑ _π ∈ P, 5 ^ (2 * k) * n ^ (k - 1) := Finset.sum_le_sum fun π hπ ↦
          card_fiber_sortPerm_le hk hn rk hrk π (Finset.mem_filter.mp hπ).2
    _ = P.card * (5 ^ (2 * k) * n ^ (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card (Equiv.Perm (Fin (2 * k))) * (5 ^ (2 * k) * n ^ (k - 1)) :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ P)
    _ = (2 * k).factorial * 5 ^ (2 * k) * n ^ (k - 1) := by
          rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]

private lemma card_even_sources_eq_card_odd_sources {n k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n) :
    (by classical exact (Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
      copySources rk f = Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 0).card) =
    (by classical exact (Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
      copySources rk f = Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1).card) := by
  classical
  have : NeZero (2 * k) := ⟨by omega⟩
  let rot := TauCeti.cycleGraphAddRightIso (m := 2 * k) 1
  let e : Copy (cycleGraph (2 * k)) G ≃ Copy (cycleGraph (2 * k)) G :=
    { toFun := fun f ↦ f.comp rot.toCopy
      invFun := fun f ↦ f.comp rot.symm.toCopy
      left_inv := fun f ↦ by ext i; simp [rot]
      right_inv := fun f ↦ by ext i; simp [rot] }
  have hmem : ∀ f : Copy (cycleGraph (2 * k)) G,
      copySources rk (e f) = (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 0) ↔
      copySources rk f = (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1) := by
    intro f
    have hsrc : ∀ i : Fin (2 * k), i ∈ copySources rk (e f) ↔ rot i ∈ copySources rk f := by
      intro i
      simp only [copySources, Finset.mem_filter, Finset.mem_univ, true_and, e]
      constructor
      · intro h j hadj
        have hadj' : (cycleGraph (2 * k)).Adj i (rot.symm j) := by
          have := rot.symm.map_rel_iff.mpr hadj
          simpa using this
        simpa [rot] using h (rot.symm j) hadj'
      · intro h j hadj
        exact h (rot j) (rot.map_rel_iff.mpr hadj)
    have hrot_mod : ∀ i : Fin (2 * k), (rot i).val % 2 = 1 ↔ i.val % 2 = 0 := fun i ↦ by
      have h1 : (1 : Fin (2 * k)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hval : (rot i).val = (i.val + 1) % (2 * k) := by
        rw [TauCeti.cycleGraphAddRightIso_apply, Fin.val_add, h1]
      rw [hval, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]
      omega
    constructor
    · intro h
      ext j
      have hj := hsrc (rot.symm j)
      rw [h, rot.apply_symm_apply] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hrot_j := hrot_mod (rot.symm j)
      rw [rot.apply_symm_apply] at hrot_j
      exact hj.symm.trans hrot_j.symm
    · intro h
      ext i
      rw [hsrc i, h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrot_mod i
  refine Finset.card_bij (fun f _ ↦ e.symm f) (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun g hg ↦ ⟨e g, ?_, e.symm_apply_apply g⟩)
  · rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, (hmem (e.symm f)).mp (by simpa using hf.2)⟩
  · rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, (hmem g).mpr hg.2⟩

private noncomputable def sinkSources {n : ℕ} (G : SimpleGraph (Fin n)) (rk : Fin n ≃ Fin n)
    (e : Sym2 (Fin n)) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun v : Fin n ↦ ∀ u ∈ e, G.Adj v u ∧ rk v < rk u

private lemma cycleGraph_two_mul_adj_odd_left (k : ℕ) (j : Fin k) :
    (cycleGraph (2 * k)).Adj ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ := by
  rw [cycleGraph_adj']
  left
  have h1 : ((⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) - ⟨2 * j.val, by omega⟩).val = 1 := by
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]
    simp
  exact h1

private lemma cycleGraph_two_mul_adj_odd_right (k : ℕ) [NeZero k] (hk : 3 ≤ k) (j : Fin k) :
    (cycleGraph (2 * k)).Adj ⟨2 * j.val + 1, by omega⟩
      ⟨2 * (j + 1).val, by have := (j + 1).isLt; omega⟩ := by
  have h2 : NeZero (2 * k) := ⟨by omega⟩
  have h1k : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h12k : (1 : Fin (2 * k)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hmodk : (j.val + 1) % k < k := Nat.mod_lt _ (by omega)
  have heq : (⟨2 * (j + 1).val, by have := (j + 1).isLt; omega⟩ : Fin (2 * k)) =
      ⟨2 * j.val + 1, by omega⟩ + 1 := by
    have hjadd : (j + 1).val = (j.val + 1) % k := by rw [Fin.val_add, h1k]
    ext
    simp only [Fin.val_add, h12k, hjadd]
    by_cases hlast : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hjlast : j.val + 1 = k := by omega
      rw [hjlast, Nat.mod_self, show 2 * 0 = 0 by rfl,
        show 2 * j.val + 1 + 1 = 2 * k by omega, Nat.mod_self]
  rw [heq]
  exact TauCeti.cycleGraph_adj_add_one (by omega) ⟨2 * j.val + 1, by omega⟩

private noncomputable def evenCycleSinkBound {n k : ℕ} [NeZero k]
    (G : SimpleGraph (Fin n)) (rk : Fin n ≃ Fin n) : ℕ :=
  by classical exact (∑ φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)),
    ∏ j : Fin k, (sinkSources G rk s(φ j, φ (j + 1))).card)

private lemma card_odd_sources_le_sum_copy {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {G : SimpleGraph (Fin n)} (rk : Fin n ≃ Fin n) :
    (by classical exact (Finset.univ.filter fun f : (cycleGraph (2 * k)).Copy G ↦
      copySources rk f = (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1)).card) ≤
      evenCycleSinkBound (k := k) G rk := by
  classical
  unfold evenCycleSinkBound
  let Codd := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
    copySources rk f = Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1
  let mapCopy : Copy (cycleGraph (2 * k)) G → Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) :=
    fun f ↦
      { toHom :=
          { toFun := fun j ↦ f ⟨2 * j.val, by omega⟩
            map_rel' := fun {j₁ j₂} hadj ↦ f.injective.ne (fun heq ↦
              (cycleGraph k).ne_of_adj hadj (Fin.ext (by
                have := congrArg Fin.val heq; dsimp at this; omega))) }
        injective' := fun j₁ j₂ heq ↦
          Fin.ext (by have := congrArg Fin.val (f.injective heq); dsimp at this; omega) }
  let mapWitness : Copy (cycleGraph (2 * k)) G → (Fin k → Fin n) :=
    fun f j ↦ f ⟨2 * j.val + 1, by omega⟩
  let T := (Finset.univ : Finset (Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)))).sigma
    fun φ ↦ Fintype.piFinset fun j : Fin k ↦ sinkSources G rk s(φ j, φ (j + 1))
  have hmem : ∀ f ∈ Codd, (⟨mapCopy f, mapWitness f⟩ :
      Σ _ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)), Fin k → Fin n) ∈ T := by
    intro f hf
    rw [Finset.mem_sigma, Fintype.mem_piFinset]
    refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    have hsrc_f := (Finset.mem_filter.mp hf).2
    have hodd : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) ∈ copySources rk f := by
      rw [hsrc_f, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    rw [copySources, Finset.mem_filter] at hodd
    have hL := hodd.2 _ (cycleGraph_two_mul_adj_odd_left k j)
    have hR := hodd.2 _ (cycleGraph_two_mul_adj_odd_right k hk j)
    have hadjL : G.Adj (mapWitness f j) (mapCopy f j) :=
      f.toHom.map_rel (cycleGraph_two_mul_adj_odd_left k j)
    have hadjR : G.Adj (mapWitness f j) (mapCopy f (j + 1)) :=
      f.toHom.map_rel (cycleGraph_two_mul_adj_odd_right k hk j)
    simp only [sinkSources, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
    rintro u (rfl | rfl)
    · exact ⟨hadjL, hL⟩
    · exact ⟨hadjR, hR⟩
  have hinj : Set.InjOn (fun f : Copy (cycleGraph (2 * k)) G ↦
      (⟨mapCopy f, mapWitness f⟩ :
        Σ _ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)), Fin k → Fin n)) Codd := by
    intro f₁ _ f₂ _ heq
    have h1 : mapCopy f₁ = mapCopy f₂ := congrArg Sigma.fst heq
    have h2 : mapWitness f₁ = mapWitness f₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    ext i
    by_cases hi : i.val % 2 = 0
    · have hidx : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * k)) = i := Fin.ext (by dsimp; omega)
      have hval := congrArg
        (fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) ↦ φ ⟨i.val / 2, by omega⟩) h1
      change f₁ ⟨2 * (i.val / 2), by omega⟩ = f₂ ⟨2 * (i.val / 2), by omega⟩ at hval
      rw [hidx] at hval; exact congrArg Fin.val hval
    · have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by dsimp; omega)
      have hval := congrArg (fun t : Fin k → Fin n ↦ t ⟨i.val / 2, by omega⟩) h2
      change f₁ ⟨2 * (i.val / 2) + 1, by omega⟩ = f₂ ⟨2 * (i.val / 2) + 1, by omega⟩ at hval
      rw [hidx] at hval; exact congrArg Fin.val hval
  have hle := Finset.card_le_card_of_injOn (fun f : Copy (cycleGraph (2 * k)) G ↦
    (⟨mapCopy f, mapWitness f⟩ :
      Σ _ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)), Fin k → Fin n))
    (fun f hf ↦ hmem f hf) (fun f₁ hf₁ f₂ hf₂ heq ↦ hinj hf₁ hf₂ heq)
  refine hle.trans_eq ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Fintype.card_piFinset]

private lemma sum_sinkSources_le_ten_mul_card {n : ℕ} {G : SimpleGraph (Fin n)}
    (rk : Fin n ≃ Fin n)
    (hrk : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w).card) ≤ 5) :
    ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (sinkSources G rk e).card ≤ 10 * n := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hswap : ∑ e ∈ E, (sinkSources G rk e).card =
      ∑ v : Fin n, (E.filter fun e ↦ v ∈ sinkSources G rk e).card := by
    unfold sinkSources; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hswap]
  calc
    ∑ v : Fin n, (E.filter fun e ↦ v ∈ sinkSources G rk e).card
      ≤ ∑ _v : Fin n, 10 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        let outV := Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w
        let φ : Sym2 (Fin n) → Finset (Fin n) := Sym2.toFinset
        have hmap : Set.MapsTo φ
            ↑(E.filter fun e ↦ v ∈ sinkSources G rk e) ↑(outV.powersetCard 2) := by
          intro e he
          rw [Finset.mem_coe, Finset.mem_filter] at he
          have hnd : ¬ e.IsDiag := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset he.1
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨fun w hw ↦ ?_, Sym2.card_toFinset_of_not_isDiag e hnd⟩
          rw [Sym2.mem_toFinset] at hw
          have hvs := he.2
          simp only [sinkSources, Finset.mem_filter, Finset.mem_univ, true_and] at hvs
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hvs w hw⟩
        have hinj : Set.InjOn φ ↑(E.filter fun e ↦ v ∈ sinkSources G rk e) := by
          intro e₁ he₁ e₂ he₂ heq
          exact sym2_toFinset_inj_of_not_isDiag
            ((⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp he₁).1)
            ((⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp he₂).1)
            heq
        refine (Finset.card_le_card_of_injOn φ hmap hinj).trans ?_
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_choose 2 (hrk v)).trans (by decide)
    _ = 10 * n := by simp [Finset.sum_const, mul_comm]

private lemma sum_heavy_sinkSources_le {n M : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G)
    (rk : Fin n ≃ Fin n) :
    let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
    let B := E.filter fun e ↦ M ≤ (sinkSources G rk e).card
    ∑ e ∈ B, (sinkSources G rk e).card ≤ n + B.card * B.card := by
  classical
  intro E B
  have hswap : ∑ e ∈ B, (sinkSources G rk e).card =
      ∑ v : Fin n, (B.filter fun e ↦ v ∈ sinkSources G rk e).card := by
    unfold sinkSources; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hd_bound : ∀ d : ℕ, d ≤ 1 + d.choose 2 := fun d ↦ by
    rcases d with _ | _ | d
    · simp
    · simp
    · rw [Nat.choose_two_right, show d + 2 = (d + 1) + 1 by omega,
        show (d + 1) + 1 - 1 = d + 1 by omega]
      have h2dvd : 2 ∣ ((d + 1) + 1) * (d + 1) := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self (d + 1)).two_dvd
      have h2mul := Nat.mul_div_cancel' h2dvd
      have hmul : 2 * (d + 1) ≤ ((d + 1) + 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hpair_sum :
      ∑ v : Fin n, ((B.filter fun e ↦ v ∈ sinkSources G rk e).card).choose 2 ≤
        2 * B.card.choose 2 := by
    have hpow : ∀ v : Fin n,
        ((B.filter fun e ↦ v ∈ sinkSources G rk e).card).choose 2 =
          (B.powersetCard 2 |>.filter fun P ↦
            ∀ e ∈ P, v ∈ sinkSources G rk e).card := fun v ↦ by
      rw [← Finset.card_powersetCard]
      congr 1
      ext P
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun x hx ↦ (h1 hx).1, h2⟩, fun e he ↦ (h1 he).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun x hx ↦ ⟨h1 hx, h3 x hx⟩, h2⟩
    simp_rw [hpow, Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      ∑ P ∈ B.powersetCard 2, ∑ v : Fin n, (if ∀ e ∈ P, v ∈ sinkSources G rk e then 1 else 0)
        ≤ ∑ _P ∈ B.powersetCard 2, 2 := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
          have hsub := (Finset.mem_powersetCard.mp hP).1
          have he₁E : e₁ ∈ E := (Finset.mem_filter.mp (hsub (by simp))).1
          have he₂E : e₂ ∈ E := (Finset.mem_filter.mp (hsub (by simp))).1
          have hnd₁ := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset he₁E
          have hnd₂ := (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset he₂E
          have hk33 := commonNeighbors_pair_card_le_two_of_free hfree hnd₁ hnd₂ hne
          rw [← Finset.card_filter]
          refine (Finset.card_le_card fun v hv ↦ ?_).trans hk33
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hv1 := hv e₁ (by simp)
          have hv2 := hv e₂ (by simp)
          simp only [sinkSources, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          exact ⟨fun u hu ↦ (hv1 u hu).1, fun u hu ↦ (hv2 u hu).1⟩
      _ = 2 * B.card.choose 2 := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  have h2choose : 2 * B.card.choose 2 ≤ B.card * B.card := by
    rw [Nat.choose_two_right]
    have hmul : B.card * (B.card - 1) ≤ B.card * B.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  rw [hswap]
  calc
    ∑ v : Fin n, (B.filter fun e ↦ v ∈ sinkSources G rk e).card
      ≤ ∑ v : Fin n, (1 + ((B.filter fun e ↦ v ∈ sinkSources G rk e).card).choose 2) :=
          Finset.sum_le_sum fun v _ ↦ hd_bound _
    _ = n + ∑ v : Fin n, ((B.filter fun e ↦ v ∈ sinkSources G rk e).card).choose 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_const]
    _ ≤ n + 2 * B.card.choose 2 := Nat.add_le_add_left hpair_sum n
    _ ≤ n + B.card * B.card := Nat.add_le_add_left h2choose n

private lemma sum_validPath_prod_le {n : ℕ} (L : ℕ) (hL : 1 ≤ L) (w : Fin n → Fin n → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hw_row : ∀ u, ∑ v ∈ Finset.univ.erase u, w u v ≤ 10 * (n : ℝ))
    (hw_tot : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, w u v ≤ 20 * (n : ℝ)) :
    ∑ y ∈ (Finset.univ : Finset (Fin (L + 1) → Fin n)).filter
      (fun y ↦ ∀ m : Fin L, y ⟨m.val, by omega⟩ ≠ y ⟨m.val + 1, by omega⟩),
      ∏ m : Fin L, w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩) ≤
        2 * (10 * (n : ℝ)) ^ L := by
  classical
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · let S := (Finset.univ : Finset (Fin 2 → Fin n)).filter
        fun y ↦ ∀ m : Fin 1, y ⟨m.val, by omega⟩ ≠ y ⟨m.val + 1, by omega⟩
      let pairs := (Finset.univ : Finset (Fin n)).sigma fun u ↦ Finset.univ.erase u
      have hinj : Set.InjOn (fun y : Fin 2 → Fin n ↦ (⟨y 0, y 1⟩ : Σ _ : Fin n, Fin n)) S := by
        intro y₁ _ y₂ _ h
        ext i
        fin_cases i
        · exact congrArg Fin.val (congrArg Sigma.fst h)
        · exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hmaps : ∀ y ∈ S, (⟨y 0, y 1⟩ : Σ _ : Fin n, Fin n) ∈ pairs := fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_sigma, Finset.mem_erase]
        exact ⟨Finset.mem_univ _, (hy.2 0).symm, Finset.mem_univ _⟩
      calc
        ∑ y ∈ S, ∏ m : Fin 1, w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)
          = ∑ y ∈ S, w (y 0) (y 1) := Finset.sum_congr rfl fun y _ ↦ by simp
        _ = ∑ p ∈ S.image (fun y ↦ (⟨y 0, y 1⟩ : Σ _ : Fin n, Fin n)), w p.1 p.2 := by
              rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h ↦ hinj hy₁ hy₂ h)]
        _ ≤ ∑ p ∈ pairs, w p.1 p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
                rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩; exact hmaps y hy)
                fun p _ _ ↦ hw_nonneg p.1 p.2
        _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, w u v := by
              rw [Finset.sum_sigma]
        _ ≤ 2 * (10 * (n : ℝ)) ^ 1 := by linarith [hw_tot]
    · let S := (Finset.univ : Finset (Fin (L + 2) → Fin n)).filter
        fun y ↦ ∀ m : Fin (L + 1), y ⟨m.val, by omega⟩ ≠ y ⟨m.val + 1, by omega⟩
      let T := (Finset.univ : Finset (Fin (L + 1) → Fin n)).filter
        fun y ↦ ∀ m : Fin L, y ⟨m.val, by omega⟩ ≠ y ⟨m.val + 1, by omega⟩
      let pairs := T.sigma fun y ↦ Finset.univ.erase (y ⟨L, Nat.lt_succ_self L⟩)
      let split : (Fin (L + 2) → Fin n) → Σ _ : (Fin (L + 1) → Fin n), Fin n :=
        fun y ↦ ⟨fun i ↦ y ⟨i.val, by omega⟩, y ⟨L + 1, Nat.lt_succ_self (L + 1)⟩⟩
      have hinj : Set.InjOn split S := by
        intro y₁ _ y₂ _ h
        ext t
        by_cases ht : t.val < L + 1
        · exact congrArg Fin.val (congrFun (congrArg Sigma.fst h) ⟨t.val, ht⟩)
        · have htl : t = ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ :=
            Fin.ext (by have := t.isLt; dsimp; omega)
          rw [htl]
          exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hmaps : ∀ y ∈ S, split y ∈ pairs := fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨Finset.mem_univ _, fun m ↦ hy.2 ⟨m.val, by omega⟩⟩, ?_, Finset.mem_univ _⟩
        exact (hy.2 ⟨L, Nat.lt_succ_self L⟩).symm
      have hprod_eq : ∀ y : Fin (L + 2) → Fin n,
          (∏ m : Fin (L + 1), w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)) =
            (∏ m : Fin L, w ((split y).1 ⟨m.val, by omega⟩) ((split y).1 ⟨m.val + 1, by omega⟩)) *
              w ((split y).1 ⟨L, Nat.lt_succ_self L⟩) (split y).2 := fun y ↦ by
        rw [Fin.prod_univ_castSucc]
        rfl
      calc
        ∑ y ∈ S, ∏ m : Fin (L + 1), w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)
          = ∑ p ∈ S.image split,
              (∏ m : Fin L, w (p.1 ⟨m.val, by omega⟩) (p.1 ⟨m.val + 1, by omega⟩)) *
                w (p.1 ⟨L, Nat.lt_succ_self L⟩) p.2 := by
              rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h ↦ hinj hy₁ hy₂ h)]
              exact Finset.sum_congr rfl fun y _ ↦ hprod_eq y
        _ ≤ ∑ p ∈ pairs,
              (∏ m : Fin L, w (p.1 ⟨m.val, by omega⟩) (p.1 ⟨m.val + 1, by omega⟩)) *
                w (p.1 ⟨L, Nat.lt_succ_self L⟩) p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
                rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩; exact hmaps y hy)
                fun p _ _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦ hw_nonneg _ _)
                  (hw_nonneg _ _)
        _ = ∑ y ∈ T, (∏ m : Fin L, w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)) *
              ∑ v ∈ Finset.univ.erase (y ⟨L, Nat.lt_succ_self L⟩),
                w (y ⟨L, Nat.lt_succ_self L⟩) v := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              dsimp
              rw [Finset.mul_sum]
        _ ≤ ∑ y ∈ T, (∏ m : Fin L, w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)) *
              (10 * (n : ℝ)) :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (hw_row _) (Finset.prod_nonneg fun m _ ↦ hw_nonneg _ _)
        _ = (∑ y ∈ T, ∏ m : Fin L, w (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩)) *
              (10 * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (10 * (n : ℝ)) ^ L) * (10 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (ih hLpos) (by positivity)
        _ = 2 * (10 * (n : ℝ)) ^ (L + 1) := by rw [pow_succ, mul_assoc]

private lemma prod_copy_cycleGraph_edges_eq {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n))) (w : Sym2 (Fin n) → ℝ) :
    ∏ j : Fin k, w s(φ j, φ (j + 1)) = subgraphEdgeProd w φ.toSubgraph := by
  classical
  rw [subgraphEdgeProd_def]
  refine Finset.prod_bij (fun j _ ↦ s(φ j, φ (j + 1)))
    (fun j _ ↦ by
      rw [Set.Finite.mem_toFinset]
      change s(φ j, φ (j + 1)) ∈ (Subgraph.map φ.toHom ⊤).edgeSet
      rw [Subgraph.edgeSet_map]
      exact ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hk j, rfl⟩)
    (fun j₁ j₂ _ _ h ↦ by
      have hinjφ : Function.Injective φ := φ.injective
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinjφ h1
      · have hj1 := hinjφ h1
        have hj2 := hinjφ h2
        have hstep : j₁ + (1 + 1) = j₁ + 0 := by rw [← add_assoc, hj2, ← hj1, add_zero]
        have h20 : (1 + 1 : Fin k) = 0 := add_left_cancel hstep
        have h1k : (1 : Fin k).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
        have hval : ((1 + 1 : Fin k) : ℕ) = 2 := by
          rw [Fin.val_add, h1k, Nat.mod_eq_of_lt (by omega : 2 < k)]
        rw [Fin.ext_iff, hval, Fin.val_zero] at h20
        omega)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset] at he
      change e ∈ (Subgraph.map φ.toHom ⊤).edgeSet at he
      rw [Subgraph.edgeSet_map] at he
      rcases he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      have hadj : (cycleGraph k).Adj a b := by simpa using he'
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact ⟨a, Finset.mem_univ _, rfl⟩
      · exact ⟨b, Finset.mem_univ _, by simp [Sym2.eq_swap]⟩)
    (fun _ _ ↦ rfl)

private lemma labelledCopyCount_even_cycle_le {n k : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (rk : Fin n ≃ Fin n)
    (hrk : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w).card) ≤ 5) :
    G.labelledCopyCount (cycleGraph (2 * k)) ≤
      (2 * k).factorial * 5 ^ (2 * k) * n ^ (k - 1) + 2 * evenCycleSinkBound (k := k) G rk := by
  have hcard_univ : G.labelledCopyCount (cycleGraph (2 * k)) =
      @Fintype.card (Copy (cycleGraph (2 * k)) G) (by classical infer_instance) := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  rw [hcard_univ]
  classical
  have h2k_ne : NeZero (2 * k) := ⟨by omega⟩
  let Csmall := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
    (copySources rk f).card ≤ k - 1
  let Ceven := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
    copySources rk f = Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 0
  let Codd := Finset.univ.filter fun f : Copy (cycleGraph (2 * k)) G ↦
    copySources rk f = Finset.univ.filter fun i : Fin (2 * k) ↦ i.val % 2 = 1
  have hcover : (Finset.univ : Finset (Copy (cycleGraph (2 * k)) G)) ⊆
      Csmall ∪ (Ceven ∪ Codd) := by
    intro f _
    rcases indep_cycleGraph_card_le_and_eq_even_or_odd hk (copySources rk f)
      (copySources_indep rk f) with ⟨hle, heq⟩
    by_cases hlt : (copySources rk f).card ≤ k - 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · have hEq : (copySources rk f).card = k := by omega
      rcases heq hEq with hev | hod
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hod⟩))
  have hev_od : Ceven.card = Codd.card := card_even_sources_eq_card_odd_sources hk rk
  have hlab_le : (Finset.univ : Finset (Copy (cycleGraph (2 * k)) G)).card ≤
      Csmall.card + 2 * Codd.card := by
    calc
      (Finset.univ : Finset (Copy (cycleGraph (2 * k)) G)).card
        ≤ (Csmall ∪ (Ceven ∪ Codd)).card := Finset.card_le_card hcover
      _ ≤ Csmall.card + (Ceven ∪ Codd).card := Finset.card_union_le _ _
      _ ≤ Csmall.card + (Ceven.card + Codd.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Csmall.card + 2 * Codd.card := by rw [hev_od]; omega
  have hsmall_le : Csmall.card ≤ (2 * k).factorial * 5 ^ (2 * k) * n ^ (k - 1) :=
    card_small_sources_le hk hn rk hrk
  have hodd_le : Codd.card ≤ evenCycleSinkBound G rk := card_odd_sources_le_sum_copy hk rk
  exact hlab_le.trans (Nat.add_le_add hsmall_le (Nat.mul_le_mul_left 2 hodd_le))

private lemma coxMartin_cycle_reduction_fin {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hpl : G.IsTopologicallyPlanar) :
    let q := Nat.sqrt (Nat.sqrt n)
    let M : ℕ := q ^ 3 + 1
    (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤
      (((2 * k).factorial * 5 ^ (2 * k) : ℝ) / (4 * (k : ℝ))) * (n : ℝ) ^ (k - 1) +
        cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k +
        ((M : ℝ) * (10 : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have h2k_ne : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨rk₀, hrk₀⟩ := hpl.exists_outDegree_le_five_order
  let rk : Fin n ≃ Fin n := rk₀.trans (finCongr (Fintype.card_fin n))
  have hrk' : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ rk v < rk w).card) ≤ 5 :=
    fun v ↦ by simpa [rk] using hrk₀ v
  have hfree := hpl.completeBipartiteGraph_fin3_free
  let q := Nat.sqrt (Nat.sqrt n)
  let M : ℕ := q ^ 3 + 1
  have hq1 : 1 ≤ q := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hq_pow : q ^ 4 ≤ n ∧ n < (q + 1) ^ 4 := by
    have h1 : q ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _
    have h2 : Nat.sqrt n < (q + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h3 : (Nat.sqrt n) ^ 2 ≤ n := Nat.sqrt_le' _
    have h4 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' _
    refine ⟨?_, ?_⟩
    · calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ n := h3
    · have h2le : Nat.sqrt n + 1 ≤ (q + 1) ^ 2 := by omega
      calc n < (Nat.sqrt n + 1) ^ 2 := h4
        _ ≤ ((q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2le 2
        _ = (q + 1) ^ 4 := by ring
  let cOut : Sym2 (Fin n) → ℕ := fun e ↦ (sinkSources G rk e).card
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let B := E.filter fun e ↦ M ≤ cOut e
  let Ball : Finset (Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n))) :=
    Finset.univ.filter fun φ ↦ ∀ j : Fin k, s(φ j, φ (j + 1)) ∈ B
  let Bmiss : Finset (Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n))) :=
    Finset.univ.filter fun φ ↦ ∃ j : Fin k, s(φ j, φ (j + 1)) ∉ B
  have hsplit_sum :
      (∑ φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)),
        ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) ≤
        (∑ φ ∈ Ball, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) +
        (∑ φ ∈ Bmiss, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) := by
    have hcov : (Finset.univ : Finset (Copy (cycleGraph k) ⊤)) ⊆ Ball ∪ Bmiss := fun φ _ ↦ by
      by_cases hall : ∀ j : Fin k, s(φ j, φ (j + 1)) ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      · push Not at hall
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcov
      (f := fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) ↦
        ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ))
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hui := Finset.sum_union_inter (s₁ := Ball) (s₂ := Bmiss)
      (f := fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) ↦
        ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ))
    have hinter : 0 ≤ ∑ φ ∈ Ball ∩ Bmiss, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  let wB : Sym2 (Fin n) → ℝ := fun e ↦ if e ∈ B then (cOut e : ℝ) else 0
  have hwB_nonneg : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, 0 ≤ wB e := fun e _ ↦ by
    dsimp [wB]; split_ifs <;> positivity
  have hBall_bound :
      (∑ φ ∈ Ball, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) ≤
        (2 * (k : ℝ)) * weightedCopySum (⊤ : SimpleGraph (Fin n)) wB (cycleGraph k) := by
    have hprod_Ball : ∀ φ ∈ Ball,
        ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) = subgraphEdgeProd wB φ.toSubgraph := by
      intro φ hφ
      have hmem := (Finset.mem_filter.mp hφ).2
      rw [← prod_copy_cycleGraph_edges_eq hk φ wB]
      refine Finset.prod_congr rfl fun j _ ↦ by simp [wB, hmem j]
    have hsum_eq : (∑ φ ∈ Ball, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) =
        ∑ φ ∈ Ball, subgraphEdgeProd wB φ.toSubgraph := Finset.sum_congr rfl hprod_Ball
    rw [hsum_eq, weightedCopySum_def]
    let SG := (Set.toFinite
      {G' : (⊤ : SimpleGraph (Fin n)).Subgraph | Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
    have hmaps : ∀ φ ∈ Ball, φ.toSubgraph ∈ SG := fun φ _ ↦ by
      rw [Set.Finite.mem_toFinset]
      exact ⟨φ.isoToSubgraph⟩
    have hfib_sum := Finset.sum_fiberwise_of_maps_to hmaps
      (fun φ ↦ subgraphEdgeProd wB φ.toSubgraph)
    rw [← hfib_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun H' hH' ↦ ?_
    have hconst : ∑ φ ∈ Ball.filter (fun φ ↦ φ.toSubgraph = H'), subgraphEdgeProd wB φ.toSubgraph =
        ((Ball.filter fun φ ↦ φ.toSubgraph = H').card : ℝ) * subgraphEdgeProd wB H' := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ ↦ by
      dsimp [wB]; split_ifs <;> positivity)
    rw [Set.Finite.mem_toFinset] at hH'
    obtain ⟨e₀⟩ := hH'
    let toIso : (Ball.filter fun φ ↦ φ.toSubgraph = H') → (cycleGraph k ≃g cycleGraph k) := fun φ ↦
      have hsub : φ.val.toSubgraph = H' := (Finset.mem_filter.mp φ.property).2
      have hmem_v : ∀ x : Fin k, φ.val x ∈ H'.verts := fun x ↦ by
        have hv₀ : φ.val x ∈ φ.val.toSubgraph.verts := ⟨x, trivial, rfl⟩
        rwa [hsub] at hv₀
      e₀.symm.comp
        { toEquiv := Equiv.ofBijective
            (fun x : Fin k ↦ (⟨φ.val x, hmem_v x⟩ : H'.verts))
            ⟨fun a b h ↦ φ.val.injective (congrArg Subtype.val h),
             fun ⟨v, hv⟩ ↦ by
               have hv' : v ∈ φ.val.toSubgraph.verts := by rw [hsub]; exact hv
               rcases hv' with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩
          map_rel_iff' := fun {a b} ↦ by
            have hadj_iff : H'.Adj (φ.val a) (φ.val b) ↔
                φ.val.toSubgraph.Adj (φ.val a) (φ.val b) := by
              rw [hsub]
            change H'.Adj (φ.val a) (φ.val b) ↔ (cycleGraph k).Adj a b
            rw [hadj_iff]
            change (Subgraph.map φ.val.toHom ⊤).Adj (φ.val a) (φ.val b) ↔ (cycleGraph k).Adj a b
            simp only [Subgraph.map_adj, Relation.Map]
            exact ⟨fun ⟨a₁, b₁, hadj, ha, hb⟩ ↦ φ.val.injective ha ▸ φ.val.injective hb ▸ hadj,
              fun hadj ↦ ⟨a, b, hadj, rfl, rfl⟩⟩ }
    have hinj : Injective toIso := by
      rintro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
      apply Subtype.ext; ext x
      have hx := congrArg (fun σ : cycleGraph k ≃g cycleGraph k ↦ (e₀ (σ x)).val) heq
      dsimp [toIso] at hx
      rw [e₀.apply_symm_apply, e₀.apply_symm_apply] at hx
      change φ₁ x = φ₂ x at hx
      exact congrArg Fin.val hx
    have hcard_le : (Ball.filter fun φ ↦ φ.toSubgraph = H').card ≤
        Nat.card (cycleGraph k ≃g cycleGraph k) := by
      have : Finite (cycleGraph k ≃g cycleGraph k) :=
        Finite.of_injective (fun σ : cycleGraph k ≃g cycleGraph k ↦ (σ : Fin k → Fin k))
          DFunLike.coe_injective
      rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
      exact Nat.card_le_card_of_injective toIso hinj
    rw [card_iso_cycleGraph hk] at hcard_le
    exact_mod_cast hcard_le
  have hW_bound : totalEdgeWeight (⊤ : SimpleGraph (Fin n)) wB ≤
      (n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2) := by
    have hsum_wB : totalEdgeWeight (⊤ : SimpleGraph (Fin n)) wB =
        ((∑ e ∈ B, cOut e : ℕ) : ℝ) := by
      rw [totalEdgeWeight_eq_sum_edgeFinset]
      have hBsub : B ⊆ E := Finset.filter_subset _ E
      rw [← Finset.sum_subset hBsub (fun e _ hne ↦ by simp [wB, hne]), Nat.cast_sum]
      exact Finset.sum_congr rfl fun e he ↦ by simp [wB, he]
    have hten := sum_sinkSources_le_ten_mul_card rk hrk'
    have hBM : B.card * M ≤ 10 * n := by
      calc B.card * M = ∑ _e ∈ B, M := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ B, cOut e := Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2
        _ ≤ ∑ e ∈ E, cOut e := Finset.sum_le_sum_of_subset (Finset.filter_subset _ E)
        _ ≤ 10 * n := hten
    have hheavy := sum_heavy_sinkSources_le (M := M) hfree rk
    dsimp at hheavy
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hB_real : (B.card : ℝ) ≤ 10 * (n : ℝ) / (q : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hq_pos 3)]
      have hBM_r : (B.card : ℝ) * ((q : ℝ) ^ 3 + 1) ≤ 10 * (n : ℝ) := by exact_mod_cast hBM
      nlinarith [show (0 : ℝ) ≤ (B.card : ℝ) by positivity]
    have hn_le_q4 : (n : ℝ) ≤ 16 * (q : ℝ) ^ 4 := by
      have hlt : (n : ℝ) < ((q : ℝ) + 1) ^ 4 := by exact_mod_cast hq_pow.2
      have h2q : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq1]
      linarith [pow_le_pow_left₀ (by positivity) h2q 4,
        show (2 * (q : ℝ)) ^ 4 = 16 * (q : ℝ) ^ 4 by ring]
    have hB2_real : (B.card : ℝ) * (B.card : ℝ) ≤ (n : ℝ) * (1600 / (q : ℝ) ^ 2) := by
      have hsq : (B.card : ℝ) * (B.card : ℝ) ≤ (10 * (n : ℝ) / (q : ℝ) ^ 3) ^ 2 := by
        rw [← pow_two]; exact pow_le_pow_left₀ (by positivity) hB_real 2
      have halg : (10 * (n : ℝ) / (q : ℝ) ^ 3) ^ 2 =
          100 * (n : ℝ) * ((n : ℝ) / (q : ℝ) ^ 6) := by field_simp; norm_num
      have hdiv : (n : ℝ) / (q : ℝ) ^ 6 ≤ 16 / (q : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hq_pos 6) (pow_pos hq_pos 2)]; nlinarith [pow_pos hq_pos 2]
      calc (B.card : ℝ) * (B.card : ℝ)
        _ ≤ 100 * (n : ℝ) * ((n : ℝ) / (q : ℝ) ^ 6) := halg ▸ hsq
        _ ≤ 100 * (n : ℝ) * (16 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (n : ℝ) * (1600 / (q : ℝ) ^ 2) := by ring
    have hheavy_r : totalEdgeWeight (⊤ : SimpleGraph (Fin n)) wB ≤
        (n : ℝ) + (B.card : ℝ) * (B.card : ℝ) := by rw [hsum_wB]; exact_mod_cast hheavy
    linarith [show (n : ℝ) + (n : ℝ) * (1600 / (q : ℝ) ^ 2) =
      (n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2) by ring]
  have hBall_final :
      (∑ φ ∈ Ball, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) ≤
        (2 * (k : ℝ)) * (cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k) := by
    refine hBall_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (weightedCopySum_cycleGraph_le_cycleWeightSup_mul_pow hwB_nonneg hk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (cycleWeightSup_nonneg hk)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by dsimp [wB]; split_ifs <;> positivity)
      hW_bound k
  have hBmiss_bound :
      (∑ φ ∈ Bmiss, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)) ≤
        (k : ℝ) * (M : ℝ) * 2 * (10 * (n : ℝ)) ^ (k - 1) := by
    let wPair : Fin n → Fin n → ℝ := fun u v ↦ if u = v then 0 else (cOut s(u, v) : ℝ)
    have hwPair_nonneg : ∀ u v, 0 ≤ wPair u v := fun u v ↦ by
      dsimp [wPair]; split_ifs <;> positivity
    have hwPair_row : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, wPair u v ≤ 10 * (n : ℝ) := by
      intro u
      have hinj_u : Set.InjOn (fun v : Fin n ↦ s(u, v)) (Finset.univ.erase u) := by
        intro v₁ hv₁ v₂ hv₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact ((Finset.mem_erase.mp hv₁).1 h).elim
      have hsub_u : (Finset.univ.erase u).image (fun v : Fin n ↦ s(u, v)) ⊆ E := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
        rw [mem_edgeFinset]
        exact (Finset.mem_erase.mp hv).1.symm
      calc
        ∑ v ∈ Finset.univ.erase u, wPair u v
          = ∑ v ∈ Finset.univ.erase u, (cOut s(u, v) : ℝ) :=
              Finset.sum_congr rfl fun v hv ↦ by
                simp [wPair, (Finset.mem_erase.mp hv).1.symm]
        _ = ∑ e ∈ (Finset.univ.erase u).image (fun v : Fin n ↦ s(u, v)), (cOut e : ℝ) := by
              rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ ↦ hinj_u hv₁ hv₂)]
        _ ≤ ∑ e ∈ E, (cOut e : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub_u
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ 10 * (n : ℝ) := by exact_mod_cast sum_sinkSources_le_ten_mul_card rk hrk'
    have hwPair_tot : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, wPair u v ≤ 20 * (n : ℝ) := by
      have hcard_e : ∀ e ∈ E,
          ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) = e).card ≤ 2 := fun e _ ↦ by
        induction e using Sym2.ind with | _ a b =>
        refine (Finset.card_le_card (t := {(a, b), (b, a)}) fun p hp ↦ ?_).trans Finset.card_le_two
        rw [Finset.mem_filter] at hp
        rcases Sym2.eq_iff.mp hp.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      calc
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, wPair u v
          = ∑ u : Fin n, ∑ v : Fin n, wPair u v := Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ u) (f := fun v ↦ wPair u v)]
              simp [wPair]
        _ = ∑ p : Fin n × Fin n, wPair p.1 p.2 :=
              (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ wPair p.1 p.2)).symm
        _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
              (cOut s(p.1, p.2) : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ by
                by_cases hp : p.1 = p.2 <;> simp [wPair, hp]
        _ = ∑ e ∈ E, (((Finset.univ.filter fun p : Fin n × Fin n ↦
              p.1 ≠ p.2 ∧ s(p.1, p.2) = e).card : ℝ) * (cOut e : ℝ)) := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
                (t := E) (g := fun p ↦ s(p.1, p.2))
                (fun p hp ↦ by rw [mem_edgeFinset]; exact (Finset.mem_filter.mp hp).2)]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.filter_filter]
              refine Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2]
        _ ≤ ∑ e ∈ E, (2 : ℝ) * (cOut e : ℝ) :=
              Finset.sum_le_sum fun e he ↦
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_e e he) (Nat.cast_nonneg _)
        _ = 2 * ∑ e ∈ E, (cOut e : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (10 * (n : ℝ)) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast sum_sinkSources_le_ten_mul_card rk hrk') (by norm_num)
        _ = 20 * (n : ℝ) := by ring
    have hpath_sum :=
      sum_validPath_prod_le (k - 1) (by omega) wPair hwPair_nonneg hwPair_row hwPair_tot
    let Bslice : Fin k → Finset (Copy (cycleGraph k) ⊤) :=
      fun j₀ ↦ Finset.univ.filter fun φ ↦ s(φ j₀, φ (j₀ + 1)) ∉ B
    have hcov_miss : Bmiss ⊆ Finset.univ.biUnion Bslice := fun φ hφ ↦ by
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hφ).2
      exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hslice_bound : ∀ j₀ : Fin k,
        ∑ φ ∈ Bslice j₀, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) ≤
          (M : ℝ) * (2 * (10 * (n : ℝ)) ^ (k - 1)) := by
      intro j₀
      have hk3 : 3 ≤ k := hk
      let rot := TauCeti.cycleGraphAddRightIso (m := k) j₀
      let mapPath : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) →
          (Fin ((k - 1) + 1) → Fin n) :=
        fun φ m ↦ φ (rot ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      have hinj_path : Injective mapPath := by
        intro φ₁ φ₂ h
        ext i
        let m₀ : Fin ((k - 1) + 1) :=
          ⟨((rot.symm i).val + (k - 1)) % k,
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) (by omega)⟩
        have hm0 : (m₀.val + 1) % k = (rot.symm i).val := by
          dsimp [m₀]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            show k - 1 + 1 = k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (rot.symm i).isLt]
        have heq := congrArg (fun g : Fin ((k - 1) + 1) → Fin n ↦ g m₀) h
        dsimp [mapPath] at heq
        have hidx : (⟨(m₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = rot.symm i :=
          Fin.ext hm0
        rw [hidx, rot.apply_symm_apply] at heq
        exact congrArg Fin.val heq
      let validPaths := (Finset.univ : Finset (Fin ((k - 1) + 1) → Fin n)).filter
        fun y ↦ ∀ m : Fin (k - 1), y ⟨m.val, by omega⟩ ≠ y ⟨m.val + 1, by omega⟩
      have hmaps_path : ∀ φ ∈ Bslice j₀, mapPath φ ∈ validPaths := fun φ _ ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun m heq ↦ ?_⟩
        have hval := rot.injective (φ.injective heq)
        dsimp only at hval
        have hstep : (⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) + 1 =
            ⟨(m.val + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp [Fin.val_add, Nat.add_mod]
        rw [← hstep] at hval
        have h10 : (1 : Fin k) = 0 := add_left_cancel (hval.symm.trans (add_zero _).symm)
        have h1k : (1 : Fin k).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by have := hk3; omega : 1 < k)]
        rw [Fin.ext_iff, h1k, Fin.val_zero] at h10
        omega
      have hterm_le : ∀ φ ∈ Bslice j₀,
          ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) ≤
            (M : ℝ) * ∏ m : Fin (k - 1),
              wPair (mapPath φ ⟨m.val, by omega⟩) (mapPath φ ⟨m.val + 1, by omega⟩) := by
        intro φ hφ
        have hj₀ : s(φ j₀, φ (j₀ + 1)) ∉ B := (Finset.mem_filter.mp hφ).2
        have hj₀_edge : s(φ j₀, φ (j₀ + 1)) ∈ E := by
          rw [mem_edgeFinset]
          exact φ.injective.ne (fun heq ↦ by
            have h10 : (1 : Fin k) = 0 := add_left_cancel (heq.symm.trans (add_zero _).symm)
            have h1k : (1 : Fin k).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by have := hk3; omega : 1 < k)]
            rw [Fin.ext_iff, h1k, Fin.val_zero] at h10
            omega)
        have hcM : (cOut s(φ j₀, φ (j₀ + 1)) : ℝ) ≤ (M : ℝ) := by
          have : ¬ M ≤ cOut s(φ j₀, φ (j₀ + 1)) := fun h ↦ hj₀ (Finset.mem_filter.mpr ⟨hj₀_edge, h⟩)
          exact_mod_cast (by omega : cOut s(φ j₀, φ (j₀ + 1)) ≤ M)
        have hprod_rot :
            ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) =
              (cOut s(φ j₀, φ (j₀ + 1)) : ℝ) *
                ∏ m : Fin (k - 1),
                  wPair (mapPath φ ⟨m.val, by omega⟩) (mapPath φ ⟨m.val + 1, by omega⟩) := by
          let reidx : Fin k ≃ Fin k := Equiv.addRight j₀
          rw [← Equiv.prod_comp reidx (fun j ↦ (cOut s(φ j, φ (j + 1)) : ℝ)),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin k)),
            show reidx 0 = j₀ from zero_add j₀]
          congr 1
          let equivM : Fin (k - 1) ≃ ↑(Finset.univ.erase (0 : Fin k)) :=
            { toFun := fun m ↦ ⟨⟨m.val + 1, by omega⟩, Finset.mem_erase.mpr
                ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩⟩
              invFun := fun t ↦ ⟨t.val.val - 1, by
                have ht0 : t.val ≠ 0 := (Finset.mem_erase.mp t.property).1
                have : 0 < t.val.val := Nat.pos_of_ne_zero (fun h ↦ ht0 (Fin.ext h))
                omega⟩
              left_inv := fun m ↦ Fin.ext (by simp)
              right_inv := fun t ↦ Subtype.ext (Fin.ext (by
                have ht0 : t.val ≠ 0 := (Finset.mem_erase.mp t.property).1
                have : 0 < t.val.val := Nat.pos_of_ne_zero (fun h ↦ ht0 (Fin.ext h))
                dsimp; omega)) }
          rw [← Finset.prod_coe_sort (Finset.univ.erase (0 : Fin k)),
            ← Equiv.prod_comp equivM]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          have hne_m : mapPath φ ⟨m.val, by omega⟩ ≠ mapPath φ ⟨m.val + 1, by omega⟩ :=
            (Finset.mem_filter.mp (hmaps_path φ hφ)).2 m
          simp only [wPair, hne_m, ↓reduceIte]
          have harg1 : mapPath φ ⟨m.val, by omega⟩ = φ (reidx (equivM m).val) := by
            have hmod : (⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨m.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            change φ (rot _) = φ ((equivM m).val + j₀)
            rw [hmod, TauCeti.cycleGraphAddRightIso_apply]; rfl
          have harg2 : mapPath φ ⟨m.val + 1, by omega⟩ = φ (reidx (equivM m).val + 1) := by
            have hadd : (⟨(m.val + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                (⟨m.val + 1, by omega⟩ : Fin k) + 1 := by ext; simp [Fin.val_add]
            change φ (rot _) = φ (((equivM m).val + j₀) + 1)
            rw [hadd, TauCeti.cycleGraphAddRightIso_apply]
            exact congrArg φ (add_right_comm (⟨m.val + 1, by omega⟩ : Fin k) 1 j₀)
          rw [harg1, harg2]
        rw [hprod_rot]
        exact mul_le_mul_of_nonneg_right hcM (Finset.prod_nonneg fun _ _ ↦ hwPair_nonneg _ _)
      calc
        ∑ φ ∈ Bslice j₀, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)
          ≤ ∑ φ ∈ Bslice j₀, (M : ℝ) * ∏ m : Fin (k - 1),
              wPair (mapPath φ ⟨m.val, by omega⟩) (mapPath φ ⟨m.val + 1, by omega⟩) :=
              Finset.sum_le_sum hterm_le
        _ = (M : ℝ) * ∑ y ∈ (Bslice j₀).image mapPath, ∏ m : Fin (k - 1),
              wPair (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩) := by
              rw [Finset.mul_sum, Finset.sum_image (fun φ₁ _ φ₂ _ h ↦ hinj_path h)]
        _ ≤ (M : ℝ) * ∑ y ∈ validPaths, ∏ m : Fin (k - 1),
              wPair (y ⟨m.val, by omega⟩) (y ⟨m.val + 1, by omega⟩) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun y hy ↦ by
                  rcases Finset.mem_image.mp hy with ⟨φ, hφ, rfl⟩; exact hmaps_path φ hφ)
                fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hwPair_nonneg _ _) (Nat.cast_nonneg _)
        _ ≤ (M : ℝ) * (2 * (10 * (n : ℝ)) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hpath_sum (Nat.cast_nonneg _)
    have hbiUnion_le : ∀ S : Finset (Fin k),
        ∑ φ ∈ S.biUnion Bslice, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) ≤
          ∑ j₀ ∈ S, ∑ φ ∈ Bslice j₀, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hui := Finset.sum_union_inter (s₁ := Bslice a) (s₂ := S.biUnion Bslice)
          (f := fun φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)) ↦
            ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ))
        have hinter : 0 ≤ ∑ φ ∈ Bslice a ∩ S.biUnion Bslice,
            ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
    calc
      ∑ φ ∈ Bmiss, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ)
        ≤ ∑ φ ∈ Finset.univ.biUnion Bslice, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_miss fun _ _ _ ↦ Finset.prod_nonneg
              fun _ _ ↦ Nat.cast_nonneg _
      _ ≤ ∑ j₀ : Fin k, ∑ φ ∈ Bslice j₀, ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) :=
            hbiUnion_le Finset.univ
      _ ≤ ∑ _j₀ : Fin k, (M : ℝ) * (2 * (10 * (n : ℝ)) ^ (k - 1)) :=
            Finset.sum_le_sum fun j₀ _ ↦ hslice_bound j₀
      _ = (k : ℝ) * (M : ℝ) * 2 * (10 * (n : ℝ)) ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcomb_real :
      (4 * (k : ℝ)) * (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤
        ((2 * k).factorial * 5 ^ (2 * k) : ℝ) * (n : ℝ) ^ (k - 1) +
        (4 * (k : ℝ)) * (cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k) +
        (4 * (k : ℝ)) * ((M : ℝ) * (10 : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) := by
    have hlab_bound := labelledCopyCount_even_cycle_le hk hn G rk hrk'
    unfold evenCycleSinkBound at hlab_bound
    have horb := G.labelledCopyCount_cycleGraph_eq (r := 2 * k) (by omega)
    have hlab_nat : 4 * k * G.copyCount (cycleGraph (2 * k)) ≤
        (2 * k).factorial * 5 ^ (2 * k) * n ^ (k - 1) +
          2 * ∑ φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)),
            ∏ j : Fin k, cOut s(φ j, φ (j + 1)) := by
      rw [show 4 * k = 2 * (2 * k) by omega, ← horb]; exact hlab_bound
    have hlab_r : (4 * (k : ℝ)) * (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤
        ((2 * k).factorial * 5 ^ (2 * k) : ℝ) * (n : ℝ) ^ (k - 1) +
          2 * ∑ φ : Copy (cycleGraph k) (⊤ : SimpleGraph (Fin n)),
            ∏ j : Fin k, (cOut s(φ j, φ (j + 1)) : ℝ) := by exact_mod_cast hlab_nat
    have hBmiss_alg : 2 * ((k : ℝ) * (M : ℝ) * 2 * (10 * (n : ℝ)) ^ (k - 1)) =
        (4 * (k : ℝ)) * ((M : ℝ) * (10 : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) := by rw [mul_pow]; ring
    linarith [hlab_r, hBall_final, hBmiss_bound, hsplit_sum, hBmiss_alg]
  have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ h4k_pos]
  have hrhs_eq :
      (4 * (k : ℝ)) *
        ((((2 * k).factorial * 5 ^ (2 * k) : ℝ) / (4 * (k : ℝ))) * (n : ℝ) ^ (k - 1) +
          cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k +
          ((M : ℝ) * (10 : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 1)) =
        ((2 * k).factorial * 5 ^ (2 * k) : ℝ) * (n : ℝ) ^ (k - 1) +
        (4 * (k : ℝ)) * (cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k) +
        (4 * (k : ℝ)) * ((M : ℝ) * (10 : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) := by
    rw [mul_add, mul_add, ← mul_assoc (4 * (k : ℝ)), mul_div_cancel₀ _ h4k_pos.ne']
  exact hcomb_real.trans_eq hrhs_eq.symm

/-- **Cox--Martin Even-Cycle Reduction Lemma**: for all `k ≥ 3` and `ε > 0`, every sufficiently
large finite topologically planar simple graph `G` on `n` vertices contains at most
`(cycleWeightSup k + ε) * n ^ k` unlabelled copies of `C_{2k}`. -/
theorem coxMartin_cycle_reduction {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsTopologicallyPlanar →
      (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤ (cycleWeightSup k + ε) * (n : ℝ) ^ k := by
  let fQ : ℕ → ℝ := fun n ↦ (Nat.sqrt (Nat.sqrt n) : ℝ)
  have hq_tend : Tendsto fQ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; obtain ⟨B, hB⟩ := exists_nat_ge b
    refine ⟨B ^ 4, fun n hn ↦ hB.trans ?_⟩
    have hsq1 : B ^ 2 ≤ Nat.sqrt n :=
      Nat.le_sqrt.mpr (by linarith [show B ^ 2 * B ^ 2 = B ^ 4 by ring])
    have hsq2 : B ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (by rw [← pow_two]; exact hsq1)
    dsimp [fQ]; exact_mod_cast hsq2
  let c₁ : ℝ := ((2 * k).factorial * 5 ^ (2 * k) : ℝ) / (4 * (k : ℝ))
  let c₃ : ℝ := (10 : ℝ) ^ (k - 1)
  have hterm1 : Tendsto (fun n : ℕ ↦ c₁ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hterm2 : Tendsto (fun n : ℕ ↦ cycleWeightSup k * (1 + 1600 / (fQ n) ^ 2) ^ k)
      atTop (𝓝 (cycleWeightSup k)) := by
    have hinv2 : Tendsto (fun n : ℕ ↦ 1600 / (fQ n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hq_tend)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).pow k
    simpa using (tendsto_const_nhds (x := cycleWeightSup k)).mul h1
  have hterm3 : Tendsto (fun n : ℕ ↦ c₃ * (2 / fQ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hq_tend)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      c₁ / (n : ℝ) + cycleWeightSup k * (1 + 1600 / (fQ n) ^ 2) ^ k + c₃ * (2 / fQ n))
      atTop (𝓝 (cycleWeightSup k)) := by simpa using (hterm1.add hterm2).add hterm3
  have hev_lt := (tendsto_order.mp hsum_tend).2 (cycleWeightSup k + ε) (by linarith)
  filter_upwards [hev_lt, eventually_ge_atTop 1] with n hn_eps hn1 V _ G hcard hpl
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hcard).toEmbedding := Iso.map _ G
  rw [copyCount_iso_congr iso (.refl : cycleGraph (2 * k) ≃g cycleGraph (2 * k))]
  have hfin := coxMartin_cycle_reduction_fin hk hn1 _ ((Iso.isTopologicallyPlanar_iff iso).mp hpl)
  set q := Nat.sqrt (Nat.sqrt n); set M : ℕ := q ^ 3 + 1
  have hq1 : 1 ≤ q := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hq_pow : q ^ 4 ≤ n := calc q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
    _ ≤ n := Nat.sqrt_le' _
  have hM_div : ((M : ℝ) / (n : ℝ)) ≤ 2 / (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast one_le_pow₀ hq1
    have hM_eq : (M : ℝ) = (q : ℝ) ^ 3 + 1 := by exact_mod_cast rfl
    have hq4_r : (q : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hq_pow
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpow_split : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h1 : c₁ * (n : ℝ) ^ (k - 1) = (c₁ / (n : ℝ)) * (n : ℝ) ^ k := by rw [hpow_split]; field_simp
  have h2 : cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k =
      (cycleWeightSup k * (1 + 1600 / (q : ℝ) ^ 2) ^ k) * (n : ℝ) ^ k := by rw [mul_pow]; ring
  have h3 : ((M : ℝ) * c₃) * (n : ℝ) ^ (k - 1) ≤ (c₃ * (2 / (q : ℝ))) * (n : ℝ) ^ k := by
    rw [show ((M : ℝ) * c₃) * (n : ℝ) ^ (k - 1) = (c₃ * ((M : ℝ) / (n : ℝ))) * (n : ℝ) ^ k by
      rw [hpow_split]; field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_div (by positivity)) (by positivity)
  have hcomb_lim : c₁ * (n : ℝ) ^ (k - 1) +
      cycleWeightSup k * ((n : ℝ) * (1 + 1600 / (q : ℝ) ^ 2)) ^ k +
      ((M : ℝ) * c₃) * (n : ℝ) ^ (k - 1) ≤
      (c₁ / (n : ℝ) + cycleWeightSup k * (1 + 1600 / (q : ℝ) ^ 2) ^ k + c₃ * (2 / (q : ℝ))) *
        (n : ℝ) ^ k := by rw [h1, h2, add_mul, add_mul]; linarith [h3]
  dsimp [c₁, c₃, fQ] at hfin hcomb_lim hn_eps
  exact hfin.trans (hcomb_lim.trans (mul_le_mul_of_nonneg_right hn_eps.le (by positivity)))
end CoxMartinReduction
end SimpleGraph
