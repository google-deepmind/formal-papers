/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import PaperLib.Combinatorics.ExtremalGraphTheory.MaxDegreeCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.MaxDegreeTriangles
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Generalized Turán Numbers of Cliques Forbidding Double Stars

This module proves the generalized Turán theory of clique counts in graphs forbidding a double
star `SimpleGraph.doubleStar a b` (whose two adjacent centers carry `a` and `b` pendant leaves,
for a total of `a + b + 2` vertices):

1. **Lower bounds, symmetry, and base cases**:
   - Symmetry in the leaf counts (`SimpleGraph.generalizedExtremalNumber_doubleStar_comm`).
   - General clique-union lower bound
     (`SimpleGraph.le_generalizedExtremalNumber_clique_doubleStar`) via the disjoint union
     `p K_{a + b + 1} ⊔ K_q` (`SimpleGraph.cliqueUnion` and `⊕g`) whenever `q ≤ a + b + 1` and
     `1 ≤ k`.
   - Exact evaluation for small vertex counts `n ≤ a + b + 1`
     (`SimpleGraph.generalizedExtremalNumber_clique_doubleStar_of_le`), large clique orders
     `a + b + 2 ≤ k` (`SimpleGraph.generalizedExtremalNumber_clique_doubleStar_of_add_le`), and
     the single-edge double star `doubleStar 0 0`
     (`SimpleGraph.generalizedExtremalNumber_clique_doubleStar_zero_zero`).
2. **Hypothesis sharpness at `k = 2`**:
   - Exact edge extremal value `ex(10, K_2, S_{1, 5}) = 25`
     (`SimpleGraph.generalizedExtremalNumber_edge_doubleStar_one_five_ten`), attained by the
     `5`-regular complete bipartite graph `K_{5, 5}` on `10` vertices, strictly exceeding the
     disjoint-clique count `1 * (1 + 5 + 1).choose 2 + 3.choose 2 = 24`
     (`SimpleGraph.generalizedExtremalNumber_edge_doubleStar_counterexample`) and demonstrating
     that `3 ≤ k` cannot be weakened to `2 ≤ k`.
3. **Gerbner's double-star generalized Turán theorem (`3 ≤ k`) and corollaries**:
   - `SimpleGraph.gerbner_generalizedExtremalNumber_clique_doubleStar`: proved via Gerbner's
     (2023) neighborhood-deletion induction reducing to the Gan–Loh–Sudakov–Chase bounded-degree
     clique bound (`PaperLib.SimpleGraph.card_cliqueFinset_le_of_degree_le`), establishing
     `ex(n, K_k, doubleStar a b) = p * (a + b + 1).choose k + q.choose k` for
     `n = p * (a + b + 1) + q`, `q ≤ a + b`, and `3 ≤ k`.
   - `SimpleGraph.generalizedExtremalNumber_clique_doubleStar` and
     `SimpleGraph.copyCount_clique_le_of_free_doubleStar`: division-remainder closed form and
     arbitrary finite-carrier upper bound.

## Main declarations

* `SimpleGraph.generalizedExtremalNumber_doubleStar_comm`
* `SimpleGraph.le_generalizedExtremalNumber_clique_doubleStar`
* `SimpleGraph.generalizedExtremalNumber_clique_doubleStar_of_le`
* `SimpleGraph.generalizedExtremalNumber_clique_doubleStar_of_add_le`
* `SimpleGraph.generalizedExtremalNumber_clique_doubleStar_zero_zero`
* `SimpleGraph.generalizedExtremalNumber_edge_doubleStar_one_five_ten`
* `SimpleGraph.generalizedExtremalNumber_edge_doubleStar_counterexample`
* `SimpleGraph.gerbner_generalizedExtremalNumber_clique_doubleStar`
* `SimpleGraph.generalizedExtremalNumber_clique_doubleStar`
* `SimpleGraph.copyCount_clique_le_of_free_doubleStar`

## References

* Ping Hu, Ting Lan, *On the Turán number of double stars*, arXiv:2604.15806 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset PaperLib.SimpleGraph

namespace SimpleGraph

/-! ### Internal Clique-Counting and Disjoint-Clique Helpers -/

section Helpers

private lemma copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin k)) = #(G.cliqueFinset k) := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin k)) =
      k.factorial * #(G.cliqueFinset k) := by
    simpa using G.labelledCopyCount_top (V := Fin k)
  have haut : Nat.card ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) =
      k.factorial := by
    let e : ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) ≃ Equiv.Perm (Fin k) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {x y} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin k))
  rw [hlab, haut] at horb
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) horb.symm

private abbrev dsExtremalVerts (p m q : ℕ) : Type :=
  (Σ _ : Fin p, Fin m) ⊕ Fin q

private def dsExtremalGraph (p m q : ℕ) : SimpleGraph (dsExtremalVerts p m q) :=
  cliqueUnion (fun _ : Fin p ↦ m) ⊕g (⊤ : SimpleGraph (Fin q))

private def dsExtremalTag {p m q : ℕ} : dsExtremalVerts p m q → Fin p ⊕ Unit
  | .inl u => .inl u.1
  | .inr _ => .inr ()

private def dsExtremalFiber (p m q : ℕ) : Fin p ⊕ Unit → Finset (dsExtremalVerts p m q)
  | .inl i => Finset.univ.image (fun x : Fin m ↦ (.inl ⟨i, x⟩ : dsExtremalVerts p m q))
  | .inr () => Finset.univ.image (fun x : Fin q ↦ (.inr x : dsExtremalVerts p m q))

private lemma mem_dsExtremalFiber_iff {p m q : ℕ} {v : dsExtremalVerts p m q}
    {c : Fin p ⊕ Unit} :
    v ∈ dsExtremalFiber p m q c ↔ dsExtremalTag v = c := by
  rcases v with ⟨i, x⟩ | y <;> rcases c with j | ⟨⟩
  · simp only [dsExtremalFiber, dsExtremalTag, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.inl.injEq]
    exact ⟨fun ⟨x', hx'⟩ ↦ (Sigma.mk.inj hx').1.symm, fun h ↦ by subst h; exact ⟨x, rfl⟩⟩
  · simp [dsExtremalFiber, dsExtremalTag]
  · simp [dsExtremalFiber, dsExtremalTag]
  · simp [dsExtremalFiber, dsExtremalTag]

private lemma card_dsExtremalFiber_inl (p m q : ℕ) (i : Fin p) :
    #(dsExtremalFiber p m q (.inl i)) = m := by
  rw [dsExtremalFiber, Finset.card_image_of_injective _
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2), Finset.card_univ, Fintype.card_fin]

private lemma card_dsExtremalFiber_inr (p m q : ℕ) :
    #(dsExtremalFiber p m q (.inr ())) = q := by
  rw [dsExtremalFiber, Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj h),
    Finset.card_univ, Fintype.card_fin]

private lemma dsExtremalGraph_adj_iff {p m q : ℕ} {u v : dsExtremalVerts p m q} :
    (dsExtremalGraph p m q).Adj u v ↔ u ≠ v ∧ dsExtremalTag u = dsExtremalTag v := by
  rcases u with ⟨i, x⟩ | x <;> rcases v with ⟨j, y⟩ | y <;>
    simp [dsExtremalGraph, dsExtremalTag, cliqueUnion_adj]

private lemma free_doubleStar_dsExtremalGraph {p a b q : ℕ} (hq : q ≤ a + b + 1) :
    (doubleStar a b).Free (dsExtremalGraph p (a + b + 1) q) := by
  rintro ⟨f⟩
  let c : Fin p ⊕ Unit := dsExtremalTag (f (.inl none))
  have htag_inr : dsExtremalTag (f (.inr none)) = c :=
    (dsExtremalGraph_adj_iff.mp (f.toHom.map_adj (by simp))).2.symm
  have hsub : Finset.univ.image (f : Option (Fin a) ⊕ Option (Fin b) → _) ⊆
      dsExtremalFiber p (a + b + 1) q c := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, -, rfl⟩
    rw [mem_dsExtremalFiber_iff]
    rcases x with (_ | i) | (_ | j)
    · rfl
    · exact (dsExtremalGraph_adj_iff.mp (f.toHom.map_adj (by simp))).2.symm
    · exact htag_inr
    · exact (dsExtremalGraph_adj_iff.mp (f.toHom.map_adj (by simp))).2.symm.trans htag_inr
  have hfinj : Function.Injective (f : Option (Fin a) ⊕ Option (Fin b) → _) := f.injective
  have hdom : #(Finset.univ.image (f : Option (Fin a) ⊕ Option (Fin b) → _)) = a + b + 2 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp [Fintype.card_sum, Fintype.card_option]
    omega
  have hle := Finset.card_le_card hsub
  rw [hdom] at hle
  rcases c with i | ⟨⟩
  · rw [card_dsExtremalFiber_inl] at hle; omega
  · rw [card_dsExtremalFiber_inr] at hle; omega

private lemma cliqueFinset_dsExtremalGraph {p m q k : ℕ}
    [DecidableRel (dsExtremalGraph p m q).Adj] (hk : 1 ≤ k) :
    (dsExtremalGraph p m q).cliqueFinset k =
      Finset.univ.biUnion (fun c : Fin p ⊕ Unit ↦ (dsExtremalFiber p m q c).powersetCard k) := by
  ext s
  rw [(dsExtremalGraph p m q).mem_cliqueFinset_iff, isNClique_iff, isClique_iff]
  simp only [Set.Pairwise, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hcl, hcard⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #s)
    refine ⟨dsExtremalTag x₀, fun y hy ↦ ?_, hcard⟩
    rw [mem_dsExtremalFiber_iff]
    by_cases hyx : y = x₀
    · rw [hyx]
    · exact (dsExtremalGraph_adj_iff.mp (hcl hy hx₀ hyx)).2
  · rintro ⟨c, hsub, hcard⟩
    refine ⟨fun x hx y hy hne ↦ dsExtremalGraph_adj_iff.mpr ⟨hne, ?_⟩, hcard⟩
    rw [mem_dsExtremalFiber_iff.mp (hsub hx), mem_dsExtremalFiber_iff.mp (hsub hy)]

private lemma copyCount_dsExtremalGraph {p m q k : ℕ} (hk : 1 ≤ k) :
    (dsExtremalGraph p m q).copyCount (⊤ : SimpleGraph (Fin k)) =
      p * m.choose k + q.choose k := by
  classical
  rw [copyCount_top_fin_eq_card_cliqueFinset, cliqueFinset_dsExtremalGraph hk,
    Finset.card_biUnion]
  · simp [Fintype.sum_sum_type, Finset.card_powersetCard, card_dsExtremalFiber_inl,
      card_dsExtremalFiber_inr]
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #s)
    exact hne ((mem_dsExtremalFiber_iff.mp (hs₁.1 hx₀)).symm.trans
      (mem_dsExtremalFiber_iff.mp (hs₂.1 hx₀)))

private lemma doubleStar_isContained_top_of_add_le {a b k : ℕ} (hk : a + b + 2 ≤ k) :
    doubleStar a b ⊑ (⊤ : SimpleGraph (Fin k)) := by
  let ι : Option (Fin a) ⊕ Option (Fin b) → Fin k
    | .inl none => ⟨0, by omega⟩
    | .inl (some i) => ⟨i.val + 1, by omega⟩
    | .inr none => ⟨a + 1, by omega⟩
    | .inr (some j) => ⟨a + 2 + j.val, by omega⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    have hval : (ι x).val = (ι y).val := congrArg Fin.val hxy
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
      simp only [ι] at hval
    · rfl
    · omega
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inl ∘ some) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ some) (Fin.ext (by omega))
  exact ⟨⟨⟨ι, fun {x y} hadj ↦ hι.ne ((doubleStar a b).ne_of_adj hadj)⟩, hι⟩⟩

private lemma card_edgeFinset_le_twentyFive_of_free_doubleStar_one_five
    (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (hfree : (doubleStar 1 5).Free G) :
    #G.edgeFinset ≤ 25 := by
  have hsum_le : ∑ w : Fin 10, G.degree w ≤ 50 := by
    by_cases hmax : ∀ v : Fin 10, G.degree v ≤ 5
    · calc
        ∑ w : Fin 10, G.degree w ≤ ∑ _w : Fin 10, 5 := Finset.sum_le_sum fun w _ ↦ hmax w
        _ = 50 := by simp
    · push Not at hmax
      obtain ⟨v, hv6⟩ := hmax
      let S : Finset (Fin 10) := insert v (G.neighborFinset v)
      have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
      have hScard : #S = G.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hv_notMem, card_neighborFinset_eq_degree]
      have hdv_lt : G.degree v < 10 := by simpa using G.degree_lt_card_verts v
      have hS_sub_union {u : Fin 10} (hu : u ∈ G.neighborFinset v) :
          S ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hx'
        · rw [hxv]
          exact Finset.mem_union_left _
            ((mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm)
        · exact Finset.mem_union_right _ hx'
      by_cases hv7 : 7 ≤ G.degree v
      · have hdeg_nb : ∀ u ∈ G.neighborFinset v, G.degree u ≤ 1 := by
          intro u hu
          by_contra! hdu
          have hunion : 1 + 5 + 2 ≤ #(G.neighborFinset u ∪ G.neighborFinset v) := by
            have := Finset.card_le_card (hS_sub_union hu)
            omega
          exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
            ⟨u, v, ((mem_neighborFinset G v u).mp hu).symm, hdu, by omega, hunion⟩)
        have hpart : ∑ w : Fin 10, G.degree w =
            (∑ w ∈ S, G.degree w) + ∑ w ∈ Sᶜ, G.degree w :=
          (Finset.sum_add_sum_compl S _).symm
        have hsumS : ∑ w ∈ S, G.degree w ≤ G.degree v + G.degree v := by
          rw [Finset.sum_insert hv_notMem]
          have hnb : ∑ u ∈ G.neighborFinset v, G.degree u ≤ ∑ _u ∈ G.neighborFinset v, 1 :=
            Finset.sum_le_sum hdeg_nb
          rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one] at hnb
          omega
        have hSc_card : #Sᶜ = 9 - G.degree v := by
          have := Finset.card_compl S
          rw [Fintype.card_fin] at this
          omega
        have hsumSc : ∑ w ∈ Sᶜ, G.degree w ≤ (9 - G.degree v) * 9 := by
          calc
            ∑ w ∈ Sᶜ, G.degree w ≤ ∑ _w ∈ Sᶜ, 9 := Finset.sum_le_sum fun w _ ↦ by
              have := G.degree_lt_card_verts w; simp at this; omega
            _ = (9 - G.degree v) * 9 := by rw [Finset.sum_const, hSc_card, smul_eq_mul]
        omega
      · have hdv_eq : G.degree v = 6 := by omega
        have hclosed : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ G.Adj x y := by
          intro x hx y hy hxy
          have hyS : y ∉ S := Finset.mem_compl.mp hy
          rcases Finset.mem_insert.mp hx with rfl | hx_nb
          · exact hyS (Finset.mem_insert_of_mem ((mem_neighborFinset G x y).mpr hxy))
          · have hxv : G.Adj x v := ((mem_neighborFinset G v x).mp hx_nb).symm
            have hyv : y ≠ v := fun h ↦ hyS (h ▸ Finset.mem_insert_self v _)
            have hdx : 2 ≤ G.degree x := by
              rw [← card_neighborFinset_eq_degree]
              exact Finset.one_lt_card_iff.mpr ⟨v, y, (mem_neighborFinset G x v).mpr hxv,
                (mem_neighborFinset G x y).mpr hxy, hyv.symm⟩
            have hins : insert y S ⊆ G.neighborFinset x ∪ G.neighborFinset v :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _
                ((mem_neighborFinset G x y).mpr hxy), hS_sub_union hx_nb⟩
            have hunion : 1 + 5 + 2 ≤ #(G.neighborFinset x ∪ G.neighborFinset v) := by
              have := Finset.card_le_card hins
              rw [Finset.card_insert_of_notMem hyS, hScard, hdv_eq] at this
              omega
            exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
              ⟨x, v, hxv, hdx, by omega, hunion⟩)
        have hdegS : ∀ x ∈ S, G.degree x ≤ 6 := by
          intro x hx
          have hsub : G.neighborFinset x ⊆ S.erase x := by
            intro w hw
            have hxw : G.Adj x w := (mem_neighborFinset G x w).mp hw
            refine Finset.mem_erase.mpr ⟨hxw.ne.symm, ?_⟩
            by_contra hwS
            exact hclosed x hx w (Finset.mem_compl.mpr hwS) hxw
          have hle := Finset.card_le_card hsub
          rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx, hScard, hdv_eq] at hle
          exact hle
        have hSc_card : #Sᶜ = 3 := by
          have := Finset.card_compl S
          rw [Fintype.card_fin, hScard, hdv_eq] at this
          exact this
        have hdegSc : ∀ y ∈ Sᶜ, G.degree y ≤ 2 := by
          intro y hy
          have hsub : G.neighborFinset y ⊆ Sᶜ.erase y := by
            intro w hw
            have hyw : G.Adj y w := (mem_neighborFinset G y w).mp hw
            refine Finset.mem_erase.mpr ⟨hyw.ne.symm, Finset.mem_compl.mpr fun hwS ↦ ?_⟩
            exact hclosed w hwS y hy hyw.symm
          have hle := Finset.card_le_card hsub
          rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hy, hSc_card] at hle
          exact hle
        have hpart : ∑ w : Fin 10, G.degree w =
            (∑ x ∈ S, G.degree x) + ∑ y ∈ Sᶜ, G.degree y :=
          (Finset.sum_add_sum_compl S _).symm
        have h1 : ∑ x ∈ S, G.degree x ≤ 42 := by
          calc
            ∑ x ∈ S, G.degree x ≤ ∑ _x ∈ S, 6 := Finset.sum_le_sum hdegS
            _ = 42 := by rw [Finset.sum_const, hScard, hdv_eq, smul_eq_mul]
        have h2 : ∑ y ∈ Sᶜ, G.degree y ≤ 6 := by
          calc
            ∑ y ∈ Sᶜ, G.degree y ≤ ∑ _y ∈ Sᶜ, 2 := Finset.sum_le_sum hdegSc
            _ = 6 := by rw [Finset.sum_const, hSc_card, smul_eq_mul]
        omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

end Helpers

/-! ### Symmetry, Lower Bounds, Base Cases, and Sharpness -/

section BaseCasesAndSharpness

/-- The generalized Turán number forbidding `doubleStar a b` is symmetric in the leaf parameters
`a` and `b`. -/
theorem generalizedExtremalNumber_doubleStar_comm (n : ℕ) {W : Type*} (H : SimpleGraph W)
    (a b : ℕ) :
    generalizedExtremalNumber n H (doubleStar a b) =
      generalizedExtremalNumber n H (doubleStar b a) :=
  generalizedExtremalNumber_iso_congr .refl (doubleStarCommIso a b)

/-- Disjoint-clique lower bound for generalized Turán clique counts forbidding `doubleStar a b`:
whenever `q ≤ a + b + 1` and `1 ≤ k`, the disjoint union of `p` cliques of order `a + b + 1` and
one clique of order `q` is `(doubleStar a b)`-free and contains
`p * (a + b + 1).choose k + q.choose k` unlabelled copies of `K_k`. -/
theorem le_generalizedExtremalNumber_clique_doubleStar {p q a b k : ℕ}
    (hq : q ≤ a + b + 1) (hk : 1 ≤ k) :
    p * (a + b + 1).choose k + q.choose k ≤
      generalizedExtremalNumber (p * (a + b + 1) + q) (⊤ : SimpleGraph (Fin k))
        (doubleStar a b) := by
  have hcard : Fintype.card (dsExtremalVerts p (a + b + 1) q) = p * (a + b + 1) + q := by
    simp [dsExtremalVerts, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have hfree : (doubleStar a b).Free (dsExtremalGraph p (a + b + 1) q) :=
    free_doubleStar_dsExtremalGraph hq
  have hcnt : (dsExtremalGraph p (a + b + 1) q).copyCount (⊤ : SimpleGraph (Fin k)) =
      p * (a + b + 1).choose k + q.choose k :=
    copyCount_dsExtremalGraph hk
  exact hcnt ▸ copyCount_le_generalizedExtremalNumber hcard hfree

/-- When `n ≤ a + b + 1` and `1 ≤ k`, every simple graph on `n` vertices avoids `doubleStar a b`
by vertex cardinality, so `ex(n, K_k, doubleStar a b) = n.choose k`. -/
theorem generalizedExtremalNumber_clique_doubleStar_of_le {n a b k : ℕ}
    (hn : n ≤ a + b + 1) (hk : 1 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) = n.choose k := by
  refine le_antisymm ?_ ?_
  · rw [generalizedExtremalNumber_le_iff]
    intro G _
    classical
    rw [copyCount_top_fin_eq_card_cliqueFinset]
    simpa using G.card_cliqueFinset_le
  · simpa using le_generalizedExtremalNumber_clique_doubleStar (p := 0) (q := n) hn hk

/-- When `a + b + 2 ≤ k`, every copy of `K_k` contains a copy of `doubleStar a b`, so no
`(doubleStar a b)`-free graph contains a copy of `K_k` and
`ex(n, K_k, doubleStar a b) = 0`. -/
theorem generalizedExtremalNumber_clique_doubleStar_of_add_le {n a b k : ℕ}
    (hk : a + b + 2 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) = 0 := by
  refine Nat.eq_zero_of_le_zero (generalizedExtremalNumber_le_iff.mpr fun G hfree ↦ ?_)
  have htop_free : (⊤ : SimpleGraph (Fin k)).Free G :=
    fun hcopy ↦ hfree ((doubleStar_isContained_top_of_add_le hk).trans hcopy)
  exact (copyCount_eq_zero.mpr htop_free).le

/-- Since `doubleStar 0 0` is a single edge, every `(doubleStar 0 0)`-free graph is edgeless and
contains `0` copies of `K_k` for every `2 ≤ k`. -/
theorem generalizedExtremalNumber_clique_doubleStar_zero_zero (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar 0 0) = 0 :=
  generalizedExtremalNumber_clique_doubleStar_of_add_le (a := 0) (b := 0) (by simpa using hk)

/-- Exact edge extremal number for `doubleStar 1 5` on `10` vertices:
`ex(10, K_2, doubleStar 1 5) = 25`, attained by the `5`-regular complete bipartite graph
`K_{5, 5}` on `10` vertices. -/
theorem generalizedExtremalNumber_edge_doubleStar_one_five_ten :
    generalizedExtremalNumber 10 (⊤ : SimpleGraph (Fin 2)) (doubleStar 1 5) = 25 := by
  refine le_antisymm ?_ ?_
  · rw [generalizedExtremalNumber_le_iff]
    intro G hfree
    classical
    rw [copyCount_top_fin_two]
    exact card_edgeFinset_le_twentyFive_of_free_doubleStar_one_five G hfree
  · let H : SimpleGraph (Fin 10) :=
      { Adj u v := (u.val < 5 ∧ 5 ≤ v.val) ∨ (5 ≤ u.val ∧ v.val < 5)
        symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    have hdeg : ∀ v : Fin 10, H.degree v = 5 := by decide
    have hedges : #H.edgeFinset = 25 := by decide
    have hfree : (doubleStar 1 5).Free H := by
      intro hcopy
      obtain ⟨_, v, -, -, hdv, -⟩ :=
        doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
      have hv_eq : H.degree v = 5 := hdeg v
      omega
    have hcnt : H.copyCount (⊤ : SimpleGraph (Fin 2)) = 25 := by
      rw [copyCount_top_fin_two, hedges]
    exact hcnt ▸ copyCount_le_generalizedExtremalNumber (Fintype.card_fin 10) hfree

/-- Sharpness of the hypothesis `3 ≤ k` in Gerbner's double-star generalized Turán theorem: at
`k = 2`, `n = 10`, `a = 1`, and `b = 5` (`p = 1`, `q = 3`), the generalized extremal number
`ex(10, K_2, doubleStar 1 5) = 25` strictly exceeds the disjoint-clique count
`1 * (1 + 5 + 1).choose 2 + 3.choose 2 = 24`. -/
theorem generalizedExtremalNumber_edge_doubleStar_counterexample :
    generalizedExtremalNumber 10 (⊤ : SimpleGraph (Fin 2)) (doubleStar 1 5) ≠
      1 * (1 + 5 + 1).choose 2 + (3 : ℕ).choose 2 := by
  rw [generalizedExtremalNumber_edge_doubleStar_one_five_ten]
  decide

end BaseCasesAndSharpness

/-! ### Gerbner's Double-Star Generalized Turán Theorem (`3 ≤ k`) and Corollaries -/

section GerbnerTheorem

private lemma two_pow_mul_descFactorial_le (a r : ℕ) :
    2 ^ r * a.descFactorial r ≤ (2 * a).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc 2 ^ r * 2 * ((a - r) * a.descFactorial r)
        = (2 * (a - r)) * (2 ^ r * a.descFactorial r) := by ring
      _ ≤ (2 * a - r) * (2 * a).descFactorial r := Nat.mul_le_mul (by omega) ih

private lemma two_pow_mul_choose_le_choose_two_mul (a r : ℕ) :
    2 ^ r * a.choose r ≤ (2 * a).choose r := by
  have hdesc := two_pow_mul_descFactorial_le a r
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hmul : r.factorial * (2 ^ r * a.choose r) ≤ r.factorial * (2 * a).choose r := by
    calc r.factorial * (2 ^ r * a.choose r)
        = 2 ^ r * (r.factorial * a.choose r) := by ring
      _ ≤ r.factorial * (2 * a).choose r := hdesc
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos r)

private lemma nat_mul_choose_succ_eq (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  have hdesc : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k :=
    Nat.succ_descFactorial_succ n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorial_succ] at hdesc
  have hmul : k.factorial * ((k + 1) * (n + 1).choose (k + 1)) =
      k.factorial * ((n + 1) * n.choose k) := by
    calc k.factorial * ((k + 1) * (n + 1).choose (k + 1))
        = (k + 1) * k.factorial * (n + 1).choose (k + 1) := by ring
      _ = (n + 1) * (k.factorial * n.choose k) := hdesc
      _ = k.factorial * ((n + 1) * n.choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hmul

private lemma le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    simp only [Nat.add_sub_cancel] at ih ⊢
    omega

private lemma two_mul_le_two_pow_pred {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 4 - 1) = 2 * 2 ^ (m + 4 - 1) := by
      rw [show m + 1 + 4 - 1 = (m + 4 - 1) + 1 by omega, pow_succ, mul_comm]
    omega

private lemma choose_add_le_choose_add_mul {a q t k : ℕ} (hk : 1 ≤ k) (hqt : q + t ≤ a) :
    (q + t).choose k ≤ q.choose k + t * a.choose (k - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (q + (t + 1)).choose k = (q + t).choose (k - 1) + (q + t).choose k := by
      have h := Nat.choose_succ_succ (q + t) (k - 1)
      simp only [Nat.succ_eq_add_one] at h
      rw [show k - 1 + 1 = k by omega] at h
      simpa [add_assoc] using h
    have hmono : (q + t).choose (k - 1) ≤ a.choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    have ih' := ih (by omega)
    rw [hstep, Nat.succ_mul]
    omega

private lemma choose_add_mul_le_choose_add {a t k : ℕ} (hk : 1 ≤ k) :
    a.choose k + t * a.choose (k - 1) ≤ (a + t).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (a + (t + 1)).choose k = (a + t).choose (k - 1) + (a + t).choose k := by
      have h := Nat.choose_succ_succ (a + t) (k - 1)
      simp only [Nat.succ_eq_add_one] at h
      rw [show k - 1 + 1 = k by omega] at h
      simpa [add_assoc] using h
    have hmono : a.choose (k - 1) ≤ (a + t).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    rw [hstep, Nat.succ_mul]
    omega

private lemma add_mul_choose_pred_le_choose_add {d a k : ℕ} (hk : 3 ≤ k) (hka : k - 1 ≤ a)
    (hda : 2 * a ≤ d) :
    (d + a) * a.choose (k - 1) ≤ (d + 1).choose k + a.choose k := by
  rcases hk.eq_or_lt with rfl | hk4
  · have ha2 : 2 ≤ a := by omega
    have h2a : 2 * a.choose 2 = a * (a - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose a 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
        Nat.factorial_zero, mul_one, Nat.sub_zero] at h
      linarith
    have h6c : ∀ n : ℕ, 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      intro n
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
        Nat.factorial_zero, mul_one, Nat.sub_zero] at h
      linarith
    have h6 : 6 * ((d + a) * a.choose 2) ≤ 6 * ((d + 1).choose 3 + a.choose 3) := by
      have h1 : 6 * ((d + a) * a.choose 2) = 3 * (d + a) * (a * (a - 1)) := by
        calc 6 * ((d + a) * a.choose 2) = 3 * (d + a) * (2 * a.choose 2) := by ring
          _ = 3 * (d + a) * (a * (a - 1)) := by rw [h2a]
      have h2 : 6 * ((d + 1).choose 3 + a.choose 3) =
          (d + 1) * d * (d - 1) + a * (a - 1) * (a - 2) := by
        rw [mul_add, h6c (d + 1), h6c a]
        simp only [Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega]
      rw [h1, h2]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha2
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hda
      have hsub1 : a' + 2 - 1 = a' + 1 := by omega
      have hsub2 : a' + 2 - 2 = a' := by omega
      have hsubd : t + 2 * (a' + 2) - 1 = t + 2 * a' + 3 := by omega
      rw [hsub1, hsub2, hsubd]
      have hident :
          (t + 2 * (a' + 2) + 1) * (t + 2 * (a' + 2)) * (t + 2 * a' + 3) +
              (a' + 2) * (a' + 1) * a' =
            3 * (t + 2 * (a' + 2) + (a' + 2)) * ((a' + 2) * (a' + 1)) +
              (6 * (a' + 2) ^ 2 + t * (9 * (a' + 2) ^ 2 + 3 * a' + 5) +
                6 * (a' + 2) * t ^ 2 + t ^ 3) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h6 (by decide)
  · have hmul : k * (2 * (d + 1) * a.choose (k - 1)) ≤ k * (d + 1).choose k := by
      have habs : k * (d + 1).choose k = (d + 1) * d.choose (k - 1) := by
        have h := nat_mul_choose_succ_eq d (k - 1)
        rwa [show k - 1 + 1 = k by omega] at h
      calc k * (2 * (d + 1) * a.choose (k - 1))
          = (d + 1) * (2 * k * a.choose (k - 1)) := by ring
        _ ≤ (d + 1) * (2 ^ (k - 1) * a.choose (k - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_mul_le_two_pow_pred hk4))
        _ ≤ (d + 1) * (2 * a).choose (k - 1) :=
            Nat.mul_le_mul_left _ (two_pow_mul_choose_le_choose_two_mul a (k - 1))
        _ ≤ (d + 1) * d.choose (k - 1) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose (k - 1) hda)
        _ = k * (d + 1).choose k := habs.symm
    have h2 : 2 * (d + 1) * a.choose (k - 1) ≤ (d + 1).choose k :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    have hda_le : d + a ≤ 2 * (d + 1) := by omega
    exact (Nat.mul_le_mul_right _ hda_le).trans (h2.trans (Nat.le_add_right _ _))

private lemma mul_choose_pred_le_disjointCliqueCount {a b k m : ℕ} (hab : a ≤ b) (hk : 3 ≤ k)
    (hm : a + b + 1 ≤ m) :
    m * a.choose (k - 1) ≤
      (m + 1) / (a + b + 1) * (a + b + 1).choose k + ((m + 1) % (a + b + 1)).choose k := by
  set d := a + b
  by_cases hka : a < k - 1
  · rw [Nat.choose_eq_zero_of_lt hka, mul_zero]
    exact Nat.zero_le _
  push Not at hka
  have ha_pos : 1 ≤ a := by omega
  have hda : 2 * a ≤ d := by omega
  set p' := (m + 1) / (d + 1)
  set q' := (m + 1) % (d + 1)
  have hm1 : m + 1 = p' * (d + 1) + q' := (Nat.div_add_mod' (m + 1) (d + 1)).symm
  have hp'_pos : 1 ≤ p' := Nat.div_pos (by omega) (Nat.succ_pos d)
  have hstep1 : (d + 1) * a.choose (k - 1) ≤ (d + 1).choose k := by
    have hmul : k * ((d + 1) * a.choose (k - 1)) ≤ k * (d + 1).choose k := by
      have habs : k * (d + 1).choose k = (d + 1) * d.choose (k - 1) := by
        have h := nat_mul_choose_succ_eq d (k - 1)
        rwa [show k - 1 + 1 = k by omega] at h
      calc k * ((d + 1) * a.choose (k - 1))
          = (d + 1) * (k * a.choose (k - 1)) := by ring
        _ ≤ (d + 1) * (2 ^ (k - 1) * a.choose (k - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_two_pow_pred (by omega)))
        _ ≤ (d + 1) * (2 * a).choose (k - 1) :=
            Nat.mul_le_mul_left _ (two_pow_mul_choose_le_choose_two_mul a (k - 1))
        _ ≤ (d + 1) * d.choose (k - 1) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose (k - 1) hda)
        _ = k * (d + 1).choose k := habs.symm
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hq_eq_a : (p' * (d + 1) + a - 1) * a.choose (k - 1) ≤
      p' * (d + 1).choose k + a.choose k := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hp'_pos
    have hrew : p' * (d + 1) + a - 1 = r * (d + 1) + (d + a) := by
      rw [hr]
      have : (r + 1) * (d + 1) = r * (d + 1) + (d + 1) := Nat.succ_mul r (d + 1)
      omega
    have hbase := add_mul_choose_pred_le_choose_add hk hka hda
    have hrest : r * ((d + 1) * a.choose (k - 1)) ≤ r * (d + 1).choose k :=
      Nat.mul_le_mul_left r hstep1
    have hrhs : (r + 1) * (d + 1).choose k = r * (d + 1).choose k + (d + 1).choose k :=
      Nat.succ_mul r _
    rw [hrew, add_mul, mul_assoc, hr, hrhs]
    omega
  by_cases hqa : q' ≤ a
  · have hch : a.choose k ≤ q'.choose k + (a - q') * a.choose (k - 1) := by
      have h := choose_add_le_choose_add_mul (a := a) (q := q') (t := a - q') (k := k)
        (by omega) (by omega)
      rwa [Nat.add_sub_of_le hqa] at h
    have hm_rel : m + (a - q') = p' * (d + 1) + a - 1 := by omega
    have hle : m * a.choose (k - 1) + (a - q') * a.choose (k - 1) ≤
        p' * (d + 1).choose k + q'.choose k + (a - q') * a.choose (k - 1) := by
      rw [← add_mul, hm_rel]
      omega
    exact Nat.le_of_add_le_add_right hle
  · push Not at hqa
    have hch : a.choose k + (q' - a) * a.choose (k - 1) ≤ q'.choose k := by
      have h := choose_add_mul_le_choose_add (a := a) (t := q' - a) (k := k) (by omega)
      rwa [Nat.add_sub_of_le hqa.le] at h
    have hm_rel : m = (p' * (d + 1) + a - 1) + (q' - a) := by omega
    rw [hm_rel, add_mul]
    omega

private lemma card_cliqueFinset_mem_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    #((G.cliqueFinset k).filter fun t ↦ v ∈ t) ≤ (G.degree v).choose (k - 1) := by
  have hcard : #((G.cliqueFinset k).filter fun t ↦ v ∈ t) ≤
      #((G.neighborFinset v).powersetCard (k - 1)) := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t.erase v) ?_ ?_
    · intro t ht
      simp only [mem_coe, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at ht
      rw [mem_coe, mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [mem_erase] at hw
        rw [mem_neighborFinset]
        exact ht.1.1 ht.2 hw.2 hw.1.symm
      · rw [card_erase_of_mem ht.2, ht.1.2]
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      simp only [mem_coe, mem_filter] at ht₁ ht₂
      rw [← insert_erase ht₁.2, ← insert_erase ht₂.2, heq]
  simpa [card_powersetCard, card_neighborFinset_eq_degree] using hcard

private lemma card_cliqueFinset_le_of_free_doubleStar_of_le {a b k : ℕ} (hab : a ≤ b)
    (hk : 3 ≤ k) (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (doubleStar a b).Free G →
      #(G.cliqueFinset k) ≤
        n / (a + b + 1) * (a + b + 1).choose k + (n % (a + b + 1)).choose k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hfree
    by_cases hdeg : ∀ v : Fin n, G.degree v ≤ a + b
    · simpa [Fintype.card_fin] using card_cliqueFinset_le_of_degree_le hk hdeg
    push Not at hdeg
    obtain ⟨x, hx⟩ := hdeg
    set S : Finset (Fin n) := insert x (G.neighborFinset x)
    have hxN : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
    have hScard : #S = G.degree x + 1 := by
      rw [card_insert_of_notMem hxN, card_neighborFinset_eq_degree]
    have hnb_deg : ∀ y ∈ G.neighborFinset x, G.degree y ≤ a := by
      intro y hy
      by_contra! hdy
      have hSsub : S ⊆ G.neighborFinset y ∪ G.neighborFinset x := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw'
        · exact mem_union_left _
            ((mem_neighborFinset G y w).mpr ((mem_neighborFinset G w y).mp hy).symm)
        · exact mem_union_right _ hw'
      have hunion : a + b + 2 ≤ #(G.neighborFinset y ∪ G.neighborFinset x) := by
        have hle := Finset.card_le_card hSsub
        omega
      exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
        ⟨y, x, ((mem_neighborFinset G x y).mp hy).symm, hdy, by omega, hunion⟩)
    set Chit := (G.cliqueFinset k).filter fun t ↦ (t ∩ S).Nonempty
    set Cmiss := (G.cliqueFinset k).filter fun t ↦ ¬ (t ∩ S).Nonempty
    have hpart : #(G.cliqueFinset k) = #Chit + #Cmiss := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext t
        simp only [Chit, Cmiss, mem_union, mem_filter]
        tauto
      · rw [disjoint_filter]
        intro t _ h1 h2; exact h2 h1
    have hChit_sub : Chit ⊆
        (G.neighborFinset x).biUnion fun y ↦ (G.cliqueFinset k).filter fun t ↦ y ∈ t := by
      intro t ht
      simp only [Chit, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at ht
      obtain ⟨⟨htcl, htcard⟩, w, hw⟩ := ht
      obtain ⟨hwt, hwS⟩ := mem_inter.mp hw
      rw [mem_biUnion]
      rcases mem_insert.mp hwS with rfl | hwN
      · have her_pos : 0 < #(t.erase w) := by rw [card_erase_of_mem hwt, htcard]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp her_pos
        obtain ⟨hyw, hyt⟩ := mem_erase.mp hy
        exact ⟨y, (mem_neighborFinset G w y).mpr (htcl hwt hyt hyw.symm),
          mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨htcl, htcard⟩, hyt⟩⟩
      · exact ⟨w, hwN, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨htcl, htcard⟩, hwt⟩⟩
    have hChit_deg : #Chit ≤ G.degree x * a.choose (k - 1) := by
      calc #Chit
          ≤ #((G.neighborFinset x).biUnion fun y ↦ (G.cliqueFinset k).filter fun t ↦ y ∈ t) :=
            Finset.card_le_card hChit_sub
        _ ≤ ∑ y ∈ G.neighborFinset x, #((G.cliqueFinset k).filter fun t ↦ y ∈ t) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ G.neighborFinset x, a.choose (k - 1) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            exact (card_cliqueFinset_mem_le_choose G k y).trans
              (Nat.choose_le_choose (k - 1) (hnb_deg y hy))
        _ = G.degree x * a.choose (k - 1) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    have hChit : #Chit ≤
        #S / (a + b + 1) * (a + b + 1).choose k + (#S % (a + b + 1)).choose k := by
      have h := mul_choose_pred_le_disjointCliqueCount hab hk (by omega : a + b + 1 ≤ G.degree x)
      rw [← hScard] at h
      exact hChit_deg.trans h
    set T := Sᶜ
    have hST : #S + #T = n := by simp [T]
    have hTlt : #T < n := by omega
    let eT : {v : Fin n // v ∈ T} ≃ Fin #T := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    let ι : Fin #T ↪ Fin n := eT.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let H : SimpleGraph (Fin #T) := G.comap ι
    have hHfree : (doubleStar a b).Free H := by
      rintro ⟨f⟩
      exact hfree ⟨⟨⟨ι ∘ f, fun {u v} hadj ↦ f.toHom.map_adj hadj⟩, ι.injective.comp f.injective⟩⟩
    have hCmiss_le : #Cmiss ≤ #(H.cliqueFinset k) := by
      refine Finset.card_le_card_of_injOn
        (fun t ↦ Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t) ?_ ?_
      · intro t ht
        simp only [mem_coe, Cmiss, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at ht
        have htT : t ⊆ T := by
          intro v hvt
          rw [mem_compl]
          intro hvS
          exact ht.2 ⟨v, mem_inter.mpr ⟨hvt, hvS⟩⟩
        rw [mem_coe, mem_cliqueFinset_iff, isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro u hu w hw huw
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hu hw
          exact ht.1.1 hu hw (fun h ↦ huw (ι.injective h))
        · have hmap : (Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t).map ι = t := by
            ext v
            simp only [mem_map, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hvt
              refine ⟨eT ⟨v, htT hvt⟩, ?_, ?_⟩
              · change (eT.symm (eT ⟨v, htT hvt⟩)).val ∈ t
                simpa using hvt
              · change (eT.symm (eT ⟨v, htT hvt⟩)).val = v
                simp
          rw [← card_map ι, hmap, ht.1.2]
      · intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        simp only [mem_coe] at ht₁ ht₂
        have hsub : ∀ {t}, t ∈ Cmiss → t ⊆ T := by
          intro t ht v hvt
          rw [mem_compl]
          intro hvS
          exact (mem_filter.mp ht).2 ⟨v, mem_inter.mpr ⟨hvt, hvS⟩⟩
        ext v
        by_cases hvT : v ∈ T
        · have hmem : ∀ t : Finset (Fin n),
              (eT ⟨v, hvT⟩ ∈ Finset.univ.filter fun u : Fin #T ↦ ι u ∈ t) ↔ v ∈ t := by
            intro t
            simp only [mem_filter, mem_univ, true_and]
            change (eT.symm (eT ⟨v, hvT⟩)).val ∈ t ↔ v ∈ t
            simp
          rw [← hmem t₁, ← hmem t₂, heq]
        · exact ⟨fun h ↦ (hvT (hsub ht₁ h)).elim, fun h ↦ (hvT (hsub ht₂ h)).elim⟩
    have hCmiss : #Cmiss ≤
        #T / (a + b + 1) * (a + b + 1).choose k + (#T % (a + b + 1)).choose k :=
      hCmiss_le.trans (ih #T hTlt H hHfree)
    have hcomb := disjointCliqueCount_add_le (n₁ := #S) (n₂ := #T) (d := a + b) (k := k) (by omega)
    rw [hST] at hcomb
    omega

/-- **Gerbner's Generalized Turán Theorem for Double Stars** (Dániel Gerbner, "Generalized Turán
problems for double stars", *Discrete Mathematics*, Vol. 346, No. 7, Paper No. 113395 (2023),
Theorem 1.4, building on Gan–Loh–Sudakov (2015) and Chase (2020)): for `n = p * (a + b + 1) + q`
with `q ≤ a + b` and `3 ≤ k`, the maximum number of unlabelled copies of `K_k` in an `n`-vertex
`(doubleStar a b)`-free simple graph is `p * (a + b + 1).choose k + q.choose k`, attained by the
disjoint union of `p` cliques of order `a + b + 1` and one clique of order `q`. -/
theorem gerbner_generalizedExtremalNumber_clique_doubleStar
    {n p q a b k : ℕ} (hn : n = p * (a + b + 1) + q) (hq : q ≤ a + b) (hk : 3 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) =
      p * (a + b + 1).choose k + q.choose k := by
  have hmain : ∀ {a b : ℕ}, a ≤ b → n = p * (a + b + 1) + q → q ≤ a + b →
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) =
        p * (a + b + 1).choose k + q.choose k := by
    intro a b hab hn' hq'
    refine le_antisymm ?_ ?_
    · rw [generalizedExtremalNumber_le_iff]
      intro G hfree
      classical
      rw [copyCount_top_fin_eq_card_cliqueFinset]
      have hbound := card_cliqueFinset_le_of_free_doubleStar_of_le hab hk n G hfree
      have hlt : q < a + b + 1 := Nat.lt_succ_of_le hq'
      have hrew : n = q + (a + b + 1) * p := by rw [hn', mul_comm, add_comm]
      have hdiv : n / (a + b + 1) = p := by
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hlt, zero_add]
      have hmod : n % (a + b + 1) = q := by
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rwa [hdiv, hmod] at hbound
    · exact hn' ▸ le_generalizedExtremalNumber_clique_doubleStar (hq'.trans (Nat.le_succ _))
        (by omega)
  by_cases hab : a ≤ b
  · exact hmain hab hn hq
  · rw [generalizedExtremalNumber_doubleStar_comm, Nat.add_comm a b]
    exact hmain (by omega) (by rw [Nat.add_comm b a]; exact hn) (by omega)

/-- Division-remainder closed form of `ex(n, K_k, doubleStar a b)` for all `n, a, b : ℕ`
and `3 ≤ k`. -/
theorem generalizedExtremalNumber_clique_doubleStar (n a b k : ℕ) (hk : 3 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) =
      n / (a + b + 1) * (a + b + 1).choose k + (n % (a + b + 1)).choose k := by
  have hn : n = n / (a + b + 1) * (a + b + 1) + n % (a + b + 1) :=
    (Nat.div_add_mod' n (a + b + 1)).symm
  have hq : n % (a + b + 1) ≤ a + b := by
    have := Nat.mod_lt n (by omega : 0 < a + b + 1)
    omega
  exact gerbner_generalizedExtremalNumber_clique_doubleStar hn hq hk

/-- Every finite `(doubleStar a b)`-free simple graph `G` on an arbitrary vertex type `V` has at
most `(|V| / (a + b + 1)) * (a + b + 1).choose k + (|V| % (a + b + 1)).choose k` unlabelled
copies of `K_k` for every `3 ≤ k`. -/
theorem copyCount_clique_le_of_free_doubleStar {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b k : ℕ} (hk : 3 ≤ k) (hfree : (doubleStar a b).Free G) :
    G.copyCount (⊤ : SimpleGraph (Fin k)) ≤
      Fintype.card V / (a + b + 1) * (a + b + 1).choose k +
        (Fintype.card V % (a + b + 1)).choose k :=
  (copyCount_le_generalizedExtremalNumber rfl hfree).trans
    (generalizedExtremalNumber_clique_doubleStar (Fintype.card V) a b k hk).le

end GerbnerTheorem

end SimpleGraph
