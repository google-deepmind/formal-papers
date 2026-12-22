/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart

import PaperLib.SetTheory.Descriptive.ClopenMarker
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linearly Independent Generating Sets and Subgroup Clopen Markers

This module develops symmetric linear independence for subsets of additive abelian groups, basis
extraction and finite-index linearly independent partitions of generating sets in $\mathbb{Z}^n$,
the exact Cayley/Schreier graph path-distance correspondence for linearly independent generators,
and subgroup $\ell_\infty$ and path-distance clopen markers on the free part $F(A^{\mathbb{Z}^n})$
of the Bernoulli shift. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `AddSubgroup.IsLinIndepSymm`: symmetric linear independence ($\langle s \rangle \cap
  \langle S \setminus \{s, -s\} \rangle = \{0\}$ for all $s \in S$).
- `Descriptive.linIndepVecHom`: linear-combination homomorphism $(\mathrm{Fin}\,m \to \mathbb{Z})
  \to+ (\mathrm{Fin}\,n \to \mathbb{Z})$.
- `Descriptive.IsSubgroupLInfSeparated`, `Descriptive.IsSubgroupLInfCovering`,
  `Descriptive.IsSubgroupClopenLInfMarker`: subgroup $\ell_\infty$-separation, covering, and
  clopen marker predicates on $F(A^{\mathbb{Z}^n})$.

## Main results

- `AddSubgroup.IsLinIndepSymm.mono`, `AddSubgroup.isLinIndepSymm_empty`,
  `AddSubgroup.isLinIndepSymm_pair_neg`: closure properties of symmetric linear independence.
- `Descriptive.exists_basis_of_isLinIndepSymm`: basis extraction and rank bound $m \le n$ for
  finite symmetric $0$-free linearly independent sets in $\mathbb{Z}^n$.
- `Descriptive.exists_linIndepSymm_partition`: decomposition of any finite symmetric $0$-free
  generating set of $\mathbb{Z}^n$ ($n \ge 1$) into linearly independent pieces $S_0, \ldots, S_m$
  with $|S_0| = 2n$ and finite-index dilations $k_i S_{i+1} \subseteq \langle S_i \rangle$.
- `Descriptive.schreierGraph_linIndep_adj_iff`,
  `Descriptive.schreierGraph_edist_linIndep_freeShift`,
  `Descriptive.schreierGraph_edist_linIndep_eq_top_iff`, `Descriptive.schreierGraph_edist_linIndep`,
  `Descriptive.schreierGraph_edist_linIndep_le_iff`: exact Schreier adjacency and
  $\mathbb{N}_\infty$-valued path-distance formulas.
- `Descriptive.exists_clopen_subgroupLInfMarker`, `Descriptive.exists_clopen_subgroupLInfPartition`,
  `Descriptive.exists_clopen_pathMarker_of_linIndep`, `Descriptive.exists_clopen_pathMarker_std`:
  subgroup $\ell_\infty$ clopen markers, finite clopen separated partitions, and clopen
  path-distance $d$-markers for linearly independent generators and `stdSchreierGraph Bool n`.
- `Descriptive.isLinIndepSymm_two_three_witness`, `Descriptive.not_isLinIndepSymm_one_two_witness`,
  `Descriptive.exists_linIndepSymm_partition_two_nontrivial`,
  `Descriptive.exists_clopen_pathMarker_two_three_witness`,
  `Descriptive.not_isSubgroupLInfCovering_zero`,
  `Descriptive.exists_symm_isLinIndepSymm_zero_odd_card`: non-vacuity and sharpness witnesses.

## References

- S. Gao and S. Jackson, *Countable abelian group actions and hyperfinite equivalence relations*,
  Inventiones Mathematicae **201** (2015), 309–383, `doi:10.1007/s00222-015-0603-y`.
- S. Gao, S. Jackson, E. Krohne, and B. Seward, *Continuous Combinatorics of Abelian Group
  Actions*, Memoirs of the American Mathematical Society **307** (2025), no. 1573,
  `doi:10.1090/memo/1573`, `arXiv:1803.03872`.
* Su Gao, Ruijun Wang, Tianhao Wang, *Continuous Edge Chromatic Numbers of Abelian Group
  Actions*, arXiv:2406.02825 (2024) (source licensed under CC BY 4.0).

## Tags

descriptive combinatorics, Bernoulli shift, clopen marker, Schreier graph, linear independence
-/

public section

namespace AddSubgroup

section LinIndepSymm

variable {G : Type*} [AddCommGroup G]

/-- A subset $S \subseteq G$ is *symmetrically linearly independent* if for every $s \in S$,
$\langle s \rangle \cap \langle S \setminus \{s, -s\} \rangle = \{0\}$. -/
@[expose] def IsLinIndepSymm (S : Set G) : Prop :=
  ∀ s ∈ S, AddSubgroup.zmultiples s ⊓ AddSubgroup.closure (S \ {s, -s}) = ⊥

/-- Definitional expansion of `AddSubgroup.IsLinIndepSymm`. -/
lemma isLinIndepSymm_def (S : Set G) : IsLinIndepSymm S =
    (∀ s ∈ S, AddSubgroup.zmultiples s ⊓ AddSubgroup.closure (S \ {s, -s}) = ⊥) := rfl

/-- Characterization of `AddSubgroup.IsLinIndepSymm`. -/
@[simp, grind =] lemma isLinIndepSymm_iff {S : Set G} : IsLinIndepSymm S ↔
    ∀ s ∈ S, AddSubgroup.zmultiples s ⊓ AddSubgroup.closure (S \ {s, -s}) = ⊥ := Iff.rfl

/-- Symmetric linear independence is downward closed under subset inclusion. -/
lemma IsLinIndepSymm.mono {S T : Set G} (hT : IsLinIndepSymm T) (hST : S ⊆ T) :
    IsLinIndepSymm S := fun s hs ↦
  eq_bot_iff.mpr <| le_trans (inf_le_inf_left _ (closure_mono (Set.sdiff_subset_sdiff_left hST)))
    (hT s (hST hs)).le

/-- The empty set is symmetrically linearly independent. -/
lemma isLinIndepSymm_empty : IsLinIndepSymm (∅ : Set G) := fun _ h ↦ h.elim

/-- Every symmetric pair $\{v, -v\}$ is symmetrically linearly independent. -/
lemma isLinIndepSymm_pair_neg (v : G) : IsLinIndepSymm ({v, -v} : Set G) := fun s hs ↦ by
  have hdiff : ({v, -v} : Set G) \ {s, -s} = ∅ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    rcases hs with rfl | rfl <;> intro hx <;> rcases hx with rfl | rfl <;> simp
  rw [hdiff, closure_empty, inf_bot_eq]

private lemma closure_pair_neg (v : G) : closure ({v, -v} : Set G) = zmultiples v := by
  apply le_antisymm
  · rw [closure_le]; rintro y (hy1 | hy2) <;> [rw [hy1]; rw [hy2]] <;>
      first | exact mem_zmultiples v | exact neg_mem (mem_zmultiples v)
  · exact zmultiples_le.mpr (subset_closure (by simp))

private lemma exists_pos_nsmul_mem_closure_of_not_isLinIndepSymm_insert
    {T : Set G} (hTsymm : ∀ t ∈ T, -t ∈ T) (hTind : IsLinIndepSymm T)
    {v : G} (hvT : v ∉ T) (hnot : ¬ IsLinIndepSymm (T ∪ {v, -v})) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ closure T := by
  have hnvT : -v ∉ T := fun h ↦ hvT (neg_neg v ▸ hTsymm (-v) h)
  rw [isLinIndepSymm_iff] at hnot; push Not at hnot; rcases hnot with ⟨s, hs, hne⟩
  have hex : ∃ x ∈ zmultiples s ⊓ closure ((T ∪ {v, -v}) \ {s, -s}), x ≠ 0 := by
    by_contra hbot; push Not at hbot; exact hne (eq_bot_iff.mpr fun x hx ↦ hbot x hx)
  rcases hex with ⟨x, hxmem, hx0⟩; rcases mem_inf.mp hxmem with ⟨hxs, hxcl⟩
  have hzsmul_pos : ∀ {a : ℤ}, a ≠ 0 → a • v ∈ closure T → ∃ k : ℕ, 0 < k ∧ k • v ∈ closure T :=
    fun {a} ha hav ↦ ⟨a.natAbs, Int.natAbs_pos.mpr ha, by
      rcases Int.natAbs_eq a with hpos | hneg
      · have heq : a.natAbs • v = a • v := by rw [← natCast_zsmul, ← hpos]
        exact heq ▸ hav
      · have heq : a.natAbs • v = -(a • v) := by rw [← natCast_zsmul, ← neg_zsmul]; congr 1; omega
        exact heq ▸ neg_mem hav⟩
  rcases hs with hsT | hsv
  · have hdiff : (T ∪ {v, -v}) \ {s, -s} = (T \ {s, -s}) ∪ {v, -v} := by
      ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hy, hyS⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨h, hyS⟩) Or.inr, ?_⟩
      rintro (⟨hyT, hyS⟩ | (rfl | rfl))
      · exact ⟨Or.inl hyT, hyS⟩
      · exact ⟨Or.inr (Or.inl rfl), by
          rintro (h1 | h2); exacts [hvT (h1 ▸ hsT), hnvT (by rw [h2, neg_neg]; exact hsT)]⟩
      · exact ⟨Or.inr (Or.inr rfl), by
          rintro (h1 | h2); exacts [hnvT (h1 ▸ hsT), hnvT (h2 ▸ hTsymm s hsT)]⟩
    rw [hdiff, closure_union, closure_pair_neg, mem_sup] at hxcl
    rcases hxcl with ⟨u, hu, w, hw, hux⟩; rcases mem_zmultiples_iff.mp hw with ⟨a, rfl⟩
    by_cases ha : a = 0
    · subst ha; rw [zero_zsmul, add_zero] at hux; subst hux
      have hxu : u ∈ zmultiples s ⊓ closure (T \ {s, -s}) := mem_inf.mpr ⟨hxs, hu⟩
      rw [hTind s hsT] at hxu; exact False.elim (hx0 hxu)
    · exact hzsmul_pos ha ((eq_sub_of_add_eq' hux) ▸
        sub_mem ((zmultiples_le.mpr (subset_closure hsT)) hxs) (closure_mono Set.sdiff_subset hu))
  · have hpair : ({s, -s} : Set G) = {v, -v} := by
      rcases hsv with rfl | rfl
      · rfl
      · ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg, or_comm]
    have hdiff : (T ∪ {v, -v}) \ {s, -s} = T := by
      rw [hpair]; ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, hnotV⟩ ↦ hy.resolve_right hnotV,
        fun hyT ↦ ⟨Or.inl hyT, by rintro (rfl | rfl) <;> contradiction⟩⟩
    have hzs : zmultiples s = zmultiples v := by
      rcases hsv with rfl | rfl
      · rfl
      · simp only [zmultiples_neg]
    rw [hdiff] at hxcl; rw [hzs, mem_zmultiples_iff] at hxs; rcases hxs with ⟨a, rfl⟩
    exact hzsmul_pos (by rintro rfl; exact hx0 (zero_zsmul v)) hxcl

end LinIndepSymm

end AddSubgroup

namespace Descriptive

open Set

section LinIndepBasis

/-- The additive group homomorphism $(\mathrm{Fin}\,m \to \mathbb{Z}) \to+ (\mathrm{Fin}\,n \to
\mathbb{Z})$ taking $c$ to $\sum_{i=0}^{m-1} c_i e_i$. -/
@[expose] def linIndepVecHom {m n : ℕ} (e : Fin m → (Fin n → ℤ)) : (Fin m → ℤ) →+ (Fin n → ℤ) where
  toFun c := ∑ i : Fin m, c i • e i
  map_zero' := by simp
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Definitional expansion of `Descriptive.linIndepVecHom`. -/
lemma linIndepVecHom_def {m n : ℕ} (e : Fin m → (Fin n → ℤ)) :
    (linIndepVecHom e : (Fin m → ℤ) → (Fin n → ℤ)) = fun c ↦ ∑ i : Fin m, c i • e i := rfl

/-- Evaluation of `Descriptive.linIndepVecHom`. -/
@[simp, grind =] lemma linIndepVecHom_apply {m n : ℕ} (e : Fin m → (Fin n → ℤ))
    (c : Fin m → ℤ) : linIndepVecHom e c = ∑ i : Fin m, c i • e i := rfl

/-- Evaluating `Descriptive.linIndepVecHom` $e$ on the $i$-th standard basis vector yields $e_i$. -/
lemma linIndepVecHom_stdBasisVec {m n : ℕ} (e : Fin m → (Fin n → ℤ)) (i : Fin m) :
    linIndepVecHom e (Combinatorics.Grid.stdBasisVec m i) = e i := by
  rw [linIndepVecHom_apply, Finset.sum_eq_single i]
  · simp only [Combinatorics.Grid.stdBasisVec_self, one_smul]
  · intro j _ hj; simp only [Combinatorics.Grid.stdBasisVec_ne hj, zero_smul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma le_dim_of_linIndepVecHom_injective {m n : ℕ} {e : Fin m → (Fin n → ℤ)}
    (he : Function.Injective (linIndepVecHom e)) : m ≤ n := by
  let eQ : Fin m → (Fin n → ℚ) := fun i k ↦ ((e i k : ℤ) : ℚ)
  have hlin : LinearIndependent ℚ eQ := by
    rw [Fintype.linearIndependent_iff]; intro q hsum i
    let D : ℕ := ∏ j : Fin m, (q j).den
    have hD_ne : (D : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).den_pos).ne'
    let c : Fin m → ℤ := fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ)
    have hc_eq : ∀ j : Fin m, ((c j : ℤ) : ℚ) = (D : ℚ) * q j := fun j ↦ by
      have hD_split : (D : ℚ) = ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))]
      calc ((c j : ℤ) : ℚ) = ((q j).num : ℚ) * ((D / (q j).den : ℕ) : ℚ) := by
            dsimp only [c]; rw [Int.cast_mul, Int.cast_natCast]
        _ = ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) * q j := by
            rw [mul_assoc, mul_comm ((q j).den : ℚ) (q j), Rat.mul_den_eq_num, mul_comm]
        _ = (D : ℚ) * q j := by rw [← hD_split]
    have hzero : linIndepVecHom e c = 0 := by
      ext k; apply Int.cast_injective (α := ℚ); have hsumk := congr_fun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsumk
      calc (((linIndepVecHom e c) k : ℤ) : ℚ)
            = ∑ j : Fin m, ((c j : ℤ) : ℚ) * ((e j k : ℤ) : ℚ) := by
                simp only [linIndepVecHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Int.cast_sum, Int.cast_mul]
        _ = (D : ℚ) * ∑ j : Fin m, q j * eQ j k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j, mul_assoc]
        _ = 0 := by rw [hsumk, mul_zero]
    have hci : (D : ℚ) * q i = 0 := by
      rw [← hc_eq i, congr_fun (he (hzero.trans (map_zero (linIndepVecHom e)).symm)) i]; simp
    exact (mul_eq_zero.mp hci).resolve_left hD_ne
  simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hlin.fintype_card_le_finrank

/-- Every finite symmetric $0$-free linearly independent subset $S \subseteq \mathbb{Z}^n$ has
cardinality $2m$ with $m \le n$ and is generated by a tuple $e : \mathrm{Fin}\,m \to \mathbb{Z}^n$
with injective `Descriptive.linIndepVecHom` $e$ whose range equals `AddSubgroup.closure` $S$. -/
theorem exists_basis_of_isLinIndepSymm {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hInd : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ e : Fin m → (Fin n → ℤ),
      Function.Injective e ∧ (∀ i : Fin m, e i ∈ S) ∧
      (∀ s : Fin n → ℤ, s ∈ S ↔ ∃ i : Fin m, s = e i ∨ s = -e i) ∧ S.card = 2 * m ∧
      Function.Injective (linIndepVecHom e) ∧
      (AddSubgroup.closure (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
        Set.range (linIndepVecHom e) := by
  classical
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat (Fin n → ℤ)
  let Spos : Finset (Fin n → ℤ) := S.filter fun s ↦ emb s < emb (-s)
  have hs_ne_neg : ∀ s ∈ S, s ≠ -s := fun s hs hsn ↦ h0 <| by
    have hz : s = 0 := funext fun k ↦ by
      have hk := congr_fun hsn k; simp only [Pi.neg_apply] at hk; rw [Pi.zero_apply]; omega
    exact hz ▸ hs
  have hS_union : S = Spos ∪ Spos.image Neg.neg := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Spos]
    refine ⟨fun hs ↦ (lt_or_gt_of_ne fun h ↦ hs_ne_neg s hs (hemb h)).elim
        (fun hlt ↦ Or.inl ⟨hs, hlt⟩)
        (fun hgt ↦ Or.inr ⟨-s, ⟨hSymm s hs, by simpa using hgt⟩, neg_neg s⟩), ?_⟩
    rintro (⟨hs, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩) <;> [exact hs; exact hSymm t ht]
  have hdisj : Disjoint Spos (Spos.image Neg.neg) := by
    rw [Finset.disjoint_left]; rintro s hs1 hs2; rcases Finset.mem_image.mp hs2 with ⟨t, ht, rfl⟩
    have h1 := (Finset.mem_filter.mp hs1).2; have h2 := (Finset.mem_filter.mp ht).2
    rw [neg_neg] at h1; omega
  have hcard : S.card = 2 * Spos.card := by
    rw [hS_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective, two_mul]
  let m : ℕ := Spos.card; let e : Fin m → (Fin n → ℤ) := fun i ↦ (Spos.equivFin.symm i).val
  have he_inj : Function.Injective e := Subtype.val_injective.comp Spos.equivFin.symm.injective
  have he_mem_pos : ∀ i : Fin m, e i ∈ Spos := fun i ↦ (Spos.equivFin.symm i).property
  have he_mem : ∀ i : Fin m, e i ∈ S := fun i ↦ Finset.filter_subset _ S (he_mem_pos i)
  have hS_iff : ∀ s : Fin n → ℤ, s ∈ S ↔ ∃ i : Fin m, s = e i ∨ s = -e i := fun s ↦ by
    refine ⟨fun hs ↦ ?_, by rintro ⟨i, rfl | rfl⟩ <;> [exact he_mem i; exact hSymm _ (he_mem i)]⟩
    rw [hS_union, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with hspos | ⟨t, htpos, rfl⟩
    · exact ⟨Spos.equivFin ⟨s, hspos⟩, Or.inl <|
        congr_arg Subtype.val (Spos.equivFin.symm_apply_apply ⟨s, hspos⟩).symm⟩
    · exact ⟨Spos.equivFin ⟨t, htpos⟩, Or.inr <|
        congr_arg (fun z : {x // x ∈ Spos} ↦ -z.val)
          (Spos.equivFin.symm_apply_apply ⟨t, htpos⟩).symm⟩
  have hhom_inj : Function.Injective (linIndepVecHom e) := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext j; by_contra hcj
    have hsplit : c j • e j = -∑ i ∈ Finset.univ.erase j, c i • e i := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ c i • e i) (Finset.mem_univ j)
      rw [← linIndepVecHom_apply e c, hc] at hadd; exact eq_neg_of_add_eq_zero_left hadd
    have hmem_cl : c j • e j ∈ AddSubgroup.closure ((S : Set (Fin n → ℤ)) \ {e j, -e j}) := by
      rw [hsplit]; refine AddSubgroup.neg_mem _ (AddSubgroup.sum_mem _ fun i hi ↦ ?_)
      refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) (c i)
      refine ⟨Finset.mem_coe.mpr (he_mem i), ?_⟩; rintro (heq | hneg)
      · exact Finset.ne_of_mem_erase hi (he_inj heq)
      · exact Finset.disjoint_left.mp hdisj (he_mem_pos i)
          (Finset.mem_image.mpr ⟨e j, he_mem_pos j, hneg.symm⟩)
    have hinf : c j • e j ∈ AddSubgroup.zmultiples (e j) ⊓
        AddSubgroup.closure ((S : Set (Fin n → ℤ)) \ {e j, -e j}) :=
      AddSubgroup.mem_inf.mpr ⟨AddSubgroup.mem_zmultiples_iff.mpr ⟨c j, rfl⟩, hmem_cl⟩
    rw [AddSubgroup.isLinIndepSymm_iff.mp hInd (e j) (he_mem j)] at hinf
    have hzero : c j • e j = 0 := hinf
    obtain ⟨k, hk⟩ : ∃ k : Fin n, e j k ≠ 0 := by
      by_contra! hzk; have hzj : e j = 0 := funext hzk; exact h0 (hzj ▸ he_mem j)
    have hcoord := congr_fun hzero k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hcoord
    exact hcj (hcoord.resolve_right hk)
  have hrange : (AddSubgroup.closure (S : Set (Fin n → ℤ)) : Set (Fin n → ℤ)) =
      Set.range (linIndepVecHom e) := by
    have hsub_eq : AddSubgroup.closure (S : Set (Fin n → ℤ)) = (linIndepVecHom e).range := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]; intro s hs; rcases (hS_iff s).mp hs with ⟨i, rfl | rfl⟩
        · exact ⟨Combinatorics.Grid.stdBasisVec m i, linIndepVecHom_stdBasisVec e i⟩
        · exact ⟨-Combinatorics.Grid.stdBasisVec m i, by rw [map_neg, linIndepVecHom_stdBasisVec]⟩
      · rintro _ ⟨c, rfl⟩; rw [linIndepVecHom_apply]; exact AddSubgroup.sum_mem _ fun i _ ↦
          AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (he_mem i)) (c i)
    rw [hsub_eq]; rfl
  exact ⟨m, le_dim_of_linIndepVecHom_injective hhom_inj, e, he_inj, he_mem, hS_iff, hcard,
    hhom_inj, hrange⟩

end LinIndepBasis

section LinIndepPartition

private lemma card_eq_two_mul_of_nsmul_stdBasisVec_mem_closure {n : ℕ}
    {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hInd : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ))) {k : ℕ} (hk : 0 < k)
    (hspan : ∀ j : Fin n, k • Combinatorics.Grid.stdBasisVec n j ∈
      AddSubgroup.closure (S : Set (Fin n → ℤ))) : S.card = 2 * n := by
  obtain ⟨m, hm_le, e, _, _, _, hcard, _, hrange⟩ :=
    exists_basis_of_isLinIndepSymm hSymm h0 hInd
  let eQ : Fin m → (Fin n → ℚ) := fun i r ↦ ((e i r : ℤ) : ℚ)
  have hQ_span : Submodule.span ℚ (Set.range eQ) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℚ) := by
      ext r; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hv]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    obtain ⟨c, hc⟩ : k • Combinatorics.Grid.stdBasisVec n j ∈ Set.range (linIndepVecHom e) := by
      rw [← hrange]; exact hspan j
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hcomb : ∑ i : Fin m, (((c i : ℤ) : ℚ) / (k : ℚ)) • eQ i = Pi.single j (1 : ℚ) := by
      ext r; have hcr := congr_fun hc r
      simp only [linIndepVecHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        nsmul_eq_mul] at hcr
      have hcrQ : ∑ i : Fin m, ((c i : ℤ) : ℚ) * ((e i r : ℤ) : ℚ) =
          (k : ℚ) * ((Combinatorics.Grid.stdBasisVec n j r : ℤ) : ℚ) := by exact_mod_cast hcr
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eQ, div_eq_mul_inv]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _, ← Finset.sum_mul, hcrQ,
        mul_comm (k : ℚ), mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
      by_cases hrj : r = j
      · subst hrj; rw [Combinatorics.Grid.stdBasisVec_self, Pi.single_eq_same]; norm_num
      · rw [Combinatorics.Grid.stdBasisVec_ne hrj, Pi.single_eq_of_ne hrj]; norm_num
    rw [← hcomb]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hn_le : n ≤ m := by
    simpa only [Module.finrank_fin_fun, Fintype.card_fin] using finrank_le_of_span_eq_top hQ_span
  rw [hcard, le_antisymm hm_le hn_le]

private lemma exists_linIndepSymm_maximal_subset {n : ℕ} {U : Finset (Fin n → ℤ)}
    (hUne : U.Nonempty) (hSymm : ∀ u ∈ U, -u ∈ U) :
    ∃ T ⊆ U, T.Nonempty ∧ (∀ t ∈ T, -t ∈ T) ∧ AddSubgroup.IsLinIndepSymm (T : Set (Fin n → ℤ)) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ u ∈ U, k • u ∈ AddSubgroup.closure (T : Set (Fin n → ℤ)) := by
  classical
  have hpair_ok : ∀ w ∈ U, ({w, -w} : Finset (Fin n → ℤ)) ⊆ U ∧
      ∀ x ∈ ({w, -w} : Finset (Fin n → ℤ)), -x ∈ ({w, -w} : Finset (Fin n → ℤ)) := fun w hw ↦
    ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hw) (fun h ↦ Finset.mem_singleton.mp h ▸
        hSymm w hw),
     fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (fun h ↦ by rw [Finset.mem_singleton.mp h, neg_neg]; exact Finset.mem_insert_self _ _)⟩
  let cands : Finset (Finset (Fin n → ℤ)) := U.powerset.filter fun T ↦
    (∀ t ∈ T, -t ∈ T) ∧ AddSubgroup.IsLinIndepSymm (T : Set (Fin n → ℤ))
  have hEmpty : ∅ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset U, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  obtain ⟨T, hTcands, hTmax⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hEmpty⟩
  rcases Finset.mem_filter.mp hTcands with ⟨hTpow, hTsymm, hTind⟩
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTpow
  have hTne : T.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    have hT0 : ({u, -u} : Finset (Fin n → ℤ)) ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hpair_ok u hu).1, (hpair_ok u hu).2, by simp⟩
    exact Finset.card_pos.mp (lt_of_lt_of_le
      (Finset.card_pos.mpr ⟨u, Finset.mem_insert_self u {-u}⟩) (hTmax _ hT0))
  have hv_ex : ∀ v ∈ U \ T,
      ∃ k : ℕ, 0 < k ∧ k • v ∈ AddSubgroup.closure (T : Set (Fin n → ℤ)) := by
    intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvT⟩
    let T' : Finset (Fin n → ℤ) := T ∪ {v, -v}
    have hcard_lt : T.card < T'.card := Finset.card_lt_card ⟨Finset.subset_union_left,
      fun hsub ↦ hvT (hsub (Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self v {-v}))))⟩
    refine AddSubgroup.exists_pos_nsmul_mem_closure_of_not_isLinIndepSymm_insert
      hTsymm hTind hvT fun hind ↦ not_le_of_gt hcard_lt (hTmax T' (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hTU (hpair_ok v hvU).1),
         fun x hx ↦ (Finset.mem_union.mp hx).elim
           (fun h ↦ Finset.mem_union.mpr (Or.inl (hTsymm x h)))
           (fun h ↦ Finset.mem_union.mpr (Or.inr ((hpair_ok v hvU).2 x h))),
         by simpa only [T', Finset.coe_union, Finset.coe_insert, Finset.coe_singleton] using hind⟩))
  let kv : (Fin n → ℤ) → ℕ := fun v ↦ if hv : v ∈ U \ T then Classical.choose (hv_ex v hv) else 1
  let k : ℕ := ∏ v ∈ U \ T, kv v
  refine ⟨T, hTU, hTne, hTsymm, hTind, k, Finset.prod_pos fun v _ ↦ by
    by_cases hv : v ∈ U \ T
    · simp only [kv, dite_eq_left hv]; exact (Classical.choose_spec (hv_ex v hv)).1
    · simp only [kv, dite_eq_right hv]; omega, fun u huU ↦ ?_⟩
  by_cases huT : u ∈ T
  · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure huT) k
  · have hu_diff : u ∈ U \ T := Finset.mem_sdiff.mpr ⟨huU, huT⟩
    rcases Finset.dvd_prod_of_mem kv hu_diff with ⟨q, hq⟩; have hq' : k = kv u * q := hq
    have hspec : kv u • u ∈ AddSubgroup.closure (T : Set (Fin n → ℤ)) := by
      simpa only [kv, dite_eq_left hu_diff] using (Classical.choose_spec (hv_ex u hu_diff)).2
    rw [hq', mul_nsmul]; exact AddSubgroup.nsmul_mem _ hspec q

private lemma exists_linIndepSymm_partition_aux {n : ℕ} :
    ∀ N : ℕ, ∀ U : Finset (Fin n → ℤ), U.card ≤ N → U.Nonempty → (∀ u ∈ U, -u ∈ U) →
      ∃ m : ℕ, ∃ P : Fin (m + 1) → Finset (Fin n → ℤ),
        (∀ i, ∀ s ∈ P i, -s ∈ P i) ∧ (∀ i, (P i).Nonempty) ∧
        (∀ i, AddSubgroup.IsLinIndepSymm (P i : Set (Fin n → ℤ))) ∧
        (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = U ∧
        (∃ k0 : ℕ, 0 < k0 ∧ ∀ u ∈ U, k0 • u ∈ AddSubgroup.closure (P 0 : Set (Fin n → ℤ))) ∧
        ∀ i : Fin m, ∃ k : ℕ, 0 < k ∧
          ∀ s ∈ P i.succ, k • s ∈ AddSubgroup.closure (P i.castSucc : Set (Fin n → ℤ)) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro U hUcard hUne hSymm
    obtain ⟨T, hTU, hTne, hTsymm, hTind, k0, hk0_pos, hk0_mem⟩ :=
      exists_linIndepSymm_maximal_subset hUne hSymm
    let U' : Finset (Fin n → ℤ) := U \ T
    by_cases hU'ne : U'.Nonempty
    · obtain ⟨m', P', hP'symm, hP'ne, hP'ind, hP'disj, hP'union, _, hP'step⟩ :=
        ih U'.card (lt_of_lt_of_le (Finset.card_lt_card (Finset.sdiff_ssubset hTU hTne)) hUcard)
          U' le_rfl hU'ne fun u hu ↦ Finset.mem_sdiff.mpr ⟨hSymm u (Finset.mem_sdiff.mp hu).1,
            fun hnu ↦ (Finset.mem_sdiff.mp hu).2 (neg_neg u ▸ hTsymm (-u) hnu)⟩
      have hP'_sub : ∀ j', P' j' ⊆ U' := fun j' x hx ↦
        hP'union ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hx⟩
      let P : Fin (m' + 2) → Finset (Fin n → ℤ) := Fin.cases T P'
      refine ⟨m' + 1, P, Fin.cases hTsymm hP'symm, Fin.cases hTne hP'ne,
        Fin.cases hTind hP'ind, ?_, ?_,
        ⟨k0, hk0_pos, by simpa only [P, Fin.cases_zero] using hk0_mem⟩, ?_⟩
      · intro i j hij; induction i using Fin.cases with
        | zero => induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            simp only [P, Fin.cases_zero, Fin.cases_succ, Finset.disjoint_left]
            exact fun x hxT hxP' ↦ (Finset.mem_sdiff.mp (hP'_sub j' hxP')).2 hxT
        | succ i' => induction j using Fin.cases with
          | zero =>
            simp only [P, Fin.cases_succ, Fin.cases_zero, Finset.disjoint_right]
            exact fun x hxT hxP' ↦ (Finset.mem_sdiff.mp (hP'_sub i' hxP')).2 hxT
          | succ j' =>
            simp only [P, Fin.cases_succ]; exact hP'disj fun heq ↦ hij (congr_arg Fin.succ heq)
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
        · rintro ⟨i, hx⟩; induction i using Fin.cases with
          | zero => exact hTU hx
          | succ i' =>
            simp only [P, Fin.cases_succ] at hx; exact Finset.sdiff_subset (hP'_sub i' hx)
        · intro hxU; by_cases hxT : x ∈ T
          · exact ⟨0, hxT⟩
          · have hxU' : x ∈ U' := Finset.mem_sdiff.mpr ⟨hxU, hxT⟩
            rw [← hP'union] at hxU'; obtain ⟨i', _, hi'⟩ := Finset.mem_biUnion.mp hxU'
            exact ⟨i'.succ, by simpa only [P, Fin.cases_succ] using hi'⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_)
        · refine ⟨k0, hk0_pos, fun s hs ↦ ?_⟩; simp only [P, Fin.cases_succ] at hs ⊢
          exact hk0_mem s (Finset.sdiff_subset (hP'_sub 0 hs))
        · obtain ⟨k, hk_pos, hk_mem⟩ := hP'step i'
          exact ⟨k, hk_pos, fun s hs ↦ by simpa [P] using hk_mem s (by simpa [P] using hs)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU'ne
      have hTeq : T = U := Finset.Subset.antisymm hTU (Finset.sdiff_eq_empty_iff_subset.mp hU'ne)
      refine ⟨0, fun _ ↦ T, fun _ ↦ hTsymm, fun _ ↦ hTne, fun _ ↦ hTind,
        fun i j hij ↦ absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij,
        by simp [hTeq], ⟨k0, hk0_pos, hk0_mem⟩, fun i ↦ Fin.elim0 i⟩

/-- **Linearly Independent Basis Partition**: for $n \ge 1$, every finite symmetric $0$-free
generating set $S \subseteq \mathbb{Z}^n$ partitions into nonempty symmetric linearly independent
finsets $S_0, \ldots, S_m$ such that $|S_0| = 2n$ and each $S_{i+1}$ admits a positive integer
dilation into $\langle S_i \rangle$. -/
theorem exists_linIndepSymm_partition {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hGen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    ∃ m : ℕ, ∃ S_part : Fin (m + 1) → Finset (Fin n → ℤ),
      (∀ i, ∀ s ∈ S_part i, -s ∈ S_part i) ∧ (∀ i, (S_part i).Nonempty) ∧
      (∀ i, AddSubgroup.IsLinIndepSymm (S_part i : Set (Fin n → ℤ))) ∧
      (Pairwise fun i j ↦ Disjoint (S_part i) (S_part j)) ∧ Finset.univ.biUnion S_part = S ∧
      (S_part 0).card = 2 * n ∧ ∀ i : Fin m, ∃ k : ℕ, 0 < k ∧
        ∀ s ∈ S_part i.succ,
          k • s ∈ AddSubgroup.closure (S_part i.castSucc : Set (Fin n → ℤ)) := by
  have hSne : S.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.coe_empty, AddSubgroup.closure_empty] at hGen
    have hmem : Combinatorics.Grid.stdBasisVec n ⟨0, hn⟩ ∈ (⊥ : AddSubgroup (Fin n → ℤ)) := by
      rw [hGen]; trivial
    exact Combinatorics.Grid.stdBasisVec_ne_zero ⟨0, hn⟩ hmem
  obtain ⟨m, P, hPsymm, hPne, hPind, hPdisj, hPunion, ⟨k0, hk0_pos, hk0_mem⟩, hPstep⟩ :=
    exists_linIndepSymm_partition_aux S.card S le_rfl hSne hSymm
  have hS0_0 : (0 : Fin n → ℤ) ∉ P 0 := fun h0P ↦
    h0 (hPunion ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, h0P⟩)
  have hAll : ∀ x : Fin n → ℤ, k0 • x ∈ AddSubgroup.closure (P 0 : Set (Fin n → ℤ)) := by
    let H : AddSubgroup (Fin n → ℤ) :=
      { carrier := {x | k0 • x ∈ AddSubgroup.closure (P 0 : Set (Fin n → ℤ))}, zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change k0 • (a + b) ∈ AddSubgroup.closure (P 0 : Set (Fin n → ℤ))
          rw [smul_add]; exact AddSubgroup.add_mem _ ha hb
        neg_mem' := fun {a} ha ↦ by
          change k0 • (-a) ∈ AddSubgroup.closure (P 0 : Set (Fin n → ℤ))
          rw [smul_neg]; exact AddSubgroup.neg_mem _ ha }
    have htop : H = ⊤ :=
      eq_top_iff.mpr (hGen ▸ (AddSubgroup.closure_le H).mpr fun s hs ↦ hk0_mem s hs)
    intro x; have hmem : x ∈ H := htop ▸ trivial; exact hmem
  exact ⟨m, P, hPsymm, hPne, hPind, hPdisj, hPunion,
    card_eq_two_mul_of_nsmul_stdBasisVec_mem_closure (hPsymm 0) hS0_0 (hPind 0) hk0_pos
      fun j ↦ hAll (Combinatorics.Grid.stdBasisVec n j), hPstep⟩

end LinIndepPartition

section SchreierPathDistance

private lemma intAxisPoint_one_eq_stdBasisVec (m : ℕ) (i : Fin m) :
    Combinatorics.Grid.intAxisPoint m i 1 = Combinatorics.Grid.stdBasisVec m i := by
  rw [Combinatorics.Grid.intAxisPoint_def, Combinatorics.Grid.stdBasisVec_def]

private lemma intL1Norm_stdBasisVec {m : ℕ} (i : Fin m) :
    Combinatorics.Grid.intL1Norm (Combinatorics.Grid.stdBasisVec m i) = 1 := by
  rw [← intAxisPoint_one_eq_stdBasisVec, Combinatorics.Grid.intL1Norm_intAxisPoint]; rfl

private lemma exists_l1_eq_one_of_mem_symmRange {m n : ℕ} {e : Fin m → (Fin n → ℤ)}
    {s : Fin n → ℤ} (hs : ∃ i : Fin m, s = e i ∨ s = -e i) :
    ∃ g : Fin m → ℤ, Combinatorics.Grid.intL1Norm g = 1 ∧ linIndepVecHom e g = s := by
  rcases hs with ⟨i, rfl | rfl⟩
  · exact ⟨Combinatorics.Grid.stdBasisVec m i, intL1Norm_stdBasisVec i,
      linIndepVecHom_stdBasisVec e i⟩
  · exact ⟨-Combinatorics.Grid.stdBasisVec m i,
      by rw [Combinatorics.Grid.intL1Norm_neg, intL1Norm_stdBasisVec],
      by rw [map_neg, linIndepVecHom_stdBasisVec]⟩

private lemma intL1Norm_eq_one_iff {m : ℕ} {g : Fin m → ℤ} :
    Combinatorics.Grid.intL1Norm g = 1 ↔
      ∃ i : Fin m, g = Combinatorics.Grid.stdBasisVec m i ∨
        g = -Combinatorics.Grid.stdBasisVec m i := by
  rw [← Combinatorics.Grid.intL1Dist_zero_left,
    ← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    ← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def,
    Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact ⟨i, Or.inl (by rw [zero_add, intAxisPoint_one_eq_stdBasisVec])⟩
    · exact ⟨i, Or.inr (by rw [zero_sub, neg_inj, intAxisPoint_one_eq_stdBasisVec])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, Finset.mem_univ i, by rw [intAxisPoint_one_eq_stdBasisVec, zero_add]⟩
    · exact Or.inr ⟨i, Finset.mem_univ i, by rw [intAxisPoint_one_eq_stdBasisVec, zero_sub]⟩

/-- Adjacency characterization for the Schreier graph generated by a linearly independent tuple
$e : \mathrm{Fin}\,m \to \mathbb{Z}^n$: $x$ is adjacent to
$\mathrm{freeShift}(\mathrm{linIndepVecHom}\,e\,g, x)$ if and only if $\|g\|_1 = 1$. -/
theorem schreierGraph_linIndep_adj_iff {A : Type*} {m n : ℕ} {e : Fin m → (Fin n → ℤ)}
    (he : Function.Injective (linIndepVecHom e))
    (x : addFreePart A (Fin n → ℤ)) (g : Fin m → ℤ) :
    (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Adj x
        (freeShift (linIndepVecHom e g) x) ↔ Combinatorics.Grid.intL1Norm g = 1 := by
  rw [schreierGraph_adj_iff]; constructor
  · rintro ⟨_, s, hs, h1 | h2⟩
    · obtain ⟨g', hg', rfl⟩ := exists_l1_eq_one_of_mem_symmRange hs
      rwa [he (freeShift_eq_iff_eq.mp h1).symm]
    · obtain ⟨g', hg', rfl⟩ := exists_l1_eq_one_of_mem_symmRange hs
      have hneg : linIndepVecHom e (-g') = linIndepVecHom e g := by
        rw [map_neg]; exact freeShift_eq_iff_eq.mp h2
      rw [← he hneg, Combinatorics.Grid.intL1Norm_neg, hg']
  · intro hg1; rcases intL1Norm_eq_one_iff.mp hg1 with ⟨i, rfl | rfl⟩
    · have hne : linIndepVecHom e (Combinatorics.Grid.stdBasisVec m i) ≠ 0 := fun h ↦
        Combinatorics.Grid.stdBasisVec_ne_zero i (he (h.trans (map_zero (linIndepVecHom e)).symm))
      exact ⟨fun hxy ↦ hne (eq_zero_of_freeShift_eq hxy.symm), e i, ⟨i, Or.inl rfl⟩,
        Or.inl (by rw [linIndepVecHom_stdBasisVec])⟩
    · have hne : linIndepVecHom e (-Combinatorics.Grid.stdBasisVec m i) ≠ 0 := fun h ↦
        neg_ne_zero.mpr (Combinatorics.Grid.stdBasisVec_ne_zero i)
          (he (h.trans (map_zero (linIndepVecHom e)).symm))
      exact ⟨fun hxy ↦ hne (eq_zero_of_freeShift_eq hxy.symm), e i, ⟨i, Or.inl rfl⟩,
        Or.inr (by rw [map_neg, linIndepVecHom_stdBasisVec])⟩

private lemma walk_linIndep_lower_bound {A : Type*} {m n : ℕ} {e : Fin m → (Fin n → ℤ)}
    (x₀ : addFreePart A (Fin n → ℤ)) {u y : addFreePart A (Fin n → ℤ)}
    (w : (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).Walk u y) :
    ∀ g₀ : Fin m → ℤ, u = freeShift (linIndepVecHom e g₀) x₀ → ∃ g₁ : Fin m → ℤ,
      y = freeShift (linIndepVecHom e g₁) x₀ ∧ Combinatorics.Grid.intL1Dist g₀ g₁ ≤ w.length := by
  induction w with
  | nil => intro g₀ rfl; exact ⟨g₀, rfl, by simp⟩
  | @cons u v y hadj p ih =>
    intro g₀ rfl
    have hstep_ex : ∃ step : Fin m → ℤ, Combinatorics.Grid.intL1Norm step = 1 ∧
        v = freeShift (linIndepVecHom e (g₀ + step)) x₀ := by
      rw [schreierGraph_adj_iff] at hadj; rcases hadj with ⟨_, s, hs, h1 | h2⟩
      · obtain ⟨g', hg', rfl⟩ := exists_l1_eq_one_of_mem_symmRange hs
        exact ⟨g', hg', by rw [← h1, map_add, add_comm, freeShift_add]⟩
      · obtain ⟨g', hg', rfl⟩ := exists_l1_eq_one_of_mem_symmRange hs
        exact ⟨-g', by rw [Combinatorics.Grid.intL1Norm_neg, hg'],
          by rw [← h2, map_add, map_neg, add_comm, freeShift_add]⟩
    rcases hstep_ex with ⟨step, hstep1, hv⟩
    obtain ⟨g₁, rfl, hlen⟩ := ih (g₀ + step) hv; refine ⟨g₁, rfl, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    have htri := Combinatorics.Grid.intL1Dist_triangle g₀ (g₀ + step) g₁
    have h1 : Combinatorics.Grid.intL1Dist g₀ (g₀ + step) = 1 := by
      rw [Combinatorics.Grid.intL1Dist_def, sub_add_cancel_left,
        Combinatorics.Grid.intL1Norm_neg, hstep1]
    omega

/-- Extended graph distance from $x$ to $\mathrm{freeShift}(\mathrm{linIndepVecHom}\,e\,g, x)$
in the Schreier graph of a linearly independent tuple $e$ equals $\|g\|_1$. -/
theorem schreierGraph_edist_linIndep_freeShift {A : Type*} {m n : ℕ}
    {e : Fin m → (Fin n → ℤ)} (he : Function.Injective (linIndepVecHom e))
    (x : addFreePart A (Fin n → ℤ)) (g : Fin m → ℤ) :
    (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x
        (freeShift (linIndepVecHom e g) x) = (Combinatorics.Grid.intL1Norm g : ℕ∞) := by
  let G := schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}
  let φ : SimpleGraph.intLatticeGraph m →g G :=
    { toFun := fun h ↦ freeShift (linIndepVecHom e h) x
      map_rel' := fun {a b} hab ↦ by
        have hcomp : freeShift (linIndepVecHom e b) x =
            freeShift (linIndepVecHom e (b - a)) (freeShift (linIndepVecHom e a) x) := by
          rw [map_sub, ← freeShift_add, sub_add_cancel]
        rw [hcomp, schreierGraph_linIndep_adj_iff he]
        rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
          Combinatorics.Grid.intL1Dist_comm, Combinatorics.Grid.intL1Dist_def] at hab
        exact hab }
  have hle : G.edist x (freeShift (linIndepVecHom e g) x) ≤
      (Combinatorics.Grid.intL1Norm g : ℕ∞) := by
    obtain ⟨w, hw⟩ := (SimpleGraph.connected_intLatticeGraph m).exists_walk_length_eq_dist 0 g
    have h0 : φ 0 = x := by
      change freeShift (linIndepVecHom e 0) x = x; rw [map_zero, freeShift_zero]
    have hg : φ g = freeShift (linIndepVecHom e g) x := rfl
    rw [← hg, ← h0]
    calc G.edist (φ 0) (φ g) ≤ ((w.map φ).length : ℕ∞) := (w.map φ).edist_le
      _ = (w.length : ℕ∞) := by simp
      _ = (Combinatorics.Grid.intL1Norm g : ℕ∞) := by
          rw [hw, SimpleGraph.intLatticeGraph_dist_eq_intL1Dist,
            Combinatorics.Grid.intL1Dist_zero_left]
  refine le_antisymm hle ?_
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  obtain ⟨g₁, hg₁, hdist⟩ := walk_linIndep_lower_bound x w 0 (by simp)
  have heq : g = g₁ := he (freeShift_eq_iff_eq.mp hg₁); subst heq
  rw [Combinatorics.Grid.intL1Dist_zero_left] at hdist; rw [← hw, Nat.cast_le]; exact hdist

/-- Extended graph distance in the Schreier graph of a linearly independent tuple $e$ is $\top$ if
and only if $y$ does not lie in the $\mathrm{linIndepVecHom}\,e$-orbit of $x$. -/
theorem schreierGraph_edist_linIndep_eq_top_iff {A : Type*} {m n : ℕ}
    {e : Fin m → (Fin n → ℤ)} (he : Function.Injective (linIndepVecHom e))
    (x y : addFreePart A (Fin n → ℤ)) :
    (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x y = ⊤ ↔
      ¬ ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y := by
  refine ⟨fun htop ⟨g, hg⟩ ↦ ?_, fun hno ↦ ?_⟩
  · rw [← hg, schreierGraph_edist_linIndep_freeShift he] at htop; exact ENat.natCast_ne_top _ htop
  · by_contra hne; obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    obtain ⟨g₁, hg₁, _⟩ := walk_linIndep_lower_bound x w 0 (by simp); exact hno ⟨g₁, hg₁.symm⟩

/-- Exact path-distance formula in the Schreier graph of a linearly independent tuple $e$:
$\mathrm{edist}(x, y)$ is $\|g\|_1$ when $y = \mathrm{freeShift}(\mathrm{linIndepVecHom}\,e\,g, x)$
and $\top$ when no such $g$ exists. -/
theorem schreierGraph_edist_linIndep {A : Type*} {m n : ℕ}
    {e : Fin m → (Fin n → ℤ)} (he : Function.Injective (linIndepVecHom e))
    (x y : addFreePart A (Fin n → ℤ)) :
    (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x y =
      ⨅ (g : Fin m → ℤ) (_ : freeShift (linIndepVecHom e g) x = y),
        (Combinatorics.Grid.intL1Norm g : ℕ∞) := by
  by_cases h : ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y
  · rcases h with ⟨g, rfl⟩; rw [schreierGraph_edist_linIndep_freeShift he]
    exact le_antisymm (le_iInf₂ fun g' hg' ↦ by rw [he (freeShift_eq_iff_eq.mp hg')])
      (iInf₂_le (f := fun g'
        (_ : freeShift (linIndepVecHom e g') x = freeShift (linIndepVecHom e g) x) ↦
          (Combinatorics.Grid.intL1Norm g' : ℕ∞)) g rfl)
  · rw [(schreierGraph_edist_linIndep_eq_top_iff he x y).mpr h, eq_comm, iInf₂_eq_top]
    exact fun g hg ↦ (h ⟨g, hg⟩).elim

/-- Finite upper bound characterization for path distance in the Schreier graph of a linearly
independent tuple $e$. -/
theorem schreierGraph_edist_linIndep_le_iff {A : Type*} {m n : ℕ}
    {e : Fin m → (Fin n → ℤ)} (he : Function.Injective (linIndepVecHom e))
    {x y : addFreePart A (Fin n → ℤ)} {k : ℕ} :
    (schreierGraph (A := A) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x y ≤ (k : ℕ∞) ↔
      ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y ∧
        Combinatorics.Grid.intL1Norm g ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨g, hg, hle⟩ ↦ ?_⟩
  · have hex : ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y := by
      by_contra hno; exact (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
        ((schreierGraph_edist_linIndep_eq_top_iff he x y).mpr hno)
    rcases hex with ⟨g, rfl⟩
    rw [schreierGraph_edist_linIndep_freeShift he, Nat.cast_le] at hle; exact ⟨g, rfl, hle⟩
  · rw [← hg, schreierGraph_edist_linIndep_freeShift he, Nat.cast_le]; exact hle

end SchreierPathDistance

section SubgroupClopenMarkers

variable {A : Type*} {m n : ℕ}

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is *$(\iota, d)$-$\ell_\infty$-separated* if no
$x \in M$ shifts back into $M$ by $\iota(g)$ for nonzero $g$ with $\|g\|_\infty < d$. -/
@[expose] def IsSubgroupLInfSeparated (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  ∀ x ∈ M, ∀ g : Fin m → ℤ, g ≠ 0 → intVecSupNorm g < d → freeShift (ι g) x ∉ M

/-- Definitional expansion of `Descriptive.IsSubgroupLInfSeparated`. -/
lemma isSubgroupLInfSeparated_def (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : IsSubgroupLInfSeparated ι d M =
      (∀ x ∈ M, ∀ g : Fin m → ℤ, g ≠ 0 → intVecSupNorm g < d → freeShift (ι g) x ∉ M) := rfl

/-- Characterization of `Descriptive.IsSubgroupLInfSeparated`. -/
@[simp, grind =] lemma isSubgroupLInfSeparated_iff {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} : IsSubgroupLInfSeparated ι d M ↔
      ∀ x ∈ M, ∀ g : Fin m → ℤ, g ≠ 0 → intVecSupNorm g < d → freeShift (ι g) x ∉ M := Iff.rfl

/-- Subset monotonicity of `Descriptive.IsSubgroupLInfSeparated`. -/
lemma IsSubgroupLInfSeparated.subset {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ}
    {M N : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupLInfSeparated ι d M) (hNM : N ⊆ M) :
    IsSubgroupLInfSeparated ι d N := fun x hx g hg0 hgd hgx ↦ hM x (hNM hx) g hg0 hgd (hNM hgx)

/-- Radius monotonicity of `Descriptive.IsSubgroupLInfSeparated`. -/
lemma IsSubgroupLInfSeparated.of_le {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d₁ d₂ : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupLInfSeparated ι d₂ M) (hd : d₁ ≤ d₂) :
    IsSubgroupLInfSeparated ι d₁ M := fun x hx g hg0 hgd ↦ hM x hx g hg0 (lt_of_lt_of_le hgd hd)

/-- Preimages under `Descriptive.freeShift` preserve `Descriptive.IsSubgroupLInfSeparated`. -/
lemma IsSubgroupLInfSeparated.preimage_freeShift {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupLInfSeparated ι d M) (v : Fin n → ℤ) :
    IsSubgroupLInfSeparated ι d (freeShift v ⁻¹' M) := fun x hx g hg0 hgd hgx ↦
  hM (freeShift v x) hx g hg0 hgd ((freeShift_comm (ι g) v x).symm ▸ hgx)

/-- The empty set is $(\iota, d)$-$\ell_\infty$-separated. -/
lemma isSubgroupLInfSeparated_empty (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (d : ℕ) :
    IsSubgroupLInfSeparated ι d (∅ : Set (addFreePart A (Fin n → ℤ))) := fun _ hx ↦ hx.elim

/-- Distinct-point characterization of `Descriptive.IsSubgroupLInfSeparated` for injective
$\iota$. -/
lemma isSubgroupLInfSeparated_iff_forall_ne {ι : (Fin m → ℤ) →+ (Fin n → ℤ)}
    (hι : Function.Injective ι) {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))} :
    IsSubgroupLInfSeparated ι d M ↔ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ g : Fin m → ℤ,
        freeShift (ι g) x = y → d ≤ intVecSupNorm g := by
  refine ⟨fun hsep x hx y hy hxy g hg ↦ ?_, fun h x hx g hg0 hgd hgx ↦ ?_⟩
  · by_contra hlt; have hg0 : g ≠ 0 := by
      rintro rfl; rw [map_zero, freeShift_zero] at hg; exact hxy hg
    exact hsep x hx g hg0 (Nat.lt_of_not_ge hlt) (hg ▸ hy)
  · have hne : x ≠ freeShift (ι g) x := fun heq ↦
      hg0 (hι ((eq_zero_of_freeShift_eq heq.symm).trans (map_zero ι).symm))
    have hge := h x hx (freeShift (ι g) x) hgx hne g rfl; omega

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is *$(\iota, d)$-$\ell_\infty$-covering* if every
point is shifted into $M$ by $\iota(g)$ for some $g$ with $\|g\|_\infty < d$. -/
@[expose] def IsSubgroupLInfCovering (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  ∀ x : addFreePart A (Fin n → ℤ), ∃ g : Fin m → ℤ, intVecSupNorm g < d ∧ freeShift (ι g) x ∈ M

/-- Definitional expansion of `Descriptive.IsSubgroupLInfCovering`. -/
lemma isSubgroupLInfCovering_def (ι : (Fin m → ℤ) →+ (Fin n → ℤ)) (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : IsSubgroupLInfCovering ι d M =
      (∀ x : addFreePart A (Fin n → ℤ),
        ∃ g : Fin m → ℤ, intVecSupNorm g < d ∧ freeShift (ι g) x ∈ M) := rfl

/-- Characterization of `Descriptive.IsSubgroupLInfCovering`. -/
@[simp, grind =] lemma isSubgroupLInfCovering_iff {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} : IsSubgroupLInfCovering ι d M ↔
      ∀ x : addFreePart A (Fin n → ℤ),
        ∃ g : Fin m → ℤ, intVecSupNorm g < d ∧ freeShift (ι g) x ∈ M := Iff.rfl

/-- Superset monotonicity of `Descriptive.IsSubgroupLInfCovering`. -/
lemma IsSubgroupLInfCovering.mono {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ}
    {M N : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupLInfCovering ι d M) (hMN : M ⊆ N) :
    IsSubgroupLInfCovering ι d N := fun x ↦ let ⟨g, hgd, hgx⟩ := hM x; ⟨g, hgd, hMN hgx⟩

/-- Radius monotonicity of `Descriptive.IsSubgroupLInfCovering`. -/
lemma IsSubgroupLInfCovering.of_le {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d₁ d₂ : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupLInfCovering ι d₁ M) (hd : d₁ ≤ d₂) :
    IsSubgroupLInfCovering ι d₂ M :=
  fun x ↦ let ⟨g, hgd, hgx⟩ := hM x; ⟨g, lt_of_lt_of_le hgd hd, hgx⟩

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is a *clopen $(\iota, d)$-$\ell_\infty$-marker* if
it is clopen, $(\iota, d)$-$\ell_\infty$-separated, and $(\iota, d)$-$\ell_\infty$-covering. -/
@[expose] def IsSubgroupClopenLInfMarker [TopologicalSpace A] (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  IsClopen M ∧ IsSubgroupLInfSeparated ι d M ∧ IsSubgroupLInfCovering ι d M

/-- Definitional expansion of `Descriptive.IsSubgroupClopenLInfMarker`. -/
lemma isSubgroupClopenLInfMarker_def [TopologicalSpace A] (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) : IsSubgroupClopenLInfMarker ι d M =
      (IsClopen M ∧ IsSubgroupLInfSeparated ι d M ∧ IsSubgroupLInfCovering ι d M) := rfl

/-- Characterization of `Descriptive.IsSubgroupClopenLInfMarker`. -/
@[simp, grind =] lemma isSubgroupClopenLInfMarker_iff [TopologicalSpace A]
    {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))} :
    IsSubgroupClopenLInfMarker ι d M ↔
      IsClopen M ∧ IsSubgroupLInfSeparated ι d M ∧ IsSubgroupLInfCovering ι d M := Iff.rfl

private lemma exists_clopen_subgroupBallMarker {m n : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (hι : Function.Injective ι) (B : Finset (Fin m → ℤ)) (hB0 : (0 : Fin m → ℤ) ∈ B)
    (hBsymm : ∀ g ∈ B, -g ∈ B) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ g ∈ B, g ≠ 0 → freeShift (ι g) x ∉ M) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∃ g ∈ B, freeShift (ι g) x ∈ M) := by
  classical
  let R : ℕ := B.sup (fun g ↦ intVecSupNorm (ι g)) + 1
  obtain ⟨U, hUclop, hUcov, hUsep⟩ := exists_clopen_separated_cover_bool_intVec n R (by omega)
  have hUsep_B : ∀ k, ∀ x ∈ U k, ∀ g ∈ B, g ≠ 0 → freeShift (ι g) x ∉ U k :=
    fun k x hx g hgB hg0 ↦ isOrbitSeparated_iff_forall_freeShift.mp (hUsep k) x hx (ι g)
      (fun h ↦ hg0 (hι (h.trans (map_zero ι).symm)))
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun v ↦ intVecSupNorm (ι v)) hgB))
  let stage : ℕ → Set (addFreePart Bool (Fin n → ℤ)) := Nat.rec ∅ fun k prev ↦
    prev ∪ (U k \ ⋃ g ∈ B.erase 0, freeShift (ι g) ⁻¹' prev)
  have hstage_clop : ∀ k, IsClopen (stage k) := fun k ↦ by
    induction k with
    | zero => exact isClopen_empty
    | succ k ih => exact ih.union ((hUclop k).diff ((Finset.finite_toSet _).isClopen_biUnion
        fun g _ ↦ ih.preimage (continuous_freeShift _)))
  have hstage_mono : ∀ {i j : ℕ}, i ≤ j → stage i ⊆ stage j := fun hij ↦ by
    induction hij with | refl => exact Subset.rfl | step _ ih => exact ih.trans subset_union_left
  have hstage_sep : ∀ k, ∀ x ∈ stage k, ∀ g ∈ B, g ≠ 0 → freeShift (ι g) x ∉ stage k := by
    intro k; induction k with
    | zero => intro _ hx; exact hx.elim
    | succ k ih =>
      intro x hx g hgB hg0 hgx
      have hgE : g ∈ B.erase 0 := Finset.mem_erase.mpr ⟨hg0, hgB⟩
      have hngE : -g ∈ B.erase 0 := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hg0, hBsymm g hgB⟩
      rcases hx with hx_prev | ⟨hxU, hx_excl⟩ <;> rcases hgx with hgx_prev | ⟨hgxU, hgx_excl⟩
      · exact ih x hx_prev g hgB hg0 hgx_prev
      · exact hgx_excl (mem_biUnion hngE (by
          change freeShift (ι (-g)) (freeShift (ι g) x) ∈ stage k
          rw [map_neg, ← freeShift_add, neg_add_cancel, freeShift_zero]; exact hx_prev))
      · exact hx_excl (mem_biUnion hgE hgx_prev)
      · exact hUsep_B k x hxU g hgB hg0 hgxU
  let M : Set (addFreePart Bool (Fin n → ℤ)) := ⋃ k : ℕ, stage k
  have hMopen : IsOpen M := isOpen_iUnion fun k ↦ (hstage_clop k).isOpen
  have hMsep : ∀ x ∈ M, ∀ g ∈ B, g ≠ 0 → freeShift (ι g) x ∉ M := fun x hx g hgB hg0 hgx ↦ by
    rcases mem_iUnion.mp hx with ⟨k₁, hk₁⟩; rcases mem_iUnion.mp hgx with ⟨k₂, hk₂⟩
    exact hstage_sep (max k₁ k₂) x (hstage_mono (le_max_left k₁ k₂) hk₁) g hgB hg0
      (hstage_mono (le_max_right k₁ k₂) hk₂)
  have hMcov : ∀ x : addFreePart Bool (Fin n → ℤ), ∃ g ∈ B, freeShift (ι g) x ∈ M := by
    intro x; rcases mem_iUnion.mp (hUcov.symm ▸ mem_univ x) with ⟨k, hxUk⟩
    rcases em (∃ g ∈ B.erase 0, freeShift (ι g) x ∈ stage k) with ⟨g, hgE, hgx⟩ | hno
    · exact ⟨g, Finset.mem_of_mem_erase hgE, mem_iUnion.mpr ⟨k, hgx⟩⟩
    · refine ⟨0, hB0, ?_⟩; rw [map_zero, freeShift_zero]
      exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨hxUk, fun hmem ↦ by
        rcases mem_iUnion₂.mp hmem with ⟨g, hgE, hgx⟩; exact hno ⟨g, hgE, hgx⟩⟩⟩
  refine ⟨M, ⟨?_, hMopen⟩, hMsep, hMcov⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hxM
  rcases hMcov x with ⟨g, hgB, hgxM⟩
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero, freeShift_zero] at hgxM; exact hxM hgxM
  exact ⟨freeShift (ι g) ⁻¹' M, fun y hy hyM ↦ hMsep y hyM g hgB hg0 hy,
    hMopen.preimage (continuous_freeShift _), hgxM⟩

/-- **Subgroup Clopen $\ell_\infty$ Marker Theorem**: for any injective homomorphism
$\iota : (\mathrm{Fin}\,m \to \mathbb{Z}) \to+ (\mathrm{Fin}\,n \to \mathbb{Z})$ and $d \ge 1$,
there exists a clopen $(\iota, d)$-$\ell_\infty$-marker in $F(2^{\mathbb{Z}^n})$. -/
theorem exists_clopen_subgroupLInfMarker {m n : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (hι : Function.Injective ι) {d : ℕ} (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen M ∧ IsSubgroupLInfSeparated ι d M ∧ IsSubgroupLInfCovering ι d M := by
  let B := supBallFinset m (d - 1)
  obtain ⟨M, hclop, hsep, hcov⟩ := exists_clopen_subgroupBallMarker ι hι B
    (mem_supBallFinset_iff.mpr (by simp))
    (fun g hg ↦ by rw [mem_supBallFinset_iff, intVecSupNorm_neg]; exact mem_supBallFinset_iff.mp hg)
  refine ⟨M, hclop, fun x hx g hg0 hgd ↦ hsep x hx g (mem_supBallFinset_iff.mpr (by omega)) hg0,
    fun x ↦ ?_⟩
  obtain ⟨g, hgB, hgx⟩ := hcov x
  have hnorm : intVecSupNorm g ≤ d - 1 := mem_supBallFinset_iff.mp hgB
  exact ⟨g, by omega, hgx⟩

/-- Any clopen $(\iota, d)$-$\ell_\infty$-marker ($d \ge 1$) induces a finite pairwise-disjoint
clopen $(\iota, d)$-$\ell_\infty$-separated partition of every clopen
$X \subseteq F(A^{\mathbb{Z}^n})$. -/
theorem exists_clopen_subgroupLInfPartition {m n : ℕ} [TopologicalSpace A]
    {ι : (Fin m → ℤ) →+ (Fin n → ℤ)} {d : ℕ} (hd : 1 ≤ d)
    {M X : Set (addFreePart A (Fin n → ℤ))} (hM : IsSubgroupClopenLInfMarker ι d M)
    (hX : IsClopen X) :
    ∃ H : ℕ, ∃ P : Fin H → Set (addFreePart A (Fin n → ℤ)),
      (∀ h, IsClopen (P h)) ∧ (∀ h, P h ⊆ X) ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (P h₁) (P h₂)) ∧ (⋃ h : Fin H, P h) = X ∧
      ∀ h, IsSubgroupLInfSeparated ι d (P h) := by
  classical
  let B := supBallFinset m (d - 1); let e := B.equivFin.symm
  let cover : Fin B.card → Set (addFreePart A (Fin n → ℤ)) := fun h ↦
    (freeShift (ι (e h).val) ⁻¹' M) ∩ X
  let P : Fin B.card → Set (addFreePart A (Fin n → ℤ)) := fun h ↦
    cover h \ ⋃ j ∈ Finset.Iio h, cover j
  have hcover_cl : ∀ h, IsClopen (cover h) := fun h ↦
    (hM.1.preimage (continuous_freeShift _)).inter hX
  refine ⟨B.card, P, fun h ↦ (hcover_cl h).diff
      ((Finset.finite_toSet _).isClopen_biUnion fun j _ ↦ hcover_cl j),
    fun h _ hx ↦ hx.1.2, ?_, ?_, fun h ↦ (hM.2.1.preimage_freeShift _).subset fun _ hx ↦ hx.1.1⟩
  · intro h₁ h₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂.2 (mem_biUnion (Finset.mem_Iio.mpr hlt) hx₁.1)
    · exact hx₁.2 (mem_biUnion (Finset.mem_Iio.mpr hgt) hx₂.1)
  · refine Subset.antisymm (iUnion_subset fun _ _ hx ↦ hx.1.2) fun x hxX ↦ ?_
    rcases hM.2.2 x with ⟨g, hgd, hgxM⟩
    have hgB : g ∈ B := mem_supBallFinset_iff.mpr (by omega)
    let h₀ : Fin B.card := e.symm ⟨g, hgB⟩
    have hx_h₀ : x ∈ cover h₀ := ⟨by
      have heh₀ : (e h₀).val = g := congr_arg Subtype.val (e.apply_symm_apply ⟨g, hgB⟩)
      simpa only [mem_preimage, heh₀] using hgxM, hxX⟩
    let idxSet : Finset (Fin B.card) := Finset.univ.filter fun h ↦ x ∈ cover h
    have hS : idxSet.Nonempty := ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_h₀⟩⟩
    let hmin := idxSet.min' hS
    refine mem_iUnion.mpr
      ⟨hmin, (Finset.mem_filter.mp (Finset.min'_mem idxSet hS)).2, fun hprev ↦ ?_⟩
    rcases mem_iUnion₂.mp hprev with ⟨j, hjlt, hxj⟩
    exact not_lt_of_ge (Finset.min'_le idxSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
      (Finset.mem_Iio.mp hjlt)

private lemma exists_clopen_pathMarker_of_hom {m n d : ℕ} (hd : 1 ≤ d)
    {e : Fin m → (Fin n → ℤ)} (he_inj : Function.Injective (linIndepVecHom e)) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < (schreierGraph (A := Bool)
        {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∃ y ∈ M,
        (schreierGraph (A := Bool) {s | ∃ i : Fin m, s = e i ∨ s = -e i}).edist x y ≤ d) := by
  let B := Combinatorics.Grid.intL1Ball (0 : Fin m → ℤ) (d - 1 + 1)
  obtain ⟨M, hclop, hsep, hcov⟩ := exists_clopen_subgroupBallMarker (linIndepVecHom e) he_inj B
    (Combinatorics.Grid.self_mem_intL1Ball 0 (d - 1 + 1)) fun g hg ↦ by
      rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left,
        Combinatorics.Grid.intL1Norm_neg]
      rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left] at hg; exact hg
  refine ⟨M, hclop, fun x hx y hy hxy ↦ ?_, fun x ↦ ?_⟩
  · by_cases horb : ∃ g : Fin m → ℤ, freeShift (linIndepVecHom e g) x = y
    · rcases horb with ⟨g, rfl⟩; rw [schreierGraph_edist_linIndep_freeShift he_inj, Nat.cast_lt]
      have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero, freeShift_zero] at hxy; exact hxy rfl
      by_contra hle; exact hsep x hx g (Combinatorics.Grid.mem_intL1Ball.mpr
        (by rw [Combinatorics.Grid.intL1Dist_zero_left, Nat.sub_add_cancel hd]
            exact Nat.le_of_not_lt hle)) hg0 hy
    · rw [(schreierGraph_edist_linIndep_eq_top_iff he_inj x y).mpr horb]
      exact ENat.natCast_lt_top d
  · obtain ⟨g, hgB, hgx⟩ := hcov x; refine ⟨freeShift (linIndepVecHom e g) x, hgx, ?_⟩
    rw [schreierGraph_edist_linIndep_freeShift he_inj, Nat.cast_le]
    rw [Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left,
      Nat.sub_add_cancel hd] at hgB; exact hgB

/-- **Subgroup Clopen Path-Distance Marker Theorem**: for any finite symmetric $0$-free linearly
independent set $S \subseteq \mathbb{Z}^n$ and $d \ge 1$, there exists a clopen set
$M \subseteq F(2^{\mathbb{Z}^n})$ with pairwise path distance $> d$ and covering radius $\le d$
in `Descriptive.schreierGraph` $S$. -/
theorem exists_clopen_pathMarker_of_linIndep {n d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin n → ℤ)} (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hInd : AddSubgroup.IsLinIndepSymm (S : Set (Fin n → ℤ))) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y →
        (d : ℕ∞) < (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ y ∈ M, (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edist x y ≤ d) := by
  obtain ⟨m, _, e, _, _, hS_iff, _, he_inj, _⟩ := exists_basis_of_isLinIndepSymm hSymm h0 hInd
  have hSeq : (S : Set (Fin n → ℤ)) = {s | ∃ i : Fin m, s = e i ∨ s = -e i} := by
    ext s; exact hS_iff s
  rw [hSeq]; exact exists_clopen_pathMarker_of_hom hd he_inj

/-- Specialization of `Descriptive.exists_clopen_pathMarker_of_linIndep` to
`Descriptive.stdSchreierGraph Bool n`. -/
theorem exists_clopen_pathMarker_std (n d : ℕ) (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < (stdSchreierGraph Bool n).edist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∃ y ∈ M, (stdSchreierGraph Bool n).edist x y ≤ d) := by
  have he_inj : Function.Injective (linIndepVecHom (Combinatorics.Grid.stdBasisVec n)) := by
    intro c₁ c₂ h; ext j; have hj := congr_fun h j
    simp only [linIndepVecHom_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rwa [Finset.sum_eq_single j
        (fun i _ hij ↦ by simp only [Combinatorics.Grid.stdBasisVec_ne hij.symm, mul_zero])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ j))),
      Finset.sum_eq_single j
        (fun i _ hij ↦ by simp only [Combinatorics.Grid.stdBasisVec_ne hij.symm, mul_zero])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ j))),
      Combinatorics.Grid.stdBasisVec_self, mul_one, mul_one] at hj
  have hGraph : schreierGraph (A := Bool) {s | ∃ i : Fin n,
        s = Combinatorics.Grid.stdBasisVec n i ∨ s = -Combinatorics.Grid.stdBasisVec n i} =
      stdSchreierGraph Bool n := by
    ext x y; rw [schreierGraph_adj_iff, stdSchreierGraph_adj_iff]; constructor
    · rintro ⟨_, s, ⟨i, rfl | rfl⟩, h1 | h2⟩
      · exact ⟨i, Or.inl h1⟩
      · exact ⟨i, Or.inr h2⟩
      · exact ⟨i, Or.inr h1⟩
      · exact ⟨i, Or.inl (by simpa only [neg_neg] using h2)⟩
    · rintro ⟨k, h1 | h2⟩
      · exact ⟨fun hxy ↦ Combinatorics.Grid.stdBasisVec_ne_zero k
            (eq_zero_of_freeShift_eq (hxy ▸ h1)),
          Combinatorics.Grid.stdBasisVec n k, ⟨k, Or.inl rfl⟩, Or.inl h1⟩
      · exact ⟨fun hxy ↦ Combinatorics.Grid.stdBasisVec_ne_zero k
            (neg_eq_zero.mp (eq_zero_of_freeShift_eq (hxy ▸ h2))),
          Combinatorics.Grid.stdBasisVec n k, ⟨k, Or.inl rfl⟩, Or.inr h2⟩
  obtain ⟨M, hclop, hsep, hcov⟩ := exists_clopen_pathMarker_of_hom hd he_inj
  rw [hGraph] at hsep hcov; exact ⟨M, hclop, hsep, hcov⟩

end SubgroupClopenMarkers

section Witnesses

/-- Non-vacuity witness: $\{\pm (2, 0), \pm (0, 3)\} \subseteq \mathbb{Z}^2$ is a symmetric
$0$-free linearly independent generating set of cardinality $4$. -/
theorem isLinIndepSymm_two_three_witness :
    let v₁ : Fin 2 → ℤ := ![2, 0]
    let v₂ : Fin 2 → ℤ := ![0, 3]
    let S : Finset (Fin 2 → ℤ) := {v₁, -v₁, v₂, -v₂}
    (∀ s ∈ S, -s ∈ S) ∧ (0 : Fin 2 → ℤ) ∉ S ∧
      AddSubgroup.IsLinIndepSymm (S : Set (Fin 2 → ℤ)) ∧ S.card = 4 := by
  intro v₁ v₂ S
  refine ⟨fun s hs ↦ ?_, by decide, fun s hs ↦ ?_, by decide⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  · rw [Finset.mem_coe] at hs
    let coordZero (j : Fin 2) : AddSubgroup (Fin 2 → ℤ) :=
      { carrier := {y | y j = 0}, zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by change (a + b) j = 0; rw [Pi.add_apply, ha, hb, add_zero]
        neg_mem' := fun {a} ha ↦ by change (-a) j = 0; rw [Pi.neg_apply, ha, neg_zero] }
    have hkill : ∀ (j k : Fin 2) (u s0 : Fin 2 → ℤ), j ≠ k → u j = 0 → (s0 = u ∨ s0 = -u) →
        (∀ y ∈ (S : Set (Fin 2 → ℤ)) \ {u, -u}, y k = 0) →
        AddSubgroup.zmultiples s0 ⊓
          AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) \ {s0, -s0}) = ⊥ := by
      intro j k u s0 hjk huj hs0 hyk
      have hpair : ({s0, -s0} : Set (Fin 2 → ℤ)) = {u, -u} := by
        rcases hs0 with rfl | rfl
        · rfl
        · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg, or_comm]
      rw [eq_bot_iff]; intro x hx; rcases AddSubgroup.mem_inf.mp hx with ⟨hxz, hxcl⟩
      have hx_j : x ∈ coordZero j := ((AddSubgroup.zmultiples_le).mpr <| by
        rcases hs0 with rfl | rfl
        · exact huj
        · change (-u) j = 0; rw [Pi.neg_apply, huj, neg_zero]) hxz
      have hx_k : x ∈ coordZero k :=
        ((AddSubgroup.closure_le (coordZero k)).mpr fun y hy ↦ hyk y (hpair ▸ hy)) hxcl
      ext r; fin_cases r <;> fin_cases j <;> fin_cases k <;> simp_all [coordZero]
    have hv1 : ∀ y ∈ (S : Set (Fin 2 → ℤ)) \ {v₁, -v₁}, y 0 = 0 := fun y ⟨hyS, hy_not⟩ ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd (Or.inl rfl) hy_not | exact absurd (Or.inr rfl) hy_not
    have hv2 : ∀ y ∈ (S : Set (Fin 2 → ℤ)) \ {v₂, -v₂}, y 1 = 0 := fun y ⟨hyS, hy_not⟩ ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd (Or.inl rfl) hy_not | exact absurd (Or.inr rfl) hy_not
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      first | exact hkill 1 0 v₁ _ (by decide) rfl (Or.inl rfl) hv1
            | exact hkill 1 0 v₁ _ (by decide) rfl (Or.inr rfl) hv1
            | exact hkill 0 1 v₂ _ (by decide) rfl (Or.inl rfl) hv2
            | exact hkill 0 1 v₂ _ (by decide) rfl (Or.inr rfl) hv2

/-- Sharpness witness: $\{\pm (1, 0), \pm (2, 0)\} \subseteq \mathbb{Z}^2$ is symmetric and
$0$-free, yet is NOT symmetrically linearly independent. -/
theorem not_isLinIndepSymm_one_two_witness :
    let u₁ : Fin 2 → ℤ := ![1, 0]
    let u₂ : Fin 2 → ℤ := ![2, 0]
    let S : Finset (Fin 2 → ℤ) := {u₁, -u₁, u₂, -u₂}
    ¬ AddSubgroup.IsLinIndepSymm (S : Set (Fin 2 → ℤ)) := by
  intro u₁ u₂ S hInd
  have hu1_mem : u₁ ∈ (S : Set (Fin 2 → ℤ)) \ {u₂, -u₂} :=
    ⟨by simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or], by decide⟩
  have hu2_eq : u₂ = (2 : ℤ) • u₁ := by decide
  have hmem_cl : u₂ ∈ AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) \ {u₂, -u₂}) := by
    have h2 : (2 : ℤ) • u₁ ∈ AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) \ {u₂, -u₂}) :=
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hu1_mem) 2
    rwa [← hu2_eq] at h2
  have hinf : u₂ ∈ AddSubgroup.zmultiples u₂ ⊓
      AddSubgroup.closure ((S : Set (Fin 2 → ℤ)) \ {u₂, -u₂}) :=
    AddSubgroup.mem_inf.mpr ⟨AddSubgroup.mem_zmultiples u₂, hmem_cl⟩
  have hu2_mem : u₂ ∈ (S : Set (Fin 2 → ℤ)) := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
  rw [hInd u₂ hu2_mem] at hinf; exact (by decide : u₂ ≠ 0) hinf

/-- Non-vacuity witness for `Descriptive.exists_linIndepSymm_partition`: the $6$-element
symmetric $0$-free generating set $\{\pm e_0, \pm e_1, \pm 2 e_0\}$ of $\mathbb{Z}^2$ yields a
multi-part partition ($m \ge 1$) with $|S_0| = 4$. -/
theorem exists_linIndepSymm_partition_two_nontrivial :
    let e₀ : Fin 2 → ℤ := ![1, 0]
    let e₁ : Fin 2 → ℤ := ![0, 1]
    let e₂ : Fin 2 → ℤ := ![2, 0]
    let S : Finset (Fin 2 → ℤ) := {e₀, -e₀, e₁, -e₁, e₂, -e₂}
    ∃ m : ℕ, 1 ≤ m ∧ ∃ S_part : Fin (m + 1) → Finset (Fin 2 → ℤ),
      (∀ i, (S_part i).Nonempty) ∧
      (∀ i, AddSubgroup.IsLinIndepSymm (S_part i : Set (Fin 2 → ℤ))) ∧
      Finset.univ.biUnion S_part = S ∧ (S_part 0).card = 4 := by
  intro e₀ e₁ e₂ S
  have hSymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hGen : AddSubgroup.closure (S : Set (Fin 2 → ℤ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext i; fin_cases i
      · change x 0 = (x 0 • e₀ + x 1 • e₁) 0; simp [e₀, e₁]
      · change x 1 = (x 0 • e₀ + x 1 • e₁) 1; simp [e₀, e₁]
    have he₀ : e₀ ∈ (S : Set (Fin 2 → ℤ)) := by
      simp only [S, Finset.mem_coe, Finset.mem_insert, true_or]
    have he₁ : e₁ ∈ (S : Set (Fin 2 → ℤ)) := by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
    rw [hx]; exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure he₀)
      (x 0)) (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure he₁) (x 1))
  obtain ⟨m, P, _, hPne, hPind, _, hPunion, hcard0, _⟩ :=
    exists_linIndepSymm_partition (n := 2) (by omega) hSymm (by decide) hGen
  have hm1 : 1 ≤ m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.eq_zero i]
    have hPcard : (Finset.univ.biUnion P).card = 4 := by
      rw [huniv, Finset.singleton_biUnion]; exact hcard0
    rw [hPunion, (by decide : S.card = 6)] at hPcard; omega
  exact ⟨m, hm1, P, hPne, hPind, hPunion, hcard0⟩

/-- Non-vacuity witness for `Descriptive.exists_clopen_pathMarker_of_linIndep` on
$F(2^{\mathbb{Z}^2})$ with $S = \{\pm (2, 0), \pm (0, 3)\}$ and $d = 2$. -/
theorem exists_clopen_pathMarker_two_three_witness :
    let v₁ : Fin 2 → ℤ := ![2, 0]
    let v₂ : Fin 2 → ℤ := ![0, 3]
    let S : Finset (Fin 2 → ℤ) := {v₁, -v₁, v₂, -v₂}
    ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)), IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y →
        (2 : ℕ∞) < (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).edist x y) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ),
        ∃ y ∈ M, (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).edist x y ≤ 2) := by
  intro v₁ v₂ S
  obtain ⟨hSymm, h0, hInd, _⟩ := isLinIndepSymm_two_three_witness
  obtain ⟨M, hclop, hsep, hcov⟩ :=
    exists_clopen_pathMarker_of_linIndep (d := 2) (by decide) hSymm h0 hInd
  have : Nontrivial (addFreePart Bool (Fin 2 → ℤ)) := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨y, hyM, _⟩ := hcov x₀
  have hv1_mem : v₁ ∈ (S : Set (Fin 2 → ℤ)) := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, true_or]
  have hadj : (schreierGraph (A := Bool) (S : Set (Fin 2 → ℤ))).Adj y (freeShift v₁ y) := by
    rw [schreierGraph_adj_iff]
    exact ⟨fun heq ↦ h0 (eq_zero_of_freeShift_eq heq.symm ▸ hv1_mem), v₁, hv1_mem, Or.inl rfl⟩
  have hnotM : freeShift v₁ y ∉ M := fun hmem ↦ by
    have hlt := hsep y hyM (freeShift v₁ y) hmem hadj.ne
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hlt; norm_num at hlt
  exact ⟨M, hclop, ⟨y, hyM⟩, ⟨freeShift v₁ y, hnotM⟩, hsep, hcov⟩

/-- Sharpness witness: $1 \le d$ in `Descriptive.exists_clopen_subgroupLInfMarker` is necessary
since no set is $(\iota, 0)$-$\ell_\infty$-covering. -/
theorem not_isSubgroupLInfCovering_zero {m n : ℕ} (ι : (Fin m → ℤ) →+ (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ))) : ¬ IsSubgroupLInfCovering ι 0 M := by
  intro hcov
  have : Nontrivial (addFreePart Bool (Fin n → ℤ)) := nontrivial_addFreePart_bool_intVec n
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin n → ℤ)))
  rcases hcov x with ⟨g, hg0, _⟩; exact Nat.not_lt_zero _ hg0

/-- Sharpness witness: `(0 : Fin n → ℤ) ∉ S` in `Descriptive.exists_basis_of_isLinIndepSymm`
is necessary since `{(0 : Fin 1 → ℤ)}` has odd cardinality $1$. -/
theorem exists_symm_isLinIndepSymm_zero_odd_card :
    let S : Finset (Fin 1 → ℤ) := {0}
    (∀ s ∈ S, -s ∈ S) ∧ AddSubgroup.IsLinIndepSymm (S : Set (Fin 1 → ℤ)) ∧ S.card = 1 := by
  intro S; refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, rfl⟩
  · simp only [S, Finset.mem_singleton] at hs ⊢; rw [hs, neg_zero]
  · rw [Finset.mem_coe, Finset.mem_singleton] at hs; subst hs; simp

end Witnesses

end Descriptive
