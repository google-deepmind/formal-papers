module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.TwoVariable
public import PaperLib.Analysis.RuijsenaarsMacdonald.MacdonaldAlgebra
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Eigenfunctions
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Macdonald Operator Dominance Triangularity, Separation, and Generic Eigenbasis

This module proves dominance upper-triangularity for the symmetric-restricted higher Macdonald
operators `RuijsenaarsMacdonald.macdonaldHigherSymmOp`, complex and generic eigenvalue separation,
the
existence and uniqueness of generic monic Macdonald polynomials over
$\mathrm{Frac}(\mathbb{Q}[X_0, X_1])$, and a concrete two-variable rational non-vacuity witness.

## Main declarations

* `RuijsenaarsMacdonald.macdonaldHigherSymmOp_msymmBasis_sub_mem_span`: in the monomial symmetric
  basis
  `TauCeti.msymmBasis (Fin n) K d`, `RuijsenaarsMacdonald.macdonaldHigherSymmOp n r d q t` is upper
  triangular
  for dominance order with exact diagonal eigenvalue
  `RuijsenaarsMacdonald.macdonaldHigherEigenvalue`.
* `RuijsenaarsMacdonald.macdonaldHigherEigenvalue_injOn_complex_youngDiagram`,
  `RuijsenaarsMacdonald.macdonaldHigherEigenvalue_injOn_complex`: over $\mathbb{C}$ with
  $0 < \lVert q \rVert < 1$ and $0 < \lVert t \rVert < 1$, the higher eigenvalues separate distinct
  partitions of `d` with at most `n` parts.
* `RuijsenaarsMacdonald.macdonaldHigherEigenvalue_one_injOn_fractionRing_youngDiagram`,
  `RuijsenaarsMacdonald.macdonaldHigherEigenvalue_one_injOn_fractionRing`: over
  $\mathrm{Frac}(\mathbb{Q}[X_0, X_1])$ with $q = X_0$ and $t = X_1$, the first eigenvalue
  already separates distinct partitions with at most `n` parts.
* `RuijsenaarsMacdonald.existsUnique_macdonaldPoly_fractionRing`: existence and uniqueness of
  generic monic
  Macdonald polynomials over $\mathrm{Frac}(\mathbb{Q}[X_0, X_1])$.
* `RuijsenaarsMacdonald.macdonaldHigherSymmOp_fin_two_witness_rat`: concrete rational witness at $n
  = 2$,
  $d = 2$, $(q, t) = (1/2, 1/3)$ exhibiting a nonzero lower-dominance off-diagonal term.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace RuijsenaarsMacdonald
open TauCeti

open MvPolynomial Finset

section TriangularityAndSeparation

private theorem card_Ioi_fin_aux (n : ℕ) (k : Fin n) :
    (Finset.Ioi k : Finset (Fin n)).card = n - 1 - (k : ℕ) := by
  have heq : (Finset.Ioi k : Finset (Fin n)) =
      (Finset.Ico ((k : ℕ) + 1) n).attach.map
        ⟨fun m ↦ ⟨m.val, (Finset.mem_Ico.mp m.property).2⟩,
          fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext l
    simp only [mem_Ioi, mem_map, mem_attach, true_and, Subtype.exists, mem_Ico]
    exact ⟨fun hl ↦ ⟨l.val, ⟨hl, l.isLt⟩, Fin.ext rfl⟩,
      fun ⟨m, hm, hm'⟩ ↦ by rw [← hm']; exact hm.1⟩
  rw [heq, card_map, card_attach, Nat.card_Ico]
  have hk := k.isLt; omega

private theorem prod_X_proj_eq_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset (Fin n × Fin n)) (proj : Fin n × Fin n → Fin n) :
    ∏ p ∈ s, (MvPolynomial.X (proj p) : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (∑ p ∈ s, Finsupp.single (proj p) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [prod_insert hp, sum_insert hp, ih, ← pow_one (X (proj p) : MvPolynomial (Fin n) R),
      X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private theorem clearedWeightR_expand_monomial {n : ℕ} {R : Type*} [CommRing R] (t : R)
    (I : Finset (Fin n)) :
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    let a : Fin n × Fin n → R := fun p ↦ if p.1 ∈ I ∧ p.2 ∉ I then t else 1
    let b : Fin n × Fin n → R := fun p ↦ if p.2 ∈ I ∧ p.1 ∉ I then -t else -1
    let η : Finset (Fin n × Fin n) → (Fin n →₀ ℕ) := fun T ↦
      ∑ p ∈ T, Finsupp.single p.1 1 + ∑ p ∈ S \ T, Finsupp.single p.2 1
    clearedWeightR n t I =
      ∑ T ∈ S.powerset,
        MvPolynomial.monomial (η T) ((∏ p ∈ T, a p) * (∏ p ∈ S \ T, b p)) := by
  intro S a b η
  have hprod : clearedWeightR n t I =
      ∏ p ∈ S, (C (a p) * X p.1 + C (b p) * X p.2) := by
    rw [clearedWeightR_eq_prod_pairs]
    refine prod_congr rfl fun p _ ↦ ?_
    dsimp only [a, b]
    by_cases hk : p.1 ∈ I <;> by_cases hl : p.2 ∈ I <;> simp [hk, hl] <;> ring
  rw [hprod, Finset.prod_add]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← map_prod, ← map_prod,
    prod_X_proj_eq_monomial T Prod.fst, prod_X_proj_eq_monomial (S \ T) Prod.snd]
  calc (C (∏ p ∈ T, a p) * monomial (∑ p ∈ T, Finsupp.single p.1 1) 1) *
        (C (∏ p ∈ S \ T, b p) * monomial (∑ p ∈ S \ T, Finsupp.single p.2 1) 1)
      = C ((∏ p ∈ T, a p) * (∏ p ∈ S \ T, b p)) *
          (monomial (∑ p ∈ T, Finsupp.single p.1 1) 1 *
            monomial (∑ p ∈ S \ T, Finsupp.single p.2 1) 1) := by rw [map_mul]; ring
    _ = monomial (η T) ((∏ p ∈ T, a p) * (∏ p ∈ S \ T, b p)) := by
        rw [monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]

private theorem eta_sum_lt_eq {n : ℕ} (T : Finset (Fin n × Fin n)) (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
        (∑ p ∈ T, Finsupp.single p.1 (1 : ℕ) +
          ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) \ T,
            Finsupp.single p.2 (1 : ℕ)) j) =
      (T.filter fun p ↦ (p.1 : ℕ) < m).card +
        (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) \ T).filter
          fun p ↦ (p.2 : ℕ) < m).card := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m
  have hsingle : ∀ (A : Finset (Fin n × Fin n)) (proj : Fin n × Fin n → Fin n),
      (∑ j ∈ J, (∑ p ∈ A, Finsupp.single (proj p) (1 : ℕ)) j) =
        (A.filter fun p ↦ (proj p : ℕ) < m).card := fun A proj ↦ by
    have hsum : ∀ j : Fin n, (∑ p ∈ A, Finsupp.single (proj p) (1 : ℕ)) j =
        ∑ p ∈ A, if proj p = j then (1 : ℕ) else 0 := fun j ↦ by
      rw [← FunLike.evalAddMonoidHom_apply, map_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp_rw [hsum]
    rw [Finset.sum_comm, Finset.card_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite_eq]; simp [J]
  have hadd : ∑ j ∈ J, (∑ p ∈ T, Finsupp.single p.1 (1 : ℕ) +
        ∑ p ∈ S \ T, Finsupp.single p.2 (1 : ℕ)) j =
      (∑ j ∈ J, (∑ p ∈ T, Finsupp.single p.1 (1 : ℕ)) j) +
        ∑ j ∈ J, (∑ p ∈ S \ T, Finsupp.single p.2 (1 : ℕ)) j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ rfl
  rw [hadd, hsingle T Prod.fst, hsingle (S \ T) Prod.snd]

private theorem sum_lt_staircase_eq {n : ℕ} (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ))) =
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ (p.1 : ℕ) < m).card := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  trans ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (Ioi j).card
  · exact sum_congr rfl fun j _ ↦ (card_Ioi_fin_aux n j).symm
  · rw [card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := univ.filter fun j : Fin n ↦ (j : ℕ) < m)
      (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)]
    refine sum_congr rfl fun j hj ↦ ?_
    have heq : (S.filter fun p ↦ (p.1 : ℕ) < m).filter (fun p ↦ p.1 = j) =
        (Ioi j).map ⟨fun l ↦ (j, l), fun a b h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨k, l⟩
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_Ioi, Prod.ext_iff, S]
      exact ⟨fun ⟨⟨hkl, _⟩, hk⟩ ↦ hk ▸ ⟨l, hkl, rfl, rfl⟩,
        fun ⟨l', hjl', hk, hl⟩ ↦ ⟨⟨hk ▸ hl ▸ hjl', hk ▸ (mem_filter.mp hj).2⟩, hk.symm⟩⟩
    rw [heq, card_map]

private theorem sum_filter_S_partition {n : ℕ}
    {T : Finset (Fin n × Fin n)}
    (hT : T ⊆ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) (m : ℕ) :
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    (T.filter fun p ↦ (p.1 : ℕ) < m).card + ((S \ T).filter fun p ↦ (p.1 : ℕ) < m).card =
      (S.filter fun p ↦ (p.1 : ℕ) < m).card := by
  intro S
  have hunion : T.filter (fun p ↦ (p.1 : ℕ) < m) ∪
      (S \ T).filter (fun p ↦ (p.1 : ℕ) < m) = S.filter (fun p ↦ (p.1 : ℕ) < m) := by
    ext p; simp only [mem_union, mem_filter, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨hT h1, h2⟩) (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ by
        by_cases hp : p ∈ T <;> [exact Or.inl ⟨hp, h2⟩; exact Or.inr ⟨⟨h1, hp⟩, h2⟩]⟩
  have hdisj : Disjoint (T.filter fun p ↦ (p.1 : ℕ) < m)
      ((S \ T).filter fun p ↦ (p.1 : ℕ) < m) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  rw [← card_union_of_disjoint hdisj, hunion]

private theorem eta_sum_lt_le_staircase {n : ℕ} (T : Finset (Fin n × Fin n))
    (hT : T ⊆ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
        (∑ p ∈ T, Finsupp.single p.1 (1 : ℕ) +
          ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) \ T,
            Finsupp.single p.2 (1 : ℕ)) j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ)) := by
  rw [eta_sum_lt_eq T m, sum_lt_staircase_eq m, ← sum_filter_S_partition hT m]
  refine Nat.add_le_add_left (card_le_card fun p hp ↦ ?_) _
  rw [mem_filter, mem_sdiff] at hp ⊢
  exact ⟨hp.1, lt_trans (mem_filter.mp hp.1.1).2 hp.2⟩

private theorem eq_S_of_eta_sum_lt_eq {n : ℕ} {T : Finset (Fin n × Fin n)}
    (hT : T ⊆ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
    (heq : ∀ m ≤ n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
        (∑ p ∈ T, Finsupp.single p.1 (1 : ℕ) +
          ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) \ T,
            Finsupp.single p.2 (1 : ℕ)) j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ))) :
    T = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
  refine subset_antisymm hT fun p hpS ↦ ?_
  by_contra hpT
  set m := (p.1 : ℕ) + 1
  have hsum_eq := heq m p.1.isLt
  rw [eta_sum_lt_eq T m, sum_lt_staircase_eq m, ← sum_filter_S_partition hT m] at hsum_eq
  have hp2 : (p.1 : ℕ) + 1 ≤ (p.2 : ℕ) := (mem_filter.mp hpS).2
  have h1 : ((Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2) \ T).filter
      (fun q ↦ (q.2 : ℕ) < m) ⊂
      ((Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2) \ T).filter
        (fun q ↦ (q.1 : ℕ) < m) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun q hq ↦ ?_, fun heq' ↦ ?_⟩
    · rw [mem_filter, mem_sdiff] at hq ⊢
      exact ⟨hq.1, lt_trans (mem_filter.mp hq.1.1).2 hq.2⟩
    · have hp_mem : p ∈ ((Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2) \ T).filter
          (fun q ↦ (q.1 : ℕ) < m) :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpS, hpT⟩, Nat.lt_succ_self _⟩
      have hlt2 := (mem_filter.mp (heq' ▸ hp_mem)).2
      omega
  have hcard_lt := card_lt_card h1
  omega

private theorem sum_lt_rowLen_le_of_perm {n d : ℕ} (μ : d.Partition) {γ : Fin n →₀ ℕ}
    (hdeg : γ.degree = d) (hpart : weightPartition γ hdeg = μ) (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), γ j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
        (_root_.YoungDiagram.ofPartition μ).rowLen j := by
  classical
  obtain ⟨e, he⟩ := exists_perm_mapDomain_eq_partWeight γ hdeg
  rw [hpart] at he
  let τ : Equiv.Perm (Fin n) :=
    (e.trans (Fintype.equivFin (Fin n))).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  have hγ_eq : ∀ j : Fin n, γ j = (_root_.YoungDiagram.ofPartition μ).rowLen (τ j) := fun j ↦ by
    have h := congrArg (fun f : Fin n →₀ ℕ ↦ f (e j)) he
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply, partWeight_apply] at h
    rw [h]; rfl
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m
  let K : Finset (Fin n) := J.map τ.toEmbedding
  have hsum_eq : ∑ j ∈ J, γ j = ∑ k ∈ K, (_root_.YoungDiagram.ofPartition μ).rowLen k := by
    simp_rw [hγ_eq]; rw [sum_map]; rfl
  rw [hsum_eq]
  let f := K.orderEmbOfFin rfl
  have hf_le : ∀ i : Fin K.card, (i : ℕ) ≤ (f i : ℕ) := by
    intro i; obtain ⟨m, hm⟩ := i
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm0 : m < K.card := Nat.lt_of_succ_lt hm
      have hlt : (f ⟨m, hm0⟩ : ℕ) < (f ⟨m + 1, hm⟩ : ℕ) :=
        f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hih := ih hm0; dsimp only at hih ⊢; omega
  have hJ_eq : J = (Finset.range (min m n)).attach.map
      ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le (mem_range.mp x.property) (min_le_right m n)⟩,
        fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [J, mem_filter, mem_univ, true_and, mem_map, mem_attach, mem_range,
      Subtype.exists, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨j.val, lt_min h j.isLt, rfl⟩,
      fun ⟨x, hx, hx'⟩ ↦ hx' ▸ (lt_min_iff.mp hx).1⟩
  have hJcard : K.card = min m n := by rw [card_map, hJ_eq, card_map, card_attach, card_range]
  have hsum_J : ∑ j ∈ J, (_root_.YoungDiagram.ofPartition μ).rowLen j =
      ∑ i : Fin K.card, (_root_.YoungDiagram.ofPartition μ).rowLen (i : ℕ) := by
    rw [hJ_eq, sum_map]
    change ∑ x ∈ (Finset.range (min m n)).attach,
        (_root_.YoungDiagram.ofPartition μ).rowLen x.val = _
    rw [sum_attach _ (fun x ↦ (_root_.YoungDiagram.ofPartition μ).rowLen x),
      ← Fin.sum_univ_eq_sum_range (fun x ↦ (_root_.YoungDiagram.ofPartition μ).rowLen x) (min m n)]
    exact (Equiv.sum_comp (Fin.castOrderIso hJcard).toEquiv
      (fun x ↦ (_root_.YoungDiagram.ofPartition μ).rowLen x)).symm
  have hsum_K : ∑ k ∈ K, (_root_.YoungDiagram.ofPartition μ).rowLen k =
      ∑ i : Fin K.card, (_root_.YoungDiagram.ofPartition μ).rowLen (f i) := by
    let e' : Fin K.card → K := fun i ↦ ⟨f i, Finset.orderEmbOfFin_mem K rfl i⟩
    have he_inj : Function.Injective e' := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
    have he_bij : Function.Bijective e' :=
      (Fintype.bijective_iff_injective_and_card e').mpr ⟨he_inj, by simp⟩
    rw [← Finset.sum_coe_sort K]
    exact (Fintype.sum_bijective e' he_bij _ _ fun _ ↦ rfl).symm
  rw [hsum_J, hsum_K]
  exact sum_le_sum fun i _ ↦ (_root_.YoungDiagram.ofPartition μ).rowLen_anti _ _ (hf_le i)

private theorem card_pairs_in_subset (n : ℕ) (I : Finset (Fin n)) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ p.1 ∈ I ∧ p.2 ∈ I).card =
      I.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 I]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · rw [mem_filter, mem_filter] at hp
    refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, card_pair hp.1.2.ne⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact hp.2.1; exact hp.2.2]
  · rw [mem_filter, mem_filter] at hp₁ hp₂
    have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ mem_insert_self _ _
    have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; exact hp₁.1.2.ne (h1.trans h2.symm)
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 : p₁.1 < p₁.2 := hp₁.1.2
      have hlt2 : p₂.1 < p₂.2 := hp₂.1.2
      rw [h1, h2] at hlt1
      exact hlt1.asymm hlt2
    · exfalso; exact hp₁.1.2.ne (h1.trans h2.symm)
  · rw [mem_powersetCard, card_eq_two] at hs
    obtain ⟨hsI, a, b, hab, rfl⟩ := hs
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩,
        hsI (mem_insert_self _ _), hsI (mem_insert_of_mem (mem_singleton_self _))⟩, rfl⟩
    · refine ⟨(b, a), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt⟩, ?_, ?_⟩,
        Finset.pair_comm _ _⟩
      · exact hsI (mem_insert_of_mem (mem_singleton_self _))
      · exact hsI (mem_insert_self _ _)

private theorem choose_two_add_card_cross {n : ℕ} (I : Finset (Fin n)) :
    I.card.choose 2 +
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ p.1 ∈ I ∧ p.2 ∉ I).card =
      ∑ k ∈ I, (n - 1 - (k : ℕ)) := by
  rw [← card_pairs_in_subset n I]
  have hpart : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter (fun p ↦ p.1 ∈ I) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I) ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        (fun p ↦ p.1 ∈ I ∧ p.2 ∉ I) := by
    ext p; simp only [mem_union, mem_filter]; tauto
  have hdisj : Disjoint
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ p.1 ∈ I ∧ p.2 ∈ I)
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ p.1 ∈ I ∧ p.2 ∉ I) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter (fun p ↦ p.1 ∈ I))
    (t := I) (f := Prod.fst) (fun p hp ↦ (mem_filter.mp hp).2)
  rw [← card_union_of_disjoint hdisj, ← hpart, hfib]
  refine sum_congr rfl fun k hk ↦ ?_
  have heq : ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
      (fun p ↦ p.1 ∈ I)).filter (fun p ↦ p.1 = k) =
      (Ioi k).map ⟨fun l ↦ (k, l), fun a b h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Ioi, Prod.ext_iff]
    exact ⟨fun ⟨⟨hab, _⟩, ha⟩ ↦ ha ▸ ⟨b, hab, rfl, rfl⟩,
      fun ⟨l, hkl, ha, hb⟩ ↦ ⟨⟨ha ▸ hb ▸ hkl, ha ▸ hk⟩, ha.symm⟩⟩
  rw [heq, card_map, card_Ioi_fin_aux]

private theorem coeff_macdonaldClearedHigherOp_msymm_betaWeight {n r d : ℕ} {K : Type*}
    [Field K] (q t : K) (μ ν : d.Partition) (hμ : μ.parts.card ≤ n) (hν : ν.parts.card ≤ n) :
    (¬ μ.Dominates ν →
      (macdonaldClearedHigherOp n r q t (MvPolynomial.msymm (Fin n) K μ)).coeff
        (betaWeight n (_root_.YoungDiagram.ofPartition ν)) = 0) ∧
    (macdonaldClearedHigherOp n r q t (MvPolynomial.msymm (Fin n) K μ)).coeff
        (betaWeight n (_root_.YoungDiagram.ofPartition μ)) =
      macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ) := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let η : Finset (Fin n × Fin n) → (Fin n →₀ ℕ) := fun T ↦
    ∑ p ∈ T, Finsupp.single p.1 (1 : ℕ) + ∑ p ∈ S \ T, Finsupp.single p.2 (1 : ℕ)
  have hmsymm_supp : ∀ γ ∈ (msymm (Fin n) K μ).support,
      ∃ hdeg : γ.degree = d, weightPartition γ hdeg = μ := by
    intro γ hγ
    have hcoeff := mem_support_iff.mp hγ
    have hdeg : γ.degree = d := by
      by_contra hne; exact hcoeff (coeff_msymm_eq_zero_of_degree_ne K μ hne)
    refine ⟨hdeg, ?_⟩
    rw [coeff_msymm K μ hdeg] at hcoeff
    by_contra hne; exact hcoeff (ite_eq_right hne)
  have hexpand : macdonaldClearedHigherOp n r q t (msymm (Fin n) K μ) =
      C (t ^ r.choose 2) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ T ∈ S.powerset,
        ∑ γ ∈ (msymm (Fin n) K μ).support,
          C ((∏ p ∈ T, (if p.1 ∈ I ∧ p.2 ∉ I then t else 1)) *
            (∏ p ∈ S \ T, (if p.2 ∈ I ∧ p.1 ∉ I then -t else -1)) *
            q ^ (∑ i ∈ I, γ i)) * monomial (γ + η T) 1 := by
    rw [macdonaldClearedHigherOp_apply]; congr 1
    refine sum_congr rfl fun I _ ↦ ?_
    rw [clearedWeightR_expand_monomial t I, sum_mul]
    refine sum_congr rfl fun T _ ↦ ?_
    conv_lhs => rhs; rw [(qShiftSubset q I (msymm (Fin n) K μ)).as_sum]
    have hsupp_eq : (qShiftSubset q I (msymm (Fin n) K μ)).support ⊆
        (msymm (Fin n) K μ).support := fun γ hγ ↦ by
      rw [mem_support_iff] at hγ ⊢; exact fun h0 ↦ hγ (by rw [coeff_qShiftSubset, h0, zero_mul])
    rw [Finset.sum_subset hsupp_eq (fun γ _ hnot ↦ by
      simp [notMem_support_iff.mp hnot]), mul_sum]
    refine sum_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hdeg, hpart⟩ := hmsymm_supp γ hγ
    have hcoeff1 : (msymm (Fin n) K μ).coeff γ = 1 := by
      rw [coeff_msymm K μ hdeg, ite_eq_left hpart]
    simp only [coeff_qShiftSubset, hcoeff1, one_mul, monomial_mul_monomial, C_mul_monomial,
      mul_one]
    rw [add_comm (η T) γ]
  have hlist : ∀ (m : ℕ) (l : List ℕ), (l.take m).sum = ∑ x ∈ Finset.range m, l.getD x 0 := by
    intro m l; induction m generalizing l with
    | zero => simp
    | succ k ih =>
      cases l with
      | nil => simp
      | cons a t =>
        rw [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', ih t]
        simp [add_comm]
  have hsum_eq_take : ∀ (ξ : d.Partition) (m : ℕ), m ≤ n →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
          (_root_.YoungDiagram.ofPartition ξ).rowLen j) =
        ((ξ.parts.sort (· ≥ ·)).take m).sum := by
    intro ξ m hmn
    have h1 : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m) =
        (Finset.range m).attach.map
          ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le (mem_range.mp x.property) hmn⟩,
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, mem_range,
        Subtype.exists, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨j.val, h, rfl⟩, fun ⟨x, hx, hx'⟩ ↦ hx' ▸ hx⟩
    rw [h1, sum_map]
    change ∑ x ∈ (Finset.range m).attach,
        (_root_.YoungDiagram.ofPartition ξ).rowLen x.val = _
    rw [sum_attach _ (fun x ↦ (_root_.YoungDiagram.ofPartition ξ).rowLen x),
      ← _root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts, hlist m]
    exact sum_congr rfl fun x _ ↦ (_root_.YoungDiagram.getD_rowLens _ _).symm
  refine ⟨?_, ?_⟩
  · intro hndom
    rw [hexpand, coeff_C_mul]
    simp_rw [coeff_sum]
    suffices h0 : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ T ∈ S.powerset,
        ∑ γ ∈ (msymm (Fin n) K μ).support,
          (C ((∏ p ∈ T, (if p.1 ∈ I ∧ p.2 ∉ I then t else 1)) *
              (∏ p ∈ S \ T, (if p.2 ∈ I ∧ p.1 ∉ I then -t else -1)) *
              q ^ (∑ i ∈ I, γ i)) *
            monomial (γ + η T) 1).coeff (betaWeight n (_root_.YoungDiagram.ofPartition ν)) = 0 by
      rw [h0, mul_zero]
    refine sum_eq_zero fun I _ ↦ sum_eq_zero fun T hT ↦ sum_eq_zero fun γ hγ ↦ ?_
    rw [C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
    rintro hγ_eq; exfalso; apply hndom
    rw [Nat.Partition.dominates_iff_forall_fin]
    intro m
    rcases le_or_gt (m : ℕ) n with hmn | hmn
    · obtain ⟨hdeg, hpart⟩ := hmsymm_supp γ hγ
      have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (γ + η T) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
            (_root_.YoungDiagram.ofPartition μ).betaNumber n j := by
        simp only [FunLike.coe_add, Pi.add_apply, sum_add_distrib,
          _root_.YoungDiagram.betaNumber_def]
        exact Nat.add_le_add (sum_lt_rowLen_le_of_perm μ hdeg hpart m)
          (eta_sum_lt_le_staircase T (mem_powerset.mp hT) m)
      rw [← hγ_eq] at hle
      simp_rw [betaWeight_apply, _root_.YoungDiagram.betaNumber_def, sum_add_distrib] at hle
      have hle' : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
            (_root_.YoungDiagram.ofPartition ν).rowLen j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
            (_root_.YoungDiagram.ofPartition μ).rowLen j := by omega
      rwa [hsum_eq_take ν m hmn, hsum_eq_take μ m hmn] at hle'
    · have hlen (ξ : d.Partition) (hξ : ξ.parts.card ≤ n) :
          (ξ.parts.sort (· ≥ ·)).length ≤ m :=
        ((Multiset.length_sort _).trans_le hξ).trans hmn.le
      rw [List.take_of_length_le (hlen ν hν), List.take_of_length_le (hlen μ hμ),
        Nat.Partition.sum_sort_parts, Nat.Partition.sum_sort_parts]
  · rw [hexpand, coeff_C_mul]
    simp_rw [coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
    let γ₀ : Fin n →₀ ℕ := rowLenWeight n (_root_.YoungDiagram.ofPartition μ)
    have hγ₀_mem : γ₀ ∈ (msymm (Fin n) K μ).support := by
      rw [mem_support_iff]
      have hdeg0 : γ₀.degree = d := by
        rw [Finsupp.degree_eq_sum]
        dsimp only [γ₀]
        simp_rw [rowLenWeight_apply]
        have huniv : (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) := by
          ext j; simp
        rw [huniv, hsum_eq_take μ n le_rfl,
          List.take_of_length_le ((Multiset.length_sort _).trans_le hμ),
          Nat.Partition.sum_sort_parts]
      have hpart0 : weightPartition γ₀ hdeg0 = μ := by
        have h1 := coeff_msymm_partWeight (σ := Fin n) K μ μ (by simpa using hμ)
        let e : Fin n ≃ Fin n :=
          (Fintype.equivFin (Fin n)).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
        have heq : Finsupp.mapDomain e.symm γ₀ = partWeight (Fin n) μ := by
          ext x
          rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
            Equiv.symm_symm, partWeight_apply]
          exact rowLenWeight_apply n (_root_.YoungDiagram.ofPartition μ) (e x)
        have hsym := msymm_isSymmetric (Fin n) K μ e.symm
        have hc : (msymm (Fin n) K μ).coeff γ₀ = 1 := by
          rw [← hsym, ← heq, coeff_rename_mapDomain _ e.symm.injective] at h1
          simpa only [ite_true] using h1
        rw [coeff_msymm K μ hdeg0] at hc
        by_contra hne; rw [ite_eq_right hne] at hc; exact zero_ne_one hc
      rw [coeff_msymm K μ hdeg0, ite_eq_left hpart0]; exact one_ne_zero
    have hterm_eq : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∀ T ∈ S.powerset, ∀ γ ∈ (msymm (Fin n) K μ).support,
        (betaWeight n (_root_.YoungDiagram.ofPartition μ) = γ + η T) ↔ (T = S ∧ γ = γ₀) := by
      intro I hI T hT γ hγ
      constructor
      · intro hadd
        obtain ⟨hdeg, hpart⟩ := hmsymm_supp γ hγ
        have hsum_add : ∀ m ≤ n,
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), γ j) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), η T j) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
                  (_root_.YoungDiagram.ofPartition μ).rowLen j) +
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ)) :=
          fun m _ ↦ by
            have ha : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (γ + η T) j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
                  (_root_.YoungDiagram.ofPartition μ).betaNumber n j := by
              rw [← hadd]; simp [betaWeight_apply]
            simpa only [FunLike.coe_add, Pi.add_apply, sum_add_distrib,
              _root_.YoungDiagram.betaNumber_def] using ha
        have heq1 : ∀ m ≤ n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), γ j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m),
              (_root_.YoungDiagram.ofPartition μ).rowLen j :=
          fun m hm ↦ by
            have hsum := hsum_add m hm
            have hle1 := sum_lt_rowLen_le_of_perm μ hdeg hpart m
            have hle2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), η T j) ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ)) :=
              eta_sum_lt_le_staircase T (mem_powerset.mp hT) m
            omega
        have heq2 : ∀ m ≤ n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), η T j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), (n - 1 - (j : ℕ)) :=
          fun m hm ↦ by
            have := hsum_add m hm; have := heq1 m hm; omega
        refine ⟨eq_S_of_eta_sum_lt_eq (mem_powerset.mp hT) heq2, ?_⟩
        ext j
        have h1 := heq1 (j : ℕ) (Nat.le_of_lt j.isLt)
        have h2 := heq1 ((j : ℕ) + 1) j.isLt
        have hsplit : ∀ f : Fin n → ℕ,
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (j : ℕ) + 1), f k) =
              f j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (j : ℕ)), f k :=
          fun f ↦ by
            rw [← Finset.add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ j, Nat.lt_succ_self (j : ℕ)⟩)]
            congr 1
            refine sum_congr ?_ fun _ _ ↦ rfl
            ext k
            simp only [mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
            omega
        rw [hsplit γ, hsplit (fun k : Fin n ↦ (_root_.YoungDiagram.ofPartition μ).rowLen k), h1]
          at h2
        rw [rowLenWeight_apply]; exact Nat.add_right_cancel h2
      · rintro ⟨rfl, rfl⟩
        symm
        ext j
        simp only [FunLike.coe_add, Pi.add_apply, γ₀, rowLenWeight_apply, betaWeight_apply,
          _root_.YoungDiagram.betaNumber_def]
        congr 1
        simp only [η, sdiff_self, Finset.bot_eq_empty, sum_empty, add_zero]
        have hsum_single : (∑ p ∈ S, Finsupp.single p.1 (1 : ℕ)) j =
            ∑ p ∈ S, if p.1 = j then (1 : ℕ) else 0 := by
          rw [← FunLike.evalAddMonoidHom_apply, map_sum]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
          exact if_congr eq_comm rfl rfl
        rw [hsum_single, ← Finset.card_filter]
        have hmap : S.filter (fun x ↦ x.1 = j) =
            (Ioi j).map ⟨fun l ↦ (j, l), fun a b h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_univ, true_and, mem_map, mem_Ioi, Prod.ext_iff, S]
          exact ⟨fun ⟨hab, ha⟩ ↦ ha ▸ ⟨b, hab, rfl, rfl⟩,
            fun ⟨l, hjl, ha, hb⟩ ↦ ⟨ha ▸ hb ▸ hjl, ha.symm⟩⟩
        rw [hmap, card_map, card_Ioi_fin_aux]
    have hS_mem : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    have hsum_simp : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ T ∈ S.powerset,
        ∑ γ ∈ (msymm (Fin n) K μ).support,
          (if betaWeight n (_root_.YoungDiagram.ofPartition μ) = γ + η T then
            (∏ p ∈ T, if p.1 ∈ I ∧ p.2 ∉ I then t else 1) *
              (∏ p ∈ S \ T, if p.2 ∈ I ∧ p.1 ∉ I then -t else -1) * q ^ ∑ i ∈ I, γ i
          else 0) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          t ^ (S.filter fun p ↦ p.1 ∈ I ∧ p.2 ∉ I).card * q ^ ∑ i ∈ I, γ₀ i := by
      refine sum_congr rfl fun I hI ↦ ?_
      rw [Finset.sum_eq_single S]
      · rw [Finset.sum_eq_single γ₀]
        · rw [ite_eq_left ((hterm_eq I hI S hS_mem γ₀ hγ₀_mem).mpr ⟨rfl, rfl⟩), sdiff_self,
            Finset.bot_eq_empty, prod_empty, mul_one]
          congr 1
          rw [← prod_filter_mul_prod_filter_not S (fun p ↦ p.1 ∈ I ∧ p.2 ∉ I)]
          have h1 : ∏ p ∈ S.filter (fun p ↦ p.1 ∈ I ∧ p.2 ∉ I),
              (if p.1 ∈ I ∧ p.2 ∉ I then t else 1) =
              t ^ (S.filter fun p ↦ p.1 ∈ I ∧ p.2 ∉ I).card := by
            rw [prod_congr rfl fun p hp ↦ ite_eq_left (mem_filter.mp hp).2, prod_const]
          have h2 : ∏ p ∈ S.filter (fun p ↦ ¬(p.1 ∈ I ∧ p.2 ∉ I)),
              (if p.1 ∈ I ∧ p.2 ∉ I then t else 1) = 1 :=
            prod_eq_one fun p hp ↦ ite_eq_right (mem_filter.mp hp).2
          rw [h1, h2, mul_one]
        · exact fun γ hγ hne ↦
            ite_eq_right (mt (hterm_eq I hI S hS_mem γ hγ).mp (by rintro ⟨_, rfl⟩; exact hne rfl))
        · exact fun hnot ↦ absurd hγ₀_mem hnot
      · exact fun T hT hTS ↦ sum_eq_zero fun γ hγ ↦
          ite_eq_right (mt (hterm_eq I hI T hT γ hγ).mp (by rintro ⟨rfl, _⟩; exact hTS rfl))
      · exact fun hnot ↦ absurd hS_mem hnot
    rw [hsum_simp, mul_sum, macdonaldHigherEigenvalue_def, esymm, eval_sum]
    refine sum_congr rfl fun I hI ↦ ?_
    rw [← mul_assoc, ← pow_add, ← (mem_powersetCard.mp hI).2, choose_two_add_card_cross I]
    simp only [map_prod, eval_X, prod_mul_distrib, prod_pow_eq_pow_sum, γ₀, rowLenWeight_apply]

section DominanceSection

open scoped TauCeti.DominanceOrder

private theorem rename_cast_diagramSchurPoly_mul_alternant
    {n N d : ℕ} (hN : N = n) {K : Type*} [CommRing K]
    (e : Fin n ≃ Fin N) (ν : d.Partition) (hν : ν.parts.card ≤ n) :
    rename e.symm (diagramSchurPoly N K (_root_.YoungDiagram.ofPartition ν)) *
        alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      alternant (Fin n) K
        (fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition ν).betaNumber n j) := by
  subst N
  rw [rename_diagramSchurPoly]
  exact diagramSchurPoly_mul_alternant (R := K) n (_root_.YoungDiagram.ofPartition ν)
    ((_root_.YoungDiagram.colLen_zero_ofPartition _).trans_le hν)

private theorem macdonaldHigherSymmOp_eq_sum_schur
    (n r d : ℕ) {K : Type*} [Field K] [CharZero K] (q t : K)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    macdonaldHigherSymmOp n r d q t (msymmBasis (Fin n) K d μ) =
      ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)},
        (macdonaldClearedHigherOp n r q t (msymm (Fin n) K μ.val)).coeff
            (betaWeight n (_root_.YoungDiagram.ofPartition ν.val)) •
          ⟨schurPoly (Fin n) K ν.val, schurPoly_mem_symmetricHomogeneousSubmodule ν.val⟩ := by
  have hvan_ne : vandermondeProd n K ≠ 0 := by
    rw [vandermondeProd_eq_alternant]
    exact alternant_ne_zero_of_injective (injective_staircase n)
  have hg_ant := antisymmetric_eq_sum_alternant
    (isHomogeneous_macdonaldClearedHigherOp (r := r) q t (isHomogeneous_msymm K μ.val))
    (rename_macdonaldClearedHigherOp_of_isSymmetric (r :=
        r) q t (msymm_isSymmetric (Fin n) K μ.val))
  apply Subtype.ext
  refine mul_right_cancel₀ hvan_ne ?_
  rw [macdonaldHigherSymmOp_mul_vandermondeProd, coe_msymmBasis]
  conv_lhs => rw [hg_ant]
  have hsum_eq : (∑ ν : {ν : d.Partition // ν.parts.card ≤ n},
      (macdonaldClearedHigherOp n r q t (msymm (Fin n) K μ.val)).coeff
          (betaWeight n (_root_.YoungDiagram.ofPartition ν.val)) •
        alternant (Fin n) K (fun j ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j)) =
      ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)},
        (macdonaldClearedHigherOp n r q t (msymm (Fin n) K μ.val)).coeff
            (betaWeight n (_root_.YoungDiagram.ofPartition ν.val)) •
          alternant (Fin n) K (fun j ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j) :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [Fintype.card_fin]) _ _
      fun _ ↦ rfl
  rw [hsum_eq]
  simp only [Submodule.coe_sum, SetLike.val_smul, sum_mul]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [smul_mul_assoc, vandermondeProd_eq_alternant, schurPoly_eq_rename]
  congr 1
  have hν : ν.val.parts.card ≤ n := by simpa [Fintype.card_fin] using ν.property
  exact (rename_cast_diagramSchurPoly_mul_alternant (Fintype.card_fin n)
    (Fintype.equivFin (Fin n)) (K := K) ν.val hν).symm

/-- **Dominance upper-triangularity with exact diagonal eigenvalue**: in the monomial symmetric
basis `msymmBasis (Fin n) K d`, the higher Macdonald operator `macdonaldHigherSymmOp n r d q t`
is upper triangular with respect to the dominance order (`ν < μ ↔ μ.Dominates ν ∧ μ ≠ ν`) with
exact diagonal eigenvalue `macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ.1)`. -/
theorem macdonaldHigherSymmOp_msymmBasis_sub_mem_span
    (n r d : ℕ) {K : Type*} [Field K] [CharZero K] (q t : K)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    macdonaldHigherSymmOp n r d q t (msymmBasis (Fin n) K d μ) -
        macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ.val) •
          msymmBasis (Fin n) K d μ ∈
      Submodule.span K (msymmBasis (Fin n) K d '' {ν | ν < μ}) := by
  classical
  have hμ_le : μ.val.parts.card ≤ n := by simpa [Fintype.card_fin] using μ.property
  let P := macdonaldHigherSymmOp n r d q t (msymmBasis (Fin n) K d μ)
  let dCoeff : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)} → K := fun ν ↦
    (macdonaldClearedHigherOp n r q t (msymm (Fin n) K μ.val)).coeff
      (betaWeight n (_root_.YoungDiagram.ofPartition ν.val))
  have hP_schur : P = ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)},
      dCoeff ν • ⟨schurPoly (Fin n) K ν.val, schurPoly_mem_symmetricHomogeneousSubmodule ν.val⟩ :=
    macdonaldHigherSymmOp_eq_sum_schur n r d q t μ
  have hd_zero : ∀ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)},
      ¬ μ.val.Dominates ν.val → dCoeff ν = 0 := fun ν hndom ↦
    (coeff_macdonaldClearedHigherOp_msymm_betaWeight q t μ.val ν.val hμ_le
      (by simpa [Fintype.card_fin] using ν.property)).1 hndom
  have hd_self : dCoeff μ =
      macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ.val) :=
    (coeff_macdonaldClearedHigherOp_msymm_betaWeight q t μ.val μ.val hμ_le hμ_le).2
  have hrepr : ∀ ξ : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)},
      (msymmBasis (Fin n) K d).repr P ξ =
        ∑ ν : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)},
          dCoeff ν * (kostkaNumber ν.val ξ.val : K) := fun ξ ↦ by
    rw [hP_schur, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul,
      msymmBasis_repr_schurPoly]
  have hrepr_zero : ∀ ξ, ¬ μ.val.Dominates ξ.val → (msymmBasis (Fin n) K d).repr P ξ = 0 :=
    fun ξ hndom ↦ by
      rw [hrepr ξ]; refine sum_eq_zero fun ν _ ↦ ?_
      by_cases hμν : μ.val.Dominates ν.val
      · rw [kostkaNumber_eq_zero_of_not_dominates (fun h ↦ hndom (hμν.trans h)), Nat.cast_zero,
          mul_zero]
      · rw [hd_zero ν hμν, zero_mul]
  have hrepr_self : (msymmBasis (Fin n) K d).repr P μ =
      macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ.val) := by
    rw [hrepr μ, Finset.sum_eq_single μ]
    · rw [hd_self, kostkaNumber_self, Nat.cast_one, mul_one]
    · intro ν _ hνμ
      by_cases hμν : μ.val.Dominates ν.val
      · by_cases hνμ' : ν.val.Dominates μ.val
        · exact absurd (Subtype.ext (hνμ'.antisymm hμν)) hνμ
        · rw [kostkaNumber_eq_zero_of_not_dominates hνμ', Nat.cast_zero, mul_zero]
      · rw [hd_zero ν hμν, zero_mul]
    · exact fun hnot ↦ absurd (mem_univ μ) hnot
  have hsum_P : P = ∑ ξ : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)},
      (msymmBasis (Fin n) K d).repr P ξ • msymmBasis (Fin n) K d ξ :=
    ((msymmBasis (Fin n) K d).sum_repr P).symm
  change P - macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ.val) •
    msymmBasis (Fin n) K d μ ∈ _
  rw [hsum_P, ← Finset.add_sum_erase _ _ (mem_univ μ), hrepr_self, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun ξ hξ ↦ ?_
  have hne : ξ ≠ μ := (mem_erase.mp hξ).1
  by_cases hdom : μ.val.Dominates ξ.val
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ, ?_, rfl⟩)
    change (ξ : d.Partition) < μ
    rw [TauCeti.DominanceOrder.partition_lt_iff]
    exact ⟨hdom, fun h ↦ hne (Subtype.ext h)⟩
  · rw [hrepr_zero ξ hdom, zero_smul]
    exact Submodule.zero_mem _

end DominanceSection

/-! ### Eigenvalue separation (complex and generic) -/

private theorem strictMono_eq_of_map_univ_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (heq : Finset.univ.val.map f = Finset.univ.val.map g) :
    f = g := by
  by_contra hne
  have hex : ∃ i : Fin n, f i ≠ g i := Function.ne_iff.mp hne
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ≠ g i
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i₀ := S.min' hS
  have hi₀_ne : f i₀ ≠ g i₀ := (mem_filter.mp (S.min'_mem hS)).2
  have hmin : ∀ j : Fin n, j < i₀ → f j = g j := fun j hj ↦ by
    by_contra hne_j
    exact not_lt_of_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _, hne_j⟩)) hj
  have hmem_f : ∀ x, (∃ j, g j = x) ↔ (∃ j, f j = x) := fun x ↦ by
    have := congrArg (x ∈ ·) heq
    simpa only [Multiset.mem_map, Finset.mem_val, mem_univ, true_and] using this.symm.to_iff
  rcases lt_trichotomy (f i₀) (g i₀) with hlt | heq0 | hgt
  · obtain ⟨j, hj⟩ := (hmem_f (f i₀)).mpr ⟨i₀, rfl⟩
    have hj_lt : j < i₀ := hg.lt_iff_lt.mp (hj.symm ▸ hlt)
    exact hj_lt.ne (hf.injective ((hmin j hj_lt).trans hj))
  · exact hi₀_ne heq0
  · obtain ⟨j, hj⟩ := (hmem_f (g i₀)).mp ⟨i₀, rfl⟩
    have hj_lt : j < i₀ := hf.lt_iff_lt.mp (hj.symm ▸ hgt)
    exact hj_lt.ne (hg.injective ((hmin j hj_lt).symm.trans hj))

/-- **Complex eigenvalue separation**: over `ℂ` with `0 < ‖q‖ < 1` and `0 < ‖t‖ < 1`, the higher
Macdonald eigenvalues `(macdonaldHigherEigenvalue n r q t μ)_{1 ≤ r ≤ n}` separate distinct Young
diagrams with at most `n` rows. -/
theorem macdonaldHigherEigenvalue_injOn_complex_youngDiagram {n : ℕ} {q t : ℂ}
    (hq₀ : 0 < ‖q‖) (hq₁ : ‖q‖ < 1) (ht₀ : 0 < ‖t‖) (ht₁ : ‖t‖ < 1)
    {μ ν : _root_.YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (heq : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      macdonaldHigherEigenvalue n r q t μ = macdonaldHigherEigenvalue n r q t ν) :
    μ = ν := by
  let x : _root_.YoungDiagram → Fin n → ℂ := fun ξ i ↦ t ^ (n - 1 - (i : ℕ)) * q ^ ξ.rowLen i
  let P : _root_.YoungDiagram → Polynomial ℂ := fun ξ ↦
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (x ξ i))
  have hP_eq : P μ = P ν := by
    have hcoeff : ∀ ξ : _root_.YoungDiagram, P ξ =
        ∑ r ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ r •
            (Polynomial.C (macdonaldHigherEigenvalue n r q t ξ) * Polynomial.X ^ (n - r)) := by
      intro ξ
      let s : Multiset ℂ := Finset.univ.val.map (x ξ)
      have hcard : Multiset.card s = n := by simp [s]
      have hes : ∀ r : ℕ, s.esymm r = macdonaldHigherEigenvalue n r q t ξ := fun r ↦ by
        rw [macdonaldHigherEigenvalue_def]
        change s.esymm r = MvPolynomial.aeval (x ξ) (MvPolynomial.esymm (Fin n) ℂ r)
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
      have hv := Multiset.prod_X_sub_X_eq_sum_esymm s
      rw [hcard] at hv
      have hprod : P ξ = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        simp only [P, s, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
      rw [hprod, hv]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [hes r, Polynomial.smul_eq_C_mul]
      simp only [map_pow, map_neg, map_one]
    rw [hcoeff μ, hcoeff ν]
    refine sum_congr rfl fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [heq r hr1 hrn]
  have hroots : Finset.univ.val.map (x μ) = Finset.univ.val.map (x ν) := by
    have h1 := congrArg Polynomial.roots hP_eq
    have hrx : ∀ ξ : _root_.YoungDiagram,
        (P ξ).roots = Finset.univ.val.map (x ξ) := by
      intro ξ
      have hprod : P ξ = ((Finset.univ.val.map (x ξ)).map fun a ↦
          Polynomial.X - Polynomial.C a).prod := by
        simp [P, Finset.prod_eq_multiset_prod, Function.comp_def]
      rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
    rwa [hrx μ, hrx ν] at h1
  have hnorms : Finset.univ.val.map (fun i ↦ ‖x μ i‖) =
      Finset.univ.val.map (fun i ↦ ‖x ν i‖) := by
    have h := congrArg (Multiset.map norm) hroots
    simpa [Multiset.map_map, Function.comp_def] using h
  have hmono : ∀ ξ : _root_.YoungDiagram, StrictMono (fun i : Fin n ↦ ‖x ξ i‖) := by
    intro ξ i j hij
    simp only [x, norm_mul, norm_pow]
    have hexp : n - 1 - (j : ℕ) < n - 1 - (i : ℕ) := by
      have := j.isLt; have := hij; omega
    have ht_lt : ‖t‖ ^ (n - 1 - (i : ℕ)) < ‖t‖ ^ (n - 1 - (j : ℕ)) :=
      pow_lt_pow_right_of_lt_one₀ ht₀ ht₁ hexp
    have hrow : ξ.rowLen j ≤ ξ.rowLen i := ξ.rowLen_anti i j hij.le
    have hq_le : ‖q‖ ^ ξ.rowLen i ≤ ‖q‖ ^ ξ.rowLen j :=
      pow_le_pow_of_le_one hq₀.le hq₁.le hrow
    calc ‖t‖ ^ (n - 1 - (i : ℕ)) * ‖q‖ ^ ξ.rowLen i
        ≤ ‖t‖ ^ (n - 1 - (i : ℕ)) * ‖q‖ ^ ξ.rowLen j :=
          mul_le_mul_of_nonneg_left hq_le (pow_nonneg (norm_nonneg _) _)
      _ < ‖t‖ ^ (n - 1 - (j : ℕ)) * ‖q‖ ^ ξ.rowLen j :=
          mul_lt_mul_of_pos_right ht_lt (pow_pos hq₀ _)
  have hnorm_eq := strictMono_eq_of_map_univ_eq (hmono μ) (hmono ν) hnorms
  refine _root_.YoungDiagram.eq_of_betaNumber_eq hμ hν fun i hi ↦ ?_
  have hni := congrFun hnorm_eq ⟨i, hi⟩
  simp only [x, norm_mul, norm_pow] at hni
  have ht_pos : ‖t‖ ^ (n - 1 - i) ≠ 0 := (pow_pos ht₀ _).ne'
  have hq_eq : ‖q‖ ^ μ.rowLen i = ‖q‖ ^ ν.rowLen i := mul_left_cancel₀ ht_pos hni
  have hrow_eq : μ.rowLen i = ν.rowLen i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;>
      exact absurd hq_eq (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ h) |>
        fun hn ↦ by first | exact hn | exact hn.symm)
  rw [_root_.YoungDiagram.betaNumber_def, _root_.YoungDiagram.betaNumber_def, hrow_eq]

/-- **Complex eigenvalue separation for partitions**: over `ℂ` with `0 < ‖q‖ < 1` and
`0 < ‖t‖ < 1`, the higher Macdonald eigenvalues `(macdonaldHigherEigenvalue n r q t μ)_{1 ≤ r ≤ n}`
separate distinct partitions of `d` with at most `n` parts. -/
theorem macdonaldHigherEigenvalue_injOn_complex {n d : ℕ} {q t : ℂ}
    (hq₀ : 0 < ‖q‖) (hq₁ : ‖q‖ < 1) (ht₀ : 0 < ‖t‖) (ht₁ : ‖t‖ < 1)
    {μ ν : d.Partition} (hμ : μ.parts.card ≤ n) (hν : ν.parts.card ≤ n)
    (heq : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition μ) =
        macdonaldHigherEigenvalue n r q t (_root_.YoungDiagram.ofPartition ν)) :
    μ = ν :=
  _root_.YoungDiagram.ofPartition_injective
    (macdonaldHigherEigenvalue_injOn_complex_youngDiagram hq₀ hq₁ ht₀ ht₁
      ((_root_.YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ)
      ((_root_.YoungDiagram.colLen_zero_ofPartition ν).trans_le hν) heq)

/-- **Generic first-eigenvalue separation**: over `K = FractionRing (MvPolynomial (Fin 2) ℚ)`
with `q = X 0` and `t = X 1`, the single first Macdonald eigenvalue `macdonaldHigherEigenvalue n 1`
already separates distinct Young diagrams with at most `n` rows. -/
theorem macdonaldHigherEigenvalue_one_injOn_fractionRing_youngDiagram {n : ℕ}
    {μ ν : _root_.YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (heq : macdonaldHigherEigenvalue n 1
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1)) μ =
      macdonaldHigherEigenvalue n 1
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1)) ν) :
    μ = ν := by
  let R := MvPolynomial (Fin 2) ℚ
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  rw [← map_macdonaldHigherEigenvalue φ (X 0) (X 1) μ,
    ← map_macdonaldHigherEigenvalue φ (X 0) (X 1) ν] at heq
  have hinj : macdonaldHigherEigenvalue n 1 (X 0 : R) (X 1) μ =
      macdonaldHigherEigenvalue n 1 (X 0 : R) (X 1) ν :=
    IsFractionRing.injective R (FractionRing R) heq
  simp only [macdonaldHigherEigenvalue_one, macdonaldEigenvalue_def] at hinj
  refine _root_.YoungDiagram.eq_of_betaNumber_eq hμ hν fun i hi ↦ ?_
  let idx : Fin n := ⟨i, hi⟩
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (μ.rowLen i) + Finsupp.single 1 (n - 1 - i)
  have hcoeff_single : ∀ (a b : ℕ),
      ((X 0 : R) ^ a * (X 1 : R) ^ b).coeff m =
        if a = μ.rowLen i ∧ b = n - 1 - i then 1 else 0 := by
    intro a b
    have hmon : (X 0 : R) ^ a * (X 1 : R) ^ b =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    refine if_congr ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩ rfl rfl
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [m, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
        show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide,
        ite_true, ite_false, add_zero, zero_add] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · ext k; fin_cases k <;> simp [m, ha, hb]
  have hlhs : (∑ j : Fin n, (X 0 : R) ^ μ.rowLen j * (X 1 : R) ^ (n - 1 - (j : ℕ))).coeff m =
      1 := by
    rw [coeff_sum, Finset.sum_eq_single idx]
    · rw [hcoeff_single, ite_eq_left ⟨rfl, rfl⟩]
    · intro j _ hji
      rw [hcoeff_single, ite_eq_right]
      rintro ⟨_, hsub⟩
      have h1 : (j : ℕ) < n := j.isLt
      have h2 : n - 1 - (j : ℕ) = n - 1 - i := hsub
      exact hji (Fin.ext (show (j : ℕ) = (idx : ℕ) by change (j : ℕ) = i; omega))
    · exact fun hnot ↦ absurd (mem_univ idx) hnot
  have hrhs := congrArg (fun p : R ↦ p.coeff m) hinj
  rw [hlhs, coeff_sum] at hrhs
  have hrow : ν.rowLen i = μ.rowLen i := by
    by_contra hne
    have h0 : ∑ j : Fin n, ((X 0 : R) ^ ν.rowLen j * (X 1 : R) ^ (n - 1 - (j : ℕ))).coeff m =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcoeff_single, ite_eq_right]
      rintro ⟨hrow_j, hsub⟩
      have h1 : (j : ℕ) < n := j.isLt
      have h2 : n - 1 - (j : ℕ) = n - 1 - i := hsub
      have hj_eq : j = idx := Fin.ext (show (j : ℕ) = (idx : ℕ) by change (j : ℕ) = i; omega)
      subst hj_eq
      exact hne hrow_j
    rw [h0] at hrhs
    exact one_ne_zero hrhs
  rw [_root_.YoungDiagram.betaNumber_def, _root_.YoungDiagram.betaNumber_def, hrow]

/-- **Generic first-eigenvalue separation for partitions**: over
`K = FractionRing (MvPolynomial (Fin 2) ℚ)` with `q = X 0` and `t = X 1`,
`macdonaldHigherEigenvalue n 1` separates distinct partitions of `d` with at most `n` parts. -/
theorem macdonaldHigherEigenvalue_one_injOn_fractionRing {n d : ℕ}
    {μ ν : d.Partition} (hμ : μ.parts.card ≤ n) (hν : ν.parts.card ≤ n)
    (heq : macdonaldHigherEigenvalue n 1
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1)) (_root_.YoungDiagram.ofPartition μ) =
      macdonaldHigherEigenvalue n 1
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1)) (_root_.YoungDiagram.ofPartition ν)) :
    μ = ν :=
  _root_.YoungDiagram.ofPartition_injective
    (macdonaldHigherEigenvalue_one_injOn_fractionRing_youngDiagram
      ((_root_.YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ)
      ((_root_.YoungDiagram.colLen_zero_ofPartition ν).trans_le hν) heq)

section GenericMacdonaldBasis

open scoped TauCeti.DominanceOrder

/-- **Existence and uniqueness of generic monic Macdonald polynomials**: over
`K = FractionRing (MvPolynomial (Fin 2) ℚ)` (`q = X 0`, `t = X 1`), there exists a unique
dominance-unitriangular family `P` in `symmetricHomogeneousSubmodule (Fin n) K d` consisting of
eigenfunctions of `macdonaldHigherSymmOp n 1 d q t` with eigenvalues
`macdonaldHigherEigenvalue n 1 q t`. -/
theorem existsUnique_macdonaldPoly_fractionRing (n d : ℕ) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let q : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)
    let t : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)
    ∃! P : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)} →
        symmetricHomogeneousSubmodule (Fin n) K d,
      ∀ μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)},
        (P μ - msymmBasis (Fin n) K d μ ∈
            Submodule.span K (msymmBasis (Fin n) K d '' {ν | ν < μ})) ∧
          macdonaldHigherSymmOp n 1 d q t (P μ) =
            macdonaldHigherEigenvalue n 1 q t (_root_.YoungDiagram.ofPartition μ.val) • P μ := by
  intro K q t
  refine LinearMap.existsUnique_triangular_eigenvector (msymmBasis (Fin n) K d)
    (fun _ : Unit ↦ macdonaldHigherSymmOp n 1 d q t)
    (fun _ μ ↦ macdonaldHigherEigenvalue n 1 q t (_root_.YoungDiagram.ofPartition μ.val))
    (fun _ _ ↦ rfl)
    (fun _ μ ↦ macdonaldHigherSymmOp_msymmBasis_sub_mem_span n 1 d q t μ)
    (fun μ ν h ↦ Subtype.ext (macdonaldHigherEigenvalue_one_injOn_fractionRing
      (by simpa [Fintype.card_fin] using μ.property)
      (by simpa [Fintype.card_fin] using ν.property) (h ()))) |>.imp fun P ⟨hP1, hP2⟩ ↦
    ⟨fun μ ↦ ⟨(hP1 μ).1, (hP1 μ).2 ()⟩, fun Q hQ ↦ hP2 Q fun μ ↦ ⟨(hQ μ).1, fun _ ↦ (hQ μ).2⟩⟩

end GenericMacdonaldBasis

end TriangularityAndSeparation

section Witnesses

private theorem msymm_fin2_two_zero :
    MvPolynomial.msymm (Fin 2) ℚ (twoPartPartition 2 0 (Nat.zero_le 2)) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
  rw [← macdonaldPolyFinTwo_one_right (K := ℚ) 0 (Nat.zero_le 2), macdonaldPolyFinTwo_def]
  simp only [Nat.sub_zero, pow_zero, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, macdonaldCoeffFinTwo_zero_right, map_one,
    macdonaldCoeffFinTwo_self]
  rw [macdonaldCoeffFinTwo_of_pos_of_lt (0 : ℚ) 1 Nat.zero_lt_one (by decide),
    qPochhammer_one_left]
  simp

private theorem msymm_fin2_one_one :
    MvPolynomial.msymm (Fin 2) ℚ (twoPartPartition 1 1 le_rfl) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [← macdonaldPolyFinTwo_one_right (K := ℚ) 0 le_rfl, macdonaldPolyFinTwo_def]
  simp

/-- Non-vacuity and non-tautology witness on `Fin 2` over `ℚ`: at `(q, t) = (1/2, 1/3)` and
degree `d = 2`, `macdonaldHigherSymmOp 2 1 2 (1/2) (1/3)` maps `m_(2,0)` to
`(13/12) m_(2,0) + (1/2) m_(1,1)`, exhibiting a genuinely nonzero lower-dominance off-diagonal
term. -/
theorem macdonaldHigherSymmOp_fin_two_witness_rat :
    let μ := twoPartPartition 2 0 (Nat.zero_le 2)
    let ν := twoPartPartition 1 1 le_rfl
    let hμ : μ.parts.card ≤ Fintype.card (Fin 2) := by
      simpa using card_parts_twoPartPartition_le 2 0 (Nat.zero_le 2)
    (macdonaldHigherSymmOp 2 1 2 (1 / 2 : ℚ) (1 / 3)
        (msymmBasis (Fin 2) ℚ 2 ⟨μ, hμ⟩) : MvPolynomial (Fin 2) ℚ) =
      (13 / 12 : ℚ) • MvPolynomial.msymm (Fin 2) ℚ μ +
        (1 / 2 : ℚ) • MvPolynomial.msymm (Fin 2) ℚ ν := by
  intro μ ν hμ
  have hvan : vandermondeProd 2 ℚ ≠ 0 := by
    rw [vandermondeProd_eq_alternant]
    exact alternant_ne_zero_of_injective (injective_staircase 2)
  refine mul_right_cancel₀ hvan ?_
  rw [macdonaldHigherSymmOp_one_mul_vandermondeProd, coe_msymmBasis]
  rw [msymm_fin2_two_zero, msymm_fin2_one_one, macdonaldClearedOp_two_apply, vandermondeProd_two]
  simp only [map_add, map_pow, qShift_X_self, qShift_X_of_ne _ (by decide : (1 : Fin 2) ≠ 0),
    qShift_X_of_ne _ (by decide : (0 : Fin 2) ≠ 1), smul_eq_C_mul]
  let c13 : MvPolynomial (Fin 2) ℚ := C (1 / 3)
  let c12 : MvPolynomial (Fin 2) ℚ := C (1 / 2)
  let c1312 : MvPolynomial (Fin 2) ℚ := C (13 / 12)
  have hc1 : c13 * c12 ^ 2 + 1 - c1312 = 0 := by
    dsimp only [c13, c12, c1312]
    rw [← map_pow, ← map_mul, ← map_one (C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← map_add,
      ← map_sub]
    norm_num
  have hc2 : -(c13 + c12 ^ 2) - c12 + c1312 = 0 := by
    dsimp only [c13, c12, c1312]
    rw [← map_pow, ← map_add, ← map_neg, ← map_sub, ← map_add]
    norm_num
  rw [← sub_eq_zero]
  let x0 : MvPolynomial (Fin 2) ℚ := X 0
  let x1 : MvPolynomial (Fin 2) ℚ := X 1
  change (c13 * x0 - x1) * ((c12 * x0) ^ 2 + x1 ^ 2) -
        (c13 * x1 - x0) * (x0 ^ 2 + (c12 * x1) ^ 2) -
        (c1312 * (x0 ^ 2 + x1 ^ 2) + c12 * (x0 * x1)) * (x0 - x1) = 0
  calc (c13 * x0 - x1) * ((c12 * x0) ^ 2 + x1 ^ 2) -
        (c13 * x1 - x0) * (x0 ^ 2 + (c12 * x1) ^ 2) -
        (c1312 * (x0 ^ 2 + x1 ^ 2) + c12 * (x0 * x1)) * (x0 - x1)
      = (x0 ^ 3 - x1 ^ 3) * (c13 * c12 ^ 2 + 1 - c1312) +
          (x0 ^ 2 * x1 - x0 * x1 ^ 2) * (-(c13 + c12 ^ 2) - c12 + c1312) := by ring
    _ = 0 := by rw [hc1, hc2, mul_zero, mul_zero, add_zero]

end Witnesses

end RuijsenaarsMacdonald
