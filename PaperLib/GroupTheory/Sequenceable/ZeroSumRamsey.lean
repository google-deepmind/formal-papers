/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Sequenceable.WeakSequenceable

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Zero-Sum-Free Ramsey Bounds and Weak-Sequenceability Extensions

Ramsey-theoretic existence of subsets avoiding short product-`1` / zero-sum sublists in arbitrary
(not necessarily abelian) groups, together with greedy extension theorems for $t$-weak partial
products and $t$-weak multiset sequencings, together with sharpness results and `ZMod` examples:

1. **Zero-sum-free Ramsey theorem (`Sequenceable.exists_subset_no_subprod_one`,
   `Sequenceable.exists_subset_no_subsum_zero`)**: by induction on `t` via $r$-uniform two-color
   hypergraph Ramsey numbers (`Finset.exists_isHypergraphRamsey₂`), every sufficiently large
   finite subset `S ⊆ G` contains a subset `T` of size `≥ l` having no nonempty duplicate-free
   sublist of length `≤ t` with product `1` (sum `0`). Consequently `T` is $t$-weakly
   subset-sequenceable.
2. **Greedy $t$-weak extension (`Sequenceable.HasTWeakPartialProd.exists_extend_inj`,
   `Sequenceable.IsTWeakMultisetSequencing.exists_extend_finset`)**: any finite sequence (or
   $t$-weak multiset sequencing) can be injectively extended by `h` distinct elements from any
   finite set `S ⊆ G \ {1}` with `h + (t - 1) ≤ S.card`.
3. **Sharpness and `ZMod` examples**: general sharpness of the `t - 1` cardinality margin on `ℤ`
   for all `t ≥ 2` and in `ZMod 3`, alongside small-modulus examples in `ZMod 7` and `ZMod 6`.

## Main declarations

- `Sequenceable.exists_subset_no_subprod_one`, `Sequenceable.exists_subset_no_subsum_zero`.
- `Sequenceable.hasTWeakPartialProd_of_forall_nodup_prod_ne_one`,
  `Sequenceable.hasTWeakPartialSum_of_forall_nodup_sum_ne_zero`,
  `Sequenceable.isTWeakSubsetSequenceable_of_forall_nodup_prod_ne_one`,
  `Sequenceable.isAddTWeakSubsetSequenceable_of_forall_nodup_sum_ne_zero`,
  `Sequenceable.exists_subset_isTWeakSubsetSequenceable`,
  `Sequenceable.exists_subset_isAddTWeakSubsetSequenceable`.
- `Sequenceable.HasTWeakPartialProd.exists_extend_inj`,
  `Sequenceable.HasTWeakPartialSum.exists_extend_inj`,
  `Sequenceable.IsTWeakMultisetSequencing.exists_extend_finset`,
  `Sequenceable.IsAddTWeakMultisetSequencing.exists_extend_finset`.
- `Sequenceable.exists_not_extend_hasTWeakPartialSum_int`,
  `Sequenceable.not_exists_extend_finset_zmod_three`,
  `Sequenceable.forall_nodup_sum_ne_zero_zmod_seven`,
  `Sequenceable.isAddTWeakSubsetSequenceable_zmod_seven`,
  `Sequenceable.isAddTWeakSubsetSequenceable_zmod_six`,
  `Sequenceable.not_forall_nodup_sum_ne_zero_zmod_six`.

## References

* Simone Costa, *Weak multiset sequenceability and weak BHR conjecture*, arXiv:2403.06781 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Sequenceable

/-! ### 1. Ramsey Avoidance of Short Product-1 and Zero-Sum Sublists -/

section RamseyAvoidance

@[to_additive]
private lemma false_of_forall_subset_exists_list_prod_eq_one
    {G : Type*} [Group G] {r : ℕ} (hr : 1 ≤ r) {A : Finset G}
    (hA : r + r * (r - 1) ^ (r - 1) ≤ A.card)
    (h : ∀ E ⊆ A, E.card = r →
      ∃ L : List G, L.Nodup ∧ L.length = r ∧ (∀ x ∈ L, x ∈ E) ∧ L.prod = 1) :
    False := by
  classical
  obtain ⟨X, hXA, hXcard⟩ := Finset.exists_subset_card_eq (s := A) (n := r - 1) (by omega)
  have hex : ∀ y : ↥(A \ X),
      ∃ p : Fin r × (Fin (r - 1) → ↥X),
        let L' := List.ofFn (fun i : Fin (r - 1) ↦ (p.2 i).val)
        (L'.take p.1.val).prod * (y.val * (L'.drop p.1.val).prod) = 1 := by
    intro y
    have hyA : y.val ∈ A := (Finset.mem_sdiff.mp y.property).1
    have hyX : y.val ∉ X := (Finset.mem_sdiff.mp y.property).2
    have hEsub : insert y.val X ⊆ A := Finset.insert_subset_iff.mpr ⟨hyA, hXA⟩
    have hEcard : (insert y.val X).card = r := by
      rw [Finset.card_insert_of_notMem hyX, hXcard]
      omega
    obtain ⟨L, hLnd, hLlen, hLmem, hLprod⟩ := h (insert y.val X) hEsub hEcard
    have hLfinset : L.toFinset = insert y.val X := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ hLmem x (List.mem_toFinset.mp hx)) ?_
      rw [List.toFinset_card_of_nodup hLnd, hLlen, hEcard]
    have hyL : y.val ∈ L := List.mem_toFinset.mp (hLfinset ▸ Finset.mem_insert_self y.val X)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hyL
    have hlen : L₁.length + L₂.length = r - 1 := by
      simp only [List.length_append, List.length_cons] at hLlen
      omega
    have hL₁_nd : y.val ∉ L₁ := by
      intro hy₁
      have hdisj := List.nodup_append.mp hLnd
      exact hdisj.2.2 y.val hy₁ y.val List.mem_cons_self rfl
    have hL₂_nd : y.val ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hLnd).2.1).1
    have hmemX : ∀ x ∈ L₁ ++ L₂, x ∈ X := by
      intro x hx
      have hxL : x ∈ L₁ ++ y.val :: L₂ := by
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact List.mem_append_left _ hx₁
        · exact List.mem_append_right _ (List.mem_cons_of_mem y.val hx₂)
      rcases Finset.mem_insert.mp (hLmem x hxL) with rfl | hxX
      · rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact absurd hx₁ hL₁_nd
        · exact absurd hx₂ hL₂_nd
      · exact hxX
    let f : Fin (r - 1) → ↥X := fun i ↦
      ⟨(L₁ ++ L₂)[i.val]'(by rw [List.length_append, hlen]; exact i.isLt),
        hmemX _ (List.getElem_mem _)⟩
    have hofFn : List.ofFn (fun i : Fin (r - 1) ↦ (f i).val) = L₁ ++ L₂ := by
      refine List.ext_getElem ?_ ?_
      · simp [List.length_append, hlen]
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, f]
    refine ⟨(⟨L₁.length, by omega⟩, f), ?_⟩
    dsimp only
    rw [hofFn, List.take_left' rfl, List.drop_left' rfl]
    simpa [List.prod_append, List.prod_cons] using hLprod
  choose φ hφ using hex
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ heq
    have h1 := hφ y₁
    have h2 := hφ y₂
    rw [heq] at h1
    let L' := List.ofFn (fun i : Fin (r - 1) ↦ ((φ y₂).2 i).val)
    have hmul : (L'.take (φ y₂).1.val).prod * (y₁.val * (L'.drop (φ y₂).1.val).prod) =
        (L'.take (φ y₂).1.val).prod * (y₂.val * (L'.drop (φ y₂).1.val).prod) :=
      h1.trans h2.symm
    exact Subtype.ext (mul_right_cancel (mul_left_cancel hmul))
  have hle_card := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, hXcard]
    at hle_card
  have hsdiff : (A \ X).card = A.card - X.card := Finset.card_sdiff_of_subset hXA
  omega

/-- Zero-sum-free Ramsey theorem (multiplicative form): for all `t l : ℕ`, there exists `K : ℕ`
such that every finite subset `S` of any group `G` with `K < S.card` contains a subset `T ⊆ S`
of cardinality at least `l` having no nonempty duplicate-free sublist of length at most `t` with
product `1`. -/
@[to_additive exists_subset_no_subsum_zero
  /-- Zero-sum-free Ramsey theorem: for all `t l : ℕ`, there exists `K : ℕ` such that every
  finite subset `S` of any additive group `G` with `K < S.card` contains a subset `T ⊆ S` of
  cardinality at least `l` having no nonempty duplicate-free sublist of length at most `t` with
  sum `0`. -/]
theorem exists_subset_no_subprod_one (t l : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [Group G] (S : Finset G), K < S.card →
      ∃ T ⊆ S, l ≤ T.card ∧
        ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
          1 ≤ L.length → L.length ≤ t → L.prod ≠ 1 := by
  induction t generalizing l with
  | zero =>
    refine ⟨l, fun {G} _ S hS ↦ ⟨S, Finset.Subset.rfl, hS.le, fun L _ _ h1 h0 _ ↦ by omega⟩⟩
  | succ t ih =>
    rcases t with _ | t'
    · refine ⟨l, fun {G} _ S hS ↦ ?_⟩
      classical
      refine ⟨S.erase 1, Finset.erase_subset 1 S, ?_, fun L _ hLmem h1 hlen hprod ↦ ?_⟩
      · have hle := Finset.pred_card_le_card_erase (a := (1 : G)) (s := S)
        omega
      · have hlen1 : L.length = 1 := by omega
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
        have hx : x ∈ S.erase 1 := hLmem x List.mem_cons_self
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        exact (Finset.mem_erase.mp hx).1 hprod
    · let r := t' + 2
      let s := r + r * (r - 1) ^ (r - 1)
      obtain ⟨N, hRam⟩ := Finset.exists_isHypergraphRamsey₂ r s l
      obtain ⟨K₀, hK₀⟩ := ih N
      refine ⟨K₀, fun {G} _ S hS ↦ ?_⟩
      classical
      obtain ⟨T₀, hT₀S, hNT₀, hT₀avoid⟩ := hK₀ S hS
      obtain ⟨U, hUT₀, hUcard⟩ := Finset.exists_subset_card_eq hNT₀
      let e : ↥U ≃ Fin N := Fintype.equivFinOfCardEq (by simp [hUcard])
      have hRamU : Finset.IsHypergraphRamsey₂ r (↥U) s l :=
        (Finset.Equiv.isHypergraphRamsey₂_iff e).mpr hRam
      let c : {E : Finset (↥U) // E.card = r} → Fin 2 := fun E ↦
        if ∃ L : List G, L.Nodup ∧ L.length = r ∧
            (∀ x ∈ L, x ∈ E.val.map (.subtype _)) ∧ L.prod = 1
        then 0 else 1
      rcases (Finset.isHypergraphRamsey₂_iff.mp hRamU) c with
          ⟨A₀, hA₀card, hA₀mono⟩ | ⟨T₁, hT₁card, hT₁mono⟩
      · exfalso
        refine false_of_forall_subset_exists_list_prod_eq_one (r := r) (by omega)
          (A := A₀.map (.subtype _)) (by rw [Finset.card_map, hA₀card]) fun E hEA hEcard ↦ ?_
        let E₀ : Finset (↥U) := A₀.filter (fun u ↦ u.val ∈ E)
        have hE₀map : E₀.map (.subtype _) = E := by
          ext x
          simp only [E₀, Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype,
            Subtype.exists]
          refine ⟨fun ⟨u, _, ⟨_, huE⟩, hux⟩ ↦ hux ▸ huE, fun hxE ↦ ?_⟩
          obtain ⟨u, huA₀, rfl⟩ := Finset.mem_map.mp (hEA hxE)
          exact ⟨u.val, u.property, ⟨huA₀, hxE⟩, rfl⟩
        have hE₀card : E₀.card = r := by rw [← Finset.card_map (.subtype _), hE₀map, hEcard]
        have hc0 : c ⟨E₀, hE₀card⟩ = 0 :=
          Finset.isUniformMono_iff.mp hA₀mono E₀ hE₀card (Finset.filter_subset _ A₀)
        dsimp only [c] at hc0
        split_ifs at hc0 with hcond
        · rw [hE₀map] at hcond
          exact hcond
        · exact absurd hc0 (by decide)
      · refine ⟨T₁.map (.subtype _), ?_, by rw [Finset.card_map, hT₁card], ?_⟩
        · intro x hx
          obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
          exact hT₀S (hUT₀ u.property)
        · intro L hLnd hLmem h1 hlen hprod
          by_cases hlt : L.length ≤ t' + 1
          · refine hT₀avoid L hLnd (fun x hx ↦ ?_) h1 hlt hprod
            obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (hLmem x hx)
            exact hUT₀ u.property
          · have hLr : L.length = r := by omega
            let E₁ : Finset (↥U) := T₁.filter (fun u ↦ u.val ∈ L.toFinset)
            have hE₁map : E₁.map (.subtype _) = L.toFinset := by
              ext x
              simp only [E₁, Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype,
                Subtype.exists]
              refine ⟨fun ⟨u, _, ⟨_, huL⟩, hux⟩ ↦ hux ▸ huL, fun hxL ↦ ?_⟩
              obtain ⟨u, huT₁, rfl⟩ := Finset.mem_map.mp (hLmem x (List.mem_toFinset.mp hxL))
              exact ⟨u.val, u.property, ⟨huT₁, hxL⟩, rfl⟩
            have hE₁card : E₁.card = r := by
              rw [← Finset.card_map (.subtype _), hE₁map, List.toFinset_card_of_nodup hLnd, hLr]
            have hc1 : c ⟨E₁, hE₁card⟩ = 1 :=
              Finset.isUniformMono_iff.mp hT₁mono E₁ hE₁card (Finset.filter_subset _ T₁)
            have hcond : ∃ L' : List G, L'.Nodup ∧ L'.length = r ∧
                (∀ x ∈ L', x ∈ E₁.map (.subtype _)) ∧ L'.prod = 1 := by
              refine ⟨L, hLnd, hLr, fun x hx ↦ ?_, hprod⟩
              rw [hE₁map]
              exact List.mem_toFinset.mpr hx
            dsimp only [c] at hc1
            split_ifs at hc1
            exact absurd hc1 (by decide)

/-- Any injective enumeration of a finite subset `T ⊆ G` avoiding nonempty duplicate-free sublists
of length at most `t` with product `1` has $t$-weakly distinct partial products. -/
@[to_additive
  /-- Any injective enumeration of a finite subset `T ⊆ G` avoiding nonempty duplicate-free
  sublists of length at most `t` with sum `0` has $t$-weakly distinct partial sums. -/]
theorem hasTWeakPartialProd_of_forall_nodup_prod_ne_one
    {G : Type*} [Group G] {t n : ℕ} {T : Finset G} {a : Fin n → G}
    (hinj : Function.Injective a) (hrng : ∀ k, a k ∈ T)
    (hT : ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
      1 ≤ L.length → L.length ≤ t → L.prod ≠ 1) :
    HasTWeakPartialProd t a := by
  rw [hasTWeakPartialProd_iff]
  intro i j hij hle hEq
  let L : List G := List.ofFn fun r : Fin (j.val - i.val) ↦ a ⟨i.val + r.val, by omega⟩
  have hLnd : L.Nodup := by
    rw [List.nodup_ofFn]
    intro r₁ r₂ hr
    have hidx : i.val + r₁.val = i.val + r₂.val := congrArg Fin.val (hinj hr)
    exact Fin.ext (by omega)
  have hLmem : ∀ x ∈ L, x ∈ T := by
    intro x hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
    exact hrng _
  have hL1 : 1 ≤ L.length := by
    simp only [L, List.length_ofFn]
    have hlt : i.val < j.val := hij
    omega
  have hLt : L.length ≤ t := by simp only [L, List.length_ofFn]; exact hle
  have hprod : L.prod = 1 := by
    rw [← prefixProd_inv_mul_eq_list_prod a hij.le, hEq, inv_mul_cancel]
  exact hT L hLnd hLmem hL1 hLt hprod

/-- Every finite subset `T ⊆ G` avoiding nonempty duplicate-free sublists of length at most `t`
with product `1` is $t$-weakly subset-sequenceable. -/
@[to_additive isAddTWeakSubsetSequenceable_of_forall_nodup_sum_ne_zero
  /-- Every finite subset `T ⊆ G` avoiding nonempty duplicate-free sublists of length at most `t`
  with sum `0` is additively $t$-weakly subset-sequenceable. -/]
theorem isTWeakSubsetSequenceable_of_forall_nodup_prod_ne_one
    {G : Type*} [Group G] (t : ℕ) (T : Finset G)
    (hT : ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
      1 ≤ L.length → L.length ≤ t → L.prod ≠ 1) :
    IsTWeakSubsetSequenceable t (T : Set G) := by
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let a : Fin T.card → G := fun k ↦ (e k).val
  rw [isTWeakSubsetSequenceable_iff]
  refine ⟨T.card, a, (isTWeakSubsetSequencing_iff t (T : Set G) a).mpr
    ⟨Subtype.val_injective.comp e.injective, ?_,
      hasTWeakPartialProd_of_forall_nodup_prod_ne_one
        (Subtype.val_injective.comp e.injective) (fun k ↦ (e k).property) hT⟩⟩
  ext x
  simp only [Set.mem_range, Finset.mem_coe, a]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- Ramsey existence of $t$-weakly subset-sequenceable subsets: for all `t l : ℕ`, there exists
`K : ℕ` such that every finite subset `S` of any group `G` with `K < S.card` contains a
$t$-weakly subset-sequenceable subset `T ⊆ S` with `l ≤ T.card`. -/
@[to_additive exists_subset_isAddTWeakSubsetSequenceable
  /-- Additive Ramsey existence of $t$-weakly subset-sequenceable subsets: for all `t l : ℕ`,
  there exists `K : ℕ` such that every finite subset `S` of any additive group `G` with
  `K < S.card` contains an additively $t$-weakly subset-sequenceable subset `T ⊆ S` with
  `l ≤ T.card`. -/]
theorem exists_subset_isTWeakSubsetSequenceable (t l : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [Group G] (S : Finset G), K < S.card →
      ∃ T ⊆ S, l ≤ T.card ∧ IsTWeakSubsetSequenceable t (T : Set G) := by
  obtain ⟨K, hK⟩ := exists_subset_no_subprod_one t l
  refine ⟨K, fun S hS ↦ ?_⟩
  obtain ⟨T, hTS, hlT, hT⟩ := hK S hS
  exact ⟨T, hTS, hlT, isTWeakSubsetSequenceable_of_forall_nodup_prod_ne_one t T hT⟩

end RamseyAvoidance

/-! ### 2. Greedy Extension of $t$-Weak Partial Products and Multiset Sequencings -/

section GreedyExtension

private lemma append_snoc {α : Type*} {m h : ℕ} (a : Fin m → α) (b : Fin h → α) (x : α) :
    Fin.append a (Fin.snoc b x) = Fin.snoc (α := fun _ ↦ α) (Fin.append a b) x := by
  funext k
  rcases k with ⟨k, hk⟩
  by_cases hkm : k < m
  · have hL : Fin.append a (Fin.snoc b x) ⟨k, hk⟩ = a ⟨k, hkm⟩ := by
      have h1 : (⟨k, hk⟩ : Fin (m + (h + 1))) = Fin.castAdd (h + 1) ⟨k, hkm⟩ := rfl
      rw [h1, Fin.append_left]
    have hR : Fin.snoc (α := fun _ ↦ α) (Fin.append a b) x (⟨k, hk⟩ : Fin (m + h + 1)) =
        a ⟨k, hkm⟩ := by
      have h2 : (⟨k, hk⟩ : Fin (m + h + 1)) = (Fin.castAdd h ⟨k, hkm⟩).castSucc := rfl
      rw [h2, Fin.snoc_castSucc (α := fun _ ↦ α), Fin.append_left]
    exact hL.trans hR.symm
  · by_cases hlast : k = m + h
    · subst hlast
      have hL : Fin.append a (Fin.snoc b x) ⟨m + h, hk⟩ = x := by
        have h1 : (⟨m + h, hk⟩ : Fin (m + (h + 1))) = Fin.natAdd m (Fin.last h) :=
          Fin.ext (by simp)
        rw [h1, Fin.append_right, Fin.snoc_last]
      have hR : Fin.snoc (α := fun _ ↦ α) (Fin.append a b) x (⟨m + h, hk⟩ : Fin (m + h + 1)) =
          x := by
        have h2 : (⟨m + h, hk⟩ : Fin (m + h + 1)) = Fin.last (m + h) := Fin.ext rfl
        rw [h2, Fin.snoc_last (α := fun _ ↦ α)]
      exact hL.trans hR.symm
    · have hklt : k < m + h := by omega
      have hksub : k - m < h := by omega
      have hL : Fin.append a (Fin.snoc b x) ⟨k, hk⟩ = b ⟨k - m, hksub⟩ := by
        have h1 : (⟨k, hk⟩ : Fin (m + (h + 1))) =
            Fin.natAdd m ⟨k - m, Nat.lt_succ_of_lt hksub⟩ := Fin.ext (by simp; omega)
        have hcast : (⟨k - m, Nat.lt_succ_of_lt hksub⟩ : Fin (h + 1)) =
            (⟨k - m, hksub⟩ : Fin h).castSucc := rfl
        rw [h1, Fin.append_right, hcast, Fin.snoc_castSucc]
      have hR : Fin.snoc (α := fun _ ↦ α) (Fin.append a b) x (⟨k, hk⟩ : Fin (m + h + 1)) =
          b ⟨k - m, hksub⟩ := by
        have h2 : (⟨k, hk⟩ : Fin (m + h + 1)) =
            (Fin.natAdd m ⟨k - m, hksub⟩).castSucc := Fin.ext (by simp; omega)
        rw [h2, Fin.snoc_castSucc (α := fun _ ↦ α), Fin.append_right]
      exact hL.trans hR.symm

private lemma list_ofFn_append {α : Type*} {m h : ℕ} (a : Fin m → α) (b : Fin h → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_append]
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
      exact Fin.append_left a b ⟨i, him⟩
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him), List.getElem_ofFn]
      have hidx : (⟨i, hi₁⟩ : Fin (m + h)) = Fin.natAdd m ⟨i - m, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.append_right]
      simp

/-- Greedy injective extension of a sequence with $t$-weakly distinct partial products: given
`a : Fin m → G` satisfying `HasTWeakPartialProd t a` and a finite subset `S ⊆ G \ {1}` with
`h + (t - 1) ≤ S.card`, there exists an injective `b : Fin h → G` taking values in `S` such that
`Fin.append a b` still satisfies `HasTWeakPartialProd t`. -/
@[to_additive
  /-- Greedy injective extension of a sequence with $t$-weakly distinct partial sums: given
  `a : Fin m → G` satisfying `HasTWeakPartialSum t a` and a finite subset `S ⊆ G \ {0}` with
  `h + (t - 1) ≤ S.card`, there exists an injective `b : Fin h → G` taking values in `S` such that
  `Fin.append a b` still satisfies `HasTWeakPartialSum t`. -/]
theorem HasTWeakPartialProd.exists_extend_inj {G : Type*} [Group G]
    {t m h : ℕ} {a : Fin m → G} (ha : HasTWeakPartialProd t a)
    {S : Finset G} (h1 : (1 : G) ∉ S) (hh : h + (t - 1) ≤ S.card) :
    ∃ b : Fin h → G, Function.Injective b ∧ (∀ j, b j ∈ S) ∧
      HasTWeakPartialProd t (Fin.append a b) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq (s := S) (n := h) (by omega)
    let e : Fin h ≃ ↥U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    refine ⟨fun j ↦ (e j).val, Subtype.val_injective.comp e.injective,
      fun j ↦ hUS (e j).property, hasTWeakPartialProd_zero _⟩
  · induction h with
    | zero =>
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, ?_⟩
      rw [hasTWeakPartialProd_iff]
      intro i j hij hle
      let i' : Fin (m + 1) := ⟨i.val, i.isLt⟩
      let j' : Fin (m + 1) := ⟨j.val, j.isLt⟩
      have hpi := prefixProd_append_left a (Fin.elim0 : Fin 0 → G) i'
      have hpj := prefixProd_append_left a (Fin.elim0 : Fin 0 → G) j'
      have hi' : (⟨i'.val, Nat.lt_of_lt_of_le i'.isLt
          (Nat.add_le_add_right (Nat.le_add_right m 0) 1)⟩ : Fin (m + 0 + 1)) = i := rfl
      have hj' : (⟨j'.val, Nat.lt_of_lt_of_le j'.isLt
          (Nat.add_le_add_right (Nat.le_add_right m 0) 1)⟩ : Fin (m + 0 + 1)) = j := rfl
      rw [hi'] at hpi
      rw [hj'] at hpj
      rw [hpi, hpj]
      exact (hasTWeakPartialProd_iff t a).mp ha i' j' hij hle
    | succ h ih =>
      obtain ⟨b, hbinj, hbmem, hbweak⟩ := ih (by omega)
      let a' : Fin (m + h) → G := Fin.append a b
      let used : Finset G := Finset.univ.image b
      let idxSet : Finset (Fin (m + h + 1)) :=
        Finset.univ.filter (fun i : Fin (m + h + 1) ↦ i.val < m + h ∧ m + h + 1 - t ≤ i.val)
      let bad : Finset G :=
        idxSet.image (fun i ↦ (prefixProd a' (Fin.last (m + h)))⁻¹ * prefixProd a' i)
      have hused_card : used.card ≤ h :=
        Finset.card_image_le.trans (by simp)
      have hidx_card : idxSet.card ≤ t - 1 := by
        have hsub : idxSet.image Fin.val ⊆ Finset.Ico (m + h + 1 - t) (m + h) := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have hcond := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Ico.mpr ⟨hcond.2, hcond.1⟩
        calc idxSet.card = (idxSet.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (m + h + 1 - t) (m + h)).card := Finset.card_le_card hsub
          _ = (m + h) - (m + h + 1 - t) := Nat.card_Ico _ _
          _ ≤ t - 1 := by omega
      have hbad_card : bad.card ≤ t - 1 := Finset.card_image_le.trans hidx_card
      have hrem : 0 < (S \ (used ∪ bad)).card := by
        have hsub_le : (S \ (used ∪ bad)).card + (used ∪ bad).card ≥ S.card :=
          Finset.card_le_card_sdiff_add_card (s := S) (t := used ∪ bad)
        have hunion : (used ∪ bad).card ≤ h + (t - 1) :=
          (Finset.card_union_le used bad).trans (Nat.add_le_add hused_card hbad_card)
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxub : x ∉ used ∪ bad := (Finset.mem_sdiff.mp hx).2
      have hxused : x ∉ used := fun h' ↦ hxub (Finset.mem_union_left bad h')
      have hxbad : x ∉ bad := fun h' ↦ hxub (Finset.mem_union_right used h')
      refine ⟨Fin.snoc b x, ?_, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _; rfl
        · intro hij
          exfalso
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hxused (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hij.symm⟩)
        · intro hij
          exfalso
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact hxused (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hij⟩)
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hbinj hij)
      · intro j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last] using hxS
        · simpa [Fin.snoc_castSucc] using hbmem j'
      · rw [append_snoc, hasTWeakPartialProd_iff]
        intro i j hij hle hEq
        revert hij hle hEq
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij hle hEq
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
          have hcast_eq : prefixProd (Fin.snoc a' x) i'.castSucc = prefixProd a' i' :=
            prefixProd_snoc_castSucc a' x i'
          have hlast_eq : prefixProd (Fin.snoc a' x) (Fin.last (m + h + 1)) =
              prefixProd a' (Fin.last (m + h)) * x := prefixProd_snoc_last a' x
          change prefixProd (Fin.snoc a' x) i'.castSucc =
              prefixProd (Fin.snoc a' x) (Fin.last (m + h + 1)) at hEq
          rw [hcast_eq, hlast_eq] at hEq
          by_cases hilast : i'.val = m + h
          · have hi'_eq : i' = Fin.last (m + h) := Fin.ext hilast
            rw [hi'_eq] at hEq
            have hxone : x = 1 :=
              mul_left_cancel (a := prefixProd a' (Fin.last (m + h)))
                (hEq.symm.trans (mul_one _).symm)
            exact h1 (hxone ▸ hxS)
          · have hi'_lt : i'.val < m + h := by omega
            have hi'_mem : i' ∈ idxSet := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'_lt, ?_⟩
              change (Fin.last (m + (h + 1))).val - i'.castSucc.val ≤ t at hle
              simp only [Fin.val_last, Fin.val_castSucc] at hle
              omega
            have hxeq : x = (prefixProd a' (Fin.last (m + h)))⁻¹ * prefixProd a' i' :=
              eq_inv_mul_of_mul_eq hEq.symm
            exact hxbad (Finset.mem_image.mpr ⟨i', hi'_mem, hxeq.symm⟩)
        · intro hij hle hEq
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (lt_of_lt_of_le hij (Fin.le_last j'.castSucc)).ne
          rw [prefixProd_snoc_castSucc, prefixProd_snoc_castSucc] at hEq
          exact (hasTWeakPartialProd_iff t a').mp hbweak i' j' hij hle hEq

/-- Greedy extension of a $t$-weak multiset sequencing: given a $t$-weak multiset sequencing
`a : Fin m → G` of `M : Multiset G` and a finite subset `S ⊆ G \ {1}` with
`h + (t - 1) ≤ S.card`, there exists a subset `U ⊆ S` of cardinality `h` such that `M + U.val`
admits a $t$-weak multiset sequencing of length `m + h`. -/
@[to_additive
  /-- Greedy extension of an additive $t$-weak multiset sequencing: given an additive $t$-weak
  multiset sequencing `a : Fin m → G` of `M : Multiset G` and a finite subset `S ⊆ G \ {0}` with
  `h + (t - 1) ≤ S.card`, there exists a subset `U ⊆ S` of cardinality `h` such that `M + U.val`
  admits an additive $t$-weak multiset sequencing of length `m + h`. -/]
theorem IsTWeakMultisetSequencing.exists_extend_finset {G : Type*} [Group G]
    {t m h : ℕ} {M : Multiset G} {a : Fin m → G}
    (ha : IsTWeakMultisetSequencing t M a)
    {S : Finset G} (h1 : (1 : G) ∉ S) (hh : h + (t - 1) ≤ S.card) :
    ∃ U ⊆ S, U.card = h ∧
      ∃ c : Fin (m + h) → G, IsTWeakMultisetSequencing t (M + U.val) c := by
  classical
  obtain ⟨b, hbinj, hbmem, hcweak⟩ :=
    ha.hasTWeakPartialProd.exists_extend_inj h1 hh
  let U : Finset G := Finset.univ.image b
  refine ⟨U, Finset.image_subset_iff.mpr fun j _ ↦ hbmem j, ?_, Fin.append a b, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ hbinj, Finset.card_fin]
  · rw [isTWeakMultisetSequencing_iff]
    refine ⟨?_, hcweak⟩
    rw [list_ofFn_append, ← Multiset.coe_add, ha.multiset_eq]
    congr 1
    have hnd : (Multiset.ofList (List.ofFn b)).Nodup := by
      rw [Multiset.coe_nodup, List.nodup_ofFn]
      exact hbinj
    refine (Multiset.Nodup.ext hnd U.nodup).mpr fun x ↦ ?_
    simp [U]

end GreedyExtension

/-! ### 3. Sharpness and `ZMod` Examples -/

section SharpnessAndBaseCases

/-- Sharpness of the `t - 1` exclusion in `HasTWeakPartialSum.exists_extend_inj`: for every
`t ≥ 2`, there exist `a : Fin (t - 1) → ℤ` satisfying `HasTWeakPartialSum t a` and
`S : Finset ℤ` with `0 ∉ S` and `S.card = t - 1` (one below `1 + (t - 1)`) such that no
extension `b : Fin 1 → ℤ` taking values in `S` preserves `HasTWeakPartialSum t`. -/
theorem exists_not_extend_hasTWeakPartialSum_int {t : ℕ} (ht : 2 ≤ t) :
    ∃ (a : Fin (t - 1) → ℤ) (S : Finset ℤ),
      HasTWeakPartialSum t a ∧ (0 : ℤ) ∉ S ∧ S.card = t - 1 ∧
        ∀ b : Fin 1 → ℤ, (∀ j, b j ∈ S) → ¬ HasTWeakPartialSum t (Fin.append a b) := by
  let a : Fin (t - 1) → ℤ := fun _ ↦ 1
  let S : Finset ℤ := (Finset.Ico 1 t).image (fun k : ℕ ↦ -(k : ℤ))
  have hprefix_a : ∀ i : Fin ((t - 1) + 1), prefixSum a i = (i.val : ℤ) := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prefixSum_mk_succ, ih (Nat.lt_of_succ_lt hk)]
      simp [a, Nat.cast_add]
  refine ⟨a, S, ?_, ?_, ?_, ?_⟩
  · rw [hasTWeakPartialSum_iff]
    intro i j hij _ hEq
    rw [hprefix_a, hprefix_a] at hEq
    have hval : i.val = j.val := Int.ofNat.inj hEq
    exact hij.ne (Fin.ext hval)
  · intro h0
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h0
    have hk_le := (Finset.mem_Ico.mp hk).1
    omega
  · rw [Finset.card_image_of_injective _ (fun x y hxy ↦ by omega), Nat.card_Ico]
  · intro b hbS hweak
    obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp (hbS 0)
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkt : k < t := (Finset.mem_Ico.mp hk).2
    let i : Fin (t - 1 + 1 + 1) := ⟨(t - 1) - k, by omega⟩
    let j : Fin (t - 1 + 1 + 1) := Fin.last (t - 1 + 1)
    have hij : i < j := by change (t - 1) - k < t - 1 + 1; omega
    have hle : j.val - i.val ≤ t := by change (t - 1 + 1) - ((t - 1) - k) ≤ t; omega
    have hpi : prefixSum (Fin.append a b) i = ((t - 1 : ℕ) : ℤ) - (k : ℤ) := by
      let i₀ : Fin ((t - 1) + 1) := ⟨(t - 1) - k, by omega⟩
      have hi₀ := prefixSum_append_left a b i₀
      have hi_eq : (⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt
          (Nat.add_le_add_right (Nat.le_add_right (t - 1) 1) 1)⟩ :
          Fin (t - 1 + 1 + 1)) = i := rfl
      rw [hi_eq] at hi₀
      rw [hi₀, hprefix_a]
      change (((t - 1) - k : ℕ) : ℤ) = ((t - 1 : ℕ) : ℤ) - (k : ℤ)
      omega
    have hpj : prefixSum (Fin.append a b) j = ((t - 1 : ℕ) : ℤ) - (k : ℤ) := by
      have hj₀ := prefixSum_append_right a b (Fin.last 1)
      have hj_eq : (⟨(t - 1) + (Fin.last 1).val, by omega⟩ : Fin (t - 1 + 1 + 1)) = j :=
        Fin.ext (by simp [j])
      rw [hj_eq] at hj₀
      rw [hj₀, hprefix_a, prefixSum_last_eq_list_sum]
      simp only [Fin.val_last, List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.sum_cons,
        List.sum_nil, add_zero]
      rw [← hkb]
      ring
    exact (hasTWeakPartialSum_iff t (Fin.append a b)).mp hweak i j hij hle (hpi.trans hpj.symm)

/-- Sharpness in `ZMod 3` of the `t - 1` margin in
`IsAddTWeakMultisetSequencing.exists_extend_finset`: for `t = 2`, `M = {1}`, `a = ![1]`, and
`S = {2} ⊆ ZMod 3 \ {0}` (so `S.card = 1 < 1 + (2 - 1)`), no subset `U ⊆ S` of cardinality `1`
extends `M` to a `2`-weakly sequenceable multiset. -/
theorem not_exists_extend_finset_zmod_three :
    IsAddTWeakMultisetSequencing 2 ({(1 : ZMod 3)} : Multiset (ZMod 3)) ![1] ∧
    (0 : ZMod 3) ∉ ({(2 : ZMod 3)} : Finset (ZMod 3)) ∧
    ({(2 : ZMod 3)} : Finset (ZMod 3)).card = 1 ∧
    ¬ ∃ U ⊆ ({(2 : ZMod 3)} : Finset (ZMod 3)), U.card = 1 ∧
        ∃ c : Fin 2 → ZMod 3,
          IsAddTWeakMultisetSequencing 2 ({(1 : ZMod 3)} + U.val) c := by
  refine ⟨(isAddTWeakMultisetSequencing_iff 2 _ _).mpr ⟨rfl, ?_⟩, by decide, by decide, ?_⟩
  · rw [hasTWeakPartialSum_iff]
    intro i j hij _
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · decide
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · rintro ⟨U, hUS, hUcard, c, hc⟩
    have hUeq : U = {(2 : ZMod 3)} :=
      Finset.eq_of_subset_of_card_le hUS (by simp [hUcard])
    subst hUeq
    have hsum : prefixSum c (2 : Fin 3) = 0 := by
      change prefixSum c (Fin.last 2) = 0
      rw [prefixSum_last_eq_list_sum, ← Multiset.sum_coe, hc.multiset_eq]
      decide
    exact (hasTWeakPartialSum_iff 2 c).mp hc.hasTWeakPartialSum 0 2
      (by decide) (by decide) hsum.symm

/-- In `ZMod 7`, `{1, 2, 3}` avoids all nonempty duplicate-free sublists of length at most `3`
summing to `0`. -/
theorem forall_nodup_sum_ne_zero_zmod_seven :
    ∀ L : List (ZMod 7), L.Nodup → (∀ x ∈ L, x ∈ ({1, 2, 3} : Finset (ZMod 7))) →
      1 ≤ L.length → L.length ≤ 3 → L.sum ≠ 0 := by
  intro L hnd hmem h1 h3
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, L'⟩⟩⟩⟩
  · simp at h1
  · have hx := hmem x List.mem_cons_self
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · have hx := hmem x List.mem_cons_self
    have hy := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      · revert hnd; decide
  · have hx := hmem x List.mem_cons_self
    have hy := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
    have hz := hmem z (List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      · revert hnd; decide
  · simp only [List.length_cons] at h3
    omega

/-- `{1, 2, 3} ⊆ ZMod 7` is additively $3$-weakly subset-sequenceable. -/
theorem isAddTWeakSubsetSequenceable_zmod_seven :
    IsAddTWeakSubsetSequenceable 3 (({1, 2, 3} : Finset (ZMod 7)) : Set (ZMod 7)) :=
  isAddTWeakSubsetSequenceable_of_forall_nodup_sum_ne_zero 3 _
    forall_nodup_sum_ne_zero_zmod_seven

/-- `{1, 2, 3} ⊆ ZMod 6` is additively $2$-weakly subset-sequenceable. -/
theorem isAddTWeakSubsetSequenceable_zmod_six :
    IsAddTWeakSubsetSequenceable 2 (({1, 2, 3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
  refine isAddTWeakSubsetSequenceable_of_forall_nodup_sum_ne_zero 2 _ ?_
  intro L hnd hmem h1 h2
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, L'⟩⟩⟩
  · simp at h1
  · have hx := hmem x List.mem_cons_self
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · have hx := hmem x List.mem_cons_self
    have hy := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      · revert hnd; decide
  · simp only [List.length_cons] at h2
    omega

/-- Counterexample in `ZMod 6`: `[1, 2, 3]` is a duplicate-free list in `{1, 2, 3}` of length
`3` summing to `0`. -/
theorem not_forall_nodup_sum_ne_zero_zmod_six :
    ¬ (∀ L : List (ZMod 6), L.Nodup → (∀ x ∈ L, x ∈ ({1, 2, 3} : Finset (ZMod 6))) →
      1 ≤ L.length → L.length ≤ 3 → L.sum ≠ 0) := by
  intro h
  exact h [1, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)

end SharpnessAndBaseCases

end Sequenceable
