module

public import PaperLib.Optimization.AdaptiveSubmodular.IndepFamily
public import PaperLib.Combinatorics.Matroid.BasisExchange

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite

/-!
# The Calinescu–Chekuri–Pál–Vondrák Partition Theorem and Partition Matroids

This module establishes the Calinescu–Chekuri–Pál–Vondrák (2007) Partition Theorem for
$k$-bounded independence families (`AdaptiveSubmodular.IsKIndepFamily`), its cardinality bound and
insertion-chain, empty-chain, and list-prefix specializations, and the canonical `1`-boundedness
of partition matroids (`Matroid.partitionMatroid` and finite `Finset` partitions) under standard
Lean axioms:

1. **Partition Theorem (`exists_partition_of_isKIndepFamily`)**: along any independent chain
   `∅ = S 0 ⊆ S 1 ⊆ ⋯ ⊆ S b ∈ ℐ` growing by at most one element at each step, any independent
   set `Sstar ∈ ℐ` against which `S b` is locally maximal admits a partition `(M t)_{t : Fin b}`
   into at most `b` blocks of cardinality at most `k` such that `insert x (S t.val) ∈ ℐ` for
   every `t : Fin b` and `x ∈ M t`. The proof applies Hall's Marriage Theorem
   (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) to `T x ×ˢ Finset.univ` and invokes
   the $k$-boundedness ratio bound at the earliest incompatible prefix `S j`.
2. **Specializations (`card_le_mul_of_isKIndepFamily`,
   `exists_partition_of_isKIndepFamily_insert`,
   `eq_empty_of_isHereditaryFamily_forall_insert_notMem`,
   `exists_partition_of_isKIndepFamily_zero`, `exists_partition_of_list`)**: the global
   cardinality bound `Sstar.card ≤ b * k`, single-element insertion chains
   `S (t + 1) = insert e (S t)`, the `b = 0` empty-chain case (requiring only
   `IsHereditaryFamily ℐ`), and prefixes `(L.take t.val).toFinset` of an independent list `L`.
3. **Partition matroids (`isKIndepFamily_partitionMatroid`, `isKIndepFamily_finsetPartition`)**:
   every `Matroid.partitionMatroid E' P d hP` and every finite `Finset`-partition capacity family
   forms a `1`-bounded independence family.

## Main declarations

* `AdaptiveSubmodular.exists_partition_of_isKIndepFamily`: the Calinescu–Chekuri–Pál–Vondrák
  Partition Theorem for `IsKIndepFamily k ℐ`.
* `AdaptiveSubmodular.card_le_mul_of_isKIndepFamily`: cardinality corollary `Sstar.card ≤ b * k`.
* `AdaptiveSubmodular.exists_partition_of_isKIndepFamily_insert`: single-element insertion-chain
  specialization.
* `AdaptiveSubmodular.eq_empty_of_isHereditaryFamily_forall_insert_notMem`,
  `AdaptiveSubmodular.exists_partition_of_isKIndepFamily_zero`: empty-chain (`b = 0`)
  specializations.
* `AdaptiveSubmodular.exists_partition_of_list`: list-prefix specialization along
  `(L.take t.val).toFinset`.
* `AdaptiveSubmodular.isKIndepFamily_partitionMatroid`: `1`-boundedness of
  `Matroid.partitionMatroid E' P d hP`.
* `AdaptiveSubmodular.isKIndepFamily_finsetPartition`: `1`-boundedness of finite pairwise-disjoint
  `Finset` partition capacity families, bridged to `Matroid.partitionMatroid`.

## References

* Shaojie Tang, *Robust Adaptive Submodular Maximization*, arXiv:2107.11333 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace AdaptiveSubmodular

open scoped Function

private lemma card_le_of_chain {E : Type*} [DecidableEq E] {b : ℕ} (S : ℕ → Finset E)
    (hS0 : S 0 = ∅) (hSmono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ b → S i ⊆ S j)
    (hSstep : ∀ t < b, (S (t + 1) \ S t).card ≤ 1) :
    ∀ j ≤ b, (S j).card ≤ j := by
  intro j hj
  induction j with
  | zero => simp [hS0]
  | succ j ih =>
    have hsub : S j ⊆ S (j + 1) := hSmono (Nat.le_succ j) hj
    have hunion : S (j + 1) = S j ∪ (S (j + 1) \ S j) :=
      (Finset.union_sdiff_of_subset hsub).symm
    calc
      (S (j + 1)).card = (S j ∪ (S (j + 1) \ S j)).card := congrArg Finset.card hunion
      _ ≤ (S j).card + (S (j + 1) \ S j).card := Finset.card_union_le _ _
      _ ≤ j + 1 := Nat.add_le_add (ih (Nat.le_of_succ_le hj)) (hSstep j hj)

/-- **Calinescu–Chekuri–Pál–Vondrák (2007) Partition Theorem**: in a `k`-bounded independence
family `ℐ`, given a chain `∅ = S 0 ⊆ ⋯ ⊆ S b ∈ ℐ` growing by at most one element per step and an
independent set `Sstar ∈ ℐ` such that no `x ∈ Sstar \ S b` can be inserted into `S b`, there
exists a family `M : Fin b → Finset E` partitioning `Sstar` with `(M t).card ≤ k` and
`insert x (S t.val) ∈ ℐ` for all `t : Fin b` and `x ∈ M t`. -/
theorem exists_partition_of_isKIndepFamily {E : Type*} [DecidableEq E]
    {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ)
    {b : ℕ} (S : ℕ → Finset E) (hS0 : S 0 = ∅)
    (hSmono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ b → S i ⊆ S j)
    (hSstep : ∀ t < b, (S (t + 1) \ S t).card ≤ 1)
    (hSb : S b ∈ ℐ) {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar \ S b, insert x (S b) ∉ ℐ) :
    ∃ M : Fin b → Finset E,
      (∀ t, M t ⊆ Sstar) ∧
      Pairwise (Disjoint on M) ∧
      Finset.univ.biUnion M = Sstar ∧
      (∀ t, (M t).card ≤ k) ∧
      ∀ t : Fin b, ∀ x ∈ M t, insert x (S t.val) ∈ ℐ := by
  classical
  let T : ↑Sstar → Finset (Fin b) :=
    fun x ↦ Finset.univ.filter (fun t : Fin b ↦ insert x.val (S t.val) ∈ ℐ)
  let N : ↑Sstar → Finset (Fin b × Fin k) :=
    fun x ↦ T x ×ˢ (Finset.univ : Finset (Fin k))
  have hHall : ∀ s : Finset ↑Sstar, s.card ≤ (s.biUnion N).card := by
    intro s
    let I : Finset (Fin b) := s.biUnion T
    have hbiN : s.biUnion N = I ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext ⟨t, r⟩
      simp only [N, I, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true]
    have hNcard : (s.biUnion N).card = k * I.card := by
      rw [hbiN, Finset.card_product, Finset.card_fin, mul_comm]
    let A : Finset E := s.image Subtype.val
    have hAcard : A.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
    have hAS : A ⊆ Sstar := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have hAℐ : A ∈ ℐ := hk.isHereditaryFamily.subset hAS hSstar
    have hex_j : ∃ j ≤ b, j ≤ I.card ∧ ∀ x ∈ A \ S j, insert x (S j) ∉ ℐ := by
      by_cases hI : I = Finset.univ
      · refine ⟨b, le_rfl, ?_, fun x hx ↦ ?_⟩
        · rw [hI, Finset.card_univ, Fintype.card_fin]
        · have hx' := Finset.mem_sdiff.mp hx
          exact hMax x (Finset.mem_sdiff.mpr ⟨hAS hx'.1, hx'.2⟩)
      · have hUne : (Finset.univ \ I).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hI (Finset.eq_univ_iff_forall.mpr fun t ↦ hsub (Finset.mem_univ t))
        let t₀ : Fin b := (Finset.univ \ I).min' hUne
        have ht₀_mem : t₀ ∈ Finset.univ \ I := Finset.min'_mem _ hUne
        have ht₀_notI : t₀ ∉ I := (Finset.mem_sdiff.mp ht₀_mem).2
        refine ⟨t₀.val, t₀.isLt.le, ?_, fun x hx ↦ ?_⟩
        · have hIio_sub : Finset.Iio t₀ ⊆ I := by
            intro t ht
            by_contra htI
            have hle : t₀ ≤ t :=
              Finset.min'_le _ t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htI⟩)
            exact (not_le_of_gt (Finset.mem_Iio.mp ht)) hle
          calc
            t₀.val = (Finset.Iio t₀).card := (Fin.card_Iio t₀).symm
            _ ≤ I.card := Finset.card_le_card hIio_sub
        · intro hins
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
          obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp hxA
          have hyT : t₀ ∈ T y := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hins⟩
          exact ht₀_notI (Finset.mem_biUnion.mpr ⟨y, hys, hyT⟩)
    obtain ⟨j, hjb, hjI, hmaxA⟩ := hex_j
    have hSjℐ : S j ∈ ℐ := hk.isHereditaryFamily.subset (hSmono hjb le_rfl) hSb
    have hBaseSj : IsBaseOf ℐ (A ∪ S j) (S j) := by
      refine hk.isHereditaryFamily.isBaseOf_of_forall_insert_notMem hSjℐ
        Finset.subset_union_right fun x hx hun ↦ ?_
      exact hmaxA x (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_right hun, hun⟩)
    obtain ⟨B, hAB, hBaseB⟩ := hk.isHereditaryFamily.exists_isBaseOf_superset hAℐ
      (Finset.subset_union_left : A ⊆ A ∪ S j)
    have hAle : A.card ≤ k * (S j).card :=
      (Finset.card_le_card hAB).trans (hk.card_le_mul_card hBaseB hBaseSj)
    have hSj_card : (S j).card ≤ j := card_le_of_chain S hS0 hSmono hSstep j hjb
    calc
      s.card = A.card := hAcard.symm
      _ ≤ k * (S j).card := hAle
      _ ≤ k * j := Nat.mul_le_mul_left k hSj_card
      _ ≤ k * I.card := Nat.mul_le_mul_left k hjI
      _ = (s.biUnion N).card := hNcard.symm
  obtain ⟨f, hfinj, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  let M : Fin b → Finset E :=
    fun t ↦ (Finset.univ.filter (fun x : ↑Sstar ↦ (f x).1 = t)).image Subtype.val
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro t y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact x.property
  · intro t₁ t₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_image.mp hy₂
    have hsub : x₁ = x₂ := Subtype.ext hxEq.symm
    have hft₁ : (f x₁).1 = t₁ := (Finset.mem_filter.mp hx₁).2
    have hft₂ : (f x₂).1 = t₂ := (Finset.mem_filter.mp hx₂).2
    exact hne (hft₁.symm.trans (congrArg (fun z ↦ (f z).1) hsub |>.trans hft₂))
  · refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.biUnion_subset.mpr fun t _ y hy ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact x.property
    · intro y hy
      let x : ↑Sstar := ⟨y, hy⟩
      refine Finset.mem_biUnion.mpr
        ⟨(f x).1, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  · intro t
    let B : Finset ↑Sstar := Finset.univ.filter (fun x : ↑Sstar ↦ (f x).1 = t)
    have hMB : (M t).card = B.card := Finset.card_image_of_injective B Subtype.coe_injective
    let g : ↑B → Fin k := fun x ↦ (f x.val).2
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ hgx
      have h1 : (f x₁.val).1 = t := (Finset.mem_filter.mp x₁.property).2
      have h2 : (f x₂.val).1 = t := (Finset.mem_filter.mp x₂.property).2
      have hprod : f x₁.val = f x₂.val := Prod.ext (h1.trans h2.symm) hgx
      exact Subtype.ext (hfinj hprod)
    have hB_le : B.card ≤ k := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
    exact hMB.trans_le hB_le
  · intro t y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hft : (f x).1 = t := (Finset.mem_filter.mp hx).2
    have hfxN : f x ∈ N x := hfN x
    simp only [N, T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hfxN
    rw [← hft]
    exact hfxN.1

/-- Cardinality corollary of the Calinescu–Chekuri–Pál–Vondrák Partition Theorem:
`Sstar.card ≤ b * k`. -/
theorem card_le_mul_of_isKIndepFamily {E : Type*} [DecidableEq E]
    {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ)
    {b : ℕ} (S : ℕ → Finset E) (hS0 : S 0 = ∅)
    (hSmono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ b → S i ⊆ S j)
    (hSstep : ∀ t < b, (S (t + 1) \ S t).card ≤ 1)
    (hSb : S b ∈ ℐ) {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar \ S b, insert x (S b) ∉ ℐ) :
    Sstar.card ≤ b * k := by
  obtain ⟨M, _, _, hbiU, hcard, _⟩ :=
    exists_partition_of_isKIndepFamily hk S hS0 hSmono hSstep hSb hSstar hMax
  calc
    Sstar.card = (Finset.univ.biUnion M).card := by rw [hbiU]
    _ ≤ ∑ t : Fin b, (M t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin b, k := Finset.sum_le_sum fun t _ ↦ hcard t
    _ = b * k := by simp

/-- Partition Theorem specialized to single-element insertion chains
`∀ t < b, ∃ e : E, S (t + 1) = insert e (S t)`. -/
theorem exists_partition_of_isKIndepFamily_insert {E : Type*} [DecidableEq E]
    {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ)
    {b : ℕ} (S : ℕ → Finset E) (hS0 : S 0 = ∅)
    (hSstep : ∀ t < b, ∃ e : E, S (t + 1) = insert e (S t))
    (hSb : S b ∈ ℐ) {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar \ S b, insert x (S b) ∉ ℐ) :
    ∃ M : Fin b → Finset E,
      (∀ t, M t ⊆ Sstar) ∧
      Pairwise (Disjoint on M) ∧
      Finset.univ.biUnion M = Sstar ∧
      (∀ t, (M t).card ≤ k) ∧
      ∀ t : Fin b, ∀ x ∈ M t, insert x (S t.val) ∈ ℐ := by
  have hSmono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ b → S i ⊆ S j := by
    intro i j hij hjb
    induction j with
    | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hij
      subst hi0
      exact Finset.Subset.rfl
    | succ j ih =>
      rcases Nat.le_succ_iff.mp hij with hij' | rfl
      · obtain ⟨e, he⟩ := hSstep j hjb
        exact (ih hij' (Nat.le_of_succ_le hjb)).trans (he ▸ Finset.subset_insert e (S j))
      · exact Finset.Subset.rfl
  have hSdiff : ∀ t < b, (S (t + 1) \ S t).card ≤ 1 := by
    intro t ht
    obtain ⟨e, he⟩ := hSstep t ht
    rw [he]
    have hsub : insert e (S t) \ S t ⊆ {e} := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      rcases Finset.mem_insert.mp hx'.1 with rfl | hxS
      · exact Finset.mem_singleton_self _
      · exact (hx'.2 hxS).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  exact exists_partition_of_isKIndepFamily hk S hS0 hSmono hSdiff hSb hSstar hMax

/-- If `hℐ : IsHereditaryFamily ℐ`, `Sstar ∈ ℐ`, and no element `x ∈ Sstar` satisfies
`insert x ∅ ∈ ℐ`, then `Sstar = ∅`. -/
theorem eq_empty_of_isHereditaryFamily_forall_insert_notMem {E : Type*} [DecidableEq E]
    {ℐ : Set (Finset E)} (hℐ : IsHereditaryFamily ℐ) {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar, insert x ∅ ∉ ℐ) : Sstar = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hsing : insert x ∅ ⊆ Sstar := Finset.singleton_subset_iff.mpr hx
  exact hMax x hx (hℐ.subset hsing hSstar)

/-- Empty-chain (`b = 0`) specialization of the Partition Theorem. -/
theorem exists_partition_of_isKIndepFamily_zero {E : Type*} [DecidableEq E]
    {ℐ : Set (Finset E)} (hℐ : IsHereditaryFamily ℐ) {k : ℕ}
    {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar \ ∅, insert x ∅ ∉ ℐ) :
    ∃ M : Fin 0 → Finset E,
      (∀ t, M t ⊆ Sstar) ∧
      Pairwise (Disjoint on M) ∧
      Finset.univ.biUnion M = Sstar ∧
      (∀ t, (M t).card ≤ k) ∧
      ∀ t : Fin 0, ∀ x ∈ M t, insert x ∅ ∈ ℐ := by
  have hSstar0 : Sstar = ∅ :=
    eq_empty_of_isHereditaryFamily_forall_insert_notMem hℐ hSstar fun x hx ↦
      hMax x (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_empty x⟩)
  refine ⟨Fin.elim0, fun t ↦ t.elim0, fun t₁ _ ↦ t₁.elim0, ?_, fun t ↦ t.elim0,
    fun t ↦ t.elim0⟩
  simp [hSstar0]

/-- List-prefix specialization of the Calinescu–Chekuri–Pál–Vondrák Partition Theorem: for any
list `L : List E` with `L.toFinset ∈ ℐ` and `Sstar ∈ ℐ` maximal against `L.toFinset`, `Sstar`
partitions into `(M t)_{t : Fin L.length}` of size `≤ k` compatible with the list prefixes
`(L.take t.val).toFinset`. -/
theorem exists_partition_of_list {E : Type*} [DecidableEq E]
    {k : ℕ} {ℐ : Set (Finset E)} (hk : IsKIndepFamily k ℐ)
    (L : List E) (hL : L.toFinset ∈ ℐ) {Sstar : Finset E} (hSstar : Sstar ∈ ℐ)
    (hMax : ∀ x ∈ Sstar \ L.toFinset, insert x L.toFinset ∉ ℐ) :
    ∃ M : Fin L.length → Finset E,
      (∀ t, M t ⊆ Sstar) ∧
      Pairwise (Disjoint on M) ∧
      Finset.univ.biUnion M = Sstar ∧
      (∀ t, (M t).card ≤ k) ∧
      ∀ t : Fin L.length, ∀ x ∈ M t, insert x (L.take t.val).toFinset ∈ ℐ := by
  let S : ℕ → Finset E := fun t ↦ (L.take t).toFinset
  have hS0 : S 0 = ∅ := by simp [S]
  have hSmono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ L.length → S i ⊆ S j := by
    intro i j hij _ x hx
    dsimp only [S] at hx ⊢
    rw [List.mem_toFinset] at hx ⊢
    exact (List.take_prefix_take_left (l := L) hij).subset hx
  have hSstep : ∀ t < L.length, (S (t + 1) \ S t).card ≤ 1 := by
    intro t ht
    have hsub : S (t + 1) \ S t ⊆ {L[t]} := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      have hxmem : x ∈ L.take (t + 1) := List.mem_toFinset.mp hx'.1
      rw [List.mem_iff_getElem] at hxmem
      obtain ⟨i, hi, hxi⟩ := hxmem
      rw [List.length_take] at hi
      rw [List.getElem_take] at hxi
      by_cases hit : i < t
      · exfalso
        apply hx'.2
        dsimp only [S]
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact hxi⟩
      · have hieq : i = t := by omega
        subst hieq
        exact Finset.mem_singleton.mpr hxi.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hSb : S L.length ∈ ℐ := by simpa [S] using hL
  have hMax' : ∀ x ∈ Sstar \ S L.length, insert x (S L.length) ∉ ℐ := by
    simpa [S] using hMax
  exact exists_partition_of_isKIndepFamily hk S hS0 hSmono hSstep hSb hSstar hMax'

/-- Every partition matroid `Matroid.partitionMatroid E' P d hP` defines a `1`-bounded
independence family via its finite independent subsets. -/
theorem isKIndepFamily_partitionMatroid {E ι : Type*} (E' : Set E) (P : ι → Set E) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) :
    IsKIndepFamily 1 {S : Finset E | (Matroid.partitionMatroid E' P d hP).Indep (S : Set E)} :=
  isKIndepFamily_matroid (Matroid.partitionMatroid E' P d hP)

/-- Every finite pairwise-disjoint `Finset` partition `(part z)_{z : Fin b}` with capacities
`(cap z)_{z : Fin b}` induces a `1`-bounded independence family
`{S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z}`, obtained
by bridging to `Matroid.partitionMatroid`. -/
theorem isKIndepFamily_finsetPartition {E : Type*} [DecidableEq E] {b : ℕ}
    (part : Fin b → Finset E) (cap : Fin b → ℕ) (hdisj : Pairwise (Disjoint on part)) :
    IsKIndepFamily 1
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z} := by
  let E' : Set E := (Finset.univ.biUnion part : Finset E)
  let P : Fin b → Set E := fun z ↦ (part z : Set E)
  have hP : Pairwise (Disjoint on P) := fun i j hij ↦ Finset.disjoint_coe.mpr (hdisj hij)
  have hcov : E' ⊆ ⋃ z, P z := by
    intro x hx
    simp only [E', Finset.coe_biUnion, Finset.mem_univ, Set.mem_iUnion, exists_true_left,
      Finset.mem_coe] at hx
    rcases hx with ⟨z, hxz⟩
    exact Set.mem_iUnion.mpr ⟨z, hxz⟩
  have heq :
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z} =
        {S : Finset E | (Matroid.partitionMatroid E' P cap hP).Indep (S : Set E)} := by
    ext S
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matroid.partitionMatroid_indep_iff_of_subset hcov]
    refine and_congr Finset.coe_subset.symm (forall_congr' fun z ↦ ?_)
    have hcard : ((S : Set E) ∩ P z).encard = ((S ∩ part z).card : ℕ∞) := by
      have hset : (S : Set E) ∩ P z = ((S ∩ part z : Finset E) : Set E) := by
        simp [P, Finset.coe_inter]
      rw [hset]
      exact Set.encard_coe_eq_coe_finsetCard _
    rw [hcard, Nat.cast_le]
  rw [heq]
  exact isKIndepFamily_partitionMatroid E' P cap hP

end AdaptiveSubmodular
