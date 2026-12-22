module

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Flag $f$- and $h$-Vectors and Label-Independence of Descent Sets

This module develops Stanley's flag $f$-vector and flag $h$-vector of a finite partially ordered
set (`Order.flagFCount` and `Order.flagHCount`), proves the bijection and enumerative identity
equating the number of permutations in the Jordan–Hölder set $\mathcal{L}(P, \omega)$ whose
descent set is contained in $S$ with the flag $f$-number $\alpha_P(\{s + 1 : s \in S\})$ for any
natural labeling $\omega$, and deduces the subset Möbius formula for fixed-descent fibers,
nonnegativity of the flag $h$-vector, label-independence of fixed-descent Jordan–Hölder fibers,
and order-isomorphism invariance with explicit equivalences on Jordan–Hölder fibers and linear
extensions.

## Main declarations

- `Order.flagFCount`, `Order.flagFCount_empty`, `Order.flagFCount_insert_zero`,
  `Order.flagFCount_insert_card`, `OrderIso.lowerSetChainEquiv`, `OrderIso.flagFCount_eq`:
  the flag $f$-number $\alpha_P(K)$ counting monotone chains of lower sets of $P$ of sizes $K$,
  boundary evaluations, and order-isomorphism invariance.
- `Order.flagHCount`, `Order.flagHCount_empty`, `OrderIso.flagHCount_eq`,
  `Order.flagFCount_eq_sum_flagHCount`: the flag $h$-number
  $\beta_P(K) = \sum_{L \subseteq K} (-1)^{|K| - |L|} \alpha_P(L)$, its order-isomorphism
  invariance, and inverse Boolean Möbius expansion.
- `Order.jordanHolderSetDescentSubsetEquivLowerSetChain`,
  `Order.card_jordanHolderSet_descentSet_subset`,
  `Order.card_jordanHolderSet_descentSet_subset_filter`: Stanley's bijection and cumulative
  descent identity $|\{\sigma \in \mathcal{L}(P, \omega) : \mathrm{Des}(\sigma) \subseteq S\}| =
  \alpha_P(\{s + 1 : s \in S\})$.
- `Order.cast_card_jordanHolderSet_descentSet_eq_flagHCount`, `Order.flagHCount_nonneg`,
  `Order.card_jordanHolderSet_descentSet_eq_of_isNaturalLabeling`,
  `Order.card_jordanHolderSet_descentSet_eq_of_orderIso`,
  `Order.equivJordanHolderSetDescentSetOfOrderIso`,
  `Order.linearExtensionDescentSetEquivJordanHolderSet`,
  `Order.equivLinearExtensionDescentSetOfOrderIso`: fixed-descent fiber formula via `flagHCount`,
  nonnegativity of the flag $h$-vector, label-independence, and order-isomorphism equivalences.
- `Order.diamondRowLabeling`, `Order.diamondColLabeling`,
  `Order.card_jordanHolderSet_diamond_row_singleton_one`,
  `Order.card_jordanHolderSet_diamond_col_singleton_one`: non-vacuity witnesses on the non-chain
  diamond poset `Fin 2 × Fin 2` comparing row-major and column-major natural labelings.

## References

* Alexander Lazar, Svante Linusson, *Set-Valued Catalan Combinatorics*, arXiv:2410.04860 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Flag $f$-vector and flag $h$-vector -/

section FlagFHVector

/-- The flag $f$-number $\alpha_P(K)$ of a finite partial order $P$ at a finite index set
$K \subseteq \mathbb{N}$: the number of monotone maps $I : K \to \mathrm{Finset}\, P$ such that
each $I(k)$ is a lower set of cardinality $k$. -/
noncomputable def flagFCount (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) : ℕ := by
  classical
  exact Fintype.card {I : ↥K → Finset P //
    Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val}

/-- Definitional characterization of `Order.flagFCount`. -/
theorem flagFCount_def (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) :
    flagFCount P K =
      Nat.card {I : ↥K → Finset P //
        Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} := by
  classical
  unfold flagFCount
  exact Nat.card_eq_fintype_card.symm

/-- At the empty index set, `Order.flagFCount P ∅` equals `1`. -/
@[simp, grind =] theorem flagFCount_empty (P : Type*) [PartialOrder P] [Fintype P] :
    flagFCount P ∅ = 1 := by
  rw [flagFCount_def]
  have : Unique {I : ↥(∅ : Finset ℕ) → Finset P //
      Monotone I ∧ ∀ k, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} :=
    { default := ⟨isEmptyElim, fun a ↦ isEmptyElim a, fun k ↦ isEmptyElim k⟩
      uniq := fun x ↦ Subtype.ext (funext fun k ↦ isEmptyElim k) }
  exact Nat.card_unique

private def lowerSetChainInsertZeroEquiv {P : Type*} [PartialOrder P] {K : Finset ℕ}
    (h0 : 0 ∉ K) :
    {I : ↥K → Finset P // Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} ≃
      {I : ↥(insert 0 K) → Finset P //
        Monotone I ∧ ∀ k : ↥(insert 0 K), IsLowerSet (I k : Set P) ∧ (I k).card = k.val} where
  toFun I :=
    ⟨fun k ↦ if hk : k.val ∈ K then I.val ⟨k.val, hk⟩ else ∅,
      ⟨fun a b hab ↦ by
        by_cases ha : a.val ∈ K
        · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ ha)
          have hb_ne : b.val ≠ 0 := by change a.val ≤ b.val at hab; omega
          have hb : b.val ∈ K := (Finset.mem_insert.mp b.property).resolve_left hb_ne
          simp only [ha, hb, ↓reduceDIte]
          exact I.property.1 hab
        · simp only [ha, ↓reduceDIte]
          exact Finset.empty_subset _,
      fun k ↦ by
        by_cases hk : k.val ∈ K
        · simp only [hk, ↓reduceDIte]
          exact I.property.2 ⟨k.val, hk⟩
        · have hk0 : k.val = 0 := (Finset.mem_insert.mp k.property).resolve_right hk
          simp only [hk, ↓reduceDIte]
          simp [hk0, isLowerSet_empty]⟩⟩
  invFun I :=
    ⟨fun k ↦ I.val ⟨k.val, Finset.mem_insert_of_mem k.property⟩,
      ⟨fun _ _ hab ↦ I.property.1 hab, fun k ↦ I.property.2 ⟨k.val, Finset.mem_insert_of_mem
          k.property⟩⟩⟩
  left_inv I := by ext k x; simp [k.property]
  right_inv I := by
    ext k x
    dsimp only
    by_cases hk : k.val ∈ K
    · simp [hk]
    · have hk0 : k.val = 0 := (Finset.mem_insert.mp k.property).resolve_right hk
      have hemp : I.val k = ∅ := Finset.card_eq_zero.mp ((I.property.2 k).2.trans hk0)
      simp only [hk, ↓reduceDIte, hemp]

/-- Adjoining `0` to `K` leaves `Order.flagFCount P K` unchanged, since `∅` is the unique lower
set of cardinality `0`. -/
@[simp] theorem flagFCount_insert_zero (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) :
    flagFCount P (insert 0 K) = flagFCount P K := by
  by_cases h0 : 0 ∈ K
  · rw [Finset.insert_eq_of_mem h0]
  · rw [flagFCount_def, flagFCount_def]
    exact (Nat.card_congr (lowerSetChainInsertZeroEquiv h0)).symm

private def lowerSetChainInsertCardEquiv {P : Type*} [PartialOrder P] [Fintype P] {K : Finset ℕ}
    (hn : Fintype.card P ∉ K) :
    {I : ↥K → Finset P // Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} ≃
      {I : ↥(insert (Fintype.card P) K) → Finset P //
        Monotone I ∧ ∀ k : ↥(insert (Fintype.card P) K),
          IsLowerSet (I k : Set P) ∧ (I k).card = k.val} where
  toFun I :=
    ⟨fun k ↦ if hk : k.val ∈ K then I.val ⟨k.val, hk⟩ else Finset.univ,
      ⟨fun a b hab ↦ by
        by_cases hb : b.val ∈ K
        · have hb_le : b.val ≤ Fintype.card P := by
            rw [← (I.property.2 ⟨b.val, hb⟩).2]
            exact Finset.card_le_univ _
          have hb_ne : b.val ≠ Fintype.card P := fun h ↦ hn (h ▸ hb)
          have ha_ne : a.val ≠ Fintype.card P := by change a.val ≤ b.val at hab; omega
          have ha : a.val ∈ K := (Finset.mem_insert.mp a.property).resolve_left ha_ne
          simp only [ha, hb, ↓reduceDIte]
          exact I.property.1 hab
        · simp only [hb, ↓reduceDIte]
          exact Finset.subset_univ _,
      fun k ↦ by
        by_cases hk : k.val ∈ K
        · simp only [hk, ↓reduceDIte]
          exact I.property.2 ⟨k.val, hk⟩
        · have hkn : k.val = Fintype.card P := (Finset.mem_insert.mp k.property).resolve_right hk
          simp only [hk, ↓reduceDIte]
          simp [hkn, isLowerSet_univ]⟩⟩
  invFun I :=
    ⟨fun k ↦ I.val ⟨k.val, Finset.mem_insert_of_mem k.property⟩,
      ⟨fun _ _ hab ↦ I.property.1 hab, fun k ↦ I.property.2 ⟨k.val, Finset.mem_insert_of_mem
          k.property⟩⟩⟩
  left_inv I := by ext k x; simp [k.property]
  right_inv I := by
    ext k x
    dsimp only
    by_cases hk : k.val ∈ K
    · simp [hk]
    · have hkn : k.val = Fintype.card P := (Finset.mem_insert.mp k.property).resolve_right hk
      have huniv : I.val k = Finset.univ :=
        Finset.eq_univ_of_card (I.val k) ((I.property.2 k).2.trans hkn)
      simp only [hk, ↓reduceDIte, huniv]

/-- Adjoining `Fintype.card P` to `K` leaves `Order.flagFCount P K` unchanged, since `Finset.univ`
is the unique lower set of cardinality `|P|`. -/
@[simp] theorem flagFCount_insert_card (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) :
    flagFCount P (insert (Fintype.card P) K) = flagFCount P K := by
  by_cases hn : Fintype.card P ∈ K
  · rw [Finset.insert_eq_of_mem hn]
  · rw [flagFCount_def, flagFCount_def]
    exact (Nat.card_congr (lowerSetChainInsertCardEquiv hn)).symm

/-- If `K` contains an integer strictly exceeding `|P|`, then `Order.flagFCount P K = 0`. -/
theorem flagFCount_eq_zero_of_lt {P : Type*} [PartialOrder P] [Fintype P] {K : Finset ℕ}
    {m : ℕ} (hm : m ∈ K) (hlt : Fintype.card P < m) : flagFCount P K = 0 := by
  rw [flagFCount_def]
  have hemp : IsEmpty {I : ↥K → Finset P //
      Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} :=
    ⟨fun I ↦ by
      have hle : m ≤ Fintype.card P := by
        have hc : (I.val ⟨m, hm⟩).card = m := (I.property.2 ⟨m, hm⟩).2
        rw [← hc]
        exact Finset.card_le_univ _
      exact absurd hle (not_le_of_gt hlt)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- The flag $h$-number $\beta_P(K) = \sum_{L \subseteq K} (-1)^{|K| - |L|} \alpha_P(L)$ of a
finite partial order $P$ at a finite index set $K \subseteq \mathbb{N}$. -/
noncomputable def flagHCount (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) : ℤ :=
  ∑ L ∈ K.powerset, (-1 : ℤ) ^ (K.card - L.card) * (flagFCount P L : ℤ)

/-- Definitional characterization of `Order.flagHCount`. -/
theorem flagHCount_def (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) :
    flagHCount P K = ∑ L ∈ K.powerset, (-1 : ℤ) ^ (K.card - L.card) * (flagFCount P L : ℤ) := rfl

/-- At the empty index set, `Order.flagHCount P ∅` equals `1`. -/
@[simp, grind =] theorem flagHCount_empty (P : Type*) [PartialOrder P] [Fintype P] :
    flagHCount P ∅ = 1 := by simp [flagHCount_def]

end FlagFHVector

end Order

namespace OrderIso

/-- An order isomorphism `e : P ≃o Q` transports monotone chains of lower sets of sizes `K` in `P`
bijectively onto monotone chains of lower sets of sizes `K` in `Q`. -/
def lowerSetChainEquiv {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (K : Finset ℕ) :
    {I : ↥K → Finset P // Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} ≃
      {I : ↥K → Finset Q //
        Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set Q) ∧ (I k).card = k.val} where
  toFun I :=
    ⟨fun k ↦ (I.val k).map e.toEquiv.toEmbedding,
      ⟨fun _ _ hab ↦ Finset.map_subset_map.mpr (I.property.1 hab),
      fun k ↦ by
        refine ⟨?_, (Finset.card_map _).trans (I.property.2 k).2⟩
        rw [Finset.coe_map, Equiv.coe_toEmbedding]
        exact (I.property.2 k).1.image e⟩⟩
  invFun I :=
    ⟨fun k ↦ (I.val k).map e.symm.toEquiv.toEmbedding,
      ⟨fun _ _ hab ↦ Finset.map_subset_map.mpr (I.property.1 hab),
      fun k ↦ by
        refine ⟨?_, (Finset.card_map _).trans (I.property.2 k).2⟩
        rw [Finset.coe_map, Equiv.coe_toEmbedding]
        exact (I.property.2 k).1.image e.symm⟩⟩
  left_inv I := by ext k x; simp
  right_inv I := by ext k x; simp

@[simp, grind =] lemma coe_lowerSetChainEquiv_apply {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (K : Finset ℕ)
    (I : {I : ↥K → Finset P //
      Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set P) ∧ (I k).card = k.val}) (k : ↥K) :
    (e.lowerSetChainEquiv K I).val k = (I.val k).map e.toEquiv.toEmbedding := rfl

@[simp, grind =] lemma coe_lowerSetChainEquiv_symm_apply {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (K : Finset ℕ)
    (I : {I : ↥K → Finset Q //
      Monotone I ∧ ∀ k : ↥K, IsLowerSet (I k : Set Q) ∧ (I k).card = k.val}) (k : ↥K) :
    ((e.lowerSetChainEquiv K).symm I).val k = (I.val k).map e.symm.toEquiv.toEmbedding := rfl

/-- Order-isomorphic finite partial orders have identical flag $f$-numbers at every `K`. -/
theorem flagFCount_eq {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (K : Finset ℕ) :
    Order.flagFCount P K = Order.flagFCount Q K := by
  rw [Order.flagFCount_def, Order.flagFCount_def]; exact Nat.card_congr (e.lowerSetChainEquiv K)

/-- Order-isomorphic finite partial orders have identical flag $h$-numbers at every `K`. -/
theorem flagHCount_eq {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (K : Finset ℕ) :
    Order.flagHCount P K = Order.flagHCount Q K := by
  rw [Order.flagHCount_def, Order.flagHCount_def]
  exact Finset.sum_congr rfl fun L _ ↦ by rw [e.flagFCount_eq]

end OrderIso

namespace Order

section FlagFHVector

private lemma sum_powerset_sigma_powerset {α : Type*} [DecidableEq α] (S : Finset α)
    (w : Finset α → Finset α → ℤ) :
    (∑ x ∈ S.powerset.sigma Finset.powerset, w x.1 x.2) =
      ∑ Q ∈ S.powerset, ∑ D ∈ (S \ Q).powerset, w (D ∪ Q) Q := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 \ x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨R, Q⟩ hRQ
    rcases Finset.mem_sigma.mp hRQ with ⟨hRS, hQR⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hQR).trans (Finset.mem_powerset.mp hRS)),
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hRS) le_rfl)⟩
  · rintro ⟨R₁, Q₁⟩ h₁ ⟨R₂, Q₂⟩ h₂ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hdiff⟩
    have hdiff' : R₁ \ Q₁ = R₂ \ Q₁ := eq_of_heq hdiff
    have hQ₁ : Q₁ ⊆ R₁ := Finset.mem_powerset.mp (Finset.mem_sigma.mp h₁).2
    have hQ₂ : Q₁ ⊆ R₂ := Finset.mem_powerset.mp (Finset.mem_sigma.mp h₂).2
    have hR : R₁ = R₂ := by
      rw [← Finset.sdiff_union_of_subset hQ₁, hdiff', Finset.sdiff_union_of_subset hQ₂]
    subst hR
    rfl
  · rintro ⟨Q, D⟩ hQD
    rcases Finset.mem_sigma.mp hQD with ⟨hQS, hDS⟩
    have hQS' := Finset.mem_powerset.mp hQS
    have hDS' := Finset.mem_powerset.mp hDS
    have hdisj : Disjoint D Q :=
      Finset.disjoint_of_subset_left hDS' disjoint_sdiff_self_left
    refine ⟨⟨D ∪ Q, Q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hDS'.trans Finset.sdiff_subset) hQS'),
      Finset.mem_powerset.mpr Finset.subset_union_right⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_right hdisj))
  · rintro ⟨R, Q⟩ hRQ
    have hQR : Q ⊆ R := Finset.mem_powerset.mp (Finset.mem_sigma.mp hRQ).2
    dsimp only
    rw [Finset.sdiff_union_of_subset hQR]

private lemma mobius_inversion_powerset {α : Type*} (S : Finset α) (g : Finset α → ℤ) :
    (∑ R ∈ S.powerset, (-1 : ℤ) ^ (S.card - R.card) * ∑ Q ∈ R.powerset, g Q) = g S := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma',
    sum_powerset_sigma_powerset S (fun R Q ↦ (-1 : ℤ) ^ (S.card - R.card) * g Q)]
  have hinner : ∀ Q ∈ S.powerset,
      (∑ D ∈ (S \ Q).powerset, (-1 : ℤ) ^ (S.card - (D ∪ Q).card) * g Q) =
        if Q = S then g S else 0 := by
    intro Q hQS
    have hQS' : Q ⊆ S := Finset.mem_powerset.mp hQS
    have hrew : (∑ D ∈ (S \ Q).powerset, (-1 : ℤ) ^ (S.card - (D ∪ Q).card) * g Q) =
        g Q * ∑ D ∈ (S \ Q).powerset, (-1 : ℤ) ^ ((S \ Q).card - D.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hD' : D ⊆ S \ Q := Finset.mem_powerset.mp hD
      have hdisj : Disjoint D Q := Finset.disjoint_of_subset_left hD' disjoint_sdiff_self_left
      have hc1 : (S \ Q).card = S.card - Q.card := Finset.card_sdiff_of_subset hQS'
      have hc2 : (D ∪ Q).card = D.card + Q.card := Finset.card_union_of_disjoint hdisj
      have hle1 : D.card ≤ (S \ Q).card := Finset.card_le_card hD'
      have hle2 : Q.card ≤ S.card := Finset.card_le_card hQS'
      rw [show S.card - (D ∪ Q).card = (S \ Q).card - D.card by omega, mul_comm]
    rw [hrew]
    have hbin := Finset.sum_pow_mul_eq_add_pow (1 : ℤ) (-1 : ℤ) (S \ Q)
    simp only [one_pow, one_mul, add_neg_cancel] at hbin
    rw [hbin]
    by_cases hEq : Q = S
    · subst hEq; simp
    · have hdiff_ne : S \ Q ≠ ∅ := fun h ↦
        hEq (le_antisymm hQS' (Finset.sdiff_eq_empty_iff_subset.mp h))
      have hc : (S \ Q).card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hdiff_ne)
      simp [hEq, zero_pow hc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S.powerset S]
  simp

/-- Inverse Boolean Möbius identity recovering `Order.flagFCount P K` by summing
`Order.flagHCount P L` over all subsets `L ⊆ K`. -/
theorem flagFCount_eq_sum_flagHCount (P : Type*) [PartialOrder P] [Fintype P] (K : Finset ℕ) :
    (flagFCount P K : ℤ) = ∑ L ∈ K.powerset, flagHCount P L := by
  simp_rw [flagHCount_def]
  rw [Finset.sum_sigma',
    sum_powerset_sigma_powerset K (fun L M ↦ (-1 : ℤ) ^ (L.card - M.card) * (flagFCount P M : ℤ))]
  have hinner : ∀ M ∈ K.powerset,
      (∑ D ∈ (K \ M).powerset, (-1 : ℤ) ^ ((D ∪ M).card - M.card) * (flagFCount P M : ℤ)) =
        if M = K then (flagFCount P K : ℤ) else 0 := by
    intro M hMK
    have hMK' : M ⊆ K := Finset.mem_powerset.mp hMK
    have hrew : (∑ D ∈ (K \ M).powerset,
        (-1 : ℤ) ^ ((D ∪ M).card - M.card) * (flagFCount P M : ℤ)) =
        (flagFCount P M : ℤ) * ∑ D ∈ (K \ M).powerset, (-1 : ℤ) ^ D.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hD' : D ⊆ K \ M := Finset.mem_powerset.mp hD
      have hdisj : Disjoint D M := Finset.disjoint_of_subset_left hD' disjoint_sdiff_self_left
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel, mul_comm]
    rw [hrew]
    have hbin := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) (1 : ℤ) (K \ M)
    simp only [one_pow, mul_one, neg_add_cancel] at hbin
    rw [hbin]
    by_cases hEq : M = K
    · subst hEq; simp
    · have hdiff_ne : K \ M ≠ ∅ := fun h ↦
        hEq (le_antisymm hMK' (Finset.sdiff_eq_empty_iff_subset.mp h))
      have hc : (K \ M).card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hdiff_ne)
      simp [hEq, zero_pow hc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' K.powerset K]
  simp

end FlagFHVector

/-! ### Cumulative descent sets and Stanley's flag $f$-vector bijection -/

section CumulativeDescentBijection

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun a : Fin n ↦ (a : ℕ) < m).card = m := by
  have himg : ((Finset.univ : Finset (Fin n)).filter fun a : Fin n ↦ (a : ℕ) < m).image Fin.val =
      Finset.range m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hm⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- For any $\sigma \in \mathcal{L}(P, \omega)$ and $S \subseteq \mathrm{Fin}\, n$, the family of
prefix subsets $k \mapsto \{\omega^{-1}(\sigma(a)) : a < k\}$ indexed by $\{s + 1 : s \in S\}$ is a
monotone family of lower sets of $P$ of cardinalities $k$. -/
theorem prefixLowerSetChain_prop {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n}
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ jordanHolderSet P ω) :
    Monotone (fun k : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1) ↦
      (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map (σ.trans ω.symm).toEmbedding) ∧
      ∀ k : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1),
        IsLowerSet (((Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
          (σ.trans ω.symm).toEmbedding : Finset P) : Set P) ∧
          ((Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
            (σ.trans ω.symm).toEmbedding).card = k.val := by
  refine ⟨fun _ _ hab ↦ Finset.map_subset_map.mpr fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hab⟩,
    fun k ↦ ?_⟩
  rcases Finset.mem_image.mp k.property with ⟨i, _, hk_eq⟩
  have hk_le : k.val ≤ n := by have := i.isLt; omega
  refine ⟨?_, (Finset.card_map _).trans (card_filter_val_lt hk_le)⟩
  intro y x hxy hy
  have hy' : y ∈ (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
      (σ.trans ω.symm).toEmbedding := hy
  rcases Finset.mem_map.mp hy' with ⟨a, ha, rfl⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact hy
  · have hlt_idx := mem_jordanHolderSet.mp hσ hlt
    simp only [Equiv.toEmbedding_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] at hlt_idx
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨σ.symm (ω x),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Fin.lt_def.mp hlt_idx) (Finset.mem_filter.mp ha).2⟩, by simp⟩)

private def sliceRankTuple {P : Type*} {n : ℕ} (ω : P ≃ Fin n) {K : Finset ℕ}
    (I : ↥K → Finset P) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun k : ↥K ↦ b ∉ (I k).map ω.toEmbedding).card

private lemma sliceRankTuple_le_iff_mem {P : Type*} {n : ℕ} (ω : P ≃ Fin n) {K : Finset ℕ}
    {I : ↥K → Finset P} (hmono : Monotone I) (k : ↥K) (b : Fin n) :
    sliceRankTuple ω I b ≤ (Finset.univ.filter fun j : ↥K ↦ j < k).card ↔
      b ∈ (I k).map ω.toEmbedding := by
  refine ⟨fun hle ↦ ?_, fun hb ↦ Finset.card_le_card fun j hj ↦ ?_⟩
  · by_contra hnot
    have hsub : insert k (Finset.univ.filter fun j : ↥K ↦ j < k) ⊆
        Finset.univ.filter fun j : ↥K ↦ b ∉ (I j).map ω.toEmbedding := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hjk | hj'
      · exact hjk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hmem ↦
          hnot (Finset.map_subset_map.mpr (hmono (Finset.mem_filter.mp hj').2.le) hmem)⟩
    have hlt : (Finset.univ.filter fun j : ↥K ↦ j < k).card < sliceRankTuple ω I b := by
      calc
        (Finset.univ.filter fun j : ↥K ↦ j < k).card <
            (insert k (Finset.univ.filter fun j : ↥K ↦ j < k)).card := by
          rw [Finset.card_insert_of_notMem (by simp)]
          omega
        _ ≤ sliceRankTuple ω I b := Finset.card_le_card hsub
    exact not_le_of_gt hlt hle
  · have hj_not : b ∉ (I j).map ω.toEmbedding := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge fun hkj ↦ ?_⟩
    exact hj_not (Finset.map_subset_map.mpr (hmono hkj) hb)

private lemma sort_sliceRankTuple_mem_jordanHolderSet {P : Type*} [PartialOrder P] {n : ℕ}
    {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) {K : Finset ℕ} {I : ↥K → Finset P}
    (hlow : ∀ k : ↥K, IsLowerSet (I k : Set P)) :
    Tuple.sort (sliceRankTuple ω I) ∈ jordanHolderSet P ω := by
  rw [mem_jordanHolderSet]
  intro x y hxy
  set g : Fin n → ℕ := sliceRankTuple ω I
  set σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hωxy : ω x < ω y := hω hxy
  have hgxy : g (ω x) ≤ g (ω y) := by
    refine Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    intro hy
    have hx_not : ω x ∉ (I k).map ω.toEmbedding := (Finset.mem_filter.mp hk).2
    rcases Finset.mem_map.mp hy with ⟨y', hy', hy_eq⟩
    have hy_eq' : y' = y := ω.injective hy_eq
    subst hy_eq'
    have hx_in : x ∈ I k := Finset.mem_coe.mp (hlow k hxy.le (Finset.mem_coe.mpr hy'))
    exact hx_not (Finset.mem_map.mpr ⟨x, hx_in, rfl⟩)
  rcases eq_or_lt_of_le hgxy with heq | hlt
  · have hle : σ.symm (ω x) ≤ σ.symm (ω y) :=
      ((Tuple.isStable_iff g σ).mp (Tuple.isStable_sort g) heq).mp hωxy.le
    exact lt_of_le_of_ne hle fun h ↦ hωxy.ne (σ.symm.injective h)
  · by_contra hge
    have hmono : (g ∘ σ) (σ.symm (ω y)) ≤ (g ∘ σ) (σ.symm (ω x)) :=
      Tuple.monotone_sort g (le_of_not_gt hge)
    have hge' : g (ω y) ≤ g (ω x) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono
    exact not_lt_of_ge hge' hlt

private lemma val_lt_iff_mem_of_sort_sliceRankTuple {P : Type*} {n : ℕ}
    (ω : P ≃ Fin n) {K : Finset ℕ} {I : ↥K → Finset P} (hmono : Monotone I)
    (hcard : ∀ k : ↥K, (I k).card = k.val) (k : ↥K) (a : Fin n) :
    (a : ℕ) < k.val ↔
      ω.symm (Tuple.sort (sliceRankTuple ω I) a) ∈ I k := by
  set g : Fin n → ℕ := sliceRankTuple ω I
  set σ : Equiv.Perm (Fin n) := Tuple.sort g
  set mk : ℕ := (Finset.univ.filter fun j : ↥K ↦ j < k).card
  have hfilter_card : (Finset.univ.filter fun i : Fin n ↦ (g ∘ σ) i ≤ mk).card = k.val := by
    have hmap : (Finset.univ.filter fun i : Fin n ↦ (g ∘ σ) i ≤ mk).map σ.toEmbedding =
        (I k).map ω.toEmbedding := by
      ext b
      constructor
      · intro hb
        rcases Finset.mem_map.mp hb with ⟨i, hi, rfl⟩
        exact (sliceRankTuple_le_iff_mem ω hmono k (σ i)).mp (Finset.mem_filter.mp hi).2
      · intro hb
        refine Finset.mem_map.mpr ⟨σ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp⟩
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          (sliceRankTuple_le_iff_mem ω hmono k b).mpr hb
    rw [← Finset.card_map σ.toEmbedding, hmap, Finset.card_map, hcard k]
  rw [← hfilter_card, Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort g),
    Function.comp_apply, sliceRankTuple_le_iff_mem ω hmono k (σ a)]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨x, hx, heq⟩; simpa [← heq] using hx,
    fun hx ↦ ⟨ω.symm (σ a), hx, by simp⟩⟩

private lemma descentSet_sort_sliceRankTuple_subset {P : Type*} {n : ℕ}
    (ω : P ≃ Fin n) (S : Finset (Fin n))
    {I : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1) → Finset P} (hmono : Monotone I)
    (hcard : ∀ k, (I k).card = k.val) :
    (Tuple.sort (sliceRankTuple ω I)).descentSet ⊆ S := by
  let g : Fin n → ℕ := sliceRankTuple ω I
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  intro i hi
  have hi' : i ∈ σ.descentSet := hi
  rcases (Equiv.Perm.isDescentAt_iff σ i).mp ((Equiv.Perm.mem_descentSet_iff σ i).mp hi') with
    ⟨hi_lt, hσ_lt⟩
  let i' : Fin n := ⟨(i : ℕ) + 1, hi_lt⟩
  have hii' : i ≤ i' := Fin.le_def.mpr (Nat.le_succ (i : ℕ))
  have hgle : g (σ i) ≤ g (σ i') := Tuple.monotone_sort g hii'
  have hgne : g (σ i) ≠ g (σ i') := fun heq ↦
    not_lt_of_ge (Tuple.isStable_sort g hii' heq) hσ_lt
  have hglt : g (σ i) < g (σ i') := lt_of_le_of_ne hgle hgne
  have hnot_sub : ¬ (Finset.univ.filter fun k ↦ σ i' ∉ (I k).map ω.toEmbedding) ⊆
      (Finset.univ.filter fun k ↦ σ i ∉ (I k).map ω.toEmbedding) :=
    fun hsub ↦ not_le_of_gt hglt (Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨k, hk_in, hk_out⟩
  have hnot_i' : ω.symm (σ i') ∉ I k := fun hmem ↦
    (Finset.mem_filter.mp hk_in).2 (Finset.mem_map.mpr ⟨ω.symm (σ i'), hmem, by simp⟩)
  have hin_i : ω.symm (σ i) ∈ I k := by
    by_contra hnot_i
    exact hk_out (Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨x, hx, hx_eq⟩
      exact hnot_i (by simpa [← hx_eq] using hx)⟩)
  have h1 : (i : ℕ) < k.val :=
    (val_lt_iff_mem_of_sort_sliceRankTuple ω hmono hcard k i).mpr hin_i
  have h2 : ¬ ((i' : ℕ) < k.val) := fun h ↦
    hnot_i' ((val_lt_iff_mem_of_sort_sliceRankTuple ω hmono hcard k i').mp h)
  have hk_eq : k.val = (i : ℕ) + 1 := by change ¬ ((i : ℕ) + 1 < k.val) at h2; omega
  rcases Finset.mem_image.mp k.property with ⟨j, hjS, hj_eq⟩
  have hij : i = j := Fin.ext (by omega)
  exact hij ▸ hjS

/-- For any natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a partial order $P$ and any
subset $S \subseteq \mathrm{Fin}\, n$, the prefix lower-set chain map on
$\{\sigma \in \mathcal{L}(P, \omega) : \mathrm{Des}(\sigma) \subseteq S\}$ is bijective. -/
theorem bijective_prefixLowerSetChain {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n}
    (hω : IsNaturalLabeling ω) (S : Finset (Fin n)) :
    Function.Bijective
      (fun σ : {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S} ↦
        (⟨fun k ↦ (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
            (σ.val.trans ω.symm).toEmbedding,
          prefixLowerSetChain_prop S σ.val σ.property.1⟩ :
          {I : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1) → Finset P //
            Monotone I ∧ ∀ k, IsLowerSet (I k : Set P) ∧ (I k).card = k.val})) := by
  let K : Finset ℕ := S.image fun i : Fin n ↦ (i : ℕ) + 1
  let F : {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S} →
      {I : ↥K → Finset P // Monotone I ∧ ∀ k, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} :=
    fun σ ↦ ⟨fun k ↦ (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
        (σ.val.trans ω.symm).toEmbedding,
      prefixLowerSetChain_prop S σ.val σ.property.1⟩
  let G : {I : ↥K → Finset P // Monotone I ∧ ∀ k, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} →
      {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S} :=
    fun I ↦ ⟨Tuple.sort (sliceRankTuple ω I.val),
      ⟨sort_sliceRankTuple_mem_jordanHolderSet hω (fun k ↦ (I.property.2 k).1),
        descentSet_sort_sliceRankTuple_subset ω S I.property.1 (fun k ↦ (I.property.2 k).2)⟩⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨G, fun σ ↦ ?_, fun I ↦ ?_⟩
  · refine Subtype.ext ?_
    symm
    let g : Fin n → ℕ := sliceRankTuple ω (F σ).val
    change σ.val = Tuple.sort g
    have hgσ : ∀ c : Fin n, g (σ.val c) =
        (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c : ℕ)).card := by
      intro c
      dsimp only [g, sliceRankTuple, F]
      refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hnot
        refine not_lt.mp fun hlt ↦ hnot ?_
        refine Finset.mem_map.mpr ⟨ω.symm (σ.val c), ?_, by simp⟩
        exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩, rfl⟩
      · intro hle hmem
        rcases Finset.mem_map.mp hmem with ⟨x, hx, hx_eq⟩
        rcases Finset.mem_map.mp hx with ⟨d, hd, rfl⟩
        have hdc : d = c := σ.val.injective (by simpa using hx_eq)
        exact not_lt_of_ge hle (hdc ▸ (Finset.mem_filter.mp hd).2)
    refine Tuple.eq_sort_iff.mpr ⟨fun c₁ c₂ hc ↦ ?_, fun c₁ c₂ hc heq ↦ ?_⟩
    · simp only [Function.comp_apply, hgσ]
      exact Finset.card_le_card fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hc⟩
    · have hcard_eq : (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₁ : ℕ)).card =
          (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₂ : ℕ)).card := by
        simpa only [Function.comp_apply, hgσ] using heq
      have hstep : ∀ (d : ℕ) (j : Fin n), (j : ℕ) = (c₁ : ℕ) + d → j ≤ c₂ → σ.val c₁ ≤ σ.val j := by
        intro d
        induction d with
        | zero => intro j hj _; exact (Fin.ext (by omega) : j = c₁) ▸ le_rfl
        | succ d ih =>
          intro j hj hjc₂
          let prev : Fin n := ⟨(c₁ : ℕ) + d, by omega⟩
          have h1 : σ.val c₁ ≤ σ.val prev := ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))
          have h2 : σ.val prev ≤ σ.val j := by
            by_contra hgt
            have hprev_lt : (prev : ℕ) + 1 < n := by simp [prev]; omega
            have hj' : j = ⟨(prev : ℕ) + 1, hprev_lt⟩ := Fin.ext (by simp [prev]; omega)
            have hdes : prev ∈ σ.val.descentSet :=
              (Equiv.Perm.mem_descentSet_iff σ.val prev).mpr ⟨hprev_lt, hj' ▸ lt_of_not_ge hgt⟩
            have hprevS : prev ∈ S := σ.property.2 hdes
            let k₀ : ↥K := ⟨(prev : ℕ) + 1, Finset.mem_image_of_mem _ hprevS⟩
            have hsub : (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₁ : ℕ)) ⊆
                (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₂ : ℕ)) :=
              fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
                (Finset.mem_filter.mp hk).2.trans hc⟩
            have hk₀_out : k₀ ∉ Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₁ : ℕ) := by
              simp [k₀, prev]
            have hk₀_in : k₀ ∈ Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₂ : ℕ) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ?_⟩
              have : (j : ℕ) ≤ (c₂ : ℕ) := hjc₂
              simp only [k₀, prev]; omega
            have hlt_card : (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₁ : ℕ)).card <
                (Finset.univ.filter fun k : ↥K ↦ k.val ≤ (c₂ : ℕ)).card :=
              Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨k₀, hk₀_in, hk₀_out⟩)
            exact hlt_card.ne hcard_eq
          exact h1.trans h2
      exact hstep ((c₂ : ℕ) - (c₁ : ℕ)) c₂ (by omega) le_rfl
  · refine Subtype.ext (funext fun k ↦ Finset.ext fun x ↦ ?_)
    dsimp only [F, G]
    let σ := Tuple.sort (sliceRankTuple ω I.val)
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact (val_lt_iff_mem_of_sort_sliceRankTuple ω I.property.1 (fun j ↦
          (I.property.2 j).2) k a).mp
        (Finset.mem_filter.mp ha).2
    · intro hx
      refine Finset.mem_map.mpr ⟨σ.symm (ω x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp [σ]⟩
      exact (val_lt_iff_mem_of_sort_sliceRankTuple ω I.property.1 (fun j ↦ (I.property.2 j).2) k
        (σ.symm (ω x))).mpr (by simpa [σ] using hx)

/-- Stanley's cumulative-descent bijection: for any natural labeling
$\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$ and any subset
$S \subseteq \mathrm{Fin}\, n$, sending $\sigma \in \mathcal{L}(P, \omega)$ with
$\mathrm{Des}(\sigma) \subseteq S$ to the chain of prefix ideals
$k \mapsto \{\omega^{-1}(\sigma(a)) : a < k\}$ establishes an explicit bijection with monotone
chains of lower sets of $P$ indexed by $\{s + 1 : s \in S\}$. -/
noncomputable def jordanHolderSetDescentSubsetEquivLowerSetChain {P : Type*} [PartialOrder P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (S : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S} ≃
      {I : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1) → Finset P //
        Monotone I ∧ ∀ k, IsLowerSet (I k : Set P) ∧ (I k).card = k.val} :=
  Equiv.ofBijective
    (fun σ ↦ ⟨fun k ↦ (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
        (σ.val.trans ω.symm).toEmbedding,
      prefixLowerSetChain_prop S σ.val σ.property.1⟩)
    (bijective_prefixLowerSetChain hω S)

@[simp, grind =] lemma coe_jordanHolderSetDescentSubsetEquivLowerSetChain_apply
    {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω)
    (S : Finset (Fin n))
    (σ : {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S})
    (k : ↥(S.image fun i : Fin n ↦ (i : ℕ) + 1)) :
    (jordanHolderSetDescentSubsetEquivLowerSetChain hω S σ).val k =
      (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < k.val).map
          (σ.val.trans ω.symm).toEmbedding := rfl

/-- Stanley's cumulative-descent theorem: for every natural labeling
$\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$ and every subset
$S \subseteq \mathrm{Fin}\, n$, the number of permutations $\sigma \in \mathcal{L}(P, \omega)$
with $\mathrm{Des}(\sigma) \subseteq S$ equals `Order.flagFCount P (S.image (· + 1))`. -/
theorem card_jordanHolderSet_descentSet_subset {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (S : Finset (Fin n)) :
    ((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet ⊆ S).card =
      flagFCount P (S.image fun i : Fin n ↦ i.val + 1) := by
  have hcard_coe : ((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet ⊆ S).card =
      Nat.card {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet ⊆ S} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ Finset.mem_filter)
  rw [hcard_coe, flagFCount_def]
  exact Nat.card_congr (jordanHolderSetDescentSubsetEquivLowerSetChain hω S)

/-- Filtered-index form of Stanley's cumulative-descent theorem: restricting $S$ to positions
$i$ with $i + 1 < n$ before shifting by $1$ yields the same flag $f$-number
`Order.flagFCount P ((S.filter fun i ↦ i.val + 1 < n).image fun i ↦ i.val + 1)`. -/
theorem card_jordanHolderSet_descentSet_subset_filter {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (S : Finset (Fin n)) :
    ((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet ⊆ S).card =
      flagFCount P ((S.filter fun i : Fin n ↦ i.val + 1 < n).image fun i ↦ i.val + 1) := by
  rw [card_jordanHolderSet_descentSet_subset hω S]
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  let K₀ : Finset ℕ := (S.filter fun i : Fin n ↦ i.val + 1 < n).image fun i ↦ i.val + 1
  change flagFCount P (S.image fun i : Fin n ↦ i.val + 1) = flagFCount P K₀
  by_cases hmem : n ∈ S.image fun i : Fin n ↦ i.val + 1
  · have hins : S.image (fun i : Fin n ↦ i.val + 1) = insert n K₀ := by
      ext m
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, K₀]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hiS, rfl⟩
        by_cases hilt : i.val + 1 < n
        · exact Or.inr ⟨i, ⟨hiS, hilt⟩, rfl⟩
        · have heq : i.val + 1 = n := by have := i.isLt; omega
          exact Or.inl heq
      · rintro (rfl | ⟨i, ⟨hiS, _⟩, rfl⟩)
        · exact Finset.mem_image.mp hmem
        · exact ⟨i, hiS, rfl⟩
    have hcard_ins : flagFCount P (insert (Fintype.card P) K₀) = flagFCount P K₀ :=
      flagFCount_insert_card P K₀
    rw [hn] at hcard_ins
    rw [hins, hcard_ins]
  · refine congrArg (flagFCount P) (Finset.ext fun m ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_filter, K₀]
    refine ⟨?_, fun ⟨i, ⟨hiS, _⟩, hm⟩ ↦ ⟨i, hiS, hm⟩⟩
    rintro ⟨i, hiS, rfl⟩
    refine ⟨i, ⟨hiS, ?_⟩, rfl⟩
    have hilt : i.val < n := i.isLt
    have hin_img : i.val + 1 ∈ S.image (fun j : Fin n ↦ j.val + 1) :=
      Finset.mem_image_of_mem (fun j : Fin n ↦ j.val + 1) hiS
    have hne : i.val + 1 ≠ n := fun h ↦ by rw [h] at hin_img; exact hmem hin_img
    omega

end CumulativeDescentBijection

/-! ### Fixed-descent Jordan–Hölder fibers, flag $h$-vector, and label-independence -/

section FixedDescentLabelIndependence

private lemma card_jordanHolderSet_descentSet_subset_eq_sum_powerset {P : Type*} [LT P] {n : ℕ}
    (ω : P ≃ Fin n) (T : Finset (Fin n)) :
    ((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet ⊆ T).card =
      ∑ R ∈ T.powerset, ((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet = R).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Equiv.Perm.descentSet) (t := T.powerset)
    (fun σ hσ ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hσ).2)]
  refine Finset.sum_congr rfl fun R hR ↦ congrArg Finset.card (Finset.ext fun σ ↦ ?_)
  have hRT : R ⊆ T := Finset.mem_powerset.mp hR
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hjh, _⟩, heq⟩ ↦ ⟨hjh, heq⟩, fun ⟨hjh, heq⟩ ↦ ⟨⟨hjh, heq ▸ hRT⟩, heq⟩⟩

/-- For every natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$
and every subset $S \subseteq \mathrm{Fin}\, n$, the integer cast of the fixed-descent
Jordan–Hölder fiber count $|\{\sigma \in \mathcal{L}(P, \omega) : \mathrm{Des}(\sigma) = S\}|$
equals `Order.flagHCount P (S.image (· + 1))`. -/
theorem cast_card_jordanHolderSet_descentSet_eq_flagHCount {P : Type*} [PartialOrder P]
    [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (S : Finset (Fin n)) :
    (((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet = S).card : ℤ) =
      flagHCount P (S.image fun i : Fin n ↦ i.val + 1) := by
  set f : Finset (Fin n) → ℤ := fun R ↦
    (((jordanHolderSet P ω).filter fun σ ↦ σ.descentSet = R).card : ℤ)
  change f S = _
  rw [← mobius_inversion_powerset S f, flagHCount_def]
  have hsum : ∀ R : Finset (Fin n),
      (∑ Q ∈ R.powerset, f Q) = (flagFCount P (R.image fun i : Fin n ↦ i.val + 1) : ℤ) := by
    intro R
    rw [← Nat.cast_sum, ← card_jordanHolderSet_descentSet_subset_eq_sum_powerset ω R,
      card_jordanHolderSet_descentSet_subset hω R]
  simp_rw [hsum]
  have hinj : Function.Injective (fun i : Fin n ↦ i.val + 1) :=
    fun i j h ↦ Fin.ext (Nat.succ.inj h)
  refine Finset.sum_bij (fun R _ ↦ R.image fun i : Fin n ↦ i.val + 1) ?_ ?_ ?_ ?_
  · intro R hR
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hR))
  · intro R₁ _ R₂ _ heq
    ext i
    simp only [← hinj.mem_finset_image, heq]
  · intro L hL
    have hLS : L ⊆ S.image (fun i : Fin n ↦ i.val + 1) := Finset.mem_powerset.mp hL
    refine ⟨S.filter (fun i : Fin n ↦ i.val + 1 ∈ L),
      Finset.mem_powerset.mpr (Finset.filter_subset _ S), Finset.ext fun m ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨by rintro ⟨i, ⟨_, hiL⟩, rfl⟩; exact hiL, fun hmL ↦ ?_⟩
    rcases Finset.mem_image.mp (hLS hmL) with ⟨i, hiS, rfl⟩
    exact ⟨i, ⟨hiS, hmL⟩, rfl⟩
  · intro R _
    rw [Finset.card_image_of_injective S hinj, Finset.card_image_of_injective R hinj]

/-- Stanley nonnegativity of the flag $h$-vector: for every finite partial order $P$ and every
subset $K \subseteq \{1, \dots, |P|\}$, we have `0 ≤ Order.flagHCount P K`. -/
theorem flagHCount_nonneg {P : Type*} [PartialOrder P] [Fintype P] {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ Fintype.card P) :
    0 ≤ flagHCount P K := by
  let S : Finset (Fin (Fintype.card P)) :=
    Finset.univ.filter fun i : Fin (Fintype.card P) ↦ i.val + 1 ∈ K
  have hSK : S.image (fun i : Fin (Fintype.card P) ↦ i.val + 1) = K := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    refine ⟨by rintro ⟨i, hiK, rfl⟩; exact hiK, fun hk ↦ ?_⟩
    rcases hK k hk with ⟨hk1, hkn⟩
    exact ⟨⟨k - 1, by omega⟩, by simpa [Nat.sub_add_cancel hk1] using hk, Nat.sub_add_cancel hk1⟩
  rw [← hSK, ← cast_card_jordanHolderSet_descentSet_eq_flagHCount
    (isNaturalLabeling_naturalLabeling P) S]
  exact Nat.cast_nonneg _

/-- Label-independence of fixed-descent Jordan–Hölder fibers on a partial order $P$: for any two
natural labelings $\omega_1, \omega_2 : P \simeq \mathrm{Fin}\, n$ and any subset
$S \subseteq \mathrm{Fin}\, n$, the fibers $\{\sigma \in \mathcal{L}(P, \omega_1) :
\mathrm{Des}(\sigma) = S\}$ and $\{\sigma \in \mathcal{L}(P, \omega_2) : \mathrm{Des}(\sigma) = S\}$
have the same cardinality. -/
theorem card_jordanHolderSet_descentSet_eq_of_isNaturalLabeling {P : Type*} [PartialOrder P]
    {n : ℕ} {ω₁ ω₂ : P ≃ Fin n} (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂)
    (S : Finset (Fin n)) :
    ((jordanHolderSet P ω₁).filter fun σ ↦ σ.descentSet = S).card =
      ((jordanHolderSet P ω₂).filter fun σ ↦ σ.descentSet = S).card := by
  let _ : Fintype P := Fintype.ofEquiv (Fin n) ω₁.symm
  exact Nat.cast_injective (R := ℤ) <|
    (cast_card_jordanHolderSet_descentSet_eq_flagHCount hω₁ S).trans
      (cast_card_jordanHolderSet_descentSet_eq_flagHCount hω₂ S).symm

/-- Order-isomorphism invariance of fixed-descent Jordan–Hölder fiber cardinalities: for any order
isomorphism $e : P \simeq_{\mathrm{o}} Q$, any natural labelings
$\omega_1 : P \simeq \mathrm{Fin}\, n$ and $\omega_2 : Q \simeq \mathrm{Fin}\, n$, and any subset
$S \subseteq \mathrm{Fin}\, n$,
$|\{\sigma \in \mathcal{L}(P, \omega_1) : \mathrm{Des}(\sigma) = S\}| =
|\{\sigma \in \mathcal{L}(Q, \omega_2) : \mathrm{Des}(\sigma) = S\}|$. -/
theorem card_jordanHolderSet_descentSet_eq_of_orderIso {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {n : ℕ} {ω₁ : P ≃ Fin n} {ω₂ : Q ≃ Fin n} (e : P ≃o Q)
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) (S : Finset (Fin n)) :
    ((jordanHolderSet P ω₁).filter fun σ ↦ σ.descentSet = S).card =
      ((jordanHolderSet Q ω₂).filter fun σ ↦ σ.descentSet = S).card := by
  let _ : Fintype P := Fintype.ofEquiv (Fin n) ω₁.symm
  let _ : Fintype Q := Fintype.ofEquiv (Fin n) ω₂.symm
  refine Nat.cast_injective (R := ℤ) ?_
  rw [cast_card_jordanHolderSet_descentSet_eq_flagHCount hω₁ S,
    cast_card_jordanHolderSet_descentSet_eq_flagHCount hω₂ S, e.flagHCount_eq]

/-- Bijection between the fixed-descent Jordan–Hölder fibers of two order-isomorphic partial orders
equipped with arbitrary natural labelings. -/
noncomputable def equivJordanHolderSetDescentSetOfOrderIso {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {n : ℕ} {ω₁ : P ≃ Fin n} {ω₂ : Q ≃ Fin n} (e : P ≃o Q)
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) (S : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω₁ ∧ σ.descentSet = S} ≃
      {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet Q ω₂ ∧ σ.descentSet = S} := by
  classical
  have h1 : Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω₁ ∧ σ.descentSet = S} =
      ((jordanHolderSet P ω₁).filter fun σ ↦ σ.descentSet = S).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have h2 : Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet Q ω₂ ∧ σ.descentSet = S} =
      ((jordanHolderSet Q ω₂).filter fun σ ↦ σ.descentSet = S).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  exact Fintype.equivOfCardEq
    (h1.trans ((card_jordanHolderSet_descentSet_eq_of_orderIso e hω₁ hω₂ S).trans h2.symm))

/-- Bijection between the fixed-descent Jordan–Hölder fibers of two natural labelings on the same
partial order $P$. -/
noncomputable def equivJordanHolderSetDescentSetOfIsNaturalLabeling {P : Type*} [PartialOrder P]
    {n : ℕ} {ω₁ ω₂ : P ≃ Fin n} (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂)
    (S : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω₁ ∧ σ.descentSet = S} ≃
      {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω₂ ∧ σ.descentSet = S} :=
  equivJordanHolderSetDescentSetOfOrderIso (OrderIso.refl P) hω₁ hω₂ S

/-- Canonical bijection $T \mapsto T.\mathrm{trans}\, \omega$ identifying linear extensions
$T : \mathrm{Fin}\, n \simeq P$ with $\mathrm{Des}(\omega \circ T) = S$ and permutations
$\sigma \in \mathcal{L}(P, \omega)$ with $\mathrm{Des}(\sigma) = S$. -/
def linearExtensionDescentSetEquivJordanHolderSet {P : Type*} [PartialOrder P] {n : ℕ}
    (ω : P ≃ Fin n) (S : Finset (Fin n)) :
    {T : Fin n ≃ P // T.IsLinearExtension ∧ Equiv.Perm.descentSet (T.trans ω) = S} ≃
      {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet = S} where
  toFun T :=
    ⟨T.val.trans ω, ⟨mem_jordanHolderSet.mpr fun x y hxy ↦ by
      simpa only [Equiv.symm_trans_apply, Equiv.symm_apply_apply] using
        (Equiv.isLinearExtension_iff_strictMono_symm.mp T.property.1) hxy, T.property.2⟩⟩
  invFun σ :=
    ⟨σ.val.trans ω.symm, ⟨Equiv.isLinearExtension_iff_strictMono_symm.mpr fun x y hxy ↦ by
      simpa only [Equiv.symm_trans_apply, Equiv.symm_symm] using
        mem_jordanHolderSet.mp σ.property.1 hxy,
      by
        have htr : (σ.val.trans ω.symm).trans ω = σ.val := by ext i; simp
        rw [htr]
        exact σ.property.2⟩⟩
  left_inv T := by ext i; simp
  right_inv σ := by ext i; simp

@[simp, grind =] lemma coe_linearExtensionDescentSetEquivJordanHolderSet_apply {P : Type*}
    [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (S : Finset (Fin n))
    (T : {T : Fin n ≃ P // T.IsLinearExtension ∧ Equiv.Perm.descentSet (T.trans ω) = S}) :
    (linearExtensionDescentSetEquivJordanHolderSet ω S T).val = T.val.trans ω := rfl

@[simp, grind =] lemma coe_linearExtensionDescentSetEquivJordanHolderSet_symm_apply {P : Type*}
    [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (S : Finset (Fin n))
    (σ : {σ : Equiv.Perm (Fin n) // σ ∈ jordanHolderSet P ω ∧ σ.descentSet = S}) :
    ((linearExtensionDescentSetEquivJordanHolderSet ω S).symm σ).val = σ.val.trans ω.symm := rfl

/-- Bijection between linear extensions $T : \mathrm{Fin}\, n \simeq P$ satisfying
$\mathrm{Des}(\omega_1 \circ T) = S$ and linear extensions $T : \mathrm{Fin}\, n \simeq Q$
satisfying $\mathrm{Des}(\omega_2 \circ T) = S$ for any order isomorphism
$e : P \simeq_{\mathrm{o}} Q$ and natural labelings $\omega_1$ of $P$ and $\omega_2$ of $Q$. -/
noncomputable def equivLinearExtensionDescentSetOfOrderIso {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {n : ℕ} {ω₁ : P ≃ Fin n} {ω₂ : Q ≃ Fin n} (e : P ≃o Q)
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) (S : Finset (Fin n)) :
    {T : Fin n ≃ P // T.IsLinearExtension ∧ Equiv.Perm.descentSet (T.trans ω₁) = S} ≃
      {T : Fin n ≃ Q // T.IsLinearExtension ∧ Equiv.Perm.descentSet (T.trans ω₂) = S} :=
  (linearExtensionDescentSetEquivJordanHolderSet ω₁ S).trans
    ((equivJordanHolderSetDescentSetOfOrderIso e hω₁ hω₂ S).trans
      (linearExtensionDescentSetEquivJordanHolderSet ω₂ S).symm)

end FixedDescentLabelIndependence

/-! ### Non-vacuity witnesses on the non-chain diamond poset `Fin 2 × Fin 2` -/

section DiamondWitness

@[instance_reducible]
private def instDecidableLTFinTwoProd : DecidableLT (Fin 2 × Fin 2) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

attribute [local instance] Equiv.Perm.instDecidablePredIsDescentAt instDecidableLTFinTwoProd

/-- Row-major natural labeling $(i, j) \mapsto 2 i + j$ of the four-element diamond poset
`Fin 2 × Fin 2`. -/
def diamondRowLabeling : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Column-major natural labeling $(i, j) \mapsto i + 2 j$ of the four-element diamond poset
`Fin 2 × Fin 2`. -/
def diamondColLabeling : Fin 2 × Fin 2 ≃ Fin 4 :=
  (Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv

/-- The diamond poset `Fin 2 × Fin 2` is not linearly ordered: `(0, 1)` and `(1, 0)` are
incomparable. -/
theorem diamond_incomparable :
    ¬ ((0 : Fin 2), (1 : Fin 2)) ≤ (1, 0) ∧ ¬ ((1 : Fin 2), (0 : Fin 2)) ≤ (0, 1) := by decide

/-- `Order.diamondRowLabeling` is a natural labeling of `Fin 2 × Fin 2`. -/
theorem isNaturalLabeling_diamondRowLabeling : IsNaturalLabeling diamondRowLabeling := by
  rw [isNaturalLabeling_iff]
  change ∀ i j : Fin 2 × Fin 2, i < j → diamondRowLabeling i < diamondRowLabeling j
  decide

/-- `Order.diamondColLabeling` is a natural labeling of `Fin 2 × Fin 2`. -/
theorem isNaturalLabeling_diamondColLabeling : IsNaturalLabeling diamondColLabeling := by
  rw [isNaturalLabeling_iff]
  change ∀ i j : Fin 2 × Fin 2, i < j → diamondColLabeling i < diamondColLabeling j
  decide

/-- The row-major and column-major natural labelings of `Fin 2 × Fin 2` are distinct. -/
theorem diamondRowLabeling_ne_diamondColLabeling : diamondRowLabeling ≠ diamondColLabeling := by
  intro h
  exact absurd (congrArg (· (0, 1)) h) (by decide)

/-- Under the row-major natural labeling of `Fin 2 × Fin 2`, exactly `1` permutation in the
Jordan–Hölder set has singleton descent set `{1}`. -/
theorem card_jordanHolderSet_diamond_row_singleton_one :
    ((jordanHolderSet (Fin 2 × Fin 2) diamondRowLabeling).filter fun σ ↦
      σ.descentSet = {⟨1, by decide⟩}).card = 1 := by
  have hmem : ∀ σ : Equiv.Perm (Fin 4),
      σ ∈ jordanHolderSet (Fin 2 × Fin 2) diamondRowLabeling ↔
        ∀ i j : Fin 2 × Fin 2, i < j →
          σ.symm (diamondRowLabeling i) < σ.symm (diamondRowLabeling j) :=
    fun _ ↦ mem_jordanHolderSet
  have hfilt : ((jordanHolderSet (Fin 2 × Fin 2) diamondRowLabeling).filter fun σ ↦
      σ.descentSet = {⟨1, by decide⟩}) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        (∀ i j : Fin 2 × Fin 2, i < j →
          σ.symm (diamondRowLabeling i) < σ.symm (diamondRowLabeling j)) ∧
          σ.descentSet = {⟨1, by decide⟩}) := by
    ext σ; simp only [Finset.mem_filter, hmem]
    exact ⟨fun h ↦ ⟨Finset.mem_univ σ, h⟩, fun h ↦ h.2⟩
  rw [hfilt]; decide

/-- Under the column-major natural labeling of `Fin 2 × Fin 2`, the fixed-descent Jordan–Hölder
fiber for `{1}` also has cardinality `1`, instantiating label-independence on a non-chain poset. -/
theorem card_jordanHolderSet_diamond_col_singleton_one :
    ((jordanHolderSet (Fin 2 × Fin 2) diamondColLabeling).filter fun σ ↦
      σ.descentSet = {⟨1, by decide⟩}).card = 1 := by
  rw [← card_jordanHolderSet_descentSet_eq_of_isNaturalLabeling
    isNaturalLabeling_diamondRowLabeling isNaturalLabeling_diamondColLabeling]
  exact card_jordanHolderSet_diamond_row_singleton_one

/-- On the diamond poset `Fin 2 × Fin 2`, `Order.flagHCount (Fin 2 × Fin 2) {2} = 1`. -/
theorem flagHCount_diamond_singleton_two : flagHCount (Fin 2 × Fin 2) {2} = 1 := by
  have h := cast_card_jordanHolderSet_descentSet_eq_flagHCount
    isNaturalLabeling_diamondRowLabeling ({⟨1, by decide⟩} : Finset (Fin 4))
  rw [card_jordanHolderSet_diamond_row_singleton_one] at h
  simpa using h.symm

/-- On the diamond poset `Fin 2 × Fin 2`, `Order.flagFCount (Fin 2 × Fin 2) {2} = 2`, counting the
two incomparable two-element lower sets `{(0, 0), (0, 1)}` and `{(0, 0), (1, 0)}`. -/
theorem flagFCount_diamond_singleton_two : flagFCount (Fin 2 × Fin 2) {2} = 2 := by
  have h := flagFCount_eq_sum_flagHCount (Fin 2 × Fin 2) {2}
  have hp : ({2} : Finset ℕ).powerset = {∅, {2}} := by decide
  rw [hp, Finset.sum_pair (by decide), flagHCount_empty, flagHCount_diamond_singleton_two] at h
  omega

end DiamondWitness

end Order
