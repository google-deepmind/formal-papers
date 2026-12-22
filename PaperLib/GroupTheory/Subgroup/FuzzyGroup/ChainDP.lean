module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.ChainEquivalence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dynamic Programming Recurrence and Halting Algorithm for Subgroup Chains

This module develops the dynamic programming recurrence and terminating iterative algorithm for
counting top-ended chains in finite posets and finite nontrivial groups, connecting them directly
to Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups and normal fuzzy subgroups:

- **Dynamic programming recurrence** (`PaperLib.TopChain.chainDP`,
  `PaperLib.TopChain.properChainCount`): $L_S(1, x) = \mathbf{1}_{x = \top}$ and
  $L_S(i + 1, x) = \sum_{y \in S,\, x < y} L_S(i, y)$ for $i \ge 1$, together with exact
  combinatorial bijections proving that $L_S(i, x)$ counts top-ended chains in $S$ of cardinality
  $i$ with minimum element $x$ (`PaperLib.TopChain.chainDP_eq_card`) and
  $L^S_i = \sum_{x \in S} L_S(i, x)$ counts top-ended chains of cardinality $i$
  (`PaperLib.TopChain.properChainCount_eq_card`).
- **Halting iterative loop and poset-isomorphism invariance** (`PaperLib.TopChain.chainDPLoop`,
  `PaperLib.TopChain.chainDPLoopList`, `PaperLib.TopChain.chainDPLoop_eq_card`,
  `PaperLib.TopChain.chainDPLoop_congr`, `PaperLib.TopChain.chainDPLoopList_congr`): bounded-fuel
  iterative DP matching the `while s > 0` algorithm and order-preserving bijection transfer to
  computable finite index sets.
- **Counting (normal) fuzzy subgroups via proper $k$-chains**
  (`PaperLib.Subgroup.nontrivialSubgroups`, `PaperLib.Subgroup.nontrivialNormalSubgroups`,
  `PaperLib.FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop`,
  `PaperLib.NormalFuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop`): for any finite nontrivial
  group $G \neq \{1\}$, $N_F(G) = 2\,\mathrm{DP}(SG^*(G))$ and
  $N_{NF}(G) = 2\,\mathrm{DP}(SG_n^*(G))$.

## Main declarations

- `PaperLib.TopChain.chainDP`, `PaperLib.TopChain.chainDP_zero`, `PaperLib.TopChain.chainDP_one`,
  `PaperLib.TopChain.chainDP_succ`, `PaperLib.TopChain.properChainCount`,
  `PaperLib.TopChain.properChainCount_def`, `PaperLib.TopChain.ChainWithMin`,
  `PaperLib.TopChain.chainDP_eq_card`, `PaperLib.TopChain.properChainCount_eq_card`,
  `PaperLib.TopChain.properChainCount_eq_zero_of_lt`,
  `PaperLib.TopChain.properChainCount_eq_zero_of_le`.
- `PaperLib.TopChain.chainDPLoop`, `PaperLib.TopChain.chainDPLoopList`,
  `PaperLib.TopChain.chainDPLoopList_sum`, `PaperLib.TopChain.pos_of_mem_chainDPLoopList`,
  `PaperLib.TopChain.getElem_chainDPLoopList`,
  `PaperLib.TopChain.properChainCount_eq_zero_of_length_le`,
  `PaperLib.TopChain.length_chainDPLoopList_pos`, `PaperLib.TopChain.length_chainDPLoopList_le`,
  `PaperLib.TopChain.chainDPLoop_eq_card`, `PaperLib.TopChain.chainDP_congr`,
  `PaperLib.TopChain.properChainCount_congr`, `PaperLib.TopChain.chainDPLoop_congr`,
  `PaperLib.TopChain.chainDPLoopList_congr`.
- `PaperLib.Subgroup.nontrivialSubgroups`, `PaperLib.Subgroup.mem_nontrivialSubgroups`,
  `PaperLib.Subgroup.top_mem_nontrivialSubgroups`, `PaperLib.Subgroup.nontrivialNormalSubgroups`,
  `PaperLib.Subgroup.mem_nontrivialNormalSubgroups`,
  `PaperLib.Subgroup.top_mem_nontrivialNormalSubgroups`,
  `PaperLib.FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop`,
  `PaperLib.NormalFuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop`,
  `PaperLib.FuzzySubgroup.not_natCard_chain_eq_two_mul_chainDPLoop_subsingleton`.

## References

* Marek Hyčko, *An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$*,
  arXiv:2402.12543 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace TopChain

section DynamicProgramming

section Recurrence

variable {α : Type*} [PartialOrder α] [OrderTop α]
  [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]

/-- Dynamic programming table `chainDP S i x`: number of top-ended chains of length `i` in `S`
having minimum element `x`. Satisfies `chainDP S 1 x = if x = ⊤ then 1 else 0` and
`chainDP S (i + 1) x = ∑ y ∈ S with x < y, chainDP S i y` for `i ≥ 1`. -/
@[expose] def chainDP (S : Finset α) : ℕ → α → ℕ
  | 0, _ => 0
  | 1, x => if x = ⊤ then 1 else 0
  | i + 2, x => ∑ y ∈ S.filter (fun y ↦ x < y), chainDP S (i + 1) y

/-- Boundary value `chainDP S 0 x = 0`. -/
@[simp] lemma chainDP_zero (S : Finset α) (x : α) :
    chainDP S 0 x = 0 :=
  rfl

/-- Boundary value `chainDP S 1 x = if x = ⊤ then 1 else 0`. -/
@[simp] lemma chainDP_one (S : Finset α) (x : α) :
    chainDP S 1 x = if x = ⊤ then 1 else 0 :=
  rfl

/-- Recurrence relation `chainDP S (i + 1) x = ∑ y ∈ S with x < y, chainDP S i y` for `1 ≤ i`. -/
lemma chainDP_succ (S : Finset α) {i : ℕ} (hi : 1 ≤ i) (x : α) :
    chainDP S (i + 1) x = ∑ y ∈ S.filter (fun y ↦ x < y), chainDP S i y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  rfl

/-- Number of top-ended chains of cardinality `i` in `S`:
`properChainCount S i = ∑ x ∈ S, chainDP S i x`. -/
@[expose] def properChainCount (S : Finset α) (i : ℕ) : ℕ :=
  ∑ x ∈ S, chainDP S i x

/-- Definitional unfolding of `TopChain.properChainCount`. -/
lemma properChainCount_def (S : Finset α) (i : ℕ) :
    properChainCount S i = ∑ x ∈ S, chainDP S i x :=
  rfl

/-- Top-ended chains in `S` of cardinality `i` with minimum element `x`. -/
@[expose] def ChainWithMin (S : Finset α) (i : ℕ) (x : α) : Type _ :=
  {C : TopChain S // C.carrier.card = i ∧ x ∈ C.carrier ∧ ∀ y ∈ C.carrier, x ≤ y}

instance instFintypeChainWithMin (S : Finset α) (i : ℕ) (x : α)
    [DecidableRel (· ≤ · : α → α → Prop)] :
    Fintype (ChainWithMin S i x) :=
  inferInstanceAs (Fintype
    {C : TopChain S // C.carrier.card = i ∧ x ∈ C.carrier ∧ ∀ y ∈ C.carrier, x ≤ y})

omit [DecidableEq α] [DecidableRel (· < · : α → α → Prop)] in
private lemma chainWithMin_heq_of_eq
    {S : Finset α} {i : ℕ} {x y : α} (hxy : x = y) {C₁ C₂ : TopChain S}
    (hC : C₁.carrier = C₂.carrier)
    (h1 : C₁.carrier.card = i ∧ x ∈ C₁.carrier ∧ ∀ z ∈ C₁.carrier, x ≤ z)
    (h2 : C₂.carrier.card = i ∧ y ∈ C₂.carrier ∧ ∀ z ∈ C₂.carrier, y ≤ z) :
    HEq (⟨C₁, h1⟩ : ChainWithMin S i x) (⟨C₂, h2⟩ : ChainWithMin S i y) := by
  subst hxy
  have : C₁ = C₂ := TopChain.ext hC
  subst this
  rfl

private noncomputable def chainWithMinSuccEquiv (S : Finset α) (i : ℕ) (hi : 1 ≤ i) (x : α)
    (hxS : x ∈ S) :
    ChainWithMin S (i + 1) x ≃
      Σ y : {y : α // y ∈ S.filter (fun y ↦ x < y)}, ChainWithMin S i y.val where
  toFun C :=
    by
      have hcard_erase : (C.val.carrier.erase x).card = i := by
        rw [Finset.card_erase_of_mem C.property.2.1, C.property.1]
        simp
      have hne : (C.val.carrier.erase x).Nonempty :=
        Finset.card_pos.mp (by rw [hcard_erase]; exact hi)
      have hex := C.val.exists_least (Finset.erase_subset x C.val.carrier) hne
      let y : α := Classical.choose hex
      have hyspec := Classical.choose_spec hex
      have hyerase : y ∈ C.val.carrier.erase x := hyspec.1
      have hymin : ∀ z ∈ C.val.carrier.erase x, y ≤ z := hyspec.2
      obtain ⟨hyne, hyC⟩ := Finset.mem_erase.mp hyerase
      have hxy : x < y := lt_of_le_of_ne (C.property.2.2 y hyC) (Ne.symm hyne)
      have hxntop : x ≠ ⊤ := fun h ↦ not_le_of_gt (h ▸ hxy) le_top
      refine ⟨⟨y, Finset.mem_filter.mpr ⟨C.val.subset hyC, hxy⟩⟩,
        ⟨⟨C.val.carrier.erase x, (Finset.erase_subset x C.val.carrier).trans C.val.subset,
          Finset.mem_erase.mpr ⟨hxntop.symm, C.val.top_mem⟩,
          C.val.isChain.mono (Finset.erase_subset x C.val.carrier)⟩,
          hcard_erase, hyerase, hymin⟩⟩
  invFun p :=
    by
      rcases p with ⟨⟨y, hyfilt⟩, ⟨C', hcard', hyC', hymin'⟩⟩
      rcases Finset.mem_filter.mp hyfilt with ⟨_, hxy⟩
      have hxnot : x ∉ C'.carrier := fun hxC' ↦ not_le_of_gt hxy (hymin' x hxC')
      have hmin_all : ∀ z ∈ C'.carrier, x ≤ z :=
        fun z hz ↦ le_of_lt (lt_of_lt_of_le hxy (hymin' z hz))
      refine ⟨⟨insert x C'.carrier, Finset.insert_subset_iff.mpr ⟨hxS, C'.subset⟩,
        Finset.mem_insert_of_mem C'.top_mem,
        by
          rw [Finset.coe_insert]
          exact C'.isChain.insert (fun z hz _ ↦ Or.inl (hmin_all z hz))⟩,
        by rw [Finset.card_insert_of_notMem hxnot, hcard'],
        Finset.mem_insert_self x C'.carrier, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact le_rfl
      · exact hmin_all z hz'
  left_inv C :=
    Subtype.ext (TopChain.ext (Finset.insert_erase C.property.2.1))
  right_inv p := by
    rcases p with ⟨⟨y, hyfilt⟩, ⟨C', hcard', hyC', hymin'⟩⟩
    rcases Finset.mem_filter.mp hyfilt with ⟨_, hxy⟩
    have hxnot : x ∉ C'.carrier := fun hxC' ↦ not_le_of_gt hxy (hymin' x hxC')
    have hmin_all : ∀ z ∈ C'.carrier, x ≤ z :=
      fun z hz ↦ le_of_lt (lt_of_lt_of_le hxy (hymin' z hz))
    have herase : (insert x C'.carrier).erase x = C'.carrier := Finset.erase_insert hxnot
    have hymin_all : ∀ z ∈ (insert x C'.carrier).erase x, y ≤ z := by
      intro z hz; rw [herase] at hz; exact hymin' z hz
    let C₁ : TopChain S :=
      ⟨insert x C'.carrier, Finset.insert_subset_iff.mpr ⟨hxS, C'.subset⟩,
        Finset.mem_insert_of_mem C'.top_mem,
        by
          rw [Finset.coe_insert]
          exact C'.isChain.insert (fun z hz _ ↦ Or.inl (hmin_all z hz))⟩
    have hex' := C₁.exists_least (Finset.erase_subset x C₁.carrier)
      (by change ((insert x C'.carrier).erase x).Nonempty; rw [herase]; exact ⟨y, hyC'⟩)
    have hy' : Classical.choose hex' = y := by
      have hy'_spec := Classical.choose_spec hex'
      have h1 : Classical.choose hex' ≤ y := hy'_spec.2 y (by rw [herase]; exact hyC')
      have h2 : y ≤ Classical.choose hex' := hymin_all (Classical.choose hex') hy'_spec.1
      exact le_antisymm h1 h2
    exact Sigma.ext (Subtype.ext hy')
      (chainWithMin_heq_of_eq hy' herase _ _)

/-- Combinatorial interpretation of `chainDP S i x`: for `1 ≤ i` and `x ∈ S`, `chainDP S i x`
counts all top-ended chains in `S` of cardinality `i` with minimum element `x`. -/
theorem chainDP_eq_card (S : Finset α) (hTop : ⊤ ∈ S) {i : ℕ} (hi : 1 ≤ i)
    {x : α} (hxS : x ∈ S) [DecidableRel (· ≤ · : α → α → Prop)] :
    chainDP S i x = Fintype.card (ChainWithMin S i x) := by
  induction i, hi using Nat.le_induction generalizing x with
  | base =>
    rw [chainDP_one]
    by_cases hxtop : x = ⊤
    · subst hxtop
      simp only [↓reduceIte]
      refine (Fintype.card_eq_one_iff.mpr ⟨⟨singletonTop hTop, rfl, Finset.mem_singleton_self ⊤,
        fun y hy ↦ by
          simp only [carrier_singletonTop, Finset.mem_singleton] at hy
          subst hy
          exact le_rfl⟩,
        fun C ↦ ?_⟩).symm
      exact Subtype.ext ((C.val.eq_singletonTop_iff_card_eq_one hTop).mpr C.property.1)
    · simp only [hxtop, ↓reduceIte]
      refine (Fintype.card_eq_zero_iff.mpr ⟨fun C ↦ ?_⟩).symm
      have h1 : C.val = singletonTop hTop :=
          (C.val.eq_singletonTop_iff_card_eq_one hTop).mpr C.property.1
      have hmem := C.property.2.1
      rw [h1, carrier_singletonTop, Finset.mem_singleton] at hmem
      exact hxtop hmem
  | succ k hk ih =>
    rw [chainDP_succ S hk x, Fintype.card_congr (chainWithMinSuccEquiv S k hk x hxS),
      Fintype.card_sigma, ← Finset.sum_coe_sort (S.filter (fun y ↦ x < y))]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    exact ih (Finset.mem_filter.mp y.property).1

omit [DecidableEq α] [DecidableRel (· < · : α → α → Prop)] in
private lemma topChainDecomp_heq
    {S : Finset α} {i j : ℕ} (hi : i ∈ Finset.Ico 1 (S.card + 1))
    (hj : j ∈ Finset.Ico 1 (S.card + 1)) (hij : i = j)
    {x y : α} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x = y) (C : TopChain S)
    (h1 : C.carrier.card = i ∧ x ∈ C.carrier ∧ ∀ z ∈ C.carrier, x ≤ z)
    (h2 : C.carrier.card = j ∧ y ∈ C.carrier ∧ ∀ z ∈ C.carrier, y ≤ z) :
    HEq (⟨⟨i, hi⟩, ⟨⟨x, hxS⟩, ⟨C, h1⟩⟩⟩ :
        Σ i : Finset.Ico 1 (S.card + 1), Σ x : S, ChainWithMin S i.val x.val)
      (⟨⟨j, hj⟩, ⟨⟨y, hyS⟩, ⟨C, h2⟩⟩⟩ :
        Σ i : Finset.Ico 1 (S.card + 1), Σ x : S, ChainWithMin S i.val x.val) := by
  subst hij
  subst hxy
  rfl

private noncomputable def topChainDecompEquiv (S : Finset α) :
    TopChain S ≃ Σ i : Finset.Ico 1 (S.card + 1), Σ x : S, ChainWithMin S i.val x.val where
  toFun C :=
    by
      have hpos : 1 ≤ C.carrier.card := C.nonempty.card_pos
      have hle : C.carrier.card ≤ S.card := Finset.card_le_card C.subset
      have hex := C.exists_least (Finset.Subset.refl C.carrier) C.nonempty
      let m : α := Classical.choose hex
      have hspec := Classical.choose_spec hex
      exact ⟨⟨C.carrier.card, Finset.mem_Ico.mpr ⟨hpos, Nat.lt_succ_of_le hle⟩⟩,
        ⟨m, C.subset hspec.1⟩, ⟨C, rfl, hspec.1, hspec.2⟩⟩
  invFun p := p.2.2.val
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨m, hmS⟩, ⟨C, hcard, hmC, hmmin⟩⟩
    have hm' :
        Classical.choose (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty) = m := by
      have hspec := Classical.choose_spec (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty)
      exact le_antisymm (hspec.2 m hmC) (hmmin _ hspec.1)
    exact eq_of_heq (topChainDecomp_heq _ hi hcard _ hmS hm' C _ _)

/-- Combinatorial interpretation of `properChainCount S i`: for `1 ≤ i`, `properChainCount S i`
counts all top-ended chains in `S` of cardinality `i`. -/
theorem properChainCount_eq_card (S : Finset α) (hTop : ⊤ ∈ S) {i : ℕ} (hi : 1 ≤ i)
    [DecidableRel (· ≤ · : α → α → Prop)] :
    properChainCount S i = Fintype.card {C : TopChain S // C.carrier.card = i} := by
  classical
  let e : {C : TopChain S // C.carrier.card = i} ≃ Σ x : S, ChainWithMin S i x.val :=
    { toFun := fun C ↦
        by
          have hex := C.val.exists_least (Finset.Subset.refl C.val.carrier) C.val.nonempty
          let m : α := Classical.choose hex
          have hspec := Classical.choose_spec hex
          exact ⟨⟨m, C.val.subset hspec.1⟩, ⟨C.val, C.property, hspec.1, hspec.2⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨m, hmS⟩, ⟨C, hcard, hmC, hmmin⟩⟩
        have hm' :
            Classical.choose (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty) = m := by
          have hspec :=
            Classical.choose_spec (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty)
          exact le_antisymm (hspec.2 m hmC) (hmmin _ hspec.1)
        exact Sigma.ext (Subtype.ext hm') (chainWithMin_heq_of_eq hm' rfl _ _) }
  rw [properChainCount, Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl (fun x _ ↦ chainDP_eq_card S hTop hi x.property)

/-- No top-ended chain in `S` can have cardinality exceeding `S.card`. -/
lemma properChainCount_eq_zero_of_lt (S : Finset α) (hTop : ⊤ ∈ S) {i : ℕ} (hi : S.card < i) :
    properChainCount S i = 0 := by
  classical
  have hi1 : 1 ≤ i := le_trans (Finset.card_pos.mpr ⟨⊤, hTop⟩) (le_of_lt hi)
  rw [properChainCount_eq_card S hTop hi1, Fintype.card_eq_zero_iff]
  refine ⟨fun C ↦ ?_⟩
  have hle : C.val.carrier.card ≤ S.card := Finset.card_le_card C.val.subset
  omega

/-- Stabilization of chain counts: once `properChainCount S k = 0` for some `k ≥ 1`, all higher
chain counts `properChainCount S m` (`m ≥ k`) vanish. -/
lemma properChainCount_eq_zero_of_le (S : Finset α) {k : ℕ} (hk : 1 ≤ k)
    (hzero : properChainCount S k = 0) {m : ℕ} (hkm : k ≤ m) :
    properChainCount S m = 0 := by
  have hall : ∀ n ≥ k, ∀ x ∈ S, chainDP S n x = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro x hx
      exact Finset.sum_eq_zero_iff.mp hzero x hx
    | succ r hr ih =>
      intro x _
      rw [chainDP_succ S (le_trans hk hr) x]
      exact Finset.sum_eq_zero (fun y hy ↦ ih y (Finset.mem_filter.mp hy).1)
  exact Finset.sum_eq_zero (fun x hx ↦ hall m hkm x hx)

end Recurrence

section LoopAlgorithm

/-- Bounded-fuel auxiliary step for `TopChain.chainDPLoop`. -/
@[expose] def chainDPLoopAux {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (S : Finset α) : ℕ → (α → ℕ) → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, dp, s, acc =>
    if s = 0 then acc
    else
      let dp' : α → ℕ := fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), dp y
      let s' : ℕ := ∑ x ∈ S, dp' x
      chainDPLoopAux S fuel dp' s' (acc + s')

private lemma chainDPLoopAux_add {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (S : Finset α) (fuel : ℕ) (dp : α → ℕ) (s a b : ℕ) :
    chainDPLoopAux S fuel dp s (a + b) = a + chainDPLoopAux S fuel dp s b := by
  induction fuel generalizing dp s b with
  | zero => rfl
  | succ f ih =>
    rw [chainDPLoopAux, chainDPLoopAux]
    split_ifs with hs
    · rfl
    · dsimp only
      rw [add_assoc, ih]

/-- Bounded-fuel auxiliary step for `TopChain.chainDPLoopList`. -/
@[expose] def chainDPLoopListAux {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (S : Finset α) : ℕ → (α → ℕ) → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, dp, s =>
    if s = 0 then []
    else
      let dp' : α → ℕ := fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), dp y
      let s' : ℕ := ∑ x ∈ S, dp' x
      s :: chainDPLoopListAux S fuel dp' s'

private lemma chainDPLoopListAux_sum {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (S : Finset α) (fuel : ℕ) (dp : α → ℕ) (s : ℕ) :
    (chainDPLoopListAux S (fuel + 1) dp s).sum = chainDPLoopAux S fuel dp s s := by
  induction fuel generalizing dp s with
  | zero =>
    rw [chainDPLoopListAux, chainDPLoopAux]
    split_ifs with hs
    · simp [hs]
    · simp [chainDPLoopListAux]
  | succ f ih =>
    rw [chainDPLoopListAux, chainDPLoopAux]
    split_ifs with hs
    · simp [hs]
    · dsimp only
      rw [List.sum_cons, ih, chainDPLoopAux_add]

private lemma chainDPLoopListAux_pos {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (S : Finset α) (fuel : ℕ) (dp : α → ℕ) (s : ℕ) :
    ∀ n ∈ chainDPLoopListAux S fuel dp s, 0 < n := by
  induction fuel generalizing dp s with
  | zero => simp [chainDPLoopListAux]
  | succ f ih =>
    intro n hn
    rw [chainDPLoopListAux] at hn
    split_ifs at hn with hs
    · simp at hn
    · dsimp only at hn
      rcases List.mem_cons.mp hn with rfl | hn'
      · exact Nat.pos_of_ne_zero hs
      · exact ih _ _ n hn'

section LoopDefinitions

variable {α : Type*} [PartialOrder α] [OrderTop α]
  [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]

/-- Halting dynamic programming loop computing `∑ i ≥ 1, properChainCount S i` by iterating the
recurrence while the level sum `s > 0` (halting within at most `S.card` iterations). -/
@[expose] def chainDPLoop (S : Finset α) : ℕ :=
  let dp1 : α → ℕ := fun x ↦ if x = ⊤ then 1 else 0
  let s1 : ℕ := ∑ x ∈ S, dp1 x
  chainDPLoopAux S S.card dp1 s1 s1

/-- Halting dynamic programming loop returning the list of nonzero chain counts
`[L^S_1, L^S_2, ..., L^S_{k-1}]` up to the first step where `L^S_k = 0`. -/
@[expose] def chainDPLoopList (S : Finset α) : List ℕ :=
  let dp1 : α → ℕ := fun x ↦ if x = ⊤ then 1 else 0
  let s1 : ℕ := ∑ x ∈ S, dp1 x
  chainDPLoopListAux S (S.card + 1) dp1 s1

private lemma chainDPLoopAux_eq (S : Finset α) (fuel k : ℕ) (hk : 1 ≤ k) (acc : ℕ) :
    chainDPLoopAux S fuel (chainDP S k) (properChainCount S k) acc =
      acc + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + fuel), properChainCount S i := by
  induction fuel generalizing k acc with
  | zero => simp [chainDPLoopAux]
  | succ f ih =>
    rw [chainDPLoopAux]
    split_ifs with hs
    · have hsum : ∑ i ∈ Finset.Ico (k + 1) (k + 1 + (f + 1)), properChainCount S i = 0 := by
        refine Finset.sum_eq_zero (fun i hi ↦ ?_)
        rw [Finset.mem_Ico] at hi
        exact properChainCount_eq_zero_of_le S hk hs (by omega)
      rw [hsum, add_zero]
    · have hdp' :
          (fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), chainDP S k y) = chainDP S (k + 1) := by
        ext x; exact (chainDP_succ S hk x).symm
      have hs' : (∑ x ∈ S, chainDP S (k + 1) x) = properChainCount S (k + 1) := rfl
      dsimp only
      rw [hdp', hs', ih (k + 1) (by omega) (acc + properChainCount S (k + 1))]
      have hico :
          Finset.Ico (k + 1) (k + 1 + (f + 1)) =
            insert (k + 1) (Finset.Ico (k + 1 + 1) (k + 1 + 1 + f)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Ico (k + 1 + 1) (k + 1 + 1 + f) := by simp
      rw [hico, Finset.sum_insert hnotmem, add_assoc]

/-- The sum of the list returned by `chainDPLoopList S` equals `chainDPLoop S`. -/
theorem chainDPLoopList_sum (S : Finset α) :
    (chainDPLoopList S).sum = chainDPLoop S :=
  chainDPLoopListAux_sum S S.card _ _

/-- Every entry in `chainDPLoopList S` is strictly positive. -/
theorem pos_of_mem_chainDPLoopList (S : Finset α) {n : ℕ} (hn : n ∈ chainDPLoopList S) :
    0 < n :=
  chainDPLoopListAux_pos S (S.card + 1) _ _ n hn

private lemma list_getElem_eq_of_eq {β : Type*} {L R : List β} (h : L = R)
    {m : ℕ} (hm : m < L.length) :
    L[m] = R[m]'(h ▸ hm) := by
  subst h
  rfl

private lemma chainDPLoopListAux_spec (S : Finset α) (hTop : ⊤ ∈ S)
    (fuel k : ℕ) (hk : 1 ≤ k) (hfuel : S.card + 1 < k + fuel) :
    let L := chainDPLoopListAux S fuel (chainDP S k) (properChainCount S k)
    (∀ m, (hm : m < L.length) → L[m] = properChainCount S (k + m)) ∧
      properChainCount S (k + L.length) = 0 := by
  induction fuel generalizing k with
  | zero =>
    dsimp only
    rw [chainDPLoopListAux]
    refine ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _), ?_⟩
    exact properChainCount_eq_zero_of_lt S hTop (by omega)
  | succ f ih =>
    dsimp only
    by_cases hs : properChainCount S k = 0
    · rw [chainDPLoopListAux]
      simp only [hs, ↓reduceIte]
      exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _), by simpa using hs⟩
    · have hdp' :
          (fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), chainDP S k y) = chainDP S (k + 1) := by
        ext x; exact (chainDP_succ S hk x).symm
      have hs' : (∑ x ∈ S, chainDP S (k + 1) x) = properChainCount S (k + 1) := rfl
      let R := properChainCount S k ::
        chainDPLoopListAux S f (chainDP S (k + 1)) (properChainCount S (k + 1))
      have hL :
          chainDPLoopListAux S (f + 1) (chainDP S k) (properChainCount S k) = R := by
        rw [chainDPLoopListAux]
        simp only [hs, ↓reduceIte, hdp', hs', R]
      obtain ⟨ih_get, ih_zero⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [list_getElem_eq_of_eq hL hm]
        have hm' : m < R.length := hL ▸ hm
        cases m with
        | zero => rfl
        | succ m' =>
          simp only [R, List.length_cons, Nat.add_lt_add_iff_right] at hm'
          simpa [R, Nat.add_assoc, Nat.add_comm 1] using ih_get m' hm'
      · rw [hL]
        simpa [R, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih_zero

private lemma chainDPLoopList_eq_aux (S : Finset α) :
    chainDPLoopList S =
      chainDPLoopListAux S (S.card + 1) (chainDP S 1) (properChainCount S 1) := by
  have hdp1 : (fun x : α ↦ if x = ⊤ then 1 else 0) = chainDP S 1 := by
    ext x; exact (chainDP_one S x).symm
  have hs1 : (∑ x ∈ S, chainDP S 1 x) = properChainCount S 1 := rfl
  rw [chainDPLoopList]
  dsimp only
  rw [hdp1, hs1]

/-- Every entry `(chainDPLoopList S)[m]` equals the proper `(m + 1)`-chain count
`properChainCount S (m + 1)`. -/
theorem getElem_chainDPLoopList (S : Finset α) (hTop : ⊤ ∈ S)
    {m : ℕ} (hm : m < (chainDPLoopList S).length) :
    (chainDPLoopList S)[m] = properChainCount S (m + 1) := by
  have heq := chainDPLoopList_eq_aux S
  have hspec := chainDPLoopListAux_spec S hTop (S.card + 1) 1 le_rfl (by omega)
  rw [list_getElem_eq_of_eq heq hm, hspec.1 m (heq ▸ hm), Nat.add_comm 1 m]

/-- At and past the halting index `k = (chainDPLoopList S).length + 1`, all higher chain counts
`properChainCount S m` (`m ≥ k`) vanish. -/
theorem properChainCount_eq_zero_of_length_le (S : Finset α) (hTop : ⊤ ∈ S)
    {m : ℕ} (hm : (chainDPLoopList S).length + 1 ≤ m) :
    properChainCount S m = 0 := by
  have heq := chainDPLoopList_eq_aux S
  have hspec := chainDPLoopListAux_spec S hTop (S.card + 1) 1 le_rfl (by omega)
  have hz : properChainCount S ((chainDPLoopList S).length + 1) = 0 := by
    rw [heq, Nat.add_comm _ 1]
    exact hspec.2
  exact properChainCount_eq_zero_of_le S (Nat.succ_le_succ (Nat.zero_le _)) hz hm

/-- Exact correctness of `chainDPLoop S`: for any `S` containing `⊤`, `chainDPLoop S` equals the
total number of top-ended chains in `S`. -/
theorem chainDPLoop_eq_card (S : Finset α) (hTop : ⊤ ∈ S)
    [DecidableRel (· ≤ · : α → α → Prop)] :
    chainDPLoop S = Fintype.card (TopChain S) := by
  classical
  have hdp1 : (fun x : α ↦ if x = ⊤ then 1 else 0) = chainDP S 1 := by
    ext x; exact (chainDP_one S x).symm
  have hs1 : (∑ x ∈ S, chainDP S 1 x) = properChainCount S 1 := rfl
  rw [chainDPLoop]
  dsimp only
  rw [hdp1, hs1, chainDPLoopAux_eq S S.card 1 le_rfl (properChainCount S 1)]
  have hsum_ico :
      properChainCount S 1 + ∑ i ∈ Finset.Ico (1 + 1) (1 + 1 + S.card), properChainCount S i =
        ∑ i ∈ Finset.Ico 1 (S.card + 2), properChainCount S i := by
    have hico1 : Finset.Ico 1 (S.card + 2) =
        insert 1 (Finset.Ico (1 + 1) (1 + 1 + S.card)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico1, Finset.sum_insert (by simp)]
  have hico2 : Finset.Ico 1 (S.card + 2) =
      insert (S.card + 1) (Finset.Ico 1 (S.card + 1)) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : S.card + 1 ∉ Finset.Ico 1 (S.card + 1) := by simp
  rw [hsum_ico, hico2, Finset.sum_insert hnotmem,
    properChainCount_eq_zero_of_lt S hTop (Nat.lt_succ_self S.card), zero_add]
  rw [Fintype.card_congr (topChainDecompEquiv S), Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (Finset.Ico 1 (S.card + 1))]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [properChainCount_eq_card S hTop (Finset.mem_Ico.mp i.property).1]
  let e : {C : TopChain S // C.carrier.card = i} ≃ Σ x : S, ChainWithMin S i x.val :=
    { toFun := fun C ↦
        by
          have hex := C.val.exists_least (Finset.Subset.refl C.val.carrier) C.val.nonempty
          let m : α := Classical.choose hex
          have hspec := Classical.choose_spec hex
          exact ⟨⟨m, C.val.subset hspec.1⟩, ⟨C.val, C.property, hspec.1, hspec.2⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨m, hmS⟩, ⟨C, hcard, hmC, hmmin⟩⟩
        have hm' :
            Classical.choose (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty) = m := by
          have hspec :=
            Classical.choose_spec (C.exists_least (Finset.Subset.refl C.carrier) C.nonempty)
          exact le_antisymm (hspec.2 m hmC) (hmmin _ hspec.1)
        exact Sigma.ext (Subtype.ext hm') (chainWithMin_heq_of_eq hm' rfl _ _) }
  rw [Fintype.card_congr e, Fintype.card_sigma]

/-- Exact correctness of `chainDPLoop S` expressed with `Nat.card (TopChain S)`. -/
theorem chainDPLoop_eq_natCard (S : Finset α) (hTop : ⊤ ∈ S) :
    chainDPLoop S = Nat.card (TopChain S) := by
  classical
  have : DecidableRel (· ≤ · : α → α → Prop) := Classical.decRel _
  rw [Nat.card_eq_fintype_card]
  exact chainDPLoop_eq_card S hTop

/-- When `⊤ ∈ S`, `chainDPLoopList S` is nonempty (`1 ≤ (chainDPLoopList S).length`). -/
lemma length_chainDPLoopList_pos (S : Finset α) (hTop : ⊤ ∈ S) :
    1 ≤ (chainDPLoopList S).length := by
  have hsum : (chainDPLoopList S).sum ≠ 0 := by
    classical
    have : DecidableRel (· ≤ · : α → α → Prop) := Classical.decRel _
    rw [chainDPLoopList_sum, chainDPLoop_eq_card S hTop]
    exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨singletonTop hTop⟩)
  have hne : chainDPLoopList S ≠ [] := by
    intro h
    simp [h] at hsum
  exact List.length_pos_iff_ne_nil.mpr hne

/-- The length of `chainDPLoopList S` never exceeds `S.card`. -/
lemma length_chainDPLoopList_le (S : Finset α) :
    (chainDPLoopList S).length ≤ S.card := by
  by_cases hTop : ⊤ ∈ S
  · by_contra hgt
    have hge : S.card + 1 ≤ (chainDPLoopList S).length := by omega
    have hmem : (chainDPLoopList S)[S.card] ∈ chainDPLoopList S := List.getElem_mem _
    have hpos := pos_of_mem_chainDPLoopList S hmem
    rw [getElem_chainDPLoopList S hTop (by omega),
      properChainCount_eq_zero_of_lt S hTop (Nat.lt_succ_self S.card)] at hpos
    omega
  · have hs1 : (∑ x ∈ S, if x = ⊤ then 1 else 0) = 0 := by simp [hTop]
    have hempty : chainDPLoopList S = [] := by
      rw [chainDPLoopList, chainDPLoopListAux]
      simp [hs1]
    simp [hempty]

end LoopDefinitions

private def filterLtEquiv {α β : Type*} [LT α] [LT β]
    [DecidableRel (· < · : α → α → Prop)] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val) (x : S) :
    {y : α // y ∈ S.filter (fun y ↦ x.val < y)} ≃
      {y : β // y ∈ T.filter (fun y ↦ (e x).val < y)} where
  toFun y :=
    have hy := Finset.mem_filter.mp y.property
    ⟨(e ⟨y.val, hy.1⟩).val, Finset.mem_filter.mpr
      ⟨(e ⟨y.val, hy.1⟩).property, (hlt x ⟨y.val, hy.1⟩).mp hy.2⟩⟩
  invFun z :=
    have hz := Finset.mem_filter.mp z.property
    ⟨(e.symm ⟨z.val, hz.1⟩).val, Finset.mem_filter.mpr
      ⟨(e.symm ⟨z.val, hz.1⟩).property,
        (hlt x (e.symm ⟨z.val, hz.1⟩)).mpr (by rw [e.apply_symm_apply]; exact hz.2)⟩⟩
  left_inv y := by ext; simp
  right_inv z := by ext; simp

/-- Order-preserving bijection invariance of `chainDP`: if `e : S ≃ T` preserves `⊤` and `<`,
then `chainDP S i x.1 = chainDP T i (e x).1` for all `i : ℕ` and `x : S`. -/
theorem chainDP_congr {α β : Type*} [PartialOrder α] [OrderTop α]
    [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]
    [PartialOrder β] [OrderTop β]
    [DecidableEq β] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (htop : ∀ x : S, x.val = ⊤ ↔ (e x).val = ⊤)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val)
    (i : ℕ) (x : S) :
    chainDP S i x.val = chainDP T i (e x).val := by
  induction i generalizing x with
  | zero => simp [chainDP]
  | succ k ih =>
    cases k with
    | zero =>
      rw [chainDP_one, chainDP_one]
      by_cases hx : x.val = ⊤
      · simp [hx, (htop x).mp hx]
      · have hx' : (e x).val ≠ ⊤ := fun h ↦ hx ((htop x).mpr h)
        simp [hx, hx']
    | succ m =>
      rw [chainDP_succ S (Nat.succ_pos m), chainDP_succ T (Nat.succ_pos m),
        ← Finset.sum_coe_sort (S.filter (fun y ↦ x.val < y)),
        ← Finset.sum_coe_sort (T.filter (fun y ↦ (e x).val < y))]
      refine Fintype.sum_equiv (filterLtEquiv e hlt x) _ _ (fun y ↦ ?_)
      have hy := Finset.mem_filter.mp y.property
      exact ih ⟨y.val, hy.1⟩

/-- Order-preserving bijection invariance of `properChainCount`. -/
theorem properChainCount_congr {α β : Type*} [PartialOrder α] [OrderTop α]
    [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]
    [PartialOrder β] [OrderTop β]
    [DecidableEq β] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (htop : ∀ x : S, x.val = ⊤ ↔ (e x).val = ⊤)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val)
    (i : ℕ) :
    properChainCount S i = properChainCount T i := by
  rw [properChainCount, properChainCount, ← Finset.sum_coe_sort S, ← Finset.sum_coe_sort T]
  exact Fintype.sum_equiv e _ _ (fun x ↦ chainDP_congr e htop hlt i x)

private lemma chainDPLoopAux_congr {α β : Type*} [LT α] [LT β]
    [DecidableRel (· < · : α → α → Prop)] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val)
    (fuel : ℕ) (dpS : α → ℕ) (dpT : β → ℕ)
    (hdp : ∀ x : S, dpS x.val = dpT (e x).val) (s : ℕ) (acc : ℕ) :
    chainDPLoopAux S fuel dpS s acc = chainDPLoopAux T fuel dpT s acc := by
  induction fuel generalizing dpS dpT hdp s acc with
  | zero => simp [chainDPLoopAux]
  | succ f ih =>
    rw [chainDPLoopAux, chainDPLoopAux]
    split_ifs with hs
    · rfl
    · dsimp only
      let dpS' : α → ℕ := fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), dpS y
      let dpT' : β → ℕ := fun x ↦ ∑ y ∈ T.filter (fun y ↦ x < y), dpT y
      have hdp' : ∀ x : S, dpS' x.val = dpT' (e x).val := by
        intro x
        dsimp only [dpS', dpT']
        rw [← Finset.sum_coe_sort (S.filter (fun y ↦ x.val < y)),
          ← Finset.sum_coe_sort (T.filter (fun y ↦ (e x).val < y))]
        exact Fintype.sum_equiv (filterLtEquiv e hlt x) _ _
          (fun y ↦ hdp ⟨y.val, (Finset.mem_filter.mp y.property).1⟩)
      have hs' : (∑ x ∈ S, dpS' x) = ∑ x ∈ T, dpT' x := by
        rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort T]
        exact Fintype.sum_equiv e _ _ hdp'
      rw [hs']
      exact ih dpS' dpT' hdp' (∑ x ∈ T, dpT' x) (acc + ∑ x ∈ T, dpT' x)

private lemma chainDPLoopListAux_congr {α β : Type*} [LT α] [LT β]
    [DecidableRel (· < · : α → α → Prop)] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val)
    (fuel : ℕ) (dpS : α → ℕ) (dpT : β → ℕ)
    (hdp : ∀ x : S, dpS x.val = dpT (e x).val) (s : ℕ) :
    chainDPLoopListAux S fuel dpS s = chainDPLoopListAux T fuel dpT s := by
  induction fuel generalizing dpS dpT hdp s with
  | zero => simp [chainDPLoopListAux]
  | succ f ih =>
    rw [chainDPLoopListAux, chainDPLoopListAux]
    split_ifs with hs
    · rfl
    · dsimp only
      let dpS' : α → ℕ := fun x ↦ ∑ y ∈ S.filter (fun y ↦ x < y), dpS y
      let dpT' : β → ℕ := fun x ↦ ∑ y ∈ T.filter (fun y ↦ x < y), dpT y
      have hdp' : ∀ x : S, dpS' x.val = dpT' (e x).val := by
        intro x
        dsimp only [dpS', dpT']
        rw [← Finset.sum_coe_sort (S.filter (fun y ↦ x.val < y)),
          ← Finset.sum_coe_sort (T.filter (fun y ↦ (e x).val < y))]
        exact Fintype.sum_equiv (filterLtEquiv e hlt x) _ _
          (fun y ↦ hdp ⟨y.val, (Finset.mem_filter.mp y.property).1⟩)
      have hs' : (∑ x ∈ S, dpS' x) = ∑ x ∈ T, dpT' x := by
        rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort T]
        exact Fintype.sum_equiv e _ _ hdp'
      rw [hs', ih dpS' dpT' hdp' (∑ x ∈ T, dpT' x)]

/-- Order-preserving bijection invariance of `chainDPLoop`: if `e : S ≃ T` preserves `⊤` and `<`,
then `chainDPLoop S = chainDPLoop T`. -/
theorem chainDPLoop_congr {α β : Type*} [PartialOrder α] [OrderTop α]
    [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]
    [PartialOrder β] [OrderTop β]
    [DecidableEq β] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (htop : ∀ x : S, x.val = ⊤ ↔ (e x).val = ⊤)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val) :
    chainDPLoop S = chainDPLoop T := by
  have hcard : S.card = T.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe T]
    exact Fintype.card_congr e
  have hdp1 : ∀ x : S, (if x.val = ⊤ then 1 else 0) = (if (e x).val = ⊤ then 1 else 0) := by
    intro x
    by_cases hx : x.val = ⊤
    · simp [hx, (htop x).mp hx]
    · have hx' : (e x).val ≠ ⊤ := fun h ↦ hx ((htop x).mpr h)
      simp [hx, hx']
  have hs1 : (∑ x ∈ S, if x = ⊤ then 1 else 0) = (∑ x ∈ T, if x = ⊤ then 1 else 0) := by
    rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort T]
    exact Fintype.sum_equiv e _ _ hdp1
  rw [chainDPLoop, chainDPLoop]
  dsimp only
  rw [hcard, hs1]
  exact chainDPLoopAux_congr e hlt T.card _ _ hdp1 _ _

/-- Order-preserving bijection invariance of `chainDPLoopList`: if `e : S ≃ T` preserves `⊤`
and `<`, then `chainDPLoopList S = chainDPLoopList T`. -/
theorem chainDPLoopList_congr {α β : Type*} [PartialOrder α] [OrderTop α]
    [DecidableEq α] [DecidableRel (· < · : α → α → Prop)]
    [PartialOrder β] [OrderTop β]
    [DecidableEq β] [DecidableRel (· < · : β → β → Prop)]
    {S : Finset α} {T : Finset β} (e : S ≃ T)
    (htop : ∀ x : S, x.val = ⊤ ↔ (e x).val = ⊤)
    (hlt : ∀ x y : S, x.val < y.val ↔ (e x).val < (e y).val) :
    chainDPLoopList S = chainDPLoopList T := by
  have hcard : S.card = T.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe T]
    exact Fintype.card_congr e
  have hdp1 : ∀ x : S, (if x.val = ⊤ then 1 else 0) = (if (e x).val = ⊤ then 1 else 0) := by
    intro x
    by_cases hx : x.val = ⊤
    · simp [hx, (htop x).mp hx]
    · have hx' : (e x).val ≠ ⊤ := fun h ↦ hx ((htop x).mpr h)
      simp [hx, hx']
  have hs1 : (∑ x ∈ S, if x = ⊤ then 1 else 0) = (∑ x ∈ T, if x = ⊤ then 1 else 0) := by
    rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort T]
    exact Fintype.sum_equiv e _ _ hdp1
  rw [chainDPLoopList, chainDPLoopList]
  dsimp only
  rw [hcard, hs1]
  exact chainDPLoopListAux_congr e hlt (T.card + 1) _ _ hdp1 _

end LoopAlgorithm

end DynamicProgramming

end TopChain

/-! ### 2. Subgroup and Normal Subgroup Chain Counting in Finite Nontrivial Groups -/

namespace Subgroup

/-- The finite set $SG^*(G)$ of all nontrivial subgroups of a finite group `G`. -/
@[expose] noncomputable def nontrivialSubgroups (G : Type*) [Group G] [Finite G] :
    Finset (Subgroup G) := by
  classical exact (allSubgroups G).erase ⊥

/-- Membership in `Subgroup.nontrivialSubgroups G`. -/
@[simp] lemma mem_nontrivialSubgroups {G : Type*} [Group G] [Finite G] {H : Subgroup G} :
    H ∈ nontrivialSubgroups G ↔ H ≠ ⊥ := by
  classical
  simp [nontrivialSubgroups]

/-- For a nontrivial group `G`, `⊤ ∈ Subgroup.nontrivialSubgroups G`. -/
lemma top_mem_nontrivialSubgroups {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (⊤ : Subgroup G) ∈ nontrivialSubgroups G :=
  mem_nontrivialSubgroups.mpr top_ne_bot

/-- The finite set $SG_n^*(G)$ of all nontrivial normal subgroups of a finite group `G`. -/
@[expose] noncomputable def nontrivialNormalSubgroups (G : Type*) [Group G] [Finite G] :
    Finset (Subgroup G) := by
  classical exact (allNormalSubgroups G).erase ⊥

/-- Membership in `Subgroup.nontrivialNormalSubgroups G`. -/
@[simp] lemma mem_nontrivialNormalSubgroups {G : Type*} [Group G] [Finite G] {H : Subgroup G} :
    H ∈ nontrivialNormalSubgroups G ↔ H.Normal ∧ H ≠ ⊥ := by
  classical
  simp only [nontrivialNormalSubgroups, Finset.mem_erase, mem_allNormalSubgroups, ne_eq]
  exact and_comm

/-- For a nontrivial group `G`, `⊤ ∈ Subgroup.nontrivialNormalSubgroups G`. -/
lemma top_mem_nontrivialNormalSubgroups {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (⊤ : Subgroup G) ∈ nontrivialNormalSubgroups G :=
  mem_nontrivialNormalSubgroups.mpr ⟨inferInstance, top_ne_bot⟩

end Subgroup

private def topChainEraseBotEquiv {α : Type*} [PartialOrder α] [BoundedOrder α]
    [DecidableEq α] {S : Finset α} (hbot_lt_top : (⊥ : α) < ⊤) (hbotS : (⊥ : α) ∈ S) :
    TopChain S ≃ TopChain (S.erase (⊥ : α)) × Bool where
  toFun C :=
    if hbot : (⊥ : α) ∈ C.carrier then
      (⟨C.carrier.erase ⊥,
        Finset.erase_subset_erase ⊥ C.subset,
        Finset.mem_erase.mpr ⟨ne_of_gt hbot_lt_top, C.top_mem⟩,
        C.isChain.mono (Finset.erase_subset ⊥ C.carrier)⟩, true)
    else
      (⟨C.carrier,
        fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hbot (h ▸ hx), C.subset hx⟩,
        C.top_mem,
        C.isChain⟩, false)
  invFun
    | (C, true) =>
      ⟨insert ⊥ C.carrier,
        Finset.insert_subset_iff.mpr ⟨hbotS, (Finset.erase_subset ⊥ S).trans' C.subset⟩,
        Finset.mem_insert_of_mem C.top_mem,
        by rw [Finset.coe_insert]; exact C.isChain.insert (fun _ _ _ ↦ Or.inl bot_le)⟩
    | (C, false) =>
      ⟨C.carrier, C.subset.trans (Finset.erase_subset ⊥ S), C.top_mem, C.isChain⟩
  left_inv C := by
    by_cases hbot : (⊥ : α) ∈ C.carrier
    · ext x; simp [hbot, Finset.insert_erase hbot]
    · ext x; simp [hbot]
  right_inv
    | (C, true) => by
      have hnot : (⊥ : α) ∉ C.carrier := fun h ↦ (Finset.mem_erase.mp (C.subset h)).1 rfl
      simp [Finset.erase_insert hnot]
    | (C, false) => by
      have hnot : (⊥ : α) ∉ C.carrier := fun h ↦ (Finset.mem_erase.mp (C.subset h)).1 rfl
      simp [hnot]

private lemma nontrivialSubgroups_eq_erase (G : Type*) [Group G] [Finite G]
    [DecidableEq (Subgroup G)] :
    Subgroup.nontrivialSubgroups G = (Subgroup.allSubgroups G).erase ⊥ := by
  ext H
  simp

private lemma nontrivialNormalSubgroups_eq_erase (G : Type*) [Group G] [Finite G]
    [DecidableEq (Subgroup G)] :
    Subgroup.nontrivialNormalSubgroups G = (Subgroup.allNormalSubgroups G).erase ⊥ := by
  ext H
  simp [and_comm]

/-- Counting Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups of a finite nontrivial group
`G` via proper $k$-chains in $SG^*(G)$:
`Nat.card (Quotient (FuzzySubgroup.chainSetoid G)) =`
`2 * TopChain.chainDPLoop (Subgroup.nontrivialSubgroups G)`. -/
theorem FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop
    (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [DecidableEq (Subgroup G)] [DecidableRel (· < · : Subgroup G → Subgroup G → Prop)] :
    Nat.card (Quotient (FuzzySubgroup.chainSetoid G)) =
      2 * TopChain.chainDPLoop (Subgroup.nontrivialSubgroups G) := by
  rw [Nat.card_congr (FuzzySubgroup.quotientChainEquivTopChain G)]
  have hlt : (⊥ : Subgroup G) < ⊤ := bot_lt_top
  rw [Nat.card_congr (topChainEraseBotEquiv hlt (Subgroup.mem_allSubgroups ⊥)),
    Nat.card_prod, (by simp : Nat.card Bool = 2), _root_.mul_comm,
    ← nontrivialSubgroups_eq_erase G]
  congr 1
  exact (TopChain.chainDPLoop_eq_natCard (Subgroup.nontrivialSubgroups G)
    Subgroup.top_mem_nontrivialSubgroups).symm

/-- Counting Tărnăuceanu–Bentea equivalence classes of normal fuzzy subgroups of a finite
nontrivial group `G` via proper $k$-chains in $SG_n^*(G)$:
`Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid G)) =`
`2 * TopChain.chainDPLoop (Subgroup.nontrivialNormalSubgroups G)`. -/
theorem NormalFuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop
    (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [DecidableEq (Subgroup G)] [DecidableRel (· < · : Subgroup G → Subgroup G → Prop)] :
    Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid G)) =
      2 * TopChain.chainDPLoop (Subgroup.nontrivialNormalSubgroups G) := by
  rw [Nat.card_congr (NormalFuzzySubgroup.quotientChainEquivTopChain G)]
  have hlt : (⊥ : Subgroup G) < ⊤ := bot_lt_top
  have hbotN : (⊥ : Subgroup G) ∈ Subgroup.allNormalSubgroups G :=
    (Subgroup.mem_allNormalSubgroups ⊥).mpr inferInstance
  rw [Nat.card_congr (topChainEraseBotEquiv hlt hbotN),
    Nat.card_prod, (by simp : Nat.card Bool = 2), _root_.mul_comm,
    ← nontrivialNormalSubgroups_eq_erase G]
  congr 1
  exact (TopChain.chainDPLoop_eq_natCard (Subgroup.nontrivialNormalSubgroups G)
    Subgroup.top_mem_nontrivialNormalSubgroups).symm

/-- Sharpness of `[Nontrivial G]` in `FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop`: on
any trivial (subsingleton) finite group `G`, there is `1` Tărnăuceanu–Bentea class, whereas
`Subgroup.nontrivialSubgroups G = ∅` and `2 * TopChain.chainDPLoop ∅ = 0 ≠ 1`. -/
theorem FuzzySubgroup.not_natCard_chain_eq_two_mul_chainDPLoop_subsingleton
    (G : Type*) [Group G] [Finite G] [Subsingleton G]
    [DecidableEq (Subgroup G)] [DecidableRel (· < · : Subgroup G → Subgroup G → Prop)] :
    Nat.card (Quotient (FuzzySubgroup.chainSetoid G)) = 1 ∧
      2 * TopChain.chainDPLoop (Subgroup.nontrivialSubgroups G) = 0 := by
  have hempty : Subgroup.nontrivialSubgroups G = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro H hH
    rw [Subgroup.mem_nontrivialSubgroups] at hH
    apply hH
    ext x
    simp [Subsingleton.elim x 1]
  have hdp0 : TopChain.chainDPLoop (Subgroup.nontrivialSubgroups G) = 0 := by
    rw [hempty, TopChain.chainDPLoop, Finset.card_empty]
    simp [TopChain.chainDPLoopAux]
  have hcard1 : Nat.card (Quotient (FuzzySubgroup.chainSetoid G)) = 1 := by
    have : Subsingleton (Quotient (FuzzySubgroup.chainSetoid G)) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      induction q₁ using Quotient.inductionOn with
      | h μ₁ =>
        induction q₂ using Quotient.inductionOn with
        | h μ₂ =>
          apply Quotient.sound
          intro x y
          simp [Subsingleton.elim x y]
    have : Nonempty (Quotient (FuzzySubgroup.chainSetoid G)) :=
      ⟨Quotient.mk (FuzzySubgroup.chainSetoid G) (FuzzySubgroup.ofSubgroup ⊥ 1 1 le_rfl)⟩
    exact Nat.card_unique
  exact ⟨hcard1, by rw [hdp0, mul_zero]⟩

end PaperLib
