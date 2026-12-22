module

public import PaperLib.Combinatorics.Matroid.Rank
public import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Symmetric Basis Exchange, Brualdi's Bijection, and Transversal Matroids

This module establishes the symmetric basis exchange property for arbitrary (possibly infinite)
matroids, Brualdi's bijective forward and reverse basis exchange theorems whenever two bases have
finite symmetric difference, transversal matroids on arbitrary ground sets indexed by finite
families together with the Kőnig–Hall–Ore rank formula (in both `ℕ∞` and `ℕ`, and in both
`Finset.hallDeficiency` and `DecidableEq`-free subset-infimum forms), and finitary partition
matroids along pairwise disjoint blocks with finite capacities, rank bounds, and uniform
direct-sum decompositions.

## Main declarations

- `Matroid.IsBase.symmetric_exchange`, `Matroid.IsBasis.symmetric_exchange`,
  `Matroid.IsBasis'.symmetric_exchange`: symmetric basis exchange for bases and set-bases at full
  infinite generality.
- `Matroid.IsBase.encard_sdiff_eq`, `Matroid.IsBase.finite_sdiff_iff`,
  `Matroid.IsBase.ncard_sdiff_eq`: equicardinality and simultaneous finiteness of `B₁ \ B₂` and
  `B₂ \ B₁` via contraction of `B₁ ∩ B₂`.
- `Matroid.IsBase.exists_exchange_equiv`, `Matroid.IsBase.exchangeEquiv`,
  `Matroid.IsBase.isBase_insert_exchangeEquiv`, `Matroid.IsBase.exchangeEquivOfRankFinite`:
  Brualdi's forward exchange bijection `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)`.
- `Matroid.IsBase.exists_reverse_exchange_equiv`, `Matroid.IsBase.reverseExchangeEquiv`,
  `Matroid.IsBase.isBase_insert_reverseExchangeEquiv`,
  `Matroid.IsBase.reverseExchangeEquivOfRankFinite`: Brualdi's reverse exchange bijection
  `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` proved via matroid duality.
- `Matroid.IsPartialTransversal`, `Matroid.transversalMatroid`: partial transversals of
  `A : ι → Set α` and the transversal matroid on `E` under `[Finite ι]`, with `RankFinite` and
  `[Nontrivial α]` non-vacuity / non-tautology witnesses.
- `Matroid.transversalMatroid_rk_eq_sub_hallDeficiency`, `Matroid.transversalMatroid_rk_eq_iInf`,
  `Matroid.transversalMatroid_eRk_eq_iInf`, `Matroid.exists_finset_transversalMatroid_rk_eq`:
  the Kőnig–Hall–Ore subset and global rank theorems in `ℕ` and `ℕ∞`.
- `Matroid.partitionMatroid`, `Matroid.partitionMatroid_isLoop_of_notMem_iUnion`,
  `Matroid.partitionMatroid_rank_le`, `Matroid.partitionMatroid_eq_disjointSigma_unifOn`,
  `Matroid.partitionMatroid_one_eq_transversalMatroid`: finitary partition matroids, off-union
  loops, finite-rank bounds, uniform direct-sum identification, and unit-capacity agreement with
  `Matroid.transversalMatroid`.

## References

* Mateja Šajna, Andrew Wagner, *Covering hypergraphs are eulerian*, arXiv:2101.04561 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matroid

open Set Function
open scoped Function

/-! ### Symmetric Basis Exchange -/

section SymmetricExchange

variable {α : Type*} {M : Matroid α} {B₁ B₂ I₁ I₂ X : Set α} {x : α}

/-- Symmetric basis exchange at full (possibly infinite) generality: for any two bases `B₁` and
`B₂` of `M` and any `x ∈ B₁ \ B₂`, there exists `y ∈ B₂ \ B₁` such that both
`insert y (B₁ \ {x})` and `insert x (B₂ \ {y})` are bases of `M`. -/
theorem IsBase.symmetric_exchange (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁,
      M.IsBase (insert y (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {y})) := by
  have hxE : x ∈ M.E := hB₁.subset_ground hx.1
  have hC : M.IsCircuit (M.fundCircuit x B₂) := hB₂.fundCircuit_isCircuit hxE hx.2
  have hK : M.IsCocircuit (M.fundCocircuit x B₁) := fundCocircuit_isCocircuit hx.1 hB₁
  have hxCK : x ∈ M.fundCircuit x B₂ ∩ M.fundCocircuit x B₁ :=
    ⟨M.mem_fundCircuit x B₂, M.mem_fundCocircuit x B₁⟩
  obtain ⟨y, hyCK, hyx⟩ :=
    ((nontrivial_iff_ne_singleton hxCK).mpr (hC.inter_isCocircuit_ne_singleton hK)).exists_ne x
  have hyB₂ : y ∈ B₂ :=
    (M.fundCircuit_subset_insert x B₂ hyCK.1).elim (fun h ↦ (hyx h).elim) id
  have hyB₁ : y ∉ B₁ :=
    (M.fundCocircuit_subset_insert_compl x B₁ hyCK.2).elim (fun h ↦ (hyx h).elim) And.right
  refine ⟨y, ⟨hyB₂, hyB₁⟩, ?_, ?_⟩
  · have hyfc : x ∈ M.fundCircuit y B₁ := hB₁.mem_fundCocircuit_iff_mem_fundCircuit.mp hyCK.2
    have hycl : y ∈ M.closure B₁ := by rw [hB₁.closure_eq]; exact hB₂.subset_ground hyB₂
    rw [hB₁.indep.mem_fundCircuit_iff hycl hyB₁] at hyfc
    rw [insert_sdiff_singleton_comm hyx]
    exact hB₁.exchange_isBase_of_indep' hx.1 hyB₁ hyfc
  · have hxfc : y ∈ M.fundCircuit x B₂ := hyCK.1
    rw [hB₂.indep.mem_fundCircuit_iff (by rw [hB₂.closure_eq]; exact hxE) hx.2] at hxfc
    rw [insert_sdiff_singleton_comm hyx.symm]
    exact hB₂.exchange_isBase_of_indep' hyB₂ hx.2 hxfc

/-- Symmetric exchange for bases `I₁` and `I₂` of `X ⊆ M.E`: for any `x ∈ I₁ \ I₂`, there exists
`y ∈ I₂ \ I₁` such that both `insert y (I₁ \ {x})` and `insert x (I₂ \ {y})` are bases of `X`. -/
theorem IsBasis.symmetric_exchange (hI₁ : M.IsBasis I₁ X) (hI₂ : M.IsBasis I₂ X)
    (hx : x ∈ I₁ \ I₂) :
    ∃ y ∈ I₂ \ I₁,
      M.IsBasis (insert y (I₁ \ {x})) X ∧ M.IsBasis (insert x (I₂ \ {y})) X := by
  obtain ⟨y, hy, h₁, h₂⟩ := hI₁.isBase_restrict.symmetric_exchange hI₂.isBase_restrict hx
  exact ⟨y, hy, (isBase_restrict_iff hI₁.subset_ground).mp h₁,
    (isBase_restrict_iff hI₂.subset_ground).mp h₂⟩

/-- Symmetric exchange for `IsBasis'` sets `I₁` and `I₂` of an arbitrary set `X : Set α`
(without assuming `X ⊆ M.E`). -/
theorem IsBasis'.symmetric_exchange (hI₁ : M.IsBasis' I₁ X) (hI₂ : M.IsBasis' I₂ X)
    (hx : x ∈ I₁ \ I₂) :
    ∃ y ∈ I₂ \ I₁,
      M.IsBasis' (insert y (I₁ \ {x})) X ∧ M.IsBasis' (insert x (I₂ \ {y})) X := by
  obtain ⟨y, hy, h₁, h₂⟩ := hI₁.isBase_restrict.symmetric_exchange hI₂.isBase_restrict hx
  exact ⟨y, hy, isBase_restrict_iff'.mp h₁, isBase_restrict_iff'.mp h₂⟩

end SymmetricExchange

/-! ### Brualdi's Bijective Basis Exchange Theorem -/

section Brualdi

variable {α : Type*} {M : Matroid α} {B₁ B₂ : Set α}

private lemma contract_inter_isBase_sdiff (hB₁ : M.IsBase B₁) (B₂ : Set α) :
    (M ／ (B₁ ∩ B₂)).IsBase (B₁ \ B₂) := by
  rw [(hB₁.indep.inter_right B₂).contract_isBase_iff]
  refine ⟨?_, disjoint_of_subset_right inter_subset_right disjoint_sdiff_left⟩
  rwa [sdiff_union_inter]

/-- For any two bases `B₁` and `B₂` of a matroid `M`, their set differences `B₁ \ B₂` and
`B₂ \ B₁` are both bases of `M ／ (B₁ ∩ B₂)` and hence have equal `ℕ∞`-cardinality. -/
theorem IsBase.encard_sdiff_eq (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    (B₁ \ B₂).encard = (B₂ \ B₁).encard := by
  have h₁ := contract_inter_isBase_sdiff hB₁ B₂
  have h₂ : (M ／ (B₁ ∩ B₂)).IsBase (B₂ \ B₁) := by
    rw [inter_comm]
    exact contract_inter_isBase_sdiff hB₂ B₁
  exact h₁.encard_eq_encard_of_isBase h₂

/-- For any two bases `B₁` and `B₂` of `M`, `B₁ \ B₂` is finite iff `B₂ \ B₁` is finite. -/
theorem IsBase.finite_sdiff_iff (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    (B₁ \ B₂).Finite ↔ (B₂ \ B₁).Finite :=
  finite_iff_finite_of_encard_eq_encard (hB₁.encard_sdiff_eq hB₂)

/-- For any two bases `B₁` and `B₂` of `M`, `(B₁ \ B₂).ncard = (B₂ \ B₁).ncard`. -/
theorem IsBase.ncard_sdiff_eq (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    (B₁ \ B₂).ncard = (B₂ \ B₁).ncard := by
  rw [ncard_def, hB₁.encard_sdiff_eq hB₂, ← ncard_def]

/-- **Brualdi's forward bijective basis exchange theorem**: for any two bases `B₁` and `B₂` of
a matroid `M` with `B₁ \ B₂` finite, there exists a bijection `φ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)`
such that `insert (φ x) (B₁ \ {x})` is a base of `M` for every `x : ↑(B₁ \ B₂)`. -/
theorem IsBase.exists_exchange_equiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) :
    ∃ φ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁),
      ∀ x : ↑(B₁ \ B₂), M.IsBase (insert (φ x : α) (B₁ \ {(x : α)})) := by
  classical
  have hfin₂ : (B₂ \ B₁).Finite := (hB₁.finite_sdiff_iff hB₂).mp hfin
  let _ : Fintype ↑(B₁ \ B₂) := hfin.fintype
  let _ : Fintype ↑(B₂ \ B₁) := hfin₂.fintype
  let N : Matroid α := M ／ (B₁ ∩ B₂)
  have hD₁ : N.IsBase (B₁ \ B₂) := contract_inter_isBase_sdiff hB₁ B₂
  have hD₂ : N.IsBase (B₂ \ B₁) := by
    rw [show N = M ／ (B₂ ∩ B₁) by rw [inter_comm]]
    exact contract_inter_isBase_sdiff hB₂ B₁
  let t : ↑(B₁ \ B₂) → Finset ↑(B₂ \ B₁) :=
    fun x ↦ Finset.univ.filter fun y ↦ M.IsBase (insert (y : α) (B₁ \ {(x : α)}))
  have hHall : ∀ s : Finset ↑(B₁ \ B₂), s.card ≤ (s.biUnion t).card := by
    intro s
    let Xs : Set α := Subtype.val '' (s : Set ↑(B₁ \ B₂))
    let Ys : Set α := Subtype.val '' ((s.biUnion t : Set ↑(B₂ \ B₁)))
    have hXs_sub : Xs ⊆ B₁ \ B₂ := by rintro _ ⟨x, -, rfl⟩; exact x.property
    have hcl : B₂ \ B₁ ⊆ N.closure (((B₁ \ B₂) \ Xs) ∪ Ys) := by
      intro b hb
      by_cases hbYs : b ∈ Ys
      · exact N.mem_closure_of_mem' (Or.inr hbYs) (hD₂.subset_ground hb)
      refine N.closure_subset_closure subset_union_left ?_
      have hbE : b ∈ N.E := hD₂.subset_ground hb
      have hbD₁ : b ∉ B₁ \ B₂ := fun h ↦ hb.2 h.1
      have hC : N.IsCircuit (N.fundCircuit b (B₁ \ B₂)) := hD₁.fundCircuit_isCircuit hbE hbD₁
      have hbC : b ∈ N.fundCircuit b (B₁ \ B₂) := N.mem_fundCircuit b (B₁ \ B₂)
      refine N.closure_subset_closure ?_ (hC.mem_closure_sdiff_singleton_of_mem hbC)
      intro a ha
      have haD₁ : a ∈ B₁ \ B₂ :=
        (N.fundCircuit_subset_insert b (B₁ \ B₂) ha.1).elim (fun h ↦ (ha.2 h).elim) id
      refine ⟨haD₁, ?_⟩
      rintro ⟨x, hxs, rfl⟩
      have hx_mem : (x : α) ∈ N.fundCircuit b (B₁ \ B₂) := ha.1
      rw [hD₁.indep.mem_fundCircuit_iff (by rw [hD₁.closure_eq]; exact hbE) hbD₁] at hx_mem
      have hNbase : N.IsBase (insert b ((B₁ \ B₂) \ {(x : α)})) := by
        rw [insert_sdiff_singleton_comm (fun h ↦ ha.2 h.symm)]
        exact hD₁.exchange_isBase_of_indep' haD₁ hbD₁ hx_mem
      have hMbase : M.IsBase (insert b (B₁ \ {(x : α)})) := by
        rw [(hB₁.indep.inter_right B₂).contract_isBase_iff] at hNbase
        convert hNbase.1 using 1
        ext z
        simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
        by_cases hzb : z = b
        · subst hzb; simp
        · have hzx : z = (x : α) → z ∉ B₂ := by rintro rfl; exact x.property.2
          tauto
      apply hbYs
      refine ⟨⟨b, hb⟩, ?_, rfl⟩
      simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe]
      exact ⟨x, hxs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMbase⟩⟩
    have hsp : (B₁ \ B₂).encard ≤ (((B₁ \ B₂) \ Xs) ∪ Ys).encard := by
      calc (B₁ \ B₂).encard = N.eRank := hD₁.encard_eq_eRank
        _ = N.eRk (B₂ \ B₁) := hD₂.eRk_eq_eRank.symm
        _ ≤ N.eRk (N.closure (((B₁ \ B₂) \ Xs) ∪ Ys)) := N.eRk_mono hcl
        _ = N.eRk (((B₁ \ B₂) \ Xs) ∪ Ys) := N.eRk_closure_eq _
        _ ≤ (((B₁ \ B₂) \ Xs) ∪ Ys).encard := N.eRk_le_encard _
    have hadd : ((B₁ \ B₂) \ Xs).encard + Xs.encard = (B₁ \ B₂).encard :=
      encard_sdiff_add_encard_of_subset hXs_sub
    have hunion : (((B₁ \ B₂) \ Xs) ∪ Ys).encard ≤ ((B₁ \ B₂) \ Xs).encard + Ys.encard :=
      encard_union_le _ _
    have hXs_card : Xs.encard = s.card := by
      rw [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard]
    have hYs_card : Ys.encard = (s.biUnion t).card := by
      rw [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard]
    have hD₁_fin : ((B₁ \ B₂) \ Xs).encard ≠ ⊤ := hfin.sdiff.encard_lt_top.ne
    have hle_encard :
        ((B₁ \ B₂) \ Xs).encard + s.card ≤ ((B₁ \ B₂) \ Xs).encard + (s.biUnion t).card := by
      calc ((B₁ \ B₂) \ Xs).encard + (s.card : ℕ∞)
          = (B₁ \ B₂).encard := by rw [← hXs_card, hadd]
        _ ≤ (((B₁ \ B₂) \ Xs) ∪ Ys).encard := hsp
        _ ≤ ((B₁ \ B₂) \ Xs).encard + Ys.encard := hunion
        _ = ((B₁ \ B₂) \ Xs).encard + ((s.biUnion t).card : ℕ∞) := by rw [hYs_card]
    exact Nat.cast_le.mp ((ENat.add_le_add_iff_left hD₁_fin).mp hle_encard)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hcard_eq : Fintype.card ↑(B₁ \ B₂) = Fintype.card ↑(B₂ \ B₁) := by
    have hc₁ : (B₁ \ B₂).ncard = Fintype.card ↑(B₁ \ B₂) :=
      (ncard_eq_toFinset_card _ hfin).trans (by simp)
    have hc₂ : (B₂ \ B₁).ncard = Fintype.card ↑(B₂ \ B₁) :=
      (ncard_eq_toFinset_card _ hfin₂).trans (by simp)
    rw [← hc₁, ← hc₂, hB₁.ncard_sdiff_eq hB₂]
  let φ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
  exact ⟨φ, fun x ↦ (Finset.mem_filter.mp (hft x)).2⟩

/-- Canonical choice of forward Brualdi bijection `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` between two bases
with finite difference. -/
noncomputable def IsBase.exchangeEquiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) :=
  (hB₁.exists_exchange_equiv hB₂ hfin).choose

/-- Unfolded definition of `Matroid.IsBase.exchangeEquiv`. -/
theorem IsBase.exchangeEquiv_def (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) :
    hB₁.exchangeEquiv hB₂ hfin = (hB₁.exists_exchange_equiv hB₂ hfin).choose := rfl

/-- Replacing `x : ↑(B₁ \ B₂)` in `B₁` by `hB₁.exchangeEquiv hB₂ hfin x` yields a base of `M`. -/
theorem IsBase.isBase_insert_exchangeEquiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) (x : ↑(B₁ \ B₂)) :
    M.IsBase (insert (hB₁.exchangeEquiv hB₂ hfin x : α) (B₁ \ {(x : α)})) :=
  (hB₁.exists_exchange_equiv hB₂ hfin).choose_spec x

/-- Forward Brualdi bijection `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` specialized to `[RankFinite M]`. -/
noncomputable def IsBase.exchangeEquivOfRankFinite [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) :=
  hB₁.exchangeEquiv hB₂ hB₁.finite.sdiff

/-- Unfolded definition of `Matroid.IsBase.exchangeEquivOfRankFinite`. -/
theorem IsBase.exchangeEquivOfRankFinite_def [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) :
    hB₁.exchangeEquivOfRankFinite hB₂ = hB₁.exchangeEquiv hB₂ hB₁.finite.sdiff := rfl

/-- Replacing `x : ↑(B₁ \ B₂)` in `B₁` by `hB₁.exchangeEquivOfRankFinite hB₂ x` yields a base
of `M` when `[RankFinite M]`. -/
theorem IsBase.isBase_insert_exchangeEquivOfRankFinite [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (x : ↑(B₁ \ B₂)) :
    M.IsBase (insert (hB₁.exchangeEquivOfRankFinite hB₂ x : α) (B₁ \ {(x : α)})) :=
  hB₁.isBase_insert_exchangeEquiv hB₂ hB₁.finite.sdiff x

/-- **Brualdi's reverse bijective basis exchange theorem**: for any two bases `B₁` and `B₂` of
a matroid `M` with `B₁ \ B₂` finite, there exists a bijection `ψ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)`
such that `insert x (B₂ \ {ψ x})` is a base of `M` for every `x : ↑(B₁ \ B₂)`. -/
theorem IsBase.exists_reverse_exchange_equiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) :
    ∃ ψ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁),
      ∀ x : ↑(B₁ \ B₂), M.IsBase (insert (x : α) (B₂ \ {(ψ x : α)})) := by
  have hsdiff₂ : (M.E \ B₂) \ (M.E \ B₁) = B₁ \ B₂ := by
    ext z; simp only [mem_sdiff]
    exact ⟨fun h ↦ ⟨by_contra fun hz ↦ h.2 ⟨h.1.1, hz⟩, h.1.2⟩,
      fun h ↦ ⟨⟨hB₁.subset_ground h.1, h.2⟩, fun h' ↦ h'.2 h.1⟩⟩
  have hsdiff₁ : (M.E \ B₁) \ (M.E \ B₂) = B₂ \ B₁ := by
    ext z; simp only [mem_sdiff]
    exact ⟨fun h ↦ ⟨by_contra fun hz ↦ h.2 ⟨h.1.1, hz⟩, h.1.2⟩,
      fun h ↦ ⟨⟨hB₂.subset_ground h.1, h.2⟩, fun h' ↦ h'.2 h.1⟩⟩
  obtain ⟨φ, hφ⟩ := hB₂.compl_isBase_dual.exists_exchange_equiv hB₁.compl_isBase_dual
    (hsdiff₂.symm ▸ hfin)
  let e₁ := Set.equivOfEq hsdiff₂.symm
  let e₂ := Set.equivOfEq hsdiff₁
  let ψ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) := (e₁.trans φ).trans e₂
  refine ⟨ψ, fun x ↦ ?_⟩
  have hcompl := (hφ (e₁ x)).compl_isBase_of_dual
  have hcoe₁ : ((e₁ x : ↑((M.E \ B₂) \ (M.E \ B₁))) : α) = (x : α) := rfl
  have hcoe₂ : ((ψ x : ↑(B₂ \ B₁)) : α) = (φ (e₁ x) : α) := rfl
  rw [hcoe₁, ← hcoe₂] at hcompl
  convert hcompl using 1
  ext z
  have hxE : (x : α) ∈ M.E := hB₁.subset_ground x.property.1
  have hxB₂ : (x : α) ∉ B₂ := x.property.2
  have hyB₂ : (ψ x : α) ∈ B₂ := (ψ x).property.1
  have hyE : (ψ x : α) ∈ M.E := hB₂.subset_ground hyB₂
  have hzE : z ∈ B₂ → z ∈ M.E := fun hz ↦ hB₂.subset_ground hz
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff] at hcompl ⊢
  by_cases hzx : z = (x : α)
  · subst hzx
    have hxy : (x : α) ≠ (ψ x : α) := fun h ↦ hxB₂ (h ▸ hyB₂)
    tauto
  · by_cases hzy : z = (ψ x : α)
    · subst hzy; tauto
    · tauto

/-- Canonical choice of reverse Brualdi bijection `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` between two bases
with finite difference. -/
noncomputable def IsBase.reverseExchangeEquiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) :=
  (hB₁.exists_reverse_exchange_equiv hB₂ hfin).choose

/-- Unfolded definition of `Matroid.IsBase.reverseExchangeEquiv`. -/
theorem IsBase.reverseExchangeEquiv_def (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) :
    hB₁.reverseExchangeEquiv hB₂ hfin =
      (hB₁.exists_reverse_exchange_equiv hB₂ hfin).choose := rfl

/-- Replacing `hB₁.reverseExchangeEquiv hB₂ hfin x` in `B₂` by `x` yields a base of `M` for
every `x : ↑(B₁ \ B₂)`. -/
theorem IsBase.isBase_insert_reverseExchangeEquiv (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hfin : (B₁ \ B₂).Finite) (x : ↑(B₁ \ B₂)) :
    M.IsBase (insert (x : α) (B₂ \ {(hB₁.reverseExchangeEquiv hB₂ hfin x : α)})) :=
  (hB₁.exists_reverse_exchange_equiv hB₂ hfin).choose_spec x

/-- Reverse Brualdi bijection `↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)` specialized to `[RankFinite M]`. -/
noncomputable def IsBase.reverseExchangeEquivOfRankFinite [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) :=
  hB₁.reverseExchangeEquiv hB₂ hB₁.finite.sdiff

/-- Unfolded definition of `Matroid.IsBase.reverseExchangeEquivOfRankFinite`. -/
theorem IsBase.reverseExchangeEquivOfRankFinite_def [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) :
    hB₁.reverseExchangeEquivOfRankFinite hB₂ =
      hB₁.reverseExchangeEquiv hB₂ hB₁.finite.sdiff := rfl

/-- Replacing `hB₁.reverseExchangeEquivOfRankFinite hB₂ x` in `B₂` by `x` yields a base of `M`
when `[RankFinite M]`. -/
theorem IsBase.isBase_insert_reverseExchangeEquivOfRankFinite [RankFinite M] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (x : ↑(B₁ \ B₂)) :
    M.IsBase (insert (x : α) (B₂ \ {(hB₁.reverseExchangeEquivOfRankFinite hB₂ x : α)})) :=
  hB₁.isBase_insert_reverseExchangeEquiv hB₂ hB₁.finite.sdiff x

end Brualdi

/-! ### Transversal Matroids and the Kőnig–Hall–Ore Rank Formula -/

section Transversal

variable {ι α : Type*}

/-- A subset `I : Set α` is a *partial transversal* of an indexed family `A : ι → Set α` if
there exists an injective assignment `g : I → ι` such that `(x : α) ∈ A (g x)` for every
`x : I`. -/
def IsPartialTransversal (A : ι → Set α) (I : Set α) : Prop :=
  ∃ g : I → ι, Injective g ∧ ∀ x : I, (x : α) ∈ A (g x)

/-- Unfolded definition of `Matroid.IsPartialTransversal`. -/
theorem isPartialTransversal_def (A : ι → Set α) (I : Set α) :
    IsPartialTransversal A I ↔ ∃ g : I → ι, Injective g ∧ ∀ x : I, (x : α) ∈ A (g x) := Iff.rfl

/-- The empty set is a partial transversal of every indexed family. -/
@[simp] theorem isPartialTransversal_empty (A : ι → Set α) : IsPartialTransversal A ∅ :=
  ⟨IsEmpty.elim inferInstance, fun x ↦ x.property.elim, fun x ↦ x.property.elim⟩

/-- Hereditary closure of partial transversals under taking subsets. -/
theorem IsPartialTransversal.subset {A : ι → Set α} {I J : Set α}
    (hJ : IsPartialTransversal A J) (hIJ : I ⊆ J) : IsPartialTransversal A I := by
  obtain ⟨g, hg, hmem⟩ := hJ
  exact ⟨fun x ↦ g ⟨x.val, hIJ x.property⟩, fun x y hxy ↦ Subtype.ext (Subtype.mk.inj (hg hxy)),
    fun x ↦ hmem ⟨x.val, hIJ x.property⟩⟩

/-- A singleton `{x}` is a partial transversal of `A` iff `x` belongs to some member `A i`. -/
@[simp, grind =] theorem isPartialTransversal_singleton_iff {A : ι → Set α} {x : α} :
    IsPartialTransversal A {x} ↔ ∃ i, x ∈ A i := by
  refine ⟨fun ⟨g, _, hmem⟩ ↦ ⟨g ⟨x, rfl⟩, hmem ⟨x, rfl⟩⟩, ?_⟩
  rintro ⟨i, hi⟩
  refine ⟨fun _ ↦ i, fun a b _ ↦ Subtype.ext (a.property.trans b.property.symm), fun a ↦ ?_⟩
  have hax : (a : α) = x := a.property
  rwa [hax]

/-- Non-vacuity witness: on any nontrivial carrier `α` and nonempty index type `ι`, there exist a
family `A : ι → Set α` and a nonempty set `I : Set α` satisfying `IsPartialTransversal A I`. -/
theorem exists_isPartialTransversal_nonempty [Nontrivial α] [_root_.Nonempty ι] :
    ∃ (A : ι → Set α) (I : Set α), I.Nonempty ∧ IsPartialTransversal A I := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun _ ↦ {a, b}, {a}, singleton_nonempty a, ?_⟩
  exact ⟨fun _ ↦ i₀, fun x y _ ↦ Subtype.ext (x.property.trans y.property.symm),
    fun x ↦ by rw [show (x : α) = a from x.property]; exact mem_insert a {b}⟩

/-- Non-tautology witness: on any nontrivial carrier `α` and index type `ι`, there exist a family
`A : ι → Set α` and a nonempty set `I : Set α` failing `IsPartialTransversal A I`. -/
theorem exists_not_isPartialTransversal [Nontrivial α] :
    ∃ (A : ι → Set α) (I : Set α), I.Nonempty ∧ ¬ IsPartialTransversal A I := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨fun _ ↦ ∅, {a}, singleton_nonempty a, fun ⟨_, _, hmem⟩ ↦ hmem ⟨a, rfl⟩⟩

/-- Non-tautology witness inside the family union: on any nontrivial carrier `α`, there exist a
two-set family `A : Bool → Set α` and a two-element subset `I ⊆ ⋃ b, A b` failing
`IsPartialTransversal A I` due to Hall deficiency. -/
theorem exists_not_isPartialTransversal_of_subset_iUnion [Nontrivial α] :
    ∃ (A : Bool → Set α) (I : Set α), I ⊆ ⋃ b, A b ∧ ¬ IsPartialTransversal A I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let A : Bool → Set α | true => {a, b} | false => ∅
  refine ⟨A, {a, b}, fun z hz ↦ mem_iUnion.mpr ⟨true, hz⟩, ?_⟩
  rintro ⟨g, hg, hmem⟩
  have ha : (⟨a, mem_insert a {b}⟩ : ({a, b} : Set α)) ≠ ⟨b, mem_insert_of_mem a rfl⟩ :=
    fun h ↦ hab (Subtype.mk.inj h)
  have hga : g ⟨a, mem_insert a {b}⟩ = true := by
    cases h : g ⟨a, mem_insert a {b}⟩
    · exact False.elim (by simpa [A, h] using hmem ⟨a, mem_insert a {b}⟩)
    · rfl
  have hgb : g ⟨b, mem_insert_of_mem a rfl⟩ = true := by
    cases h : g ⟨b, mem_insert_of_mem a rfl⟩
    · exact False.elim (by simpa [A, h] using hmem ⟨b, mem_insert_of_mem a rfl⟩)
    · rfl
  exact ha (hg (hga.trans hgb.symm))

/-- Every partial transversal of a family indexed by a finite type `ι` has `ℕ∞`-cardinality at
most `Nat.card ι`. -/
theorem IsPartialTransversal.encard_le [Finite ι] {A : ι → Set α} {I : Set α}
    (hI : IsPartialTransversal A I) : I.encard ≤ Nat.card ι := by
  classical
  cases nonempty_fintype ι
  obtain ⟨g, hg, -⟩ := hI
  have : Finite I := Finite.of_injective g hg
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hncard : I.ncard = Fintype.card I := by rw [ncard_eq_toFinset_card']; simp
  rw [Nat.card_eq_fintype_card, ← I.toFinite.cast_ncard_eq, hncard]
  exact Nat.cast_le.mpr hcard

private def transversalDisagree [DecidableEq ι] [DecidableEq α] {I J : Finset α}
    (gI : I → ι) (gJ : J → ι) : Finset α :=
  I.filter fun a ↦ ∀ ha : a ∈ I, ∀ hj : a ∈ J, gI ⟨a, ha⟩ ≠ gJ ⟨a, hj⟩

private lemma isPartialTransversal_finset_augment [DecidableEq ι] [DecidableEq α]
    (A : ι → Set α) {I J : Finset α} (hcard : I.card < J.card) :
    ∀ n : ℕ, ∀ gI : I → ι, Injective gI → (∀ x : I, (x : α) ∈ A (gI x)) →
      ∀ gJ : J → ι, Injective gJ → (∀ y : J, (y : α) ∈ A (gJ y)) →
        (transversalDisagree gI gJ).card = n →
          ∃ e ∈ J, e ∉ I ∧ IsPartialTransversal A (insert e (I : Set α)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro gI hgI hmemI gJ hgJ hmemJ hn
    let SI : Finset ι := Finset.univ.image gI
    let SJ : Finset ι := Finset.univ.image gJ
    have hcardSI : SI.card = I.card := by
      rw [Finset.card_image_of_injective _ hgI, Finset.card_univ, Fintype.card_coe]
    have hcardSJ : SJ.card = J.card := by
      rw [Finset.card_image_of_injective _ hgJ, Finset.card_univ, Fintype.card_coe]
    have hnot_sub : ¬ SJ ⊆ SI := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨j₀, hj₀SJ, hj₀SI⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.mp hj₀SJ
    by_cases hy₀I : (y₀ : α) ∈ I
    · let gI' : I → ι := fun x ↦ if (x : α) = y₀ then gJ y₀ else gI x
      have hgI' : Injective gI' := by
        intro a b hab
        dsimp [gI'] at hab
        split_ifs at hab with ha hb hb
        · exact Subtype.ext (ha.trans hb.symm)
        · exact (hj₀SI (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hab.symm⟩)).elim
        · exact (hj₀SI (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hab⟩)).elim
        · exact hgI hab
      have hmemI' : ∀ x : I, (x : α) ∈ A (gI' x) := by
        intro x; dsimp [gI']
        split_ifs with hx
        · rw [hx]; exact hmemJ y₀
        · exact hmemI x
      have hssub : transversalDisagree gI' gJ ⊂ transversalDisagree gI gJ := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨y₀, ?_, ?_⟩
          · simp only [transversalDisagree, Finset.mem_filter]
            refine ⟨hy₀I, fun ha hj h_eq ↦ hj₀SI ?_⟩
            have hy₀_sub : (⟨(y₀ : α), hj⟩ : J) = y₀ := Subtype.ext rfl
            rw [hy₀_sub] at h_eq
            exact Finset.mem_image.mpr ⟨⟨y₀, ha⟩, Finset.mem_univ _, h_eq⟩
          · simp only [transversalDisagree, Finset.mem_filter, not_and, not_forall,
              Decidable.not_not]
            exact fun _ ↦ ⟨hy₀I, y₀.property, by simp [gI']⟩
        · intro a ha
          simp only [transversalDisagree, Finset.mem_filter] at ha ⊢
          refine ⟨ha.1, fun haI haJ ↦ ?_⟩
          have hne_y₀ : a ≠ (y₀ : α) := fun h_eq ↦ by apply ha.2 haI haJ; simp [gI', h_eq]
          simpa [gI', hne_y₀] using ha.2 haI haJ
      exact ih _ (hn ▸ Finset.card_lt_card hssub) gI' hgI' hmemI' gJ hgJ hmemJ rfl
    · refine ⟨y₀, y₀.property, hy₀I, ?_⟩
      let g' : ↑(insert (y₀ : α) (I : Set α)) → ι := fun z ↦
        if hz : (z : α) ∈ I then gI ⟨z.val, hz⟩ else gJ y₀
      refine ⟨g', ?_, ?_⟩
      · intro a b hab
        dsimp [g'] at hab
        split_ifs at hab with ha hb hb
        · exact Subtype.ext (Subtype.mk.inj (hgI hab))
        · exact (hj₀SI (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
        · exact (hj₀SI (Finset.mem_image.mpr
            ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
        · have ha_eq : (a : α) = y₀ :=
            a.property.elim id fun haI ↦ (ha (Finset.mem_coe.mp haI)).elim
          have hb_eq : (b : α) = y₀ :=
            b.property.elim id fun hbI ↦ (hb (Finset.mem_coe.mp hbI)).elim
          exact Subtype.ext (ha_eq.trans hb_eq.symm)
      · intro z; dsimp [g']
        split_ifs with hz
        · exact hmemI ⟨z.val, hz⟩
        · have hz_eq : (z : α) = y₀ :=
            z.property.elim id fun hzI ↦ (hz (Finset.mem_coe.mp hzI)).elim
          rw [hz_eq]; exact hmemJ y₀

/-- Augmentation property for partial transversals over a finite index type `ι`: if `I` and `J`
are partial transversals of `A` with `I.encard < J.encard`, then there exists `e ∈ J \ I` such
that `insert e I` is a partial transversal of `A`. -/
theorem IsPartialTransversal.augment [Finite ι] {A : ι → Set α} {I J : Set α}
    (hI : IsPartialTransversal A I) (hJ : IsPartialTransversal A J)
    (hlt : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ IsPartialTransversal A (insert e I) := by
  classical
  have hIfin : I.Finite := finite_of_encard_le_coe hI.encard_le
  have hJfin : J.Finite := finite_of_encard_le_coe hJ.encard_le
  let If : Finset α := hIfin.toFinset
  let Jf : Finset α := hJfin.toFinset
  have hIf_coe : (If : Set α) = I := hIfin.coe_toFinset
  have hJf_coe : (Jf : Set α) = J := hJfin.coe_toFinset
  have hcard : If.card < Jf.card := by
    rw [← ncard_eq_toFinset_card I hIfin, ← ncard_eq_toFinset_card J hJfin,
      ← Nat.cast_lt (α := ℕ∞), hIfin.cast_ncard_eq, hJfin.cast_ncard_eq]
    exact hlt
  obtain ⟨gI, hgI, hmemI⟩ := hI
  obtain ⟨gJ, hgJ, hmemJ⟩ := hJ
  let gIf : If → ι := fun x ↦ gI ⟨x.val, hIf_coe ▸ x.property⟩
  let gJf : Jf → ι := fun y ↦ gJ ⟨y.val, hJf_coe ▸ y.property⟩
  have hgIf : Injective gIf := fun a b hab ↦ Subtype.ext (Subtype.mk.inj (hgI hab))
  have hgJf : Injective gJf := fun a b hab ↦ Subtype.ext (Subtype.mk.inj (hgJ hab))
  obtain ⟨e, heJ, heI, hpt⟩ := isPartialTransversal_finset_augment A hcard _
    gIf hgIf (fun x ↦ hmemI ⟨x.val, hIf_coe ▸ x.property⟩)
    gJf hgJf (fun y ↦ hmemJ ⟨y.val, hJf_coe ▸ y.property⟩) rfl
  rw [hIf_coe] at hpt
  exact ⟨e, hJf_coe ▸ Finset.mem_coe.mpr heJ, fun h ↦ heI (hIfin.mem_toFinset.mpr h), hpt⟩

/-- The *transversal matroid* on ground set `E : Set α` determined by a finite indexed family
`A : ι → Set α` (`[Finite ι]`), whose independent sets are the subsets `I ⊆ E` that are
partial transversals of `A`. -/
def transversalMatroid [Finite ι] (E : Set α) (A : ι → Set α) : Matroid α :=
  (IndepMatroid.ofBddAugment E
    (fun I ↦ I ⊆ E ∧ IsPartialTransversal A I)
    ⟨empty_subset E, isPartialTransversal_empty A⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.subset hIJ⟩)
    (fun _ _ hI hJ hlt ↦ by
      obtain ⟨e, heJ, heI, hpt⟩ := hI.2.augment hJ.2 hlt
      exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, hpt⟩)
    ⟨Nat.card ι, fun _ hI ↦ hI.2.encard_le⟩
    (fun _ hI ↦ hI.1)).matroid

/-- Ground set of `transversalMatroid E A`. -/
@[simp, grind =] theorem transversalMatroid_ground [Finite ι] (E : Set α) (A : ι → Set α) :
    (transversalMatroid E A).E = E := rfl

/-- Independence characterization of `transversalMatroid E A`. -/
@[simp, grind =]
theorem transversalMatroid_indep_iff [Finite ι] {E : Set α} {A : ι → Set α} {I : Set α} :
    (transversalMatroid E A).Indep I ↔ I ⊆ E ∧ IsPartialTransversal A I := Iff.rfl

/-- Every transversal matroid over a finite index type `ι` has finite rank. -/
instance instRankFiniteTransversalMatroid [Finite ι] (E : Set α) (A : ι → Set α) :
    RankFinite (transversalMatroid E A) := by dsimp [transversalMatroid]; infer_instance

/-- The `ℕ∞`-rank of `transversalMatroid E A` is bounded above by `Nat.card ι`. -/
theorem transversalMatroid_eRank_le [Finite ι] (E : Set α) (A : ι → Set α) :
    (transversalMatroid E A).eRank ≤ Nat.card ι := by
  rw [eRank_def, eRk_le_iff]
  exact fun _ _ hI ↦ hI.2.encard_le

/-- The natural-number rank of `transversalMatroid E A` is bounded above by `Nat.card ι`. -/
theorem transversalMatroid_rank_le [Finite ι] (E : Set α) (A : ι → Set α) :
    (transversalMatroid E A).rank ≤ Nat.card ι := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rank_eq]
  exact transversalMatroid_eRank_le E A

private lemma isPartialTransversal_of_partialInjective [DecidableEq α] {D : Finset ι}
    {f : D → α} {A : ι → Set α} (hf_mem : ∀ j : D, f j ∈ A j) :
    IsPartialTransversal A ((Finset.univ.image f : Finset α) : Set α) := by
  let Ifin : Finset α := Finset.univ.image f
  have h_pre (x : (Ifin : Set α)) : ∃ j : D, f j = x := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.property)
    exact ⟨j, hj⟩
  refine ⟨fun x ↦ (Classical.choose (h_pre x)).val, fun x₁ x₂ hx12 ↦ ?_, fun x ↦ ?_⟩
  · have hj12 : Classical.choose (h_pre x₁) = Classical.choose (h_pre x₂) := Subtype.ext hx12
    apply Subtype.ext
    rw [← Classical.choose_spec (h_pre x₁), ← Classical.choose_spec (h_pre x₂), hj12]
  · rw [← Classical.choose_spec (h_pre x)]
    exact hf_mem (Classical.choose (h_pre x))

/-- **Kőnig–Hall–Ore global rank formula (deficiency form)**: for a finite family
`t : ι → Finset α` of subsets of `E`, `(transversalMatroid E (fun i ↦ (t i : Set α))).eRank`
equals `Fintype.card ι - Finset.hallDeficiency t`. -/
theorem transversalMatroid_eRank_finset [Fintype ι] [DecidableEq α]
    {E : Set α} (t : ι → Finset α) (ht : ∀ i, (t i : Set α) ⊆ E) :
    (transversalMatroid E (fun i ↦ (t i : Set α))).eRank =
      (Fintype.card ι - Finset.hallDeficiency t : ℕ) := by
  classical
  apply le_antisymm
  · rw [eRank_def, eRk_le_iff]
    intro I _ hI
    rw [transversalMatroid_indep_iff] at hI
    obtain ⟨_, g, hg, hmem⟩ := hI
    have : Finite I := Finite.of_injective g hg
    let _ : Fintype I := Fintype.ofFinite I
    let D : Finset ι := Finset.univ.image g
    have hD_mem (j : D) : ∃ x : I, g x = j :=
      (Finset.mem_image.mp j.property).imp fun _ hx ↦ hx.2
    let f : D → α := fun j ↦ (Classical.choose (hD_mem j)).val
    have hf_spec (j : D) : g (Classical.choose (hD_mem j)) = j :=
      Classical.choose_spec (hD_mem j)
    have hf_inj : Injective f := by
      intro j₁ j₂ h12
      have hsub : Classical.choose (hD_mem j₁) = Classical.choose (hD_mem j₂) :=
        Subtype.ext h12
      exact Subtype.ext ((hf_spec j₁).symm.trans (by rw [hsub, hf_spec j₂]))
    have hf_mem : ∀ j : D, f j ∈ t j := by
      intro j
      have hx := hmem (Classical.choose (hD_mem j))
      rw [hf_spec j] at hx
      exact Finset.mem_coe.mp hx
    have hle :=
      Finset.card_le_card_sub_hallDeficiency_of_partialInjective t D f hf_inj hf_mem
    have hD_card : D.card = Fintype.card I := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ]
    have hI_encard : I.encard = (Fintype.card I : ℕ∞) := by
      rw [← I.toFinite.cast_ncard_eq, ncard_eq_toFinset_card']; simp
    rw [hI_encard, ← hD_card]
    exact Nat.cast_le.mpr hle
  · obtain ⟨D, f, hf_inj, hf_mem, hD_card⟩ :=
      Finset.exists_partialInjective_card_eq_card_sub_hallDeficiency t
    let Ifin : Finset α := Finset.univ.image f
    have hIfin_sub : (Ifin : Set α) ⊆ E := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact ht j (Finset.mem_coe.mpr (hf_mem j))
    rw [eRank_def, transversalMatroid_ground, le_eRk_iff]
    refine ⟨(Ifin : Set α), hIfin_sub, ?_, ?_⟩
    · rw [transversalMatroid_indep_iff]
      exact ⟨hIfin_sub,
        isPartialTransversal_of_partialInjective (fun j ↦ Finset.mem_coe.mpr (hf_mem j))⟩
    · rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hf_inj,
        Finset.card_univ, Fintype.card_coe, hD_card]

private lemma transversalMatroid_restrict_inter_eq [Finite ι] (E X : Set α) {A B : ι → Set α}
    (hB : ∀ i, B i = A i ∩ (X ∩ E)) :
    (transversalMatroid E A) ↾ (X ∩ E) = transversalMatroid (X ∩ E) B := by
  refine ext_indep rfl fun I (hIXE : I ⊆ X ∩ E) ↦ ?_
  simp only [restrict_indep_iff, transversalMatroid_indep_iff, isPartialTransversal_def, hB,
    mem_inter_iff]
  exact ⟨fun ⟨⟨_, g, hg, hmem⟩, _⟩ ↦ ⟨hIXE, g, hg, fun x ↦ ⟨hmem x, hIXE x.property⟩⟩,
    fun ⟨_, g, hg, hmem⟩ ↦ ⟨⟨hIXE.trans inter_subset_right, g, hg, fun x ↦ (hmem x).1⟩, hIXE⟩⟩

/-- **Kőnig–Hall–Ore set-rank formula (deficiency form)**: for `t : ι → Finset α` and any
`X : Set α` with decidable membership in `X ∩ E`, `(transversalMatroid E (↑t ·)).eRk X` equals
`Fintype.card ι - Finset.hallDeficiency (fun i ↦ (t i).filter (· ∈ X ∩ E))`. -/
theorem transversalMatroid_eRk_finset [Fintype ι] [DecidableEq α]
    (E : Set α) (t : ι → Finset α) (X : Set α) [DecidablePred (· ∈ X ∩ E)] :
    (transversalMatroid E (fun i ↦ (t i : Set α))).eRk X =
      (Fintype.card ι - Finset.hallDeficiency (fun i ↦ (t i).filter (· ∈ X ∩ E)) : ℕ) := by
  rw [← eRk_inter_ground, transversalMatroid_ground, ← eRank_restrict,
    transversalMatroid_restrict_inter_eq E X
      (B := fun i ↦ (((t i).filter (· ∈ X ∩ E) : Finset α) : Set α)) fun i ↦ by ext; simp]
  exact transversalMatroid_eRank_finset _ fun _ _ ha ↦ (Finset.mem_filter.mp ha).2

/-- Specialization of `transversalMatroid_eRk_finset` to `E X : Finset α`. -/
theorem transversalMatroid_eRk_coe_finset [Fintype ι] [DecidableEq α]
    (E : Finset α) (t : ι → Finset α) (X : Finset α) :
    (transversalMatroid (E : Set α) (fun i ↦ (t i : Set α))).eRk (X : Set α) =
      (Fintype.card ι - Finset.hallDeficiency (fun i ↦ t i ∩ (X ∩ E)) : ℕ) := by
  have hfilter : (fun i ↦ (t i).filter (· ∈ (X : Set α) ∩ (E : Set α))) =
      fun i ↦ t i ∩ (X ∩ E) := by ext i a; simp
  have h := transversalMatroid_eRk_finset (E : Set α) t (X : Set α)
  rwa [hfilter] at h

private lemma transversalMatroid_eRk_eq_eRank_toFinset [Finite ι]
    (E : Set α) (A : ι → Set α) {X : Set α} (hX : (X ∩ E).Finite) :
    (transversalMatroid E A).eRk X =
      (transversalMatroid (X ∩ E)
        (fun i ↦ (((hX.inter_of_left (A i)).toFinset : Finset α) : Set α))).eRank := by
  rw [← eRk_inter_ground, transversalMatroid_ground, ← eRank_restrict,
    transversalMatroid_restrict_inter_eq E X fun i ↦
      ((hX.inter_of_left (A i)).coe_toFinset).trans (inter_comm _ _)]

/-- **Kőnig–Hall–Ore natural-number set-rank formula (deficiency form)**: when `X ∩ E` is finite,
`(transversalMatroid E A).rk X` equals
`Fintype.card ι - Finset.hallDeficiency (fun i ↦ (hX.inter_of_left (A i)).toFinset)`. -/
theorem transversalMatroid_rk_eq_sub_hallDeficiency [Fintype ι] [DecidableEq α]
    (E : Set α) (A : ι → Set α) {X : Set α} (hX : (X ∩ E).Finite) :
    (transversalMatroid E A).rk X =
      Fintype.card ι - Finset.hallDeficiency (fun i ↦ (hX.inter_of_left (A i)).toFinset) := by
  refine (Nat.cast_inj (R := ℕ∞)).mp ?_
  rw [cast_rk_eq ((transversalMatroid E A).isRkFinite_set X),
    transversalMatroid_eRk_eq_eRank_toFinset E A hX]
  exact transversalMatroid_eRank_finset _ fun i ↦
    ((hX.inter_of_left (A i)).coe_toFinset).trans_subset inter_subset_left

/-- General `ℕ∞`-valued Kőnig–Hall–Ore upper bound: for any `[Fintype ι]`, ground set
`E : Set α`, family `A : ι → Set α`, set `X : Set α`, and index subset `S : Finset ι`,
`(transversalMatroid E A).eRk X` is bounded above by
`(⋃ i ∈ S, A i ∩ (X ∩ E)).encard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_eRk_le_finset [Fintype ι] (E : Set α) (A : ι → Set α) (X : Set α)
    (S : Finset ι) :
    (transversalMatroid E A).eRk X ≤
      (⋃ i ∈ S, A i ∩ (X ∩ E)).encard + ((Fintype.card ι - S.card : ℕ) : ℕ∞) := by
  classical
  rw [eRk_le_iff]
  intro I hIX hI
  rw [transversalMatroid_indep_iff] at hI
  obtain ⟨hIE, g, hg, hmem⟩ := hI
  have : Finite I := Finite.of_injective g hg
  let _ : Fintype I := Fintype.ofFinite I
  let IS : Set α := {x | ∃ hx : x ∈ I, g ⟨x, hx⟩ ∈ S}
  let IC : Set α := {x | ∃ hx : x ∈ I, g ⟨x, hx⟩ ∉ S}
  have hI_union : I = IS ∪ IC := by
    ext x; simp only [IS, IC, mem_ofPred_eq, mem_union]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim Exists.fst Exists.fst⟩
    exact (em (g ⟨x, hx⟩ ∈ S)).imp (fun h ↦ ⟨hx, h⟩) fun h ↦ ⟨hx, h⟩
  have hIS_sub : IS ⊆ ⋃ i ∈ S, A i ∩ (X ∩ E) := by
    rintro x ⟨hxI, hxS⟩
    exact mem_iUnion₂.mpr ⟨g ⟨x, hxI⟩, hxS, hmem ⟨x, hxI⟩, hIX hxI, hIE hxI⟩
  have hIC_le : IC.encard ≤ (Fintype.card ι - S.card : ℕ) := by
    let gC : IC → (Finset.univ \ S : Finset ι) := fun x ↦
      ⟨g ⟨x.val, x.property.choose⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          x.property.choose_spec⟩⟩
    have hgC : Injective gC := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj (hg (Subtype.mk.inj hab)))
    have : Finite IC := Finite.of_injective gC hgC
    let _ : Fintype IC := Fintype.ofFinite IC
    have hcard := Fintype.card_le_of_injective gC hgC
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      at hcard
    have hIC_encard : IC.encard = (Fintype.card IC : ℕ∞) := by
      rw [← IC.toFinite.cast_ncard_eq, ncard_eq_toFinset_card']; simp
    rw [hIC_encard]
    exact Nat.cast_le.mpr hcard
  calc I.encard = (IS ∪ IC).encard := by rw [← hI_union]
    _ ≤ IS.encard + IC.encard := encard_union_le _ _
    _ ≤ (⋃ i ∈ S, A i ∩ (X ∩ E)).encard + ((Fintype.card ι - S.card : ℕ) : ℕ∞) :=
      add_le_add (encard_le_encard hIS_sub) hIC_le

/-- `DecidableEq`-free Kőnig–Hall–Ore upper bound in terms of `Set.ncard` under
`(X ∩ E).Finite`: for every `S : Finset ι`, `(transversalMatroid E A).eRk X` is bounded above by
`((⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) : ℕ)`. -/
theorem transversalMatroid_eRk_le_ncard_of_finite [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) (S : Finset ι) :
    (transversalMatroid E A).eRk X ≤
      (((⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) : ℕ) : ℕ∞) := by
  have hfin : (⋃ i ∈ S, A i ∩ (X ∩ E)).Finite :=
    hX.subset (iUnion₂_subset fun _ _ ↦ inter_subset_right)
  rw [Nat.cast_add, hfin.cast_ncard_eq]
  exact transversalMatroid_eRk_le_finset E A X S

/-- `DecidableEq`-free natural-number Kőnig–Hall–Ore upper bound under `(X ∩ E).Finite`: for
every `S : Finset ι`, `(transversalMatroid E A).rk X` is bounded above by
`(⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_rk_le_ncard [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) (S : Finset ι) :
    (transversalMatroid E A).rk X ≤
      (⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rk_eq ((transversalMatroid E A).isRkFinite_set X)]
  exact transversalMatroid_eRk_le_ncard_of_finite E A hX S

/-- **Kőnig–Hall–Ore attainment theorem (`DecidableEq`-free)**: for any `[Fintype ι]`, ground
set `E : Set α`, family `A : ι → Set α`, and `X : Set α` with `(X ∩ E).Finite`, there exists an
index subset `S : Finset ι` attaining equality in the Kőnig–Hall–Ore rank bound. -/
theorem exists_finset_transversalMatroid_eRk_eq [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) :
    ∃ S : Finset ι, (transversalMatroid E A).eRk X =
      (((⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) : ℕ) : ℕ∞) := by
  classical
  let tA : ι → Finset α := fun i ↦ (hX.inter_of_left (A i)).toFinset
  have htA_coe (i : ι) : (tA i : Set α) = (X ∩ E) ∩ A i := (hX.inter_of_left (A i)).coe_toFinset
  obtain ⟨D, S, -, -, -, hDS_eq, hD_def⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion tA
  have hS_le : S.card ≤ Fintype.card ι := S.card_le_univ
  have hbiUnion_ncard : (S.biUnion tA).card = (⋃ i ∈ S, A i ∩ (X ∩ E)).ncard := by
    rw [← ncard_coe_finset, Finset.coe_biUnion]
    congr 1; ext a; simp [htA_coe, and_comm]
  refine ⟨S, ?_⟩
  rw [transversalMatroid_eRk_eq_eRank_toFinset E A hX,
    transversalMatroid_eRank_finset tA (fun i ↦ (htA_coe i).trans_subset inter_subset_left)]
  exact congr_arg Nat.cast (by omega)

/-- **Natural-number Kőnig–Hall–Ore attainment theorem (`DecidableEq`-free)**: when `X ∩ E` is
finite, there exists `S : Finset ι` attaining equality in the natural-number Kőnig–Hall–Ore
rank bound. -/
theorem exists_finset_transversalMatroid_rk_eq [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) :
    ∃ S : Finset ι, (transversalMatroid E A).rk X =
      (⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) := by
  obtain ⟨S, hS⟩ := exists_finset_transversalMatroid_eRk_eq E A hX
  refine ⟨S, (Nat.cast_inj (R := ℕ∞)).mp ?_⟩
  rw [cast_rk_eq ((transversalMatroid E A).isRkFinite_set X), hS]

/-- **Kőnig–Hall–Ore rank formula (`DecidableEq`-free infimum form)**: for any `[Fintype ι]`,
ground set `E : Set α`, family `A : ι → Set α`, and `X : Set α` with `(X ∩ E).Finite`,
`(transversalMatroid E A).eRk X` equals the infimum over `S : Finset ι` of
`(⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_eRk_eq_iInf [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) :
    (transversalMatroid E A).eRk X =
      ⨅ S : Finset ι,
        (((⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact le_iInf (transversalMatroid_eRk_le_ncard_of_finite E A hX)
  · obtain ⟨S, hS⟩ := exists_finset_transversalMatroid_eRk_eq E A hX
    exact (iInf_le _ S).trans_eq hS.symm

/-- Global Kőnig–Hall–Ore rank formula on a finite ground set `E`:
`(transversalMatroid E A).eRank` equals the infimum over `S : Finset ι` of
`(⋃ i ∈ S, A i ∩ E).ncard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_eRank_eq_iInf [Fintype ι] {E : Set α} (hE : E.Finite)
    (A : ι → Set α) :
    (transversalMatroid E A).eRank =
      ⨅ S : Finset ι,
        (((⋃ i ∈ S, A i ∩ E).ncard + (Fintype.card ι - S.card) : ℕ) : ℕ∞) := by
  rw [eRank_def, transversalMatroid_ground,
    transversalMatroid_eRk_eq_iInf E A (by simpa [inter_self] using hE)]
  simp only [inter_self]

/-- **Natural-number Kőnig–Hall–Ore subset-rank formula (`DecidableEq`-free infimum form)**:
when `X ∩ E` is finite, `(transversalMatroid E A).rk X` equals the infimum over `S : Finset ι`
of `(⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_rk_eq_iInf [Fintype ι] (E : Set α) (A : ι → Set α)
    {X : Set α} (hX : (X ∩ E).Finite) :
    (transversalMatroid E A).rk X =
      ⨅ S : Finset ι, ((⋃ i ∈ S, A i ∩ (X ∩ E)).ncard + (Fintype.card ι - S.card)) := by
  apply le_antisymm
  · exact le_ciInf (transversalMatroid_rk_le_ncard E A hX)
  · obtain ⟨S, hS⟩ := exists_finset_transversalMatroid_rk_eq E A hX
    exact (ciInf_le (OrderBot.bddBelow _) S).trans_eq hS.symm

/-- Global natural-number Kőnig–Hall–Ore rank formula on a finite ground set `E`:
`(transversalMatroid E A).rank` equals the infimum over `S : Finset ι` of
`(⋃ i ∈ S, A i ∩ E).ncard + (Fintype.card ι - S.card)`. -/
theorem transversalMatroid_rank_eq_iInf [Fintype ι] {E : Set α} (hE : E.Finite)
    (A : ι → Set α) :
    (transversalMatroid E A).rank =
      ⨅ S : Finset ι, ((⋃ i ∈ S, A i ∩ E).ncard + (Fintype.card ι - S.card)) := by
  rw [← rk_ground, transversalMatroid_ground,
    transversalMatroid_rk_eq_iInf E A (by simpa [inter_self] using hE)]
  simp only [inter_self]

end Transversal

/-! ### Partition Matroids -/

section Partition

variable {ι α : Type*}

private lemma insert_inter_eq_of_mem {I P : Set α} {x : α} (hx : x ∈ P) :
    insert x I ∩ P = insert x (I ∩ P) := by
  ext z; simp only [mem_inter_iff, mem_insert_iff]
  exact ⟨fun ⟨hz, hzP⟩ ↦ hz.elim Or.inl fun hzI ↦ Or.inr ⟨hzI, hzP⟩,
    fun hz ↦ hz.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hx⟩) fun h ↦ ⟨Or.inr h.1, h.2⟩⟩

private lemma insert_inter_eq_of_notMem {I P : Set α} {x : α} (hx : x ∉ P) :
    insert x I ∩ P = I ∩ P := by
  ext z; simp only [mem_inter_iff, mem_insert_iff]
  refine ⟨fun ⟨hz, hzP⟩ ↦ ⟨hz.elim (fun hzx ↦ (hx (hzx ▸ hzP)).elim) id, hzP⟩,
    fun h ↦ ⟨Or.inr h.1, h.2⟩⟩

private lemma encard_biUnion_le_sum {s : Finset ι} {P : ι → Set α} {d : ι → ℕ} {I : Set α}
    (hcap : ∀ i, (I ∩ P i).encard ≤ d i) :
    (⋃ i ∈ s, I ∩ P i).encard ≤ ∑ i ∈ s, (d i : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (encard_union_le _ _).trans (add_le_add (hcap a) ih)

private lemma natCast_sum_enat (s : Finset ι) (d : ι → ℕ) :
    ((∑ i ∈ s, d i : ℕ) : ℕ∞) = ∑ i ∈ s, (d i : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Nat.cast_add, ih]

/-- The *partition matroid* on ground set `E : Set α` associated to a pairwise disjoint family
of blocks `P : ι → Set α` and finite block capacities `d : ι → ℕ`, whose independent sets are
the subsets `I ⊆ E` contained in `⋃ i, P i` satisfying `(I ∩ P i).encard ≤ d i` for every
`i : ι` (adjoining `E \ ⋃ i, P i` as loops). -/
def partitionMatroid (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) : Matroid α :=
  let Ind : Set α → Prop := fun I ↦ I ⊆ E ∧ I ⊆ ⋃ i, P i ∧ ∀ i, (I ∩ P i).encard ≤ d i
  have hsub : ∀ ⦃I J⦄, Ind J → I ⊆ J → Ind I := fun _ _ hJ hIJ ↦
    ⟨hIJ.trans hJ.1, hIJ.trans hJ.2.1,
      fun i ↦ (encard_le_encard (inter_subset_inter_left _ hIJ)).trans (hJ.2.2 i)⟩
  (IndepMatroid.ofFinitary E Ind
    ⟨empty_subset E, empty_subset _, fun _ ↦ by simp⟩
    hsub
    (by
      intro I B hI hImax hBmax
      obtain ⟨e, heI, hins⟩ := exists_insert_of_not_maximal hsub hI hImax
      by_cases heB : e ∈ B
      · exact ⟨e, ⟨heB, heI⟩, hins⟩
      have heE : e ∈ E := hins.1 (mem_insert e I)
      have heU : e ∈ ⋃ i, P i := hins.2.1 (mem_insert e I)
      have hnotB : ¬ Ind (insert e B) :=
        fun hB_ins ↦ hBmax.not_prop_of_ssuperset (ssubset_insert heB) hB_ins
      have hex_i : ∃ i, ¬ (insert e B ∩ P i).encard ≤ d i := by
        by_contra! hall
        exact hnotB ⟨insert_subset heE hBmax.1.1, insert_subset heU hBmax.1.2.1, hall⟩
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hePi₀ : e ∈ P i₀ := by
        by_contra he_not
        rw [insert_inter_eq_of_notMem he_not] at hi₀
        exact hi₀ (hBmax.1.2.2 i₀)
      have hins_le : (insert e (I ∩ P i₀)).encard ≤ d i₀ := by
        rw [← insert_inter_eq_of_mem hePi₀]; exact hins.2.2 i₀
      rw [encard_insert_of_notMem (fun (h : e ∈ I ∩ P i₀) ↦ heI h.1)] at hins_le
      rw [insert_inter_eq_of_mem hePi₀,
        encard_insert_of_notMem (fun (h : e ∈ B ∩ P i₀) ↦ heB h.1)] at hi₀
      have hI_lt_B : (I ∩ P i₀).encard < (B ∩ P i₀).encard := by
        have hIP_ne_top : (I ∩ P i₀).encard ≠ ⊤ :=
          (lt_of_le_of_lt (le_self_add.trans hins_le) (ENat.natCast_lt_top (d i₀))).ne
        refine ((ENat.add_one_le_iff hIP_ne_top).mp hins_le).trans_le ?_
        by_contra! hlt_d
        exact hi₀ (Order.add_one_le_of_lt hlt_d)
      obtain ⟨x, hxBP, hxIP⟩ :=
        not_subset.mp fun hsub' ↦ hI_lt_B.not_ge (encard_le_encard hsub')
      refine ⟨x, ⟨hxBP.1, fun hx ↦ hxIP ⟨hx, hxBP.2⟩⟩,
        insert_subset (hBmax.1.1 hxBP.1) hI.1,
        insert_subset (hBmax.1.2.1 hxBP.1) hI.2.1, fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji
        rw [insert_inter_eq_of_mem hxBP.2, encard_insert_of_notMem hxIP]
        exact hins_le
      · rw [insert_inter_eq_of_notMem fun hxj ↦ (hP (Ne.symm hji)).le_bot ⟨hxBP.2, hxj⟩]
        exact hI.2.2 j)
    (by
      intro I hfin
      refine ⟨fun x hx ↦
          (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).1 (mem_singleton x),
        fun x hx ↦
          (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).2.1 (mem_singleton x),
        fun i ↦ ?_⟩
      by_contra! hlt
      obtain ⟨J, hJI, hJcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
      have hJcard_coe : J.encard = ((d i + 1 : ℕ) : ℕ∞) := by simpa using hJcard
      have hJind :=
        (hfin J (hJI.trans inter_subset_left) (finite_of_encard_eq_coe hJcard_coe)).2.2 i
      rw [inter_eq_self_of_subset_left (hJI.trans inter_subset_right), hJcard_coe] at hJind
      exact (Nat.not_succ_le_self (d i)) (Nat.cast_le.mp hJind))
    (fun _ hI ↦ hI.1)).matroid

/-- Ground set of `partitionMatroid E P d hP`. -/
@[simp, grind =] theorem partitionMatroid_ground (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) :
    (partitionMatroid E P d hP).E = E := rfl

/-- Independence characterization of `partitionMatroid E P d hP`. -/
@[simp, grind =] theorem partitionMatroid_indep_iff {E : Set α} {P : ι → Set α} {d : ι → ℕ}
    {hP : Pairwise (Disjoint on P)} {I : Set α} :
    (partitionMatroid E P d hP).Indep I ↔
      I ⊆ E ∧ I ⊆ ⋃ i, P i ∧ ∀ i, (I ∩ P i).encard ≤ d i := Iff.rfl

/-- When the blocks `P` cover `E`, independence in `partitionMatroid E P d hP` simplifies to
`I ⊆ E` together with the blockwise capacity bounds `(I ∩ P i).encard ≤ d i`. -/
theorem partitionMatroid_indep_iff_of_subset {E : Set α} {P : ι → Set α} {d : ι → ℕ}
    {hP : Pairwise (Disjoint on P)} (hcov : E ⊆ ⋃ i, P i) {I : Set α} :
    (partitionMatroid E P d hP).Indep I ↔ I ⊆ E ∧ ∀ i, (I ∩ P i).encard ≤ d i := by
  rw [partitionMatroid_indep_iff]
  exact ⟨fun ⟨hIE, _, hcap⟩ ↦ ⟨hIE, hcap⟩, fun ⟨hIE, hcap⟩ ↦ ⟨hIE, hIE.trans hcov, hcap⟩⟩

/-- Every ground element `x ∈ E` lying outside `⋃ i, P i` is a loop of
`partitionMatroid E P d hP`. -/
theorem partitionMatroid_isLoop_of_notMem_iUnion {E : Set α} {P : ι → Set α} {d : ι → ℕ}
    {hP : Pairwise (Disjoint on P)} {x : α} (hxE : x ∈ E) (hxU : x ∉ ⋃ i, P i) :
    (partitionMatroid E P d hP).IsLoop x := by
  rw [← singleton_dep, dep_iff, partitionMatroid_ground, singleton_subset_iff,
    partitionMatroid_indep_iff]
  exact ⟨fun h ↦ hxU (h.2.1 (mem_singleton x)), hxE⟩

/-- Every partition matroid with finite block capacities `d : ι → ℕ` is finitary. -/
instance instFinitaryPartitionMatroid (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) : Finitary (partitionMatroid E P d hP) := by
  dsimp [partitionMatroid]; infer_instance

/-- For a finite index type `ι`, the `ℕ∞`-rank of `partitionMatroid E P d hP` is bounded above by
`∑ i, (d i : ℕ∞)`. -/
theorem partitionMatroid_eRank_le [Fintype ι] (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) :
    (partitionMatroid E P d hP).eRank ≤ ∑ i, (d i : ℕ∞) := by
  rw [eRank_def, eRk_le_iff]
  intro I _ hI
  rw [partitionMatroid_indep_iff] at hI
  have hI_eq : I = ⋃ i ∈ (Finset.univ : Finset ι), I ∩ P i := by
    ext x; simp only [Finset.mem_univ, mem_iUnion, mem_inter_iff, exists_true_left]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hI.2.1 hx); ⟨i, hx, hi⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hI_eq]
  exact encard_biUnion_le_sum hI.2.2

/-- Every partition matroid over a finite index type `ι` has finite rank. -/
instance instRankFinitePartitionMatroid [Finite ι] (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) : RankFinite (partitionMatroid E P d hP) := by
  cases nonempty_fintype ι
  rw [← eRank_ne_top_iff]
  refine ((partitionMatroid_eRank_le E P d hP).trans_lt ?_).ne
  rw [← natCast_sum_enat]
  exact ENat.natCast_lt_top _

/-- For a finite index type `ι`, the natural-number rank of `partitionMatroid E P d hP` is bounded
above by `∑ i, d i`. -/
theorem partitionMatroid_rank_le [Fintype ι] (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) :
    (partitionMatroid E P d hP).rank ≤ ∑ i, d i := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rank_eq, natCast_sum_enat]
  exact partitionMatroid_eRank_le E P d hP

/-- When the pairwise disjoint blocks `P` cover `E`, `partitionMatroid E P d hP` coincides with
the direct sum `Matroid.disjointSigma` of the uniform matroids `unifOn (E ∩ P i) (d i)`. -/
theorem partitionMatroid_eq_disjointSigma_unifOn (E : Set α) (P : ι → Set α) (d : ι → ℕ)
    (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) :
    partitionMatroid E P d hP =
      Matroid.disjointSigma (fun i ↦ unifOn (E ∩ P i) (d i))
        (hP.mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right) := by
  have hGE : (⋃ i, E ∩ P i) = E := by rw [← inter_iUnion, inter_eq_self_of_subset_left hcov]
  refine ext_indep (by simp [hGE]) fun I (hIE : I ⊆ E) ↦ ?_
  rw [partitionMatroid_indep_iff_of_subset hcov, disjointSigma_indep_iff]
  simp only [unifOn_ground, unifOn_indep_iff, hGE, and_iff_right hIE, and_iff_left hIE]
  refine forall_congr' fun i ↦ ?_
  have hinter : I ∩ (E ∩ P i) = I ∩ P i := by
    rw [← inter_assoc, inter_eq_self_of_subset_left hIE]
  rw [hinter, and_iff_right (inter_subset_inter_left _ hIE)]

/-- When `[Finite ι]`, the unit-capacity partition matroid `partitionMatroid E P (fun _ ↦ 1) hP`
coincides unconditionally with `transversalMatroid E P`. -/
theorem partitionMatroid_one_eq_transversalMatroid [Finite ι]
    (E : Set α) (P : ι → Set α) (hP : Pairwise (Disjoint on P)) :
    partitionMatroid E P (fun _ ↦ 1) hP = transversalMatroid E P := by
  refine ext_indep rfl fun I (hIE : I ⊆ E) ↦ ?_
  rw [partitionMatroid_indep_iff, transversalMatroid_indep_iff, and_iff_right hIE,
    and_iff_right hIE]
  refine ⟨fun ⟨hIU, hcard⟩ ↦ ?_, fun ⟨g, hg, hmem⟩ ↦ ?_⟩
  · have hex (x : I) : ∃ i, (x : α) ∈ P i := mem_iUnion.mp (hIU x.property)
    let g : I → ι := fun x ↦ Classical.choose (hex x)
    have hg_spec (x : I) : (x : α) ∈ P (g x) := Classical.choose_spec (hex x)
    refine ⟨g, fun a b hab ↦ ?_, hg_spec⟩
    have haP : (a : α) ∈ I ∩ P (g a) := ⟨a.property, hg_spec a⟩
    have hbP : (b : α) ∈ I ∩ P (g a) := ⟨b.property, hab ▸ hg_spec b⟩
    have hle1 : (I ∩ P (g a)).encard ≤ 1 := by simpa using hcard (g a)
    exact Subtype.ext (encard_le_one_iff.mp hle1 a.val b.val haP hbP)
  · refine ⟨fun x hx ↦ mem_iUnion.mpr ⟨g ⟨x, hx⟩, hmem ⟨x, hx⟩⟩, fun i ↦ ?_⟩
    rw [Nat.cast_one, encard_le_one_iff]
    rintro a b ⟨haI, haP⟩ ⟨hbI, hbP⟩
    have hga : g ⟨a, haI⟩ = i := by
      by_contra hne; exact (hP hne).le_bot ⟨hmem ⟨a, haI⟩, haP⟩
    have hgb : g ⟨b, hbI⟩ = i := by
      by_contra hne; exact (hP hne).le_bot ⟨hmem ⟨b, hbI⟩, hbP⟩
    exact Subtype.mk.inj (hg (hga.trans hgb.symm))

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exist a nonempty ground set `E`,
pairwise disjoint blocks `P : Bool → Set α` covering `E`, capacities `d : Bool → ℕ`, and a
nonempty subset `I ⊆ E` independent in `partitionMatroid E P d hP`. -/
theorem exists_partitionMatroid_indep_nonempty [Nontrivial α] :
    ∃ (E : Set α) (P : Bool → Set α) (d : Bool → ℕ) (hP : Pairwise (Disjoint on P))
      (I : Set α), I.Nonempty ∧ (partitionMatroid E P d hP).Indep I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P : Bool → Set α | true => {a} | false => {b}
  have hP : Pairwise (Disjoint on P) := by
    intro x y hxy
    cases x <;> cases y <;> simp [P, Function.onFun, hab, hab.symm] at hxy ⊢
  refine ⟨{a, b}, P, fun _ ↦ 1, hP, {a}, singleton_nonempty a, ?_⟩
  rw [partitionMatroid_indep_iff]
  refine ⟨singleton_subset_iff.mpr (mem_insert a {b}),
    singleton_subset_iff.mpr (mem_iUnion.mpr ⟨true, mem_singleton a⟩), fun i ↦ ?_⟩
  exact (encard_le_encard inter_subset_left).trans (by simp)

/-- Non-tautology witness: on any nontrivial carrier `α`, there exist a ground set `E`, pairwise
disjoint blocks `P : Bool → Set α` covering `E`, positive capacities `d : Bool → ℕ`, and a
nonempty subset `I ⊆ E` with `I ⊆ ⋃ b, P b` that is dependent in `partitionMatroid E P d hP`. -/
theorem exists_not_partitionMatroid_indep [Nontrivial α] :
    ∃ (E : Set α) (P : Bool → Set α) (d : Bool → ℕ) (hP : Pairwise (Disjoint on P))
      (I : Set α), I.Nonempty ∧ I ⊆ E ∧ I ⊆ ⋃ b, P b ∧
        ¬ (partitionMatroid E P d hP).Indep I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P : Bool → Set α | true => {a, b} | false => ∅
  have hP : Pairwise (Disjoint on P) := by
    intro x y hxy
    cases x <;> cases y <;> simp [P, Function.onFun] at hxy ⊢
  refine ⟨{a, b}, P, fun _ ↦ 1, hP, {a, b}, ⟨a, mem_insert a {b}⟩, Subset.rfl,
    fun z hz ↦ mem_iUnion.mpr ⟨true, hz⟩, ?_⟩
  rw [partitionMatroid_indep_iff]
  rintro ⟨-, -, hcap⟩
  have hle := hcap true
  simp only [P, inter_self, encard_pair hab, Nat.cast_one] at hle
  exact absurd hle (by decide)

end Partition

end Matroid
