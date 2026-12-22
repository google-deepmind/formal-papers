/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Basic
public import PaperLib.Combinatorics.Ramsey.Barrier.Basic

/-!
# Blocks (fronts) and locally constant maps

Blocks (Nash-Williams' fronts) are families `B` of finite subsets of `ℕ` such that every
infinite subset of the base of `B` has exactly one initial segment in `B`. We define arrays
on blocks and translate between bad arrays on blocks and bad locally constant maps on
`PaperLib.Order.BQO.InfSeq`. As a consequence, the locally constant definition
`PaperLib.Order.BQO.IsBQO` agrees with the block definition of better-quasi-orders used by
Nash-Williams and Laver (`PaperLib.Order.BQO.isBQO_iff_block`). Since every block contains a
barrier, the barrier definition also agrees; that step is not formalized here.

`IsInit s X` says that the finite set `s` is an initial segment of `X`; `drop X = X ∖ {min X}`
is the set-theoretic counterpart of `PaperLib.Order.BQO.shift`; and `Lhd s t` is
Nash-Williams' relation `s ◁ t`. The block formulation (infinite base, exactly one initial
segment in `B` for each infinite subset of the base) is the form used in the proofs below; it is
identified with the library notion of a front, `Combinatorics.IsFront B (base B)`, by
`PaperLib.Order.BQO.isBlock_iff_isFront`.

## Main declarations

- `PaperLib.Order.BQO.IsInit`, `PaperLib.Order.BQO.IsBlock`, `PaperLib.Order.BQO.Lhd`,
  `PaperLib.Order.BQO.ArrBad`.
- `PaperLib.Order.BQO.exists_block_of_locConst`: a locally constant map factors through a block.
- `PaperLib.Order.BQO.isBQO_iff_block`: locally constant bqo agrees with block bqo.
- `PaperLib.Order.BQO.isInit_iff_isSetInitSeg`, `PaperLib.Order.BQO.isBlock_iff_isFront`:
  bridges to the library notions `Combinatorics.IsSetInitSeg` and `Combinatorics.IsFront`.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- Y. Pequignot, *Towards better: a motivated introduction to better-quasi-orders*,
  EMS Surv. Math. Sci. 4 (2017), 185–218.
-/

public section

namespace PaperLib.Order.BQO

variable {α : Type*}

/-- `s` is an initial segment of `X`. -/
@[expose] def IsInit (s : Finset ℕ) (X : Set ℕ) : Prop :=
  (↑s : Set ℕ) ⊆ X ∧ ∀ x ∈ X, ∀ y ∈ s, x < y → x ∈ s

/-- `s` is a proper initial segment of `t`. -/
@[expose] def IsProperInit (s t : Finset ℕ) : Prop := IsInit s ↑t ∧ s ≠ t

/-- The base of a family of finite sets: the union of its members. -/
@[expose] def base (B : Set (Finset ℕ)) : Set ℕ := ⋃ s ∈ B, (↑s : Set ℕ)

/-- A block (Nash-Williams' front): the base is infinite and every infinite subset of the base
has exactly one initial segment in `B`. -/
structure IsBlock (B : Set (Finset ℕ)) : Prop where
  /-- The base of a block is infinite. -/
  infinite : (base B).Infinite
  /-- Every infinite subset of the base has exactly one initial segment in the block. -/
  exists_unique : ∀ X : Set ℕ, X ⊆ base B → X.Infinite → ∃! s, s ∈ B ∧ IsInit s X

/-- Remove the least element. -/
@[expose] noncomputable def drop (X : Set ℕ) : Set ℕ := X \ {sInf X}

/-- Nash-Williams' `s ◁ t`: `s` and `t` are initial segments of `X` and of `drop X`. -/
@[expose] def Lhd (s t : Finset ℕ) : Prop :=
  ∃ X : Set ℕ, X.Infinite ∧ IsInit s X ∧ IsInit t (drop X)

/-- A bad array on the block `B`. -/
@[expose] def ArrBad (r : α → α → Prop) (B : Set (Finset ℕ)) (f : Finset ℕ → α) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, Lhd s t → ¬ r (f s) (f t)

/-! ### Comparison with `Combinatorics.IsFront` -/

/-- `IsInit` is the library notion `Combinatorics.IsSetInitSeg`. -/
theorem isInit_iff_isSetInitSeg {s : Finset ℕ} {X : Set ℕ} :
    IsInit s X ↔ Combinatorics.IsSetInitSeg s X :=
  ⟨fun h ↦ ⟨h.1, fun _ m hn _ hnm hm ↦ h.2 _ hn m hm hnm⟩,
    fun h ↦ ⟨h.1, fun _ hx _ hy hxy ↦ h.2 hx (h.1 hy) hxy hy⟩⟩

/-- A block is exactly a front (`Combinatorics.IsFront`) on its base, with infinite base. -/
theorem isBlock_iff_isFront {B : Set (Finset ℕ)} :
    IsBlock B ↔ (base B).Infinite ∧ Combinatorics.IsFront B (base B) := by
  have hsub : ∀ s ∈ B, (↑s : Set ℕ) ⊆ base B := fun s hs ↦ Set.subset_biUnion_of_mem hs
  constructor
  · intro hB
    refine ⟨hB.infinite, hsub, fun s t hs ht hst ↦ ?_, fun N hN hNi ↦ ?_⟩
    · let N : Set ℕ := ↑t ∪ Combinatorics.tailAfter (base B) t
      have htN : Combinatorics.IsSetInitSeg t N :=
        Combinatorics.isSetInitSeg_union_of_subset_tailAfter subset_rfl
      have hNB : N ⊆ base B :=
        Set.union_subset (hsub t ht) (Combinatorics.tailAfter_subset _ _)
      have hNi : N.Infinite :=
        (Combinatorics.tailAfter_infinite hB.infinite t).mono Set.subset_union_right
      exact (hB.exists_unique N hNB hNi).unique
        ⟨hs, isInit_iff_isSetInitSeg.2 (hst.trans_isSetInitSeg htN)⟩
        ⟨ht, isInit_iff_isSetInitSeg.2 htN⟩
    · obtain ⟨s, ⟨hs, hsN⟩, -⟩ := hB.exists_unique N hN hNi
      exact ⟨s, hs, isInit_iff_isSetInitSeg.1 hsN⟩
  · rintro ⟨hinf, hF⟩
    refine ⟨hinf, fun X hX hXi ↦ ?_⟩
    obtain ⟨s, hs, hsX⟩ := hF.exists_isSetInitSeg hX hXi
    refine ⟨s, ⟨hs, isInit_iff_isSetInitSeg.2 hsX⟩, fun t ⟨ht, htX⟩ ↦ ?_⟩
    exact hF.isThin.eq_of_isSetInitSeg ht hs (isInit_iff_isSetInitSeg.1 htX) hsX

/-- The range of an `InfSeq` is infinite. -/
theorem infinite_range_infSeq (X : InfSeq) : (Set.range X).Infinite :=
  Set.infinite_range_of_injective X.injective

/-- The unique element of `B` below the infinite set `range X`. -/
noncomputable def IsBlock.seg {B : Set (Finset ℕ)} (hB : IsBlock B) (X : InfSeq)
    (hX : Set.range X ⊆ base B) : Finset ℕ :=
  (hB.exists_unique (Set.range X) hX (infinite_range_infSeq X)).exists.choose

/-- Specification of `IsBlock.seg`. -/
theorem IsBlock.seg_spec {B : Set (Finset ℕ)} (hB : IsBlock B) (X : InfSeq)
    (hX : Set.range X ⊆ base B) : hB.seg X hX ∈ B ∧ IsInit (hB.seg X hX) (Set.range X) :=
  (hB.exists_unique (Set.range X) hX (infinite_range_infSeq X)).exists.choose_spec

/-- Every infinite subset of `ℕ` is the range of some `InfSeq`. -/
theorem exists_infSeq_range (S : Set ℕ) (hS : S.Infinite) : ∃ v : InfSeq, Set.range v = S := by
  classical
  have : Infinite S := hS.to_subtype
  exact ⟨Nat.orderEmbeddingOfSet S, Nat.orderEmbeddingOfSet_range S⟩

/-- If `v` enumerates the base of `B`, then so does every restriction of `v` into it. -/
theorem range_trans_subset {B : Set (Finset ℕ)} {v : InfSeq} (hv : Set.range v = base B)
    (X : InfSeq) : Set.range (X.trans v) ⊆ base B := by
  rintro _ ⟨n, rfl⟩
  rw [← hv]
  exact ⟨X n, rfl⟩

/-! ### Initial segments of `InfSeq`s -/

/-- The first `k` elements of `X`. -/
@[expose] def initSeg (X : InfSeq) (k : ℕ) : Finset ℕ := (Finset.range k).map X.toEmbedding

/-- Membership in `initSeg X k`. -/
theorem mem_initSeg {X : InfSeq} {k x : ℕ} : x ∈ initSeg X k ↔ ∃ i < k, X i = x := by
  simp [initSeg]

/-- `X i ∈ initSeg X k` iff `i < k`. -/
theorem apply_mem_initSeg {X : InfSeq} {k i : ℕ} : X i ∈ initSeg X k ↔ i < k := by
  rw [mem_initSeg]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [X.injective h] at hj
    exact hj
  · intro h
    exact ⟨i, h, rfl⟩

/-- `initSeg X k` has `k` elements. -/
theorem card_initSeg (X : InfSeq) (k : ℕ) : (initSeg X k).card = k := by
  simp [initSeg]

/-- `initSeg X k` is an initial segment of `range X`. -/
theorem isInit_initSeg (X : InfSeq) (k : ℕ) : IsInit (initSeg X k) (Set.range X) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_initSeg.1 hx
    exact ⟨i, rfl⟩
  · rintro _ ⟨j, rfl⟩ y hy hlt
    obtain ⟨i, hi, rfl⟩ := mem_initSeg.1 hy
    exact apply_mem_initSeg.2 (lt_trans (X.lt_iff_lt.1 hlt) hi)

/-- The initial segments of `range X` are exactly the `initSeg X k`. -/
theorem isInit_range_iff {s : Finset ℕ} {X : InfSeq} :
    IsInit s (Set.range X) ↔ ∃ k, s = initSeg X k := by
  classical
  constructor
  · rintro ⟨hsub, hdown⟩
    have hex : ∃ k, X k ∉ s := by
      by_contra h
      push Not at h
      exact (infinite_range_infSeq X)
        (s.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact h n))
    refine ⟨Nat.find hex, ?_⟩
    ext x
    rw [mem_initSeg]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := hsub hx
      refine ⟨i, ?_, rfl⟩
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h | h
      · exact Nat.find_spec hex (hdown _ ⟨_, rfl⟩ _ hx (X.lt_iff_lt.2 h))
      · exact Nat.find_spec hex (by rw [h]; exact hx)
    · rintro ⟨i, hi, rfl⟩
      by_contra h
      exact Nat.find_min hex hi h
  · rintro ⟨k, rfl⟩
    exact isInit_initSeg X k

/-- Equal initial segments of length `k` force agreement below `k`. -/
theorem agree_of_initSeg_eq {X Y : InfSeq} {k : ℕ} (h : initSeg X k = initSeg Y k) :
    ∀ i < k, X i = Y i := by
  intro i hi
  have h1 := Finset.orderEmbOfFin_unique (card_initSeg X k) (f := fun j : Fin k ↦ X j)
    (fun j ↦ apply_mem_initSeg.2 j.isLt) (fun a b hab ↦ X.strictMono hab)
  have h2 := Finset.orderEmbOfFin_unique (card_initSeg X k) (f := fun j : Fin k ↦ Y j)
    (fun j ↦ h ▸ apply_mem_initSeg.2 j.isLt) (fun a b hab ↦ Y.strictMono hab)
  exact congrFun (h1.trans h2.symm) ⟨i, hi⟩

/-- Agreement below `k` gives equal initial segments of length `k`. -/
theorem initSeg_eq_of_agree {X Y : InfSeq} {k : ℕ} (h : ∀ i < k, Y i = X i) :
    initSeg Y k = initSeg X k := by
  ext x
  simp only [mem_initSeg]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, h i hi⟩

/-- If `s` is an initial segment of both `range X` and `range Y`, then `X` and `Y` agree on the
first `s.card` values. -/
theorem agree_of_isInit {s : Finset ℕ} {X Y : InfSeq} (hX : IsInit s (Set.range X))
    (hY : IsInit s (Set.range Y)) : ∀ i < s.card, X i = Y i := by
  obtain ⟨k, rfl⟩ := isInit_range_iff.1 hX
  obtain ⟨m, hm⟩ := isInit_range_iff.1 hY
  have : m = k := by rw [← card_initSeg Y m, ← hm, card_initSeg]
  subst this
  rw [card_initSeg]
  exact agree_of_initSeg_eq hm

/-- The least element of `range X` is `X 0`. -/
theorem sInf_range (X : InfSeq) : sInf (Set.range X) = X 0 :=
  le_antisymm (Nat.sInf_le ⟨0, rfl⟩)
    (le_csInf ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨n, rfl⟩; exact X.monotone (Nat.zero_le n)))

/-- `drop` on ranges is `shift`. -/
theorem drop_range (X : InfSeq) : drop (Set.range X) = Set.range (shift X) := by
  ext y
  simp only [drop, sInf_range, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, shift_apply]
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    obtain _ | m := n
    · exact absurd rfl hn
    · exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m + 1, rfl⟩, fun h ↦ Nat.succ_ne_zero m (X.injective h)⟩

/-- `IsBlock.seg` is the unique element of `B` that is an initial segment of `range X`. -/
theorem IsBlock.seg_eq {B : Set (Finset ℕ)} (hB : IsBlock B) (X : InfSeq)
    (hX : Set.range X ⊆ base B) {s : Finset ℕ} (hs : s ∈ B) (hsX : IsInit s (Set.range X)) :
    hB.seg X hX = s :=
  (hB.exists_unique (Set.range X) hX (infinite_range_infSeq X)).unique (hB.seg_spec X hX)
    ⟨hs, hsX⟩

/-! ### Translations -/

/-- A locally constant map factors through a block whose
members are the `⊑`-minimal nonempty initial segments on which `f` is constant. -/
theorem exists_block_of_locConst (f : InfSeq → α) (hf : LocConst f) :
    ∃ B : Set (Finset ℕ), ∃ g : Finset ℕ → α, IsBlock B ∧ base B = Set.univ ∧
      ∀ X : InfSeq, ∀ s ∈ B, IsInit s (Set.range X) → f X = g s := by
  classical
  have : Nonempty α := ⟨f (RelEmbedding.refl _)⟩
  let C : Finset ℕ → Prop := fun s ↦ ∀ X Y : InfSeq, IsInit s (Set.range X) →
    IsInit s (Set.range Y) → f X = f Y
  let B : Set (Finset ℕ) := {s | s.Nonempty ∧ C s ∧ ∀ X : InfSeq, IsInit s (Set.range X) →
    ∀ k, 1 ≤ k → k < s.card → ¬ C (initSeg X k)}
  have hC : ∀ X : InfSeq, ∃ k, 1 ≤ k ∧ C (initSeg X k) := by
    intro X
    obtain ⟨n, hn⟩ := hf X
    refine ⟨max n 1, le_max_right _ _, fun Y Z hY hZ ↦ ?_⟩
    have hY' := agree_of_isInit (isInit_initSeg X _) hY
    have hZ' := agree_of_isInit (isInit_initSeg X _) hZ
    rw [card_initSeg] at hY' hZ'
    rw [hn Y (fun i hi ↦ (hY' i (by omega)).symm), hn Z (fun i hi ↦ (hZ' i (by omega)).symm)]
  have hex : ∀ X : InfSeq, ∃ s ∈ B, IsInit s (Set.range X) := by
    intro X
    have hk := Nat.find_spec (hC X)
    refine ⟨initSeg X (Nat.find (hC X)), ⟨?_, hk.2, ?_⟩, isInit_initSeg X _⟩
    · exact ⟨X 0, apply_mem_initSeg.2 (by omega)⟩
    · intro Y hY j hj1 hjk hCj
      rw [card_initSeg] at hjk
      have hag := agree_of_isInit (isInit_initSeg X _) hY
      rw [card_initSeg] at hag
      rw [initSeg_eq_of_agree (fun i hi ↦ (hag i (by omega)).symm)] at hCj
      exact Nat.find_min (hC X) hjk ⟨hj1, hCj⟩
  have huniq : ∀ X : InfSeq, ∀ s ∈ B, ∀ t ∈ B, IsInit s (Set.range X) →
      IsInit t (Set.range X) → s = t := by
    intro X s hs t ht hsX htX
    obtain ⟨a, rfl⟩ := isInit_range_iff.1 hsX
    obtain ⟨b, rfl⟩ := isInit_range_iff.1 htX
    have key : ∀ a b, initSeg X a ∈ B → initSeg X b ∈ B → ¬ a < b := by
      intro a b ha hb hab
      have ha1 : 1 ≤ a := by
        obtain ⟨x, hx⟩ := ha.1
        obtain ⟨i, hi, -⟩ := mem_initSeg.1 hx
        omega
      exact hb.2.2 X (isInit_initSeg X b) a ha1 (by rw [card_initSeg]; exact hab) ha.2.1
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd h (key a b hs ht)
    · rfl
    · exact absurd h (key b a ht hs)
  have hbase : base B = Set.univ := by
    refine Set.eq_univ_of_forall fun n ↦ ?_
    let X : InfSeq := OrderEmbedding.ofStrictMono (n + ·) (fun a b h ↦ by simp only; omega)
    obtain ⟨s, hs, hsX⟩ := hex X
    obtain ⟨k, rfl⟩ := isInit_range_iff.1 hsX
    obtain ⟨x, hx⟩ := hs.1
    obtain ⟨i, hi, -⟩ := mem_initSeg.1 hx
    refine Set.mem_iUnion₂.2 ⟨_, hs, ?_⟩
    have : X 0 = n := rfl
    rw [Finset.mem_coe, ← this]
    exact apply_mem_initSeg.2 (by omega)
  refine ⟨B, fun s ↦ f (Classical.epsilon fun X : InfSeq ↦ IsInit s (Set.range X)),
    ⟨by rw [hbase]; exact Set.infinite_univ, fun Y _ hY ↦ ?_⟩, hbase, ?_⟩
  · obtain ⟨X, rfl⟩ := exists_infSeq_range Y hY
    obtain ⟨s, hs, hsX⟩ := hex X
    exact ⟨s, ⟨hs, hsX⟩, fun t ht ↦ huniq X t ht.1 s hs ht.2 hsX⟩
  · intro X s hs hsX
    exact hs.2.1 X _ hsX
      (Classical.epsilon_spec (p := fun X : InfSeq ↦ IsInit s (Set.range X)) ⟨X, hsX⟩)

/-- A bad map gives a bad array on any block through which it factors. -/
theorem arrBad_of_isBad {r : α → α → Prop} {f : InfSeq → α} {B : Set (Finset ℕ)}
    {g : Finset ℕ → α} (hbad : IsBad r f)
    (hfg : ∀ X : InfSeq, ∀ s ∈ B, IsInit s (Set.range X) → f X = g s) : ArrBad r B g := by
  rintro s hs t ht ⟨X, hXinf, hsX, htX⟩ hr
  obtain ⟨Y, rfl⟩ := exists_infSeq_range X hXinf
  rw [drop_range] at htX
  rw [← hfg Y s hs hsX, ← hfg (shift Y) t ht htX] at hr
  exact hbad Y hr

/-- An array on a block, read along an enumeration `v` of its base, is locally constant. -/
theorem locConst_of_block {B : Set (Finset ℕ)} (hB : IsBlock B) (v : InfSeq)
    (hv : Set.range v = base B) (g : Finset ℕ → α) :
    LocConst (fun X ↦ g (hB.seg (X.trans v) (range_trans_subset hv X))) := by
  intro X
  have h1 := hB.seg_spec (X.trans v) (range_trans_subset hv X)
  obtain ⟨k, hk⟩ := isInit_range_iff.1 h1.2
  refine ⟨k, fun Y hY ↦ ?_⟩
  have h2 : initSeg (Y.trans v) k = initSeg (X.trans v) k :=
    initSeg_eq_of_agree (fun i hi ↦ by simp [hY i hi])
  dsimp only
  rw [hB.seg_eq (Y.trans v) _ h1.1 (by rw [hk, ← h2]; exact isInit_initSeg _ _)]

/-- A bad array on a block gives a bad locally constant map. -/
theorem isBad_of_arrBad {r : α → α → Prop} {B : Set (Finset ℕ)} {g : Finset ℕ → α}
    {v : InfSeq} (hB : IsBlock B) (hv : Set.range v = base B) (hg : ArrBad r B g) :
    IsBad r (fun X ↦ g (hB.seg (X.trans v) (range_trans_subset hv X))) := by
  intro X
  have h1 := hB.seg_spec (X.trans v) (range_trans_subset hv X)
  have h2 := hB.seg_spec ((shift X).trans v) (range_trans_subset hv (shift X))
  refine hg _ h1.1 _ h2.1 ⟨Set.range (X.trans v), infinite_range_infSeq _, h1.2, ?_⟩
  rw [drop_range, shift_trans]
  exact h2.2

/-- The locally constant definition of bqo agrees with the
block (front) definition. -/
theorem isBQO_iff_block (r : α → α → Prop) :
    IsBQO r ↔ ∀ (B : Set (Finset ℕ)) (g : Finset ℕ → α), IsBlock B → ¬ ArrBad r B g := by
  constructor
  · intro h B g hB hbad
    obtain ⟨v, hv⟩ := exists_infSeq_range (base B) hB.infinite
    obtain ⟨X, hX⟩ := h _ (locConst_of_block hB v hv g)
    exact isBad_of_arrBad hB hv hbad X hX
  · intro h
    by_contra hn
    obtain ⟨f, hf, hbad⟩ := not_isBQO_iff.mp hn
    obtain ⟨B, g, hB, hbase, hfg⟩ := exists_block_of_locConst f hf
    exact h B g hB (arrBad_of_isBad hbad hfg)

end PaperLib.Order.BQO
