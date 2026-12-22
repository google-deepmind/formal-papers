module

public import PaperLib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Refinement Partial Order and Anagram Compositions

This module develops the partition refinement partial order on integer partitions
`Nat.Partition n` via compositions `Composition n`, characterizes anagram compositions
(compositions with equal underlying partition) by part-preserving bijections of block indices,
establishes the fiber-sum characterization and single-sided anagram lifting of partition
refinement, and proves reflexivity, transitivity, part-count monotonicity, antisymmetry, reverse
strict-refinement well-foundedness, and non-vacuity on `Nat.Partition 4`.

## Main declarations

- `Nat.Partition.Refines`, `Nat.Partition.refines_def`, `Nat.Partition.StrictRefines`,
  `Nat.Partition.strictRefines_def`, `Nat.Partition.strictRefines_iff`: weak and strict partition
  refinement relations on `Nat.Partition n`.
- `Nat.Partition.exists_equiv_blocksFun_of_ofComposition_eq`,
  `Nat.Partition.ofComposition_eq_of_equiv_blocksFun`,
  `Nat.Partition.ofComposition_eq_iff_exists_equiv`: characterization of anagram compositions
  `ofComposition n α = ofComposition n β` via part-preserving bijections
  `Fin α.length ≃ Fin β.length`.
- `Nat.Partition.refines_ofComposition_iff`,
  `Nat.Partition.exists_le_and_ofComposition_eq_of_refines`,
  `Nat.Partition.exists_lt_and_ofComposition_eq_of_strictRefines`: fiber-sum characterization of
  `(ofComposition n α).Refines (ofComposition n β)` and lifting of partition refinement against a
  fixed coarse composition representative.
- `Nat.Partition.refines_refl`, `Nat.Partition.refines_trans`,
  `Nat.Partition.card_parts_le_of_refines`, `Nat.Partition.eq_of_refines_of_card_parts_eq`,
  `Nat.Partition.refines_antisymm`, `Nat.Partition.card_parts_lt_of_strictRefines`,
  `Nat.Partition.wellFounded_strictRefines_rev`: partial-order axioms, part-count monotonicity,
  and reverse strict-refinement well-foundedness under standard Lean axioms.
- `Nat.Partition.exists_strictRefines_and_incomparable_four`: concrete strict refinement and
  incomparable partition pair in `Nat.Partition 4`.

## References

* Darij Grinberg, Ekaterina A. Vassilieva, *The left-to-right minima basis of the group algebra
  of the symmetric group (updated version)*, arXiv:2601.02952 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Finset

namespace Nat.Partition

/-! ### Definitions of weak and strict partition refinement -/

/-- Partition `μ` refines partition `ν` if there exist compositions `α` and `β` of `n`
representing `μ` and `ν` such that `α ≤ β` in the composition refinement order. -/
def Refines {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  ∃ (α β : Composition n),
    Nat.Partition.ofComposition n α = μ ∧ Nat.Partition.ofComposition n β = ν ∧ α ≤ β

/-- Definitional expansion of `Nat.Partition.Refines`. -/
theorem refines_def {n : ℕ} (μ ν : Nat.Partition n) :
    μ.Refines ν ↔ ∃ (α β : Composition n),
      Nat.Partition.ofComposition n α = μ ∧ Nat.Partition.ofComposition n β = ν ∧ α ≤ β :=
  Iff.rfl

/-- Strict partition refinement: `μ` refines `ν` and `μ ≠ ν`. -/
def StrictRefines {n : ℕ} (μ ν : Nat.Partition n) : Prop :=
  μ.Refines ν ∧ μ ≠ ν

/-- Definitional expansion of `Nat.Partition.StrictRefines`. -/
theorem strictRefines_def {n : ℕ} (μ ν : Nat.Partition n) :
    μ.StrictRefines ν ↔ μ.Refines ν ∧ μ ≠ ν :=
  Iff.rfl

@[simp, grind =]
theorem strictRefines_iff {n : ℕ} {μ ν : Nat.Partition n} :
    μ.StrictRefines ν ↔ μ.Refines ν ∧ μ ≠ ν :=
  Iff.rfl

/-! ### Anagram compositions and block-index bijections -/

private lemma list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private lemma list_count_map_eq_card_filter {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (g : α → ℕ) (m : ℕ) :
    (l.map g).count m = (l.toFinset.filter fun a ↦ g a = m).card := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1; ext a; simp

private lemma count_blocks_eq_card_filter {n : ℕ} (c : Composition n) (m : ℕ) :
    c.blocks.count m = #{i : Fin c.length | c.blocksFun i = m} := by
  rw [← c.ofFn_blocksFun, List.ofFn_eq_map,
    list_count_map_eq_card_filter (List.nodup_finRange c.length)]
  congr 1; ext i; simp

/-- Two compositions `α, β : Composition n` with the same underlying partition admit a bijection
`σ : Fin α.length ≃ Fin β.length` preserving block sizes (`β.blocksFun (σ i) = α.blocksFun i`). -/
theorem exists_equiv_blocksFun_of_ofComposition_eq {n : ℕ} {α β : Composition n}
    (h : Nat.Partition.ofComposition n α = Nat.Partition.ofComposition n β) :
    ∃ σ : Fin α.length ≃ Fin β.length, ∀ i, β.blocksFun (σ i) = α.blocksFun i := by
  classical
  have hperm : List.Perm α.blocks β.blocks :=
    Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts h)
  let eFiber : ∀ m : ℕ, {i : Fin α.length // α.blocksFun i = m} ≃
      {j : Fin β.length // β.blocksFun j = m} := fun m ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← count_blocks_eq_card_filter,
        ← count_blocks_eq_card_filter, hperm.count_eq])
  exact ⟨Equiv.ofFiberEquiv eFiber, fun i ↦ Equiv.ofFiberEquiv_map eFiber i⟩

/-- Any bijection `σ : Fin α.length ≃ Fin β.length` preserving block sizes implies equality of the
underlying partitions `ofComposition n α = ofComposition n β`. -/
theorem ofComposition_eq_of_equiv_blocksFun {n : ℕ} {α β : Composition n}
    (σ : Fin α.length ≃ Fin β.length) (hσ : ∀ i, β.blocksFun (σ i) = α.blocksFun i) :
    Nat.Partition.ofComposition n α = Nat.Partition.ofComposition n β := by
  ext m
  simp only [ofComposition_parts, Multiset.coe_count, count_blocks_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hσ, hi]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hσ, σ.apply_symm_apply, hj]

/-- Characterization of anagram compositions: `ofComposition n α = ofComposition n β` holds if and
only if there exists a block-size-preserving equivalence `Fin α.length ≃ Fin β.length`. -/
theorem ofComposition_eq_iff_exists_equiv {n : ℕ} {α β : Composition n} :
    Nat.Partition.ofComposition n α = Nat.Partition.ofComposition n β ↔
      ∃ σ : Fin α.length ≃ Fin β.length, ∀ i, β.blocksFun (σ i) = α.blocksFun i :=
  ⟨exists_equiv_blocksFun_of_ofComposition_eq,
    fun ⟨σ, hσ⟩ ↦ ofComposition_eq_of_equiv_blocksFun σ hσ⟩

/-! ### Fiber-sum characterization and anagram lifting -/

private lemma sum_blocksFun_lt_eq_sizeUpTo {n : ℕ} (α : Composition n) {m : ℕ}
    (hm : m ≤ α.length) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin α.length ↦ i.val < m), α.blocksFun i =
      α.sizeUpTo m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < α.length := hm
    have hsplit : Finset.univ.filter (fun i : Fin α.length ↦ i.val < m + 1) =
        insert ⟨m, hm'⟩ (Finset.univ.filter (fun i : Fin α.length ↦ i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih hm'.le, α.sizeUpTo_succ' ⟨m, hm'⟩, add_comm]

private lemma exists_mono_surj_of_le {n : ℕ} {α β : Composition n} (hle : α ≤ β) :
    ∃ f : Fin α.length → Fin β.length, Monotone f ∧
      ∀ j, β.blocksFun j = ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), α.blocksFun i := by
  have hpos : ∀ i : Fin α.length, α.sizeUpTo i.val < n := fun i ↦
    (α.sizeUpTo_strict_mono i.isLt).trans_le
      ((α.monotone_sizeUpTo (Nat.succ_le_of_lt i.isLt)).trans_eq α.sizeUpTo_length)
  let f : Fin α.length → Fin β.length := fun i ↦ β.index ⟨α.sizeUpTo i.val, hpos i⟩
  have hlow : ∀ i, β.sizeUpTo (f i).val ≤ α.sizeUpTo i.val := fun i ↦
    β.sizeUpTo_index_le ⟨α.sizeUpTo i.val, hpos i⟩
  have hlt : ∀ i, α.sizeUpTo i.val < β.sizeUpTo ((f i).val + 1) := fun i ↦
    β.lt_sizeUpTo_index_succ ⟨α.sizeUpTo i.val, hpos i⟩
  have hmono : Monotone f := fun i₁ i₂ hi ↦ by
    by_contra! h
    exact absurd (lt_of_lt_of_le (hlt i₂) ((β.monotone_sizeUpTo (Nat.succ_le_of_lt h)).trans
      ((hlow i₁).trans (α.monotone_sizeUpTo (Fin.le_def.mp hi))))) (lt_irrefl _)
  have hup : ∀ i : Fin α.length, α.sizeUpTo (i.val + 1) ≤ β.sizeUpTo ((f i).val + 1) :=
    fun i ↦ by
      by_contra! hgt
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp
        (hle (Finset.mem_map.mpr ⟨(f i).succ, Finset.mem_univ _, rfl⟩))
      have hkv : β.sizeUpTo ((f i).val + 1) = α.sizeUpTo k.val := by
        simpa [Composition.boundary, Fin.ext_iff] using hk.symm
      have hik : i.val + 1 ≤ k.val := Nat.succ_le_of_lt <| by
        by_contra! hki; exact absurd (hlt i) (not_lt_of_ge (hkv ▸ α.monotone_sizeUpTo hki))
      exact absurd (lt_of_le_of_lt (α.monotone_sizeUpTo hik) (hkv ▸ hgt)) (lt_irrefl _)
  refine ⟨f, hmono, fun j ↦ ?_⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.mp
    (hle (Finset.mem_map.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩))
  obtain ⟨k₁, _, hk₁⟩ := Finset.mem_map.mp
    (hle (Finset.mem_map.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩))
  have hk₀v : α.sizeUpTo k₀.val = β.sizeUpTo j.val := by
    simpa [Composition.boundary, Fin.ext_iff] using hk₀
  have hk₁v : α.sizeUpTo k₁.val = β.sizeUpTo (j.val + 1) := by
    simpa [Composition.boundary, Fin.ext_iff] using hk₁
  have hfilter : Finset.univ.filter (fun i : Fin α.length ↦ f i = j) =
      Finset.univ.filter (fun i : Fin α.length ↦ k₀.val ≤ i.val ∧ i.val < k₁.val) := by
    ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hfi ↦ ?_, fun ⟨hge, hlti⟩ ↦ Fin.ext ?_⟩
    · constructor
      · by_contra! h
        exact absurd (lt_of_lt_of_le (α.sizeUpTo_strict_mono idx.isLt)
          ((α.monotone_sizeUpTo (Nat.succ_le_of_lt h)).trans_eq hk₀v))
          (not_lt_of_ge (hfi ▸ hlow idx))
      · by_contra! h
        exact absurd (lt_of_lt_of_le (hfi ▸ hlt idx)
          (hk₁v ▸ α.monotone_sizeUpTo h)) (lt_irrefl _)
    · by_contra hne; rcases lt_or_gt_of_ne hne with hfj | hfj
      · exact absurd (lt_of_lt_of_le ((α.monotone_sizeUpTo hge).trans_lt
          (α.sizeUpTo_strict_mono idx.isLt)) ((hup idx).trans
          ((β.monotone_sizeUpTo (Nat.succ_le_of_lt hfj)).trans_eq hk₀v.symm))) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le ((α.sizeUpTo_strict_mono idx.isLt).trans_le
          ((α.monotone_sizeUpTo (Nat.succ_le_of_lt hlti)).trans_eq hk₁v))
          ((β.monotone_sizeUpTo (Nat.succ_le_of_lt hfj)).trans (hlow idx))) (lt_irrefl _)
  have hk₀_le_k₁ : k₀.val ≤ k₁.val := by
    by_contra! hlt_k
    have hle_s := α.monotone_sizeUpTo hlt_k.le
    have hlt_s := β.sizeUpTo_strict_mono j.isLt
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin α.length ↦ i.val < k₀.val)
      (Finset.univ.filter fun i : Fin α.length ↦ k₀.val ≤ i.val ∧ i.val < k₁.val) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hadd := Finset.sum_union hdisj (f := α.blocksFun)
  have hunion : (Finset.univ.filter fun i : Fin α.length ↦ i.val < k₀.val) ∪
      (Finset.univ.filter fun i : Fin α.length ↦ k₀.val ≤ i.val ∧ i.val < k₁.val) =
      Finset.univ.filter fun i : Fin α.length ↦ i.val < k₁.val := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hunion, sum_blocksFun_lt_eq_sizeUpTo α (Nat.le_of_lt_succ k₀.isLt),
    sum_blocksFun_lt_eq_sizeUpTo α (Nat.le_of_lt_succ k₁.isLt), hk₀v, hk₁v,
    β.sizeUpTo_succ' j] at hadd
  rw [hfilter]; omega

private lemma exists_le_and_ofComposition_eq_of_fiber_sum {n : ℕ} {α β : Composition n}
    (f : Fin α.length → Fin β.length)
    (hf : ∀ j, β.blocksFun j = ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), α.blocksFun i) :
    ∃ α' : Composition n, α' ≤ β ∧
      Nat.Partition.ofComposition n α' = Nat.Partition.ofComposition n α := by
  let fl : Fin β.length → List ℕ := fun j ↦
    ((Finset.univ.filter fun i : Fin α.length ↦ f i = j).sort (· ≤ ·)).map α.blocksFun
  have hsum_fl : ∀ j, (fl j).sum = β.blocksFun j := fun j ↦ by
    have hcoe : (fl j : Multiset ℕ) =
        (Finset.univ.filter fun i : Fin α.length ↦ f i = j).val.map α.blocksFun := by
      simp only [fl]; rw [← Multiset.map_coe, Finset.sort_eq]
    rw [← Multiset.sum_coe, hcoe, hf j]; rfl
  let α' : Composition n :=
    { blocks := (List.finRange β.length).flatMap fl
      blocks_pos := fun hx ↦ by
        simp only [List.mem_flatMap, List.mem_finRange, true_and, fl, List.mem_map] at hx
        obtain ⟨_, i, _, rfl⟩ := hx; exact α.one_le_blocksFun i
      blocks_sum := by
        rw [list_sum_flatMap, List.map_congr_left (g := β.blocksFun) (fun j _ ↦ hsum_fl j),
          ← List.ofFn_eq_map, List.sum_ofFn, β.sum_blocksFun] }
  refine ⟨α', ?_, ?_⟩
  · rw [Composition.le_iff_boundaries_subset]; intro b hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hb
    have hpref : ((List.finRange β.length).take k.val).flatMap fl <+: α'.blocks :=
      ⟨((List.finRange β.length).drop k.val).flatMap fl,
        by simp only [α', ← List.flatMap_append, List.take_append_drop]⟩
    refine Finset.mem_map.mpr ⟨⟨_, Nat.lt_succ_of_le hpref.length_le⟩, Finset.mem_univ _, ?_⟩
    ext; change (α'.blocks.take (((List.finRange β.length).take k.val).flatMap fl).length).sum =
      (β.blocks.take k.val).sum
    rw [← List.prefix_iff_eq_take.mp hpref, list_sum_flatMap,
      ← β.ofFn_blocksFun, List.ofFn_eq_map, ← List.map_take]
    congr 1; exact List.map_congr_left fun j _ ↦ hsum_fl j
  · ext m; simp only [ofComposition_parts, Multiset.coe_count]
    have hcb : α'.blocks.count m =
        ∑ j : Fin β.length, #{i : Fin α.length | f i = j ∧ α.blocksFun i = m} := by
      rw [← List.sum_ofFn]; simp only [α', List.count_flatMap, List.ofFn_eq_map]
      congr 1; refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, fl]
      rw [list_count_map_eq_card_filter (Finset.sort_nodup _ _)]; congr 1; ext i; simp
    change α'.blocks.count m = α.blocks.count m; rw [hcb, count_blocks_eq_card_filter]; symm
    rw [← Finset.card_biUnion (s := Finset.univ)
      (t := fun j ↦ Finset.univ.filter fun i : Fin α.length ↦ f i = j ∧ α.blocksFun i = m)]
    · congr 1; ext i; simp
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
      rintro i _ ⟨rfl, _⟩ ⟨h2, _⟩; exact hne h2

/-- Equivalent fiber-sum characterization of partition refinement: for any compositions
`α, β : Composition n`, `(ofComposition n α).Refines (ofComposition n β)` holds if and only if
there exists a map `f : Fin α.length → Fin β.length` whose `j`-th fiber sums to `β.blocksFun j`
for every `j`. -/
theorem refines_ofComposition_iff {n : ℕ} {α β : Composition n} :
    (Nat.Partition.ofComposition n α).Refines (Nat.Partition.ofComposition n β) ↔
      ∃ f : Fin α.length → Fin β.length,
        ∀ j, β.blocksFun j = ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), α.blocksFun i := by
  classical
  constructor
  · rintro ⟨α', β', hα', hβ', hle⟩
    obtain ⟨σα, hσα⟩ := exists_equiv_blocksFun_of_ofComposition_eq hα'
    obtain ⟨σβ, hσβ⟩ := exists_equiv_blocksFun_of_ofComposition_eq hβ'
    obtain ⟨f', _, hf'⟩ := exists_mono_surj_of_le hle
    refine ⟨σβ ∘ f' ∘ σα.symm, fun j ↦ ?_⟩
    have hj := hf' (σβ.symm j); rw [← hσβ (σβ.symm j), σβ.apply_symm_apply] at hj; rw [hj]
    refine Finset.sum_bij (fun i _ ↦ σα i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σα.injective h)
      (fun i hi ↦ ⟨σα.symm i, ?_, σα.apply_symm_apply i⟩) (fun i _ ↦ (hσα i).symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      rw [σα.symm_apply_apply, hi, σβ.apply_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact σβ.injective (by rw [hi, σβ.apply_symm_apply])
  · rintro ⟨f, hf⟩
    obtain ⟨α', hle, hα'⟩ := exists_le_and_ofComposition_eq_of_fiber_sum f hf
    exact ⟨α', β, hα', rfl, hle⟩

/-- Single-sided anagram lifting of weak partition refinement: if `(ofComposition n γ).Refines
(ofComposition n β)`, there exists a composition `γ'` refining `β` directly (`γ' ≤ β`) with the
same underlying partition as `γ`. -/
theorem exists_le_and_ofComposition_eq_of_refines {n : ℕ} {γ β : Composition n}
    (h : (Nat.Partition.ofComposition n γ).Refines (Nat.Partition.ofComposition n β)) :
    ∃ γ' : Composition n, γ' ≤ β ∧
      Nat.Partition.ofComposition n γ' = Nat.Partition.ofComposition n γ := by
  obtain ⟨f, hf⟩ := refines_ofComposition_iff.mp h
  exact exists_le_and_ofComposition_eq_of_fiber_sum f hf

/-- Single-sided anagram lifting of strict partition refinement: if
`(ofComposition n γ).StrictRefines (ofComposition n β)`, there exists a composition `γ'` strictly
refining `β` (`γ' < β`) with the same underlying partition as `γ`. -/
theorem exists_lt_and_ofComposition_eq_of_strictRefines {n : ℕ} {γ β : Composition n}
    (h : (Nat.Partition.ofComposition n γ).StrictRefines (Nat.Partition.ofComposition n β)) :
    ∃ γ' : Composition n, γ' < β ∧
      Nat.Partition.ofComposition n γ' = Nat.Partition.ofComposition n γ := by
  obtain ⟨γ', hle, heq⟩ := exists_le_and_ofComposition_eq_of_refines h.1
  exact ⟨γ', lt_of_le_of_ne hle fun hγβ ↦ h.2 (heq.symm.trans (congrArg _ hγβ)), heq⟩

/-! ### Partial-order properties, part counts, and well-foundedness -/

/-- Partition refinement is reflexive on `Nat.Partition n`. -/
theorem refines_refl {n : ℕ} (μ : Nat.Partition n) : μ.Refines μ := by
  obtain ⟨α, rfl⟩ := Nat.Partition.ofComposition_surj μ
  exact ⟨α, α, rfl, rfl, le_rfl⟩

/-- Partition refinement is transitive on `Nat.Partition n`. -/
theorem refines_trans {n : ℕ} {μ₁ μ₂ μ₃ : Nat.Partition n}
    (h₁ : μ₁.Refines μ₂) (h₂ : μ₂.Refines μ₃) : μ₁.Refines μ₃ := by
  classical
  obtain ⟨α, rfl⟩ := Nat.Partition.ofComposition_surj μ₁
  obtain ⟨β, rfl⟩ := Nat.Partition.ofComposition_surj μ₂
  obtain ⟨γ, rfl⟩ := Nat.Partition.ofComposition_surj μ₃
  obtain ⟨f, hf⟩ := refines_ofComposition_iff.mp h₁
  obtain ⟨g, hg⟩ := refines_ofComposition_iff.mp h₂
  refine refines_ofComposition_iff.mpr ⟨g ∘ f, fun k ↦ ?_⟩
  rw [hg k]; simp_rw [hf]; rw [← Finset.sum_biUnion]
  · congr 1; ext i; simp
  · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
    rintro i _ rfl h2; exact hne h2

private lemma surjective_of_fiber_sum {n : ℕ} {α β : Composition n}
    {f : Fin α.length → Fin β.length}
    (hf : ∀ j, β.blocksFun j = ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), α.blocksFun i) :
    Function.Surjective f := fun j ↦ by
  by_contra hemp
  have hfilter : Finset.univ.filter (fun i ↦ f i = j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ hfi ↦ hemp ⟨i, hfi⟩
  have hj := hf j; rw [hfilter, Finset.sum_empty] at hj
  have := β.one_le_blocksFun j; omega

/-- If `μ` refines `ν`, then `ν` has at most as many parts as `μ`. -/
theorem card_parts_le_of_refines {n : ℕ} {μ ν : Nat.Partition n} (h : μ.Refines ν) :
    ν.parts.card ≤ μ.parts.card := by
  classical
  obtain ⟨α, rfl⟩ := Nat.Partition.ofComposition_surj μ
  obtain ⟨β, rfl⟩ := Nat.Partition.ofComposition_surj ν
  obtain ⟨f, hf⟩ := refines_ofComposition_iff.mp h
  simpa [ofComposition_parts] using Fintype.card_le_of_surjective f (surjective_of_fiber_sum hf)

/-- If `μ` refines `ν` and they have the same number of parts, then `μ = ν`. -/
theorem eq_of_refines_of_card_parts_eq {n : ℕ} {μ ν : Nat.Partition n}
    (h : μ.Refines ν) (hcard : μ.parts.card = ν.parts.card) : μ = ν := by
  classical
  obtain ⟨α, rfl⟩ := Nat.Partition.ofComposition_surj μ
  obtain ⟨β, rfl⟩ := Nat.Partition.ofComposition_surj ν
  obtain ⟨f, hf⟩ := refines_ofComposition_iff.mp h
  have hlen : α.length = β.length := by simpa [ofComposition_parts] using hcard
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨surjective_of_fiber_sum hf, by simp [hlen]⟩
  refine ofComposition_eq_of_equiv_blocksFun (Equiv.ofBijective f hbij) fun i ↦ ?_
  have hfib : Finset.univ.filter (fun i' ↦ f i' = f i) = {i} := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h' ↦ hbij.1 h', fun h' ↦ congrArg f h'⟩
  have hfi := hf (f i); rwa [hfib, Finset.sum_singleton] at hfi

/-- Partition refinement is antisymmetric on `Nat.Partition n`. -/
theorem refines_antisymm {n : ℕ} {μ ν : Nat.Partition n}
    (h₁ : μ.Refines ν) (h₂ : ν.Refines μ) : μ = ν :=
  eq_of_refines_of_card_parts_eq h₁
    (le_antisymm (card_parts_le_of_refines h₂) (card_parts_le_of_refines h₁))

/-- Strict partition refinement strictly increases the number of parts: if `μ.StrictRefines ν`,
then `ν.parts.card < μ.parts.card`. -/
theorem card_parts_lt_of_strictRefines {n : ℕ} {μ ν : Nat.Partition n}
    (h : μ.StrictRefines ν) : ν.parts.card < μ.parts.card :=
  lt_of_le_of_ne (card_parts_le_of_refines h.1) fun heq ↦
    h.2 (eq_of_refines_of_card_parts_eq h.1 heq.symm)

/-- Reverse strict partition refinement `fun μ ν ↦ ν.StrictRefines μ` is well-founded on
`Nat.Partition n`. -/
theorem wellFounded_strictRefines_rev (n : ℕ) :
    WellFounded (fun μ ν : Nat.Partition n ↦ ν.StrictRefines μ) :=
  Subrelation.wf (r := InvImage (· < ·) fun μ : Nat.Partition n ↦ μ.parts.card)
    (fun {_ _} h ↦ card_parts_lt_of_strictRefines h) (InvImage.wf _ Nat.lt_wfRel.wf)

/-- Non-vacuity witness on `Nat.Partition 4`: there exist partitions `μ, ν` of `4` with
`μ.StrictRefines ν` (such as `(2, 1, 1)` strictly refining `(2, 2)`), as well as incomparable
partitions of `4` (such as `(2, 2)` and `(3, 1)`). -/
theorem exists_strictRefines_and_incomparable_four :
    (∃ μ ν : Nat.Partition 4, μ.StrictRefines ν) ∧
      (∃ μ ν : Nat.Partition 4, ¬ μ.Refines ν ∧ ¬ ν.Refines μ) := by
  let c₁ : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩
  let c₂ : Composition 4 := ⟨[2, 2], by decide, by decide⟩
  let c₃ : Composition 4 := ⟨[1, 3], by decide, by decide⟩
  refine ⟨⟨ofComposition 4 c₁, ofComposition 4 c₂, ?_⟩,
    ⟨ofComposition 4 c₂, ofComposition 4 c₃, ?_, ?_⟩⟩
  · refine ⟨⟨c₁, c₂, rfl, rfl, by decide⟩, fun heq ↦ ?_⟩
    have hcard := congrArg (fun p ↦ p.parts.card) heq
    simp [ofComposition_parts, c₁, c₂] at hcard
  · intro h₂₃
    have heq := eq_of_refines_of_card_parts_eq h₂₃ (by simp [ofComposition_parts, c₂, c₃])
    have hcnt := congrArg (fun p ↦ p.parts.count 2) heq
    simp [ofComposition_parts, c₂, c₃] at hcnt
  · intro h₃₂
    have heq := eq_of_refines_of_card_parts_eq h₃₂ (by simp [ofComposition_parts, c₂, c₃])
    have hcnt := congrArg (fun p ↦ p.parts.count 2) heq
    simp [ofComposition_parts, c₂, c₃] at hcnt

end Nat.Partition
