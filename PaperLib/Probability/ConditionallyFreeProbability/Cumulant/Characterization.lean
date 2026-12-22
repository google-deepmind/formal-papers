module

public import PaperLib.Probability.ConditionallyFreeProbability.Cumulant.Product
public import PaperLib.Probability.ConditionallyFreeProbability.Independence

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Probability.FreeProbability.Cumulant.Free
import TauCeti.Probability.FreeProbability.Cumulant.Multilinear

/-!
# Mixed-Cumulant Characterization and Additivity of Conditionally Free Cumulants

Following Bożejko, Leinert, and Speicher (1996, Theorem 3.1 and Proposition 3.2), this module
characterizes conditional freeness of a family of unital subalgebras `B : ι → Subalgebra R A` with
respect to normalized linear functionals `(φ, ψ)` (`φ 1 = 1`, `ψ 1 = 1`) by the simultaneous
vanishing of all mixed Voiculescu `ψ`-free cumulants and all mixed `(φ, ψ)`-conditionally free
cumulants (`ProbabilityTheory.isConditionallyFree_iff_cFreeCumulant_eq_zero`), extends this
criterion to generating sets
(`ProbabilityTheory.isConditionallyFree_adjoin_iff_cFreeCumulant_eq_zero`) and elements
(`ProbabilityTheory.isConditionallyFreeElements_iff_cFreeCumulant_eq_zero`), and
deduces the additivity of conditionally free cumulants on conditionally free families
(`ProbabilityTheory.IsConditionallyFree.cFreeCumulant_sum`,
`ProbabilityTheory.IsConditionallyFree.cFreeCumulant_add`,
`ProbabilityTheory.IsConditionallyFreeElements.cFreeCumulant_sum`,
`ProbabilityTheory.IsConditionallyFreeElements.cFreeCumulant_add`).

## Main declarations

- `ProbabilityTheory.IsConditionallyFree.cFreeCumulant_eq_zero`: vanishing of mixed conditionally
  free cumulants along any finite index set `s` for conditionally free subalgebras.
- `ProbabilityTheory.isConditionallyFree_of_cFreeCumulant_eq_zero`: sufficiency of vanishing mixed
  `ψ`-free and `(φ, ψ)`-conditionally free cumulants (with no normalization assumption).
- `ProbabilityTheory.isConditionallyFree_iff_cFreeCumulant_eq_zero`: full equivalence between
  conditional freeness and vanishing of mixed cumulants for normalized `(φ, ψ)`.
- `ProbabilityTheory.isConditionallyFree_adjoin_of_cFreeCumulant_eq_zero`,
  `ProbabilityTheory.isConditionallyFree_adjoin_iff_cFreeCumulant_eq_zero`: generator test for
  conditional freeness of `Algebra.adjoin R (G i)`.
- `ProbabilityTheory.isConditionallyFreeElements_iff_cFreeCumulant_eq_zero`: mixed-cumulant
  characterization for families of elements.
- `ProbabilityTheory.IsConditionallyFree.cFreeCumulant_sum`,
  `ProbabilityTheory.IsConditionallyFree.cFreeCumulant_add`,
  `ProbabilityTheory.IsConditionallyFreeElements.cFreeCumulant_sum`,
  `ProbabilityTheory.IsConditionallyFreeElements.cFreeCumulant_add`: additivity of conditionally
  free cumulants on conditionally free subalgebras and elements.
-/

public section

namespace ProbabilityTheory

open Finset Function TauCeti

section MixedCumulants

variable {R A ι α : Type*} [CommRing R] [Semiring A] [Algebra R A] [LinearOrder α]
  {φ ψ : A →ₗ[R] R} {B : ι → Subalgebra R A} {s : Finset α} {ℓ : α → ι}

private lemma exists_adjacent_or_inner_singleton {π : NoncrossingPartition s} (hπ : π ≠ ⊥) :
    (∃ X ∈ π.val.parts, ∃ u ∈ X, ∃ v ∈ X, u < v ∧ ∀ z ∈ s, z ≤ u ∨ v ≤ z) ∨
      ∃ r ∈ s, {r} ∈ π.val.innerBlocks := by
  classical
  have hne_flt : {X ∈ π.val.parts | 1 < #X}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hπ (Subtype.ext ((Finpartition.eq_bot_iff_forall_card_eq_one.2 fun X hX ↦ ?_).trans
      NoncrossingPartition.coe_bot.symm))
    have hle : #X ≤ 1 := not_lt.1 fun hlt ↦ notMem_empty X (h ▸ mem_filter.2 ⟨hX, hlt⟩)
    have hpos : 0 < #X := card_pos.2 (π.val.nonempty_of_mem_parts hX)
    omega
  obtain ⟨X, hXflt, hmin⟩ := {X ∈ π.val.parts | 1 < #X}.exists_min_image
    (fun X ↦ #{z ∈ s | ∃ x ∈ X, ∃ y ∈ X, x < z ∧ z < y}) hne_flt
  obtain ⟨hXp, hX1⟩ := mem_filter.1 hXflt
  have hXne : X.Nonempty := π.val.nonempty_of_mem_parts hXp
  set p := X.min' hXne
  have hpX : p ∈ X := X.min'_mem hXne
  have herase : (X.erase p).Nonempty := card_pos.1 (by rw [card_erase_of_mem hpX]; omega)
  set q := (X.erase p).min' herase
  obtain ⟨hqp_ne, hqX⟩ := mem_erase.1 ((X.erase p).min'_mem herase)
  have hpq : p < q := lt_of_le_of_ne (X.min'_le q hqX) hqp_ne.symm
  by_cases hadj : ∀ z ∈ s, z ≤ p ∨ q ≤ z
  · exact Or.inl ⟨X, hXp, p, hpX, q, hqX, hpq, hadj⟩
  push Not at hadj
  obtain ⟨r, hrs, hpr, hrq⟩ := hadj
  have hrX : r ∉ X := fun hr ↦ hrq.not_ge ((X.erase p).min'_le r (mem_erase.2 ⟨hpr.ne', hr⟩))
  set C := π.val.part r
  have hCp : C ∈ π.val.parts := π.val.part_mem.2 hrs
  have hrC : r ∈ C := π.val.mem_part hrs
  have hCX : X ≠ C := fun h ↦ hrX (h ▸ hrC)
  have hnot_qr : ¬ π.val.SameBlock q r := fun h ↦ by
    obtain ⟨E, hE, hqE, hrE⟩ := (π.val.sameBlock_iff q r).1 h
    exact hCX ((π.val.eq_of_mem_parts hXp hE hqX hqE).trans (π.val.eq_of_mem_parts hE hCp hrE hrC))
  have hCinn : π.val.IsInnerBlock C := (π.val.isInnerBlock_iff C).2
    ⟨hCp, r, hrC, p, π.val.le hXp hpX, q, π.val.le hXp hqX, hpr, hrq,
      (π.val.sameBlock_iff p q).2 ⟨X, hXp, hpX, hqX⟩, hnot_qr⟩
  have hfor : ∀ w ∈ C, p < w ∧ w < q := fun w hwC ↦ by
    have hws : w ∈ s := π.val.le hCp hwC
    have hwr : π.val.part w = π.val.part r := π.val.part_eq_of_mem hCp hwC
    have hpx : π.val.part p = π.val.part q :=
      (π.val.part_eq_of_mem hXp hpX).trans (π.val.part_eq_of_mem hXp hqX).symm
    have hzp : π.val.part r ≠ π.val.part p := fun h ↦ hrX (π.val.part_eq_of_mem hXp hpX ▸ h ▸ hrC)
    refine ⟨lt_of_not_ge fun hwp ↦ ?_, lt_of_not_ge fun hqw ↦ ?_⟩
    · rcases hwp.eq_or_lt with rfl | hlt
      · exact hzp hwr.symm
      · exact hzp (hwr.symm.trans (π.property.part_eq_part hws
          (π.val.le hXp hpX) hwr hpx hlt hpr hrq))
    · rcases hqw.eq_or_lt with rfl | hlt
      · exact hzp (hwr.symm.trans hpx.symm)
      · exact hzp (π.property.part_eq_part (π.val.le hXp hpX) hrs hpx hwr.symm hpr hrq hlt).symm
  have hC1 : #C = 1 := by
    by_contra hne1
    have hpos : 0 < #C := card_pos.2 ⟨r, hrC⟩
    refine (hmin C (mem_filter.2 ⟨hCp, by omega⟩)).not_gt (card_lt_card ?_)
    refine (ssubset_iff_of_subset fun w hw ↦ ?_).2 ⟨C.min' ⟨r, hrC⟩, ?_, ?_⟩
    · obtain ⟨hws, x, hx, y, hy, hxw, hwy⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hws, p, hpX, q, hqX, (hfor x hx).1.trans hxw, hwy.trans (hfor y hy).2⟩
    · have hm := C.min'_mem ⟨r, hrC⟩
      exact mem_filter.2 ⟨π.val.le hCp hm, p, hpX, q, hqX, hfor _ hm⟩
    · simp only [mem_filter, not_and, not_exists]
      exact fun _ u hu _ _ hum _ ↦ (hum.not_ge (C.min'_le u hu)).elim
  obtain ⟨z, hz⟩ := card_eq_one.1 hC1
  obtain rfl : z = r := (mem_singleton.1 (hz ▸ hrC)).symm
  exact Or.inr ⟨z, hrs, (π.val.mem_innerBlocks_iff {z}).2 (hz ▸ hCinn)⟩

private lemma partitionCFreeCumulant_eq_zero_of_mixed {b : α → A}
    (hsub : ∀ t ⊂ s, ∀ x ∈ t, ∀ y ∈ t, ℓ x ≠ ℓ y → cFreeCumulant φ ψ b t = 0)
    (hψsub : ∀ t ⊆ s, ∀ x ∈ t, ∀ y ∈ t, ℓ x ≠ ℓ y → freeCumulant ψ b t = 0)
    {π : NoncrossingPartition s} (hπ : π ≠ ⊤) {X : Finset α} (hX : X ∈ π.val.parts)
    {u v : α} (hu : u ∈ X) (hv : v ∈ X) (huv : ℓ u ≠ ℓ v) :
    partitionCFreeCumulant φ ψ b π.val = 0 := by
  rw [partitionCFreeCumulant_eq_prod_parts]
  refine prod_eq_zero hX ?_
  split_ifs
  · refine hsub X (ssubset_of_subset_of_ne (π.val.le hX) fun hXs ↦ hπ ?_) u hu v hv huv
    exact Subtype.ext ((Finpartition.eq_top_of_mem_parts (hXs ▸ hX)).trans
      NoncrossingPartition.coe_top.symm)
  · exact hψsub X (π.val.le hX) u hu v hv huv

private lemma cFreeCumulant_fiberProd_collapse_eq {a : α → A}
    (hsub : ∀ t ⊂ s, ∀ x ∈ t, ∀ y ∈ t, ℓ x ≠ ℓ y → cFreeCumulant φ ψ a t = 0)
    (hψsub : ∀ t ⊆ s, ∀ x ∈ t, ∀ y ∈ t, ℓ x ≠ ℓ y → freeCumulant ψ a t = 0)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : ℓ x ≠ ℓ y)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j)
    (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) (hℓ : ℓ i = ℓ j) :
    cFreeCumulant φ ψ (fiberProd a s fun z ↦ if z = j then i else z)
      (s.image fun z ↦ if z = j then i else z) = cFreeCumulant φ ψ a s := by
  obtain ⟨hf, hfeq, -⟩ := Finset.collapse_adjacent_spec hi hj hij hadj
  rw [cFreeCumulant_fiberProd φ ψ a hf, sum_eq_single_of_mem ⊤ (by simp) ?_,
    NoncrossingPartition.coe_top, partitionCFreeCumulant_top]
  intro π hπ hπtop
  obtain ⟨z, hz, hzi⟩ : ∃ z ∈ s, ℓ z ≠ ℓ i := by
    by_contra! hall; exact hxy ((hall x hx).trans (hall y hy).symm)
  have hunion := (NoncrossingPartition.eq_top_or_part_union_eq_of_sup_comap_bot_eq_top hf
    (fun _ _ ↦ hfeq) (mem_filter.1 hπ).2).resolve_left hπtop
  rcases mem_union.1 (hunion ▸ hz) with hz' | hz'
  · exact partitionCFreeCumulant_eq_zero_of_mixed hsub hψsub hπtop (π.val.part_mem.2 hi) hz'
      (π.val.mem_part hi) hzi
  · exact partitionCFreeCumulant_eq_zero_of_mixed hsub hψsub hπtop (π.val.part_mem.2 hj) hz'
      (π.val.mem_part hj) (hℓ ▸ hzi)

/-- *Vanishing of mixed conditionally free cumulants*: if `B : ι → Subalgebra R A` is conditionally
free with respect to normalized functionals `(φ, ψ)` (`φ 1 = 1`, `ψ 1 = 1`), then every mixed
conditionally free cumulant `cFreeCumulant φ ψ a s` vanishes. -/
theorem IsConditionallyFree.cFreeCumulant_eq_zero (h : IsConditionallyFree φ ψ B)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {a : α → A} (ha : ∀ x ∈ s, a x ∈ B (ℓ x))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : ℓ x ≠ ℓ y) :
    cFreeCumulant φ ψ a s = 0 := by
  induction hn : #s using Nat.strong_induction_on generalizing s a x y with | _ n ih =>
  by_cases hA : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ (∀ z ∈ s, z ≤ i ∨ j ≤ z) ∧ ℓ i = ℓ j
  · obtain ⟨i, hi, j, hj, hij, hadj, hℓ⟩ := hA
    obtain ⟨-, -, hcard⟩ := Finset.collapse_adjacent_spec hi hj hij hadj
    set f : α → α := fun z ↦ if z = j then i else z
    have hfℓ : ∀ z, ℓ (f z) = ℓ z := fun z ↦ by by_cases hz : z = j <;> simp [f, hz, hℓ]
    have hmem : ∀ z ∈ s.image f, fiberProd a s f z ∈ B (ℓ z) := fun z _ ↦ by
      refine fiberProd_def a s f z ▸ Subalgebra.list_prod_mem _ ?_
      refine List.forall_mem_map.2 fun w hw ↦ ?_
      obtain ⟨hws, rfl⟩ := mem_filter.1 ((mem_sort _).1 hw)
      exact hfℓ w ▸ ha w hws
    rw [← cFreeCumulant_fiberProd_collapse_eq
      (fun t ht u hu v hv huv ↦ ih #t (hn ▸ card_lt_card ht)
        (fun z hz ↦ ha z (ht.subset hz)) hu hv huv rfl)
      (fun t ht u hu v hv huv ↦ h.isFreelyIndependent.freeCumulant_eq_zero hψ1
        (fun z hz ↦ ha z (ht hz)) hu hv huv)
      hx hy hxy hi hj hij hadj hℓ]
    exact ih _ (hn ▸ hcard) hmem (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      (by rwa [hfℓ, hfℓ]) rfl
  · push Not at hA
    have hs1 : 1 < #s := one_lt_card.2 ⟨x, hx, y, hy, ne_of_apply_ne ℓ hxy⟩
    have hs : s.Nonempty := ⟨x, hx⟩
    set b : α → A := fun z ↦ a z + algebraMap R A (-ψ (a z))
    have hbc : ∀ z, ψ (b z) = 0 := fun z ↦ by simp [b, Algebra.algebraMap_eq_smul_one, hψ1]
    have hbB : ∀ z ∈ s, b z ∈ B (ℓ z) := fun z hz ↦
      add_mem (ha z hz) (Subalgebra.algebraMap_mem _ _)
    rw [← cFreeCumulant_add_algebraMap φ ψ a hφ1 hψ1 (fun z ↦ -ψ (a z)) hs1]
    have halt : (s.sort.map ℓ).IsChain (· ≠ ·) := isChain_map_sort_iff.2 hA
    have hmom : φ (s.sort.map b).prod = ∏ z ∈ s, φ (b z) := by
      have hw : φ ((s.sort.map fun z ↦ (ℓ z, b z)).map Prod.snd).prod =
          ((s.sort.map fun z ↦ (ℓ z, b z)).map fun p ↦ φ p.2).prod :=
        h.apply_prod_eq_prod
          (List.ne_nil_of_mem (List.mem_map_of_mem ((mem_sort _).2 hx)))
          (by rwa [List.map_map])
          (by simpa using fun z hz ↦ hbB z hz)
          (by simp [hbc])
      simp only [List.map_map, Function.comp_def] at hw
      refine hw.trans ?_
      rw [← Multiset.prod_coe, ← Multiset.map_coe, s.sort_eq]; rfl
    have hexp := apply_prod_eq_sum_partitionCFreeCumulant φ ψ b hs
    have hbt : (⊥ : NoncrossingPartition s) ≠ ⊤ :=
      NoncrossingPartition.bot_ne_top_of_one_lt_card hs1
    rw [hmom, ← sum_erase_add _ _ (mem_univ (⊤ : NoncrossingPartition s)),
      ← sum_erase_add _ _ (mem_erase.2 ⟨hbt, mem_univ ⊥⟩),
      NoncrossingPartition.coe_top, partitionCFreeCumulant_top,
      NoncrossingPartition.coe_bot, partitionCFreeCumulant_bot] at hexp
    have hrest : (∑ π ∈ ((univ : Finset (NoncrossingPartition s)).erase ⊤).erase ⊥,
        partitionCFreeCumulant φ ψ b π.val) = 0 :=
      sum_eq_zero fun π hπ ↦ by
        obtain ⟨hπbot, hπtop, _⟩ := by simpa only [mem_erase, mem_univ] using hπ
        rcases exists_adjacent_or_inner_singleton hπbot with
          ⟨X, hX, u, hu, v, hv, huv, hadj⟩ | ⟨r, _, hrinn⟩
        · exact partitionCFreeCumulant_eq_zero_of_mixed
            (fun t ht u' hu' v' hv' huv' ↦ ih #t (hn ▸ card_lt_card ht)
              (fun z hz ↦ hbB z (ht.subset hz)) hu' hv' huv' rfl)
            (fun t ht u' hu' v' hv' huv' ↦ h.isFreelyIndependent.freeCumulant_eq_zero hψ1
              (fun z hz ↦ hbB z (ht hz)) hu' hv' huv')
            hπtop hX hu hv (hA u (π.val.le hX hu) v (π.val.le hX hv) huv hadj)
        · rw [partitionCFreeCumulant_def,
            prod_eq_zero hrinn (by rw [freeCumulant_singleton]; exact hbc r), mul_zero]
    rw [hrest, zero_add] at hexp
    exact add_eq_left.1 hexp.symm

/-- *Sufficiency of vanishing mixed cumulants*: if all mixed `ψ`-free cumulants and all mixed
`(φ, ψ)`-conditionally free cumulants vanish on `Fin n` words from `B`, then `B` is conditionally
free with respect to `(φ, ψ)` (without any normalization hypothesis). -/
theorem isConditionallyFree_of_cFreeCumulant_eq_zero
    (hψ : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      freeCumulant ψ a univ = 0)
    (hφ : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      cFreeCumulant φ ψ a univ = 0) :
    IsConditionallyFree φ ψ B := by
  refine isConditionallyFree_iff.2 ⟨isFreelyIndependent_of_freeCumulant_eq_zero hψ,
    fun w hne halt hw hc ↦ ?_⟩
  set a : Fin w.length → A := fun k ↦ w[(k : ℕ)].2
  set ℓ : Fin w.length → ι := fun k ↦ w[(k : ℕ)].1
  have hlen : w.length ≠ 0 := by simpa using hne
  have halt' : ((univ : Finset (Fin w.length)).sort.map ℓ).IsChain (· ≠ ·) := by
    rwa [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_getElem_eq_map]
  rw [← List.ofFn_getElem_eq_map, apply_prod_ofFn_eq_sum_partitionCFreeCumulant φ ψ hlen,
    sum_eq_single_of_mem ⊥ (mem_univ _) fun π _ hπbot ↦ ?_,
    NoncrossingPartition.coe_bot, partitionCFreeCumulant_bot]
  · rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem_eq_map w fun x ↦ φ x.2)
  · rcases exists_adjacent_or_inner_singleton hπbot with
      ⟨X, hX, u, hu, v, hv, huv, hadj⟩ | ⟨r, _, hrinn⟩
    · rw [partitionCFreeCumulant_eq_prod_parts]
      refine prod_eq_zero hX ?_
      set e := X.orderEmbOfFin rfl
      obtain ⟨k, hk⟩ : u ∈ Set.range e := by rwa [range_orderEmbOfFin]
      obtain ⟨k', hk'⟩ : v ∈ Set.range e := by rwa [range_orderEmbOfFin]
      have hneℓ : (ℓ ∘ e) k ≠ (ℓ ∘ e) k' := by
        simp only [comp_apply, hk, hk']
        exact isChain_map_sort_iff.1 halt' u (mem_univ u) v (mem_univ v) huv hadj
      split_ifs
      · rw [cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin]
        exact hφ _ (a ∘ e) (ℓ ∘ e) (fun q ↦ hw _ (List.getElem_mem _)) k k' hneℓ
      · rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin]
        exact hψ _ (a ∘ e) (ℓ ∘ e) (fun q ↦ hw _ (List.getElem_mem _)) k k' hneℓ
    · rw [partitionCFreeCumulant_def, prod_eq_zero hrinn
        (by rw [freeCumulant_singleton]; exact hc _ (List.getElem_mem _)), mul_zero]

/-- *Characterization of conditional freeness by vanishing of mixed cumulants*: for normalized
linear functionals `φ, ψ` (`φ 1 = 1`, `ψ 1 = 1`), `B` is conditionally free with respect to
`(φ, ψ)` if and only if all mixed `ψ`-free cumulants and all mixed `(φ, ψ)`-conditionally free
cumulants vanish. -/
theorem isConditionallyFree_iff_cFreeCumulant_eq_zero (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) :
    IsConditionallyFree φ ψ B ↔
      (∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        freeCumulant ψ a univ = 0) ∧
      (∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        cFreeCumulant φ ψ a univ = 0) :=
  ⟨fun h ↦ ⟨fun _ _ _ ha k k' hk ↦ h.isFreelyIndependent.freeCumulant_eq_zero hψ1
      (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk,
    fun _ _ _ ha k k' hk ↦ h.cFreeCumulant_eq_zero hφ1 hψ1
      (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk⟩,
    fun ⟨hψ, hφ⟩ ↦ isConditionallyFree_of_cFreeCumulant_eq_zero hψ hφ⟩

section Generated

variable {G : ι → Set A}

private lemma cFreeCumulant_ite_eq_cFreeCumulant_fiberProd {n : ℕ} (a : Fin (n + 1) → A)
    (p : Fin n) :
    cFreeCumulant φ ψ (fun q ↦ if q = p then a p.castSucc * a p.succ else a (p.succ.succAbove q))
        univ =
      cFreeCumulant φ ψ (fiberProd a univ fun z ↦ if z = p.succ then p.castSucc else z)
        (univ.image fun z ↦ if z = p.succ then p.castSucc else z) := by
  set e : Fin n → Fin (n + 1) := p.succ.succAbove
  have hep : e p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ p.castSucc_lt_succ
  have hfib (q : Fin n) :
      fiberProd a univ (fun z ↦ if z = p.succ then p.castSucc else z) (e q) =
        if q = p then a p.castSucc * a p.succ else a (e q) := by
    rw [fiberProd_def]
    by_cases hq : q = p
    · subst hq
      have hflt : {z ∈ (univ : Finset (Fin (n + 1))) |
          (if z = q.succ then q.castSucc else z) = e q} = {q.castSucc, q.succ} := by
        ext z; by_cases hz : z = q.succ <;> simp [hz, hep]
      rw [hflt, sort_pair _ q.castSucc_lt_succ.le q.castSucc_lt_succ.ne]; simp
    · have hflt : {z ∈ (univ : Finset (Fin (n + 1))) |
          (if z = p.succ then p.castSucc else z) = e q} = {e q} := by
        ext z; by_cases hz : z = p.succ
        · simp only [hz, ite_true, mem_filter, mem_univ, true_and, mem_singleton, ← hep]
          exact ⟨fun h ↦ absurd (Fin.succAbove_right_injective h).symm hq,
            fun h ↦ absurd h.symm (Fin.succAbove_ne _ _)⟩
        · simp [hz]
      rw [hflt, sort_singleton]; simp [hq]
  have himg : univ.image (fun z ↦ if z = p.succ then p.castSucc else z) = univ.image e := by
    ext y; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ ↦ by
        rw [← hz, ← Set.mem_range, Fin.range_succAbove]
        by_cases hzs : z = p.succ <;> simp [hzs, p.castSucc_lt_succ.ne],
      fun ⟨q, hq⟩ ↦ ⟨e q, hq ▸ ite_eq_right_iff.2 fun h ↦ absurd h (Fin.succAbove_ne p.succ q)⟩⟩
  rw [himg, ← cFreeCumulant_comp_of_strictMonoOn φ ψ ((Fin.strictMono_succAbove _).strictMonoOn _)]
  exact congrArg (cFreeCumulant φ ψ · univ) (funext fun q ↦ (hfib q).symm)

private lemma exists_split_letter {n : ℕ} {L : Fin n → List A} {ℓ : Fin n → ι}
    (hL : ∀ k, L k ≠ []) (hG : ∀ k, ∀ g ∈ L k, g ∈ G (ℓ k)) {p : Fin n} {g : A} {r : List A}
    (hgr : L p = g :: r) (hr : r ≠ []) :
    ∃ (L' : Fin (n + 1) → List A) (ℓ' : Fin (n + 1) → ι), (∀ z, L' z ≠ []) ∧
      (∀ z, ∀ x ∈ L' z, x ∈ G (ℓ' z)) ∧ ∑ z, ((L' z).length - 1) < ∑ k, ((L k).length - 1) ∧
      (∀ q, ℓ' (p.succ.succAbove q) = ℓ q) ∧ ℓ' p.succ = ℓ p ∧
      (fun q ↦ (L q).prod) = fun q ↦ if q = p then (L' p.castSucc).prod * (L' p.succ).prod
        else (L' (p.succ.succAbove q)).prod := by
  set L' : Fin (n + 1) → List A := Fin.insertNth p.succ r (update L p [g])
  set ℓ' : Fin (n + 1) → ι := Fin.insertNth p.succ (ℓ p) ℓ
  have hL'e (q : Fin n) : L' (p.succ.succAbove q) = update L p [g] q :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have hℓ'e (q : Fin n) : ℓ' (p.succ.succAbove q) = ℓ q := Fin.insertNth_apply_succAbove _ _ _ _
  have hL'p : L' p.succ = r := Fin.insertNth_apply_same _ _ _
  have hℓ'p : ℓ' p.succ = ℓ p := Fin.insertNth_apply_same _ _ _
  have hep : p.succ.succAbove p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ p.castSucc_lt_succ
  refine ⟨L', ℓ', (Fin.forall_iff_succAbove p.succ).2 ⟨hL'p ▸ hr, fun q ↦ ?_⟩,
    (Fin.forall_iff_succAbove p.succ).2 ⟨fun x hx ↦ ?_, fun q x hx ↦ ?_⟩, ?_, hℓ'e, hℓ'p, ?_⟩
  · rw [hL'e]; by_cases hq : q = p <;> [simp [hq]; simpa [hq] using hL q]
  · exact hℓ'p ▸ hG p x (by rw [hgr]; exact List.mem_cons_of_mem g (hL'p ▸ hx))
  · rw [hL'e] at hx; rw [hℓ'e]
    by_cases hq : q = p
    · subst hq; exact hG q x (by simp_all)
    · exact hG q x (by simpa [hq] using hx)
  · have hupd : ∑ q, ((update L p [g] q).length - 1) = 0 + ∑ q ∈ univ \ {p}, ((L q).length - 1) :=
      (sum_congr rfl fun q _ ↦ apply_update (fun _ (l : List A) ↦ l.length - 1) L p [g] q).trans
        (sum_update_of_mem (mem_univ p) _ _)
    have hsum := sum_update_of_mem (mem_univ p) (fun q ↦ (L q).length - 1) ((L p).length - 1)
    rw [update_eq_self] at hsum
    rw [Fin.sum_univ_succAbove _ p.succ, hL'p]
    simp only [hL'e, hupd, hsum, hgr, List.length_cons]
    have := List.length_pos_of_ne_nil hr; omega
  · funext q; by_cases hq : q = p
    · rw [ite_eq_left hq, hq, ← hep, hL'e, hL'p, update_self, hgr]; simp
    · simp [hL'e, hq]

private lemma cFreeCumulant_list_prod_eq_zero (hfree : IsFreelyIndependent ψ fun i ↦
    Algebra.adjoin R (G i)) (hψ1 : ψ 1 = 1)
    (hφ : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      cFreeCumulant φ ψ a univ = 0)
    (m : ℕ) : ∀ (n : ℕ) (L : Fin n → List A) (ℓ : Fin n → ι), ∑ k, ((L k).length - 1) = m →
      (∀ k, L k ≠ []) → (∀ k, ∀ g ∈ L k, g ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        cFreeCumulant φ ψ (fun k ↦ (L k).prod) univ = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro n L ℓ hm hL hG k k' hkk'
  by_cases hlen : ∀ q, (L q).length = 1
  · refine hφ n _ ℓ (fun q ↦ ?_) k k' hkk'
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.1 (hlen q)
    simpa [hg] using hG q g (by simp [hg])
  push Not at hlen
  obtain ⟨p, hp⟩ := hlen
  obtain ⟨g, r, hgr⟩ := List.exists_cons_of_ne_nil (hL p)
  have hr : r ≠ [] := by rintro rfl; simp [hgr] at hp
  obtain ⟨L', ℓ', hL', hG', hm', hℓ'e, hℓ'p, hgroup⟩ := exists_split_letter hL hG hgr hr
  set e : Fin n → Fin (n + 1) := p.succ.succAbove
  set a' : Fin (n + 1) → A := fun z ↦ (L' z).prod
  have hep : e p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ p.castSucc_lt_succ
  have ha'mem : ∀ z, a' z ∈ Algebra.adjoin R (G (ℓ' z)) := fun z ↦
    Subalgebra.list_prod_mem _ fun x hx ↦ Algebra.subset_adjoin (hG' z x hx)
  have hsub : ∀ t : Finset (Fin (n + 1)), ∀ x ∈ t, ∀ y ∈ t, ℓ' x ≠ ℓ' y →
      cFreeCumulant φ ψ a' t = 0 := fun t x hx y hy hxy ↦ by
    set eV := t.orderEmbOfFin rfl
    obtain ⟨i, rfl⟩ : x ∈ Set.range eV := by rwa [range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ : y ∈ Set.range eV := by rwa [range_orderEmbOfFin]
    rw [cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin]
    refine ih _ (lt_of_le_of_lt ?_ (hm ▸ hm')) _ (L' ∘ eV) (ℓ' ∘ eV) rfl (fun _ ↦ hL' _)
      (fun _ ↦ hG' _) i j hxy
    exact (sum_image fun _ _ _ _ heq ↦ eV.injective heq).symm.trans_le
      (sum_le_sum_of_subset (f := fun z ↦ (L' z).length - 1) (subset_univ _))
  rw [hgroup, cFreeCumulant_ite_eq_cFreeCumulant_fiberProd a',
    cFreeCumulant_fiberProd_collapse_eq (fun t _ ↦ hsub t)
      (fun t _ u hu v hv huv ↦ hfree.freeCumulant_eq_zero hψ1 (fun z _ ↦ ha'mem z) hu hv huv)
      (mem_univ (e k)) (mem_univ (e k')) (by rwa [hℓ'e, hℓ'e]) (mem_univ _) (mem_univ _)
      p.castSucc_lt_succ
      (fun z _ ↦ by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
      (by rw [← hep, hℓ'e, hℓ'p])]
  exact hsub univ _ (mem_univ (e k)) _ (mem_univ (e k')) (by rwa [hℓ'e, hℓ'e])

/-- *Generator test for conditional freeness* (sufficiency): for normalized functionals `(φ, ψ)`,
if all mixed `ψ`-free cumulants and all mixed `(φ, ψ)`-conditionally free cumulants on the
generating sets `G i` vanish, then the generated unital subalgebras `Algebra.adjoin R (G i)` are
conditionally free. -/
theorem isConditionallyFree_adjoin_of_cFreeCumulant_eq_zero (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1)
    (hψ : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      freeCumulant ψ a univ = 0)
    (hφ : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      cFreeCumulant φ ψ a univ = 0) :
    IsConditionallyFree φ ψ fun i ↦ Algebra.adjoin R (G i) := by
  classical
  have hfree := isFreelyIndependent_adjoin_of_freeCumulant_eq_zero hψ1 hψ
  refine isConditionallyFree_of_cFreeCumulant_eq_zero
    ((isFreelyIndependent_iff_freeCumulant_eq_zero hψ1).1 hfree) fun n a ℓ ha k k' hkk' ↦ ?_
  suffices H : ∀ T : Finset (Fin n), ∀ b : Fin n → A, (∀ q, b q ∈ Algebra.adjoin R (G (ℓ q))) →
      (∀ q ∉ T, b q ∈ Submonoid.closure (G (ℓ q))) → cFreeCumulant φ ψ b univ = 0 from
    H univ a ha fun q hq ↦ absurd (mem_univ q) hq
  intro T; induction T using Finset.induction_on with
  | empty =>
    intro b _ hb
    by_cases h1 : ∃ q, b q = 1
    · obtain ⟨q, hq⟩ := h1
      exact cFreeCumulant_eq_zero_of_apply_eq_one φ ψ b hφ1 hψ1 hq (mem_univ q)
        (one_lt_card.2 ⟨k, mem_univ k, k', mem_univ k', ne_of_apply_ne ℓ hkk'⟩)
    push Not at h1
    choose L hL hprod using fun q ↦ Submonoid.exists_list_of_mem_closure (hb q (notMem_empty q))
    obtain rfl : b = fun q ↦ (L q).prod := funext fun q ↦ (hprod q).symm
    exact cFreeCumulant_list_prod_eq_zero hfree hψ1 hφ _ n L ℓ rfl
      (fun q hq ↦ h1 q (by simp [hq])) hL k k' hkk'
  | insert q T hqT ih =>
    intro b hb hbT
    have hq : b q ∈ Submodule.span R (Submonoid.closure (G (ℓ q)) : Set A) := by
      rw [← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule]; exact hb q
    suffices key : ∀ x ∈ Submodule.span R (Submonoid.closure (G (ℓ q)) : Set A),
        cFreeCumulant φ ψ (update b q x) univ = 0 by simpa using key _ hq
    intro x hx; induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ih _ (fun z ↦ ?_) fun z hz ↦ ?_
      · rcases eq_or_ne z q with rfl | hzq
        · simpa using Submonoid.closure_le.2 (Algebra.subset_adjoin (R := R)) hx
        · simpa [hzq] using hb z
      · rcases eq_or_ne z q with rfl | hzq
        · simpa using hx
        · simpa [hzq] using hbT z (by simp [hzq, hz])
    | zero => exact cFreeCumulant_update_zero φ ψ b (mem_univ q)
    | add x y _ _ hx hy => rw [cFreeCumulant_update_add φ ψ b (mem_univ q), hx, hy, add_zero]
    | smul c x _ hx => rw [cFreeCumulant_update_smul φ ψ b (mem_univ q), hx, mul_zero]

/-- *Generator test for conditional freeness*: for normalized functionals `(φ, ψ)`, the unital
subalgebras generated by `G i` are conditionally free if and only if all mixed `ψ`-free cumulants
and all mixed `(φ, ψ)`-conditionally free cumulants on the generators vanish. -/
theorem isConditionallyFree_adjoin_iff_cFreeCumulant_eq_zero (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) :
    (IsConditionallyFree φ ψ fun i ↦ Algebra.adjoin R (G i)) ↔
      (∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        freeCumulant ψ a univ = 0) ∧
      (∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ G (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        cFreeCumulant φ ψ a univ = 0) :=
  ⟨fun h ↦ ⟨fun n a ℓ ha ↦ (isConditionallyFree_iff_cFreeCumulant_eq_zero hφ1 hψ1).1 h |>.1 n a ℓ
      fun k ↦ Algebra.subset_adjoin (ha k),
    fun n a ℓ ha ↦ (isConditionallyFree_iff_cFreeCumulant_eq_zero hφ1 hψ1).1 h |>.2 n a ℓ
      fun k ↦ Algebra.subset_adjoin (ha k)⟩,
    fun ⟨hψ, hφ⟩ ↦ isConditionallyFree_adjoin_of_cFreeCumulant_eq_zero hφ1 hψ1 hψ hφ⟩

/-- *Mixed-cumulant criterion for conditionally free elements*: for normalized functionals `(φ, ψ)`,
elements `c : ι → A` are conditionally free if and only if all mixed `ψ`-free cumulants and all
mixed `(φ, ψ)`-conditionally free cumulants of `c` vanish. -/
theorem isConditionallyFreeElements_iff_cFreeCumulant_eq_zero (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1)
    {c : ι → A} :
    IsConditionallyFreeElements φ ψ c ↔
      (∀ (n : ℕ) (w : Fin n → ι), ∀ k k', w k ≠ w k' → freeCumulant ψ (c ∘ w) univ = 0) ∧
      (∀ (n : ℕ) (w : Fin n → ι), ∀ k k', w k ≠ w k' → cFreeCumulant φ ψ (c ∘ w) univ = 0) := by
  rw [isConditionallyFreeElements_iff, isConditionallyFree_adjoin_iff_cFreeCumulant_eq_zero hφ1 hψ1]
  refine ⟨fun ⟨hψ, hφ⟩ ↦ ⟨fun n w ↦ hψ n (c ∘ w) w fun _ ↦ rfl,
      fun n w ↦ hφ n (c ∘ w) w fun _ ↦ rfl⟩,
    fun ⟨hψ, hφ⟩ ↦ ⟨fun n a ℓ ha ↦ by obtain rfl : a = c ∘ ℓ := funext ha; exact hψ n ℓ,
      fun n a ℓ ha ↦ by obtain rfl : a = c ∘ ℓ := funext ha; exact hφ n ℓ⟩⟩

end Generated

/-- *Additivity of conditionally free cumulants on conditionally free subalgebras*: for normalized
functionals `(φ, ψ)` and a conditionally free family `B`, the cumulant of a finite sum of words
from `B` along nonempty `s` is the sum of their cumulants. -/
theorem IsConditionallyFree.cFreeCumulant_sum (h : IsConditionallyFree φ ψ B)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {T : Finset ι} {a : ι → α → A}
    (ha : ∀ k ∈ T, ∀ x ∈ s, a k x ∈ B k) (hs : s.Nonempty) :
    cFreeCumulant φ ψ (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, cFreeCumulant φ ψ (a k) s := by
  classical
  have : Nonempty (Fin #s) := ⟨⟨0, card_pos.2 hs⟩⟩
  simp_rw [cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin φ ψ _ s,
    ← cFreeCumulantMultilinear_apply, comp_def, MultilinearMap.map_sum_finset,
    cFreeCumulantMultilinear_apply]
  refine (sum_subset (s₁ := T.image (const (Fin #s))) (fun r hr ↦ ?_)
    fun r hr hr' ↦ ?_).symm.trans (sum_image fun _ _ _ _ hkl ↦ const_injective hkl)
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hr; exact Fintype.mem_piFinset.2 fun _ ↦ hk
  · have hr := Fintype.mem_piFinset.1 hr
    obtain ⟨x, y, hxy⟩ : ∃ x y, r x ≠ r y := by
      by_contra! hc
      exact hr' (mem_image.2 ⟨r ⟨0, card_pos.2 hs⟩, hr _, funext fun x ↦ hc _ x⟩)
    exact h.cFreeCumulant_eq_zero hφ1 hψ1 (ℓ := r)
      (fun x _ ↦ ha _ (hr x) _ (orderEmbOfFin_mem s rfl x)) (mem_univ x) (mem_univ y) hxy

/-- *Additivity of conditionally free cumulants on two conditionally free subalgebras*: if `a` has
letters in `B i` and `b` has letters in `B j` with `i ≠ j`, then
`cFreeCumulant φ ψ (a + b) s = cFreeCumulant φ ψ a s + cFreeCumulant φ ψ b s` for nonempty `s`. -/
theorem IsConditionallyFree.cFreeCumulant_add (h : IsConditionallyFree φ ψ B)
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {i j : ι} (hij : i ≠ j) {a b : α → A}
    (ha : ∀ x ∈ s, a x ∈ B i) (hb : ∀ x ∈ s, b x ∈ B j) (hs : s.Nonempty) :
    cFreeCumulant φ ψ (fun x ↦ a x + b x) s = cFreeCumulant φ ψ a s + cFreeCumulant φ ψ b s := by
  classical
  have hsum := h.cFreeCumulant_sum hφ1 hψ1 (T := {i, j}) (a := fun k ↦ if k = i then a else b)
    (by simpa [hij.symm] using ⟨ha, hb⟩) hs
  simpa [sum_pair hij, hij.symm] using hsum

/-- *Additivity of conditionally free cumulants on conditionally free elements*: for normalized
functionals `(φ, ψ)` and conditionally free elements `c : ι → A`, the cumulant of `∑ k ∈ T, c k`
along nonempty `s` is the sum of the individual cumulants. -/
theorem IsConditionallyFreeElements.cFreeCumulant_sum {c : ι → A}
    (h : IsConditionallyFreeElements φ ψ c) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) (T : Finset ι)
    (hs : s.Nonempty) :
    cFreeCumulant φ ψ (fun _ ↦ ∑ k ∈ T, c k) s = ∑ k ∈ T, cFreeCumulant φ ψ (fun _ ↦ c k) s :=
  (isConditionallyFreeElements_iff.1 h).cFreeCumulant_sum hφ1 hψ1
    (fun k _ _ _ ↦ Algebra.self_mem_adjoin_singleton R (c k)) hs

/-- *Additivity of conditionally free cumulants on two conditionally free elements*: for normalized
functionals `(φ, ψ)` and conditionally free elements `c i`, `c j` (`i ≠ j`),
`cFreeCumulant φ ψ (fun _ ↦ c i + c j) s =`
`cFreeCumulant φ ψ (fun _ ↦ c i) s + cFreeCumulant φ ψ (fun _ ↦ c j) s` for nonempty `s`. -/
theorem IsConditionallyFreeElements.cFreeCumulant_add {c : ι → A}
    (h : IsConditionallyFreeElements φ ψ c) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {i j : ι} (hij : i ≠ j)
    (hs : s.Nonempty) :
    cFreeCumulant φ ψ (fun _ ↦ c i + c j) s =
      cFreeCumulant φ ψ (fun _ ↦ c i) s + cFreeCumulant φ ψ (fun _ ↦ c j) s :=
  (isConditionallyFreeElements_iff.1 h).cFreeCumulant_add hφ1 hψ1 hij
    (fun _ _ ↦ Algebra.self_mem_adjoin_singleton R (c i))
    (fun _ _ ↦ Algebra.self_mem_adjoin_singleton R (c j)) hs

end MixedCumulants

end ProbabilityTheory
