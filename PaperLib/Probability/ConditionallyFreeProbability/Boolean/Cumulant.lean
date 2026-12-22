module

public import PaperLib.Order.Partition.Noncrossing
public import TauCeti.Probability.FreeProbability.Cumulant.Basic

import Mathlib.Tactic.Ring
import TauCeti.Probability.FreeProbability.Cumulant.Product

/-!
# Interval Partitions and Boolean Cumulants

This module enumerates interval partitions of a finite linearly ordered set and develops
interval-partition Boolean cumulants, their multiplicative partition extension, the first-element
recurrence, the Boolean moment–cumulant bijection, uniqueness of Boolean cumulants, and
order-preserving reindexing invariance.

## Main declarations

- `ProbabilityTheory.card_filter_isIntervalPartition`: enumeration
  $\#\{\pi \in \mathrm{Part}(s) \mid \pi \in \mathrm{Int}(s)\} = 2^{\#s - 1}$ for nonempty `s`.
- `ProbabilityTheory.booleanCumulant`: interval-partition Boolean cumulants $b_s^\varphi(a)$
  defined by explicit Möbius inversion over `Finpartition.IsIntervalPartition`.
- `ProbabilityTheory.partitionBooleanCumulant`: multiplicative extension $b_\pi^\varphi(a)$
  of Boolean cumulants over blocks of a partition.
- `ProbabilityTheory.booleanCumulant_eq_sub`: first-element recurrence for Boolean cumulants.
- `ProbabilityTheory.booleanCumulant_pair` and
  `ProbabilityTheory.booleanCumulant_const_of_card_eq_two`: second-order covariance and variance
  formulas.
- `ProbabilityTheory.apply_prod_eq_sum_prod_booleanCumulant`,
  `ProbabilityTheory.apply_prod_eq_sum_partitionBooleanCumulant`,
  `ProbabilityTheory.apply_prod_ofFn_eq_sum_prod_booleanCumulant`,
  `ProbabilityTheory.apply_pow_card_eq_sum_prod_booleanCumulant`, and
  `ProbabilityTheory.booleanCumulant_eq_of_forall_apply_prod_eq_sum_prod`: the Boolean
  moment–cumulant formula and uniqueness of Boolean cumulants.
- `ProbabilityTheory.booleanCumulant_comp_of_strictMonoOn` and
  `ProbabilityTheory.booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin`: invariance of Boolean
  cumulants under strictly monotone reindexing and reduction to `Fin #s`.
-/

public section

namespace ProbabilityTheory

open Finset Function TauCeti

section IntervalPartitions

variable {α : Type*} [LinearOrder α] {s t : Finset α}

private lemma isIntervalPartition_restrict {π : Finpartition s}
    (hπ : π.IsIntervalPartition) (hts : t ≤ s) :
    (π.restrict hts).IsIntervalPartition := by
  rw [Finpartition.isIntervalPartition_iff] at hπ ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  simp only [Finpartition.parts_restrict, mem_erase, mem_image] at hB
  obtain ⟨-, C, hC, rfl⟩ := hB
  rw [mem_inter] at haB hcB ⊢
  exact ⟨hπ C hC a (hts ha) b (hts hb) c (hts hc) hab hbc haB.1 hcB.1, hb⟩

private lemma isIntervalPartition_extend_min {m : α} {τ : Finpartition (s.erase m)}
    (hτ : τ.IsIntervalPartition) (hm : m ∈ s) (hmin : ∀ x ∈ s, m ≤ x) :
    (τ.extend (singleton_nonempty m).ne_empty (disjoint_singleton_right.2 (s.notMem_erase m))
      (by rw [union_singleton, insert_erase hm])).IsIntervalPartition := by
  rw [Finpartition.isIntervalPartition_iff] at hτ ⊢
  intro B hB a ha b hb c hc hab hbc haB hcB
  rw [Finpartition.extend_parts, mem_insert] at hB
  rcases hB with rfl | hB
  · rw [mem_singleton] at haB hcB ⊢
    exact le_antisymm (hbc.trans_eq hcB) (haB ▸ hab)
  · have ha' : a ∈ s.erase m := τ.le hB haB
    have hc' : c ∈ s.erase m := τ.le hB hcB
    have hb' : b ∈ s.erase m := mem_erase.2
      ⟨(lt_of_lt_of_le (lt_of_le_of_ne (hmin a ha) (mem_erase.1 ha').1.symm) hab).ne', hb⟩
    exact hτ B hB a ha' b hb' c hc' hab hbc haB hcB

private def collapseMin (m m' : α) (z : α) : α :=
  if z = m then m' else z

private lemma image_collapseMin_eq_erase {m m' : α} (hm' : m' ∈ s.erase m) :
    s.image (collapseMin m m') = s.erase m := by
  ext y; simp only [collapseMin, mem_image, mem_erase]
  refine ⟨?_, fun ⟨hym, hys⟩ ↦ ⟨y, hys, ite_eq_right hym⟩⟩
  rintro ⟨z, hz, rfl⟩
  by_cases hzm : z = m
  · subst hzm; simpa using mem_erase.1 hm'
  · simp [hzm, hz]

private lemma monotoneOn_collapseMin {m m' : α} (hmin : ∀ x ∈ s, m ≤ x)
    (hmin' : ∀ x ∈ s.erase m, m' ≤ x) : MonotoneOn (collapseMin m m') s := by
  intro x hx y hy hxy; simp only [collapseMin]
  by_cases hxm : x = m <;> by_cases hym : y = m
  · simp [hxm, hym]
  · simp only [hxm, ↓reduceIte, hym]; exact hmin' y (mem_erase.2 ⟨hym, hy⟩)
  · subst hym; exact absurd (le_antisymm hxy (hmin x hx)) hxm
  · simpa [hxm, hym] using hxy

private lemma isIntervalPartition_comap_iff {β : Type*} [LinearOrder β] {f : α → β}
    (hf : MonotoneOn f s) {P : Finpartition (s.image f)} :
    (P.comap f).IsIntervalPartition ↔ P.IsIntervalPartition := by
  simp only [Finpartition.isIntervalPartition_iff, Finpartition.parts_comap]
  refine ⟨fun h C hC u hu v hv w hw huv hvw huC hwC ↦ ?_,
    fun h X hX a ha b hb c hc hab hbc haX hcX ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hw
    by_cases hab : f a = f b
    · exact hab ▸ huC
    by_cases hbc : f b = f c
    · exact hbc.symm ▸ hwC
    have hab' : a < b := hf.reflect_lt ha hb (lt_of_le_of_ne huv hab)
    have hbc' : b < c := hf.reflect_lt hb hc (lt_of_le_of_ne hvw hbc)
    exact (mem_filter.1 (h _ (mem_image_of_mem _ hC) a ha b hb c hc
      hab'.le hbc'.le (mem_filter.2 ⟨ha, huC⟩) (mem_filter.2 ⟨hc, hwC⟩))).2
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hX
    rw [mem_filter] at haX hcX ⊢
    exact ⟨hb, h C hC (f a) (mem_image_of_mem f ha) (f b) (mem_image_of_mem f hb)
      (f c) (mem_image_of_mem f hc) (hf ha hb hab) (hf hb hc hbc) haX.2 hcX.2⟩

private lemma comap_bot_le_of_notMem_singleton {m m' : α} (hm : m ∈ s)
    (hmin : ∀ x ∈ s, m ≤ x) (hm' : m' ∈ s.erase m) (hmin' : ∀ x ∈ s.erase m, m' ≤ x)
    {π : Finpartition s} (hπ : π.IsIntervalPartition) (hnot : {m} ∉ π.parts) :
    (⊥ : Finpartition (s.image (collapseMin m m'))).comap (collapseMin m m') ≤ π := by
  have hm's : m' ∈ s := erase_subset m s hm'
  have hm'_mem : m' ∈ π.part m := by
    have hmB : m ∈ π.part m := π.mem_part hm
    have hne_sing : π.part m ≠ {m} := fun heq ↦ hnot (heq ▸ π.part_mem.2 hm)
    obtain ⟨c, hcB, hcm⟩ : ∃ c ∈ π.part m, c ≠ m := by
      by_contra! hall
      exact hne_sing (Subset.antisymm (fun z hz ↦ mem_singleton.2 (hall z hz))
        (singleton_subset_iff.2 hmB))
    have hcs : c ∈ s := π.part_subset m hcB
    exact (Finpartition.isIntervalPartition_iff π).1 hπ (π.part m) (π.part_mem.2 hm)
      m hm m' hm's c hcs (hmin m' hm's) (hmin' c (mem_erase.2 ⟨hcm, hcs⟩)) hmB hcB
  refine Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ ?_
  by_cases hxs : x ∈ s
  · rw [Finpartition.part_comap_bot hxs, mem_filter] at hy; obtain ⟨hys, hfy⟩ := hy
    simp only [collapseMin] at hfy
    by_cases hxm : x = m <;> by_cases hym : y = m
    · subst hxm hym; exact π.mem_part hxs
    · subst hxm; simp only [↓reduceIte, hym] at hfy; exact hfy ▸ hm'_mem
    · subst hym; simp only [hxm, ↓reduceIte] at hfy
      rw [← hfy, π.part_eq_of_mem (π.part_mem.2 hm) hm'_mem]; exact π.mem_part hm
    · simp only [hxm, hym, ↓reduceIte] at hfy; exact hfy ▸ π.mem_part hys
  · simp [((⊥ : Finpartition _).comap _).part_eq_empty.2 hxs] at hy

private lemma isIntervalPartition_copy {u v : Finset α} (h : u = v) {P : Finpartition u} :
    (P.copy h).IsIntervalPartition ↔ P.IsIntervalPartition := by
  subst h
  simp only [Finpartition.isIntervalPartition_iff, Finpartition.copy_parts]

private noncomputable def intervalSingletonEquiv {m : α} (hm : m ∈ s) (hmin : ∀ x ∈ s, m ≤ x) :
    {π : Finpartition s // π.IsIntervalPartition ∧ {m} ∈ π.parts} ≃
      {τ : Finpartition (s.erase m) // τ.IsIntervalPartition} where
  toFun π := ⟨π.val.restrict (s.erase_subset m), isIntervalPartition_restrict π.property.1 _⟩
  invFun τ := ⟨τ.val.extend (singleton_nonempty m).ne_empty
      (disjoint_singleton_right.2 (s.notMem_erase m))
      (by rw [union_singleton, insert_erase hm]),
    isIntervalPartition_extend_min τ.property hm hmin, mem_insert_self _ _⟩
  left_inv π := Subtype.ext <| Finpartition.ext <| by
    rw [Finpartition.extend_parts, Finpartition.parts_restrict_erase_of_singleton_mem π.property.2,
      insert_erase π.property.2]
  right_inv τ := Subtype.ext <| by simp

private noncomputable def intervalNotSingletonEquiv {m m' : α} (hm : m ∈ s)
    (hmin : ∀ x ∈ s, m ≤ x) (hm' : m' ∈ s.erase m) (hmin' : ∀ x ∈ s.erase m, m' ≤ x) :
    {π : Finpartition s // π.IsIntervalPartition ∧ {m} ∉ π.parts} ≃
      {τ : Finpartition (s.erase m) // τ.IsIntervalPartition} where
  toFun π :=
    let hle := comap_bot_le_of_notMem_singleton hm hmin hm' hmin' π.property.1 π.property.2
    let P := π.val.pushforward (collapseMin m m') hle
    have hP : P.IsIntervalPartition :=
      (isIntervalPartition_comap_iff (monotoneOn_collapseMin hmin hmin')).1
        (by simpa only [P, Finpartition.comap_pushforward hle] using π.property.1)
    ⟨P.copy (image_collapseMin_eq_erase hm'), (isIntervalPartition_copy _).2 hP⟩
  invFun τ :=
    let P : Finpartition (s.image (collapseMin m m')) :=
      τ.val.copy (image_collapseMin_eq_erase hm').symm
    have hP : P.IsIntervalPartition := (isIntervalPartition_copy _).2 τ.property
    ⟨P.comap (collapseMin m m'),
      (isIntervalPartition_comap_iff (monotoneOn_collapseMin hmin hmin')).2 hP,
      fun hmem ↦ by
        rw [Finpartition.parts_comap, mem_image] at hmem
        obtain ⟨C, _, hCeq⟩ := hmem
        have hmC : m ∈ ({x ∈ s | collapseMin m m' x ∈ C} : Finset α) :=
          hCeq ▸ mem_singleton_self m
        have hm'C : m' ∈ C := by simpa [collapseMin] using (mem_filter.1 hmC).2
        have hm'filt : m' ∈ ({x ∈ s | collapseMin m m' x ∈ C} : Finset α) := by
          rw [mem_filter]
          exact ⟨erase_subset m s hm', by simpa [collapseMin, (mem_erase.1 hm').1] using hm'C⟩
        rw [hCeq, mem_singleton] at hm'filt
        exact (mem_erase.1 hm').1 hm'filt⟩
  left_inv π := by
    apply Subtype.ext
    have hle := comap_bot_le_of_notMem_singleton hm hmin hm' hmin' π.property.1 π.property.2
    have hcopy : ((π.val.pushforward (collapseMin m m') hle).copy
        (image_collapseMin_eq_erase hm')).copy (image_collapseMin_eq_erase hm').symm =
        π.val.pushforward (collapseMin m m') hle := by
      ext B; simp
    dsimp only
    rw [hcopy, Finpartition.comap_pushforward hle]
  right_inv τ := by
    apply Subtype.ext
    ext B
    simp only [Finpartition.copy_parts, Finpartition.parts_pushforward, Finpartition.parts_comap,
      image_image, Function.comp_def]
    have himg : ∀ C ∈ τ.val.parts,
        ({x ∈ s | collapseMin m m' x ∈ C}).image (collapseMin m m') = id C := fun C hC ↦
      Finpartition.image_filter_mem_of_mem_parts
        (P := τ.val.copy (image_collapseMin_eq_erase hm').symm) (by simpa using hC)
    rw [image_congr himg, image_id]

private theorem sum_filter_isIntervalPartition {M : Type*} [AddCommMonoid M]
    {m m' : α} (hm : m ∈ s) (hmin : ∀ x ∈ s, m ≤ x)
    (hm' : m' ∈ s.erase m) (hmin' : ∀ x ∈ s.erase m, m' ≤ x)
    (F : Finpartition s → M) :
    ∑ π : Finpartition s with π.IsIntervalPartition, F π =
      ∑ τ : Finpartition (s.erase m) with τ.IsIntervalPartition,
        F (τ.extend (singleton_nonempty m).ne_empty
          (disjoint_singleton_right.2 (s.notMem_erase m))
          (by rw [union_singleton, insert_erase hm])) +
      ∑ τ : Finpartition (s.erase m) with τ.IsIntervalPartition,
        F ((τ.copy (image_collapseMin_eq_erase hm').symm).comap (collapseMin m m')) := by
  rw [← sum_filter_add_sum_filter_not
    (univ.filter fun π : Finpartition s ↦ π.IsIntervalPartition)
    (fun π : Finpartition s ↦ {m} ∈ π.parts)]
  congr 1
  · rw [filter_filter,
      sum_subtype _ (p := fun π : Finpartition s ↦ π.IsIntervalPartition ∧ {m} ∈ π.parts)
        (fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]),
      sum_subtype _ (p := fun τ : Finpartition (s.erase m) ↦ τ.IsIntervalPartition)
        (fun τ ↦ by rw [mem_filter, and_iff_right (mem_univ τ)])]
    exact Fintype.sum_equiv (intervalSingletonEquiv hm hmin) _ _ fun π ↦ by
      have heq := (intervalSingletonEquiv hm hmin).symm_apply_apply π
      exact congrArg (fun q ↦ F q.val) heq.symm
  · rw [filter_filter,
      sum_subtype _ (p := fun π : Finpartition s ↦ π.IsIntervalPartition ∧ {m} ∉ π.parts)
        (fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]),
      sum_subtype _ (p := fun τ : Finpartition (s.erase m) ↦ τ.IsIntervalPartition)
        (fun τ ↦ by rw [mem_filter, and_iff_right (mem_univ τ)])]
    exact Fintype.sum_equiv (intervalNotSingletonEquiv hm hmin hm' hmin') _ _ fun π ↦ by
      have heq := (intervalNotSingletonEquiv hm hmin hm' hmin').symm_apply_apply π
      exact congrArg (fun q ↦ F q.val) heq.symm

private lemma filter_isIntervalPartition_singleton (i : α) :
    ({π : Finpartition ({i} : Finset α) | π.IsIntervalPartition} :
      Finset (Finpartition {i})) = {⊤} := by
  ext π
  rw [mem_filter, mem_singleton]
  have huniq : π = ⊤ := by
    obtain ⟨B, hB⟩ := π.parts_nonempty (singleton_nonempty i).ne_empty
    have hBi : B = {i} := Subset.antisymm (π.le hB)
      (singleton_subset_iff.2 (by
        obtain ⟨y, hy⟩ := π.nonempty_of_mem_parts hB
        rwa [mem_singleton.1 (π.le hB hy)] at hy))
    exact Finpartition.eq_top_of_mem_parts (hBi ▸ hB)
  exact ⟨fun _ ↦ huniq, fun h ↦ ⟨mem_univ _, h ▸ Finpartition.isIntervalPartition_top {i}⟩⟩

/-- The number of interval partitions of a nonempty finite linearly ordered set `s` is
`2 ^ (#s - 1)`. -/
theorem card_filter_isIntervalPartition (hs : s.Nonempty) :
    #{π : Finpartition s | π.IsIntervalPartition} = 2 ^ (#s - 1) := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  rcases le_or_gt #s 1 with hle | hgt
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 hs))
    rw [filter_isIntervalPartition_singleton, card_singleton, ← hn, card_singleton]
    rfl
  · set m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx ↦ s.min'_le x hx
    have hs' : (s.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hm]; omega)
    set m' := (s.erase m).min' hs'
    have hm' : m' ∈ s.erase m := (s.erase m).min'_mem hs'
    have hmin' : ∀ x ∈ s.erase m, m' ≤ x := fun x hx ↦ (s.erase m).min'_le x hx
    have hsum := sum_filter_isIntervalPartition hm hmin hm' hmin' (fun _ ↦ (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    have hcard_erase : #(s.erase m) = n - 1 := by rw [card_erase_of_mem hm, hn]
    have hrec := ih (n - 1) (by omega) hs' hcard_erase
    rw [hsum, hrec, ← two_mul]
    have hn2 : 2 ≤ n := hn ▸ hgt
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [pow_succ, mul_comm]

end IntervalPartitions

section BooleanCumulant

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] {s : Finset α}

/-- The *Boolean cumulant* $b_s^\varphi(a)$ of a word `a : α → A` along a finite linearly ordered
set of positions `s : Finset α`, defined by explicit Möbius inversion over the interval partitions
of `s`:
`∑ π : Finpartition s with π.IsIntervalPartition, (-1 : R) ^ (#π.parts - 1) * partitionMoment φ a π`
for nonempty `s`, and `1` for `s = ∅`. -/
def booleanCumulant (φ : A → R) (a : α → A) (s : Finset α) : R :=
  if s.Nonempty then
    ∑ π : Finpartition s with π.IsIntervalPartition,
      (-1 : R) ^ (#π.parts - 1) * partitionMoment φ a π
  else 1

/-- Definitional unfolding of `ProbabilityTheory.booleanCumulant`. -/
theorem booleanCumulant_def (φ : A → R) (a : α → A) (s : Finset α) :
    booleanCumulant φ a s =
      if s.Nonempty then
        ∑ π : Finpartition s with π.IsIntervalPartition,
          (-1 : R) ^ (#π.parts - 1) * partitionMoment φ a π
      else 1 := by
  rw [booleanCumulant]

/-- The multiplicative extension $b_\pi^\varphi(a) = \prod_{B \in \pi} b_B^\varphi(a)$ of Boolean
cumulants over the blocks of a finite partition `π : Finpartition s`. -/
def partitionBooleanCumulant (φ : A → R) (a : α → A) (π : Finpartition s) : R :=
  ∏ B ∈ π.parts, booleanCumulant φ a B

/-- Definitional unfolding of `ProbabilityTheory.partitionBooleanCumulant`. -/
theorem partitionBooleanCumulant_def (φ : A → R) (a : α → A) (π : Finpartition s) :
    partitionBooleanCumulant φ a π = ∏ B ∈ π.parts, booleanCumulant φ a B := by
  rw [partitionBooleanCumulant]

/-- The Boolean cumulant of the empty set is `1`. -/
@[simp]
theorem booleanCumulant_empty (φ : A → R) (a : α → A) :
    booleanCumulant φ a (∅ : Finset α) = 1 := by
  simp [booleanCumulant_def]

/-- The first Boolean cumulant is the expectation: `booleanCumulant φ a {i} = φ (a i)`. -/
@[simp]
theorem booleanCumulant_singleton (φ : A → R) (a : α → A) (i : α) :
    booleanCumulant φ a {i} = φ (a i) := by
  rw [booleanCumulant_def, ite_eq_left (singleton_nonempty i),
    filter_isIntervalPartition_singleton, sum_singleton,
    Finpartition.parts_top (singleton_nonempty i).ne_empty, card_singleton,
    partitionMoment_top φ a (singleton_nonempty i), sort_singleton]
  simp

/-- The Boolean cumulant `booleanCumulant φ a s` depends only on the values of `a` on `s`. -/
theorem booleanCumulant_congr (φ : A → R) {a b : α → A} (h : Set.EqOn a b s) :
    booleanCumulant φ a s = booleanCumulant φ b s := by
  rw [booleanCumulant_def, booleanCumulant_def]
  split_ifs with hs
  · exact sum_congr rfl fun π _ ↦ by rw [partitionMoment_congr φ h]
  · rfl

/-- The partitioned Boolean cumulant `partitionBooleanCumulant φ a π` depends only on the values
of `a` on `s`. -/
theorem partitionBooleanCumulant_congr (φ : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : Finpartition s) :
    partitionBooleanCumulant φ a π = partitionBooleanCumulant φ b π := by
  rw [partitionBooleanCumulant_def, partitionBooleanCumulant_def]
  exact prod_congr rfl fun B hB ↦ booleanCumulant_congr φ (h.mono (π.le hB))

/-- On the discrete partition `⊥`, `partitionBooleanCumulant` is the product of singleton
expectations. -/
@[simp]
theorem partitionBooleanCumulant_bot (φ : A → R) (a : α → A) :
    partitionBooleanCumulant φ a (⊥ : Finpartition s) = ∏ i ∈ s, φ (a i) := by
  simp [partitionBooleanCumulant_def]

/-- On the indiscrete partition `⊤` of a nonempty set `s`, `partitionBooleanCumulant` equals
`booleanCumulant φ a s`. -/
@[simp]
theorem partitionBooleanCumulant_top (φ : A → R) (a : α → A) (hs : s.Nonempty) :
    partitionBooleanCumulant φ a (⊤ : Finpartition s) = booleanCumulant φ a s := by
  rw [partitionBooleanCumulant_def, Finpartition.parts_top hs.ne_empty, prod_singleton]

private lemma eqOn_fiberProd_collapseMin (a : α → A) {m m' : α} (hm : m ∈ s)
    (hmin : ∀ x ∈ s, m ≤ x) (hm' : m' ∈ s.erase m) :
    Set.EqOn (fiberProd a s (collapseMin m m')) (update a m' (a m * a m'))
      (s.image (collapseMin m m')) := by
  intro y hy
  obtain ⟨hym, hys⟩ := mem_erase.1 ((image_collapseMin_eq_erase hm') ▸ hy)
  rw [fiberProd_def]
  by_cases hym' : y = m'
  · subst hym'
    have hfib : {x ∈ s | collapseMin m y x = y} = {m, y} := by
      ext x; rw [mem_filter, collapseMin, mem_insert, mem_singleton]
      by_cases hxm : x = m
      · subst hxm; simp [hm]
      · simp only [hxm, ↓reduceIte, false_or]; exact ⟨And.right, fun h ↦ ⟨h ▸ hys, h⟩⟩
    have hmy : m < y := lt_of_le_of_ne (hmin y hys) hym.symm
    rw [hfib, sort_pair _ hmy.le hmy.ne]; simp
  · have hfib : {x ∈ s | collapseMin m m' x = y} = {y} := by
      ext x; rw [mem_filter, collapseMin, mem_singleton]
      by_cases hxm : x = m
      · subst hxm; simp [Ne.symm hym', hym.symm]
      · simp only [hxm, ↓reduceIte]; exact ⟨And.right, fun h ↦ ⟨h ▸ hys, h⟩⟩
    rw [hfib, sort_singleton, update_of_ne hym']; simp

private lemma card_parts_comap_eq {β : Type*} [DecidableEq β] {f : α → β}
    (P : Finpartition (s.image f)) :
    #(P.comap f).parts = #P.parts := by
  rw [Finpartition.parts_comap, card_image_of_injOn]
  intro C hC D hD hCD
  dsimp only at hCD
  rw [← Finpartition.image_filter_mem_of_mem_parts hC, hCD,
    Finpartition.image_filter_mem_of_mem_parts hD]

/-- *First-element recurrence for Boolean cumulants*: for a finite set `s` with `1 < #s`,
minimum `m = s.min' hs`, and second-smallest element `m' = (s.erase m).min' hs'`,
`booleanCumulant φ a s =
  booleanCumulant φ (update a m' (a m * a m')) (s.erase m) -
    φ (a m) * booleanCumulant φ a (s.erase m)`. -/
theorem booleanCumulant_eq_sub (φ : A → R) (a : α → A) (hs1 : 1 < #s)
    (hs : s.Nonempty := card_pos.1 (zero_lt_one.trans hs1))
    (hs' : (s.erase (s.min' hs)).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem (s.min'_mem hs)]; omega)) :
    booleanCumulant φ a s =
      booleanCumulant φ
        (update a ((s.erase (s.min' hs)).min' hs')
          (a (s.min' hs) * a ((s.erase (s.min' hs)).min' hs')))
        (s.erase (s.min' hs)) -
        φ (a (s.min' hs)) * booleanCumulant φ a (s.erase (s.min' hs)) := by
  set m := s.min' hs
  have hm : m ∈ s := s.min'_mem hs
  have hmin : ∀ x ∈ s, m ≤ x := fun x hx ↦ s.min'_le x hx
  set m' := (s.erase m).min' hs'
  have hm' : m' ∈ s.erase m := (s.erase m).min'_mem hs'
  have hmin' : ∀ x ∈ s.erase m, m' ≤ x := fun x hx ↦ (s.erase m).min'_le x hx
  rw [booleanCumulant_def, ite_eq_left hs,
    sum_filter_isIntervalPartition hm hmin hm' hmin',
    booleanCumulant_def, ite_eq_left hs', booleanCumulant_def, ite_eq_left hs', mul_sum,
    sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun τ _ ↦ ?_
    let P : Finpartition (s.image (collapseMin m m')) :=
      τ.copy (image_collapseMin_eq_erase hm').symm
    have hcard : #(P.comap (collapseMin m m')).parts = #τ.parts := by
      rw [card_parts_comap_eq, Finpartition.copy_parts]
    have hmom : partitionMoment φ a (P.comap (collapseMin m m')) =
        partitionMoment φ (update a m' (a m * a m')) τ := by
      rw [partitionMoment_comap φ a (monotoneOn_collapseMin hmin hmin'),
        partitionMoment_congr φ (eqOn_fiberProd_collapseMin a hm hmin hm')]
      simp [P, partitionMoment_def]
    rw [hcard, hmom]
  · refine sum_congr rfl fun τ _ ↦ ?_
    have hτne : τ.parts.Nonempty := τ.parts_nonempty hs'.ne_empty
    have hcard_pos : 1 ≤ #τ.parts := card_pos.2 hτne
    have hnotMem : {m} ∉ τ.parts := fun h ↦
      (s.notMem_erase m) (τ.le h (mem_singleton_self m))
    have hcard : #(τ.extend (singleton_nonempty m).ne_empty
        (disjoint_singleton_right.2 (s.notMem_erase m))
        (by rw [union_singleton, insert_erase hm])).parts - 1 = #τ.parts := by
      rw [Finpartition.extend_parts, card_insert_of_notMem hnotMem]
      omega
    have hmom : partitionMoment φ a
        (τ.extend (singleton_nonempty m).ne_empty
          (disjoint_singleton_right.2 (s.notMem_erase m))
          (by rw [union_singleton, insert_erase hm])) =
        φ (a m) * partitionMoment φ a τ := by
      rw [partitionMoment_def, Finpartition.extend_parts, prod_insert hnotMem,
        sort_singleton, List.map_singleton, List.prod_singleton, ← partitionMoment_def]
    have hpow : (-1 : R) ^ #τ.parts = -((-1 : R) ^ (#τ.parts - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
      ring
    rw [hcard, hmom, hpow]
    ring

/-- The second Boolean cumulant of a pair `i < j` is the covariance
`φ (a i * a j) - φ (a i) * φ (a j)`. -/
theorem booleanCumulant_pair (φ : A → R) (a : α → A) {i j : α} (hij : i < j) :
    booleanCumulant φ a {i, j} = φ (a i * a j) - φ (a i) * φ (a j) := by
  have hs1 : 1 < #({i, j} : Finset α) := by rw [card_pair hij.ne]; omega
  have hrec := booleanCumulant_eq_sub φ a hs1
  have hmin : ({i, j} : Finset α).min' (card_pos.1 (zero_lt_one.trans hs1)) = i := by
    refine le_antisymm (min'_le _ _ (mem_insert_self i {j})) (le_min' _ _ _ fun x hx ↦ ?_)
    rcases mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · exact (mem_singleton.1 hx ▸ hij).le
  simp only [hmin, erase_insert (notMem_singleton.2 hij.ne), min'_singleton,
    booleanCumulant_singleton, update_self] at hrec
  exact hrec

/-- The second Boolean cumulant of a constant word `(x, x)` along a two-element set `B` is the
variance `φ (x ^ 2) - φ x ^ 2`. -/
theorem booleanCumulant_const_of_card_eq_two (φ : A → R) (x : A) {B : Finset α}
    (hB : #B = 2) :
    booleanCumulant φ (fun _ ↦ x) B = φ (x ^ 2) - φ x ^ 2 := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hB
  rcases hij.lt_or_gt with h | h
  · rw [booleanCumulant_pair _ _ h, sq, sq]
  · rw [pair_comm, booleanCumulant_pair _ _ h, sq, sq]

private lemma prod_booleanCumulant_comap_collapseMin (φ : A → R) (a : α → A)
    {m m' : α} (hm : m ∈ s) (hmin : ∀ x ∈ s, m ≤ x)
    (hm' : m' ∈ s.erase m) (hmin' : ∀ x ∈ s.erase m, m' ≤ x)
    (τ : Finpartition (s.erase m)) :
    ∏ B ∈ ((τ.copy (image_collapseMin_eq_erase hm').symm).comap (collapseMin m m')).parts,
      booleanCumulant φ a B =
      (∏ B ∈ τ.parts, booleanCumulant φ (update a m' (a m * a m')) B) -
        φ (a m) * ∏ B ∈ τ.parts, booleanCumulant φ a B := by
  let P : Finpartition (s.image (collapseMin m m')) :=
    τ.copy (image_collapseMin_eq_erase hm').symm
  rw [Finpartition.prod_parts_comap P (booleanCumulant φ a)]
  simp only [P, Finpartition.copy_parts]
  rw [τ.prod_parts_eq_mul_prod_filter_notMem hm',
    τ.prod_parts_eq_mul_prod_filter_notMem hm' (booleanCumulant φ (update a m' (a m * a m'))),
    τ.prod_parts_eq_mul_prod_filter_notMem hm' (booleanCumulant φ a)]
  have hpre_other : ∀ C ∈ {C ∈ τ.parts | m' ∉ C},
      {x ∈ s | collapseMin m m' x ∈ C} = C := by
    intro C hC; obtain ⟨hCparts, hm'notC⟩ := mem_filter.1 hC
    ext x; rw [mem_filter]
    by_cases hxm : x = m
    · subst hxm; simp only [collapseMin, ↓reduceIte, hm, true_and]
      exact iff_of_false hm'notC fun hmC ↦ (s.notMem_erase x) (τ.le hCparts hmC)
    · simp only [collapseMin, hxm, ↓reduceIte]
      exact ⟨And.right, fun hxC ↦ ⟨erase_subset m s (τ.le hCparts hxC), hxC⟩⟩
  have hprod_other :
      (∏ C ∈ τ.parts with m' ∉ C, booleanCumulant φ a {x ∈ s | collapseMin m m' x ∈ C}) =
        ∏ C ∈ τ.parts with m' ∉ C, booleanCumulant φ a C :=
    prod_congr rfl fun C hC ↦ by rw [hpre_other C hC]
  have hprod_upd :
      (∏ C ∈ τ.parts with m' ∉ C, booleanCumulant φ (update a m' (a m * a m')) C) =
        ∏ C ∈ τ.parts with m' ∉ C, booleanCumulant φ a C :=
    prod_congr rfl fun C hC ↦ booleanCumulant_congr φ fun x hx ↦
      update_of_ne (fun hxm' : x = m' ↦ (mem_filter.1 hC).2 (hxm' ▸ mem_coe.1 hx)) _ _
  rw [hprod_other, hprod_upd, ← mul_assoc, ← sub_mul]
  congr 1
  set C₀ := τ.part m'
  have hC₀_sub : C₀ ⊆ s.erase m := τ.part_subset m'
  have hm'C₀ : m' ∈ C₀ := τ.mem_part hm'
  have hm_not_C₀ : m ∉ C₀ := fun h ↦ (s.notMem_erase m) (hC₀_sub h)
  have hpre_C₀ : {x ∈ s | collapseMin m m' x ∈ C₀} = insert m C₀ := by
    ext x
    rw [mem_filter, mem_insert]
    by_cases hxm : x = m
    · subst hxm; simp [collapseMin, hm, hm'C₀]
    · simp only [collapseMin, hxm, ↓reduceIte, false_or]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨erase_subset m s (hC₀_sub hx), hx⟩⟩
  have hcard_ins : 1 < #(insert m C₀) := by
    rw [card_insert_of_notMem hm_not_C₀]
    have := card_pos.2 ⟨m', hm'C₀⟩
    omega
  have hmin_ins : (insert m C₀).min' (insert_nonempty m C₀) = m :=
    le_antisymm (min'_le _ _ (mem_insert_self m C₀))
      (le_min' _ _ _ fun x hx ↦ by
        rcases mem_insert.1 hx with rfl | hx
        · exact le_rfl
        · exact hmin x (erase_subset m s (hC₀_sub hx)))
  have herase_ins : (insert m C₀).erase m = C₀ := erase_insert hm_not_C₀
  have hmin'_C₀ : C₀.min' ⟨m', hm'C₀⟩ = m' :=
    le_antisymm (min'_le _ _ hm'C₀) (le_min' _ _ _ fun x hx ↦ hmin' x (hC₀_sub hx))
  have hrec_C₀ := booleanCumulant_eq_sub φ a hcard_ins (insert_nonempty m C₀)
    (by rw [hmin_ins, herase_ins]; exact ⟨m', hm'C₀⟩)
  simp only [hmin_ins, herase_ins, hmin'_C₀] at hrec_C₀
  rw [hpre_C₀, hrec_C₀]

/-- The *Boolean moment–cumulant formula* in multiplicative form: for any nonempty finite set of
positions `s`,
`φ (s.sort.map a).prod =`
`∑ π : Finpartition s with π.IsIntervalPartition, ∏ B ∈ π.parts, booleanCumulant φ a B`. -/
theorem apply_prod_eq_sum_prod_booleanCumulant (φ : A → R) (a : α → A) (hs : s.Nonempty) :
    φ (s.sort.map a).prod =
      ∑ π : Finpartition s with π.IsIntervalPartition, ∏ B ∈ π.parts, booleanCumulant φ a B := by
  induction hn : #s using Nat.strong_induction_on generalizing s a with | _ n ih =>
  rcases le_or_gt #s 1 with hle | hs1
  · have hn1 : #s = 1 := le_antisymm hle (card_pos.2 hs)
    obtain ⟨i, rfl⟩ := card_eq_one.1 hn1
    rw [filter_isIntervalPartition_singleton, sum_singleton,
      Finpartition.parts_top (singleton_nonempty i).ne_empty, prod_singleton,
      booleanCumulant_singleton, sort_singleton, List.map_singleton, List.prod_singleton]
  · set m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx ↦ s.min'_le x hx
    have hs' : (s.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hm]; omega)
    set m' := (s.erase m).min' hs'
    have hm' : m' ∈ s.erase m := (s.erase m).min'_mem hs'
    have hmin' : ∀ x ∈ s.erase m, m' ≤ x := fun x hx ↦ (s.erase m).min'_le x hx
    have hcard_erase : #(s.erase m) < n := by rw [card_erase_of_mem hm, hn]; omega
    rw [sum_filter_isIntervalPartition hm hmin hm' hmin']
    -- First sum (`{m} ∈ π.parts`): equals `φ (a m) * φ ((s.erase m).sort.map a).prod`.
    have hsum1 :
        (∑ τ : Finpartition (s.erase m) with τ.IsIntervalPartition,
          ∏ B ∈ (τ.extend (singleton_nonempty m).ne_empty
            (disjoint_singleton_right.2 (s.notMem_erase m))
            (by rw [union_singleton, insert_erase hm])).parts, booleanCumulant φ a B) =
          φ (a m) * φ ((s.erase m).sort.map a).prod := by
      rw [ih #(s.erase m) hcard_erase a hs' rfl, mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      have hnotMem : {m} ∉ τ.parts := fun h ↦
        (s.notMem_erase m) (τ.le h (mem_singleton_self m))
      rw [Finpartition.extend_parts, prod_insert hnotMem, booleanCumulant_singleton]
    have hsum2 :
        (∑ τ : Finpartition (s.erase m) with τ.IsIntervalPartition,
          ∏ B ∈ ((τ.copy (image_collapseMin_eq_erase hm').symm).comap
            (collapseMin m m')).parts, booleanCumulant φ a B) =
          φ ((s.erase m).sort.map (update a m' (a m * a m'))).prod -
            φ (a m) * φ ((s.erase m).sort.map a).prod := by
      rw [ih #(s.erase m) hcard_erase (update a m' (a m * a m')) hs' rfl,
        ih #(s.erase m) hcard_erase a hs' rfl, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun τ _ ↦ prod_booleanCumulant_comap_collapseMin φ a hm hmin hm' hmin' τ
    -- The collapsed word on `s.erase m` has the same ordered product as `a` on `s`.
    have hprod_eq : (s.sort.map a).prod =
        ((s.erase m).sort.map (update a m' (a m * a m'))).prod := by
      have hsort_s : s.sort = m :: (s.erase m).sort := by
        conv_lhs => rw [← insert_erase hm]
        exact sort_insert _ (fun b hb ↦ hmin b (erase_subset m s hb)) (notMem_erase m s)
      have hsort_s' : (s.erase m).sort = m' :: ((s.erase m).erase m').sort := by
        conv_lhs => rw [← insert_erase hm']
        exact sort_insert _ (fun b hb ↦ hmin' b (erase_subset m' _ hb)) (notMem_erase m' _)
      have hmap_rest :
          (((s.erase m).erase m').sort.map (update a m' (a m * a m'))) =
            ((s.erase m).erase m').sort.map a :=
        List.map_congr_left fun x hx ↦
          update_of_ne (mem_erase.1 ((mem_sort _).1 hx)).1 _ _
      rw [hsort_s, hsort_s']
      simp only [List.map_cons, List.prod_cons, update_self, hmap_rest, mul_assoc]
    rw [hsum1, hsum2, hprod_eq, add_sub_cancel]

/-- The *Boolean moment–cumulant formula* in `partitionBooleanCumulant` form: for nonempty `s`,
`φ (s.sort.map a).prod =`
`∑ π : Finpartition s with π.IsIntervalPartition, partitionBooleanCumulant φ a π`. -/
theorem apply_prod_eq_sum_partitionBooleanCumulant (φ : A → R) (a : α → A) (hs : s.Nonempty) :
    φ (s.sort.map a).prod =
      ∑ π : Finpartition s with π.IsIntervalPartition, partitionBooleanCumulant φ a π := by
  simp_rw [partitionBooleanCumulant_def]
  exact apply_prod_eq_sum_prod_booleanCumulant φ a hs

/-- The *Boolean moment–cumulant formula* for a word `a : Fin n → A` with `n ≠ 0`:
`φ (List.ofFn a).prod =`
`∑ π : Finpartition univ with π.IsIntervalPartition, ∏ B ∈ π.parts, booleanCumulant φ a B`. -/
theorem apply_prod_ofFn_eq_sum_prod_booleanCumulant (φ : A → R) {n : ℕ} (hn : n ≠ 0)
    (a : Fin n → A) :
    φ (List.ofFn a).prod =
      ∑ π : Finpartition (univ : Finset (Fin n)) with π.IsIntervalPartition,
        ∏ B ∈ π.parts, booleanCumulant φ a B := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← apply_prod_eq_sum_prod_booleanCumulant φ a univ_nonempty, Fin.sort_univ, List.ofFn_eq_map]

/-- The *Boolean moment–cumulant formula* for powers of a single element `x : A` along a nonempty
finite set `s`:
`φ (x ^ #s) = ∑ π : Finpartition s with π.IsIntervalPartition,`
`∏ B ∈ π.parts, booleanCumulant φ (fun _ ↦ x) B`. -/
theorem apply_pow_card_eq_sum_prod_booleanCumulant (φ : A → R) (x : A) (hs : s.Nonempty) :
    φ (x ^ #s) =
      ∑ π : Finpartition s with π.IsIntervalPartition,
        ∏ B ∈ π.parts, booleanCumulant φ (fun _ ↦ x) B := by
  simpa [List.map_const', List.prod_replicate] using
    apply_prod_eq_sum_prod_booleanCumulant φ (fun _ ↦ x) hs

/-- *Uniqueness of Boolean cumulants*: if a family `f : Finset α → R` satisfies the Boolean
moment–cumulant formula
`φ (X.sort.map a).prod = ∑ π : Finpartition X with π.IsIntervalPartition, ∏ C ∈ π.parts, f C`
for every nonempty `X ⊆ s`, then `booleanCumulant φ a s = f s` for nonempty `s`. -/
theorem booleanCumulant_eq_of_forall_apply_prod_eq_sum_prod (φ : A → R) (a : α → A)
    (f : Finset α → R)
    (hf : ∀ X ⊆ s, X.Nonempty →
      φ (X.sort.map a).prod =
        ∑ π : Finpartition X with π.IsIntervalPartition, ∏ C ∈ π.parts, f C)
    (hs : s.Nonempty) :
    booleanCumulant φ a s = f s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have htop_mem : (⊤ : Finpartition s) ∈
      ({π : Finpartition s | π.IsIntervalPartition} : Finset (Finpartition s)) :=
    mem_filter.2 ⟨mem_univ _, Finpartition.isIntervalPartition_top s⟩
  have h1 := apply_prod_eq_sum_prod_booleanCumulant φ a hs
  have h2 := hf s Subset.rfl hs
  rw [← sum_erase_add _ _ htop_mem] at h1 h2
  have heq_erase :
      (∑ π ∈ ({π : Finpartition s | π.IsIntervalPartition} : Finset (Finpartition s)).erase ⊤,
        ∏ B ∈ π.parts, booleanCumulant φ a B) =
      (∑ π ∈ ({π : Finpartition s | π.IsIntervalPartition} : Finset (Finpartition s)).erase ⊤,
        ∏ B ∈ π.parts, f B) := by
    refine sum_congr rfl fun π hπ ↦ prod_congr rfl fun B hB ↦ ?_
    have hπ_ne_top : π ≠ ⊤ := (mem_erase.1 hπ).1
    have hBs : B ⊂ s := ssubset_of_subset_of_ne (π.le hB) fun hBs_eq ↦
      hπ_ne_top (Finpartition.eq_top_of_mem_parts (hBs_eq ▸ hB))
    exact ih #B (hn ▸ card_lt_card hBs)
      (fun X hXB ↦ hf X (hXB.trans hBs.subset)) (π.nonempty_of_mem_parts hB) rfl
  rw [heq_erase, Finpartition.parts_top hs.ne_empty, prod_singleton] at h1
  rw [Finpartition.parts_top hs.ne_empty, prod_singleton] at h2
  exact add_left_cancel (h1.symm.trans h2)

/-- *Order-preserving reindexing invariance of Boolean cumulants*: for a map `e : α → β` that is
strictly monotone on `s`, `booleanCumulant φ (b ∘ e) s = booleanCumulant φ b (s.image e)`. -/
theorem booleanCumulant_comp_of_strictMonoOn {β : Type*} [LinearOrder β]
    (φ : A → R) {e : α → β} (he : StrictMonoOn e s) (b : β → A) :
    booleanCumulant φ (b ∘ e) s = booleanCumulant φ b (s.image e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine booleanCumulant_eq_of_forall_apply_prod_eq_sum_prod φ (b ∘ e)
      (fun X ↦ booleanCumulant φ b (X.image e)) (fun X hXs hXne ↦ ?_) hs
    have heX : StrictMonoOn e X := he.mono (coe_subset.2 hXs)
    have hsort : X.sort.map (b ∘ e) = (X.image e).sort.map b := by
      have hmap : (X.image e).sort = X.sort.map e := by
        refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun y ↦ ?_
        · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
          exact (sortedLT_sort X).pairwise.imp_of_mem fun hx hy hxy ↦
            heX ((mem_sort _).1 hx) ((mem_sort _).1 hy) hxy
        · simp
      rw [hmap, List.map_map]
    rw [hsort, apply_prod_eq_sum_prod_booleanCumulant φ b (hXne.image e)]
    have hfib : ∀ x ∈ X, {y ∈ X | e y = e x} = {x} := fun x hx ↦
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, rfl⟩,
        fun y hy ↦ heX.injOn (mem_filter.1 hy).1 hx (mem_filter.1 hy).2⟩
    have hbot_le : ∀ Q : Finpartition X,
        (⊥ : Finpartition (X.image e)).comap e ≤ Q := by
      intro Q
      rw [Finpartition.le_iff_forall_part_subset]
      intro x y hy
      by_cases hx : x ∈ X
      · rw [Finpartition.part_comap_bot hx, hfib x hx, mem_singleton] at hy
        exact hy.symm ▸ Q.mem_part hx
      · simp [((⊥ : Finpartition _).comap _).part_eq_empty.2 hx] at hy
    let equivInt : {P : Finpartition (X.image e) // P.IsIntervalPartition} ≃
        {Q : Finpartition X // Q.IsIntervalPartition} :=
      { toFun := fun P ↦ ⟨P.val.comap e,
          (isIntervalPartition_comap_iff heX.monotoneOn).2 P.property⟩
        invFun := fun Q ↦
          ⟨Q.val.pushforward e (hbot_le Q.val),
            (isIntervalPartition_comap_iff heX.monotoneOn).1
              (by simpa only [Finpartition.comap_pushforward (hbot_le Q.val)] using Q.property)⟩
        left_inv := fun P ↦ Subtype.ext (Finpartition.pushforward_comap P.val (hbot_le _))
        right_inv := fun Q ↦ Subtype.ext (Finpartition.comap_pushforward (hbot_le Q.val)) }
    rw [sum_subtype _ (p := fun P : Finpartition (X.image e) ↦ P.IsIntervalPartition)
        (fun P ↦ by rw [mem_filter, and_iff_right (mem_univ P)]),
      sum_subtype _ (p := fun Q : Finpartition X ↦ Q.IsIntervalPartition)
        (fun Q ↦ by rw [mem_filter, and_iff_right (mem_univ Q)])]
    refine Fintype.sum_equiv equivInt _ _ fun P ↦ ?_
    change (∏ B ∈ P.val.parts, booleanCumulant φ b B) =
      ∏ C ∈ (P.val.comap e).parts, booleanCumulant φ b (C.image e)
    rw [Finpartition.prod_parts_comap]
    exact prod_congr rfl fun C hC ↦ by rw [Finpartition.image_filter_mem_of_mem_parts hC]

/-- Reduction of a Boolean cumulant on `s` to `Fin #s` via `Finset.orderEmbOfFin`. -/
theorem booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin
    (φ : A → R) (b : α → A) (s : Finset α) :
    booleanCumulant φ b s = booleanCumulant φ (b ∘ s.orderEmbOfFin rfl) univ := by
  rw [booleanCumulant_comp_of_strictMonoOn φ ((s.orderEmbOfFin rfl).strictMono.strictMonoOn _),
    image_orderEmbOfFin_univ]

end BooleanCumulant

end ProbabilityTheory
