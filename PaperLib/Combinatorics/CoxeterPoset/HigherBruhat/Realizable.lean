module

public import PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Orders

/-!
# Realizable Sets, Packet Segmentations, and Single-Step Inclusion

This module develops Ziegler's realizable-set formulation of higher Bruhat orders on arbitrary
finite linearly ordered ground sets `V : Finset α`:

1. **Packet prefixes, suffixes, and realizability**: `HigherBruhat.IsLexPrefix`,
   `HigherBruhat.IsLexSuffix`, the four-way partition `prefixPackets` ($J_p$),
   `suffixPackets` ($J_s$), `fullPackets` ($J_F$), `emptyPackets` ($J_\varnothing$), and
   `HigherBruhat.IsRealizable`, `HigherBruhat.RealizableSet`.
2. **Complements, subset decompositions, and convexity**: `HigherBruhat.prefixPackets_sdiff`,
   `HigherBruhat.suffixPackets_sdiff`, `HigherBruhat.isRealizable_iff_convex`, and
   `HigherBruhat.invSet_isRealizable`.
3. **Realizability of $J_s, J_p$, interval segmentations, and forbidden configurations**:
   `HigherBruhat.suffixPackets_isRealizable`, `HigherBruhat.prefixPackets_isRealizable`,
   `HigherBruhat.disjoint_fullPackets_emptyPackets`, `HigherBruhat.packet_segmentation`,
   `HigherBruhat.union_suffix_full_isRealizable`, and
   `HigherBruhat.disjoint_fullPackets_suffixPackets_suffixPackets`.
4. **Single-step inclusion partial order**: `HigherBruhat.SingleStepCov`,
   `HigherBruhat.SingleStepLE`, and `HigherBruhat.instPartialOrderRealizableSet`.

## References

* Daniel Hothem, *Extending higher Bruhat orders to non-longest words in $S_n$*,
  arXiv:2105.15181 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace HigherBruhat

section Realizability

variable {α : Type*} [LinearOrder α]

/-- `J` forms a lexicographic initial segment (prefix) of `P`. -/
@[expose] def IsLexPrefix (P J : Finset (Finset α)) : Prop :=
  ∀ ⦃u v : Finset α⦄, u ∈ P → v ∈ P → lexLt u v → v ∈ J → u ∈ J

/-- `J` forms a lexicographic final segment (suffix) of `P`. -/
@[expose] def IsLexSuffix (P J : Finset (Finset α)) : Prop :=
  ∀ ⦃u v : Finset α⦄, u ∈ P → v ∈ P → lexLt u v → u ∈ J → v ∈ J

theorem isLexPrefix_empty (P : Finset (Finset α)) : IsLexPrefix P ∅ := by
  intro _ _ _ _ _ h; simp at h

theorem isLexSuffix_empty (P : Finset (Finset α)) : IsLexSuffix P ∅ := by
  intro _ _ _ _ _ h; simp at h

theorem isLexPrefix_univ (P : Finset (Finset α)) : IsLexPrefix P P :=
  fun _ _ hu _ _ _ ↦ hu

theorem isLexSuffix_univ (P : Finset (Finset α)) : IsLexSuffix P P :=
  fun _ _ _ hv _ _ ↦ hv

theorem isLexPrefix_sdiff_iff {P S J : Finset (Finset α)} (hPS : P ⊆ S) :
    IsLexPrefix P (S \ J) ↔ IsLexSuffix P J := by
  refine ⟨fun h u v hu hv huv huJ ↦ by
    by_contra hvJ
    exact (Finset.mem_sdiff.mp (h hu hv huv (Finset.mem_sdiff.mpr ⟨hPS hv, hvJ⟩))).2 huJ,
    fun h u v hu hv huv hvS ↦ Finset.mem_sdiff.mpr ⟨hPS hu, fun huJ ↦
      (Finset.mem_sdiff.mp hvS).2 (h hu hv huv huJ)⟩⟩

theorem isLexSuffix_sdiff_iff {P S J : Finset (Finset α)} (hPS : P ⊆ S) :
    IsLexSuffix P (S \ J) ↔ IsLexPrefix P J := by
  refine ⟨fun h u v hu hv huv hvJ ↦ by
    by_contra huJ
    exact (Finset.mem_sdiff.mp (h hu hv huv (Finset.mem_sdiff.mpr ⟨hPS hu, huJ⟩))).2 hvJ,
    fun h u v hu hv huv huS ↦ Finset.mem_sdiff.mpr ⟨hPS hv, fun hvJ ↦
      (Finset.mem_sdiff.mp huS).2 (h hu hv huv hvJ)⟩⟩

theorem not_isLexPrefix_and_isLexSuffix {P J : Finset (Finset α)}
    (h1 : (P ∩ J).Nonempty) (h2 : (P \ J).Nonempty) :
    ¬ (IsLexPrefix P J ∧ IsLexSuffix P J) := by
  rintro ⟨hp, hs⟩
  obtain ⟨a, ha⟩ := h1; rw [Finset.mem_inter] at ha
  obtain ⟨b, hb⟩ := h2; rw [Finset.mem_sdiff] at hb
  rcases lexLt_trichotomous a b with hab | rfl | hba
  · exact hb.2 (hs ha.1 hb.1 hab ha.2)
  · exact hb.2 ha.2
  · exact hb.2 (hp hb.1 ha.1 hba ha.2)

/-- `(m+1)`-sets whose `m`-packet meets `J` in a proper lexicographic prefix (`J_p`). -/
noncomputable def prefixPackets (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (V.powersetCard (m + 1)).filter fun X ↦
    (packet X m ∩ J).Nonempty ∧ (packet X m \ J).Nonempty ∧ IsLexPrefix (packet X m) J

/-- `(m+1)`-sets whose `m`-packet meets `J` in a proper lexicographic suffix (`J_s`). -/
noncomputable def suffixPackets (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (V.powersetCard (m + 1)).filter fun X ↦
    (packet X m ∩ J).Nonempty ∧ (packet X m \ J).Nonempty ∧ IsLexSuffix (packet X m) J

/-- `(m+1)`-sets whose `m`-packet is contained in `J` (`J_F`). -/
noncomputable def fullPackets (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (V.powersetCard (m + 1)).filter fun X ↦ packet X m ⊆ J

/-- `(m+1)`-sets whose `m`-packet is disjoint from `J` (`J_∅`). -/
noncomputable def emptyPackets (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (V.powersetCard (m + 1)).filter fun X ↦ Disjoint (packet X m) J

@[simp] theorem mem_prefixPackets {V : Finset α} {m : ℕ} {J : Finset (Finset α)} {X : Finset α} :
    X ∈ prefixPackets V m J ↔ X ∈ V.powersetCard (m + 1) ∧
      (packet X m ∩ J).Nonempty ∧ (packet X m \ J).Nonempty ∧ IsLexPrefix (packet X m) J := by
  classical simp [prefixPackets]

@[simp] theorem mem_suffixPackets {V : Finset α} {m : ℕ} {J : Finset (Finset α)} {X : Finset α} :
    X ∈ suffixPackets V m J ↔ X ∈ V.powersetCard (m + 1) ∧
      (packet X m ∩ J).Nonempty ∧ (packet X m \ J).Nonempty ∧ IsLexSuffix (packet X m) J := by
  classical simp [suffixPackets]

@[simp] theorem mem_fullPackets {V : Finset α} {m : ℕ} {J : Finset (Finset α)} {X : Finset α} :
    X ∈ fullPackets V m J ↔ X ∈ V.powersetCard (m + 1) ∧ packet X m ⊆ J := by
  classical simp [fullPackets]

@[simp] theorem mem_emptyPackets {V : Finset α} {m : ℕ} {J : Finset (Finset α)} {X : Finset α} :
    X ∈ emptyPackets V m J ↔ X ∈ V.powersetCard (m + 1) ∧ Disjoint (packet X m) J := by
  classical simp [emptyPackets]

theorem prefixPackets_subset {V : Finset α} {m : ℕ} {J : Finset (Finset α)} :
    prefixPackets V m J ⊆ V.powersetCard (m + 1) := by
  classical exact Finset.filter_subset _ _

theorem suffixPackets_subset {V : Finset α} {m : ℕ} {J : Finset (Finset α)} :
    suffixPackets V m J ⊆ V.powersetCard (m + 1) := by
  classical exact Finset.filter_subset _ _

theorem fullPackets_subset {V : Finset α} {m : ℕ} {J : Finset (Finset α)} :
    fullPackets V m J ⊆ V.powersetCard (m + 1) := by
  classical exact Finset.filter_subset _ _

theorem emptyPackets_subset {V : Finset α} {m : ℕ} {J : Finset (Finset α)} :
    emptyPackets V m J ⊆ V.powersetCard (m + 1) := by
  classical exact Finset.filter_subset _ _

/-- A subset `J` is realizable at rank `m` on `V` if on every `(m+1)`-set `X ⊆ V`,
`packet X m ∩ J` is a lexicographic prefix or suffix of `packet X m`. -/
@[expose] def IsRealizable (V : Finset α) (m : ℕ) (J : Finset (Finset α)) : Prop :=
  ∀ X ∈ V.powersetCard (m + 1), IsLexPrefix (packet X m) J ∨ IsLexSuffix (packet X m) J

/-- The type of realizable `m`-subsets of `V.powersetCard m`. -/
@[expose] def RealizableSet (V : Finset α) (m : ℕ) : Type _ :=
  {J : Finset (Finset α) // J ⊆ V.powersetCard m ∧ IsRealizable V m J}

theorem empty_isRealizable (V : Finset α) (m : ℕ) : IsRealizable V m ∅ :=
  fun X _ ↦ Or.inl (isLexPrefix_empty (packet X m))

theorem powersetCard_isRealizable (V : Finset α) (m : ℕ) :
    IsRealizable V m (V.powersetCard m) := fun _ hX ↦
  Or.inl fun _ _ hu _ _ _ ↦ packet_subset_powersetCard hX hu

theorem packet_mem_cases {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    (hJ : IsRealizable V m J) {X : Finset α} (hX : X ∈ V.powersetCard (m + 1)) :
    X ∈ prefixPackets V m J ∨ X ∈ suffixPackets V m J ∨
      X ∈ fullPackets V m J ∨ X ∈ emptyPackets V m J := by
  classical
  by_cases hsub : packet X m ⊆ J
  · exact Or.inr (Or.inr (Or.inl (mem_fullPackets.mpr ⟨hX, hsub⟩)))
  · by_cases hdisj : Disjoint (packet X m) J
    · exact Or.inr (Or.inr (Or.inr (mem_emptyPackets.mpr ⟨hX, hdisj⟩)))
    · obtain ⟨u, huP, huJ⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨v, hvP, hvJ⟩ := Finset.not_subset.mp hsub
      rcases hJ X hX with hp | hs
      · exact Or.inl (mem_prefixPackets.mpr ⟨hX, ⟨u, Finset.mem_inter.mpr ⟨huP, huJ⟩⟩,
          ⟨v, Finset.mem_sdiff.mpr ⟨hvP, hvJ⟩⟩, hp⟩)
      · exact Or.inr (Or.inl (mem_suffixPackets.mpr ⟨hX, ⟨u, Finset.mem_inter.mpr ⟨huP, huJ⟩⟩,
          ⟨v, Finset.mem_sdiff.mpr ⟨hvP, hvJ⟩⟩, hs⟩))

theorem disjoint_prefix_suffix (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (prefixPackets V m J) (suffixPackets V m J) := by
  rw [Finset.disjoint_left]; intro X hp hs
  rw [mem_prefixPackets] at hp; rw [mem_suffixPackets] at hs
  exact not_isLexPrefix_and_isLexSuffix hp.2.1 hp.2.2.1 ⟨hp.2.2.2, hs.2.2.2⟩

theorem packet_erase_mem_of_prefix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ prefixPackets V m J) (hXne : X.Nonempty) :
    X.erase (X.max' hXne) ∈ J := by
  rw [mem_prefixPackets] at hX
  obtain ⟨u, hu⟩ := hX.2.1; rw [Finset.mem_inter] at hu
  rcases erase_max'_lexLe_of_mem_packet (Finset.mem_powersetCard.mp hX.1).2 hXne hu.1 with
    hlt | heq
  · exact hX.2.2.2 (mem_packet_erase (Finset.mem_powersetCard.mp hX.1).2 (Finset.max'_mem X hXne))
      hu.1 hlt hu.2
  · exact heq ▸ hu.2

theorem packet_erase_notMem_of_prefix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ prefixPackets V m J) (hXne : X.Nonempty) :
    X.erase (X.min' hXne) ∉ J := by
  rw [mem_prefixPackets] at hX
  obtain ⟨v, hv⟩ := hX.2.2.1; rw [Finset.mem_sdiff] at hv
  intro hm
  rcases lexLe_erase_min'_of_mem_packet (Finset.mem_powersetCard.mp hX.1).2 hXne hv.1 with
    hlt | heq
  · exact hv.2 (hX.2.2.2 hv.1
      (mem_packet_erase (Finset.mem_powersetCard.mp hX.1).2 (Finset.min'_mem X hXne)) hlt hm)
  · exact hv.2 (heq ▸ hm)

theorem packet_erase_notMem_of_suffix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ suffixPackets V m J) (hXne : X.Nonempty) :
    X.erase (X.max' hXne) ∉ J := by
  rw [mem_suffixPackets] at hX
  obtain ⟨v, hv⟩ := hX.2.2.1; rw [Finset.mem_sdiff] at hv
  intro hm
  rcases erase_max'_lexLe_of_mem_packet (Finset.mem_powersetCard.mp hX.1).2 hXne hv.1 with
    hlt | heq
  · exact hv.2 (hX.2.2.2
      (mem_packet_erase (Finset.mem_powersetCard.mp hX.1).2 (Finset.max'_mem X hXne)) hv.1 hlt hm)
  · exact hv.2 (heq ▸ hm)

theorem packet_erase_mem_of_suffix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ suffixPackets V m J) (hXne : X.Nonempty) :
    X.erase (X.min' hXne) ∈ J := by
  rw [mem_suffixPackets] at hX
  obtain ⟨u, hu⟩ := hX.2.1; rw [Finset.mem_inter] at hu
  rcases lexLe_erase_min'_of_mem_packet (Finset.mem_powersetCard.mp hX.1).2 hXne hu.1 with
    hlt | heq
  · exact hX.2.2.2 hu.1
      (mem_packet_erase (Finset.mem_powersetCard.mp hX.1).2 (Finset.min'_mem X hXne)) hlt hu.2
  · exact heq ▸ hu.2

/-! ### Complements and Subset Decompositions -/

section Complements

variable {V : Finset α} {m : ℕ} {J : Finset (Finset α)}

private lemma finset_erase_comm (a b : α) (X : Finset α) :
    (X.erase a).erase b = (X.erase b).erase a := by
  ext z; simp only [Finset.mem_erase]; tauto

private lemma packet_sdiff_nonempty_helpers {P S J : Finset (Finset α)} (hPS : P ⊆ S) :
    ((P ∩ (S \ J)).Nonempty ↔ (P \ J).Nonempty) ∧
      ((P \ (S \ J)).Nonempty ↔ (P ∩ J).Nonempty) := by
  refine ⟨⟨fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2⟩⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      Finset.mem_sdiff.mpr ⟨hPS (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩⟩⟩⟩, ?_⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨huP, hun⟩ := Finset.mem_sdiff.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨huP,
      by by_contra h; exact hun (Finset.mem_sdiff.mpr ⟨hPS huP, h⟩)⟩⟩
  · obtain ⟨huP, huJ⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huP, fun h ↦ (Finset.mem_sdiff.mp h).2 huJ⟩⟩

@[simp] theorem prefixPackets_sdiff :
    prefixPackets V m (V.powersetCard m \ J) = suffixPackets V m J := by
  ext X; simp only [mem_prefixPackets, mem_suffixPackets]
  refine and_congr_right fun hX ↦ ?_
  have hPS := packet_subset_powersetCard hX
  obtain ⟨h1, h2⟩ := packet_sdiff_nonempty_helpers (J := J) hPS
  rw [h1, h2, isLexPrefix_sdiff_iff hPS]; tauto

@[simp] theorem suffixPackets_sdiff :
    suffixPackets V m (V.powersetCard m \ J) = prefixPackets V m J := by
  ext X; simp only [mem_suffixPackets, mem_prefixPackets]
  refine and_congr_right fun hX ↦ ?_
  have hPS := packet_subset_powersetCard hX
  obtain ⟨h1, h2⟩ := packet_sdiff_nonempty_helpers (J := J) hPS
  rw [h1, h2, isLexSuffix_sdiff_iff hPS]; tauto

@[simp] theorem fullPackets_sdiff :
    fullPackets V m (V.powersetCard m \ J) = emptyPackets V m J := by
  ext X; simp only [mem_fullPackets, mem_emptyPackets]
  refine and_congr_right fun hX ↦ ?_
  rw [Finset.disjoint_left]
  exact ⟨fun h u huP huJ ↦ (Finset.mem_sdiff.mp (h huP)).2 huJ,
    fun h u huP ↦ Finset.mem_sdiff.mpr ⟨packet_subset_powersetCard hX huP, h huP⟩⟩

@[simp] theorem emptyPackets_sdiff :
    emptyPackets V m (V.powersetCard m \ J) = fullPackets V m J := by
  ext X; simp only [mem_emptyPackets, mem_fullPackets]
  refine and_congr_right fun hX ↦ ?_
  rw [Finset.disjoint_left]
  exact ⟨fun h u huP ↦ by
      by_contra hn; exact h huP (Finset.mem_sdiff.mpr ⟨packet_subset_powersetCard hX huP, hn⟩),
    fun h u huP hs ↦ (Finset.mem_sdiff.mp hs).2 (h huP)⟩

theorem isRealizable_sdiff_iff :
    IsRealizable V m (V.powersetCard m \ J) ↔ IsRealizable V m J := by
  refine forall₂_congr fun X hX ↦ ?_
  rw [isLexPrefix_sdiff_iff (packet_subset_powersetCard hX),
    isLexSuffix_sdiff_iff (packet_subset_powersetCard hX), or_comm]

theorem emptyPackets_subset_of_subset {A B : Finset (Finset α)} (hAB : A ⊆ B) :
    emptyPackets V m B ⊆ emptyPackets V m A := fun X hX ↦ by
  rw [mem_emptyPackets] at hX ⊢; exact ⟨hX.1, hX.2.mono_right hAB⟩

theorem fullPackets_subset_of_subset {A B : Finset (Finset α)} (hAB : A ⊆ B) :
    fullPackets V m A ⊆ fullPackets V m B := fun X hX ↦ by
  rw [mem_fullPackets] at hX ⊢; exact ⟨hX.1, hX.2.trans hAB⟩

theorem suffixPackets_subset_of_subset {A B : Finset (Finset α)}
    (hA : IsRealizable V m A) (hAB : A ⊆ B) :
    suffixPackets V m B ⊆ suffixPackets V m A ∪ emptyPackets V m A := fun X hX ↦ by
  rw [Finset.mem_union]
  have hXv := (mem_suffixPackets.mp hX).1
  rcases packet_mem_cases hA hXv with hAp | hAs | hAF | hA0
  · exfalso
    have hXne : X.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hXv).2]; omega)
    exact packet_erase_notMem_of_suffix hX hXne (hAB (packet_erase_mem_of_prefix hAp hXne))
  · exact Or.inl hAs
  · exfalso; rw [mem_suffixPackets] at hX; rw [mem_fullPackets] at hAF
    obtain ⟨v, hv⟩ := hX.2.2.1
    exact (Finset.mem_sdiff.mp hv).2 (hAB (hAF.2 (Finset.mem_sdiff.mp hv).1))
  · exact Or.inr hA0

theorem prefixPackets_subset_of_subset {A B : Finset (Finset α)}
    (hA : IsRealizable V m A) (hAB : A ⊆ B) :
    prefixPackets V m B ⊆ prefixPackets V m A ∪ emptyPackets V m A := fun X hX ↦ by
  rw [Finset.mem_union]
  have hXv := (mem_prefixPackets.mp hX).1
  rcases packet_mem_cases hA hXv with hAp | hAs | hAF | hA0
  · exact Or.inl hAp
  · exfalso
    have hXne : X.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hXv).2]; omega)
    exact packet_erase_notMem_of_prefix hX hXne (hAB (packet_erase_mem_of_suffix hAs hXne))
  · exfalso; rw [mem_prefixPackets] at hX; rw [mem_fullPackets] at hAF
    obtain ⟨v, hv⟩ := hX.2.2.1
    exact (Finset.mem_sdiff.mp hv).2 (hAB (hAF.2 (Finset.mem_sdiff.mp hv).1))
  · exact Or.inr hA0

theorem suffixPackets_subset_of_subset_right {A B : Finset (Finset α)}
    (hB : IsRealizable V m B) (hAB : A ⊆ B) :
    suffixPackets V m A ⊆ suffixPackets V m B ∪ fullPackets V m B := fun X hX ↦ by
  rw [Finset.mem_union]
  have hXv := (mem_suffixPackets.mp hX).1
  rcases packet_mem_cases hB hXv with hBp | hBs | hBF | hB0
  · exfalso
    have hXne : X.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hXv).2]; omega)
    exact packet_erase_notMem_of_prefix hBp hXne (hAB (packet_erase_mem_of_suffix hX hXne))
  · exact Or.inl hBs
  · exact Or.inr hBF
  · exfalso; rw [mem_suffixPackets] at hX; rw [mem_emptyPackets] at hB0
    obtain ⟨u, hu⟩ := hX.2.1; rw [Finset.mem_inter] at hu
    exact Finset.disjoint_left.mp hB0.2 hu.1 (hAB hu.2)

theorem prefixPackets_subset_of_subset_right {A B : Finset (Finset α)}
    (hB : IsRealizable V m B) (hAB : A ⊆ B) :
    prefixPackets V m A ⊆ prefixPackets V m B ∪ fullPackets V m B := fun X hX ↦ by
  rw [Finset.mem_union]
  have hXv := (mem_prefixPackets.mp hX).1
  rcases packet_mem_cases hB hXv with hBp | hBs | hBF | hB0
  · exact Or.inl hBp
  · exfalso
    have hXne : X.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hXv).2]; omega)
    exact packet_erase_notMem_of_suffix hBs hXne (hAB (packet_erase_mem_of_prefix hX hXne))
  · exact Or.inr hBF
  · exfalso; rw [mem_prefixPackets] at hX; rw [mem_emptyPackets] at hB0
    obtain ⟨u, hu⟩ := hX.2.1; rw [Finset.mem_inter] at hu
    exact Finset.disjoint_left.mp hB0.2 hu.1 (hAB hu.2)

end Complements

/-! ### Convexity Characterization and Realizability of Inversion Sets -/

section Convexity

variable {V : Finset α} {m : ℕ}

theorem isRealizable_iff_convex {U : Finset (Finset α)} :
    IsRealizable V m U ↔
      ∀ K ∈ V.powersetCard (m + 1), ∀ ⦃A B C : Finset α⦄,
        A ∈ packet K m → B ∈ packet K m → C ∈ packet K m →
        lexLt A B → lexLt B C →
        ((A ∈ U ∧ C ∈ U → B ∈ U) ∧ (B ∈ U → A ∈ U ∨ C ∈ U)) := by
  constructor
  · intro hU K hK A B C _ _ _ hAB hBC
    rcases hU K hK with hp | hs
    · exact ⟨fun ⟨_, hC⟩ ↦ hp ‹_› ‹_› hBC hC, fun hB' ↦ Or.inl (hp ‹_› ‹_› hAB hB')⟩
    · exact ⟨fun ⟨hA, _⟩ ↦ hs ‹_› ‹_› hAB hA, fun hB' ↦ Or.inr (hs ‹_› ‹_› hBC hB')⟩
  · intro hconv K hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hK).2]; omega)
    have hKc : K.card = m + 1 := (Finset.mem_powersetCard.mp hK).2
    let umin := K.erase (K.max' hKne)
    let umax := K.erase (K.min' hKne)
    have huminP : umin ∈ packet K m := mem_packet_erase hKc (Finset.max'_mem K hKne)
    have humaxP : umax ∈ packet K m := mem_packet_erase hKc (Finset.min'_mem K hKne)
    by_cases h1 : umin ∈ U <;> by_cases h2 : umax ∈ U
    · left; intro u _ hu _ _ _
      rcases erase_max'_lexLe_of_mem_packet hKc hKne hu with hmin | rfl
      · rcases lexLe_erase_min'_of_mem_packet hKc hKne hu with hmax | rfl
        · exact (hconv K hK huminP hu humaxP hmin hmax).1 ⟨h1, h2⟩
        · exact h2
      · exact h1
    · left; intro u v hu hv huv hvU
      by_contra huU
      rcases lexLe_erase_min'_of_mem_packet hKc hKne hv with hvmax | rfl
      · exact ((hconv K hK hu hv humaxP huv hvmax).2 hvU).elim huU h2
      · exact h2 hvU
    · right; intro u v hu hv huv huU
      by_contra hvU
      rcases erase_max'_lexLe_of_mem_packet hKc hKne hu with hminu | rfl
      · exact ((hconv K hK huminP hu hv hminu huv).2 huU).elim h1 hvU
      · exact h1 huU
    · have hall : ∀ u ∈ packet K m, u ∉ U := fun u hu huU ↦ by
        rcases erase_max'_lexLe_of_mem_packet hKc hKne hu with hmin | rfl
        · rcases lexLe_erase_min'_of_mem_packet hKc hKne hu with hmax | rfl
          · exact ((hconv K hK huminP hu humaxP hmin hmax).2 huU).elim h1 h2
          · exact h2 huU
        · exact h1 huU
      left; exact fun _ v _ hv _ hvU ↦ absurd hvU (hall v hv)

theorem invSet_isRealizable {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k) :
    IsRealizable V (k + 1) (invSet ρ) := by
  rw [isRealizable_iff_convex]
  intro K hK A B C hA hB hC hAB hBC
  have hKc : K.card = k + 2 := (Finset.mem_powersetCard.mp hK).2
  obtain ⟨c, hc, rfl⟩ := eq_erase_of_mem_packet hKc hA
  obtain ⟨b, hb, rfl⟩ := eq_erase_of_mem_packet hKc hB
  obtain ⟨a, ha, rfl⟩ := eq_erase_of_mem_packet hKc hC
  have hbc : b < c := (erase_lexLt_erase_iff hc hb).mp hAB
  have hab : a < b := (erase_lexLt_erase_iff hb ha).mp hBC
  have hac : a < c := lt_trans hab hbc
  have hKv := (Finset.mem_powersetCard.mp hK).1
  have hAv : K.erase c ∈ V.powersetCard (k + 1) := packet_subset_powersetCard hK hA
  have hBv : K.erase b ∈ V.powersetCard (k + 1) := packet_subset_powersetCard hK hB
  have hCv : K.erase a ∈ V.powersetCard (k + 1) := packet_subset_powersetCard hK hC
  let Xbc := (K.erase c).erase b
  let Xac := (K.erase c).erase a
  let Xab := (K.erase b).erase a
  have hc_b : c ∈ K.erase b := Finset.mem_erase.mpr ⟨hbc.ne', hc⟩
  have ha_b : a ∈ K.erase b := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
  have hb_c : b ∈ K.erase c := Finset.mem_erase.mpr ⟨hbc.ne, hb⟩
  have ha_c : a ∈ K.erase c := Finset.mem_erase.mpr ⟨hac.ne, ha⟩
  have hc_a : c ∈ K.erase a := Finset.mem_erase.mpr ⟨hac.ne', hc⟩
  have hb_a : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.ne', hb⟩
  have h1 : lexLt Xbc Xac := (erase_lexLt_erase_iff hb_c ha_c).mpr hab
  have h2 : lexLt Xbc Xab := by
    change lexLt ((K.erase c).erase b) ((K.erase b).erase a)
    rw [finset_erase_comm c b K]
    exact (erase_lexLt_erase_iff hc_b ha_b).mpr hac
  have h3 : lexLt Xac Xab := by
    change lexLt ((K.erase c).erase a) ((K.erase b).erase a)
    rw [finset_erase_comm c a K, finset_erase_comm b a K]
    exact (erase_lexLt_erase_iff hc_a hb_a).mpr hbc
  have hXbc_c : Xbc ∈ packet (K.erase c) k :=
    mem_packet_erase (Finset.mem_powersetCard.mp hAv).2 hb_c
  have hXac_c : Xac ∈ packet (K.erase c) k :=
    mem_packet_erase (Finset.mem_powersetCard.mp hAv).2 ha_c
  have hXbc_b : Xbc ∈ packet (K.erase b) k := by
    rw [show Xbc = (K.erase b).erase c from finset_erase_comm c b K]
    exact mem_packet_erase (Finset.mem_powersetCard.mp hBv).2 hc_b
  have hXab_b : Xab ∈ packet (K.erase b) k :=
    mem_packet_erase (Finset.mem_powersetCard.mp hBv).2 ha_b
  have hXac_a : Xac ∈ packet (K.erase a) k := by
    rw [show Xac = (K.erase a).erase c from finset_erase_comm c a K]
    exact mem_packet_erase (Finset.mem_powersetCard.mp hCv).2 hc_a
  have hXab_a : Xab ∈ packet (K.erase a) k := by
    rw [show Xab = (K.erase a).erase b from finset_erase_comm b a K]
    exact mem_packet_erase (Finset.mem_powersetCard.mp hCv).2 hb_a
  constructor
  · rintro ⟨hAc, hCa⟩
    by_contra hBn
    have l1 := (mem_invSet_iff_forall hk hAv).mp hAc hXbc_c hXac_c h1
    have l2 := (not_mem_invSet_iff_forall hBv).mp hBn hXbc_b hXab_b h2
    have l3 := (mem_invSet_iff_forall hk hCv).mp hCa hXac_a hXab_a h3
    exact ρ.lt_asymm l2 (ρ.lt_trans l3 l1)
  · intro hBb
    by_contra hn; push Not at hn
    have l1 := (not_mem_invSet_iff_forall hAv).mp hn.1 hXbc_c hXac_c h1
    have l2 := (mem_invSet_iff_forall hk hBv).mp hBb hXbc_b hXab_b h2
    have l3 := (not_mem_invSet_iff_forall hCv).mp hn.2 hXac_a hXab_a h3
    exact ρ.lt_asymm l2 (ρ.lt_trans l1 l3)

theorem invSetQ_isRealizable {k : ℕ} (hk : 1 ≤ k) (r : HigherBruhatOrder V k) :
    IsRealizable V (k + 1) (invSetQ r) := by
  induction r using Quotient.inductionOn with
  | h ρ => rw [invSetQ_mk]; exact invSet_isRealizable hk ρ

end Convexity

/-! ### Realizability of `J_s`, `J_p`, Interval Segmentations, and Single-Step Inclusion -/

section Segmentations

variable {V : Finset α} {m : ℕ}

/-- No `(m+2)`-set has both a full `m`-packet and an empty `m`-packet in `J`. -/
theorem not_mem_full_and_empty_in_packet {J : Finset (Finset α)}
    {X A B : Finset α} (hX : X ∈ V.powersetCard (m + 2))
    (hAP : A ∈ packet X (m + 1)) (hAF : A ∈ fullPackets V m J)
    (hBP : B ∈ packet X (m + 1)) (hB0 : B ∈ emptyPackets V m J) : False := by
  have hXc : X.card = m + 2 := (Finset.mem_powersetCard.mp hX).2
  obtain ⟨x, hx, rfl⟩ := eq_erase_of_mem_packet hXc hAP
  obtain ⟨y, hy, rfl⟩ := eq_erase_of_mem_packet hXc hBP
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hXc]; omega)
    have hzm := mem_packet_erase (k := m) (by rw [Finset.card_erase_of_mem hx, hXc]; simp) hz
    exact Finset.disjoint_left.mp (mem_emptyPackets.mp hB0).2 hzm ((mem_fullPackets.mp hAF).2 hzm)
  · have hmem := mem_packet_erase (k := m) (by rw [Finset.card_erase_of_mem hx, hXc]; simp)
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
    have hmem' : (X.erase x).erase y ∈ packet (X.erase y) m := by
      rw [finset_erase_comm x y X]
      exact mem_packet_erase (k := m) (by rw [Finset.card_erase_of_mem hy, hXc]; simp)
        (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    exact Finset.disjoint_left.mp (mem_emptyPackets.mp hB0).2 hmem'
      ((mem_fullPackets.mp hAF).2 hmem)

/-- For every `X ∈ V.powersetCard (m + 2)`, `packet X (m + 1)` is disjoint from either
`fullPackets V m J` or `emptyPackets V m J`. -/
theorem disjoint_fullPackets_emptyPackets {J : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ V.powersetCard (m + 2)) :
    Disjoint (packet X (m + 1)) (fullPackets V m J) ∨
      Disjoint (packet X (m + 1)) (emptyPackets V m J) := by
  by_contra h
  rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at h
  obtain ⟨⟨A, hAP, hAF⟩, ⟨B, hBP, hB0⟩⟩ := h
  exact not_mem_full_and_empty_in_packet hX hAP hAF hBP hB0

private lemma max'_erase_eq_of_lt {X : Finset α} {z : α} (hXne : X.Nonempty)
    (hz : z < X.max' hXne) (hYne : (X.erase z).Nonempty) :
    (X.erase z).max' hYne = X.max' hXne :=
  le_antisymm (Finset.max'_le _ _ _ fun w hw ↦ Finset.le_max' X w (Finset.erase_subset z X hw))
    (Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hz.ne', Finset.max'_mem X hXne⟩))

private lemma min'_erase_eq_of_lt {X : Finset α} {z : α} (hXne : X.Nonempty)
    (hz : X.min' hXne < z) (hYne : (X.erase z).Nonempty) :
    (X.erase z).min' hYne = X.min' hXne :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hz.ne, Finset.min'_mem X hXne⟩))
    (Finset.le_min' _ _ _ fun w hw ↦ Finset.min'_le X w (Finset.erase_subset z X hw))

/-- If `J` is realizable at rank `m`, then `suffixPackets V m J` is realizable at rank `m + 1`. -/
theorem suffixPackets_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (suffixPackets V m J) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : suffixPackets V 0 J = ∅ := by
      ext X; simp only [mem_suffixPackets, Finset.notMem_empty, iff_false, not_and]
      intro _ ⟨u, hu⟩ ⟨v, hv⟩ _
      have hu' := Finset.mem_inter.mp hu; have hv' := Finset.mem_sdiff.mp hv
      have hs1 := Finset.card_eq_zero.mp (mem_packet.mp hu'.1).2
      have hs2 := Finset.card_eq_zero.mp (mem_packet.mp hv'.1).2
      rw [hs1] at hu'; rw [hs2] at hv'; exact hv'.2 hu'.2
    rw [hemp]; exact empty_isRealizable V 1
  · rw [isRealizable_iff_convex]
    intro X hX A B C hA hB hC hAB hBC
    have hXc : X.card = m + 2 := (Finset.mem_powersetCard.mp hX).2
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc, rfl⟩ := eq_erase_of_mem_packet hXc hA
    obtain ⟨b, hb, rfl⟩ := eq_erase_of_mem_packet hXc hB
    obtain ⟨a, ha, rfl⟩ := eq_erase_of_mem_packet hXc hC
    have hbc : b < c := (erase_lexLt_erase_iff hc hb).mp hAB
    have hab : a < b := (erase_lexLt_erase_iff hb ha).mp hBC
    have hac : a < c := lt_trans hab hbc
    let xmin := X.min' hXne; let xmax := X.max' hXne
    have hmin_b : xmin < b := lt_of_le_of_lt (Finset.min'_le X a ha) hab
    have hmin_c : xmin < c := lt_trans hmin_b hbc
    have ha_max : a < xmax := lt_of_lt_of_le hac (Finset.le_max' X c hc)
    have hb_max : b < xmax := lt_of_lt_of_le hbc (Finset.le_max' X c hc)
    have hXmax_c : (X.erase xmax).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem X hXne), hXc]; simp
    have hXmin_c : (X.erase xmin).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne), hXc]; simp
    have hXmax_v : X.erase xmax ∈ V.powersetCard (m + 1) :=
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans
        (Finset.mem_powersetCard.mp hX).1, hXmax_c⟩
    have hXmin_v : X.erase xmin ∈ V.powersetCard (m + 1) :=
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans
        (Finset.mem_powersetCard.mp hX).1, hXmin_c⟩
    have hAv := packet_subset_powersetCard hX hA
    have hBv := packet_subset_powersetCard hX hB
    have hCv := packet_subset_powersetCard hX hC
    have emax_not_s : ∀ {y} (hy : y ∈ X), y < xmax →
        X.erase y ∈ suffixPackets V m J → (X.erase xmax).erase y ∉ J := fun {y} hy hlt hs ↦ by
      have hne := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, hXc]; omega)
      rw [finset_erase_comm xmax y X]; dsimp only [xmax]; rw [← max'_erase_eq_of_lt hXne hlt hne]
      exact packet_erase_notMem_of_suffix hs hne
    have emax_mem_pF : ∀ {y} (hy : y ∈ X), y < xmax →
        (X.erase y ∈ prefixPackets V m J ∨ X.erase y ∈ fullPackets V m J) →
        (X.erase xmax).erase y ∈ J := fun {y} hy hlt hpf ↦ by
      have hne := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, hXc]; omega)
      rw [finset_erase_comm xmax y X]
      rcases hpf with hp | hf
      · dsimp only [xmax]; rw [← max'_erase_eq_of_lt hXne hlt hne]
        exact packet_erase_mem_of_prefix hp hne
      · exact (mem_fullPackets.mp hf).2 (mem_packet_erase
          (by rw [Finset.card_erase_of_mem hy, hXc]; simp)
          (Finset.mem_erase.mpr ⟨hlt.ne', Finset.max'_mem X hXne⟩))
    have emin_mem_s : ∀ {y} (hy : y ∈ X), xmin < y →
        X.erase y ∈ suffixPackets V m J → (X.erase xmin).erase y ∈ J := fun {y} hy hlt hs ↦ by
      have hne := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, hXc]; omega)
      rw [finset_erase_comm xmin y X]; dsimp only [xmin]; rw [← min'_erase_eq_of_lt hXne hlt hne]
      exact packet_erase_mem_of_suffix hs hne
    have emin_not_pe : ∀ {y} (hy : y ∈ X), xmin < y →
        (X.erase y ∈ prefixPackets V m J ∨ X.erase y ∈ emptyPackets V m J) →
        (X.erase xmin).erase y ∉ J := fun {y} hy hlt hpe ↦ by
      have hne := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, hXc]; omega)
      rw [finset_erase_comm xmin y X]
      rcases hpe with hp | he
      · dsimp only [xmin]; rw [← min'_erase_eq_of_lt hXne hlt hne]
        exact packet_erase_notMem_of_prefix hp hne
      · exact fun hm ↦ Finset.disjoint_left.mp (mem_emptyPackets.mp he).2
          (mem_packet_erase (k := m) (by rw [Finset.card_erase_of_mem hy, hXc]; simp)
            (Finset.mem_erase.mpr ⟨hlt.ne, Finset.min'_mem X hXne⟩)) hm
    have hb_Xmax := Finset.mem_erase.mpr ⟨hb_max.ne, hb⟩
    have ha_Xmax := Finset.mem_erase.mpr ⟨ha_max.ne, ha⟩
    have hc_Xmin := Finset.mem_erase.mpr ⟨hmin_c.ne', hc⟩
    have hb_Xmin := Finset.mem_erase.mpr ⟨hmin_b.ne', hb⟩
    have contra_min_b_out : (X.erase xmin).erase b ∉ J → (X.erase xmin).erase c ∈ J →
        X.erase a ∈ suffixPackets V m J → False := fun hbJ hcJ hCs ↦ by
      by_cases ha_eq : a = xmin
      · exact hbJ ((mem_suffixPackets.mp (ha_eq ▸ hCs)).2.2.2
          (mem_packet_erase hXmin_c hc_Xmin) (mem_packet_erase hXmin_c hb_Xmin)
          ((erase_lexLt_erase_iff hc_Xmin hb_Xmin).mpr hbc) hcJ)
      · have ha_Xmin := Finset.mem_erase.mpr ⟨ha_eq, ha⟩
        have haJ := emin_mem_s ha (lt_of_le_of_ne (Finset.min'_le X a ha) (Ne.symm ha_eq)) hCs
        exact hbJ ((isRealizable_iff_convex.mp hJ (X.erase xmin) hXmin_v
          (mem_packet_erase hXmin_c hc_Xmin) (mem_packet_erase hXmin_c hb_Xmin)
          (mem_packet_erase hXmin_c ha_Xmin) ((erase_lexLt_erase_iff hc_Xmin hb_Xmin).mpr hbc)
          ((erase_lexLt_erase_iff hb_Xmin ha_Xmin).mpr hab)).1 ⟨hcJ, haJ⟩)
    have contra_max_b_in : (X.erase xmax).erase b ∈ J → (X.erase xmax).erase a ∉ J →
        X.erase c ∈ suffixPackets V m J → False := fun hbJ haJ hAs ↦ by
      by_cases hc_eq : c = xmax
      · exact haJ ((mem_suffixPackets.mp (hc_eq ▸ hAs)).2.2.2
          (mem_packet_erase hXmax_c hb_Xmax) (mem_packet_erase hXmax_c ha_Xmax)
          ((erase_lexLt_erase_iff hb_Xmax ha_Xmax).mpr hab) hbJ)
      · have hc_Xmax := Finset.mem_erase.mpr ⟨hc_eq, hc⟩
        have hcJ := emax_not_s hc (lt_of_le_of_ne (Finset.le_max' X c hc) hc_eq) hAs
        exact ((isRealizable_iff_convex.mp hJ (X.erase xmax) hXmax_v
          (mem_packet_erase hXmax_c hc_Xmax) (mem_packet_erase hXmax_c hb_Xmax)
          (mem_packet_erase hXmax_c ha_Xmax) ((erase_lexLt_erase_iff hc_Xmax hb_Xmax).mpr hbc)
          ((erase_lexLt_erase_iff hb_Xmax ha_Xmax).mpr hab)).2 hbJ).elim hcJ haJ
    have contra_min_b_in : (X.erase xmin).erase b ∈ J → (X.erase xmin).erase c ∉ J →
        (X.erase a ∈ prefixPackets V m J ∨ X.erase a ∈ emptyPackets V m J) → False :=
      fun hbJ hcJ hCpe ↦ by
        by_cases ha_eq : a = xmin
        · rcases ha_eq ▸ hCpe with hCp | hC0
          · exact hcJ ((mem_prefixPackets.mp hCp).2.2.2
              (mem_packet_erase hXmin_c hc_Xmin) (mem_packet_erase hXmin_c hb_Xmin)
              ((erase_lexLt_erase_iff hc_Xmin hb_Xmin).mpr hbc) hbJ)
          · exact Finset.disjoint_left.mp (mem_emptyPackets.mp hC0).2
              (mem_packet_erase hXmin_c hb_Xmin) hbJ
        · have ha_Xmin := Finset.mem_erase.mpr ⟨ha_eq, ha⟩
          have haJ := emin_not_pe ha (lt_of_le_of_ne (Finset.min'_le X a ha) (Ne.symm ha_eq)) hCpe
          exact ((isRealizable_iff_convex.mp hJ (X.erase xmin) hXmin_v
            (mem_packet_erase hXmin_c hc_Xmin) (mem_packet_erase hXmin_c hb_Xmin)
            (mem_packet_erase hXmin_c ha_Xmin) ((erase_lexLt_erase_iff hc_Xmin hb_Xmin).mpr hbc)
            ((erase_lexLt_erase_iff hb_Xmin ha_Xmin).mpr hab)).2 hbJ).elim hcJ haJ
    have contra_max_b_out : (X.erase xmax).erase b ∉ J → (X.erase xmax).erase a ∈ J →
        (X.erase c ∈ prefixPackets V m J ∨ X.erase c ∈ fullPackets V m J) → False :=
      fun hbJ haJ hApF ↦ by
        by_cases hc_eq : c = xmax
        · rcases hc_eq ▸ hApF with hAp | hAF
          · exact hbJ ((mem_prefixPackets.mp hAp).2.2.2
              (mem_packet_erase hXmax_c hb_Xmax) (mem_packet_erase hXmax_c ha_Xmax)
              ((erase_lexLt_erase_iff hb_Xmax ha_Xmax).mpr hab) haJ)
          · exact hbJ ((mem_fullPackets.mp hAF).2 (mem_packet_erase hXmax_c hb_Xmax))
        · have hc_Xmax := Finset.mem_erase.mpr ⟨hc_eq, hc⟩
          have hcJ := emax_mem_pF hc (lt_of_le_of_ne (Finset.le_max' X c hc) hc_eq) hApF
          exact hbJ ((isRealizable_iff_convex.mp hJ (X.erase xmax) hXmax_v
            (mem_packet_erase hXmax_c hc_Xmax) (mem_packet_erase hXmax_c hb_Xmax)
            (mem_packet_erase hXmax_c ha_Xmax) ((erase_lexLt_erase_iff hc_Xmax hb_Xmax).mpr hbc)
            ((erase_lexLt_erase_iff hb_Xmax ha_Xmax).mpr hab)).1 ⟨hcJ, haJ⟩)
    constructor
    · rintro ⟨hAs, hCs⟩; by_contra hBn
      rcases packet_mem_cases hJ hBv with hBp | hBs | hBF | hB0
      · exact contra_min_b_out (emin_not_pe hb hmin_b (Or.inl hBp))
          (emin_mem_s hc hmin_c hAs) hCs
      · exact hBn hBs
      · exact contra_max_b_in (emax_mem_pF hb hb_max (Or.inr hBF))
          (emax_not_s ha ha_max hCs) hAs
      · exact contra_min_b_out (emin_not_pe hb hmin_b (Or.inr hB0))
          (emin_mem_s hc hmin_c hAs) hCs
    · intro hBs; by_contra hn; push Not at hn
      have hb_not_max := emax_not_s hb hb_max hBs
      have hb_in_min := emin_mem_s hb hmin_b hBs
      rcases packet_mem_cases hJ hAv with hAp | hAs | hAF | hA0 <;>
        rcases packet_mem_cases hJ hCv with hCp | hCs | hCF | hC0
      all_goals try exact absurd hAs hn.1
      all_goals try exact absurd hCs hn.2
      all_goals try exact not_mem_full_and_empty_in_packet hX hA hAF hC hC0
      all_goals try exact not_mem_full_and_empty_in_packet hX hC hCF hA hA0
      · exact contra_min_b_in hb_in_min (emin_not_pe hc hmin_c (Or.inl hAp)) (Or.inl hCp)
      · exact contra_max_b_out hb_not_max (emax_mem_pF ha ha_max (Or.inr hCF)) (Or.inl hAp)
      · exact contra_min_b_in hb_in_min (emin_not_pe hc hmin_c (Or.inl hAp)) (Or.inr hC0)
      · exact contra_max_b_out hb_not_max (emax_mem_pF ha ha_max (Or.inl hCp)) (Or.inr hAF)
      · exact contra_max_b_out hb_not_max (emax_mem_pF ha ha_max (Or.inr hCF)) (Or.inr hAF)
      · exact contra_min_b_in hb_in_min (emin_not_pe hc hmin_c (Or.inr hA0)) (Or.inl hCp)
      · exact contra_min_b_in hb_in_min (emin_not_pe hc hmin_c (Or.inr hA0)) (Or.inr hC0)

/-- If `J` is realizable at rank `m`, then `prefixPackets V m J` is realizable at rank `m + 1`. -/
theorem prefixPackets_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (prefixPackets V m J) := by
  rw [← suffixPackets_sdiff]
  exact suffixPackets_isRealizable (isRealizable_sdiff_iff.mpr hJ)

theorem disjoint_full_prefix (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (fullPackets V m J) (prefixPackets V m J) := by
  rw [Finset.disjoint_left]; intro X hF hp
  obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hp).2.2.1
  exact (Finset.mem_sdiff.mp hv).2 ((mem_fullPackets.mp hF).2 (Finset.mem_sdiff.mp hv).1)

theorem disjoint_full_suffix (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (fullPackets V m J) (suffixPackets V m J) := by
  rw [Finset.disjoint_left]; intro X hF hs
  obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hs).2.2.1
  exact (Finset.mem_sdiff.mp hv).2 ((mem_fullPackets.mp hF).2 (Finset.mem_sdiff.mp hv).1)

theorem disjoint_empty_prefix (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (emptyPackets V m J) (prefixPackets V m J) := by
  rw [Finset.disjoint_left]; intro X h0 hp
  obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hp).2.1
  exact Finset.disjoint_left.mp (mem_emptyPackets.mp h0).2
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2

theorem disjoint_empty_suffix (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (emptyPackets V m J) (suffixPackets V m J) := by
  rw [Finset.disjoint_left]; intro X h0 hs
  obtain ⟨u, hu⟩ := (mem_suffixPackets.mp hs).2.1
  exact Finset.disjoint_left.mp (mem_emptyPackets.mp h0).2
    (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2

theorem disjoint_full_empty (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    Disjoint (fullPackets V m J) (emptyPackets V m J) := by
  rw [Finset.disjoint_left]; intro X hF h0
  have hXc := (Finset.mem_powersetCard.mp (mem_fullPackets.mp hF).1).2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hm := mem_packet_erase hXc hx
  exact Finset.disjoint_left.mp (mem_emptyPackets.mp h0).2 hm ((mem_fullPackets.mp hF).2 hm)

private lemma isLexSuffix_empty_of_disj {P S : Finset (Finset α)} (hd : Disjoint P S) :
    IsLexSuffix P S := fun _ _ hu _ _ huS ↦
  absurd huS (Finset.disjoint_left.mp hd hu)

private lemma isLexPrefix_empty_of_disj {P S : Finset (Finset α)} (hd : Disjoint P S) :
    IsLexPrefix P S := fun _ _ _ hv _ hvS ↦
  absurd hvS (Finset.disjoint_left.mp hd hv)

/-- Interval segmentation of a `(m + 1)`-packet for a realizable `m`-set `J`. -/
theorem packet_segmentation {J : Finset (Finset α)} (hJ : IsRealizable V m J)
    {X : Finset α} (hX : X ∈ V.powersetCard (m + 2)) :
    (Disjoint (packet X (m + 1)) (emptyPackets V m J) ∨
        Disjoint (packet X (m + 1)) (fullPackets V m J)) ∧
      ((IsLexPrefix (packet X (m + 1)) (suffixPackets V m J) ∧
          IsLexSuffix (packet X (m + 1)) (prefixPackets V m J)) ∨
        (IsLexPrefix (packet X (m + 1)) (prefixPackets V m J) ∧
          IsLexSuffix (packet X (m + 1)) (suffixPackets V m J))) := by
  refine ⟨(disjoint_fullPackets_emptyPackets hX).symm, ?_⟩
  have hXne : X.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hX).2]; omega)
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hs := suffixPackets_isRealizable hJ X hX
  have hp := prefixPackets_isRealizable hJ X hX
  by_cases hsn : Disjoint (packet X (m + 1)) (suffixPackets V m J)
  · rcases hp with hpp | hps
    · exact Or.inr ⟨hpp, isLexSuffix_empty_of_disj hsn⟩
    · exact Or.inl ⟨isLexPrefix_empty_of_disj hsn, hps⟩
  · by_cases hpn : Disjoint (packet X (m + 1)) (prefixPackets V m J)
    · rcases hs with hsp | hss
      · exact Or.inl ⟨hsp, isLexSuffix_empty_of_disj hpn⟩
      · exact Or.inr ⟨isLexPrefix_empty_of_disj hpn, hss⟩
    · obtain ⟨us, husP, hus⟩ := Finset.not_disjoint_iff.mp hsn
      obtain ⟨up, hupP, hup⟩ := Finset.not_disjoint_iff.mp hpn
      have hmin : ∀ (S : Finset (Finset α)), IsLexPrefix (packet X (m + 1)) S →
          ∀ u ∈ packet X (m + 1), u ∈ S → X.erase (X.max' hXne) ∈ S :=
        fun S hpref u hu huS ↦ by
          rcases erase_max'_lexLe_of_mem_packet hXc hXne hu with hlt | heq
          · exact hpref (mem_packet_erase hXc (Finset.max'_mem X hXne)) hu hlt huS
          · exact heq ▸ huS
      have hmax : ∀ (S : Finset (Finset α)), IsLexSuffix (packet X (m + 1)) S →
          ∀ u ∈ packet X (m + 1), u ∈ S → X.erase (X.min' hXne) ∈ S :=
        fun S hsuf u hu huS ↦ by
          rcases lexLe_erase_min'_of_mem_packet hXc hXne hu with hlt | heq
          · exact hsuf hu (mem_packet_erase hXc (Finset.min'_mem X hXne)) hlt huS
          · exact heq ▸ huS
      rcases hs with hsp | hss <;> rcases hp with hpp | hps
      · exact absurd (hmin _ hsp us husP hus) (Finset.disjoint_left.mp
          (disjoint_prefix_suffix V m J) (hmin _ hpp up hupP hup))
      · exact Or.inl ⟨hsp, hps⟩
      · exact Or.inr ⟨hpp, hss⟩
      · exact absurd (hmax _ hss us husP hus) (Finset.disjoint_left.mp
          (disjoint_prefix_suffix V m J) (hmax _ hps up hupP hup))

/-- If `J` is realizable at rank `m`, then `suffixPackets V m J ∪ fullPackets V m J` is realizable
at rank `m + 1`. -/
theorem union_suffix_full_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (suffixPackets V m J ∪ fullPackets V m J) := by
  intro X hX
  obtain ⟨hEF, ⟨hsp, hps⟩ | ⟨hpp, hss⟩⟩ := packet_segmentation hJ hX
  · left; intro u v hu hv huv hvU
    have hvp : v ∉ prefixPackets V m J := fun hp ↦
      (Finset.mem_union.mp hvU).elim (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J) hp)
        (Finset.disjoint_left.mp (disjoint_full_prefix V m J) · hp)
    have hup : u ∉ prefixPackets V m J := fun hp ↦ hvp (hps hu hv huv hp)
    rcases packet_mem_cases hJ (packet_subset_powersetCard hX hu) with hp | hs | hF | h0
    · exact absurd hp hup
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ hF
    · exact hEF.elim (fun h ↦ absurd h0 (Finset.disjoint_left.mp h hu)) fun h ↦ by
        rcases Finset.mem_union.mp hvU with hs | hF
        · exact absurd (hsp hu hv huv hs)
            (Finset.disjoint_left.mp (disjoint_empty_suffix V m J) h0)
        · exact absurd hF (Finset.disjoint_left.mp h hv)
  · right; intro u v hu hv huv huU
    have hup : u ∉ prefixPackets V m J := fun hp ↦
      (Finset.mem_union.mp huU).elim (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J) hp)
        (Finset.disjoint_left.mp (disjoint_full_prefix V m J) · hp)
    have hvp : v ∉ prefixPackets V m J := fun hp ↦ hup (hpp hu hv huv hp)
    rcases packet_mem_cases hJ (packet_subset_powersetCard hX hv) with hp | hs | hF | h0
    · exact absurd hp hvp
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ hF
    · exact hEF.elim (fun h ↦ absurd h0 (Finset.disjoint_left.mp h hv)) fun h ↦ by
        rcases Finset.mem_union.mp huU with hs | hF
        · exact absurd (hss hu hv huv hs)
            (Finset.disjoint_left.mp (disjoint_empty_suffix V m J) h0)
        · exact absurd hF (Finset.disjoint_left.mp h hu)

/-- If `J` is realizable at rank `m`, then `prefixPackets V m J ∪ emptyPackets V m J` is
realizable at rank `m + 1`. -/
theorem union_prefix_empty_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (prefixPackets V m J ∪ emptyPackets V m J) := by
  have heq : prefixPackets V m J ∪ emptyPackets V m J =
      V.powersetCard (m + 1) \ (suffixPackets V m J ∪ fullPackets V m J) := by
    ext X; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hp | h0)
      · exact ⟨(mem_prefixPackets.mp hp).1, fun h ↦ h.elim
          (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J) hp)
          (Finset.disjoint_left.mp (disjoint_full_prefix V m J) · hp)⟩
      · exact ⟨(mem_emptyPackets.mp h0).1, fun h ↦ h.elim
          (Finset.disjoint_left.mp (disjoint_empty_suffix V m J) h0)
          (Finset.disjoint_left.mp (disjoint_full_empty V m J) · h0)⟩
    · rintro ⟨hX, hnot⟩
      rcases packet_mem_cases hJ hX with hp | hs | hF | h0
      · exact Or.inl hp
      · exact absurd (Or.inl hs) hnot
      · exact absurd (Or.inr hF) hnot
      · exact Or.inr h0
  rw [heq, isRealizable_sdiff_iff]
  exact union_suffix_full_isRealizable hJ

/-- If `J` is realizable at rank `m`, then `prefixPackets V m J ∪ fullPackets V m J` is realizable
at rank `m + 1`. -/
theorem union_prefix_full_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (prefixPackets V m J ∪ fullPackets V m J) := by
  intro X hX
  obtain ⟨hEF, ⟨hsp, hps⟩ | ⟨hpp, hss⟩⟩ := packet_segmentation hJ hX
  · right; intro u v hu hv huv huU
    have hus : u ∉ suffixPackets V m J := fun hs ↦
      (Finset.mem_union.mp huU).elim
        (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J).symm hs)
        (Finset.disjoint_left.mp (disjoint_full_suffix V m J) · hs)
    have hvs : v ∉ suffixPackets V m J := fun hs ↦ hus (hsp hu hv huv hs)
    rcases packet_mem_cases hJ (packet_subset_powersetCard hX hv) with hp | hs | hF | h0
    · exact Finset.mem_union_left _ hp
    · exact absurd hs hvs
    · exact Finset.mem_union_right _ hF
    · exact hEF.elim (fun h ↦ absurd h0 (Finset.disjoint_left.mp h hv)) fun h ↦ by
        rcases Finset.mem_union.mp huU with hp | hF
        · exact absurd (hps hu hv huv hp)
            (Finset.disjoint_left.mp (disjoint_empty_prefix V m J) h0)
        · exact absurd hF (Finset.disjoint_left.mp h hu)
  · left; intro u v hu hv huv hvU
    have hvs : v ∉ suffixPackets V m J := fun hs ↦
      (Finset.mem_union.mp hvU).elim
        (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J).symm hs)
        (Finset.disjoint_left.mp (disjoint_full_suffix V m J) · hs)
    have hus : u ∉ suffixPackets V m J := fun hs ↦ hvs (hss hu hv huv hs)
    rcases packet_mem_cases hJ (packet_subset_powersetCard hX hu) with hp | hs | hF | h0
    · exact Finset.mem_union_left _ hp
    · exact absurd hs hus
    · exact Finset.mem_union_right _ hF
    · exact hEF.elim (fun h ↦ absurd h0 (Finset.disjoint_left.mp h hu)) fun h ↦ by
        rcases Finset.mem_union.mp hvU with hp | hF
        · exact absurd (hpp hu hv huv hp)
            (Finset.disjoint_left.mp (disjoint_empty_prefix V m J) h0)
        · exact absurd hF (Finset.disjoint_left.mp h hv)

/-- If `J` is realizable at rank `m`, then `suffixPackets V m J ∪ emptyPackets V m J` is
realizable at rank `m + 1`. -/
theorem union_suffix_empty_isRealizable {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    IsRealizable V (m + 1) (suffixPackets V m J ∪ emptyPackets V m J) := by
  have heq : suffixPackets V m J ∪ emptyPackets V m J =
      V.powersetCard (m + 1) \ (prefixPackets V m J ∪ fullPackets V m J) := by
    ext X; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hs | h0)
      · exact ⟨(mem_suffixPackets.mp hs).1, fun h ↦ h.elim
          (Finset.disjoint_left.mp (disjoint_prefix_suffix V m J).symm hs)
          (Finset.disjoint_left.mp (disjoint_full_suffix V m J) · hs)⟩
      · exact ⟨(mem_emptyPackets.mp h0).1, fun h ↦ h.elim
          (Finset.disjoint_left.mp (disjoint_empty_prefix V m J) h0)
          (Finset.disjoint_left.mp (disjoint_full_empty V m J) · h0)⟩
    · rintro ⟨hX, hnot⟩
      rcases packet_mem_cases hJ hX with hp | hs | hF | h0
      · exact absurd (Or.inl hp) hnot
      · exact Or.inl hs
      · exact absurd (Or.inr hF) hnot
      · exact Or.inr h0
  rw [heq, isRealizable_sdiff_iff]
  exact union_prefix_full_isRealizable hJ

private lemma min_lt_max_of_card_add_two {X : Finset α} {m : ℕ} (hXc : X.card = m + 2)
    (hXne : X.Nonempty) : X.min' hXne < X.max' hXne := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  rcases lt_trichotomy x y with h | rfl | h
  · exact lt_of_le_of_lt (Finset.min'_le X x hx) (lt_of_lt_of_le h (Finset.le_max' X y hy))
  · exact absurd rfl hxy
  · exact lt_of_le_of_lt (Finset.min'_le X y hy) (lt_of_lt_of_le h (Finset.le_max' X x hx))

/-- Forbidden two-piece segmentation `(P_X ∩ J_F <_{lex} P_X ∩ J_s)`. -/
theorem forbidden_seg_full_suffix {J : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ V.powersetCard (m + 2))
    (hsub : packet X (m + 1) ⊆ fullPackets V m J ∪ suffixPackets V m J)
    (hF : (packet X (m + 1) ∩ fullPackets V m J).Nonempty)
    (hs : (packet X (m + 1) ∩ suffixPackets V m J).Nonempty)
    (hlt : ∀ u ∈ packet X (m + 1) ∩ fullPackets V m J,
      ∀ v ∈ packet X (m + 1) ∩ suffixPackets V m J, lexLt u v) : False := by
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have uminP := mem_packet_erase hXc (Finset.max'_mem X hXne)
  have umaxP := mem_packet_erase hXc (Finset.min'_mem X hXne)
  have uminF : X.erase (X.max' hXne) ∈ fullPackets V m J := by
    rcases Finset.mem_union.mp (hsub uminP) with h | h
    · exact h
    · obtain ⟨u, hu⟩ := hF; rw [Finset.mem_inter] at hu
      rcases erase_max'_lexLe_of_mem_packet hXc hXne hu.1 with hlt' | heq
      · exact absurd (hlt u (Finset.mem_inter.mpr hu) _ (Finset.mem_inter.mpr ⟨uminP, h⟩))
          fun hl ↦ isStrictTotalOrder_lexLt.irrefl _ (isStrictTotalOrder_lexLt.trans _ _ _ hlt' hl)
      · exact absurd heq.symm (fun he ↦ Finset.disjoint_left.mp (disjoint_full_suffix V m J)
          hu.2 (he ▸ h))
  have umaxs : X.erase (X.min' hXne) ∈ suffixPackets V m J := by
    rcases Finset.mem_union.mp (hsub umaxP) with h | h
    · obtain ⟨v, hv⟩ := hs; rw [Finset.mem_inter] at hv
      rcases lexLe_erase_min'_of_mem_packet hXc hXne hv.1 with hlt' | heq
      · exact absurd (hlt _ (Finset.mem_inter.mpr ⟨umaxP, h⟩) v (Finset.mem_inter.mpr hv))
          fun hl ↦ isStrictTotalOrder_lexLt.irrefl _ (isStrictTotalOrder_lexLt.trans _ _ _ hlt' hl)
      · exact absurd heq (fun he ↦ Finset.disjoint_left.mp (disjoint_full_suffix V m J)
          h (he ▸ hv.2))
    · exact h
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have hsm := (mem_suffixPackets.mp umaxs).2
    obtain ⟨a, ha⟩ := hsm.1; rw [Finset.mem_inter] at ha
    obtain ⟨b, hb⟩ := hsm.2.1; rw [Finset.mem_sdiff] at hb
    have h1 := Finset.card_eq_zero.mp (mem_packet.mp ha.1).2
    have h2 := Finset.card_eq_zero.mp (mem_packet.mp hb.1).2
    rw [h1] at ha; rw [h2] at hb; exact hb.2 ha.2
  · have hmin_lt_max := min_lt_max_of_card_add_two hXc hXne
    have hne2 : (X.erase (X.min' hXne)).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne), hXc]; omega)
    have hin : (X.erase (X.max' hXne)).erase (X.min' hXne) ∈ J := (mem_fullPackets.mp uminF).2
      (mem_packet_erase (mem_packet.mp uminP).2
        (Finset.mem_erase.mpr ⟨hmin_lt_max.ne, Finset.min'_mem X hXne⟩))
    have hout : (X.erase (X.min' hXne)).erase (X.max' hXne) ∉ J := by
      rw [← max'_erase_eq_of_lt hXne hmin_lt_max hne2]
      exact packet_erase_notMem_of_suffix umaxs hne2
    exact hout (by rwa [finset_erase_comm])

/-- Forbidden two-piece segmentation `(P_X ∩ J_p <_{lex} P_X ∩ J_F)`. -/
theorem forbidden_seg_prefix_full {J : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ V.powersetCard (m + 2))
    (hsub : packet X (m + 1) ⊆ prefixPackets V m J ∪ fullPackets V m J)
    (hp : (packet X (m + 1) ∩ prefixPackets V m J).Nonempty)
    (hF : (packet X (m + 1) ∩ fullPackets V m J).Nonempty)
    (hlt : ∀ u ∈ packet X (m + 1) ∩ prefixPackets V m J,
      ∀ v ∈ packet X (m + 1) ∩ fullPackets V m J, lexLt u v) : False := by
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have uminP := mem_packet_erase hXc (Finset.max'_mem X hXne)
  have umaxP := mem_packet_erase hXc (Finset.min'_mem X hXne)
  have uminp : X.erase (X.max' hXne) ∈ prefixPackets V m J := by
    rcases Finset.mem_union.mp (hsub uminP) with h | h
    · exact h
    · obtain ⟨u, hu⟩ := hp; rw [Finset.mem_inter] at hu
      rcases erase_max'_lexLe_of_mem_packet hXc hXne hu.1 with hlt' | heq
      · exact absurd (hlt u (Finset.mem_inter.mpr hu) _ (Finset.mem_inter.mpr ⟨uminP, h⟩))
          fun hl ↦ isStrictTotalOrder_lexLt.irrefl _ (isStrictTotalOrder_lexLt.trans _ _ _ hlt' hl)
      · exact absurd heq.symm (fun he ↦ Finset.disjoint_left.mp (disjoint_full_prefix V m J)
          h (he ▸ hu.2))
  have umaxF : X.erase (X.min' hXne) ∈ fullPackets V m J := by
    rcases Finset.mem_union.mp (hsub umaxP) with h | h
    · obtain ⟨v, hv⟩ := hF; rw [Finset.mem_inter] at hv
      rcases lexLe_erase_min'_of_mem_packet hXc hXne hv.1 with hlt' | heq
      · exact absurd (hlt _ (Finset.mem_inter.mpr ⟨umaxP, h⟩) v (Finset.mem_inter.mpr hv))
          fun hl ↦ isStrictTotalOrder_lexLt.irrefl _ (isStrictTotalOrder_lexLt.trans _ _ _ hlt' hl)
      · exact absurd heq (fun he ↦ Finset.disjoint_left.mp (disjoint_full_prefix V m J)
          hv.2 (he ▸ h))
    · exact h
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have hpm := (mem_prefixPackets.mp uminp).2
    obtain ⟨a, ha⟩ := hpm.1; rw [Finset.mem_inter] at ha
    obtain ⟨b, hb⟩ := hpm.2.1; rw [Finset.mem_sdiff] at hb
    have h1 := Finset.card_eq_zero.mp (mem_packet.mp ha.1).2
    have h2 := Finset.card_eq_zero.mp (mem_packet.mp hb.1).2
    rw [h1] at ha; rw [h2] at hb; exact hb.2 ha.2
  · have hmin_lt_max := min_lt_max_of_card_add_two hXc hXne
    have hne1 : (X.erase (X.max' hXne)).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.max'_mem X hXne), hXc]; omega)
    have hin : (X.erase (X.min' hXne)).erase (X.max' hXne) ∈ J := (mem_fullPackets.mp umaxF).2
      (mem_packet_erase (mem_packet.mp umaxP).2
        (Finset.mem_erase.mpr ⟨hmin_lt_max.ne', Finset.max'_mem X hXne⟩))
    have hout : (X.erase (X.max' hXne)).erase (X.min' hXne) ∉ J := by
      rw [← min'_erase_eq_of_lt hXne hmin_lt_max hne1]
      exact packet_erase_notMem_of_prefix uminp hne1
    exact hout (by rwa [finset_erase_comm])

/-- Forbidden two-piece segmentation `(P_X ∩ J_s <_{lex} P_X ∩ J_∅)`. -/
theorem forbidden_seg_suffix_empty {J : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ V.powersetCard (m + 2))
    (hsub : packet X (m + 1) ⊆ suffixPackets V m J ∪ emptyPackets V m J)
    (hs : (packet X (m + 1) ∩ suffixPackets V m J).Nonempty)
    (h0 : (packet X (m + 1) ∩ emptyPackets V m J).Nonempty)
    (hlt : ∀ u ∈ packet X (m + 1) ∩ suffixPackets V m J,
      ∀ v ∈ packet X (m + 1) ∩ emptyPackets V m J, lexLt u v) : False := by
  have h1 := forbidden_seg_prefix_full (J := V.powersetCard m \ J) hX
  simp only [prefixPackets_sdiff, fullPackets_sdiff] at h1
  exact h1 hsub hs h0 hlt

/-- Forbidden two-piece segmentation `(P_X ∩ J_∅ <_{lex} P_X ∩ J_p)`. -/
theorem forbidden_seg_empty_prefix {J : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ V.powersetCard (m + 2))
    (hsub : packet X (m + 1) ⊆ emptyPackets V m J ∪ prefixPackets V m J)
    (h0 : (packet X (m + 1) ∩ emptyPackets V m J).Nonempty)
    (hp : (packet X (m + 1) ∩ prefixPackets V m J).Nonempty)
    (hlt : ∀ u ∈ packet X (m + 1) ∩ emptyPackets V m J,
      ∀ v ∈ packet X (m + 1) ∩ prefixPackets V m J, lexLt u v) : False := by
  have h1 := forbidden_seg_full_suffix (J := V.powersetCard m \ J) hX
  simp only [fullPackets_sdiff, suffixPackets_sdiff] at h1
  exact h1 hsub h0 hp hlt

/-- No `(m + 2)`-set is full in `suffixPackets V m J`. -/
theorem fullPackets_suffixPackets_eq_empty (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    fullPackets V (m + 1) (suffixPackets V m J) = ∅ := by
  ext X; simp only [mem_fullPackets, Finset.notMem_empty, iff_false, not_and]
  intro hX hsub
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := hsub (mem_packet_erase hXc (Finset.max'_mem X hXne))
  have h2 := hsub (mem_packet_erase hXc (Finset.min'_mem X hXne))
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have hsm := (mem_suffixPackets.mp h1).2
    obtain ⟨a, ha⟩ := hsm.1; rw [Finset.mem_inter] at ha
    obtain ⟨b, hb⟩ := hsm.2.1; rw [Finset.mem_sdiff] at hb
    have ha0 := Finset.card_eq_zero.mp (mem_packet.mp ha.1).2
    have hb0 := Finset.card_eq_zero.mp (mem_packet.mp hb.1).2
    rw [ha0] at ha; rw [hb0] at hb; exact hb.2 ha.2
  · have hmin_lt_max := min_lt_max_of_card_add_two hXc hXne
    have hne1 : (X.erase (X.max' hXne)).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.max'_mem X hXne), hXc]; omega)
    have hne2 : (X.erase (X.min' hXne)).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne), hXc]; omega)
    have hin : (X.erase (X.max' hXne)).erase (X.min' hXne) ∈ J := by
      rw [← min'_erase_eq_of_lt hXne hmin_lt_max hne1]
      exact packet_erase_mem_of_suffix h1 hne1
    have hout : (X.erase (X.min' hXne)).erase (X.max' hXne) ∉ J := by
      rw [← max'_erase_eq_of_lt hXne hmin_lt_max hne2]
      exact packet_erase_notMem_of_suffix h2 hne2
    exact hout (by rwa [finset_erase_comm])

/-- If `U' ⊆ suffixPackets V m J ∪ fullPackets V m J`, then `fullPackets V (m + 1) U'` and
`suffixPackets V (m + 1) (suffixPackets V m J)` are disjoint. -/
theorem disjoint_fullPackets_suffixPackets_suffixPackets {J U' : Finset (Finset α)}
    (hhi : U' ⊆ suffixPackets V m J ∪ fullPackets V m J) :
    Disjoint (fullPackets V (m + 1) U') (suffixPackets V (m + 1) (suffixPackets V m J)) := by
  rw [Finset.disjoint_left]; intro X hF hs
  have hX := (mem_fullPackets.mp hF).1
  have hPsub : packet X (m + 1) ⊆ fullPackets V m J ∪ suffixPackets V m J :=
    ((mem_fullPackets.mp hF).2.trans hhi).trans (Finset.union_comm _ _).subset
  have hsn := (mem_suffixPackets.mp hs).2.1
  have hFn : (packet X (m + 1) ∩ fullPackets V m J).Nonempty := by
    obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hs).2.2.1; rw [Finset.mem_sdiff] at hv
    exact ⟨v, Finset.mem_inter.mpr
      ⟨hv.1, (Finset.mem_union.mp (hhi ((mem_fullPackets.mp hF).2 hv.1))).resolve_left hv.2⟩⟩
  exact forbidden_seg_full_suffix hX hPsub hFn hsn fun u hu v hv ↦ by
    rw [Finset.mem_inter] at hu hv
    rcases lexLt_trichotomous u v with h | rfl | h
    · exact h
    · exact absurd hu.2 (Finset.disjoint_left.mp (disjoint_full_suffix V m J).symm hv.2)
    · exact absurd hu.2 (Finset.disjoint_left.mp (disjoint_full_suffix V m J).symm
        ((mem_suffixPackets.mp hs).2.2.2 hv.1 hu.1 h hv.2))

/-! ### Single-Step Inclusion Order on `RealizableSet` -/

/-- Single-step cover `U₁ ⊏ U₂` on `RealizableSet V m`: `U₂ = insert X U₁` with `X ∉ U₁`. -/
@[expose] def SingleStepCov {V : Finset α} {m : ℕ} (U₁ U₂ : RealizableSet V m) : Prop :=
  U₁.val ⊆ U₂.val ∧ U₂.val.card = U₁.val.card + 1

theorem singleStepCov_iff {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m} :
    SingleStepCov U₁ U₂ ↔ ∃ X ∈ V.powersetCard m, X ∉ U₁.val ∧ U₂.val = insert X U₁.val := by
  constructor
  · rintro ⟨hsub, hcard⟩
    have hne : (U₂.val \ U₁.val).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
      have := Finset.card_le_card h; omega
    obtain ⟨X, hX⟩ := hne; rw [Finset.mem_sdiff] at hX
    refine ⟨X, U₂.property.1 hX.1, hX.2,
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset hX.1 hsub) ?_).symm⟩
    rw [Finset.card_insert_of_notMem hX.2, hcard]
  · rintro ⟨X, _, hnot, heq⟩
    exact ⟨by rw [heq]; exact Finset.subset_insert _ _,
      by rw [heq, Finset.card_insert_of_notMem hnot]⟩

/-- Single-step inclusion partial order on `RealizableSet V m`. -/
@[expose] def SingleStepLE {V : Finset α} {m : ℕ} (U₁ U₂ : RealizableSet V m) : Prop :=
  Relation.ReflTransGen SingleStepCov U₁ U₂

theorem singleStepLE_refl {V : Finset α} {m : ℕ} (U : RealizableSet V m) : SingleStepLE U U :=
  Relation.ReflTransGen.refl

theorem singleStepLE_trans {V : Finset α} {m : ℕ} {U₁ U₂ U₃ : RealizableSet V m}
    (h1 : SingleStepLE U₁ U₂) (h2 : SingleStepLE U₂ U₃) : SingleStepLE U₁ U₃ :=
  Relation.ReflTransGen.trans h1 h2

/-- Single-step inclusion implies subset inclusion. -/
theorem subset_of_singleStepLE {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m}
    (h : SingleStepLE U₁ U₂) : U₁.val ⊆ U₂.val := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact ih.trans hstep.1

theorem singleStepLE_antisymm {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m}
    (h1 : SingleStepLE U₁ U₂) (h2 : SingleStepLE U₂ U₁) : U₁ = U₂ :=
  Subtype.ext (Finset.Subset.antisymm (subset_of_singleStepLE h1) (subset_of_singleStepLE h2))

instance instPartialOrderRealizableSet {V : Finset α} {m : ℕ} :
    PartialOrder (RealizableSet V m) where
  le := SingleStepLE
  le_refl := singleStepLE_refl
  le_trans _ _ _ := singleStepLE_trans
  le_antisymm _ _ := singleStepLE_antisymm

@[simp]
theorem le_realizableSet_iff {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m} :
    U₁ ≤ U₂ ↔ SingleStepLE U₁ U₂ := Iff.rfl

end Segmentations

end Realizability

end HigherBruhat
