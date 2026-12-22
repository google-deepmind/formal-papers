module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.GrundyDomination.KForcing
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# k-Grundy Domination Parameters and Comparison Inequalities

Reusable foundations for the four $k$-Grundy domination parameters on simple graphs:
$k$-Grundy domination $\gamma_{\mathrm{gr}}^k(G)$, $k$-$L$-Grundy domination
$\gamma_{\mathrm{gr}}^{L, k}(G)$, $k$-$Z$-Grundy domination $\gamma_{\mathrm{gr}}^{Z, k}(G)$, and
total $k$-Grundy domination $\gamma_{\mathrm{gr}}^{t, k}(G)$, together with their $k = 0$ and
$k = 1$ specializations, isomorphism invariance, monotonicity in $k$, and unconditional comparison
chains.

## Main declarations

- **Footprints & sequences**: `SimpleGraph.kGrundyFootprint`, `SimpleGraph.kLGrundyFootprint`,
  `SimpleGraph.kZGrundyFootprint`, `SimpleGraph.kTGrundyFootprint`, `SimpleGraph.IsKGrundySeq`,
  `SimpleGraph.IsKLGrundySeq`, `SimpleGraph.IsKZGrundySeq`, `SimpleGraph.IsKTGrundySeq`,
  `k = 1` equivalences, isomorphism invariance, and nontrivial witnesses on `pathGraph 3` and
  `⊤ : SimpleGraph (Fin 3)`.
- **Domination numbers & comparisons**: `SimpleGraph.kGrundyDominationNumber`,
  `SimpleGraph.kLGrundyDominationNumber`, `SimpleGraph.kZGrundyDominationNumber`,
  `SimpleGraph.kTGrundyDominationNumber`, `k = 1` bridges to `grundyDominationNumber`,
  `zGrundyDominationNumber`, and `totalGrundyDominationNumber`, monotonicity in $k$, and
  unconditional comparison inequalities.

## References

* Rebekah Herrman, Stephen G. Z. Smith, *Extending Grundy domination to $k$-Grundy domination*,
  arXiv:2212.09861 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Internal k-Neighborhood-Sequence Engine -/

section SeqKEngine

variable {V W : Type*}

private def kSeqFootprint (Nout Nin : V → Set V) (k : ℕ) (S : List V) (i : Fin S.length) :
    Set V :=
  {v | v ∈ Nout S[i] ∧ ({j : Fin S.length | j < i ∧ v ∈ Nin S[j]}).ncard < k}

private def IsKSeqGrundy (Nout Nin : V → Set V) (k : ℕ) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (kSeqFootprint Nout Nin k S i).Nonempty

private noncomputable def kSeqGrundyNum (Nout Nin : V → Set V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, IsKSeqGrundy Nout Nin k S ∧ S.length = m}

private lemma mem_kSeqFootprint_iff (Nout Nin : V → Set V) (k : ℕ) (S : List V)
    (i : Fin S.length) (v : V) :
    v ∈ kSeqFootprint Nout Nin k S i ↔
      v ∈ Nout S[i] ∧ ({j : Fin S.length | j < i ∧ v ∈ Nin S[j]}).ncard < k := Iff.rfl

private lemma kSeqFootprint_mono_k {Nout Nin : V → Set V} {k m : ℕ} (hkm : k ≤ m)
    (S : List V) (i : Fin S.length) :
    kSeqFootprint Nout Nin k S i ⊆ kSeqFootprint Nout Nin m S i :=
  fun _ hv ↦ ⟨hv.1, lt_of_lt_of_le hv.2 hkm⟩

private lemma kSeqFootprint_mono_nbhd {Nout₁ Nout₂ Nin₁ Nin₂ : V → Set V}
    (hout : ∀ v, Nout₁ v ⊆ Nout₂ v) (hin : ∀ v, Nin₂ v ⊆ Nin₁ v)
    (k : ℕ) (S : List V) (i : Fin S.length) :
    kSeqFootprint Nout₁ Nin₁ k S i ⊆ kSeqFootprint Nout₂ Nin₂ k S i := fun v hv ↦ by
  have hle : ({j : Fin S.length | j < i ∧ v ∈ Nin₂ S[j]}).ncard ≤
      ({j : Fin S.length | j < i ∧ v ∈ Nin₁ S[j]}).ncard :=
    Set.ncard_le_ncard (fun j ⟨h1, h2⟩ ↦ ⟨h1, hin S[j] h2⟩) (Set.toFinite _)
  exact ⟨hout S[i] hv.1, lt_of_le_of_lt hle hv.2⟩

private lemma kSeqFootprint_zero (Nout Nin : V → Set V) (S : List V) (i : Fin S.length) :
    kSeqFootprint Nout Nin 0 S i = ∅ := by ext v; simp [mem_kSeqFootprint_iff]

private lemma kSeqFootprint_one_eq_sdiff (Nout Nin : V → Set V) (S : List V) (i : Fin S.length) :
    kSeqFootprint Nout Nin 1 S i =
      Nout S[i] \ ⋃ (j : Fin S.length) (_ : j < i), Nin S[j] := by
  ext v
  simp only [mem_kSeqFootprint_iff, Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and, Set.mem_sdiff,
    Set.mem_iUnion, exists_prop, not_exists]

private lemma isKSeqGrundy_nil (Nout Nin : V → Set V) (k : ℕ) : IsKSeqGrundy Nout Nin k [] :=
  ⟨List.nodup_nil, fun i ↦ Fin.elim0 i⟩

private lemma isKSeqGrundy_zero_iff (Nout Nin : V → Set V) (S : List V) :
    IsKSeqGrundy Nout Nin 0 S ↔ S = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isKSeqGrundy_nil Nout Nin 0⟩
  by_contra hne; obtain ⟨v, hv⟩ := h.2 ⟨0, List.length_pos_of_ne_nil hne⟩
  rw [kSeqFootprint_zero] at hv; exact hv

private lemma isKSeqGrundy_singleton_iff (Nout Nin : V → Set V) (k : ℕ) (v : V) :
    IsKSeqGrundy Nout Nin k [v] ↔ 1 ≤ k ∧ (Nout v).Nonempty := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hk, w, hw⟩ ↦ ⟨List.nodup_singleton v, fun i ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := h ⟨0, by simp⟩
    have hlt := ((mem_kSeqFootprint_iff Nout Nin k [v] ⟨0, by simp⟩ w).mp hw).2
    exact ⟨Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hlt, ⟨w, hw.1⟩⟩
  · refine ⟨w, (mem_kSeqFootprint_iff Nout Nin k [v] i w).mpr
      ⟨by simpa [Fin.eq_zero i] using hw, ?_⟩⟩
    have hemp : {j : Fin [v].length | j < i ∧ w ∈ Nin [v][j]} = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hji; have h0 := Fin.eq_zero i; have hj0 := Fin.eq_zero j; simp_all
    rw [hemp, Set.ncard_empty]; exact hk

private lemma isKSeqGrundy_take {Nout Nin : V → Set V} {k : ℕ} {S : List V}
    (hS : IsKSeqGrundy Nout Nin k S) (n : ℕ) : IsKSeqGrundy Nout Nin k (S.take n) := by
  refine ⟨hS.1.take, fun i ↦ ?_⟩
  have hle : (S.take n).length ≤ S.length := by simp [List.length_take]
  have hi : i.val < S.length := lt_of_lt_of_le i.isLt hle
  obtain ⟨w, hw⟩ := hS.2 ⟨i.val, hi⟩; rw [mem_kSeqFootprint_iff] at hw
  refine ⟨w, (mem_kSeqFootprint_iff Nout Nin k (S.take n) i w).mpr
    ⟨by simpa [List.getElem_take] using hw.1, ?_⟩⟩
  let ι : Fin (S.take n).length → Fin S.length := Fin.castLE hle
  have hsub : ι '' {j : Fin (S.take n).length | j < i ∧ w ∈ Nin (S.take n)[j]} ⊆
      {j : Fin S.length | j < ⟨i.val, hi⟩ ∧ w ∈ Nin S[j]} := by
    rintro _ ⟨j, ⟨hji, hjw⟩, rfl⟩; exact ⟨hji, by simpa [ι, List.getElem_take] using hjw⟩
  calc
    ({j : Fin (S.take n).length | j < i ∧ w ∈ Nin (S.take n)[j]}).ncard
      = (ι '' {j : Fin (S.take n).length | j < i ∧ w ∈ Nin (S.take n)[j]}).ncard :=
        (Set.ncard_image_of_injective _ (Fin.castLE_injective hle)).symm
    _ ≤ ({j : Fin S.length | j < ⟨i.val, hi⟩ ∧ w ∈ Nin S[j]}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ < k := hw.2

private lemma isKSeqGrundy_concat_iff (Nout Nin : V → Set V) (k : ℕ) (S : List V) (v : V) :
    IsKSeqGrundy Nout Nin k (S ++ [v]) ↔
      IsKSeqGrundy Nout Nin k S ∧ v ∉ S ∧
        ∃ w ∈ Nout v, ({j : Fin S.length | w ∈ Nin S[j]}).ncard < k := by
  have hnodup_iff : (S ++ [v]).Nodup ↔ S.Nodup ∧ v ∉ S := by
    simp only [List.nodup_append, List.nodup_singleton, List.mem_singleton, ne_eq, forall_eq,
      true_and]
    exact and_congr_right fun _ ↦ ⟨fun h hv ↦ h v hv rfl, fun h a ha heq ↦ h (heq ▸ ha)⟩
  have hlen_le : S.length ≤ (S ++ [v]).length := by simp
  refine ⟨fun h ↦ ?_, fun ⟨hS, hv, w, hw, hcard⟩ ↦ ⟨hnodup_iff.mpr ⟨hS.1, hv⟩, fun i ↦ ?_⟩⟩
  · refine ⟨by simpa only [List.take_left] using isKSeqGrundy_take h S.length,
      (hnodup_iff.mp h.1).2, ?_⟩
    let lastIdx : Fin (S ++ [v]).length := ⟨S.length, by simp⟩
    obtain ⟨w, hw⟩ := h.2 lastIdx; rw [mem_kSeqFootprint_iff] at hw
    refine ⟨w, by simpa [lastIdx] using hw.1, ?_⟩
    let ι : Fin S.length → Fin (S ++ [v]).length := Fin.castLE hlen_le
    have himg : ι '' {j : Fin S.length | w ∈ Nin S[j]} ⊆
        {j : Fin (S ++ [v]).length | j < lastIdx ∧ w ∈ Nin (S ++ [v])[j]} := by
      rintro _ ⟨j, hj, rfl⟩; exact ⟨j.isLt, by simpa [ι, List.getElem_append_left j.isLt] using hj⟩
    calc
      ({j : Fin S.length | w ∈ Nin S[j]}).ncard
        = (ι '' {j : Fin S.length | w ∈ Nin S[j]}).ncard :=
          (Set.ncard_image_of_injective _ (Fin.castLE_injective hlen_le)).symm
      _ ≤ ({j : Fin (S ++ [v]).length | j < lastIdx ∧ w ∈ Nin (S ++ [v])[j]}).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
      _ < k := hw.2
  · by_cases hi : i.val < S.length
    · obtain ⟨u, hu⟩ := hS.2 ⟨i.val, hi⟩; rw [mem_kSeqFootprint_iff] at hu
      refine ⟨u, (mem_kSeqFootprint_iff Nout Nin k (S ++ [v]) i u).mpr
        ⟨by simpa [List.getElem_append_left hi] using hu.1, ?_⟩⟩
      let A := {j : Fin (S ++ [v]).length | j < i ∧ u ∈ Nin (S ++ [v])[j]}
      let B := {j : Fin S.length | j < ⟨i.val, hi⟩ ∧ u ∈ Nin S[j]}
      have hsub : Fin.val '' A ⊆ Fin.val '' B := by
        rintro _ ⟨j, ⟨hji, hju⟩, rfl⟩; have hjS : j.val < S.length := lt_trans hji hi
        exact ⟨⟨j.val, hjS⟩, ⟨hji, by simpa [List.getElem_append_left hjS] using hju⟩, rfl⟩
      calc
        A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
        _ ≤ (Fin.val '' B).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = B.ncard := Set.ncard_image_of_injective B Fin.val_injective
        _ < k := hu.2
    · have hieq : i.val = S.length := by have := i.isLt; simp at this; omega
      refine ⟨w, (mem_kSeqFootprint_iff Nout Nin k (S ++ [v]) i w).mpr ⟨by simp [hieq, hw], ?_⟩⟩
      let A := {j : Fin (S ++ [v]).length | j < i ∧ w ∈ Nin (S ++ [v])[j]}
      let B := {j : Fin S.length | w ∈ Nin S[j]}
      have hsub : Fin.val '' A ⊆ Fin.val '' B := by
        rintro _ ⟨j, ⟨hji, hjw⟩, rfl⟩
        have hjS : j.val < S.length := by change j.val < i.val at hji; omega
        exact ⟨⟨j.val, hjS⟩,
          show w ∈ Nin S[j.val] by simpa [List.getElem_append_left hjS] using hjw, rfl⟩
      calc
        A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
        _ ≤ (Fin.val '' B).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = B.ncard := Set.ncard_image_of_injective B Fin.val_injective
        _ < k := hcard

private lemma isKSeqGrundy_mono_k {Nout Nin : V → Set V} {k m : ℕ} (hkm : k ≤ m) {S : List V}
    (hS : IsKSeqGrundy Nout Nin k S) : IsKSeqGrundy Nout Nin m S :=
  ⟨hS.1, fun i ↦ (hS.2 i).mono (kSeqFootprint_mono_k hkm S i)⟩

private lemma isKSeqGrundy_mono_nbhd {Nout₁ Nout₂ Nin₁ Nin₂ : V → Set V}
    (hout : ∀ v, Nout₁ v ⊆ Nout₂ v) (hin : ∀ v, Nin₂ v ⊆ Nin₁ v) {k : ℕ} {S : List V}
    (hS : IsKSeqGrundy Nout₁ Nin₁ k S) : IsKSeqGrundy Nout₂ Nin₂ k S :=
  ⟨hS.1, fun i ↦ (hS.2 i).mono (kSeqFootprint_mono_nbhd hout hin k S i)⟩

private lemma isKSeqGrundy_length_le_natCard [Finite V] {Nout Nin : V → Set V} {k : ℕ}
    {S : List V} (hS : IsKSeqGrundy Nout Nin k S) : S.length ≤ Nat.card V := by
  simpa using Nat.card_le_card_of_injective (fun i : Fin S.length ↦ S[i])
    (List.nodup_iff_injective_getElem.mp hS.1)

private lemma bddAbove_kSeqGrundy_lengths [Finite V] (Nout Nin : V → Set V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : List V, IsKSeqGrundy Nout Nin k S ∧ S.length = m} :=
  ⟨Nat.card V, fun _ ⟨_, hS, hlen⟩ ↦ hlen ▸ isKSeqGrundy_length_le_natCard hS⟩

private lemma kSeqGrundyNum_le_iff [Finite V] (Nout Nin : V → Set V) (k n : ℕ) :
    kSeqGrundyNum Nout Nin k ≤ n ↔ ∀ S : List V, IsKSeqGrundy Nout Nin k S → S.length ≤ n := by
  rw [kSeqGrundyNum, csSup_le_iff (bddAbove_kSeqGrundy_lengths Nout Nin k)
    ⟨0, [], isKSeqGrundy_nil Nout Nin k, rfl⟩]
  exact ⟨fun h S hS ↦ h S.length ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hlen⟩ ↦ hlen ▸ h S hS⟩

private lemma exists_isKSeqGrundy_length_eq [Finite V] (Nout Nin : V → Set V) (k : ℕ) :
    ∃ S : List V, IsKSeqGrundy Nout Nin k S ∧ S.length = kSeqGrundyNum Nout Nin k :=
  Nat.sSup_mem (s := {m : ℕ | ∃ S : List V, IsKSeqGrundy Nout Nin k S ∧ S.length = m})
    ⟨0, [], isKSeqGrundy_nil Nout Nin k, rfl⟩ (bddAbove_kSeqGrundy_lengths Nout Nin k)

private lemma kSeqGrundyNum_zero (Nout Nin : V → Set V) : kSeqGrundyNum Nout Nin 0 = 0 := by
  rw [kSeqGrundyNum]
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, [], isKSeqGrundy_nil Nout Nin 0, rfl⟩ ?_)
  rintro _ ⟨S, hS, rfl⟩; rw [(isKSeqGrundy_zero_iff Nout Nin S).mp hS]; exact le_rfl

private lemma kSeqGrundyNum_mono_k [Finite V] (Nout Nin : V → Set V) {k j : ℕ} (hkj : k ≤ j) :
    kSeqGrundyNum Nout Nin k ≤ kSeqGrundyNum Nout Nin j :=
  (kSeqGrundyNum_le_iff Nout Nin k _).mpr fun S hS ↦
    le_csSup (bddAbove_kSeqGrundy_lengths Nout Nin j) ⟨S, isKSeqGrundy_mono_k hkj hS, rfl⟩

private lemma kSeqGrundyNum_le_of_mono_nbhd [Finite V] {Nout₁ Nout₂ Nin₁ Nin₂ : V → Set V}
    (hout : ∀ v, Nout₁ v ⊆ Nout₂ v) (hin : ∀ v, Nin₂ v ⊆ Nin₁ v) (k : ℕ) :
    kSeqGrundyNum Nout₁ Nin₁ k ≤ kSeqGrundyNum Nout₂ Nin₂ k :=
  (kSeqGrundyNum_le_iff Nout₁ Nin₁ k _).mpr fun S hS ↦
    le_csSup (bddAbove_kSeqGrundy_lengths Nout₂ Nin₂ k) ⟨S, isKSeqGrundy_mono_nbhd hout hin hS, rfl⟩

private lemma equiv_symm_image {N₁ : V → Set V} {N₂ : W → Set W} (e : V ≃ W)
    (he : ∀ v, e '' N₁ v = N₂ (e v)) (w : W) : e.symm '' N₂ w = N₁ (e.symm w) := by
  rw [← e.apply_symm_apply w, ← he (e.symm w), Set.image_image]; simp

private lemma isKSeqGrundy_map_of_equiv {Nout₁ Nin₁ : V → Set V} {Nout₂ Nin₂ : W → Set W}
    (e : V ≃ W) (hout : ∀ v, e '' Nout₁ v = Nout₂ (e v))
    (hin : ∀ v, e '' Nin₁ v = Nin₂ (e v)) (k : ℕ) {S : List V}
    (hS : IsKSeqGrundy Nout₁ Nin₁ k S) : IsKSeqGrundy Nout₂ Nin₂ k (S.map e) := by
  refine ⟨hS.1.map e.injective, fun i ↦ ?_⟩
  have hi : i.val < S.length := by simpa using i.isLt
  obtain ⟨w, hw⟩ := hS.2 ⟨i.val, hi⟩; rw [mem_kSeqFootprint_iff] at hw
  refine ⟨e w, (mem_kSeqFootprint_iff Nout₂ Nin₂ k (S.map e) i (e w)).mpr ⟨?_, ?_⟩⟩
  · simpa only [Fin.getElem_fin, List.getElem_map, ← hout] using Set.mem_image_of_mem e hw.1
  let ι : Fin (S.map e).length → Fin S.length := fun j ↦ ⟨j.val, by simpa using j.isLt⟩
  have hinj : Function.Injective ι := fun a b hab ↦
    Fin.ext (by simpa [ι] using congrArg Fin.val hab)
  have hsub : ι '' {j : Fin (S.map e).length | j < i ∧ e w ∈ Nin₂ (S.map e)[j]} ⊆
      {j : Fin S.length | j < ⟨i.val, hi⟩ ∧ w ∈ Nin₁ S[j]} := by
    rintro _ ⟨j, ⟨hji, hjw⟩, rfl⟩
    simp only [Fin.getElem_fin, List.getElem_map, ← hin] at hjw
    exact ⟨hji, e.injective.mem_set_image.mp hjw⟩
  calc
    ({j : Fin (S.map e).length | j < i ∧ e w ∈ Nin₂ (S.map e)[j]}).ncard
      = (ι '' {j : Fin (S.map e).length | j < i ∧ e w ∈ Nin₂ (S.map e)[j]}).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ ({j : Fin S.length | j < ⟨i.val, hi⟩ ∧ w ∈ Nin₁ S[j]}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ < k := hw.2

private lemma isKSeqGrundy_map_iff_of_equiv {Nout₁ Nin₁ : V → Set V} {Nout₂ Nin₂ : W → Set W}
    (e : V ≃ W) (hout : ∀ v, e '' Nout₁ v = Nout₂ (e v))
    (hin : ∀ v, e '' Nin₁ v = Nin₂ (e v)) (k : ℕ) (S : List V) :
    IsKSeqGrundy Nout₂ Nin₂ k (S.map e) ↔ IsKSeqGrundy Nout₁ Nin₁ k S :=
  ⟨fun h ↦ (by simp [List.map_map] : (S.map e).map e.symm = S) ▸
      isKSeqGrundy_map_of_equiv e.symm (equiv_symm_image e hout) (equiv_symm_image e hin) k h,
    isKSeqGrundy_map_of_equiv e hout hin k⟩

private lemma kSeqGrundyNum_eq_of_equiv {Nout₁ Nin₁ : V → Set V} {Nout₂ Nin₂ : W → Set W}
    (e : V ≃ W) (hout : ∀ v, e '' Nout₁ v = Nout₂ (e v))
    (hin : ∀ v, e '' Nin₁ v = Nin₂ (e v)) (k : ℕ) :
    kSeqGrundyNum Nout₁ Nin₁ k = kSeqGrundyNum Nout₂ Nin₂ k := by
  rw [kSeqGrundyNum, kSeqGrundyNum]; congr 1; ext m
  exact ⟨fun ⟨S, hS, hl⟩ ↦ ⟨S.map e, (isKSeqGrundy_map_iff_of_equiv e hout hin k S).mpr hS,
      by simp [hl]⟩,
    fun ⟨T, hT, hl⟩ ↦ ⟨T.map e.symm, (isKSeqGrundy_map_iff_of_equiv e.symm
      (equiv_symm_image e hout) (equiv_symm_image e hin) k T).mpr hT, by simp [hl]⟩⟩

private lemma iso_image_neighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : e '' G.neighborSet v = H.neighborSet (e v) := by
  ext w
  exact ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ (by simpa [mem_neighborSet, e.map_rel_iff] using hu),
    fun hw ↦ ⟨e.symm w, by simpa [mem_neighborSet, ← e.map_rel_iff] using hw,
      e.apply_symm_apply w⟩⟩

private lemma ncard_filter_neighborSet_eq (G : SimpleGraph V) {S : List V}
    (hnd : S.Nodup) (u : V) :
    ({j : Fin S.length | u ∈ G.neighborSet S[j]}).ncard =
      (G.neighborSet u ∩ {x : V | x ∈ S}).ncard := by
  let f : Fin S.length → V := fun j ↦ S[j]
  have hfinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
  have himg : f '' {j : Fin S.length | u ∈ G.neighborSet S[j]} =
      G.neighborSet u ∩ {x : V | x ∈ S} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj.symm, List.getElem_mem _⟩
    · rintro ⟨hux, hxS⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxS; exact ⟨⟨j, hj⟩, hux.symm, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hfinj]

private lemma ncard_mem_list_eq {S : List V} (hnd : S.Nodup) :
    ({x : V | x ∈ S} : Set V).ncard = S.length := by
  classical
  rw [show ({x : V | x ∈ S} : Set V) = (S.toFinset : Set V) by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

end SeqKEngine

/-! ### 1. The Four k-Grundy Footprints and Sequence Predicates -/

section KFootprintsAndSeqs

variable {V W : Type*}

/-- The **$k$-Grundy footprint** of index `i` in `S`: vertices in `G.closedNeighborSet S[i]`
appearing in fewer than `k` strictly earlier closed neighborhoods `G.closedNeighborSet S[j]`
(`j < i`). -/
def kGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) : Set V :=
  {v | v ∈ G.closedNeighborSet S[i] ∧
    ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k}

/-- The **$k$-$L$-Grundy footprint** of index `i` in `S`: vertices in `G.closedNeighborSet S[i]`
appearing in fewer than `k` strictly earlier open neighborhoods `G.neighborSet S[j]` (`j < i`). -/
def kLGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) : Set V :=
  {v | v ∈ G.closedNeighborSet S[i] ∧
    ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k}

/-- The **$k$-$Z$-Grundy footprint** of index `i` in `S`: vertices in `G.neighborSet S[i]`
appearing in fewer than `k` strictly earlier closed neighborhoods `G.closedNeighborSet S[j]`
(`j < i`). -/
def kZGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) : Set V :=
  {v | v ∈ G.neighborSet S[i] ∧
    ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k}

/-- The **$k$-$t$-Grundy footprint** (total $k$-Grundy footprint) of index `i` in `S`: vertices in
`G.neighborSet S[i]` appearing in fewer than `k` strictly earlier open neighborhoods
`G.neighborSet S[j]` (`j < i`). -/
def kTGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) : Set V :=
  {v | v ∈ G.neighborSet S[i] ∧
    ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k}

lemma kGrundyFootprint_def (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) :
    G.kGrundyFootprint k S i =
      {v | v ∈ G.closedNeighborSet S[i] ∧
        ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k} := rfl

lemma kLGrundyFootprint_def (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) :
    G.kLGrundyFootprint k S i =
      {v | v ∈ G.closedNeighborSet S[i] ∧
        ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k} := rfl

lemma kZGrundyFootprint_def (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) :
    G.kZGrundyFootprint k S i =
      {v | v ∈ G.neighborSet S[i] ∧
        ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k} := rfl

lemma kTGrundyFootprint_def (G : SimpleGraph V) (k : ℕ) (S : List V) (i : Fin S.length) :
    G.kTGrundyFootprint k S i =
      {v | v ∈ G.neighborSet S[i] ∧
        ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k} := rfl

@[simp, grind =] lemma mem_kGrundyFootprint_iff (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) (v : V) :
    v ∈ G.kGrundyFootprint k S i ↔ v ∈ G.closedNeighborSet S[i] ∧
      ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k := Iff.rfl

@[simp, grind =] lemma mem_kLGrundyFootprint_iff (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) (v : V) :
    v ∈ G.kLGrundyFootprint k S i ↔ v ∈ G.closedNeighborSet S[i] ∧
      ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k := Iff.rfl

@[simp, grind =] lemma mem_kZGrundyFootprint_iff (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) (v : V) :
    v ∈ G.kZGrundyFootprint k S i ↔ v ∈ G.neighborSet S[i] ∧
      ({j : Fin S.length | j < i ∧ v ∈ G.closedNeighborSet S[j]}).ncard < k := Iff.rfl

@[simp, grind =] lemma mem_kTGrundyFootprint_iff (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) (v : V) :
    v ∈ G.kTGrundyFootprint k S i ↔ v ∈ G.neighborSet S[i] ∧
      ({j : Fin S.length | j < i ∧ v ∈ G.neighborSet S[j]}).ncard < k := Iff.rfl

lemma kGrundyFootprint_subset_closedNeighborSet (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kGrundyFootprint k S i ⊆ G.closedNeighborSet S[i] := fun _ h ↦ h.1

lemma kLGrundyFootprint_subset_closedNeighborSet (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kLGrundyFootprint k S i ⊆ G.closedNeighborSet S[i] := fun _ h ↦ h.1

lemma kZGrundyFootprint_subset_neighborSet (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kZGrundyFootprint k S i ⊆ G.neighborSet S[i] := fun _ h ↦ h.1

lemma kTGrundyFootprint_subset_neighborSet (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kTGrundyFootprint k S i ⊆ G.neighborSet S[i] := fun _ h ↦ h.1

@[simp] lemma kGrundyFootprint_zero (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kGrundyFootprint 0 S i = ∅ := kSeqFootprint_zero G.closedNeighborSet G.closedNeighborSet S i

@[simp] lemma kLGrundyFootprint_zero (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kLGrundyFootprint 0 S i = ∅ := kSeqFootprint_zero G.closedNeighborSet G.neighborSet S i

@[simp] lemma kZGrundyFootprint_zero (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kZGrundyFootprint 0 S i = ∅ := kSeqFootprint_zero G.neighborSet G.closedNeighborSet S i

@[simp] lemma kTGrundyFootprint_zero (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kTGrundyFootprint 0 S i = ∅ := kSeqFootprint_zero G.neighborSet G.neighborSet S i

lemma kGrundyFootprint_mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (S : List V)
    (i : Fin S.length) : G.kGrundyFootprint k S i ⊆ G.kGrundyFootprint m S i :=
  kSeqFootprint_mono_k hkm S i

lemma kLGrundyFootprint_mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (S : List V)
    (i : Fin S.length) : G.kLGrundyFootprint k S i ⊆ G.kLGrundyFootprint m S i :=
  kSeqFootprint_mono_k hkm S i

lemma kZGrundyFootprint_mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (S : List V)
    (i : Fin S.length) : G.kZGrundyFootprint k S i ⊆ G.kZGrundyFootprint m S i :=
  kSeqFootprint_mono_k hkm S i

lemma kTGrundyFootprint_mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) (S : List V)
    (i : Fin S.length) : G.kTGrundyFootprint k S i ⊆ G.kTGrundyFootprint m S i :=
  kSeqFootprint_mono_k hkm S i

@[simp] lemma kGrundyFootprint_one (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kGrundyFootprint 1 S i = G.grundyFootprint S i :=
  kSeqFootprint_one_eq_sdiff G.closedNeighborSet G.closedNeighborSet S i

@[simp] lemma kZGrundyFootprint_one (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kZGrundyFootprint 1 S i = G.zGrundyFootprint S i :=
  kSeqFootprint_one_eq_sdiff G.neighborSet G.closedNeighborSet S i

@[simp] lemma kTGrundyFootprint_one (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.kTGrundyFootprint 1 S i = G.totalGrundyFootprint S i :=
  kSeqFootprint_one_eq_sdiff G.neighborSet G.neighborSet S i

lemma kZGrundyFootprint_subset_kGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kZGrundyFootprint k S i ⊆ G.kGrundyFootprint k S i :=
  kSeqFootprint_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) k S i

lemma kZGrundyFootprint_subset_kTGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kZGrundyFootprint k S i ⊆ G.kTGrundyFootprint k S i :=
  kSeqFootprint_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet k S i

lemma kTGrundyFootprint_subset_kLGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kTGrundyFootprint k S i ⊆ G.kLGrundyFootprint k S i :=
  kSeqFootprint_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) k S i

lemma kGrundyFootprint_subset_kLGrundyFootprint (G : SimpleGraph V) (k : ℕ) (S : List V)
    (i : Fin S.length) : G.kGrundyFootprint k S i ⊆ G.kLGrundyFootprint k S i :=
  kSeqFootprint_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet k S i

/-- A vertex sequence `S` is a **$k$-Grundy dominating sequence** (or **$k$-sequence**) of `G` if
its vertices are pairwise distinct and every position `i` has a nonempty $k$-Grundy footprint. -/
def IsKGrundySeq (G : SimpleGraph V) (k : ℕ) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (G.kGrundyFootprint k S i).Nonempty

/-- A vertex sequence `S` is a **$k$-$L$-sequence** of `G` if its vertices are pairwise distinct
and every position `i` has a nonempty $k$-$L$-Grundy footprint. -/
def IsKLGrundySeq (G : SimpleGraph V) (k : ℕ) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (G.kLGrundyFootprint k S i).Nonempty

/-- A vertex sequence `S` is a **$k$-$Z$-sequence** of `G` if its vertices are pairwise distinct
and every position `i` has a nonempty $k$-$Z$-Grundy footprint. -/
def IsKZGrundySeq (G : SimpleGraph V) (k : ℕ) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (G.kZGrundyFootprint k S i).Nonempty

/-- A vertex sequence `S` is a **$k$-$t$-sequence** (or **total $k$-Grundy dominating sequence**)
of `G` if its vertices are pairwise distinct and every position `i` has a nonempty $k$-$t$-Grundy
footprint. -/
def IsKTGrundySeq (G : SimpleGraph V) (k : ℕ) (S : List V) : Prop :=
  S.Nodup ∧ ∀ i : Fin S.length, (G.kTGrundyFootprint k S i).Nonempty

lemma isKGrundySeq_def (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKGrundySeq k S = (S.Nodup ∧ ∀ i : Fin S.length, (G.kGrundyFootprint k S i).Nonempty) :=
  rfl

lemma isKLGrundySeq_def (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKLGrundySeq k S =
      (S.Nodup ∧ ∀ i : Fin S.length, (G.kLGrundyFootprint k S i).Nonempty) := rfl

lemma isKZGrundySeq_def (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKZGrundySeq k S =
      (S.Nodup ∧ ∀ i : Fin S.length, (G.kZGrundyFootprint k S i).Nonempty) := rfl

lemma isKTGrundySeq_def (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKTGrundySeq k S =
      (S.Nodup ∧ ∀ i : Fin S.length, (G.kTGrundyFootprint k S i).Nonempty) := rfl

@[simp, grind =] lemma isKGrundySeq_iff (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKGrundySeq k S ↔ S.Nodup ∧ ∀ i : Fin S.length, (G.kGrundyFootprint k S i).Nonempty :=
  Iff.rfl

@[simp, grind =] lemma isKLGrundySeq_iff (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKLGrundySeq k S ↔ S.Nodup ∧ ∀ i : Fin S.length, (G.kLGrundyFootprint k S i).Nonempty :=
  Iff.rfl

@[simp, grind =] lemma isKZGrundySeq_iff (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKZGrundySeq k S ↔ S.Nodup ∧ ∀ i : Fin S.length, (G.kZGrundyFootprint k S i).Nonempty :=
  Iff.rfl

@[simp, grind =] lemma isKTGrundySeq_iff (G : SimpleGraph V) (k : ℕ) (S : List V) :
    G.IsKTGrundySeq k S ↔ S.Nodup ∧ ∀ i : Fin S.length, (G.kTGrundyFootprint k S i).Nonempty :=
  Iff.rfl

lemma IsKGrundySeq.nodup {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKGrundySeq k S) :
    S.Nodup := hS.1

lemma IsKLGrundySeq.nodup {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKLGrundySeq k S) :
    S.Nodup := hS.1

lemma IsKZGrundySeq.nodup {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKZGrundySeq k S) :
    S.Nodup := hS.1

lemma IsKTGrundySeq.nodup {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKTGrundySeq k S) :
    S.Nodup := hS.1

lemma IsKGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKGrundySeq k S) : S.length ≤ Nat.card V := isKSeqGrundy_length_le_natCard hS

lemma IsKLGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKLGrundySeq k S) : S.length ≤ Nat.card V := isKSeqGrundy_length_le_natCard hS

lemma IsKZGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKZGrundySeq k S) : S.length ≤ Nat.card V := isKSeqGrundy_length_le_natCard hS

lemma IsKTGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKTGrundySeq k S) : S.length ≤ Nat.card V := isKSeqGrundy_length_le_natCard hS

lemma isKGrundySeq_nil (G : SimpleGraph V) (k : ℕ) : G.IsKGrundySeq k [] :=
  isKSeqGrundy_nil G.closedNeighborSet G.closedNeighborSet k

lemma isKLGrundySeq_nil (G : SimpleGraph V) (k : ℕ) : G.IsKLGrundySeq k [] :=
  isKSeqGrundy_nil G.closedNeighborSet G.neighborSet k

lemma isKZGrundySeq_nil (G : SimpleGraph V) (k : ℕ) : G.IsKZGrundySeq k [] :=
  isKSeqGrundy_nil G.neighborSet G.closedNeighborSet k

lemma isKTGrundySeq_nil (G : SimpleGraph V) (k : ℕ) : G.IsKTGrundySeq k [] :=
  isKSeqGrundy_nil G.neighborSet G.neighborSet k

lemma isKGrundySeq_zero_iff (G : SimpleGraph V) (S : List V) :
    G.IsKGrundySeq 0 S ↔ S = [] := isKSeqGrundy_zero_iff G.closedNeighborSet G.closedNeighborSet S

lemma isKLGrundySeq_zero_iff (G : SimpleGraph V) (S : List V) :
    G.IsKLGrundySeq 0 S ↔ S = [] := isKSeqGrundy_zero_iff G.closedNeighborSet G.neighborSet S

lemma isKZGrundySeq_zero_iff (G : SimpleGraph V) (S : List V) :
    G.IsKZGrundySeq 0 S ↔ S = [] := isKSeqGrundy_zero_iff G.neighborSet G.closedNeighborSet S

lemma isKTGrundySeq_zero_iff (G : SimpleGraph V) (S : List V) :
    G.IsKTGrundySeq 0 S ↔ S = [] := isKSeqGrundy_zero_iff G.neighborSet G.neighborSet S

lemma isKGrundySeq_singleton_iff (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.IsKGrundySeq k [v] ↔ 1 ≤ k := by
  change IsKSeqGrundy G.closedNeighborSet G.closedNeighborSet k [v] ↔ 1 ≤ k
  rw [isKSeqGrundy_singleton_iff]; exact and_iff_left ⟨v, G.self_mem_closedNeighborSet v⟩

lemma isKLGrundySeq_singleton_iff (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.IsKLGrundySeq k [v] ↔ 1 ≤ k := by
  change IsKSeqGrundy G.closedNeighborSet G.neighborSet k [v] ↔ 1 ≤ k
  rw [isKSeqGrundy_singleton_iff]; exact and_iff_left ⟨v, G.self_mem_closedNeighborSet v⟩

lemma isKZGrundySeq_singleton_iff (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.IsKZGrundySeq k [v] ↔ 1 ≤ k ∧ (G.neighborSet v).Nonempty :=
  isKSeqGrundy_singleton_iff G.neighborSet G.closedNeighborSet k v

lemma isKTGrundySeq_singleton_iff (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.IsKTGrundySeq k [v] ↔ 1 ≤ k ∧ (G.neighborSet v).Nonempty :=
  isKSeqGrundy_singleton_iff G.neighborSet G.neighborSet k v

lemma IsKGrundySeq.take {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKGrundySeq k S)
    (n : ℕ) : G.IsKGrundySeq k (S.take n) := isKSeqGrundy_take hS n

lemma IsKLGrundySeq.take {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKLGrundySeq k S)
    (n : ℕ) : G.IsKLGrundySeq k (S.take n) := isKSeqGrundy_take hS n

lemma IsKZGrundySeq.take {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKZGrundySeq k S)
    (n : ℕ) : G.IsKZGrundySeq k (S.take n) := isKSeqGrundy_take hS n

lemma IsKTGrundySeq.take {G : SimpleGraph V} {k : ℕ} {S : List V} (hS : G.IsKTGrundySeq k S)
    (n : ℕ) : G.IsKTGrundySeq k (S.take n) := isKSeqGrundy_take hS n

lemma isKGrundySeq_concat_iff (G : SimpleGraph V) (k : ℕ) (S : List V) (v : V) :
    G.IsKGrundySeq k (S ++ [v]) ↔ G.IsKGrundySeq k S ∧ v ∉ S ∧
      ∃ w ∈ G.closedNeighborSet v, ({j : Fin S.length | w ∈ G.closedNeighborSet S[j]}).ncard < k :=
  isKSeqGrundy_concat_iff G.closedNeighborSet G.closedNeighborSet k S v

lemma isKLGrundySeq_concat_iff (G : SimpleGraph V) (k : ℕ) (S : List V) (v : V) :
    G.IsKLGrundySeq k (S ++ [v]) ↔ G.IsKLGrundySeq k S ∧ v ∉ S ∧
      ∃ w ∈ G.closedNeighborSet v, ({j : Fin S.length | w ∈ G.neighborSet S[j]}).ncard < k :=
  isKSeqGrundy_concat_iff G.closedNeighborSet G.neighborSet k S v

lemma isKZGrundySeq_concat_iff (G : SimpleGraph V) (k : ℕ) (S : List V) (v : V) :
    G.IsKZGrundySeq k (S ++ [v]) ↔ G.IsKZGrundySeq k S ∧ v ∉ S ∧
      ∃ w ∈ G.neighborSet v, ({j : Fin S.length | w ∈ G.closedNeighborSet S[j]}).ncard < k :=
  isKSeqGrundy_concat_iff G.neighborSet G.closedNeighborSet k S v

lemma isKTGrundySeq_concat_iff (G : SimpleGraph V) (k : ℕ) (S : List V) (v : V) :
    G.IsKTGrundySeq k (S ++ [v]) ↔ G.IsKTGrundySeq k S ∧ v ∉ S ∧
      ∃ w ∈ G.neighborSet v, ({j : Fin S.length | w ∈ G.neighborSet S[j]}).ncard < k :=
  isKSeqGrundy_concat_iff G.neighborSet G.neighborSet k S v

lemma IsKGrundySeq.mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) {S : List V}
    (hS : G.IsKGrundySeq k S) : G.IsKGrundySeq m S := isKSeqGrundy_mono_k hkm hS

lemma IsKLGrundySeq.mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) {S : List V}
    (hS : G.IsKLGrundySeq k S) : G.IsKLGrundySeq m S := isKSeqGrundy_mono_k hkm hS

lemma IsKZGrundySeq.mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) {S : List V}
    (hS : G.IsKZGrundySeq k S) : G.IsKZGrundySeq m S := isKSeqGrundy_mono_k hkm hS

lemma IsKTGrundySeq.mono_k {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m) {S : List V}
    (hS : G.IsKTGrundySeq k S) : G.IsKTGrundySeq m S := isKSeqGrundy_mono_k hkm hS

lemma Iso.isKGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : List V) : H.IsKGrundySeq k (S.map e) ↔ G.IsKGrundySeq k S :=
  isKSeqGrundy_map_iff_of_equiv e.toEquiv e.image_closedNeighborSet e.image_closedNeighborSet k S

lemma Iso.isKLGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : List V) : H.IsKLGrundySeq k (S.map e) ↔ G.IsKLGrundySeq k S :=
  isKSeqGrundy_map_iff_of_equiv e.toEquiv e.image_closedNeighborSet (iso_image_neighborSet e) k S

lemma Iso.isKZGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : List V) : H.IsKZGrundySeq k (S.map e) ↔ G.IsKZGrundySeq k S :=
  isKSeqGrundy_map_iff_of_equiv e.toEquiv (iso_image_neighborSet e) e.image_closedNeighborSet k S

lemma Iso.isKTGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : List V) : H.IsKTGrundySeq k (S.map e) ↔ G.IsKTGrundySeq k S :=
  isKSeqGrundy_map_iff_of_equiv e.toEquiv (iso_image_neighborSet e) (iso_image_neighborSet e) k S

/-- At $k = 1$, $k$-Grundy sequences coincide with ordinary Grundy dominating sequences. -/
theorem isKGrundySeq_one_iff (G : SimpleGraph V) (S : List V) :
    G.IsKGrundySeq 1 S ↔ G.IsGrundySeq S := by
  simp only [isKGrundySeq_iff, kGrundyFootprint_one]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨IsGrundySeq.nodup h, h⟩⟩

/-- At $k = 1$, $k$-$Z$-Grundy sequences coincide with ordinary Z-Grundy dominating sequences. -/
theorem isKZGrundySeq_one_iff (G : SimpleGraph V) (S : List V) :
    G.IsKZGrundySeq 1 S ↔ G.IsZGrundySeq S := by
  simp only [isKZGrundySeq_iff, kZGrundyFootprint_one]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨IsZGrundySeq.nodup h, h⟩⟩

/-- At $k = 1$, $k$-$t$-Grundy sequences coincide with ordinary total Grundy dominating
sequences. -/
theorem isKTGrundySeq_one_iff (G : SimpleGraph V) (S : List V) :
    G.IsKTGrundySeq 1 S ↔ G.IsTotalGrundySeq S := by
  simp only [isKTGrundySeq_iff, kTGrundyFootprint_one]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨IsTotalGrundySeq.nodup h, h⟩⟩

lemma IsKZGrundySeq.isKGrundySeq {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKZGrundySeq k S) : G.IsKGrundySeq k S :=
  isKSeqGrundy_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) hS

lemma IsKZGrundySeq.isKTGrundySeq {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKZGrundySeq k S) : G.IsKTGrundySeq k S :=
  isKSeqGrundy_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet hS

lemma IsKTGrundySeq.isKLGrundySeq {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKTGrundySeq k S) : G.IsKLGrundySeq k S :=
  isKSeqGrundy_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) hS

lemma IsKGrundySeq.isKLGrundySeq {G : SimpleGraph V} {k : ℕ} {S : List V}
    (hS : G.IsKGrundySeq k S) : G.IsKLGrundySeq k S :=
  isKSeqGrundy_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet hS

/-- Positive witness for `SimpleGraph.IsKZGrundySeq` (and hence all four $k$-sequence classes)
at $k = 2$ on `pathGraph 3`: `[0, 2, 1]` is a valid $2$-$Z$-sequence. -/
theorem isKZGrundySeq_two_pathGraph_three : (pathGraph 3).IsKZGrundySeq 2 [0, 2, 1] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨1, (mem_kZGrundyFootprint_iff ..).mpr ⟨by simp [pathGraph_adj], ?_⟩⟩
    have hemp : ({j : Fin [0, 2, 1].length | j < 0 ∧
        (1 : Fin 3) ∈ (pathGraph 3).closedNeighborSet [0, 2, 1][j]}).ncard = 0 :=
      (Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj; exact absurd hj (Fin.not_lt_zero j))
    omega
  · refine ⟨1, (mem_kZGrundyFootprint_iff ..).mpr ⟨by simp [pathGraph_adj], ?_⟩⟩
    have hsub : {j : Fin [0, 2, 1].length | j < ⟨1, by decide⟩ ∧
        (1 : Fin 3) ∈ (pathGraph 3).closedNeighborSet [0, 2, 1][j]} ⊆ {⟨0, by decide⟩} := by
      intro j hj; exact Fin.ext (Nat.lt_one_iff.mp hj.1)
    exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_singleton _)) (by decide)
  · refine ⟨2, (mem_kZGrundyFootprint_iff ..).mpr ⟨by simp [pathGraph_adj], ?_⟩⟩
    have hsub : {j : Fin [0, 2, 1].length | j < ⟨2, by decide⟩ ∧
        (2 : Fin 3) ∈ (pathGraph 3).closedNeighborSet [0, 2, 1][j]} ⊆ {⟨1, by decide⟩} := by
      intro j ⟨hjlt, hjmem⟩
      fin_cases j
      · simp [pathGraph_adj] at hjmem
      · exact Set.mem_singleton _
      · exact absurd hjlt (lt_irrefl _)
    exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_singleton _)) (by decide)

/-- Negative witness on `pathGraph 3`: `[0, 2, 1]` fails to be a $1$-$Z$-sequence. -/
theorem not_isKZGrundySeq_one_pathGraph_three : ¬ (pathGraph 3).IsKZGrundySeq 1 [0, 2, 1] := by
  intro h; obtain ⟨w, hw⟩ := h.2 ⟨1, by decide⟩
  rw [kZGrundyFootprint_one, mem_zGrundyFootprint_iff] at hw
  have h0 := hw.2 ⟨0, by decide⟩ (by decide)
  fin_cases w <;> simp_all [pathGraph_adj]

/-- Positive witness for `SimpleGraph.IsKTGrundySeq` (and hence `IsKLGrundySeq`) at $k = 2$ on
`⊤ : SimpleGraph (Fin 3)`: `[0, 1, 2]` is a valid $2$-$t$-sequence. -/
theorem isKTGrundySeq_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsKTGrundySeq 2 [0, 1, 2] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨1, (mem_kTGrundyFootprint_iff ..).mpr ⟨by decide, ?_⟩⟩
    have hemp : ({j : Fin [0, 1, 2].length | j < 0 ∧
        (1 : Fin 3) ∈ (⊤ : SimpleGraph (Fin 3)).neighborSet [0, 1, 2][j]}).ncard = 0 :=
      (Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj; exact absurd hj (Fin.not_lt_zero j))
    omega
  · refine ⟨0, (mem_kTGrundyFootprint_iff ..).mpr ⟨by decide, ?_⟩⟩
    have hemp : ({j : Fin [0, 1, 2].length | j < 1 ∧
        (0 : Fin 3) ∈ (⊤ : SimpleGraph (Fin 3)).neighborSet [0, 1, 2][j]}).ncard = 0 :=
      (Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj hmem; have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0; simp at hmem)
    omega
  · refine ⟨0, (mem_kTGrundyFootprint_iff ..).mpr ⟨by decide, ?_⟩⟩
    have hsub : {j : Fin [0, 1, 2].length | j < ⟨2, by decide⟩ ∧
        (0 : Fin 3) ∈ (⊤ : SimpleGraph (Fin 3)).neighborSet [0, 1, 2][j]} ⊆ {⟨1, by decide⟩} := by
      intro j ⟨hjlt, hjmem⟩
      fin_cases j
      · simp at hjmem
      · exact Set.mem_singleton _
      · exact absurd hjlt (lt_irrefl _)
    exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_singleton _)) (by decide)

/-- Negative witness for `SimpleGraph.IsKGrundySeq` on `⊤ : SimpleGraph (Fin 3)`: `[0, 1, 2]`
fails to be a $2$-sequence. -/
theorem not_isKGrundySeq_two_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsKGrundySeq 2 [0, 1, 2] := by
  intro h; obtain ⟨w, hw⟩ := h.2 ⟨2, by decide⟩
  have hcard := ((mem_kGrundyFootprint_iff ..).mp hw).2
  have huniv : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Set (Fin [0, 1, 2].length)) ⊆
      {j : Fin [0, 1, 2].length | j < ⟨2, by decide⟩ ∧
        w ∈ (⊤ : SimpleGraph (Fin 3)).closedNeighborSet [0, 1, 2][j]} := by
    intro j hj; rcases hj with rfl | rfl <;> exact ⟨by decide, by simp⟩
  have htwo := (Set.ncard_le_ncard huniv (Set.toFinite _)).trans_lt hcard
  rw [Set.ncard_pair (by decide)] at htwo; omega

/-- Negative witness illustrating distinctness enforcement: `[0, 0]` is not a $1$-$L$-sequence on
`⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isKLGrundySeq_one_dup_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsKLGrundySeq 1 [0, 0] := by
  intro h; have := h.nodup; simp at this

end KFootprintsAndSeqs

/-! ### 2. The Four k-Grundy Domination Numbers and Basic Laws -/

section KDominationNumbers

variable {V W : Type*}

/-- The **$k$-Grundy domination number** $\gamma_{\mathrm{gr}}^k(G)$: the supremum of lengths of
$k$-Grundy dominating sequences in `G`. -/
noncomputable def kGrundyDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, G.IsKGrundySeq k S ∧ S.length = m}

/-- The **$k$-$L$-Grundy domination number** $\gamma_{\mathrm{gr}}^{L, k}(G)$: the supremum of
lengths of $k$-$L$-sequences in `G`. -/
noncomputable def kLGrundyDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, G.IsKLGrundySeq k S ∧ S.length = m}

/-- The **$k$-$Z$-Grundy domination number** $\gamma_{\mathrm{gr}}^{Z, k}(G)$: the supremum of
lengths of $k$-$Z$-sequences in `G`. -/
noncomputable def kZGrundyDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, G.IsKZGrundySeq k S ∧ S.length = m}

/-- The **total $k$-Grundy domination number** $\gamma_{\mathrm{gr}}^{t, k}(G)$: the supremum of
lengths of $k$-$t$-sequences in `G`. -/
noncomputable def kTGrundyDominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : List V, G.IsKTGrundySeq k S ∧ S.length = m}

lemma kGrundyDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kGrundyDominationNumber k =
      sSup {m : ℕ | ∃ S : List V, G.IsKGrundySeq k S ∧ S.length = m} := rfl

lemma kLGrundyDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kLGrundyDominationNumber k =
      sSup {m : ℕ | ∃ S : List V, G.IsKLGrundySeq k S ∧ S.length = m} := rfl

lemma kZGrundyDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kZGrundyDominationNumber k =
      sSup {m : ℕ | ∃ S : List V, G.IsKZGrundySeq k S ∧ S.length = m} := rfl

lemma kTGrundyDominationNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kTGrundyDominationNumber k =
      sSup {m : ℕ | ∃ S : List V, G.IsKTGrundySeq k S ∧ S.length = m} := rfl

lemma bddAbove_kGrundySeq_lengths [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : List V, G.IsKGrundySeq k S ∧ S.length = m} :=
  bddAbove_kSeqGrundy_lengths G.closedNeighborSet G.closedNeighborSet k

lemma bddAbove_kLGrundySeq_lengths [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : List V, G.IsKLGrundySeq k S ∧ S.length = m} :=
  bddAbove_kSeqGrundy_lengths G.closedNeighborSet G.neighborSet k

lemma bddAbove_kZGrundySeq_lengths [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : List V, G.IsKZGrundySeq k S ∧ S.length = m} :=
  bddAbove_kSeqGrundy_lengths G.neighborSet G.closedNeighborSet k

lemma bddAbove_kTGrundySeq_lengths [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : List V, G.IsKTGrundySeq k S ∧ S.length = m} :=
  bddAbove_kSeqGrundy_lengths G.neighborSet G.neighborSet k

lemma IsKGrundySeq.length_le_kGrundyDominationNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : List V} (hS : G.IsKGrundySeq k S) : S.length ≤ G.kGrundyDominationNumber k :=
  le_csSup (bddAbove_kGrundySeq_lengths G k) ⟨S, hS, rfl⟩

lemma IsKLGrundySeq.length_le_kLGrundyDominationNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : List V} (hS : G.IsKLGrundySeq k S) : S.length ≤ G.kLGrundyDominationNumber k :=
  le_csSup (bddAbove_kLGrundySeq_lengths G k) ⟨S, hS, rfl⟩

lemma IsKZGrundySeq.length_le_kZGrundyDominationNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : List V} (hS : G.IsKZGrundySeq k S) : S.length ≤ G.kZGrundyDominationNumber k :=
  le_csSup (bddAbove_kZGrundySeq_lengths G k) ⟨S, hS, rfl⟩

lemma IsKTGrundySeq.length_le_kTGrundyDominationNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : List V} (hS : G.IsKTGrundySeq k S) : S.length ≤ G.kTGrundyDominationNumber k :=
  le_csSup (bddAbove_kTGrundySeq_lengths G k) ⟨S, hS, rfl⟩

lemma kGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (k n : ℕ) :
    G.kGrundyDominationNumber k ≤ n ↔ ∀ S : List V, G.IsKGrundySeq k S → S.length ≤ n :=
  kSeqGrundyNum_le_iff G.closedNeighborSet G.closedNeighborSet k n

lemma kLGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (k n : ℕ) :
    G.kLGrundyDominationNumber k ≤ n ↔ ∀ S : List V, G.IsKLGrundySeq k S → S.length ≤ n :=
  kSeqGrundyNum_le_iff G.closedNeighborSet G.neighborSet k n

lemma kZGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (k n : ℕ) :
    G.kZGrundyDominationNumber k ≤ n ↔ ∀ S : List V, G.IsKZGrundySeq k S → S.length ≤ n :=
  kSeqGrundyNum_le_iff G.neighborSet G.closedNeighborSet k n

lemma kTGrundyDominationNumber_le_iff [Finite V] (G : SimpleGraph V) (k n : ℕ) :
    G.kTGrundyDominationNumber k ≤ n ↔ ∀ S : List V, G.IsKTGrundySeq k S → S.length ≤ n :=
  kSeqGrundyNum_le_iff G.neighborSet G.neighborSet k n

theorem exists_isKGrundySeq_length_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : List V, G.IsKGrundySeq k S ∧ S.length = G.kGrundyDominationNumber k :=
  exists_isKSeqGrundy_length_eq G.closedNeighborSet G.closedNeighborSet k

theorem exists_isKLGrundySeq_length_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : List V, G.IsKLGrundySeq k S ∧ S.length = G.kLGrundyDominationNumber k :=
  exists_isKSeqGrundy_length_eq G.closedNeighborSet G.neighborSet k

theorem exists_isKZGrundySeq_length_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : List V, G.IsKZGrundySeq k S ∧ S.length = G.kZGrundyDominationNumber k :=
  exists_isKSeqGrundy_length_eq G.neighborSet G.closedNeighborSet k

theorem exists_isKTGrundySeq_length_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : List V, G.IsKTGrundySeq k S ∧ S.length = G.kTGrundyDominationNumber k :=
  exists_isKSeqGrundy_length_eq G.neighborSet G.neighborSet k

lemma kGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kGrundyDominationNumber k ≤ Nat.card V :=
  (G.kGrundyDominationNumber_le_iff k _).mpr fun _ hS ↦ hS.length_le_natCard

lemma kLGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Nat.card V :=
  (G.kLGrundyDominationNumber_le_iff k _).mpr fun _ hS ↦ hS.length_le_natCard

lemma kZGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kZGrundyDominationNumber k ≤ Nat.card V :=
  (G.kZGrundyDominationNumber_le_iff k _).mpr fun _ hS ↦ hS.length_le_natCard

lemma kTGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kTGrundyDominationNumber k ≤ Nat.card V :=
  (G.kTGrundyDominationNumber_le_iff k _).mpr fun _ hS ↦ hS.length_le_natCard

lemma kGrundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kGrundyDominationNumber k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.kGrundyDominationNumber_le_natCard k

lemma kLGrundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.kLGrundyDominationNumber_le_natCard k

lemma kZGrundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kZGrundyDominationNumber k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.kZGrundyDominationNumber_le_natCard k

lemma kTGrundyDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kTGrundyDominationNumber k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.kTGrundyDominationNumber_le_natCard k

@[simp] lemma kGrundyDominationNumber_zero (G : SimpleGraph V) : G.kGrundyDominationNumber 0 = 0 :=
  kSeqGrundyNum_zero G.closedNeighborSet G.closedNeighborSet

@[simp] lemma kLGrundyDominationNumber_zero (G : SimpleGraph V) :
    G.kLGrundyDominationNumber 0 = 0 := kSeqGrundyNum_zero G.closedNeighborSet G.neighborSet

@[simp] lemma kZGrundyDominationNumber_zero (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 0 = 0 := kSeqGrundyNum_zero G.neighborSet G.closedNeighborSet

@[simp] lemma kTGrundyDominationNumber_zero (G : SimpleGraph V) :
    G.kTGrundyDominationNumber 0 = 0 := kSeqGrundyNum_zero G.neighborSet G.neighborSet

lemma kGrundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kGrundyDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kGrundyDominationNumber_le_natCard k).trans_eq Nat.card_of_isEmpty)

lemma kLGrundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kLGrundyDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kLGrundyDominationNumber_le_natCard k).trans_eq Nat.card_of_isEmpty)

lemma kZGrundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kZGrundyDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kZGrundyDominationNumber_le_natCard k).trans_eq Nat.card_of_isEmpty)

lemma kTGrundyDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.kTGrundyDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kTGrundyDominationNumber_le_natCard k).trans_eq Nat.card_of_isEmpty)

lemma one_le_kGrundyDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ G.kGrundyDominationNumber k :=
  let ⟨v⟩ := ‹Nonempty V›
  ((G.isKGrundySeq_singleton_iff k v).mpr hk).length_le_kGrundyDominationNumber

lemma one_le_kLGrundyDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ G.kLGrundyDominationNumber k :=
  let ⟨v⟩ := ‹Nonempty V›
  ((G.isKLGrundySeq_singleton_iff k v).mpr hk).length_le_kLGrundyDominationNumber

lemma kGrundyDominationNumber_mono_k [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k ≤ j) :
    G.kGrundyDominationNumber k ≤ G.kGrundyDominationNumber j :=
  kSeqGrundyNum_mono_k G.closedNeighborSet G.closedNeighborSet hkj

lemma kLGrundyDominationNumber_mono_k [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k ≤ j) :
    G.kLGrundyDominationNumber k ≤ G.kLGrundyDominationNumber j :=
  kSeqGrundyNum_mono_k G.closedNeighborSet G.neighborSet hkj

lemma kZGrundyDominationNumber_mono_k [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k ≤ j) :
    G.kZGrundyDominationNumber k ≤ G.kZGrundyDominationNumber j :=
  kSeqGrundyNum_mono_k G.neighborSet G.closedNeighborSet hkj

lemma kTGrundyDominationNumber_mono_k [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k ≤ j) :
    G.kTGrundyDominationNumber k ≤ G.kTGrundyDominationNumber j :=
  kSeqGrundyNum_mono_k G.neighborSet G.neighborSet hkj

theorem Iso.kGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : G.kGrundyDominationNumber k = H.kGrundyDominationNumber k :=
  kSeqGrundyNum_eq_of_equiv e.toEquiv e.image_closedNeighborSet e.image_closedNeighborSet k

theorem Iso.kLGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : G.kLGrundyDominationNumber k = H.kLGrundyDominationNumber k :=
  kSeqGrundyNum_eq_of_equiv e.toEquiv e.image_closedNeighborSet (iso_image_neighborSet e) k

theorem Iso.kZGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : G.kZGrundyDominationNumber k = H.kZGrundyDominationNumber k :=
  kSeqGrundyNum_eq_of_equiv e.toEquiv (iso_image_neighborSet e) e.image_closedNeighborSet k

theorem Iso.kTGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : G.kTGrundyDominationNumber k = H.kTGrundyDominationNumber k :=
  kSeqGrundyNum_eq_of_equiv e.toEquiv (iso_image_neighborSet e) (iso_image_neighborSet e) k

/-- At $k = 1$, $\gamma_{\mathrm{gr}}^1(G) = \gamma_{\mathrm{gr}}(G)$. -/
@[simp] theorem kGrundyDominationNumber_one (G : SimpleGraph V) :
    G.kGrundyDominationNumber 1 = G.grundyDominationNumber := by
  rw [kGrundyDominationNumber_def, grundyDominationNumber_def]; simp_rw [isKGrundySeq_one_iff]

/-- At $k = 1$, $\gamma_{\mathrm{gr}}^{Z, 1}(G) = \gamma_{\mathrm{gr}}^Z(G)$. -/
@[simp] theorem kZGrundyDominationNumber_one (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 = G.zGrundyDominationNumber := by
  rw [kZGrundyDominationNumber_def, zGrundyDominationNumber_def]; simp_rw [isKZGrundySeq_one_iff]

/-- At $k = 1$, $\gamma_{\mathrm{gr}}^{t, 1}(G) = \gamma_{\mathrm{gr}}^t(G)$. -/
@[simp] theorem kTGrundyDominationNumber_one (G : SimpleGraph V) :
    G.kTGrundyDominationNumber 1 = G.totalGrundyDominationNumber := by
  rw [kTGrundyDominationNumber_def, totalGrundyDominationNumber_def]
  simp_rw [isKTGrundySeq_one_iff]

/-- For every finite graph and $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^k(G)$. -/
theorem kZGrundyDominationNumber_le_kGrundyDominationNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) : G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k :=
  kSeqGrundyNum_le_of_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) k

/-- For every finite graph and $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^{t, k}(G)$. -/
theorem kZGrundyDominationNumber_le_kTGrundyDominationNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) : G.kZGrundyDominationNumber k ≤ G.kTGrundyDominationNumber k :=
  kSeqGrundyNum_le_of_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet k

/-- For every finite graph and $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{t, k}(G) \le \gamma_{\mathrm{gr}}^{L, k}(G)$. -/
theorem kTGrundyDominationNumber_le_kLGrundyDominationNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) : G.kTGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k :=
  kSeqGrundyNum_le_of_mono_nbhd G.neighborSet_subset_closedNeighborSet (fun _ ↦ Set.Subset.rfl) k

/-- For every finite graph and $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^k(G) \le \gamma_{\mathrm{gr}}^{L, k}(G)$. -/
theorem kGrundyDominationNumber_le_kLGrundyDominationNumber [Finite V]
    (G : SimpleGraph V) (k : ℕ) : G.kGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k :=
  kSeqGrundyNum_le_of_mono_nbhd (fun _ ↦ Set.Subset.rfl) G.neighborSet_subset_closedNeighborSet k

end KDominationNumbers

end SimpleGraph
