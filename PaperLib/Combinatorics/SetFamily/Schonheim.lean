module

public import PaperLib.Combinatorics.SetFamily.CoveringDesign
public import PaperLib.Combinatorics.BlockDesign.TDesign

/-!
# Covering Design Extensions, t-Design Bridges, and Schönheim's Lower Bound

This module extends `PaperLib.Combinatorics.SetFamily.CoveringDesign` (`Finset.IsCoveringDesign`
and `Finset.coveringNumber`) with basic monotonicity, nonemptiness, `Finset.IsTDesign` bridge, and
equivalence-transport APIs, together with Schönheim's recursive lower bound (`Finset.schonheimBound`
and `Finset.schonheimBound_le_coveringNumber`) and exact covering numbers for block sizes `k = 2`
and `k = |V| - 1` at strength `t = 2`.

## Main declarations

- `Finset.IsCoveringDesign.subset_powersetCard`, `Finset.IsCoveringDesign.subset_ground`,
  `Finset.IsCoveringDesign.card_block`, `Finset.IsCoveringDesign.exists_superset`,
  `Finset.IsCoveringDesign.nonempty_and_le`, `Finset.IsCoveringDesign.nonempty`,
  `Finset.IsCoveringDesign.le_of_isCoveringDesign`, `Finset.IsCoveringDesign.mono`,
  `Finset.IsTDesign.isCoveringDesign`, `Equiv.isCoveringDesign_map_iff`,
  `Equiv.isCoveringDesign_univ_image_iff`: structural properties, `t`-design bridge, and
  bijection transport for `Finset.IsCoveringDesign`.
- `Finset.coveringNumber_pos`, `Finset.exists_isCoveringDesign_of_le_card`,
  `Equiv.coveringNumber_map`, `Equiv.coveringNumber_univ_congr`: positivity, intermediate-size
  existence, and bijection invariance for `Finset.coveringNumber`.
- `Finset.schonheimBound`, `Finset.schonheimBound_zero`, `Finset.schonheimBound_succ`,
  `Finset.schonheimBound_pos`, `Finset.schonheimBound_two_eq`, `Finset.schonheimBound_le_card`,
  `Finset.schonheimBound_le_coveringNumber`, `Finset.coveringNumber_two_two`,
  `Finset.coveringNumber_sub_one_two`: Schönheim's recursive lower bound and exact evaluations for
  `k = 2` and `k = |V| - 1` at strength `t = 2`.
- `Finset.exists_nontrivial_schonheim_coveringDesign`,
  `Finset.exists_nontrivial_not_schonheim_coveringDesign`: concrete `[Nontrivial]` sharpness and
  non-covering witnesses on `Fin 4`.

## References

* Jessica Bariffi, Antonia Wachter-Zeh, Eitan Yaakobi, *Sequence Reconstruction over Coloring
  Channels for Protein Identification*, arXiv:2508.02229 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Finset

section CoveringExtensions

variable {α : Type*}

/-- Every `(V, k, t)`-covering design is a subfamily of `V.powersetCard k`. -/
theorem IsCoveringDesign.subset_powersetCard {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) : F ⊆ V.powersetCard k :=
  ((isCoveringDesign_def V k t F).mp hF).1

/-- Every block of a `(V, k, t)`-covering design is a subset of `V`. -/
theorem IsCoveringDesign.subset_ground {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) {b : Finset α} (hb : b ∈ F) : b ⊆ V :=
  (mem_powersetCard.mp (hF.subset_powersetCard hb)).1

/-- Every block of a `(V, k, t)`-covering design has cardinality `k`. -/
theorem IsCoveringDesign.card_block {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) {b : Finset α} (hb : b ∈ F) : b.card = k :=
  (mem_powersetCard.mp (hF.subset_powersetCard hb)).2

/-- Every `t`-element subset `T ⊆ V` is contained in at least one block of a
`(V, k, t)`-covering design. -/
theorem IsCoveringDesign.exists_superset {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) {T : Finset α} (hTV : T ⊆ V) (hT : T.card = t) :
    ∃ b ∈ F, T ⊆ b :=
  ((isCoveringDesign_def V k t F).mp hF).2 T (mem_powersetCard.mpr ⟨hTV, hT⟩)

/-- Any `(V, k, t)`-covering design with `t ≤ V.card` is nonempty and satisfies
`t ≤ k ∧ k ≤ V.card`. -/
theorem IsCoveringDesign.nonempty_and_le {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) (htV : t ≤ V.card) :
    F.Nonempty ∧ t ≤ k ∧ k ≤ V.card := by
  obtain ⟨T, hTV, hT⟩ := exists_subset_card_eq htV
  obtain ⟨b, hb, hTb⟩ := hF.exists_superset hTV hT
  refine ⟨⟨b, hb⟩, ?_, ?_⟩
  · calc t = T.card := hT.symm
      _ ≤ b.card := card_le_card hTb
      _ = k := hF.card_block hb
  · calc k = b.card := (hF.card_block hb).symm
      _ ≤ V.card := card_le_card (hF.subset_ground hb)

/-- Any `(V, k, t)`-covering design with `t ≤ V.card` is nonempty. -/
theorem IsCoveringDesign.nonempty {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) (htV : t ≤ V.card) : F.Nonempty :=
  (hF.nonempty_and_le htV).1

/-- Any `(V, k, t)`-covering design with `t ≤ V.card` satisfies `t ≤ k ∧ k ≤ V.card`. -/
theorem IsCoveringDesign.le_of_isCoveringDesign {V : Finset α} {k t : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V k t F) (htV : t ≤ V.card) : t ≤ k ∧ k ≤ V.card :=
  (hF.nonempty_and_le htV).2

/-- Enlarging a `(V, k, t)`-covering design within `V.powersetCard k` preserves the covering
design property. -/
theorem IsCoveringDesign.mono {V : Finset α} {k t : ℕ} {F₁ F₂ : Finset (Finset α)}
    (hF₁ : IsCoveringDesign V k t F₁) (hsub : F₁ ⊆ F₂) (hF₂ : F₂ ⊆ V.powersetCard k) :
    IsCoveringDesign V k t F₂ := by
  rw [isCoveringDesign_def]
  refine ⟨hF₂, fun T hT ↦ ?_⟩
  obtain ⟨b, hb, hTb⟩ := ((isCoveringDesign_def V k t F₁).mp hF₁).2 T hT
  exact ⟨b, hsub hb, hTb⟩

/-- Every combinatorial `t`-`(v, k, l)`-design (which automatically has `0 < l`) is a
`(Finset.univ, k, t)`-covering design on `V`. -/
theorem IsTDesign.isCoveringDesign {V : Type*} [Fintype V] {B : Finset (Finset V)}
    {t v k l : ℕ} (hB : B.IsTDesign t v k l) :
    IsCoveringDesign (Finset.univ : Finset V) k t B := by
  classical
  rw [isCoveringDesign_iff]
  refine ⟨fun b hb ↦ ⟨subset_univ b, hB.card_block hb⟩, fun T _ hT ↦ ?_⟩
  have hpos : 0 < (B.filter (fun b ↦ T ⊆ b)).card := by
    rw [hB.card_filter_subset_eq hT]
    exact hB.pos
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  rw [mem_filter] at hb
  exact ⟨b, hb.1, hb.2⟩

/-- When `t ≤ k ≤ V.card`, `coveringNumber V k t` is strictly positive. -/
theorem coveringNumber_pos {V : Finset α} {k t : ℕ} (htk : t ≤ k) (hkV : k ≤ V.card) :
    0 < coveringNumber V k t := by
  obtain ⟨F, hF, hcard⟩ := exists_isCoveringDesign_card_eq_coveringNumber htk hkV
  rw [← hcard]
  exact (hF.nonempty (htk.trans hkV)).card_pos

/-- When `t ≤ k ≤ V.card`, for every `m` with `coveringNumber V k t ≤ m ≤ V.card.choose k`, there
exists a `(V, k, t)`-covering design of cardinality `m`. -/
theorem exists_isCoveringDesign_of_le_card {V : Finset α} {k t m : ℕ} (htk : t ≤ k)
    (hkV : k ≤ V.card) (hmin : coveringNumber V k t ≤ m) (hmax : m ≤ V.card.choose k) :
    ∃ F : Finset (Finset α), IsCoveringDesign V k t F ∧ F.card = m := by
  classical
  obtain ⟨F₀, hF₀, hcard₀⟩ := exists_isCoveringDesign_card_eq_coveringNumber htk hkV
  let U : Finset (Finset α) := V.powersetCard k
  have hsubU : F₀ ⊆ U := hF₀.subset_powersetCard
  have hUcard : U.card = V.card.choose k := card_powersetCard k V
  have hdiff : m - F₀.card ≤ (U \ F₀).card := by
    rw [card_sdiff_of_subset hsubU, hUcard, hcard₀]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq hdiff
  have hdisj : Disjoint F₀ D := disjoint_left.mpr fun b hbF hbD ↦
    (mem_sdiff.mp (hDsub hbD)).2 hbF
  refine ⟨F₀ ∪ D, hF₀.mono subset_union_left ?_, ?_⟩
  · exact union_subset hsubU (hDsub.trans sdiff_subset)
  · rw [card_union_of_disjoint hdisj, hDcard, hcard₀]
    omega

end CoveringExtensions

end Finset

namespace Equiv

section EquivTransport

variable {α β V W : Type*}

/-- Bijection invariance of `Finset.IsCoveringDesign` under `Finset.map`. -/
theorem isCoveringDesign_map_iff (e : α ≃ β) {U : Finset α} {k t : ℕ}
    {F : Finset (Finset α)} :
    Finset.IsCoveringDesign (U.map e.toEmbedding) k t
        (F.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      Finset.IsCoveringDesign U k t F := by
  refine ⟨fun hW ↦ ?_, fun hU ↦ Finset.isCoveringDesign_map e.toEmbedding hU⟩
  rw [Finset.isCoveringDesign_iff] at hW ⊢
  refine ⟨fun b hb ↦ ?_, fun T hTU hT ↦ ?_⟩
  · have hb' : b.map e.toEmbedding ∈
        F.map (Finset.mapEmbedding e.toEmbedding).toEmbedding :=
      Finset.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨hsub, hcard⟩ := hW.1 _ hb'
    refine ⟨fun x hx ↦ ?_, by simpa using hcard⟩
    obtain ⟨y, hyU, hyx⟩ := Finset.mem_map.mp (hsub (Finset.mem_map_of_mem _ hx))
    exact e.injective hyx ▸ hyU
  · obtain ⟨bW, hbW, hsub⟩ := hW.2 (T.map e.toEmbedding)
      (Finset.map_subset_map.mpr hTU) (by simpa using hT)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hbW
    refine ⟨b, hb, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (hsub (Finset.mem_map_of_mem _ hx))
    exact e.injective hyx ▸ hy

/-- Bijection invariance of `Finset.IsCoveringDesign` on `Finset.univ` under `Finset.image`. -/
theorem isCoveringDesign_univ_image_iff [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) {B : Finset (Finset V)} {k t : ℕ} :
    Finset.IsCoveringDesign (Finset.univ : Finset W) k t (B.image (fun b ↦ b.image e)) ↔
      Finset.IsCoveringDesign (Finset.univ : Finset V) k t B := by
  have huniv : (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
    ext w
    simp
  have himg : B.image (fun b ↦ b.image e) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    ext bW
    simp [Finset.mapEmbedding_apply, Finset.map_eq_image]
  rw [himg, ← huniv, e.isCoveringDesign_map_iff]

/-- Bijection invariance of `Finset.coveringNumber` under `Finset.map`. -/
theorem coveringNumber_map (e : α ≃ β) (U : Finset α) (k t : ℕ) :
    Finset.coveringNumber (U.map e.toEmbedding) k t = Finset.coveringNumber U k t := by
  refine le_antisymm (Finset.coveringNumber_map_le e.toEmbedding U k t) ?_
  have hback : (U.map e.toEmbedding).map e.symm.toEmbedding = U := by
    ext x
    simp
  have hle := Finset.coveringNumber_map_le e.symm.toEmbedding (U.map e.toEmbedding) k t
  rwa [hback] at hle

/-- `Finset.coveringNumber Finset.univ k t` is invariant under equivalences `V ≃ W`. -/
theorem coveringNumber_univ_congr [Fintype V] [Fintype W] (e : V ≃ W) (k t : ℕ) :
    Finset.coveringNumber (Finset.univ : Finset W) k t =
      Finset.coveringNumber (Finset.univ : Finset V) k t := by
  have huniv : (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
    ext w
    simp
  rw [← huniv, e.coveringNumber_map]

end EquivTransport

end Equiv

namespace Finset

section SchonheimBound

variable {α : Type*}

/-- Schönheim's recursive lower bound
$\lceil \frac{v}{k} \lceil \frac{v-1}{k-1} \cdots \rceil \rceil$
for `(v, k, t)`-covering designs (`schonheimBound v k 0 = 1`, and for `t + 1` equal to
`⌈v * schonheimBound (v - 1) (k - 1) t / k⌉`). -/
@[expose] def schonheimBound : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | v, k, t + 1 => (v * schonheimBound (v - 1) (k - 1) t + k - 1) / k

/-- Base case `t = 0` of `Finset.schonheimBound`. -/
@[simp]
theorem schonheimBound_zero (v k : ℕ) : schonheimBound v k 0 = 1 :=
  rfl

/-- Recursive step of `Finset.schonheimBound`. -/
theorem schonheimBound_succ (v k t : ℕ) :
    schonheimBound v k (t + 1) = (v * schonheimBound (v - 1) (k - 1) t + k - 1) / k :=
  rfl

/-- Schönheim's lower bound is strictly positive whenever `1 ≤ k` and `t ≤ k ≤ v`. -/
theorem schonheimBound_pos : ∀ {v k t : ℕ}, 1 ≤ k → t ≤ k → k ≤ v → 0 < schonheimBound v k t
  | _, _, 0, _, _, _ => by simp
  | v, k, t + 1, hk, htk, hkv => by
    have hrec : 0 < schonheimBound (v - 1) (k - 1) t := by
      rcases eq_or_lt_of_le htk with h | ht
      · have : t = k - 1 := by omega
        subst this
        rcases eq_or_lt_of_le (show 1 ≤ k from hk) with rfl | hk2
        · simp
        · exact schonheimBound_pos (by omega) le_rfl (by omega)
      · exact schonheimBound_pos (by omega) (by omega) (by omega)
    have hvpos : 0 < v := hk.trans hkv
    have hnum : k ≤ v * schonheimBound (v - 1) (k - 1) t + k - 1 := by
      have : 1 ≤ v * schonheimBound (v - 1) (k - 1) t := Nat.mul_pos hvpos hrec
      omega
    simpa [schonheimBound_succ] using Nat.div_pos hnum hk

/-- Explicit closed form of Schönheim's bound for strength `t = 2`:
`⌈v * ⌈(v - 1) / (k - 1)⌉ / k⌉`. -/
theorem schonheimBound_two_eq (v k : ℕ) :
    schonheimBound v k 2 = (v * ((v - 1 + (k - 1) - 1) / (k - 1)) + k - 1) / k := by
  simp [schonheimBound]

/-- Double counting of point-block incidences for a finite family `F` of subsets of `V`. -/
private theorem sum_card_filter_mem_eq_sum_card [DecidableEq α]
    {V : Finset α} {F : Finset (Finset α)} (hsub : ∀ b ∈ F, b ⊆ V) :
    ∑ x ∈ V, (F.filter (fun b ↦ x ∈ b)).card = ∑ b ∈ F, b.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb ↦ ?_
  have h1 : (∑ x ∈ V, if x ∈ b then 1 else 0) = (V.filter (fun x ↦ x ∈ b)).card := by
    rw [card_filter]
  have h2 : V.filter (fun x ↦ x ∈ b) = b := by
    ext x
    exact ⟨fun hx ↦ (mem_filter.mp hx).2, fun hx ↦ mem_filter.mpr ⟨hsub b hb hx, hx⟩⟩
  rw [h1, h2]

/-- Derived covering design at a point `x ∈ V`: the blocks of `F` containing `x`, with `x` erased,
form a `(V.erase x, k - 1, t)`-covering design when `F` is a `(V, k, t + 1)`-covering design. -/
private theorem isCoveringDesign_derived [DecidableEq α] {V : Finset α}
    {F : Finset (Finset α)} {k t : ℕ} (hF : IsCoveringDesign V k (t + 1) F) {x : α}
    (hxV : x ∈ V) :
    IsCoveringDesign (V.erase x) (k - 1) t
      ((F.filter (fun b ↦ x ∈ b)).image (fun b ↦ b.erase x)) := by
  rw [isCoveringDesign_iff]
  refine ⟨?_, ?_⟩
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    rw [mem_filter] at hb
    refine ⟨erase_subset_erase x (hF.subset_ground hb.1), ?_⟩
    rw [card_erase_of_mem hb.2, hF.card_block hb.1]
  · intro T hTV hT
    have hxT : x ∉ T := fun hx ↦ notMem_erase x V (hTV hx)
    have hT'V : insert x T ⊆ V := insert_subset hxV (hTV.trans (erase_subset x V))
    have hT'card : (insert x T).card = t + 1 := by
      rw [card_insert_of_notMem hxT, hT]
    obtain ⟨b, hb, hT'b⟩ := hF.exists_superset hT'V hT'card
    have hxb : x ∈ b := hT'b (mem_insert_self x T)
    refine ⟨b.erase x, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩, fun y hy ↦ ?_⟩
    exact mem_erase.mpr ⟨fun hyx ↦ hxT (hyx ▸ hy), hT'b (mem_insert_of_mem hy)⟩

/-- **Schönheim's lower bound (1964)**: every `(V, k, t)`-covering design with `1 ≤ t ≤ k ≤ V.card`
has at least `schonheimBound V.card k t` blocks. -/
theorem schonheimBound_le_card :
    ∀ {t : ℕ} {α : Type*} {V : Finset α} {F : Finset (Finset α)} {k : ℕ},
      1 ≤ t → t ≤ k → k ≤ V.card → IsCoveringDesign V k t F →
      schonheimBound V.card k t ≤ F.card
  | 0, _, _, _, _, h1, _, _, _ => by omega
  | 1, α, V, F, k, _, hk, hkV, hF => by
    classical
    have hsum1 : ∑ b ∈ F, b.card = F.card * k := by
      rw [sum_congr rfl (fun b hb ↦ hF.card_block hb), sum_const, smul_eq_mul]
    have hpoint : ∀ x ∈ V, 1 ≤ (F.filter (fun b ↦ x ∈ b)).card := by
      intro x hxV
      obtain ⟨b, hb, hxb⟩ := hF.exists_superset (singleton_subset_iff.mpr hxV) (card_singleton x)
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, singleton_subset_iff.mp hxb⟩⟩
    have hvle : V.card ≤ F.card * k := by
      calc V.card
          = ∑ _x ∈ V, 1 := by simp
        _ ≤ ∑ x ∈ V, (F.filter (fun b ↦ x ∈ b)).card := sum_le_sum hpoint
        _ = F.card * k := by
          rw [sum_card_filter_mem_eq_sum_card (fun b hb ↦ hF.subset_ground hb), hsum1]
    simp only [schonheimBound, mul_one]
    have hkF : k ≤ F.card * k := Nat.le_mul_of_pos_left k (hF.nonempty (by omega)).card_pos
    exact (Nat.div_le_iff_le_mul (by omega)).mpr (by omega)
  | t + 2, α, V, F, k, _, htk, hkV, hF => by
    classical
    have hsum1 : ∑ b ∈ F, b.card = F.card * k := by
      rw [sum_congr rfl (fun b hb ↦ hF.card_block hb), sum_const, smul_eq_mul]
    have hpoint : ∀ x ∈ V,
        schonheimBound (V.card - 1) (k - 1) (t + 1) ≤ (F.filter (fun b ↦ x ∈ b)).card := by
      intro x hxV
      have hder := isCoveringDesign_derived hF hxV
      have hcard_er : (V.erase x).card = V.card - 1 := card_erase_of_mem hxV
      have hrec := schonheimBound_le_card (t := t + 1) (V := V.erase x)
        (by omega) (by omega) (by omega) hder
      rw [hcard_er] at hrec
      exact hrec.trans card_image_le
    have hvle : V.card * schonheimBound (V.card - 1) (k - 1) (t + 1) ≤ F.card * k := by
      calc V.card * schonheimBound (V.card - 1) (k - 1) (t + 1)
          = ∑ _x ∈ V, schonheimBound (V.card - 1) (k - 1) (t + 1) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ V, (F.filter (fun b ↦ x ∈ b)).card := sum_le_sum hpoint
        _ = F.card * k := by
          rw [sum_card_filter_mem_eq_sum_card (fun b hb ↦ hF.subset_ground hb), hsum1]
    simp only [schonheimBound] at hvle ⊢
    set A := V.card *
      (((V.card - 1) * schonheimBound (V.card - 1 - 1) (k - 1 - 1) t + (k - 1) - 1) / (k - 1))
    have hkF : k ≤ F.card * k := Nat.le_mul_of_pos_left k (hF.nonempty (by omega)).card_pos
    exact (Nat.div_le_iff_le_mul (by omega)).mpr (by omega)

/-- **Schönheim's lower bound** for the covering number `Finset.coveringNumber V k t`:
`schonheimBound V.card k t ≤ coveringNumber V k t` whenever `1 ≤ t ≤ k ≤ V.card`. -/
theorem schonheimBound_le_coveringNumber {V : Finset α} {k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkV : k ≤ V.card) :
    schonheimBound V.card k t ≤ coveringNumber V k t := by
  obtain ⟨F, hF, hcard⟩ := exists_isCoveringDesign_card_eq_coveringNumber htk hkV
  rw [← hcard]
  exact schonheimBound_le_card ht htk hkV hF

/-- Exact covering number for block size `2` and strength `2`:
`coveringNumber V 2 2 = V.card.choose 2` whenever `2 ≤ V.card`. -/
theorem coveringNumber_two_two {V : Finset α} (hV : 2 ≤ V.card) :
    coveringNumber V 2 2 = V.card.choose 2 := by
  apply le_antisymm (coveringNumber_le_choose le_rfl hV)
  have hsch := schonheimBound_le_coveringNumber (V := V) (k := 2) (t := 2)
    (by omega) le_rfl hV
  have hbound : V.card.choose 2 ≤ schonheimBound V.card 2 2 := by
    rw [schonheimBound_two_eq, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    norm_num
    omega
  exact hbound.trans hsch

/-- Exact covering number for block size `V.card - 1` and strength `2`:
`coveringNumber V (V.card - 1) 2 = 3` whenever `3 ≤ V.card`. -/
theorem coveringNumber_sub_one_two {V : Finset α} (hV : 3 ≤ V.card) :
    coveringNumber V (V.card - 1) 2 = 3 := by
  classical
  have hsch := schonheimBound_le_coveringNumber (V := V) (k := V.card - 1) (t := 2)
    (by omega) (by omega) (by omega)
  have hlow : 3 ≤ schonheimBound V.card (V.card - 1) 2 := by
    rw [schonheimBound_two_eq]
    set v := V.card
    have hq1 : 2 ≤ (v - 1 + (v - 1 - 1) - 1) / (v - 1 - 1) := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      omega
    have hnum : 3 * (v - 1) ≤ v * ((v - 1 + (v - 1 - 1) - 1) / (v - 1 - 1)) + (v - 1) - 1 := by
      have : v * 2 ≤ v * ((v - 1 + (v - 1 - 1) - 1) / (v - 1 - 1)) := Nat.mul_le_mul_left v hq1
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hnum
  have hhigh : coveringNumber V (V.card - 1) 2 ≤ 3 := by
    obtain ⟨S, hSV, hS⟩ := exists_subset_card_eq hV
    let F : Finset (Finset α) := S.image (fun x ↦ V.erase x)
    have hFcard : F.card = 3 := by
      rw [card_image_of_injOn, hS]
      intro x hx y hy hxy
      dsimp only at hxy
      by_contra hne
      have hx_mem : x ∈ V.erase y := mem_erase.mpr ⟨hne, hSV hx⟩
      rw [← hxy] at hx_mem
      exact (mem_erase.mp hx_mem).1 rfl
    have hFcov : IsCoveringDesign V (V.card - 1) 2 F := by
      rw [isCoveringDesign_iff]
      refine ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨x, hxS, rfl⟩ := mem_image.mp hb
        exact ⟨erase_subset x V, card_erase_of_mem (hSV hxS)⟩
      · intro T hTV hT
        have hnot : ¬ S ⊆ T := by
          intro hsub
          have := card_le_card hsub
          omega
        obtain ⟨x, hxS, hxT⟩ := not_subset.mp hnot
        refine ⟨V.erase x, mem_image.mpr ⟨x, hxS, rfl⟩, fun y hy ↦ ?_⟩
        exact mem_erase.mpr ⟨fun hyx ↦ hxT (hyx ▸ hy), hTV hy⟩
    exact (coveringNumber_le_of_isCoveringDesign hFcov).trans (le_of_eq hFcard)
  omega

/-- Concrete `[Nontrivial]` sharpness witness: on `Fin 4`, `{1, 2, 3}`, `{0, 2, 3}`, and
`{0, 1, 3}` form a `(4, 3, 2)`-covering design meeting Schönheim's bound `3`. -/
theorem exists_nontrivial_schonheim_coveringDesign :
    ∃ (α : Type) (_ : Nontrivial α) (V : Finset α) (F : Finset (Finset α)),
      IsCoveringDesign V 3 2 F ∧ F.card = schonheimBound V.card 3 2 := by
  let V : Finset (Fin 4) := Finset.univ
  let F : Finset (Finset (Fin 4)) := {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}}
  refine ⟨Fin 4, inferInstance, V, F, ?_, ?_⟩
  · rw [isCoveringDesign_iff]
    refine ⟨by decide, fun T _ hT ↦ ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact absurd rfl hab
    · exact ⟨{1, 2, 3}, by decide, by decide⟩
    · exact ⟨{1, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{1, 2, 3}, by decide, by decide⟩
    · exact absurd rfl hab
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{1, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact absurd rfl hab
  · decide

/-- Concrete `[Nontrivial]` witness of a `3`-uniform subfamily on `Fin 4` that is not a
`(4, 3, 2)`-covering design. -/
theorem exists_nontrivial_not_schonheim_coveringDesign :
    ∃ (α : Type) (_ : Nontrivial α) (V : Finset α) (F : Finset (Finset α)),
      F ⊆ V.powersetCard 3 ∧ ¬ IsCoveringDesign V 3 2 F := by
  refine ⟨Fin 4, inferInstance, Finset.univ, {{1, 2, 3}, {0, 2, 3}}, by decide, fun h ↦ ?_⟩
  obtain ⟨b, hb, hsub⟩ := h.exists_superset (T := {0, 1}) (subset_univ _) (by decide)
  rcases mem_insert.mp hb with rfl | hb'
  · exact absurd (hsub (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)
  · rw [mem_singleton.mp hb'] at hsub
    exact absurd (hsub (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)

end SchonheimBound

end Finset
