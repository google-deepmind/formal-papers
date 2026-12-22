module

public import PaperLib.Combinatorics.Configuration.BlockDesign

import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# Higher Combinatorial `t`-Designs, Subdesign Strength Reduction, and Homogeneous Actions

Combinatorial `t`-`(v, k, l)`-designs (`Finset.IsTDesign`), balanced incomplete block designs
(`Finset.IsBIBD`), and symmetric balanced incomplete block designs (`Finset.IsSymmetricBIBD`) on
finite block families `B : Finset (Finset V)` over a finite point type `V`. We establish transport
of `t`-designs, BIBDs, and symmetric BIBDs across equivalences `V ≃ W`, the subdesign
double-counting identity (via `Finset.card_filter_powersetCard_subset`) and downward strength
reduction from `t`-designs to `s`-designs (`s ≤ t`), bidirectional bridges with
`Configuration.IsBlockDesign`, `Configuration.IsSteinerTwoDesign`, and
`Configuration.IsSymmetricConfig` under the canonical point-block incidence `Membership V B`, the
construction of `t`-designs and BIBDs from `t`-homogeneous group actions, and concrete
`[Nontrivial]` positive and negative witnesses on `Fin 4`.

## Main declarations

- `Finset.instMembershipBlockSubtype`, `Finset.mem_blockSubtype_iff`,
  `Finset.pointCount_blockSubtype`, `Finset.lineCount_blockSubtype_eq_card_filter`,
  `Finset.pairLineCount_blockSubtype_eq_card_filter`,
  `Finset.blockInterCount_blockSubtype_eq_card_inter`: canonical point-block incidence on a block
  family `B : Finset (Finset V)` and `Configuration` count bridges.
- `Finset.IsTDesign`, `Finset.isTDesign_def`, `Finset.isTDesign_iff`, `Finset.IsBIBD`,
  `Finset.isBIBD_def`, `Finset.isBIBD_iff`, `Finset.IsSymmetricBIBD`,
  `Finset.isSymmetricBIBD_iff`: predicates and projections for
  `t`-`(v, k, l)`-designs, `(v, k, l)`-BIBDs, and symmetric `(v, k, l)`-BIBDs without requiring
  `[DecidableEq V]` in their signatures.
- `Finset.IsTDesign.card_filter_subset_mul_choose_eq`, `Finset.IsTDesign.card_mul_choose_eq`,
  `Finset.IsTDesign.of_le`: subdesign double counting, total block identity
  `#B * k.choose t = l * v.choose t`, and downward strength reduction to `s`-designs for
  `s ≤ t ≤ k ≤ v`.
- `Equiv.isTDesign_map_iff`, `Equiv.isTDesign_image_iff`, `Equiv.isBIBD_map_iff`,
  `Equiv.isSymmetricBIBD_map_iff`, `Finset.isBIBD_iff_configurationIsBlockDesign`,
  `Finset.IsSymmetricBIBD.configurationIsSymmetricConfig`: equivalence invariance and bridges to
  `Configuration.IsBlockDesign` and `Configuration.IsSymmetricConfig`.
- `Finset.isTDesign_of_mulAction_homogeneous`, `Finset.isBIBD_of_mulAction_two_homogeneous`,
  `Finset.exists_perm_image_smul_eq`, `Finset.isTDesign_powersetCard_univ`,
  `Finset.isSymmetricBIBD_powersetCard_three_fin_four`, `Finset.not_isTDesign_empty_fin_four`:
  `t`-homogeneous group action construction, complete uniform `t`-designs via `Equiv.Perm V`, and
  concrete `[Nontrivial]` witnesses on `Fin 4`.
-/

@[expose] public section

namespace Finset

section MembershipAndDefs

variable {V : Type*}

/-- Canonical point-block incidence on a finite family of blocks `B : Finset (Finset V)`, declaring
a point `p : V` incident to a block `β : B` when `p ∈ β.1`. -/
instance instMembershipBlockSubtype (B : Finset (Finset V)) : Membership V B :=
  ⟨fun β p ↦ p ∈ β.val⟩

/-- Point-block membership `p ∈ β` for `β : B` unfolds to `p ∈ β.1`. -/
@[simp, grind =]
lemma mem_blockSubtype_iff {B : Finset (Finset V)} {p : V} {β : B} :
    p ∈ β ↔ p ∈ β.val := Iff.rfl

/-- Decidable point-block incidence on `B : Finset (Finset V)` when `DecidableEq V`. -/
instance instDecidableMemBlockSubtype [DecidableEq V] (B : Finset (Finset V)) (p : V) (β : B) :
    Decidable (p ∈ β) :=
  inferInstanceAs (Decidable (p ∈ β.val))

variable [Fintype V]

/-- A finite family `B : Finset (Finset V)` of blocks on a finite type `V` is a
`t`-`(v, k, l)`-*design* (`Finset.IsTDesign`) if `Fintype.card V = v`, `0 < l`, every block
`β ∈ B` has cardinality `#β = k`, and every `t`-element subset `T ⊆ V` is contained in `l` blocks
of `B`. -/
def IsTDesign (t v k l : ℕ) (B : Finset (Finset V)) : Prop :=
  Fintype.card V = v ∧ 0 < l ∧ (∀ β ∈ B, #β = k) ∧
    ∀ T : Finset V, #T = t → (by classical exact #(B.filter (T ⊆ ·))) = l

/-- Definitional unfolding of `Finset.IsTDesign` without requiring `[DecidableEq V]`. -/
lemma isTDesign_def (t v k l : ℕ) (B : Finset (Finset V)) :
    B.IsTDesign t v k l ↔
      Fintype.card V = v ∧ 0 < l ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = t → (by classical exact #(B.filter (T ⊆ ·))) = l := Iff.rfl

/-- Characterization of `Finset.IsTDesign` using an explicit `[DecidableEq V]` instance. -/
@[simp, grind =]
lemma isTDesign_iff [DecidableEq V] {t v k l : ℕ} {B : Finset (Finset V)} :
    B.IsTDesign t v k l ↔
      Fintype.card V = v ∧ 0 < l ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = t → #(B.filter (T ⊆ ·)) = l := by
  rw [isTDesign_def]; congr!

/-- The point carrier `V` of a `t`-`(v, k, l)`-design has cardinality `v`. -/
lemma IsTDesign.card_ground {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    Fintype.card V = v := hB.1

/-- The replication index `l` of a `t`-`(v, k, l)`-design is strictly positive. -/
lemma IsTDesign.pos {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    0 < l := hB.2.1

/-- Every block `β ∈ B` of a `t`-`(v, k, l)`-design has cardinality `k`. -/
lemma IsTDesign.card_block {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    {β : Finset V} (hβ : β ∈ B) : #β = k := hB.2.2.1 β hβ

/-- Every `t`-element subset `T ⊆ V` is contained in `l` blocks of a `t`-`(v, k, l)`-design. -/
lemma IsTDesign.card_filter_subset_eq [DecidableEq V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) {T : Finset V} (hT : #T = t) :
    #(B.filter (T ⊆ ·)) = l := (isTDesign_iff.mp hB).2.2.2 T hT

/-- Any `t`-`(v, k, l)`-design with `t ≤ v` has a nonempty block family and `t ≤ k ∧ k ≤ v`. -/
lemma IsTDesign.nonempty_and_le {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    (htv : t ≤ v) : B.Nonempty ∧ t ≤ k ∧ k ≤ v := by
  classical
  have hcard_univ : #(univ : Finset V) = v := by simp [hB.card_ground]
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hcard_univ ▸ htv)
  obtain ⟨β, hβ⟩ := card_pos.mp (hB.card_filter_subset_eq hT ▸ hB.pos)
  rw [mem_filter] at hβ
  exact ⟨⟨β, hβ.1⟩, hT ▸ hB.card_block hβ.1 ▸ card_le_card hβ.2,
    hB.card_block hβ.1 ▸ hcard_univ ▸ card_le_card (subset_univ β)⟩

/-- Any `t`-`(v, k, l)`-design with `t ≤ v` is nonempty. -/
lemma IsTDesign.nonempty {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    (htv : t ≤ v) : B.Nonempty := (hB.nonempty_and_le htv).1

/-- In any `t`-`(v, k, l)`-design with `t ≤ v`, the parameters satisfy `t ≤ k` and `k ≤ v`. -/
lemma IsTDesign.le_of_isTDesign {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    (htv : t ≤ v) : t ≤ k ∧ k ≤ v := (hB.nonempty_and_le htv).2

/-- A *balanced incomplete block design* (`Finset.IsBIBD`) with parameters `(v, k, l)` is a
`2`-`(v, k, l)`-design on `V`. -/
def IsBIBD (v k l : ℕ) (B : Finset (Finset V)) : Prop := B.IsTDesign 2 v k l

/-- Definitional unfolding of `Finset.IsBIBD` as a `2`-design. -/
lemma isBIBD_def (v k l : ℕ) (B : Finset (Finset V)) :
    B.IsBIBD v k l ↔ B.IsTDesign 2 v k l := Iff.rfl

/-- Explicit characterization of a `(v, k, l)`-BIBD using `[DecidableEq V]`. -/
@[simp, grind =]
lemma isBIBD_iff [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)} :
    B.IsBIBD v k l ↔
      Fintype.card V = v ∧ 0 < l ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = 2 → #(B.filter (T ⊆ ·)) = l := by
  rw [isBIBD_def, isTDesign_iff]

/-- The point carrier `V` of a `(v, k, l)`-BIBD has cardinality `v`. -/
lemma IsBIBD.card_ground {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v k l) :
    Fintype.card V = v := hB.1

/-- The index `l` of a `(v, k, l)`-BIBD is strictly positive. -/
lemma IsBIBD.pos {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v k l) : 0 < l := hB.2.1

/-- Every block `β ∈ B` of a `(v, k, l)`-BIBD has cardinality `k`. -/
lemma IsBIBD.card_block {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v k l)
    {β : Finset V} (hβ : β ∈ B) : #β = k := hB.2.2.1 β hβ

/-- Every `2`-element subset `T ⊆ V` is contained in `l` blocks of a `(v, k, l)`-BIBD. -/
lemma IsBIBD.card_filter_subset_eq [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v k l) {T : Finset V} (hT : #T = 2) :
    #(B.filter (T ⊆ ·)) = l := IsTDesign.card_filter_subset_eq hB hT

/-- Every pair of distinct points `x ≠ y` in `V` lies in `l` blocks of a `(v, k, l)`-BIBD. -/
lemma IsBIBD.card_filter_pair_eq [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v k l) {x y : V} (hxy : x ≠ y) :
    #(B.filter (fun β ↦ x ∈ β ∧ y ∈ β)) = l := by
  have hsub : B.filter (fun β ↦ x ∈ β ∧ y ∈ β) = B.filter ({x, y} ⊆ ·) := by
    ext β; simp [insert_subset_iff, singleton_subset_iff]
  rw [hsub]; exact hB.card_filter_subset_eq (card_pair hxy)

/-- A *symmetric balanced incomplete block design* (`Finset.IsSymmetricBIBD`) with parameters
`(v, k, l)` is a `(v, k, l)`-BIBD `B` with `#B = v`. -/
def IsSymmetricBIBD (v k l : ℕ) (B : Finset (Finset V)) : Prop := B.IsBIBD v k l ∧ #B = v

/-- A block family `B` is a symmetric `(v, k, l)`-BIBD iff it is a `(v, k, l)`-BIBD with
`#B = v`. -/
@[simp, grind =]
lemma isSymmetricBIBD_iff {v k l : ℕ} {B : Finset (Finset V)} :
    B.IsSymmetricBIBD v k l ↔ B.IsBIBD v k l ∧ #B = v := Iff.rfl

/-- Every symmetric `(v, k, l)`-BIBD is a `(v, k, l)`-BIBD. -/
lemma IsSymmetricBIBD.isBIBD {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) :
    B.IsBIBD v k l := hB.1

/-- Every symmetric `(v, k, l)`-BIBD is a `2`-`(v, k, l)`-design. -/
lemma IsSymmetricBIBD.isTDesign {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) : B.IsTDesign 2 v k l := hB.1

/-- The number of blocks in a symmetric `(v, k, l)`-BIBD equals `v`. -/
lemma IsSymmetricBIBD.card_blocks {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) : #B = v := hB.2

end MembershipAndDefs

section EquivTransport

variable {V W : Type*}

private lemma map_mapEmbedding_symm_map (e : V ≃ W) (B : Finset (Finset V)) :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).map
      (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding = B := by
  ext β
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨?_, fun hβ ↦ ⟨β.map e.toEmbedding, ⟨β, hβ, rfl⟩, e.finsetCongr.symm_apply_apply β⟩⟩
  rintro ⟨_, ⟨β₀, hβ₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hβ₀

/-- Transporting a `t`-`(v, k, l)`-design along an equivalence `e : V ≃ W` via
`Finset.mapEmbedding` yields a `t`-`(v, k, l)`-design on `W`. -/
lemma _root_.Equiv.isTDesign_map [Fintype V] [Fintype W] (e : V ≃ W) {t v k l : ℕ}
    {B : Finset (Finset V)} (h : B.IsTDesign t v k l) :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsTDesign t v k l := by
  classical
  rw [isTDesign_iff] at h ⊢
  refine ⟨(Fintype.card_congr e.symm).trans h.1, h.2.1, fun γ hγ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_map.mp hγ with ⟨β, hβ, rfl⟩; simpa using h.2.2.1 β hβ
  · have hTe : #(T.map e.symm.toEmbedding) = t := by simpa using hT
    rw [← h.2.2.2 (T.map e.symm.toEmbedding) hTe]
    refine Finset.card_bij (fun γ _ ↦ γ.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro γ hγ
      rw [mem_filter, mem_map] at hγ
      rcases hγ with ⟨⟨β, hβ, rfl⟩, hsub⟩
      rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hsub ⊢
      rw [mem_filter, ← Equiv.finsetCongr_apply e β, ← Equiv.finsetCongr_apply e.symm,
        ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply]
      have hsub' := (map_subset_map (f := e.symm.toEmbedding)).mpr hsub
      rw [← Equiv.finsetCongr_apply e β, ← Equiv.finsetCongr_apply e.symm (e.finsetCongr β),
        ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply] at hsub'
      exact ⟨hβ, hsub'⟩
    · intro γ₁ _ γ₂ _ heq; exact map_injective e.symm.toEmbedding heq
    · intro β hβ
      rw [mem_filter] at hβ
      refine ⟨β.map e.toEmbedding, ?_, e.finsetCongr.symm_apply_apply β⟩
      rw [mem_filter]
      have hsub' := (map_subset_map (f := e.toEmbedding)).mpr hβ.2
      rw [← Equiv.finsetCongr_apply e.symm T, ← Equiv.finsetCongr_symm,
        ← Equiv.finsetCongr_apply e, e.finsetCongr.apply_symm_apply] at hsub'
      exact ⟨mem_map_of_mem _ hβ.1, hsub'⟩

/-- Transporting a block family along `e : V ≃ W` via `Finset.mapEmbedding` preserves and reflects
`Finset.IsTDesign`. -/
@[simp, grind =]
theorem _root_.Equiv.isTDesign_map_iff [Fintype V] [Fintype W] (e : V ≃ W) {t v k l : ℕ}
    {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsTDesign t v k l ↔
      B.IsTDesign t v k l :=
  ⟨fun h ↦ by simpa [map_mapEmbedding_symm_map] using e.symm.isTDesign_map h, e.isTDesign_map⟩

/-- Transporting a `t`-`(v, k, l)`-design along `e : V ≃ W` via `Finset.image` yields a
`t`-`(v, k, l)`-design on `W`. -/
lemma _root_.Equiv.isTDesign_image [Fintype V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    {t v k l : ℕ} {B : Finset (Finset V)} (h : B.IsTDesign t v k l) :
    (B.image (fun β ↦ β.map e.toEmbedding)).IsTDesign t v k l := by
  have heq : B.image (fun β ↦ β.map e.toEmbedding) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by ext γ; simp
  exact heq ▸ e.isTDesign_map h

/-- Transporting a block family across `e : V ≃ W` via `Finset.image` preserves and reflects
`Finset.IsTDesign`. -/
theorem _root_.Equiv.isTDesign_image_iff [Fintype V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    {t v k l : ℕ} {B : Finset (Finset V)} :
    (B.image (fun β ↦ β.map e.toEmbedding)).IsTDesign t v k l ↔ B.IsTDesign t v k l := by
  have heq : B.image (fun β ↦ β.map e.toEmbedding) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by ext γ; simp
  rw [heq, e.isTDesign_map_iff]

/-- Transporting a block family along `e : V ≃ W` via `Finset.mapEmbedding` preserves and reflects
`Finset.IsBIBD`. -/
@[simp, grind =]
theorem _root_.Equiv.isBIBD_map_iff [Fintype V] [Fintype W] (e : V ≃ W) {v k l : ℕ}
    {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsBIBD v k l ↔ B.IsBIBD v k l :=
  e.isTDesign_map_iff

/-- Transporting a block family along `e : V ≃ W` via `Finset.image` preserves and reflects
`Finset.IsBIBD`. -/
theorem _root_.Equiv.isBIBD_image_iff [Fintype V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    {v k l : ℕ} {B : Finset (Finset V)} :
    (B.image (fun β ↦ β.map e.toEmbedding)).IsBIBD v k l ↔ B.IsBIBD v k l :=
  e.isTDesign_image_iff

/-- Transporting a block family along `e : V ≃ W` via `Finset.mapEmbedding` preserves and reflects
`Finset.IsSymmetricBIBD`. -/
@[grind =]
theorem _root_.Equiv.isSymmetricBIBD_map_iff [Fintype V] [Fintype W] (e : V ≃ W) {v k l : ℕ}
    {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsSymmetricBIBD v k l ↔
      B.IsSymmetricBIBD v k l := by
  rw [isSymmetricBIBD_iff, isSymmetricBIBD_iff, e.isBIBD_map_iff, card_map]

/-- Transporting a block family along `e : V ≃ W` via `Finset.image` preserves and reflects
`Finset.IsSymmetricBIBD`. -/
theorem _root_.Equiv.isSymmetricBIBD_image_iff [Fintype V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    {v k l : ℕ} {B : Finset (Finset V)} :
    (B.image (fun β ↦ β.map e.toEmbedding)).IsSymmetricBIBD v k l ↔ B.IsSymmetricBIBD v k l := by
  have heq : B.image (fun β ↦ β.map e.toEmbedding) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by ext γ; simp
  rw [heq, e.isSymmetricBIBD_map_iff]

end EquivTransport

section SubdesignReductionAndConfigurationBridge

variable {V : Type*}

/-- Double-counting `t`-element subsets inside blocks of a `t`-`(v, k, l)`-design containing a
fixed subset `S ⊆ V` of size `s ≤ t` yields
`#(B.filter (S ⊆ ·)) * (k - s).choose (t - s) = l * (v - s).choose (t - s)`. -/
theorem IsTDesign.card_filter_subset_mul_choose_eq [Fintype V] [DecidableEq V]
    {t v k l s : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) {S : Finset V}
    (hS : #S = s) (hst : s ≤ t) :
    #(B.filter (S ⊆ ·)) * (k - s).choose (t - s) = l * (v - s).choose (t - s) := by
  have hsum1 : ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·),
      #(B.filter (T ⊆ ·)) = (v - s).choose (t - s) * l := by
    calc
      ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·), #(B.filter (T ⊆ ·))
        = ∑ _T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·), l :=
          sum_congr rfl fun T hT ↦
            hB.card_filter_subset_eq (mem_powersetCard.mp (mem_filter.mp hT).1).2
      _ = #(((univ : Finset V).powersetCard t).filter (S ⊆ ·)) * l := by simp
      _ = (v - s).choose (t - s) * l := by
        rw [card_filter_powersetCard_subset S univ t (subset_univ S) (hS ▸ hst), card_univ,
          hB.card_ground, hS]
  have hsum2 : ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·),
      #(B.filter (T ⊆ ·)) = ∑ _ ∈ B.filter (S ⊆ ·), (k - s).choose (t - s) := by
    calc
      ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·), #(B.filter (T ⊆ ·))
        = ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·),
            ∑ β ∈ B, if T ⊆ β then 1 else 0 := sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ β ∈ B, ∑ T ∈ ((univ : Finset V).powersetCard t).filter (S ⊆ ·),
            if T ⊆ β then 1 else 0 := sum_comm
      _ = ∑ β ∈ B,
            #((((univ : Finset V).powersetCard t).filter (S ⊆ ·)).filter (· ⊆ β)) :=
          sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      _ = ∑ β ∈ B.filter (S ⊆ ·),
            #((((univ : Finset V).powersetCard t).filter (S ⊆ ·)).filter (· ⊆ β)) := by
          symm
          refine sum_subset (filter_subset _ B) fun β hβ hnot ↦ ?_
          rw [mem_filter, not_and] at hnot
          rw [card_eq_zero, filter_eq_empty_iff]
          exact fun T hT hTβ ↦ hnot hβ ((mem_filter.mp hT).2.trans hTβ)
      _ = ∑ _ ∈ B.filter (S ⊆ ·), (k - s).choose (t - s) := by
          refine sum_congr rfl fun β hβ ↦ ?_
          rw [mem_filter] at hβ
          have heq : (((univ : Finset V).powersetCard t).filter (S ⊆ ·)).filter (· ⊆ β) =
              (β.powersetCard t).filter (S ⊆ ·) := by
            ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
          rw [heq, card_filter_powersetCard_subset S β t hβ.2 (hS ▸ hst), hB.card_block hβ.1, hS]
  rw [sum_const, smul_eq_mul] at hsum2
  rw [← hsum2, hsum1, Nat.mul_comm]

/-- Direct `#S ≤ t` form of subdesign double counting:
`#(B.filter (S ⊆ ·)) * (k - #S).choose (t - #S) = l * (v - #S).choose (t - #S)`. -/
theorem IsTDesign.card_filter_subset_mul_choose_card_eq [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) {S : Finset V}
    (hst : #S ≤ t) :
    #(B.filter (S ⊆ ·)) * (k - #S).choose (t - #S) = l * (v - #S).choose (t - #S) :=
  hB.card_filter_subset_mul_choose_eq rfl hst

/-- In any `t`-`(v, k, l)`-design `B`, `#B * k.choose t = l * v.choose t`. -/
theorem IsTDesign.card_mul_choose_eq [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) : #B * k.choose t = l * v.choose t := by
  classical
  simpa using hB.card_filter_subset_mul_choose_eq (S := ∅) card_empty (Nat.zero_le t)

/-- Divisibility `(k - s).choose (t - s) ∣ l * (v - s).choose (t - s)` for any
`t`-`(v, k, l)`-design when `s ≤ t` and `s ≤ v`. -/
theorem IsTDesign.choose_dvd_mul_choose [Fintype V] {t v k l s : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (hst : s ≤ t) (hsv : s ≤ v) :
    (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) := by
  classical
  have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hcard ▸ hsv)
  exact ⟨#(B.filter (S ⊆ ·)),
    (hB.card_filter_subset_mul_choose_eq hS hst).symm.trans (mul_comm _ _)⟩

/-- Explicit total block formula `#B = l * v.choose t / k.choose t` when `t ≤ k`. -/
theorem IsTDesign.card_blocks_eq [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htk : t ≤ k) :
    #B = l * v.choose t / k.choose t := by
  rw [← hB.card_mul_choose_eq, Nat.mul_div_cancel _ (Nat.choose_pos htk)]

/-- **Subdesign strength reduction**: every `t`-`(v, k, l)`-design with `s ≤ t ≤ k ≤ v` is also an
`s`-`(v, k, l_s)`-design with `l_s = l * (v - s).choose (t - s) / (k - s).choose (t - s)`. -/
theorem IsTDesign.of_le [Fintype V] {t v k l s : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    B.IsTDesign s v k (l * (v - s).choose (t - s) / (k - s).choose (t - s)) := by
  classical
  rw [isTDesign_iff]
  have hchoose_pos : 0 < (k - s).choose (t - s) := Nat.choose_pos (Nat.sub_le_sub_right htk s)
  have hchoose_le : (k - s).choose (t - s) ≤ (v - s).choose (t - s) :=
    Nat.choose_le_choose (t - s) (Nat.sub_le_sub_right hkv s)
  have hdiv_pos : 0 < l * (v - s).choose (t - s) / (k - s).choose (t - s) :=
    Nat.div_pos ((one_mul _).symm.trans_le (Nat.mul_le_mul hB.pos hchoose_le)) hchoose_pos
  refine ⟨hB.card_ground, hdiv_pos, fun β hβ ↦ hB.card_block hβ, fun S hS ↦ ?_⟩
  rw [← hB.card_filter_subset_mul_choose_eq hS hst, Nat.mul_div_cancel _ hchoose_pos]

/-- Every `t`-`(v, k, l)`-design with `1 ≤ t ≤ k ≤ v` is a `1`-design with replication number
`l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)`. -/
theorem IsTDesign.isTDesign_one [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    B.IsTDesign 1 v k (l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)) :=
  hB.of_le ht htk hkv

/-- Point-degree identity in a `t`-`(v, k, l)`-design (`1 ≤ t`): for every `p : V`,
`#(B.filter (p ∈ ·)) * (k - 1).choose (t - 1) = l * (v - 1).choose (t - 1)`. -/
theorem IsTDesign.card_filter_mem_mul_eq [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (p : V) :
    #(B.filter (p ∈ ·)) * (k - 1).choose (t - 1) = l * (v - 1).choose (t - 1) := by
  have heq : B.filter (p ∈ ·) = B.filter ({p} ⊆ ·) := by ext β; simp
  rw [heq]; exact hB.card_filter_subset_mul_choose_eq (card_singleton p) ht

/-- Every `t`-`(v, k, l)`-design with `2 ≤ t ≤ k ≤ v` reduces to a `(v, k, l₂)`-BIBD with
`l₂ = l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2)`. -/
theorem IsTDesign.isBIBD_of_two_le [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    B.IsBIBD v k (l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2)) :=
  hB.of_le ht htk hkv

private lemma card_filter_eq_natCard_subtype (B : Finset (Finset V))
    (p : Finset V → Prop) [DecidablePred p] :
    #(B.filter p) = Nat.card {β : B // p β.val} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun β hβ ↦ ⟨β, (mem_filter.mp hβ).1⟩) ?_ ?_ ?_
  · intro β hβ; rw [mem_filter] at hβ ⊢; exact ⟨mem_univ _, hβ.2⟩
  · intro β₁ _ β₂ _ h; exact congrArg Subtype.val h
  · intro β hβ; rw [mem_filter] at hβ; exact ⟨β.val, mem_filter.mpr ⟨β.property, hβ.2⟩, rfl⟩

/-- Under `Finset.instMembershipBlockSubtype`, `Configuration.pointCount V β` equals `#β.1`. -/
@[simp, grind =]
lemma pointCount_blockSubtype (B : Finset (Finset V)) (β : B) :
    Configuration.pointCount V β = #β.val :=
  (Nat.card_eq_fintype_card (α := {p : V // p ∈ β.val})).trans (Fintype.card_coe β.val)

/-- Under `Finset.instMembershipBlockSubtype`, `Configuration.lineCount B p` equals
`#(B.filter (p ∈ ·))`. -/
lemma lineCount_blockSubtype_eq_card_filter [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    Configuration.lineCount B p = #(B.filter (p ∈ ·)) := by
  rw [Configuration.lineCount, card_filter_eq_natCard_subtype]; rfl

/-- Under `Finset.instMembershipBlockSubtype`, `Configuration.pairLineCount B p₁ p₂` equals
`#(B.filter ({p₁, p₂} ⊆ ·))`. -/
lemma pairLineCount_blockSubtype_eq_card_filter [DecidableEq V] (B : Finset (Finset V))
    (p₁ p₂ : V) :
    Configuration.pairLineCount B p₁ p₂ = #(B.filter ({p₁, p₂} ⊆ ·)) := by
  rw [Configuration.pairLineCount_def, card_filter_eq_natCard_subtype]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun β ↦ ?_)
  rw [insert_subset_iff, singleton_subset_iff]; rfl

/-- Under `Finset.instMembershipBlockSubtype`, `Configuration.blockInterCount V β₁ β₂` equals
`#(β₁.1 ∩ β₂.1)`. -/
@[simp, grind =]
lemma blockInterCount_blockSubtype_eq_card_inter [DecidableEq V] (B : Finset (Finset V))
    (β₁ β₂ : B) :
    Configuration.blockInterCount V β₁ β₂ = #(β₁.val ∩ β₂.val) := by
  rw [Configuration.blockInterCount_def, ← Fintype.card_coe (β₁.val ∩ β₂.val),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_inter.symm)

/-- Every `(v, k, l)`-BIBD `B` on `V` defines a `Configuration.IsBlockDesign V B k l`. -/
theorem IsBIBD.configurationIsBlockDesign [Fintype V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v k l) : Configuration.IsBlockDesign V B k l := by
  classical
  rw [Configuration.isBlockDesign_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun β ↦ (pointCount_blockSubtype B β).trans
      (hB.card_block β.property)⟩,
    fun _ ↦ inferInstance, fun {p₁ p₂} hne ↦ ?_⟩
  rw [pairLineCount_blockSubtype_eq_card_filter]
  exact hB.card_filter_subset_eq (card_pair hne)

/-- Bridge between `Finset.IsBIBD` and `Configuration.IsBlockDesign`: `B.IsBIBD v k l` iff
`Fintype.card V = v ∧ 0 < l ∧ Configuration.IsBlockDesign V B k l`. -/
theorem isBIBD_iff_configurationIsBlockDesign [Fintype V] {v k l : ℕ} {B : Finset (Finset V)} :
    B.IsBIBD v k l ↔ Fintype.card V = v ∧ 0 < l ∧ Configuration.IsBlockDesign V B k l := by
  classical
  refine ⟨fun hB ↦ ⟨hB.card_ground, hB.pos, hB.configurationIsBlockDesign⟩, ?_⟩
  rintro ⟨hv, hl, hcfg⟩
  rcases Configuration.isBlockDesign_iff.mp hcfg with ⟨⟨_, hk⟩, _, hpair⟩
  rw [isBIBD_iff]
  refine ⟨hv, hl, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rw [← pointCount_blockSubtype B ⟨β, hβ⟩]; exact hk ⟨β, hβ⟩
  · obtain ⟨p₁, p₂, hne, rfl⟩ := card_eq_two.mp hT
    rw [← pairLineCount_blockSubtype_eq_card_filter]; exact hpair hne

/-- Bridge between `(v, k, 1)`-BIBDs and `Configuration.IsSteinerTwoDesign` when `2 ≤ k`. -/
theorem isBIBD_one_iff_configurationIsSteinerTwoDesign [Fintype V] {v k : ℕ}
    {B : Finset (Finset V)} (hk : 2 ≤ k) :
    B.IsBIBD v k 1 ↔ Fintype.card V = v ∧ Configuration.IsSteinerTwoDesign V B k := by
  rw [isBIBD_iff_configurationIsBlockDesign, Configuration.isSteinerTwoDesign_iff,
    Configuration.isBlockDesign_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, ⟨_, hpt⟩, _, hpair⟩ ↦ ⟨hpt, hpair, hk⟩,
    fun ⟨hpt, hpair, _⟩ ↦ ⟨Nat.one_pos, ⟨fun _ ↦ inferInstance, hpt⟩,
      fun _ ↦ inferInstance, hpair⟩⟩

/-- Every symmetric `(v, k, l)`-BIBD with `2 ≤ v` induces `Configuration.IsSymmetricConfig`. -/
theorem IsSymmetricBIBD.configurationIsSymmetricConfig [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) :
    Configuration.IsSymmetricConfig V B k := by
  have := hB.isBIBD.configurationIsBlockDesign
  have hcard : Nat.card V = Nat.card B := by
    rw [Nat.card_eq_fintype_card, hB.isBIBD.card_ground, Nat.card_eq_fintype_card,
      Fintype.card_coe, hB.card_blocks]
  have hV : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card, hB.isBIBD.card_ground]
  exact Configuration.IsBlockDesign.isSymmetricConfig_of_card_eq (m := l) hcard hV hB.isBIBD.pos

end SubdesignReductionAndConfigurationBridge

section HomogeneousActionAndWitnesses

variable {G V : Type*} [Group G] [MulAction G V]

private lemma image_inv_smul_image_smul [DecidableEq V] (g : G) (S : Finset V) :
    (S.image (g • ·)).image (g⁻¹ • ·) = S := by ext x; simp

private lemma image_smul_image_inv_smul [DecidableEq V] (g : G) (S : Finset V) :
    (S.image (g⁻¹ • ·)).image (g • ·) = S := by ext x; simp

/-- Under a `G`-invariant block family `B`, `S.image (g • ·)` and `S` lie in equally many blocks
of `B`. -/
theorem card_filter_subset_image_smul_eq [DecidableEq V] {B : Finset (Finset V)}
    (hinv : ∀ g : G, ∀ β ∈ B, β.image (g • ·) ∈ B) (g : G) (S : Finset V) :
    #(B.filter (S.image (g • ·) ⊆ ·)) = #(B.filter (S ⊆ ·)) := by
  refine Finset.card_bij (fun β _ ↦ β.image (g⁻¹ • ·)) ?_ ?_ ?_
  · intro β hβ
    rw [mem_filter] at hβ ⊢
    have hsub := image_subset_image (f := (g⁻¹ • ·)) hβ.2
    exact ⟨hinv g⁻¹ β hβ.1, by rwa [image_inv_smul_image_smul] at hsub⟩
  · intro β₁ _ β₂ _ heq
    rw [← image_smul_image_inv_smul g β₁, ← image_smul_image_inv_smul g β₂, heq]
  · intro γ hγ
    rw [mem_filter] at hγ
    exact ⟨γ.image (g • ·), mem_filter.mpr ⟨hinv g γ hγ.1, image_subset_image hγ.2⟩,
      image_inv_smul_image_smul g γ⟩

variable [Fintype V]

/-- A nonempty `k`-uniform block family `B` on `V` (`Fintype.card V = v`, `t ≤ k`) in which all
`t`-subsets lie in equally many blocks is a `t`-`(v, k, #B * k.choose t / v.choose t)`-design. -/
theorem isTDesign_of_card_filter_subset_eq [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)}
    (hV : Fintype.card V = v) (hB : B.Nonempty) (htk : t ≤ k) (hk : ∀ β ∈ B, #β = k)
    (hconst : ∀ S₁ S₂ : Finset V, #S₁ = t → #S₂ = t →
      #(B.filter (S₁ ⊆ ·)) = #(B.filter (S₂ ⊆ ·))) :
    B.IsTDesign t v k (#B * k.choose t / v.choose t) := by
  obtain ⟨β₀, hβ₀⟩ := hB
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq (s := β₀) (hk β₀ hβ₀ ▸ htk)
  let l := #(B.filter (T₀ ⊆ ·))
  have hl_pos : 0 < l := card_pos.mpr ⟨β₀, mem_filter.mpr ⟨hβ₀, hT₀_sub⟩⟩
  have hdesign : B.IsTDesign t v k l :=
    isTDesign_iff.mpr ⟨hV, hl_pos, hk, fun T hT ↦ hconst T T₀ hT hT₀_card⟩
  have hkv : k ≤ v := hV ▸ card_univ (α := V) ▸ hk β₀ hβ₀ ▸ card_le_card (subset_univ β₀)
  have hl_eq : #B * k.choose t / v.choose t = l := by
    rw [hdesign.card_mul_choose_eq, Nat.mul_div_cancel _ (Nat.choose_pos (htk.trans hkv))]
  rwa [hl_eq]

/-- **Homogeneous action theorem**: a nonempty `G`-invariant `k`-uniform block family `B` under a
`t`-homogeneous action (`t ≤ k`) forms a `t`-`(v, k, #B * k.choose t / v.choose t)`-design. -/
theorem isTDesign_of_mulAction_homogeneous [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)}
    (hV : Fintype.card V = v) (hB : B.Nonempty) (htk : t ≤ k) (hk : ∀ β ∈ B, #β = k)
    (hinv : ∀ g : G, ∀ β ∈ B, β.image (g • ·) ∈ B)
    (hhom : ∀ S₁ S₂ : Finset V, #S₁ = t → #S₂ = t → ∃ g : G, S₁.image (g • ·) = S₂) :
    B.IsTDesign t v k (#B * k.choose t / v.choose t) :=
  isTDesign_of_card_filter_subset_eq hV hB htk hk fun S₁ S₂ hS₁ hS₂ ↦ by
    obtain ⟨g, rfl⟩ := hhom S₁ S₂ hS₁ hS₂
    exact (card_filter_subset_image_smul_eq hinv g S₁).symm

/-- A nonempty `G`-invariant `k`-uniform block family `B` under a `2`-homogeneous action (`2 ≤ k`)
forms a `(v, k, #B * k.choose 2 / v.choose 2)`-BIBD. -/
theorem isBIBD_of_mulAction_two_homogeneous [DecidableEq V] {v k : ℕ} {B : Finset (Finset V)}
    (hV : Fintype.card V = v) (hB : B.Nonempty) (htk : 2 ≤ k) (hk : ∀ β ∈ B, #β = k)
    (hinv : ∀ g : G, ∀ β ∈ B, β.image (g • ·) ∈ B)
    (hhom : ∀ S₁ S₂ : Finset V, #S₁ = 2 → #S₂ = 2 → ∃ g : G, S₁.image (g • ·) = S₂) :
    B.IsBIBD v k (#B * k.choose 2 / v.choose 2) :=
  isTDesign_of_mulAction_homogeneous hV hB htk hk hinv hhom

omit [Fintype V] in
/-- The symmetric group `Equiv.Perm V` acts transitively on finite subsets of equal cardinality in
a type `V`. -/
theorem exists_perm_image_smul_eq [DecidableEq V] {S₁ S₂ : Finset V}
    (hcard : #S₁ = #S₂) : ∃ g : Equiv.Perm V, S₁.image (g • ·) = S₂ := by
  have := Set.powersetCard.isPretransitive (α := V) (n := #S₁)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm V)
    (⟨S₁, rfl⟩ : Set.powersetCard V #S₁) ⟨S₂, hcard.symm⟩
  exact ⟨g, congrArg Subtype.val hg⟩

/-- Permuting a `k`-element subset of `V` by `g : Equiv.Perm V` preserves membership in
`(univ : Finset V).powersetCard k`. -/
theorem mem_powersetCard_univ_image_perm [DecidableEq V] (g : Equiv.Perm V) {k : ℕ}
    {β : Finset V} (hβ : β ∈ (univ : Finset V).powersetCard k) :
    β.image (g • ·) ∈ (univ : Finset V).powersetCard k := by
  rw [mem_powersetCard] at hβ ⊢
  exact ⟨subset_univ _, by rw [card_image_of_injective β (MulAction.injective g), hβ.2]⟩

/-- For `t ≤ k ≤ Fintype.card V`, `(univ : Finset V).powersetCard k` is a
`t`-`(Fintype.card V, k, (Fintype.card V - t).choose (k - t))`-design. -/
theorem isTDesign_powersetCard_univ {t k : ℕ} (htk : t ≤ k) (hk : k ≤ Fintype.card V) :
    ((univ : Finset V).powersetCard k).IsTDesign t (Fintype.card V) k
      ((Fintype.card V - t).choose (k - t)) := by
  classical
  rw [isTDesign_iff]
  refine ⟨rfl, Nat.choose_pos (Nat.sub_le_sub_right hk t),
    fun _ hβ ↦ (mem_powersetCard.mp hβ).2, fun T hT ↦ ?_⟩
  rw [card_filter_powersetCard_subset T univ k (subset_univ T) (hT ▸ htk), card_univ, hT]

/-- For `2 ≤ k ≤ Fintype.card V`, `(univ : Finset V).powersetCard k` is a
`(Fintype.card V, k, (Fintype.card V - 2).choose (k - 2))`-BIBD. -/
theorem isBIBD_powersetCard_univ {k : ℕ} (htk : 2 ≤ k) (hk : k ≤ Fintype.card V) :
    ((univ : Finset V).powersetCard k).IsBIBD (Fintype.card V) k
      ((Fintype.card V - 2).choose (k - 2)) :=
  isTDesign_powersetCard_univ htk hk

/-- On `Fin 4`, `(univ : Finset (Fin 4)).powersetCard 3` is a `2`-`(4, 3, 2)`-design. -/
theorem isTDesign_powersetCard_three_fin_four :
    ((univ : Finset (Fin 4)).powersetCard 3).IsTDesign 2 4 3 2 := by
  simpa using isTDesign_powersetCard_univ (V := Fin 4) (t := 2) (k := 3) (by decide) (by decide)

/-- On `Fin 4`, `(univ : Finset (Fin 4)).powersetCard 3` is a `(4, 3, 2)`-BIBD. -/
theorem isBIBD_powersetCard_three_fin_four :
    ((univ : Finset (Fin 4)).powersetCard 3).IsBIBD 4 3 2 :=
  isTDesign_powersetCard_three_fin_four

/-- On `Fin 4`, `(univ : Finset (Fin 4)).powersetCard 3` is a symmetric `(4, 3, 2)`-BIBD. -/
theorem isSymmetricBIBD_powersetCard_three_fin_four :
    ((univ : Finset (Fin 4)).powersetCard 3).IsSymmetricBIBD 4 3 2 := by
  refine ⟨isBIBD_powersetCard_three_fin_four, ?_⟩
  rw [card_powersetCard, card_univ, Fintype.card_fin]; decide

/-- The empty block family `∅ : Finset (Finset V)` is never a `t`-`(v, k, l)`-design when
`t ≤ Fintype.card V`. -/
theorem not_isTDesign_empty {t v k l : ℕ} (ht : t ≤ Fintype.card V) :
    ¬ (∅ : Finset (Finset V)).IsTDesign t v k l :=
  fun h ↦ not_nonempty_empty (h.nonempty (h.card_ground ▸ ht))

/-- On `Fin 4`, `∅` is not a `t`-`(4, k, l)`-design for any `t ≤ 4`. -/
theorem not_isTDesign_empty_fin_four {t k l : ℕ} (ht : t ≤ 4) :
    ¬ (∅ : Finset (Finset (Fin 4))).IsTDesign t 4 k l :=
  not_isTDesign_empty (by simpa using ht)

/-- On `Fin 4`, `∅` is not a `(4, k, l)`-BIBD. -/
theorem not_isBIBD_empty {k l : ℕ} : ¬ (∅ : Finset (Finset (Fin 4))).IsBIBD 4 k l :=
  not_isTDesign_empty_fin_four (by decide)

/-- On `Fin 4`, `∅` is not a symmetric `(4, k, l)`-BIBD. -/
theorem not_isSymmetricBIBD_empty {k l : ℕ} :
    ¬ (∅ : Finset (Finset (Fin 4))).IsSymmetricBIBD 4 k l :=
  fun h ↦ not_isBIBD_empty h.isBIBD

/-- Positive `[Nontrivial]` non-vacuity witness for `Finset.IsTDesign` on `Fin 4`. -/
theorem exists_nontrivial_isTDesign :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      B.IsTDesign 2 4 3 2 :=
  ⟨Fin 4, inferInstance, inferInstance, (univ : Finset (Fin 4)).powersetCard 3,
    isTDesign_powersetCard_three_fin_four⟩

/-- Negative `[Nontrivial]` non-tautology witness for `Finset.IsTDesign` on `Fin 4`. -/
theorem exists_nontrivial_not_isTDesign :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      ¬ B.IsTDesign 2 4 3 2 :=
  ⟨Fin 4, inferInstance, inferInstance, ∅, not_isTDesign_empty_fin_four (by decide)⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `Finset.IsBIBD` on `Fin 4`. -/
theorem exists_nontrivial_isBIBD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)), B.IsBIBD 4 3 2 :=
  ⟨Fin 4, inferInstance, inferInstance, (univ : Finset (Fin 4)).powersetCard 3,
    isBIBD_powersetCard_three_fin_four⟩

/-- Negative `[Nontrivial]` non-tautology witness for `Finset.IsBIBD` on `Fin 4`. -/
theorem exists_nontrivial_not_isBIBD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)), ¬ B.IsBIBD 4 3 2 :=
  ⟨Fin 4, inferInstance, inferInstance, ∅, not_isBIBD_empty⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `Finset.IsSymmetricBIBD` on `Fin 4`. -/
theorem exists_nontrivial_isSymmetricBIBD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      B.IsSymmetricBIBD 4 3 2 :=
  ⟨Fin 4, inferInstance, inferInstance, (univ : Finset (Fin 4)).powersetCard 3,
    isSymmetricBIBD_powersetCard_three_fin_four⟩

/-- Negative `[Nontrivial]` non-tautology witness separating `Finset.IsSymmetricBIBD` from
`Finset.IsBIBD` on `Fin 4`. -/
theorem exists_nontrivial_not_isSymmetricBIBD :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      B.IsBIBD 4 2 1 ∧ ¬ B.IsSymmetricBIBD 4 2 1 := by
  refine ⟨Fin 4, inferInstance, inferInstance, (univ : Finset (Fin 4)).powersetCard 2, ?_, ?_⟩
  · simpa using isBIBD_powersetCard_univ (V := Fin 4) (k := 2) (by decide) (by decide)
  · intro h
    have hc := h.card_blocks
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hc
    revert hc; decide

end HomogeneousActionAndWitnesses

end Finset
