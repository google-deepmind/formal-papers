module

public import PaperLib.Combinatorics.DifferenceFamily.Development

/-!
# Block Mirroring, Mirror Equivalence, and Triple-Difference Correlation Signatures

This module develops block and family mirroring for additive difference families and
subgroup-relative difference families, reduced mirroring enumeration bounds, multiplier-invariant
triple-difference correlation signatures, fast computable `List ℕ` verification certificates in
`ZMod v`, and concrete `[Nontrivial]` witnesses in `ZMod 13` and `ZMod 15`:

1. **Block mirroring (`Finset.mirrorBlock`)**: reflecting a finite subset `B ⊆ G` about a center
   `c : G` via `x ↦ c - x`, involution `mirrorBlock c (mirrorBlock c B) = B`, endpoint preservation
   `b₁, b₂ ∈ mirrorBlock (b₁ + b₂) B`, negation-translation decomposition, and invariance of
   internal difference counts `addDiffCount (mirrorBlock c B) (mirrorBlock c B) d`.
2. **Selective family mirroring (`Finset.mirrorFamily`)**: reflecting blocks indexed by a Boolean
   mask `s : ι → Bool`, preserving `(v, k, l)`-difference families and `(v, u, k, l)`-relative
   difference families, proving multiplier equivalence between complementary masks `s` and
   `fun i ↦ !s i` (via `AddEquiv.neg G` and shifts `fun i ↦ -c i`) and induced isomorphisms of
   set-family and short-orbit Steiner `2`-designs, symmetry breaking at a base index `i₀`, and
   exact reduced-mask counting (`2 ^ (t - 1)` for `t = v / (k * (k - 1))`).
3. **Multiplier-invariant triple-difference signatures (`Finset.blockTripleDiffs`,
   `Finset.tripleMatchCount`, `Finset.familyTripleMatchSig`)**: translation and automorphism
   invariance of scaled consecutive triple differences `(r₁ • (x - y), r₂ • (y - z))` and
   pairwise match counts, proving `AreMultiplierEquiv.familyTripleMatchSig_eq`.
4. **Computable `List ℕ` certificates in `ZMod v` (`ZMod.listTripleCodes`,
   `ZMod.listFamilyTripleSig`, `ZMod.listFamilyTripleSigFast`)**: linear-time sorted merge
   intersection counting, integer-packed triple codes, lexicographic list sorting, the
   insertion-sort evaluation bridge `ZMod.listFamilyTripleSig_eq_fast`, the exact multiset bridge
   `ZMod.ofList_listFamilyTripleSig_eq`, and the non-equivalence certificate
   `ZMod.not_areMultiplierEquiv_of_listFamilyTripleSig_ne`.
5. **Concrete `[Nontrivial]` witnesses**: mirroring of `(13, 3, 1)`-difference families in
   `ZMod 13` and `(15, 3, 3, 1)`-relative difference families in `ZMod 15`, and computable
   separation of non-multiplier-equivalent `(15, 3, 3, 1)`-relative difference families in
   `ZMod 15` via `ZMod.listFamilyTripleSig`.

## Main declarations

- `Finset.mirrorBlock`, `Finset.mirrorBlock_def`, `Finset.mem_mirrorBlock_iff`,
  `Finset.card_mirrorBlock`, `Finset.mirrorBlock_mirrorBlock`,
  `Finset.mem_mirrorBlock_self_of_add`, `Finset.mirrorBlock_eq_image_neg_add`,
  `Finset.addDiffCount_mirrorBlock`.
- `Finset.mirrorFamily`, `Finset.mirrorFamily_def`, `Finset.mirrorFamily_apply_true`,
  `Finset.mirrorFamily_apply_false`, `Finset.mirrorFamily_false`, `Finset.card_mirrorFamily`,
  `Finset.isDifferenceFamily_mirrorFamily_iff`,
  `Finset.isRelativeDifferenceFamily_mirrorFamily_iff`,
  `Finset.areMultiplierEquiv_mirrorFamily_not`,
  `Finset.areMultiplierEquiv_mirrorFamily_all`,
  `Finset.nonempty_iso_differenceFamilyDevelopment_mirrorFamily_not`,
  `Finset.nonempty_iso_zmodSubgroupDiffFamilyDevelopment_mirrorFamily_not`,
  `Finset.exists_areMultiplierEquiv_mirrorFamily_false_at`,
  `Finset.IsDifferenceFamily.div_mul_pred_eq_card`,
  `Finset.IsRelativeDifferenceFamily.div_mul_pred_eq_card`,
  `Finset.card_reducedMirrorMasks`, `Finset.card_reducedMirrorMasks_of_one_le`.
- `Finset.blockTripleDiffs`, `Finset.tripleMatchCount`,
  `Finset.blockTripleDiffs_image_add_right`, `Finset.blockTripleDiffs_map_addEquiv`,
  `Finset.tripleMatchCount_image_add_right`, `Finset.tripleMatchCount_map_addEquiv`,
  `Finset.familyTripleMatchSig`, `Finset.AreMultiplierEquiv.familyTripleMatchSig_eq`.
- `ZMod.listTripleCodes`, `ZMod.listFamilyTripleSig`, `ZMod.listFamilyTripleSigFast`,
  `ZMod.listFamilyTripleSig_eq_fast`, `ZMod.ofList_listFamilyTripleSig_eq`,
  `ZMod.not_areMultiplierEquiv_of_listFamilyTripleSig_ne`.
- `Finset.isDifferenceFamily_mirror_zmod_thirteen`,
  `Finset.not_isDifferenceFamily_mirror_zmod_thirteen`,
  `Finset.isRelativeDifferenceFamily_mirror_zmod_fifteen`,
  `Finset.not_areMultiplierEquiv_mirror_zmod_fifteen`, `Finset.mirrorCount_zmod_thirteen_fifteen`.

## References

* Ivan Hetman, *Steiner systems S(2,6,121/126), S(2,7,169) based on difference families*,
  arXiv:2401.08274 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section BlockMirroring

section SubMirror

variable {G : Type*} [Sub G] [DecidableEq G]

/-- The mirror of a finite block `B : Finset G` about center `c : G`, defined by
`{c - x | x ∈ B}`. -/
@[expose]
def mirrorBlock (c : G) (B : Finset G) : Finset G :=
  B.image (fun x ↦ c - x)

/-- Definitional unfolding of `Finset.mirrorBlock`. -/
lemma mirrorBlock_def (c : G) (B : Finset G) :
    mirrorBlock c B = B.image (fun x ↦ c - x) := rfl

/-- Existential characterization of membership in `Finset.mirrorBlock`. -/
lemma mem_mirrorBlock_iff_exists {c y : G} {B : Finset G} :
    y ∈ mirrorBlock c B ↔ ∃ x ∈ B, c - x = y := by
  rw [mirrorBlock_def, mem_image]

end SubMirror

section AddGroupMirror

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Mirroring a finite block about `c : G` preserves its cardinality. -/
@[simp, grind =]
theorem card_mirrorBlock (c : G) (B : Finset G) : #(mirrorBlock c B) = #B := by
  rw [mirrorBlock_def, card_image_of_injective B (sub_right_injective)]

end AddGroupMirror

section AddCommGroupMirror

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- In an additive commutative group, `y ∈ mirrorBlock c B` iff `c - y ∈ B`. -/
@[simp, grind =]
lemma mem_mirrorBlock_iff {c y : G} {B : Finset G} :
    y ∈ mirrorBlock c B ↔ c - y ∈ B := by
  rw [mem_mirrorBlock_iff_exists]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, sub_sub_cancel]; exact hx,
    fun hy ↦ ⟨c - y, hy, sub_sub_cancel c y⟩⟩

/-- Mirroring twice about the same center `c : G` recovers the original block. -/
@[simp, grind =]
theorem mirrorBlock_mirrorBlock (c : G) (B : Finset G) :
    mirrorBlock c (mirrorBlock c B) = B := by
  ext y
  simp [sub_sub_cancel]

/-- Mirroring `B` about the sum `b₁ + b₂` of two elements `b₁, b₂ ∈ B` preserves both `b₁`
and `b₂`. -/
theorem mem_mirrorBlock_self_of_add {B : Finset G} {b₁ b₂ : G} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    b₁ ∈ mirrorBlock (b₁ + b₂) B ∧ b₂ ∈ mirrorBlock (b₁ + b₂) B := by
  rw [mem_mirrorBlock_iff, mem_mirrorBlock_iff]
  exact ⟨by simpa only [add_sub_cancel_left] using hb₂,
    by simpa only [add_sub_cancel_right] using hb₁⟩

/-- Mirroring about `c` decomposes as negation followed by right translation by `c`:
`mirrorBlock c B = (B.image (- ·)).image (· + c)`. -/
theorem mirrorBlock_eq_image_neg_add (c : G) (B : Finset G) :
    mirrorBlock c B = (B.image (- ·)).image (· + c) := by
  ext y
  simp only [mem_mirrorBlock_iff, mem_image]
  constructor
  · intro hy
    exact ⟨-(c - y), ⟨c - y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [sub_add_cancel_right, neg_neg] using hx

/-- Mirroring two blocks about a common center `c` swaps their difference counts:
`addDiffCount (mirrorBlock c A) (mirrorBlock c B) d = addDiffCount B A d`. -/
theorem addDiffCount_mirrorBlock_pair (c : G) (A B : Finset G) (d : G) :
    addDiffCount (mirrorBlock c A) (mirrorBlock c B) d = addDiffCount B A d := by
  rw [mirrorBlock_eq_image_neg_add, mirrorBlock_eq_image_neg_add, addDiffCount_image_add_right]
  have hmapA : A.image (- ·) = A.map (AddEquiv.neg G).toEmbedding := by
    ext x
    rw [mem_image, mem_map]
    rfl
  have hmapB : B.image (- ·) = B.map (AddEquiv.neg G).toEmbedding := by
    ext x
    rw [mem_image, mem_map]
    rfl
  rw [hmapA, hmapB]
  have hneg := addDiffCount_map_addEquiv (AddEquiv.neg G) A B (-d)
  simp only [AddEquiv.neg_apply, neg_neg] at hneg
  rw [hneg]
  exact addDiffCount_neg_comm A B d

/-- Mirroring a block about any center `c` preserves all internal difference multiplicities:
`addDiffCount (mirrorBlock c B) (mirrorBlock c B) d = addDiffCount B B d`. -/
@[simp, grind =]
theorem addDiffCount_mirrorBlock (c : G) (B : Finset G) (d : G) :
    addDiffCount (mirrorBlock c B) (mirrorBlock c B) d = addDiffCount B B d :=
  addDiffCount_mirrorBlock_pair c B B d

end AddCommGroupMirror

end BlockMirroring

section FamilyMirroring

section SubFamily

variable {G ι : Type*} [Sub G] [DecidableEq G]

/-- Selective block mirroring of a family `F : ι → Finset G` with centers `c : ι → G` and Boolean
mask `s : ι → Bool`: mirrors `F i` about `c i` iff `s i = true`. -/
@[expose]
def mirrorFamily (c : ι → G) (s : ι → Bool) (F : ι → Finset G) (i : ι) : Finset G :=
  if s i then mirrorBlock (c i) (F i) else F i

/-- Definitional unfolding of `Finset.mirrorFamily`. -/
lemma mirrorFamily_def (c : ι → G) (s : ι → Bool) (F : ι → Finset G) (i : ι) :
    mirrorFamily c s F i = if s i then mirrorBlock (c i) (F i) else F i := rfl

/-- When `s i = true`, `Finset.mirrorFamily c s F i` evaluates to `mirrorBlock (c i) (F i)`. -/
@[simp, grind =]
lemma mirrorFamily_apply_true {c : ι → G} {s : ι → Bool} {F : ι → Finset G} {i : ι}
    (hs : s i = true) : mirrorFamily c s F i = mirrorBlock (c i) (F i) := by
  simp [mirrorFamily_def, hs]

/-- When `s i = false`, `Finset.mirrorFamily c s F i` evaluates to `F i`. -/
@[simp, grind =]
lemma mirrorFamily_apply_false {c : ι → G} {s : ι → Bool} {F : ι → Finset G} {i : ι}
    (hs : s i = false) : mirrorFamily c s F i = F i := by
  simp [mirrorFamily_def, hs]

/-- Mirroring with the all-`false` mask returns the original family `F`. -/
lemma mirrorFamily_false (c : ι → G) (F : ι → Finset G) :
    mirrorFamily c (fun _ ↦ false) F = F :=
  funext fun _ ↦ mirrorFamily_apply_false rfl

end SubFamily

section AddGroupFamily

variable {G ι : Type*} [AddGroup G] [DecidableEq G]

/-- Selective mirroring preserves every block's cardinality. -/
@[simp, grind =]
theorem card_mirrorFamily (c : ι → G) (s : ι → Bool) (F : ι → Finset G) (i : ι) :
    #(mirrorFamily c s F i) = #(F i) := by
  cases hs : s i
  · rw [mirrorFamily_apply_false hs]
  · rw [mirrorFamily_apply_true hs, card_mirrorBlock]

end AddGroupFamily

section AddCommGroupFamily

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]

/-- Selective mirroring preserves every block's internal difference multiplicities. -/
@[simp, grind =]
theorem addDiffCount_mirrorFamily (c : ι → G) (s : ι → Bool) (F : ι → Finset G) (i : ι) (d : G) :
    addDiffCount (mirrorFamily c s F i) (mirrorFamily c s F i) d =
      addDiffCount (F i) (F i) d := by
  cases hs : s i
  · rw [mirrorFamily_apply_false hs]
  · rw [mirrorFamily_apply_true hs, addDiffCount_mirrorBlock]

/-- Selective block mirroring preserves and reflects `(v, k, l)`-difference families. -/
theorem isDifferenceFamily_mirrorFamily_iff [Fintype G] [Fintype ι] (c : ι → G) (s : ι → Bool)
    (F : ι → Finset G) {v k l : ℕ} :
    IsDifferenceFamily v k l (mirrorFamily c s F) ↔ IsDifferenceFamily v k l F := by
  simp only [isDifferenceFamily_iff, card_mirrorFamily, addDiffCount_mirrorFamily]

/-- Selective block mirroring preserves and reflects `(v, u, k, l)`-relative difference families
relative to any subgroup `H : AddSubgroup G`. -/
theorem isRelativeDifferenceFamily_mirrorFamily_iff [Fintype G] [Fintype ι] (c : ι → G)
    (s : ι → Bool) (F : ι → Finset G) {v u k l : ℕ} {H : AddSubgroup G} :
    IsRelativeDifferenceFamily v u k l H (mirrorFamily c s F) ↔
      IsRelativeDifferenceFamily v u k l H F := by
  simp only [isRelativeDifferenceFamily_iff, card_mirrorFamily, addDiffCount_mirrorFamily]

/-- Complementary mirroring masks `s` and `fun i ↦ !s i` produce multiplier-equivalent block
families via `AddEquiv.neg G`, `Equiv.refl ι`, and shifts `fun i ↦ -c i`. -/
theorem areMultiplierEquiv_mirrorFamily_not (c : ι → G) (s : ι → Bool) (F : ι → Finset G) :
    AreMultiplierEquiv (mirrorFamily c s F) (mirrorFamily c (fun i ↦ !s i) F) := by
  refine ⟨AddEquiv.neg G, Equiv.refl ι, fun i ↦ -c i, fun i ↦ ?_⟩
  dsimp only [Equiv.refl_apply]
  have himg : ∀ (B : Finset G), B.map (AddEquiv.neg G).toEmbedding = B.image (- ·) := by
    intro B
    ext z
    rw [mem_map, mem_image]
    rfl
  cases hs : s i
  · rw [mirrorFamily_apply_false hs,
      mirrorFamily_apply_true (s := fun j ↦ !s j) (by simp [hs]),
      himg (F i), mirrorBlock_eq_image_neg_add, image_image, image_image]
    congr 1
    funext x
    dsimp [Function.comp_def]
    abel
  · rw [mirrorFamily_apply_true hs,
      mirrorFamily_apply_false (s := fun j ↦ !s j) (by simp [hs]),
      himg (mirrorBlock (c i) (F i)), mirrorBlock_eq_image_neg_add, image_image, image_image]
    congr 1
    funext x
    dsimp [Function.comp_def]
    abel

/-- Mirroring every block of a family `F` produces a multiplier-equivalent block family. -/
theorem areMultiplierEquiv_mirrorFamily_all (c : ι → G) (F : ι → Finset G) :
    AreMultiplierEquiv F (mirrorFamily c (fun _ ↦ true) F) := by
  have hnot := areMultiplierEquiv_mirrorFamily_not c (fun _ ↦ false) F
  simpa only [mirrorFamily_false, Bool.not_false] using hnot

/-- Complementary block mirrorings induce isomorphic set-family developments (and hence
isomorphic Steiner `2`-designs whenever `F` is a `(v, k, 1)`-difference family with `2 ≤ k`). -/
theorem nonempty_iso_differenceFamilyDevelopment_mirrorFamily_not [Fintype G] [Fintype ι]
    (c : ι → G) (s : ι → Bool) (F : ι → Finset G) :
    Nonempty (Configuration.Iso G (differenceFamilyDevelopment (mirrorFamily c s F)) G
      (differenceFamilyDevelopment (mirrorFamily c (fun i ↦ !s i) F))) :=
  (areMultiplierEquiv_mirrorFamily_not c s F).nonempty_iso_differenceFamilyDevelopment

/-- In `ZMod v`, complementary block mirrorings induce isomorphic short-orbit developments
relative to `ZMod.zmodOrderSubgroup v k` (and hence isomorphic Steiner `2`-designs whenever `F`
is a `(v, k, k, 1)`-relative difference family with `2 ≤ k`). -/
theorem nonempty_iso_zmodSubgroupDiffFamilyDevelopment_mirrorFamily_not {v k : ℕ} [NeZero v]
    [Fintype ι] (c : ι → ZMod v) (s : ι → Bool) (F : ι → Finset (ZMod v)) :
    Nonempty (Configuration.Iso (ZMod v)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k) (mirrorFamily c s F))
      (ZMod v)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup v k)
        (mirrorFamily c (fun i ↦ !s i) F))) :=
  (areMultiplierEquiv_mirrorFamily_not c s F).nonempty_iso_zmodSubgroupDiffFamilyDevelopment

/-- Symmetry breaking at a fixed base index `i₀ : ι`: every mirror mask `s` is
multiplier-equivalent to a mask `s'` with `s' i₀ = false`. -/
theorem exists_areMultiplierEquiv_mirrorFamily_false_at (c : ι → G) (s : ι → Bool)
    (F : ι → Finset G) (i₀ : ι) :
    ∃ s' : ι → Bool, s' i₀ = false ∧
      AreMultiplierEquiv (mirrorFamily c s F) (mirrorFamily c s' F) := by
  cases hs : s i₀
  · exact ⟨s, hs, AreMultiplierEquiv.refl _⟩
  · exact ⟨fun i ↦ !s i, by simp [hs], areMultiplierEquiv_mirrorFamily_not c s F⟩

end AddCommGroupFamily

section MirroringCounts

private lemma div_mul_pred_of_sub_one_eq {v k t : ℕ} (hk : 2 ≤ k) (h : v - 1 = t * (k * (k - 1))) :
    v / (k * (k - 1)) = t := by
  have hm_ge : 2 ≤ k * (k - 1) := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
  have hm_pos : 0 < k * (k - 1) := lt_of_lt_of_le (by decide) hm_ge
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [Nat.zero_sub] at h
    have ht0 : t = 0 := by
      rcases Nat.mul_eq_zero.mp h.symm with rfl | hm0
      · rfl
      · omega
    subst ht0
    simp
  · have hv_one : 1 ≤ v := Nat.pos_of_ne_zero hv0
    have hv_eq : v = k * (k - 1) * t + 1 := by
      calc
        v = (v - 1) + 1 := (Nat.sub_add_cancel hv_one).symm
        _ = t * (k * (k - 1)) + 1 := by rw [h]
        _ = k * (k - 1) * t + 1 := by rw [Nat.mul_comm]
    rw [hv_eq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hm_ge, add_zero]

private lemma div_mul_pred_of_sub_self_eq {v k t : ℕ} (hk : 3 ≤ k) (h : v - k = t * (k * (k - 1))) :
    v / (k * (k - 1)) = t := by
  have hk_lt_m : k < k * (k - 1) := by
    calc
      k < k * 2 := by omega
      _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
  have hm_pos : 0 < k * (k - 1) := lt_trans (by omega) hk_lt_m
  rcases lt_or_ge v k with hvk | hkv
  · have hsub : v - k = 0 := Nat.sub_eq_zero_of_le (le_of_lt hvk)
    rw [hsub] at h
    have ht0 : t = 0 := by
      rcases Nat.mul_eq_zero.mp h.symm with rfl | hm0
      · rfl
      · omega
    subst ht0
    exact Nat.div_eq_of_lt (lt_trans hvk hk_lt_m)
  · have hv_eq : v = k * (k - 1) * t + k := by
      calc
        v = (v - k) + k := (Nat.sub_add_cancel hkv).symm
        _ = t * (k * (k - 1)) + k := by rw [h]
        _ = k * (k - 1) * t + k := by rw [Nat.mul_comm]
    rw [hv_eq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hk_lt_m, add_zero]

/-- For a `(v, k, 1)`-difference family `F : ι → Finset G` with `2 ≤ k`, the floor quotient
`v / (k * (k - 1))` equals the number of base blocks `Fintype.card ι`. -/
theorem IsDifferenceFamily.div_mul_pred_eq_card {G ι : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype ι] {v k : ℕ} {F : ι → Finset G}
    (hF : IsDifferenceFamily v k 1 F) (hk : 2 ≤ k) :
    v / (k * (k - 1)) = Fintype.card ι := by
  have hcnt := hF.counting_eq
  rw [one_mul] at hcnt
  exact div_mul_pred_of_sub_one_eq hk hcnt.symm

/-- For a `(v, k, k, 1)`-relative difference family `F : ι → Finset G` with `3 ≤ k`, the floor
quotient `v / (k * (k - 1))` equals the number of full-orbit base blocks `Fintype.card ι`. -/
theorem IsRelativeDifferenceFamily.div_mul_pred_eq_card {G ι : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype ι] {v k : ℕ} {H : AddSubgroup G} {F : ι → Finset G}
    (hF : IsRelativeDifferenceFamily v k k 1 H F) (hk : 3 ≤ k) :
    v / (k * (k - 1)) = Fintype.card ι := by
  have hcnt := hF.counting_eq
  rw [one_mul] at hcnt
  exact div_mul_pred_of_sub_self_eq hk hcnt.symm

/-- Reduced mirroring mask count: when `t ≠ 0` (`1 ≤ t`), there are `2 ^ (t - 1)` Boolean masks
`s : Fin t → Bool` satisfying `s 0 = false`. -/
theorem card_reducedMirrorMasks {t : ℕ} [NeZero t] :
    Fintype.card {s : Fin t → Bool // s 0 = false} = 2 ^ (t - 1) := by
  cases t with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    have hequiv : {s : Fin (n + 1) → Bool // s 0 = false} ≃ (Fin n → Bool) :=
      { toFun := fun s ↦ Fin.tail s.val
        invFun := fun f ↦ ⟨Fin.cons false f, rfl⟩
        left_inv := fun s ↦ Subtype.ext (by
          ext i
          cases i using Fin.cases with
          | zero => exact s.property.symm
          | succ j => rfl)
        right_inv := fun f ↦ by ext i; rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.add_sub_cancel]

/-- Reduced mirroring mask count phrased directly via `1 ≤ t`. -/
theorem card_reducedMirrorMasks_of_one_le {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card {s : Fin t → Bool // s ⟨0, ht⟩ = false} = 2 ^ (t - 1) := by
  have : NeZero t := ⟨by omega⟩
  exact card_reducedMirrorMasks

end MirroringCounts

end FamilyMirroring

section TripleSignatures

variable {G : Type*} [AddGroup G]

/-- Multiset of scaled consecutive triple differences `(r₁ • (x - y), r₂ • (y - z))` over all
ordered triples `(x, y, z) ∈ A × A × A`. -/
@[expose]
def blockTripleDiffs (r₁ r₂ : ℤ) (A : Finset G) : Multiset (G × G) :=
  (A.val ×ˢ (A.val ×ˢ A.val)).map fun p ↦ (r₁ • (p.1 - p.2.1), r₂ • (p.2.1 - p.2.2))

/-- Definitional unfolding of `Finset.blockTripleDiffs`. -/
lemma blockTripleDiffs_def (r₁ r₂ : ℤ) (A : Finset G) :
    blockTripleDiffs r₁ r₂ A =
      (A.val ×ˢ (A.val ×ˢ A.val)).map fun p ↦ (r₁ • (p.1 - p.2.1), r₂ • (p.2.1 - p.2.2)) :=
  rfl

/-- Number of matching scaled triple-difference pairs between `blockTripleDiffs 1 1 A` and
`blockTripleDiffs r₁ r₂ B`. -/
@[expose]
def tripleMatchCount [DecidableEq G] (r₁ r₂ : ℤ) (A B : Finset G) : ℕ :=
  ((blockTripleDiffs 1 1 A) ∩ (blockTripleDiffs r₁ r₂ B)).card

/-- Definitional unfolding of `Finset.tripleMatchCount`. -/
lemma tripleMatchCount_def [DecidableEq G] (r₁ r₂ : ℤ) (A B : Finset G) :
    tripleMatchCount r₁ r₂ A B =
      ((blockTripleDiffs 1 1 A) ∩ (blockTripleDiffs r₁ r₂ B)).card :=
  rfl

private lemma val_image_add_right [DecidableEq G] (A : Finset G) (c : G) :
    (A.image (· + c)).val = A.val.map (· + c) := by
  have heq : A.image (· + c) = A.map ⟨(· + c), add_left_injective c⟩ := by
    ext x
    rw [mem_image, mem_map]
    rfl
  rw [heq, map_val]
  rfl

private lemma multiset_map_product {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih]

private lemma add_sub_add_right_cancel (x y c : G) : (x + c) - (y + c) = x - y := by
  rw [sub_eq_add_neg, neg_add_rev, add_assoc, ← add_assoc c, add_neg_cancel, zero_add,
    ← sub_eq_add_neg]

/-- Right translation of a block preserves `Finset.blockTripleDiffs`. -/
theorem blockTripleDiffs_image_add_right [DecidableEq G] (r₁ r₂ : ℤ) (A : Finset G) (c : G) :
    blockTripleDiffs r₁ r₂ (A.image (· + c)) = blockTripleDiffs r₁ r₂ A := by
  rw [blockTripleDiffs_def, blockTripleDiffs_def, val_image_add_right,
    multiset_map_product, multiset_map_product, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  rw [add_sub_add_right_cancel, add_sub_add_right_cancel]

/-- Transporting a block across `e : G ≃+ H` maps `Finset.blockTripleDiffs` functorially along
`Prod.map e e`. -/
theorem blockTripleDiffs_map_addEquiv {H : Type*} [AddGroup H] (e : G ≃+ H) (r₁ r₂ : ℤ)
    (A : Finset G) :
    blockTripleDiffs r₁ r₂ (A.map e.toEmbedding) =
      (blockTripleDiffs r₁ r₂ A).map (Prod.map e e) := by
  rw [blockTripleDiffs_def, blockTripleDiffs_def, map_val,
    multiset_map_product, multiset_map_product, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  rw [map_zsmul, map_zsmul, map_sub, map_sub]

/-- Independent right translations of `A` and `B` preserve `Finset.tripleMatchCount`. -/
theorem tripleMatchCount_image_add_right [DecidableEq G] (r₁ r₂ : ℤ) (A B : Finset G)
    (c₁ c₂ : G) :
    tripleMatchCount r₁ r₂ (A.image (· + c₁)) (B.image (· + c₂)) = tripleMatchCount r₁ r₂ A B := by
  rw [tripleMatchCount_def, blockTripleDiffs_image_add_right, blockTripleDiffs_image_add_right,
    ← tripleMatchCount_def]

private lemma multiset_map_inter_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Multiset α) :
    s.map f ∩ t.map f = (s ∩ t).map f := by
  ext y
  rw [Multiset.count_inter]
  by_cases hy : ∃ x, f x = y
  · rcases hy with ⟨x, rfl⟩
    rw [Multiset.count_map_eq_count' _ _ hf, Multiset.count_map_eq_count' _ _ hf,
      Multiset.count_map_eq_count' _ _ hf, Multiset.count_inter]
  · have h1 : y ∉ s.map f := fun h ↦ by
      rcases Multiset.mem_map.mp h with ⟨x, _, hxy⟩
      exact hy ⟨x, hxy⟩
    have h2 : y ∉ (s ∩ t).map f := fun h ↦ by
      rcases Multiset.mem_map.mp h with ⟨x, _, hxy⟩
      exact hy ⟨x, hxy⟩
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2, Nat.zero_min]

/-- Simultaneous transport of `A` and `B` across `e : G ≃+ H` preserves
`Finset.tripleMatchCount`. -/
theorem tripleMatchCount_map_addEquiv {H : Type*} [AddGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (r₁ r₂ : ℤ) (A B : Finset G) :
    tripleMatchCount r₁ r₂ (A.map e.toEmbedding) (B.map e.toEmbedding) =
      tripleMatchCount r₁ r₂ A B := by
  rw [tripleMatchCount_def, blockTripleDiffs_map_addEquiv, blockTripleDiffs_map_addEquiv,
    multiset_map_inter_of_injective (e.injective.prodMap e.injective), Multiset.card_map,
    ← tripleMatchCount_def]

/-- Multiplier-invariant triple-difference signature of a block family `F : ι → Finset G` over
multiplier pairs `rs : List (ℤ × ℤ)`: the multiset of `tripleMatchCount` vectors over all ordered
off-diagonal block pairs `(i, j)` (`i ≠ j`). -/
@[expose]
def familyTripleMatchSig {ι : Type*} [DecidableEq G] [Fintype ι]
    (rs : List (ℤ × ℤ)) (F : ι → Finset G) : Multiset (List ℕ) :=
  ((univ : Finset ι).offDiag.val).map fun p ↦
    rs.map fun r ↦ tripleMatchCount r.1 r.2 (F p.1) (F p.2)

/-- Definitional unfolding of `Finset.familyTripleMatchSig`. -/
lemma familyTripleMatchSig_def {ι : Type*} [DecidableEq G] [Fintype ι]
    (rs : List (ℤ × ℤ)) (F : ι → Finset G) :
    familyTripleMatchSig rs F = ((univ : Finset ι).offDiag.val).map fun p ↦
      rs.map fun r ↦ tripleMatchCount r.1 r.2 (F p.1) (F p.2) :=
  rfl

/-- Multiplier-equivalent block families have equal `Finset.familyTripleMatchSig`. -/
theorem AreMultiplierEquiv.familyTripleMatchSig_eq {ι₁ ι₂ : Type*} [DecidableEq G]
    [Fintype ι₁] [Fintype ι₂] {F₁ : ι₁ → Finset G}
    {F₂ : ι₂ → Finset G} (rs : List (ℤ × ℤ)) (h : AreMultiplierEquiv F₁ F₂) :
    familyTripleMatchSig rs F₁ = familyTripleMatchSig rs F₂ := by
  rcases h with ⟨φ, σ, c, hc⟩
  have hoff : (univ : Finset ι₁).offDiag.map ⟨Prod.map σ σ, σ.injective.prodMap σ.injective⟩ =
      (univ : Finset ι₂).offDiag := by
    ext ⟨a, b⟩
    simp only [mem_map, mem_offDiag, mem_univ, true_and, Function.Embedding.coeFn_mk,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨x, y⟩, hne, rfl, rfl⟩
      exact fun hxy ↦ hne (σ.injective hxy)
    · intro hne
      refine ⟨(σ.symm a, σ.symm b), fun hxy ↦ hne (by simpa using congrArg σ hxy),
        σ.apply_symm_apply a, σ.apply_symm_apply b⟩
  have hval : (univ : Finset ι₂).offDiag.val =
      (univ : Finset ι₁).offDiag.val.map (Prod.map σ σ) := by
    rw [← hoff, map_val]
    rfl
  rw [familyTripleMatchSig_def, familyTripleMatchSig_def, hval, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  refine List.map_congr_left fun r _ ↦ ?_
  dsimp [Function.comp_def, Prod.map]
  rw [← tripleMatchCount_map_addEquiv φ r.1 r.2 (F₁ p.1) (F₁ p.2), hc p.1, hc p.2,
    tripleMatchCount_image_add_right]

end TripleSignatures

end Finset

namespace ZMod

section ComputableTripleSig

private def sortedInterStep (a : ℕ) (rec : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs =>
    if a = b then 1 + rec bs
    else if a < b then rec (b :: bs)
    else sortedInterStep a rec bs

private def sortedInterCount : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | a :: as, ys => sortedInterStep a (sortedInterCount as) ys

private lemma sortedInterCount_nil_left (ys : List ℕ) : sortedInterCount [] ys = 0 := rfl

private lemma sortedInterCount_nil_right (xs : List ℕ) : sortedInterCount xs [] = 0 := by
  cases xs <;> rfl

private lemma multiset_cons_inter_cons_of_eq {a : ℕ} (A B : Multiset ℕ) :
    ((a ::ₘ A) ∩ (a ::ₘ B)) = a ::ₘ (A ∩ B) := by
  ext z
  simp only [Multiset.count_inter, Multiset.count_cons]
  split_ifs with h
  · omega
  · rfl

private lemma multiset_cons_inter_of_notMem {a : ℕ} (A B : Multiset ℕ) (ha : a ∉ B) :
    ((a ::ₘ A) ∩ B) = A ∩ B := by
  ext z
  simp only [Multiset.count_inter, Multiset.count_cons]
  split_ifs with h
  · subst h
    rw [Multiset.count_eq_zero.mpr ha, Nat.min_zero, Nat.min_zero]
  · rfl

private lemma multiset_inter_cons_of_notMem {b : ℕ} (A B : Multiset ℕ) (hb : b ∉ A) :
    (A ∩ (b ::ₘ B)) = A ∩ B := by
  rw [Multiset.inter_comm, multiset_cons_inter_of_notMem B A hb, Multiset.inter_comm]

private lemma sortedInterStep_eq_card_inter (a : ℕ) {as : List ℕ}
    (ih : ∀ ys : List ℕ, ys.Pairwise (· ≤ ·) →
      sortedInterCount as ys = ((as : Multiset ℕ) ∩ (ys : Multiset ℕ)).card)
    (has : ∀ x ∈ as, a ≤ x) :
    ∀ ys : List ℕ, ys.Pairwise (· ≤ ·) →
      sortedInterStep a (sortedInterCount as) ys =
        (((a :: as : List ℕ) : Multiset ℕ) ∩ (ys : Multiset ℕ)).card
  | [], _ => by simp [sortedInterStep]
  | b :: bs, hby => by
    rw [List.pairwise_cons] at hby
    rw [sortedInterStep]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, ih bs hby.2]
      change 1 + ((as : Multiset ℕ) ∩ (bs : Multiset ℕ)).card =
        ((a ::ₘ (as : Multiset ℕ)) ∩ (a ::ₘ (bs : Multiset ℕ))).card
      rw [multiset_cons_inter_cons_of_eq, Multiset.card_cons]
      omega
    · by_cases hlt : a < b
      · simp only [hab, ↓reduceIte, hlt, ih (b :: bs) (List.pairwise_cons.mpr hby)]
        have ha_notMem : a ∉ ((b :: bs : List ℕ) : Multiset ℕ) := by
          rw [Multiset.mem_coe, List.mem_cons]
          rintro (rfl | hmem)
          · exact hab rfl
          · have hle := hby.1 a hmem
            omega
        change ((as : Multiset ℕ) ∩ ((b :: bs : List ℕ) : Multiset ℕ)).card =
          ((a ::ₘ (as : Multiset ℕ)) ∩ ((b :: bs : List ℕ) : Multiset ℕ)).card
        rw [multiset_cons_inter_of_notMem _ _ ha_notMem]
      · simp only [hab, ↓reduceIte, hlt]
        have ihb := sortedInterStep_eq_card_inter a ih has bs hby.2
        rw [ihb]
        have hb_notMem : b ∉ ((a :: as : List ℕ) : Multiset ℕ) := by
          rw [Multiset.mem_coe, List.mem_cons]
          rintro (rfl | hmem)
          · exact hab rfl
          · have hle := has b hmem
            omega
        change (((a :: as : List ℕ) : Multiset ℕ) ∩ (bs : Multiset ℕ)).card =
          (((a :: as : List ℕ) : Multiset ℕ) ∩ (b ::ₘ (bs : Multiset ℕ))).card
        rw [multiset_inter_cons_of_notMem _ _ hb_notMem]

private lemma sortedInterCount_eq_card_inter :
    ∀ {xs ys : List ℕ}, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      sortedInterCount xs ys = ((xs : Multiset ℕ) ∩ (ys : Multiset ℕ)).card
  | [], _, _, _ => by simp [sortedInterCount_nil_left]
  | a :: as, ys, ha, hy => by
    rw [List.pairwise_cons] at ha
    rw [sortedInterCount]
    exact sortedInterStep_eq_card_inter a
      (fun zs hzs ↦ sortedInterCount_eq_card_inter ha.2 hzs) ha.1 ys hy

/-- Computable sorted list of integer-packed
`((r₁ * ((x + v - y) % v)) % v) * v + ((r₂ * ((y + v - z) % v)) % v)` triple-difference codes
over `xs : List ℕ`. -/
@[expose]
def listTripleCodes (v r₁ r₂ : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.flatMap fun x ↦ xs.flatMap fun y ↦ xs.map fun z ↦
    ((r₁ * ((x + v - y) % v)) % v) * v + ((r₂ * ((y + v - z) % v)) % v)).mergeSort (· ≤ ·)

/-- Definitional unfolding of `ZMod.listTripleCodes`. -/
lemma listTripleCodes_def (v r₁ r₂ : ℕ) (xs : List ℕ) :
    listTripleCodes v r₁ r₂ xs =
      (xs.flatMap fun x ↦ xs.flatMap fun y ↦ xs.map fun z ↦
        ((r₁ * ((x + v - y) % v)) % v) * v +
          ((r₂ * ((y + v - z) % v)) % v)).mergeSort (· ≤ ·) :=
  rfl

/-- Every `ZMod.listTripleCodes v r₁ r₂ xs` is sorted nondecreasingly under `(· ≤ ·)`. -/
lemma pairwise_listTripleCodes_le (v r₁ r₂ : ℕ) (xs : List ℕ) :
    (listTripleCodes v r₁ r₂ xs).Pairwise (· ≤ ·) := by
  rw [listTripleCodes_def]
  refine (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) _).imp (fun h ↦ by simpa using h)
  · simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hab hbc
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a b

private def listLexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then listLexLe as bs else decide (a ≤ b)

private lemma listLexLe_antisymm :
    ∀ a b : List ℕ, listLexLe a b = true → listLexLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [listLexLe] at h
  | _ :: _, [], h, _ => by simp [listLexLe] at h
  | a :: as, b :: bs, hab, hba => by
    simp only [listLexLe] at hab hba
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte] at hab hba
      exact congrArg (a :: ·) (listLexLe_antisymm as bs hab hba)
    · have hne : b ≠ a := Ne.symm h
      simp only [h, hne, ↓reduceIte, decide_eq_true_eq] at hab hba
      exact absurd (le_antisymm hab hba) h

private lemma listLexLe_trans :
    ∀ a b c : List ℕ, listLexLe a b = true → listLexLe b c = true → listLexLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [listLexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [listLexLe] at h
  | a :: as, b :: bs, c :: cs, hab, hbc => by
    simp only [listLexLe] at hab hbc ⊢
    by_cases h₁ : a = b <;> by_cases h₂ : b = c
    · subst h₁ h₂
      simp only [↓reduceIte] at hab hbc ⊢
      exact listLexLe_trans as bs cs hab hbc
    · subst h₁
      simp only [↓reduceIte, h₂, decide_eq_true_eq] at hab hbc ⊢
      exact hbc
    · subst h₂
      simp only [h₁, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
      exact hab
    · simp only [h₁, h₂, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
      by_cases h₃ : a = c
      · subst h₃
        omega
      · simp only [h₃, ↓reduceIte, decide_eq_true_eq]
        exact le_trans hab hbc

private lemma listLexLe_total :
    ∀ a b : List ℕ, (listLexLe a b || listLexLe b a) = true
  | [], _ => rfl
  | _ :: _, [] => by simp [listLexLe]
  | a :: as, b :: bs => by
    simp only [listLexLe]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte]
      exact listLexLe_total as bs
    · have hne : b ≠ a := Ne.symm h
      simp only [h, hne, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total a b

/-- Computable sorted signature `List (List ℕ)` of pairwise triple-difference match counts for
`blocks : List (List ℕ)` in `ZMod v` at multiplier pairs `rs : List (ℕ × ℕ)`. -/
def listFamilyTripleSig (v : ℕ) (rs : List (ℕ × ℕ)) (blocks : List (List ℕ)) : List (List ℕ) :=
  let baseCodes := blocks.map (listTripleCodes v 1 1)
  let idxs := List.range blocks.length
  let rows := idxs.flatMap fun i ↦
    idxs.filterMap fun j ↦
      if i = j then none
      else some (rs.map fun r ↦
        sortedInterCount (baseCodes.getD i []) (listTripleCodes v r.1 r.2 (blocks.getD j [])))
  rows.mergeSort (fun a b ↦ listLexLe a b)

private lemma listFamilyTripleSig_def (v : ℕ) (rs : List (ℕ × ℕ)) (blocks : List (List ℕ)) :
    listFamilyTripleSig v rs blocks =
      let baseCodes := blocks.map (listTripleCodes v 1 1)
      let idxs := List.range blocks.length
      let rows := idxs.flatMap fun i ↦
        idxs.filterMap fun j ↦
          if i = j then none
          else some (rs.map fun r ↦
            sortedInterCount (baseCodes.getD i [])
              (listTripleCodes v r.1 r.2 (blocks.getD j [])))
      rows.mergeSort (fun a b ↦ listLexLe a b) :=
  rfl

private def listInsInsert {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: listInsInsert le x ys

private def listInsSort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => listInsInsert le x (listInsSort le xs)

private lemma listInsInsert_perm {α : Type*} (le : α → α → Bool) (x : α) :
    ∀ ys : List α, (listInsInsert le x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    rw [listInsInsert]
    cases h : le x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((listInsInsert_perm le x ys).cons y).trans (List.Perm.swap x y ys)
    · simp only [↓reduceIte]
      exact List.Perm.refl _

private lemma listInsSort_perm {α : Type*} (le : α → α → Bool) :
    ∀ xs : List α, (listInsSort le xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (listInsInsert_perm le x _).trans ((listInsSort_perm le xs).cons x)

private lemma listInsInsert_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (x : α) :
    ∀ {ys : List α}, ys.Pairwise (fun a b ↦ le a b = true) →
      (listInsInsert le x ys).Pairwise (fun a b ↦ le a b = true)
  | [], _ => by simp [listInsInsert]
  | y :: ys, hy => by
    rw [List.pairwise_cons] at hy
    rw [listInsInsert]
    cases h : le x y
    · have hyx : le y x = true := by
        have ht := htotal x y
        simp only [h, Bool.false_or] at ht
        exact ht
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, listInsInsert_pairwise le htrans htotal x hy.2⟩
      rw [(listInsInsert_perm le x ys).mem_iff, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hy.1 z hz
    · simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hy.1, hy.2⟩
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h
      · exact htrans x y z h (hy.1 z hz)

private lemma listInsSort_pairwise {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) :
    ∀ xs : List α, (listInsSort le xs).Pairwise (fun a b ↦ le a b = true)
  | [] => by simp [listInsSort]
  | x :: xs => listInsInsert_pairwise le htrans htotal x
      (listInsSort_pairwise le htrans htotal xs)

private lemma mergeSort_eq_listInsSort {α : Type*} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (hantisymm : ∀ a b, le a b = true → le b a = true → a = b) (xs : List α) :
    xs.mergeSort le = listInsSort le xs :=
  List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ hantisymm a b hab hba)
    (List.pairwise_mergeSort htrans htotal xs) (listInsSort_pairwise le htrans htotal xs)
    ((List.mergeSort_perm xs le).trans (listInsSort_perm le xs).symm)

private def listTripleCodesFast (v r₁ r₂ : ℕ) (xs : List ℕ) : List ℕ :=
  listInsSort (fun a b : ℕ ↦ decide (a ≤ b))
    (xs.flatMap fun x ↦ xs.flatMap fun y ↦ xs.map fun z ↦
      ((r₁ * ((x + v - y) % v)) % v) * v + ((r₂ * ((y + v - z) % v)) % v))

/-- Computable insertion-sort counterpart of `ZMod.listFamilyTripleSig`, reducible in kernel
`decide` proofs. -/
def listFamilyTripleSigFast (v : ℕ) (rs : List (ℕ × ℕ)) (blocks : List (List ℕ)) :
    List (List ℕ) :=
  let baseCodes := blocks.map (listTripleCodesFast v 1 1)
  let idxs := List.range blocks.length
  let rows := idxs.flatMap fun i ↦
    idxs.filterMap fun j ↦
      if i = j then none
      else some (rs.map fun r ↦
        sortedInterCount (baseCodes.getD i []) (listTripleCodesFast v r.1 r.2 (blocks.getD j [])))
  listInsSort (fun a b ↦ listLexLe a b) rows

private lemma listTripleCodes_eq_fast (v r₁ r₂ : ℕ) (xs : List ℕ) :
    listTripleCodes v r₁ r₂ xs = listTripleCodesFast v r₁ r₂ xs := by
  rw [listTripleCodes_def, listTripleCodesFast]
  exact mergeSort_eq_listInsSort (fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    (fun a b hab hba ↦ by simp only [decide_eq_true_eq] at hab hba; exact le_antisymm hab hba) _

/-- Equivalence between `ZMod.listFamilyTripleSig` and its insertion-sort evaluation form
`ZMod.listFamilyTripleSigFast`. -/
theorem listFamilyTripleSig_eq_fast (v : ℕ) (rs : List (ℕ × ℕ)) (blocks : List (List ℕ)) :
    listFamilyTripleSig v rs blocks = listFamilyTripleSigFast v rs blocks := by
  rw [listFamilyTripleSig_def, listFamilyTripleSigFast]
  dsimp only
  have hbase : blocks.map (listTripleCodes v 1 1) = blocks.map (listTripleCodesFast v 1 1) :=
    List.map_congr_left fun xs _ ↦ listTripleCodes_eq_fast v 1 1 xs
  have hrows : (List.range blocks.length).flatMap (fun i ↦
      (List.range blocks.length).filterMap fun j ↦
        if i = j then none
        else some (rs.map fun r ↦
          sortedInterCount ((blocks.map (listTripleCodes v 1 1)).getD i [])
            (listTripleCodes v r.1 r.2 (blocks.getD j [])))) =
      (List.range blocks.length).flatMap (fun i ↦
        (List.range blocks.length).filterMap fun j ↦
          if i = j then none
          else some (rs.map fun r ↦
            sortedInterCount ((blocks.map (listTripleCodesFast v 1 1)).getD i [])
              (listTripleCodesFast v r.1 r.2 (blocks.getD j [])))) := by
    rw [hbase]
    refine congr_arg (fun g ↦ List.flatMap g (List.range blocks.length)) (funext fun i ↦ ?_)
    refine congr_arg (fun g ↦ List.filterMap g (List.range blocks.length)) (funext fun j ↦ ?_)
    split_ifs
    · rfl
    · congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      rw [listTripleCodes_eq_fast v r.1 r.2]
  rw [hrows]
  exact mergeSort_eq_listInsSort (fun a b ↦ listLexLe a b) listLexLe_trans listLexLe_total
    listLexLe_antisymm _

private def encodeZModPair (v : ℕ) (p : ZMod v × ZMod v) : ℕ :=
  p.1.val * v + p.2.val

private lemma encodeZModPair_injective {v : ℕ} (hv : 0 < v) :
    Function.Injective (encodeZModPair v) := by
  have : NeZero v := ⟨hv.ne'⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  dsimp [encodeZModPair] at heq
  have hb₁ : b₁.val < v := ZMod.val_lt b₁
  have hb₂ : b₂.val < v := ZMod.val_lt b₂
  have hmod : (a₁.val * v + b₁.val) % v = (a₂.val * v + b₂.val) % v := congrArg (· % v) heq
  have hdiv : (a₁.val * v + b₁.val) / v = (a₂.val * v + b₂.val) / v := congrArg (· / v) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  rw [add_comm (a₁.val * v), add_comm (a₂.val * v),
    Nat.add_mul_div_right _ _ hv, Nat.add_mul_div_right _ _ hv,
    Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, zero_add, zero_add] at hdiv
  exact Prod.ext (ZMod.val_injective v hdiv) (ZMod.val_injective v hmod)

private lemma zmod_zsmul_sub_val {v r x y : ℕ} (hv : 0 < v) (hy : y < v) :
    ((r : ℤ) • ((x : ZMod v) - (y : ZMod v))).val = (r * ((x + v - y) % v)) % v := by
  have : NeZero v := ⟨hv.ne'⟩
  have hsub : (((x + v - y) % v : ℕ) : ZMod v) = (x : ZMod v) - (y : ZMod v) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  have hcast : (((r * ((x + v - y) % v)) % v : ℕ) : ZMod v) =
      (r : ℤ) • ((x : ZMod v) - (y : ZMod v)) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hsub, natCast_zsmul, nsmul_eq_mul]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hv)]

private lemma list_ofList_flatMap_prod {α β γ δ : Type*} (l₁ : List α) (l₂ : List β) (l₃ : List γ)
    (f : α → β → γ → δ) :
    ((l₁.flatMap fun x ↦ l₂.flatMap fun y ↦ l₃.map fun z ↦ f x y z : List δ) : Multiset δ) =
      ((l₁ : Multiset α) ×ˢ ((l₂ : Multiset β) ×ˢ (l₃ : Multiset γ))).map
        fun p ↦ f p.1 p.2.1 p.2.2 := by
  induction l₁ with
  | nil => simp
  | cons a as iha =>
    rw [List.flatMap_cons, ← Multiset.coe_add, iha, ← Multiset.cons_coe, Multiset.cons_product,
      Multiset.map_add]
    congr 1
    clear iha
    induction l₂ with
    | nil => simp
    | cons b bs ihb =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ihb, ← Multiset.cons_coe, Multiset.cons_product,
        Multiset.map_add, Multiset.map_add, Multiset.map_coe, Multiset.map_coe,
        Multiset.map_coe, List.map_map, List.map_map]
      rfl

private lemma coe_listBlockToZMod_val {v : ℕ} (hv : 0 < v) {xs : List ℕ} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < v) :
    (listBlockToZMod v xs).val =
      ((xs.map (Nat.cast : ℕ → ZMod v) : List (ZMod v)) : Multiset (ZMod v)) := by
  have : NeZero v := ⟨hv.ne'⟩
  have hmap_nd : (xs.map (Nat.cast : ℕ → ZMod v)).Nodup := by
    refine hnd.map_on fun x hx y hy heq ↦ ?_
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hlt x hx), ZMod.val_natCast_of_lt (hlt y hy)] at hval
  rw [listBlockToZMod_def, List.toFinset_val, hmap_nd.dedup]

private lemma multiset_map_product_zmod {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih]

private lemma coe_listTripleCodes_eq {v r₁ r₂ : ℕ} (hv : 0 < v) {xs : List ℕ} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < v) :
    ((listTripleCodes v r₁ r₂ xs : List ℕ) : Multiset ℕ) =
      (Finset.blockTripleDiffs (r₁ : ℤ) (r₂ : ℤ) (listBlockToZMod v xs)).map
        (encodeZModPair v) := by
  have hperm : (listTripleCodes v r₁ r₂ xs).Perm
      (xs.flatMap fun x ↦ xs.flatMap fun y ↦ xs.map fun z ↦
        ((r₁ * ((x + v - y) % v)) % v) * v + ((r₂ * ((y + v - z) % v)) % v)) := by
    rw [listTripleCodes_def]
    exact List.mergeSort_perm _ _
  rw [Multiset.coe_eq_coe.mpr hperm, list_ofList_flatMap_prod,
    Finset.blockTripleDiffs_def, coe_listBlockToZMod_val hv hnd hlt,
    ← Multiset.map_coe, multiset_map_product_zmod, multiset_map_product_zmod,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Multiset.mem_product, Multiset.mem_product, Multiset.mem_coe, Multiset.mem_coe,
    Multiset.mem_coe] at hp
  dsimp [Function.comp_def, Prod.map, encodeZModPair]
  rw [zmod_zsmul_sub_val hv (hlt p.2.1 hp.2.1), zmod_zsmul_sub_val hv (hlt p.2.2 hp.2.2)]

private lemma sortedInterCount_listTripleCodes_eq {v r₁ r₂ : ℕ} (hv : 0 < v) {A B : List ℕ}
    (hA_nd : A.Nodup) (hA_lt : ∀ x ∈ A, x < v) (hB_nd : B.Nodup) (hB_lt : ∀ x ∈ B, x < v) :
    sortedInterCount (listTripleCodes v 1 1 A) (listTripleCodes v r₁ r₂ B) =
      Finset.tripleMatchCount (r₁ : ℤ) (r₂ : ℤ) (listBlockToZMod v A) (listBlockToZMod v B) := by
  rw [sortedInterCount_eq_card_inter (pairwise_listTripleCodes_le v 1 1 A)
      (pairwise_listTripleCodes_le v r₁ r₂ B),
    coe_listTripleCodes_eq hv hA_nd hA_lt, coe_listTripleCodes_eq hv hB_nd hB_lt]
  have henj := encodeZModPair_injective hv
  have hcard : ((Finset.blockTripleDiffs (1 : ℤ) (1 : ℤ) (listBlockToZMod v A)).map
        (encodeZModPair v) ∩
      (Finset.blockTripleDiffs (r₁ : ℤ) (r₂ : ℤ) (listBlockToZMod v B)).map
        (encodeZModPair v)).card =
      ((Finset.blockTripleDiffs 1 1 (listBlockToZMod v A)) ∩
        (Finset.blockTripleDiffs (r₁ : ℤ) (r₂ : ℤ) (listBlockToZMod v B))).card := by
    have hinter : ∀ s t : Multiset (ZMod v × ZMod v),
        (s.map (encodeZModPair v) ∩ t.map (encodeZModPair v)) =
          (s ∩ t).map (encodeZModPair v) := fun s t ↦ by
      ext y
      rw [Multiset.count_inter]
      by_cases hy : ∃ x, encodeZModPair v x = y
      · rcases hy with ⟨x, rfl⟩
        rw [Multiset.count_map_eq_count' _ _ henj, Multiset.count_map_eq_count' _ _ henj,
          Multiset.count_map_eq_count' _ _ henj, Multiset.count_inter]
      · have h1 : y ∉ s.map (encodeZModPair v) := fun h ↦ by
          rcases Multiset.mem_map.mp h with ⟨x, _, hxy⟩
          exact hy ⟨x, hxy⟩
        have h2 : y ∉ (s ∩ t).map (encodeZModPair v) := fun h ↦ by
          rcases Multiset.mem_map.mp h with ⟨x, _, hxy⟩
          exact hy ⟨x, hxy⟩
        rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2, Nat.zero_min]
    rw [hinter, Multiset.card_map]
  simpa only [Nat.cast_one, Finset.tripleMatchCount_def] using hcard

private lemma offDiag_range_perm (t : ℕ) :
    ((List.range t).flatMap fun i ↦
        (List.range t).filterMap fun j ↦ if i = j then none else some (i, j) : Multiset (ℕ × ℕ)) =
      ((Finset.univ : Finset (Fin t)).offDiag.val.map fun p ↦ (p.1.val, p.2.val)) := by
  have hnodup_lhs : ((List.range t).flatMap fun i ↦
      (List.range t).filterMap fun j ↦ if i = j then none else some (i, j)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · refine List.Nodup.filterMap (fun a b x ha hb ↦ ?_) List.nodup_range
      split_ifs at ha hb
      · cases ha
      · cases ha
      · cases hb
      · injection ha with ha'
        injection hb with hb'
        exact congrArg Prod.snd (ha'.trans hb'.symm)
    · refine List.Pairwise.imp (fun {a b} hab ↦ ?_)
        (List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ h ↦ h)
      dsimp [Function.onFun]
      rw [List.disjoint_left]
      intro p hp₁ hp₂
      rw [List.mem_filterMap] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, hj₁⟩
      rcases hp₂ with ⟨j₂, _, hj₂⟩
      split_ifs at hj₁ hj₂
      simp only [Option.some.injEq] at hj₁ hj₂
      exact hab (congrArg Prod.fst (hj₁.trans hj₂.symm))
  have hnodup_rhs :
      ((Finset.univ : Finset (Fin t)).offDiag.val.map fun p ↦ (p.1.val, p.2.val)).Nodup :=
    (Finset.univ : Finset (Fin t)).offDiag.nodup.map fun p₁ p₂ heq ↦
      Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnodup_lhs) hnodup_rhs).mpr fun p ↦ ?_
  rw [Multiset.mem_coe, List.mem_flatMap, Multiset.mem_map]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [List.mem_range] at hi
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨j, hj, hsome⟩
    rw [List.mem_range] at hj
    split_ifs at hsome with hij
    simp only [Option.some.injEq] at hsome
    subst hsome
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩
    rw [Finset.mem_val, Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, fun heq ↦ ?_⟩
    exact hij (congrArg Fin.val heq)
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_val, Finset.mem_offDiag] at hab
    refine ⟨a.val, List.mem_range.mpr a.isLt, List.mem_filterMap.mpr ⟨b.val, List.mem_range.mpr
        b.isLt, ?_⟩⟩
    have hne : a.val ≠ b.val := fun h ↦ hab.2.2 (Fin.ext h)
    simp [hne]

private lemma list_getD_eq_getElem {α : Type*} (d : α) :
    ∀ (l : List α) (n : ℕ) (h : n < l.length), l.getD n d = l[n]
  | _ :: _, 0, _ => rfl
  | _ :: tl, n + 1, h => list_getD_eq_getElem d tl n (Nat.lt_of_succ_lt_succ h)

/-- Bridge theorem: for a well-formed list `blocks : List (List ℕ)` of length `t` with entries in
`[0, v)` (`0 < v`), `ZMod.listFamilyTripleSig v rs blocks` agrees as a multiset with
`Finset.familyTripleMatchSig`. -/
theorem ofList_listFamilyTripleSig_eq {v t : ℕ} (hv : 0 < v) (rs : List (ℕ × ℕ))
    {blocks : List (List ℕ)} (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.Nodup ∧ ∀ x ∈ B, x < v) :
    (listFamilyTripleSig v rs blocks : Multiset (List ℕ)) =
      Finset.familyTripleMatchSig (rs.map fun r ↦ ((r.1 : ℤ), (r.2 : ℤ)))
        (fun i : Fin t ↦ listBlockToZMod v (blocks.getD i.val [])) := by
  subst hlen
  let baseCodes := blocks.map (listTripleCodes v 1 1)
  let idxs := List.range blocks.length
  let f : ℕ × ℕ → List ℕ := fun p ↦
    rs.map fun r ↦ sortedInterCount (baseCodes.getD p.1 [])
      (listTripleCodes v r.1 r.2 (blocks.getD p.2 []))
  let rows := idxs.flatMap fun i ↦
    idxs.filterMap fun j ↦ if i = j then none else some (f (i, j))
  have hperm : (listFamilyTripleSig v rs blocks).Perm rows := by
    rw [listFamilyTripleSig_def]
    exact List.mergeSort_perm _ _
  have hrows : rows = (idxs.flatMap fun i ↦
      idxs.filterMap fun j ↦ if i = j then none else some (i, j)).map f := by
    dsimp only [rows]
    rw [List.map_flatMap]
    refine congr_arg (fun g ↦ List.flatMap g idxs) (funext fun i ↦ ?_)
    clear rows hperm
    induction idxs with
    | nil => simp
    | cons j js ih =>
      rw [List.filterMap_cons, List.filterMap_cons]
      split_ifs with hij
      · exact ih
      · simp only [List.map_cons, ih]
  rw [Multiset.coe_eq_coe.mpr hperm, hrows, ← Multiset.map_coe, offDiag_range_perm blocks.length,
    Multiset.map_map, Finset.familyTripleMatchSig_def]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_val, Finset.mem_offDiag] at hp
  dsimp [Function.comp_def, f]
  rw [List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  dsimp [Function.comp_def]
  have hi_mem : blocks.getD p.1.val [] ∈ blocks := by
    rw [list_getD_eq_getElem _ _ _ p.1.isLt]
    exact List.getElem_mem _
  have hj_mem : blocks.getD p.2.val [] ∈ blocks := by
    rw [list_getD_eq_getElem _ _ _ p.2.isLt]
    exact List.getElem_mem _
  have hbase : baseCodes.getD p.1.val [] = listTripleCodes v 1 1 (blocks.getD p.1.val []) := by
    have hlt : p.1.val < baseCodes.length := by simp [baseCodes, p.1.isLt]
    rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_map,
      list_getD_eq_getElem _ _ _ p.1.isLt]
  rw [hbase]
  exact sortedInterCount_listTripleCodes_eq hv (hblocks _ hi_mem).1 (hblocks _ hi_mem).2
    (hblocks _ hj_mem).1 (hblocks _ hj_mem).2

private lemma pairwise_listFamilyTripleSig (v : ℕ) (rs : List (ℕ × ℕ)) (blocks : List (List ℕ)) :
    (listFamilyTripleSig v rs blocks).Pairwise (fun a b ↦ listLexLe a b = true) := by
  rw [listFamilyTripleSig_def]
  exact List.pairwise_mergeSort listLexLe_trans listLexLe_total _

/-- Computable non-equivalence certificate: distinct `ZMod.listFamilyTripleSig` lists witness that
two well-formed `t`-block families in `ZMod v` (`0 < v`) are not multiplier equivalent. -/
theorem not_areMultiplierEquiv_of_listFamilyTripleSig_ne {v t : ℕ} (hv : 0 < v)
    (rs : List (ℕ × ℕ)) {b₁ b₂ : List (List ℕ)}
    (hlen₁ : b₁.length = t) (hlen₂ : b₂.length = t)
    (hb₁ : ∀ B ∈ b₁, B.Nodup ∧ ∀ x ∈ B, x < v)
    (hb₂ : ∀ B ∈ b₂, B.Nodup ∧ ∀ x ∈ B, x < v)
    (hne : listFamilyTripleSig v rs b₁ ≠ listFamilyTripleSig v rs b₂) :
    ¬ Finset.AreMultiplierEquiv
        (fun i : Fin t ↦ listBlockToZMod v (b₁.getD i.val []))
        (fun i : Fin t ↦ listBlockToZMod v (b₂.getD i.val [])) := by
  intro hequiv
  have hsig := hequiv.familyTripleMatchSig_eq (rs.map fun r ↦ ((r.1 : ℤ), (r.2 : ℤ)))
  rw [← ofList_listFamilyTripleSig_eq hv rs hlen₁ hb₁,
    ← ofList_listFamilyTripleSig_eq hv rs hlen₂ hb₂] at hsig
  have hperm : (listFamilyTripleSig v rs b₁).Perm (listFamilyTripleSig v rs b₂) :=
    Multiset.coe_eq_coe.mp hsig
  exact hne (List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ listLexLe_antisymm a b hab hba)
    (pairwise_listFamilyTripleSig v rs b₁) (pairwise_listFamilyTripleSig v rs b₂) hperm)

end ComputableTripleSig

end ZMod

namespace Finset

section Witnesses

private lemma listBlockToZMod_pair_eq {v : ℕ} (a b : List ℕ) :
    (fun i : Fin 2 ↦ ZMod.listBlockToZMod v ([a, b].getD i.val [])) =
      ![ZMod.listBlockToZMod v a, ZMod.listBlockToZMod v b] := by
  ext i x
  fin_cases i <;> simp

/-- Positive witness in `ZMod 13`: selective mirroring of `![{0, 1, 4}, {0, 2, 7}]` about
`![4, 7]` yields the `(13, 3, 1)`-difference families `![{0, 3, 4}, {0, 2, 7}]` and
`![{0, 1, 4}, {0, 5, 7}]`, which are multiplier-equivalent and induce isomorphic Steiner
`2`-designs. -/
theorem isDifferenceFamily_mirror_zmod_thirteen :
    let F : Fin 2 → Finset (ZMod 13) := ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
    let c : Fin 2 → ZMod 13 := ![4, 7]
    mirrorFamily c ![true, false] F = ![({0, 3, 4} : Finset (ZMod 13)), {0, 2, 7}] ∧
    mirrorFamily c ![false, true] F = ![({0, 1, 4} : Finset (ZMod 13)), {0, 5, 7}] ∧
    IsDifferenceFamily 13 3 1 (mirrorFamily c ![true, false] F) ∧
    IsDifferenceFamily 13 3 1 (mirrorFamily c ![false, true] F) ∧
    AreMultiplierEquiv (mirrorFamily c ![true, false] F) (mirrorFamily c ![false, true] F) ∧
    Nonempty (Configuration.Iso (ZMod 13)
      (differenceFamilyDevelopment (mirrorFamily c ![true, false] F)) (ZMod 13)
      (differenceFamilyDevelopment (mirrorFamily c ![false, true] F))) := by
  have hm0 : mirrorFamily ![4, 7] ![true, false]
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] =
      ![({0, 3, 4} : Finset (ZMod 13)), {0, 2, 7}] := by
    funext i
    fin_cases i
    · rw [mirrorFamily_apply_true rfl]
      decide
    · rw [mirrorFamily_apply_false rfl]
      rfl
  have hm1 : mirrorFamily ![4, 7] ![false, true]
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] =
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 5, 7}] := by
    funext i
    fin_cases i
    · rw [mirrorFamily_apply_false rfl]
      rfl
    · rw [mirrorFamily_apply_true rfl]
      decide
  have hnot : (fun i : Fin 2 ↦ !((![true, false] : Fin 2 → Bool) i)) = ![false, true] := by
    funext i; fin_cases i <;> rfl
  refine ⟨hm0, hm1,
    (isDifferenceFamily_mirrorFamily_iff _ _ _).mpr isDifferenceFamily_zmod_thirteen,
    (isDifferenceFamily_mirrorFamily_iff _ _ _).mpr isDifferenceFamily_zmod_thirteen, ?_, ?_⟩
  · have h := areMultiplierEquiv_mirrorFamily_not ![4, 7] ![true, false]
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
    rwa [hnot] at h
  · have h := nonempty_iso_differenceFamilyDevelopment_mirrorFamily_not ![4, 7] ![true, false]
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
    rwa [hnot] at h

/-- Negative witness in `ZMod 13`: mirroring `![{0, 1, 2}, {0, 3, 6}]` fails to be a
`(13, 3, 1)`-difference family, and `ZMod.listFamilyTripleSig` separates
`![{0, 1, 4}, {0, 2, 7}]` from `![{0, 1, 2}, {0, 3, 6}]`. -/
theorem not_isDifferenceFamily_mirror_zmod_thirteen :
    ¬ IsDifferenceFamily 13 3 1
        (mirrorFamily ![2, 6] ![true, false] ![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}]) ∧
    ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 4], [0, 2, 7]] = [[3, 21], [3, 27]] ∧
    ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 2], [0, 3, 6]] = [[3, 3], [3, 9]] ∧
    ¬ AreMultiplierEquiv
        ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}]
        ![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] := by
  have hs1 : ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 4], [0, 2, 7]] =
      [[3, 21], [3, 27]] := by
    rw [ZMod.listFamilyTripleSig_eq_fast]
    decide
  have hs2 : ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 2], [0, 3, 6]] =
      [[3, 3], [3, 9]] := by
    rw [ZMod.listFamilyTripleSig_eq_fast]
    decide
  refine ⟨fun h ↦ not_isDifferenceFamily_zmod_thirteen
    ((isDifferenceFamily_mirrorFamily_iff _ _ _).mp h), hs1, hs2, ?_⟩
  have hne : ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 4], [0, 2, 7]] ≠
      ZMod.listFamilyTripleSig 13 [(1, 1), (2, 2)] [[0, 1, 2], [0, 3, 6]] := by
    rw [hs1, hs2]
    decide
  have hnot := ZMod.not_areMultiplierEquiv_of_listFamilyTripleSig_ne (v := 13) (t := 2)
    (by decide) [(1, 1), (2, 2)] (b₁ := [[0, 1, 4], [0, 2, 7]])
    (b₂ := [[0, 1, 2], [0, 3, 6]]) rfl rfl (by decide) (by decide) hne
  have heq₁ : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 13 ([[0, 1, 4], [0, 2, 7]].getD i.val [])) =
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] := by
    rw [listBlockToZMod_pair_eq]
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  have heq₂ : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 13 ([[0, 1, 2], [0, 3, 6]].getD i.val [])) =
      ![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] := by
    rw [listBlockToZMod_pair_eq]
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  rwa [heq₁, heq₂] at hnot

/-- Positive witness in `ZMod 15`: selective mirroring of `![{0, 7, 9}, {0, 11, 12}]` about
`![9, 12]` yields the `(15, 3, 3, 1)`-relative difference families `![{0, 2, 9}, {0, 11, 12}]` and
`![{0, 7, 9}, {0, 1, 12}]` relative to `ZMod.zmodOrderSubgroup 15 3`, which are
multiplier-equivalent and induce isomorphic `35`-block short-orbit Steiner `2`-designs. -/
theorem isRelativeDifferenceFamily_mirror_zmod_fifteen :
    let F : Fin 2 → Finset (ZMod 15) := ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]
    let c : Fin 2 → ZMod 15 := ![9, 12]
    mirrorFamily c ![true, false] F = ![({0, 2, 9} : Finset (ZMod 15)), {0, 11, 12}] ∧
    mirrorFamily c ![false, true] F = ![({0, 7, 9} : Finset (ZMod 15)), {0, 1, 12}] ∧
    IsRelativeDifferenceFamily 15 3 3 1 (ZMod.zmodOrderSubgroup 15 3)
      (mirrorFamily c ![true, false] F) ∧
    AreMultiplierEquiv (mirrorFamily c ![true, false] F) (mirrorFamily c ![false, true] F) ∧
    Nonempty (Configuration.Iso (ZMod 15)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 15 3)
        (mirrorFamily c ![true, false] F))
      (ZMod 15)
      (subgroupDiffFamilyDevelopment (ZMod.zmodOrderSubgroup 15 3)
        (mirrorFamily c ![false, true] F))) := by
  have hm0 : mirrorFamily ![9, 12] ![true, false]
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] =
      ![({0, 2, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
    funext i
    fin_cases i
    · rw [mirrorFamily_apply_true rfl]
      decide
    · rw [mirrorFamily_apply_false rfl]
      rfl
  have hm1 : mirrorFamily ![9, 12] ![false, true]
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] =
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 1, 12}] := by
    funext i
    fin_cases i
    · rw [mirrorFamily_apply_false rfl]
      rfl
    · rw [mirrorFamily_apply_true rfl]
      decide
  have hnot : (fun i : Fin 2 ↦ !((![true, false] : Fin 2 → Bool) i)) = ![false, true] := by
    funext i; fin_cases i <;> rfl
  refine ⟨hm0, hm1,
    (isRelativeDifferenceFamily_mirrorFamily_iff _ _ _).mpr isRelativeDifferenceFamily_zmod_fifteen,
    ?_, ?_⟩
  · have h := areMultiplierEquiv_mirrorFamily_not ![9, 12] ![true, false]
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]
    rwa [hnot] at h
  · have h := nonempty_iso_zmodSubgroupDiffFamilyDevelopment_mirrorFamily_not (k := 3) ![9, 12]
      ![true, false] ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]
    rwa [hnot] at h

/-- Negative `[Nontrivial]` witness in `ZMod 15` certified by `ZMod.listFamilyTripleSig`:
although `![{0, 7, 9}, {0, 11, 12}]`, `![{0, 2, 9}, {0, 11, 12}]`, and `![{0, 7, 9}, {0, 11, 14}]`
are `(15, 3, 3, 1)`-relative difference families with identical per-block difference counts, their
triple-difference signatures at `[(1, 1), (2, 2)]` are `[[3, 27], [3, 27]]`, `[[3, 21], [3, 21]]`,
and `[[3, 21], [3, 21]]`, so `![{0, 7, 9}, {0, 11, 12}]` is not multiplier equivalent to
`![{0, 2, 9}, {0, 11, 12}]`. -/
theorem not_areMultiplierEquiv_mirror_zmod_fifteen :
    ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 7, 9], [0, 11, 12]] = [[3, 27], [3, 27]] ∧
    ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 2, 9], [0, 11, 12]] = [[3, 21], [3, 21]] ∧
    ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 7, 9], [0, 11, 14]] = [[3, 21], [3, 21]] ∧
    ¬ AreMultiplierEquiv
        ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}]
        ![({0, 2, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
  have hs1 : ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 7, 9], [0, 11, 12]] =
      [[3, 27], [3, 27]] := by
    rw [ZMod.listFamilyTripleSig_eq_fast]
    decide
  have hs2 : ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 2, 9], [0, 11, 12]] =
      [[3, 21], [3, 21]] := by
    rw [ZMod.listFamilyTripleSig_eq_fast]
    decide
  have hs3 : ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 7, 9], [0, 11, 14]] =
      [[3, 21], [3, 21]] := by
    rw [ZMod.listFamilyTripleSig_eq_fast]
    decide
  refine ⟨hs1, hs2, hs3, ?_⟩
  have hne : ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 7, 9], [0, 11, 12]] ≠
      ZMod.listFamilyTripleSig 15 [(1, 1), (2, 2)] [[0, 2, 9], [0, 11, 12]] := by
    rw [hs1, hs2]
    decide
  have hnot := ZMod.not_areMultiplierEquiv_of_listFamilyTripleSig_ne (v := 15) (t := 2)
    (by decide) [(1, 1), (2, 2)] (b₁ := [[0, 7, 9], [0, 11, 12]])
    (b₂ := [[0, 2, 9], [0, 11, 12]]) rfl rfl (by decide) (by decide) hne
  have heq₁ : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 15 ([[0, 7, 9], [0, 11, 12]].getD i.val [])) =
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
    rw [listBlockToZMod_pair_eq]
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  have heq₂ : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 15 ([[0, 2, 9], [0, 11, 12]].getD i.val [])) =
      ![({0, 2, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
    rw [listBlockToZMod_pair_eq]
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  rwa [heq₁, heq₂] at hnot

/-- Mirroring count witness for `(13, 3, 1)` and `(15, 3, 3, 1)`: both have `t = 2` base blocks
and `2 ^ (2 - 1) = 2` reduced mirror masks. -/
theorem mirrorCount_zmod_thirteen_fifteen :
    13 / (3 * (3 - 1)) = 2 ∧ 15 / (3 * (3 - 1)) = 2 ∧
    Fintype.card {s : Fin 2 → Bool // s 0 = false} = 2 :=
  ⟨div_mul_pred_of_sub_one_eq (by decide) rfl,
    div_mul_pred_of_sub_self_eq (by decide) rfl,
    card_reducedMirrorMasks⟩

end Witnesses

end Finset
