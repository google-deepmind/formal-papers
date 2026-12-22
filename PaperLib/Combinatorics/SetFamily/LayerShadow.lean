module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Shadow

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Layer Incidence Degrees, Antichain Shadow Matchings, and Consecutive Three-Layer Lubell Bounds

This module develops bipartite inclusion degrees between set-family layers, Hall-deficiency shadow
matchings for antichains in the Boolean lattice, and consecutive two-layer and three-layer Lubell
inequalities:

1. **Layer incidence degrees and bipartite double counting**: `Finset.layerSubDeg 𝒜 Y` and
   `Finset.layerSupDeg ℬ X` count the members of `𝒜` contained in `Y` and the members of `ℬ`
   containing `X`, respectively, with complementation duality, full-layer binomial evaluations,
   adjacent-layer degree bounds, strict-inclusion equivalences across distinct layers, and exact
   bipartite double counting.
2. **Antichain shadow matchings via Hall deficiency and upward local LYM**: combining
   `Finset.local_lubell_yamamoto_meshalkin_upShadow_mul` with the deficiency form of Hall's
   marriage theorem (`Finset.exists_partialInjective_card_eq_card_sub_hallDeficiency`) produces
   one-step upward matchings of uniform families and multi-step upward and downward matchings of
   arbitrary antichains into a target layer `powersetCard r univ`, preserving cardinality on the
   expanding side of the middle layer and bounding the deficit by
   $\binom{|\alpha|}{\lfloor |\alpha|/2 \rfloor} - \binom{|\alpha|}{r}$.
3. **Consecutive two-layer and three-layer Lubell inequalities**: complementary double counting
   between consecutive layers yields upper bounds on `|𝒮| + |𝒯|` and `|𝒰| + |𝒯|` in terms of
   incidence degrees on the middle layer `𝒯`, which combine into three-layer Lubell inequalities
   with central-layer and boundary-layer binomial coefficients.

## Main declarations

- `Finset.layerSubDeg`, `Finset.layerSupDeg`, `Finset.layerSubDeg_def`, `Finset.layerSupDeg_def`,
  `Finset.layerSubDeg_empty`, `Finset.layerSupDeg_empty`, `Finset.layerSubDeg_singleton`,
  `Finset.layerSupDeg_singleton`, `Finset.layerSubDeg_mono`, `Finset.layerSupDeg_mono`,
  `Finset.layerSubDeg_le_card`, `Finset.layerSupDeg_le_card`,
  `Finset.layerSubDeg_union_of_disjoint`, `Finset.layerSupDeg_union_of_disjoint`,
  `Finset.layerSubDeg_compls`, `Finset.layerSupDeg_compls`,
  `Finset.layerSubDeg_powersetCard_univ`, `Finset.layerSupDeg_powersetCard_univ`,
  `Finset.layerSubDeg_le_card_of_subset_powersetCard_pred`,
  `Finset.layerSupDeg_le_sub_of_subset_powersetCard_succ`,
  `Finset.layerSupDeg_eq_card_filter_ssubset`, `Finset.layerSubDeg_eq_card_filter_ssubset`:
  layer inclusion-degree API.
- `Finset.sum_layerSupDeg_eq_sum_layerSubDeg`, `Finset.sum_layerSubDeg_eq_sum_layerSupDeg`:
  bipartite double counting for layer incidence degrees.
- `Finset.exists_subset_upShadow_of_sized`,
  `IsAntichain.exists_subset_powersetCard_of_card_le`,
  `IsAntichain.exists_subset_powersetCard_of_le_card`: one-step and multi-step upward and downward
  antichain shadow matchings with Hall-deficiency cardinality bounds.
- `Finset.two_layer_lower_card_le`, `Finset.two_layer_upper_card_le`,
  `Finset.three_layer_card_le_two_mul_choose_half`,
  `Finset.three_layer_card_le_two_mul_choose_sub_one_of_half_le`,
  `Finset.three_layer_card_le_two_mul_choose_add_one_of_le_half`: two-layer and consecutive
  three-layer Lubell inequalities.
- `Finset.exists_layerSubDeg_and_layerSupDeg_witness_fin_three`,
  `Finset.exists_antichain_shadow_matching_witness_fin_four`,
  `Finset.exists_three_layer_lubell_witness_fin_four`: concrete non-vacuity witnesses on `Fin 3`
  and `Fin 4`.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Finset

section LayerIncidenceDegrees

variable {α : Type*} [DecidableEq α]

/-- The downward inclusion degree of a finite set `Y` into a family `𝒜`: the number of members
`A ∈ 𝒜` satisfying `A ⊆ Y`. -/
def layerSubDeg (𝒜 : Finset (Finset α)) (Y : Finset α) : ℕ :=
  (𝒜.filter (· ⊆ Y)).card

/-- The upward inclusion degree of a finite set `X` into a family `ℬ`: the number of members
`B ∈ ℬ` satisfying `X ⊆ B`. -/
def layerSupDeg (ℬ : Finset (Finset α)) (X : Finset α) : ℕ :=
  (ℬ.filter (X ⊆ ·)).card

/-- Definitional unfolding of `Finset.layerSubDeg`. -/
theorem layerSubDeg_def (𝒜 : Finset (Finset α)) (Y : Finset α) :
    layerSubDeg 𝒜 Y = (𝒜.filter (· ⊆ Y)).card :=
  rfl

/-- Definitional unfolding of `Finset.layerSupDeg`. -/
theorem layerSupDeg_def (ℬ : Finset (Finset α)) (X : Finset α) :
    layerSupDeg ℬ X = (ℬ.filter (X ⊆ ·)).card :=
  rfl

/-- The downward inclusion degree into the empty family is zero. -/
@[simp, grind =]
theorem layerSubDeg_empty (Y : Finset α) :
    layerSubDeg (∅ : Finset (Finset α)) Y = 0 := by
  simp [layerSubDeg]

/-- The upward inclusion degree into the empty family is zero. -/
@[simp, grind =]
theorem layerSupDeg_empty (X : Finset α) :
    layerSupDeg (∅ : Finset (Finset α)) X = 0 := by
  simp [layerSupDeg]

/-- The downward inclusion degree into a singleton family `{A}` is `1` if `A ⊆ Y` and `0`
otherwise. -/
@[simp, grind =]
theorem layerSubDeg_singleton (A Y : Finset α) :
    layerSubDeg ({A} : Finset (Finset α)) Y = if A ⊆ Y then 1 else 0 := by
  rw [layerSubDeg, filter_singleton]
  split_ifs <;> simp

/-- The upward inclusion degree into a singleton family `{B}` is `1` if `X ⊆ B` and `0`
otherwise. -/
@[simp, grind =]
theorem layerSupDeg_singleton (B X : Finset α) :
    layerSupDeg ({B} : Finset (Finset α)) X = if X ⊆ B then 1 else 0 := by
  rw [layerSupDeg, filter_singleton]
  split_ifs <;> simp

/-- Monotonicity of `Finset.layerSubDeg` with respect to inclusion of families. -/
theorem layerSubDeg_mono {𝒜₁ 𝒜₂ : Finset (Finset α)} (h : 𝒜₁ ⊆ 𝒜₂) (Y : Finset α) :
    layerSubDeg 𝒜₁ Y ≤ layerSubDeg 𝒜₂ Y :=
  card_le_card (filter_subset_filter _ h)

/-- Monotonicity of `Finset.layerSupDeg` with respect to inclusion of families. -/
theorem layerSupDeg_mono {ℬ₁ ℬ₂ : Finset (Finset α)} (h : ℬ₁ ⊆ ℬ₂) (X : Finset α) :
    layerSupDeg ℬ₁ X ≤ layerSupDeg ℬ₂ X :=
  card_le_card (filter_subset_filter _ h)

/-- The downward inclusion degree of `Y` into `𝒜` is at most the cardinality of `𝒜`. -/
theorem layerSubDeg_le_card (𝒜 : Finset (Finset α)) (Y : Finset α) :
    layerSubDeg 𝒜 Y ≤ 𝒜.card :=
  card_filter_le _ _

/-- The upward inclusion degree of `X` into `ℬ` is at most the cardinality of `ℬ`. -/
theorem layerSupDeg_le_card (ℬ : Finset (Finset α)) (X : Finset α) :
    layerSupDeg ℬ X ≤ ℬ.card :=
  card_filter_le _ _

/-- Additivity of `Finset.layerSubDeg` over disjoint unions of families. -/
theorem layerSubDeg_union_of_disjoint {𝒜₁ 𝒜₂ : Finset (Finset α)}
    (h : Disjoint 𝒜₁ 𝒜₂) (Y : Finset α) :
    layerSubDeg (𝒜₁ ∪ 𝒜₂) Y = layerSubDeg 𝒜₁ Y + layerSubDeg 𝒜₂ Y := by
  rw [layerSubDeg, layerSubDeg, layerSubDeg, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

/-- Additivity of `Finset.layerSupDeg` over disjoint unions of families. -/
theorem layerSupDeg_union_of_disjoint {ℬ₁ ℬ₂ : Finset (Finset α)}
    (h : Disjoint ℬ₁ ℬ₂) (X : Finset α) :
    layerSupDeg (ℬ₁ ∪ ℬ₂) X = layerSupDeg ℬ₁ X + layerSupDeg ℬ₂ X := by
  rw [layerSupDeg, layerSupDeg, layerSupDeg, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

/-- Between distinct uniform layers $r < s$, upward inclusion degree coincides with the number of
strict supersets in the upper layer. -/
theorem layerSupDeg_eq_card_filter_ssubset {ℬ : Finset (Finset α)} {X : Finset α} {r s : ℕ}
    (hℬ : ∀ B ∈ ℬ, B.card = s) (hX : X.card = r) (hrs : r < s) :
    layerSupDeg ℬ X = (ℬ.filter (X ⊂ ·)).card := by
  rw [layerSupDeg]
  congr 1
  ext B
  simp only [mem_filter]
  refine and_congr_right fun hB ↦ ⟨fun hsub ↦ ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩,
    subset_of_ssubset⟩
  have hBcard := hℬ B hB
  subst heq
  omega

/-- Between distinct uniform layers $r < s$, downward inclusion degree coincides with the number of
strict subsets in the lower layer. -/
theorem layerSubDeg_eq_card_filter_ssubset {𝒜 : Finset (Finset α)} {Y : Finset α} {r s : ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, A.card = r) (hY : Y.card = s) (hrs : r < s) :
    layerSubDeg 𝒜 Y = (𝒜.filter (· ⊂ Y)).card := by
  rw [layerSubDeg]
  congr 1
  ext A
  simp only [mem_filter]
  refine and_congr_right fun hA ↦ ⟨fun hsub ↦ ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩,
    subset_of_ssubset⟩
  have hAcard := h𝒜 A hA
  subst heq
  omega

/-- Bipartite double counting for inclusion incidences between two finite families `𝒜` and `ℬ`:
$\sum_{X \in \mathcal{A}} d^+_{\mathcal{B}}(X) = \sum_{Y \in \mathcal{B}} d^-_{\mathcal{A}}(Y)$. -/
theorem sum_layerSupDeg_eq_sum_layerSubDeg (𝒜 ℬ : Finset (Finset α)) :
    ∑ X ∈ 𝒜, layerSupDeg ℬ X = ∑ Y ∈ ℬ, layerSubDeg 𝒜 Y := by
  simp only [layerSupDeg, layerSubDeg, card_filter]
  exact sum_comm

/-- Symmetric form of bipartite double counting for inclusion incidences:
$\sum_{Z \in \mathcal{B}} d^-_{\mathcal{A}}(Z) = \sum_{Y \in \mathcal{A}} d^+_{\mathcal{B}}(Y)$. -/
theorem sum_layerSubDeg_eq_sum_layerSupDeg (ℬ 𝒜 : Finset (Finset α)) :
    ∑ Z ∈ ℬ, layerSubDeg 𝒜 Z = ∑ Y ∈ 𝒜, layerSupDeg ℬ Y :=
  (sum_layerSupDeg_eq_sum_layerSubDeg 𝒜 ℬ).symm

section FintypeLayerDegrees

variable [Fintype α]

/-- Complementation exchanges downward inclusion degree in `𝒜ᶜˢ` with upward inclusion degree in
`𝒜` at the complementary set `Yᶜ`. -/
theorem layerSubDeg_compls (𝒜 : Finset (Finset α)) (Y : Finset α) :
    layerSubDeg (𝒜ᶜˢ) Y = layerSupDeg 𝒜 Yᶜ := by
  rw [layerSubDeg, layerSupDeg]
  refine card_bij (fun A _ ↦ Aᶜ) (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ compl_injective h)
    (fun B hB ↦ ?_)
  · rw [mem_filter, mem_compls] at hA
    exact mem_filter.mpr ⟨hA.1, compl_subset_compl.mpr hA.2⟩
  · rw [mem_filter] at hB
    refine ⟨Bᶜ, mem_filter.mpr ⟨mem_compls.mpr (by simpa using hB.1), ?_⟩, compl_compl B⟩
    simpa using compl_subset_compl.mpr hB.2

/-- Complementation exchanges upward inclusion degree in `ℬᶜˢ` with downward inclusion degree in
`ℬ` at the complementary set `Xᶜ`. -/
theorem layerSupDeg_compls (ℬ : Finset (Finset α)) (X : Finset α) :
    layerSupDeg (ℬᶜˢ) X = layerSubDeg ℬ Xᶜ := by
  have h := layerSubDeg_compls (ℬᶜˢ) Xᶜ
  rw [compls_compls, compl_compl] at h
  exact h.symm

/-- Downward inclusion degree of `Y` into the full $r$-uniform layer $\binom{\alpha}{r}$ equals
$\binom{|Y|}{r}$. -/
theorem layerSubDeg_powersetCard_univ (r : ℕ) (Y : Finset α) :
    layerSubDeg ((univ : Finset α).powersetCard r) Y = Y.card.choose r := by
  rw [layerSubDeg, ← card_powersetCard]
  congr 1
  ext A
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]

/-- Upward inclusion degree of `X` into the full $r$-uniform layer $\binom{\alpha}{r}$ equals
$\binom{|\alpha| - |X|}{r - |X|}$ whenever $|X| \le r$. -/
theorem layerSupDeg_powersetCard_univ (r : ℕ) (X : Finset α) (hXr : X.card ≤ r) :
    layerSupDeg ((univ : Finset α).powersetCard r) X =
      (Fintype.card α - X.card).choose (r - X.card) := by
  rw [layerSupDeg, ← card_compl, ← card_powersetCard]
  refine card_bij (fun B _ ↦ B \ X) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ h ↦ ?_) (fun C hC ↦ ?_)
  · rw [mem_filter, mem_powersetCard_univ] at hB
    refine mem_powersetCard.mpr ⟨fun a ha ↦ mem_compl.mpr (mem_sdiff.mp ha).2, ?_⟩
    rw [card_sdiff_of_subset hB.2, hB.1]
  · rw [mem_filter] at hB₁ hB₂
    rw [← sdiff_union_of_subset hB₁.2, h, sdiff_union_of_subset hB₂.2]
  · rw [mem_powersetCard] at hC
    have hdisj : Disjoint X C := disjoint_left.mpr fun a haX haC ↦
      (mem_compl.mp (hC.1 haC)) haX
    refine ⟨X ∪ C, mem_filter.mpr ⟨mem_powersetCard_univ.mpr ?_, subset_union_left⟩,
      union_sdiff_cancel_left hdisj⟩
    rw [card_union_of_disjoint hdisj, hC.2]
    omega

/-- Any set `Y` of cardinality $k \ge 1$ contains at most $k$ members of any $(k - 1)$-uniform
family. -/
theorem layerSubDeg_le_card_of_subset_powersetCard_pred {k : ℕ} (hk : 1 ≤ k)
    {𝒮 : Finset (Finset α)} (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    {Y : Finset α} (hY : Y.card = k) :
    layerSubDeg 𝒮 Y ≤ k := by
  calc layerSubDeg 𝒮 Y
      ≤ layerSubDeg ((univ : Finset α).powersetCard (k - 1)) Y := layerSubDeg_mono h𝒮 Y
    _ = k.choose (k - 1) := by rw [layerSubDeg_powersetCard_univ, hY]
    _ = k := by
      rcases k with _ | m
      · omega
      · rw [Nat.add_sub_cancel, Nat.choose_symm_add, Nat.choose_one_right]

/-- Any set `Y` of cardinality $k$ is contained in at most $|\alpha| - k$ members of any
$(k + 1)$-uniform family. -/
theorem layerSupDeg_le_sub_of_subset_powersetCard_succ {k : ℕ}
    {𝒰 : Finset (Finset α)} (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1))
    {Y : Finset α} (hY : Y.card = k) :
    layerSupDeg 𝒰 Y ≤ Fintype.card α - k := by
  calc layerSupDeg 𝒰 Y
      ≤ layerSupDeg ((univ : Finset α).powersetCard (k + 1)) Y := layerSupDeg_mono h𝒰 Y
    _ = (Fintype.card α - k).choose 1 := by
      rw [layerSupDeg_powersetCard_univ (k + 1) Y (by omega), hY, Nat.add_sub_cancel_left]
    _ = Fintype.card α - k := Nat.choose_one_right _

end FintypeLayerDegrees

end LayerIncidenceDegrees

section AntichainShadowMatchings

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma choose_le_choose_succ_of_succ_le_half {n r : ℕ} (h : r + 1 ≤ n / 2) :
    n.choose r ≤ n.choose (r + 1) := by
  have hmul : n.choose r * (r + 1) ≤ n.choose (r + 1) * (r + 1) := by
    rw [Nat.choose_succ_right_eq n r]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

private lemma choose_succ_le_choose_of_half_le {n r : ℕ} (h : n / 2 ≤ r) :
    n.choose (r + 1) ≤ n.choose r := by
  have hmul : n.choose (r + 1) * (r + 1) ≤ n.choose r * (r + 1) := by
    rw [Nat.choose_succ_right_eq n r]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

private lemma card_le_card_upShadow_add_choose_sub {𝒜 : Finset (Finset α)} {r : ℕ}
    (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    𝒜.card ≤ (∂⁺ 𝒜).card + ((Fintype.card α).choose r - (Fintype.card α).choose (r + 1)) := by
  let n := Fintype.card α
  have hpos : 0 < n.choose r := Nat.choose_pos hr.le
  have hmul_lym := local_lubell_yamamoto_meshalkin_upShadow_mul h𝒜
  have hcross : 𝒜.card * n.choose (r + 1) ≤ (∂⁺ 𝒜).card * n.choose r := by
    have h1 : 𝒜.card * n.choose (r + 1) * (r + 1) ≤ (∂⁺ 𝒜).card * n.choose r * (r + 1) := by
      calc 𝒜.card * n.choose (r + 1) * (r + 1)
          = 𝒜.card * (n.choose (r + 1) * (r + 1)) := by ring
        _ = 𝒜.card * (n - r) * n.choose r := by rw [Nat.choose_succ_right_eq n r]; ring
        _ ≤ (∂⁺ 𝒜).card * (r + 1) * n.choose r := Nat.mul_le_mul_right _ hmul_lym
        _ = (∂⁺ 𝒜).card * n.choose r * (r + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos r)
  have hcard_le : 𝒜.card ≤ n.choose r := h𝒜.card_le
  rcases le_or_gt (n.choose r) (n.choose (r + 1)) with hle | hlt
  · have h1 : 𝒜.card * n.choose r ≤ (∂⁺ 𝒜).card * n.choose r :=
      (Nat.mul_le_mul_left _ hle).trans hcross
    exact (Nat.le_of_mul_le_mul_right h1 hpos).trans (Nat.le_add_right _ _)
  · have h1 : 𝒜.card * n.choose r ≤
        ((∂⁺ 𝒜).card + (n.choose r - n.choose (r + 1))) * n.choose r := by
      have hdecomp : 𝒜.card * n.choose r =
          𝒜.card * n.choose (r + 1) + 𝒜.card * (n.choose r - n.choose (r + 1)) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hlt.le]
      rw [hdecomp, Nat.add_mul, mul_comm (n.choose r - n.choose (r + 1))]
      exact Nat.add_le_add hcross (Nat.mul_le_mul_right _ hcard_le)
    exact Nat.le_of_mul_le_mul_right h1 hpos

/-- One-step upward shadow matching via Hall's deficiency theorem and upward local LYM: any
$r$-uniform family $\mathcal{A}$ on $\alpha$ with $r < |\alpha|$ admits a subfamily
$\mathcal{A}' \subseteq \partial^+ \mathcal{A}$ of cardinality at most $|\mathcal{A}|$, every
member of which contains a member of $\mathcal{A}$, with matching deficit at most
$\binom{|\alpha|}{r} \dotminus \binom{|\alpha|}{r + 1}$. -/
theorem exists_subset_upShadow_of_sized {𝒜 : Finset (Finset α)} {r : ℕ}
    (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    ∃ 𝒜' ⊆ ∂⁺ 𝒜,
      (∀ B ∈ 𝒜', ∃ A ∈ 𝒜, A ⊆ B) ∧
      𝒜'.card ≤ 𝒜.card ∧
      𝒜.card ≤ 𝒜'.card + ((Fintype.card α).choose r - (Fintype.card α).choose (r + 1)) := by
  let t : 𝒜 → Finset (Finset α) := fun A ↦ ∂⁺ ({A.val} : Finset (Finset α))
  have hdef : hallDeficiency t ≤ (Fintype.card α).choose r - (Fintype.card α).choose (r + 1) := by
    rw [hallDeficiency_le_iff]
    intro S
    let 𝒮 : Finset (Finset α) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have h𝒮_sub : 𝒮 ⊆ 𝒜 := fun A hA ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp hA
      exact x.property
    have h𝒮_sized : (𝒮 : Set (Finset α)).Sized r := fun A hA ↦ h𝒜 (h𝒮_sub hA)
    have h𝒮_card : 𝒮.card = S.card := card_map _
    have hbiUnion : S.biUnion t = ∂⁺ 𝒮 := by
      ext B
      simp only [mem_biUnion, mem_upShadow_iff, t, mem_singleton, exists_eq_left, 𝒮, mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hxS, a, ha, hB⟩ ↦ ⟨x.val, ⟨x, hxS, rfl⟩, a, ha, hB⟩,
        fun ⟨_, ⟨x, hxS, rfl⟩, a, ha, hB⟩ ↦ ⟨x, hxS, a, ha, hB⟩⟩
    rw [← h𝒮_card, hbiUnion]
    exact card_le_card_upShadow_add_choose_sub hr h𝒮_sized
  obtain ⟨D, f, hf, hft, hD⟩ := exists_partialInjective_card_eq_card_sub_hallDeficiency t
  let 𝒜' : Finset (Finset α) := (univ : Finset D).image f
  have h𝒜'_sub : 𝒜' ⊆ ∂⁺ 𝒜 := fun B hB ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    exact upShadow_monotone (singleton_subset_iff.mpr i.val.property) (hft i)
  have h𝒜'_cover : ∀ B ∈ 𝒜', ∃ A ∈ 𝒜, A ⊆ B := fun B hB ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    obtain ⟨A, hA, hAB⟩ := exists_subset_of_mem_upShadow (hft i)
    rw [mem_singleton.mp hA] at hAB
    exact ⟨i.val.val, i.val.property, hAB⟩
  have h𝒜'_card : 𝒜'.card = D.card := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe]
  have h𝒜_fintype : Fintype.card 𝒜 = 𝒜.card := Fintype.card_coe 𝒜
  refine ⟨𝒜', h𝒜'_sub, h𝒜'_cover, ?_, ?_⟩
  · rw [h𝒜'_card, hD, h𝒜_fintype]
    exact Nat.sub_le _ _
  · rw [h𝒜'_card, hD, h𝒜_fintype]
    omega

end AntichainShadowMatchings

section MultiStepAntichainMatchings

variable {α : Type*} [Fintype α]

/-- Multi-step upward antichain shadow matching: every antichain $\mathcal{S}$ whose members all
have size at most $r \le |\alpha|$ admits a uniform shadow-matched family
$\mathcal{S}' \subseteq \binom{\alpha}{r}$ such that every $A \in \mathcal{S}'$ contains some
$S \in \mathcal{S}$, $|\mathcal{S}'| \le |\mathcal{S}|$, equality holds whenever
$r \le \lfloor |\alpha|/2 \rfloor$, and in general
$|\mathcal{S}| \le |\mathcal{S}'| + (\binom{|\alpha|}{\lfloor |\alpha|/2 \rfloor} -
\binom{|\alpha|}{r})$. -/
theorem _root_.IsAntichain.exists_subset_powersetCard_of_card_le
    {𝒮 : Finset (Finset α)} (h𝒮 : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset α)))
    {r : ℕ} (hr : r ≤ Fintype.card α) (hcard : ∀ S ∈ 𝒮, S.card ≤ r) :
    ∃ 𝒮' ⊆ (univ : Finset α).powersetCard r,
      (∀ A ∈ 𝒮', ∃ S ∈ 𝒮, S ⊆ A) ∧
      𝒮'.card ≤ 𝒮.card ∧
      (r ≤ Fintype.card α / 2 → 𝒮'.card = 𝒮.card) ∧
      𝒮.card ≤ 𝒮'.card +
        ((Fintype.card α).choose (Fintype.card α / 2) - (Fintype.card α).choose r) := by
  classical
  induction r generalizing 𝒮 with
  | zero =>
    refine ⟨𝒮, fun S hS ↦ mem_powersetCard_univ.mpr (Nat.eq_zero_of_le_zero (hcard S hS)),
      fun A hA ↦ ⟨A, hA, Subset.rfl⟩, le_rfl, fun _ ↦ rfl, Nat.le_add_right _ _⟩
  | succ r ih =>
    let 𝒮_top : Finset (Finset α) := 𝒮.filter fun S ↦ S.card = r + 1
    let 𝒮_low : Finset (Finset α) := 𝒮.filter fun S ↦ S.card ≤ r
    have hdisj_split : Disjoint 𝒮_low 𝒮_top :=
      disjoint_filter.mpr fun S _ hle heq ↦ by omega
    have hunion_split : 𝒮_low ∪ 𝒮_top = 𝒮 := by
      ext S
      simp only [mem_union, mem_filter, 𝒮_low, 𝒮_top]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hS ↦ by
        have hSc := hcard S hS
        rcases eq_or_lt_of_le hSc with heq | hlt
        · exact Or.inr ⟨hS, heq⟩
        · exact Or.inl ⟨hS, Nat.lt_succ_iff.mp hlt⟩⟩
    have hcard_split : 𝒮.card = 𝒮_low.card + 𝒮_top.card := by
      rw [← hunion_split, card_union_of_disjoint hdisj_split]
    have h𝒮_low_anti : IsAntichain (· ⊆ ·) (𝒮_low : Set (Finset α)) :=
      h𝒮.subset (coe_subset.mpr (filter_subset _ _))
    obtain ⟨𝒜, h𝒜_sub, h𝒜_cover, h𝒜_le, h𝒜_eq, h𝒜_def⟩ :=
      ih h𝒮_low_anti (Nat.le_of_succ_le hr) (fun S hS ↦ (mem_filter.mp hS).2)
    have h𝒜_sized : (𝒜 : Set (Finset α)).Sized r := subset_powersetCard_univ_iff.mp h𝒜_sub
    obtain ⟨𝒜', h𝒜'_sub, h𝒜'_cover, h𝒜'_le, h𝒜'_def⟩ :=
      exists_subset_upShadow_of_sized (Nat.lt_of_succ_le hr) h𝒜_sized
    have h𝒜'_pow : 𝒜' ⊆ (univ : Finset α).powersetCard (r + 1) :=
      subset_powersetCard_univ_iff.mpr fun B hB ↦ h𝒜_sized.upShadow (h𝒜'_sub hB)
    have hdisj' : Disjoint 𝒜' 𝒮_top := by
      rw [disjoint_left]
      intro B hB𝒜' hBtop
      obtain ⟨A, hA, hAB⟩ := h𝒜'_cover B hB𝒜'
      obtain ⟨S, hS, hSA⟩ := h𝒜_cover A hA
      have hSmem : S ∈ 𝒮 := (mem_filter.mp hS).1
      have hScard : S.card ≤ r := (mem_filter.mp hS).2
      have hBmem : B ∈ 𝒮 := (mem_filter.mp hBtop).1
      have hBcard : B.card = r + 1 := (mem_filter.mp hBtop).2
      have hne : S ≠ B := fun heq ↦ by subst heq; omega
      exact h𝒮 hSmem hBmem hne (hSA.trans hAB)
    let 𝒮' : Finset (Finset α) := 𝒜' ∪ 𝒮_top
    have h𝒮'_card : 𝒮'.card = 𝒜'.card + 𝒮_top.card := card_union_of_disjoint hdisj'
    have h𝒮'_sub : 𝒮' ⊆ (univ : Finset α).powersetCard (r + 1) :=
      union_subset h𝒜'_pow fun B hB ↦ mem_powersetCard_univ.mpr (mem_filter.mp hB).2
    have h𝒮'_cover : ∀ B ∈ 𝒮', ∃ S ∈ 𝒮, S ⊆ B := fun B hB ↦ by
      rcases mem_union.mp hB with hB' | hB'
      · obtain ⟨A, hA, hAB⟩ := h𝒜'_cover B hB'
        obtain ⟨S, hS, hSA⟩ := h𝒜_cover A hA
        exact ⟨S, (mem_filter.mp hS).1, hSA.trans hAB⟩
      · exact ⟨B, (mem_filter.mp hB').1, Subset.rfl⟩
    have h𝒮'_le : 𝒮'.card ≤ 𝒮.card := by
      rw [h𝒮'_card, hcard_split]
      exact Nat.add_le_add_right (h𝒜'_le.trans h𝒜_le) _
    have h𝒮'_eq : r + 1 ≤ Fintype.card α / 2 → 𝒮'.card = 𝒮.card := fun hhalf ↦ by
      have hch : (Fintype.card α).choose r ≤ (Fintype.card α).choose (r + 1) :=
        choose_le_choose_succ_of_succ_le_half hhalf
      have hsub0 : (Fintype.card α).choose r - (Fintype.card α).choose (r + 1) = 0 :=
        Nat.sub_eq_zero_of_le hch
      have h𝒜'_eq_𝒜 : 𝒜'.card = 𝒜.card := le_antisymm h𝒜'_le (by omega)
      have h𝒜_eq_low : 𝒜.card = 𝒮_low.card := h𝒜_eq (Nat.le_of_succ_le hhalf)
      rw [h𝒮'_card, hcard_split, h𝒜'_eq_𝒜, h𝒜_eq_low]
    have h𝒮'_def : 𝒮.card ≤ 𝒮'.card +
        ((Fintype.card α).choose (Fintype.card α / 2) - (Fintype.card α).choose (r + 1)) := by
      rcases le_or_gt (r + 1) (Fintype.card α / 2) with hhalf | hgt
      · rw [← h𝒮'_eq hhalf]
        exact Nat.le_add_right _ _
      · have hhalf' : Fintype.card α / 2 ≤ r := Nat.lt_succ_iff.mp hgt
        have hch₁ : (Fintype.card α).choose (r + 1) ≤ (Fintype.card α).choose r :=
          choose_succ_le_choose_of_half_le hhalf'
        have hch₂ : (Fintype.card α).choose r ≤ (Fintype.card α).choose (Fintype.card α / 2) :=
          Nat.choose_le_middle r (Fintype.card α)
        rw [h𝒮'_card, hcard_split]
        omega
    exact ⟨𝒮', h𝒮'_sub, h𝒮'_cover, h𝒮'_le, h𝒮'_eq, h𝒮'_def⟩

/-- Multi-step downward antichain shadow matching (dual to
`IsAntichain.exists_subset_powersetCard_of_card_le` via elementwise complementation): every
antichain $\mathcal{U}$ whose members all have size at least $r \le |\alpha|$ admits a uniform
shadow-matched family $\mathcal{U}' \subseteq \binom{\alpha}{r}$ such that every
$D \in \mathcal{U}'$ is contained in some $U \in \mathcal{U}$, $|\mathcal{U}'| \le |\mathcal{U}|$,
equality holds whenever $|\alpha| - \lfloor |\alpha|/2 \rfloor \le r$, and in general
$|\mathcal{U}| \le |\mathcal{U}'| + (\binom{|\alpha|}{\lfloor |\alpha|/2 \rfloor} -
\binom{|\alpha|}{r})$. -/
theorem _root_.IsAntichain.exists_subset_powersetCard_of_le_card
    {𝒰 : Finset (Finset α)} (h𝒰 : IsAntichain (· ⊆ ·) (𝒰 : Set (Finset α)))
    {r : ℕ} (hr : r ≤ Fintype.card α) (hcard : ∀ U ∈ 𝒰, r ≤ U.card) :
    ∃ 𝒰' ⊆ (univ : Finset α).powersetCard r,
      (∀ D ∈ 𝒰', ∃ U ∈ 𝒰, D ⊆ U) ∧
      𝒰'.card ≤ 𝒰.card ∧
      (Fintype.card α - Fintype.card α / 2 ≤ r → 𝒰'.card = 𝒰.card) ∧
      𝒰.card ≤ 𝒰'.card +
        ((Fintype.card α).choose (Fintype.card α / 2) - (Fintype.card α).choose r) := by
  classical
  have h𝒮_anti : IsAntichain (· ⊆ ·) ((𝒰ᶜˢ : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA B hB hne hAB
    rw [mem_coe, mem_compls] at hA hB
    exact h𝒰 hB hA (fun h ↦ hne (compl_injective h.symm)) (compl_subset_compl.mpr hAB)
  have h𝒮_card : ∀ S ∈ 𝒰ᶜˢ, S.card ≤ Fintype.card α - r := fun S hS ↦ by
    have hSc : Sᶜ ∈ 𝒰 := mem_compls.mp hS
    have hle : r ≤ Sᶜ.card := hcard Sᶜ hSc
    have hcomp : Sᶜ.card = Fintype.card α - S.card := card_compl S
    have hSu : S.card ≤ Fintype.card α := S.card_le_univ
    omega
  obtain ⟨𝒮', h𝒮'_sub, h𝒮'_cover, h𝒮'_le, h𝒮'_eq, h𝒮'_def⟩ :=
    h𝒮_anti.exists_subset_powersetCard_of_card_le (Nat.sub_le _ _) h𝒮_card
  refine ⟨𝒮'ᶜˢ, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    have hDc : Dᶜ ∈ 𝒮' := mem_compls.mp hD
    have hDccard : Dᶜ.card = Fintype.card α - r := mem_powersetCard_univ.mp (h𝒮'_sub hDc)
    have hcomp : Dᶜ.card = Fintype.card α - D.card := card_compl D
    have hDu : D.card ≤ Fintype.card α := D.card_le_univ
    exact mem_powersetCard_univ.mpr (by omega)
  · intro D hD
    obtain ⟨S, hS, hSDc⟩ := h𝒮'_cover Dᶜ (mem_compls.mp hD)
    refine ⟨Sᶜ, mem_compls.mp hS, ?_⟩
    simpa [compl_subset_compl] using compl_subset_compl.mpr hSDc
  · rw [card_compls]
    rwa [card_compls] at h𝒮'_le
  · intro hr_half
    rw [card_compls]
    have hsub : Fintype.card α - r ≤ Fintype.card α / 2 := by omega
    simpa [card_compls] using h𝒮'_eq hsub
  · rw [card_compls, ← Nat.choose_symm hr]
    simpa [card_compls] using h𝒮'_def

end MultiStepAntichainMatchings

section TwoAndThreeLayerLubell

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma two_layer_lower_card_mul_le {k : ℕ} (hk : 1 ≤ k) {𝒮 𝒯 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k) :
    (𝒮.card + 𝒯.card) * k ≤
      max ((Fintype.card α).choose (k - 1)) ((Fintype.card α).choose k) * k +
        ∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y := by
  let n := Fintype.card α
  rcases lt_or_ge n k with hnk | hkn
  · have h𝒯0 : 𝒯.card = 0 := by
      have hle := card_le_card h𝒯
      rw [card_powersetCard, card_univ, Nat.choose_eq_zero_of_lt hnk] at hle
      exact Nat.eq_zero_of_le_zero hle
    have h𝒮_le : 𝒮.card ≤ n.choose (k - 1) := by
      simpa [card_powersetCard, card_univ] using card_le_card h𝒮
    rw [h𝒯0, add_zero]
    exact (Nat.mul_le_mul_right k (h𝒮_le.trans (le_max_left _ _))).trans (Nat.le_add_right _ _)
  · let ℒ : Finset (Finset α) := (univ : Finset α).powersetCard k
    let 𝒯' : Finset (Finset α) := ℒ \ 𝒯
    have hℒ_card : ℒ.card = n.choose k := by rw [card_powersetCard, card_univ]
    have hsplit_card : 𝒯'.card + 𝒯.card = n.choose k := by
      rw [← hℒ_card, card_sdiff_add_card_eq_card h𝒯]
    have hdouble : 𝒮.card * (n - k + 1) =
        (∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y) + ∑ Y ∈ 𝒯', layerSubDeg 𝒮 Y := by
      have hsup : ∑ X ∈ 𝒮, layerSupDeg ℒ X = 𝒮.card * (n - k + 1) := by
        have hterm : ∀ X ∈ 𝒮, layerSupDeg ℒ X = n - k + 1 := fun X hX ↦ by
          have hXc : X.card = k - 1 := mem_powersetCard_univ.mp (h𝒮 hX)
          rw [layerSupDeg_powersetCard_univ k X (by omega), hXc]
          have h1 : k - (k - 1) = 1 := by omega
          have h2 : n - (k - 1) = n - k + 1 := by omega
          rw [h1, h2, Nat.choose_one_right]
        rw [sum_congr rfl hterm, sum_const, Nat.nsmul_eq_mul]
      rw [← hsup, sum_layerSupDeg_eq_sum_layerSubDeg, ← sum_sdiff h𝒯, add_comm]
    have h𝒯'_sum : ∑ Y ∈ 𝒯', layerSubDeg 𝒮 Y ≤ 𝒯'.card * k := by
      calc ∑ Y ∈ 𝒯', layerSubDeg 𝒮 Y
          ≤ ∑ _Y ∈ 𝒯', k := sum_le_sum fun Y hY ↦
            layerSubDeg_le_card_of_subset_powersetCard_pred hk h𝒮
              (mem_powersetCard_univ.mp (sdiff_subset hY))
        _ = 𝒯'.card * k := by rw [sum_const, Nat.nsmul_eq_mul]
    have hmain : 𝒮.card * (n - k + 1) + 𝒯.card * k ≤
        n.choose k * k + ∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y := by
      have h1 : 𝒮.card * (n - k + 1) ≤ (∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y) + 𝒯'.card * k :=
        hdouble ▸ Nat.add_le_add_left h𝒯'_sum _
      have h2 : 𝒯'.card * k + 𝒯.card * k = n.choose k * k := by
        rw [← Nat.add_mul, hsplit_card]
      omega
    rcases le_or_gt k (n - k + 1) with hkle | hkgt
    · have h1 : (𝒮.card + 𝒯.card) * k ≤ 𝒮.card * (n - k + 1) + 𝒯.card * k := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hkle) _
      exact h1.trans (hmain.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right k (le_max_right _ _)) _))
    · have h𝒮_le : 𝒮.card ≤ n.choose (k - 1) := by
        simpa [card_powersetCard, card_univ] using card_le_card h𝒮
      have habs : n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
        have hch := Nat.choose_succ_right_eq n (k - 1)
        have h1 : k - 1 + 1 = k := by omega
        have h2 : n - (k - 1) = n - k + 1 := by omega
        rwa [h1, h2] at hch
      have hgap : 𝒮.card * (k - (n - k + 1)) ≤ n.choose (k - 1) * (k - (n - k + 1)) :=
        Nat.mul_le_mul_right _ h𝒮_le
      have hstep1 : (𝒮.card + 𝒯.card) * k =
          𝒮.card * (n - k + 1) + 𝒯.card * k + 𝒮.card * (k - (n - k + 1)) := by
        have hmul : 𝒮.card * (n - k + 1) + 𝒮.card * (k - (n - k + 1)) = 𝒮.card * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hkgt.le]
        rw [Nat.add_mul]
        omega
      have hstep2 : n.choose k * k + n.choose (k - 1) * (k - (n - k + 1)) =
          n.choose (k - 1) * k := by
        rw [habs, ← Nat.mul_add, Nat.add_sub_of_le hkgt.le]
      have hcomb : (𝒮.card + 𝒯.card) * k ≤
          n.choose (k - 1) * k + ∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y := by
        omega
      exact hcomb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right k (le_max_left _ _)) _)

private lemma two_layer_upper_card_mul_succ_le {k : ℕ} {𝒯 𝒰 : Finset (Finset α)}
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1)) :
    (𝒰.card + 𝒯.card) * (k + 1) ≤
      max ((Fintype.card α).choose k) ((Fintype.card α).choose (k + 1)) * (k + 1) +
        ∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y := by
  let n := Fintype.card α
  rcases lt_or_ge n (k + 1) with hnk | hkn
  · have h𝒰0 : 𝒰.card = 0 := by
      have hle := card_le_card h𝒰
      rw [card_powersetCard, card_univ, Nat.choose_eq_zero_of_lt hnk] at hle
      exact Nat.eq_zero_of_le_zero hle
    have h𝒯_le : 𝒯.card ≤ n.choose k := by
      simpa [card_powersetCard, card_univ] using card_le_card h𝒯
    rw [h𝒰0, zero_add]
    exact (Nat.mul_le_mul_right (k + 1) (h𝒯_le.trans (le_max_left _ _))).trans
      (Nat.le_add_right _ _)
  · let ℒ : Finset (Finset α) := (univ : Finset α).powersetCard k
    let 𝒯' : Finset (Finset α) := ℒ \ 𝒯
    have hℒ_card : ℒ.card = n.choose k := by rw [card_powersetCard, card_univ]
    have hsplit_card : 𝒯'.card + 𝒯.card = n.choose k := by
      rw [← hℒ_card, card_sdiff_add_card_eq_card h𝒯]
    have hdouble : 𝒰.card * (k + 1) =
        (∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y) + ∑ Y ∈ 𝒯', layerSupDeg 𝒰 Y := by
      have hsub : ∑ U ∈ 𝒰, layerSubDeg ℒ U = 𝒰.card * (k + 1) := by
        have hterm : ∀ U ∈ 𝒰, layerSubDeg ℒ U = k + 1 := fun U hU ↦ by
          have hUc : U.card = k + 1 := mem_powersetCard_univ.mp (h𝒰 hU)
          rw [layerSubDeg_powersetCard_univ, hUc, Nat.choose_symm_add, Nat.choose_one_right]
        rw [sum_congr rfl hterm, sum_const, Nat.nsmul_eq_mul]
      rw [← hsub, sum_layerSubDeg_eq_sum_layerSupDeg, ← sum_sdiff h𝒯, add_comm]
    have h𝒯'_sum : ∑ Y ∈ 𝒯', layerSupDeg 𝒰 Y ≤ 𝒯'.card * (n - k) := by
      calc ∑ Y ∈ 𝒯', layerSupDeg 𝒰 Y
          ≤ ∑ _Y ∈ 𝒯', (n - k) := sum_le_sum fun Y hY ↦
            layerSupDeg_le_sub_of_subset_powersetCard_succ h𝒰
              (mem_powersetCard_univ.mp (sdiff_subset hY))
        _ = 𝒯'.card * (n - k) := by rw [sum_const, Nat.nsmul_eq_mul]
    have hmain : 𝒰.card * (k + 1) ≤ (∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y) + 𝒯'.card * (n - k) :=
      hdouble ▸ Nat.add_le_add_left h𝒯'_sum _
    rcases le_or_gt (k + 1) (n - k) with hle | hgt
    · have habs : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
        Nat.choose_succ_right_eq n k
      have h1 : (𝒰.card + 𝒯.card) * (k + 1) ≤ 𝒰.card * (k + 1) + 𝒯.card * (n - k) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      have h2 : 𝒯'.card * (n - k) + 𝒯.card * (n - k) = n.choose (k + 1) * (k + 1) := by
        rw [← Nat.add_mul, hsplit_card, ← habs]
      have hcomb : (𝒰.card + 𝒯.card) * (k + 1) ≤
          n.choose (k + 1) * (k + 1) + ∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y := by
        omega
      exact hcomb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
    · have h1 : 𝒯'.card * (n - k) ≤ 𝒯'.card * (k + 1) :=
        Nat.mul_le_mul_left _ hgt.le
      have h2 : 𝒯'.card * (k + 1) + 𝒯.card * (k + 1) = n.choose k * (k + 1) := by
        rw [← Nat.add_mul, hsplit_card]
      have hcomb : (𝒰.card + 𝒯.card) * (k + 1) ≤
          n.choose k * (k + 1) + ∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y := by
        rw [Nat.add_mul]
        omega
      exact hcomb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) _)

/-- Lower two-layer Lubell inequality: for $k \ge 1$, $\mathcal{S} \subseteq \binom{\alpha}{k - 1}$,
and $\mathcal{T} \subseteq \binom{\alpha}{k}$,
$|\mathcal{S}| + |\mathcal{T}| \le \max(\binom{|\alpha|}{k - 1}, \binom{|\alpha|}{k}) +
\frac{1}{k} \sum_{Y \in \mathcal{T}} d^-_{\mathcal{S}}(Y)$. -/
theorem two_layer_lower_card_le {k : ℕ} (hk : 1 ≤ k) {𝒮 𝒯 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k) :
    (𝒮.card : ℝ) + (𝒯.card : ℝ) ≤
      (max ((Fintype.card α).choose (k - 1)) ((Fintype.card α).choose k) : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, (layerSubDeg 𝒮 Y : ℝ) := by
  have hnat := two_layer_lower_card_mul_le hk h𝒮 h𝒯
  have hreal : ((𝒮.card : ℝ) + (𝒯.card : ℝ)) * (k : ℝ) ≤
      (max ((Fintype.card α).choose (k - 1)) ((Fintype.card α).choose k) : ℝ) * (k : ℝ) +
        ∑ Y ∈ 𝒯, (layerSubDeg 𝒮 Y : ℝ) := by
    have hcast : (((𝒮.card + 𝒯.card) * k : ℕ) : ℝ) ≤
        ((max ((Fintype.card α).choose (k - 1)) ((Fintype.card α).choose k) * k +
          ∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_max, Nat.cast_sum] using hcast
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv := (div_le_div_iff_of_pos_right hkpos).mpr hreal
  rw [mul_div_cancel_right₀ _ hkpos.ne', add_div, mul_div_cancel_right₀ _ hkpos.ne',
    ← one_div_mul_eq_div] at hdiv
  exact hdiv

/-- Upper two-layer Lubell inequality: for $k \ge 1$, $\mathcal{T} \subseteq \binom{\alpha}{k}$,
and $\mathcal{U} \subseteq \binom{\alpha}{k + 1}$,
$|\mathcal{U}| + |\mathcal{T}| \le \max(\binom{|\alpha|}{k}, \binom{|\alpha|}{k + 1}) +
\frac{1}{k} \sum_{Y \in \mathcal{T}} d^+_{\mathcal{U}}(Y)$. -/
theorem two_layer_upper_card_le {k : ℕ} (hk : 1 ≤ k) {𝒯 𝒰 : Finset (Finset α)}
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1)) :
    (𝒰.card : ℝ) + (𝒯.card : ℝ) ≤
      (max ((Fintype.card α).choose k) ((Fintype.card α).choose (k + 1)) : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, (layerSupDeg 𝒰 Y : ℝ) := by
  have hnat := two_layer_upper_card_mul_succ_le h𝒯 h𝒰
  have hreal : ((𝒰.card : ℝ) + (𝒯.card : ℝ)) * ((k : ℝ) + 1) ≤
      (max ((Fintype.card α).choose k) ((Fintype.card α).choose (k + 1)) : ℝ) * ((k : ℝ) + 1) +
        ∑ Y ∈ 𝒯, (layerSupDeg 𝒰 Y : ℝ) := by
    have hcast : (((𝒰.card + 𝒯.card) * (k + 1) : ℕ) : ℝ) ≤
        ((max ((Fintype.card α).choose k) ((Fintype.card α).choose (k + 1)) * (k + 1) +
          ∑ Y ∈ 𝒯, layerSupDeg 𝒰 Y : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_max, Nat.cast_sum] using hcast
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hdiv := (div_le_div_iff_of_pos_right hk1pos).mpr hreal
  rw [mul_div_cancel_right₀ _ hk1pos.ne', add_div, mul_div_cancel_right₀ _ hk1pos.ne',
    ← one_div_mul_eq_div] at hdiv
  have hsum_nonneg : (0 : ℝ) ≤ ∑ Y ∈ 𝒯, (layerSupDeg 𝒰 Y : ℝ) :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hinv_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hkpos (by linarith)
  exact hdiv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv_le hsum_nonneg))

private lemma three_layer_card_le_of_choose_le {k M : ℕ} (hk : 1 ≤ k)
    {𝒮 𝒯 𝒰 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1))
    (h₁ : (Fintype.card α).choose (k - 1) ≤ M) (h₂ : (Fintype.card α).choose k ≤ M)
    (h₃ : (Fintype.card α).choose (k + 1) ≤ M) :
    (𝒰.card : ℝ) + (𝒯.card : ℝ) + (𝒮.card : ℝ) ≤
      2 * (M : ℝ) - (𝒯.card : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, ((layerSubDeg 𝒮 Y : ℝ) + (layerSupDeg 𝒰 Y : ℝ)) := by
  have hlow := two_layer_lower_card_le hk h𝒮 h𝒯
  have hup := two_layer_upper_card_le hk h𝒯 h𝒰
  have hmax₁ : (max ((Fintype.card α).choose (k - 1)) ((Fintype.card α).choose k) : ℝ) ≤ (M : ℝ) :=
    max_le (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂)
  have hmax₂ : (max ((Fintype.card α).choose k) ((Fintype.card α).choose (k + 1)) : ℝ) ≤ (M : ℝ) :=
    max_le (Nat.cast_le.mpr h₂) (Nat.cast_le.mpr h₃)
  rw [sum_add_distrib, mul_add]
  linarith

/-- Consecutive three-layer Lubell inequality with the central binomial coefficient: for $k \ge 1$
and three consecutive uniform layers $\mathcal{S} \subseteq \binom{\alpha}{k - 1}$,
$\mathcal{T} \subseteq \binom{\alpha}{k}$, $\mathcal{U} \subseteq \binom{\alpha}{k + 1}$,
$|\mathcal{U}| + |\mathcal{T}| + |\mathcal{S}| \le
2 \binom{|\alpha|}{\lfloor |\alpha|/2 \rfloor} - |\mathcal{T}| +
\frac{1}{k} \sum_{Y \in \mathcal{T}} (d^-_{\mathcal{S}}(Y) + d^+_{\mathcal{U}}(Y))$. -/
theorem three_layer_card_le_two_mul_choose_half {k : ℕ} (hk : 1 ≤ k)
    {𝒮 𝒯 𝒰 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1)) :
    (𝒰.card : ℝ) + (𝒯.card : ℝ) + (𝒮.card : ℝ) ≤
      2 * ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) - (𝒯.card : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, ((layerSubDeg 𝒮 Y : ℝ) + (layerSupDeg 𝒰 Y : ℝ)) :=
  three_layer_card_le_of_choose_le hk h𝒮 h𝒯 h𝒰
    (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)

/-- Upper-regime consecutive three-layer Lubell inequality: when
$\lfloor |\alpha|/2 \rfloor \le k - 1$, all three binomial coefficients are bounded by
$\binom{|\alpha|}{k - 1}$, giving
$|\mathcal{U}| + |\mathcal{T}| + |\mathcal{S}| \le 2 \binom{|\alpha|}{k - 1} - |\mathcal{T}| +
\frac{1}{k} \sum_{Y \in \mathcal{T}} (d^-_{\mathcal{S}}(Y) + d^+_{\mathcal{U}}(Y))$. -/
theorem three_layer_card_le_two_mul_choose_sub_one_of_half_le {k : ℕ} (hk : 1 ≤ k)
    (hk_half : Fintype.card α / 2 ≤ k - 1) {𝒮 𝒯 𝒰 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1)) :
    (𝒰.card : ℝ) + (𝒯.card : ℝ) + (𝒮.card : ℝ) ≤
      2 * ((Fintype.card α).choose (k - 1) : ℝ) - (𝒯.card : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, ((layerSubDeg 𝒮 Y : ℝ) + (layerSupDeg 𝒰 Y : ℝ)) := by
  have hk_eq : k - 1 + 1 = k := by omega
  have h₂ : (Fintype.card α).choose k ≤ (Fintype.card α).choose (k - 1) := by
    rw [← hk_eq]
    exact choose_succ_le_choose_of_half_le hk_half
  have h₃ : (Fintype.card α).choose (k + 1) ≤ (Fintype.card α).choose (k - 1) :=
    (choose_succ_le_choose_of_half_le (by omega)).trans h₂
  exact three_layer_card_le_of_choose_le hk h𝒮 h𝒯 h𝒰 le_rfl h₂ h₃

/-- Lower-regime consecutive three-layer Lubell inequality: when
$k + 1 \le \lfloor |\alpha|/2 \rfloor$, all three binomial coefficients are bounded by
$\binom{|\alpha|}{k + 1}$, giving
$|\mathcal{U}| + |\mathcal{T}| + |\mathcal{S}| \le 2 \binom{|\alpha|}{k + 1} - |\mathcal{T}| +
\frac{1}{k} \sum_{Y \in \mathcal{T}} (d^-_{\mathcal{S}}(Y) + d^+_{\mathcal{U}}(Y))$. -/
theorem three_layer_card_le_two_mul_choose_add_one_of_le_half {k : ℕ} (hk : 1 ≤ k)
    (hk_half : k + 1 ≤ Fintype.card α / 2) {𝒮 𝒯 𝒰 : Finset (Finset α)}
    (h𝒮 : 𝒮 ⊆ (univ : Finset α).powersetCard (k - 1))
    (h𝒯 : 𝒯 ⊆ (univ : Finset α).powersetCard k)
    (h𝒰 : 𝒰 ⊆ (univ : Finset α).powersetCard (k + 1)) :
    (𝒰.card : ℝ) + (𝒯.card : ℝ) + (𝒮.card : ℝ) ≤
      2 * ((Fintype.card α).choose (k + 1) : ℝ) - (𝒯.card : ℝ) +
        (1 / (k : ℝ)) * ∑ Y ∈ 𝒯, ((layerSubDeg 𝒮 Y : ℝ) + (layerSupDeg 𝒰 Y : ℝ)) := by
  have hk_eq : k - 1 + 1 = k := by omega
  have h₂ : (Fintype.card α).choose k ≤ (Fintype.card α).choose (k + 1) :=
    choose_le_choose_succ_of_succ_le_half hk_half
  have h₁ : (Fintype.card α).choose (k - 1) ≤ (Fintype.card α).choose (k + 1) := by
    have h1' : (Fintype.card α).choose (k - 1) ≤ (Fintype.card α).choose k := by
      have h := choose_le_choose_succ_of_succ_le_half (n := Fintype.card α) (r := k - 1) (by omega)
      rwa [hk_eq] at h
    exact h1'.trans h₂
  exact three_layer_card_le_of_choose_le hk h𝒮 h𝒯 h𝒰 h₁ h₂ le_rfl

end TwoAndThreeLayerLubell

section Witnesses

/-- Non-vacuity witness for layer incidence degrees and bipartite double counting on `Fin 3`:
between `𝒮 = {{0}, {1}}` and `𝒯 = {{0, 1}, {1, 2}}`, the downward degree of `{0, 1}` is `2`,
the upward degree of `{1}` is `2`, and both bipartite sums equal `3`. -/
theorem exists_layerSubDeg_and_layerSupDeg_witness_fin_three :
    ∃ (𝒮 𝒯 : Finset (Finset (Fin 3))),
      𝒮.Nonempty ∧ 𝒯.Nonempty ∧
      layerSubDeg 𝒮 {0, 1} = 2 ∧
      layerSupDeg 𝒯 {1} = 2 ∧
      ∑ X ∈ 𝒮, layerSupDeg 𝒯 X = 3 ∧
      ∑ Y ∈ 𝒯, layerSubDeg 𝒮 Y = 3 := by
  refine ⟨{{(0 : Fin 3)}, {1}}, {{(0 : Fin 3), 1}, {1, 2}}, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Non-vacuity witness for `IsAntichain.exists_subset_powersetCard_of_card_le` on `Fin 4`:
the mixed-size antichain `𝒮 = {{0}, {1, 2}, {1, 3}, {2, 3}}` (with cardinalities `1` and `2`)
admits an exact-size upward shadow matching `𝒮' ⊆ powersetCard 2 univ` of cardinality `4`. -/
theorem exists_antichain_shadow_matching_witness_fin_four :
    ∃ (𝒮 𝒮' : Finset (Finset (Fin 4))),
      IsAntichain (· ⊆ ·) (𝒮 : Set (Finset (Fin 4))) ∧
      𝒮' ⊆ (univ : Finset (Fin 4)).powersetCard 2 ∧
      (∀ A ∈ 𝒮', ∃ S ∈ 𝒮, S ⊆ A) ∧
      𝒮'.card = 𝒮.card ∧
      𝒮.card = 4 := by
  let 𝒮 : Finset (Finset (Fin 4)) := {{0}, {1, 2}, {1, 3}, {2, 3}}
  have h𝒮 : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset (Fin 4))) := by
    intro A hA B hB hne
    change ¬ A ⊆ B
    rw [mem_coe] at hA hB
    revert A B hA hB hne
    decide
  have hcard : ∀ S ∈ 𝒮, S.card ≤ 2 := by decide
  obtain ⟨𝒮', hsub, hcov, _, heq, _⟩ :=
    h𝒮.exists_subset_powersetCard_of_card_le (r := 2) (by decide) hcard
  exact ⟨𝒮, 𝒮', h𝒮, hsub, hcov, heq (by decide), by decide⟩

/-- Non-vacuity witness for `Finset.three_layer_card_le_two_mul_choose_half` on `Fin 4` at `k = 2`:
nonempty uniform families in layers `1`, `2`, and `3` satisfy all hypotheses and yield the
consecutive three-layer Lubell inequality. -/
theorem exists_three_layer_lubell_witness_fin_four :
    ∃ (𝒮 𝒯 𝒰 : Finset (Finset (Fin 4))),
      𝒮.Nonempty ∧ 𝒯.Nonempty ∧ 𝒰.Nonempty ∧
      𝒮 ⊆ (univ : Finset (Fin 4)).powersetCard 1 ∧
      𝒯 ⊆ (univ : Finset (Fin 4)).powersetCard 2 ∧
      𝒰 ⊆ (univ : Finset (Fin 4)).powersetCard 3 ∧
      (𝒰.card : ℝ) + (𝒯.card : ℝ) + (𝒮.card : ℝ) ≤
        2 * ((Fintype.card (Fin 4)).choose (Fintype.card (Fin 4) / 2) : ℝ) - (𝒯.card : ℝ) +
          (1 / (2 : ℝ)) * ∑ Y ∈ 𝒯, ((layerSubDeg 𝒮 Y : ℝ) + (layerSupDeg 𝒰 Y : ℝ)) := by
  let 𝒮 : Finset (Finset (Fin 4)) := {{0}, {1}}
  let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}
  let 𝒰 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {1, 2, 3}}
  have h𝒮 : 𝒮 ⊆ (univ : Finset (Fin 4)).powersetCard 1 := by decide
  have h𝒯 : 𝒯 ⊆ (univ : Finset (Fin 4)).powersetCard 2 := by decide
  have h𝒰 : 𝒰 ⊆ (univ : Finset (Fin 4)).powersetCard 3 := by decide
  refine ⟨𝒮, 𝒯, 𝒰, by decide, by decide, by decide, h𝒮, h𝒯, h𝒰, ?_⟩
  simpa using three_layer_card_le_two_mul_choose_half (k := 2) (by omega) h𝒮 h𝒯 h𝒰

end Witnesses

end Finset
