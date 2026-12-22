module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Lattice.Nat

/-!
# Covering Designs and the Erdős–Spencer Probabilistic Bound

This module develops finite covering designs, covering numbers $C(V, t, \ell)$, the elementary
double-counting lower bound, and the Erdős–Spencer probabilistic upper bound on finite regular
hypergraphs:

1. **Covering designs and covering numbers**: `Finset.IsCoveringDesign` and `Finset.coveringNumber`
   over an arbitrary finite ground set `V : Finset α`, existence of a minimal covering design for
   `ℓ ≤ t ≤ V.card`, embedding transfer, and the volume lower bound
   $\binom{\lvert V\rvert}{\ell} / \binom{t}{\ell} \le C(V, t, \ell)$.
2. **Bernoulli subset weights and the Erdős–Spencer covering bound**:
   `Finset.bernoulliSubsetWeight`, the general hypergraph probabilistic covering bound
   `Finset.exists_covering_subset_card_le`, and the classical upper bound
   $C(V, t, \ell) \le \bigl(1 + \ln \binom{t}{\ell}\bigr)
   \binom{\lvert V\rvert}{\ell} / \binom{t}{\ell}$.
3. **Concrete and boundary witnesses**: exact values $C(V, \lvert V\rvert, \ell) = 1$ and
   $C(\{0, 1, 2\}, 2, 1) = 2$.

## Main declarations

- `Finset.IsCoveringDesign`, `Finset.isCoveringDesign_def`, `Finset.isCoveringDesign_iff`,
  `Finset.isCoveringDesign_powersetCard`, `Finset.isCoveringDesign_map`
- `Finset.coveringNumber`, `Finset.coveringNumber_def`,
  `Finset.coveringNumber_le_of_isCoveringDesign`,
  `Finset.exists_isCoveringDesign_card_eq_coveringNumber`, `Finset.coveringNumber_le_choose`,
  `Finset.coveringNumber_map_le`
- `Finset.choose_le_coveringNumber_mul_choose`, `Finset.choose_div_choose_le_coveringNumber`
- `Finset.bernoulliSubsetWeight`, `Finset.bernoulliSubsetWeight_def`,
  `Finset.bernoulliSubsetWeight_nonneg`, `Finset.sum_powerset_bernoulliSubsetWeight`,
  `Finset.sum_powerset_filter_disjoint_bernoulliSubsetWeight`,
  `Finset.sum_powerset_bernoulliSubsetWeight_mul_card`
- `Finset.exists_covering_subset_card_le`, `Finset.coveringNumber_le`
- `Finset.coveringNumber_self_eq_one`, `Finset.coveringNumber_fin_three_two_one`

## References

* Ching-Fang Li, Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized
  Linear Computations*, arXiv:2508.00183 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Covering designs, covering numbers, and volume lower bound -/

section CoveringDesignDefs

variable {α β : Type*}

/-- A `(V, t, ℓ)`-covering design on a finite ground set `V : Finset α` is a family
`F ⊆ V.powersetCard t` of `t`-element subsets of `V` such that every `ℓ`-element subset
`S ⊆ V` is contained in at least one `T ∈ F`. -/
def IsCoveringDesign (V : Finset α) (t ℓ : ℕ) (F : Finset (Finset α)) : Prop :=
  F ⊆ V.powersetCard t ∧ ∀ S ∈ V.powersetCard ℓ, ∃ T ∈ F, S ⊆ T

/-- Definitional expansion of `Finset.IsCoveringDesign`. -/
theorem isCoveringDesign_def (V : Finset α) (t ℓ : ℕ) (F : Finset (Finset α)) :
    IsCoveringDesign V t ℓ F ↔
      F ⊆ V.powersetCard t ∧ ∀ S ∈ V.powersetCard ℓ, ∃ T ∈ F, S ⊆ T :=
  Iff.rfl

/-- Characterization of `Finset.IsCoveringDesign` in terms of uniform block cardinalities. -/
@[simp, grind =]
theorem isCoveringDesign_iff (V : Finset α) (t ℓ : ℕ) (F : Finset (Finset α)) :
    IsCoveringDesign V t ℓ F ↔
      (∀ T ∈ F, T ⊆ V ∧ T.card = t) ∧
        ∀ S ⊆ V, S.card = ℓ → ∃ T ∈ F, S ⊆ T := by
  simp [isCoveringDesign_def, subset_iff, mem_powersetCard]

/-- When `ℓ ≤ t ≤ V.card`, the full family `V.powersetCard t` is a `(V, t, ℓ)`-covering
design. -/
theorem isCoveringDesign_powersetCard {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    IsCoveringDesign V t ℓ (V.powersetCard t) := by
  classical
  refine ⟨Subset.rfl, fun S hS ↦ ?_⟩
  rw [mem_powersetCard] at hS
  have hdiff : t - ℓ ≤ (V \ S).card := by
    rw [card_sdiff_of_subset hS.1, hS.2]
    exact Nat.sub_le_sub_right htV ℓ
  obtain ⟨U, hUVS, hUcard⟩ := exists_subset_card_eq hdiff
  have hdisj : Disjoint S U := disjoint_sdiff_self_right.mono_right hUVS
  refine ⟨S ∪ U, mem_powersetCard.mpr ⟨union_subset hS.1 (hUVS.trans sdiff_subset), ?_⟩,
    subset_union_left⟩
  rw [card_union_of_disjoint hdisj, hS.2, hUcard]
  exact Nat.add_sub_of_le hℓt

/-- Pushing a covering design forward along an embedding `f : α ↪ β` yields a covering design on
`V.map f`. -/
theorem isCoveringDesign_map (f : α ↪ β) {V : Finset α} {t ℓ : ℕ} {F : Finset (Finset α)}
    (hF : IsCoveringDesign V t ℓ F) :
    IsCoveringDesign (V.map f) t ℓ (F.map (Finset.mapEmbedding f).toEmbedding) := by
  rw [isCoveringDesign_iff] at hF ⊢
  refine ⟨?_, ?_⟩
  · intro T' hT'
    rcases mem_map.mp hT' with ⟨T, hTF, rfl⟩
    have hT := hF.1 T hTF
    exact ⟨map_subset_map.mpr hT.1, by simpa using hT.2⟩
  · intro S' hS'V hS'card
    obtain ⟨S, hSV, rfl⟩ : ∃ S ⊆ V, S.map f = S' := by
      refine ⟨S'.preimage f f.injective.injOn, ?_, ?_⟩
      · intro a ha
        have hfa : f a ∈ V.map f := hS'V (mem_preimage.mp ha)
        rcases mem_map.mp hfa with ⟨a', ha', haeq⟩
        exact f.injective haeq ▸ ha'
      · ext b
        simp only [mem_map, mem_preimage]
        refine ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ ha, fun hb ↦ ?_⟩
        rcases mem_map.mp (hS'V hb) with ⟨a, _, haeq⟩
        exact ⟨a, haeq ▸ hb, haeq⟩
    have hScard : S.card = ℓ := by simpa using hS'card
    obtain ⟨T, hTF, hST⟩ := hF.2 S hSV hScard
    exact ⟨T.map f, mem_map.mpr ⟨T, hTF, rfl⟩, map_subset_map.mpr hST⟩

/-- The covering number `coveringNumber V t ℓ` ($C(V, t, \ell)$) is the minimum cardinality of a
`(V, t, ℓ)`-covering design (and `0` if none exists). -/
noncomputable def coveringNumber (V : Finset α) (t ℓ : ℕ) : ℕ :=
  sInf { c : ℕ | ∃ F : Finset (Finset α), IsCoveringDesign V t ℓ F ∧ F.card = c }

/-- Definitional expansion of `Finset.coveringNumber`. -/
theorem coveringNumber_def (V : Finset α) (t ℓ : ℕ) :
    coveringNumber V t ℓ =
      sInf { c : ℕ | ∃ F : Finset (Finset α), IsCoveringDesign V t ℓ F ∧ F.card = c } := by rfl

/-- The covering number is bounded above by the cardinality of any `(V, t, ℓ)`-covering design. -/
theorem coveringNumber_le_of_isCoveringDesign {V : Finset α} {t ℓ : ℕ}
    {F : Finset (Finset α)} (hF : IsCoveringDesign V t ℓ F) :
    coveringNumber V t ℓ ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- When `ℓ ≤ t ≤ V.card`, there exists a `(V, t, ℓ)`-covering design achieving
`F.card = coveringNumber V t ℓ`. -/
theorem exists_isCoveringDesign_card_eq_coveringNumber {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    ∃ F : Finset (Finset α), IsCoveringDesign V t ℓ F ∧ F.card = coveringNumber V t ℓ := by
  have hne :
      { c : ℕ | ∃ F : Finset (Finset α), IsCoveringDesign V t ℓ F ∧ F.card = c }.Nonempty :=
    ⟨(V.powersetCard t).card, V.powersetCard t, isCoveringDesign_powersetCard hℓt htV, rfl⟩
  exact Nat.sInf_mem hne

/-- Trivial upper bound `coveringNumber V t ℓ ≤ V.card.choose t` when `ℓ ≤ t ≤ V.card`. -/
theorem coveringNumber_le_choose {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    coveringNumber V t ℓ ≤ V.card.choose t := by
  have h := coveringNumber_le_of_isCoveringDesign (isCoveringDesign_powersetCard hℓt htV)
  simpa [card_powersetCard] using h

/-- Pushing a ground set forward along an embedding `f : α ↪ β` does not increase the covering
number. -/
theorem coveringNumber_map_le (f : α ↪ β) (V : Finset α) (t ℓ : ℕ) :
    coveringNumber (V.map f) t ℓ ≤ coveringNumber V t ℓ := by
  classical
  by_cases hne :
      { c : ℕ | ∃ F : Finset (Finset α), IsCoveringDesign V t ℓ F ∧ F.card = c }.Nonempty
  · obtain ⟨F, hF, hFcard⟩ := Nat.sInf_mem hne
    calc coveringNumber (V.map f) t ℓ
        ≤ (F.map (Finset.mapEmbedding f).toEmbedding).card :=
          coveringNumber_le_of_isCoveringDesign (isCoveringDesign_map f hF)
      _ = F.card := card_map _
      _ = coveringNumber V t ℓ := hFcard
  · have hne' :
        ¬ { c : ℕ |
            ∃ F' : Finset (Finset β),
              IsCoveringDesign (V.map f) t ℓ F' ∧ F'.card = c }.Nonempty := by
      rintro ⟨c, F', hF', rfl⟩
      let pullback (T' : Finset β) : Finset α := T'.preimage f f.injective.injOn
      let F : Finset (Finset α) := F'.image pullback
      have hF : IsCoveringDesign V t ℓ F := by
        rw [isCoveringDesign_iff] at hF' ⊢
        refine ⟨?_, ?_⟩
        · intro T hTF
          rcases mem_image.mp hTF with ⟨T', hT'F', rfl⟩
          have hT' := hF'.1 T' hT'F'
          have hTsub : pullback T' ⊆ V := fun a ha ↦ by
            rcases mem_map.mp (hT'.1 (mem_preimage.mp ha)) with ⟨a', ha', haeq⟩
            exact f.injective haeq ▸ ha'
          have hmap : (pullback T').map f = T' := by
            ext b
            simp only [mem_map, pullback, mem_preimage]
            refine ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ ha, fun hb ↦ ?_⟩
            rcases mem_map.mp (hT'.1 hb) with ⟨a, _, haeq⟩
            exact ⟨a, haeq ▸ hb, haeq⟩
          have hTcard : (pullback T').card = t := by
            rw [← card_map f (s := pullback T'), hmap]
            exact hT'.2
          exact ⟨hTsub, hTcard⟩
        · intro S hSV hScard
          have hS'V : S.map f ⊆ V.map f := map_subset_map.mpr hSV
          have hS'card : (S.map f).card = ℓ := by simpa using hScard
          obtain ⟨T', hT'F', hST'⟩ := hF'.2 (S.map f) hS'V hS'card
          refine ⟨pullback T', mem_image_of_mem _ hT'F', fun a ha ↦ ?_⟩
          exact mem_preimage.mpr (hST' (mem_map_of_mem f ha))
      exact hne ⟨F.card, F, hF, rfl⟩
    have h0 : coveringNumber (V.map f) t ℓ = 0 := by
      rw [coveringNumber_def, Set.not_nonempty_iff_eq_empty.mp hne', Nat.sInf_empty]
    omega

/-- Double-counting volume lower bound: for `ℓ ≤ t ≤ V.card`,
`V.card.choose ℓ ≤ coveringNumber V t ℓ * t.choose ℓ`. -/
theorem choose_le_coveringNumber_mul_choose {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    V.card.choose ℓ ≤ coveringNumber V t ℓ * t.choose ℓ := by
  classical
  obtain ⟨F, hF, hFcard⟩ := exists_isCoveringDesign_card_eq_coveringNumber hℓt htV
  have hsub : V.powersetCard ℓ ⊆ F.biUnion fun T ↦ T.powersetCard ℓ := by
    intro S hS
    obtain ⟨T, hTF, hST⟩ := hF.2 S hS
    exact mem_biUnion.mpr ⟨T, hTF, mem_powersetCard.mpr ⟨hST, (mem_powersetCard.mp hS).2⟩⟩
  calc V.card.choose ℓ
      = (V.powersetCard ℓ).card := (card_powersetCard ℓ V).symm
    _ ≤ (F.biUnion fun T ↦ T.powersetCard ℓ).card := card_le_card hsub
    _ ≤ ∑ T ∈ F, (T.powersetCard ℓ).card := card_biUnion_le
    _ = ∑ _T ∈ F, t.choose ℓ := by
        refine sum_congr rfl fun T hTF ↦ ?_
        rw [card_powersetCard, (mem_powersetCard.mp (hF.1 hTF)).2]
    _ = coveringNumber V t ℓ * t.choose ℓ := by
        rw [sum_const, smul_eq_mul, hFcard]

/-- Real-valued double-counting lower bound: for `ℓ ≤ t ≤ V.card`,
`(V.card.choose ℓ : ℝ) / (t.choose ℓ : ℝ) ≤ (coveringNumber V t ℓ : ℝ)`. -/
theorem choose_div_choose_le_coveringNumber {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    (V.card.choose ℓ : ℝ) / (t.choose ℓ : ℝ) ≤ (coveringNumber V t ℓ : ℝ) := by
  have htl_pos : (0 : ℝ) < (t.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓt
  rw [div_le_iff₀ htl_pos]
  exact_mod_cast choose_le_coveringNumber_mul_choose hℓt htV

end CoveringDesignDefs

/-! ### 2. Bernoulli subset weights and the Erdős–Spencer probabilistic bound -/

section ErdosSpencer

/-- Independent Bernoulli product weight
$w_p(F) = p^{\lvert F\rvert} (1 - p)^{\lvert B\rvert - \lvert F\rvert}$ on subfamilies
$F \subseteq B$. -/
def bernoulliSubsetWeight {β : Type*} (B : Finset β) (p : ℝ) (F : Finset β) : ℝ :=
  p ^ F.card * (1 - p) ^ (B.card - F.card)

/-- Definitional expansion of `Finset.bernoulliSubsetWeight`. -/
theorem bernoulliSubsetWeight_def {β : Type*} (B : Finset β) (p : ℝ) (F : Finset β) :
    bernoulliSubsetWeight B p F = p ^ F.card * (1 - p) ^ (B.card - F.card) := by rfl

/-- For `0 ≤ p ≤ 1`, every Bernoulli subset weight is nonnegative. -/
theorem bernoulliSubsetWeight_nonneg {β : Type*} {B : Finset β} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset β) :
    0 ≤ bernoulliSubsetWeight B p F := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [bernoulliSubsetWeight_def]
  positivity

/-- The Bernoulli subset weights on `B.powerset` sum to `1`. -/
theorem sum_powerset_bernoulliSubsetWeight {β : Type*} (B : Finset β) (p : ℝ) :
    ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F = 1 := by
  calc ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F
      = (p + (1 - p)) ^ B.card := Finset.sum_pow_mul_eq_add_pow p (1 - p) B
    _ = 1 := by simp

/-- For any subset `D ⊆ B`, the total Bernoulli weight of subsets `F ⊆ B` disjoint from `D`
equals `(1 - p) ^ D.card`. -/
theorem sum_powerset_filter_disjoint_bernoulliSubsetWeight {β : Type*} [DecidableEq β]
    {B D : Finset β} (hDB : D ⊆ B) (p : ℝ) :
    ∑ F ∈ B.powerset with Disjoint F D, bernoulliSubsetWeight B p F = (1 - p) ^ D.card := by
  have hfilter : (B.powerset.filter fun F ↦ Disjoint F D) = (B \ D).powerset := by
    ext F
    simp only [mem_filter, mem_powerset, subset_sdiff]
  rw [hfilter]
  have hcardD : (B \ D).card = B.card - D.card := card_sdiff_of_subset hDB
  have hDBcard : D.card ≤ B.card := card_le_card hDB
  have hcongr : ∀ F ∈ (B \ D).powerset,
      bernoulliSubsetWeight B p F =
        bernoulliSubsetWeight (B \ D) p F * (1 - p) ^ D.card := fun F hF ↦ by
    have hFle : F.card ≤ (B \ D).card := card_le_card (mem_powerset.mp hF)
    have hsub : B.card - F.card = ((B \ D).card - F.card) + D.card := by omega
    simp only [bernoulliSubsetWeight_def, hsub, pow_add, mul_assoc]
  rw [sum_congr rfl hcongr, ← sum_mul, sum_powerset_bernoulliSubsetWeight (B \ D) p, one_mul]

private lemma sum_powerset_filter_mem_bernoulliSubsetWeight {β : Type*} [DecidableEq β]
    {B : Finset β} {b : β} (hb : b ∈ B) (p : ℝ) :
    ∑ F ∈ B.powerset with b ∈ F, bernoulliSubsetWeight B p F = p := by
  have hpart := sum_filter_add_sum_filter_not B.powerset (fun F ↦ b ∈ F)
    (bernoulliSubsetWeight B p)
  have hnot : (B.powerset.filter fun F ↦ b ∉ F) = B.powerset.filter fun F ↦ Disjoint F {b} := by
    ext F
    simp
  rw [hnot, sum_powerset_filter_disjoint_bernoulliSubsetWeight (singleton_subset_iff.mpr hb) p,
    card_singleton, pow_one, sum_powerset_bernoulliSubsetWeight B p] at hpart
  linarith

/-- Expected cardinality identity $\sum_{F \subseteq B} w_p(F)\lvert F\rvert = \lvert B\rvert p$. -/
theorem sum_powerset_bernoulliSubsetWeight_mul_card {β : Type*} (B : Finset β) (p : ℝ) :
    ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * (F.card : ℝ) = (B.card : ℝ) * p := by
  classical
  have hcard : ∀ F ∈ B.powerset,
      bernoulliSubsetWeight B p F * (F.card : ℝ) =
        ∑ b ∈ B, if b ∈ F then bernoulliSubsetWeight B p F else 0 := fun F hF ↦ by
    have hsum : (F.card : ℝ) = ∑ b ∈ B, if b ∈ F then (1 : ℝ) else 0 := by
      exact_mod_cast card_eq_sum_ite (mem_powerset.mp hF)
    rw [hsum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [sum_congr rfl hcard, sum_comm]
  have dinner : ∀ b ∈ B,
      (∑ F ∈ B.powerset, if b ∈ F then bernoulliSubsetWeight B p F else 0) = p := fun b hb ↦ by
    rw [← sum_filter]
    exact sum_powerset_filter_mem_bernoulliSubsetWeight hb p
  rw [sum_congr rfl dinner, sum_const, nsmul_eq_mul]

private lemma exists_subset_covering_card_le_bernoulli_expectation {α β : Type*}
    (U : Finset α) (B : Finset β) (cov : α → β → Prop) [∀ a b, Decidable (cov a b)]
    {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ S ∈ U, (B.filter (cov S)).card = d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ F ⊆ B, (∀ S ∈ U, ∃ T ∈ F, cov S T) ∧
      (F.card : ℝ) ≤ (B.card : ℝ) * p + (U.card : ℝ) * (1 - p) ^ d := by
  classical
  have hex_v : ∀ S : α, S ∈ U → ∃ T ∈ B, cov S T := fun S hS ↦ by
    have hpos : 0 < (B.filter (cov S)).card := by rw [hreg S hS]; omega
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    exact ⟨T, (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
  let uncovered (F : Finset β) : Finset α :=
    U.filter fun S ↦ ∀ T ∈ F, ¬cov S T
  let extra (F : Finset β) : Finset β :=
    (uncovered F).attach.image fun S ↦
      (hex_v S.val (mem_filter.mp S.property).1).choose
  let repaired (F : Finset β) : Finset β := F ∪ extra F
  have hrepaired_sub : ∀ F ∈ B.powerset, repaired F ⊆ B := fun F hF ↦ by
    refine union_subset (mem_powerset.mp hF) fun T hT ↦ ?_
    rcases mem_image.mp hT with ⟨S, _, rfl⟩
    exact (hex_v S.val (mem_filter.mp S.property).1).choose_spec.1
  have hrepaired_cov : ∀ F ∈ B.powerset, ∀ S ∈ U, ∃ T ∈ repaired F, cov S T := fun F _ S hS ↦ by
    by_cases hcov : ∃ T ∈ F, cov S T
    · rcases hcov with ⟨T, hTF, hST⟩
      exact ⟨T, mem_union_left _ hTF, hST⟩
    · push Not at hcov
      have hSunc : S ∈ uncovered F := mem_filter.mpr ⟨hS, hcov⟩
      refine ⟨(hex_v S hS).choose,
        mem_union_right _ (mem_image.mpr ⟨⟨S, hSunc⟩, mem_attach _ _, rfl⟩),
        (hex_v S hS).choose_spec.2⟩
  have hrepaired_card : ∀ F : Finset β,
      ((repaired F).card : ℝ) ≤ (F.card : ℝ) + ((uncovered F).card : ℝ) := fun F ↦ by
    have h1 : (repaired F).card ≤ F.card + (extra F).card := card_union_le F (extra F)
    have h2 : (extra F).card ≤ (uncovered F).attach.card := card_image_le
    rw [card_attach] at h2
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 F.card)
  have hsum_uncovered :
      ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * ((uncovered F).card : ℝ) =
        (U.card : ℝ) * (1 - p) ^ d := by
    have hcardU : ∀ F ∈ B.powerset,
        bernoulliSubsetWeight B p F * ((uncovered F).card : ℝ) =
          ∑ S ∈ U, if S ∈ uncovered F then bernoulliSubsetWeight B p F else 0 := fun F _ ↦ by
      have hsum : ((uncovered F).card : ℝ) =
          ∑ S ∈ U, if S ∈ uncovered F then (1 : ℝ) else 0 := by
        exact_mod_cast card_eq_sum_ite (filter_subset _ U)
      rw [hsum, mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> ring
    rw [sum_congr rfl hcardU, sum_comm]
    have hinner : ∀ S ∈ U,
        (∑ F ∈ B.powerset, if S ∈ uncovered F then bernoulliSubsetWeight B p F else 0) =
          (1 - p) ^ d := fun S hS ↦ by
      rw [← sum_filter]
      have hfilt : (B.powerset.filter fun F ↦ S ∈ uncovered F) =
          B.powerset.filter fun F ↦ Disjoint F (B.filter (cov S)) := by
        ext F
        simp only [uncovered, mem_filter, mem_powerset, hS, true_and, disjoint_left]
        exact ⟨fun ⟨hFB, hall⟩ ↦ ⟨hFB, fun T hTF ⟨_, hcov⟩ ↦ hall T hTF hcov⟩,
          fun ⟨hFB, hdisj⟩ ↦ ⟨hFB, fun T hTF hcov ↦ hdisj hTF ⟨hFB hTF, hcov⟩⟩⟩
      rw [hfilt, sum_powerset_filter_disjoint_bernoulliSubsetWeight (filter_subset _ B) p,
        hreg S hS]
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  obtain ⟨F₀, hF₀mem, hF₀min⟩ :=
    exists_min_image B.powerset (fun F ↦ ((repaired F).card : ℝ)) ⟨∅, empty_mem_powerset B⟩
  refine ⟨repaired F₀, hrepaired_sub F₀ hF₀mem, hrepaired_cov F₀ hF₀mem, ?_⟩
  calc ((repaired F₀).card : ℝ)
      = (∑ F ∈ B.powerset, bernoulliSubsetWeight B p F) * ((repaired F₀).card : ℝ) := by
        rw [sum_powerset_bernoulliSubsetWeight B p, one_mul]
    _ = ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * ((repaired F₀).card : ℝ) :=
        sum_mul _ _ _
    _ ≤ ∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * ((repaired F).card : ℝ) := by
        refine sum_le_sum fun F hF ↦ ?_
        exact mul_le_mul_of_nonneg_left (hF₀min F hF) (bernoulliSubsetWeight_nonneg hp0 hp1 F)
    _ ≤ ∑ F ∈ B.powerset,
          bernoulliSubsetWeight B p F * ((F.card : ℝ) + ((uncovered F).card : ℝ)) := by
        refine sum_le_sum fun F _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hrepaired_card F) (bernoulliSubsetWeight_nonneg hp0 hp1 F)
    _ = (∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * (F.card : ℝ)) +
          (∑ F ∈ B.powerset, bernoulliSubsetWeight B p F * ((uncovered F).card : ℝ)) := by
        simp_rw [mul_add]
        exact sum_add_distrib
    _ = (B.card : ℝ) * p + (U.card : ℝ) * (1 - p) ^ d := by
        rw [sum_powerset_bernoulliSubsetWeight_mul_card, hsum_uncovered]

/-- **General Erdős–Spencer Probabilistic Covering Bound**: let `U` and `B` be finite sets with a
covering relation `cov : α → β → Prop` such that every `S ∈ U` is covered by exactly `d ≥ 1`
elements of `B`, and let `K ≥ 1` satisfy the regularity balance identity
`B.card * K = U.card * d`. Then there exists a subfamily `F ⊆ B` covering all of `U` with
$\lvert F\rvert \le (1 + \ln K) \lvert U\rvert / K$. -/
theorem exists_covering_subset_card_le {α β : Type*} (U : Finset α) (B : Finset β)
    (cov : α → β → Prop) [∀ a b, Decidable (cov a b)] {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ S ∈ U, (B.filter (cov S)).card = d)
    {K : ℝ} (hK : 1 ≤ K) (hBK : (B.card : ℝ) * K = (U.card : ℝ) * (d : ℝ)) :
    ∃ F ⊆ B, (∀ S ∈ U, ∃ T ∈ F, cov S T) ∧
      (F.card : ℝ) ≤ (1 + Real.log K) * ((U.card : ℝ) / K) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < K := by linarith
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg hK
  have hB_eq : (B.card : ℝ) = (d : ℝ) * ((U.card : ℝ) / K) := by
    field_simp [hK_pos.ne']
    linarith
  by_cases hcase : (d : ℝ) ≤ Real.log K
  · refine ⟨B, Subset.rfl, fun S hS ↦ ?_, ?_⟩
    · have hpos : 0 < (B.filter (cov S)).card := by rw [hreg S hS]; omega
      obtain ⟨T, hT⟩ := card_pos.mp hpos
      exact ⟨T, (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
    · rw [hB_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at hcase
    let p : ℝ := Real.log K / (d : ℝ)
    have hp0 : 0 ≤ p := div_nonneg hlogK_nonneg hd_pos.le
    have hp1 : p ≤ 1 := (div_le_one hd_pos).mpr hcase.le
    obtain ⟨F, hFB, hFcov, hFcard⟩ :=
      exists_subset_covering_card_le_bernoulli_expectation U B cov hd hreg hp0 hp1
    refine ⟨F, hFB, hFcov, hFcard.trans ?_⟩
    have hBp : (B.card : ℝ) * p = Real.log K * ((U.card : ℝ) / K) := by
      dsimp [p]
      rw [hB_eq]
      field_simp [hd_pos.ne']
    have h1p_pow : (1 - p) ^ d ≤ K⁻¹ := by
      have h1p_le_exp : 1 - p ≤ Real.exp (-p) := by
        have h := Real.add_one_le_exp (-p)
        linarith
      calc (1 - p) ^ d
          ≤ (Real.exp (-p)) ^ d := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1p_le_exp d
        _ = Real.exp ((d : ℝ) * (-p)) := (Real.exp_natCast_mul d (-p)).symm
        _ = Real.exp (-Real.log K) := by
            congr 1
            dsimp [p]
            field_simp [hd_pos.ne']
        _ = K⁻¹ := by rw [Real.exp_neg, Real.exp_log hK_pos]
    have hU_le : (U.card : ℝ) * (1 - p) ^ d ≤ (U.card : ℝ) / K := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h1p_pow (by positivity)
    linarith

/-- **Erdős–Spencer Covering Design Upper Bound**: for `ℓ ≤ t ≤ V.card`,
$C(V, t, \ell) \le \bigl(1 + \ln \binom{t}{\ell}\bigr)
\frac{\binom{\lvert V\rvert}{\ell}}{\binom{t}{\ell}}$. -/
theorem coveringNumber_le {α : Type*} {V : Finset α} {t ℓ : ℕ}
    (hℓt : ℓ ≤ t) (htV : t ≤ V.card) :
    (coveringNumber V t ℓ : ℝ) ≤
      (1 + Real.log (t.choose ℓ : ℝ)) * ((V.card.choose ℓ : ℝ) / (t.choose ℓ : ℝ)) := by
  classical
  let U : Finset (Finset α) := V.powersetCard ℓ
  let B : Finset (Finset α) := V.powersetCard t
  have hd : 1 ≤ (V.card - ℓ).choose (t - ℓ) := Nat.choose_pos (Nat.sub_le_sub_right htV ℓ)
  have hK : (1 : ℝ) ≤ (t.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓt
  have hreg : ∀ S ∈ U, (B.filter (S ⊆ ·)).card = (V.card - ℓ).choose (t - ℓ) := fun S hS ↦ by
    have hmem := mem_powersetCard.mp hS
    have h := card_filter_powersetCard_subset S V t hmem.1 (by rw [hmem.2]; exact hℓt)
    simpa [B, hmem.2] using h
  have hBK : (B.card : ℝ) * (t.choose ℓ : ℝ) =
      (U.card : ℝ) * ((V.card - ℓ).choose (t - ℓ) : ℝ) := by
    have hUcard : U.card = V.card.choose ℓ := card_powersetCard ℓ V
    have hBcard : B.card = V.card.choose t := card_powersetCard t V
    rw [hUcard, hBcard]
    exact_mod_cast Nat.choose_mul hℓt
  obtain ⟨F, hFB, hFcov, hFcard⟩ :=
    exists_covering_subset_card_le U B (· ⊆ ·) hd hreg hK hBK
  have hUcard : (U.card : ℝ) = (V.card.choose ℓ : ℝ) := by simp [U]
  rw [hUcard] at hFcard
  have hcov : IsCoveringDesign V t ℓ F := ⟨hFB, hFcov⟩
  have hle : (coveringNumber V t ℓ : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast coveringNumber_le_of_isCoveringDesign hcov
  exact hle.trans hFcard

end ErdosSpencer

/-! ### 3. Concrete and boundary witnesses -/

section Witnesses

/-- When `t = V.card` and `ℓ ≤ V.card`, the trivial one-block family `{V}` is optimal, so
`coveringNumber V V.card ℓ = 1`. -/
theorem coveringNumber_self_eq_one {α : Type*} {V : Finset α} {ℓ : ℕ} (hℓ : ℓ ≤ V.card) :
    coveringNumber V V.card ℓ = 1 := by
  classical
  have hcov : IsCoveringDesign V V.card ℓ {V} := by
    rw [isCoveringDesign_iff]
    refine ⟨fun T hT ↦ ?_, fun S hSV _ ↦ ⟨V, mem_singleton_self V, hSV⟩⟩
    rw [mem_singleton.mp hT]
    exact ⟨Subset.rfl, rfl⟩
  have hle : coveringNumber V V.card ℓ ≤ 1 := by
    simpa using coveringNumber_le_of_isCoveringDesign hcov
  have hmul := choose_le_coveringNumber_mul_choose hℓ le_rfl
  have hpos : 0 < V.card.choose ℓ := Nat.choose_pos hℓ
  have hne : coveringNumber V V.card ℓ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    omega
  omega

/-- On `Fin 3` with `t = 2` and `ℓ = 1`, `coveringNumber Finset.univ 2 1 = 2`. -/
theorem coveringNumber_fin_three_two_one :
    coveringNumber (Finset.univ : Finset (Fin 3)) 2 1 = 2 := by
  let V : Finset (Fin 3) := Finset.univ
  let T₀ : Finset (Fin 3) := {0, 1}
  let T₁ : Finset (Fin 3) := {0, 2}
  let F : Finset (Finset (Fin 3)) := {T₀, T₁}
  have hF : IsCoveringDesign V 2 1 F := by
    rw [isCoveringDesign_iff]
    refine ⟨fun T hT ↦ ?_, fun S _ hScard ↦ ?_⟩
    · rcases mem_insert.mp hT with rfl | hT1
      · exact ⟨subset_univ _, by decide⟩
      · rw [mem_singleton.mp hT1]
        exact ⟨subset_univ _, by decide⟩
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hScard
      fin_cases x
      · exact ⟨T₀, mem_insert_self _ _, by decide⟩
      · exact ⟨T₀, mem_insert_self _ _, by decide⟩
      · exact ⟨T₁, mem_insert_of_mem (mem_singleton_self _), by decide⟩
  have hFcard : F.card = 2 := by decide
  have hle : coveringNumber V 2 1 ≤ 2 :=
    (coveringNumber_le_of_isCoveringDesign hF).trans_eq hFcard
  have hge : 2 ≤ coveringNumber V 2 1 := by
    have hmul := choose_le_coveringNumber_mul_choose (V := V) (t := 2) (ℓ := 1)
      (by decide) (by decide)
    have hVcard : V.card = 3 := by decide
    rw [hVcard] at hmul
    norm_num at hmul
    omega
  exact le_antisymm hle hge

end Witnesses

end Finset
