module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bad-Subset and Bad-Pair Bounds for Sparse Regularity Inheritance

Deterministic bad-subset and bad-pair counting theorems of Gerke, Kohayakawa, Rödl, and Steger
(2007) for sparse regularity inheritance inside a host graph `F` with two-sided density `(1 ± η) p`.

## Main declarations
- `SimpleGraph.HasTwoSidedDensityAtScale`, `SimpleGraph.hasTwoSidedDensityAtScale_def`,
  `SimpleGraph.hasTwoSidedDensityAtScale_iff`, `SimpleGraph.HasTwoSidedDensityAtScale.mono`,
  `SimpleGraph.hasTwoSidedDensityAtScale_top_fin4`,
  `SimpleGraph.not_hasTwoSidedDensityAtScale_bot_fin4`.
- `SimpleGraph.exists_eps_card_badOneSided_le`, `SimpleGraph.exists_eps_card_badTwoSided_le`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open Finset
namespace SimpleGraph

/-! ### Section 1: Two-Sided Host Density at Scale and Concrete Separation Witnesses -/

/-- Graph `F` has two-sided edge density `(1 ± η) * p` on disjoint vertex sets of size `≥ s_min`. -/
@[nolint unusedArguments]
def HasTwoSidedDensityAtScale {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (s_min : ℕ) (η p : ℝ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
    (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p

/-- Definitional equality unfolding `SimpleGraph.HasTwoSidedDensityAtScale`. -/
lemma hasTwoSidedDensityAtScale_def {V : Type*} [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (s_min : ℕ) (η p : ℝ) : F.HasTwoSidedDensityAtScale s_min η p =
      (∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) := rfl

/-- Equivalence characterization of `SimpleGraph.HasTwoSidedDensityAtScale`. -/
@[simp, grind =]
lemma hasTwoSidedDensityAtScale_iff {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {s_min : ℕ} {η p : ℝ} : F.HasTwoSidedDensityAtScale s_min η p ↔
      ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p := Iff.rfl

/-- Monotonicity of `HasTwoSidedDensityAtScale` in the scale threshold `s_min` and error `η`. -/
theorem HasTwoSidedDensityAtScale.mono {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {s_min s_min' : ℕ} {η η' p : ℝ}
    (hF : F.HasTwoSidedDensityAtScale s_min η p) (hs : s_min ≤ s_min') (hη : η ≤ η')
    (hp : 0 ≤ p) : F.HasTwoSidedDensityAtScale s_min' η' p := fun X Y hXY hX hY ↦ by
  obtain ⟨hlow, hhigh⟩ := hF X Y hXY (hs.trans hX) (hs.trans hY)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Positive witness on `Fin 4`: `K_4` has two-sided density `(1 ± 0) * 1` at scale `1`. -/
theorem hasTwoSidedDensityAtScale_top_fin4 :
    Nontrivial (Fin 4) ∧ (⊤ : SimpleGraph (Fin 4)).HasTwoSidedDensityAtScale 1 0 1 := by
  refine ⟨inferInstance, fun X Y hXY hX hY ↦ ?_⟩
  have hX0 : (#X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hX).ne'
  have hY0 : (#Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hY).ne'
  have hinter : (⊤ : SimpleGraph (Fin 4)).interedges X Y = X ×ˢ Y := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hXY.forall_ne_finset ha hb⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self (mul_ne_zero hX0 hY0)]
  norm_num

/-- Negative witness on `Fin 4`: `⊥` fails two-sided density `(1 ± 1 / 2) * 1` at scale `1`. -/
theorem not_hasTwoSidedDensityAtScale_bot_fin4 :
    Nontrivial (Fin 4) ∧ ¬ (⊥ : SimpleGraph (Fin 4)).HasTwoSidedDensityAtScale 1 (1 / 2) 1 := by
  refine ⟨inferInstance, fun hbot ↦ ?_⟩
  have h01 := (hbot {0} {1} (by decide) (by decide) (by decide)).1
  rw [edgeDensity_def, show (⊥ : SimpleGraph (Fin 4)).interedges {0} {1} = ∅ by decide] at h01
  norm_num at h01

section SparseGraphHelpers

attribute [local instance] Classical.propDecidable
private lemma nat_le_of_two_mul_le {s n : ℕ} (h : 2 * (s : ℝ) ≤ (n : ℝ)) : s ≤ n :=
  (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) s])

private lemma mul_sparseDensity_eq_div {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ)
    {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (#X : ℝ) * (#Y : ℝ) * H.sparseDensity p X Y = (#(H.interedges X Y) : ℝ) / p := by
  have hX0 : (#X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
  have hY0 : (#Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.card_pos.ne'
  rw [H.sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast]
  field_simp

private lemma interedges_eq_filter_product {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) : H.interedges X Y = (X ×ˢ Y).filter fun e ↦ H.Adj e.1 e.2 := by
  ext ⟨u, y⟩
  simp only [H.mem_interedges_iff, mem_filter, mem_product, and_assoc]

private lemma card_interedges_eq_sum_left {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) : #(H.interedges X Y) = ∑ y ∈ Y, #(X.filter fun u ↦ H.Adj u y) := by
  rw [interedges_eq_filter_product, card_filter, sum_product_right]
  exact sum_congr rfl fun _ _ ↦ by rw [card_filter]

private lemma card_interedges_eq_sum_right {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) : #(H.interedges X Y) = ∑ u ∈ X, #(Y.filter fun y ↦ H.Adj u y) := by
  rw [interedges_eq_filter_product, card_filter, sum_product]
  exact sum_congr rfl fun _ _ ↦ by rw [card_filter]

private lemma HasTwoSidedDensityAtScale.sparseDensity_bounds {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {s_min : ℕ} {η p : ℝ}
    (hF : F.HasTwoSidedDensityAtScale s_min η p) (hp : 0 < p) {X Y : Finset V}
    (hXY : Disjoint X Y) (hX : s_min ≤ #X) (hY : s_min ≤ #Y) :
    1 - η ≤ F.sparseDensity p X Y ∧ F.sparseDensity p X Y ≤ 1 + η := by
  obtain ⟨h1, h2⟩ := hF X Y hXY hX hY
  rw [F.sparseDensity_def, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨h1, h2⟩

private lemma sparseDensity_le_of_le {V : Type*} {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] (hGF : G ≤ F) {p : ℝ} (hp : 0 ≤ p) (X Y : Finset V) :
    G.sparseDensity p X Y ≤ F.sparseDensity p X Y := by
  rw [G.sparseDensity_def, F.sparseDensity_def]
  refine div_le_div_of_nonneg_right ?_ hp
  rw [Rat.cast_le, edgeDensity_def, edgeDensity_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (card_le_card fun ⟨_, _⟩ huv ↦ F.mem_interedges_iff.mpr
    ⟨(G.mem_interedges_iff.mp huv).1, (G.mem_interedges_iff.mp huv).2.1,
      hGF (G.mem_interedges_iff.mp huv).2.2⟩)

private lemma card_interedges_sdiff_add {V : Type*} {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] [DecidableRel (F \ G).Adj] (hGF : G ≤ F) (X Y : Finset V) :
    #(G.interedges X Y) + #((F \ G).interedges X Y) = #(F.interedges X Y) := by
  have hdisj : Disjoint (G.interedges X Y) ((F \ G).interedges X Y) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ hG hFG ↦
      ((F \ G).mem_interedges_iff.mp hFG).2.2.2 (G.mem_interedges_iff.mp hG).2.2
  have hunion : G.interedges X Y ∪ (F \ G).interedges X Y = F.interedges X Y := by
    ext ⟨u, v⟩
    simp only [mem_union, mem_interedges_iff, sdiff_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, hGF hadj⟩)
      (fun ⟨hu, hv, hadj, _⟩ ↦ ⟨hu, hv, hadj⟩), fun ⟨hu, hv, hadj⟩ ↦ ?_⟩
    exact if hG : G.Adj u v then Or.inl ⟨hu, hv, hG⟩ else Or.inr ⟨hu, hv, hadj, hG⟩
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma sparseDensity_sdiff_eq {V : Type*} {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] [DecidableRel (F \ G).Adj] (hGF : G ≤ F) (p : ℝ) {X Y : Finset V}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (F \ G).sparseDensity p X Y = F.sparseDensity p X Y - G.sparseDensity p X Y := by
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hX.card_pos.ne')
    (Nat.cast_ne_zero.mpr hY.card_pos.ne')) ?_
  rw [mul_sub, mul_sparseDensity_eq_div (F \ G) p hX hY, mul_sparseDensity_eq_div F p hX hY,
    mul_sparseDensity_eq_div G p hX hY, ← sub_div]
  congr 1
  have hcard : (#(G.interedges X Y) : ℝ) + (#((F \ G).interedges X Y) : ℝ) =
      (#(F.interedges X Y) : ℝ) := by exact_mod_cast card_interedges_sdiff_add hGF X Y
  linarith

private lemma isSparseRegular_sdiff_three_mul {V : Type*} [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel (F \ G).Adj] (hGF : G ≤ F)
    {s_min : ℕ} (hs1 : 1 ≤ s_min) {η ε p : ℝ} (hp : 0 < p)
    (hF : F.HasTwoSidedDensityAtScale s_min η p) (hηε : η ≤ ε) {A B : Finset V}
    (hAB : Disjoint A B) (hsA : 2 * (s_min : ℝ) ≤ ε * (#A : ℝ))
    (hsB : 2 * (s_min : ℝ) ≤ ε * (#B : ℝ)) (hreg : G.IsSparseRegular ε p A B) :
    (F \ G).IsSparseRegular (3 * ε) p A B := by
  rw [isSparseRegular_iff]
  intro A' hA' B' hB' hcA' hcB'
  have hsA' : s_min ≤ #A' := nat_le_of_two_mul_le (by linarith)
  have hsB' : s_min ≤ #B' := nat_le_of_two_mul_le (by linarith)
  have hA'ne : A'.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsA'))
  have hB'ne : B'.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsB'))
  have hG_diff := isSparseRegular_iff.mp hreg A' hA' B' hB'
    (by linarith [Nat.cast_nonneg (α := ℝ) s_min]) (by linarith [Nat.cast_nonneg (α := ℝ) s_min])
  obtain ⟨hFA'1, hFA'2⟩ := hF.sparseDensity_bounds hp (Disjoint.mono hA' hB' hAB) hsA' hsB'
  obtain ⟨hFA1, hFA2⟩ :=
    hF.sparseDensity_bounds hp hAB (hsA'.trans (card_le_card hA')) (hsB'.trans (card_le_card hB'))
  rw [sparseDensity_sdiff_eq hGF p hA'ne hB'ne,
    sparseDensity_sdiff_eq hGF p (hA'ne.mono hA') (hB'ne.mono hB'), abs_le]
  rw [abs_le] at hG_diff
  exact ⟨by linarith, by linarith⟩
end SparseGraphHelpers

/-! ### Section 2: Subset Averaging, Binomial Supersets, and Injection Counting -/

section CombinatorialHelpers

attribute [local instance] Classical.propDecidable
private lemma ceil_mul_ceil_ge {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : n ≤ ⌈1 / δ⌉₊ * ⌈δ * (n : ℝ)⌉₊ := by
  have h1 : 1 ≤ (⌈1 / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (1 / δ))
  refine (Nat.cast_le (α := ℝ)).mp ?_
  rw [Nat.cast_mul]
  exact (le_mul_of_one_le_left (Nat.cast_nonneg n) h1).trans
    ((by ring : ((⌈1 / δ⌉₊ : ℝ) * δ) * (n : ℝ) = (⌈1 / δ⌉₊ : ℝ) * (δ * (n : ℝ))) ▸
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))

private lemma card_filter_mem_powersetCard {V : Type*} [DecidableEq V] {X : Finset V} {u : V}
    (hu : u ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    #((X.powersetCard k).filter fun s ↦ u ∈ s) = (#X - 1).choose (k - 1) := by
  have hbij : #((X.powersetCard k).filter fun s ↦ u ∈ s) = #((X.erase u).powersetCard (k - 1)) := by
    refine card_bij (fun s _ ↦ s.erase u) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) fun t ht ↦ ?_
    · rcases mem_powersetCard.mp (mem_filter.mp hs).1 with ⟨hsX, hsc⟩
      exact mem_powersetCard.mpr ⟨erase_subset_erase u hsX,
        by rw [card_erase_of_mem (mem_filter.mp hs).2, hsc]⟩
    · rw [← insert_erase (mem_filter.mp hs₁).2, ← insert_erase (mem_filter.mp hs₂).2, heq]
    · rcases mem_powersetCard.mp ht with ⟨htX, htc⟩
      have hut : u ∉ t := fun h ↦ notMem_erase u X (htX h)
      refine ⟨insert u t, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hu (htX.trans (erase_subset u X)), ?_⟩, mem_insert_self u t⟩,
        erase_insert hut⟩
      rw [card_insert_of_notMem hut, htc]
      omega
  rw [hbij, card_powersetCard, card_erase_of_mem hu]

private lemma sum_powersetCard_interedges_eq {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    ∑ X' ∈ X.powersetCard k, #(H.interedges X' Y) =
      ((#X - 1).choose (k - 1)) * #(H.interedges X Y) := by
  have hsub : ∀ X' ∈ X.powersetCard k,
      H.interedges X' Y = (H.interedges X Y).filter fun e ↦ e.1 ∈ X' := fun X' hX' ↦ by
    have hX'X := (mem_powersetCard.mp hX').1
    ext ⟨u, y⟩
    simp only [mem_filter, H.mem_interedges_iff]
    exact ⟨fun ⟨hu, hy, hadj⟩ ↦ ⟨⟨hX'X hu, hy, hadj⟩, hu⟩,
      fun ⟨⟨_, hy, hadj⟩, hu⟩ ↦ ⟨hu, hy, hadj⟩⟩
  rw [sum_congr rfl fun X' hX' ↦ by rw [hsub X' hX', card_filter], sum_comm]
  have heach : ∀ e ∈ H.interedges X Y,
      (∑ x ∈ X.powersetCard k, if e.1 ∈ x then 1 else 0) = (#X - 1).choose (k - 1) := fun e he ↦ by
    rw [← card_filter]
    exact card_filter_mem_powersetCard (H.mem_interedges_iff.mp he).1 hk
  rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]

private lemma sum_powersetCard_sparseDensity_eq {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℝ) (X Y : Finset V) {k : ℕ} (hk : 1 ≤ k) (hkX : k ≤ #X) :
    ∑ X' ∈ X.powersetCard k, H.sparseDensity p X' Y =
      ((#X).choose k : ℝ) * H.sparseDensity p X Y := by
  rcases eq_empty_or_nonempty Y with rfl | hYne
  · simp
  rcases eq_or_ne p 0 with rfl | hp
  · simp [H.sparseDensity_def]
  have hXne : X.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkX))
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0)
    (Nat.cast_ne_zero.mpr hYne.card_pos.ne')) ?_
  have hterm : ∀ X' ∈ X.powersetCard k, (k : ℝ) * (#Y : ℝ) * H.sparseDensity p X' Y =
      (#(H.interedges X' Y) : ℝ) / p := fun X' hX' ↦ by
    have hX'c : #X' = k := (mem_powersetCard.mp hX').2
    exact hX'c ▸ mul_sparseDensity_eq_div H p
      (card_pos.mp (hX'c ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) hYne
  rw [mul_sum, sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, show (∑ X' ∈ X.powersetCard k, (#(H.interedges X' Y) : ℝ)) =
    (((#X - 1).choose (k - 1) : ℕ) : ℝ) * (#(H.interedges X Y) : ℝ) by
      exact_mod_cast sum_powersetCard_interedges_eq H X Y hk]
  have hchoose_nat : #X * ((#X - 1).choose (k - 1)) = k * (#X).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (#X - 1) (k - 1)
    rw [Nat.sub_add_cancel (hk.trans hkX), Nat.sub_add_cancel hk] at h1
    linarith
  have hchoose : (#X : ℝ) * (((#X - 1).choose (k - 1) : ℕ) : ℝ) =
      (k : ℝ) * ((#X).choose k : ℝ) := by exact_mod_cast hchoose_nat
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hXne.card_pos.ne' : (#X : ℝ) ≠ 0) ?_
  calc (#X : ℝ) * ((((#X - 1).choose (k - 1) : ℕ) : ℝ) * (#(H.interedges X Y) : ℝ) / p)
      = ((#X : ℝ) * (((#X - 1).choose (k - 1) : ℕ) : ℝ)) * ((#(H.interedges X Y) : ℝ) / p) := by
        ring
    _ = ((k : ℝ) * ((#X).choose k : ℝ)) * ((#X : ℝ) * (#Y : ℝ) * H.sparseDensity p X Y) := by
        rw [hchoose, mul_sparseDensity_eq_div H p hXne hYne]
    _ = (#X : ℝ) * ((k : ℝ) * (#Y : ℝ) * (((#X).choose k : ℝ) * H.sparseDensity p X Y)) := by ring

private lemma exists_mem_powersetCard_sparseDensity_lt {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) {X Y : Finset V} {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkX : k ≤ #X)
    (hlt : H.sparseDensity p X Y < t) : ∃ X' ∈ X.powersetCard k, H.sparseDensity p X' Y < t := by
  by_contra hcon
  push Not at hcon
  have hch_pos : (0 : ℝ) < ((#X).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkX)
  have hsum_ge : ((#X).choose k : ℝ) * t ≤ ∑ X' ∈ X.powersetCard k, H.sparseDensity p X' Y :=
    calc ((#X).choose k : ℝ) * t
        = ∑ _X' ∈ X.powersetCard k, t := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ X' ∈ X.powersetCard k, H.sparseDensity p X' Y := sum_le_sum hcon
  rw [sum_powersetCard_sparseDensity_eq H p X Y hk hkX] at hsum_ge
  nlinarith

private lemma exists_mem_powersetCard_sparseDensity_gt {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) {X Y : Finset V} {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkX : k ≤ #X)
    (hgt : t < H.sparseDensity p X Y) : ∃ X' ∈ X.powersetCard k, t < H.sparseDensity p X' Y := by
  by_contra hcon
  push Not at hcon
  have hch_pos : (0 : ℝ) < ((#X).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkX)
  have hsum_le : ∑ X' ∈ X.powersetCard k, H.sparseDensity p X' Y ≤ ((#X).choose k : ℝ) * t :=
    calc ∑ X' ∈ X.powersetCard k, H.sparseDensity p X' Y
        ≤ ∑ _X' ∈ X.powersetCard k, t := sum_le_sum hcon
      _ = ((#X).choose k : ℝ) * t := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
  rw [sum_powersetCard_sparseDensity_eq H p X Y hk hkX] at hsum_le
  nlinarith

private lemma card_filter_subset_powersetCard {V : Type*} [DecidableEq V] {A X : Finset V}
    (hXA : X ⊆ A) {k q : ℕ} (hXk : #X = k) (hkq : k ≤ q) :
    #((A.powersetCard q).filter fun Q ↦ X ⊆ Q) = (#A - k).choose (q - k) := by
  have hbij : #((A.powersetCard q).filter fun Q ↦ X ⊆ Q) = #((A \ X).powersetCard (q - k)) := by
    refine card_bij (fun Q _ ↦ Q \ X) (fun Q hQ ↦ ?_) (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ ?_) fun R hR ↦ ?_
    · rcases mem_powersetCard.mp (mem_filter.mp hQ).1 with ⟨hQA, hQc⟩
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hQA Subset.rfl,
        by rw [card_sdiff_of_subset (mem_filter.mp hQ).2, hQc, hXk]⟩
    · rw [← union_sdiff_of_subset (mem_filter.mp hQ₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hQ₂).2, heq]
    · rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
      have hdisj : Disjoint X R := Disjoint.mono_right hRA disjoint_sdiff_self_right
      refine ⟨X ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset hXA (hRA.trans sdiff_subset), ?_⟩, subset_union_left⟩,
        union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, hXk, hRc]
      omega
  rw [hbij, card_powersetCard, card_sdiff_of_subset hXA, hXk]

private lemma card_superset_filter_le {V : Type*} [DecidableEq V] {A : Finset V} {k q : ℕ}
    {BadX : Finset (Finset V)} (hBad : BadX ⊆ A.powersetCard k) (hkq : k ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (hBad_le : (#BadX : ℝ) ≤ C * ((#A).choose k : ℝ)) :
    (#((A.powersetCard q).filter fun Q ↦ ∃ X ∈ BadX, X ⊆ Q) : ℝ) ≤
      C * (2 ^ q : ℝ) * ((#A).choose q : ℝ) := by
  have hsub : (A.powersetCard q).filter (fun Q ↦ ∃ X ∈ BadX, X ⊆ Q) ⊆
      BadX.biUnion fun X ↦ (A.powersetCard q).filter fun Q ↦ X ⊆ Q := fun Q hQ ↦ by
    rcases mem_filter.mp hQ with ⟨hQp, ⟨X, hXB, hXQ⟩⟩
    exact mem_biUnion.mpr ⟨X, hXB, mem_filter.mpr ⟨hQp, hXQ⟩⟩
  have hcard_nat : #((A.powersetCard q).filter fun Q ↦ ∃ X ∈ BadX, X ⊆ Q) ≤
      #BadX * ((#A - k).choose (q - k)) := by
    refine ((card_le_card hsub).trans card_biUnion_le).trans_eq ?_
    rw [sum_congr rfl fun X hX ↦ card_filter_subset_powersetCard
      (mem_powersetCard.mp (hBad hX)).1 (mem_powersetCard.mp (hBad hX)).2 hkq,
      sum_const, smul_eq_mul]
  have hcard_real : (#((A.powersetCard q).filter fun Q ↦ ∃ X ∈ BadX, X ⊆ Q) : ℝ) ≤
      (#BadX : ℝ) * (((#A - k).choose (q - k) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  have hchoose_id : ((#A).choose k : ℝ) * (((#A - k).choose (q - k) : ℕ) : ℝ) =
      ((#A).choose q : ℝ) * (q.choose k : ℝ) := by exact_mod_cast (Nat.choose_mul hkq).symm
  have hqk : (q.choose k : ℝ) ≤ (2 ^ q : ℝ) := by exact_mod_cast Nat.choose_le_two_pow q k
  have h1 := hcard_real.trans (mul_le_mul_of_nonneg_right hBad_le (Nat.cast_nonneg _))
  have h2 : (C * ((#A).choose k : ℝ)) * (((#A - k).choose (q - k) : ℕ) : ℝ) =
      (C * ((#A).choose q : ℝ)) * (q.choose k : ℝ) := by linear_combination C * hchoose_id
  linarith [mul_le_mul_of_nonneg_left hqk (mul_nonneg hC0 (Nat.cast_nonneg ((#A).choose q)))]

private lemma pow_le_two_pow_mul_factorial_choose :
    ∀ {x n : ℕ}, 2 * x ≤ n → n ^ x ≤ 2 ^ x * (x.factorial * n.choose x)
  | 0, _, _ => by simp
  | x + 1, n, hxn => by
    have hchoose_step : n.choose x * (n - x) = n.choose (x + 1) * (x + 1) := by
      have hid := (Nat.choose_mul (n := n) (k := x + 1) (s := x) (by omega)).symm
      simpa [Nat.add_sub_cancel_left, Nat.choose_one_right, Nat.choose_succ_self_right] using hid
    calc n ^ (x + 1) = n ^ x * n := pow_succ n x
      _ ≤ (2 ^ x * (x.factorial * n.choose x)) * (2 * (n - x)) :=
          Nat.mul_le_mul (pow_le_two_pow_mul_factorial_choose (by omega)) (by omega)
      _ = 2 ^ (x + 1) * ((x + 1).factorial * n.choose (x + 1)) := by
          rw [show 2 ^ x * (x.factorial * n.choose x) * (2 * (n - x)) =
            2 ^ (x + 1) * (x.factorial * (n.choose x * (n - x))) by ring,
            hchoose_step, Nat.factorial_succ]
          ring

private lemma card_piFinset_filter_injective {V : Type*} [DecidableEq V] :
    ∀ (x : ℕ) {X : Finset V}, #X = x →
      #((Fintype.piFinset fun _ : Fin x ↦ X).filter Function.Injective) = x.factorial
  | 0, X, _ => by
    have heq : ((Fintype.piFinset fun _ : Fin 0 ↦ X).filter Function.Injective) = {Fin.elim0} := by
      ext f
      simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0,
        fun hf ↦ hf ▸ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    rw [heq, card_singleton, Nat.factorial_zero]
  | x + 1, X, hX => by
    let S := X.sigma fun u ↦ (Fintype.piFinset fun _ : Fin x ↦ X.erase u).filter Function.Injective
    have hbij : #((Fintype.piFinset fun _ : Fin (x + 1) ↦ X).filter Function.Injective) = #S := by
      refine card_bij (fun g _ ↦ ⟨g (Fin.last x), g ∘ Fin.castSucc⟩) (fun g hg ↦ ?_)
        (fun g₁ _ g₂ _ heq ↦ ?_) fun ⟨u, g'⟩ hug' ↦ ?_
      · rcases mem_filter.mp hg with ⟨hgX, hginj⟩
        rw [Fintype.mem_piFinset] at hgX
        exact mem_sigma.mpr ⟨hgX (Fin.last x), mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          mem_erase.mpr ⟨fun heq ↦ Fin.castSucc_ne_last i (hginj heq), hgX (Fin.castSucc i)⟩,
          hginj.comp (Fin.castSucc_injective x)⟩⟩
      · rcases Sigma.mk.inj_iff.mp heq with ⟨hlast, hinit⟩
        exact funext (Fin.lastCases hlast fun j ↦ congrFun (eq_of_heq hinit) j)
      · rcases mem_sigma.mp hug' with ⟨huX, hg'f⟩
        rcases mem_filter.mp hg'f with ⟨hg'X, hg'inj⟩
        rw [Fintype.mem_piFinset] at hg'X
        refine ⟨Fin.lastCases u g', mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (Fin.lastCases (by simp [huX]) fun j ↦ by simp [erase_subset u X (hg'X j)]), ?_⟩, ?_⟩
        · intro i₁ i₂ heq
          revert heq
          refine Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) (fun j₂ heq ↦ ?_) i₂)
            (fun j₁ ↦ Fin.lastCases (fun heq ↦ ?_) (fun j₂ heq ↦ ?_) i₂) i₁
          · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            exact absurd heq.symm (mem_erase.mp (hg'X j₂)).1
          · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            exact absurd heq (mem_erase.mp (hg'X j₁)).1
          · simp only [Fin.lastCases_castSucc] at heq
            exact congrArg Fin.castSucc (hg'inj heq)
        · ext1
          · simp
          · exact heq_of_eq (funext fun _ ↦ by simp)
    rw [hbij, card_sigma, sum_congr rfl fun u hu ↦ card_piFinset_filter_injective x
      (by rw [card_erase_of_mem hu, hX, Nat.add_sub_cancel]), sum_const, hX, smul_eq_mul,
      Nat.factorial_succ]
end CombinatorialHelpers

/-! ### Section 3: Degree Deficiency and the `K`-Bucket Geometric Potential -/

section BucketPotential

attribute [local instance] Classical.propDecidable
private noncomputable def bLow {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (p d_H γ : ℝ) (x : ℕ) (B X : Finset V) : Finset V :=
  B.filter fun y ↦ (#(X.filter fun u ↦ H.Adj u y) : ℝ) < (d_H - γ / 2) * p * (x : ℝ)

private lemma bLow_subset {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (p d_H γ : ℝ) (x : ℕ) (B X : Finset V) : bLow H p d_H γ x B X ⊆ B := filter_subset _ B

private lemma mem_bLow_iff {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    {p d_H γ : ℝ} {x : ℕ} {B X : Finset V} {y : V} : y ∈ bLow H p d_H γ x B X ↔
      y ∈ B ∧ (#(X.filter fun u ↦ H.Adj u y) : ℝ) < (d_H - γ / 2) * p * (x : ℝ) := mem_filter

private lemma card_bLow_ge {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] {p d_H γ : ℝ}
    {x : ℕ} {B X Y : Finset V} (hp : 0 < p) (hγ0 : 0 < γ) (hd_gt : γ < d_H) (hd_le : d_H ≤ 2)
    (hx1 : 1 ≤ x) (hXx : #X = x) (hBne : B.Nonempty) (hYB : Y ⊆ B)
    (hYcard : γ * (#B : ℝ) ≤ (#Y : ℝ)) (hYlow : H.sparseDensity p X Y < d_H - γ) :
    (γ ^ 2 / 4) * (#B : ℝ) ≤ (#(bLow H p d_H γ x B X) : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by nlinarith
  have hYne : Y.Nonempty := card_pos.mp (Nat.cast_pos.mp hYpos)
  have he_lt : (#(H.interedges X Y) : ℝ) < (d_H - γ) * p * (x : ℝ) * (#Y : ℝ) := by
    have hm := mul_sparseDensity_eq_div H p (card_pos.mp (hXx ▸ hx1)) hYne
    rw [eq_div_iff hp.ne', hXx] at hm
    have hpxY : 0 < (x : ℝ) * (#Y : ℝ) * p := by positivity
    nlinarith
  let Yhi := Y \ bLow H p d_H γ x B X
  have he_ge : (#Yhi : ℝ) * ((d_H - γ / 2) * p * (x : ℝ)) ≤ (#(H.interedges X Y) : ℝ) := by
    rw [card_interedges_eq_sum_left H X Y, Nat.cast_sum]
    refine (show (#Yhi : ℝ) * ((d_H - γ / 2) * p * (x : ℝ)) =
      ∑ _y ∈ Yhi, (d_H - γ / 2) * p * (x : ℝ) by rw [sum_const, nsmul_eq_mul]).trans_le
      ((sum_le_sum fun y hy ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _))
    rcases mem_sdiff.mp hy with ⟨hyY, hnot⟩
    exact not_lt.mp fun hlt ↦ hnot ((mem_bLow_iff H).mpr ⟨hYB hyY, hlt⟩)
  have hY_split : (#Y : ℝ) ≤ (#Yhi : ℝ) + (#(bLow H p d_H γ x B X) : ℝ) := by
    have hsub : Y ⊆ Yhi ∪ bLow H p d_H γ x B X := fun y hy ↦
      if h : y ∈ bLow H p d_H γ x B X then mem_union_right _ h
      else mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hlow_Y : (γ / 4) * (#Y : ℝ) ≤ (#(bLow H p d_H γ x B X) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hd_pos : 0 < (d_H - γ / 2) * p * (x : ℝ) :=
      mul_pos (mul_pos (by linarith) hp) (Nat.cast_pos.mpr hx1)
    have hprod_lt := mul_lt_mul_of_pos_right (show (1 - γ / 4) * (#Y : ℝ) < (#Yhi : ℝ) by linarith)
      hd_pos
    have hcontra := mul_lt_mul_of_pos_right
      (show d_H - γ < (1 - γ / 4) * (d_H - γ / 2) by nlinarith)
      (show 0 < p * (x : ℝ) * (#Y : ℝ) by positivity)
    linarith
  nlinarith

private lemma one_sub_mul_sum_Ico_pow_eq (θ : ℝ) (a : ℕ) :
    ∀ b : ℕ, (1 - θ) * ∑ k ∈ Finset.Ico a b, θ ^ k = θ ^ a - θ ^ max a b
  | 0 => by simp
  | b + 1 => by
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, mul_add, one_sub_mul_sum_Ico_pow_eq θ a b,
        Nat.max_eq_right hab, Nat.max_eq_right (Nat.le_succ_of_le hab), pow_succ']
      ring
    · rw [Finset.Ico_eq_empty (by omega), sum_empty, mul_zero, Nat.max_eq_left (by omega), sub_self]

private lemma sum_Ico_pow_le_div {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, θ ^ k ≤ θ ^ a / (1 - θ) := by
  rw [le_div_iff₀ (by linarith), mul_comm, one_sub_mul_sum_Ico_pow_eq]
  linarith [pow_nonneg hθ0 (max a b)]

private def bucketPsi (K τ : ℕ) (θ : ℝ) (c : ℕ) : ℝ := ∑ m ∈ Finset.Ico c (K * τ), θ ^ (m / τ)

private lemma bucketPsi_nonneg {K τ : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (c : ℕ) : 0 ≤ bucketPsi K τ θ c :=
  sum_nonneg fun _ _ ↦ pow_nonneg hθ0 _

private lemma bucketPsi_anti {K τ : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    bucketPsi K τ θ c₂ ≤ bucketPsi K τ θ c₁ :=
  sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hc) fun _ _ _ ↦ pow_nonneg hθ0 _

private lemma bucketPsi_sub_succ (K τ : ℕ) (θ : ℝ) (c : ℕ) :
    bucketPsi K τ θ c - bucketPsi K τ θ (c + 1) = if c < K * τ then θ ^ (c / τ) else 0 := by
  dsimp only [bucketPsi]
  split_ifs with hc
  · rw [Finset.sum_eq_sum_Ico_succ_bot hc]
    ring
  · rw [Finset.Ico_eq_empty hc, Finset.Ico_eq_empty (by omega)]
    simp

private lemma sum_Ico_mul_tau_eq (τ : ℕ) (hτ : 1 ≤ τ) (θ : ℝ) (a : ℕ) :
    ∀ b : ℕ, ∑ m ∈ Finset.Ico (a * τ) (b * τ), θ ^ (m / τ) = (τ : ℝ) * ∑ r ∈ Finset.Ico a b, θ ^ r
  | 0 => by simp
  | b + 1 => by
    by_cases hab : a ≤ b
    · have hsplit := (Finset.Ico_union_Ico_eq_Ico (Nat.mul_le_mul_right τ hab)
        (Nat.mul_le_mul_right τ (Nat.le_succ b))).symm
      have hdisj : Disjoint (Finset.Ico (a * τ) (b * τ)) (Finset.Ico (b * τ) ((b + 1) * τ)) :=
        Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
          absurd ((Finset.mem_Ico.mp hm2).1.trans_lt (Finset.mem_Ico.mp hm1).2) (lt_irrefl _)
      have hdiv : ∀ m ∈ Finset.Ico (b * τ) ((b + 1) * τ), θ ^ (m / τ) = θ ^ b := fun m hm ↦ by
        have h1 : b ≤ m / τ := (Nat.le_div_iff_mul_le hτ).mpr (Finset.mem_Ico.mp hm).1
        have h2 : m / τ < b + 1 := (Nat.div_lt_iff_lt_mul hτ).mpr (Finset.mem_Ico.mp hm).2
        exact congrArg (θ ^ ·) (by omega)
      rw [hsplit, sum_union hdisj, sum_Ico_mul_tau_eq τ hτ θ a b, sum_congr rfl hdiv, sum_const,
        Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left, nsmul_eq_mul,
        Finset.sum_Ico_succ_top hab, mul_add]
    · rw [Finset.Ico_eq_empty (not_lt.mpr (Nat.mul_le_mul_right τ (by omega))),
        Finset.Ico_eq_empty (by omega), sum_empty, sum_empty, mul_zero]

private lemma bucketPsi_mul_tau_le {K τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (k : ℕ) : bucketPsi K τ θ (k * τ) ≤ (τ : ℝ) * θ ^ k / (1 - θ) := by
  rw [bucketPsi, sum_Ico_mul_tau_eq τ hτ θ k K, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_Ico_pow_le_div hθ0 hθ1 k K) (Nat.cast_nonneg τ)

private lemma bucketPsi_ge_of_le_pred {K τ : ℕ} (hK : 1 ≤ K) (hτ : 1 ≤ τ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {c : ℕ} (hc : c ≤ (K - 1) * τ) :
    (τ : ℝ) * θ ^ K ≤ bucketPsi K τ θ c := by
  have hIco : Finset.Ico (K - 1) K = {K - 1} := by
    ext m
    simp only [Finset.mem_Ico, mem_singleton]
    omega
  have hval : bucketPsi K τ θ ((K - 1) * τ) = (τ : ℝ) * θ ^ (K - 1) := by
    rw [bucketPsi, sum_Ico_mul_tau_eq τ hτ θ (K - 1) K, hIco, sum_singleton]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1 (by omega))
    (Nat.cast_nonneg τ)).trans (hval ▸ bucketPsi_anti (K := K) (τ := τ) hθ0 hc)

private def bucketSet {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (K τ : ℕ) (B S : Finset V) (k : ℕ) : Finset V :=
  B.filter fun y ↦ #(S.filter fun u ↦ H.Adj u y) < K * τ ∧ #(S.filter fun u ↦ H.Adj u y) / τ = k

private def bucketPhi {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (K τ : ℕ) (θ : ℝ) (B S : Finset V) : ℝ :=
  ∑ y ∈ B, bucketPsi K τ θ #(S.filter fun u ↦ H.Adj u y)

private lemma bucketPhi_empty_le {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] {K τ : ℕ}
    (hτ : 1 ≤ τ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (B : Finset V) :
    bucketPhi H K τ θ B ∅ ≤ (#B : ℝ) * (τ : ℝ) / (1 - θ) :=
  (sum_le_sum fun _ _ ↦ by simpa using bucketPsi_mul_tau_le (K := K) hτ hθ0 hθ1 0).trans_eq
    (by rw [sum_const, nsmul_eq_mul, mul_div_assoc])

private lemma sum_bucketSet_eq_sum_lt {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    {K τ : ℕ} (hτ : 1 ≤ τ) (B S : Finset V) (f : V → ℝ) :
    ∑ k ∈ Finset.range K, ∑ y ∈ bucketSet H K τ B S k, f y =
      ∑ y ∈ B.filter (fun y ↦ #(S.filter fun u ↦ H.Adj u y) < K * τ), f y := by
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (bucketSet H K τ B S) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      hne ((mem_filter.mp hy₁).2.2.symm.trans (mem_filter.mp hy₂).2.2)
  have hbi : (Finset.range K).biUnion (bucketSet H K τ B S) =
      B.filter (fun y ↦ #(S.filter fun u ↦ H.Adj u y) < K * τ) := by
    ext y
    simp only [mem_biUnion, mem_range, bucketSet, mem_filter]
    exact ⟨fun ⟨_, _, hyB, hlt, _⟩ ↦ ⟨hyB, hlt⟩, fun ⟨hyB, hlt⟩ ↦
      ⟨#(S.filter fun u ↦ H.Adj u y) / τ, (Nat.div_lt_iff_lt_mul hτ).mpr hlt, hyB, hlt, rfl⟩⟩
  rw [← sum_biUnion hdisj, hbi]

private lemma bucketPhi_le_sum_bucketSet {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    {K τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (B S : Finset V) :
    bucketPhi H K τ θ B S ≤
      ((τ : ℝ) / (1 - θ)) * ∑ k ∈ Finset.range K, (#(bucketSet H K τ B S k) : ℝ) * θ ^ k := by
  have hsplit : bucketPhi H K τ θ B S =
      ∑ y ∈ B.filter (fun y ↦ #(S.filter fun u ↦ H.Adj u y) < K * τ),
        bucketPsi K τ θ #(S.filter fun u ↦ H.Adj u y) := by
    rw [bucketPhi, ← sum_filter_add_sum_filter_not B
      (fun y ↦ #(S.filter fun u ↦ H.Adj u y) < K * τ)]
    have hzero := sum_eq_zero (s := B.filter fun y ↦ ¬ #(S.filter fun u ↦ H.Adj u y) < K * τ)
      (f := fun y ↦ bucketPsi K τ θ #(S.filter fun u ↦ H.Adj u y))
      fun y hy ↦ by simp [bucketPsi, Finset.Ico_eq_empty (mem_filter.mp hy).2]
    rw [hzero, add_zero]
  rw [hsplit, ← sum_bucketSet_eq_sum_lt H hτ B S, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hterm : ∀ y ∈ bucketSet H K τ B S k,
      bucketPsi K τ θ #(S.filter fun u ↦ H.Adj u y) ≤ (τ : ℝ) * θ ^ k / (1 - θ) := fun y hy ↦ by
    have hge : k * τ ≤ #(S.filter fun u ↦ H.Adj u y) := by
      rw [← (mem_filter.mp hy).2.2, mul_comm]
      exact Nat.mul_div_le _ τ
    exact (bucketPsi_anti (K := K) hθ0 hge).trans (bucketPsi_mul_tau_le (K := K) hτ hθ0 hθ1 k)
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

private lemma bucketPhi_insert_le_self {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (K τ : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (B S : Finset V) (u : V) :
    bucketPhi H K τ θ B (insert u S) ≤ bucketPhi H K τ θ B S :=
  sum_le_sum fun _ _ ↦
    bucketPsi_anti hθ0 (card_le_card (filter_subset_filter _ (subset_insert u S)))

private lemma bucketPhi_sub_insert_eq {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {K τ : ℕ} (hτ : 1 ≤ τ) (θ : ℝ) (B S : Finset V) {u : V} (hu : u ∉ S) :
    bucketPhi H K τ θ B S - bucketPhi H K τ θ B (insert u S) =
      ∑ k ∈ Finset.range K, (#((bucketSet H K τ B S k).filter fun y ↦ H.Adj u y) : ℝ) * θ ^ k := by
  rw [bucketPhi, bucketPhi, ← sum_sub_distrib]
  have hterm : ∀ y ∈ B,
      bucketPsi K τ θ #(S.filter fun v ↦ H.Adj v y) -
        bucketPsi K τ θ #((insert u S).filter fun v ↦ H.Adj v y) =
      if #(S.filter fun v ↦ H.Adj v y) < K * τ then
        (if H.Adj u y then θ ^ (#(S.filter fun v ↦ H.Adj v y) / τ) else 0)
      else 0 := fun y _ ↦ by
    rw [filter_insert]
    by_cases hadj : H.Adj u y
    · simp only [hadj, ↓reduceIte]
      rw [card_insert_of_notMem fun h ↦ hu (mem_of_mem_filter u h), bucketPsi_sub_succ]
    · simp [hadj]
  rw [sum_congr rfl hterm, ← sum_filter, ← sum_bucketSet_eq_sum_lt H hτ B S]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk : ∀ y ∈ bucketSet H K τ B S k,
      (if H.Adj u y then θ ^ (#(S.filter fun v ↦ H.Adj v y) / τ) else 0) =
        if H.Adj u y then θ ^ k else 0 := fun y hy ↦ by rw [(mem_filter.mp hy).2.2]
  rw [sum_congr rfl hk, ← sum_filter, sum_const, nsmul_eq_mul]

private noncomputable def badNext {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (K τ : ℕ) (ε_H p d_H : ℝ) (A B S : Finset V) : Finset V :=
  (Finset.range K).biUnion fun k ↦
    if ε_H * (#B : ℝ) ≤ (#(bucketSet H K τ B S k) : ℝ) then
      A.filter fun u ↦ (#((bucketSet H K τ B S k).filter fun y ↦ H.Adj u y) : ℝ) <
        (d_H - ε_H) * p * (#(bucketSet H K τ B S k) : ℝ)
    else ∅

private lemma card_badNext_le {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {K τ : ℕ} {ε_H p d_H : ℝ} {A B : Finset V} (hp : 0 < p) (hε0 : 0 < ε_H) (hBne : B.Nonempty)
    (hd_eq : d_H = H.sparseDensity p A B) (hreg : H.IsSparseRegular ε_H p A B) (S : Finset V) :
    (#(badNext H K τ ε_H p d_H A B S) : ℝ) ≤ (K : ℝ) * ε_H * (#A : ℝ) := by
  let f : ℕ → Finset V := fun k ↦
    if ε_H * (#B : ℝ) ≤ (#(bucketSet H K τ B S k) : ℝ) then
      A.filter fun u ↦ (#((bucketSet H K τ B S k).filter fun y ↦ H.Adj u y) : ℝ) <
        (d_H - ε_H) * p * (#(bucketSet H K τ B S k) : ℝ)
    else ∅
  have hle_sum : (#(badNext H K τ ε_H p d_H A B S) : ℝ) ≤ ∑ k ∈ Finset.range K, (#(f k) : ℝ) := by
    change (#((Finset.range K).biUnion f) : ℝ) ≤ _
    exact_mod_cast card_biUnion_le
  refine hle_sum.trans ((sum_le_sum fun k _ ↦ ?_).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]))
  dsimp only [f]
  split_ifs with hBk
  · set Bk := bucketSet H K τ B S k
    set Ak := A.filter fun u ↦ (#(Bk.filter fun y ↦ H.Adj u y) : ℝ) < (d_H - ε_H) * p * (#Bk : ℝ)
    by_contra hAk_ge
    push Not at hAk_ge
    rcases eq_empty_or_nonempty A with rfl | hAne
    · simp [Ak] at hAk_ge
    have hAk_ne : Ak.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hε0 (Nat.cast_pos.mpr hAne.card_pos)).trans_le hAk_ge.le))
    have hBk_ne : Bk.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hε0 (Nat.cast_pos.mpr hBne.card_pos)).trans_le hBk))
    have hsum_lt : (#(H.interedges Ak Bk) : ℝ) < (#Ak : ℝ) * ((d_H - ε_H) * p * (#Bk : ℝ)) := by
      rw [card_interedges_eq_sum_right H Ak Bk, Nat.cast_sum]
      exact (sum_lt_sum_of_nonempty hAk_ne fun u hu ↦ (mem_filter.mp hu).2).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hm := (eq_div_iff hp.ne').mp (mul_sparseDensity_eq_div H p hAk_ne hBk_ne)
    have habs := isSparseRegular_iff.mp hreg Ak (filter_subset _ A) Bk (filter_subset _ B)
      hAk_ge.le hBk
    rw [← hd_eq, abs_le] at habs
    have hpAB : 0 < (#Ak : ℝ) * (#Bk : ℝ) * p :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hAk_ne.card_pos) (Nat.cast_pos.mpr hBk_ne.card_pos)) hp
    nlinarith
  · simp only [card_empty, Nat.cast_zero]
    positivity

private lemma bucketPhi_insert_le_good {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {K τ x : ℕ} {ε_H p d_H γ θ : ℝ} {A B S : Finset V} {u : V} (hτ : 1 ≤ τ)
    (hp : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hd_gt : γ < d_H) (hd_le : d_H ≤ 2) (hε0 : 0 < ε_H)
    (hε_γ : ε_H ≤ γ / 8) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε_err : ε_H ≤ (γ / 64) * (1 - θ) ^ 2 * (γ ^ 2 / 4) * θ ^ K)
    (hKτ_le : (K : ℝ) * (τ : ℝ) ≤ (d_H - γ / 4) * p * (x : ℝ)) (hx1 : 1 ≤ x)
    (hPhi_ge : (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K ≤ bucketPhi H K τ θ B S)
    (huA : u ∈ A) (huS : u ∉ S) (hugood : u ∉ badNext H K τ ε_H p d_H A B S) :
    bucketPhi H K τ θ B (insert u S) ≤
      (1 - (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ)) * bucketPhi H K τ θ B S := by
  set W : ℝ := ∑ k ∈ Finset.range K, (#(bucketSet H K τ B S k) : ℝ) * θ ^ k
  have h1θ : 0 < 1 - θ := by linarith
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  have hmul_W : (1 - θ) * bucketPhi H K τ θ B S ≤ (τ : ℝ) * W := by
    have h1 := mul_le_mul_of_nonneg_left (bucketPhi_le_sum_bucketSet H (K := K) hτ hθ0.le hθ1 B S)
      h1θ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h1θ.ne'] at h1
  have hW_ge : (1 - θ) * (γ ^ 2 / 4) * (#B : ℝ) * θ ^ K ≤ W := by
    have hlow := (mul_le_mul_of_nonneg_left hPhi_ge h1θ.le).trans hmul_W
    have hrew : (1 - θ) * ((γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K) =
        (τ : ℝ) * ((1 - θ) * (γ ^ 2 / 4) * (#B : ℝ) * θ ^ K) := by ring
    exact le_of_mul_le_mul_left (hrew ▸ hlow) hτ_pos
  have hdε_pos : 0 < d_H - ε_H := by linarith
  have hdrop_k : ∀ k ∈ Finset.range K,
      (d_H - ε_H) * p * ((#(bucketSet H K τ B S k) : ℝ) * θ ^ k) -
        ((d_H - ε_H) * p * ε_H * (#B : ℝ)) * θ ^ k ≤
        (#((bucketSet H K τ B S k).filter fun y ↦ H.Adj u y) : ℝ) * θ ^ k := fun k hk ↦ by
    rw [show (d_H - ε_H) * p * ((#(bucketSet H K τ B S k) : ℝ) * θ ^ k) -
        ((d_H - ε_H) * p * ε_H * (#B : ℝ)) * θ ^ k =
      ((d_H - ε_H) * p * (#(bucketSet H K τ B S k) : ℝ) -
        (d_H - ε_H) * p * ε_H * (#B : ℝ)) * θ ^ k by ring]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ0.le k)
    by_cases hBk : ε_H * (#B : ℝ) ≤ (#(bucketSet H K τ B S k) : ℝ)
    · have hnot : ¬ (#((bucketSet H K τ B S k).filter fun y ↦ H.Adj u y) : ℝ) <
          (d_H - ε_H) * p * (#(bucketSet H K τ B S k) : ℝ) := fun hlt ↦
        hugood (mem_biUnion.mpr ⟨k, hk, by simpa [badNext, hBk, huA] using hlt⟩)
      have hnn : 0 ≤ (d_H - ε_H) * p * ε_H * (#B : ℝ) := by positivity
      linarith [not_lt.mp hnot]
    · push Not at hBk
      have hp_pos : 0 < (d_H - ε_H) * p := by positivity
      exact (by nlinarith : (d_H - ε_H) * p * (#(bucketSet H K τ B S k) : ℝ) -
        (d_H - ε_H) * p * ε_H * (#B : ℝ) ≤ 0).trans (Nat.cast_nonneg _)
  have hsum_θ : ∑ k ∈ Finset.range K, θ ^ k ≤ 1 / (1 - θ) := by
    rw [Finset.range_eq_Ico]
    simpa using sum_Ico_pow_le_div hθ0.le hθ1 0 K
  have hdrop : (d_H - ε_H) * p * (1 - γ / 64) * W ≤
      bucketPhi H K τ θ B S - bucketPhi H K τ θ B (insert u S) := by
    rw [bucketPhi_sub_insert_eq H hτ θ B S huS]
    have h1 := sum_le_sum hdrop_k
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
    have herr_B : ε_H * (#B : ℝ) * ∑ k ∈ Finset.range K, θ ^ k ≤ (γ / 64) * W := by
      calc ε_H * (#B : ℝ) * ∑ k ∈ Finset.range K, θ ^ k
          ≤ ((γ / 64) * (1 - θ) ^ 2 * (γ ^ 2 / 4) * θ ^ K) * (#B : ℝ) *
              ∑ k ∈ Finset.range K, θ ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_err (Nat.cast_nonneg _))
              (sum_nonneg fun _ _ ↦ pow_nonneg hθ0.le _)
        _ ≤ ((γ / 64) * (1 - θ) ^ 2 * (γ ^ 2 / 4) * θ ^ K) * (#B : ℝ) * (1 / (1 - θ)) :=
            mul_le_mul_of_nonneg_left hsum_θ (by positivity)
        _ = (γ / 64) * ((1 - θ) * (γ ^ 2 / 4) * (#B : ℝ) * θ ^ K) := by field_simp
        _ ≤ (γ / 64) * W := mul_le_mul_of_nonneg_left hW_ge (by positivity)
    linarith [mul_le_mul_of_nonneg_left herr_B (mul_pos hdε_pos hp).le]
  have hratio1 : (1 + γ / 16) * (d_H - γ / 4) ≤ d_H - ε_H := by nlinarith
  have hratio2 : 1 + γ / 32 ≤ (1 + γ / 16) * (1 - γ / 64) := by nlinarith
  have h164 : 0 ≤ 1 - γ / 64 := by linarith
  have hc_le : (1 + γ / 32) * (K : ℝ) / (x : ℝ) ≤ (d_H - ε_H) * (1 - γ / 64) * p / (τ : ℝ) := by
    rw [div_le_div_iff₀ hx_pos hτ_pos]
    calc (1 + γ / 32) * (K : ℝ) * (τ : ℝ)
        ≤ ((1 + γ / 16) * (1 - γ / 64)) * ((d_H - γ / 4) * p * (x : ℝ)) := by
          simpa [mul_assoc] using mul_le_mul hratio2 hKτ_le (by positivity) (by positivity)
      _ = ((1 + γ / 16) * (d_H - γ / 4)) * ((1 - γ / 64) * p * (x : ℝ)) := by ring
      _ ≤ (d_H - ε_H) * (1 - γ / 64) * p * (x : ℝ) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hratio1 (by positivity)
  have hPhi_nn : 0 ≤ (1 - θ) * bucketPhi H K τ θ B S :=
    mul_nonneg h1θ.le ((show 0 ≤ (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K by positivity).trans
      hPhi_ge)
  have hW_phi : (1 - θ) * bucketPhi H K τ θ B S / (τ : ℝ) ≤ W :=
    (div_le_iff₀ hτ_pos).mpr (by linarith)
  have hK_step : (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ) * bucketPhi H K τ θ B S ≤
      (d_H - ε_H) * p * (1 - γ / 64) * W :=
    calc (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ) * bucketPhi H K τ θ B S
        = ((1 + γ / 32) * (K : ℝ) / (x : ℝ)) * ((1 - θ) * bucketPhi H K τ θ B S) := by ring
      _ ≤ ((d_H - ε_H) * (1 - γ / 64) * p / (τ : ℝ)) * ((1 - θ) * bucketPhi H K τ θ B S) :=
          mul_le_mul_of_nonneg_right hc_le hPhi_nn
      _ = (d_H - ε_H) * p * (1 - γ / 64) * ((1 - θ) * bucketPhi H K τ θ B S / (τ : ℝ)) := by ring
      _ ≤ (d_H - ε_H) * p * (1 - γ / 64) * W :=
          mul_le_mul_of_nonneg_left hW_phi (by positivity)
  linarith

private noncomputable def badSteps {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (K τ : ℕ) (ε_H p d_H : ℝ) (A B : Finset V) : ∀ m : ℕ, (Fin m → V) → ℕ
  | 0, _ => 0
  | m + 1, g => badSteps H K τ ε_H p d_H A B m (g ∘ Fin.castSucc) +
      if g (Fin.last m) ∈ badNext H K τ ε_H p d_H A B (Finset.univ.image (g ∘ Fin.castSucc)) then 1
      else 0

private lemma badSteps_le {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (K τ : ℕ) (ε_H p d_H : ℝ) (A B : Finset V) :
    ∀ (m : ℕ) (g : Fin m → V), badSteps H K τ ε_H p d_H A B m g ≤ m
  | 0, _ => Nat.zero_le 0
  | m + 1, g => by
    dsimp only [badSteps]
    have hprev := badSteps_le H K τ ε_H p d_H A B m (g ∘ Fin.castSucc)
    split_ifs
    · omega
    · omega

private lemma image_univ_fin_succ {V : Type*} [DecidableEq V] {m : ℕ} (g : Fin (m + 1) → V) :
    (Finset.univ : Finset (Fin (m + 1))).image g =
      insert (g (Fin.last m)) ((Finset.univ : Finset (Fin m)).image (g ∘ Fin.castSucc)) := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_insert, Function.comp_apply]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun hv ↦ ⟨Fin.last m, hv.symm⟩)
    fun ⟨j, hj⟩ ↦ ⟨Fin.castSucc j, hj⟩⟩
  revert hi
  exact Fin.lastCases (fun hi ↦ Or.inl hi.symm) (fun j hj ↦ Or.inr ⟨j, hj⟩) i

private lemma bucketPhi_image_le {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {K τ x : ℕ} {ε_H p d_H γ θ : ℝ} {A B : Finset V} (hK1 : 1 ≤ K)
    (hτ : 1 ≤ τ) (hp : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hd_gt : γ < d_H) (hd_le : d_H ≤ 2)
    (hε0 : 0 < ε_H) (hε_γ : ε_H ≤ γ / 8) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε_err : ε_H ≤ (γ / 64) * (1 - θ) ^ 2 * (γ ^ 2 / 4) * θ ^ K)
    (hKτ_le : (K : ℝ) * (τ : ℝ) ≤ (d_H - γ / 4) * p * (x : ℝ)) (hx1 : 1 ≤ x)
    (hKx : 4 * (K : ℝ) ≤ (x : ℝ)) :
    ∀ (m : ℕ) (g : Fin m → V), (∀ i : Fin m, g i ∈ A) → Function.Injective g →
      (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K ≤
        bucketPhi H K τ θ B ((Finset.univ : Finset (Fin m)).image g) →
      bucketPhi H K τ θ B ((Finset.univ : Finset (Fin m)).image g) ≤
        (1 - (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ)) ^
          (m - badSteps H K τ ε_H p d_H A B m g) * bucketPhi H K τ θ B ∅
  | 0, _, _, _, _ => by simp
  | m + 1, g, hgA, hginj, hPhi_m => by
    have hz_lt1 : (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ) < 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hx1)]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have h132 : (1 + γ / 32) * (1 - θ) ≤ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h132 hK_pos.le]
    set g' : Fin m → V := g ∘ Fin.castSucc
    set S' : Finset V := (Finset.univ : Finset (Fin m)).image g'
    set u : V := g (Fin.last m)
    have himg : (Finset.univ : Finset (Fin (m + 1))).image g = insert u S' := image_univ_fin_succ g
    have hu_notMem : u ∉ S' := fun hmem ↦ by
      rcases mem_image.mp hmem with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i (hginj hi)
    have hPhi_prev_ge : (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K ≤ bucketPhi H K τ θ B S' :=
      (himg ▸ hPhi_m).trans (bucketPhi_insert_le_self H K τ hθ0.le B S' u)
    have hIH := bucketPhi_image_le H hK1 hτ hp hγ0 hγ1 hd_gt hd_le hε0 hε_γ hθ0 hθ1 hε_err hKτ_le
      hx1 hKx m g' (fun i ↦ hgA (Fin.castSucc i))
      (hginj.comp (Fin.castSucc_injective m)) hPhi_prev_ge
    have hbs_m := badSteps_le H K τ ε_H p d_H A B m g'
    rw [himg]
    dsimp only [badSteps]
    split_ifs with hubad
    · rw [show m + 1 - (badSteps H K τ ε_H p d_H A B m g' + 1) =
        m - badSteps H K τ ε_H p d_H A B m g' by omega]
      exact (bucketPhi_insert_le_self H K τ hθ0.le B S' u).trans hIH
    · rw [add_zero, show m + 1 - badSteps H K τ ε_H p d_H A B m g' =
        (m - badSteps H K τ ε_H p d_H A B m g') + 1 by omega, pow_succ', mul_assoc]
      exact (bucketPhi_insert_le_good H hτ hp hγ0 hγ1 hd_gt hd_le hε0 hε_γ hθ0 hθ1
        hε_err hKτ_le hx1 hPhi_prev_ge (hgA (Fin.last m)) hu_notMem hubad).trans
        (mul_le_mul_of_nonneg_left hIH (by linarith))

private lemma bucketPhi_ge_of_bLow {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    {K τ x : ℕ} {p d_H γ θ : ℝ} {B X : Finset V} (hp : 0 < p) (hγ0 : 0 < γ) (hd_le : d_H ≤ 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK1 : 1 ≤ K) (hτ1 : 1 ≤ τ) (hx1 : 1 ≤ x)
    (hK_16γ : 16 / γ ≤ (K : ℝ)) (hMx : 8 * (K : ℝ) / γ ≤ p * (x : ℝ))
    (hKτ_le : (K : ℝ) * (τ : ℝ) ≤ (d_H - γ / 4) * p * (x : ℝ))
    (hKτ_gt : (d_H - γ / 4) * p * (x : ℝ) - (K : ℝ) < (K : ℝ) * (τ : ℝ))
    (hbLow : (γ ^ 2 / 4) * (#B : ℝ) ≤ (#(bLow H p d_H γ x B X) : ℝ)) :
    (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K ≤ bucketPhi H K τ θ B X := by
  calc (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * θ ^ K
      ≤ (#(bLow H p d_H γ x B X) : ℝ) * ((τ : ℝ) * θ ^ K) := by
        have hnn : 0 ≤ (τ : ℝ) * θ ^ K := by positivity
        nlinarith
    _ = ∑ _y ∈ bLow H p d_H γ x B X, ((τ : ℝ) * θ ^ K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ bLow H p d_H γ x B X, bucketPsi K τ θ #(X.filter fun u ↦ H.Adj u y) := by
        refine sum_le_sum fun y hy ↦ bucketPsi_ge_of_le_pred hK1 hτ1 hθ0 hθ1 ?_
        have hy_lt := ((mem_bLow_iff H).mp hy).2
        have hK_px : (K : ℝ) ≤ (γ / 8) * (p * (x : ℝ)) := by linarith [(div_le_iff₀ hγ0).mp hMx]
        have hτ_px : (τ : ℝ) ≤ (γ / 8) * (p * (x : ℝ)) := by
          have hτ_2 : (K : ℝ) * (τ : ℝ) ≤ 2 * (p * (x : ℝ)) := hKτ_le.trans (by nlinarith)
          have hK16 : 16 ≤ (K : ℝ) * γ := (div_le_iff₀ hγ0).mp hK_16γ
          have hx_pos : 0 < p * (x : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hK16 hx_pos.le,
            mul_le_mul_of_nonneg_left hτ_2 hγ0.le]
        have hpred_gt : (d_H - γ / 2) * p * (x : ℝ) < (((K - 1) * τ : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hK1, Nat.cast_one]
          linarith
        exact (Nat.cast_le (α := ℝ)).mp (hy_lt.trans hpred_gt).le
    _ ≤ bucketPhi H K τ θ B X := sum_le_sum_of_subset_of_nonneg (bLow_subset H p d_H γ x B X)
        fun _ _ _ ↦ bucketPsi_nonneg hθ0 _

private lemma badSteps_ge_of_bLow {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {K τ x : ℕ} {ε_H p d_H γ : ℝ} {A B : Finset V} {g : Fin x → V}
    (hp : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hd_gt : γ < d_H) (hd_le : d_H ≤ 2)
    (hε0 : 0 < ε_H) (hε_γ : ε_H ≤ γ / 8) (hK1 : 1 ≤ K)
    (hK_large : (512 / γ ^ 3) / (γ / 128) ^ 2 + 16 ≤ (K : ℝ)) (hMx : 8 * (K : ℝ) / γ ≤ p * (x : ℝ))
    (hτ_def : τ = ⌊(d_H - γ / 4) * p * (x : ℝ) / (K : ℝ)⌋₊)
    (hε_err : ε_H ≤ (γ / 64) * (γ / 128) ^ 2 * (γ ^ 2 / 4) * (1 - γ / 128) ^ K)
    (hx1 : 1 ≤ x) (hBne : B.Nonempty) (hgA : ∀ i : Fin x, g i ∈ A) (hginj : Function.Injective g)
    (hbLow : (γ ^ 2 / 4) * (#B : ℝ) ≤
      (#(bLow H p d_H γ x B ((Finset.univ : Finset (Fin x)).image g)) : ℝ)) :
    ⌈(γ / 128) * (x : ℝ)⌉₊ ≤ badSteps H K τ ε_H p d_H A B x g := by
  let θ : ℝ := 1 - γ / 128
  have hθ_eq : θ = 1 - γ / 128 := rfl
  let δ₀ : ℝ := γ / 128
  have hδ₀_eq : δ₀ = γ / 128 := rfl
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have h1θ : 1 - θ = γ / 128 := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hγ3_le : γ ^ 3 ≤ γ := by simpa using pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 1 ≤ 3)
  have hK_16γ : 16 / γ ≤ (K : ℝ) := by
    have h1 : 16 / γ ≤ 512 / γ ^ 3 := (div_le_div_iff₀ hγ0 (by positivity)).mpr (by nlinarith)
    have h2 : 512 / γ ^ 3 ≤ (512 / γ ^ 3) / (γ / 128) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (by positivity) (by nlinarith))
    linarith
  have hKx : 4 * (K : ℝ) ≤ (x : ℝ) :=
    ((le_div_iff₀ hγ0).mpr (by nlinarith) : 4 * (K : ℝ) ≤ 8 * (K : ℝ) / γ).trans
      (hMx.trans (mul_le_of_le_one_left (Nat.cast_nonneg x) hp1))
  have hd4_pos : 0 < d_H - γ / 4 := by linarith
  have hquot_ge : 6 ≤ (d_H - γ / 4) * p * (x : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    have h1 := mul_le_mul (show 3 * γ / 4 ≤ d_H - γ / 4 by linarith) hMx (by positivity) hd4_pos.le
    have h2 : (3 * γ / 4) * (8 * (K : ℝ) / γ) = 6 * (K : ℝ) := by
      field_simp
      ring
    linarith
  have hτ1 : 1 ≤ τ := hτ_def ▸ Nat.le_floor (by linarith)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ1
  have hKτ_le : (K : ℝ) * (τ : ℝ) ≤ (d_H - γ / 4) * p * (x : ℝ) := by
    rw [hτ_def, mul_comm]
    exact (le_div_iff₀ hK_pos).mp
      (Nat.floor_le (show (0 : ℝ) ≤ (d_H - γ / 4) * p * (x : ℝ) / (K : ℝ) by positivity))
  have hKτ_gt : (d_H - γ / 4) * p * (x : ℝ) - (K : ℝ) < (K : ℝ) * (τ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((d_H - γ / 4) * p * (x : ℝ) / (K : ℝ))
    rw [← hτ_def, div_lt_iff₀ hK_pos] at hlt
    linarith
  have hPhi_X_ge := bucketPhi_ge_of_bLow H hp hγ0 hd_le hθ0.le hθ1.le hK1 hτ1 hx1
    hK_16γ hMx hKτ_le hKτ_gt hbLow
  by_contra hbad_lt
  set g_cnt : ℕ := x - badSteps H K τ ε_H p d_H A B x g
  have hg_cnt_gt : (1 - δ₀) * (x : ℝ) < (g_cnt : ℝ) := by
    have hsum_gx : (g_cnt : ℝ) + (badSteps H K τ ε_H p d_H A B x g : ℝ) = (x : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (badSteps_le H K τ ε_H p d_H A B x g)
    linarith [show (badSteps H K τ ε_H p d_H A B x g : ℝ) < δ₀ * (x : ℝ) from
      Nat.lt_ceil.mp (not_le.mp hbad_lt)]
  have hPhi_upper := bucketPhi_image_le H hK1 hτ1 hp hγ0 hγ1 hd_gt hd_le hε0 hε_γ hθ0 hθ1
    (by rwa [h1θ]) hKτ_le hx1 hKx x g hgA hginj hPhi_X_ge
  let z : ℝ := (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ)
  have hz_eq : z = (1 + γ / 32) * (1 - θ) * (K : ℝ) / (x : ℝ) := rfl
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  have hz_pos : 0 < z := by positivity
  have hz_lt1 : z < 1 := by
    rw [hz_eq, div_lt_iff₀ hx_pos]
    have h2 : (1 + γ / 32) * (1 - θ) ≤ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 hK_pos.le]
  have hexp_z : (1 - z) ^ g_cnt ≤ Real.exp (-(g_cnt : ℝ) * z) := by
    refine (show (1 - z) ^ g_cnt ≤ (Real.exp (-z)) ^ g_cnt from
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-z)]) g_cnt).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hexp_θ : Real.exp (-(K : ℝ) * ((1 - θ) / θ)) ≤ θ ^ K := by
    have hθ_ge : Real.exp (-((1 - θ) / θ)) ≤ θ := by
      have h1 : (1 - θ) / θ + 1 = θ⁻¹ := by
        rw [← one_div]
        field_simp
        ring
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hθ0]
      linarith [Real.add_one_le_exp ((1 - θ) / θ)]
    exact (show Real.exp (-(K : ℝ) * ((1 - θ) / θ)) = (Real.exp (-((1 - θ) / θ))) ^ K by
      rw [← Real.exp_natCast_mul]
      ring_nf) ▸ pow_le_pow_left₀ (Real.exp_pos _).le hθ_ge K
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hcomb1 : (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * Real.exp (-(K : ℝ) * ((1 - θ) / θ)) ≤
      Real.exp (-(g_cnt : ℝ) * z) * ((#B : ℝ) * (τ : ℝ) / (1 - θ)) :=
    ((mul_le_mul_of_nonneg_left hexp_θ (by positivity)).trans hPhi_X_ge).trans
      (hPhi_upper.trans (mul_le_mul hexp_z (bucketPhi_empty_le H (K := K) hτ1 hθ0.le hθ1 B)
        (sum_nonneg fun _ _ ↦ bucketPsi_nonneg hθ0.le _) (Real.exp_pos _).le))
  have hgz_gt : (1 - δ₀) * (1 + γ / 32) * (1 - θ) * (K : ℝ) < (g_cnt : ℝ) * z := by
    have hz_id : (1 - δ₀) * (1 + γ / 32) * (1 - θ) * (K : ℝ) = ((1 - δ₀) * (x : ℝ)) * z := by
      rw [hz_eq]
      field_simp
    exact hz_id ▸ mul_lt_mul_of_pos_right hg_cnt_gt hz_pos
  have hpoly : 1 + γ / 128 < (1 - δ₀) * (1 + γ / 32) * θ := by
    rw [hδ₀_eq, hθ_eq]
    have hid : (1 - γ / 128) * (1 + γ / 32) * (1 - γ / 128) - (1 + γ / 128) =
        (γ / 524288) * (4096 - 224 * γ + γ ^ 2) := by ring
    linarith only [hid, mul_pos (show 0 < γ / 524288 by positivity)
      (show 0 < 4096 - 224 * γ + γ ^ 2 by linarith only [hγ1, sq_nonneg γ])]
  have hdiv_θ : 1 / θ + γ / 128 < (1 - δ₀) * (1 + γ / 32) := by
    linarith only [(div_lt_iff₀ hθ0).mpr hpoly, add_div (1 : ℝ) (γ / 128) θ,
      (show γ / 128 ≤ (γ / 128) / θ from
        (le_div_iff₀ hθ0).mpr (mul_le_of_le_one_right (by positivity) hθ1.le))]
  have hexp_arg : (γ / 128) ^ 2 * (K : ℝ) < (g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ) := by
    have hm := mul_lt_mul_of_pos_right hdiv_θ (mul_pos h1θ_pos hK_pos)
    have hl : (1 / θ + γ / 128) * ((1 - θ) * (K : ℝ)) =
        (K : ℝ) * ((1 - θ) / θ) + (γ / 128) ^ 2 * (K : ℝ) := by
      rw [h1θ]
      ring
    linarith only [hm, hl, hgz_gt]
  have hK_big : 1 / ((γ ^ 2 / 4) * (1 - θ)) < (γ / 128) ^ 2 * (K : ℝ) := by
    rw [h1θ]
    have hrew1 : 1 / ((γ ^ 2 / 4) * (γ / 128)) = 512 / γ ^ 3 := by
      field_simp
      ring
    have hsq_pos : 0 < (γ / 128) ^ 2 := by positivity
    have hmul_K := mul_le_mul_of_nonneg_left hK_large hsq_pos.le
    rw [mul_add, mul_div_cancel₀ _ hsq_pos.ne'] at hmul_K
    linarith only [hrew1, hmul_K, show 0 < (γ / 128) ^ 2 * 16 by positivity]
  have hexp_gt : 1 / ((γ ^ 2 / 4) * (1 - θ)) <
      Real.exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ)) := by
    linarith only [hK_big, hexp_arg,
      Real.add_one_le_exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ))]
  have hprod_gt := mul_lt_mul_of_pos_left hexp_gt (show 0 < (γ ^ 2 / 4) * (1 - θ) by positivity)
  rw [mul_one_div_cancel (by positivity)] at hprod_gt
  have hmul_R := mul_lt_mul_of_pos_right hprod_gt
    (show 0 < Real.exp (-(g_cnt : ℝ) * z) * ((#B : ℝ) * (τ : ℝ) / (1 - θ)) by positivity)
  have hexp_cancel : Real.exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ)) *
      Real.exp (-(g_cnt : ℝ) * z) = Real.exp (-(K : ℝ) * ((1 - θ) / θ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrhs_R : ((γ ^ 2 / 4) * (1 - θ) * Real.exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ))) *
      (Real.exp (-(g_cnt : ℝ) * z) * ((#B : ℝ) * (τ : ℝ) / (1 - θ))) =
      (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * Real.exp (-(K : ℝ) * ((1 - θ) / θ)) :=
    calc ((γ ^ 2 / 4) * (1 - θ) * Real.exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ))) *
          (Real.exp (-(g_cnt : ℝ) * z) * ((#B : ℝ) * (τ : ℝ) / (1 - θ)))
        = (γ ^ 2 / 4) * (Real.exp ((g_cnt : ℝ) * z - (K : ℝ) * ((1 - θ) / θ)) *
            Real.exp (-(g_cnt : ℝ) * z)) * ((1 - θ) * ((#B : ℝ) * (τ : ℝ) / (1 - θ))) := by ring
      _ = (γ ^ 2 / 4) * (#B : ℝ) * (τ : ℝ) * Real.exp (-(K : ℝ) * ((1 - θ) / θ)) := by
          rw [hexp_cancel, mul_div_cancel₀ _ h1θ_pos.ne']
          ring
  linarith only [hcomb1, hmul_R, hrhs_R]

private lemma card_badTuples_le {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {K τ : ℕ} {ε_H p d_H : ℝ} {A B : Finset V} (hp : 0 < p) (hε0 : 0 < ε_H) (hBne : B.Nonempty)
    (hd_eq : d_H = H.sparseDensity p A B) (hreg : H.IsSparseRegular ε_H p A B) :
    ∀ (m r : ℕ), (#((Fintype.piFinset fun _ : Fin m ↦ A).filter fun g ↦
        r ≤ badSteps H K τ ε_H p d_H A B m g) : ℝ) ≤
      (m.choose r : ℝ) * ((K : ℝ) * ε_H) ^ r * (#A : ℝ) ^ m
  | m, 0 => by
    have hle := card_le_card (filter_subset (fun g ↦ 0 ≤ badSteps H K τ ε_H p d_H A B m g)
      (Fintype.piFinset fun _ : Fin m ↦ A))
    rw [Fintype.card_piFinset_const] at hle
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact_mod_cast hle
  | 0, r + 1 => by
    have hemp : ((Fintype.piFinset fun _ : Fin 0 ↦ A).filter fun g ↦
        r + 1 ≤ badSteps H K τ ε_H p d_H A B 0 g) = ∅ := by
      ext g
      simp [badSteps]
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  | m + 1, r + 1 => by
    let Tm : ℕ → Finset (Fin m → V) := fun s ↦
      (Fintype.piFinset fun _ : Fin m ↦ A).filter fun g' ↦ s ≤ badSteps H K τ ε_H p d_H A B m g'
    let Tsucc := (Fintype.piFinset fun _ : Fin (m + 1) ↦ A).filter fun g ↦
      r + 1 ≤ badSteps H K τ ε_H p d_H A B (m + 1) g
    let P1 : Finset ((Fin m → V) × V) := Tm (r + 1) ×ˢ A
    let nextSet : (Fin m → V) → Finset V := fun g' ↦
      badNext H K τ ε_H p d_H A B ((Finset.univ : Finset (Fin m)).image g')
    let P2 : Finset ((Fin m → V) × V) := (Tm r).biUnion fun g' ↦ (nextSet g').image fun u ↦ (g', u)
    let φ : (Fin (m + 1) → V) → (Fin m → V) × V := fun g ↦ (g ∘ Fin.castSucc, g (Fin.last m))
    have hφ_inj : Function.Injective φ := fun g₁ g₂ heq ↦
      funext (Fin.lastCases (Prod.ext_iff.mp heq).2 fun j ↦ congrFun (Prod.ext_iff.mp heq).1 j)
    have himg_sub : Tsucc.image φ ⊆ P1 ∪ P2 := fun _ hp_mem ↦ by
      rcases mem_image.mp hp_mem with ⟨g, hg, rfl⟩
      rcases mem_filter.mp hg with ⟨hgA, hgbad⟩
      rw [Fintype.mem_piFinset] at hgA
      have hg'A : g ∘ Fin.castSucc ∈ Fintype.piFinset fun _ : Fin m ↦ A :=
        Fintype.mem_piFinset.mpr fun j ↦ hgA (Fin.castSucc j)
      dsimp only [badSteps] at hgbad
      split_ifs at hgbad with hub
      · exact mem_union_right _ (mem_biUnion.mpr ⟨g ∘ Fin.castSucc,
          mem_filter.mpr ⟨hg'A, by omega⟩, mem_image.mpr ⟨g (Fin.last m), hub, rfl⟩⟩)
      · rw [add_zero] at hgbad
        exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hg'A, hgbad⟩, hgA (Fin.last m)⟩)
    have hcard_succ : (#Tsucc : ℝ) ≤ (#P1 : ℝ) + (#P2 : ℝ) := by
      exact_mod_cast (card_image_of_injective Tsucc hφ_inj).symm.trans_le
        ((card_le_card himg_sub).trans (card_union_le P1 P2))
    have hP1_le : (#P1 : ℝ) ≤
        (m.choose (r + 1) : ℝ) * ((K : ℝ) * ε_H) ^ (r + 1) * (#A : ℝ) ^ (m + 1) := by
      rw [card_product, Nat.cast_mul, pow_succ (#A : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (card_badTuples_le H (K := K) (τ := τ) hp hε0 hBne hd_eq hreg m (r + 1)) (Nat.cast_nonneg _)
    have hP2_le : (#P2 : ℝ) ≤
        (m.choose r : ℝ) * ((K : ℝ) * ε_H) ^ (r + 1) * (#A : ℝ) ^ (m + 1) := by
      have hbn : ∑ g' ∈ Tm r, (#((nextSet g').image fun u ↦ (g', u)) : ℝ) ≤
          (#(Tm r) : ℝ) * ((K : ℝ) * ε_H * (#A : ℝ)) :=
        (sum_le_sum fun g' _ ↦ (Nat.cast_le.mpr card_image_le).trans
          (card_badNext_le H hp hε0 hBne hd_eq hreg _)).trans_eq (by rw [sum_const, nsmul_eq_mul])
      exact (((Nat.cast_le.mpr card_biUnion_le).trans_eq (Nat.cast_sum _ _)).trans hbn).trans
        ((mul_le_mul_of_nonneg_right (card_badTuples_le H (K := K) (τ := τ) hp hε0 hBne hd_eq hreg
          m r) (by positivity)).trans_eq (by ring))
    have hpascal : (m.choose (r + 1) : ℝ) + (m.choose r : ℝ) = ((m + 1).choose (r + 1) : ℝ) := by
      rw [add_comm]
      exact_mod_cast (Nat.choose_succ_succ m r).symm
    refine (hcard_succ.trans (add_le_add hP1_le hP2_le)).trans_eq ?_
    rw [← hpascal]
    ring

private lemma exists_eps_card_lowerViolating_le {γ ρ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hρ0 : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    ∃ ε_H : ℝ, 0 < ε_H ∧ ε_H ≤ γ / 4 ∧ ∃ M_x : ℝ, 1 ≤ M_x ∧
      ∀ {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {p : ℝ},
        0 < p → p ≤ 1 → ∀ {A B : Finset V}, B.Nonempty →
          H.IsSparseRegular ε_H p A B → H.sparseDensity p A B ≤ 2 →
          ∀ {x : ℕ}, 1 ≤ x → 2 * x ≤ #A → M_x ≤ p * (x : ℝ) → ∀ (LowBad : Finset (Finset V)),
            (∀ X ∈ LowBad, X ∈ A.powersetCard x ∧ ∃ Y ⊆ B, γ * (#B : ℝ) ≤ (#Y : ℝ) ∧
              H.sparseDensity p X Y < H.sparseDensity p A B - γ) →
            (#LowBad : ℝ) ≤ ρ ^ x * ((#A).choose x : ℝ) := by
  let K : ℕ := ⌈(512 / γ ^ 3) / (γ / 128) ^ 2⌉₊ + 16
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 16) (Nat.le_add_left 16 _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_large : (512 / γ ^ 3) / (γ / 128) ^ 2 + 16 ≤ (K : ℝ) := by
    dsimp only [K]
    push_cast
    linarith [Nat.le_ceil ((512 / γ ^ 3) / (γ / 128) ^ 2)]
  let m₀ : ℕ := ⌈1 / (γ / 128)⌉₊
  have hθ_pos : 0 < 1 - γ / 128 := by linarith
  let ε_err : ℝ := (γ / 64) * (γ / 128) ^ 2 * (γ ^ 2 / 4) * (1 - γ / 128) ^ K
  let ε_cnt : ℝ := (ρ / 4) ^ m₀ / (K : ℝ)
  let ε_H : ℝ := min (γ / 8) (min ε_err ε_cnt)
  have hε0 : 0 < ε_H := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hMx1 : 1 ≤ 8 * (K : ℝ) / γ := (le_div_iff₀ hγ0).mpr (by
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith)
  refine ⟨ε_H, hε0, (min_le_left _ _).trans (by linarith), 8 * (K : ℝ) / γ, hMx1, ?_⟩
  intro V _ H _ p hp hp1 A B hBne hreg hd2 x hx1 hxA hMx_px LowBad hLowBad
  set d_H : ℝ := H.sparseDensity p A B
  by_cases hdγ : d_H ≤ γ
  · have hemp : LowBad = ∅ := eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
      rcases (hLowBad X hX).2 with ⟨Y, _, _, hlt⟩
      linarith [H.sparseDensity_nonneg hp.le X Y]
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  push Not at hdγ
  let τ : ℕ := ⌊(d_H - γ / 4) * p * (x : ℝ) / (K : ℝ)⌋₊
  let r₀ : ℕ := ⌈(γ / 128) * (x : ℝ)⌉₊
  let injX : Finset V → Finset (Fin x → V) := fun X ↦
    (Fintype.piFinset fun _ : Fin x ↦ X).filter Function.Injective
  let Tbad := (Fintype.piFinset fun _ : Fin x ↦ A).filter fun g ↦
    r₀ ≤ badSteps H K τ ε_H p d_H A B x g
  have himg_eq : ∀ {X : Finset V} {g : Fin x → V},
      X ∈ A.powersetCard x → g ∈ injX X → (Finset.univ : Finset (Fin x)).image g = X :=
    fun hXp hgX ↦ eq_of_subset_of_card_le
      (image_subset_iff.mpr fun i _ ↦ Fintype.mem_piFinset.mp (mem_filter.mp hgX).1 i)
      (by rw [(mem_powersetCard.mp hXp).2, card_image_of_injective _ (mem_filter.mp hgX).2,
        card_univ, Fintype.card_fin])
  have hdisj : Set.PairwiseDisjoint (LowBad : Set (Finset V)) injX :=
    fun X₁ hX₁ X₂ hX₂ hne ↦ Finset.disjoint_left.mpr fun _ hg₁ hg₂ ↦
      hne ((himg_eq (hLowBad X₁ hX₁).1 hg₁).symm.trans (himg_eq (hLowBad X₂ hX₂).1 hg₂))
  have hsub_T : LowBad.biUnion injX ⊆ Tbad := fun g hg ↦ by
    rcases mem_biUnion.mp hg with ⟨X, hXL, hgX⟩
    obtain ⟨hXp, ⟨Y, hYB, hYc, hYlt⟩⟩ := hLowBad X hXL
    rcases mem_powersetCard.mp hXp with ⟨hXA, hXc⟩
    rcases mem_filter.mp hgX with ⟨hgpi, hginj⟩
    have hgA : ∀ i : Fin x, g i ∈ A := fun i ↦ hXA (Fintype.mem_piFinset.mp hgpi i)
    have hbLow := (himg_eq hXp hgX) ▸ card_bLow_ge H hp hγ0 hdγ hd2 hx1 hXc hBne hYB hYc hYlt
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hgA,
      badSteps_ge_of_bLow H hp hp1 hγ0 hγ1 hdγ hd2 hε0 (min_le_left _ _) hK1 hK_large hMx_px rfl
        ((min_le_right (γ / 8) (min ε_err ε_cnt)).trans (min_le_left ε_err ε_cnt))
        hx1 hBne hgA hginj hbLow⟩
  have hmul_card : #LowBad * x.factorial ≤ #Tbad := by
    have hbi_eq : #(LowBad.biUnion injX) = #LowBad * x.factorial := by
      rw [card_biUnion hdisj, sum_congr rfl fun X hX ↦
        card_piFinset_filter_injective x (mem_powersetCard.mp (hLowBad X hX).1).2,
        sum_const, smul_eq_mul]
    exact hbi_eq ▸ card_le_card hsub_T
  have hT_bound := card_badTuples_le H (K := K) (τ := τ) hp hε0 hBne rfl hreg x r₀
  have hch_2 : (x.choose r₀ : ℝ) ≤ (2 : ℝ) ^ x := by exact_mod_cast Nat.choose_le_two_pow x r₀
  have hpow_A : (#A : ℝ) ^ x ≤ (2 : ℝ) ^ x * ((x.factorial : ℝ) * ((#A).choose x : ℝ)) := by
    exact_mod_cast pow_le_two_pow_mul_factorial_choose hxA
  have hLow_step : (#LowBad : ℝ) ≤ (4 : ℝ) ^ x * ((K : ℝ) * ε_H) ^ r₀ * ((#A).choose x : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.factorial_pos x))
    calc (#LowBad : ℝ) * (x.factorial : ℝ) ≤ (#Tbad : ℝ) := by exact_mod_cast hmul_card
      _ ≤ (x.choose r₀ : ℝ) * ((K : ℝ) * ε_H) ^ r₀ * (#A : ℝ) ^ x := hT_bound
      _ ≤ (2 : ℝ) ^ x * ((K : ℝ) * ε_H) ^ r₀ *
            ((2 : ℝ) ^ x * ((x.factorial : ℝ) * ((#A).choose x : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hch_2 (by positivity)) hpow_A
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ x * (2 : ℝ) ^ x) * ((K : ℝ) * ε_H) ^ r₀ *
            ((#A).choose x : ℝ) * (x.factorial : ℝ) := by ring
      _ = ((4 : ℝ) ^ x * ((K : ℝ) * ε_H) ^ r₀ * ((#A).choose x : ℝ)) * (x.factorial : ℝ) := by
          rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_assoc]
  have hKε_le : (K : ℝ) * ε_H ≤ (ρ / 4) ^ m₀ := by
    have hm := mul_le_mul_of_nonneg_left
      ((min_le_right (γ / 8) (min ε_err ε_cnt)).trans (min_le_right ε_err ε_cnt)) hK_pos.le
    dsimp only [ε_cnt] at hm
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at hm
  have hpow_ρ : (4 : ℝ) ^ x * ((K : ℝ) * ε_H) ^ r₀ ≤ ρ ^ x :=
    calc (4 : ℝ) ^ x * ((K : ℝ) * ε_H) ^ r₀
        ≤ (4 : ℝ) ^ x * ((ρ / 4) ^ m₀) ^ r₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKε_le r₀) (by positivity)
      _ = (4 : ℝ) ^ x * (ρ / 4) ^ (m₀ * r₀) := by rw [← pow_mul]
      _ ≤ (4 : ℝ) ^ x * (ρ / 4) ^ x := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by linarith) (ceil_mul_ceil_ge (by positivity) x))
          (by positivity)
      _ = ρ ^ x := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
  exact hLow_step.trans (mul_le_mul_of_nonneg_right hpow_ρ (Nat.cast_nonneg _))
end BucketPotential

/-! ### Section 4: One-Sided and Two-Sided Sparse Regularity Inheritance -/

section Inheritance

attribute [local instance] Classical.propDecidable
private lemma exists_bad_subset_of_not_good {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {d₀ ε₁ p d : ℝ} {A B Q : Finset V} {q x₀ : ℕ} (hQA : Q ⊆ A) (hQc : #Q = q) (hx₀1 : 1 ≤ x₀)
    (hx₀_ceil : ∀ m : ℕ, (ε₁ / 2) * (q : ℝ) ≤ (m : ℝ) → x₀ ≤ m)
    (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hd₀_d : d₀ ≤ d)
    (hnot : ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) :
    ∃ X' ∈ A.powersetCard x₀, X' ⊆ Q ∧
      ((∃ Y ⊆ B, (ε₁ / 4) * (#B : ℝ) ≤ (#Y : ℝ) ∧ G.sparseDensity p X' Y < d - ε₁ / 4) ∨
        (∃ Y ⊆ B, (ε₁ / 2) * (#B : ℝ) ≤ (#Y : ℝ) ∧ d + ε₁ / 2 < G.sparseDensity p X' Y)) := by
  by_contra hno
  push Not at hno
  have hgood_XY : ∀ X ⊆ Q, ∀ Y ⊆ B, (ε₁ / 2) * (q : ℝ) ≤ (#X : ℝ) →
      (ε₁ / 2) * (#B : ℝ) ≤ (#Y : ℝ) → |G.sparseDensity p X Y - d| ≤ ε₁ / 2 :=
    fun X hXQ Y hYB hXc_ge hYc_ge ↦ abs_le.mpr ⟨by
      by_contra hlt
      obtain ⟨X', hX'p, hX'lt⟩ := exists_mem_powersetCard_sparseDensity_lt G p hx₀1
        (hx₀_ceil #X hXc_ge) (show G.sparseDensity p X Y < d - ε₁ / 2 by linarith)
      rcases mem_powersetCard.mp hX'p with ⟨hX'X, hX'c⟩
      linarith [(hno X' (mem_powersetCard.mpr ⟨(hX'X.trans hXQ).trans hQA, hX'c⟩)
        (hX'X.trans hXQ)).1 Y hYB (by linarith [Nat.cast_nonneg (α := ℝ) #B])], by
      by_contra hgt
      obtain ⟨X', hX'p, hX'gt⟩ := exists_mem_powersetCard_sparseDensity_gt G p hx₀1
        (hx₀_ceil #X hXc_ge) (show d + ε₁ / 2 < G.sparseDensity p X Y by linarith)
      rcases mem_powersetCard.mp hX'p with ⟨hX'X, hX'c⟩
      linarith [(hno X' (mem_powersetCard.mpr ⟨(hX'X.trans hXQ).trans hQA, hX'c⟩)
        (hX'X.trans hXQ)).2 Y hYB hYc_ge]⟩
  apply hnot
  have hQB_abs : |G.sparseDensity p Q B - d| ≤ ε₁ / 2 := by
    refine hgood_XY Q Subset.rfl B Subset.rfl ?_ (by nlinarith [Nat.cast_nonneg (α := ℝ) #B])
    rw [hQc]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rw [abs_le] at hQB_abs
  refine ⟨isSparseRegular_iff.mpr fun X hXQ Y hYB hXc hYc ↦ ?_, by linarith⟩
  have hXY_abs : |G.sparseDensity p X Y - d| ≤ ε₁ / 2 := by
    refine hgood_XY X hXQ Y hYB ?_ (by linarith [Nat.cast_nonneg (α := ℝ) #B])
    rw [hQc] at hXc
    linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [abs_le] at hXY_abs ⊢
  exact ⟨by linarith, by linarith⟩

/-- One-sided sparse regularity inheritance (Gerke–Kohayakawa–Rödl–Steger): inside a host graph
`F` with two-sided density `(1 ± η) * p` at scale `s_min`, at most `β ^ q * (#A).choose q`
subsets `Q ∈ A.powersetCard q` fail `(ε₁, p)`-sparse-regularity or lower density `d₀ - ε₁`
against `B`. -/
theorem exists_eps_card_badOneSided_le {d₀ ε₁ β : ℝ}
    (hd₀ : 0 < d₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ / 4 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ M_px : ℝ, 1 ≤ M_px ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
        G ≤ F → ∀ {s_min : ℕ}, 1 ≤ s_min → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
          F.HasTwoSidedDensityAtScale s_min η p →
          ∀ {A B : Finset V}, Disjoint A B →
            G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
            2 * (s_min : ℝ) ≤ ε * (#B : ℝ) →
            ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #A →
              2 * (s_min : ℝ) ≤ ε * (q : ℝ) → M_px ≤ p * (q : ℝ) →
              (#((A.powersetCard q).filter fun Q ↦
                  ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) : ℝ) ≤
                β ^ q * ((#A).choose q : ℝ) := by
  let δ : ℝ := ε₁ / 2
  have hδ_eq : δ = ε₁ / 2 := rfl
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by linarith
  let β' : ℝ := min β (1 / 2)
  have hβ'0 : 0 < β' := lt_min hβ (by norm_num)
  have hβ'_le : β' ≤ 1 / 2 := min_le_right _ _
  let m_δ : ℕ := ⌈1 / δ⌉₊
  let ρ : ℝ := (β' / 4) ^ m_δ
  have hρ_le : ρ ≤ 1 / 2 := (pow_le_pow_of_le_one (by positivity) (by linarith)
    (Nat.ceil_pos.mpr (by positivity))).trans (by linarith)
  let γ : ℝ := δ / 2
  have hγ_eq : γ = ε₁ / 4 := by
    change (ε₁ / 2) / 2 = ε₁ / 4
    ring
  obtain ⟨ε_H, hεH0, _, M_x, _, hLowThm⟩ :=
    exists_eps_card_lowerViolating_le (by positivity : 0 < γ) (by linarith) (by positivity) hρ_le
  let ε : ℝ := min (ε_H / 3) (ε₁ / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le4 : ε ≤ ε₁ / 4 := min_le_right _ _
  have hε_le_δ : ε ≤ δ := by linarith
  have h3ε_le : 3 * ε ≤ ε_H := by linarith [min_le_left (ε_H / 3) (ε₁ / 4)]
  let η : ℝ := min (1 / 8) (min (δ / 8) (min ε d₀))
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (lt_min hε0 hd₀))
  have hη_δ8 : η ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_ε : η ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨ε, hε0, hε_le4, η, hη0, min_le_left _ _, max 1 (M_x / δ), le_max_left _ _, ?_⟩
  intro V _ _ F G _ _ hGF s_min hs1 p hp hp1 hF A B hAB hreg hd₀_G hsB q hq1 hqA hs_q hMpq
  set d : ℝ := G.sparseDensity p A B
  let x₀ : ℕ := ⌈δ * (q : ℝ)⌉₊
  have hx₀_ge_real : δ * (q : ℝ) ≤ (x₀ : ℝ) := Nat.le_ceil _
  have hs_x₀ : s_min ≤ x₀ := nat_le_of_two_mul_le
    (hs_q.trans ((mul_le_mul_of_nonneg_right hε_le_δ (Nat.cast_nonneg q)).trans hx₀_ge_real))
  have hx₀1 : 1 ≤ x₀ := hs1.trans hs_x₀
  have hx₀_le_q : x₀ ≤ q := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  have hsA_eps : 2 * (s_min : ℝ) ≤ ε * (#A : ℝ) :=
    hs_q.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show q ≤ #A by omega)) hε0.le)
  have hε1 : ε ≤ 1 := hε_le4.trans (by linarith)
  have hsAn : s_min ≤ #A := nat_le_of_two_mul_le
    (hsA_eps.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hε1))
  have hsBn : s_min ≤ #B := nat_le_of_two_mul_le
    (hsB.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hε1))
  have hBne : B.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsBn))
  have hAne : A.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsAn))
  have hd_le2 : d ≤ 2 := by
    linarith [sparseDensity_le_of_le hGF hp.le A B, (hF.sparseDensity_bounds hp hAB hsAn hsBn).2]
  have hMx_px₀ : M_x ≤ p * (x₀ : ℝ) := by
    have hm := (div_le_iff₀ hδ0).mp ((le_max_right 1 (M_x / δ)).trans hMpq)
    exact (show M_x ≤ p * (δ * (q : ℝ)) by linarith).trans
      (mul_le_mul_of_nonneg_left hx₀_ge_real hp.le)
  let LowX := (A.powersetCard x₀).filter fun X ↦
    ∃ Y ⊆ B, γ * (#B : ℝ) ≤ (#Y : ℝ) ∧ G.sparseDensity p X Y < d - γ
  let UpX := (A.powersetCard x₀).filter fun X ↦
    ∃ Y ⊆ B, δ * (#B : ℝ) ≤ (#Y : ℝ) ∧ d + δ < G.sparseDensity p X Y
  have hLowX_le : (#LowX : ℝ) ≤ ρ ^ x₀ * ((#A).choose x₀ : ℝ) :=
    hLowThm G hp hp1 hBne (hreg.mono_eps (by linarith)) hd_le2 hx₀1 (by omega) hMx_px₀ LowX
      fun _ hX ↦ mem_filter.mp hX
  have hsY_of : ∀ {Y : Finset V}, δ * (#B : ℝ) ≤ (#Y : ℝ) → s_min ≤ #Y := fun hYc ↦
    nat_le_of_two_mul_le
      (hsB.trans ((mul_le_mul_of_nonneg_right hε_le_δ (Nat.cast_nonneg #B)).trans hYc))
  have hUpX_le : (#UpX : ℝ) ≤ ρ ^ x₀ * ((#A).choose x₀ : ℝ) := by
    by_cases hd_hi : 1 - δ / 2 < d
    · have hemp : UpX = ∅ := eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
        rcases mem_filter.mp hX with ⟨hXp, ⟨Y, hYB, hYc, hgt⟩⟩
        rcases mem_powersetCard.mp hXp with ⟨hXA, hXc⟩
        linarith [sparseDensity_le_of_le hGF hp.le X Y,
          (hF.sparseDensity_bounds hp (Disjoint.mono hXA hYB hAB) (hXc ▸ hs_x₀) (hsY_of hYc)).2]
      rw [hemp, card_empty, Nat.cast_zero]
      positivity
    · push Not at hd_hi
      have hH_reg : (F \ G).IsSparseRegular ε_H p A B :=
        (isSparseRegular_sdiff_three_mul hGF hs1 hp hF hη_ε hAB hsA_eps hsB hreg).mono_eps h3ε_le
      have hH_le2 : (F \ G).sparseDensity p A B ≤ 2 := by
        linarith [sparseDensity_le_of_le (sdiff_le : F \ G ≤ F) hp.le A B,
          (hF.sparseDensity_bounds hp hAB hsAn hsBn).2]
      refine hLowThm (F \ G) hp hp1 hBne hH_reg hH_le2 hx₀1 (by omega) hMx_px₀ UpX fun X hX ↦ ?_
      rcases mem_filter.mp hX with ⟨hXp, ⟨Y, hYB, hYc, hgt⟩⟩
      rcases mem_powersetCard.mp hXp with ⟨hXA, hXc⟩
      have hsX : s_min ≤ #X := hXc ▸ hs_x₀
      have hsY : s_min ≤ #Y := hsY_of hYc
      refine ⟨hXp, ⟨Y, hYB,
        (mul_le_mul_of_nonneg_right (show γ ≤ δ by linarith) (Nat.cast_nonneg #B)).trans hYc, ?_⟩⟩
      rw [sparseDensity_sdiff_eq hGF p (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
          (hs1.trans hsX))) (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs1.trans hsY))),
        sparseDensity_sdiff_eq hGF p hAne hBne]
      linarith [(hF.sparseDensity_bounds hp (Disjoint.mono hXA hYB hAB) hsX hsY).2,
        (hF.sparseDensity_bounds hp hAB hsAn hsBn).1]
  have hBadX_le : (#(LowX ∪ UpX) : ℝ) ≤ (2 * ρ ^ x₀) * ((#A).choose x₀ : ℝ) := by
    have hcu : (#(LowX ∪ UpX) : ℝ) ≤ (#LowX : ℝ) + (#UpX : ℝ) := by
      exact_mod_cast card_union_le LowX UpX
    linarith
  have hBadQ_sub : ((A.powersetCard q).filter fun Q ↦
      ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) ⊆
      (A.powersetCard q).filter fun Q ↦ ∃ X ∈ LowX ∪ UpX, X ⊆ Q := fun Q hQ ↦ by
    rcases mem_filter.mp hQ with ⟨hQp, hnot⟩
    rcases mem_powersetCard.mp hQp with ⟨hQA, hQc⟩
    obtain ⟨X', hX'A, hX'Q, hviol⟩ := exists_bad_subset_of_not_good G hQA hQc hx₀1
      (fun m hm ↦ Nat.ceil_le.mpr (by rwa [hδ_eq])) hε₁ hε₁_le hd₀_G hnot
    refine mem_filter.mpr ⟨hQp, ⟨X', ?_, hX'Q⟩⟩
    rcases hviol with ⟨Y, hYB, hYc, hlt⟩ | ⟨Y, hYB, hYc, hgt⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hX'A, ⟨Y, hYB, by rwa [hγ_eq], by rwa [hγ_eq]⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hX'A, ⟨Y, hYB, by rwa [hδ_eq], by rwa [hδ_eq]⟩⟩)
  have hBadQ_le1 : (#((A.powersetCard q).filter fun Q ↦
      ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) : ℝ) ≤
      (2 * ρ ^ x₀) * (2 ^ q : ℝ) * ((#A).choose q : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hBadQ_sub)).trans (card_superset_filter_le
      (union_subset (filter_subset _ _) (filter_subset _ _)) hx₀_le_q (by positivity) hBadX_le)
  have h2_4 : (2 : ℝ) * (2 ^ q : ℝ) ≤ (4 : ℝ) ^ q :=
    calc (2 : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ 1 * (2 : ℝ) ^ q := by ring
      _ ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq1) (by positivity)
      _ = (4 : ℝ) ^ q := by rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  have hcoef_β : (2 * ρ ^ x₀) * (2 ^ q : ℝ) ≤ β ^ q :=
    calc (2 * ρ ^ x₀) * (2 ^ q : ℝ)
        = ((2 : ℝ) * (2 ^ q : ℝ)) * (((β' / 4) ^ m_δ) ^ x₀) := by ring
      _ ≤ (4 : ℝ) ^ q * ((β' / 4) ^ (m_δ * x₀)) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right h2_4 (by positivity)
      _ ≤ (4 : ℝ) ^ q * (β' / 4) ^ q := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by linarith) (ceil_mul_ceil_ge hδ0 q))
          (by positivity)
      _ = (β') ^ q := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
      _ ≤ β ^ q := pow_le_pow_left₀ hβ'0.le (min_le_left _ _) q
  exact hBadQ_le1.trans (mul_le_mul_of_nonneg_right hcoef_β (Nat.cast_nonneg _))

/-- Two-sided sparse regularity inheritance (Gerke–Kohayakawa–Rödl–Steger): inside a host graph
`F` with two-sided density `(1 ± η) * p` at scale `s_min`, at most
`(β ^ q₁ + β ^ q₂) * (#A).choose q₁ * (#B).choose q₂` subset pairs `(Q₁, Q₂)` fail
`(ε₁, p)`-sparse-regularity or lower density `d₀ - ε₁`. -/
theorem exists_eps_card_badTwoSided_le {d₀ ε₁ β : ℝ}
    (hd₀ : 0 < d₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ / 4 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ M_px : ℝ, 1 ≤ M_px ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
        G ≤ F → ∀ {s_min : ℕ}, 1 ≤ s_min → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
          F.HasTwoSidedDensityAtScale s_min η p →
          ∀ {A B : Finset V}, Disjoint A B →
            G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
            ∀ {q₁ q₂ : ℕ}, 1 ≤ q₁ → 2 * q₁ ≤ #A → 1 ≤ q₂ → 2 * q₂ ≤ #B →
              2 * (s_min : ℝ) ≤ ε * (q₁ : ℝ) → 2 * (s_min : ℝ) ≤ ε * (q₂ : ℝ) →
              M_px ≤ p * (q₁ : ℝ) → M_px ≤ p * (q₂ : ℝ) →
              (#(((A.powersetCard q₁) ×ˢ (B.powersetCard q₂)).filter fun P ↦
                  ¬ (G.IsSparseRegular ε₁ p P.1 P.2 ∧
                    d₀ - ε₁ ≤ G.sparseDensity p P.1 P.2)) : ℝ) ≤
                (β ^ q₁ + β ^ q₂) * ((#A).choose q₁ : ℝ) * ((#B).choose q₂ : ℝ) := by
  let δ₁ : ℝ := min (ε₁ / 2) (d₀ / 2)
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  let d₀_2 : ℝ := d₀ - δ₁
  have hd₀_2_eq : d₀_2 = d₀ - δ₁ := rfl
  obtain ⟨ε_2, hε_2, hε_2_le, η_2, hη_2, _, M_2, _, hStage2⟩ :=
    exists_eps_card_badOneSided_le (by linarith [min_le_right (ε₁ / 2) (d₀ / 2)] : 0 < d₀_2)
      (by positivity : 0 < ε₁ / 2) (by linarith) hβ
  let ε₁_1 : ℝ := min ε_2 δ₁
  obtain ⟨ε_1, hε_1, hε_1_le, η_1, hη_1, hη_1_8, M_1, hM_1, hStage1⟩ :=
    exists_eps_card_badOneSided_le hd₀ (lt_min hε_2 hδ₁0)
      ((min_le_left _ _).trans (hε_2_le.trans (by linarith))) hβ
  have hε_1_ε₁4 : ε_1 ≤ ε₁ / 4 := by
    linarith [(min_le_right ε_2 δ₁).trans (min_le_left (ε₁ / 2) (d₀ / 2)), hε_1_le]
  refine ⟨ε_1, hε_1, hε_1_ε₁4, min η_1 η_2, lt_min hη_1 hη_2, (min_le_left _ _).trans hη_1_8,
    max M_1 M_2, hM_1.trans (le_max_left _ _), ?_⟩
  intro V _ _ F G _ _ hGF s_min hs1 p hp hp1 hF A B hAB hreg hd₀G q₁ q₂ hq₁1 hq₁A hq₂1 hq₂B
    hs_q₁ hs_q₂ hM_q₁ hM_q₂
  have hs_B : 2 * (s_min : ℝ) ≤ ε_1 * (#B : ℝ) :=
    hs_q₂.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show q₂ ≤ #B by omega)) hε_1.le)
  let Bad₁ := (A.powersetCard q₁).filter fun Q₁ ↦
    ¬ (G.IsSparseRegular ε₁_1 p Q₁ B ∧ d₀ - ε₁_1 ≤ G.sparseDensity p Q₁ B)
  let Good₁ := (A.powersetCard q₁).filter fun Q₁ ↦
    G.IsSparseRegular ε₁_1 p Q₁ B ∧ d₀ - ε₁_1 ≤ G.sparseDensity p Q₁ B
  let Bad₂ : Finset V → Finset (Finset V) := fun Q₁ ↦ (B.powersetCard q₂).filter fun Q₂ ↦
    ¬ (G.IsSparseRegular (ε₁ / 2) p Q₂ Q₁ ∧ d₀_2 - ε₁ / 2 ≤ G.sparseDensity p Q₂ Q₁)
  let BadPairs := ((A.powersetCard q₁) ×ˢ (B.powersetCard q₂)).filter fun P ↦
    ¬ (G.IsSparseRegular ε₁ p P.1 P.2 ∧ d₀ - ε₁ ≤ G.sparseDensity p P.1 P.2)
  have hBad₁_le : (#Bad₁ : ℝ) ≤ β ^ q₁ * ((#A).choose q₁ : ℝ) :=
    hStage1 F G hGF hs1 hp hp1 (hF.mono le_rfl (min_le_left _ _) hp.le) hAB hreg hd₀G hs_B hq₁1
      hq₁A hs_q₁ ((le_max_left M_1 M_2).trans hM_q₁)
  have hε_1_2 : ε_1 ≤ ε_2 := by linarith [min_le_left ε_2 δ₁, hε_1_le]
  have hBad₂_le : ∀ Q₁ ∈ Good₁, (#(Bad₂ Q₁) : ℝ) ≤ β ^ q₂ * ((#B).choose q₂ : ℝ) := fun Q₁ hQ₁ ↦ by
    rcases mem_filter.mp hQ₁ with ⟨hQ₁p, ⟨hQ₁reg, hQ₁d⟩⟩
    rcases mem_powersetCard.mp hQ₁p with ⟨hQ₁A, hQ₁c⟩
    have hd_BQ₁ : d₀_2 ≤ G.sparseDensity p B Q₁ := by
      rw [G.sparseDensity_comm p B Q₁, hd₀_2_eq]
      linarith [min_le_right ε_2 δ₁]
    have hs_Q₁ : 2 * (s_min : ℝ) ≤ ε_2 * (#Q₁ : ℝ) :=
      hQ₁c ▸ hs_q₁.trans (mul_le_mul_of_nonneg_right hε_1_2 (Nat.cast_nonneg q₁))
    exact hStage2 F G hGF hs1 hp hp1 (hF.mono le_rfl (min_le_right _ _) hp.le)
      (Disjoint.mono_left hQ₁A hAB).symm ((hQ₁reg.mono_eps (min_le_left _ _)).symm) hd_BQ₁ hs_Q₁
      hq₂1 hq₂B (hs_q₂.trans (mul_le_mul_of_nonneg_right hε_1_2 (Nat.cast_nonneg q₂)))
      ((le_max_right M_1 M_2).trans hM_q₂)
  let S₁ := Bad₁ ×ˢ (B.powersetCard q₂)
  let S₂ := Good₁.biUnion fun Q₁ ↦ (Bad₂ Q₁).image fun Q₂ ↦ (Q₁, Q₂)
  have hsub_pairs : BadPairs ⊆ S₁ ∪ S₂ := fun ⟨Q₁, Q₂⟩ hP ↦ by
    rcases mem_filter.mp hP with ⟨hPp, hPnot⟩
    rcases mem_product.mp hPp with ⟨hQ₁p, hQ₂p⟩
    by_cases hQ₁g : G.IsSparseRegular ε₁_1 p Q₁ B ∧ d₀ - ε₁_1 ≤ G.sparseDensity p Q₁ B
    · refine mem_union_right _ (mem_biUnion.mpr ⟨Q₁, mem_filter.mpr ⟨hQ₁p, hQ₁g⟩,
        mem_image.mpr ⟨Q₂, mem_filter.mpr ⟨hQ₂p, fun ⟨hreg21, hd21⟩ ↦ hPnot ?_⟩, rfl⟩⟩)
      refine ⟨(hreg21.mono_eps (by linarith)).symm, ?_⟩
      rw [G.sparseDensity_comm p Q₁ Q₂]
      linarith [min_le_left (ε₁ / 2) (d₀ / 2), hd₀_2_eq]
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hQ₁p, hQ₁g⟩, hQ₂p⟩)
  have hcard_S₁ : (#S₁ : ℝ) ≤ β ^ q₁ * ((#A).choose q₁ : ℝ) * ((#B).choose q₂ : ℝ) := by
    rw [card_product, card_powersetCard, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hBad₁_le (Nat.cast_nonneg _)
  have hGood₁_sub : Good₁ ⊆ A.powersetCard q₁ := filter_subset _ _
  have hGood₁_le : (#Good₁ : ℝ) ≤ ((#A).choose q₁ : ℝ) := by
    exact_mod_cast (card_le_card hGood₁_sub).trans_eq (card_powersetCard _ _)
  have hcard_S₂ : (#S₂ : ℝ) ≤ β ^ q₂ * ((#A).choose q₁ : ℝ) * ((#B).choose q₂ : ℝ) := by
    have hsum_le : ∑ Q₁ ∈ Good₁, (#((Bad₂ Q₁).image fun Q₂ ↦ (Q₁, Q₂)) : ℝ) ≤
        (#Good₁ : ℝ) * (β ^ q₂ * ((#B).choose q₂ : ℝ)) :=
      (sum_le_sum fun Q₁ hQ₁ ↦ (Nat.cast_le.mpr card_image_le).trans (hBad₂_le Q₁ hQ₁)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    exact (((Nat.cast_le.mpr card_biUnion_le).trans_eq (Nat.cast_sum _ _)).trans hsum_le).trans
      ((mul_le_mul_of_nonneg_right hGood₁_le (by positivity)).trans_eq (by ring))
  exact (((Nat.cast_le.mpr ((card_le_card hsub_pairs).trans (card_union_le S₁ S₂))).trans_eq
    (Nat.cast_add _ _)).trans (add_le_add hcard_S₁ hcard_S₂)).trans_eq (by ring)
end Inheritance

end SimpleGraph
