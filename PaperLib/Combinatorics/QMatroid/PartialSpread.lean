module

public import PaperLib.Combinatorics.QMatroid.CyclicFlat

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Partial Spreads, Spreads, and Rank-2 Partial 2-Spread Q-Matroids

This module develops partial $k$-spreads (`QMatroid.IsPartialSpread`) and $k$-spreads
(`QMatroid.IsSpread`) over a division ring `F`, proves their cardinality bounds and spread
characterization over finite division rings, constructs the rank-`2` partial 2-spread $q$-matroid
`QMatroid.ofPartialTwoSpread` on a 4-dimensional space, characterizes its flats, open spaces,
cyclic flats, and cyclic-flat lattice operations, proves the converse characterization, establishes
bijective equivalence and cyclic-flat / flat order isomorphisms, and gives witnesses over `ZMod 2`.

## Main declarations

- `QMatroid.IsPartialSpread`, `QMatroid.isPartialSpread_def`, `QMatroid.isPartialSpread_iff`,
  `QMatroid.IsPartialSpread.mono`, `QMatroid.IsPartialSpread.map`,
  `QMatroid.isPartialSpread_map_iff`, `QMatroid.IsSpread`, `QMatroid.isSpread_def`,
  `QMatroid.IsSpread.map`, `QMatroid.isSpread_map_iff`.
- `QMatroid.IsPartialSpread.ncard_mul_le`, `QMatroid.IsPartialSpread.ncard_le_div`,
  `QMatroid.IsPartialSpread.ncard_le_sq_add_one`, `QMatroid.isSpread_iff_ncard_mul_eq`,
  `QMatroid.isSpread_two_iff_ncard_eq`, `QMatroid.IsSpread.ncard_eq_sq_add_one`,
  `QMatroid.IsSpread.exists_le_of_finrank_three`.
- `QMatroid.ofPartialTwoSpread`, `QMatroid.ofPartialTwoSpread_def`,
  `QMatroid.ofPartialTwoSpread_rk_apply`, `QMatroid.ofPartialTwoSpread_rk_of_mem`,
  `QMatroid.ofPartialTwoSpread_rk_of_not_mem`, `QMatroid.ofPartialTwoSpread_rank`,
  `QMatroid.ofPartialTwoSpread_empty`, `QMatroid.ofPartialTwoSpread_closure_bot`,
  `QMatroid.ofPartialTwoSpread_cyc_top`, `QMatroid.ofPartialTwoSpread_isFlat_iff`,
  `QMatroid.ofPartialTwoSpread_isOpen_iff`, `QMatroid.ofPartialTwoSpread_isCyclicFlat_iff`,
  `QMatroid.ofPartialTwoSpread_isFlat_iff_of_isSpread`,
  `QMatroid.ofPartialTwoSpread_isOpen_iff_of_isSpread`,
  `QMatroid.ofPartialTwoSpread_cyc_inf_eq`, `QMatroid.ofPartialTwoSpread_closure_sup_eq`,
  `QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_bot`,
  `QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_top`,
  `QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_inf`,
  `QMatroid.ofPartialTwoSpread_cyclicFlat_carrier_sup`.
- `QMatroid.closure_bot_eq_bot_iff`, `QMatroid.cyc_top_eq_top_iff`,
  `QMatroid.isPartialSpread_finrank_two_rk_one`,
  `QMatroid.eq_ofPartialTwoSpread_of_finrank_one_three`,
  `QMatroid.isPartialSpread_finrank_two_rk_one_of_closure_cyc`,
  `QMatroid.eq_ofPartialTwoSpread_of_closure_bot_cyc_top`,
  `QMatroid.ofPartialTwoSpread_exists_equiv_rk`,
  `QMatroid.ofPartialTwoSpread_exists_cyclicFlat_orderIso`,
  `QMatroid.ofPartialTwoSpread_exists_flat_orderIso`.
- `QMatroid.zmod_two_pair_isPartialSpread`, `QMatroid.ofPartialTwoSpread_zmod_two_pair_witness`,
  `QMatroid.exists_isSpread_two_zmod_two_fin_four`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Submodule

namespace QMatroid

/-! ### 1. Partial $k$-Spreads and $k$-Spreads -/

section PartialSpreadBasic

variable {F E E₁ E₂ : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
  [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]

/-- A partial $k$-spread in `E`: a family `𝒱` of `k`-dimensional subspaces whose distinct members
intersect trivially. -/
def IsPartialSpread (k : ℕ) (𝒱 : Set (Submodule F E)) : Prop :=
  (∀ V ∈ 𝒱, Module.finrank F V = k) ∧ 𝒱.Pairwise (fun V W ↦ V ⊓ W = ⊥)

theorem isPartialSpread_def (k : ℕ) (𝒱 : Set (Submodule F E)) :
    IsPartialSpread k 𝒱 ↔
      (∀ V ∈ 𝒱, Module.finrank F V = k) ∧ 𝒱.Pairwise (fun V W ↦ V ⊓ W = ⊥) := Iff.rfl

theorem isPartialSpread_iff (k : ℕ) (𝒱 : Set (Submodule F E)) :
    IsPartialSpread k 𝒱 ↔
      (∀ V ∈ 𝒱, Module.finrank F V = k) ∧ ∀ V ∈ 𝒱, ∀ W ∈ 𝒱, V ≠ W → V ⊓ W = ⊥ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hV _ hW hne ↦ h2 hV hW hne⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hV _ hW hne ↦ h2 _ hV _ hW hne⟩⟩

theorem IsPartialSpread.finrank_eq {k : ℕ} {𝒱 : Set (Submodule F E)} (h𝒱 : IsPartialSpread k 𝒱)
    {V : Submodule F E} (hV : V ∈ 𝒱) : Module.finrank F V = k := h𝒱.1 V hV

theorem IsPartialSpread.inf_eq_bot {k : ℕ} {𝒱 : Set (Submodule F E)} (h𝒱 : IsPartialSpread k 𝒱)
    {V W : Submodule F E} (hV : V ∈ 𝒱) (hW : W ∈ 𝒱) (hne : V ≠ W) : V ⊓ W = ⊥ := h𝒱.2 hV hW hne

/-- Any nonzero vector lies in at most one member of a partial $k$-spread. -/
theorem IsPartialSpread.eq_of_mem_of_ne_zero {k : ℕ} {𝒱 : Set (Submodule F E)}
    (h𝒱 : IsPartialSpread k 𝒱) {V W : Submodule F E} (hV : V ∈ 𝒱) (hW : W ∈ 𝒱)
    {x : E} (hx : x ≠ 0) (hxV : x ∈ V) (hxW : x ∈ W) : V = W := by
  by_contra hne
  have hmem : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  rw [h𝒱.inf_eq_bot hV hW hne, Submodule.mem_bot] at hmem; exact hx hmem

@[simp] theorem isPartialSpread_empty (k : ℕ) : IsPartialSpread k (∅ : Set (Submodule F E)) :=
  ⟨fun _ h ↦ h.elim, Set.pairwise_empty _⟩

@[simp] theorem isPartialSpread_singleton (k : ℕ) (V : Submodule F E) :
    IsPartialSpread k ({V} : Set (Submodule F E)) ↔ Module.finrank F V = k := by
  simp [isPartialSpread_def]

/-- Subset monotonicity: every subset of a partial $k$-spread is a partial $k$-spread. -/
theorem IsPartialSpread.mono {k : ℕ} {𝒱 𝒲 : Set (Submodule F E)}
    (h𝒲 : IsPartialSpread k 𝒲) (hsub : 𝒱 ⊆ 𝒲) : IsPartialSpread k 𝒱 :=
  ⟨fun V hV ↦ h𝒲.1 V (hsub hV), h𝒲.2.mono hsub⟩

private lemma map_symm_image_eq (e : E₁ ≃ₗ[F] E₂) (𝒱 : Set (Submodule F E₁)) :
    Submodule.map e.symm.toLinearMap '' (Submodule.map e.toLinearMap '' 𝒱) = 𝒱 := by
  ext V; simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨W, hW, hEq⟩ ↦ ?_, fun hV ↦ ⟨V, hV, by rw [← Submodule.map_comp]; ext x; simp⟩⟩
  rw [← Submodule.map_comp] at hEq
  exact (show W = V by rw [← hEq]; ext x; simp) ▸ hW

/-- A linear equivalence carries a partial $k$-spread to a partial $k$-spread. -/
theorem IsPartialSpread.map {k : ℕ} {𝒱 : Set (Submodule F E₁)} (h𝒱 : IsPartialSpread k 𝒱)
    (e : E₁ ≃ₗ[F] E₂) : IsPartialSpread k (Submodule.map e.toLinearMap '' 𝒱) := by
  refine ⟨fun _ ⟨V, hV, hEq⟩ ↦ hEq ▸ ?_, fun _ ⟨V, hV, hEqV⟩ _ ⟨W, hW, hEqW⟩ hne ↦ ?_⟩
  · rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq]; exact h𝒱.1 V hV
  · subst hEqV hEqW
    rw [← Submodule.map_inf _ e.injective, h𝒱.inf_eq_bot hV hW (fun h ↦ hne (h ▸ rfl)),
      Submodule.map_bot]

@[simp] theorem isPartialSpread_map_iff {k : ℕ} (𝒱 : Set (Submodule F E₁)) (e : E₁ ≃ₗ[F] E₂) :
    IsPartialSpread k (Submodule.map e.toLinearMap '' 𝒱) ↔ IsPartialSpread k 𝒱 :=
  ⟨fun h ↦ map_symm_image_eq e 𝒱 ▸ h.map e.symm, fun h ↦ h.map e⟩

/-- A $k$-spread in `E`: a partial $k$-spread covering every nonzero vector of `E`. -/
def IsSpread (k : ℕ) (𝒱 : Set (Submodule F E)) : Prop :=
  IsPartialSpread k 𝒱 ∧ ∀ x : E, x ≠ 0 → ∃ V ∈ 𝒱, x ∈ V

theorem isSpread_def (k : ℕ) (𝒱 : Set (Submodule F E)) :
    IsSpread k 𝒱 ↔ IsPartialSpread k 𝒱 ∧ ∀ x : E, x ≠ 0 → ∃ V ∈ 𝒱, x ∈ V := Iff.rfl

theorem IsSpread.isPartialSpread {k : ℕ} {𝒱 : Set (Submodule F E)} (h𝒱 : IsSpread k 𝒱) :
    IsPartialSpread k 𝒱 := h𝒱.1

theorem IsSpread.exists_mem {k : ℕ} {𝒱 : Set (Submodule F E)} (h𝒱 : IsSpread k 𝒱)
    {x : E} (hx : x ≠ 0) : ∃ V ∈ 𝒱, x ∈ V := h𝒱.2 x hx

/-- A linear equivalence carries a $k$-spread to a $k$-spread. -/
theorem IsSpread.map {k : ℕ} {𝒱 : Set (Submodule F E₁)} (h𝒱 : IsSpread k 𝒱) (e : E₁ ≃ₗ[F] E₂) :
    IsSpread k (Submodule.map e.toLinearMap '' 𝒱) := by
  refine ⟨h𝒱.1.map e, fun y hy ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := h𝒱.2 (e.symm y) fun h0 ↦ hy (by simpa using congrArg e h0)
  exact ⟨V.map e.toLinearMap, ⟨V, hV, rfl⟩, ⟨e.symm y, hxV, by simp⟩⟩

@[simp] theorem isSpread_map_iff {k : ℕ} (𝒱 : Set (Submodule F E₁)) (e : E₁ ≃ₗ[F] E₂) :
    IsSpread k (Submodule.map e.toLinearMap '' 𝒱) ↔ IsSpread k 𝒱 :=
  ⟨fun h ↦ map_symm_image_eq e 𝒱 ▸ h.map e.symm, fun h ↦ h.map e⟩

end PartialSpreadBasic

/-! ### 2. Cardinality Bounds and Spread Characterization over Finite Division Rings -/

section SpreadCard

variable {F E : Type*} [DivisionRing F] [Fintype F] [AddCommGroup E] [Module F E]

private lemma card_nonzero_submodule [Fintype E] (V : Submodule F E)
    [DecidablePred fun x : E ↦ x ∈ V ∧ x ≠ 0] :
    (Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0)).card =
      Fintype.card F ^ Module.finrank F V - 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hmem : (Finset.univ.filter (fun x : E ↦ x ∈ V)).card = Fintype.card F ^ Module.finrank F V :=
    (Fintype.card_subtype _).symm.trans (Module.card_eq_pow_finrank (K := F) (V := V))
  have heq : Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0) =
      (Finset.univ.filter (fun x : E ↦ x ∈ V)).erase 0 := by ext x; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (by simp), hmem]

private lemma biUnion_nonzero_card_and_subset [Fintype E] [DecidableEq E]
    {k : ℕ} {𝒱 : Set (Submodule F E)} (h𝒱 : IsPartialSpread k 𝒱)
    (𝒱fin : Finset (Submodule F E)) (h𝒱fin : ∀ V, V ∈ 𝒱fin ↔ V ∈ 𝒱)
    [∀ V : Submodule F E, DecidablePred fun x : E ↦ x ∈ V ∧ x ≠ 0]
    [DecidablePred fun x : E ↦ x ≠ 0] :
    (𝒱fin.biUnion (fun V ↦ Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0))).card =
        𝒱.ncard * (Fintype.card F ^ k - 1) ∧
      (Finset.univ.filter (fun x : E ↦ x ≠ 0)).card = Fintype.card F ^ Module.finrank F E - 1 ∧
      𝒱fin.biUnion (fun V ↦ Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0)) ⊆
        Finset.univ.filter (fun x : E ↦ x ≠ 0) := by
  have hdisj : (𝒱fin : Set (Submodule F E)).PairwiseDisjoint
      (fun V ↦ Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0)) := fun V hV W hW hne ↦
    Finset.disjoint_left.mpr fun x hxV hxW ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxV hxW
      exact hne (h𝒱.eq_of_mem_of_ne_zero ((h𝒱fin V).mp hV) ((h𝒱fin W).mp hW) hxV.2 hxV.1 hxW.1)
  have hT : (Finset.univ.filter (fun x : E ↦ x ≠ 0)).card =
      Fintype.card F ^ Module.finrank F E - 1 := by
    classical
    have htop := card_nonzero_submodule (F := F) (⊤ : Submodule F E)
    rw [finrank_top] at htop; convert htop using 2; ext x; simp
  refine ⟨?_, hT, fun x hx ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨_, _, _, hx0⟩ := hx; exact hx0⟩
  have hset : (𝒱fin : Set (Submodule F E)) = 𝒱 := Set.ext h𝒱fin
  rw [Finset.card_biUnion hdisj, ← hset, Set.ncard_coe_finset, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun V hV ↦ by
    rw [card_nonzero_submodule V, h𝒱.finrank_eq ((h𝒱fin V).mp hV)]

variable [FiniteDimensional F E]

/-- Multiplicative cardinality upper bound for a partial $k$-spread over a finite division ring:
`𝒱.ncard * (|F|^k - 1) ≤ |F|^(finrank F E) - 1`. -/
theorem IsPartialSpread.ncard_mul_le {k : ℕ} {𝒱 : Set (Submodule F E)}
    (h𝒱 : IsPartialSpread k 𝒱) :
    𝒱.ncard * (Fintype.card F ^ k - 1) ≤ Fintype.card F ^ Module.finrank F E - 1 := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype E; classical
  obtain ⟨hU, hT, hsub⟩ := biUnion_nonzero_card_and_subset h𝒱 𝒱.toFinset fun _ ↦ Set.mem_toFinset
  rw [← hU, ← hT]; exact Finset.card_le_card hsub

/-- Division cardinality upper bound for a partial $k$-spread (`0 < k`) over a finite division
ring: `𝒱.ncard ≤ (|F|^(finrank F E) - 1) / (|F|^k - 1)`. -/
theorem IsPartialSpread.ncard_le_div {k : ℕ} {𝒱 : Set (Submodule F E)} (hk : 0 < k)
    (h𝒱 : IsPartialSpread k 𝒱) :
    𝒱.ncard ≤ (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F ^ k - 1) :=
  (Nat.le_div_iff_mul_le
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' Fintype.one_lt_card))).mpr h𝒱.ncard_mul_le

private lemma sq_add_one_mul_sq_sub_one (q : ℕ) (hq : 1 < q) :
    (q ^ 2 + 1) * (q ^ 2 - 1) = q ^ 4 - 1 := by
  zify [Nat.one_le_pow 2 q (by omega), Nat.one_le_pow 4 q (by omega)]; ring

/-- Every partial 2-spread in a 4-dimensional space over a finite division ring `F` has cardinality
at most `|F|^2 + 1`. -/
theorem IsPartialSpread.ncard_le_sq_add_one {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    𝒱.ncard ≤ Fintype.card F ^ 2 + 1 := by
  have hmul := h𝒱.ncard_mul_le
  rw [hdim, ← sq_add_one_mul_sq_sub_one (Fintype.card F) Fintype.one_lt_card] at hmul
  exact Nat.le_of_mul_le_mul_right hmul
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) Fintype.one_lt_card))

/-- Over a finite division ring `F`, `𝒱` is a $k$-spread iff it is a partial $k$-spread satisfying
`𝒱.ncard * (|F|^k - 1) = |F|^(finrank F E) - 1`. -/
theorem isSpread_iff_ncard_mul_eq {k : ℕ} (𝒱 : Set (Submodule F E)) :
    IsSpread k 𝒱 ↔
      IsPartialSpread k 𝒱 ∧
        𝒱.ncard * (Fintype.card F ^ k - 1) = Fintype.card F ^ Module.finrank F E - 1 := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype E; classical
  let 𝒱fin : Finset (Submodule F E) := 𝒱.toFinset
  have h𝒱fin : ∀ V, V ∈ 𝒱fin ↔ V ∈ 𝒱 := fun _ ↦ Set.mem_toFinset
  let U : Finset E := 𝒱fin.biUnion (fun V ↦ Finset.univ.filter (fun x : E ↦ x ∈ V ∧ x ≠ 0))
  let T : Finset E := Finset.univ.filter (fun x : E ↦ x ≠ 0)
  refine ⟨fun ⟨h𝒱, hcov⟩ ↦ ⟨h𝒱, ?_⟩, fun ⟨h𝒱, hcard⟩ ↦ ⟨h𝒱, fun x hx ↦ ?_⟩⟩
  · obtain ⟨hU, hT, hsub⟩ := biUnion_nonzero_card_and_subset h𝒱 𝒱fin h𝒱fin
    have hEq : U = T := Finset.Subset.antisymm hsub fun x hx ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨V, hV, hxV⟩ := hcov x hx
      simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨V, (h𝒱fin V).mpr hV, hxV, hx⟩
    rw [← hU, ← hT]; exact congrArg Finset.card hEq
  · obtain ⟨hU, hT, hsub⟩ := biUnion_nonzero_card_and_subset h𝒱 𝒱fin h𝒱fin
    have hEq : U = T := Finset.eq_of_subset_of_card_le (s := U) (t := T) hsub
      (by rw [hT, hU, hcard])
    have hxU : x ∈ U := hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxU
    obtain ⟨V, hV, hxV, _⟩ := hxU; exact ⟨V, (h𝒱fin V).mp hV, hxV⟩

/-- In a 4-dimensional space over a finite division ring `F`, `𝒱` is a 2-spread iff it is a partial
2-spread of cardinality `|F|^2 + 1`. -/
theorem isSpread_two_iff_ncard_eq {𝒱 : Set (Submodule F E)} (hdim : Module.finrank F E = 4) :
    IsSpread 2 𝒱 ↔ IsPartialSpread 2 𝒱 ∧ 𝒱.ncard = Fintype.card F ^ 2 + 1 := by
  rw [isSpread_iff_ncard_mul_eq, hdim,
    ← sq_add_one_mul_sq_sub_one (Fintype.card F) Fintype.one_lt_card]
  have hpos : 0 < Fintype.card F ^ 2 - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) Fintype.one_lt_card)
  exact and_congr_right fun _ ↦ ⟨Nat.eq_of_mul_eq_mul_right hpos, fun h ↦ by rw [h]⟩

/-- Every 2-spread in a 4-dimensional space over a finite division ring `F` has size `|F|^2 + 1`. -/
theorem IsSpread.ncard_eq_sq_add_one {𝒱 : Set (Submodule F E)} (hdim : Module.finrank F E = 4)
    (h𝒱 : IsSpread 2 𝒱) : 𝒱.ncard = Fintype.card F ^ 2 + 1 :=
  ((isSpread_two_iff_ncard_eq hdim).mp h𝒱).2

end SpreadCard

section SpreadHyperplane

variable {F E : Type*} [DivisionRing F] [Finite F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E]

/-- Over a finite division ring `F`, every 3-dimensional subspace `Z` of a 4-dimensional space `E`
contains a member of any 2-spread `𝒱` in `E`. -/
theorem IsSpread.exists_le_of_finrank_three {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsSpread 2 𝒱)
    {Z : Submodule F E} (hZ : Module.finrank F Z = 3) : ∃ V ∈ 𝒱, V ≤ Z := by
  by_contra hno; push Not at hno; cases nonempty_fintype F
  let 𝒱Z : Set (Submodule F Z) := (fun V : Submodule F E ↦ (V ⊓ Z).comap Z.subtype) '' 𝒱
  have hspreadZ : IsSpread 1 𝒱Z := by
    refine ⟨⟨?_, ?_⟩, fun z hz ↦ ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      rw [(Submodule.comapSubtypeEquivOfLe (inf_le_right : V ⊓ Z ≤ Z)).finrank_eq]
      have hVdim := h𝒱.1.finrank_eq hV
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (inf_le_left : V ⊓ Z ≤ V) fun hEq ↦ hno V hV (hEq ▸ inf_le_right))
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq V Z
      have hsup : Module.finrank F ↥(V ⊔ Z) ≤ 4 := hdim ▸ Submodule.finrank_le (V ⊔ Z); omega
    · rintro _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩ hne
      rw [← Submodule.comap_inf, eq_bot_iff]; intro z hz
      have hmem : (z : E) ∈ V ⊓ W := ⟨hz.1.1, hz.2.1⟩
      rw [h𝒱.1.inf_eq_bot hV hW (fun h ↦ hne (h ▸ rfl)), Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · obtain ⟨V, hV, hzV⟩ := h𝒱.2 z (fun h0 ↦ hz (Subtype.ext h0))
      exact ⟨(V ⊓ Z).comap Z.subtype, ⟨V, hV, rfl⟩, ⟨hzV, z.property⟩⟩
  have hcardZ := ((isSpread_iff_ncard_mul_eq 𝒱Z).mp hspreadZ).2; rw [hZ, pow_one] at hcardZ
  have : Finite E := Module.finite_of_finite F
  have hle : 𝒱Z.ncard ≤ Fintype.card F ^ 2 + 1 :=
    (Set.ncard_image_le (Set.toFinite 𝒱)).trans_eq (h𝒱.ncard_eq_sq_add_one hdim)
  have hmul : Fintype.card F ^ 3 - 1 ≤ (Fintype.card F ^ 2 + 1) * (Fintype.card F - 1) :=
    hcardZ ▸ Nat.mul_le_mul_right _ hle
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq3 : 1 ≤ Fintype.card F ^ 3 := Nat.one_le_pow 3 (Fintype.card F) (by omega)
  zify [show 1 ≤ Fintype.card F by omega, hq3] at hmul hq; nlinarith

end SpreadHyperplane

/-! ### 3. Rank-2 Partial 2-Spread Q-Matroids on a 4-Dimensional Space -/

section OfPartialTwoSpread

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The rank-`2` $q$-matroid `ofPartialTwoSpread hdim h𝒱` associated to a partial 2-spread `𝒱`
in a 4-dimensional space `E`: subspaces in `𝒱` have rank `1`, and all other subspaces `V` have
rank `min 2 (Module.finrank F V)`. -/
noncomputable def ofPartialTwoSpread {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) : QMatroid F E where
  rk V := @ite ℕ (V ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F V))
  rk_le_finrank V := by
    by_cases hV : V ∈ 𝒱
    · rw [ite_eq_left hV, h𝒱.finrank_eq hV]; omega
    · rw [ite_eq_right hV]; exact min_le_right _ _
  rk_mono V W hVW := by
    dsimp only; by_cases hEq : V = W
    · subst hEq; exact le_rfl
    · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVW hEq)
      by_cases hV : V ∈ 𝒱 <;> by_cases hW : W ∈ 𝒱
      · rw [ite_eq_left hV, ite_eq_left hW]
      · have := h𝒱.finrank_eq hV; rw [ite_eq_left hV, ite_eq_right hW]; omega
      · have := h𝒱.finrank_eq hW; rw [ite_eq_right hV, ite_eq_left hW]; omega
      · rw [ite_eq_right hV, ite_eq_right hW]; omega
  rk_submodular V W := by
    have hle_min : ∀ U : Submodule F E,
        @ite ℕ (U ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F U)) ≤
          min 2 (Module.finrank F U) := fun U ↦ by
      by_cases hU : U ∈ 𝒱
      · rw [ite_eq_left hU, h𝒱.finrank_eq hU]; omega
      · rw [ite_eq_right hU]
    have hmem_not : ∀ {A B : Submodule F E}, A ∈ 𝒱 → B ∉ 𝒱 →
        @ite ℕ (A ⊔ B ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F ↥(A ⊔ B))) +
          @ite ℕ (A ⊓ B ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F ↥(A ⊓ B))) ≤
        @ite ℕ (A ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F A)) +
          @ite ℕ (B ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F B)) := by
      intro A B hA hB
      have hs := hle_min (A ⊔ B); have hi := hle_min (A ⊓ B); have hAdim := h𝒱.finrank_eq hA
      rw [ite_eq_left hA, ite_eq_right hB]
      rcases Nat.lt_trichotomy (Module.finrank F B) 1 with hB0 | hB1 | hB2
      · obtain rfl : B = ⊥ := finrank_eq_zero.mp (by omega)
        rw [sup_bot_eq, inf_bot_eq, ite_eq_left hA, ite_eq_right hB, finrank_bot]
      · by_cases hBA : B ≤ A
        · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA, ite_eq_left hA, ite_eq_right hB, hB1]
        · have := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (inf_le_right : A ⊓ B ≤ B) fun hEq ↦ hBA (hEq ▸ inf_le_left)); omega
      · by_cases hinf1 : Module.finrank F ↥(A ⊓ B) ≤ 1
        · omega
        · have hleA : Module.finrank F ↥(A ⊓ B) ≤ 2 := hAdim ▸ Submodule.finrank_mono inf_le_left
          have hinf_eq : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
          rw [sup_eq_right.mpr (hinf_eq ▸ inf_le_right), hinf_eq, ite_eq_right hB, ite_eq_left hA]
          omega
    by_cases hV : V ∈ 𝒱 <;> by_cases hW : W ∈ 𝒱
    · by_cases hEq : V = W
      · subst hEq; simp [hV]
      · have hinf := h𝒱.inf_eq_bot hV hW hEq
        have hsup : V ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
          rw [hinf, finrank_bot, h𝒱.finrank_eq hV, h𝒱.finrank_eq hW] at hmod; omega)
        have htop : (⊤ : Submodule F E) ∉ 𝒱 := fun h ↦ by
          have := h𝒱.finrank_eq h; rw [finrank_top, hdim] at this; omega
        have hbot : (⊥ : Submodule F E) ∉ 𝒱 := fun h ↦ by
          have := h𝒱.finrank_eq h; rw [finrank_bot] at this; omega
        rw [hsup, hinf, ite_eq_right htop, ite_eq_right hbot, ite_eq_left hV, ite_eq_left hW,
          finrank_top, finrank_bot, hdim]; omega
    · exact hmem_not hV hW
    · rw [sup_comm V W, inf_comm V W, add_comm (@ite ℕ (V ∈ 𝒱) (Classical.propDecidable _) _ _)]
      exact hmem_not hW hV
    · have h1 := hle_min (V ⊔ W); have h2 := hle_min (V ⊓ W)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
      have ha := Submodule.finrank_mono (inf_le_left : V ⊓ W ≤ V)
      have hb := Submodule.finrank_mono (inf_le_right : V ⊓ W ≤ W)
      rw [ite_eq_right hV, ite_eq_right hW]; omega

theorem ofPartialTwoSpread_def {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (V : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱).rk V =
      @ite ℕ (V ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F V)) := rfl

@[simp, grind =] theorem ofPartialTwoSpread_rk_apply {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (V : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱).rk V =
      @ite ℕ (V ∈ 𝒱) (Classical.propDecidable _) 1 (min 2 (Module.finrank F V)) := rfl

theorem ofPartialTwoSpread_rk_of_mem {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱)
    {V : Submodule F E} (hV : V ∈ 𝒱) : (ofPartialTwoSpread hdim h𝒱).rk V = 1 := ite_eq_left hV

theorem ofPartialTwoSpread_rk_of_not_mem {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱)
    {V : Submodule F E} (hV : V ∉ 𝒱) :
    (ofPartialTwoSpread hdim h𝒱).rk V = min 2 (Module.finrank F V) := ite_eq_right hV

theorem ofPartialTwoSpread_rk_of_finrank_ne_two {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱)
    {V : Submodule F E} (hV : Module.finrank F V ≠ 2) :
    (ofPartialTwoSpread hdim h𝒱).rk V = min 2 (Module.finrank F V) :=
  ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 fun hmem ↦ hV (h𝒱.finrank_eq hmem)

/-- The ambient rank of `ofPartialTwoSpread hdim h𝒱` is `2`. -/
@[simp] theorem ofPartialTwoSpread_rank {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    (ofPartialTwoSpread hdim h𝒱).rank = 2 := by
  rw [rank_def, ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by rw [finrank_top, hdim]; omega),
    finrank_top, hdim]; decide

/-- The empty partial 2-spread yields the rank-`2` uniform $q$-matroid `uniform F E 2`. -/
@[simp] theorem ofPartialTwoSpread_empty (hdim : Module.finrank F E = 4)
    (h𝒱 : IsPartialSpread 2 (∅ : Set (Submodule F E))) :
    ofPartialTwoSpread hdim h𝒱 = uniform F E 2 :=
  ext_rk fun V ↦ by
    rw [ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 (Set.notMem_empty V), uniform_rk_apply]

end OfPartialTwoSpread

/-! ### 4. Flats, Open Spaces, Cyclic Flats, and Cyclic-Flat Lattice Operations -/

section OfPartialTwoSpreadFlats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- `ofPartialTwoSpread hdim h𝒱` has no loops: its closure of `⊥` is `⊥`. -/
@[simp] theorem ofPartialTwoSpread_closure_bot {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    (ofPartialTwoSpread hdim h𝒱).closure ⊥ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_; rw [mem_closure_bot_iff] at hx; by_contra hx0
  have h1 : Module.finrank F (F ∙ x) = 1 := finrank_span_singleton hx0
  rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h1] at hx; omega

/-- `ofPartialTwoSpread hdim h𝒱` has no coloops: the cyclic core of `⊤` is `⊤`. -/
@[simp] theorem ofPartialTwoSpread_cyc_top {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    (ofPartialTwoSpread hdim h𝒱).cyc ⊤ = ⊤ := by
  rw [← isCyclic_def, isCyclic_iff_forall_codim_one]
  intro W _ hW; rw [finrank_top, hdim] at hW
  rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), rk_top,
    ofPartialTwoSpread_rank hdim h𝒱]; omega

/-- Flats of `ofPartialTwoSpread hdim h𝒱` are `⊥`, `⊤`, the members of `𝒱`, and the
1-dimensional subspaces contained in no member of `𝒱`. -/
theorem ofPartialTwoSpread_isFlat_iff {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (Z : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱).IsFlat Z ↔
      Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱 ∨ (Module.finrank F Z = 1 ∧ ∀ V ∈ 𝒱, ¬ Z ≤ V) := by
  rw [isFlat_def]; constructor
  · intro hflat
    have hle4 : Module.finrank F Z ≤ 4 := hdim ▸ Submodule.finrank_le Z
    by_cases h0 : Module.finrank F Z = 0
    · exact Or.inl (finrank_eq_zero.mp h0)
    · by_cases h1 : Module.finrank F Z = 1
      · refine Or.inr (Or.inr (Or.inr ⟨h1, fun V hV hZV ↦ ?_⟩))
        obtain ⟨x, hxV, hxZ⟩ := not_le_iff_exists_mem_notMem.mp fun hVZ : V ≤ Z ↦ by
          have := Submodule.finrank_mono hVZ; have := h𝒱.finrank_eq hV; omega
        have hsup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
          hZV hxV hxZ (by rw [h𝒱.finrank_eq hV, h1])
        have hlt := hflat x hxZ
        rw [hsup, ofPartialTwoSpread_rk_of_mem hdim h𝒱 hV,
          ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h1] at hlt; omega
      · by_cases h4 : Module.finrank F Z = 4
        · exact Or.inr (Or.inl (Submodule.eq_top_of_finrank_eq (h4.trans hdim.symm)))
        · by_cases hZ : Z ∈ 𝒱
          · exact Or.inr (Or.inr (Or.inl hZ))
          · exfalso
            obtain ⟨x, -, hxZ⟩ := not_le_iff_exists_mem_notMem.mp fun htop : ⊤ ≤ Z ↦
              h4 (by have := Submodule.finrank_mono htop; rw [finrank_top, hdim] at this; omega)
            have hlt := hflat x hxZ
            have hle := (ofPartialTwoSpread hdim h𝒱).rk_le_rank (Z ⊔ F ∙ x)
            rw [ofPartialTwoSpread_rank hdim h𝒱] at hle
            rw [ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 hZ] at hlt; omega
  · rintro (rfl | rfl | hZ | ⟨h1, hno⟩)
    · intro x hx; rw [rk_bot, bot_sup_eq]
      have hdimx : Module.finrank F (F ∙ x) = 1 :=
        finrank_span_singleton fun h0 ↦ hx (h0 ▸ Submodule.zero_mem _)
      rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), hdimx]; omega
    · exact fun _ hx ↦ absurd Submodule.mem_top hx
    · intro x hx
      have h3 : Module.finrank F ↥(Z ⊔ F ∙ x) = 3 := by
        rw [Submodule.finrank_sup_span_singleton hx, h𝒱.finrank_eq hZ]
      rw [ofPartialTwoSpread_rk_of_mem hdim h𝒱 hZ,
        ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h3]; omega
    · intro x hx
      have h2 : Module.finrank F ↥(Z ⊔ F ∙ x) = 2 := by
        rw [Submodule.finrank_sup_span_singleton hx, h1]
      rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega),
        ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 (fun hm ↦ hno _ hm le_sup_left), h1, h2]; omega

/-- When `𝒱` is a 2-spread, the flats of `ofPartialTwoSpread hdim h𝒱.isPartialSpread` are precisely
`⊥`, `⊤`, and the members of `𝒱`. -/
theorem ofPartialTwoSpread_isFlat_iff_of_isSpread {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsSpread 2 𝒱) (Z : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱.isPartialSpread).IsFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱 := by
  rw [ofPartialTwoSpread_isFlat_iff hdim h𝒱.isPartialSpread]
  refine ⟨?_, Or.imp id (Or.imp id Or.inl)⟩
  rintro (rfl | rfl | hZ | ⟨h1, hno⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hZ)
  · have hne : Z ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at h1; omega
    obtain ⟨x, hxZ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨V, hV, hxV⟩ := h𝒱.exists_mem hx0
    have hZeq : F ∙ x = Z := Submodule.eq_of_le_of_finrank_eq
      (span_le.mpr (Set.singleton_subset_iff.mpr hxZ)) (by rw [finrank_span_singleton hx0, h1])
    exact absurd (hZeq ▸ span_le.mpr (Set.singleton_subset_iff.mpr hxV)) (hno V hV)

end OfPartialTwoSpreadFlats

section OfPartialTwoSpreadCyclicFlats

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Over a field `F`, the open subspaces of `ofPartialTwoSpread hdim h𝒱` are `⊥`, `⊤`, the
members of `𝒱`, and the 3-dimensional subspaces containing no member of `𝒱`. -/
theorem ofPartialTwoSpread_isOpen_iff {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (Z : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱).IsOpen Z ↔
      Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱 ∨ (Module.finrank F Z = 3 ∧ ∀ V ∈ 𝒱, ¬ V ≤ Z) := by
  rw [isOpen_iff_forall_codim_one]; constructor
  · intro hopen
    have hle4 : Module.finrank F Z ≤ 4 := hdim ▸ Submodule.finrank_le Z
    by_cases h0 : Module.finrank F Z = 0
    · exact Or.inl (finrank_eq_zero.mp h0)
    · by_cases h1 : Module.finrank F Z = 1
      · have hbot := hopen ⊥ bot_le (by rw [finrank_bot, h1])
        rw [rk_bot, ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h1] at hbot; omega
      · by_cases h2 : Module.finrank F Z = 2
        · refine Or.inr (Or.inr (Or.inl ?_)); by_contra hZ
          obtain ⟨W, hWZ, hW1⟩ := Submodule.exists_le_and_finrank_eq Z (by omega : 1 ≤ _)
          have hrk := hopen W hWZ (by omega)
          rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega),
            ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 hZ, hW1, h2] at hrk; omega
        · by_cases h3 : Module.finrank F Z = 3
          · refine Or.inr (Or.inr (Or.inr ⟨h3, fun V hV hVZ ↦ ?_⟩))
            have hrk := hopen V hVZ (by rw [h𝒱.finrank_eq hV, h3])
            rw [ofPartialTwoSpread_rk_of_mem hdim h𝒱 hV,
              ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h3] at hrk; omega
          · exact Or.inr (Or.inl (Submodule.eq_top_of_finrank_eq (by omega)))
  · rintro (rfl | rfl | hZ | ⟨h3, hno⟩) W hWZ hW
    · rw [finrank_bot] at hW; omega
    · rw [finrank_top, hdim] at hW
      rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), rk_top,
        ofPartialTwoSpread_rank hdim h𝒱]; omega
    · rw [h𝒱.finrank_eq hZ] at hW
      rw [ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega),
        ofPartialTwoSpread_rk_of_mem hdim h𝒱 hZ]; omega
    · rw [ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 (fun hW𝒱 ↦ hno W hW𝒱 hWZ),
        ofPartialTwoSpread_rk_of_finrank_ne_two hdim h𝒱 (by omega), h3]; omega

/-- Over a field `F`, the cyclic flats of `ofPartialTwoSpread hdim h𝒱` are precisely `⊥`, `⊤`,
and the members of `𝒱`. -/
theorem ofPartialTwoSpread_isCyclicFlat_iff {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (Z : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱 := by
  rw [isCyclicFlat_def, ofPartialTwoSpread_isFlat_iff hdim h𝒱,
    ofPartialTwoSpread_isOpen_iff hdim h𝒱]
  refine ⟨?_, fun h ↦ ⟨Or.imp id (Or.imp id Or.inl) h, Or.imp id (Or.imp id Or.inl) h⟩⟩
  rintro ⟨rfl | rfl | hZ | ⟨h1, _⟩, hO⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hZ)
  · rcases hO with rfl | rfl | hZ | ⟨h3, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hZ)
    · omega

/-- Over a finite field `F`, when `𝒱` is a 2-spread, the open subspaces of
`ofPartialTwoSpread hdim h𝒱.isPartialSpread` are precisely `⊥`, `⊤`, and the members of `𝒱`.
(Finiteness of `F` is essential: over an infinite field, a 2-spread can avoid a hyperplane.) -/
theorem ofPartialTwoSpread_isOpen_iff_of_isSpread [Finite F] {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsSpread 2 𝒱) (Z : Submodule F E) :
    (ofPartialTwoSpread hdim h𝒱.isPartialSpread).IsOpen Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱 := by
  rw [ofPartialTwoSpread_isOpen_iff hdim h𝒱.isPartialSpread]
  refine ⟨?_, Or.imp id (Or.imp id Or.inl)⟩
  rintro (rfl | rfl | hZ | ⟨h3, hno⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hZ)
  · obtain ⟨V, hV, hVZ⟩ := h𝒱.exists_le_of_finrank_three hdim h3; exact absurd hVZ (hno V hV)

/-- For any two cyclic flats `Z₁, Z₂` of `ofPartialTwoSpread hdim h𝒱`, `cyc (Z₁ ⊓ Z₂) = Z₁ ⊓ Z₂`. -/
theorem ofPartialTwoSpread_cyc_inf_eq {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) {Z₁ Z₂ : Submodule F E}
    (hZ₁ : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z₁)
    (hZ₂ : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z₂) :
    (ofPartialTwoSpread hdim h𝒱).cyc (Z₁ ⊓ Z₂) = Z₁ ⊓ Z₂ := by
  have hcf : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat (Z₁ ⊓ Z₂) := by
    rw [ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱] at hZ₁ hZ₂ ⊢
    rcases hZ₁ with rfl | rfl | h₁
    · simp
    · simpa using hZ₂
    · rcases hZ₂ with rfl | rfl | h₂
      · simp
      · simpa using Or.inr (Or.inr h₁)
      · by_cases hEq : Z₁ = Z₂
        · subst hEq; simp [h₁]
        · rw [h𝒱.inf_eq_bot h₁ h₂ hEq]; exact Or.inl rfl
  exact ((ofPartialTwoSpread hdim h𝒱).isCyclic_def _).mp hcf.isCyclic

/-- For any two cyclic flats `Z₁, Z₂` of `ofPartialTwoSpread hdim h𝒱`,
`closure (Z₁ ⊔ Z₂) = Z₁ ⊔ Z₂`. -/
theorem ofPartialTwoSpread_closure_sup_eq {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) {Z₁ Z₂ : Submodule F E}
    (hZ₁ : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z₁)
    (hZ₂ : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z₂) :
    (ofPartialTwoSpread hdim h𝒱).closure (Z₁ ⊔ Z₂) = Z₁ ⊔ Z₂ := by
  have hcf : (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat (Z₁ ⊔ Z₂) := by
    rw [ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱] at hZ₁ hZ₂ ⊢
    rcases hZ₁ with rfl | rfl | h₁
    · simpa using hZ₂
    · simp
    · rcases hZ₂ with rfl | rfl | h₂
      · simpa using Or.inr (Or.inr h₁)
      · simp
      · by_cases hEq : Z₁ = Z₂
        · subst hEq; simp [h₁]
        · right; left; refine Submodule.eq_top_of_finrank_eq ?_
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq Z₁ Z₂
          rw [h𝒱.inf_eq_bot h₁ h₂ hEq, finrank_bot, h𝒱.finrank_eq h₁, h𝒱.finrank_eq h₂] at hmod
          omega
  exact ((ofPartialTwoSpread hdim h𝒱).isFlat_iff_closure_eq _).mp hcf.isFlat

/-- The least cyclic flat of `ofPartialTwoSpread hdim h𝒱` has carrier `⊥`. -/
theorem ofPartialTwoSpread_cyclicFlat_carrier_bot {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    (⊥ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat).carrier = ⊥ := by
  rw [CyclicFlat.carrier_bot, ofPartialTwoSpread_closure_bot]

/-- The greatest cyclic flat of `ofPartialTwoSpread hdim h𝒱` has carrier `⊤`. -/
theorem ofPartialTwoSpread_cyclicFlat_carrier_top {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) :
    (⊤ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat).carrier = ⊤ := by
  rw [CyclicFlat.carrier_top, ofPartialTwoSpread_cyc_top]

/-- In `(ofPartialTwoSpread hdim h𝒱).CyclicFlat`, meet is subspace intersection. -/
theorem ofPartialTwoSpread_cyclicFlat_carrier_inf {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱)
    (Z₁ Z₂ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat) :
    (Z₁ ⊓ Z₂).carrier = Z₁.carrier ⊓ Z₂.carrier :=
  (CyclicFlat.carrier_inf Z₁ Z₂).trans
    (ofPartialTwoSpread_cyc_inf_eq hdim h𝒱 Z₁.isCyclicFlat Z₂.isCyclicFlat)

/-- In `(ofPartialTwoSpread hdim h𝒱).CyclicFlat`, join is subspace sum. -/
theorem ofPartialTwoSpread_cyclicFlat_carrier_sup {𝒱 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱)
    (Z₁ Z₂ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat) :
    (Z₁ ⊔ Z₂).carrier = Z₁.carrier ⊔ Z₂.carrier :=
  (CyclicFlat.carrier_sup Z₁ Z₂).trans
    (ofPartialTwoSpread_closure_sup_eq hdim h𝒱 Z₁.isCyclicFlat Z₂.isCyclicFlat)

end OfPartialTwoSpreadCyclicFlats

/-! ### 5. Converse Characterization of Rank-2 Partial 2-Spread Q-Matroids -/

section Converse

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-matroid `M` has `M.closure ⊥ = ⊥` iff every 1-dimensional subspace has rank `1`. -/
theorem closure_bot_eq_bot_iff (M : QMatroid F E) :
    M.closure ⊥ = ⊥ ↔ ∀ V : Submodule F E, Module.finrank F V = 1 → M.rk V = 1 := by
  constructor
  · intro hbot V hV
    have hne : V ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hV; omega
    obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hVeq : F ∙ x = V := Submodule.eq_of_le_of_finrank_eq
      (span_le.mpr (Set.singleton_subset_iff.mpr hxV)) (by rw [finrank_span_singleton hx0, hV])
    have hxnot : x ∉ M.closure ⊥ := by rw [hbot, Submodule.mem_bot]; exact hx0
    rw [mem_closure_bot_iff, hVeq] at hxnot; have := M.rk_le_finrank V; omega
  · intro h1; refine eq_bot_iff.mpr fun x hx ↦ ?_; rw [mem_closure_bot_iff] at hx
    by_contra hx0; have := h1 (F ∙ x) (finrank_span_singleton hx0); omega

/-- A $q$-matroid `M` has `M.cyc ⊤ = ⊤` iff every codimension-`1` subspace has rank `M.rank`. -/
theorem cyc_top_eq_top_iff (M : QMatroid F E) :
    M.cyc ⊤ = ⊤ ↔
      ∀ V : Submodule F E, Module.finrank F V + 1 = Module.finrank F E → M.rk V = M.rank := by
  rw [← isCyclic_def, isCyclic_iff_forall_codim_one]
  simp only [le_top, finrank_top, rk_top, true_implies]

/-- If every 1-dimensional subspace has rank `1` and every 3-dimensional subspace has rank `2` in
`M`, then `{V | finrank F V = 2 ∧ M.rk V = 1}` is a partial 2-spread. -/
theorem isPartialSpread_finrank_two_rk_one {M : QMatroid F E}
    (h1 : ∀ V : Submodule F E, Module.finrank F V = 1 → M.rk V = 1)
    (h3 : ∀ V : Submodule F E, Module.finrank F V = 3 → M.rk V = 2) :
    IsPartialSpread 2 {V : Submodule F E | Module.finrank F V = 2 ∧ M.rk V = 1} := by
  refine ⟨fun _ hV ↦ hV.1, fun V hV W hW hne ↦ ?_⟩
  by_contra hbot
  have hpos := Nat.pos_of_ne_zero fun h0 ↦ hbot (finrank_eq_zero.mp h0)
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (inf_le_left : V ⊓ W ≤ V) fun hEq ↦
      hne (Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (hV.1.trans hW.1.symm)))
  have hinf1 : Module.finrank F ↥(V ⊓ W) = 1 := by have := hV.1; omega
  have hsup3 : Module.finrank F ↥(V ⊔ W) = 3 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W; rw [hV.1, hW.1, hinf1] at hmod; omega
  have hsub := M.rk_submodular V W; rw [h3 _ hsup3, h1 _ hinf1, hV.2, hW.2] at hsub; omega

/-- Converse characterization (`prop:comb-qmatroid-partial-spread`(2)): any rank-`2` $q$-matroid `M`
on a 4-dimensional space `E` in which every 1-dimensional subspace has rank `1` and every
3-dimensional subspace has rank `2` equals `ofPartialTwoSpread hdim ...` for
`{V | finrank F V = 2 ∧ M.rk V = 1}`. -/
theorem eq_ofPartialTwoSpread_of_finrank_one_three {M : QMatroid F E}
    (hdim : Module.finrank F E = 4) (hrk : M.rank = 2)
    (h1 : ∀ V : Submodule F E, Module.finrank F V = 1 → M.rk V = 1)
    (h3 : ∀ V : Submodule F E, Module.finrank F V = 3 → M.rk V = 2) :
    M = ofPartialTwoSpread hdim (isPartialSpread_finrank_two_rk_one h1 h3) := by
  have hsp := isPartialSpread_finrank_two_rk_one h1 h3
  refine ext_rk fun U ↦ ?_
  have hle4 : Module.finrank F U ≤ 4 := hdim ▸ Submodule.finrank_le U
  by_cases h0 : Module.finrank F U = 0
  · rw [finrank_eq_zero.mp h0, rk_bot, rk_bot]
  · by_cases h1U : Module.finrank F U = 1
    · rw [h1 U h1U, ofPartialTwoSpread_rk_of_finrank_ne_two hdim hsp (by omega), h1U]; rfl
    · by_cases h2U : Module.finrank F U = 2
      · obtain ⟨L, hLU, hL1⟩ := Submodule.exists_le_and_finrank_eq U (by omega : 1 ≤ _)
        have hlo : 1 ≤ M.rk U := h1 L hL1 ▸ M.rk_mono hLU
        have hhi : M.rk U ≤ 2 := hrk ▸ M.rk_le_rank U
        by_cases hU1 : M.rk U = 1
        · rw [hU1, ofPartialTwoSpread_rk_of_mem hdim hsp ⟨h2U, hU1⟩]
        · have hU2 : M.rk U = 2 := by omega
          rw [hU2, ofPartialTwoSpread_rk_of_not_mem hdim hsp fun hm ↦ hU1 hm.2, h2U]; rfl
      · by_cases h3U : Module.finrank F U = 3
        · rw [h3 U h3U, ofPartialTwoSpread_rk_of_finrank_ne_two hdim hsp (by omega), h3U]; rfl
        · have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
          rw [htop, rk_top, rk_top, hrk, ofPartialTwoSpread_rank]

/-- For a rank-`2` $q$-matroid `M` on a 4-dimensional space with `M.closure ⊥ = ⊥` and
`M.cyc ⊤ = ⊤`, `{V | finrank F V = 2 ∧ M.rk V = 1}` is a partial 2-spread. -/
theorem isPartialSpread_finrank_two_rk_one_of_closure_cyc {M : QMatroid F E}
    (hdim : Module.finrank F E = 4) (hrk : M.rank = 2)
    (hbot : M.closure ⊥ = ⊥) (htop : M.cyc ⊤ = ⊤) :
    IsPartialSpread 2 {V : Submodule F E | Module.finrank F V = 2 ∧ M.rk V = 1} :=
  isPartialSpread_finrank_two_rk_one ((closure_bot_eq_bot_iff M).mp hbot)
    fun V hV ↦ hrk ▸ (cyc_top_eq_top_iff M).mp htop V (by omega)

/-- Converse characterization in closure / cyclic-core form: any rank-`2` $q$-matroid `M` on a
4-dimensional space with `M.closure ⊥ = ⊥` and `M.cyc ⊤ = ⊤` equals
`ofPartialTwoSpread hdim ...` for `{V | finrank F V = 2 ∧ M.rk V = 1}`. -/
theorem eq_ofPartialTwoSpread_of_closure_bot_cyc_top {M : QMatroid F E}
    (hdim : Module.finrank F E = 4) (hrk : M.rank = 2)
    (hbot : M.closure ⊥ = ⊥) (htop : M.cyc ⊤ = ⊤) :
    M = ofPartialTwoSpread hdim
      (isPartialSpread_finrank_two_rk_one_of_closure_cyc hdim hrk hbot htop) :=
  eq_ofPartialTwoSpread_of_finrank_one_three hdim hrk ((closure_bot_eq_bot_iff M).mp hbot)
    fun V hV ↦ hrk ▸ (cyc_top_eq_top_iff M).mp htop V (by omega)

end Converse

/-! ### 6. Bijective Equivalence and Cyclic-Flat / Flat Order Isomorphisms -/

section BijectiveEquivalence

variable {F E : Type*} [DivisionRing F] [Finite F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E]

private lemma exists_equiv_of_ncard_eq {S T : Set (Submodule F E)}
    (hcard : S.ncard = T.ncard) : Nonempty (S ≃ T) := by
  have : Finite E := Module.finite_of_finite F
  have hS : S.Finite := Set.toFinite S; have hT : T.Finite := Set.toFinite T
  have : Fintype S := hS.fintype; have : Fintype T := hT.fintype
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [← Set.toFinset_card, ← Set.toFinset_card, ← Set.ncard_coe_finset S.toFinset,
    ← Set.ncard_coe_finset T.toFinset, Set.coe_toFinset, Set.coe_toFinset]; exact hcard

omit [Finite F] [FiniteDimensional F E] in
private noncomputable def spreadExtFun {𝒱 𝒲 : Set (Submodule F E)} (e : 𝒱 ≃ 𝒲)
    (Z : Submodule F E) : Submodule F E :=
  @dite _ (Z ∈ 𝒱) (Classical.propDecidable _) (fun h ↦ (e ⟨Z, h⟩).val) (fun _ ↦ Z)

omit [Finite F] [FiniteDimensional F E] in
private lemma spreadExtFun_mem {𝒱 𝒲 : Set (Submodule F E)} (e : 𝒱 ≃ 𝒲)
    {Z : Submodule F E} (hZ : Z ∈ 𝒱) : spreadExtFun e Z = (e ⟨Z, hZ⟩).val := dite_eq_left hZ

omit [Finite F] [FiniteDimensional F E] in
private lemma spreadExtFun_not_mem {𝒱 𝒲 : Set (Submodule F E)} (e : 𝒱 ≃ 𝒲)
    {Z : Submodule F E} (hZ : Z ∉ 𝒱) : spreadExtFun e Z = Z := dite_eq_right hZ

private lemma exists_spreadSublattice_orderIso {𝒱 𝒲 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (h𝒲 : IsPartialSpread 2 𝒲)
    (hcard : 𝒱.ncard = 𝒲.ncard) :
    ∃ ψ : {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱} ≃o
        {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒲},
      (∀ Z, Module.finrank F (ψ Z).val = Module.finrank F Z.val) ∧
        ∀ Z, (ofPartialTwoSpread hdim h𝒲).rk (ψ Z).val =
          (ofPartialTwoSpread hdim h𝒱).rk Z.val := by
  obtain ⟨e⟩ := exists_equiv_of_ncard_eq (F := F) (E := E) hcard
  have hbot : ∀ {𝒮 : Set (Submodule F E)}, IsPartialSpread 2 𝒮 → (⊥ : Submodule F E) ∉ 𝒮 :=
    fun h𝒮 h ↦ by have := h𝒮.finrank_eq h; rw [finrank_bot] at this; omega
  have htop : ∀ {𝒮 : Set (Submodule F E)}, IsPartialSpread 2 𝒮 → (⊤ : Submodule F E) ∉ 𝒮 :=
    fun h𝒮 h ↦ by have := h𝒮.finrank_eq h; rw [finrank_top, hdim] at this; omega
  have hfb := spreadExtFun_not_mem e (hbot h𝒱); have hft := spreadExtFun_not_mem e (htop h𝒱)
  have hgb := spreadExtFun_not_mem e.symm (hbot h𝒲)
  have hgt := spreadExtFun_not_mem e.symm (htop h𝒲)
  let ψ : {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱} ≃o
      {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒲} :=
    { toFun := fun ⟨Z, hZ⟩ ↦ ⟨spreadExtFun e Z, by
        rcases hZ with rfl | rfl | h
        · exact Or.inl hfb
        · exact Or.inr (Or.inl hft)
        · exact Or.inr (Or.inr (spreadExtFun_mem e h ▸ (e ⟨_, h⟩).property))⟩
      invFun := fun ⟨Z, hZ⟩ ↦ ⟨spreadExtFun e.symm Z, by
        rcases hZ with rfl | rfl | h
        · exact Or.inl hgb
        · exact Or.inr (Or.inl hgt)
        · exact Or.inr (Or.inr (spreadExtFun_mem e.symm h ▸ (e.symm ⟨_, h⟩).property))⟩
      left_inv := fun ⟨Z, hZ⟩ ↦ Subtype.ext <| by
        change spreadExtFun e.symm (spreadExtFun e Z) = Z; rcases hZ with rfl | rfl | h
        · rw [hfb, hgb]
        · rw [hft, hgt]
        · rw [spreadExtFun_mem e h, spreadExtFun_mem e.symm (e ⟨Z, h⟩).property]
          exact congrArg Subtype.val (e.symm_apply_apply _)
      right_inv := fun ⟨Z, hZ⟩ ↦ Subtype.ext <| by
        change spreadExtFun e (spreadExtFun e.symm Z) = Z; rcases hZ with rfl | rfl | h
        · rw [hgb, hfb]
        · rw [hgt, hft]
        · rw [spreadExtFun_mem e.symm h, spreadExtFun_mem e (e.symm ⟨Z, h⟩).property]
          exact congrArg Subtype.val (e.apply_symm_apply _)
      map_rel_iff' := fun {Z₁ Z₂} ↦ by
        change spreadExtFun e Z₁.val ≤ spreadExtFun e Z₂.val ↔ Z₁.val ≤ Z₂.val
        rcases Z₁ with ⟨Z₁, rfl | rfl | h₁⟩
        · simp [hfb]
        · rcases Z₂ with ⟨Z₂, rfl | rfl | h₂⟩
          · simp [hft, hfb]
          · simp [hft]
          · rw [hft, spreadExtFun_mem e h₂, top_le_iff, top_le_iff]
            exact iff_of_false (fun h ↦ htop h𝒲 (h ▸ (e ⟨Z₂, h₂⟩).property))
              (fun h ↦ htop h𝒱 (h ▸ h₂))
        · rcases Z₂ with ⟨Z₂, rfl | rfl | h₂⟩
          · rw [spreadExtFun_mem e h₁, hfb, le_bot_iff, le_bot_iff]
            exact iff_of_false (fun h ↦ hbot h𝒲 (h ▸ (e ⟨Z₁, h₁⟩).property))
              (fun h ↦ hbot h𝒱 (h ▸ h₁))
          · simp [hft]
          · rw [spreadExtFun_mem e h₁, spreadExtFun_mem e h₂]
            have h𝒱eq : Z₁ ≤ Z₂ ↔ Z₁ = Z₂ := ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq h
              ((h𝒱.finrank_eq h₁).trans (h𝒱.finrank_eq h₂).symm), fun h ↦ h ▸ le_rfl⟩
            have h𝒲eq : (e ⟨Z₁, h₁⟩).val ≤ (e ⟨Z₂, h₂⟩).val ↔
                (e ⟨Z₁, h₁⟩).val = (e ⟨Z₂, h₂⟩).val :=
              ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq h
                ((h𝒲.finrank_eq (e ⟨Z₁, h₁⟩).property).trans
                  (h𝒲.finrank_eq (e ⟨Z₂, h₂⟩).property).symm),
                fun h ↦ h ▸ le_rfl⟩
            rw [h𝒱eq, h𝒲eq, ← Subtype.ext_iff, e.apply_eq_iff_eq, Subtype.ext_iff] }
  refine ⟨ψ, fun ⟨Z, hZ⟩ ↦ ?_, fun ⟨Z, hZ⟩ ↦ ?_⟩
  · change Module.finrank F (spreadExtFun e Z) = Module.finrank F Z; rcases hZ with rfl | rfl | h
    · rw [hfb]
    · rw [hft]
    · rw [spreadExtFun_mem e h, h𝒲.finrank_eq (e ⟨Z, h⟩).property, h𝒱.finrank_eq h]
  · change (ofPartialTwoSpread hdim h𝒲).rk (spreadExtFun e Z) = (ofPartialTwoSpread hdim h𝒱).rk Z
    rcases hZ with rfl | rfl | h
    · rw [hfb, rk_bot, rk_bot]
    · rw [hft, rk_top, rk_top, ofPartialTwoSpread_rank, ofPartialTwoSpread_rank]
    · rw [spreadExtFun_mem e h, ofPartialTwoSpread_rk_of_mem hdim h𝒲 (e ⟨Z, h⟩).property,
        ofPartialTwoSpread_rk_of_mem hdim h𝒱 h]

omit [Finite F] [FiniteDimensional F E] in
private noncomputable def twoPieceFun {A B S : Set (Submodule F E)}
    (e₁ : A ≃ B) (e₂ : ↥(S \ A) ≃ ↥(S \ B)) (V : Submodule F E) : Submodule F E :=
  @dite _ (V ∈ A) (Classical.propDecidable _) (fun h1 ↦ (e₁ ⟨V, h1⟩).val) fun h1 ↦
    @dite _ (V ∈ S) (Classical.propDecidable _) (fun h2 ↦ (e₂ ⟨V, h2, h1⟩).val) (fun _ ↦ V)

omit [Finite F] [FiniteDimensional F E] in
private lemma twoPieceFun_left_inv {A B S : Set (Submodule F E)} (hBS : B ⊆ S)
    (e₁ : A ≃ B) (e₂ : ↥(S \ A) ≃ ↥(S \ B)) (V : Submodule F E) :
    twoPieceFun e₁.symm e₂.symm (twoPieceFun e₁ e₂ V) = V := by
  by_cases h1 : V ∈ A
  · have hv : twoPieceFun e₁ e₂ V = (e₁ ⟨V, h1⟩).val := dite_eq_left h1
    rw [hv, show twoPieceFun e₁.symm e₂.symm (e₁ ⟨V, h1⟩).val = _ from
      dite_eq_left (e₁ ⟨V, h1⟩).property]
    exact congrArg Subtype.val (e₁.symm_apply_apply _)
  · by_cases h2 : V ∈ S
    · have hv : twoPieceFun e₁ e₂ V = (e₂ ⟨V, h2, h1⟩).val := by
        dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_left h2]
      have hm := (e₂ ⟨V, h2, h1⟩).property
      have hback : twoPieceFun e₁.symm e₂.symm (e₂ ⟨V, h2, h1⟩).val =
          (e₂.symm ⟨(e₂ ⟨V, h2, h1⟩).val, hm.1, hm.2⟩).val := by
        dsimp only [twoPieceFun]; rw [dite_eq_right hm.2, dite_eq_left hm.1]
      rw [hv, hback]; exact congrArg Subtype.val (e₂.symm_apply_apply _)
    · have hv : twoPieceFun e₁ e₂ V = V := by
        dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_right h2]
      rw [hv]; dsimp only [twoPieceFun]; rw [dite_eq_right (fun h ↦ h2 (hBS h)), dite_eq_right h2]

/-- Bijective equivalence of partial 2-spread $q$-matroids: over a finite division ring `F`, for
any two partial 2-spreads `𝒱, 𝒲` of the same cardinality in a 4-dimensional space `E`, there
exists a dimension-preserving bijection `α : Submodule F E ≃ Submodule F E` preserving rank
between `ofPartialTwoSpread hdim h𝒱` and `ofPartialTwoSpread hdim h𝒲`. -/
theorem ofPartialTwoSpread_exists_equiv_rk {𝒱 𝒲 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (h𝒲 : IsPartialSpread 2 𝒲)
    (hcard : 𝒱.ncard = 𝒲.ncard) :
    ∃ α : Submodule F E ≃ Submodule F E,
      (∀ V : Submodule F E, Module.finrank F (α V) = Module.finrank F V) ∧
        ∀ V : Submodule F E,
          (ofPartialTwoSpread hdim h𝒱).rk V = (ofPartialTwoSpread hdim h𝒲).rk (α V) := by
  have : Finite E := Module.finite_of_finite F
  let S₂ : Set (Submodule F E) := {V : Submodule F E | Module.finrank F V = 2}
  have h𝒱S : 𝒱 ⊆ S₂ := fun V hV ↦ h𝒱.finrank_eq hV
  have h𝒲S : 𝒲 ⊆ S₂ := fun V hV ↦ h𝒲.finrank_eq hV
  have hdiff_card : (S₂ \ 𝒱).ncard = (S₂ \ 𝒲).ncard := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset h𝒱S (Set.toFinite S₂)
    have h2 := Set.ncard_sdiff_add_ncard_of_subset h𝒲S (Set.toFinite S₂); omega
  obtain ⟨e₁⟩ := exists_equiv_of_ncard_eq (F := F) (E := E) hcard
  obtain ⟨e₂⟩ := exists_equiv_of_ncard_eq (F := F) (E := E) hdiff_card
  let α : Submodule F E ≃ Submodule F E :=
    ⟨twoPieceFun e₁ e₂, twoPieceFun e₁.symm e₂.symm,
      twoPieceFun_left_inv h𝒲S e₁ e₂, twoPieceFun_left_inv h𝒱S e₁.symm e₂.symm⟩
  have hdimα : ∀ V : Submodule F E, Module.finrank F (α V) = Module.finrank F V := fun V ↦ by
    change Module.finrank F (twoPieceFun e₁ e₂ V) = Module.finrank F V
    by_cases h1 : V ∈ 𝒱
    · rw [show twoPieceFun e₁ e₂ V = (e₁ ⟨V, h1⟩).val from dite_eq_left h1,
        h𝒲.finrank_eq (e₁ ⟨V, h1⟩).property, h𝒱.finrank_eq h1]
    · by_cases h2 : V ∈ S₂
      · rw [show twoPieceFun e₁ e₂ V = (e₂ ⟨V, h2, h1⟩).val from by
          dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_left h2],
          (e₂ ⟨V, h2, h1⟩).property.1, h2]
      · rw [show twoPieceFun e₁ e₂ V = V from by
          dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_right h2]]
  have hmemα : ∀ V : Submodule F E, α V ∈ 𝒲 ↔ V ∈ 𝒱 := fun V ↦ by
    change twoPieceFun e₁ e₂ V ∈ 𝒲 ↔ V ∈ 𝒱
    by_cases h1 : V ∈ 𝒱
    · rw [show twoPieceFun e₁ e₂ V = (e₁ ⟨V, h1⟩).val from dite_eq_left h1]
      exact iff_of_true (e₁ ⟨V, h1⟩).property h1
    · by_cases h2 : V ∈ S₂
      · rw [show twoPieceFun e₁ e₂ V = (e₂ ⟨V, h2, h1⟩).val from by
          dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_left h2]]
        exact iff_of_false (e₂ ⟨V, h2, h1⟩).property.2 h1
      · rw [show twoPieceFun e₁ e₂ V = V from by
          dsimp only [twoPieceFun]; rw [dite_eq_right h1, dite_eq_right h2]]
        exact iff_of_false (fun h ↦ h2 (h𝒲S h)) h1
  refine ⟨α, hdimα, fun V ↦ ?_⟩
  by_cases h1 : V ∈ 𝒱
  · rw [ofPartialTwoSpread_rk_of_mem hdim h𝒱 h1,
      ofPartialTwoSpread_rk_of_mem hdim h𝒲 ((hmemα V).mpr h1)]
  · rw [ofPartialTwoSpread_rk_of_not_mem hdim h𝒱 h1,
      ofPartialTwoSpread_rk_of_not_mem hdim h𝒲 (mt (hmemα V).mp h1), hdimα V]

/-- Over a finite division ring `F`, any two 2-spreads `𝒱, 𝒲` in a 4-dimensional space yield a
rank- and dimension-preserving order isomorphism between their flat lattices. -/
theorem ofPartialTwoSpread_exists_flat_orderIso {𝒱 𝒲 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsSpread 2 𝒱) (h𝒲 : IsSpread 2 𝒲) :
    ∃ φ : (ofPartialTwoSpread hdim h𝒱.isPartialSpread).Flat ≃o
        (ofPartialTwoSpread hdim h𝒲.isPartialSpread).Flat,
      (∀ Z, Module.finrank F (φ Z).carrier = Module.finrank F Z.carrier) ∧
        ∀ Z, (ofPartialTwoSpread hdim h𝒲.isPartialSpread).rk (φ Z).carrier =
          (ofPartialTwoSpread hdim h𝒱.isPartialSpread).rk Z.carrier := by
  cases nonempty_fintype F
  have hcard := (h𝒱.ncard_eq_sq_add_one hdim).trans (h𝒲.ncard_eq_sq_add_one hdim).symm
  obtain ⟨ψ, hψdim, hψrk⟩ :=
    exists_spreadSublattice_orderIso hdim h𝒱.isPartialSpread h𝒲.isPartialSpread hcard
  let i₁ : (ofPartialTwoSpread hdim h𝒱.isPartialSpread).Flat ≃o
      {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱} :=
    ⟨⟨fun Z ↦ ⟨Z.carrier, (ofPartialTwoSpread_isFlat_iff_of_isSpread hdim h𝒱 _).mp Z.isFlat⟩,
      fun Z ↦ ⟨Z.val, (ofPartialTwoSpread_isFlat_iff_of_isSpread hdim h𝒱 _).mpr Z.property⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  let i₂ : {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒲} ≃o
      (ofPartialTwoSpread hdim h𝒲.isPartialSpread).Flat :=
    ⟨⟨fun Z ↦ ⟨Z.val, (ofPartialTwoSpread_isFlat_iff_of_isSpread hdim h𝒲 _).mpr Z.property⟩,
      fun Z ↦ ⟨Z.carrier, (ofPartialTwoSpread_isFlat_iff_of_isSpread hdim h𝒲 _).mp Z.isFlat⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  exact ⟨(i₁.trans ψ).trans i₂, fun Z ↦ hψdim (i₁ Z), fun Z ↦ hψrk (i₁ Z)⟩

end BijectiveEquivalence

section CyclicFlatOrderIso

variable {F E : Type*} [Field F] [Finite F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E]

/-- Over a finite field `F`, partial 2-spreads `𝒱, 𝒲` of equal cardinality in a 4-dimensional
space yield a rank- and dimension-preserving order isomorphism between their cyclic-flat lattices
`(ofPartialTwoSpread hdim h𝒱).CyclicFlat` and `(ofPartialTwoSpread hdim h𝒲).CyclicFlat`. -/
theorem ofPartialTwoSpread_exists_cyclicFlat_orderIso {𝒱 𝒲 : Set (Submodule F E)}
    (hdim : Module.finrank F E = 4) (h𝒱 : IsPartialSpread 2 𝒱) (h𝒲 : IsPartialSpread 2 𝒲)
    (hcard : 𝒱.ncard = 𝒲.ncard) :
    ∃ φ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat ≃o (ofPartialTwoSpread hdim h𝒲).CyclicFlat,
      (∀ Z, Module.finrank F (φ Z).carrier = Module.finrank F Z.carrier) ∧
        ∀ Z, (ofPartialTwoSpread hdim h𝒲).rk (φ Z).carrier =
          (ofPartialTwoSpread hdim h𝒱).rk Z.carrier := by
  obtain ⟨ψ, hψdim, hψrk⟩ := exists_spreadSublattice_orderIso hdim h𝒱 h𝒲 hcard
  let i₁ : (ofPartialTwoSpread hdim h𝒱).CyclicFlat ≃o
      {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒱} :=
    ⟨⟨fun Z ↦ ⟨Z.carrier, (ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 _).mp Z.isCyclicFlat⟩,
      fun Z ↦ ⟨Z.val, (ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 _).mpr Z.property⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  let i₂ : {Z : Submodule F E // Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ 𝒲} ≃o
      (ofPartialTwoSpread hdim h𝒲).CyclicFlat :=
    ⟨⟨fun Z ↦ ⟨Z.val, (ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒲 _).mpr Z.property⟩,
      fun Z ↦ ⟨Z.carrier, (ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒲 _).mp Z.isCyclicFlat⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
  exact ⟨(i₁.trans ψ).trans i₂, fun Z ↦ hψdim (i₁ Z), fun Z ↦ hψrk (i₁ Z)⟩

end CyclicFlatOrderIso

/-! ### 7. Concrete Witnesses over `ZMod 2` -/

section Witnesses

private def zmodTwoGraphMap (a b c d : ZMod 2) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun v := ![v 0, v 1, a * v 0 + b * v 1, c * v 0 + d * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

private def zmodTwoInfMap : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun v := ![0, 0, v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp

private lemma zmodTwoGraphMap_finrank (a b c d : ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (zmodTwoGraphMap a b c d)) = 2 := by
  have hinj : Function.Injective (zmodTwoGraphMap a b c d) := fun u v h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; ext i; fin_cases i <;> assumption
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma zmodTwoInfMap_finrank :
    Module.finrank (ZMod 2) (LinearMap.range zmodTwoInfMap) = 2 := by
  have hinj : Function.Injective zmodTwoInfMap := fun u v h ↦ by
    have h0 := congrFun h 2; have h1 := congrFun h 3; ext i; fin_cases i <;> assumption
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma zmodTwoInf_inf_graph (a b c d : ZMod 2) :
    LinearMap.range zmodTwoInfMap ⊓ LinearMap.range (zmodTwoGraphMap a b c d) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  have h0 : v 0 = 0 := congrFun hv 0; have h1 : v 1 = 0 := congrFun hv 1
  have h2 : u 0 = 0 := by simpa [zmodTwoInfMap, zmodTwoGraphMap, h0, h1] using (congrFun hv 2).symm
  have h3 : u 1 = 0 := by simpa [zmodTwoInfMap, zmodTwoGraphMap, h0, h1] using (congrFun hv 3).symm
  ext i; fin_cases i <;> simp [zmodTwoInfMap, h2, h3]

private lemma zmodTwo_lin_eq_zero : ∀ a b c d u₀ u₁ : ZMod 2,
    a * d - b * c ≠ 0 → a * u₀ + b * u₁ = 0 → c * u₀ + d * u₁ = 0 → u₀ = 0 ∧ u₁ = 0 := by decide

private lemma zmodTwoGraph_inf_graph {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 2}
    (hdet : (a₁ - a₂) * (d₁ - d₂) - (b₁ - b₂) * (c₁ - c₂) ≠ 0) :
    LinearMap.range (zmodTwoGraphMap a₁ b₁ c₁ d₁) ⊓
        LinearMap.range (zmodTwoGraphMap a₂ b₂ c₂ d₂) = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  have h0 : v 0 = u 0 := congrFun hv 0; have h1 : v 1 = u 1 := congrFun hv 1
  have h2 : (a₁ - a₂) * u 0 + (b₁ - b₂) * u 1 = 0 := by
    have h := congrFun hv 2; simp only [zmodTwoGraphMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1] at h
    calc (a₁ - a₂) * u 0 + (b₁ - b₂) * u 1
        = (a₁ * u 0 + b₁ * u 1) - (a₂ * u 0 + b₂ * u 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have h3 : (c₁ - c₂) * u 0 + (d₁ - d₂) * u 1 = 0 := by
    have h := congrFun hv 3; simp only [zmodTwoGraphMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1] at h
    calc (c₁ - c₂) * u 0 + (d₁ - d₂) * u 1
        = (c₁ * u 0 + d₁ * u 1) - (c₂ * u 0 + d₂ * u 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  obtain ⟨hu0, hu1⟩ := zmodTwo_lin_eq_zero _ _ _ _ (u 0) (u 1) hdet h2 h3
  ext i; fin_cases i <;> simp [zmodTwoGraphMap, hu0, hu1]

private lemma zmodTwo_span_eq_range (f : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2)) :
    ((ZMod 2) ∙ f ![1, 0]) ⊔ ((ZMod 2) ∙ f ![0, 1]) = LinearMap.range f := by
  ext x; simp only [Submodule.mem_sup, Submodule.mem_span_singleton, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨![a, b], ?_⟩
    rw [show (![a, b] : Fin 2 → ZMod 2) = a • ![1, 0] + b • ![0, 1] by
      ext i; fin_cases i <;> simp, map_add, map_smul, map_smul]
  · rintro ⟨v, rfl⟩
    refine ⟨v 0 • f ![1, 0], ⟨v 0, rfl⟩, v 1 • f ![0, 1], ⟨v 1, rfl⟩, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg f (funext fun i ↦ by fin_cases i <;> simp)

/-- Concrete nonempty partial 2-spread witness over `ZMod 2`: the two complementary coordinate
planes `span {e₀, e₁}` and `span {e₂, e₃}` in `Fin 4 → ZMod 2` form a partial 2-spread. -/
theorem zmod_two_pair_isPartialSpread :
    IsPartialSpread 2
      ({((ZMod 2) ∙ (![1, 0, 0, 0] : Fin 4 → ZMod 2)) ⊔
          ((ZMod 2) ∙ (![0, 1, 0, 0] : Fin 4 → ZMod 2)),
        ((ZMod 2) ∙ (![0, 0, 1, 0] : Fin 4 → ZMod 2)) ⊔
          ((ZMod 2) ∙ (![0, 0, 0, 1] : Fin 4 → ZMod 2))} :
        Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) := by
  have he12 := zmodTwo_span_eq_range (zmodTwoGraphMap 0 0 0 0)
  have he34 := zmodTwo_span_eq_range zmodTwoInfMap
  simp only [zmodTwoGraphMap, zmodTwoInfMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at he12 he34
  rw [he12, he34, isPartialSpread_iff]; refine ⟨?_, ?_⟩
  · rintro _ (rfl | rfl)
    · exact zmodTwoGraphMap_finrank 0 0 0 0
    · exact zmodTwoInfMap_finrank
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne
    · exact absurd rfl hne
    · rw [inf_comm]; exact zmodTwoInf_inf_graph 0 0 0 0
    · exact zmodTwoInf_inf_graph 0 0 0 0
    · exact absurd rfl hne

/-- Concrete $q$-matroid and non-spread witness over `ZMod 2`: the two complementary coordinate
planes `V₁, V₂` in `Fin 4 → ZMod 2` do not form a 2-spread, and
`M := ofPartialTwoSpread _ zmod_two_pair_isPartialSpread` has `M.rank = 2`, `M.rk V₁ = 1`,
`M.IsCyclicFlat V₁`, `M.IsFlat L`, and `¬ M.IsCyclicFlat L` for `L = (ZMod 2) ∙ ![1, 0, 1, 0]`. -/
theorem ofPartialTwoSpread_zmod_two_pair_witness :
    let V₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      ((ZMod 2) ∙ (![1, 0, 0, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 1, 0, 0] : Fin 4 → ZMod 2))
    let V₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      ((ZMod 2) ∙ (![0, 0, 1, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 0, 0, 1] : Fin 4 → ZMod 2))
    let M := ofPartialTwoSpread
      (by rw [Module.finrank_fin_fun] : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4)
      zmod_two_pair_isPartialSpread
    let L : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 1, 0] : Fin 4 → ZMod 2)
    ¬ IsSpread 2 ({V₁, V₂} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
      M.rank = 2 ∧ M.rk V₁ = 1 ∧ M.IsCyclicFlat V₁ ∧ M.IsFlat L ∧ ¬ M.IsCyclicFlat L := by
  intro V₁ V₂ M L
  have hdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by rw [Module.finrank_fin_fun]
  have hne : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hL1 : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hne
  have he12 := zmodTwo_span_eq_range (zmodTwoGraphMap 0 0 0 0)
  have he34 := zmodTwo_span_eq_range zmodTwoInfMap
  simp only [zmodTwoGraphMap, zmodTwoInfMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at he12 he34
  have hnot_mem : ∀ V ∈ ({V₁, V₂} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))),
      (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∉ V := by
    rintro _ (rfl | rfl) hxV
    · rw [show V₁ = LinearMap.range (zmodTwoGraphMap 0 0 0 0) from he12] at hxV
      rcases hxV with ⟨v, hv⟩; have h2 := congrFun hv 2; simp [zmodTwoGraphMap] at h2
    · rw [show V₂ = LinearMap.range zmodTwoInfMap from he34] at hxV
      rcases hxV with ⟨v, hv⟩; have h0 := congrFun hv 0; simp [zmodTwoInfMap] at h0
  refine ⟨fun hsp ↦ let ⟨V, hV, hxV⟩ := hsp.exists_mem hne; hnot_mem V hV hxV,
    ofPartialTwoSpread_rank hdim zmod_two_pair_isPartialSpread,
    ofPartialTwoSpread_rk_of_mem hdim zmod_two_pair_isPartialSpread (Or.inl rfl),
    (ofPartialTwoSpread_isCyclicFlat_iff hdim zmod_two_pair_isPartialSpread V₁).mpr
      (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
  · rw [ofPartialTwoSpread_isFlat_iff hdim zmod_two_pair_isPartialSpread]
    exact Or.inr (Or.inr (Or.inr ⟨hL1, fun V hV hLV ↦
      hnot_mem V hV (hLV (Submodule.mem_span_singleton_self _))⟩))
  · intro hCF
    rcases (ofPartialTwoSpread_isCyclicFlat_iff hdim zmod_two_pair_isPartialSpread L).mp hCF with
      hbot | htop | hmem
    · rw [hbot, finrank_bot] at hL1; omega
    · rw [htop, finrank_top, hdim] at hL1; omega
    · have := zmod_two_pair_isPartialSpread.finrank_eq hmem; omega

/-- Concrete full 2-spread witness over `ZMod 2`: `Fin 4 → ZMod 2` admits a 2-spread of cardinality
`5 = 2^2 + 1`. -/
theorem exists_isSpread_two_zmod_two_fin_four :
    ∃ 𝒱 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)), IsSpread 2 𝒱 ∧ 𝒱.ncard = 5 := by
  let V₀ := LinearMap.range zmodTwoInfMap
  let V₁ := LinearMap.range (zmodTwoGraphMap 0 0 0 0)
  let V₂ := LinearMap.range (zmodTwoGraphMap 1 0 0 1)
  let V₃ := LinearMap.range (zmodTwoGraphMap 0 1 1 1)
  let V₄ := LinearMap.range (zmodTwoGraphMap 1 1 1 0)
  let 𝒱 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {V₀, V₁, V₂, V₃, V₄}
  have hcov : ∀ a b c d : ZMod 2, (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) ∨ (c = a ∧ d = b) ∨
      (c = b ∧ d = a + b) ∨ (c = a + b ∧ d = a) := by decide
  have hsp : IsSpread 2 𝒱 := by
    refine ⟨⟨?_, ?_⟩, fun x _ ↦ ?_⟩
    · rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact zmodTwoInfMap_finrank
      · exact zmodTwoGraphMap_finrank 0 0 0 0
      · exact zmodTwoGraphMap_finrank 1 0 0 1
      · exact zmodTwoGraphMap_finrank 0 1 1 1
      · exact zmodTwoGraphMap_finrank 1 1 1 0
    · rintro _ (rfl | rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl | rfl) hne
      all_goals first
        | exact absurd rfl hne
        | exact zmodTwoInf_inf_graph _ _ _ _
        | (rw [inf_comm]; exact zmodTwoInf_inf_graph _ _ _ _)
        | exact zmodTwoGraph_inf_graph (by decide)
    · rcases hcov (x 0) (x 1) (x 2) (x 3) with ⟨h0, h1⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact ⟨V₀, Or.inl rfl, ⟨![x 2, x 3], funext fun i ↦ by
          fin_cases i <;> simp [zmodTwoInfMap, h0, h1]⟩⟩
      · exact ⟨V₁, Or.inr (Or.inl rfl), ⟨![x 0, x 1], funext fun i ↦ by
          fin_cases i <;> simp [zmodTwoGraphMap, h2, h3]⟩⟩
      · exact ⟨V₂, Or.inr (Or.inr (Or.inl rfl)), ⟨![x 0, x 1], funext fun i ↦ by
          fin_cases i <;> simp [zmodTwoGraphMap, h2, h3]⟩⟩
      · exact ⟨V₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨![x 0, x 1], funext fun i ↦ by
          fin_cases i <;> simp [zmodTwoGraphMap, h2, h3]⟩⟩
      · exact ⟨V₄, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨![x 0, x 1], funext fun i ↦ by
          fin_cases i <;> simp [zmodTwoGraphMap, h2, h3]⟩⟩
  refine ⟨𝒱, hsp, ?_⟩
  simpa [ZMod.card] using hsp.ncard_eq_sq_add_one (by rw [Module.finrank_fin_fun])

end Witnesses

end QMatroid
