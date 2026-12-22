module

public import PaperLib.Combinatorics.Hypergraph.TightPath

import Mathlib.Data.Finset.Sort

/-!
# Iterated Down-Set Poset Towers and Monotone Tight-Path Ramsey Theory

This module develops the Moshkovitz–Shapira iterated down-set poset tower over `Fin a × Fin b`
together with the Ramsey and order-preserving one-vertex extension theory of monotone tight paths
in `2`-colored vertex-ordered complete `r`-uniform hypergraphs:

1. **Iterated down-set poset tower (`PosetTowerStep`, `DownsetPosetTower`,
   `SymDownsetPosetTower`)**:
   starting from `PosetTowerStep 0 a b = Fin a × Fin b` with the componentwise product partial
   order, `PosetTowerStep (m + 1) a b` is the finite poset of lower sets of `PosetTowerStep m a b`
   ordered by subset inclusion, equipped with computable `PartialOrder`, `DecidableEq`,
   `DecidableLE`, and `Fintype` instances, minimum element `posetTowerBot`, and exact
   cardinality evaluations under standard Lean axioms (`card_downsetPosetTower_two`,
   `card_downsetPosetTower_one_one`, `card_symDownsetPosetTower_three_two`).
2. **Monotone `k`-paths and `(k, l)`-path-free `2`-colorings**: monochromatic monotone `k`-paths
   (`IsMonotonePathOfColor`, `HasMonotonePathOfColor`), `(k, l)`-path-free `2`-colorings
   (`IsMonotonePathFree₂`), `r`-edge congruence (`IsMonotonePathFree₂.congr_of_card_eq`), pullback
   along `OrderEmbedding` (`IsMonotonePathFree₂.of_orderEmbedding`) and `OrderIso` invariance
   (`isMonotonePathFree₂_comp_orderIso_iff`), and the monotone tight-path Ramsey number
   `monotonePathRamseyNumber r k l`.
3. **Moshkovitz–Shapira tuple labeling, anti-dominance, one-vertex ordered extension, and exact
   Ramsey formula**: longest ending monochromatic path lengths (`maxEndPathLen`, `endTupleLabel`),
   recursive `j`-tuple and vertex labelings (`tupleLabelStep`, `tupleLabel`, `vertexLabel`,
   `vertexLabel₂`), the `r = 2` and general `r ≥ 2` anti-dominance and vertex-injectivity theorems
   (`not_vertexLabel₂_le_of_lt`, `not_tupleLabel_dropFirst_le_dropLast`, `vertexLabel_injective`),
   the cardinality upper bound (`card_le_of_isMonotonePathFree₂`), the order-preserving one-vertex
   extension theorem below `Fintype.card (DownsetPosetTower r k l)`
   (`exists_orderEmbedding_extension_of_lt_card`), and the exact Ramsey evaluation
   `monotonePathRamseyNumber_eq_card_downsetPosetTower` with concrete specializations and
   non-vacuity/sharpness witnesses.

## Main declarations

- `Hypergraph.PosetTowerStep`, `DownsetPosetTower`, `SymDownsetPosetTower`,
  `posetTowerBot`, `posetTowerStepOneOneOrderIso`
- `Hypergraph.posetTowerBot_le`, `one_le_card_posetTowerStep`,
  `card_downsetPosetTower_two`, `card_downsetPosetTower_one_one`,
  `card_symDownsetPosetTower_three_two`
- `Hypergraph.IsMonotonePathOfColor`, `HasMonotonePathOfColor`,
  `IsMonotonePathFree₂`, `monotonePathRamseyNumber`
- `Hypergraph.IsMonotonePathFree₂.congr_of_card_eq`,
  `IsMonotonePathFree₂.of_orderEmbedding`, `isMonotonePathFree₂_comp_orderIso_iff`
- `Hypergraph.dropFirst`, `dropLast`, `prependOrderEmb`, `singletonOrderEmb`,
  `pairOrderEmb`, `IsEndMonotonePath`, `HasEndMonotonePath`, `maxEndPathLen`, `endTupleLabel`,
  `tupleLabelStep`, `tupleLabel`, `vertexLabel`, `vertexLabel₂`
- `Hypergraph.not_vertexLabel₂_le_of_lt`, `vertexLabel₂_injective`,
  `not_tupleLabel_dropFirst_le_dropLast`, `not_vertexLabel_le_of_lt`, `vertexLabel_injective`,
  `vertexLabel_zero`, `card_le_of_isMonotonePathFree₂`,
  `exists_orderEmbedding_extension_of_lt_card`,
  `exists_isMonotonePathFree₂_card_downsetPosetTower`,
  `monotonePathRamseyNumber_eq_card_downsetPosetTower`, `monotonePathRamseyNumber_two`,
  `monotonePathRamseyNumber_one_one`, `monotonePathRamseyNumber_three_two_two`

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Iterated down-set poset tower -/

section PosetTower

/-- Bundled carrier and partial order for stage `m` of the iterated down-set poset tower over
`Fin a × Fin b`. -/
@[expose] def posetTowerCarrier : ℕ → ℕ → ℕ → Σ T : Type, PartialOrder T
  | 0, a, b => ⟨Fin a × Fin b, inferInstance⟩
  | m + 1, a, b =>
    let prev := posetTowerCarrier m a b
    ⟨@Subtype (Finset prev.1) (fun F ↦ @IsLowerSet prev.1 prev.2.toLE (F : Set prev.1)),
      { le F₁ F₂ := F₁.val ⊆ F₂.val
        le_refl _ := Subset.rfl
        le_trans _ _ _ h₁₂ h₂₃ := Subset.trans h₁₂ h₂₃
        le_antisymm _ _ h₁₂ h₂₁ := Subtype.ext (Subset.antisymm h₁₂ h₂₁) }⟩

/-- Stage `m` of the Moshkovitz–Shapira iterated down-set poset tower over `Fin a × Fin b`:
`PosetTowerStep 0 a b = Fin a × Fin b` with the product partial order, and
`PosetTowerStep (m + 1) a b` is the subtype of finite lower sets of `PosetTowerStep m a b` ordered
by subset inclusion. -/
abbrev PosetTowerStep (m a b : ℕ) : Type := (posetTowerCarrier m a b).1

/-- Partial order on `PosetTowerStep m a b`: componentwise order on `Fin a × Fin b` at `m = 0`, and
subset inclusion on lower sets at `m + 1`. -/
@[reducible] instance instPartialOrderPosetTowerStep (m a b : ℕ) :
    PartialOrder (PosetTowerStep m a b) :=
  (posetTowerCarrier m a b).2

/-- Base stage `m = 0` of `PosetTowerStep` is `Fin a × Fin b`. -/
lemma posetTowerStep_zero (a b : ℕ) : PosetTowerStep 0 a b = (Fin a × Fin b) := rfl

/-- Step `m + 1` of `PosetTowerStep` is the subtype of finite lower sets of `PosetTowerStep m a b`.
-/
lemma posetTowerStep_succ (m a b : ℕ) :
    PosetTowerStep (m + 1) a b =
      {F : Finset (PosetTowerStep m a b) // IsLowerSet (F : Set (PosetTowerStep m a b))} := rfl

/-- Underlying finite set of elements of a stage-`(m + 1)` lower set in `PosetTowerStep`. -/
abbrev lowerFinset {m a b : ℕ} (F : PosetTowerStep (m + 1) a b) :
    Finset (PosetTowerStep m a b) := F.val

private lemma isLowerSet_lowerFinset {m a b : ℕ} (F : PosetTowerStep (m + 1) a b) :
    IsLowerSet (lowerFinset F : Set (PosetTowerStep m a b)) := F.property

private lemma lowerFinset_ext {m a b : ℕ} {F₁ F₂ : PosetTowerStep (m + 1) a b}
    (h : lowerFinset F₁ = lowerFinset F₂) : F₁ = F₂ := Subtype.ext h

lemma posetTowerStep_zero_le_iff {a b : ℕ} {x y : PosetTowerStep 0 a b} :
    x ≤ y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := Prod.le_def

lemma posetTowerStep_succ_le_iff {m a b : ℕ} {F₁ F₂ : PosetTowerStep (m + 1) a b} :
    F₁ ≤ F₂ ↔ F₁.val ⊆ F₂.val := Iff.rfl

/-- Computable decidable equality on `PosetTowerStep m a b`. -/
instance instDecidableEqPosetTowerStep : ∀ m a b : ℕ, DecidableEq (PosetTowerStep m a b)
  | 0, a, b => inferInstanceAs (DecidableEq (Fin a × Fin b))
  | m + 1, a, b =>
    let _ := instDecidableEqPosetTowerStep m a b
    inferInstanceAs (DecidableEq {F : Finset (PosetTowerStep m a b) //
      IsLowerSet (F : Set (PosetTowerStep m a b))})

/-- Computable decidability of `≤` on `PosetTowerStep m a b`. -/
instance instDecidableLEPosetTowerStep : ∀ m a b : ℕ, DecidableLE (PosetTowerStep m a b)
  | 0, a, b => inferInstanceAs (DecidableLE (Fin a × Fin b))
  | m + 1, a, b => fun F₁ F₂ ↦
    let _ := instDecidableEqPosetTowerStep m a b
    inferInstanceAs (Decidable (lowerFinset F₁ ⊆ lowerFinset F₂))

lemma isLowerSet_coe_finset_iff {α : Type*} [LE α] {F : Finset α} :
    IsLowerSet (F : Set α) ↔ ∀ x ∈ F, ∀ y : α, y ≤ x → y ∈ F :=
  ⟨fun hF _ hx _ hyx ↦ mem_coe.mp (hF hyx (mem_coe.mpr hx)),
    fun hF _ _ hyx hx ↦ mem_coe.mpr (hF _ (mem_coe.mp hx) _ hyx)⟩

/-- Construct an element of `PosetTowerStep (m + 1) a b` from a `Finset (PosetTowerStep m a b)` and
downward-closure on elements. -/
abbrev mkLowerSet {m a b : ℕ} (F : Finset (PosetTowerStep m a b))
    (hF : ∀ x ∈ F, ∀ y : PosetTowerStep m a b, y ≤ x → y ∈ F) :
    PosetTowerStep (m + 1) a b :=
  ⟨F, (@isLowerSet_coe_finset_iff (PosetTowerStep m a b)
    (instPartialOrderPosetTowerStep m a b).toLE F).mpr hF⟩

/-- Computable `Fintype` structure on `PosetTowerStep m a b` for all `m, a, b : ℕ`. -/
instance instFintypePosetTowerStep : ∀ m a b : ℕ, Fintype (PosetTowerStep m a b)
  | 0, a, b => inferInstanceAs (Fintype (Fin a × Fin b))
  | m + 1, a, b =>
    let _ := instDecidableEqPosetTowerStep m a b
    let _ := instDecidableLEPosetTowerStep m a b
    let _ := instFintypePosetTowerStep m a b
    let _ : DecidablePred (fun F : Finset (PosetTowerStep m a b) ↦
        IsLowerSet (F : Set (PosetTowerStep m a b))) :=
      fun F ↦ decidable_of_iff (∀ x ∈ F, ∀ y : PosetTowerStep m a b, y ≤ x → y ∈ F)
        isLowerSet_coe_finset_iff.symm
    Subtype.fintype _

/-- The minimum element of `PosetTowerStep m a b` for `1 ≤ a` and `1 ≤ b`: `(0, 0)` at `m = 0`,
and the empty lower set `∅` at `m + 1`. -/
@[expose] def posetTowerBot : ∀ (m a b : ℕ), 1 ≤ a → 1 ≤ b → PosetTowerStep m a b
  | 0, _, _, ha, hb => (⟨0, ha⟩, ⟨0, hb⟩)
  | _ + 1, _, _, _, _ => mkLowerSet ∅ fun _ hx ↦ absurd hx (notMem_empty _)

/-- Definitional evaluation of `posetTowerBot` at `m = 0`. -/
lemma posetTowerBot_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    posetTowerBot 0 a b ha hb = ((⟨0, ha⟩, ⟨0, hb⟩) : Fin a × Fin b) := rfl

/-- Definitional evaluation of `posetTowerBot` at `m + 1`. -/
lemma posetTowerBot_succ (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    lowerFinset (posetTowerBot (m + 1) a b ha hb) = ∅ := rfl

/-- `posetTowerBot m a b ha hb` is the least element of `PosetTowerStep m a b`. -/
theorem posetTowerBot_le (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : PosetTowerStep m a b) :
    posetTowerBot m a b ha hb ≤ x := by
  cases m with
  | zero => exact ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (Nat.zero_le _)⟩
  | succ m => exact empty_subset (lowerFinset x)

/-- Whenever `1 ≤ a` and `1 ≤ b`, every stage `PosetTowerStep m a b` has positive cardinality. -/
theorem one_le_card_posetTowerStep {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ Fintype.card (PosetTowerStep m a b) :=
  Fintype.card_pos_iff.mpr ⟨posetTowerBot m a b ha hb⟩

/-- The `r`-uniform Moshkovitz–Shapira down-set poset tower $\mathcal{P}_r(a, b)$, defined as
`PosetTowerStep (r - 2) a b`. -/
abbrev DownsetPosetTower (r a b : ℕ) : Type := PosetTowerStep (r - 2) a b

/-- Definitional unfolding of `DownsetPosetTower r a b`. -/
lemma downsetPosetTower_def (r a b : ℕ) : DownsetPosetTower r a b = PosetTowerStep (r - 2) a b :=
  rfl

/-- The symmetric `r`-uniform down-set poset tower $\mathcal{P}_r(n) = \mathcal{P}_r(n, n)$. -/
abbrev SymDownsetPosetTower (r n : ℕ) : Type := DownsetPosetTower r n n

/-- Definitional unfolding of `SymDownsetPosetTower r n`. -/
lemma symDownsetPosetTower_def (r n : ℕ) : SymDownsetPosetTower r n = DownsetPosetTower r n n :=
  rfl

/-- For `r = 2`, `DownsetPosetTower 2 a b = Fin a × Fin b` has cardinality `a * b`. -/
theorem card_downsetPosetTower_two (a b : ℕ) : Fintype.card (DownsetPosetTower 2 a b) = a * b := by
  change Fintype.card (Fin a × Fin b) = a * b
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma card_filter_lt_fin {n t : ℕ} (ht : t ≤ n) :
    #(univ.filter (fun i : Fin n ↦ i.val < t)) = t := by
  rw [show #(univ.filter (fun i : Fin n ↦ i.val < t)) = #(range t) from
    card_bij (fun i _ ↦ i.val) (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ hEq ↦ Fin.ext hEq) (fun j hj ↦
        ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) ht⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩,
          rfl⟩), card_range]

/-- Stage `m` of the `(1, 1)` down-set poset tower is canonically order-isomorphic to the finite
chain `Fin (m + 1)`, sending each lower set to its cardinality and each `t : Fin (m + 2)` to the
initial segment of length `t`. -/
def posetTowerStepOneOneOrderIso : ∀ m : ℕ, PosetTowerStep m 1 1 ≃o Fin (m + 1)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ ↦ (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      right_inv := fun _ ↦ Fin.ext (by omega)
      map_rel_iff' := by
        intro x y
        exact ⟨fun _ ↦ ⟨le_of_eq (Subsingleton.elim x.1 y.1),
          le_of_eq (Subsingleton.elim x.2 y.2)⟩, fun _ ↦ le_rfl⟩ }
  | m + 1 =>
    let e := posetTowerStepOneOneOrderIso m
    have hcard_eq : Fintype.card (PosetTowerStep m 1 1) = m + 1 :=
      (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin (m + 1))
    let g : Fin (m + 2) → PosetTowerStep (m + 1) 1 1 := fun t ↦
      mkLowerSet (univ.filter (fun x : PosetTowerStep m 1 1 ↦ (e x).val < t.val)) fun _ hx y hyx ↦
        mem_filter.mpr ⟨mem_univ y, lt_of_le_of_lt (e.monotone hyx) (mem_filter.mp hx).2⟩
    have hg_card : ∀ t : Fin (m + 2), #(lowerFinset (g t)) = t.val := fun t ↦ by
      have hmap : lowerFinset (g t) = (univ.filter (fun i : Fin (m + 1) ↦ i.val < t.val)).map
          e.symm.toEquiv.toEmbedding := by
        ext x
        simp only [g, lowerFinset, mem_filter, mem_univ, true_and, mem_map,
          Equiv.coe_toEmbedding]
        refine ⟨fun hxt ↦ ⟨e x, hxt, e.symm_apply_apply x⟩, ?_⟩
        rintro ⟨i, hit, rfl⟩
        simpa using hit
      rw [hmap, card_map, card_filter_lt_fin (by omega)]
    have hleft : ∀ F : PosetTowerStep (m + 1) 1 1,
        g ⟨#(lowerFinset F), by have := card_le_univ (lowerFinset F); omega⟩ = F := fun F ↦ by
      apply lowerFinset_ext; symm
      have hsub : lowerFinset F ⊆
          lowerFinset (g ⟨#(lowerFinset F), by have := card_le_univ (lowerFinset F); omega⟩) := by
        intro x hx
        simp only [g, lowerFinset, mem_filter, mem_univ, true_and]
        let seg : Finset (PosetTowerStep m 1 1) :=
          (univ.filter (fun i : Fin (m + 1) ↦ i.val < (e x).val + 1)).map e.symm.toEquiv.toEmbedding
        have hseg_sub : seg ⊆ lowerFinset F := fun y hy ↦ by
          rcases mem_map.mp hy with ⟨i, hi, rfl⟩
          have hi_le : i ≤ e x := Fin.le_def.mpr (by have := (mem_filter.mp hi).2; omega)
          exact mem_coe.mp (isLowerSet_lowerFinset F
            (by simpa using e.symm.monotone hi_le) (mem_coe.mpr hx))
        have hseg_card : #seg = (e x).val + 1 := by rw [card_map, card_filter_lt_fin (by omega)]
        have hle : #seg ≤ #(lowerFinset F) := card_le_card hseg_sub
        dsimp only [lowerFinset] at hle ⊢
        omega
      exact eq_of_subset_of_card_le hsub (by rw [hg_card])
    { toFun := fun F ↦ ⟨#(lowerFinset F), by have := card_le_univ (lowerFinset F); omega⟩
      invFun := g
      left_inv := hleft
      right_inv := fun t ↦ Fin.ext (hg_card t)
      map_rel_iff' := by
        intro F₁ F₂
        refine ⟨fun hle ↦ ?_, fun hsub ↦ Fin.le_def.mpr (card_le_card hsub)⟩
        have hle_val : #(lowerFinset F₁) ≤ #(lowerFinset F₂) := Fin.le_def.mp hle
        rw [← hleft F₁, ← hleft F₂]
        exact fun x hx ↦ mem_filter.mpr ⟨mem_univ x, lt_of_lt_of_le (mem_filter.mp hx).2 hle_val⟩ }

/-- For `2 ≤ r`, the `(1, 1)` down-set poset tower `DownsetPosetTower r 1 1` has cardinality
`r - 1`. -/
theorem card_downsetPosetTower_one_one {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (DownsetPosetTower r 1 1) = r - 1 :=
  ((Fintype.card_congr (posetTowerStepOneOneOrderIso (r - 2)).toEquiv).trans
    (Fintype.card_fin (r - 2 + 1))).trans (by omega)

private lemma fin_two_prod_cases (p : Fin 2 × Fin 2) :
    p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

private abbrev LowerSetTwoTwo : Type :=
  {F : Finset (Fin 2 × Fin 2) // IsLowerSet (F : Set (Fin 2 × Fin 2))}

private def symDownsetThreeTwoToFin (F : LowerSetTwoTwo) : Fin 6 :=
  if ((1 : Fin 2), (1 : Fin 2)) ∈ F.val then 5
  else if ((1 : Fin 2), (0 : Fin 2)) ∈ F.val then
    if ((0 : Fin 2), (1 : Fin 2)) ∈ F.val then 4 else 2
  else if ((0 : Fin 2), (1 : Fin 2)) ∈ F.val then 3
  else if ((0 : Fin 2), (0 : Fin 2)) ∈ F.val then 1
  else 0

private def symDownsetThreeTwoOfFin : Fin 6 → LowerSetTwoTwo
  | ⟨0, _⟩ => ⟨∅, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨1, _⟩ => ⟨{(0, 0)}, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨2, _⟩ => ⟨{(0, 0), (1, 0)}, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨3, _⟩ => ⟨{(0, 0), (0, 1)}, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨4, _⟩ => ⟨{(0, 0), (1, 0), (0, 1)}, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨5, _⟩ => ⟨univ, isLowerSet_coe_finset_iff.mpr (by decide)⟩
  | ⟨_ + 6, h⟩ => absurd h (by omega)

private def symDownsetThreeTwoEquiv : LowerSetTwoTwo ≃ Fin 6 where
  toFun := symDownsetThreeTwoToFin
  invFun := symDownsetThreeTwoOfFin
  left_inv F := by
    apply Subtype.ext
    have hlow := isLowerSet_coe_finset_iff.mp F.property
    have h10_00 : ((1 : Fin 2), (0 : Fin 2)) ∈ F.val → ((0 : Fin 2), (0 : Fin 2)) ∈ F.val :=
      fun h ↦ hlow _ h _ (by decide)
    have h01_00 : ((0 : Fin 2), (1 : Fin 2)) ∈ F.val → ((0 : Fin 2), (0 : Fin 2)) ∈ F.val :=
      fun h ↦ hlow _ h _ (by decide)
    ext p
    by_cases h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ F.val
    · have hf : symDownsetThreeTwoToFin F = 5 := by
        dsimp only [symDownsetThreeTwoToFin]; exact ite_eq_left h11
      rw [hf]
      exact ⟨fun _ ↦ hlow _ h11 p ⟨Fin.le_def.mpr (by have := p.1.isLt; dsimp; omega),
        Fin.le_def.mpr (by have := p.2.isLt; dsimp; omega)⟩, fun _ ↦ mem_univ p⟩
    · by_cases h10 : ((1 : Fin 2), (0 : Fin 2)) ∈ F.val
      · have h00 := h10_00 h10
        by_cases h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ F.val
        · have hf : symDownsetThreeTwoToFin F = 4 := by
            dsimp only [symDownsetThreeTwoToFin]
            rw [ite_eq_right h11, ite_eq_left h10, ite_eq_left h01]
          rw [hf]
          rcases fin_two_prod_cases p with rfl | rfl | rfl | rfl
          · exact ⟨fun _ ↦ h00, fun _ ↦ by decide⟩
          · exact ⟨fun _ ↦ h10, fun _ ↦ by decide⟩
          · exact ⟨fun _ ↦ h01, fun _ ↦ by decide⟩
          · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h11⟩
        · have hf : symDownsetThreeTwoToFin F = 2 := by
            dsimp only [symDownsetThreeTwoToFin]
            rw [ite_eq_right h11, ite_eq_left h10, ite_eq_right h01]
          rw [hf]
          rcases fin_two_prod_cases p with rfl | rfl | rfl | rfl
          · exact ⟨fun _ ↦ h00, fun _ ↦ by decide⟩
          · exact ⟨fun _ ↦ h10, fun _ ↦ by decide⟩
          · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h01⟩
          · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h11⟩
      · by_cases h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ F.val
        · have h00 := h01_00 h01
          have hf : symDownsetThreeTwoToFin F = 3 := by
            dsimp only [symDownsetThreeTwoToFin]
            rw [ite_eq_right h11, ite_eq_right h10, ite_eq_left h01]
          rw [hf]
          rcases fin_two_prod_cases p with rfl | rfl | rfl | rfl
          · exact ⟨fun _ ↦ h00, fun _ ↦ by decide⟩
          · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h10⟩
          · exact ⟨fun _ ↦ h01, fun _ ↦ by decide⟩
          · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h11⟩
        · by_cases h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ F.val
          · have hf : symDownsetThreeTwoToFin F = 1 := by
              dsimp only [symDownsetThreeTwoToFin]
              rw [ite_eq_right h11, ite_eq_right h10, ite_eq_right h01, ite_eq_left h00]
            rw [hf]
            rcases fin_two_prod_cases p with rfl | rfl | rfl | rfl
            · exact ⟨fun _ ↦ h00, fun _ ↦ by decide⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h10⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h01⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h11⟩
          · have hf : symDownsetThreeTwoToFin F = 0 := by
              dsimp only [symDownsetThreeTwoToFin]
              rw [ite_eq_right h11, ite_eq_right h10, ite_eq_right h01, ite_eq_right h00]
            rw [hf]
            rcases fin_two_prod_cases p with rfl | rfl | rfl | rfl
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h00⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h10⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h01⟩
            · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h11⟩
  right_inv t := by
    rcases t with ⟨t, ht⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Fin.ext (by simp [symDownsetThreeTwoToFin, symDownsetThreeTwoOfFin])

/-- The symmetric `(3, 2)` down-set poset tower `SymDownsetPosetTower 3 2` (the family of lower
sets of `Fin 2 × Fin 2`, counted by the second Dedekind number $M(2)$) has cardinality `6`. -/
theorem card_symDownsetPosetTower_three_two : Fintype.card (SymDownsetPosetTower 3 2) = 6 :=
  (@Fintype.card_congr (SymDownsetPosetTower 3 2) (Fin 6) _ _ symDownsetThreeTwoEquiv).trans
    (Fintype.card_fin 6)

end PosetTower

/-! ### 2. Monotone `k`-paths in `2`-colored ordered complete `r`-uniform hypergraphs -/

section MonotonePaths

/-- An order embedding `v : Fin (k + r - 1) ↪o V` into a linearly ordered vertex type `V` is a
**monochromatic monotone `k`-path of color `c`** under `χ` if all `k` contiguous `r`-windows
`tightPathEdge r (k + r - 1) i` (`i < k`) map to hyperedges of color `c`. -/
@[expose] def IsMonotonePathOfColor (r k : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (c : Bool) (v : Fin (k + r - 1) ↪o V) : Prop :=
  ∀ i : ℕ, i < k → χ ((tightPathEdge r (k + r - 1) i).map v.toEmbedding) = c

/-- Definitional unfolding of `IsMonotonePathOfColor`. -/
lemma isMonotonePathOfColor_def (r k : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (c : Bool) (v : Fin (k + r - 1) ↪o V) :
    IsMonotonePathOfColor r k χ c v =
      (∀ i : ℕ, i < k → χ ((tightPathEdge r (k + r - 1) i).map v.toEmbedding) = c) := rfl

@[simp, grind =] lemma isMonotonePathOfColor_iff {r k : ℕ} {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} {c : Bool} {v : Fin (k + r - 1) ↪o V} :
    IsMonotonePathOfColor r k χ c v ↔
      ∀ i : ℕ, i < k → χ ((tightPathEdge r (k + r - 1) i).map v.toEmbedding) = c := Iff.rfl

/-- A `2`-coloring `χ : Finset V → Bool` on a linearly ordered vertex type `V` **contains a
monochromatic monotone `k`-path of color `c`** if some `v : Fin (k + r - 1) ↪o V` satisfies
`IsMonotonePathOfColor r k χ c v`. -/
@[expose] def HasMonotonePathOfColor (r k : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (c : Bool) : Prop :=
  ∃ v : Fin (k + r - 1) ↪o V, IsMonotonePathOfColor r k χ c v

/-- Definitional unfolding of `HasMonotonePathOfColor`. -/
lemma hasMonotonePathOfColor_def (r k : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (c : Bool) :
    HasMonotonePathOfColor r k χ c =
      ∃ v : Fin (k + r - 1) ↪o V, IsMonotonePathOfColor r k χ c v := rfl

@[simp, grind =] lemma hasMonotonePathOfColor_iff {r k : ℕ} {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} {c : Bool} :
    HasMonotonePathOfColor r k χ c ↔
      ∃ v : Fin (k + r - 1) ↪o V, IsMonotonePathOfColor r k χ c v := Iff.rfl

/-- A `2`-coloring `χ : Finset V → Bool` on a linearly ordered vertex type `V` is
**`(k, l)`-monotone-path-free** if it contains neither a `false`-colored monotone `k`-path nor a
`true`-colored monotone `l`-path. -/
@[expose] def IsMonotonePathFree₂ (r k l : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) : Prop :=
  ¬ HasMonotonePathOfColor r k χ false ∧ ¬ HasMonotonePathOfColor r l χ true

/-- Definitional unfolding of `IsMonotonePathFree₂`. -/
lemma isMonotonePathFree₂_def (r k l : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) :
    IsMonotonePathFree₂ r k l χ =
      (¬ HasMonotonePathOfColor r k χ false ∧ ¬ HasMonotonePathOfColor r l χ true) := rfl

@[simp, grind =] lemma isMonotonePathFree₂_iff {r k l : ℕ} {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} :
    IsMonotonePathFree₂ r k l χ ↔
      ¬ HasMonotonePathOfColor r k χ false ∧ ¬ HasMonotonePathOfColor r l χ true := Iff.rfl

private lemma card_map_tightPathEdge {r k i : ℕ} {V : Type*} (hi : i < k)
    (f : Fin (k + r - 1) ↪ V) :
    #((tightPathEdge r (k + r - 1) i).map f) = r := by
  rw [card_map]
  rcases r with _ | r
  · simp
  · exact card_tightPathEdge (by omega)

/-- Two colorings agreeing on all `r`-element finsets induce the same monochromatic monotone
`k`-paths. -/
theorem IsMonotonePathOfColor.congr_of_card_eq {r k : ℕ} {V : Type*} [LinearOrder V]
    {χ₁ χ₂ : Finset V → Bool} {c : Bool} {v : Fin (k + r - 1) ↪o V}
    (h : IsMonotonePathOfColor r k χ₁ c v) (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    IsMonotonePathOfColor r k χ₂ c v := fun i hi ↦
  (hχ _ (card_map_tightPathEdge hi v.toEmbedding)).symm.trans (h i hi)

/-- Two colorings agreeing on all `r`-element finsets have the same monochromatic monotone `k`-path
existence predicate. -/
theorem HasMonotonePathOfColor.congr_of_card_eq {r k : ℕ} {V : Type*} [LinearOrder V]
    {χ₁ χ₂ : Finset V → Bool} {c : Bool} (h : HasMonotonePathOfColor r k χ₁ c)
    (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    HasMonotonePathOfColor r k χ₂ c :=
  let ⟨v, hv⟩ := h; ⟨v, hv.congr_of_card_eq hχ⟩

/-- Congruence of `IsMonotonePathFree₂` under agreement on all `r`-element finsets. -/
theorem IsMonotonePathFree₂.congr_of_card_eq {r k l : ℕ} {V : Type*} [LinearOrder V]
    {χ₁ χ₂ : Finset V → Bool} (h : IsMonotonePathFree₂ r k l χ₁)
    (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    IsMonotonePathFree₂ r k l χ₂ :=
  ⟨fun hf ↦ h.1 (hf.congr_of_card_eq fun e he ↦ (hχ e he).symm),
    fun ht ↦ h.2 (ht.congr_of_card_eq fun e he ↦ (hχ e he).symm)⟩

/-- Equivalence form of `IsMonotonePathFree₂.congr_of_card_eq`. -/
theorem isMonotonePathFree₂_congr_of_card_eq {r k l : ℕ} {V : Type*} [LinearOrder V]
    {χ₁ χ₂ : Finset V → Bool} (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    IsMonotonePathFree₂ r k l χ₁ ↔ IsMonotonePathFree₂ r k l χ₂ :=
  ⟨fun h ↦ h.congr_of_card_eq hχ, fun h ↦ h.congr_of_card_eq fun e he ↦ (hχ e he).symm⟩

/-- Pulling back a `(k, l)`-monotone-path-free coloring along an `OrderEmbedding` `emb : U ↪o V`
preserves `(k, l)`-monotone-path-freeness. -/
theorem IsMonotonePathFree₂.of_orderEmbedding {r k l : ℕ} {U V : Type*}
    [LinearOrder U] [LinearOrder V] {χ : Finset V → Bool}
    (h : IsMonotonePathFree₂ r k l χ) (emb : U ↪o V) :
    IsMonotonePathFree₂ r k l (fun e ↦ χ (e.map emb.toEmbedding)) := by
  refine ⟨fun ⟨v, hv⟩ ↦ h.1 ⟨v.trans emb, fun i hi ↦ ?_⟩,
    fun ⟨v, hv⟩ ↦ h.2 ⟨v.trans emb, fun i hi ↦ ?_⟩⟩
  · have hvi := hv i hi; dsimp only at hvi; rw [← hvi, Finset.map_map]; rfl
  · have hvi := hv i hi; dsimp only at hvi; rw [← hvi, Finset.map_map]; rfl

/-- Pulling back a coloring along an `OrderIso` `iso : U ≃o V` preserves `IsMonotonePathFree₂` in
both directions. -/
theorem isMonotonePathFree₂_comp_orderIso_iff {r k l : ℕ} {U V : Type*}
    [LinearOrder U] [LinearOrder V] (χ : Finset V → Bool) (iso : U ≃o V) :
    IsMonotonePathFree₂ r k l (fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding)) ↔
      IsMonotonePathFree₂ r k l χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_orderEmbedding iso.toOrderEmbedding⟩
  refine (h.of_orderEmbedding iso.symm.toOrderEmbedding).congr_of_card_eq fun e _ ↦ congrArg χ ?_
  ext x; simp

/-- The **monotone tight-path Ramsey number** $\mathrm{ram}_{\mathrm{p}}^{(r)}(k, l)$, defined as
the maximum `N : ℕ` such that `Fin N` admits a `(k, l)`-monotone-path-free `2`-coloring. -/
@[expose] noncomputable def monotonePathRamseyNumber (r k l : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ}

/-- Definitional unfolding of `monotonePathRamseyNumber`. -/
lemma monotonePathRamseyNumber_def (r k l : ℕ) :
    monotonePathRamseyNumber r k l =
      sSup {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ} := rfl

end MonotonePaths

/-! ### 3. Moshkovitz–Shapira tuple labeling, anti-dominance, and one-vertex extension -/

section TupleLabelingAndExtension

/-- Drop the initial element `w 0` of a `(j + 1)`-tuple `w : Fin (j + 1) ↪o V`. -/
@[expose] def dropFirst {j : ℕ} {V : Type*} [Preorder V] (w : Fin (j + 1) ↪o V) : Fin j ↪o V :=
  (Fin.succOrderEmb j).trans w

/-- Definitional unfolding of `dropFirst`. -/
lemma dropFirst_def {j : ℕ} {V : Type*} [Preorder V] (w : Fin (j + 1) ↪o V) :
    dropFirst w = (Fin.succOrderEmb j).trans w := rfl

@[simp, grind =] lemma dropFirst_apply {j : ℕ} {V : Type*} [Preorder V]
    (w : Fin (j + 1) ↪o V) (i : Fin j) : dropFirst w i = w i.succ := rfl

/-- Drop the final element `w (Fin.last j)` of a `(j + 1)`-tuple `w : Fin (j + 1) ↪o V`. -/
@[expose] def dropLast {j : ℕ} {V : Type*} [Preorder V] (w : Fin (j + 1) ↪o V) : Fin j ↪o V :=
  Fin.castSuccOrderEmb.trans w

/-- Definitional unfolding of `dropLast`. -/
lemma dropLast_def {j : ℕ} {V : Type*} [Preorder V] (w : Fin (j + 1) ↪o V) :
    dropLast w = Fin.castSuccOrderEmb.trans w := rfl

@[simp, grind =] lemma dropLast_apply {j : ℕ} {V : Type*} [Preorder V]
    (w : Fin (j + 1) ↪o V) (i : Fin j) : dropLast w i = w i.castSucc := rfl

/-- Prepend a strictly smaller vertex `v₀` before all entries of `u : Fin j ↪o V`. -/
@[expose] def prependOrderEmb {j : ℕ} {V : Type*} [LinearOrder V] (v₀ : V) (u : Fin j ↪o V)
    (hv₀ : ∀ i : Fin j, v₀ < u i) : Fin (j + 1) ↪o V :=
  OrderEmbedding.ofStrictMono (Fin.cons v₀ u) fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b' => simpa using hv₀ b'
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_lt_of_gt (Fin.succ_pos a'))
      | succ b' => simpa using u.strictMono (Fin.succ_lt_succ_iff.mp hab)

/-- Definitional unfolding of `prependOrderEmb`. -/
lemma prependOrderEmb_def {j : ℕ} {V : Type*} [LinearOrder V] (v₀ : V) (u : Fin j ↪o V)
    (hv₀ : ∀ i : Fin j, v₀ < u i) :
    (prependOrderEmb v₀ u hv₀ : Fin (j + 1) → V) = Fin.cons v₀ u := rfl

@[simp, grind =] lemma prependOrderEmb_zero {j : ℕ} {V : Type*} [LinearOrder V]
    (v₀ : V) (u : Fin j ↪o V) (hv₀ : ∀ i : Fin j, v₀ < u i) :
    prependOrderEmb v₀ u hv₀ 0 = v₀ := rfl

@[simp, grind =] lemma prependOrderEmb_succ {j : ℕ} {V : Type*} [LinearOrder V]
    (v₀ : V) (u : Fin j ↪o V) (hv₀ : ∀ i : Fin j, v₀ < u i) (i : Fin j) :
    prependOrderEmb v₀ u hv₀ i.succ = u i := rfl

@[simp] lemma dropFirst_prependOrderEmb {j : ℕ} {V : Type*} [LinearOrder V]
    (v₀ : V) (u : Fin j ↪o V) (hv₀ : ∀ i : Fin j, v₀ < u i) :
    dropFirst (prependOrderEmb v₀ u hv₀) = u := RelEmbedding.ext fun _ ↦ rfl

private lemma prependOrderEmb_zero_dropFirst {j : ℕ} {V : Type*} [LinearOrder V]
    (w : Fin (j + 1) ↪o V) :
    prependOrderEmb (w 0) (dropFirst w) (fun i ↦ w.strictMono (Fin.succ_pos i)) = w :=
  RelEmbedding.ext fun i ↦ by cases i using Fin.cases <;> rfl

private lemma dropLast_prependOrderEmb {j : ℕ} {V : Type*} [LinearOrder V]
    (v₀ : V) (w : Fin (j + 1) ↪o V) (hv₀ : ∀ i : Fin (j + 1), v₀ < w i) :
    dropLast (prependOrderEmb v₀ w hv₀) =
      prependOrderEmb v₀ (dropLast w) (fun i ↦ hv₀ i.castSucc) :=
  RelEmbedding.ext fun i ↦ by
    cases i using Fin.cases with
    | zero => rfl
    | succ i' =>
      change (prependOrderEmb v₀ w hv₀) (Fin.succ i').castSucc = w i'.castSucc
      rw [Fin.castSucc_succ]
      rfl

private lemma dropFirst_dropLast_eq_dropLast_dropFirst {j : ℕ} {V : Type*} [Preorder V]
    (W : Fin (j + 2) ↪o V) :
    dropFirst (dropLast W) = dropLast (dropFirst W) :=
  RelEmbedding.ext fun _ ↦ by simp

/-- The `1`-tuple order embedding `Fin 1 ↪o V` sending `0` to `x`. -/
@[expose] def singletonOrderEmb {V : Type*} [LinearOrder V] (x : V) : Fin 1 ↪o V :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x) fun _ _ hij ↦ absurd hij (by omega)

/-- Definitional unfolding of `singletonOrderEmb`. -/
lemma singletonOrderEmb_def {V : Type*} [LinearOrder V] (x : V) :
    (singletonOrderEmb x : Fin 1 → V) = fun _ ↦ x := rfl

@[simp, grind =] lemma singletonOrderEmb_apply {V : Type*} [LinearOrder V] (x : V) (i : Fin 1) :
    singletonOrderEmb x i = x := rfl

/-- The `2`-tuple order embedding `Fin 2 ↪o V` sending `0 ↦ x` and `1 ↦ y` for `x < y`. -/
@[expose] def pairOrderEmb {V : Type*} [LinearOrder V] {x y : V} (hxy : x < y) : Fin 2 ↪o V :=
  prependOrderEmb x (singletonOrderEmb y) fun _ ↦ hxy

/-- Definitional unfolding of `pairOrderEmb`. -/
lemma pairOrderEmb_def {V : Type*} [LinearOrder V] {x y : V} (hxy : x < y) :
    pairOrderEmb hxy = prependOrderEmb x (singletonOrderEmb y) (fun _ ↦ hxy) := rfl

@[simp] lemma dropLast_pairOrderEmb {V : Type*} [LinearOrder V] {x y : V} (hxy : x < y) :
    dropLast (pairOrderEmb hxy) = singletonOrderEmb x :=
  RelEmbedding.ext fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl

@[simp] lemma dropFirst_pairOrderEmb {V : Type*} [LinearOrder V] {x y : V} (hxy : x < y) :
    dropFirst (pairOrderEmb hxy) = singletonOrderEmb y :=
  dropFirst_prependOrderEmb x (singletonOrderEmb y) _

/-- A monotone `t`-path `v : Fin (t + r - 1) ↪o V` of color `c` **ends at** the `(r - 1)`-tuple
`u : Fin (r - 1) ↪o V` if its final `r - 1` vertices equal `u`. -/
@[expose] def IsEndMonotonePath (r t : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (u : Fin (r - 1) ↪o V) (c : Bool)
    (v : Fin (t + r - 1) ↪o V) : Prop :=
  IsMonotonePathOfColor r t χ c v ∧ ∀ idx : Fin (r - 1), v ⟨t + idx.val, by omega⟩ = u idx

/-- Definitional unfolding of `IsEndMonotonePath`. -/
lemma isEndMonotonePath_def (r t : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (u : Fin (r - 1) ↪o V) (c : Bool) (v : Fin (t + r - 1) ↪o V) :
    IsEndMonotonePath r t χ u c v =
      (IsMonotonePathOfColor r t χ c v ∧
        ∀ idx : Fin (r - 1), v ⟨t + idx.val, by omega⟩ = u idx) := rfl

@[simp, grind =] lemma isEndMonotonePath_iff {r t : ℕ} {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} {u : Fin (r - 1) ↪o V} {c : Bool} {v : Fin (t + r - 1) ↪o V} :
    IsEndMonotonePath r t χ u c v ↔
      IsMonotonePathOfColor r t χ c v ∧
        ∀ idx : Fin (r - 1), v ⟨t + idx.val, by omega⟩ = u idx := Iff.rfl

/-- Existence of a monochromatic monotone `t`-path of color `c` ending at `u`. -/
@[expose] def HasEndMonotonePath (r t : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (u : Fin (r - 1) ↪o V) (c : Bool) : Prop :=
  ∃ v : Fin (t + r - 1) ↪o V, IsEndMonotonePath r t χ u c v

/-- Definitional unfolding of `HasEndMonotonePath`. -/
lemma hasEndMonotonePath_def (r t : ℕ) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (u : Fin (r - 1) ↪o V) (c : Bool) :
    HasEndMonotonePath r t χ u c =
      ∃ v : Fin (t + r - 1) ↪o V, IsEndMonotonePath r t χ u c v := rfl

@[simp, grind =] lemma hasEndMonotonePath_iff {r t : ℕ} {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} {u : Fin (r - 1) ↪o V} {c : Bool} :
    HasEndMonotonePath r t χ u c ↔
      ∃ v : Fin (t + r - 1) ↪o V, IsEndMonotonePath r t χ u c v := Iff.rfl

private lemma map_tightPathEdge_eq_of_lt {r a b i : ℕ} {V : Type*}
    (hia : i + r ≤ a) (hab : a ≤ b) (v₁ : Fin a ↪ V) (v₂ : Fin b ↪ V)
    (hv : ∀ (j : ℕ) (hja : j < a) (hjb : j < b), v₁ ⟨j, hja⟩ = v₂ ⟨j, hjb⟩) :
    (tightPathEdge r a i).map v₁ = (tightPathEdge r b i).map v₂ := by
  ext x; simp only [mem_map, mem_tightPathEdge_iff]
  exact ⟨fun ⟨j, ⟨hij, hjr⟩, hEq⟩ ↦
      ⟨⟨j.val, by omega⟩, ⟨hij, hjr⟩, (hv j.val j.isLt (by omega)).symm.trans hEq⟩,
    fun ⟨j, ⟨hij, hjr⟩, hEq⟩ ↦
      ⟨⟨j.val, by omega⟩, ⟨hij, hjr⟩, (hv j.val (by omega) j.isLt).trans hEq⟩⟩

private lemma hasEndMonotonePath_zero {r : ℕ} (hr : 1 ≤ r) {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) (u : Fin (r - 1) ↪o V) (c : Bool) :
    HasEndMonotonePath r 0 χ u c :=
  ⟨(Fin.castOrderIso (by omega : 0 + r - 1 = r - 1)).toOrderEmbedding.trans u,
    fun _ hi ↦ absurd hi (by omega), fun _ ↦ congrArg u (Fin.ext (by simp))⟩

private lemma lt_of_hasEndMonotonePath_of_not_hasMonotonePath {r m t : ℕ} (hr : 1 ≤ r)
    {V : Type*} [LinearOrder V] {χ : Finset V → Bool} {u : Fin (r - 1) ↪o V} {c : Bool}
    (hnot : ¬ HasMonotonePathOfColor r m χ c) (hend : HasEndMonotonePath r t χ u c) :
    t < m := by
  by_contra hge
  have hmt : m ≤ t := Nat.le_of_not_lt hge
  rcases hend with ⟨v, hv, _⟩
  let f : Fin (m + r - 1) ↪o Fin (t + r - 1) :=
    OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.val, by omega⟩) fun _ _ hab ↦ hab
  refine hnot ⟨f.trans v, fun i hi ↦ ?_⟩
  rw [map_tightPathEdge_eq_of_lt (by omega) (by omega) (f.trans v).toEmbedding v.toEmbedding
    (fun _ _ _ ↦ rfl)]
  exact hv i (lt_of_lt_of_le hi hmt)

private lemma hasEndMonotonePath_succ_of_edge {r s : ℕ} (hr : 2 ≤ r) {V : Type*} [LinearOrder V]
    {χ : Finset V → Bool} (w : Fin (r - 1 + 1) ↪o V) {c : Bool}
    (hc : χ (univ.map w.toEmbedding) = c)
    (hend : HasEndMonotonePath r s χ (dropLast w) c) :
    HasEndMonotonePath r (s + 1) χ (dropFirst w) c := by
  rcases hend with ⟨v', hv'_col, hv'_end⟩
  let f : Fin (s + 1 + r - 1) → V := fun j ↦
    if hj : j.val < s + r - 1 then v' ⟨j.val, hj⟩ else w ⟨r - 1, by omega⟩
  have hf_strict : StrictMono f := fun a b hab ↦ by
    by_cases hb : b.val < s + r - 1
    · have ha : a.val < s + r - 1 := lt_trans hab hb
      dsimp only [f]; rw [dite_eq_left ha, dite_eq_left hb]; exact v'.strictMono hab
    · have ha : a.val < s + r - 1 := by omega
      dsimp only [f]; rw [dite_eq_left ha, dite_eq_right hb]
      have idx2 : r - 2 < r - 1 := by omega
      have ha_le : (⟨a.val, ha⟩ : Fin (s + r - 1)) ≤ ⟨s + (r - 2), by omega⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      calc v' ⟨a.val, ha⟩ ≤ v' ⟨s + (r - 2), by omega⟩ := v'.monotone ha_le
        _ = dropLast w ⟨r - 2, idx2⟩ := hv'_end ⟨r - 2, idx2⟩
        _ = w ⟨r - 2, by omega⟩ := rfl
        _ < w ⟨r - 1, by omega⟩ := w.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  let v : Fin (s + 1 + r - 1) ↪o V := OrderEmbedding.ofStrictMono f hf_strict
  have hv_tail : ∀ d : Fin (r - 1 + 1), v ⟨s + d.val, by omega⟩ = w d := fun d ↦ by
    change f ⟨s + d.val, by omega⟩ = w d
    by_cases hd : d.val < r - 1
    · have hs : s + d.val < s + r - 1 := by omega
      dsimp only [f]; rw [dite_eq_left hs]
      exact (hv'_end ⟨d.val, hd⟩).trans (congrArg w (Fin.ext rfl))
    · have hs : ¬ (s + d.val < s + r - 1) := by omega
      dsimp only [f]; rw [dite_eq_right hs]; exact congrArg w (Fin.ext (by dsimp; omega))
  refine ⟨v, fun i hi ↦ ?_, fun idx ↦ ?_⟩
  · by_cases his : i < s
    · rw [← map_tightPathEdge_eq_of_lt (by omega) (by omega) v'.toEmbedding v.toEmbedding
        (fun j hja hjb ↦ by
          change v' ⟨j, hja⟩ = f ⟨j, hjb⟩
          dsimp only [f]
          rw [dite_eq_left hja])]
      exact hv'_col i his
    · obtain rfl : i = s := by omega
      have hedge : (tightPathEdge r (i + 1 + r - 1) i).map v.toEmbedding =
          univ.map w.toEmbedding := by
        ext x; simp only [mem_map, mem_tightPathEdge_iff, mem_univ, true_and]
        exact ⟨fun ⟨j, ⟨hij, hjr⟩, hEq⟩ ↦ ⟨⟨j.val - i, by omega⟩,
            (hv_tail ⟨j.val - i, by omega⟩).symm.trans
              ((congrArg v (Fin.ext (by dsimp; omega))).trans hEq)⟩,
          fun ⟨d, hEq⟩ ↦ ⟨⟨i + d.val, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
            (hv_tail d).trans hEq⟩⟩
      rw [hedge]; exact hc
  · exact (congrArg v (Fin.ext (by dsimp; omega))).trans (hv_tail idx.succ)

private lemma exists_prepend_of_hasEndMonotonePath_succ {r s : ℕ} (hr : 2 ≤ r)
    {V : Type*} [LinearOrder V] {χ : Finset V → Bool} {u : Fin (r - 1) ↪o V} {c : Bool}
    (hend : HasEndMonotonePath r (s + 1) χ u c) :
    ∃ (v₀ : V) (hv₀ : ∀ idx : Fin (r - 1), v₀ < u idx),
      χ (univ.map (prependOrderEmb v₀ u hv₀).toEmbedding) = c ∧
        HasEndMonotonePath r s χ (dropLast (prependOrderEmb v₀ u hv₀)) c := by
  rcases hend with ⟨v, hv_col, hv_end⟩
  let v₀ : V := v ⟨s, by omega⟩
  have hv₀ : ∀ idx : Fin (r - 1), v₀ < u idx := fun idx ↦
    hv_end idx ▸ v.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  let w := prependOrderEmb v₀ u hv₀
  have hv_tail : ∀ d : Fin (r - 1 + 1), v ⟨s + d.val, by omega⟩ = w d := fun d ↦ by
    cases d using Fin.cases with
    | zero => simp [w, v₀]
    | succ idx =>
      simp only [Fin.val_succ, w, prependOrderEmb_succ, ← hv_end idx]
      exact congrArg v (Fin.ext (by dsimp; omega))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · have hedge : univ.map w.toEmbedding =
        (tightPathEdge r (s + 1 + r - 1) s).map v.toEmbedding := by
      ext x; simp only [mem_map, mem_univ, true_and, mem_tightPathEdge_iff]
      exact ⟨fun ⟨d, hEq⟩ ↦ ⟨⟨s + d.val, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
          (hv_tail d).trans hEq⟩,
        fun ⟨j, ⟨hsj, hjr⟩, hEq⟩ ↦ ⟨⟨j.val - s, by omega⟩,
          (hv_tail ⟨j.val - s, by omega⟩).symm.trans
            ((congrArg v (Fin.ext (by dsimp; omega))).trans hEq)⟩⟩
    rw [hedge]; exact hv_col s (by omega)
  · let f : Fin (s + r - 1) ↪o Fin (s + 1 + r - 1) :=
      OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.val, by omega⟩) fun _ _ hab ↦ hab
    refine ⟨f.trans v, fun i hi ↦ ?_, fun idx ↦ hv_tail idx.castSucc⟩
    rw [map_tightPathEdge_eq_of_lt (by omega) (by omega) (f.trans v).toEmbedding v.toEmbedding
      (fun _ _ _ ↦ rfl)]
    exact hv_col i (by omega)

/-- Maximum length `t : ℕ` of a monochromatic monotone `t`-path of color `c` in `Fin N` ending at
the `(r - 1)`-tuple `u`. -/
@[expose] noncomputable def maxEndPathLen (r : ℕ) {N : ℕ} (χ : Finset (Fin N) → Bool)
    (u : Fin (r - 1) ↪o Fin N) (c : Bool) : ℕ :=
  sSup {t : ℕ | HasEndMonotonePath r t χ u c}

/-- Definitional unfolding of `maxEndPathLen`. -/
lemma maxEndPathLen_def (r : ℕ) {N : ℕ} (χ : Finset (Fin N) → Bool)
    (u : Fin (r - 1) ↪o Fin N) (c : Bool) :
    maxEndPathLen r χ u c = sSup {t : ℕ | HasEndMonotonePath r t χ u c} := rfl

private lemma bddAbove_hasEndMonotonePath {r N : ℕ} (hr : 1 ≤ r) (χ : Finset (Fin N) → Bool)
    (u : Fin (r - 1) ↪o Fin N) (c : Bool) :
    BddAbove {t : ℕ | HasEndMonotonePath r t χ u c} :=
  ⟨N, fun _ ⟨v, _⟩ ↦ by
    have hle := Fintype.card_le_of_injective v v.injective
    simp only [Fintype.card_fin] at hle; omega⟩

private lemma hasEndMonotonePath_maxEndPathLen {r N : ℕ} (hr : 1 ≤ r)
    (χ : Finset (Fin N) → Bool) (u : Fin (r - 1) ↪o Fin N) (c : Bool) :
    HasEndMonotonePath r (maxEndPathLen r χ u c) χ u c :=
  Nat.sSup_mem ⟨0, hasEndMonotonePath_zero hr χ u c⟩ (bddAbove_hasEndMonotonePath hr χ u c)

private lemma le_maxEndPathLen {r N t : ℕ} (hr : 1 ≤ r) {χ : Finset (Fin N) → Bool}
    {u : Fin (r - 1) ↪o Fin N} {c : Bool} (h : HasEndMonotonePath r t χ u c) :
    t ≤ maxEndPathLen r χ u c :=
  le_csSup (bddAbove_hasEndMonotonePath hr χ u c) h

/-- The base Moshkovitz–Shapira `(r - 1)`-tuple label in `PosetTowerStep 0 k l = Fin k × Fin l`,
recording the longest `false`-colored and `true`-colored monotone tight-path lengths ending at
`u`. -/
noncomputable def endTupleLabel {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (u : Fin (r - 1) ↪o Fin N) :
    PosetTowerStep 0 k l :=
  (⟨maxEndPathLen r χ u false,
      lt_of_hasEndMonotonePath_of_not_hasMonotonePath (by omega) hfree.1
        (hasEndMonotonePath_maxEndPathLen (by omega) χ u false)⟩,
    ⟨maxEndPathLen r χ u true,
      lt_of_hasEndMonotonePath_of_not_hasMonotonePath (by omega) hfree.2
        (hasEndMonotonePath_maxEndPathLen (by omega) χ u true)⟩)

private lemma not_endTupleLabel_dropFirst_le_dropLast {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    (w : Fin (r - 1 + 1) ↪o Fin N) :
    ¬ (endTupleLabel hr hfree (dropFirst w) ≤ endTupleLabel hr hfree (dropLast w)) := by
  rintro ⟨hle₁, hle₂⟩
  cases hc : χ (univ.map w.toEmbedding)
  · have hlt := le_maxEndPathLen (by omega) (hasEndMonotonePath_succ_of_edge hr w hc
      (hasEndMonotonePath_maxEndPathLen (by omega) χ (dropLast w) false))
    have hle₁' : maxEndPathLen r χ (dropFirst w) false ≤
      maxEndPathLen r χ (dropLast w) false := Fin.le_def.mp hle₁
    omega
  · have hlt := le_maxEndPathLen (by omega) (hasEndMonotonePath_succ_of_edge hr w hc
      (hasEndMonotonePath_maxEndPathLen (by omega) χ (dropLast w) true))
    have hle₂' : maxEndPathLen r χ (dropFirst w) true ≤
      maxEndPathLen r χ (dropLast w) true := Fin.le_def.mp hle₂
    omega

/-- Stage-indexed Moshkovitz–Shapira `j`-tuple labeling (`j + m = r - 1`) valued in
`PosetTowerStep m k l`: `endTupleLabel` at `m = 0`, and at `m + 1` the lower set of all
`S : PosetTowerStep m k l` bounded by the `(j + 1)`-tuple label of `prependOrderEmb v₀ u _` for
some `v₀ < u i`. -/
noncomputable def tupleLabelStep {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) :
    ∀ (m j : ℕ), j + m = r - 1 → (Fin j ↪o Fin N) → PosetTowerStep m k l
  | 0, j, hjm, u =>
    endTupleLabel hr hfree ((Fin.castOrderIso hjm.symm).toOrderEmbedding.trans u)
  | m + 1, j, hjm, u =>
    let prev := tupleLabelStep hr hfree m (j + 1) (by omega)
    let pred : PosetTowerStep m k l → Prop := fun S ↦
      ∃ (v₀ : Fin N) (hv₀ : ∀ i : Fin j, v₀ < u i), S ≤ prev (prependOrderEmb v₀ u hv₀)
    mkLowerSet (@Finset.filter (PosetTowerStep m k l) pred (Classical.decPred pred) univ)
      fun _ hx y hyx ↦ by
        rcases (@mem_filter _ pred (Classical.decPred pred) univ _).mp hx with ⟨_, v₀, hv₀, hx_le⟩
        exact (@mem_filter _ pred (Classical.decPred pred) univ _).mpr
          ⟨mem_univ y, v₀, hv₀, le_trans hyx hx_le⟩

private lemma mem_tupleLabelStep_succ_iff {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    {m j : ℕ} (hjm : j + (m + 1) = r - 1) (u : Fin j ↪o Fin N) (S : PosetTowerStep m k l) :
    S ∈ lowerFinset (tupleLabelStep hr hfree (m + 1) j hjm u) ↔
      ∃ (v₀ : Fin N) (hv₀ : ∀ i : Fin j, v₀ < u i),
        S ≤ tupleLabelStep hr hfree m (j + 1) (by omega) (prependOrderEmb v₀ u hv₀) := by
  let pred : PosetTowerStep m k l → Prop := fun T ↦
    ∃ (v₀ : Fin N) (hv₀ : ∀ i : Fin j, v₀ < u i),
      T ≤ tupleLabelStep hr hfree m (j + 1) (by omega) (prependOrderEmb v₀ u hv₀)
  change S ∈ @Finset.filter (PosetTowerStep m k l) pred (Classical.decPred pred) univ ↔ pred S
  rw [@mem_filter _ pred (Classical.decPred pred)]
  exact and_iff_right (mem_univ S)

private lemma not_tupleLabelStep_dropFirst_le_dropLast {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ) :
    ∀ (m j : ℕ), 1 ≤ j → ∀ (hjm : j + m = r - 1) (w : Fin (j + 1) ↪o Fin N),
      ¬ (tupleLabelStep hr hfree m j hjm (dropFirst w) ≤
          tupleLabelStep hr hfree m j hjm (dropLast w))
  | 0, j, _, hjm, w => by
    obtain rfl : j = r - 1 := by omega
    have hcast : ∀ u : Fin (r - 1) ↪o Fin N,
        (Fin.castOrderIso hjm.symm).toOrderEmbedding.trans u = u :=
      fun _ ↦ RelEmbedding.ext fun _ ↦ rfl
    dsimp only [tupleLabelStep]
    rw [hcast (dropFirst w), hcast (dropLast w)]
    exact not_endTupleLabel_dropFirst_le_dropLast hr hfree w
  | m + 1, j, hj1, hjm, w => fun hsub ↦ by
    have hself : tupleLabelStep hr hfree m (j + 1) (by omega) w ∈
        lowerFinset (tupleLabelStep hr hfree (m + 1) j hjm (dropFirst w)) :=
      (mem_tupleLabelStep_succ_iff hr hfree hjm (dropFirst w) _).mpr
        ⟨w 0, fun i ↦ w.strictMono (Fin.succ_pos i), by rw [prependOrderEmb_zero_dropFirst w]⟩
    rcases (mem_tupleLabelStep_succ_iff hr hfree hjm (dropLast w) _).mp (hsub hself) with
      ⟨v₀, hv₀, hle⟩
    have hv₀_all : ∀ idx : Fin (j + 1), v₀ < w idx := fun idx ↦
      lt_of_lt_of_le (hv₀ ⟨0, hj1⟩)
        (w.monotone (a := (⟨0, hj1⟩ : Fin j).castSucc) (Fin.le_def.mpr (Nat.zero_le _)))
    let W : Fin (j + 2) ↪o Fin N := prependOrderEmb v₀ w hv₀_all
    refine not_tupleLabelStep_dropFirst_le_dropLast hr hfree m (j + 1) (by omega) (by omega) W ?_
    rw [show dropFirst W = w from dropFirst_prependOrderEmb v₀ w hv₀_all,
      show dropLast W = prependOrderEmb v₀ (dropLast w) hv₀ from
        dropLast_prependOrderEmb v₀ w hv₀_all]
    exact hle

/-- The Moshkovitz–Shapira `j`-tuple label (`j ≤ r - 1`) of `u : Fin j ↪o Fin N`, taking values in
`PosetTowerStep (r - 1 - j) k l`. -/
@[expose] noncomputable def tupleLabel {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (j : ℕ) (hjr : j ≤ r - 1)
    (u : Fin j ↪o Fin N) : PosetTowerStep (r - 1 - j) k l :=
  tupleLabelStep hr hfree (r - 1 - j) j (by omega) u

/-- Definitional unfolding of `tupleLabel`. -/
lemma tupleLabel_def {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (j : ℕ) (hjr : j ≤ r - 1) (u : Fin j ↪o Fin N) :
    tupleLabel hr hfree j hjr u = tupleLabelStep hr hfree (r - 1 - j) j (by omega) u := rfl

/-- The Moshkovitz–Shapira vertex label (`j = 1`) of `x : Fin N`, taking values in
`DownsetPosetTower r k l = PosetTowerStep (r - 2) k l`. -/
@[expose] noncomputable def vertexLabel {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (x : Fin N) : DownsetPosetTower r k l :=
  tupleLabel hr hfree 1 (by omega) (singletonOrderEmb x)

/-- Definitional unfolding of `vertexLabel`. -/
lemma vertexLabel_def {r k l N : ℕ} (hr : 2 ≤ r) {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (x : Fin N) :
    vertexLabel hr hfree x = tupleLabel hr hfree 1 (by omega) (singletonOrderEmb x) := rfl

/-- The Seidenberg–Erdős–Szekeres `r = 2` vertex label of `x : Fin N` in `Fin k × Fin l`. -/
@[expose] noncomputable def vertexLabel₂ {k l N : ℕ} {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ 2 k l χ) (x : Fin N) : Fin k × Fin l :=
  vertexLabel (by decide) hfree x

/-- Definitional unfolding of `vertexLabel₂`. -/
lemma vertexLabel₂_def {k l N : ℕ} {χ : Finset (Fin N) → Bool}
    (hfree : IsMonotonePathFree₂ 2 k l χ) (x : Fin N) :
    vertexLabel₂ hfree x = vertexLabel (by decide) hfree x := rfl

/-- **Moshkovitz–Shapira anti-dominance theorem**: for `2 ≤ r`, `1 ≤ j ≤ r - 1`, and every
strictly increasing `(j + 1)`-tuple `w : Fin (j + 1) ↪o Fin N`, the label of `dropFirst w` never
lies below the label of `dropLast w`. -/
theorem not_tupleLabel_dropFirst_le_dropLast {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) (w : Fin (j + 1) ↪o Fin N) :
    ¬ (tupleLabel hr hfree j hjr (dropFirst w) ≤
        tupleLabel hr hfree j hjr (dropLast w)) :=
  not_tupleLabelStep_dropFirst_le_dropLast hr hfree (r - 1 - j) j hj1 (by omega) w

/-- **Vertex-label anti-dominance**: for `2 ≤ r` and `v₁ < v₂` in `Fin N`,
`¬ (vertexLabel hr hfree v₂ ≤ vertexLabel hr hfree v₁)`. -/
theorem not_vertexLabel_le_of_lt {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    {v₁ v₂ : Fin N} (hlt : v₁ < v₂) :
    ¬ (vertexLabel hr hfree v₂ ≤ vertexLabel hr hfree v₁) := by
  simpa [vertexLabel_def] using
    not_tupleLabel_dropFirst_le_dropLast hr hfree 1 le_rfl (by omega) (pairOrderEmb hlt)

/-- **Injectivity of the Moshkovitz–Shapira vertex labeling**: distinct vertices of `Fin N`
receive distinct labels in `DownsetPosetTower r k l`. -/
theorem vertexLabel_injective {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ) :
    Function.Injective (vertexLabel hr hfree) := fun v₁ v₂ hEq ↦ by
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact absurd (le_of_eq hEq.symm) (not_vertexLabel_le_of_lt hr hfree hlt)
  · rfl
  · exact absurd (le_of_eq hEq) (not_vertexLabel_le_of_lt hr hfree hgt)

/-- **`r = 2` vertex-label anti-dominance**: for `v₁ < v₂` in `Fin N`,
`¬ (vertexLabel₂ hfree v₂ ≤ vertexLabel₂ hfree v₁)`. -/
theorem not_vertexLabel₂_le_of_lt {k l N : ℕ}
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ 2 k l χ)
    {v₁ v₂ : Fin N} (hlt : v₁ < v₂) :
    ¬ (vertexLabel₂ hfree v₂ ≤ vertexLabel₂ hfree v₁) :=
  not_vertexLabel_le_of_lt (by decide) hfree hlt

/-- **`r = 2` vertex-label injectivity**: `vertexLabel₂ hfree : Fin N → Fin k × Fin l` is
injective. -/
theorem vertexLabel₂_injective {k l N : ℕ}
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ 2 k l χ) :
    Function.Injective (vertexLabel₂ hfree) :=
  vertexLabel_injective (by decide) hfree

private lemma tupleLabelStep_singleton_zero {r k l N : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hN : 1 ≤ N) {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ) :
    ∀ (m : ℕ) (hjm : 1 + m = r - 1),
      tupleLabelStep hr hfree m 1 hjm (singletonOrderEmb ⟨0, hN⟩) = posetTowerBot m k l hk hl
  | 0, hjm => by
    have hzero_len : ∀ (u : Fin (r - 1) ↪o Fin N) (c : Bool),
        u ⟨0, by omega⟩ = ⟨0, hN⟩ → maxEndPathLen r χ u c = 0 := fun u c hu0 ↦ by
      have hhave := hasEndMonotonePath_maxEndPathLen (by omega) χ u c
      rcases m_eq : maxEndPathLen r χ u c with _ | s
      · rfl
      · rw [m_eq] at hhave
        rcases exists_prepend_of_hasEndMonotonePath_succ hr hhave with ⟨v₀, hv₀, _, _⟩
        have hlt0 : v₀ < ⟨0, hN⟩ := hu0 ▸ hv₀ ⟨0, by omega⟩
        exact absurd (Fin.lt_def.mp hlt0) (Nat.not_lt_zero v₀.val)
    dsimp only [tupleLabelStep, endTupleLabel, posetTowerBot]
    exact Prod.ext (Fin.ext (hzero_len _ false rfl)) (Fin.ext (hzero_len _ true rfl))
  | m + 1, hjm => by
    apply lowerFinset_ext; ext S
    rw [mem_tupleLabelStep_succ_iff]
    change (∃ (v₀ : Fin N) (hv₀ : ∀ i : Fin 1, v₀ < singletonOrderEmb ⟨0, hN⟩ i), _) ↔
      S ∈ (∅ : Finset (PosetTowerStep m k l))
    simp only [singletonOrderEmb_apply, notMem_empty, iff_false, not_exists]
    exact fun v₀ hv₀ _ ↦ Nat.not_lt_zero v₀.val (Fin.lt_def.mp (hv₀ 0))

/-- The minimum vertex `⟨0, hN⟩ : Fin N` always receives the bottom label `posetTowerBot` in
`DownsetPosetTower r k l`. -/
theorem vertexLabel_zero {r k l N : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : 1 ≤ N)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ) :
    vertexLabel hr hfree ⟨0, hN⟩ = posetTowerBot (r - 2) k l hk hl :=
  tupleLabelStep_singleton_zero hr hk hl hN hfree (r - 2) (by omega)

/-- **Moshkovitz–Shapira cardinality upper bound**: every finite linearly ordered vertex type `V`
admitting a `(k, l)`-monotone-path-free `2`-coloring satisfies
`Fintype.card V ≤ Fintype.card (DownsetPosetTower r k l)` for `2 ≤ r`. -/
theorem card_le_of_isMonotonePathFree₂ {r k l : ℕ} (hr : 2 ≤ r)
    {V : Type*} [LinearOrder V] [Fintype V]
    {χ : Finset V → Bool} (hfree : IsMonotonePathFree₂ r k l χ) :
    Fintype.card V ≤ Fintype.card (DownsetPosetTower r k l) := by
  let iso : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  have hinj := vertexLabel_injective hr (hfree.of_orderEmbedding iso.toOrderEmbedding)
  simpa using Fintype.card_le_of_injective _ hinj

/-- For `2 ≤ r`, the set of sizes `N` admitting a `(k, l)`-monotone-path-free `2`-coloring on
`Fin N` is bounded above by `Fintype.card (DownsetPosetTower r k l)`. -/
theorem bddAbove_monotonePathFree₂_set {r k l : ℕ} (hr : 2 ≤ r) :
    BddAbove {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ} :=
  ⟨Fintype.card (DownsetPosetTower r k l), fun _ ⟨_, hfree⟩ ↦ by
    simpa using card_le_of_isMonotonePathFree₂ hr hfree⟩

private noncomputable def liftOrderEmbOfNe {n N : ℕ} (p : Fin (N + 1))
    (u : Fin n ↪o Fin (N + 1)) (hp : ∀ i : Fin n, u i ≠ p) : Fin n ↪o Fin N := by
  have hex : ∀ i : Fin n, ∃ x : Fin N, Fin.succAboveOrderEmb p x = u i := fun i ↦ by
    have hmem : u i ∈ Set.range (Fin.succAboveOrderEmb p) := by
      rw [Fin.range_succAboveOrderEmb]; exact hp i
    exact hmem
  exact OrderEmbedding.ofStrictMono (fun i ↦ (hex i).choose) fun a b hab ↦
    (Fin.succAboveOrderEmb p).lt_iff_lt.mp
      (by rw [(hex a).choose_spec, (hex b).choose_spec]; exact u.strictMono hab)

private lemma liftOrderEmbOfNe_trans {n N : ℕ} (p : Fin (N + 1))
    (u : Fin n ↪o Fin (N + 1)) (hp : ∀ i : Fin n, u i ≠ p) :
    (liftOrderEmbOfNe p u hp).trans (Fin.succAboveOrderEmb p) = u :=
  RelEmbedding.ext fun i ↦ by
    have hex : ∃ x : Fin N, Fin.succAboveOrderEmb p x = u i := by
      have hmem : u i ∈ Set.range (Fin.succAboveOrderEmb p) := by
        rw [Fin.range_succAboveOrderEmb]; exact hp i
      exact hmem
    exact hex.choose_spec

private lemma liftOrderEmbOfNe_eq_of_trans {n N : ℕ} (p : Fin (N + 1))
    (u₀ : Fin n ↪o Fin N) (hp : ∀ i : Fin n, (u₀.trans (Fin.succAboveOrderEmb p)) i ≠ p) :
    liftOrderEmbOfNe p (u₀.trans (Fin.succAboveOrderEmb p)) hp = u₀ :=
  RelEmbedding.ext fun i ↦ (Fin.succAboveOrderEmb p).injective
    (congrArg (fun f : Fin n ↪o Fin (N + 1) ↦ f i)
      (liftOrderEmbOfNe_trans p (u₀.trans (Fin.succAboveOrderEmb p)) hp))

private lemma exists_endPotentialLabel {r k l N : ℕ} (hr : 2 ≤ r)
    {χ₀ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ₀) (p : Fin (N + 1)) :
    ∀ (m j : ℕ), 1 ≤ j → ∀ (hjm : j + m = r - 1)
      (Ltilde : (Fin j ↪o Fin (N + 1)) → PosetTowerStep m k l),
      (∀ w : Fin (j + 1) ↪o Fin (N + 1), ¬ (Ltilde (dropFirst w) ≤ Ltilde (dropLast w))) →
      (∀ u₀ : Fin j ↪o Fin N,
        Ltilde (u₀.trans (Fin.succAboveOrderEmb p)) = tupleLabelStep hr hfree m j hjm u₀) →
      ∃ Llast : (Fin (r - 1) ↪o Fin (N + 1)) → PosetTowerStep 0 k l,
        (∀ w : Fin (r - 1 + 1) ↪o Fin (N + 1),
          ¬ (Llast (dropFirst w) ≤ Llast (dropLast w))) ∧
        (∀ u₀ : Fin (r - 1) ↪o Fin N,
          Llast (u₀.trans (Fin.succAboveOrderEmb p)) = endTupleLabel hr hfree u₀)
  | 0, j, _, hjm, Ltilde, hanti, hext => by
    obtain rfl : j = r - 1 := by omega
    refine ⟨Ltilde, hanti, fun u₀ ↦ (hext u₀).trans ?_⟩
    exact congrArg (endTupleLabel hr hfree) (RelEmbedding.ext fun _ ↦ rfl)
  | m + 1, j, hj1, hjm, Ltilde, hanti, hext => by
    let emb₀ := Fin.succAboveOrderEmb p
    have hsdiff_ne : ∀ u : Fin (j + 1) ↪o Fin (N + 1),
        (lowerFinset (Ltilde (dropFirst u)) \ lowerFinset (Ltilde (dropLast u))).Nonempty :=
      fun u ↦ sdiff_nonempty.mpr (hanti u)
    let Lnext : (Fin (j + 1) ↪o Fin (N + 1)) → PosetTowerStep m k l := fun u ↦
      if hp : ∀ i : Fin (j + 1), u i ≠ p then
        tupleLabelStep hr hfree m (j + 1) (by omega) (liftOrderEmbOfNe p u hp)
      else (hsdiff_ne u).choose
    have hext_next : ∀ u₀ : Fin (j + 1) ↪o Fin N,
        Lnext (u₀.trans emb₀) = tupleLabelStep hr hfree m (j + 1) (by omega) u₀ := fun u₀ ↦ by
      have hp : ∀ i : Fin (j + 1), (u₀.trans emb₀) i ≠ p := fun i ↦ Fin.succAbove_ne p (u₀ i)
      dsimp only [Lnext]; rw [dite_eq_left hp, liftOrderEmbOfNe_eq_of_trans p u₀ hp]
    have hmem_next : ∀ u : Fin (j + 1) ↪o Fin (N + 1),
        Lnext u ∈ lowerFinset (Ltilde (dropFirst u)) \ lowerFinset (Ltilde (dropLast u)) :=
      fun u ↦ by
      by_cases hp : ∀ i : Fin (j + 1), u i ≠ p
      · let u₀ := liftOrderEmbOfNe p u hp
        have hu : u = u₀.trans emb₀ := (liftOrderEmbOfNe_trans p u hp).symm
        have hdf : dropFirst u = (dropFirst u₀).trans emb₀ := by
          rw [hu]; exact RelEmbedding.ext fun _ ↦ rfl
        have hdl : dropLast u = (dropLast u₀).trans emb₀ := by
          rw [hu]; exact RelEmbedding.ext fun _ ↦ rfl
        have hval : Lnext u = tupleLabelStep hr hfree m (j + 1) (by omega) u₀ := by
          rw [hu, hext_next u₀]
        rw [hval, hdf, hdl, hext (dropFirst u₀), hext (dropLast u₀), mem_sdiff]
        refine ⟨(mem_tupleLabelStep_succ_iff hr hfree hjm (dropFirst u₀) _).mpr
          ⟨u₀ 0, fun i ↦ u₀.strictMono (Fin.succ_pos i), by rw [prependOrderEmb_zero_dropFirst]⟩,
          fun hin ↦ ?_⟩
        rcases (mem_tupleLabelStep_succ_iff hr hfree hjm (dropLast u₀) _).mp hin with
          ⟨v₀, hv₀, hle⟩
        have hv₀_all : ∀ idx : Fin (j + 1), v₀ < u₀ idx := fun idx ↦
          lt_of_lt_of_le (hv₀ ⟨0, hj1⟩)
            (u₀.monotone (a := (⟨0, hj1⟩ : Fin j).castSucc) (Fin.le_def.mpr (Nat.zero_le _)))
        let W := prependOrderEmb v₀ u₀ hv₀_all
        refine not_tupleLabelStep_dropFirst_le_dropLast hr hfree m (j + 1)
          (by omega) (by omega) W ?_
        rw [show dropFirst W = u₀ from dropFirst_prependOrderEmb v₀ u₀ hv₀_all,
          show dropLast W = prependOrderEmb v₀ (dropLast u₀) hv₀ from
            dropLast_prependOrderEmb v₀ u₀ hv₀_all]
        exact hle
      · dsimp only [Lnext]; rw [dite_eq_right hp]; exact (hsdiff_ne u).choose_spec
    have hanti_next : ∀ W : Fin (j + 2) ↪o Fin (N + 1),
        ¬ (Lnext (dropFirst W) ≤ Lnext (dropLast W)) := fun W hle ↦ by
      have h1 := (mem_sdiff.mp (hmem_next (dropLast W))).1
      rw [dropFirst_dropLast_eq_dropLast_dropFirst W] at h1
      exact (mem_sdiff.mp (hmem_next (dropFirst W))).2
        (mem_coe.mp (isLowerSet_lowerFinset (Ltilde (dropLast (dropFirst W))) hle (mem_coe.mpr h1)))
    exact exists_endPotentialLabel hr hfree p m (j + 1) (by omega) (by omega)
      Lnext hanti_next hext_next

private lemma succAbove_succ_lt_iff {N : ℕ} (wMax x : Fin N) :
    Fin.succAboveOrderEmb wMax.succ x < wMax.succ ↔ x ≤ wMax := by
  change Fin.succAbove wMax.succ x < wMax.succ ↔ x ≤ wMax
  constructor
  · intro hlt
    by_contra hgt
    have hp_le : wMax.succ ≤ x.castSucc :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hp_le] at hlt
    have hlt' := Fin.lt_def.mp hlt
    simp only [Fin.val_succ] at hlt'; omega
  · intro hle
    have hle' := Fin.le_def.mp hle
    have hcast : x.castSucc < wMax.succ :=
      Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rwa [Fin.succAbove_of_castSucc_lt _ _ hcast]

/-- **One-Vertex Ordered Extension Theorem**: for `2 ≤ r`, `1 ≤ k`, `1 ≤ l`, and any finite
linearly ordered vertex type `V` with `Fintype.card V < Fintype.card (DownsetPosetTower r k l)`,
every `(k, l)`-monotone-path-free `2`-coloring `χ` on `V` extends along an order embedding
`emb : V ↪o Fin (Fintype.card V + 1)` to a `(k, l)`-monotone-path-free `2`-coloring `χ'` on
`Fin (Fintype.card V + 1)`. -/
theorem exists_orderEmbedding_extension_of_lt_card {r k l : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hl : 1 ≤ l) {V : Type*} [LinearOrder V] [Fintype V]
    {χ : Finset V → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    (hlt : Fintype.card V < Fintype.card (DownsetPosetTower r k l)) :
    ∃ (emb : V ↪o Fin (Fintype.card V + 1))
      (χ' : Finset (Fin (Fintype.card V + 1)) → Bool),
      (∀ e : Finset V, χ' (e.map emb.toEmbedding) = χ e) ∧
        IsMonotonePathFree₂ r k l χ' := by
  set N := Fintype.card V
  let iso : Fin N ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let χ₀ : Finset (Fin N) → Bool := fun s ↦ χ (s.map iso.toOrderEmbedding.toEmbedding)
  have hfree₀ : IsMonotonePathFree₂ r k l χ₀ := hfree.of_orderEmbedding iso.toOrderEmbedding
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · refine ⟨iso.symm.toOrderEmbedding.trans (Fin.succAboveOrderEmb 0), fun _ ↦ χ ∅,
      fun e ↦ ?_, ?_, ?_⟩
    · rw [show e = ∅ by ext x; exact absurd (iso.symm x).isLt (by omega), Finset.map_empty]
    · rintro ⟨v, _⟩
      have hcard := Fintype.card_le_of_injective v v.injective
      simp only [Fintype.card_fin] at hcard; omega
    · rintro ⟨v, _⟩
      have hcard := Fintype.card_le_of_injective v v.injective
      simp only [Fintype.card_fin] at hcard; omega
  · let vLab : Fin N → DownsetPosetTower r k l := vertexLabel hr hfree₀
    have hmiss : (univ \ univ.image vLab).Nonempty := sdiff_nonempty.mpr fun hsub ↦ by
      have hle := card_le_card hsub
      have himg : #(univ.image vLab) ≤ N := by
        simpa using card_image_le (s := (univ : Finset (Fin N))) (f := vLab)
      rw [card_univ] at hle; omega
    let M := hmiss.choose
    have hM_ne : ∀ x : Fin N, vLab x ≠ M := fun x hx ↦
      (mem_sdiff.mp hmiss.choose_spec).2 (mem_image.mpr ⟨x, mem_univ x, hx⟩)
    let leSet : Finset (Fin N) := univ.filter (fun x : Fin N ↦ vLab x ≤ M)
    have hleSet : leSet.Nonempty := ⟨⟨0, hNpos⟩, mem_filter.mpr ⟨mem_univ _, by
      rw [show vLab ⟨0, hNpos⟩ = posetTowerBot (r - 2) k l hk hl from
        vertexLabel_zero hr hk hl hNpos hfree₀]
      exact posetTowerBot_le _ k l hk hl M⟩⟩
    let wMax : Fin N := leSet.max' hleSet
    have hwMax_le : vLab wMax ≤ M := (mem_filter.mp (max'_mem leSet hleSet)).2
    let p : Fin (N + 1) := wMax.succ
    let emb₀ : Fin N ↪o Fin (N + 1) := Fin.succAboveOrderEmb p
    let Ltilde₁ : (Fin 1 ↪o Fin (N + 1)) → PosetTowerStep (r - 2) k l := fun u ↦
      if hp : ∀ i : Fin 1, u i ≠ p then vLab (liftOrderEmbOfNe p u hp 0) else M
    have hext₁ : ∀ u₀ : Fin 1 ↪o Fin N,
        Ltilde₁ (u₀.trans emb₀) = tupleLabelStep hr hfree₀ (r - 2) 1 (by omega) u₀ := by
      intro u₀
      have hp : ∀ i : Fin 1, (u₀.trans emb₀) i ≠ p := fun i ↦ Fin.succAbove_ne p (u₀ i)
      dsimp only [Ltilde₁]; rw [dite_eq_left hp, liftOrderEmbOfNe_eq_of_trans p u₀ hp]
      have hu₀ : singletonOrderEmb (u₀ 0) = u₀ :=
        RelEmbedding.ext fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
      exact congrArg (tupleLabelStep hr hfree₀ (r - 2) 1 (by omega)) hu₀
    have hanti₁ : ∀ w : Fin 2 ↪o Fin (N + 1), ¬ (Ltilde₁ (dropFirst w) ≤ Ltilde₁ (dropLast w)) := by
      intro w
      have hw01 : w 0 < w 1 := w.strictMono (by decide)
      by_cases hw0 : w 0 = p
      · have hw1_ne : ∀ i : Fin 1, dropFirst w i ≠ p := fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0; exact ne_of_gt (hw0 ▸ hw01)
        have hw0_not : ¬ ∀ i : Fin 1, dropLast w i ≠ p := fun h ↦ h 0 hw0
        dsimp only [Ltilde₁]; rw [dite_eq_left hw1_ne, dite_eq_right hw0_not]
        let x := liftOrderEmbOfNe p (dropFirst w) hw1_ne 0
        have hx_emb : emb₀ x = w 1 := congrArg (fun f : Fin 1 ↪o Fin (N + 1) ↦ f 0)
          (liftOrderEmbOfNe_trans p (dropFirst w) hw1_ne)
        have hp_lt_x : wMax.succ < emb₀ x := by
          change p < emb₀ x; rw [hx_emb, ← hw0]; exact hw01
        have hgt : wMax < x := lt_of_not_ge fun hle ↦
          not_lt_of_gt ((succAbove_succ_lt_iff wMax x).mpr hle) hp_lt_x
        exact fun hxM ↦ not_le_of_gt hgt (le_max' leSet x (mem_filter.mpr ⟨mem_univ x, hxM⟩))
      · have hw0_ne : ∀ i : Fin 1, dropLast w i ≠ p := fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0; exact hw0
        let x := liftOrderEmbOfNe p (dropLast w) hw0_ne 0
        have hx_emb : emb₀ x = w 0 := congrArg (fun f : Fin 1 ↪o Fin (N + 1) ↦ f 0)
          (liftOrderEmbOfNe_trans p (dropLast w) hw0_ne)
        by_cases hw1 : w 1 = p
        · have hw1_not : ¬ ∀ i : Fin 1, dropFirst w i ≠ p := fun h ↦ h 0 hw1
          dsimp only [Ltilde₁]; rw [dite_eq_right hw1_not, dite_eq_left hw0_ne]
          have hx_lt_p : emb₀ x < wMax.succ := by
            change emb₀ x < p; rw [hx_emb, ← hw1]; exact hw01
          have hle : x ≤ wMax := (succAbove_succ_lt_iff wMax x).mp hx_lt_p
          intro hMx
          rcases lt_or_eq_of_le hle with hlt_x | hEq_x
          · exact not_vertexLabel_le_of_lt hr hfree₀ hlt_x (le_trans hwMax_le hMx)
          · exact hM_ne x (le_antisymm (hEq_x ▸ hwMax_le) hMx)
        · have hw1_ne : ∀ i : Fin 1, dropFirst w i ≠ p := fun i ↦ by
            obtain rfl : i = 0 := Subsingleton.elim i 0; exact hw1
          dsimp only [Ltilde₁]; rw [dite_eq_left hw1_ne, dite_eq_left hw0_ne]
          let y := liftOrderEmbOfNe p (dropFirst w) hw1_ne 0
          have hy_emb : emb₀ y = w 1 := congrArg (fun f : Fin 1 ↪o Fin (N + 1) ↦ f 0)
            (liftOrderEmbOfNe_trans p (dropFirst w) hw1_ne)
          exact not_vertexLabel_le_of_lt hr hfree₀
            (emb₀.lt_iff_lt.mp (by rw [hx_emb, hy_emb]; exact hw01))
    rcases exists_endPotentialLabel hr hfree₀ p (r - 2) 1 le_rfl (by omega)
      Ltilde₁ hanti₁ hext₁ with ⟨Llast, hanti_last, hext_last⟩
    let χ₁ : Finset (Fin (N + 1)) → Bool := fun e' ↦
      if p ∉ e' then χ₀ (univ.filter (fun x : Fin N ↦ emb₀ x ∈ e'))
      else if he : #e' = r - 1 + 1 then
        let w := e'.orderEmbOfFin he
        if (Llast (dropLast w)).1 < (Llast (dropFirst w)).1 then false else true
      else false
    have hχ₁_old : ∀ s : Finset (Fin N), χ₁ (s.map emb₀.toEmbedding) = χ₀ s := fun s ↦ by
      have hp_not : p ∉ s.map emb₀.toEmbedding := fun hm ↦
        let ⟨x, _, hEq⟩ := mem_map.mp hm; Fin.succAbove_ne p x hEq
      dsimp only [χ₁]; rw [ite_eq_left hp_not]
      congr 1; ext x; simp [emb₀.injective.eq_iff]
    let coordVal (u : Fin (r - 1) ↪o Fin (N + 1)) (c : Bool) : ℕ :=
      cond c (Llast u).2.val (Llast u).1.val
    have hbound : ∀ (m₀ : ℕ) (u : Fin (r - 1) ↪o Fin (N + 1)), (u ⟨0, by omega⟩).val = m₀ →
        ∀ (t : ℕ) (c : Bool), HasEndMonotonePath r t χ₁ u c → t ≤ coordVal u c := by
      intro m₀
      induction m₀ using Nat.strong_induction_on with
      | _ m₀ ih =>
        intro u hu0 t c hend
        rcases t with _ | s
        · exact Nat.zero_le _
        · rcases exists_prepend_of_hasEndMonotonePath_succ hr hend with ⟨v₀, hv₀, hcol, hprev⟩
          let w : Fin (r - 1 + 1) ↪o Fin (N + 1) := prependOrderEmb v₀ u hv₀
          have hdl0 : (dropLast w) ⟨0, by omega⟩ = v₀ := rfl
          have hprev_lt : ((dropLast w) ⟨0, by omega⟩).val < m₀ := by
            rw [hdl0, ← hu0]; exact Fin.lt_def.mp (hv₀ ⟨0, by omega⟩)
          have hs_le : s ≤ coordVal (dropLast w) c := ih _ hprev_lt (dropLast w) rfl s c hprev
          have hdropF_w : dropFirst w = u := dropFirst_prependOrderEmb v₀ u hv₀
          by_cases hpw : p ∈ univ.map w.toEmbedding
          · have he_card : #(univ.map w.toEmbedding) = r - 1 + 1 := by
              rw [card_map, card_univ, Fintype.card_fin]
            have hw_eq : (univ.map w.toEmbedding).orderEmbOfFin he_card = w :=
              (Finset.orderEmbOfFin_unique' he_card
                (fun x ↦ mem_map.mpr ⟨x, mem_univ x, rfl⟩)).symm
            have hcol_if : (if (Llast (dropLast w)).1 < (Llast (dropFirst w)).1
                then false else true) = c := by
              dsimp only [χ₁] at hcol
              rw [ite_eq_right (not_not.mpr hpw), dite_eq_left he_card, hw_eq] at hcol
              exact hcol
            cases c
            · have hlt1 : (Llast (dropLast w)).1 < (Llast (dropFirst w)).1 := by
                by_contra hnot1; rw [ite_eq_right hnot1] at hcol_if
                exact Bool.noConfusion hcol_if
              have hlt1' : coordVal (dropLast w) false < coordVal u false := by
                simpa [coordVal, hdropF_w] using Fin.lt_def.mp hlt1
              omega
            · have hnot1 : ¬ ((Llast (dropLast w)).1 < (Llast (dropFirst w)).1) := fun hlt1 ↦ by
                rw [ite_eq_left hlt1] at hcol_if; exact Bool.noConfusion hcol_if
              have hlt2 : (Llast (dropLast w)).2 < (Llast (dropFirst w)).2 := by
                by_contra hnot2
                exact hanti_last w ⟨le_of_not_gt hnot1, le_of_not_gt hnot2⟩
              have hlt2' : coordVal (dropLast w) true < coordVal u true := by
                simpa [coordVal, hdropF_w] using Fin.lt_def.mp hlt2
              omega
          · have hp_all : ∀ i : Fin (r - 1 + 1), w i ≠ p := fun i hEq ↦
              hpw (mem_map.mpr ⟨i, mem_univ i, hEq⟩)
            let w₀ := liftOrderEmbOfNe p w hp_all
            have hw_tr : w₀.trans emb₀ = w := liftOrderEmbOfNe_trans p w hp_all
            have hcol₀ : χ₀ (univ.map w₀.toEmbedding) = c := by
              rw [← hχ₁_old, show (univ.map w₀.toEmbedding).map emb₀.toEmbedding =
                univ.map w.toEmbedding by rw [← hw_tr, Finset.map_map]; rfl]
              exact hcol
            have hdl_tr : (dropLast w₀).trans emb₀ = dropLast w := by
              rw [← hw_tr]; exact RelEmbedding.ext fun _ ↦ rfl
            have hdf_tr : (dropFirst w₀).trans emb₀ = u := by
              rw [← hdropF_w, ← hw_tr]; exact RelEmbedding.ext fun _ ↦ rfl
            have hstep₀ := le_maxEndPathLen (by omega) (hasEndMonotonePath_succ_of_edge hr w₀ hcol₀
              (hasEndMonotonePath_maxEndPathLen (by omega) χ₀ (dropLast w₀) c))
            have hEq_dl := hext_last (dropLast w₀); rw [hdl_tr] at hEq_dl
            have hEq_df := hext_last (dropFirst w₀); rw [hdf_tr] at hEq_df
            cases c
            · have h1 := congrArg (fun z : PosetTowerStep 0 k l ↦ z.1.val) hEq_dl
              have h2 := congrArg (fun z : PosetTowerStep 0 k l ↦ z.1.val) hEq_df
              dsimp only [coordVal, cond, endTupleLabel] at hs_le h1 h2 ⊢; omega
            · have h1 := congrArg (fun z : PosetTowerStep 0 k l ↦ z.2.val) hEq_dl
              have h2 := congrArg (fun z : PosetTowerStep 0 k l ↦ z.2.val) hEq_df
              dsimp only [coordVal, cond, endTupleLabel] at hs_le h1 h2 ⊢; omega
    let emb : V ↪o Fin (N + 1) := iso.symm.toOrderEmbedding.trans emb₀
    refine ⟨emb, χ₁, fun e ↦ ?_, ?_, ?_⟩
    · rw [show e.map emb.toEmbedding =
          (e.map iso.symm.toOrderEmbedding.toEmbedding).map emb₀.toEmbedding by
        rw [Finset.map_map]; rfl, hχ₁_old]
      dsimp [χ₀]; congr 1; ext x; simp
    · rintro ⟨v, hv⟩
      let u : Fin (r - 1) ↪o Fin (N + 1) :=
        (OrderEmbedding.ofStrictMono (fun idx : Fin (r - 1) ↦
          (⟨k + idx.val, by omega⟩ : Fin (k + r - 1)))
          fun _ _ hab ↦ Fin.lt_def.mpr (by dsimp; omega)).trans v
      have hle := hbound (u ⟨0, by omega⟩).val u rfl k false ⟨v, hv, fun _ ↦ rfl⟩
      have hlt_k := (Llast u).1.isLt
      dsimp only [coordVal, cond] at hle; omega
    · rintro ⟨v, hv⟩
      let u : Fin (r - 1) ↪o Fin (N + 1) :=
        (OrderEmbedding.ofStrictMono (fun idx : Fin (r - 1) ↦
          (⟨l + idx.val, by omega⟩ : Fin (l + r - 1)))
          fun _ _ hab ↦ Fin.lt_def.mpr (by dsimp; omega)).trans v
      have hle := hbound (u ⟨0, by omega⟩).val u rfl l true ⟨v, hv, fun _ ↦ rfl⟩
      have hlt_l := (Llast u).2.isLt
      dsimp only [coordVal, cond] at hle; omega

/-- For `2 ≤ r`, `1 ≤ k`, `1 ≤ l`, and every `N ≤ Fintype.card (DownsetPosetTower r k l)`, there
exists a `(k, l)`-monotone-path-free `2`-coloring on `Fin N`. -/
theorem exists_isMonotonePathFree₂_of_le_card {r k l N : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : N ≤ Fintype.card (DownsetPosetTower r k l)) :
    ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ false, fun ⟨v, _⟩ ↦ Fin.elim0 (v ⟨0, by omega⟩),
      fun ⟨v, _⟩ ↦ Fin.elim0 (v ⟨0, by omega⟩)⟩
  | succ N ih =>
    rcases ih (by omega) with ⟨χ, hfree⟩
    have hlt : Fintype.card (Fin N) < Fintype.card (DownsetPosetTower r k l) := by
      simpa using Nat.lt_of_succ_le hN
    rcases exists_orderEmbedding_extension_of_lt_card hr hk hl hfree hlt with ⟨_, χ', _, hfree'⟩
    let castEmb : Fin (N + 1) ↪o Fin (Fintype.card (Fin N) + 1) :=
      (Fin.castOrderIso (by simp)).toOrderEmbedding
    exact ⟨fun e ↦ χ' (e.map castEmb.toEmbedding), hfree'.of_orderEmbedding castEmb⟩

/-- **Extremal construction at the poset-tower bound**: for `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, there
exists a `(k, l)`-monotone-path-free `2`-coloring on
`Fin (Fintype.card (DownsetPosetTower r k l))`. -/
theorem exists_isMonotonePathFree₂_card_downsetPosetTower {r k l : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ χ : Finset (Fin (Fintype.card (DownsetPosetTower r k l))) → Bool,
      IsMonotonePathFree₂ r k l χ :=
  exists_isMonotonePathFree₂_of_le_card hr hk hl le_rfl

/-- **Exact Moshkovitz–Shapira monotone tight-path Ramsey formula**: for all `2 ≤ r`, `1 ≤ k`,
and `1 ≤ l`, `monotonePathRamseyNumber r k l = Fintype.card (DownsetPosetTower r k l)`. -/
theorem monotonePathRamseyNumber_eq_card_downsetPosetTower {r k l : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    monotonePathRamseyNumber r k l = Fintype.card (DownsetPosetTower r k l) := by
  rw [monotonePathRamseyNumber_def]
  exact le_antisymm
    (csSup_le ⟨0, exists_isMonotonePathFree₂_of_le_card hr hk hl (Nat.zero_le _)⟩
      fun _ ⟨_, hfree⟩ ↦ by simpa using card_le_of_isMonotonePathFree₂ hr hfree)
    (le_csSup (bddAbove_monotonePathFree₂_set hr)
      (exists_isMonotonePathFree₂_card_downsetPosetTower hr hk hl))

/-- **Ordered-graph monotone path Ramsey formula (`r = 2`)**: for `1 ≤ k` and `1 ≤ l`,
`monotonePathRamseyNumber 2 k l = k * l`. -/
theorem monotonePathRamseyNumber_two {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    monotonePathRamseyNumber 2 k l = k * l := by
  rw [monotonePathRamseyNumber_eq_card_downsetPosetTower (by decide) hk hl,
    card_downsetPosetTower_two]

/-- **Single-edge monotone path Ramsey formula (`k = l = 1`)**: for `2 ≤ r`,
`monotonePathRamseyNumber r 1 1 = r - 1`. -/
theorem monotonePathRamseyNumber_one_one {r : ℕ} (hr : 2 ≤ r) :
    monotonePathRamseyNumber r 1 1 = r - 1 := by
  rw [monotonePathRamseyNumber_eq_card_downsetPosetTower hr le_rfl le_rfl,
    card_downsetPosetTower_one_one hr]

/-- **Three-uniform length-`2` monotone path Ramsey number**:
`monotonePathRamseyNumber 3 2 2 = 6` (the second Dedekind number $M(2)$). -/
theorem monotonePathRamseyNumber_three_two_two : monotonePathRamseyNumber 3 2 2 = 6 := by
  rw [monotonePathRamseyNumber_eq_card_downsetPosetTower (by decide) (by decide) (by decide)]
  exact card_symDownsetPosetTower_three_two

end TupleLabelingAndExtension

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 6`: there exists a `(2, 2)`-monotone-path-free `2`-coloring of the
`3`-uniform complete ordered hypergraph on `6` vertices. -/
theorem exists_isMonotonePathFree₂_three_two_two_fin_six :
    ∃ χ : Finset (Fin 6) → Bool, IsMonotonePathFree₂ 3 2 2 χ :=
  exists_isMonotonePathFree₂_of_le_card (by decide) (by decide) (by decide)
    card_symDownsetPosetTower_three_two.ge

/-- Sharpness witness on `Fin 7`: no `2`-coloring of `Fin 7` is `(2, 2)`-monotone-path-free for
`r = 3`, confirming that `monotonePathRamseyNumber 3 2 2 = 6` is exact. -/
theorem not_exists_isMonotonePathFree₂_three_two_two_fin_seven :
    ¬ ∃ χ : Finset (Fin 7) → Bool, IsMonotonePathFree₂ 3 2 2 χ := by
  rintro ⟨_, hfree⟩
  have hle := card_le_of_isMonotonePathFree₂ (by decide) hfree
  have h6 : Fintype.card (DownsetPosetTower 3 2 2) = 6 := card_symDownsetPosetTower_three_two
  simp only [Fintype.card_fin, h6] at hle; omega

/-- Hypothesis-sharpness witness for `1 ≤ k`: when `k = 0` and `r - 1 ≤ N`, no `2`-coloring of
`Fin N` is `(0, l)`-monotone-path-free because the vacuous `0`-edge path always exists. -/
theorem not_isMonotonePathFree₂_zero_left {r l N : ℕ} (hN : r - 1 ≤ N)
    (χ : Finset (Fin N) → Bool) :
    ¬ IsMonotonePathFree₂ r 0 l χ := fun hfree ↦
  hfree.1 ⟨OrderEmbedding.ofStrictMono
    (fun j : Fin (0 + r - 1) ↦ (⟨j.val, by omega⟩ : Fin N)) (fun _ _ hab ↦ hab),
    fun _ hi ↦ absurd hi (by omega)⟩

end Witnesses

end Hypergraph
