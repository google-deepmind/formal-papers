module

public import PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber
public import PaperLib.Combinatorics.SimpleGraph.EquitableColoring
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Equitable Vertex Maps and Equitable Chromatic Threshold

This module develops set-theoretic equitable vertex maps via extended fiber cardinalities together
with the Fan–Kierstead–Liu–Molla–Wu–Zhang equitable chromatic threshold $\chi^\equiv(G)$ on finite
simple graphs, building on Meyer's equitable chromatic number `SimpleGraph.equitableChromaticNumber`
from `PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber`:

1. **Equitable vertex maps (`Function.IsEquitableMap`)**:
   fiber-balance characterization `(f ⁻¹' {i}).encard ≤ (f ⁻¹' {j}).encard + 1` on arbitrary types,
   finite `Set.ncard`, `Finset.card`, integer absolute-difference, and `Set.EquitableOn`
   specializations, bijection invariance and injective equitability, Euclidean quotient–remainder
   fiber characterizations, canonical modular existence, and disjoint-union (`Sigma.map`) assembly.
2. **Equitable chromatic threshold (`SimpleGraph.equitableChromaticThreshold`)**:
   singleton colorings above `Nat.card V`, threshold order characterization and contrapositive
   lower-bound criterion, sandwich bounds against `SimpleGraph.equitableChromaticNumber`, zero
   characterization, spanning-subgraph monotonicity, and graph-isomorphism invariance.
3. **Strict separation on balanced odd complete bipartite graphs**:
   exact evaluation on `completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) proving
   `equitableChromaticNumber = 2`, non-equitable-colorability at `2 * m + 1`, and
   `equitableChromaticThreshold = 2 * m + 2` (`2 < 2 * m + 2` for `1 ≤ m`).

## Main declarations

* **Equitable vertex maps**: `Function.IsEquitableMap` (`_def`, `_iff`, `_iff_ncard`,
  `_iff_card_filter`, `_iff_natAbs_sub_le_one`, `_iff_abs_sub_le_one`, `_iff_equitableOn_univ`),
  `Function.isEquitableMap_comp_equiv_iff`, `Function.Injective.isEquitableMap`,
  `Function.card_div_le_card_filter_of_isEquitableMap`, `Function.card_filter_le_of_isEquitableMap`,
  `Function.card_filter_eq_or_eq_add_one_of_isEquitableMap`,
  `Function.card_filter_eq_div_of_isEquitableMap_of_dvd`,
  `Function.isEquitableMap_iff_forall_card_filter_eq_div_or_ceil`,
  `Function.isEquitableMap_iff_card_filter_quot_rem`, `Function.exists_isEquitableMap`,
  `Function.isEquitableMap_sigmaMap` (`_of_ncard`, `_of_card_filter`).
* **Equitable chromatic threshold**:
  `SimpleGraph.Coloring.isEquitable_iff_isEquitableMap`,
  `SimpleGraph.equitableChromaticThreshold` (`_def`, `_le_iff`),
  `SimpleGraph.equitablyColorable_of_natCard_le`,
  `SimpleGraph.lt_equitableChromaticThreshold_of_not_equitablyColorable`,
  `SimpleGraph.equitableChromaticNumber_le_equitableChromaticThreshold`,
  `SimpleGraph.equitableChromaticThreshold_le_natCard`,
  `SimpleGraph.equitableChromaticThreshold_eq_zero_iff`,
  `SimpleGraph.equitableChromaticThreshold_mono`,
  `SimpleGraph.Iso.equitableChromaticThreshold_eq`.
* **Strict separation family ($K_{2m+1, 2m+1}$)**:
  `SimpleGraph.equitableChromaticNumber_completeEquipartiteGraph_two_odd`,
  `SimpleGraph.not_equitablyColorable_completeEquipartiteGraph_two_odd`,
  `SimpleGraph.equitableChromaticThreshold_completeEquipartiteGraph_two_odd`,
  `SimpleGraph.equitableChromaticNumber_lt_threshold_completeEquipartiteGraph_two_odd`.

## References

* Zhiwei Guo, Haixing Zhao, Yaping Mao, *On the equitable vertex arboricity of complete
  tripartite graphs*, arXiv:1506.03530 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Finset

namespace Function

section EquitableMap

variable {V W C D : Type*}

/-- A map `f : V → C` is an *equitable vertex map* if the extended cardinalities of any two fibers
satisfy `(f ⁻¹' {i}).encard ≤ (f ⁻¹' {j}).encard + 1` in `ℕ∞`. -/
def IsEquitableMap (f : V → C) : Prop := ∀ i j : C, (f ⁻¹' {i}).encard ≤ (f ⁻¹' {j}).encard + 1

/-- Definitional unfolding of `Function.IsEquitableMap`. -/
theorem isEquitableMap_def (f : V → C) :
    f.IsEquitableMap = ∀ i j : C, (f ⁻¹' {i}).encard ≤ (f ⁻¹' {j}).encard + 1 := rfl

@[simp, grind =] theorem isEquitableMap_iff {f : V → C} :
    f.IsEquitableMap ↔ ∀ i j : C, (f ⁻¹' {i}).encard ≤ (f ⁻¹' {j}).encard + 1 := Iff.rfl

/-- Finite-domain `Set.ncard` characterization of `Function.IsEquitableMap`. -/
theorem isEquitableMap_iff_ncard [Finite V] {f : V → C} :
    f.IsEquitableMap ↔ ∀ i j : C, (f ⁻¹' {i}).ncard ≤ (f ⁻¹' {j}).ncard + 1 := by
  refine isEquitableMap_iff.trans (forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_le]

/-- `Fintype` filter-cardinality characterization of `Function.IsEquitableMap`. -/
theorem isEquitableMap_iff_card_filter [Fintype V] [DecidableEq C] {f : V → C} :
    f.IsEquitableMap ↔ ∀ i j : C, #{v : V | f v = i} ≤ #{v : V | f v = j} + 1 := by
  have hcard : ∀ i : C, (f ⁻¹' {i}).ncard = #{v : V | f v = i} := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  simp_rw [isEquitableMap_iff_ncard, hcard]

/-- Characterization of `Function.IsEquitableMap` via `Int.natAbs` of pairwise fiber differences. -/
theorem isEquitableMap_iff_natAbs_sub_le_one [Fintype V] [DecidableEq C] {f : V → C} :
    f.IsEquitableMap ↔ ∀ i j : C, ((#{v : V | f v = i} : ℤ) - #{v : V | f v = j}).natAbs ≤ 1 :=
  isEquitableMap_iff_card_filter.trans ⟨fun h i j ↦ by have := h i j; have := h j i; omega,
    fun h i j ↦ by have := h i j; omega⟩

/-- Characterization of `Function.IsEquitableMap` via `|·| ≤ 1` in `ℤ` for fiber differences. -/
theorem isEquitableMap_iff_abs_sub_le_one [Fintype V] [DecidableEq C] {f : V → C} :
    f.IsEquitableMap ↔ ∀ i j : C, |(#{v : V | f v = i} : ℤ) - #{v : V | f v = j}| ≤ 1 := by
  refine isEquitableMap_iff_card_filter.trans
    ⟨fun h i j ↦ abs_le.mpr ⟨by have := h j i; omega, by have := h i j; omega⟩, fun h i j ↦ ?_⟩
  have := (abs_le.mp (h i j)).2; omega

/-- Equivalence of `Function.IsEquitableMap` with `Set.EquitableOn` on `Set.univ`. -/
theorem isEquitableMap_iff_equitableOn_univ [Fintype V] [DecidableEq C] {f : V → C} :
    f.IsEquitableMap ↔ Set.EquitableOn (Set.univ : Set C) (fun i : C ↦ #{v : V | f v = i}) :=
  isEquitableMap_iff_card_filter.trans
    ⟨fun h i j _ _ ↦ h i j, fun h i j ↦ h (Set.mem_univ i) (Set.mem_univ j)⟩

/-- Equitability of a map is invariant under domain and codomain equivalences (`Equiv`). -/
theorem isEquitableMap_comp_equiv_iff {f : V → C} (φ : W ≃ V) (σ : C ≃ D) :
    IsEquitableMap (σ ∘ f ∘ φ) ↔ f.IsEquitableMap := by
  have hfib : ∀ d : D, ((σ ∘ f ∘ φ) ⁻¹' {d}).encard = (f ⁻¹' {σ.symm d}).encard := fun d ↦ by
    rw [← φ.injective.encard_image]
    congr 1; ext v; constructor
    · rintro ⟨w, hw, rfl⟩; exact σ.injective (by simpa using hw)
    · intro hv
      have hv' : f v = σ.symm d := hv
      exact ⟨φ.symm v, by simp [hv'], φ.apply_symm_apply v⟩
  simp only [isEquitableMap_iff, hfib]
  exact ⟨fun h i j ↦ by simpa using h (σ i) (σ j), fun h d₁ d₂ ↦ h (σ.symm d₁) (σ.symm d₂)⟩

/-- Every injective map `f : V → C` is equitable. -/
theorem Injective.isEquitableMap {f : V → C} (hf : Injective f) : f.IsEquitableMap := fun i _ ↦ by
  have h1 : (f ⁻¹' {i}).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr fun _ _ hx hy ↦ hf (Eq.trans hx (Eq.symm hy))
  exact h1.trans le_add_self

private lemma sum_card_filter_eq_card [Fintype V] [Fintype C] [DecidableEq C] (f : V → C) :
    (∑ i : C, #{v : V | f v = i}) = Fintype.card V := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- Lower fiber bound `Fintype.card V / Fintype.card C ≤ #{v | f v = i}` for an equitable map. -/
theorem card_div_le_card_filter_of_isEquitableMap [Fintype V] [Fintype C] [DecidableEq C]
    {f : V → C} (hf : f.IsEquitableMap) (i : C) :
    Fintype.card V / Fintype.card C ≤ #{v : V | f v = i} := by
  have heq : Set.EquitableOn ((Finset.univ : Finset C) : Set C) (fun j ↦ #{v : V | f v = j}) := by
    simpa using (isEquitableMap_iff_equitableOn_univ (f := f)).mp hf
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le heq (Finset.mem_univ i)

/-- Upper fiber bound `#{v | f v = i} ≤ Fintype.card V / Fintype.card C + 1` for an equitable
map. -/
theorem card_filter_le_of_isEquitableMap [Fintype V] [Fintype C] [DecidableEq C]
    {f : V → C} (hf : f.IsEquitableMap) (i : C) :
    #{v : V | f v = i} ≤ Fintype.card V / Fintype.card C + 1 := by
  have heq : Set.EquitableOn ((Finset.univ : Finset C) : Set C) (fun j ↦ #{v : V | f v = j}) := by
    simpa using (isEquitableMap_iff_equitableOn_univ (f := f)).mp hf
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le_add_one heq (Finset.mem_univ i)

/-- Every fiber of an equitable map between finite types has size `⌊|V| / |C|⌋` or
`⌊|V| / |C|⌋ + 1`. -/
theorem card_filter_eq_or_eq_add_one_of_isEquitableMap [Fintype V] [Fintype C] [DecidableEq C]
    {f : V → C} (hf : f.IsEquitableMap) (i : C) :
    #{v : V | f v = i} = Fintype.card V / Fintype.card C ∨
      #{v : V | f v = i} = Fintype.card V / Fintype.card C + 1 :=
  Nat.le_and_le_add_one_iff.mp
    ⟨card_div_le_card_filter_of_isEquitableMap hf i, card_filter_le_of_isEquitableMap hf i⟩

/-- When `Fintype.card C ∣ Fintype.card V`, every fiber of an equitable map has size
`Fintype.card V / Fintype.card C`. -/
theorem card_filter_eq_div_of_isEquitableMap_of_dvd [Fintype V] [Fintype C] [DecidableEq C]
    {f : V → C} (hf : f.IsEquitableMap) (hdvd : Fintype.card C ∣ Fintype.card V) (i : C) :
    #{v : V | f v = i} = Fintype.card V / Fintype.card C := by
  set q := Fintype.card V / Fintype.card C
  have hsum : ∑ j : C, #{v : V | f v = j} = ∑ _j : C, q := by
    rw [sum_card_filter_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hge : ∀ j ∈ (Finset.univ : Finset C), q ≤ #{v : V | f v = j} :=
    fun j _ ↦ card_div_le_card_filter_of_isEquitableMap hf j
  exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm i (Finset.mem_univ i)).symm

private lemma ceil_div_eq_div_or_add_one {n t : ℕ} (ht : 0 < t) :
    (if n % t = 0 then n / t else n / t + 1) = (n + t - 1) / t := by
  have hdiv : t * (n / t) + n % t = n := Nat.div_add_mod n t
  have hmod : n % t < t := Nat.mod_lt n ht
  have h1 : 1 ≤ n + t := by omega
  symm; split_ifs with hr
  · exact Nat.div_eq_of_lt_le (by zify [h1]; linarith [mul_comm (n / t : ℤ) t])
      (by zify [h1]; linarith [mul_comm (n / t + 1 : ℤ) t])
  · have := Nat.pos_of_ne_zero hr
    exact Nat.div_eq_of_lt_le (by zify [h1]; linarith [mul_comm (n / t + 1 : ℤ) t])
      (by zify [h1]; linarith [mul_comm (n / t + 1 + 1 : ℤ) t])

/-- Floor–ceiling fiber characterization of `Function.IsEquitableMap` for `0 < Fintype.card C`. -/
theorem isEquitableMap_iff_forall_card_filter_eq_div_or_ceil [Fintype V] [Fintype C]
    [DecidableEq C] {f : V → C} (hC : 0 < Fintype.card C) :
    f.IsEquitableMap ↔
      ∀ i : C, #{v : V | f v = i} = Fintype.card V / Fintype.card C ∨
        #{v : V | f v = i} = (Fintype.card V + Fintype.card C - 1) / Fintype.card C := by
  set n := Fintype.card V; set t := Fintype.card C
  have hceil := (ceil_div_eq_div_or_add_one (n := n) hC).symm
  refine ⟨fun hf i ↦ ?_, fun h ↦ isEquitableMap_iff_card_filter.mpr fun i j ↦ ?_⟩
  · by_cases hr : n % t = 0
    · exact Or.inl (card_filter_eq_div_of_isEquitableMap_of_dvd hf (Nat.dvd_of_mod_eq_zero hr) i)
    · rw [hceil, ite_eq_right_iff.mpr fun h0 ↦ (hr h0).elim]
      exact card_filter_eq_or_eq_add_one_of_isEquitableMap hf i
  · have hi := h i; have hj := h j; rw [hceil] at hi hj; split_ifs at hi hj <;> omega

/-- Exact Euclidean quotient–remainder fiber-multiplicity characterization of
`Function.IsEquitableMap` for `0 < Fintype.card C`. -/
theorem isEquitableMap_iff_card_filter_quot_rem [Fintype V] [Fintype C] [DecidableEq C]
    {f : V → C} (hC : 0 < Fintype.card C) :
    f.IsEquitableMap ↔
      #{i : C | #{v : V | f v = i} = Fintype.card V / Fintype.card C + 1} =
          Fintype.card V % Fintype.card C ∧
        #{i : C | #{v : V | f v = i} = Fintype.card V / Fintype.card C} =
          Fintype.card C - Fintype.card V % Fintype.card C := by
  set n := Fintype.card V; set t := Fintype.card C; set q := n / t; set r := n % t
  set S₁ : Finset C := {i : C | #{v : V | f v = i} = q + 1}
  set S₀ : Finset C := {i : C | #{v : V | f v = i} = q}
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_filter.mpr fun _ _ h₁ h₀ ↦ by omega
  have hr_lt : r < t := Nat.mod_lt n hC
  have hdiv : t * q + r = n := Nat.div_add_mod n t
  refine ⟨fun hf ↦ ?_, fun ⟨hc₁, hc₀⟩ ↦ isEquitableMap_iff_card_filter.mpr fun i j ↦ ?_⟩
  · have hunion : S₁ ∪ S₀ = Finset.univ := by
      ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (card_filter_eq_or_eq_add_one_of_isEquitableMap hf i).symm
    have hcard_tot : #S₁ + #S₀ = t := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsum : ∑ i : C, #{v : V | f v = i} = #S₁ * (q + 1) + #S₀ * q := by
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    rw [sum_card_filter_eq_card] at hsum
    have hlin : #S₁ * (q + 1) + #S₀ * q = (#S₁ + #S₀) * q + #S₁ := by ring
    have hS₁ : #S₁ = r := by linarith [hcard_tot ▸ hlin]
    exact ⟨hS₁, by omega⟩
  · have hunion : S₁ ∪ S₀ = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₀]; omega
    rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i) with hi | hi <;>
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ j) with hj | hj
    all_goals have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2; omega

/-- Canonical modular map `v ↦ v % t` from `Fin n` to `Fin t` (`0 < t`) is equitable. -/
theorem isEquitableMap_fin_mod (n : ℕ) {t : ℕ} (ht : 0 < t) :
    IsEquitableMap (fun v : Fin n ↦ (⟨v.val % t, Nat.mod_lt v.val ht⟩ : Fin t)) := by
  let g : Fin n → Fin t := fun v ↦ ⟨v.val % t, Nat.mod_lt v.val ht⟩
  have hcard : ∀ i : Fin t, #{v : Fin n | g v = i} =
      n / t + if i.val < n % t then 1 else 0 := fun i ↦ by
    set m := n / t + if i.val < n % t then 1 else 0
    have hdiv : t * (n / t) + n % t = n := Nat.div_add_mod n t
    have hmod : n % t < t := Nat.mod_lt n ht
    have hi_lt : i.val < t := i.isLt
    have hbij : {v : Fin n // g v = i} ≃ Fin m :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v.val / t, by
          have hv' : v.val % t = i.val := congrArg Fin.val hv
          have hveq : t * (v.val / t) + v.val % t = v.val := Nat.div_add_mod v.val t
          have hvlt : v.val < n := v.isLt
          dsimp only [m]; split_ifs with hlt
          · by_contra! hge
            have hmul := Nat.mul_le_mul_left t hge
            rw [Nat.mul_add, mul_one] at hmul; linarith
          · by_contra! hge
            have hmul : t * (n / t) ≤ t * (v.val / t) := Nat.mul_le_mul_left t hge
            linarith⟩
        invFun := fun q ↦ ⟨⟨t * q.val + i.val, by
          have hq := q.isLt; dsimp only [m] at hq; split_ifs at hq with hlt
          · have hmul := Nat.mul_le_mul_left t (by omega : q.val ≤ n / t); linarith
          · have hmul := Nat.mul_le_mul_left t (by omega : q.val + 1 ≤ n / t)
            rw [Nat.mul_add, mul_one] at hmul; omega⟩,
          Fin.ext (by
            change (t * q.val + i.val) % t = i.val
            rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt])⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| Fin.ext <| by
          dsimp only; have hv' : v.val % t = i.val := congrArg Fin.val hv
          have := Nat.div_add_mod v.val t; omega
        right_inv := fun q ↦ Fin.ext <| by
          dsimp only; rw [Nat.mul_add_div ht, Nat.div_eq_of_lt hi_lt, add_zero] }
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (by simp) |>.trans hbij)).trans
      (Fintype.card_fin m)
  rw [isEquitableMap_iff_card_filter]
  intro i j; rw [hcard i, hcard j]; split_ifs <;> omega

/-- For every `n : ℕ` and `0 < t`, there exists an equitable map `Fin n → Fin t`. -/
theorem exists_isEquitableMap_fin (n : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ f : Fin n → Fin t, f.IsEquitableMap := ⟨_, isEquitableMap_fin_mod n ht⟩

/-- Every finite type `V` admits an equitable map into every nonempty finite type `C`. -/
theorem exists_isEquitableMap [Finite V] [Finite C] [Nonempty C] :
    ∃ f : V → C, f.IsEquitableMap := by
  let eV := Finite.equivFin V; let eC := Finite.equivFin C
  obtain ⟨g, hg⟩ := exists_isEquitableMap_fin (Nat.card V) (Nat.card_pos (α := C))
  exact ⟨eC.symm ∘ g ∘ eV, (isEquitableMap_comp_equiv_iff eV eC.symm).mpr hg⟩

/-- Disjoint-union (`Sigma.map`) assembly of equitable maps whose fiber extended cardinalities all
lie in `{s, s + 1}`. -/
theorem isEquitableMap_sigmaMap {ι : Type*} {V C : ι → Type*} {f : ∀ a : ι, V a → C a}
    {s : ℕ∞} (hf : ∀ (a : ι) (i : C a),
      (f a ⁻¹' {i}).encard = s ∨ (f a ⁻¹' {i}).encard = s + 1) :
    IsEquitableMap (Sigma.map id f) := by
  have hfib : ∀ x : Σ a, C a, (Sigma.map id f ⁻¹' {x}).encard = (f x.1 ⁻¹' {x.2}).encard := by
    rintro ⟨a, i⟩
    rw [← (sigma_mk_injective (i := a)).encard_image]
    congr 1; ext ⟨b, v⟩; constructor
    · intro h; have h' : Sigma.mk b (f b v) = Sigma.mk a i := h; cases h'; exact ⟨v, rfl, rfl⟩
    · rintro ⟨w, hw, hEq⟩; cases hEq; exact congrArg (Sigma.mk a) hw
  rw [isEquitableMap_iff]
  rintro ⟨a, i⟩ ⟨b, j⟩; rw [hfib, hfib]
  have hle : (f a ⁻¹' {i}).encard ≤ s + 1 :=
    (hf a i).elim (fun h ↦ h.le.trans le_self_add) (fun h ↦ h.le)
  have hge : s ≤ (f b ⁻¹' {j}).encard :=
    (hf b j).elim (fun h ↦ h.symm.le) (fun h ↦ le_self_add.trans h.symm.le)
  exact hle.trans (add_le_add_left hge 1)

/-- Finite-fiber (`Set.ncard`) specialization of `Function.isEquitableMap_sigmaMap`. -/
theorem isEquitableMap_sigmaMap_of_ncard {ι : Type*} {V C : ι → Type*} [∀ a, Finite (V a)]
    {f : ∀ a : ι, V a → C a} {s : ℕ}
    (hf : ∀ (a : ι) (i : C a), (f a ⁻¹' {i}).ncard = s ∨ (f a ⁻¹' {i}).ncard = s + 1) :
    IsEquitableMap (Sigma.map id f) := by
  refine isEquitableMap_sigmaMap (s := (s : ℕ∞)) fun a i ↦ ?_
  rw [← (Set.toFinite (f a ⁻¹' {i})).cast_ncard_eq]
  rcases hf a i with h | h <;> simp [h]

/-- `Finset.card` filter specialization of `Function.isEquitableMap_sigmaMap`. -/
theorem isEquitableMap_sigmaMap_of_card_filter {ι : Type*} {V C : ι → Type*}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (C a)] {f : ∀ a : ι, V a → C a} {s : ℕ}
    (hf : ∀ (a : ι) (i : C a), #{v : V a | f a v = i} = s ∨ #{v : V a | f a v = i} = s + 1) :
    IsEquitableMap (Sigma.map id f) := by
  refine isEquitableMap_sigmaMap_of_ncard (s := s) fun a i ↦ ?_
  have hcard : (f a ⁻¹' {i}).ncard = #{v : V a | f a v = i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hcard]; exact hf a i

end EquitableMap

end Function

namespace SimpleGraph

section EquitableChromatic

variable {V W α : Type*}

/-- A proper graph coloring `c` is equitable iff `(c : V → α)` satisfies
`Function.IsEquitableMap`. -/
theorem Coloring.isEquitable_iff_isEquitableMap {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ Function.IsEquitableMap (c : V → α) := Iff.rfl

/-- Characterization of `SimpleGraph.EquitablyColorable` via proper equitable vertex maps. -/
theorem equitablyColorable_iff_exists_isEquitableMap {G : SimpleGraph V} {t : ℕ} :
    G.EquitablyColorable t ↔
      ∃ f : V → Fin t, (∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) ∧ Function.IsEquitableMap f :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun {_ _} hadj ↦ c.valid hadj, Coloring.isEquitable_iff_isEquitableMap.mp hc⟩,
   fun ⟨f, hprop, heq⟩ ↦
    ⟨Coloring.mk f fun {_ _} hadj ↦ hprop hadj, Coloring.isEquitable_iff_isEquitableMap.mpr heq⟩⟩

/-- Injective proper equitable `t'`-coloring existence when `Nat.card V ≤ t'`. -/
theorem exists_injective_equitable_coloring_of_natCard_le [Finite V] (G : SimpleGraph V) {t' : ℕ}
    (ht' : Nat.card V ≤ t') : ∃ c : G.Coloring (Fin t'), Function.Injective c ∧ c.IsEquitable := by
  let emb : V ↪ Fin t' := (Finite.equivFin V).toEmbedding.trans (Fin.castLEEmb ht')
  exact ⟨Coloring.mk emb fun {_ _} hadj hEq ↦ hadj.ne (emb.injective hEq), emb.injective,
    Coloring.isEquitable_iff_isEquitableMap.mpr emb.injective.isEquitableMap⟩

/-- `G` is properly equitably `t'`-colorable for every `t' ≥ Nat.card V`. -/
theorem equitablyColorable_of_natCard_le [Finite V] {G : SimpleGraph V} {t' : ℕ}
    (ht' : Nat.card V ≤ t') : G.EquitablyColorable t' :=
  let ⟨c, _, hc⟩ := G.exists_injective_equitable_coloring_of_natCard_le ht'; ⟨c, hc⟩

/-- Nonemptiness of the defining set of `SimpleGraph.equitableChromaticThreshold`. -/
theorem nonempty_equitableChromaticThreshold_set (G : SimpleGraph V) [Finite V] :
    {t : ℕ | ∀ t' ≥ t, G.EquitablyColorable t'}.Nonempty :=
  ⟨Nat.card V, fun _ ht' ↦ equitablyColorable_of_natCard_le ht'⟩

/-- The *equitable chromatic threshold* $\chi^\equiv(G)$ of a finite simple graph `G`. -/
noncomputable def equitableChromaticThreshold (G : SimpleGraph V) [Finite V] : ℕ :=
  @Nat.find _ (Classical.decPred _) G.nonempty_equitableChromaticThreshold_set

/-- Characterization of `SimpleGraph.equitableChromaticThreshold` via `sInf`. -/
theorem equitableChromaticThreshold_def (G : SimpleGraph V) [Finite V] :
    G.equitableChromaticThreshold = sInf {t : ℕ | ∀ t' ≥ t, G.EquitablyColorable t'} :=
  (Nat.sInf_def G.nonempty_equitableChromaticThreshold_set).symm

/-- Order characterization of `SimpleGraph.equitableChromaticThreshold`. -/
@[simp] theorem equitableChromaticThreshold_le_iff {G : SimpleGraph V} [Finite V] {t : ℕ} :
    G.equitableChromaticThreshold ≤ t ↔ ∀ t' ≥ t, G.EquitablyColorable t' := by
  rw [equitableChromaticThreshold_def]
  exact ⟨fun hle t' ht' ↦
    (Nat.sInf_mem G.nonempty_equitableChromaticThreshold_set) t' (hle.trans ht'),
    fun h ↦ Nat.sInf_le h⟩

/-- `G` is properly equitably `t`-colorable whenever `G.equitableChromaticThreshold ≤ t`. -/
theorem equitablyColorable_of_equitableChromaticThreshold_le {G : SimpleGraph V} [Finite V]
    {t : ℕ} (ht : G.equitableChromaticThreshold ≤ t) : G.EquitablyColorable t :=
  equitableChromaticThreshold_le_iff.mp ht t le_rfl

/-- `G` is properly equitably colorable with `G.equitableChromaticThreshold` colors. -/
theorem equitablyColorable_equitableChromaticThreshold (G : SimpleGraph V) [Finite V] :
    G.EquitablyColorable G.equitableChromaticThreshold :=
  equitablyColorable_of_equitableChromaticThreshold_le le_rfl

/-- Contrapositive lower-bound criterion for `SimpleGraph.equitableChromaticThreshold`. -/
theorem lt_equitableChromaticThreshold_of_not_equitablyColorable {G : SimpleGraph V} [Finite V]
    {t : ℕ} (h : ¬ G.EquitablyColorable t) : t + 1 ≤ G.equitableChromaticThreshold := by
  by_contra! hlt
  exact h (equitablyColorable_of_equitableChromaticThreshold_le (Nat.le_of_lt_succ hlt))

/-- Meyer's equitable chromatic number never exceeds the equitable chromatic threshold. -/
theorem equitableChromaticNumber_le_equitableChromaticThreshold (G : SimpleGraph V) [Finite V] :
    G.equitableChromaticNumber ≤ G.equitableChromaticThreshold :=
  G.equitablyColorable_equitableChromaticThreshold.equitableChromaticNumber_le

/-- Upper bound `G.equitableChromaticThreshold ≤ Nat.card V`. -/
theorem equitableChromaticThreshold_le_natCard (G : SimpleGraph V) [Finite V] :
    G.equitableChromaticThreshold ≤ Nat.card V :=
  equitableChromaticThreshold_le_iff.mpr fun _ ht' ↦ equitablyColorable_of_natCard_le ht'

/-- Upper bound `G.equitableChromaticThreshold ≤ Fintype.card V`. -/
theorem equitableChromaticThreshold_le_card (G : SimpleGraph V) [Fintype V] :
    G.equitableChromaticThreshold ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.equitableChromaticThreshold_le_natCard

/-- `G.equitableChromaticThreshold = 0` holds if and only if `V` is empty. -/
@[simp]
theorem equitableChromaticThreshold_eq_zero_iff {G : SimpleGraph V} [Finite V] :
    G.equitableChromaticThreshold = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ equitablyColorable_zero_iff.mp
    (h ▸ G.equitablyColorable_equitableChromaticThreshold), fun _ ↦ Nat.eq_zero_of_le_zero ?_⟩
  exact equitableChromaticThreshold_le_iff.mpr fun _ _ ↦ equitablyColorable_of_natCard_le (by simp)

/-- Positivity `1 ≤ G.equitableChromaticThreshold` on nonempty finite `V`. -/
theorem one_le_equitableChromaticThreshold (G : SimpleGraph V) [Finite V] [Nonempty V] :
    1 ≤ G.equitableChromaticThreshold :=
  Nat.pos_iff_ne_zero.mpr fun h ↦ not_isEmpty_of_nonempty V
    (equitableChromaticThreshold_eq_zero_iff.mp h)

/-- Spanning-subgraph monotonicity of `SimpleGraph.equitableChromaticThreshold`. -/
theorem equitableChromaticThreshold_mono {G₁ G₂ : SimpleGraph V} [Finite V] (h : G₁ ≤ G₂) :
    G₁.equitableChromaticThreshold ≤ G₂.equitableChromaticThreshold :=
  equitableChromaticThreshold_le_iff.mpr fun t' ht' ↦
    (equitableChromaticThreshold_le_iff.mp le_rfl t' ht').mono h

/-- Graph isomorphism invariance of `SimpleGraph.equitableChromaticThreshold`. -/
theorem Iso.equitableChromaticThreshold_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Finite V] [Finite W] (e : G₁ ≃g G₂) :
    G₁.equitableChromaticThreshold = G₂.equitableChromaticThreshold :=
  le_antisymm
    (equitableChromaticThreshold_le_iff.mpr fun t' ht' ↦
      e.equitablyColorable_iff.mpr (equitableChromaticThreshold_le_iff.mp le_rfl t' ht'))
    (equitableChromaticThreshold_le_iff.mpr fun t' ht' ↦
      e.equitablyColorable_iff.mp (equitableChromaticThreshold_le_iff.mp le_rfl t' ht'))

end EquitableChromatic

section StrictSeparation

/-- For every `m : ℕ`, `completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) has equitable
chromatic number `2`. -/
theorem equitableChromaticNumber_completeEquipartiteGraph_two_odd (m : ℕ) :
    (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticNumber = 2 := by
  let H := completeEquipartiteGraph 2 (2 * m + 1)
  refine le_antisymm ?_ ?_
  · refine (equitablyColorable_iff_exists_isEquitableMap.mpr
      ⟨Prod.fst, fun _ _ hadj ↦ completeEquipartiteGraph_adj.mp hadj,
        ?_⟩).equitableChromaticNumber_le
    rw [Function.isEquitableMap_iff_card_filter]
    have hcard : ∀ i : Fin 2, #{v : Fin 2 × Fin (2 * m + 1) | v.1 = i} = 2 * m + 1 := fun i ↦ by
      have heq : ({v : Fin 2 × Fin (2 * m + 1) | v.1 = i} : Finset _) = {i} ×ˢ Finset.univ := by
        ext ⟨p, x⟩; simp [eq_comm]
      rw [heq, Finset.card_product]; simp
    intro i j; rw [hcard i, hcard j]; omega
  · have hadj : H.Adj ((0 : Fin 2), ⟨0, by omega⟩) ((1 : Fin 2), ⟨0, by omega⟩) :=
      completeEquipartiteGraph_adj.mpr (by intro h; exact Fin.zero_ne_one h)
    exact (two_le_chromaticNumber_of_adj hadj).trans H.chromaticNumber_le_equitableChromaticNumber

/-- Parity obstruction: `completeEquipartiteGraph 2 (2 * m + 1)` ($K_{2m+1, 2m+1}$) admits no
proper equitable `(2 * m + 1)`-coloring. -/
theorem not_equitablyColorable_completeEquipartiteGraph_two_odd (m : ℕ) :
    ¬ (completeEquipartiteGraph 2 (2 * m + 1)).EquitablyColorable (2 * m + 1) := by
  rintro ⟨c, hc⟩
  let n := 2 * m + 1
  have hdvd : Fintype.card (Fin n) ∣ Fintype.card (Fin 2 × Fin n) := ⟨2, by simp [mul_comm]⟩
  have hfib : ∀ i : Fin n, #{v : Fin 2 × Fin n | c v = i} = 2 := fun i ↦ by
    have h := Coloring.card_filter_eq_div_of_isEquitable_of_dvd (c := c) hc hdvd i
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_div_cancel _ (by omega : 0 < n)] at h
  let L : Finset (Fin n) := Finset.univ.image fun x : Fin n ↦ c (0, x)
  have hpart : L.biUnion (fun i ↦ ({v : Fin 2 × Fin n | c v = i} : Finset _)) =
      ({(0 : Fin 2)} : Finset (Fin 2)) ×ˢ Finset.univ := by
    ext ⟨p, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_product, Finset.mem_singleton, L, Finset.mem_image]
    refine ⟨fun ⟨i, ⟨x, hx⟩, hpy⟩ ↦ ?_, fun hp ↦ ⟨c (0, y), ⟨y, rfl⟩, hp ▸ rfl⟩⟩
    by_contra hp0
    exact c.valid (completeEquipartiteGraph_adj.mpr (Ne.symm hp0)) (hx.trans hpy.symm)
  have hdisj : (L : Set (Fin n)).PairwiseDisjoint
      (fun i ↦ ({v : Fin 2 × Fin n | c v = i} : Finset _)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun i _ ↦ hfib i), Finset.sum_const,
    smul_eq_mul, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    at hcard
  omega

/-- Exact equitable chromatic threshold of `completeEquipartiteGraph 2 (2 * m + 1)`
($K_{2m+1, 2m+1}$): for every `m : ℕ`, its equitable chromatic threshold equals `2 * m + 2`. -/
theorem equitableChromaticThreshold_completeEquipartiteGraph_two_odd (m : ℕ) :
    (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticThreshold = 2 * m + 2 := by
  set n := 2 * m + 1
  refine le_antisymm ?_
    (lt_equitableChromaticThreshold_of_not_equitablyColorable
      (not_equitablyColorable_completeEquipartiteGraph_two_odd m))
  rw [equitableChromaticThreshold_le_iff]
  intro t' ht'
  by_cases hbig : 2 * n ≤ t'
  · exact equitablyColorable_of_natCard_le (by simpa [n] using hbig)
  · set a := t' / 2; set b := t' - a
    have hab : a + b = t' := by omega
    have hdiv_a : n / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdiv_b : n / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    let C : Fin 2 → Type := fun p ↦ if p = 0 then Fin a else Fin b
    obtain ⟨f₀, hf₀⟩ := Function.exists_isEquitableMap_fin n (by omega : 0 < a)
    obtain ⟨f₁, hf₁⟩ := Function.exists_isEquitableMap_fin n (by omega : 0 < b)
    let fam : ∀ p : Fin 2, Fin n → C p := fun p ↦ match p with | 0 => f₀ | 1 => f₁
    have hfam_eq : Function.IsEquitableMap (Sigma.map id fam) := by
      refine Function.isEquitableMap_sigmaMap_of_ncard (s := 1) fun p ↦ ?_
      fin_cases p
      · intro (i : Fin a)
        have hnc : (f₀ ⁻¹' {i}).ncard = #{v : Fin n | f₀ v = i} := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
        change (f₀ ⁻¹' {i}).ncard = 1 ∨ (f₀ ⁻¹' {i}).ncard = 1 + 1
        rw [hnc]
        simpa [hdiv_a] using Function.card_filter_eq_or_eq_add_one_of_isEquitableMap hf₀ i
      · intro (i : Fin b)
        have hnc : (f₁ ⁻¹' {i}).ncard = #{v : Fin n | f₁ v = i} := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
        change (f₁ ⁻¹' {i}).ncard = 1 ∨ (f₁ ⁻¹' {i}).ncard = 1 + 1
        rw [hnc]
        simpa [hdiv_b] using Function.card_filter_eq_or_eq_add_one_of_isEquitableMap hf₁ i
    let eV : Fin 2 × Fin n ≃ Σ _ : Fin 2, Fin n := (Equiv.sigmaEquivProd (Fin 2) (Fin n)).symm
    let eSum : (Σ p : Fin 2, C p) ≃ Fin a ⊕ Fin b :=
      { toFun := fun ⟨p, i⟩ ↦ match p, i with | 0, x => Sum.inl x | 1, y => Sum.inr y
        invFun := fun s ↦ match s with | Sum.inl x => ⟨0, x⟩ | Sum.inr y => ⟨1, y⟩
        left_inv := by rintro ⟨p, i⟩; fin_cases p <;> rfl
        right_inv := by rintro (x | y) <;> rfl }
    let eC : (Σ p : Fin 2, C p) ≃ Fin t' := eSum.trans (finSumFinEquiv.trans (finCongr hab))
    rw [equitablyColorable_iff_exists_isEquitableMap]
    refine ⟨eC ∘ Sigma.map id fam ∘ eV, fun u v hadj heq ↦
      (completeEquipartiteGraph_adj.mp hadj) (congrArg Sigma.fst (eC.injective heq)),
      (Function.isEquitableMap_comp_equiv_iff eV eC).mpr hfam_eq⟩

/-- **Fan–Kierstead–Liu–Molla–Wu–Zhang strict separation**: for every `1 ≤ m`,
`completeEquipartiteGraph 2 (2 * m + 1)` satisfies
`equitableChromaticNumber < equitableChromaticThreshold` (`2 < 2 * m + 2`). -/
theorem equitableChromaticNumber_lt_threshold_completeEquipartiteGraph_two_odd
    {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticNumber <
      (completeEquipartiteGraph 2 (2 * m + 1)).equitableChromaticThreshold := by
  rw [equitableChromaticNumber_completeEquipartiteGraph_two_odd,
    equitableChromaticThreshold_completeEquipartiteGraph_two_odd]
  exact_mod_cast (by omega : 2 < 2 * m + 2)

end StrictSeparation

end SimpleGraph
