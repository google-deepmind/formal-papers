module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebFactor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Grid Discretization and Dyadic Approximation on Hypergraphon Cubes

This module introduces the basic combinatorial and measure-theoretic discretization primitives for
the Austin–Tao template-repair step on `[0, 1]^{LowerFaces r r}`:

1. **Induced embeddings and repair templates**: `induceEmb`, `Template`, `ConformsTo`, and
   `IsPSafe`, encoding finite hypergraph repair rules on lower-face color patterns.
2. **Grid discretization and kernel classification**: `gridCell`, `gridMap`, `IsFaceInj`, and
   `kernelClass`, together with measure-theoretic pushforward and collision-probability bounds
   (`lowerMeasure_eq_volume_restrict`, `map_pi_comp_injective`, `lowerMeasure_not_isFaceInj_le`).
3. **Dyadic approximation (`exists_grid_approx`)**: any measurable `Fin 3`-valued function on
   `[0, 1]^{LowerFaces r r}` can be approximated in `lowerMeasure r r` arbitrarily closely by a
   finite grid template `g₀ : Template r k` with `k` arbitrarily large.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section GridApprox

/-! ### Induced embeddings, templates, grid discretization, and kernel classes -/

/-- Induced `r`-uniform subhypergraph pulled back along an injective map `f : Fin m ↪ Fin n`.
An `r`-subset `e ⊆ Fin m` is an edge iff `e.map f ∈ H.edges`. -/
def induceEmb {r m n : ℕ} (H : UniformHypergraph r (Fin n)) (f : Fin m ↪ Fin n) :
    UniformHypergraph r (Fin m) where
  edges := ((Finset.univ : Finset (Fin m)).powersetCard r).filter fun e ↦ e.map f ∈ H.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

@[simp] lemma mem_induceEmb_edges {r m n : ℕ} {H : UniformHypergraph r (Fin n)}
    {f : Fin m ↪ Fin n} {e : Finset (Fin m)} :
    e ∈ (induceEmb H f).edges ↔ e.map f ∈ H.edges := by
  change e ∈ (((Finset.univ : Finset (Fin m)).powersetCard r).filter
    fun e ↦ e.map f ∈ H.edges) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ e, ?_⟩, h⟩⟩
  have hc := H.edge_card _ h
  rwa [Finset.card_map] at hc

/-- A discretized `k`-grid `r`-uniform repair template assigning `{0, 1, 2}` (forbidden edge,
mandatory edge, keep original edge) to every lower-face color pattern `LowerFaces r r → Fin k`. -/
abbrev Template (r k : ℕ) : Type := (LowerFaces r r → Fin k) → Fin 3

/-- A hypergraph `H` on `Fin m` conforms to template `T : Template r k` under coloring
`c : LowerFaces m r → Fin k` if every `r`-subset `e` with template value `0` is a non-edge and
every `r`-subset with template value `1` is an edge. -/
def ConformsTo {r m k : ℕ} (T : Template r k) (c : LowerFaces m r → Fin k)
    (H : UniformHypergraph r (Fin m)) : Prop :=
  ∀ (e : Finset (Fin m)) (he : #e = r),
    (T (restrictLower e he c) = 0 → e ∉ H.edges) ∧
    (T (restrictLower e he c) = 1 → e ∈ H.edges)

@[simp] lemma conformsTo_iff {r m k : ℕ} {T : Template r k} {c : LowerFaces m r → Fin k}
    {H : UniformHypergraph r (Fin m)} :
    ConformsTo T c H ↔
      ∀ (e : Finset (Fin m)) (he : #e = r),
        (T (restrictLower e he c) = 0 → e ∉ H.edges) ∧
        (T (restrictLower e he c) = 1 → e ∈ H.edges) := by rfl

/-- A template `T : Template r k` is `P`-safe if every finite hypergraph conforming to `T` under
any lower-face `k`-coloring belongs to `P`. -/
def IsPSafe {r k : ℕ} (P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop)
    (T : Template r k) : Prop :=
  ∀ (m : ℕ) (c : LowerFaces m r → Fin k) (H : UniformHypergraph r (Fin m)),
    ConformsTo T c H → P m H

@[simp] lemma isPSafe_iff {r k : ℕ} {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    {T : Template r k} :
    IsPSafe P T ↔
      ∀ (m : ℕ) (c : LowerFaces m r → Fin k) (H : UniformHypergraph r (Fin m)),
        ConformsTo T c H → P m H := by rfl

/-- Uniform `k`-bin discretization of `[0, 1]` into `Fin k`. -/
noncomputable def gridCell (k : ℕ) (hk : 0 < k) (t : ℝ) : Fin k :=
  ⟨min (k - 1) ⌊max 0 t * (k : ℝ)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)⟩

@[simp] lemma gridCell_val (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (gridCell k hk t).val = min (k - 1) ⌊max 0 t * (k : ℝ)⌋₊ := by rfl

lemma measurable_gridCell (k : ℕ) (hk : 0 < k) : Measurable (gridCell k hk) := by
  have hfl : Measurable (fun t : ℝ ↦ ⌊max 0 t * (k : ℝ)⌋₊) :=
    Nat.measurable_floor.comp ((measurable_const.max measurable_id).mul measurable_const)
  have hval : Measurable (fun t : ℝ ↦ min (k - 1) ⌊max 0 t * (k : ℝ)⌋₊) :=
    measurable_const.min hfl
  intro s _
  have hpre : gridCell k hk ⁻¹' s = ⋃ a ∈ s, gridCell k hk ⁻¹' {a} := by
    ext t; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ ?_
  have ha : gridCell k hk ⁻¹' {a} =
      (fun t : ℝ ↦ min (k - 1) ⌊max 0 t * (k : ℝ)⌋₊) ⁻¹' {a.val} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, gridCell_val]
  rw [ha]
  exact hval (measurableSet_singleton a.val)

/-- Coordinatewise `k`-grid discretization on `LowerFaces m r → ℝ`. -/
noncomputable def gridMap {m r k : ℕ} (hk : 0 < k) (u : LowerFaces m r → ℝ) :
    LowerFaces m r → Fin k :=
  fun S ↦ gridCell k hk (u S)

@[simp] lemma gridMap_apply {m r k : ℕ} (hk : 0 < k) (u : LowerFaces m r → ℝ)
    (S : LowerFaces m r) : gridMap hk u S = gridCell k hk (u S) := by rfl

lemma measurable_gridMap {m r k : ℕ} (hk : 0 < k) :
    Measurable (gridMap (m := m) (r := r) hk) :=
  measurable_pi_iff.mpr fun S ↦ (measurable_gridCell k hk).comp (measurable_pi_apply S)

/-- A lower-face color pattern `p : LowerFaces r r → Fin k` is arity-wise injective if distinct
faces of the same cardinality receive distinct colors. -/
def IsFaceInj {r k : ℕ} (p : LowerFaces r r → Fin k) : Prop :=
  ∀ S T : LowerFaces r r, #S.val = #T.val → p S = p T → S = T

@[simp] lemma isFaceInj_iff {r k : ℕ} {p : LowerFaces r r → Fin k} :
    IsFaceInj p ↔ ∀ S T : LowerFaces r r, #S.val = #T.val → p S = p T → S = T := by rfl

lemma isFaceInj_reindexLower {r k : ℕ} (π : Equiv.Perm (Fin r)) {p : LowerFaces r r → Fin k}
    (hp : IsFaceInj p) : IsFaceInj (reindexLower π p) := by
  intro S T hcard heq
  rw [reindexLower_apply, reindexLower_apply] at heq
  have hcard' : #(S.val.image π) = #(T.val.image π) := by
    rw [Finset.card_image_of_injective _ π.injective,
      Finset.card_image_of_injective _ π.injective]
    exact hcard
  have himg := hp
    ⟨S.val.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact S.property⟩
    ⟨T.val.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact T.property⟩ hcard'
        heq
  have h1 : S.val.image π = T.val.image π := congrArg Subtype.val himg
  refine Subtype.ext (Finset.ext fun a ↦ ?_)
  have hmem : π a ∈ S.val.image π ↔ π a ∈ T.val.image π := by rw [h1]
  simpa only [Finset.mem_image, π.injective.eq_iff, exists_eq_right] using hmem

/-- Ternary classification of a `[0, 1]`-valued kernel `W`: `0` when `W u = 0`, `1` when `W u = 1`,
and `2` when `0 < W u < 1`. -/
noncomputable def kernelClass {r : ℕ} (W : (LowerFaces r r → ℝ) → ℝ)
    (u : LowerFaces r r → ℝ) : Fin 3 :=
  if W u = 0 then 0 else if W u = 1 then 1 else 2

@[simp] lemma kernelClass_eq_zero_iff {r : ℕ} {W : (LowerFaces r r → ℝ) → ℝ}
    {u : LowerFaces r r → ℝ} : kernelClass W u = 0 ↔ W u = 0 := by
  dsimp only [kernelClass]
  split_ifs with h0 h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h0⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h0⟩

@[simp] lemma kernelClass_eq_one_iff {r : ℕ} {W : (LowerFaces r r → ℝ) → ℝ}
    {u : LowerFaces r r → ℝ} : kernelClass W u = 1 ↔ W u = 1 := by
  dsimp only [kernelClass]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by exfalso; linarith⟩
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

lemma measurable_kernelClass {r : ℕ} {W : (LowerFaces r r → ℝ) → ℝ} (hW : Measurable W) :
    Measurable (kernelClass W) := by
  refine Measurable.ite (hW (measurableSet_singleton 0)) measurable_const ?_
  exact Measurable.ite (hW (measurableSet_singleton 1)) measurable_const measurable_const

lemma kernelClass_reindexLower {r : ℕ} {W : (LowerFaces r r → ℝ) → ℝ}
    (hW_sym : ∀ (π : Equiv.Perm (Fin r)) u, W (reindexLower π u) = W u)
    (π : Equiv.Perm (Fin r)) (u : LowerFaces r r → ℝ) :
    kernelClass W (reindexLower π u) = kernelClass W u := by
  simp only [kernelClass, hW_sym]

/-! ### Measure-theoretic and grid helpers -/

lemma lowerMeasure_eq_volume_restrict (m r : ℕ) :
    lowerMeasure m r =
      volume.restrict (Set.univ.pi fun _ : LowerFaces m r ↦ Set.Icc (0 : ℝ) 1) := by
  have hvol : (volume : Measure (LowerFaces m r → ℝ)) =
      Measure.pi (fun _ : LowerFaces m r ↦ (volume : Measure ℝ)) := rfl
  rw [hvol, Measure.restrict_pi_pi]
  exact (Measure.pi_eq fun s _ ↦ lowerMeasure_pi m r s).symm

lemma isProbabilityMeasure_lowerMeasure (m r : ℕ) :
    IsProbabilityMeasure (lowerMeasure m r) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set (LowerFaces m r → ℝ)) =
      Set.univ.pi (fun _ : LowerFaces m r ↦ (Set.univ : Set ℝ)) by ext; simp, lowerMeasure_pi]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

lemma gridCell_eq_of_mem_Ioo {k : ℕ} (hk : 0 < k) {a : Fin k} {t : ℝ}
    (ht : t ∈ Set.Ioo ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k)) :
    gridCell k hk t = a := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) ht.1.le
  have h1 : (a : ℝ) < t * (k : ℝ) := (div_lt_iff₀ hkpos).mp ht.1
  have h2 : t * (k : ℝ) < ((a : ℕ) + 1 : ℝ) := (lt_div_iff₀ hkpos).mp ht.2
  have hfl : ⌊max 0 t * (k : ℝ)⌋₊ = a.val := by
    rw [max_eq_right ht0]
    exact (Nat.floor_eq_iff (mul_nonneg ht0 hkpos.le)).mpr ⟨h1.le, by exact_mod_cast h2⟩
  exact Fin.ext (by simp only [gridCell_val, hfl]; omega)

lemma mem_Icc_of_gridCell_eq {k : ℕ} (hk : 0 < k) {a : Fin k} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (heq : gridCell k hk t = a) :
    t ∈ Set.Icc ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hval : min (k - 1) ⌊t * (k : ℝ)⌋₊ = a.val := by
    have := congrArg Fin.val heq
    simpa only [gridCell_val, max_eq_right ht0] using this
  constructor
  · rw [div_le_iff₀ hkpos]
    have hle : a.val ≤ ⌊t * (k : ℝ)⌋₊ := by omega
    exact (Nat.le_floor_iff (mul_nonneg ht0 hkpos.le)).mp hle
  · rw [le_div_iff₀ hkpos]
    by_cases hlast : a.val + 1 = k
    · have : ((a : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hlast
      rw [this]; nlinarith
    · have halt : a.val < k - 1 := by omega
      have hfl : ⌊t * (k : ℝ)⌋₊ = a.val := by omega
      have hlt : t * (k : ℝ) < (a.val : ℝ) + 1 := by
        have h := (Nat.floor_lt (mul_nonneg ht0 hkpos.le)).mp
          (by omega : ⌊t * (k : ℝ)⌋₊ < a.val + 1)
        exact_mod_cast h
      linarith

lemma volume_restrict_gridCell_preimage {k : ℕ} (hk : 0 < k) (a : Fin k) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (gridCell k hk ⁻¹' {a}) =
      ENNReal.ofReal (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hIoo_sub : Set.Ioo ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k) ⊆
      gridCell k hk ⁻¹' {a} ∩ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    refine ⟨gridCell_eq_of_mem_Ioo hk ht, ?_, ?_⟩
    · exact le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) ht.1.le
    · have hle : ((a : ℕ) + 1 : ℝ) / k ≤ 1 := by
        rw [div_le_one hkpos]; exact_mod_cast Nat.succ_le_of_lt a.isLt
      exact ht.2.le.trans hle
  have hsub_Icc : gridCell k hk ⁻¹' {a} ∩ Set.Icc (0 : ℝ) 1 ⊆
      Set.Icc ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k) := fun t ⟨h1, h2⟩ ↦
    mem_Icc_of_gridCell_eq hk h2.1 h2.2 h1
  have hdiff : (((a : ℕ) + 1 : ℝ) / k) - ((a : ℝ) / k) = 1 / (k : ℝ) := by
    rw [← sub_div]; ring
  rw [Measure.restrict_apply ((measurable_gridCell k hk) (measurableSet_singleton a))]
  refine le_antisymm ?_ ?_
  · calc volume (gridCell k hk ⁻¹' {a} ∩ Set.Icc (0 : ℝ) 1)
        ≤ volume (Set.Icc ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k)) := measure_mono hsub_Icc
      _ = ENNReal.ofReal (1 / (k : ℝ)) := by rw [Real.volume_Icc, hdiff]
  · calc ENNReal.ofReal (1 / (k : ℝ))
        = volume (Set.Ioo ((a : ℝ) / k) (((a : ℕ) + 1 : ℝ) / k)) := by
          rw [Real.volume_Ioo, hdiff]
      _ ≤ volume (gridCell k hk ⁻¹' {a} ∩ Set.Icc (0 : ℝ) 1) := measure_mono hIoo_sub

private lemma gridCell_div_pow_two {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (t : ℝ) :
    (gridCell (2 ^ d₁) (pow_pos zero_lt_two d₁) t).val =
      (gridCell (2 ^ d₂) (pow_pos zero_lt_two d₂) t).val / 2 ^ (d₂ - d₁) := by
  let k₁ := 2 ^ d₁
  let k₂ := 2 ^ d₂
  let m := 2 ^ (d₂ - d₁)
  have hm : 0 < m := pow_pos zero_lt_two _
  have hk₁ : 0 < k₁ := pow_pos zero_lt_two _
  have hprod : k₁ * m = k₂ := by
    dsimp only [k₁, k₂, m]; rw [← pow_add, Nat.add_sub_of_le hd]
  simp only [gridCell_val]
  by_cases ht : max 0 t < 1
  · have hlt₂ : ⌊max 0 t * (k₂ : ℝ)⌋₊ < k₂ := by
      refine (Nat.floor_lt (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (pow_pos zero_lt_two d₂)
      nlinarith
    have hlt₁ : ⌊max 0 t * (k₁ : ℝ)⌋₊ < k₁ := by
      refine (Nat.floor_lt (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
      nlinarith
    have hmin₁ :
        min (k₁ - 1) ⌊max 0 t * (k₁ : ℝ)⌋₊ = ⌊max 0 t * (k₁ : ℝ)⌋₊ := by omega
    have hmin₂ :
        min (k₂ - 1) ⌊max 0 t * (k₂ : ℝ)⌋₊ = ⌊max 0 t * (k₂ : ℝ)⌋₊ := by omega
    rw [hmin₁, hmin₂]
    symm
    refine Nat.div_eq_of_lt_le ?_ ?_
    · have hle : (⌊max 0 t * (k₁ : ℝ)⌋₊ : ℝ) ≤ max 0 t * (k₁ : ℝ) :=
        Nat.floor_le (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))
      refine (Nat.le_floor_iff (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hcast : (k₂ : ℝ) = (k₁ : ℝ) * (m : ℝ) := by exact_mod_cast hprod.symm
      rw [hcast, Nat.cast_mul]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · refine (Nat.floor_lt (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hlt : max 0 t * (k₁ : ℝ) < (⌊max 0 t * (k₁ : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hcast : (k₂ : ℝ) = (k₁ : ℝ) * (m : ℝ) := by exact_mod_cast hprod.symm
      rw [hcast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      nlinarith
  · push Not at ht
    have hge₁ : k₁ ≤ ⌊max 0 t * (k₁ : ℝ)⌋₊ := by
      refine (Nat.le_floor_iff (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hk₁0 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
      nlinarith
    have hge₂ : k₂ ≤ ⌊max 0 t * (k₂ : ℝ)⌋₊ := by
      refine (Nat.le_floor_iff (mul_nonneg (le_max_left 0 t) (Nat.cast_nonneg _))).mpr ?_
      have hk₂0 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
      nlinarith
    have hmin₁ : min (k₁ - 1) ⌊max 0 t * (k₁ : ℝ)⌋₊ = k₁ - 1 := by omega
    have hmin₂ : min (k₂ - 1) ⌊max 0 t * (k₂ : ℝ)⌋₊ = k₂ - 1 := by omega
    rw [hmin₁, hmin₂]
    symm
    have hadd : (k₁ - 1 + 1) * m = k₂ := by rw [Nat.sub_add_cancel hk₁, hprod]
    have hlo : (k₁ - 1) * m + m = k₂ := by
      rw [← hadd, Nat.add_mul, one_mul]
    change (k₂ - 1) / m = k₁ - 1
    refine Nat.div_eq_of_lt_le ?_ ?_
    · omega
    · omega

private lemma gridMap_refine_preimage {r d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (S : Set (LowerFaces r r → Fin (2 ^ d₁))) :
    ∃ S' : Set (LowerFaces r r → Fin (2 ^ d₂)),
      gridMap (m := r) (r := r) (pow_pos zero_lt_two d₁) ⁻¹' S =
        gridMap (m := r) (r := r) (pow_pos zero_lt_two d₂) ⁻¹' S' := by
  let proj : (LowerFaces r r → Fin (2 ^ d₂)) → (LowerFaces r r → Fin (2 ^ d₁)) :=
    fun p F ↦ ⟨(p F).val / 2 ^ (d₂ - d₁), by
      have hprod : 2 ^ (d₂ - d₁) * 2 ^ d₁ = 2 ^ d₂ := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      exact Nat.div_lt_of_lt_mul (hprod.symm ▸ (p F).isLt)⟩
  refine ⟨proj ⁻¹' S, ?_⟩
  ext u
  simp only [Set.mem_preimage]
  have hproj : proj (gridMap (pow_pos zero_lt_two d₂) u) =
      gridMap (pow_pos zero_lt_two d₁) u := by
    funext F
    exact Fin.ext (gridCell_div_pow_two hd (u F)).symm
  rw [hproj]

lemma measure_pi_smul {ι : Type*} [Fintype ι] (c : ENNReal) (hc : c ≠ ⊤)
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i ↦ c • ν i) = c ^ Fintype.card ι • Measure.pi ν := by
  let _ : ∀ i, IsFiniteMeasure (c • ν i) := fun i ↦
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top (ν i) _)⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma map_pi_comp_injective {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (ι : D₁ → D₂) (hι : Function.Injective ι)
    (ν : D₂ → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    Measure.map (fun z : D₂ → ℝ ↦ fun S : D₁ ↦ z (ι S)) (Measure.pi ν) =
      Measure.pi (fun S ↦ ν (ι S)) := by
  classical
  have hmeas : Measurable (fun z : D₂ → ℝ ↦ fun S : D₁ ↦ z (ι S)) :=
    measurable_pi_iff.mpr fun S ↦ measurable_pi_apply (ι S)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let t : D₂ → Set ℝ := fun d ↦
    if h : ∃ S : D₁, ι S = d then s h.choose else Set.univ
  have hpre : (fun z : D₂ → ℝ ↦ fun S : D₁ ↦ z (ι S)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro hz d
      split_ifs with h
      · have hEq : ι h.choose = d := h.choose_spec
        have hmem := hz h.choose
        rwa [hEq] at hmem
      · trivial
    · intro hz S
      have h : ∃ S' : D₁, ι S' = ι S := ⟨S, rfl⟩
      have hEq : h.choose = S := hι h.choose_spec
      have hzS := hz (ι S)
      simp only [h, ↓reduceDIte, hEq] at hzS
      exact hzS
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι))]
  · rw [Finset.prod_image (fun a _ b _ hab ↦ hι hab)]
    refine Finset.prod_congr rfl fun S _ ↦ ?_
    have h : ∃ S' : D₁, ι S' = ι S := ⟨S, rfl⟩
    have hEq : h.choose = S := hι h.choose_spec
    simp only [t, h, ↓reduceDIte, hEq]
  · intro d _ hd_not
    have hno : ¬ ∃ S : D₁, ι S = d := fun ⟨S, hS⟩ ↦
      hd_not (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, hS⟩)
    simp only [t, hno, ↓reduceDIte, measure_univ]

lemma lowerMeasure_not_isFaceInj_le {r k : ℕ} (hk : 0 < k) :
    lowerMeasure r r {u | ¬ IsFaceInj (gridMap hk u)} ≤
      ENNReal.ofReal ((Fintype.card (LowerFaces r r) : ℝ) ^ 2 / (k : ℝ)) := by
  classical
  have hsub : {u : LowerFaces r r → ℝ | ¬ IsFaceInj (gridMap hk u)} ⊆
      ⋃ S : LowerFaces r r, ⋃ T : LowerFaces r r,
        if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅ := by
    intro u hu
    simp only [Set.mem_ofPred_eq, isFaceInj_iff, not_forall] at hu
    rcases hu with ⟨S, T, _, hEq, hne⟩
    refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨T, ?_⟩⟩
    rw [ite_eq_left hne]
    exact hEq
  have hpair : ∀ S T : LowerFaces r r, S ≠ T →
      lowerMeasure r r {u | gridCell k hk (u S) = gridCell k hk (u T)} ≤
        ENNReal.ofReal (1 / (k : ℝ)) := by
    intro S T hne
    have hunion : {u : LowerFaces r r → ℝ | gridCell k hk (u S) = gridCell k hk (u T)} =
        ⋃ a : Fin k, Set.univ.pi fun R ↦
          if R = S ∨ R = T then gridCell k hk ⁻¹' {a} else Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi]
      constructor
      · intro h
        refine ⟨gridCell k hk (u S), fun R ↦ ?_⟩
        split_ifs with hR
        · rcases hR with rfl | rfl
          · rfl
          · exact h.symm
        · trivial
      · rintro ⟨a, ha⟩
        have hS := ha S
        simp only [true_or, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hS
        have hT := ha T
        simp only [or_true, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hT
        exact hS.trans hT.symm
    rw [hunion]
    calc lowerMeasure r r (⋃ a : Fin k, Set.univ.pi fun R ↦
            if R = S ∨ R = T then gridCell k hk ⁻¹' {a} else Set.univ)
        ≤ ∑' a : Fin k, lowerMeasure r r (Set.univ.pi fun R ↦
            if R = S ∨ R = T then gridCell k hk ⁻¹' {a} else Set.univ) :=
          measure_iUnion_le _
      _ = ∑ a : Fin k, ∏ R : LowerFaces r r,
            volume.restrict (Set.Icc (0 : ℝ) 1)
              (if R = S ∨ R = T then gridCell k hk ⁻¹' {a} else Set.univ) := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun a _ ↦ lowerMeasure_pi r r _
      _ = ∑ _a : Fin k, ENNReal.ofReal (1 / (k : ℝ)) * ENNReal.ofReal (1 / (k : ℝ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.prod_subset (Finset.subset_univ ({S, T} : Finset (LowerFaces r r)))]
          · rw [Finset.prod_pair hne]
            simp only [true_or, or_true, ↓reduceIte, volume_restrict_gridCell_preimage hk]
          · intro R _ hR
            have hR' : ¬ (R = S ∨ R = T) := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hR
            simp only [hR', ↓reduceIte]
            rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
              sub_zero, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
          field_simp
  calc lowerMeasure r r {u | ¬ IsFaceInj (gridMap hk u)}
      ≤ lowerMeasure r r (⋃ S : LowerFaces r r, ⋃ T : LowerFaces r r,
          if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅) :=
        measure_mono hsub
    _ ≤ ∑ S : LowerFaces r r, ∑ T : LowerFaces r r,
          lowerMeasure r r
            (if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅) := by
        calc _ ≤ ∑' S : LowerFaces r r, lowerMeasure r r (⋃ T : LowerFaces r r,
              if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅) :=
            measure_iUnion_le _
          _ = ∑ S : LowerFaces r r, lowerMeasure r r (⋃ T : LowerFaces r r,
              if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅) :=
            tsum_fintype _
          _ ≤ ∑ S : LowerFaces r r, ∑ T : LowerFaces r r,
              lowerMeasure r r
                (if S ≠ T then {u | gridCell k hk (u S) = gridCell k hk (u T)} else ∅) :=
            Finset.sum_le_sum fun S _ ↦ (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ ∑ _S : LowerFaces r r, ∑ _T : LowerFaces r r, ENNReal.ofReal (1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ ?_
        split_ifs with hne
        · exact hpair S T hne
        · simp
    _ = ENNReal.ofReal ((Fintype.card (LowerFaces r r) : ℝ) ^ 2 / (k : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-! ### Dyadic grid approximation of Borel `Fin 3`-valued functions -/

private lemma exists_dyadic_approx_measurableSet {r : ℕ} {E : Set (LowerFaces r r → ℝ)}
    (hE : MeasurableSet E) {η : ℝ} (hη : 0 < η) :
    ∃ (d : ℕ) (S : Set (LowerFaces r r → Fin (2 ^ d))),
      lowerMeasure r r (symmDiff E (gridMap (pow_pos zero_lt_two d) ⁻¹' S)) <
        ENNReal.ofReal η := by
  let μ := lowerMeasure r r
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_lowerMeasure r r
  let Good (A : Set (LowerFaces r r → ℝ)) : Prop :=
    MeasurableSet A ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (d : ℕ) (S : Set (LowerFaces r r → Fin (2 ^ d))),
        μ (symmDiff A (gridMap (pow_pos zero_lt_two d) ⁻¹' S)) < ENNReal.ofReal ε
  let mC : MeasurableSpace (LowerFaces r r → ℝ) :=
    { MeasurableSet' := Good
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε ↦
        ⟨0, ∅, by simpa using ENNReal.ofReal_pos.mpr hε⟩⟩
      measurableSet_compl := fun A ⟨hAm, hA⟩ ↦ ⟨hAm.compl, fun ε hε ↦ by
        obtain ⟨d, S, hdS⟩ := hA ε hε
        refine ⟨d, Sᶜ, ?_⟩
        have hEq : symmDiff Aᶜ (gridMap (pow_pos zero_lt_two d) ⁻¹' Sᶜ) =
            symmDiff A (gridMap (pow_pos zero_lt_two d) ⁻¹' S) := by
          ext u; simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_preimage]; tauto
        rwa [hEq]⟩
      measurableSet_iUnion := fun f hf ↦
        ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun ε hε ↦ by
          let F : ℕ → Set (LowerFaces r r → ℝ) := fun N ↦ ⋃ n ∈ Finset.range N, f n
          have hmono : Monotone F := fun a b hab u hu ↦ by
            rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
            rcases Set.mem_iUnion.mp hn with ⟨hn', hfn⟩
            exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_range.mp hn') hab), hfn⟩⟩
          have hF_union : (⋃ N, F N) = ⋃ n, f n := by
            ext u; simp only [F, Set.mem_iUnion, Finset.mem_range]
            exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩,
              fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
          have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
          rw [hF_union] at htend
          have hlt : μ (⋃ n, f n) - ENNReal.ofReal (ε / 2) < μ (⋃ n, f n) ∨
              μ (⋃ n, f n) = 0 := by
            by_cases h0 : μ (⋃ n, f n) = 0
            · exact Or.inr h0
            · left
              exact ENNReal.sub_lt_self (measure_ne_top μ _) h0
                (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          have hN_exists : ∃ N : ℕ, μ ((⋃ n, f n) \ F N) < ENNReal.ofReal (ε / 2) := by
            rcases hlt with hlt' | h0
            · have hev := (tendsto_order.mp htend).1 _ hlt'
              rcases eventually_atTop.mp hev with ⟨N, hN⟩
              refine ⟨N, ?_⟩
              have hFN_sub : F N ⊆ ⋃ n, f n := fun u hu ↦ by
                rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
                rcases Set.mem_iUnion.mp hn with ⟨_, hfn⟩
                exact Set.mem_iUnion.mpr ⟨n, hfn⟩
              have hFN_meas : MeasurableSet (F N) :=
                MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ (hf n).1
              rw [measure_sdiff hFN_sub hFN_meas.nullMeasurableSet (measure_ne_top μ _)]
              have hgt : μ (⋃ n, f n) - ENNReal.ofReal (ε / 2) < μ (F N) := hN N le_rfl
              have hadd : μ (⋃ n, f n) < μ (F N) + ENNReal.ofReal (ε / 2) :=
                ENNReal.lt_add_of_sub_lt_right (Or.inl (measure_ne_top μ _)) hgt
              exact ENNReal.sub_lt_of_lt_add (measure_mono hFN_sub) (by rw [add_comm]; exact hadd)
            · refine ⟨0, ?_⟩
              have hsub : (⋃ n, f n) \ F 0 ⊆ ⋃ n, f n := Set.sdiff_subset
              rw [measure_mono_null hsub h0]
              exact ENNReal.ofReal_pos.mpr (by linarith)
          obtain ⟨N, hN⟩ := hN_exists
          have hεN : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
          choose dn Sn hdnSn using fun n : ℕ ↦ (hf n).2 (ε / (2 * ((N : ℝ) + 1))) hεN
          let d := (Finset.range N).sup dn
          have hSn_lift : ∀ n ∈ Finset.range N, ∃ S' : Set (LowerFaces r r → Fin (2 ^ d)),
              gridMap (pow_pos zero_lt_two (dn n)) ⁻¹' Sn n =
                gridMap (pow_pos zero_lt_two d) ⁻¹' S' := fun n hn ↦
            gridMap_refine_preimage (Finset.le_sup hn) (Sn n)
          let S : Set (LowerFaces r r → Fin (2 ^ d)) :=
            ⋃ n : {n // n ∈ Finset.range N}, (hSn_lift n.val n.property).choose
          refine ⟨d, S, ?_⟩
          have htri : symmDiff (⋃ n, f n) (gridMap (pow_pos zero_lt_two d) ⁻¹' S) ⊆
              ((⋃ n, f n) \ F N) ∪
                ⋃ n : {n // n ∈ Finset.range N},
                  symmDiff (f n.val) (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val) := by
            intro u hu
            have hpreS : gridMap (pow_pos zero_lt_two d) ⁻¹' S =
                ⋃ n : {n // n ∈ Finset.range N},
                  gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val := by
              ext v
              simp only [S, Set.mem_preimage, Set.mem_iUnion]
              refine exists_congr fun n ↦ ?_
              have hEq := (hSn_lift n.val n.property).choose_spec
              exact Set.ext_iff.mp hEq.symm v
            rw [hpreS] at hu
            by_cases hdiff : u ∈ (⋃ n, f n) \ F N
            · exact Or.inl hdiff
            · right
              simp only [Set.mem_symmDiff, Set.mem_iUnion] at hu ⊢
              rcases hu with ⟨h1, h2⟩ | ⟨⟨n, hn⟩, h2⟩
              · have huF : u ∈ F N := by
                  by_contra hnot; exact hdiff ⟨Set.mem_iUnion.mpr h1, hnot⟩
                rcases Set.mem_iUnion.mp huF with ⟨n, hn'⟩
                rcases Set.mem_iUnion.mp hn' with ⟨hnR, hfn⟩
                exact ⟨⟨n, hnR⟩, Or.inl ⟨hfn, fun hmem ↦ h2 ⟨⟨n, hnR⟩, hmem⟩⟩⟩
              · refine ⟨n, Or.inr ⟨hn, fun hfn ↦ h2 ⟨n.val, hfn⟩⟩⟩
          have hsum_lt : μ (⋃ n : {n // n ∈ Finset.range N},
              symmDiff (f n.val) (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val)) <
              ENNReal.ofReal (ε / 2) := by
            calc μ (⋃ n : {n // n ∈ Finset.range N},
                    symmDiff (f n.val) (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val))
                ≤ ∑ n ∈ Finset.range N,
                    μ (symmDiff (f n) (gridMap (pow_pos zero_lt_two (dn n)) ⁻¹' Sn n)) := by
                  calc _ ≤ ∑' n : {n // n ∈ Finset.range N},
                          μ (symmDiff (f n.val)
                            (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val)) :=
                        measure_iUnion_le _
                    _ = ∑ n : {n // n ∈ Finset.range N},
                          μ (symmDiff (f n.val)
                            (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val)) :=
                        tsum_fintype _
                    _ = _ := Finset.sum_coe_sort (Finset.range N)
                          (fun n ↦ μ (symmDiff (f n)
                            (gridMap (pow_pos zero_lt_two (dn n)) ⁻¹' Sn n)))
              _ ≤ ∑ _n ∈ Finset.range N, ENNReal.ofReal (ε / (2 * ((N : ℝ) + 1))) :=
                  Finset.sum_le_sum fun n _ ↦ (hdnSn n).le
              _ = ENNReal.ofReal ((N : ℝ) * (ε / (2 * ((N : ℝ) + 1)))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
              _ < ENNReal.ofReal (ε / 2) := by
                  refine ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ?_
                  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
                  rw [mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
                  nlinarith
          calc μ (symmDiff (⋃ n, f n) (gridMap (pow_pos zero_lt_two d) ⁻¹' S))
              ≤ μ ((⋃ n, f n) \ F N) + μ (⋃ n : {n // n ∈ Finset.range N},
                  symmDiff (f n.val) (gridMap (pow_pos zero_lt_two (dn n.val)) ⁻¹' Sn n.val)) :=
                (measure_mono htri).trans (measure_union_le _ _)
            _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hN hsum_lt
            _ = ENNReal.ofReal ε := by
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (LowerFaces r r → ℝ)) ≤ mC := by
    refine iSup_le fun F₀ ↦ ?_
    dsimp only
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic ℝ,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    change Good {u : LowerFaces r r → ℝ | u F₀ ≤ a}
    refine ⟨measurableSet_le (measurable_pi_apply F₀) measurable_const, fun ε hε ↦ ?_⟩
    by_cases ha0 : a < 0
    · refine ⟨0, ∅, ?_⟩
      have h0 : μ (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a} ∅) = 0 := by
        have hsd : symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a} ∅ =
            {u : LowerFaces r r → ℝ | u F₀ ≤ a} := by ext u; simp [Set.mem_symmDiff]
        dsimp only [μ]
        rw [hsd, lowerMeasure_eq_volume_restrict,
          Measure.restrict_apply (measurableSet_le (measurable_pi_apply F₀) measurable_const)]
        have hemp : {u : LowerFaces r r → ℝ | u F₀ ≤ a} ∩
            Set.univ.pi (fun _ : LowerFaces r r ↦ Set.Icc (0 : ℝ) 1) = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; linarith [(h2 F₀).1]
        rw [hemp, measure_empty]
      simpa only [Set.preimage_empty, h0] using ENNReal.ofReal_pos.mpr hε
    · push Not at ha0
      by_cases ha1 : 1 ≤ a
      · refine ⟨0, Set.univ, ?_⟩
        have h0 : μ (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a} Set.univ) = 0 := by
          have hm1 : MeasurableSet[MeasurableSpace.pi]
              (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a} Set.univ) :=
            (measurableSet_le (measurable_pi_apply F₀) measurable_const).symmDiff
              MeasurableSet.univ
          dsimp only [μ]
          rw [lowerMeasure_eq_volume_restrict, Measure.restrict_apply hm1]
          have hemp : symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a} Set.univ ∩
              Set.univ.pi (fun _ : LowerFaces r r ↦ Set.Icc (0 : ℝ) 1) = ∅ := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_ofPred_eq,
              Set.mem_univ, not_true_eq_false, and_false, false_or, true_and, Set.mem_univ_pi,
              Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2⟩; exact h1 ((h2 F₀).2.trans ha1)
          rw [hemp, measure_empty]
        simpa only [Set.preimage_univ, h0] using ENNReal.ofReal_pos.mpr hε
      · push Not at ha1
        obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
        have hpow_gt : (1 : ℝ) / (2 : ℝ) ^ d < ε := by
          have hd_lt : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
          have h1 : 1 / ε < (2 : ℝ) ^ d := hd.trans hd_lt
          rwa [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hε]
        let m := ⌊a * (2 : ℝ) ^ d⌋₊
        have hm_lt : m < 2 ^ d := by
          refine (Nat.floor_lt (mul_nonneg ha0 (by positivity))).mpr ?_
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
          have : a * (2 : ℝ) ^ d < (2 : ℝ) ^ d := by nlinarith
          exact_mod_cast this
        let S : Set (LowerFaces r r → Fin (2 ^ d)) := {p | (p F₀).val < m}
        let strip : Set ℝ :=
          Set.Icc ((m : ℝ) / (2 : ℝ) ^ d) (((m : ℕ) + 1 : ℝ) / (2 : ℝ) ^ d)
        refine ⟨d, S, ?_⟩
        have hsub : symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a}
            (gridMap (pow_pos zero_lt_two d) ⁻¹' S) ∩
              Set.univ.pi (fun _ : LowerFaces r r ↦ Set.Icc (0 : ℝ) 1) ⊆
            Set.univ.pi fun F ↦ if F = F₀ then strip else Set.Icc (0 : ℝ) 1 := by
          intro u ⟨hu_sd, hu_box⟩ F _
          dsimp only
          split_ifs with hF
          · subst hF
            have h01 := hu_box F (Set.mem_univ F)
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
            have ha_lo : (m : ℝ) / (2 : ℝ) ^ d ≤ a :=
              (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg ha0 h2pos.le))
            have ha_hi : a < ((m : ℕ) + 1 : ℝ) / (2 : ℝ) ^ d := by
              rw [lt_div_iff₀ h2pos]
              simpa only [m, Nat.cast_add, Nat.cast_one] using
                Nat.lt_floor_add_one (a * (2 : ℝ) ^ d)
            simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_preimage, S, gridMap_apply,
              gridCell_val, max_eq_right h01.1, Nat.cast_pow, Nat.cast_ofNat] at hu_sd
            have hm_le_sub : m ≤ 2 ^ d - 1 := by omega
            constructor
            · by_contra hlt; push Not at hlt
              have hu_le_a : u F ≤ a := hlt.le.trans ha_lo
              have hfl_lt : ⌊u F * (2 : ℝ) ^ d⌋₊ < m := by
                refine (Nat.floor_lt (mul_nonneg h01.1 h2pos.le)).mpr ?_
                have := (lt_div_iff₀ h2pos).mp hlt
                exact_mod_cast this
              have hmin_lt : min (2 ^ d - 1) ⌊u F * (2 : ℝ) ^ d⌋₊ < m := by omega
              rcases hu_sd with ⟨_, hnot⟩ | ⟨_, hnot⟩
              · exact hnot hmin_lt
              · exact hnot hu_le_a
            · by_contra hgt; push Not at hgt
              have hu_gt_a : ¬ u F ≤ a := not_le.mpr (ha_hi.trans hgt)
              have hfl_ge : m + 1 ≤ ⌊u F * (2 : ℝ) ^ d⌋₊ := by
                refine (Nat.le_floor_iff (mul_nonneg h01.1 h2pos.le)).mpr ?_
                have := (div_lt_iff₀ h2pos).mp hgt
                exact_mod_cast this.le
              have hmin_ge : ¬ min (2 ^ d - 1) ⌊u F * (2 : ℝ) ^ d⌋₊ < m := by omega
              rcases hu_sd with ⟨hu_a, _⟩ | ⟨hmin, _⟩
              · exact hu_gt_a hu_a
              · exact hmin_ge hmin
          · exact hu_box F (Set.mem_univ F)
        have hsd_meas : MeasurableSet[MeasurableSpace.pi]
            (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a}
              (gridMap (pow_pos zero_lt_two d) ⁻¹' S)) :=
          (measurableSet_le (measurable_pi_apply F₀) measurable_const).symmDiff
            ((measurable_gridMap (pow_pos zero_lt_two d)) (Set.to_countable S).measurableSet)
        calc μ (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a}
                (gridMap (pow_pos zero_lt_two d) ⁻¹' S))
            = volume (symmDiff {u : LowerFaces r r → ℝ | u F₀ ≤ a}
                (gridMap (pow_pos zero_lt_two d) ⁻¹' S) ∩
                Set.univ.pi (fun _ : LowerFaces r r ↦ Set.Icc (0 : ℝ) 1)) := by
              dsimp only [μ]
              rw [lowerMeasure_eq_volume_restrict, Measure.restrict_apply hsd_meas]
          _ ≤ volume (Set.univ.pi fun F ↦ if F = F₀ then strip else Set.Icc (0 : ℝ) 1) :=
              measure_mono hsub
          _ = ∏ F : LowerFaces r r, volume (if F = F₀ then strip else Set.Icc (0 : ℝ) 1) :=
              volume_pi_pi _
          _ = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ d) := by
              rw [Finset.prod_eq_single F₀]
              · simp only [↓reduceIte, strip, Real.volume_Icc]
                congr 1; rw [← sub_div]; ring
              · intro F _ hne
                simp only [hne, ↓reduceIte, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
              · intro h; exact absurd (Finset.mem_univ F₀) h
          _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hpow_gt
  exact (hle E hE).2 η hη

/-- **Dyadic Grid Approximation**: every measurable `Fin 3`-valued function `g` on
`[0, 1]^{LowerFaces r r}` can be approximated in `lowerMeasure r r` within any `η > 0` by a finite
grid template `g₀ : Template r k` with `k ≥ K₀`. -/
lemma exists_grid_approx {r : ℕ} {g : (LowerFaces r r → ℝ) → Fin 3} (hg : Measurable g)
    {η : ℝ} (hη : 0 < η) (K₀ : ℕ) :
    ∃ (k : ℕ) (hk : 0 < k) (g₀ : Template r k),
      K₀ ≤ k ∧ lowerMeasure r r {u | g₀ (gridMap hk u) ≠ g u} < ENNReal.ofReal η := by
  classical
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨d₀, S₀, hS₀⟩ :=
    exists_dyadic_approx_measurableSet (hg (measurableSet_singleton 0)) hη2
  obtain ⟨d₁, S₁, hS₁⟩ :=
    exists_dyadic_approx_measurableSet (hg (measurableSet_singleton 1)) hη2
  let d := max (max d₀ d₁) K₀
  have hk : 0 < 2 ^ d := pow_pos zero_lt_two d
  have hK₀ : K₀ ≤ 2 ^ d := le_trans (le_max_right _ _) (Nat.lt_two_pow_self.le)
  obtain ⟨S'₀, hS'₀⟩ :=
    gridMap_refine_preimage (le_trans (le_max_left _ _) (le_max_left _ _)) S₀
  obtain ⟨S'₁, hS'₁⟩ :=
    gridMap_refine_preimage (le_trans (le_max_right _ _) (le_max_left _ _)) S₁
  let g₀ : Template r (2 ^ d) := fun p ↦ if p ∈ S'₀ then 0 else if p ∈ S'₁ then 1 else 2
  refine ⟨2 ^ d, hk, g₀, hK₀, ?_⟩
  have hsub : {u : LowerFaces r r → ℝ | g₀ (gridMap hk u) ≠ g u} ⊆
      symmDiff (g ⁻¹' {0}) (gridMap hk ⁻¹' S'₀) ∪
        symmDiff (g ⁻¹' {1}) (gridMap hk ⁻¹' S'₁) := by
    intro u hu
    simp only [Set.mem_ofPred_eq, g₀] at hu
    simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases h0 : gridMap hk u ∈ S'₀
    · simp only [h0, ↓reduceIte] at hu
      exact Or.inl (Or.inr ⟨h0, Ne.symm hu⟩)
    · by_cases h1 : gridMap hk u ∈ S'₁
      · simp only [h0, h1, ↓reduceIte] at hu
        by_cases hg0 : g u = 0
        · exact Or.inl (Or.inl ⟨hg0, h0⟩)
        · exact Or.inr (Or.inr ⟨h1, Ne.symm hu⟩)
      · simp only [h0, h1, ↓reduceIte] at hu
        have hcases : g u = 0 ∨ g u = 1 := by
          have := (g u).isLt
          by_contra hnot; push Not at hnot
          exact hu (Fin.ext (by omega)).symm
        rcases hcases with hg0 | hg1
        · exact Or.inl (Or.inl ⟨hg0, h0⟩)
        · exact Or.inr (Or.inl ⟨hg1, h1⟩)
  calc lowerMeasure r r {u | g₀ (gridMap hk u) ≠ g u}
      ≤ lowerMeasure r r
            (symmDiff (g ⁻¹' {0}) (gridMap (pow_pos zero_lt_two d₀) ⁻¹' S₀)) +
          lowerMeasure r r
            (symmDiff (g ⁻¹' {1}) (gridMap (pow_pos zero_lt_two d₁) ⁻¹' S₁)) := by
        rw [hS'₀, hS'₁]
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add hS₀ hS₁
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη2.le hη2.le]; ring_nf

end GridApprox

end TauCeti.UniformHypergraph.InducedRemoval
