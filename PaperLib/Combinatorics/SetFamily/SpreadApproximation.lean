module

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
public import PaperLib.Combinatorics.SetFamily.Wilson
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.ParkPham

/-!
# Spread Approximations, Katona's $c$-Shadow Bound, and Nontrivial Intersecting Cores
This module develops Kupavskii's spread approximation machinery for $t$-intersecting set families,
together with its supporting infrastructure:

1. **Stars, links, star-unions, and maximum $t$-degrees**: `Finset.starAt`, `Finset.linkAt`,
   `Finset.starUnion`, and `Finset.maxDegreeAt`, with complete membership, cardinality, and
   monotonicity APIs.
2. **Reciprocal $R$-spreadness and weak $(R, t)$-spreadness**: `Finset.IsRSpread` (bridged to
   `BooleanFunction.IsSpreadFamily R⁻¹`) and `Finset.IsWeaklySpread`, including parameter
   monotonicity and half-density subfamily stability.
3. **Park–Pham disjointness for $r$-spread families**: `Finset.exists_disjoint_of_isRSpread` shows
   that any two $r$-spread families of subsets of size at most $k$ with
   $r \ge 32 (\lfloor \log_2 k \rfloor + 1)$ contain a disjoint pair.
4. **Kupavskii's spread approximation theorem**: `Finset.kupavskii_spread_approximation` extracts a
   $t$-intersecting family $\mathcal{S}$ of small cores (cardinality at most $q$) covering all of a
   $t$-intersecting subfamily $\mathcal{F} \subseteq \mathcal{A}$ outside a remainder
   $\mathcal{F}'$ of size at most $(r / R)^{q + 1} |\mathcal{A}|$.
5. **Katona's $c$-shadow cardinality bound**:
   `Finset.card_le_choose_sub_of_sized_isTIntersecting_all` proves
   $|\mathcal{A}| \le \binom{m}{i - c}$ for every $i$-uniform $c$-intersecting family on an
   $m$-element set with $c \le i$, unconditionally with no Wilson threshold.
6. **Kupavskii's nontrivial core theorem**: `Finset.kupavskii_nontrivial_cores` bounds
   $|\mathcal{A}[\mathcal{S}]| \le \varepsilon \Delta_t(\mathcal{A})$ for any weakly
   $(R, t)$-spread family $\mathcal{A}$ and any nontrivially $t$-intersecting core family
   $\mathcal{S}$ of sets of size at most $q$ whenever $24 q \le \varepsilon R$ and
   $0 \le \varepsilon \le 1$.

## Main declarations
- `Finset.starAt`, `Finset.linkAt`, `Finset.starUnion`, `Finset.maxDegreeAt`
- `Finset.IsRSpread`, `Finset.isRSpread_iff_isSpreadFamily`, `Finset.IsRSpread.of_le`,
  `Finset.IsRSpread.half_subfamily`, `Finset.IsWeaklySpread`,
  `Finset.isRSpread_of_isWeaklySpread_zero`
- `Finset.exists_disjoint_of_isRSpread`
- `Finset.kupavskii_spread_approximation`
- `Finset.card_le_choose_sub_of_sized_isTIntersecting_all`
- `Finset.kupavskii_nontrivial_cores`
## References
* Pitchayut Saengrungkongka, *Extremal $t$-intersecting Families of Permutations for Large $t$*,
  arXiv:2605.26051 (2026) (CC BY 4.0). -/

public section

namespace Finset

/-! ### 1. Stars, links, star-unions, and maximum `t`-degrees -/

section StarLinkUnion
variable {α : Type*} [DecidableEq α]

/-- The *star* of a set family `𝒜` at `X`, consisting of all members of `𝒜` containing `X`. -/
@[expose] def starAt (𝒜 : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  𝒜.filter (X ⊆ ·)

/-- Definitional unfolding of `Finset.starAt`. -/
theorem starAt_def (𝒜 : Finset (Finset α)) (X : Finset α) : 𝒜.starAt X = 𝒜.filter (X ⊆ ·) := rfl

@[simp, grind =] theorem mem_starAt {𝒜 : Finset (Finset α)} {X A : Finset α} :
    A ∈ 𝒜.starAt X ↔ A ∈ 𝒜 ∧ X ⊆ A := by simp [starAt_def]

@[simp] theorem starAt_empty (𝒜 : Finset (Finset α)) : 𝒜.starAt ∅ = 𝒜 := by ext A; simp

theorem starAt_subset (𝒜 : Finset (Finset α)) (X : Finset α) : 𝒜.starAt X ⊆ 𝒜 := filter_subset _ 𝒜

theorem starAt_mono {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) (X : Finset α) :
    𝒜.starAt X ⊆ ℬ.starAt X :=
  fun _A hA ↦ mem_starAt.mpr ⟨h (mem_starAt.mp hA).1, (mem_starAt.mp hA).2⟩

theorem starAt_anti (𝒜 : Finset (Finset α)) {X Y : Finset α} (h : X ⊆ Y) :
    𝒜.starAt Y ⊆ 𝒜.starAt X :=
  fun _A hA ↦ mem_starAt.mpr ⟨(mem_starAt.mp hA).1, h.trans (mem_starAt.mp hA).2⟩

theorem starAt_union_eq_starAt_starAt (𝒜 : Finset (Finset α)) (X Y : Finset α) :
    𝒜.starAt (X ∪ Y) = (𝒜.starAt X).starAt Y := by ext A; simp [union_subset_iff, and_assoc]

theorem card_starAt_le_card (𝒜 : Finset (Finset α)) (X : Finset α) : #(𝒜.starAt X) ≤ #𝒜 :=
  card_le_card (starAt_subset 𝒜 X)

/-- The *link* of `𝒜` at `X`, obtained by deleting `X` from every member of `𝒜.starAt X`. -/
@[expose] def linkAt (𝒜 : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  (𝒜.starAt X).image (· \ X)

/-- Definitional unfolding of `Finset.linkAt`. -/
theorem linkAt_def (𝒜 : Finset (Finset α)) (X : Finset α) :
    𝒜.linkAt X = (𝒜.starAt X).image (· \ X) := rfl

@[simp, grind =] theorem mem_linkAt {𝒜 : Finset (Finset α)} {X P : Finset α} :
    P ∈ 𝒜.linkAt X ↔ Disjoint P X ∧ P ∪ X ∈ 𝒜 := by
  rw [linkAt_def, mem_image]
  refine ⟨?_, fun ⟨hd, hm⟩ ↦ ⟨P ∪ X, mem_starAt.mpr ⟨hm, subset_union_right⟩,
    union_sdiff_cancel_right hd⟩⟩
  rintro ⟨A, hA, rfl⟩; obtain ⟨hA𝒜, hXA⟩ := mem_starAt.mp hA
  exact ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset hXA]⟩

theorem card_linkAt (𝒜 : Finset (Finset α)) (X : Finset α) : #(𝒜.linkAt X) = #(𝒜.starAt X) := by
  rw [linkAt_def]; refine card_image_of_injOn fun A hA B hB hEq ↦ ?_
  rw [← sdiff_union_of_subset (mem_starAt.mp (mem_coe.mp hA)).2,
    ← sdiff_union_of_subset (mem_starAt.mp (mem_coe.mp hB)).2, hEq]

@[simp] theorem linkAt_empty (𝒜 : Finset (Finset α)) : 𝒜.linkAt ∅ = 𝒜 := by ext P; simp

theorem disjoint_of_mem_linkAt {𝒜 : Finset (Finset α)} {X P : Finset α}
    (hP : P ∈ 𝒜.linkAt X) : Disjoint P X := (mem_linkAt.mp hP).1

/-- For disjoint `X` and `Y`, `#((𝒜.linkAt X).starAt Y) = #(𝒜.starAt (X ∪ Y))`. -/
theorem card_starAt_linkAt_of_disjoint (𝒜 : Finset (Finset α)) {X Y : Finset α}
    (hXY : Disjoint X Y) : #((𝒜.linkAt X).starAt Y) = #(𝒜.starAt (X ∪ Y)) := by
  refine card_nbij' (· ∪ X) (· \ X) ?_ ?_ ?_ ?_
  · intro P hP; obtain ⟨hPl, hYP⟩ := mem_starAt.mp (mem_coe.mp hP)
    exact mem_coe.mpr (mem_starAt.mpr ⟨(mem_linkAt.mp hPl).2,
      union_subset subset_union_right (hYP.trans subset_union_left)⟩)
  · intro A hA; obtain ⟨hA𝒜, hXYA⟩ := mem_starAt.mp (mem_coe.mp hA)
    exact mem_coe.mpr (mem_starAt.mpr ⟨mem_linkAt.mpr ⟨sdiff_disjoint,
      by rwa [sdiff_union_of_subset (subset_union_left.trans hXYA)]⟩,
      subset_sdiff.mpr ⟨subset_union_right.trans hXYA, hXY.symm⟩⟩)
  · intro P hP
    exact union_sdiff_cancel_right (disjoint_of_mem_linkAt (mem_starAt.mp (mem_coe.mp hP)).1)
  · intro A hA
    exact sdiff_union_of_subset (subset_union_left.trans (mem_starAt.mp (mem_coe.mp hA)).2)

/-- The *star-union* `𝒜[𝒮]` of `𝒜` along a core family `𝒮`: `⋃_{S ∈ 𝒮} 𝒜.starAt S`. -/
@[expose] def starUnion (𝒜 𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  𝒮.biUnion (𝒜.starAt ·)

/-- Definitional unfolding of `Finset.starUnion`. -/
theorem starUnion_def (𝒜 𝒮 : Finset (Finset α)) : 𝒜.starUnion 𝒮 = 𝒮.biUnion (𝒜.starAt ·) := rfl

@[simp, grind =] theorem mem_starUnion {𝒜 𝒮 : Finset (Finset α)} {A : Finset α} :
    A ∈ 𝒜.starUnion 𝒮 ↔ A ∈ 𝒜 ∧ ∃ S ∈ 𝒮, S ⊆ A := by
  simp only [starUnion_def, mem_biUnion, mem_starAt]
  exact ⟨fun ⟨S, hS, hA, hSA⟩ ↦ ⟨hA, S, hS, hSA⟩, fun ⟨hA, S, hS, hSA⟩ ↦ ⟨S, hS, hA, hSA⟩⟩

theorem starUnion_subset (𝒜 𝒮 : Finset (Finset α)) : 𝒜.starUnion 𝒮 ⊆ 𝒜 :=
  fun _A hA ↦ (mem_starUnion.mp hA).1

@[simp] theorem starUnion_empty (𝒜 : Finset (Finset α)) : 𝒜.starUnion ∅ = ∅ := by ext A; simp

theorem starUnion_mono_left {𝒜₁ 𝒜₂ : Finset (Finset α)} (h : 𝒜₁ ⊆ 𝒜₂) (𝒮 : Finset (Finset α)) :
    𝒜₁.starUnion 𝒮 ⊆ 𝒜₂.starUnion 𝒮 :=
  fun _A hA ↦ mem_starUnion.mpr ⟨h (mem_starUnion.mp hA).1, (mem_starUnion.mp hA).2⟩
theorem starUnion_mono_right (𝒜 : Finset (Finset α)) {𝒮₁ 𝒮₂ : Finset (Finset α)}
    (h : 𝒮₁ ⊆ 𝒮₂) : 𝒜.starUnion 𝒮₁ ⊆ 𝒜.starUnion 𝒮₂ := fun _A hA ↦
  let ⟨hA𝒜, S, hS, hSA⟩ := mem_starUnion.mp hA; mem_starUnion.mpr ⟨hA𝒜, S, h hS, hSA⟩
/-- If `𝒜` is `k`-uniform and `ℱ ⊆ 𝒜`, then `𝒜.starUnion ℱ = ℱ`. -/
theorem starUnion_self_of_sized {k : ℕ} {𝒜 ℱ : Finset (Finset α)}
    (hsz : (𝒜 : Set (Finset α)).Sized k) (hℱ : ℱ ⊆ 𝒜) : 𝒜.starUnion ℱ = ℱ := by
  ext A; simp only [mem_starUnion]
  exact ⟨fun ⟨hA, S, hS, hSA⟩ ↦ (eq_of_subset_of_card_le hSA (by rw [hsz hA, hsz (hℱ hS)])) ▸ hS,
    fun hA ↦ ⟨hℱ hA, A, hA, Subset.rfl⟩⟩
theorem card_starUnion_le_sum (𝒜 𝒮 : Finset (Finset α)) :
    #(𝒜.starUnion 𝒮) ≤ ∑ S ∈ 𝒮, #(𝒜.starAt S) := by rw [starUnion_def]; exact card_biUnion_le
end StarLinkUnion

section MaxDegree
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The maximum `t`-degree `Δ_t(𝒜) = max_{|X| = t} |𝒜[X]|` of `𝒜` on a finite ground type. -/
@[expose] def maxDegreeAt (𝒜 : Finset (Finset α)) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset α).powersetCard t).sup (fun X ↦ #(𝒜.starAt X))

/-- Definitional unfolding of `Finset.maxDegreeAt`. -/
theorem maxDegreeAt_def (𝒜 : Finset (Finset α)) (t : ℕ) :
    𝒜.maxDegreeAt t = ((Finset.univ : Finset α).powersetCard t).sup (fun X ↦ #(𝒜.starAt X)) := rfl

theorem card_starAt_le_maxDegreeAt (𝒜 : Finset (Finset α)) {X : Finset α} {t : ℕ}
    (hX : #X = t) : #(𝒜.starAt X) ≤ 𝒜.maxDegreeAt t :=
  le_sup (f := fun S ↦ #(𝒜.starAt S)) (mem_powersetCard.mpr ⟨subset_univ X, hX⟩)

theorem maxDegreeAt_le_iff {𝒜 : Finset (Finset α)} {t m : ℕ} :
    𝒜.maxDegreeAt t ≤ m ↔ ∀ X : Finset α, #X = t → #(𝒜.starAt X) ≤ m := by
  rw [maxDegreeAt_def, Finset.sup_le_iff]
  exact ⟨fun h X hX ↦ h X (mem_powersetCard.mpr ⟨subset_univ X, hX⟩),
    fun h X hX ↦ h X (mem_powersetCard.mp hX).2⟩

@[simp] theorem maxDegreeAt_zero (𝒜 : Finset (Finset α)) : 𝒜.maxDegreeAt 0 = #𝒜 := by
  rw [maxDegreeAt_def, powersetCard_zero, sup_singleton, starAt_empty]

/-- Whenever `t ≤ Fintype.card α`, `𝒜.maxDegreeAt t` is attained by some `t`-subset `X`. -/
theorem exists_card_starAt_eq_maxDegreeAt (𝒜 : Finset (Finset α)) {t : ℕ}
    (ht : t ≤ Fintype.card α) :
    ∃ X : Finset α, #X = t ∧ #(𝒜.starAt X) = 𝒜.maxDegreeAt t := by
  obtain ⟨X₀, -, hX₀⟩ := exists_subset_card_eq (s := (Finset.univ : Finset α)) (by simpa using ht)
  obtain ⟨X, hXmem, hXeq⟩ := exists_mem_eq_sup _ ⟨X₀, mem_powersetCard.mpr ⟨subset_univ X₀, hX₀⟩⟩
    (fun S ↦ #(𝒜.starAt S))
  exact ⟨X, (mem_powersetCard.mp hXmem).2, hXeq.symm⟩

end MaxDegree

/-! ### 2. Reciprocal `R`-spreadness and weak `(R, t)`-spreadness -/

section SpreadDefs
variable {α : Type*} [DecidableEq α]

/-- A nonempty finite set family `𝒜` is *`R`-spread* (`R > 0`) if
`|𝒜[X]| ≤ R⁻¹ ^ |X| * |𝒜|` for every finite subset `X`. -/
@[expose] def IsRSpread (R : ℝ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < R ∧ 𝒜.Nonempty ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ R⁻¹ ^ #X * (#𝒜 : ℝ)

/-- Definitional unfolding of `Finset.IsRSpread`. -/
theorem isRSpread_def (R : ℝ) (𝒜 : Finset (Finset α)) :
    𝒜.IsRSpread R =
      (0 < R ∧ 𝒜.Nonempty ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ R⁻¹ ^ #X * (#𝒜 : ℝ)) := rfl

@[simp, grind =] theorem isRSpread_iff {R : ℝ} {𝒜 : Finset (Finset α)} :
    𝒜.IsRSpread R ↔
      0 < R ∧ 𝒜.Nonempty ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ R⁻¹ ^ #X * (#𝒜 : ℝ) := Iff.rfl

/-- Bridge between reciprocal `R`-spreadness and `BooleanFunction.IsSpreadFamily R⁻¹`. -/
theorem isRSpread_iff_isSpreadFamily {R : ℝ} {𝒜 : Finset (Finset α)} (hR : 0 < R) :
    𝒜.IsRSpread R ↔ BooleanFunction.IsSpreadFamily R⁻¹ 𝒜 := by
  rw [isRSpread_iff, BooleanFunction.isSpreadFamily_iff]
  simp only [hR, inv_nonneg.mpr hR.le, true_and, starAt_def]

/-- Reciprocal `R`-spreadness is downward-monotone in `R > 0`. -/
theorem IsRSpread.of_le {R R' : ℝ} {𝒜 : Finset (Finset α)}
    (h : 𝒜.IsRSpread R) (hR' : 0 < R') (hle : R' ≤ R) : 𝒜.IsRSpread R' :=
  ⟨hR', h.2.1, fun X ↦ (h.2.2 X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr h.1.le) (inv_anti₀ hR' hle) #X) (Nat.cast_nonneg _))⟩

/-- Any subfamily of an `R`-spread family with at least half the cardinality is `(R / 2)`-spread. -/
theorem IsRSpread.half_subfamily {R : ℝ} {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜.IsRSpread R) (hsub : ℬ ⊆ 𝒜) (hne : ℬ.Nonempty) (hcard : (#𝒜 : ℝ) ≤ 2 * (#ℬ : ℝ)) :
    ℬ.IsRSpread (R / 2) := by
  refine ⟨half_pos h.1, hne, fun X ↦ ?_⟩
  by_cases hX : X = ∅
  · subst hX; simp
  · have hXpos : 1 ≤ #X :=
      Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hX))
    have h2le : (2 : ℝ) ≤ 2 ^ #X := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hXpos
    have hinv_eq : (R / 2)⁻¹ ^ #X = 2 ^ #X * R⁻¹ ^ #X := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm, mul_pow]
    calc (#(ℬ.starAt X) : ℝ)
        ≤ (#(𝒜.starAt X) : ℝ) := by exact_mod_cast card_le_card (starAt_mono hsub X)
      _ ≤ R⁻¹ ^ #X * (#𝒜 : ℝ) := h.2.2 X
      _ ≤ R⁻¹ ^ #X * (2 * (#ℬ : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard (pow_nonneg (inv_nonneg.mpr h.1.le) #X)
      _ = (2 * R⁻¹ ^ #X) * (#ℬ : ℝ) := by ring
      _ ≤ (2 ^ #X * R⁻¹ ^ #X) * (#ℬ : ℝ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2le (pow_nonneg (inv_nonneg.mpr h.1.le) #X))
          (Nat.cast_nonneg _)
      _ = (R / 2)⁻¹ ^ #X * (#ℬ : ℝ) := by rw [hinv_eq]

/-- A family `𝒜` on a finite ground type is *weakly `(R, t)`-spread* (`R > 0`) if
`|𝒜[U]| ≤ R⁻¹ ^ (|U| - t) * Δ_t(𝒜)` for every subset `U` with `|U| ≥ t`. -/
@[expose] def IsWeaklySpread [Fintype α] (R : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < R ∧ ∀ U : Finset α, t ≤ #U → (#(𝒜.starAt U) : ℝ) ≤ R⁻¹ ^ (#U - t) * (𝒜.maxDegreeAt t : ℝ)

/-- Definitional unfolding of `Finset.IsWeaklySpread`. -/
theorem isWeaklySpread_def [Fintype α] (R : ℝ) (t : ℕ) (𝒜 : Finset (Finset α)) :
    𝒜.IsWeaklySpread R t =
      (0 < R ∧ ∀ U : Finset α, t ≤ #U →
        (#(𝒜.starAt U) : ℝ) ≤ R⁻¹ ^ (#U - t) * (𝒜.maxDegreeAt t : ℝ)) := rfl

@[simp, grind =] theorem isWeaklySpread_iff [Fintype α] {R : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)} :
    𝒜.IsWeaklySpread R t ↔
      0 < R ∧ ∀ U : Finset α, t ≤ #U →
        (#(𝒜.starAt U) : ℝ) ≤ R⁻¹ ^ (#U - t) * (𝒜.maxDegreeAt t : ℝ) := Iff.rfl

/-- A nonempty weakly `(R, 0)`-spread family is `R`-spread. -/
theorem isRSpread_of_isWeaklySpread_zero [Fintype α] {R : ℝ} {𝒜 : Finset (Finset α)}
    (h : 𝒜.IsWeaklySpread R 0) (hne : 𝒜.Nonempty) : 𝒜.IsRSpread R :=
  ⟨h.1, hne, fun X ↦ by simpa using h.2 X (Nat.zero_le #X)⟩

end SpreadDefs

/-! ### 3. Park–Pham disjointness lemma for `r`-spread families -/

section ParkPhamDisjoint

private lemma sum_biUnion_le_nonneg {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {t : ι → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hUI := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hI : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ ↦ hf b
    linarith

private noncomputable def liftSubtype {α : Type*} (U D : Finset α) : Finset {x // x ∈ U} :=
  D.preimage (Function.Embedding.subtype (· ∈ U)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma map_liftSubtype {α : Type*} {U D : Finset α} (hD : D ⊆ U) :
    (liftSubtype U D).map (Function.Embedding.subtype (· ∈ U)) = D := by
  ext x
  simp only [liftSubtype, mem_map, mem_preimage, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hD hx, hx⟩⟩

private lemma one_sub_pow_le_mul_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (1 - p) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast; rw [pow_succ]; nlinarith [hp.1]

private lemma five_sixths_lt_pBiasedMeasure_half_of_isRSpread {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} {r : ℝ} {𝒢 : Finset (Finset α)}
    (h𝒢 : 𝒢.IsRSpread r) (hsz : ∀ A ∈ 𝒢, #A ≤ k)
    (hr : 32 * (Nat.log 2 k + 1 : ℝ) ≤ r) :
    (5 / 6 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) {W : Finset α | ∃ A ∈ 𝒢, A ⊆ W} := by
  set m : ℕ := Nat.log 2 k + 1; set q : ℝ := r⁻¹; set p₀ : ℝ := 16 * r⁻¹
  set ℱ : Set (Finset α) := {W : Finset α | ∃ A ∈ 𝒢, A ⊆ W}
  have hm_cast : (m : ℝ) = (Nat.log 2 k : ℝ) + 1 := by simp [m]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 k)
  have hr_m : 32 * (m : ℝ) ≤ r := by linarith
  have hr_pos : 0 < r := h𝒢.1
  have hp₀_Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [show p₀ = 16 / r by rw [div_eq_mul_inv], div_le_one hr_pos]; nlinarith
  have hcard2 : ∀ A ∈ 𝒢, #A ≤ 2 ^ m - 1 := fun A hA ↦ by
    have hlt : k < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two k
    have := hsz A hA; omega
  obtain ⟨ℋ, hCov, hCost⟩ :=
    BooleanFunction.exists_cover_sum_pow_le_pBiasedMeasure (inv_pos.mpr hr_pos) hp₀_Ioc le_rfl m 𝒢
      hcard2
  have hOneLe : (1 : ℝ) ≤ ∑ T ∈ ℋ, q ^ #T := by
    have hSub : 𝒢 ⊆ 𝒢.starUnion ℋ := fun A hA ↦
      let ⟨T, hT, hTA⟩ := hCov A hA; mem_starUnion.mpr ⟨hA, T, hT, hTA⟩
    have hCardPos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢.2.1.card_pos
    have hLe : (#𝒢 : ℝ) ≤ (∑ T ∈ ℋ, q ^ #T) * (#𝒢 : ℝ) := calc
      (#𝒢 : ℝ) ≤ ∑ T ∈ ℋ, (#(𝒢.starAt T) : ℝ) := by
        exact_mod_cast (card_le_card hSub).trans (card_starUnion_le_sum 𝒢 ℋ)
      _ ≤ ∑ T ∈ ℋ, q ^ #T * (#𝒢 : ℝ) := sum_le_sum fun T _ ↦ h𝒢.2.2 T
      _ = (∑ T ∈ ℋ, q ^ #T) * (#𝒢 : ℝ) := (sum_mul ..).symm
    nlinarith
  set pm : ℝ := 1 - (1 - p₀) ^ m
  have hGt : (5 / 6 : ℝ) < BooleanFunction.pBiasedMeasure pm ℱ := by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
    linarith
  have hpm_Icc : pm ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀_Ioc.2
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 (by linarith [hp₀_Ioc.1])),
      sub_le_self 1 (pow_nonneg h0 m)⟩
  have hpm_le : pm ≤ 1 / 2 := (one_sub_pow_le_mul_of_mem_Icc ⟨hp₀_Ioc.1.le, hp₀_Ioc.2⟩ m).trans
    (calc (m : ℝ) * p₀ = ((m : ℝ) * 16) * r⁻¹ := by dsimp only [p₀]; ring
      _ ≤ (r / 2) * r⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr_pos.le)
      _ = 1 / 2 := by field_simp)
  have hUp : IsUpperSet ℱ := fun _ _ hsub ⟨A, hA, hAW⟩ ↦ ⟨A, hA, hAW.trans hsub⟩
  have hHalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact hGt.trans_le (BooleanFunction.monotoneOn_pBiasedMeasure hUp hpm_Icc hHalf hpm_le)

private lemma exists_disjoint_of_isRSpread_finite {α : Type*} [Finite α] [DecidableEq α]
    {k : ℕ} {r : ℝ} {𝒢₁ 𝒢₂ : Finset (Finset α)}
    (h𝒢₁ : 𝒢₁.IsRSpread r) (h𝒢₂ : 𝒢₂.IsRSpread r)
    (hsz₁ : ∀ A ∈ 𝒢₁, #A ≤ k) (hsz₂ : ∀ B ∈ 𝒢₂, #B ≤ k)
    (hr : 32 * (Nat.log 2 k + 1 : ℝ) ≤ r) :
    ∃ A ∈ 𝒢₁, ∃ B ∈ 𝒢₂, Disjoint A B := by
  classical
  have := Fintype.ofFinite α
  set ℱ₁ : Set (Finset α) := {W : Finset α | ∃ A ∈ 𝒢₁, A ⊆ W}
  set ℱ₂ : Set (Finset α) := {W : Finset α | ∃ B ∈ 𝒢₂, B ⊆ W}
  set ℱ₂c : Set (Finset α) := {W : Finset α | ∃ B ∈ 𝒢₂, B ⊆ Wᶜ}
  have h1 := five_sixths_lt_pBiasedMeasure_half_of_isRSpread h𝒢₁ hsz₁ hr
  have h2 := five_sixths_lt_pBiasedMeasure_half_of_isRSpread h𝒢₂ hsz₂ hr
  have h2c : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ₂c =
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ₂ := by
    rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
    refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun W ↦ ?_
    have hw : BooleanFunction.pBiasedWeight (1 / 2 : ℝ) W =
        BooleanFunction.pBiasedWeight (1 / 2 : ℝ) Wᶜ := by
      simp only [BooleanFunction.pBiasedWeight_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← pow_add, Nat.add_sub_of_le (card_le_univ _)]
    change (if Wᶜ ∈ ℱ₂ then BooleanFunction.pBiasedWeight (1 / 2 : ℝ) W else 0) =
      if Wᶜ ∈ ℱ₂ then BooleanFunction.pBiasedWeight (1 / 2 : ℝ) Wᶜ else 0
    rw [hw]
  have hHalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInterPos : 0 < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (ℱ₁ ∩ ℱ₂c) := by
    have hU := BooleanFunction.pBiasedMeasure_le_one hHalf (ℱ₁ ∪ ℱ₂c)
    have hIE := BooleanFunction.pBiasedMeasure_union_add_inter (1 / 2 : ℝ) ℱ₁ ℱ₂c
    linarith
  have hne : (ℱ₁ ∩ ℱ₂c).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, BooleanFunction.pBiasedMeasure_empty] at hInterPos
    exact lt_irrefl _ hInterPos
  obtain ⟨W, ⟨A, hA, hAW⟩, ⟨B, hB, hBWc⟩⟩ := hne
  exact ⟨A, hA, B, hB, disjoint_compl_right.mono hAW hBWc⟩

/-- **Park–Pham disjointness lemma for `r`-spread families**: any two `r`-spread families of
subsets of cardinality at most `k` with `32 * (Nat.log 2 k + 1) ≤ r` admit a disjoint pair. -/
theorem exists_disjoint_of_isRSpread {α : Type*} [DecidableEq α]
    {k : ℕ} {r : ℝ} {𝒢₁ 𝒢₂ : Finset (Finset α)}
    (h𝒢₁ : 𝒢₁.IsRSpread r) (h𝒢₂ : 𝒢₂.IsRSpread r)
    (hsz₁ : ∀ A ∈ 𝒢₁, #A ≤ k) (hsz₂ : ∀ B ∈ 𝒢₂, #B ≤ k)
    (hr : 32 * (Nat.log 2 k + 1 : ℝ) ≤ r) :
    ∃ A ∈ 𝒢₁, ∃ B ∈ 𝒢₂, Disjoint A B := by
  let U : Finset α := (𝒢₁ ∪ 𝒢₂).biUnion id
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  have hlift_sp : ∀ {𝒢 : Finset (Finset α)}, 𝒢.IsRSpread r → (∀ A ∈ 𝒢, A ⊆ U) →
      (𝒢.image (liftSubtype U)).IsRSpread r := fun {𝒢} h𝒢 hU ↦ by
    have hinj : Set.InjOn (liftSubtype U) ↑𝒢 := fun A hA B hB hEq ↦ by
      rw [← map_liftSubtype (hU A (mem_coe.mp hA)), ← map_liftSubtype (hU B (mem_coe.mp hB)), hEq]
    refine ⟨h𝒢.1, h𝒢.2.1.image (liftSubtype U), fun X ↦ ?_⟩
    have hstar : #((𝒢.image (liftSubtype U)).starAt X) = #(𝒢.starAt (X.map emb)) := by
      refine card_nbij' (·.map emb) (liftSubtype U) ?_ ?_ ?_ ?_
      · intro P hP
        obtain ⟨hPm, hXP⟩ := mem_starAt.mp (mem_coe.mp hP)
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hPm
        dsimp only; rw [map_liftSubtype (hU A hA)]
        exact mem_coe.mpr (mem_starAt.mpr ⟨hA,
          map_liftSubtype (hU A hA) ▸ map_subset_map.mpr hXP⟩)
      · intro A hA; obtain ⟨hA𝒢, hXA⟩ := mem_starAt.mp (mem_coe.mp hA)
        exact mem_coe.mpr (mem_starAt.mpr ⟨mem_image_of_mem (liftSubtype U) hA𝒢,
          fun x hx ↦ mem_preimage.mpr (hXA (mem_map_of_mem emb hx))⟩)
      · intro P hP; obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_starAt.mp (mem_coe.mp hP)).1
        dsimp only; rw [map_liftSubtype (hU A hA)]
      · intro A hA; exact map_liftSubtype (hU A (mem_starAt.mp (mem_coe.mp hA)).1)
    rw [card_image_of_injOn hinj, hstar, ← card_map emb]; exact h𝒢.2.2 (X.map emb)
  have hU₁ : ∀ A ∈ 𝒢₁, A ⊆ U := fun A hA _x hx ↦ mem_biUnion.mpr ⟨A, mem_union_left 𝒢₂ hA, hx⟩
  have hU₂ : ∀ B ∈ 𝒢₂, B ⊆ U := fun B hB _x hx ↦ mem_biUnion.mpr ⟨B, mem_union_right 𝒢₁ hB, hx⟩
  obtain ⟨A', hA', B', hB', hAB'⟩ := exists_disjoint_of_isRSpread_finite
    (hlift_sp h𝒢₁ hU₁) (hlift_sp h𝒢₂ hU₂)
    (fun _A' hA' ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
      rw [← card_map emb, map_liftSubtype (hU₁ A hA)]; exact hsz₁ A hA)
    (fun _B' hB' ↦ by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
      rw [← card_map emb, map_liftSubtype (hU₂ B hB)]; exact hsz₂ B hB) hr
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  refine ⟨A, hA, B, hB, ?_⟩
  rw [← map_liftSubtype (hU₁ A hA), ← map_liftSubtype (hU₂ B hB)]
  exact disjoint_left.mpr fun _x hx₁ hx₂ ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx₁; obtain ⟨b, hb, hEq⟩ := mem_map.mp hx₂
    exact disjoint_left.mp hAB' ha (emb.injective hEq ▸ hb)

end ParkPhamDisjoint

/-! ### 4. Maximal heavy core extraction and Kupavskii's spread approximation theorem -/

section SpreadApproximation

/-- Maximal `r`-heavy core extraction: every nonempty `ℱ` has a core `B` with
`r⁻¹ ^ #B * #ℱ ≤ #(ℱ.starAt B)` and `r`-spread link `ℱ.linkAt B`. -/
theorem exists_max_heavy_core {α : Type*} [DecidableEq α]
    {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    ∃ B : Finset α,
      r⁻¹ ^ #B * (#ℱ : ℝ) ≤ (#(ℱ.starAt B) : ℝ) ∧
      (ℱ.starAt B).Nonempty ∧
      (ℱ.linkAt B).IsRSpread r := by
  let U : Finset α := ℱ.biUnion id
  let 𝒞 : Finset (Finset α) :=
    U.powerset.filter fun X ↦ r⁻¹ ^ #X * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ)
  obtain ⟨B, hBmem, hBmax⟩ := exists_max_image 𝒞 Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), by simp⟩⟩
  have hBheavy : r⁻¹ ^ #B * (#ℱ : ℝ) ≤ (#(ℱ.starAt B) : ℝ) := (mem_filter.mp hBmem).2
  have hℱpos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱ.card_pos
  have hBstar_ne : (ℱ.starAt B).Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro hemp
    have h0 : r⁻¹ ^ #B * (#ℱ : ℝ) ≤ 0 := by simpa [hemp] using hBheavy
    have hpos : 0 < r⁻¹ ^ #B * (#ℱ : ℝ) := mul_pos (pow_pos (inv_pos.mpr hr) #B) hℱpos
    linarith
  refine ⟨B, hBheavy, hBstar_ne, hr, by rw [← card_pos, card_linkAt]; exact hBstar_ne.card_pos,
    fun Y ↦ ?_⟩
  by_cases hY : Y = ∅
  · subst hY; simp
  · by_cases hdisj : Disjoint B Y
    · have hlt : #B < #(B ∪ Y) := by
        rw [card_union_of_disjoint hdisj]
        exact Nat.lt_add_of_pos_right (ne_empty_iff_nonempty.mp hY).card_pos
      have hle_BY : (#(ℱ.starAt (B ∪ Y)) : ℝ) ≤ r⁻¹ ^ #(B ∪ Y) * (#ℱ : ℝ) := by
        by_cases hsubU : B ∪ Y ⊆ U
        · have hnot : B ∪ Y ∉ 𝒞 := fun hm ↦ not_lt_of_ge (hBmax (B ∪ Y) hm) hlt
          simp only [𝒞, mem_filter, mem_powerset, hsubU, true_and, not_le] at hnot; exact hnot.le
        · have hemp : ℱ.starAt (B ∪ Y) = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦
            hsubU ((mem_starAt.mp hA).2.trans fun _x hx ↦
              mem_biUnion.mpr ⟨A, (mem_starAt.mp hA).1, hx⟩)
          rw [hemp, card_empty, Nat.cast_zero]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (Nat.cast_nonneg _)
      rw [card_starAt_linkAt_of_disjoint ℱ hdisj, card_linkAt]
      calc (#(ℱ.starAt (B ∪ Y)) : ℝ) ≤ r⁻¹ ^ #(B ∪ Y) * (#ℱ : ℝ) := hle_BY
        _ = r⁻¹ ^ #Y * (r⁻¹ ^ #B * (#ℱ : ℝ)) := by rw [card_union_of_disjoint hdisj, pow_add]; ring
        _ ≤ r⁻¹ ^ #Y * (#(ℱ.starAt B) : ℝ) :=
            mul_le_mul_of_nonneg_left hBheavy (pow_nonneg (inv_nonneg.mpr hr.le) #Y)
    · have hemp : (ℱ.linkAt B).starAt Y = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hdisj ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
      rw [hemp, card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) #Y) (Nat.cast_nonneg _)

private lemma spread_approx_iter {α : Type*} [DecidableEq α]
    {k q : ℕ} {R r : ℝ} {𝒜 ℱ : Finset (Finset α)}
    (h𝒜_le : ∀ A ∈ 𝒜, #A ≤ k) (h𝒜_sp : 𝒜.IsRSpread R) (hℱ_sub : ℱ ⊆ 𝒜)
    (hr_pos : 0 < r) (hrR : r < R) :
    ∀ (n : ℕ) (ℱc 𝒮 : Finset (Finset α)),
      #ℱc = n → ℱc ⊆ ℱ → (∀ B ∈ 𝒮, #B ≤ q) → ℱ \ ℱc ⊆ 𝒜.starUnion 𝒮 →
      (∀ B ∈ 𝒮, ∃ 𝒢 : Finset (Finset α),
        𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P B ∧ P ∪ B ∈ ℱ ∧ #P ≤ k) →
      ∃ 𝒮' ℱ' : Finset (Finset α),
        (∀ B ∈ 𝒮', #B ≤ q) ∧
        (∀ B ∈ 𝒮', ∃ 𝒢 : Finset (Finset α),
          𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P B ∧ P ∪ B ∈ ℱ ∧ #P ≤ k) ∧
        ℱ' ⊆ ℱ ∧ ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮' ∧ (#ℱ' : ℝ) ≤ (r / R) ^ (q + 1) * (#𝒜 : ℝ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ℱc 𝒮 hcard hℱc_sub h𝒮_le hcov hwit
    by_cases hemp : ℱc = ∅
    · subst hemp; refine ⟨𝒮, ∅, h𝒮_le, hwit, empty_subset ℱ, hcov, ?_⟩
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (div_nonneg hr_pos.le h𝒜_sp.1.le) _) (Nat.cast_nonneg _)
    · obtain ⟨B, hBheavy, hBstar_ne, hBlink_sp⟩ :=
        exists_max_heavy_core hr_pos (ne_empty_iff_nonempty.mp hemp)
      by_cases hBq : q + 1 ≤ #B
      · refine ⟨𝒮, ℱc, h𝒮_le, hwit, hℱc_sub, hcov, ?_⟩
        have hstep1 : r⁻¹ ^ #B * (#ℱc : ℝ) ≤ R⁻¹ ^ #B * (#𝒜 : ℝ) := hBheavy.trans
          ((by exact_mod_cast card_le_card (starAt_mono (hℱc_sub.trans hℱ_sub) B) :
            (#(ℱc.starAt B) : ℝ) ≤ (#(𝒜.starAt B) : ℝ)).trans (h𝒜_sp.2.2 B))
        have hstep2 : (#ℱc : ℝ) ≤ (r / R) ^ #B * (#𝒜 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hr_pos.le #B)
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul,
            ← mul_assoc, ← mul_pow, ← div_eq_mul_inv] at hmul; exact hmul
        exact hstep2.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (div_nonneg hr_pos.le h𝒜_sp.1.le)
            ((div_le_one h𝒜_sp.1).mpr hrR.le) hBq) (Nat.cast_nonneg _))
      · have hlt : #(ℱc \ ℱc.starAt B) < n := by
          have := hBstar_ne.card_pos; have := card_starAt_le_card ℱc B
          rw [card_sdiff_of_subset (starAt_subset ℱc B)]; omega
        refine ih _ hlt (ℱc \ ℱc.starAt B) (insert B 𝒮) rfl (sdiff_subset.trans hℱc_sub)
          (fun S hS ↦ (mem_insert.mp hS).elim (fun h ↦ by rw [h]; omega) (h𝒮_le S))
          (fun A hA ↦ by
            obtain ⟨hAℱ, hAnot⟩ := mem_sdiff.mp hA
            by_cases hAc : A ∈ ℱc
            · have hAstar : A ∈ ℱc.starAt B := by
                by_contra hns; exact hAnot (mem_sdiff.mpr ⟨hAc, hns⟩)
              exact mem_starUnion.mpr
                ⟨hℱ_sub hAℱ, B, mem_insert_self B 𝒮, (mem_starAt.mp hAstar).2⟩
            · exact starUnion_mono_right 𝒜 (subset_insert B 𝒮) (hcov (mem_sdiff.mpr ⟨hAℱ, hAc⟩)))
          fun S hS ↦ (mem_insert.mp hS).elim (fun hEq ↦ by
            rw [hEq]; refine ⟨ℱc.linkAt B, hBlink_sp, fun P hP ↦ ?_⟩
            obtain ⟨hdisj, hmem⟩ := mem_linkAt.mp hP
            exact ⟨hdisj, hℱc_sub hmem,
              (card_le_card subset_union_left).trans (h𝒜_le _ (hℱ_sub (hℱc_sub hmem)))⟩) (hwit S)

/-- **Kupavskii's spread approximation theorem**: for any `R`-spread family `𝒜` of sets of size at
most `k ≥ 1` and any `t`-intersecting subfamily `ℱ ⊆ 𝒜`, if `2 ^ 12 * log₂(2k) < r`, `2q ≤ r`,
and `r < R`, then there exist a `t`-intersecting core family `𝒮` of sets of size at most `q` and a
remainder `ℱ' ⊆ ℱ` such that `ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮` and `|ℱ'| ≤ (r / R)^(q + 1) * |𝒜|`. -/
theorem kupavskii_spread_approximation {α : Type*} [DecidableEq α]
    {k t q : ℕ} {R r : ℝ} {𝒜 ℱ : Finset (Finset α)}
    (hk : 1 ≤ k) (h𝒜_le : ∀ A ∈ 𝒜, #A ≤ k) (h𝒜_sp : 𝒜.IsRSpread R)
    (hℱ_sub : ℱ ⊆ 𝒜) (hℱ_int : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * k : ℝ) < r) (hr_q : 2 * (q : ℝ) ≤ r) (hrR : r < R) :
    ∃ 𝒮 ℱ' : Finset (Finset α),
      (𝒮 : Set (Finset α)).IsTIntersecting t ∧ (∀ S ∈ 𝒮, #S ≤ q) ∧ ℱ' ⊆ ℱ ∧
      ℱ \ ℱ' ⊆ 𝒜.starUnion 𝒮 ∧ (#ℱ' : ℝ) ≤ (r / R) ^ (q + 1) * (#𝒜 : ℝ) := by
  have hlog_ge : (Nat.log 2 k + 1 : ℝ) ≤ Real.logb 2 (2 * k : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 k + 1) ≤ (2 * k : ℝ) := by
      rw [pow_succ']
      have : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      linarith
    have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 k + 1)) = (Nat.log 2 k + 1 : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_cast
    rw [← h1]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
  have hm_pos : (0 : ℝ) < (Nat.log 2 k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 k)
  have hr_half : 32 * (Nat.log 2 k + 1 : ℝ) ≤ r / 2 := by
    linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num]
  have hr_pos : 0 < r := by linarith
  obtain ⟨𝒮, ℱ', h𝒮_le, hwit, hℱ'_sub, hcov, hcard⟩ :=
    spread_approx_iter h𝒜_le h𝒜_sp hℱ_sub hr_pos hrR #ℱ ℱ ∅ rfl Subset.rfl
      (by simp) (by simp) (by simp)
  refine ⟨𝒮, ℱ', ?_, h𝒮_le, hℱ'_sub, hcov, hcard⟩
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨𝒢₁, h𝒢₁_sp, h𝒢₁_prop⟩ := hwit B₁ hB₁; obtain ⟨𝒢₂, h𝒢₂_sp, h𝒢₂_prop⟩ := hwit B₂ hB₂
  have hfilt_sp : ∀ {𝒢 : Finset (Finset α)}, 𝒢.IsRSpread r → ∀ (C : Finset α), #C ≤ q →
      (𝒢.filter (fun P ↦ Disjoint P C)).IsRSpread (r / 2) := fun {𝒢} h𝒢 C hC ↦ by
    let 𝒢' := 𝒢.filter (fun P ↦ Disjoint P C)
    have hdiff_sub : 𝒢 \ 𝒢' ⊆ C.biUnion (fun x ↦ 𝒢.starAt {x}) := fun P hP ↦ by
      obtain ⟨hP𝒢, hPnot⟩ := mem_sdiff.mp hP
      obtain ⟨x, hxP, hxC⟩ := not_disjoint_iff.mp fun hd ↦ hPnot (mem_filter.mpr ⟨hP𝒢, hd⟩)
      exact mem_biUnion.mpr ⟨x, hxC, mem_starAt.mpr ⟨hP𝒢, singleton_subset_iff.mpr hxP⟩⟩
    have hdiff_le : (#(𝒢 \ 𝒢') : ℝ) ≤ (1 / 2 : ℝ) * (#𝒢 : ℝ) := by
      have hsum : (#(𝒢 \ 𝒢') : ℝ) ≤ (#C : ℝ) * r⁻¹ * (#𝒢 : ℝ) := calc
        (#(𝒢 \ 𝒢') : ℝ) ≤ ∑ x ∈ C, (#(𝒢.starAt {x}) : ℝ) := by
          exact_mod_cast (card_le_card hdiff_sub).trans card_biUnion_le
        _ ≤ ∑ _x ∈ C, (r⁻¹ * (#𝒢 : ℝ)) := sum_le_sum fun x _ ↦ by simpa using h𝒢.2.2 {x}
        _ = (#C : ℝ) * r⁻¹ * (#𝒢 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      have hC_le : (#C : ℝ) ≤ (q : ℝ) := by exact_mod_cast hC
      have hCr : (#C : ℝ) * r⁻¹ ≤ 1 / 2 := calc
        (#C : ℝ) * r⁻¹ ≤ (r / 2) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr_pos.le)
        _ = 1 / 2 := by field_simp
      exact hsum.trans (mul_le_mul_of_nonneg_right hCr (Nat.cast_nonneg _))
    have hadd : (#(𝒢 \ 𝒢') : ℝ) + (#𝒢' : ℝ) = (#𝒢 : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ 𝒢)
    have hpos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢.2.1.card_pos
    exact h𝒢.half_subfamily (filter_subset _ 𝒢)
      (card_pos.mp (by exact_mod_cast (show (0 : ℝ) < (#𝒢' : ℝ) by linarith))) (by linarith)
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩ := exists_disjoint_of_isRSpread
    (hfilt_sp h𝒢₁_sp B₂ (h𝒮_le B₂ hB₂)) (hfilt_sp h𝒢₂_sp B₁ (h𝒮_le B₁ hB₁))
    (fun P hP ↦ (h𝒢₁_prop P (mem_filter.mp hP).1).2.2)
    (fun P hP ↦ (h𝒢₂_prop P (mem_filter.mp hP).1).2.2) hr_half
  obtain ⟨hP₁𝒢, hP₁B₂⟩ := mem_filter.mp hP₁; obtain ⟨hP₂𝒢, hP₂B₁⟩ := mem_filter.mp hP₂
  have hEq : (P₁ ∪ B₁) ∩ (P₂ ∪ B₂) = B₁ ∩ B₂ := by
    ext x; simp only [mem_inter, mem_union]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩⟩
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact (disjoint_left.mp hP₁₂ h1 h2).elim
    · exact (disjoint_left.mp hP₁B₂ h1 h2).elim
    · exact (disjoint_left.mp hP₂B₁ h2 h1).elim
    · exact ⟨h1, h2⟩
  rw [← hEq]; exact hℱ_int (h𝒢₁_prop P₁ hP₁𝒢).2.1 (h𝒢₂_prop P₂ hP₂𝒢).2.1

end SpreadApproximation

/-! ### 5. Katona's unconditional `c`-shadow cardinality bound -/

section KatonaCShadowCard

private lemma choose_mono_le_half {m a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ m) :
    m.choose a ≤ m.choose b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans ?_
      exact Nat.le_of_mul_le_mul_right
        (Nat.choose_succ_right_eq m b ▸ Nat.mul_le_mul_left _ (by omega)) (Nat.succ_pos b)

private lemma choose_le_choose_of_le_of_add_le {m a b : ℕ} (hab : a ≤ b) (hadd : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  by_cases hb : 2 * b ≤ m
  · exact choose_mono_le_half hab hb
  · rw [← Nat.choose_symm (by omega : b ≤ m)]; exact choose_mono_le_half (by omega) (by omega)

private lemma card_le_choose_sub_fin :
    ∀ (m i c : ℕ), c ≤ i → ∀ (𝒜 : Finset (Finset (Fin m))),
      (𝒜 : Set (Finset (Fin m))).Sized i →
      (𝒜 : Set (Finset (Fin m))).IsTIntersecting c →
      #𝒜 ≤ m.choose (i - c) := by
  intro m; induction m with
  | zero =>
    intro i c hci 𝒜 hsz _
    by_cases hi : i = 0
    · subst hi; rw [show c = 0 by omega]; simpa using card_le_univ 𝒜
    · have hemp : 𝒜 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦
        hi ((show #A = 0 by simpa using card_le_univ A) ▸ (hsz hA).symm)
      simp [hemp]
  | succ m ih =>
    intro i c hci 𝒜 hsz hint
    by_cases hc0 : c = 0
    · subst hc0; rw [Nat.sub_zero]
      simpa using card_le_card (show 𝒜 ⊆ (Finset.univ : Finset (Fin (m + 1))).powersetCard i from
        fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩)
    by_cases hic : i = c
    · subst hic; rw [Nat.sub_self, Nat.choose_zero_right]
      exact card_le_one.mpr fun A hA B hB ↦
        (eq_of_subset_of_card_le inter_subset_left (by rw [hsz hA]; exact hint hA hB)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by rw [hsz hB]; exact hint hA hB))
    by_cases hm : m + 1 ≤ 2 * i - c
    · by_cases hmi : m + 1 < i
      · have hemp : 𝒜 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          have hle := card_le_univ A; rw [Fintype.card_fin, hsz hA] at hle; omega
        simp [hemp]
      · have h1 : #𝒜 ≤ (m + 1).choose i := by
          simpa using card_le_card (show 𝒜 ⊆ (Finset.univ : Finset (Fin (m + 1))).powersetCard i
            from fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩)
        rw [← Nat.choose_symm (by omega : i ≤ m + 1)] at h1
        exact h1.trans (choose_le_choose_of_le_of_add_le (by omega) (by omega))
    · obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒint, -⟩ := exists_leftCompressed 𝒜
      have hszℒ := hℒsz i hsz; have hintℒ := hℒint c hint
      let emb : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
      let ℒ₀ : Finset (Finset (Fin m)) := Finset.univ.filter fun A ↦ A.map emb ∈ ℒ
      let ℒ₁ : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun A ↦ insert (Fin.last m) (A.map emb) ∈ ℒ
      have hnotLast : ∀ A : Finset (Fin m), Fin.last m ∉ A.map emb := fun A hmem ↦ by
        obtain ⟨x, -, hx⟩ := mem_map.mp hmem; exact (Fin.castSucc_lt_last x).ne hx
      have hpre : ∀ {B : Finset (Fin (m + 1))}, Fin.last m ∉ B →
          (B.preimage emb (fun _ _ _ _ h ↦ emb.injective h)).map emb = B := fun hBlast ↦ by
        ext x; simp only [mem_map]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mem_preimage.mp hy, fun hx ↦ ?_⟩
        have hne : x ≠ Fin.last m := fun heq ↦ hBlast (heq ▸ hx)
        exact ⟨x.castPred hne, mem_preimage.mpr (by simpa [emb] using hx), by simp [emb]⟩
      have hcard₀ : #ℒ₀ = #(ℒ.filter (fun B ↦ Fin.last m ∉ B)) := by
        refine card_nbij (·.map emb)
          (fun A hA ↦ mem_coe.mpr (mem_filter.mpr
            ⟨(mem_filter.mp (mem_coe.mp hA)).2, hnotLast A⟩))
          (fun _ _ _ _ hEq ↦ map_injective emb hEq) fun B hB ↦ ?_
        obtain ⟨hBℒ, hBlast⟩ := mem_filter.mp (mem_coe.mp hB)
        exact ⟨B.preimage emb (fun _ _ _ _ h ↦ emb.injective h),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hpre hBlast).symm ▸ hBℒ⟩), hpre hBlast⟩
      have hcard₁ : #ℒ₁ = #(ℒ.filter (fun B ↦ Fin.last m ∈ B)) := by
        refine card_nbij (fun A ↦ insert (Fin.last m) (A.map emb))
          (fun A hA ↦ mem_coe.mpr (mem_filter.mpr
            ⟨(mem_filter.mp (mem_coe.mp hA)).2, mem_insert_self _ _⟩))
          (fun A _ B _ hEq ↦ by
            have h1 := congrArg (·.erase (Fin.last m)) hEq
            rw [erase_insert (hnotLast A), erase_insert (hnotLast B)] at h1
            exact map_injective emb h1) fun B hB ↦ ?_
        obtain ⟨hBℒ, hBlast⟩ := mem_filter.mp (mem_coe.mp hB)
        have hAB : insert (Fin.last m)
            (((B.erase (Fin.last m)).preimage emb (fun _ _ _ _ h ↦ emb.injective h)).map emb) =
            B := by rw [hpre (notMem_erase _ _), insert_erase hBlast]
        exact ⟨(B.erase (Fin.last m)).preimage emb (fun _ _ _ _ h ↦ emb.injective h),
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hAB.symm ▸ hBℒ⟩), hAB⟩
      have hℒsplit : #ℒ = #ℒ₀ + #ℒ₁ := by
        have h := card_filter_add_card_filter_not (s := ℒ) (fun B ↦ Fin.last m ∈ B)
        omega
      have hsz₀ : (ℒ₀ : Set (Finset (Fin m))).Sized i := fun A hA ↦ by
        simpa using hszℒ (mem_filter.mp hA).2
      have hint₀ : (ℒ₀ : Set (Finset (Fin m))).IsTIntersecting c := fun A hA B hB ↦ by
        have h := hintℒ (mem_filter.mp hA).2 (mem_filter.mp hB).2; rwa [← map_inter, card_map] at h
      have hsz₁ : (ℒ₁ : Set (Finset (Fin m))).Sized (i - 1) := fun A hA ↦ by
        have h := hszℒ (mem_filter.mp hA).2; rw [card_insert_of_notMem (hnotLast A), card_map] at h
        omega
      have hint₁ : (ℒ₁ : Set (Finset (Fin m))).IsTIntersecting c := fun A hA B hB ↦ by
        have hA' := (mem_filter.mp hA).2; have hB' := (mem_filter.mp hB).2
        by_contra hlt; push Not at hlt
        have hge : c ≤ #(A ∩ B) + 1 := by
          have h := hintℒ hA' hB'
          rwa [← insert_inter_distrib, ← map_inter, card_insert_of_notMem (hnotLast (A ∩ B)),
            card_map] at h
        have hunion : #(A ∪ B) < m := by
          have h1 := card_union_add_card_inter A B; rw [hsz₁ hA, hsz₁ hB] at h1; omega
        obtain ⟨y, hy⟩ := card_pos.mp (by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega :
          0 < #((Finset.univ : Finset (Fin m)) \ (A ∪ B)))
        have hyA : y ∉ A := fun h ↦ (mem_sdiff.mp hy).2 (mem_union_left B h)
        have hyB : y ∉ B := fun h ↦ (mem_sdiff.mp hy).2 (mem_union_right A h)
        have hylt : emb y < Fin.last m := Fin.castSucc_lt_last y
        have hyA' : emb y ∉ insert (Fin.last m) (A.map emb) := by
          simp only [mem_insert, mem_map, not_or, not_exists, not_and]
          exact ⟨hylt.ne, fun x hx hEq ↦ hyA (emb.injective hEq ▸ hx)⟩
        have hA'' : insert (emb y) (A.map emb) ∈ ℒ := by
          have hmem : insert (Fin.last m) (A.map emb) ∈ coordShift (emb y) (Fin.last m) ℒ := by
            rwa [hℒcomp (emb y) (Fin.last m) hylt]
          rcases mem_coordShift.mp hmem with ⟨_, hfix⟩ | ⟨hnot, _⟩
          · simpa [erase_insert (hnotLast A)] using hfix hyA' (mem_insert_self _ _)
          · exact (hnot hA').elim
        have hInterEq : insert (emb y) (A.map emb) ∩ insert (Fin.last m) (B.map emb) =
            (A ∩ B).map emb := by
          ext z; simp only [mem_inter, mem_insert, mem_map]
          refine ⟨?_, fun ⟨x, hx, hxz⟩ ↦ ⟨Or.inr ⟨x, hx.1, hxz⟩, Or.inr ⟨x, hx.2, hxz⟩⟩⟩
          rintro ⟨rfl | ⟨x, hxA, rfl⟩, h2 | ⟨w, hwB, hw⟩⟩
          · exact (hylt.ne h2).elim
          · exact (hyB (emb.injective hw ▸ hwB)).elim
          · exact ((Fin.castSucc_lt_last x).ne h2).elim
          · exact ⟨x, ⟨hxA, emb.injective hw ▸ hwB⟩, rfl⟩
        have hc_le := hintℒ hA'' hB'; rw [hInterEq, card_map] at hc_le; omega
      have h0 := ih i c hci ℒ₀ hsz₀ hint₀; have h1 := ih (i - 1) c (by omega) ℒ₁ hsz₁ hint₁
      have hchoose : m.choose (i - 1 - c) + m.choose (i - c) = (m + 1).choose (i - c) := by
        rw [show i - c = (i - 1 - c) + 1 by omega, Nat.choose_succ_succ]
      rw [← hℒcard, hℒsplit]; omega

/-- **Katona's unconditional `c`-shadow cardinality bound**: every `i`-uniform `c`-intersecting
family (`c ≤ i`) on a finite ground type `α` has cardinality at most
`(Fintype.card α).choose (i - c)`. -/
theorem card_le_choose_sub_of_sized_isTIntersecting_all {α : Type*} [Fintype α] [DecidableEq α]
    {i c : ℕ} (hci : c ≤ i) {𝒜 : Finset (Finset α)}
    (hsz : (𝒜 : Set (Finset α)).Sized i) (hint : (𝒜 : Set (Finset α)).IsTIntersecting c) :
    #𝒜 ≤ (Fintype.card α).choose (i - c) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← card_image_of_injective 𝒜 (map_injective e.toEmbedding)]
  exact card_le_choose_sub_fin (Fintype.card α) i c hci (𝒜.image (·.map e.toEmbedding))
    (fun _B hB ↦ by obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; rw [card_map, hsz hA])
    (fun _B₁ hB₁ _B₂ hB₂ ↦ by
      obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
      rw [← map_inter, card_map]; exact hint hA₁ hA₂)

end KatonaCShadowCard

/-! ### 6. Kupavskii's nontrivial core theorem -/

section NontrivialCores

private lemma card_gt_t_of_isNontriviallyTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {𝒮 : Finset (Finset α)} (h𝒮 : 𝒮.IsNontriviallyTIntersecting t)
    {B : Finset α} (hB : B ∈ 𝒮) : t + 1 ≤ #B := by
  have hge : t ≤ #B := by simpa using h𝒮.1 hB hB
  by_contra hlt
  have hsub : B ⊆ 𝒮.inf id := Finset.le_inf fun C hC ↦ by
    have hBC : t ≤ #(B ∩ C) := h𝒮.1 hB hC
    have hEq : B ∩ C = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hEq ▸ inter_subset_right
  have := card_le_card hsub; have := h𝒮.2; omega

private lemma reduce_nontrivial_cores {α : Type*} [Fintype α] [DecidableEq α]
    {t q : ℕ} (hq : 2 ≤ q) (𝒜 : Finset (Finset α)) :
    ∀ (n : ℕ) (𝒮 : Finset (Finset α)),
      #𝒮 = n → 𝒮.Nonempty → 𝒮.IsNontriviallyTIntersecting t → (∀ B ∈ 𝒮, #B ≤ q) →
      ∃ 𝒮' : Finset (Finset α),
        𝒮'.Nonempty ∧ 𝒮'.IsNontriviallyTIntersecting t ∧ (∀ B ∈ 𝒮', #B ≤ q) ∧
        𝒜.starUnion 𝒮 ⊆ 𝒜.starUnion 𝒮' ∧ IsAntichain (· ⊆ ·) (𝒮' : Set (Finset α)) ∧
        (∀ X : Finset α, X ∉ 𝒮' → ∀ 𝒢 ⊆ 𝒮'.linkAt X, ¬ 𝒢.IsRSpread ((q : ℝ) + 1)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒮 hcard hne hnontriv hle
    by_cases hanti : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset α))
    · by_cases hsp : ∃ X : Finset α, X ∉ 𝒮 ∧ ∃ 𝒢 ⊆ 𝒮.linkAt X, 𝒢.IsRSpread ((q : ℝ) + 1)
      · obtain ⟨X, hXnot, 𝒢, h𝒢sub, h𝒢sp⟩ := hsp
        set r₀ : ℝ := (q : ℝ) + 1
        have hr₀_pos : 0 < r₀ := by positivity
        have h𝒢_card : 2 ≤ #𝒢 := by
          obtain ⟨P₀, hP₀⟩ := h𝒢sp.2.1
          have hP₀ne : P₀.Nonempty := by
            by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp] at hP₀
            exact hXnot (by simpa using (mem_linkAt.mp (h𝒢sub hP₀)).2)
          obtain ⟨x, hx⟩ := hP₀ne
          have h1 : (1 : ℝ) ≤ (#(𝒢.starAt {x}) : ℝ) := by
            exact_mod_cast (Finset.Nonempty.card_pos
              ⟨P₀, mem_starAt.mpr ⟨hP₀, singleton_subset_iff.mpr hx⟩⟩)
          have h2 : (#(𝒢.starAt {x}) : ℝ) ≤ r₀⁻¹ * (#𝒢 : ℝ) := by simpa using h𝒢sp.2.2 {x}
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have h3 : (3 : ℝ) ≤ (#𝒢 : ℝ) := by
            have := mul_le_mul_of_nonneg_left (h1.trans h2) hr₀_pos.le
            rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hr₀_pos.ne', one_mul] at this; linarith
          have : (3 : ℕ) ≤ #𝒢 := by exact_mod_cast h3
          omega
        have hstar_card : 2 ≤ #(𝒮.starAt X) := by
          rw [← card_linkAt]; exact h𝒢_card.trans (card_le_card h𝒢sub)
        have hlt : #(insert X (𝒮 \ 𝒮.starAt X)) < n := by
          have := card_insert_le X (𝒮 \ 𝒮.starAt X)
          have := card_sdiff_of_subset (starAt_subset 𝒮 X)
          have := card_starAt_le_card 𝒮 X; omega
        have hX_le : #X ≤ q := by
          obtain ⟨P₀, hP₀⟩ := h𝒢sp.2.1
          exact (card_le_card subset_union_right).trans (hle _ (mem_linkAt.mp (h𝒢sub hP₀)).2)
        have hX_int : ∀ B ∈ 𝒮, t ≤ #(X ∩ B) := fun B hB ↦ by
          have hex : ∃ P ∈ 𝒢, Disjoint P B := by
            by_contra hall; push Not at hall
            have hsub : 𝒢 ⊆ B.biUnion (fun x ↦ 𝒢.starAt {x}) := fun P hP ↦ by
              obtain ⟨x, hxP, hxB⟩ := not_disjoint_iff.mp (hall P hP)
              exact mem_biUnion.mpr ⟨x, hxB, mem_starAt.mpr ⟨hP, singleton_subset_iff.mpr hxP⟩⟩
            have hcard_pos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢sp.2.1.card_pos
            have hle_sum : (#𝒢 : ℝ) ≤ (#B : ℝ) * r₀⁻¹ * (#𝒢 : ℝ) := calc
              (#𝒢 : ℝ) ≤ ∑ x ∈ B, (#(𝒢.starAt {x}) : ℝ) := by
                exact_mod_cast (card_le_card hsub).trans card_biUnion_le
              _ ≤ ∑ _x ∈ B, (r₀⁻¹ * (#𝒢 : ℝ)) :=
                sum_le_sum fun x _ ↦ by simpa using h𝒢sp.2.2 {x}
              _ = (#B : ℝ) * r₀⁻¹ * (#𝒢 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
            have hB_le : (#B : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle B hB
            have hdiv_lt : (#B : ℝ) * r₀⁻¹ < 1 := by
              rw [← div_eq_mul_inv, div_lt_one hr₀_pos]; linarith
            nlinarith
          obtain ⟨P, hP𝒢, hPB⟩ := hex
          have hEq : (P ∪ X) ∩ B = X ∩ B := by
            ext y; simp only [mem_inter, mem_union]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun hP ↦ disjoint_left.mp hPB hP h2, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
          rw [← hEq]; exact hnontriv.1 (mem_linkAt.mp (h𝒢sub hP𝒢)).2 hB
        have h𝒮₁_nontriv : (insert X (𝒮 \ 𝒮.starAt X)).IsNontriviallyTIntersecting t := by
          refine ⟨fun A hA B hB ↦ ?_, ?_⟩
          · rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB with rfl | hB'
            · obtain ⟨B₀, hB₀⟩ := hne
              rw [inter_self]; exact (hX_int B₀ hB₀).trans (card_le_card inter_subset_left)
            · exact hX_int B (mem_sdiff.mp hB').1
            · rw [inter_comm]; exact hX_int A (mem_sdiff.mp hA').1
            · exact hnontriv.1 (mem_sdiff.mp hA').1 (mem_sdiff.mp hB').1
          · exact (card_le_card (Finset.le_inf fun S hS ↦ by
              by_cases hXS : X ⊆ S
              · exact (Finset.inf_le (mem_insert_self X _)).trans hXS
              · exact Finset.inf_le (mem_insert_of_mem (mem_sdiff.mpr
                  ⟨hS, fun h ↦ hXS (mem_starAt.mp h).2⟩)))).trans_lt hnontriv.2
        have hcov : 𝒜.starUnion 𝒮 ⊆ 𝒜.starUnion (insert X (𝒮 \ 𝒮.starAt X)) := fun F hF ↦ by
          obtain ⟨hF𝒜, S, hS, hSF⟩ := mem_starUnion.mp hF
          by_cases hXS : X ⊆ S
          · exact mem_starUnion.mpr ⟨hF𝒜, X, mem_insert_self X _, hXS.trans hSF⟩
          · exact mem_starUnion.mpr ⟨hF𝒜, S, mem_insert_of_mem (mem_sdiff.mpr
              ⟨hS, fun h ↦ hXS (mem_starAt.mp h).2⟩), hSF⟩
        obtain ⟨𝒮', h1, h2, h3, h4, h5, h6⟩ :=
          ih _ hlt (insert X (𝒮 \ 𝒮.starAt X)) rfl ⟨X, mem_insert_self _ _⟩ h𝒮₁_nontriv
            (fun S hS ↦ (mem_insert.mp hS).elim (fun h ↦ h ▸ hX_le)
              (fun h ↦ hle S (mem_sdiff.mp h).1))
        exact ⟨𝒮', h1, h2, h3, hcov.trans h4, h5, h6⟩
      · push Not at hsp; exact ⟨𝒮, hne, hnontriv, hle, Subset.rfl, hanti, hsp⟩
    · have hex : ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A ≠ B ∧ A ⊆ B := by
        by_contra h; push Not at h
        exact hanti fun A hA B hB hne' hsub ↦ h A hA B hB hne' hsub
      obtain ⟨A, hA, B, hB, hABne, hABsub⟩ := hex
      have hA₁ : A ∈ 𝒮.erase B := mem_erase.mpr ⟨hABne, hA⟩
      have h𝒮₁_nontriv : (𝒮.erase B).IsNontriviallyTIntersecting t :=
        ⟨fun U hU V hV ↦ hnontriv.1 (mem_of_mem_erase hU) (mem_of_mem_erase hV),
          (card_le_card (Finset.le_inf fun S hS ↦ by
            by_cases hSB : S = B
            · subst hSB; exact (Finset.inf_le hA₁).trans hABsub
            · exact Finset.inf_le (mem_erase.mpr ⟨hSB, hS⟩))).trans_lt hnontriv.2⟩
      have hcov : 𝒜.starUnion 𝒮 ⊆ 𝒜.starUnion (𝒮.erase B) := fun F hF ↦ by
        obtain ⟨hF𝒜, S, hS, hSF⟩ := mem_starUnion.mp hF
        by_cases hSB : S = B
        · subst hSB; exact mem_starUnion.mpr ⟨hF𝒜, A, hA₁, hABsub.trans hSF⟩
        · exact mem_starUnion.mpr ⟨hF𝒜, S, mem_erase.mpr ⟨hSB, hS⟩, hSF⟩
      obtain ⟨𝒮', h1, h2, h3, h4, h5, h6⟩ :=
        ih _ (hcard ▸ card_erase_lt_of_mem hB) (𝒮.erase B) rfl ⟨A, hA₁⟩ h𝒮₁_nontriv
          (fun S hS ↦ hle S (mem_of_mem_erase hS))
      exact ⟨𝒮', h1, h2, h3, hcov.trans h4, h5, h6⟩

private lemma card_le_pow_of_no_spread_link {α : Type*} [DecidableEq α]
    {k : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) {ℋ : Finset (Finset α)}
    (hsz : (ℋ : Set (Finset α)).Sized k)
    (hno : ∀ Y : Finset α, #Y < k → ∀ 𝒢 ⊆ ℋ.linkAt Y, ¬ 𝒢.IsRSpread r₀) :
    (#ℋ : ℝ) ≤ r₀ ^ k := by
  by_contra hgt; push Not at hgt
  have hne : ℋ.Nonempty := card_pos.mp (by exact_mod_cast (pow_pos hr₀ k).trans hgt)
  obtain ⟨Y, hYheavy, ⟨A₀, hA₀⟩, hYsp⟩ := exists_max_heavy_core hr₀ hne
  have hYle : #Y ≤ k := (card_le_card (mem_starAt.mp hA₀).2).trans_eq (hsz (mem_starAt.mp hA₀).1)
  by_cases hYk : #Y = k
  · have hstar_le : #(ℋ.starAt Y) ≤ 1 := card_le_one.mpr fun A hA B hB ↦
      (eq_of_subset_of_card_le (mem_starAt.mp hA).2
        (by rw [hsz (mem_starAt.mp hA).1, hYk])).symm.trans
        (eq_of_subset_of_card_le (mem_starAt.mp hB).2 (by rw [hsz (mem_starAt.mp hB).1, hYk]))
    have h1 : r₀⁻¹ ^ k * (#ℋ : ℝ) ≤ 1 := (hYk ▸ hYheavy).trans (by exact_mod_cast hstar_le)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr₀.le k)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr₀.ne', one_pow, one_mul, mul_one] at h2
    linarith
  · exact hno Y (by omega) (ℋ.linkAt Y) Subset.rfl hYsp

private lemma card_starAt_layer_le_pow {α : Type*} [DecidableEq α]
    {j : ℕ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀) {𝒮 : Finset (Finset α)}
    (hanti : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset α)))
    (hno : ∀ X : Finset α, X ∉ 𝒮 → ∀ 𝒢 ⊆ 𝒮.linkAt X, ¬ 𝒢.IsRSpread r₀)
    (X : Finset α) :
    (#((𝒮.filter (fun B ↦ #B = j)).starAt X) : ℝ) ≤ r₀ ^ (j - #X) := by
  by_cases hXj : #X < j
  · rw [← card_linkAt]
    refine card_le_pow_of_no_spread_link (lt_of_lt_of_le zero_lt_one hr₀)
      (fun P hP ↦ by
        obtain ⟨hd, hm⟩ := mem_linkAt.mp hP
        have hc := (mem_filter.mp hm).2; rw [card_union_of_disjoint hd] at hc; omega)
      fun Y hY 𝒢 h𝒢sub h𝒢sp ↦ ?_
    obtain ⟨P₀, hP₀⟩ := h𝒢sp.2.1; obtain ⟨_, hP₀YX⟩ := mem_linkAt.mp (h𝒢sub hP₀)
    obtain ⟨hPY_X, hP₀mem⟩ := mem_linkAt.mp hP₀YX
    have hXY_disj : Disjoint X Y := (hPY_X.mono_left subset_union_right).symm
    have hswap : ∀ P : Finset α, P ∪ Y ∪ X = P ∪ (X ∪ Y) := fun P ↦ by
      ext z; simp [or_comm, or_assoc]
    have hXY_notMem : X ∪ Y ∉ 𝒮 := fun hmem ↦ by
      have hfull : P₀ ∪ (X ∪ Y) ∈ 𝒮 := hswap P₀ ▸ (mem_filter.mp hP₀mem).1
      have hne : X ∪ Y ≠ P₀ ∪ (X ∪ Y) := fun hEq ↦ by
        have h1 : #(X ∪ Y) < j := by rw [card_union_of_disjoint hXY_disj]; omega
        have h2 : #(P₀ ∪ (X ∪ Y)) = j := hswap P₀ ▸ (mem_filter.mp hP₀mem).2
        rw [hEq] at h1; omega
      exact hanti hmem hfull hne subset_union_right
    refine hno (X ∪ Y) hXY_notMem 𝒢 (fun P hP ↦ ?_) h𝒢sp
    obtain ⟨hPY, hPYX⟩ := mem_linkAt.mp (h𝒢sub hP); obtain ⟨hPY_disjX, hPmem⟩ := mem_linkAt.mp hPYX
    exact mem_linkAt.mpr ⟨disjoint_union_right.mpr
      ⟨hPY_disjX.mono_left subset_union_left, hPY⟩, hswap P ▸ (mem_filter.mp hPmem).1⟩
  · rw [show j - #X = 0 by omega, pow_zero]
    have hle1 : #((𝒮.filter (fun B ↦ #B = j)).starAt X) ≤ 1 := card_le_one.mpr fun A hA B hB ↦ by
      obtain ⟨hA', hXA⟩ := mem_starAt.mp hA; obtain ⟨hB', hXB⟩ := mem_starAt.mp hB
      have := (mem_filter.mp hA').2; have := (mem_filter.mp hB').2
      have := card_le_card hXA; have := card_le_card hXB
      exact (eq_of_subset_of_card_le hXA (by omega)).symm.trans
        (eq_of_subset_of_card_le hXB (by omega))
    exact_mod_cast hle1

private lemma card_layer_one_le {α : Type*} [Fintype α] [DecidableEq α]
    {t q : ℕ} (htq : t + 1 ≤ q) {𝒮 : Finset (Finset α)}
    (hnontriv : 𝒮.IsNontriviallyTIntersecting t) (hle : ∀ B ∈ 𝒮, #B ≤ q) :
    #(𝒮.filter (fun B ↦ #B = t + 1)) ≤ q + 1 := by
  set 𝒮₁ := 𝒮.filter (fun B ↦ #B = t + 1)
  have hlt_inter : ∀ {T B : Finset α}, #T = t → ¬ T ⊆ B → #(T ∩ B) < t := fun hT hnot ↦
    hT ▸ card_lt_card (inter_subset_left.ssubset_of_ne fun hEq ↦ hnot (hEq ▸ inter_subset_right))
  have hstep : ∀ {T B : Finset α}, #T = t → #B = t + 1 → T ⊆ B →
      ∃ x, x ∈ B ∧ x ∉ T ∧ insert x T = B := fun {T B} hT hB hTB ↦ by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_sdiff_of_subset hTB]; omega : 0 < #(B \ T))
    obtain ⟨hxB, hxT⟩ := mem_sdiff.mp hx
    exact ⟨x, hxB, hxT, eq_of_subset_of_card_le (insert_subset hxB hTB)
      (by rw [card_insert_of_notMem hxT, hT, hB])⟩
  by_cases htriv : (𝒮₁ : Set (Finset α)).IsTriviallyTIntersecting t
  · obtain ⟨T, hTcard, hTsub⟩ := htriv
    have hex : ∃ Bstar ∈ 𝒮, ¬ T ⊆ Bstar := by
      by_contra hall; push Not at hall
      exact hnontriv.not_isTriviallyTIntersecting ⟨T, hTcard, fun F hF ↦ hall F hF⟩
    obtain ⟨Bstar, hBstar, hnotT⟩ := hex
    have hTB_lt := hlt_inter hTcard hnotT
    have hsub : 𝒮₁ ⊆ Bstar.image (fun x ↦ insert x T) := fun B hB ↦ by
      obtain ⟨x, -, -, hBeq⟩ := hstep hTcard (mem_filter.mp hB).2 (hTsub hB)
      have hxBstar : x ∈ Bstar := by
        by_contra hxnot
        have hge : t ≤ #(B ∩ Bstar) := hnontriv.1 (mem_filter.mp hB).1 hBstar
        rw [← hBeq, insert_inter_of_notMem hxnot] at hge; omega
      exact mem_image.mpr ⟨x, hxBstar, hBeq⟩
    exact ((card_le_card hsub).trans card_image_le).trans ((hle Bstar hBstar).trans (Nat.le_succ q))
  · by_cases hcard2 : #𝒮₁ ≤ 1
    · omega
    · obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := one_lt_card.mp (by omega : 1 < #𝒮₁)
      have hB₁c : #B₁ = t + 1 := (mem_filter.mp hB₁).2
      have hB₂c : #B₂ = t + 1 := (mem_filter.mp hB₂).2
      let T := B₁ ∩ B₂
      have hTcard : #T = t := by
        have hge : t ≤ #(B₁ ∩ B₂) := hnontriv.1 (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1
        have hlt : #(B₁ ∩ B₂) < t + 1 := hB₁c ▸ card_lt_card (inter_subset_left.ssubset_of_ne
          fun hEq ↦ hne12 (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by omega)))
        change #(B₁ ∩ B₂) = t; omega
      have hUcard : #(B₁ ∪ B₂) = t + 2 := by
        have := card_union_add_card_inter B₁ B₂; have : #(B₁ ∩ B₂) = t := hTcard; omega
      have hex3 : ∃ B₃ ∈ 𝒮₁, ¬ T ⊆ B₃ := by
        by_contra hall; push Not at hall; exact htriv ⟨T, hTcard, fun F hF ↦ hall F hF⟩
      obtain ⟨B₃, hB₃, hnotT₃⟩ := hex3
      obtain ⟨x₁, hx₁B₁, hx₁T, hB₁eq⟩ := hstep hTcard hB₁c inter_subset_left
      obtain ⟨x₂, hx₂B₂, hx₂T, hB₂eq⟩ := hstep hTcard hB₂c inter_subset_right
      have hx₁₂ : x₁ ≠ x₂ := fun hEq ↦ hx₁T (mem_inter.mpr ⟨hx₁B₁, hEq ▸ hx₂B₂⟩)
      have hsub_of_notT : ∀ B ∈ 𝒮₁, ¬ T ⊆ B → B ⊆ B₁ ∪ B₂ := fun B hB hnotT ↦ by
        have hBc : #B = t + 1 := (mem_filter.mp hB).2
        have hTB_lt : #(B ∩ T) < t := inter_comm B T ▸ hlt_inter hTcard hnotT
        have hx₁B : x₁ ∈ B := by
          by_contra hnot
          have hge : t ≤ #(B ∩ B₁) := hnontriv.1 (mem_filter.mp hB).1 (mem_filter.mp hB₁).1
          rw [← hB₁eq, inter_insert_of_notMem hnot] at hge; omega
        have hx₂B : x₂ ∈ B := by
          by_contra hnot
          have hge : t ≤ #(B ∩ B₂) := hnontriv.1 (mem_filter.mp hB).1 (mem_filter.mp hB₂).1
          rw [← hB₂eq, inter_insert_of_notMem hnot] at hge; omega
        have hTB_ge : t - 1 ≤ #(B ∩ T) := by
          have hge : t ≤ #(B ∩ B₁) := hnontriv.1 (mem_filter.mp hB).1 (mem_filter.mp hB₁).1
          rw [← hB₁eq, inter_insert_of_mem hx₁B,
            card_insert_of_notMem (fun h ↦ hx₁T (mem_inter.mp h).2)] at hge; omega
        have hBeq : insert x₁ (insert x₂ (B ∩ T)) = B := eq_of_subset_of_card_le
          (insert_subset hx₁B (insert_subset hx₂B inter_subset_left)) (by
            rw [card_insert_of_notMem (by simp [hx₁₂, hx₁T]),
              card_insert_of_notMem (fun h ↦ hx₂T (mem_inter.mp h).2)]; omega)
        rw [← hBeq]
        exact insert_subset (mem_union_left B₂ hx₁B₁)
          (insert_subset (mem_union_right B₁ hx₂B₂)
            (inter_subset_right.trans (inter_subset_left.trans subset_union_left)))
      have hB₃sub := hsub_of_notT B₃ hB₃ hnotT₃
      have hall_sub : 𝒮₁ ⊆ (B₁ ∪ B₂).powersetCard (t + 1) := fun B hB ↦ by
        refine mem_powersetCard.mpr ⟨?_, (mem_filter.mp hB).2⟩
        by_cases hTB : T ⊆ B
        · obtain ⟨x, -, -, hBeq⟩ := hstep hTcard (mem_filter.mp hB).2 hTB
          have hxB₃ : x ∈ B₃ := by
            by_contra hnot
            have hTB₃_lt := hlt_inter hTcard hnotT₃
            have hge : t ≤ #(B ∩ B₃) := hnontriv.1 (mem_filter.mp hB).1 (mem_filter.mp hB₃).1
            rw [← hBeq, insert_inter_of_notMem hnot] at hge; omega
          rw [← hBeq]; exact insert_subset (hB₃sub hxB₃) (inter_subset_left.trans subset_union_left)
        · exact hsub_of_notT B hB hTB
      have hle' := card_le_card hall_sub
      rw [card_powersetCard, hUcard, Nat.choose_succ_self_right] at hle'; omega

private lemma inv_factorial_sum_le_three (n : ℕ) :
    ∑ i ∈ range n, ((i.factorial : ℝ))⁻¹ ≤ 3 := by
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.factorial_succ]; push_cast
      nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k]
  have hclosed : ∀ m : ℕ, ∑ k ∈ range (m + 1), ((2 : ℝ) ^ k)⁻¹ = 2 - ((2 : ℝ) ^ m)⁻¹ := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
  cases n with
  | zero => norm_num
  | succ m =>
    rw [sum_range_succ']; simp only [Nat.factorial_zero, Nat.cast_one, inv_one]
    have hle : ∑ k ∈ range m, (((k + 1).factorial : ℝ))⁻¹ ≤ ∑ k ∈ range m, ((2 : ℝ) ^ k)⁻¹ :=
      sum_le_sum fun k _ ↦ inv_anti₀ (by positivity) (hpow k)
    have hgeom : ∑ k ∈ range m, ((2 : ℝ) ^ k)⁻¹ ≤ 2 := by
      cases m with
      | zero => norm_num
      | succ m => rw [hclosed m]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ by positivity]
    linarith

private lemma choose_le_pow_div_factorial {m j : ℕ} {r₀ : ℝ} (hr₀ : (m : ℝ) ≤ r₀) :
    (m.choose j : ℝ) ≤ r₀ ^ j / (j.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [le_div_iff₀ hfac_pos]
  have hnat : m.choose j * j.factorial ≤ m ^ j := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m j
  exact (by exact_mod_cast hnat : (m.choose j : ℝ) * (j.factorial : ℝ) ≤ (m : ℝ) ^ j).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg m) hr₀ j)

private lemma card_sdiff_bucket_le_of_inter_lt {α : Type*} [DecidableEq α]
    {t l i : ℕ} {r₀ : ℝ} (hil : i ≤ l) (h2il : l < 2 * i) (hr₀_one : 1 ≤ r₀)
    {𝒮 : Finset (Finset α)} (hint : (𝒮 : Set (Finset α)).IsTIntersecting t)
    {B₀ D₁ D₂ : Finset α} (hB₀_card : #B₀ = t + l)
    (hD₁ : D₁ ∈ B₀.powersetCard i) (hD₂ : D₂ ∈ B₀.powersetCard i)
    (hstar : ∀ X : Finset α,
      (#((𝒮.filter (fun B ↦ #B = t + l)).starAt X) : ℝ) ≤ r₀ ^ (t + l - #X))
    (hne₂ : ((𝒮.filter (fun B ↦ #B = t + l)).filter (fun B ↦ B₀ \ B = D₂)).Nonempty)
    (hc_lt : #(D₁ ∩ D₂) < 2 * i - l) :
    (#((𝒮.filter (fun B ↦ #B = t + l)).filter (fun B ↦ B₀ \ B = D₁)) : ℝ) ≤
      2 ^ i * r₀ ^ (l - i + #(D₁ ∩ D₂)) := by
  set 𝒮j := 𝒮.filter (fun B ↦ #B = t + l)
  obtain ⟨hD₁sub, hD₁c⟩ := mem_powersetCard.mp hD₁; obtain ⟨hD₂sub, hD₂c⟩ := mem_powersetCard.mp hD₂
  obtain ⟨B₂, hB₂⟩ := hne₂; obtain ⟨hB₂j, hB₂eq⟩ := mem_filter.mp hB₂
  have hB₂_out : #(B₂ \ B₀) = i := by
    have h1 := card_sdiff_add_card_inter B₀ B₂; have h2 := card_sdiff_add_card_inter B₂ B₀
    rw [inter_comm] at h2; rw [hB₂eq, hD₂c, hB₀_card] at h1
    have hB₂c : #B₂ = t + l := (mem_filter.mp hB₂j).2; omega
  set d := 2 * i - l; set c := #(D₁ ∩ D₂)
  have hsub_cov : 𝒮j.filter (fun B ↦ B₀ \ B = D₁) ⊆
      ((B₂ \ B₀).powerset.filter (fun S ↦ d - c ≤ #S)).biUnion
        (fun S ↦ 𝒮j.starAt ((B₀ \ D₁) ∪ S)) := fun B₁ hB₁ ↦ by
    obtain ⟨hB₁j, hB₁eq⟩ := mem_filter.mp hB₁; let S := B₁ ∩ (B₂ \ B₀)
    have hB₁B₀ : B₁ ∩ B₀ = B₀ \ D₁ := by
      ext x; simp only [mem_inter, mem_sdiff]; rw [← hB₁eq, mem_sdiff]; tauto
    have hB₂B₀ : B₂ ∩ B₀ = B₀ \ D₂ := by
      ext x; simp only [mem_inter, mem_sdiff]; rw [← hB₂eq, mem_sdiff]; tauto
    have hinterB₀ : (B₁ ∩ B₂) ∩ B₀ = B₀ \ (D₁ ∪ D₂) := by
      ext x; have h1 := Finset.ext_iff.mp hB₁B₀ x; have h2 := Finset.ext_iff.mp hB₂B₀ x
      simp only [mem_inter, mem_sdiff, mem_union] at h1 h2 ⊢; tauto
    have hU_card : #(D₁ ∪ D₂) = 2 * i - c := by have := card_union_add_card_inter D₁ D₂; omega
    have hU_le : #(D₁ ∪ D₂) ≤ t + l := by
      rw [← hB₀_card]; exact card_le_card (union_subset hD₁sub hD₂sub)
    have hinter_split : #(B₁ ∩ B₂) = #((B₁ ∩ B₂) ∩ B₀) + #S := by
      have hdisj : Disjoint ((B₁ ∩ B₂) ∩ B₀) S := disjoint_left.mpr fun x hx1 hx2 ↦
        (mem_sdiff.mp (mem_inter.mp hx2).2).2 (mem_inter.mp hx1).2
      rw [← card_union_of_disjoint hdisj]; congr 1
      ext x; simp only [S, mem_union, mem_inter, mem_sdiff]; tauto
    have hB₁B₂_ge : t ≤ #(B₁ ∩ B₂) := hint (mem_filter.mp hB₁j).1 (mem_filter.mp hB₂j).1
    rw [hinterB₀, card_sdiff_of_subset (union_subset hD₁sub hD₂sub), hB₀_card, hU_card]
      at hinter_split
    refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, by omega⟩,
      mem_starAt.mpr ⟨hB₁j, union_subset (fun x hx ↦
        (mem_inter.mp ((Finset.ext_iff.mp hB₁B₀ x).mpr hx)).1) inter_subset_left⟩⟩
  calc (#(𝒮j.filter (fun B ↦ B₀ \ B = D₁)) : ℝ)
      ≤ ∑ S ∈ (B₂ \ B₀).powerset.filter (fun S ↦ d - c ≤ #S),
          (#(𝒮j.starAt ((B₀ \ D₁) ∪ S)) : ℝ) := by
        exact_mod_cast (card_le_card hsub_cov).trans card_biUnion_le
    _ ≤ ∑ _S ∈ (B₂ \ B₀).powerset.filter (fun S ↦ d - c ≤ #S), r₀ ^ (l - i + c) := by
        refine sum_le_sum fun S hS ↦ (hstar _).trans ?_
        obtain ⟨hSpow, hSge⟩ := mem_filter.mp hS
        have hdisj : Disjoint (B₀ \ D₁) S := disjoint_left.mpr fun x hx1 hx2 ↦
          (mem_sdiff.mp (mem_powerset.mp hSpow hx2)).2 (mem_sdiff.mp hx1).1
        have hcardU : #((B₀ \ D₁) ∪ S) = (t + l - i) + #S := by
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hD₁sub, hB₀_card, hD₁c]
        exact pow_le_pow_right₀ hr₀_one (by omega)
    _ ≤ ∑ _S ∈ (B₂ \ B₀).powerset, r₀ ^ (l - i + c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = 2 ^ i * r₀ ^ (l - i + c) := by
        rw [sum_const, card_powerset, hB₂_out, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma card_sdiff_layer_large_i_le {α : Type*} [DecidableEq α]
    {t l i : ℕ} {r₀ : ℝ} (hil : i ≤ l) (h2il : l < 2 * i) (hr₀_ge : ((t + l : ℕ) : ℝ) ≤ r₀)
    (hr₀_one : 1 ≤ r₀) {𝒮 : Finset (Finset α)} (hint : (𝒮 : Set (Finset α)).IsTIntersecting t)
    {B₀ : Finset α} (hB₀_card : #B₀ = t + l)
    (hstar : ∀ X : Finset α,
      (#((𝒮.filter (fun B ↦ #B = t + l)).starAt X) : ℝ) ≤ r₀ ^ (t + l - #X))
    (hℋ_le_pow : ∀ {D : Finset α}, D ⊆ B₀ →
      (#((𝒮.filter (fun B ↦ #B = t + l)).filter (fun B ↦ B₀ \ B = D)) : ℝ) ≤ r₀ ^ #D) :
    ∑ D ∈ B₀.powersetCard i,
        (#((𝒮.filter (fun B ↦ #B = t + l)).filter (fun B ↦ B₀ \ B = D)) : ℝ) ≤
      3 * (2 : ℝ) ^ i * r₀ ^ l := by
  set ℋ : Finset α → Finset (Finset α) :=
    fun D ↦ (𝒮.filter (fun B ↦ #B = t + l)).filter (fun B ↦ B₀ \ B = D)
  set d := 2 * i - l
  let M : ℕ → Finset (Finset α) := fun c ↦ (B₀.powersetCard i).filter fun D ↦
    (c = 0 ∨ 2 ^ i * r₀ ^ (l - i + c - 1) < (#(ℋ D) : ℝ)) ∧
    (c = d ∨ (#(ℋ D) : ℝ) ≤ 2 ^ i * r₀ ^ (l - i + c))
  have hM_cov : B₀.powersetCard i ⊆ (range (d + 1)).biUnion M := fun D hD ↦ by
    by_cases h0 : (#(ℋ D) : ℝ) ≤ 2 ^ i * r₀ ^ (l - i)
    · exact mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hD, Or.inl rfl, Or.inr (by simpa using h0)⟩⟩
    · let C := (range d).filter (fun c ↦ 2 ^ i * r₀ ^ (l - i + c) < (#(ℋ D) : ℝ))
      obtain ⟨c₀, hc₀mem, hc₀max⟩ := exists_max_image C id
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using lt_of_not_ge h0⟩⟩
      obtain ⟨hc₀lt, hc₀gt⟩ := mem_filter.mp hc₀mem; have hc₀d : c₀ < d := mem_range.mp hc₀lt
      refine mem_biUnion.mpr ⟨c₀ + 1, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hD, Or.inr (by simpa [Nat.add_sub_cancel] using hc₀gt), ?_⟩⟩
      by_cases hlt : c₀ + 1 < d
      · have hnot : c₀ + 1 ∉ C := fun hm ↦ not_lt_of_ge (hc₀max (c₀ + 1) hm) (Nat.lt_succ_self c₀)
        simp only [C, mem_filter, mem_range, hlt, true_and, not_lt] at hnot; exact Or.inr hnot
      · exact Or.inl (by omega)
  have hM_bound : ∀ c ∈ range (d + 1),
      ∑ D ∈ M c, (#(ℋ D) : ℝ) ≤ (2 : ℝ) ^ i * r₀ ^ l * (((i - c).factorial : ℝ))⁻¹ := by
    intro c hc; have hcd : c ≤ d := by have := mem_range.mp hc; omega
    have hMsub : M c ⊆ B₀.powersetCard i := filter_subset _ _
    have hD_le : ∀ D ∈ M c, (#(ℋ D) : ℝ) ≤ 2 ^ i * r₀ ^ (l - i + c) := fun D hD ↦ by
      rcases (mem_filter.mp hD).2.2 with rfl | hle
      · obtain ⟨hDsub, hDc⟩ := mem_powersetCard.mp (hMsub hD)
        rw [show l - i + d = i by omega]
        have h1 : (#(ℋ D) : ℝ) ≤ r₀ ^ i := hDc ▸ hℋ_le_pow hDsub
        have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
        nlinarith [pow_nonneg (zero_le_one.trans hr₀_one) i]
      · exact hle
    have hM_int : (M c : Set (Finset α)).IsTIntersecting c := fun D₁ hD₁ D₂ hD₂ ↦ by
      by_cases hc0 : c = 0
      · subst hc0; exact Nat.zero_le _
      · have hgt₁ := (mem_filter.mp hD₁).2.1.resolve_left hc0
        have hgt₂ := (mem_filter.mp hD₂).2.1.resolve_left hc0
        have hpos₂ : (0 : ℝ) < (#(ℋ D₂) : ℝ) := lt_trans (by positivity) hgt₂
        have hne₂ : (ℋ D₂).Nonempty := card_pos.mp (by exact_mod_cast hpos₂)
        by_contra hlt; push Not at hlt
        have hle_inter := card_sdiff_bucket_le_of_inter_lt hil h2il hr₀_one hint hB₀_card
          (hMsub hD₁) (hMsub hD₂) hstar hne₂ (by omega)
        have hpow_le : r₀ ^ (l - i + #(D₁ ∩ D₂)) ≤ r₀ ^ (l - i + c - 1) :=
          pow_le_pow_right₀ hr₀_one (by omega)
        nlinarith [pow_nonneg (zero_le_two (α := ℝ)) i]
    have hM_card : #(M c) ≤ (t + l).choose (i - c) := by
      let emb : {x // x ∈ B₀} ↪ α := Function.Embedding.subtype (· ∈ B₀)
      let 𝒩 := (M c).image (liftSubtype B₀)
      have hcard𝒩 : #𝒩 = #(M c) := card_image_of_injOn fun D₁ hD₁ D₂ hD₂ hEq ↦ by
        rw [← map_liftSubtype (mem_powersetCard.mp (hMsub (mem_coe.mp hD₁))).1,
          ← map_liftSubtype (mem_powersetCard.mp (hMsub (mem_coe.mp hD₂))).1, hEq]
      have hbound := card_le_choose_sub_of_sized_isTIntersecting_all (by omega : c ≤ i) (𝒜 := 𝒩)
        (fun _U hU ↦ by
          obtain ⟨D, hD, rfl⟩ := mem_image.mp hU
          obtain ⟨hDsub, hDc⟩ := mem_powersetCard.mp (hMsub hD)
          rw [← card_map emb, map_liftSubtype hDsub, hDc])
        (fun _U₁ hU₁ _U₂ hU₂ ↦ by
          obtain ⟨D₁, hD₁, rfl⟩ := mem_image.mp hU₁; obtain ⟨D₂, hD₂, rfl⟩ := mem_image.mp hU₂
          rw [← card_map emb, map_inter,
            map_liftSubtype (mem_powersetCard.mp (hMsub hD₁)).1,
            map_liftSubtype (mem_powersetCard.mp (hMsub hD₂)).1]
          exact hM_int hD₁ hD₂)
      rwa [hcard𝒩, Fintype.card_coe, hB₀_card] at hbound
    calc ∑ D ∈ M c, (#(ℋ D) : ℝ)
        ≤ ∑ _D ∈ M c, (2 ^ i * r₀ ^ (l - i + c)) := sum_le_sum hD_le
      _ = (#(M c) : ℝ) * (2 ^ i * r₀ ^ (l - i + c)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((t + l).choose (i - c) : ℝ) * (2 ^ i * r₀ ^ (l - i + c)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM_card) (by positivity)
      _ ≤ (r₀ ^ (i - c) / ((i - c).factorial : ℝ)) * (2 ^ i * r₀ ^ (l - i + c)) :=
          mul_le_mul_of_nonneg_right (choose_le_pow_div_factorial hr₀_ge) (by positivity)
      _ = (2 : ℝ) ^ i * r₀ ^ ((i - c) + (l - i + c)) * (((i - c).factorial : ℝ))⁻¹ := by
          rw [pow_add, div_eq_mul_inv]; ring
      _ = (2 : ℝ) ^ i * r₀ ^ l * (((i - c).factorial : ℝ))⁻¹ := by
          rw [show (i - c) + (l - i + c) = l by omega]
  calc ∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ)
      ≤ ∑ D ∈ (range (d + 1)).biUnion M, (#(ℋ D) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hM_cov (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ ≤ ∑ c ∈ range (d + 1), ∑ D ∈ M c, (#(ℋ D) : ℝ) :=
        sum_biUnion_le_nonneg (fun _ ↦ Nat.cast_nonneg _)
    _ ≤ ∑ c ∈ range (d + 1), (2 : ℝ) ^ i * r₀ ^ l * (((i - c).factorial : ℝ))⁻¹ :=
        sum_le_sum hM_bound
    _ = (2 : ℝ) ^ i * r₀ ^ l * ∑ c ∈ range (d + 1), (((i - c).factorial : ℝ))⁻¹ := (mul_sum ..).symm
    _ ≤ (2 : ℝ) ^ i * r₀ ^ l * ∑ j ∈ range (i + 1), ((j.factorial : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun c ↦ i - c) ↑(range (d + 1)) := fun a ha b hb hEq ↦ by
          dsimp only at hEq
          have := mem_range.mp (mem_coe.mp ha); have := mem_range.mp (mem_coe.mp hb); omega
        rw [← sum_image (f := fun j : ℕ ↦ ((j.factorial : ℝ))⁻¹) hinj]
        refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
        obtain ⟨c, -, rfl⟩ := mem_image.mp hj; exact mem_range.mpr (by omega)
    _ ≤ (2 : ℝ) ^ i * r₀ ^ l * 3 :=
        mul_le_mul_of_nonneg_left (inv_factorial_sum_le_three (i + 1)) (by positivity)
    _ = 3 * (2 : ℝ) ^ i * r₀ ^ l := by ring

private lemma card_layer_ge_two_le {α : Type*} [DecidableEq α]
    {t l : ℕ} {r₀ : ℝ} (hl : 2 ≤ l) (hr₀_ge : ((t + l : ℕ) : ℝ) ≤ r₀) (hr₀_one : 1 ≤ r₀)
    {𝒮 : Finset (Finset α)} (hint : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hanti : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset α)))
    (hno : ∀ X : Finset α, X ∉ 𝒮 → ∀ 𝒢 ⊆ 𝒮.linkAt X, ¬ 𝒢.IsRSpread r₀) :
    (#(𝒮.filter (fun B ↦ #B = t + l)) : ℝ) ≤ 7 * (2 * r₀) ^ l := by
  set 𝒮j := 𝒮.filter (fun B ↦ #B = t + l)
  by_cases hemp : 𝒮j = ∅
  · rw [hemp, card_empty, Nat.cast_zero]; positivity
  obtain ⟨B₀, hB₀⟩ := ne_empty_iff_nonempty.mp hemp
  have hB₀_card : #B₀ = t + l := (mem_filter.mp hB₀).2
  have hB₀_mem : B₀ ∈ 𝒮 := (mem_filter.mp hB₀).1
  let ℋ : Finset α → Finset (Finset α) := fun D ↦ 𝒮j.filter (fun B ↦ B₀ \ B = D)
  have hstar_bound : ∀ X : Finset α, (#(𝒮j.starAt X) : ℝ) ≤ r₀ ^ (t + l - #X) :=
    card_starAt_layer_le_pow hr₀_one hanti hno
  have hℋ_le_pow : ∀ {D : Finset α}, D ⊆ B₀ → (#(ℋ D) : ℝ) ≤ r₀ ^ #D := fun {D} hD ↦ by
    have hsub : ℋ D ⊆ 𝒮j.starAt (B₀ \ D) := fun B hB ↦ by
      obtain ⟨hB𝒮, hEq⟩ := mem_filter.mp hB
      refine mem_starAt.mpr ⟨hB𝒮, fun x hx ↦ ?_⟩
      obtain ⟨hxB₀, hxD⟩ := mem_sdiff.mp hx
      by_contra hxB; exact hxD (hEq ▸ mem_sdiff.mpr ⟨hxB₀, hxB⟩)
    have hD_le : #D ≤ t + l := by rw [← hB₀_card]; exact card_le_card hD
    have hsub_eq : t + l - #(B₀ \ D) = #D := by rw [card_sdiff_of_subset hD, hB₀_card]; omega
    exact ((by exact_mod_cast card_le_card hsub : (#(ℋ D) : ℝ) ≤ _).trans
      (hstar_bound (B₀ \ D))).trans_eq (by rw [hsub_eq])
  have htotal : (#𝒮j : ℝ) ≤
      ∑ i ∈ range (l + 1), ∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ) := by
    have hcover : 𝒮j ⊆ (range (l + 1)).biUnion
        (fun i ↦ (B₀.powersetCard i).biUnion (fun D ↦ ℋ D)) := fun B hB ↦ by
      have h1 := card_sdiff_add_card_inter B₀ B
      have h2 : t ≤ #(B₀ ∩ B) := hint hB₀_mem (mem_filter.mp hB).1
      exact mem_biUnion.mpr ⟨#(B₀ \ B), mem_range.mpr (by omega),
        mem_biUnion.mpr ⟨B₀ \ B, mem_powersetCard.mpr ⟨sdiff_subset, rfl⟩,
          mem_filter.mpr ⟨hB, rfl⟩⟩⟩
    exact_mod_cast ((card_le_card hcover).trans card_biUnion_le).trans
      (sum_le_sum fun i _ ↦ card_biUnion_le)
  have hsplit := (sum_filter_add_sum_filter_not (range (l + 1)) (fun i ↦ 2 * i ≤ l)
    (fun i ↦ ∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ))).symm
  have hcase1 : (∑ i ∈ (range (l + 1)).filter (fun i ↦ 2 * i ≤ l),
      ∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ)) ≤ 3 * r₀ ^ l := by
    calc _ ≤ ∑ i ∈ (range (l + 1)).filter (fun i ↦ 2 * i ≤ l), r₀ ^ l * ((i.factorial : ℝ))⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have h2i : 2 * i ≤ l := (mem_filter.mp hi).2
          have hsumD :
              (∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ)) ≤ ((t + l).choose i : ℝ) * r₀ ^ i := by
            calc _ ≤ ∑ _D ∈ B₀.powersetCard i, r₀ ^ i := sum_le_sum fun D hD ↦ by
                  obtain ⟨hDsub, hDc⟩ := mem_powersetCard.mp hD; simpa [hDc] using hℋ_le_pow hDsub
              _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, hB₀_card]
          calc _ ≤ (r₀ ^ i / (i.factorial : ℝ)) * r₀ ^ i :=
                hsumD.trans (mul_le_mul_of_nonneg_right (choose_le_pow_div_factorial hr₀_ge)
                  (by positivity))
            _ = r₀ ^ (i + i) * ((i.factorial : ℝ))⁻¹ := by rw [pow_add, div_eq_mul_inv]; ring
            _ ≤ r₀ ^ l * ((i.factorial : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr₀_one (by omega)) (by positivity)
      _ ≤ ∑ i ∈ range (l + 1), r₀ ^ l * ((i.factorial : ℝ))⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = r₀ ^ l * ∑ i ∈ range (l + 1), ((i.factorial : ℝ))⁻¹ := (mul_sum ..).symm
      _ ≤ r₀ ^ l * 3 :=
          mul_le_mul_of_nonneg_left (inv_factorial_sum_le_three (l + 1)) (by positivity)
      _ = 3 * r₀ ^ l := by ring
  have hpow2 : ∀ n : ℕ, ∑ i ∈ range (n + 1), (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ n - 1 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ihk => rw [sum_range_succ, ihk, pow_succ]; ring
  have hcase2 : (∑ i ∈ (range (l + 1)).filter (fun i ↦ ¬ 2 * i ≤ l),
      ∑ D ∈ B₀.powersetCard i, (#(ℋ D) : ℝ)) ≤ 6 * (2 * r₀) ^ l := by
    calc _ ≤ ∑ i ∈ (range (l + 1)).filter (fun i ↦ ¬ 2 * i ≤ l), 3 * (2 : ℝ) ^ i * r₀ ^ l :=
          sum_le_sum fun i hi ↦ card_sdiff_layer_large_i_le
            (by have := mem_range.mp (mem_filter.mp hi).1; omega)
            (by have := (mem_filter.mp hi).2; omega) hr₀_ge hr₀_one hint hB₀_card hstar_bound
            hℋ_le_pow
      _ ≤ ∑ i ∈ range (l + 1), 3 * (2 : ℝ) ^ i * r₀ ^ l :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = 3 * r₀ ^ l * ∑ i ∈ range (l + 1), (2 : ℝ) ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ 3 * r₀ ^ l * (2 * (2 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_left (by rw [hpow2 l]; linarith) (by positivity)
      _ = 6 * (2 * r₀) ^ l := by rw [mul_pow]; ring
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ l :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ one_le_two hl
  have hcase1' : 3 * r₀ ^ l ≤ (2 * r₀) ^ l := by
    rw [mul_pow]; nlinarith [pow_nonneg (zero_le_one.trans hr₀_one) l]
  linarith

/-- **Kupavskii's nontrivial core theorem**: if `𝒜` is weakly `(R, t)`-spread, `𝒮` is nontrivially
`t`-intersecting with all members of size at most `q`, and `0 ≤ ε ≤ 1` satisfies `24 q ≤ ε R`,
then `|𝒜[𝒮]| ≤ ε Δ_t(𝒜)`. -/
theorem kupavskii_nontrivial_cores {α : Type*} [Fintype α] [DecidableEq α]
    {t q : ℕ} {R ε : ℝ} {𝒜 𝒮 : Finset (Finset α)}
    (h𝒜_wsp : 𝒜.IsWeaklySpread R t) (h𝒮_nontriv : 𝒮.IsNontriviallyTIntersecting t)
    (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q) (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hεR : 24 * (q : ℝ) ≤ ε * R) :
    (#(𝒜.starUnion 𝒮) : ℝ) ≤ ε * (𝒜.maxDegreeAt t : ℝ) := by
  by_cases hemp : 𝒮 = ∅
  · subst hemp; simp only [starUnion_empty, card_empty, Nat.cast_zero]
    exact mul_nonneg hε_nonneg (Nat.cast_nonneg _)
  have h𝒮_ne : 𝒮.Nonempty := ne_empty_iff_nonempty.mp hemp
  have ⟨S₀, hS₀⟩ := h𝒮_ne; have ht : 1 ≤ t := by have := h𝒮_nontriv.2; omega
  have htq : t + 1 ≤ q :=
    (card_gt_t_of_isNontriviallyTIntersecting h𝒮_nontriv hS₀).trans (h𝒮_le S₀ hS₀)
  have hq2 : 2 ≤ q := by omega
  obtain ⟨𝒮', -, h𝒮'_nontriv, h𝒮'_le, hcov, hanti, hno⟩ :=
    reduce_nontrivial_cores hq2 𝒜 #𝒮 𝒮 rfl h𝒮_ne h𝒮_nontriv h𝒮_le
  set r₀ : ℝ := (q : ℝ) + 1; have hR_pos : 0 < R := h𝒜_wsp.1; set x : ℝ := 2 * r₀ / R
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hr₀_one : 1 ≤ r₀ := by linarith
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le : x ≤ ε / 6 := by
    rw [show x = (12 * r₀) / (6 * R) by dsimp only [x]; ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 6 * R)]; nlinarith
  have hx_sixth : x ≤ 1 / 6 := hx_le.trans (by linarith)
  have h𝒮'_part : 𝒮' ⊆ (Icc 1 (q - t)).biUnion (fun l ↦ 𝒮'.filter (fun B ↦ #B = t + l)) :=
    fun B hB ↦ by
      have := card_gt_t_of_isNontriviallyTIntersecting h𝒮'_nontriv hB; have := h𝒮'_le B hB
      exact mem_biUnion.mpr
        ⟨#B - t, mem_Icc.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hB, by omega⟩⟩
  have hstar_sum : (#(𝒜.starUnion 𝒮') : ℝ) ≤
      (∑ l ∈ Icc 1 (q - t), (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l) *
        (𝒜.maxDegreeAt t : ℝ) := by
    rw [sum_mul]
    calc (#(𝒜.starUnion 𝒮') : ℝ)
        ≤ ∑ B ∈ 𝒮', (#(𝒜.starAt B) : ℝ) := by exact_mod_cast card_starUnion_le_sum 𝒜 𝒮'
      _ ≤ ∑ B ∈ (Icc 1 (q - t)).biUnion (fun l ↦ 𝒮'.filter (fun B ↦ #B = t + l)),
            (#(𝒜.starAt B) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg h𝒮'_part (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ ≤ ∑ l ∈ Icc 1 (q - t), ∑ B ∈ 𝒮'.filter (fun B ↦ #B = t + l), (#(𝒜.starAt B) : ℝ) :=
          sum_biUnion_le_nonneg (fun _ ↦ Nat.cast_nonneg _)
      _ ≤ ∑ l ∈ Icc 1 (q - t),
            (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l * (𝒜.maxDegreeAt t : ℝ) :=
          sum_le_sum fun l _ ↦ (sum_le_sum fun B hB ↦ by
            have hBc : #B = t + l := (mem_filter.mp hB).2
            simpa [hBc] using h𝒜_wsp.2 B (by omega)).trans_eq
              (by rw [sum_const, nsmul_eq_mul]; ring)
  have hcoeff : ∑ l ∈ Icc 1 (q - t), (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l ≤ ε := by
    rw [show Icc 1 (q - t) = insert 1 (Icc 2 (q - t)) by
      ext l; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    have hterm1 : (#(𝒮'.filter (fun B ↦ #B = t + 1)) : ℝ) * R⁻¹ ^ 1 ≤ ε / 12 := by
      have h1 : (#(𝒮'.filter (fun B ↦ #B = t + 1)) : ℝ) ≤ r₀ := by
        dsimp only [r₀]; exact_mod_cast card_layer_one_le htq h𝒮'_nontriv h𝒮'_le
      rw [pow_one]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hR_pos.le)
      have h3 : r₀ * R⁻¹ = x / 2 := by dsimp only [x]; ring
      linarith
    have htail : ∑ l ∈ Icc 2 (q - t), (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l ≤
        (7 / 30 : ℝ) * ε := by
      have hterm : ∀ l ∈ Icc 2 (q - t),
          (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l ≤ 7 * x ^ l := fun l hl ↦ by
        obtain ⟨hl2, hlq⟩ := mem_Icc.mp hl
        have htl_le : ((t + l : ℕ) : ℝ) ≤ r₀ := by
          have : ((t + l : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show t + l ≤ q by omega)
          linarith
        calc _ ≤ (7 * (2 * r₀) ^ l) * R⁻¹ ^ l := mul_le_mul_of_nonneg_right
              (card_layer_ge_two_le hl2 htl_le hr₀_one h𝒮'_nontriv.1 hanti hno)
              (pow_nonneg (inv_nonneg.mpr hR_pos.le) l)
          _ = 7 * x ^ l := by rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv]
      have htel : ∀ n : ℕ, (1 - x) * ∑ l ∈ Icc 2 n, x ^ l ≤ x ^ 2 := fun n ↦ by
        by_cases hn : n < 2
        · rw [Icc_eq_empty (by omega), sum_empty, mul_zero]; exact sq_nonneg x
        · have hclosed : ∀ k : ℕ, 2 ≤ k →
              (1 - x) * ∑ l ∈ Icc 2 k, x ^ l = x ^ 2 - x ^ (k + 1) := fun k hk ↦ by
            induction k with
            | zero => omega
            | succ k ihk =>
              by_cases hk2 : 2 ≤ k
              · rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
                  ext l; simp only [mem_Icc, mem_insert]; omega,
                  sum_insert (by simp only [mem_Icc]; omega), mul_add, ihk hk2, pow_succ]; ring
              · rw [show k = 1 by omega, Icc_self, sum_singleton]; ring
          rw [hclosed n (by omega)]; linarith [pow_nonneg hx_nonneg (n + 1)]
      have hgeom : ∑ l ∈ Icc 2 (q - t), x ^ l ≤ (6 / 5 : ℝ) * x ^ 2 := by
        have := htel (q - t); nlinarith
      have hsum_le : ∑ l ∈ Icc 2 (q - t), (#(𝒮'.filter (fun B ↦ #B = t + l)) : ℝ) * R⁻¹ ^ l ≤
          7 * ∑ l ∈ Icc 2 (q - t), x ^ l := by rw [mul_sum]; exact sum_le_sum hterm
      nlinarith
    linarith
  exact (by exact_mod_cast card_le_card hcov : (#(𝒜.starUnion 𝒮) : ℝ) ≤ _).trans
    (hstar_sum.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)))

end NontrivialCores

/-! ### 7. Nontrivial witnesses -/

section Witnesses

/-- Positive and negative witnesses for `Finset.IsRSpread` on the nontrivial carrier `Fin 3`. -/
theorem exists_isRSpread_and_not_isRSpread_fin_three :
    ∃ 𝒜 ℬ : Finset (Finset (Fin 3)), 𝒜.IsRSpread 3 ∧ ¬ ℬ.IsRSpread 3 := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}
  let ℬ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  refine ⟨𝒜, ℬ, ⟨by norm_num, ⟨{0}, by simp [𝒜]⟩, fun X ↦ ?_⟩, fun h ↦ ?_⟩
  · have hcard𝒜 : (#𝒜 : ℝ) = 3 := by exact_mod_cast (by decide : #𝒜 = 3)
    rw [hcard𝒜]
    by_cases hX0 : #X = 0
    · rw [card_eq_zero.mp hX0, starAt_empty, hcard𝒜, card_empty]; norm_num
    · by_cases hX1 : #X = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp hX1
        have hle : #(𝒜.starAt {a}) ≤ 1 := card_le_one.mpr fun A hA B hB ↦ by
          have hA' : A ∈ 𝒜 ∧ a ∈ A := by simpa using hA
          have hB' : B ∈ 𝒜 ∧ a ∈ B := by simpa using hB
          fin_cases a <;> simp only [𝒜, mem_insert, mem_singleton] at hA' hB' <;>
            rcases hA'.1 with rfl | rfl | rfl <;> rcases hB'.1 with rfl | rfl | rfl <;> simp_all
        simpa [card_singleton] using (by exact_mod_cast hle : (#(𝒜.starAt {a}) : ℝ) ≤ 1)
      · have hemp : 𝒜.starAt X = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          obtain ⟨hA𝒜, hXA⟩ := mem_starAt.mp hA
          have hAc : #A = 1 := by
            simp only [𝒜, mem_insert, mem_singleton] at hA𝒜
            rcases hA𝒜 with rfl | rfl | rfl <;> simp
          have := card_le_card hXA; omega
        rw [hemp, card_empty, Nat.cast_zero]; positivity
  · have hbound := h.2.2 {0}
    rw [(by decide : #(ℬ.starAt {0}) = 2), (by decide : #ℬ = 2), card_singleton] at hbound
    norm_num at hbound

/-- Positive and negative witnesses for `Finset.IsWeaklySpread` on the nontrivial carrier
`Fin 3`. -/
theorem exists_isWeaklySpread_and_not_isWeaklySpread_fin_three :
    ∃ 𝒜 ℬ : Finset (Finset (Fin 3)), 𝒜.IsWeaklySpread 2 1 ∧ ¬ ℬ.IsWeaklySpread 2 1 := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  let ℬ : Finset (Finset (Fin 3)) := {{0, 1, 2}}
  have hΔ𝒜 : 𝒜.maxDegreeAt 1 = 2 := by decide
  have hΔℬ : ℬ.maxDegreeAt 1 = 1 := by decide
  have h𝒜_sz : ∀ A ∈ 𝒜, #A = 2 := fun A hA ↦ by
    simp only [𝒜, mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl | rfl <;> decide
  refine ⟨𝒜, ℬ, ⟨by norm_num, fun U hU ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [hΔ𝒜]
    by_cases hU1 : #U = 1
    · rw [hU1, Nat.sub_self, pow_zero, one_mul]
      exact_mod_cast hΔ𝒜 ▸ card_starAt_le_maxDegreeAt 𝒜 hU1
    · by_cases hU2 : #U = 2
      · rw [hU2, show 2 - 1 = 1 by omega, pow_one]
        have hle : #(𝒜.starAt U) ≤ 1 := card_le_one.mpr fun A hA B hB ↦ by
          obtain ⟨hA𝒜, hUA⟩ := mem_starAt.mp hA; obtain ⟨hB𝒜, hUB⟩ := mem_starAt.mp hB
          exact (eq_of_subset_of_card_le hUA (by rw [h𝒜_sz A hA𝒜, hU2])).symm.trans
            (eq_of_subset_of_card_le hUB (by rw [h𝒜_sz B hB𝒜, hU2]))
        have hle' : (#(𝒜.starAt U) : ℝ) ≤ 1 := by exact_mod_cast hle
        linarith
      · have hemp : 𝒜.starAt U = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
          have := card_le_card (mem_starAt.mp hA).2; have := h𝒜_sz A (mem_starAt.mp hA).1; omega
        rw [hemp, card_empty, Nat.cast_zero]; positivity
  · have hbound := h.2 {0, 1} (by decide)
    rw [(by decide : #(ℬ.starAt {0, 1}) = 1), (by decide : #({0, 1} : Finset (Fin 3)) = 2),
      hΔℬ] at hbound
    norm_num at hbound

/-- Sharpness witness for `Finset.card_le_choose_sub_of_sized_isTIntersecting_all` below the Wilson
threshold: on `Fin 4`, all `3`-subsets form a `3`-uniform `2`-intersecting family of cardinality
`4 = (Fintype.card (Fin 4)).choose (3 - 2)`. -/
theorem exists_sized_isTIntersecting_card_eq_choose_sub_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      (𝒜 : Set (Finset (Fin 4))).Sized 3 ∧ (𝒜 : Set (Finset (Fin 4))).IsTIntersecting 2 ∧
      #𝒜 = (Fintype.card (Fin 4)).choose (3 - 2) := by
  let 𝒜 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
  refine ⟨𝒜, fun A hA ↦ (mem_powersetCard.mp hA).2, fun A hA B hB ↦ ?_, by decide⟩
  have hA' : #A = 3 := (mem_powersetCard.mp hA).2
  have hB' : #B = 3 := (mem_powersetCard.mp hB).2
  have hU : #(A ∪ B) ≤ 4 := by simpa using card_le_univ (A ∪ B)
  have hadd := card_union_add_card_inter A B; omega

end Witnesses
end Finset
