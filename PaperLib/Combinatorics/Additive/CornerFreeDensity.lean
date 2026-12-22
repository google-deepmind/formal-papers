module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.Corner.Roth

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Corner-Free Grid Density, Behrend Lower Bound, and Open Conjectures

This module develops the extremal density theory of corner-free subsets of the planar integer grid
$\{1, \dots, N\}^2$ under standard Lean axioms:

1. **Signed-step corner characterizations and grid transfer (`Finset`)**:
   equivalence between `IsCornerFree` and absence of nontrivial axis-aligned corners
   $(x, y), (x + \delta, y), (x, y + \delta)$ ($\delta \ne 0$) over any additive commutative group
   (`Finset.isCornerFree_addGroup_iff`, `Finset.isCornerFree_int_iff`,
   `Finset.isCornerFree_nat_iff_int`), together with the canonical coordinate embedding
   `Finset.natToIntGridEmbedding` from $\mathbb{N}^2$ into $\mathbb{Z}^2$.
2. **Maximum corner-free cardinality and density on $\{1, \dots, N\}^2$**:
   `Finset.maxCornerFreeCard` and `Finset.cornerFreeDensity` ($\rho^{\angle}_3(N)$), with small-$N$
   evaluations ($N = 0, 1, 2$, including `Finset.maxCornerFreeCard_two`), monotonicity, attainment,
   and unit-interval bounds.
3. **Ajtai–Szemerédi asymptotic vanishing**:
   `Finset.tendsto_cornerFreeDensity_zero` ($\rho^{\angle}_3(N) \to 0$) and
   `Finset.maxCornerFreeCard_isLittleO_sq` derived from `corners_theorem_nat`.
4. **Skew-fiber $3$-AP reduction and Behrend's quantitative lower bound**:
   `Finset.isCornerFree_of_add_two_mul_mem` showing $(x, y) \mapsto x + 2y$ pulls $3$-AP-free sets
   back to corner-free sets, the exact grid bound `Finset.mul_rothNumberNat_le_maxCornerFreeCard`,
   and Behrend's sharp exponential lower bound `Finset.behrend_cornerFreeDensity_lower_bound`
   ($\rho^{\angle}_3(N) \ge 2^{-2\sqrt{2}\sqrt{\log_2 N} + o(\sqrt{\log_2 N})}$).
5. **Open conjectures on planar corner-free density**:
   `Finset.CornerFreeSubSqrtLogConjecture` ($\rho^{\angle}_3(N) \ge 2^{-o(\sqrt{\log_2 N})}$) and
   `Finset.CornerFreePolyLogLogConjecture` ($\rho^{\angle}_3(N) \ge 2^{-(\log_2 \log_2 N)^{O(1)}}$)
   from Linial and Shraibman (*Discrete Analysis* 2021:19), with equivalent limit and integer-power
   characterizations and the implication `Finset.CornerFreePolyLogLogConjecture.to_subSqrtLog`.

## Main declarations

* `Finset.isCornerFree_addGroup_iff`, `Finset.isCornerFree_int_iff`,
  `Finset.isCornerFree_nat_iff_int`, `Finset.natToIntGridEmbedding`,
  `Finset.isCornerFree_map_natToIntGridEmbedding`,
  `Finset.map_natToIntGridEmbedding_Icc_product`.
* `Finset.maxCornerFreeCard`, `Finset.cornerFreeDensity`,
  `Finset.exists_subset_isCornerFree_card_eq_maxCornerFreeCard`,
  `Finset.card_le_maxCornerFreeCard`, `Finset.maxCornerFreeCard_two`,
  `Finset.div_sq_le_cornerFreeDensity`.
* `Finset.tendsto_cornerFreeDensity_zero`, `Finset.maxCornerFreeCard_isLittleO_sq`.
* `Finset.isCornerFree_of_add_two_mul_mem`, `Finset.mul_rothNumberNat_le_maxCornerFreeCard`,
  `Finset.behrend_cornerFreeDensity_explicit`, `Finset.behrend_cornerFreeDensity_lower_bound`.
* `Finset.CornerFreeSubSqrtLogConjecture`, `Finset.cornerFreeSubSqrtLogConjecture_iff_tendsto`,
  `Finset.CornerFreePolyLogLogConjecture`, `Finset.cornerFreePolyLogLogConjecture_iff_exists_nat`,
  `Finset.CornerFreePolyLogLogConjecture.to_subSqrtLog`.

## References

* Nati Linial, Adi Shraibman, *Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols*,
  arXiv:2102.00421 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace Finset

/-! ### 1. Signed-step corner characterizations and $\mathbb{N}^2 \hookrightarrow \mathbb{Z}^2$ -/

section CornerCharacterizations

/-- Over any additive commutative group `G`, a set `A : Set (G × G)` is corner-free if and only if
every axis-aligned corner `(x, y), (x + δ, y), (x, y + δ)` in `A` is trivial (`δ = 0`). -/
theorem isCornerFree_addGroup_iff {G : Type*} [AddCommGroup G] {A : Set (G × G)} :
    IsCornerFree A ↔ ∀ x y δ : G, (x, y) ∈ A → (x + δ, y) ∈ A → (x, y + δ) ∈ A → δ = 0 := by
  constructor
  · intro hA x y δ hxy hxδ hyδ
    have hc : IsCorner A x y (x + δ) (y + δ) := ⟨hxy, hyδ, hxδ, by abel⟩
    exact left_eq_add.mp (hA hc)
  · intro h x₁ y₁ x₂ y₂ hc
    have hy₂ : y₁ + (x₂ - x₁) = y₂ := by
      calc
        y₁ + (x₂ - x₁) = (x₂ + y₁) - x₁ := by abel
        _ = (x₁ + y₂) - x₁ := by rw [hc.add_eq_add]
        _ = y₂ := by abel
    have hx₂ : x₁ + (x₂ - x₁) = x₂ := add_sub_cancel x₁ x₂
    have hδ : x₂ - x₁ = 0 := by
      apply h x₁ y₁ (x₂ - x₁) hc.fst_fst_mem
      · simpa [hx₂] using hc.snd_fst_mem
      · simpa [hy₂] using hc.fst_snd_mem
    exact (sub_eq_zero.mp hδ).symm

/-- For a finite subset `A : Finset (ℤ × ℤ)`, `IsCornerFree` is equivalent to the condition that
`(x, y), (x + δ, y), (x, y + δ) ∈ A` implies `δ = 0`. -/
theorem isCornerFree_int_iff {A : Finset (ℤ × ℤ)} :
    IsCornerFree (A : Set (ℤ × ℤ)) ↔
      ∀ x y δ : ℤ, (x, y) ∈ A → (x + δ, y) ∈ A → (x, y + δ) ∈ A → δ = 0 :=
  isCornerFree_addGroup_iff

/-- Canonical coordinatewise cast embedding `(x, y) ↦ ((x : ℤ), (y : ℤ))` from `ℕ × ℕ` to
`ℤ × ℤ`. -/
def natToIntGridEmbedding : ℕ × ℕ ↪ ℤ × ℤ where
  toFun p := ((p.1 : ℤ), (p.2 : ℤ))
  inj' p q hpq := by
    simp only [Prod.mk.injEq, Nat.cast_inj] at hpq
    exact Prod.ext hpq.1 hpq.2

lemma natToIntGridEmbedding_coe :
    (natToIntGridEmbedding : ℕ × ℕ → ℤ × ℤ) = fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)) := by
  rfl

@[simp, grind =]
lemma natToIntGridEmbedding_apply (p : ℕ × ℕ) :
    natToIntGridEmbedding p = ((p.1 : ℤ), (p.2 : ℤ)) := by
  rfl

/-- Mapping a finite planar set `A : Finset (ℕ × ℕ)` into `ℤ × ℤ` via `natToIntGridEmbedding`
preserves and reflects `IsCornerFree`. -/
theorem isCornerFree_map_natToIntGridEmbedding {A : Finset (ℕ × ℕ)} :
    IsCornerFree ((A.map natToIntGridEmbedding : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ↔
      IsCornerFree (A : Set (ℕ × ℕ)) := by
  constructor
  · intro hInt x₁ y₁ x₂ y₂ hc
    have hc' :
        IsCorner ((A.map natToIntGridEmbedding : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
          (x₁ : ℤ) (y₁ : ℤ) (x₂ : ℤ) (y₂ : ℤ) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(x₁, y₁), hc.fst_fst_mem, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(x₁, y₂), hc.fst_snd_mem, rfl⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(x₂, y₁), hc.snd_fst_mem, rfl⟩)
      · exact_mod_cast hc.add_eq_add
    exact Nat.cast_inj.mp (hInt hc')
  · intro hNat x₁ y₁ x₂ y₂ hc
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hc.fst_fst_mem) with ⟨⟨a₁, b₁⟩, h11, heq11⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hc.fst_snd_mem) with ⟨⟨a₁', b₂⟩, h12, heq12⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hc.snd_fst_mem) with ⟨⟨a₂, b₁'⟩, h21, heq21⟩
    simp only [natToIntGridEmbedding_apply, Prod.mk.injEq] at heq11 heq12 heq21
    have ha₁' : a₁' = a₁ := Nat.cast_inj.mp (heq12.1.trans heq11.1.symm)
    have hb₁' : b₁' = b₁ := Nat.cast_inj.mp (heq21.2.trans heq11.2.symm)
    rw [ha₁'] at h12
    rw [hb₁'] at h21
    have hadd : a₁ + b₂ = a₂ + b₁ := by
      have hcast : (a₁ : ℤ) + (b₂ : ℤ) = (a₂ : ℤ) + (b₁ : ℤ) := by
        rw [heq11.1, heq12.2, heq21.1, heq11.2]
        exact hc.add_eq_add
      exact_mod_cast hcast
    have heq_nat : a₁ = a₂ := hNat ⟨h11, h12, h21, hadd⟩
    rw [← heq11.1, ← heq21.1, heq_nat]

/-- For `A : Finset (ℕ × ℕ)`, `IsCornerFree` holds if and only if `A` contains no triple casting to
`(x, y), (x + δ, y), (x, y + δ) ∈ ℤ × ℤ` with `δ ≠ 0`. -/
theorem isCornerFree_nat_iff_int {A : Finset (ℕ × ℕ)} :
    IsCornerFree (A : Set (ℕ × ℕ)) ↔
      ¬ ∃ x y δ : ℤ, δ ≠ 0 ∧
        (∃ p ∈ A, (p.1 : ℤ) = x ∧ (p.2 : ℤ) = y) ∧
        (∃ p ∈ A, (p.1 : ℤ) = x + δ ∧ (p.2 : ℤ) = y) ∧
        (∃ p ∈ A, (p.1 : ℤ) = x ∧ (p.2 : ℤ) = y + δ) := by
  rw [← isCornerFree_map_natToIntGridEmbedding, isCornerFree_int_iff]
  constructor
  · rintro h ⟨x, y, δ, hne, ⟨p₁, hp₁, hx₁, hy₁⟩, ⟨p₂, hp₂, hx₂, hy₂⟩, ⟨p₃, hp₃, hx₃, hy₃⟩⟩
    refine hne (h x y δ ?_ ?_ ?_)
    · exact Finset.mem_map.mpr ⟨p₁, hp₁, by simp [hx₁, hy₁]⟩
    · exact Finset.mem_map.mpr ⟨p₂, hp₂, by simp [hx₂, hy₂]⟩
    · exact Finset.mem_map.mpr ⟨p₃, hp₃, by simp [hx₃, hy₃]⟩
  · intro h x y δ h1 h2 h3
    by_contra hne
    rcases Finset.mem_map.mp h1 with ⟨p₁, hp₁, heq₁⟩
    rcases Finset.mem_map.mp h2 with ⟨p₂, hp₂, heq₂⟩
    rcases Finset.mem_map.mp h3 with ⟨p₃, hp₃, heq₃⟩
    simp only [natToIntGridEmbedding_apply, Prod.mk.injEq] at heq₁ heq₂ heq₃
    exact h ⟨x, y, δ, hne, ⟨p₁, hp₁, heq₁⟩, ⟨p₂, hp₂, heq₂⟩, ⟨p₃, hp₃, heq₃⟩⟩

/-- The image of the positive integer square `{1, ..., N}^2` in `ℕ × ℕ` under
`natToIntGridEmbedding` is `{1, ..., N}^2` in `ℤ × ℤ`. -/
theorem map_natToIntGridEmbedding_Icc_product (N : ℕ) :
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).map natToIntGridEmbedding =
      Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, Finset.mem_product, Finset.mem_Icc, natToIntGridEmbedding_apply,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, rfl, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨hx1, hxN⟩, ⟨hy1, hyN⟩⟩
    refine ⟨x.toNat, y.toNat, ?_, ?_⟩
    · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)⟩

end CornerCharacterizations

/-! ### 2. Maximum corner-free cardinality and density on $\{1, \dots, N\}^2$ -/

section ExtremalDensity

/-- Maximum cardinality of a corner-free subset of the discrete planar grid
`{1, ..., N} × {1, ..., N}`. -/
noncomputable def maxCornerFreeCard (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (ℕ × ℕ),
    A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧ IsCornerFree (A : Set (ℕ × ℕ)) ∧ #A = k}

lemma maxCornerFreeCard_def (N : ℕ) :
    maxCornerFreeCard N =
      sSup {k : ℕ | ∃ A : Finset (ℕ × ℕ),
        A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧ IsCornerFree (A : Set (ℕ × ℕ)) ∧ #A = k} := by
  rfl

private lemma bddAbove_cornerFreeCards (N : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset (ℕ × ℕ),
      A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧ IsCornerFree (A : Set (ℕ × ℕ)) ∧ #A = k} := by
  refine ⟨N ^ 2, ?_⟩
  rintro k ⟨A, hsub, _, rfl⟩
  calc
    #A ≤ #(Finset.Icc 1 N ×ˢ Finset.Icc 1 N) := Finset.card_le_card hsub
    _ = N ^ 2 := by simp [sq]

private lemma nonempty_cornerFreeCards (N : ℕ) :
    {k : ℕ | ∃ A : Finset (ℕ × ℕ),
      A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧
        IsCornerFree (A : Set (ℕ × ℕ)) ∧ #A = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, by simp, Finset.card_empty⟩

/-- Every corner-free subset `A ⊆ {1, ..., N} × {1, ..., N}` has cardinality at most
`maxCornerFreeCard N`. -/
theorem card_le_maxCornerFreeCard {N : ℕ} {A : Finset (ℕ × ℕ)}
    (hsub : A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hcf : IsCornerFree (A : Set (ℕ × ℕ))) :
    #A ≤ maxCornerFreeCard N :=
  le_csSup (bddAbove_cornerFreeCards N) ⟨A, hsub, hcf, rfl⟩

/-- For every `N : ℕ`, there exists a corner-free subset `A ⊆ {1, ..., N} × {1, ..., N}` attaining
`#A = maxCornerFreeCard N`. -/
theorem exists_subset_isCornerFree_card_eq_maxCornerFreeCard (N : ℕ) :
    ∃ A : Finset (ℕ × ℕ),
      A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ∧
        IsCornerFree (A : Set (ℕ × ℕ)) ∧ #A = maxCornerFreeCard N :=
  Nat.sSup_mem (nonempty_cornerFreeCards N) (bddAbove_cornerFreeCards N)

/-- `maxCornerFreeCard N` never exceeds `N ^ 2`. -/
theorem maxCornerFreeCard_le_sq (N : ℕ) : maxCornerFreeCard N ≤ N ^ 2 := by
  obtain ⟨A, hsub, _, hcard⟩ := exists_subset_isCornerFree_card_eq_maxCornerFreeCard N
  rw [← hcard]
  exact (Finset.card_le_card hsub).trans_eq (by simp [sq])

/-- `maxCornerFreeCard` is monotone in the grid side length `N`. -/
theorem maxCornerFreeCard_mono : Monotone maxCornerFreeCard := by
  intro M N hMN
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_subset_isCornerFree_card_eq_maxCornerFreeCard M
  rw [← hcard]
  apply card_le_maxCornerFreeCard _ hcf
  exact hsub.trans (Finset.product_subset_product
    (Finset.Icc_subset_Icc_right hMN) (Finset.Icc_subset_Icc_right hMN))

/-- For `1 ≤ N`, `{1, ..., N}^2` contains at least the corner-free singleton `{(1, 1)}`. -/
theorem one_le_maxCornerFreeCard {N : ℕ} (hN : 1 ≤ N) : 1 ≤ maxCornerFreeCard N := by
  have hsub : ({(1, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    rcases Finset.mem_singleton.mp hp with rfl
    simp [hN]
  have hcf : IsCornerFree ((({(1, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by simp
  simpa using card_le_maxCornerFreeCard hsub hcf

@[simp, grind =]
theorem maxCornerFreeCard_zero : maxCornerFreeCard 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using maxCornerFreeCard_le_sq 0)

@[simp, grind =]
theorem maxCornerFreeCard_one : maxCornerFreeCard 1 = 1 :=
  le_antisymm (by simpa using maxCornerFreeCard_le_sq 1) (one_le_maxCornerFreeCard le_rfl)

/-- On the $2 \times 2$ grid `{1, 2} × {1, 2}`, the maximum corner-free subset has size `3`
(attained by `{(1, 1), (2, 1), (2, 2)}`, while the full $4$-element grid contains a corner). -/
theorem maxCornerFreeCard_two : maxCornerFreeCard 2 = 3 := by
  apply le_antisymm
  · obtain ⟨A, hsub, hcf, hcard⟩ := exists_subset_isCornerFree_card_eq_maxCornerFreeCard 2
    rw [← hcard]
    have hle4 : #A ≤ 4 := (Finset.card_le_card hsub).trans_eq (by decide)
    by_contra! hlt
    have heq4 : #A = 4 := by omega
    have hfull : A = Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 :=
      Finset.eq_of_subset_of_card_le hsub (by simp [heq4])
    have hc : IsCorner (A : Set (ℕ × ℕ)) 1 1 2 2 := by
      rw [hfull]
      refine ⟨?_, ?_, ?_, by omega⟩ <;> simp
    have h12 : (1 : ℕ) = 2 := hcf hc
    omega
  · let W : Finset (ℕ × ℕ) := {(1, 1), (2, 1), (2, 2)}
    have hsub : W ⊆ Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 := by decide
    have hcf : IsCornerFree (W : Set (ℕ × ℕ)) := by
      intro x₁ y₁ x₂ y₂ hc
      have h1 := Finset.mem_coe.mp hc.fst_fst_mem
      have h2 := Finset.mem_coe.mp hc.fst_snd_mem
      have h3 := Finset.mem_coe.mp hc.snd_fst_mem
      have hadd := hc.add_eq_add
      simp only [W, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 h3
      omega
    have hcardW : #W = 3 := by decide
    simpa [hcardW] using card_le_maxCornerFreeCard hsub hcf

/-- Maximum density $\rho^{\angle}_3(N) = \mathrm{maxCornerFreeCard}(N) / N^2$ of a corner-free
subset of `{1, ..., N}^2` (taking value `0` at `N = 0`). -/
noncomputable def cornerFreeDensity (N : ℕ) : ℝ :=
  (maxCornerFreeCard N : ℝ) / (N : ℝ) ^ 2

lemma cornerFreeDensity_def :
    cornerFreeDensity = fun N : ℕ ↦ (maxCornerFreeCard N : ℝ) / (N : ℝ) ^ 2 := by
  rfl

lemma cornerFreeDensity_eq (N : ℕ) :
    cornerFreeDensity N = (maxCornerFreeCard N : ℝ) / (N : ℝ) ^ 2 := by
  rfl

@[simp, grind =]
theorem cornerFreeDensity_zero : cornerFreeDensity 0 = 0 := by
  simp [cornerFreeDensity_eq]

@[simp, grind =]
theorem cornerFreeDensity_one : cornerFreeDensity 1 = 1 := by
  simp [cornerFreeDensity_eq]

/-- On the $2 \times 2$ grid, $\rho^{\angle}_3(2) = 3 / 4$. -/
theorem cornerFreeDensity_two : cornerFreeDensity 2 = 3 / 4 := by
  rw [cornerFreeDensity_eq, maxCornerFreeCard_two]
  norm_num

/-- `cornerFreeDensity N` is nonnegative for every `N : ℕ`. -/
theorem cornerFreeDensity_nonneg (N : ℕ) : 0 ≤ cornerFreeDensity N := by
  rw [cornerFreeDensity_eq]
  positivity

/-- For `1 ≤ N`, `cornerFreeDensity N` is strictly positive. -/
theorem cornerFreeDensity_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cornerFreeDensity N := by
  rw [cornerFreeDensity_eq]
  have h1 : (1 : ℝ) ≤ (maxCornerFreeCard N : ℝ) := by exact_mod_cast one_le_maxCornerFreeCard hN
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
    positivity
  exact div_pos (lt_of_lt_of_le zero_lt_one h1) hNpos

/-- `cornerFreeDensity N ≤ 1` for every `N : ℕ`. -/
theorem cornerFreeDensity_le_one (N : ℕ) : cornerFreeDensity N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [cornerFreeDensity_eq, div_le_one (by positivity)]
    exact_mod_cast maxCornerFreeCard_le_sq N

/-- Every corner-free subset `A ⊆ {1, ..., N}^2` has normalized density `#A / N^2` bounded above
by `cornerFreeDensity N`. -/
theorem div_sq_le_cornerFreeDensity {N : ℕ} {A : Finset (ℕ × ℕ)}
    (hsub : A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (hcf : IsCornerFree (A : Set (ℕ × ℕ))) :
    (#A : ℝ) / (N : ℝ) ^ 2 ≤ cornerFreeDensity N := by
  rw [cornerFreeDensity_eq]
  gcongr
  exact_mod_cast card_le_maxCornerFreeCard hsub hcf

end ExtremalDensity

/-! ### 3. Ajtai–Szemerédi Corners Theorem asymptotic limit -/

section AjtaiSzemerediLimit

/-- **Ajtai–Szemerédi Corners Theorem (density form)**: the maximum corner-free grid density
$\rho^{\angle}_3(N)$ converges to `0` as `N → ∞`. -/
theorem tendsto_cornerFreeDensity_zero :
    Tendsto cornerFreeDensity atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (cornersTheoremBound ((ε / 4) / 9)), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hNb : cornersTheoremBound ((ε / 4) / 9) ≤ N + 1 :=
    (le_of_max_le_right hN).trans (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cornerFreeDensity_nonneg N)]
  by_contra! hge
  obtain ⟨A, hsub, hcf, hcard⟩ := exists_subset_isCornerFree_card_eq_maxCornerFreeCard N
  have hsub_range : A ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
    refine hsub.trans (Finset.product_subset_product ?_ ?_) <;>
      · intro x hx
        rw [Finset.mem_Icc] at hx
        exact Finset.mem_range.mpr (by omega)
  have hcard_ge : (ε / 4) * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (#A : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
      positivity
    have hA_eps : ε * (N : ℝ) ^ 2 ≤ (#A : ℝ) := by
      rw [cornerFreeDensity_eq, ← hcard, le_div_iff₀ hN_pos] at hge
      exact hge
    have hNp1 : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      push_cast
      nlinarith
    nlinarith
  exact corners_theorem_nat (by positivity) hNb A hsub_range hcard_ge hcf

/-- Asymptotic little-$o$ formulation of the Ajtai–Szemerédi theorem:
$\mathrm{maxCornerFreeCard}(N) = o(N^2)$ as $N \to \infty$. -/
theorem maxCornerFreeCard_isLittleO_sq :
    Asymptotics.IsLittleO atTop
      (fun N : ℕ ↦ (maxCornerFreeCard N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa [cornerFreeDensity_def] using tendsto_cornerFreeDensity_zero
  · filter_upwards [eventually_ge_atTop 1] with N hN hsq
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
      positivity
    linarith

end AjtaiSzemerediLimit

/-! ### 4. Skew-fiber $3$-AP reduction and Behrend's quantitative lower bound -/

section BehrendLowerBound

/-- **Skew-fiber $3$-AP pullback**: if `B : Set ℕ` contains no nontrivial $3$-term arithmetic
progression (`ThreeAPFree B`), and every point `(x, y) ∈ A` satisfies `x + 2 * y ∈ B`, then `A` is
corner-free. -/
theorem isCornerFree_of_add_two_mul_mem {B : Set ℕ} (hB : ThreeAPFree B)
    {A : Set (ℕ × ℕ)} (hAB : ∀ p ∈ A, p.1 + 2 * p.2 ∈ B) :
    IsCornerFree A := by
  intro x₁ y₁ x₂ y₂ hc
  have h1 : x₁ + 2 * y₁ ∈ B := hAB (x₁, y₁) hc.fst_fst_mem
  have h2 : x₁ + 2 * y₂ ∈ B := hAB (x₁, y₂) hc.fst_snd_mem
  have h3 : x₂ + 2 * y₁ ∈ B := hAB (x₂, y₁) hc.snd_fst_mem
  have h3ap : (x₁ + 2 * y₁) + (x₁ + 2 * y₂) = (x₂ + 2 * y₁) + (x₂ + 2 * y₁) := by
    have hadd := hc.add_eq_add
    omega
  have heq : x₁ + 2 * y₁ = x₁ + 2 * y₂ := threeAPFree_iff_eq_right.mp hB h1 h3 h2 h3ap
  have hadd := hc.add_eq_add
  omega

/-- Exact finite-grid reduction from `rothNumberNat` to `maxCornerFreeCard`: for every `N : ℕ`,
`(N / 4) * rothNumberNat (N / 2) ≤ maxCornerFreeCard N`. -/
theorem mul_rothNumberNat_le_maxCornerFreeCard (N : ℕ) :
    (N / 4) * rothNumberNat (N / 2) ≤ maxCornerFreeCard N := by
  obtain ⟨B, hB_sub, hB_card, hB_free⟩ := rothNumberNat_spec (N / 2)
  let K : ℕ := N / 4
  let c : ℕ := 2 * K + 1
  let B' : Finset ℕ := B.map (addRightEmbedding c)
  have hB'_free : ThreeAPFree (B' : Set ℕ) := by
    rw [threeAPFree_iff_eq_right]
    intro a ha b hb d hd habd
    rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b₀, hb₀, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hd) with ⟨d₀, hd₀, rfl⟩
    simp only [addRightEmbedding, Function.Embedding.coeFn_mk] at habd ⊢
    have h0 : a₀ + d₀ = b₀ + b₀ := by omega
    have heq : a₀ = d₀ := threeAPFree_iff_eq_right.mp hB_free
      (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (Finset.mem_coe.mpr hd₀) h0
    omega
  let φ : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + c - 2 * q.2, q.2)
  let S : Finset (ℕ × ℕ) := B ×ˢ Finset.Icc 1 K
  let A : Finset (ℕ × ℕ) := S.image φ
  have hA_sub : A ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨b, y⟩, hby, rfl⟩
    rcases Finset.mem_product.mp hby with ⟨hbB, hyK⟩
    have hbM : b < N / 2 := Finset.mem_range.mp (hB_sub hbB)
    rcases Finset.mem_Icc.mp hyK with ⟨hy1, hyK⟩
    simp only [φ, c, K, Finset.mem_product, Finset.mem_Icc]
    omega
  have hA_cf : IsCornerFree (A : Set (ℕ × ℕ)) := by
    refine isCornerFree_of_add_two_mul_mem hB'_free ?_
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨⟨b, y⟩, hby, rfl⟩
    rcases Finset.mem_product.mp hby with ⟨hbB, hyK⟩
    rcases Finset.mem_Icc.mp hyK with ⟨_, hyK⟩
    have hsum : b + c - 2 * y + 2 * y = b + c := by omega
    rw [Finset.mem_coe]
    exact Finset.mem_map.mpr ⟨b, hbB, by simpa [addRightEmbedding] using hsum.symm⟩
  have hφ_inj : Set.InjOn φ (S : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, y₁⟩ h1 ⟨b₂, y₂⟩ h2 heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨_, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨_, hy₂⟩
    rcases Finset.mem_Icc.mp hy₁ with ⟨_, hy₁K⟩
    rcases Finset.mem_Icc.mp hy₂ with ⟨_, hy₂K⟩
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨hx, rfl⟩
    exact Prod.ext (by omega) rfl
  have hA_card : #A = K * rothNumberNat (N / 2) := by
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, hB_card, Nat.card_Icc]
    have hK : K + 1 - 1 = K := by omega
    rw [hK, Nat.mul_comm]
  simpa [hA_card, K] using card_le_maxCornerFreeCard hA_sub hA_cf

private lemma two_thirds_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h1 : (23 / 24 : ℝ) ≤ Real.exp (-1 / 24) := by
    linarith [Real.add_one_le_exp (-1 / 24 : ℝ)]
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-2 / 3) := by
    calc
      (1 / 2 : ℝ) ≤ (23 / 24 : ℝ) ^ 16 := by norm_num
      _ ≤ (Real.exp (-1 / 24)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (-2 / 3) := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have h3 : Real.exp (2 / 3) ≤ 2 := by
    have hmul : Real.exp (2 / 3) * Real.exp (-2 / 3) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (2 / 3) := Real.exp_pos _
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at hlog

private lemma behrend_u_ge_two_mul {L s r : ℝ} {n : ℕ}
    (hs_ge : (15 : ℝ) ≤ s) (hs_sq : s ^ 2 = L) (hr_eq : r = Real.sqrt 2 * s)
    (hn_lt : (n : ℝ) < r + 1) (hn_pos : 0 < (n : ℝ)) :
    (n : ℝ) ≤ 2 * s ∧ 2 * (n : ℝ) ≤ (2 : ℝ) ^ (L / (n : ℝ) - 1) := by
  have hs_pos : 0 < s := by linarith
  have hsqrt2_lt : Real.sqrt 2 < 29 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hn_le_bound : (n : ℝ) ≤ (31 / 20 : ℝ) * s := by nlinarith
  have hn_le_2s : (n : ℝ) ≤ 2 * s := by linarith
  refine ⟨hn_le_2s, ?_⟩
  have hLn_ge : (20 / 31 : ℝ) * s ≤ L / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    nlinarith [hs_sq]
  let y : ℝ := (L / (n : ℝ) - 1) * Real.log 2 / 16
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := two_thirds_le_log_two
  have hy_ge : s / 42 ≤ y := by
    dsimp [y]
    nlinarith
  have hy_low : (5 / 14 : ℝ) ≤ y := by linarith
  have h1y : (19 / 14 : ℝ) ≤ 1 + y := by linarith
  have hpow12 : (19 / 14 : ℝ) ^ 12 ≤ (1 + y) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) h1y 12
  have hpow4 : 4 * y ≤ (1 + y) ^ 4 := by
    have hnonneg : 0 ≤ 1 + 6 * y ^ 2 + 4 * y ^ 3 + y ^ 4 := by positivity
    nlinarith
  have hpow16 : ((19 / 14 : ℝ) ^ 12) * (4 * y) ≤ (1 + y) ^ 16 := by
    calc
      ((19 / 14 : ℝ) ^ 12) * (4 * y) ≤ (1 + y) ^ 12 * (1 + y) ^ 4 :=
        mul_le_mul hpow12 hpow4 (by positivity) (by positivity)
      _ = (1 + y) ^ 16 := by ring
  have hexp16 : (1 + y) ^ 16 ≤ Real.exp (16 * y) := by
    have h2 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    calc
      (1 + y) ^ 16 ≤ (Real.exp y) ^ 16 := pow_le_pow_left₀ (by positivity) h2 16
      _ = Real.exp (16 * y) := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hu_exp : (2 : ℝ) ^ (L / (n : ℝ) - 1) = Real.exp (16 * y) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [y]
    ring
  have hnum : (31 / 10 : ℝ) ≤ ((19 / 14 : ℝ) ^ 12) * (4 / 42) := by norm_num
  rw [hu_exp]
  nlinarith

private lemma behrend_bern_step {u : ℝ} {n : ℕ} (hn_ge3 : 3 ≤ n) (hu_ge : 2 * (n : ℝ) ≤ u) :
    (1 / 2 : ℝ) * u ^ (n - 2) ≤ (⌊u⌋₊ : ℝ) ^ (n - 2) := by
  have hu_ge6 : 6 ≤ u := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
    linarith
  have hu_pos : 0 < u := by linarith
  have hinv_le1 : 1 / u ≤ 1 := div_le_one_of_le₀ (by linarith) hu_pos.le
  have hd_gt : u * (1 - 1 / u) ≤ (⌊u⌋₊ : ℝ) := by
    have hlt : u - 1 < (⌊u⌋₊ : ℝ) := Nat.sub_one_lt_floor u
    have heq : u * (1 - 1 / u) = u - 1 := by
      field_simp [hu_pos.ne']
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / u) ^ (n - 2) := by
    have h1 : 1 + ((n - 2 : ℕ) : ℝ) * (-(1 / u)) ≤ (1 + -(1 / u)) ^ (n - 2) :=
      one_add_mul_le_pow (by linarith) (n - 2)
    have h2 : ((n - 2 : ℕ) : ℝ) * (1 / u) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hu_pos]
      have hn2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
      linarith
    have heq_base : (1 + -(1 / u)) ^ (n - 2) = (1 - 1 / u) ^ (n - 2) := by ring
    linarith
  calc
    (1 / 2 : ℝ) * u ^ (n - 2)
      ≤ (1 - 1 / u) ^ (n - 2) * u ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hbern (pow_nonneg hu_pos.le _)
    _ = (u * (1 - 1 / u)) ^ (n - 2) := by rw [mul_comm, mul_pow]
    _ ≤ (⌊u⌋₊ : ℝ) ^ (n - 2) := pow_le_pow_left₀ (by nlinarith) hd_gt (n - 2)

private lemma behrend_u_pow_eq {M : ℝ} {L : ℝ} {n : ℕ}
    (hM_rpow : M = (2 : ℝ) ^ L) (hn_ge3 : 3 ≤ n) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (L / (n : ℝ) - 1)) ^ (n - 2) =
      M * (2 : ℝ) ^ (-(2 * L / (n : ℝ)) - ((n : ℝ) - 1)) := by
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  rw [← Real.rpow_natCast, hn2_cast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    hM_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn_ne]
  ring

private lemma rothNumberNat_behrend_sharp {M : ℕ}
    (hM : (2 : ℕ) ^ 225 ≤ M) :
    (M : ℝ) * (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (M : ℝ))) /
        (4 * Real.sqrt (Real.logb 2 (M : ℝ))) ≤
      (rothNumberNat M : ℝ) := by
  let L : ℝ := Real.logb 2 (M : ℝ)
  let s : ℝ := Real.sqrt L
  have hM_pos_nat : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  have hL_ge : (225 : ℝ) ≤ L := by
    have hcast : ((2 : ℝ) ^ (225 : ℕ)) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlog : Real.logb 2 ((2 : ℝ) ^ (225 : ℕ)) ≤ L :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
    have hpow : Real.logb 2 ((2 : ℝ) ^ (225 : ℕ)) = 225 := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hs_ge : (15 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = L := Real.sq_sqrt (by linarith)
  let r : ℝ := Real.sqrt (2 * L)
  have hr_eq : r = Real.sqrt 2 * s := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) L
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  let n : ℕ := ⌈r⌉₊
  have hn_ge_r : r ≤ (n : ℝ) := Nat.le_ceil r
  have hn_lt : (n : ℝ) < r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_ge3 : 3 ≤ n := by
    have hr_gt2 : (2 : ℝ) < r := by nlinarith
    have hlt : 2 < n := Nat.lt_ceil.mpr hr_gt2
    omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hn_le_2s, hu_ge_2n'⟩ := behrend_u_ge_two_mul hs_ge hs_sq hr_eq hn_lt hn_pos
  let u : ℝ := (M : ℝ) ^ (n : ℝ)⁻¹ / 2
  let d : ℕ := ⌊u⌋₊
  have hM_rpow : (M : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hM_pos).symm
  have hu_eq : u = (2 : ℝ) ^ (L / (n : ℝ) - 1) := by
    change (M : ℝ) ^ (n : ℝ)⁻¹ / 2 = (2 : ℝ) ^ (L / (n : ℝ) - 1)
    rw [hM_rpow, ← Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one,
      ← div_eq_mul_inv]
  have hu_ge_2n : 2 * (n : ℝ) ≤ u := hu_eq ▸ hu_ge_2n'
  have hu_ge6 : 6 ≤ u := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
    linarith
  have hd_ne : d ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ u)).ne'
  have h2d_le_M : (2 * d - 1) ^ n ≤ M := by
    refine (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans ?_
    suffices hcast : ((2 * d) ^ n : ℝ) ≤ (M : ℝ) from mod_cast hcast
    have h2d : (2 * (d : ℝ)) ≤ (M : ℝ) ^ (n : ℝ)⁻¹ := by
      have hfl : (d : ℝ) ≤ u := Nat.floor_le (by linarith)
      change (d : ℝ) ≤ (M : ℝ) ^ (n : ℝ)⁻¹ / 2 at hfl
      linarith
    calc
      ((2 * d) ^ n : ℝ) = (2 * (d : ℝ)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((M : ℝ) ^ (n : ℝ)⁻¹) ^ (n : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2d (by positivity)
      _ = (M : ℝ) := by
        rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have hroth_mono : (rothNumberNat ((2 * d - 1) ^ n) : ℝ) ≤ (rothNumberNat M : ℝ) := by
    exact_mod_cast rothNumberNat.mono h2d_le_M
  have haux : ((d : ℝ) ^ (n - 2) / (n : ℝ)) ≤ (rothNumberNat ((2 * d - 1) ^ n) : ℝ) :=
    Behrend.bound_aux hd_ne (by omega)
  have hd_pow : (1 / 2 : ℝ) * u ^ (n - 2) ≤ (d : ℝ) ^ (n - 2) :=
    behrend_bern_step hn_ge3 hu_ge_2n
  have hu_pow :
      (1 / 2 : ℝ) * u ^ (n - 2) =
        (M : ℝ) * (2 : ℝ) ^ (-(2 * L / (n : ℝ)) - ((n : ℝ) - 1)) := by
    rw [hu_eq]
    exact behrend_u_pow_eq hM_rpow hn_ge3
  have hexp_ge :
      -2 * r ≤ -(2 * L / (n : ℝ)) - ((n : ℝ) - 1) := by
    have hdiv : 2 * L / (n : ℝ) ≤ r := by
      rw [div_le_iff₀ hn_pos]
      have hr2 : r ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
      nlinarith
    linarith
  have h2_mono :
      (2 : ℝ) ^ (-2 * r) ≤ (2 : ℝ) ^ (-(2 * L / (n : ℝ)) - ((n : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hn_le_4s : (n : ℝ) ≤ 4 * s := by linarith
  calc
    (M : ℝ) * (2 : ℝ) ^ (-2 * r) / (4 * s)
      ≤ (M : ℝ) * (2 : ℝ) ^ (-(2 * L / (n : ℝ)) - ((n : ℝ) - 1)) / (n : ℝ) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2_mono hM_pos.le) hn_pos hn_le_4s
    _ = (1 / 2 : ℝ) * u ^ (n - 2) / (n : ℝ) := by rw [hu_pow]
    _ ≤ (d : ℝ) ^ (n - 2) / (n : ℝ) := by gcongr
    _ ≤ (rothNumberNat ((2 * d - 1) ^ n) : ℝ) := haux
    _ ≤ (rothNumberNat M : ℝ) := hroth_mono

/-- **Explicit Behrend bound on planar corner-free density**: for every `N ≥ 2 ^ 226`,
$\rho^{\angle}_3(N) \ge 2^{-2\sqrt{2}\sqrt{\log_2 N}} / (128 \sqrt{\log_2 N})$. -/
theorem behrend_cornerFreeDensity_explicit {N : ℕ} (hN : (2 : ℕ) ^ 226 ≤ N) :
    (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ))) /
        (128 * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
      cornerFreeDensity N := by
  let M : ℕ := N / 2
  have hM : (2 : ℕ) ^ 225 ≤ M := by
    dsimp [M]
    omega
  have hN_ge16 : 16 ≤ N := le_trans (by norm_num) hN
  have hM_ge2 : 2 ≤ M := le_trans (by norm_num) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_lt_of_le Nat.zero_lt_two hM_ge2
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (by decide : 0 < 16) hN_ge16
    exact_mod_cast this
  have hMN : (M : ℝ) ≤ (N : ℝ) := by
    have : M ≤ N := Nat.div_le_self N 2
    exact_mod_cast this
  have hlogM_le : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hM_pos hMN
  have hlogM_pos : 1 ≤ Real.logb 2 (M : ℝ) := by
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    calc
      (1 : ℝ) = Real.logb 2 2 := by simp
      _ ≤ Real.logb 2 (M : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2M
  have hsqrt_le : Real.sqrt (Real.logb 2 (M : ℝ)) ≤ Real.sqrt (Real.logb 2 (N : ℝ)) :=
    Real.sqrt_le_sqrt hlogM_le
  have hsqrtN_pos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) :=
    lt_of_lt_of_le (by positivity) hsqrt_le
  have hexp_le :
      -2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
        -2 * Real.sqrt (2 * Real.logb 2 (M : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hpow_le :
      (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (M : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hKM : (N : ℝ) ^ 2 / 32 ≤ ((N / 4 : ℕ) : ℝ) * (M : ℝ) := by
    have hK_nat : N ≤ 8 * (N / 4) := by omega
    have hM_nat : N ≤ 4 * (N / 2) := by omega
    have hK_real : (N : ℝ) / 8 ≤ ((N / 4 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ 8 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hK_nat
      linarith
    have hM_real : (N : ℝ) / 4 ≤ (M : ℝ) := by
      have : (N : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hM_nat
      linarith
    nlinarith
  have hroth := rothNumberNat_behrend_sharp hM
  have hgrid : (((N / 4) * rothNumberNat M : ℕ) : ℝ) ≤ (maxCornerFreeCard N : ℝ) := by
    exact_mod_cast mul_rothNumberNat_le_maxCornerFreeCard N
  rw [cornerFreeDensity_eq, le_div_iff₀ (by positivity)]
  calc
    (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ))) /
        (128 * Real.sqrt (Real.logb 2 (N : ℝ))) * (N : ℝ) ^ 2
      = ((N : ℝ) ^ 2 / 32) *
          ((2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ))) /
            (4 * Real.sqrt (Real.logb 2 (N : ℝ)))) := by ring
    _ ≤ (((N / 4 : ℕ) : ℝ) * (M : ℝ)) *
          ((2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (M : ℝ))) /
            (4 * Real.sqrt (Real.logb 2 (M : ℝ)))) := by
        refine mul_le_mul hKM ?_ (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) hpow_le (by positivity) (by linarith)
    _ = ((N / 4 : ℕ) : ℝ) *
          ((M : ℝ) * (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (M : ℝ))) /
            (4 * Real.sqrt (Real.logb 2 (M : ℝ)))) := by ring
    _ ≤ ((N / 4 : ℕ) : ℝ) * (rothNumberNat M : ℝ) := by gcongr
    _ = (((N / 4) * rothNumberNat M : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
    _ ≤ (maxCornerFreeCard N : ℝ) := hgrid

private lemma tendsto_logb_two_nat_atTop :
    Tendsto (fun N : ℕ ↦ Real.logb 2 (N : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) atTop atTop :=
    Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  exact h1.comp tendsto_natCast_atTop_atTop

/-- **Behrend asymptotic lower bound on planar corner-free density**: there exists
$g(N) = o(\sqrt{\log_2 N})$ such that eventually
$\rho^{\angle}_3(N) \ge 2^{-2\sqrt{2}\sqrt{\log_2 N} + g(N)}$. -/
theorem behrend_cornerFreeDensity_lower_bound :
    ∃ g : ℕ → ℝ,
      Asymptotics.IsLittleO atTop g (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
      ∀ᶠ (N : ℕ) in atTop,
        (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + g N) ≤
          cornerFreeDensity N := by
  let g : ℕ → ℝ := fun N ↦ -7 - Real.logb 2 (Real.sqrt (Real.logb 2 (N : ℝ)))
  refine ⟨g, ?_, ?_⟩
  · have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_logb_two_nat_atTop
    have hconst :
        Asymptotics.IsLittleO atTop (fun _ : ℕ ↦ (-7 : ℝ))
          (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) :=
      Asymptotics.isLittleO_const_left.mpr
        (Or.inr (hsqrt_top.congr fun N ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm))
    have hlog :
        Asymptotics.IsLittleO atTop
          (fun N : ℕ ↦ Real.logb 2 (Real.sqrt (Real.logb 2 (N : ℝ))))
          (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by
      have hbase : Asymptotics.IsLittleO atTop (fun x : ℝ ↦ Real.logb 2 x) (fun x : ℝ ↦ x) := by
        have h1 : Asymptotics.IsLittleO atTop Real.log (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
          isLittleO_log_rpow_atTop zero_lt_one
        have h2 : Asymptotics.IsLittleO atTop Real.log (fun x : ℝ ↦ x) := by
          refine h1.congr' EventuallyEq.rfl ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
          exact Real.rpow_one x
        simpa [Real.logb, div_eq_inv_mul] using h2.const_mul_left (Real.log 2)⁻¹
      exact hbase.comp_tendsto hsqrt_top
    simpa [g, sub_eq_add_neg] using hconst.add hlog.neg_left
  · filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ 226)] with N hN
    have hexp := behrend_cornerFreeDensity_explicit hN
    have hlog_pos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) := by
      have h2nat : 2 ≤ N := le_trans (by norm_num) hN
      have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2nat
      have h1 : 1 ≤ Real.logb 2 (N : ℝ) := by
        calc
          (1 : ℝ) = Real.logb 2 2 := by simp
          _ ≤ Real.logb 2 (N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2N
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one h1)
    have hdenom :
        (128 * Real.sqrt (Real.logb 2 (N : ℝ))) =
          (2 : ℝ) ^ (7 + Real.logb 2 (Real.sqrt (Real.logb 2 (N : ℝ)))) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hlog_pos]
      norm_num
    have hrew :
        (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ)) + g N) =
          (2 : ℝ) ^ (-2 * Real.sqrt 2 * Real.sqrt (Real.logb 2 (N : ℝ))) /
            (128 * Real.sqrt (Real.logb 2 (N : ℝ))) := by
      rw [hdenom, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [g]
      ring
    rwa [hrew]

end BehrendLowerBound

/-! ### 5. Open conjectures on planar corner-free grid density -/

section OpenConjectures

/-- **Sub-Square-Root-Logarithmic Corner-Free Density Conjecture** (Linial–Shraibman,
*Discrete Analysis* 2021:19): there exists $g(N) = o(\sqrt{\log_2 N})$ such that
$\rho^{\angle}_3(N) \ge 2^{-g(N)}$ for all sufficiently large $N$. -/
def CornerFreeSubSqrtLogConjecture : Prop :=
  ∃ g : ℕ → ℝ,
    Asymptotics.IsLittleO atTop g (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
    ∀ᶠ N in atTop, (2 : ℝ) ^ (-g N) ≤ cornerFreeDensity N

lemma cornerFreeSubSqrtLogConjecture_def :
    CornerFreeSubSqrtLogConjecture =
      (∃ g : ℕ → ℝ,
        Asymptotics.IsLittleO atTop g (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
        ∀ᶠ N in atTop, (2 : ℝ) ^ (-g N) ≤ cornerFreeDensity N) := by
  rfl

@[simp, grind =]
lemma cornerFreeSubSqrtLogConjecture_iff :
    CornerFreeSubSqrtLogConjecture ↔
      ∃ g : ℕ → ℝ,
        Asymptotics.IsLittleO atTop g (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) ∧
        ∀ᶠ N in atTop, (2 : ℝ) ^ (-g N) ≤ cornerFreeDensity N := by
  rfl

/-- `CornerFreeSubSqrtLogConjecture` holds if and only if
$\log_2(\rho^{\angle}_3(N)) / \sqrt{\log_2 N} \to 0$ as $N \to \infty$. -/
theorem cornerFreeSubSqrtLogConjecture_iff_tendsto :
    CornerFreeSubSqrtLogConjecture ↔
      Tendsto (fun N : ℕ ↦ Real.logb 2 (cornerFreeDensity N) / Real.sqrt (Real.logb 2 (N : ℝ)))
        atTop (nhds 0) := by
  rw [cornerFreeSubSqrtLogConjecture_iff]
  constructor
  · rintro ⟨g, hg_o, hg_le⟩
    have hg_lim :
        Tendsto (fun N : ℕ ↦ -g N / Real.sqrt (Real.logb 2 (N : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ g N / Real.sqrt (Real.logb 2 (N : ℝ))) atTop (nhds 0) :=
        hg_o.tendsto_div_nhds_zero
      simpa [neg_div] using h1.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hg_le, eventually_ge_atTop 2] with N hN hN2
      have hpos_den : 0 < cornerFreeDensity N := cornerFreeDensity_pos (by omega)
      have hlog_ge : -g N ≤ Real.logb 2 (cornerFreeDensity N) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_nonneg _
      exact div_le_div_of_nonneg_right hlog_ge hsqrt_nonneg
    · filter_upwards [eventually_ge_atTop 2] with N hN2
      have hpos_den : 0 < cornerFreeDensity N := cornerFreeDensity_pos (by omega)
      have hle1 : cornerFreeDensity N ≤ 1 := cornerFreeDensity_le_one N
      have hlog_nonpos : Real.logb 2 (cornerFreeDensity N) ≤ 0 := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_den hle1
        simpa using h1
      exact div_nonpos_of_nonpos_of_nonneg hlog_nonpos (Real.sqrt_nonneg _)
  · intro hlim
    refine ⟨fun N ↦ -Real.logb 2 (cornerFreeDensity N), ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff_tendsto']
      · have hneg := hlim.neg
        simpa [neg_div] using hneg
      · filter_upwards [eventually_ge_atTop 2] with N hN2 hzero
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have h1 : 1 ≤ Real.logb 2 (N : ℝ) := by
          calc
            (1 : ℝ) = Real.logb 2 2 := by simp
            _ ≤ Real.logb 2 (N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2N
        have hpos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
        linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      have hpos : 0 < cornerFreeDensity N := cornerFreeDensity_pos hN1
      rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-- **Poly-Double-Logarithmic Corner-Free Density Conjecture** (Linial–Shraibman,
*Discrete Analysis* 2021:19): there exists a constant $C > 0$ such that
$\rho^{\angle}_3(N) \ge 2^{-(\log_2 \log_2 N)^C}$ for all sufficiently large $N$. -/
def CornerFreePolyLogLogConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ (N : ℕ) in atTop,
      (2 : ℝ) ^ (-(Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) ≤ cornerFreeDensity N

lemma cornerFreePolyLogLogConjecture_def :
    CornerFreePolyLogLogConjecture =
      (∃ C : ℝ, 0 < C ∧
        ∀ᶠ (N : ℕ) in atTop,
          (2 : ℝ) ^ (-(Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) ≤ cornerFreeDensity N) := by
  rfl

@[simp, grind =]
lemma cornerFreePolyLogLogConjecture_iff :
    CornerFreePolyLogLogConjecture ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ (N : ℕ) in atTop,
          (2 : ℝ) ^ (-(Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) ≤ cornerFreeDensity N := by
  rfl

/-- `CornerFreePolyLogLogConjecture` is equivalent to the existence of a positive natural exponent
`k ≥ 1` such that $\rho^{\angle}_3(N) \ge 2^{-(\log_2 \log_2 N)^k}$ eventually. -/
theorem cornerFreePolyLogLogConjecture_iff_exists_nat :
    CornerFreePolyLogLogConjecture ↔
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ᶠ (N : ℕ) in atTop,
          (2 : ℝ) ^ (-((Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k)) ≤ cornerFreeDensity N := by
  rw [cornerFreePolyLogLogConjecture_iff]
  constructor
  · rintro ⟨C, hC, hEv⟩
    let k : ℕ := max 1 ⌈C⌉₊
    refine ⟨k, le_max_left 1 ⌈C⌉₊, ?_⟩
    filter_upwards [hEv, eventually_ge_atTop 16] with N hN hN16
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hlogN : 4 ≤ Real.logb 2 (N : ℝ) := by
      have hlog16 : Real.logb 2 16 = 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h16]
    have hllN : 1 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have h2le : (2 : ℝ) ≤ Real.logb 2 (N : ℝ) := by linarith
      calc
        (1 : ℝ) = Real.logb 2 2 := by simp
        _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
    have hCk : C ≤ (k : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
    have hpow_le :
        (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C ≤
          (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hllN hCk
    have hbase :
        (2 : ℝ) ^ (-((Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k)) ≤
          (2 : ℝ) ^ (-(Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact hbase.trans hN
  · rintro ⟨k, hk, hEv⟩
    refine ⟨(k : ℝ), by exact_mod_cast hk, ?_⟩
    filter_upwards [hEv] with N hN
    simpa [Real.rpow_natCast] using hN

/-- The poly-double-logarithmic conjecture implies the sub-square-root-logarithmic conjecture. -/
theorem CornerFreePolyLogLogConjecture.to_subSqrtLog
    (h : CornerFreePolyLogLogConjecture) : CornerFreeSubSqrtLogConjecture := by
  obtain ⟨k, hk, hEv⟩ := cornerFreePolyLogLogConjecture_iff_exists_nat.mp h
  rw [cornerFreeSubSqrtLogConjecture_iff]
  refine ⟨fun N ↦ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k, ?_, hEv⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : Asymptotics.IsLittleO atTop Real.log (fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * (k : ℝ)))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hlogb :
      Asymptotics.IsLittleO atTop
        (fun x : ℝ ↦ Real.logb 2 x) (fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * (k : ℝ)))) := by
    simpa [Real.logb, div_eq_inv_mul] using h1.const_mul_left (Real.log 2)⁻¹
  have hpow :
      Asymptotics.IsLittleO atTop
        (fun x : ℝ ↦ (Real.logb 2 x) ^ k)
        (fun x : ℝ ↦ (x ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ k) := by
    have hlim :
        Tendsto (fun x : ℝ ↦ Real.logb 2 x / x ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (nhds 0) :=
      hlogb.tendsto_div_nhds_zero
    have hlim_pow :
        Tendsto (fun x : ℝ ↦ (Real.logb 2 x / x ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ k)
          atTop (nhds 0) := by
      simpa [ zero_pow (Nat.ne_of_gt hk) ] using hlim.pow k
    rw [Asymptotics.isLittleO_iff_tendsto']
    · simpa [div_pow] using hlim_pow
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx hzero
      have hpos : 0 < (x ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ k := by positivity
      linarith
  have hpow_sqrt :
      Asymptotics.IsLittleO atTop (fun x : ℝ ↦ (Real.logb 2 x) ^ k) Real.sqrt := by
    refine hpow.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    congr 1
    field_simp [hk_pos.ne']
  exact hpow_sqrt.comp_tendsto tendsto_logb_two_nat_atTop

end OpenConjectures

end Finset
