module

public import PaperLib.Geometry.Convex.Piercing.LinePiercing

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Gallai's Compact-Interval Piercing Theorem and Planar Line Projections

Min-max duality between matching and point-piercing numbers for finite families of nonempty
compact intervals on the real line $\mathbb{R}$, together with parallel-line piercing bounds
obtained by linear projection in dimension $2$, proved under standard Lean axioms:

- **Nonempty compact intervals**: `SetFamily.IsCompactInterval`, endpoint and order-completeness
  properties, the topological-convex characterization
  `SetFamily.isCompactInterval_iff_nonempty_isCompact_convex` ($I = [a, b]$ with $a \le b$ if and
  only if $I$ is nonempty, compact, and convex in $\mathbb{R}$), and preservation under continuous
  linear and affine maps into $\mathbb{R}$.
- **Gallai's interval piercing theorem**: exact equality $\tau(\mathcal{F}) = \nu(\mathcal{F})$
  (`SetFamily.piercingNumber_eq_matchingNumber_of_isCompactInterval`,
  `SetFamily.natPiercingNumber_eq_matchingNumber_of_isCompactInterval`) proved by strong greedy
  induction on $|\mathcal{F}|$ at the minimum right endpoint, together with the $(p + 1, 2)$ upper
  bounds `SetFamily.piercingNumber_le_of_isCompactInterval` and
  `SetFamily.natPiercingNumber_le_of_isCompactInterval`.
- **Parallel-line piercing via linear projection**: pushforward monotonicity of
  `SetFamily.matchingNumber` (`SetFamily.matchingNumber_mapFamily_le`), parallel-line piercing
  along $\ker \varphi$ for any $2$-dimensional Hausdorff real topological vector space
  (`SetFamily.exists_parallel_isAffineLine_piercing_of_finrank_eq_two`), and planar $p$-line
  piercing on `EuclideanSpace ℝ (Fin 2)` (`SetFamily.isPiercedByLines_of_hasPQProperty_plane`,
  `SetFamily.linePiercingNumber_le_of_hasPQProperty_plane`).
- **Sharpness and non-convex counterexample**: `SetFamily.disjointCompactIntervals` realizing
  $\tau(\mathcal{F}) = \nu(\mathcal{F}) = k$ for every $k \in \mathbb{N}$, and
  `SetFamily.nonconvexCompactPairs` ($\{\{0, 1\}, \{1, 2\}, \{0, 2\}\}$) separating compact
  non-convex sets ($\nu = 1 < 2 = \tau$) from `SetFamily.IsCompactInterval`.

## Main declarations

- `SetFamily.IsCompactInterval`, `SetFamily.isCompactInterval_Icc`,
  `SetFamily.isCompactInterval_iff_nonempty_isCompact_convex`,
  `SetFamily.isCompactInterval_image_linearMap`,
  `SetFamily.isCompactInterval_image_continuousLinearMap`,
  `SetFamily.isCompactInterval_image_affineMap`.
- `SetFamily.piercingNumber_eq_matchingNumber_of_isCompactInterval`,
  `SetFamily.natPiercingNumber_eq_matchingNumber_of_isCompactInterval`,
  `SetFamily.piercingNumber_le_of_isCompactInterval`,
  `SetFamily.natPiercingNumber_le_of_isCompactInterval`.
- `SetFamily.matchingNumber_mapFamily_le`, `SetFamily.HasPQProperty.mapFamily_succ_two`,
  `SetFamily.exists_parallel_isAffineLine_piercing_of_finrank_eq_two`,
  `SetFamily.isPiercedByLines_of_hasPQProperty_of_finrank_eq_two`,
  `SetFamily.linePiercingNumber_le_of_hasPQProperty_of_finrank_eq_two`,
  `SetFamily.isPiercedByLines_of_hasPQProperty_plane`,
  `SetFamily.linePiercingNumber_le_of_hasPQProperty_plane`.
- `SetFamily.disjointCompactIntervals`, `SetFamily.piercingNumber_disjointCompactIntervals`,
  `SetFamily.nonconvexCompactPairs`, `SetFamily.piercingNumber_nonconvexCompactPairs`.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Affine

namespace SetFamily

/-! ### 1. Nonempty compact intervals in `ℝ` -/

section CompactInterval

/-- A subset `I ⊆ ℝ` is a *nonempty compact interval* if `I = Set.Icc a b` for some real
endpoints `a ≤ b`. -/
def IsCompactInterval (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b

theorem isCompactInterval_def (I : Set ℝ) :
    IsCompactInterval I = (∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b) := by rfl

@[grind =]
theorem isCompactInterval_iff {I : Set ℝ} :
    IsCompactInterval I ↔ ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b := by rfl

/-- Every closed interval `Set.Icc a b` with `a ≤ b` is a nonempty compact interval. -/
theorem isCompactInterval_Icc {a b : ℝ} (hab : a ≤ b) :
    IsCompactInterval (Set.Icc a b) :=
  ⟨a, b, hab, rfl⟩

/-- Every nonempty compact interval is nonempty. -/
theorem IsCompactInterval.nonempty {I : Set ℝ} (h : IsCompactInterval I) :
    I.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact Set.nonempty_Icc.mpr hab

/-- Every nonempty compact interval is compact in `ℝ`. -/
theorem IsCompactInterval.isCompact {I : Set ℝ} (h : IsCompactInterval I) :
    IsCompact I := by
  obtain ⟨_, _, -, rfl⟩ := h
  exact isCompact_Icc

/-- Every nonempty compact interval is convex over `ℝ`. -/
theorem IsCompactInterval.convex {I : Set ℝ} (h : IsCompactInterval I) :
    Convex ℝ I := by
  obtain ⟨a, b, -, rfl⟩ := h
  exact convex_Icc a b

/-- Every nonempty compact interval is closed in `ℝ`. -/
theorem IsCompactInterval.isClosed {I : Set ℝ} (h : IsCompactInterval I) :
    IsClosed I :=
  h.isCompact.isClosed

/-- Every nonempty compact interval is bounded below in `ℝ`. -/
theorem IsCompactInterval.bddBelow {I : Set ℝ} (h : IsCompactInterval I) :
    BddBelow I :=
  h.isCompact.bddBelow

/-- Every nonempty compact interval is bounded above in `ℝ`. -/
theorem IsCompactInterval.bddAbove {I : Set ℝ} (h : IsCompactInterval I) :
    BddAbove I :=
  h.isCompact.bddAbove

/-- The empty set is not a nonempty compact interval. -/
@[simp]
theorem not_isCompactInterval_empty : ¬ IsCompactInterval ∅ :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every singleton `{x}` in `ℝ` is a nonempty compact interval. -/
@[simp]
theorem isCompactInterval_singleton (x : ℝ) : IsCompactInterval {x} :=
  ⟨x, x, le_rfl, (Set.Icc_self x).symm⟩

/-- Every nonempty compact interval contains its infimum. -/
theorem IsCompactInterval.sInf_mem {I : Set ℝ} (h : IsCompactInterval I) :
    sInf I ∈ I :=
  h.isCompact.sInf_mem h.nonempty

/-- Every nonempty compact interval contains its supremum. -/
theorem IsCompactInterval.sSup_mem {I : Set ℝ} (h : IsCompactInterval I) :
    sSup I ∈ I :=
  h.isCompact.sSup_mem h.nonempty

/-- The infimum of a nonempty compact interval never exceeds its supremum. -/
theorem IsCompactInterval.sInf_le_sSup {I : Set ℝ} (h : IsCompactInterval I) :
    sInf I ≤ sSup I :=
  csInf_le h.bddBelow h.sSup_mem

/-- Canonical endpoint representation `I = Set.Icc (sInf I) (sSup I)` of a nonempty compact
interval. -/
theorem IsCompactInterval.eq_Icc_sInf_sSup {I : Set ℝ} (h : IsCompactInterval I) :
    I = Set.Icc (sInf I) (sSup I) := by
  apply Set.Subset.antisymm
  · exact fun x hx ↦ ⟨csInf_le h.bddBelow hx, le_csSup h.bddAbove hx⟩
  · exact h.convex.ordConnected.out h.sInf_mem h.sSup_mem

/-- A subset `I ⊆ ℝ` is a nonempty compact interval if and only if it is nonempty, compact, and
convex in `ℝ`. -/
theorem isCompactInterval_iff_nonempty_isCompact_convex {I : Set ℝ} :
    IsCompactInterval I ↔ I.Nonempty ∧ IsCompact I ∧ Convex ℝ I := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.isCompact, h.convex⟩, ?_⟩
  rintro ⟨hne, hcomp, hconv⟩
  have ha : sInf I ∈ I := hcomp.sInf_mem hne
  have hb : sSup I ∈ I := hcomp.sSup_mem hne
  refine ⟨sInf I, sSup I, csInf_le hcomp.bddBelow hb, Set.Subset.antisymm ?_ ?_⟩
  · exact fun x hx ↦ ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · exact hconv.ordConnected.out ha hb

/-- The image of a nonempty compact convex set under a continuous linear functional
`φ : E →ₗ[ℝ] ℝ` is a nonempty compact interval. -/
theorem isCompactInterval_image_linearMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {φ : E →ₗ[ℝ] ℝ} (hφ : Continuous φ) {S : Set E}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) :
    IsCompactInterval (φ '' S) :=
  isCompactInterval_iff_nonempty_isCompact_convex.mpr
    ⟨hne.image φ, hcomp.image hφ, hconv.linear_image φ⟩

/-- The image of a nonempty compact convex set under a bundled continuous linear functional
`φ : E →L[ℝ] ℝ` is a nonempty compact interval. -/
theorem isCompactInterval_image_continuousLinearMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (φ : E →L[ℝ] ℝ) {S : Set E}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) :
    IsCompactInterval (φ '' S) :=
  isCompactInterval_image_linearMap φ.continuous hne hcomp hconv

/-- The image of a nonempty compact convex set under a continuous real affine map `f : E →ᵃ[ℝ] ℝ`
is a nonempty compact interval. -/
theorem isCompactInterval_image_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E →ᵃ[ℝ] ℝ} (hf : Continuous f) {S : Set E}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S) :
    IsCompactInterval (f '' S) :=
  isCompactInterval_iff_nonempty_isCompact_convex.mpr
    ⟨hne.image f, hcomp.image hf, hconv.affine_image f⟩

end CompactInterval

/-! ### 2. Gallai's compact-interval piercing theorem -/

section Gallai

private lemma piercingNumber_le_matchingNumber_of_isCompactInterval
    {ℱ : Finset (Set ℝ)} (hint : ∀ I ∈ ℱ, IsCompactInterval I) :
    piercingNumber ℱ ≤ (matchingNumber ℱ : ℕ∞) := by
  classical
  induction hn : ℱ.card using Nat.strong_induction_on generalizing ℱ with
  | _ n ih =>
    rcases Finset.eq_empty_or_nonempty ℱ with rfl | hℱ
    · simp
    · obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := Finset.exists_min_image ℱ sSup hℱ
      let r₀ : ℝ := sSup I₀
      have hI₀ : IsCompactInterval I₀ := hint I₀ hI₀_mem
      have hr₀_mem : r₀ ∈ I₀ := hI₀.sSup_mem
      let ℱ₁ : Finset (Set ℝ) := ℱ.filter fun J ↦ r₀ ∉ J
      have hℱ₁_sub : ℱ₁ ⊆ ℱ := Finset.filter_subset _ ℱ
      have hint₁ : ∀ J ∈ ℱ₁, IsCompactInterval J := fun J hJ ↦ hint J (hℱ₁_sub hJ)
      have hI₀_notMem_ℱ₁ : I₀ ∉ ℱ₁ := by
        simp [ℱ₁, hr₀_mem]
      have hcard_lt : ℱ₁.card < n := by
        rw [← hn]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_of_subset hℱ₁_sub |>.mpr ⟨I₀, hI₀_mem, hI₀_notMem_ℱ₁⟩)
      have hdisj_I₀ : ∀ J ∈ ℱ₁, Disjoint I₀ J := by
        intro J hJ
        have hJ_mem : J ∈ ℱ := (Finset.mem_filter.mp hJ).1
        have hr₀_notJ : r₀ ∉ J := (Finset.mem_filter.mp hJ).2
        have hJ_int : IsCompactInterval J := hint J hJ_mem
        have hr₀_le_sup : r₀ ≤ sSup J := hI₀_min J hJ_mem
        have hr₀_lt_inf : r₀ < sInf J := by
          by_contra! hle
          exact hr₀_notJ (hJ_int.eq_Icc_sInf_sSup ▸ ⟨hle, hr₀_le_sup⟩)
        rw [Set.disjoint_left]
        intro x hxI₀ hxJ
        have hx_le : x ≤ r₀ := (hI₀.eq_Icc_sInf_sSup ▸ hxI₀).2
        have hinf_le : sInf J ≤ x := (hJ_int.eq_Icc_sInf_sSup ▸ hxJ).1
        linarith
      obtain ⟨ℳ₁, hℳ₁_sub, hℳ₁_disj, hℳ₁_card⟩ :=
        exists_pairwiseDisjoint_card_eq_matchingNumber ℱ₁
      have hI₀_notMem_ℳ₁ : I₀ ∉ ℳ₁ := fun hm ↦ hI₀_notMem_ℱ₁ (hℳ₁_sub hm)
      have hℳ_sub : insert I₀ ℳ₁ ⊆ ℱ :=
        Finset.insert_subset_iff.mpr ⟨hI₀_mem, hℳ₁_sub.trans hℱ₁_sub⟩
      have hℳ_disj : ((insert I₀ ℳ₁ : Finset (Set ℝ)) : Set (Set ℝ)).Pairwise Disjoint := by
        rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        exact ⟨hℳ₁_disj, fun J hJ _ ↦ hdisj_I₀ J (hℳ₁_sub (Finset.mem_coe.mp hJ))⟩
      have hmatch_step : matchingNumber ℱ₁ + 1 ≤ matchingNumber ℱ := by
        have hle := card_le_matchingNumber_of_pairwiseDisjoint hℳ_sub hℳ_disj
        rwa [Finset.card_insert_of_notMem hI₀_notMem_ℳ₁, hℳ₁_card] at hle
      have hpierce₁ : piercingNumber ℱ₁ ≤ (matchingNumber ℱ₁ : ℕ∞) :=
        ih ℱ₁.card hcard_lt hint₁ rfl
      obtain ⟨C₁, hC₁_card, hC₁_hit⟩ := piercingNumber_le_natCast_iff.mp hpierce₁
      rw [piercingNumber_le_natCast_iff]
      refine ⟨insert r₀ C₁, (Finset.card_insert_le r₀ C₁).trans
        ((Nat.add_le_add_right hC₁_card 1).trans hmatch_step), fun I hI ↦ ?_⟩
      by_cases hr₀I : r₀ ∈ I
      · exact ⟨r₀, hr₀I, Finset.mem_coe.mpr (Finset.mem_insert_self r₀ C₁)⟩
      · obtain ⟨x, hxI, hxC₁⟩ := hC₁_hit I (Finset.mem_filter.mpr ⟨hI, hr₀I⟩)
        exact ⟨x, hxI, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hxC₁))⟩

/-- **Gallai's Compact-Interval Piercing Theorem** (`ℕ∞` form): for every finite family `ℱ` of
nonempty compact intervals in `ℝ`, the piercing number `τ(ℱ)` equals the matching number
`ν(ℱ)`. -/
theorem piercingNumber_eq_matchingNumber_of_isCompactInterval
    {ℱ : Finset (Set ℝ)} (hint : ∀ I ∈ ℱ, IsCompactInterval I) :
    piercingNumber ℱ = (matchingNumber ℱ : ℕ∞) :=
  le_antisymm (piercingNumber_le_matchingNumber_of_isCompactInterval hint)
    (coe_matchingNumber_le_piercingNumber ℱ)

/-- **Gallai's Compact-Interval Piercing Theorem** (`ℕ` form): for every finite family `ℱ` of
nonempty compact intervals in `ℝ`, `natPiercingNumber ℱ = matchingNumber ℱ`. -/
theorem natPiercingNumber_eq_matchingNumber_of_isCompactInterval
    {ℱ : Finset (Set ℝ)} (hint : ∀ I ∈ ℱ, IsCompactInterval I) :
    natPiercingNumber ℱ = matchingNumber ℱ := by
  have hemp : ∅ ∉ ℱ := fun h ↦ not_isCompactInterval_empty (hint ∅ h)
  exact Nat.cast_injective (R := ℕ∞)
    ((coe_natPiercingNumber hemp).trans
      (piercingNumber_eq_matchingNumber_of_isCompactInterval hint))

/-- Hadwiger–Debrunner `(p + 1, 2)` form of Gallai's theorem (`ℕ∞` codomain): any finite family
`ℱ` of nonempty compact intervals in `ℝ` satisfying the `(p + 1, 2)` property has piercing
number at most `p`. -/
theorem piercingNumber_le_of_isCompactInterval {p : ℕ} {ℱ : Finset (Set ℝ)}
    (hint : ∀ I ∈ ℱ, IsCompactInterval I) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    piercingNumber ℱ ≤ (p : ℕ) := by
  rw [piercingNumber_eq_matchingNumber_of_isCompactInterval hint]
  exact Nat.cast_le.mpr (hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq)

/-- Hadwiger–Debrunner `(p + 1, 2)` form of Gallai's theorem (`ℕ` codomain): any finite family
`ℱ` of nonempty compact intervals in `ℝ` satisfying the `(p + 1, 2)` property satisfies
`natPiercingNumber ℱ ≤ p`. -/
theorem natPiercingNumber_le_of_isCompactInterval {p : ℕ} {ℱ : Finset (Set ℝ)}
    (hint : ∀ I ∈ ℱ, IsCompactInterval I) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    natPiercingNumber ℱ ≤ p := by
  rw [natPiercingNumber_eq_matchingNumber_of_isCompactInterval hint]
  exact hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq

/-- Topological-convex form of Gallai's min-max identity for finite families of nonempty compact
convex subsets of `ℝ`. -/
theorem piercingNumber_eq_matchingNumber_of_isCompact_convex {ℱ : Finset (Set ℝ)}
    (hne : ∀ I ∈ ℱ, I.Nonempty) (hcomp : ∀ I ∈ ℱ, IsCompact I)
    (hconv : ∀ I ∈ ℱ, Convex ℝ I) :
    piercingNumber ℱ = (matchingNumber ℱ : ℕ∞) :=
  piercingNumber_eq_matchingNumber_of_isCompactInterval fun I hI ↦
    isCompactInterval_iff_nonempty_isCompact_convex.mpr ⟨hne I hI, hcomp I hI, hconv I hI⟩

/-- Topological-convex `(p + 1, 2)` form of Gallai's theorem on `ℝ`. -/
theorem piercingNumber_le_of_isCompact_convex {p : ℕ} {ℱ : Finset (Set ℝ)}
    (hne : ∀ I ∈ ℱ, I.Nonempty) (hcomp : ∀ I ∈ ℱ, IsCompact I)
    (hconv : ∀ I ∈ ℱ, Convex ℝ I) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    piercingNumber ℱ ≤ (p : ℕ) :=
  piercingNumber_le_of_isCompactInterval
    (fun I hI ↦ isCompactInterval_iff_nonempty_isCompact_convex.mpr
      ⟨hne I hI, hcomp I hI, hconv I hI⟩)
    hpq

end Gallai

/-! ### 3. Parallel-line piercing via linear projection in dimension `2` -/

section PlanarProjection

/-- Pushing a finite set family forward along any map `f : α → β` never increases its matching
number. -/
theorem matchingNumber_mapFamily_le {α β : Type*} (f : α → β) (ℱ : Finset (Set α)) :
    matchingNumber (mapFamily f ℱ) ≤ matchingNumber ℱ := by
  classical
  rw [matchingNumber_le_iff]
  intro ℳ hℳ hdisj
  have hex : ∀ J : ℳ, ∃ S ∈ ℱ, f '' S = J.val := fun J ↦ mem_mapFamily_iff.mp (hℳ J.property)
  choose g hg_mem hg_eq using hex
  have hinj : Function.Injective g := fun J₁ J₂ hEq ↦
    Subtype.ext (by rw [← hg_eq J₁, ← hg_eq J₂, hEq])
  let 𝒩 : Finset (Set α) := ℳ.attach.image g
  have h𝒩_sub : 𝒩 ⊆ ℱ := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨J, -, rfl⟩
    exact hg_mem J
  have h𝒩_disj : (𝒩 : Set (Set α)).Pairwise Disjoint := by
    intro S₁ hS₁ S₂ hS₂ hneS
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨J₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨J₂, -, rfl⟩
    have hneJ : J₁.val ≠ J₂.val := fun hv ↦ hneS (congrArg g (Subtype.ext hv))
    have hd : Disjoint J₁.val J₂.val := hdisj J₁.property J₂.property hneJ
    rw [← hg_eq J₁, ← hg_eq J₂, Set.disjoint_left] at hd
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hd (Set.mem_image_of_mem f hx₁) (Set.mem_image_of_mem f hx₂)
  have hcard : 𝒩.card = ℳ.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact hcard ▸ card_le_matchingNumber_of_pairwiseDisjoint h𝒩_sub h𝒩_disj

/-- The `(p + 1, 2)` property is preserved under pushing a finite set family forward along any map
`f : α → β`. -/
theorem HasPQProperty.mapFamily_succ_two {α β : Type*} {p : ℕ} {ℱ : Finset (Set α)}
    (f : α → β) (h : HasPQProperty (p + 1) 2 ℱ) :
    HasPQProperty (p + 1) 2 (mapFamily f ℱ) :=
  hasPQProperty_succ_two_iff_matchingNumber_le.mpr
    ((matchingNumber_mapFamily_le f ℱ).trans
      (hasPQProperty_succ_two_iff_matchingNumber_le.mp h))

section DimTwoTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- In any `2`-dimensional Hausdorff real topological vector space `E`, given a nonzero linear
functional `φ : E →ₗ[ℝ] ℝ`, every finite family `ℱ` of nonempty compact convex sets satisfying the
`(p + 1, 2)` property is pierced by `p` affine lines parallel to `LinearMap.ker φ`. -/
theorem exists_parallel_isAffineLine_piercing_of_finrank_eq_two
    {φ : E →ₗ[ℝ] ℝ} {p : ℕ} {ℱ : Finset (Set E)}
    (hdim : Module.finrank ℝ E = 2) (hφ : φ ≠ 0)
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    ∃ ℒ : Finset (AffineSubspace ℝ E), ℒ.card = p ∧
      (∀ ℓ ∈ ℒ, IsAffineLine ℓ ∧ ℓ.direction = LinearMap.ker φ) ∧
      ∀ F ∈ ℱ, (F ∩ ⋃ ℓ ∈ ℒ, (ℓ : Set E)).Nonempty := by
  classical
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hcont : Continuous φ := φ.continuous_of_finiteDimensional
  let 𝒢 : Finset (Set ℝ) := mapFamily φ ℱ
  have hint : ∀ I ∈ 𝒢, IsCompactInterval I := by
    intro I hI
    obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hI
    exact isCompactInterval_image_linearMap hcont (hne S hS) (hcomp S hS) (hconv S hS)
  have hpierce𝒢 : piercingNumber 𝒢 ≤ (p : ℕ) :=
    piercingNumber_le_of_isCompactInterval hint (hpq.mapFamily_succ_two φ)
  obtain ⟨C, hC_card, hC_hit⟩ := piercingNumber_le_natCast_iff.mp hpierce𝒢
  obtain ⟨w, hw⟩ : ∃ w : E, φ w ≠ 0 := by
    by_contra! hall
    exact hφ (LinearMap.ext hall)
  let u : E := (φ w)⁻¹ • w
  have hφu : φ u = 1 := by
    simp [u, smul_eq_mul, inv_mul_cancel₀ hw]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
    have hrr := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
      refine Module.finrank_pos_iff.mpr ?_
      exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨1, ⟨u, hφu⟩⟩, fun hEq ↦
        zero_ne_one (congrArg Subtype.val hEq)⟩
    have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using (LinearMap.range φ).finrank_le
    omega
  let fiberLine : ℝ → AffineSubspace ℝ E := fun t ↦
    AffineSubspace.mk' (t • u) (LinearMap.ker φ)
  have hmem_fiber : ∀ (t : ℝ) (x : E), x ∈ fiberLine t ↔ φ x = t := by
    intro t x
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, map_smul, hφu,
      smul_eq_mul, mul_one, sub_eq_zero]
  have hline_fiber : ∀ t : ℝ, IsAffineLine (fiberLine t) ∧
      (fiberLine t).direction = LinearMap.ker φ := by
    intro t
    refine ⟨isAffineLine_iff.mpr ⟨⟨t • u, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩,
      AffineSubspace.direction_mk' (t • u) (LinearMap.ker φ)⟩
    rw [AffineSubspace.direction_mk', hker_dim]
  have hinj_fiber : Function.Injective fiberLine := by
    intro t₁ t₂ hEq
    have hmem₁ : t₁ • u ∈ fiberLine t₁ := AffineSubspace.self_mem_mk' _ _
    rw [hEq] at hmem₁
    have ht := (hmem_fiber t₂ (t₁ • u)).mp hmem₁
    simpa [hφu] using ht
  obtain ⟨C', hCC', hC'_card⟩ := Infinite.exists_superset_card_eq C p hC_card
  refine ⟨C'.image fiberLine, (Finset.card_image_of_injective C' hinj_fiber).trans hC'_card,
    fun ℓ hℓ ↦ ?_, fun F hF ↦ ?_⟩
  · rcases Finset.mem_image.mp hℓ with ⟨t, -, rfl⟩
    exact hline_fiber t
  · obtain ⟨t, htF, htC⟩ := hC_hit (φ '' F) (mem_mapFamily_iff.mpr ⟨F, hF, rfl⟩)
    rcases (Set.mem_image φ F t).mp htF with ⟨x, hxF, hφx⟩
    exact ⟨x, hxF, Set.mem_iUnion₂.mpr
      ⟨fiberLine t, Finset.mem_image_of_mem fiberLine (hCC' (Finset.mem_coe.mp htC)),
        (hmem_fiber t x).mpr hφx⟩⟩

/-- In any `2`-dimensional Hausdorff real topological vector space `E`, every finite family of
nonempty compact convex sets with the `(p + 1, 2)` property is pierced by `p` affine lines. -/
theorem isPiercedByLines_of_hasPQProperty_of_finrank_eq_two
    {p : ℕ} {ℱ : Finset (Set E)} (hdim : Module.finrank ℝ E = 2)
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    IsPiercedByLines ℱ p := by
  have hfin : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  have hcoord_ne : b.coord i₀ ≠ 0 := by
    intro h0
    have h1 : (b.coord i₀) (b i₀) = 0 := by rw [h0]; rfl
    simp [Module.Basis.coord_apply, Module.Basis.repr_self] at h1
  obtain ⟨ℒ, hcard, hlines, hhit⟩ :=
    exists_parallel_isAffineLine_piercing_of_finrank_eq_two hdim hcoord_ne hcomp hconv hne hpq
  exact isPiercedByLines_iff.mpr ⟨ℒ, hcard, fun ℓ hℓ ↦ (hlines ℓ hℓ).1, hhit⟩

/-- Line-piercing number bound `τ_line(ℱ) ≤ p` via linear projection in any `2`-dimensional
Hausdorff real topological vector space. -/
theorem linePiercingNumber_le_of_hasPQProperty_of_finrank_eq_two
    {p : ℕ} {ℱ : Finset (Set E)} (hdim : Module.finrank ℝ E = 2)
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    linePiercingNumber ℱ ≤ (p : ℕ) :=
  linePiercingNumber_le_of_isPiercedByLines
    (isPiercedByLines_of_hasPQProperty_of_finrank_eq_two hdim hcomp hconv hne hpq)

end DimTwoTVS

/-- Every finite family `ℱ` of nonempty compact convex sets in `EuclideanSpace ℝ (Fin 2)`
satisfying the `(p + 1, 2)` property is pierced by `p` lines. -/
theorem isPiercedByLines_of_hasPQProperty_plane {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    IsPiercedByLines ℱ p :=
  isPiercedByLines_of_hasPQProperty_of_finrank_eq_two (by simp) hcomp hconv hne hpq

/-- Line-piercing number bound `linePiercingNumber ℱ ≤ p` for finite families of nonempty compact
convex sets in `EuclideanSpace ℝ (Fin 2)` with the `(p + 1, 2)` property. -/
theorem linePiercingNumber_le_of_hasPQProperty_plane {p : ℕ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcomp : ∀ S ∈ ℱ, IsCompact S)
    (hconv : ∀ S ∈ ℱ, Convex ℝ S)
    (hne : ∀ S ∈ ℱ, S.Nonempty)
    (hpq : HasPQProperty (p + 1) 2 ℱ) :
    linePiercingNumber ℱ ≤ (p : ℕ) :=
  linePiercingNumber_le_of_isPiercedByLines
    (isPiercedByLines_of_hasPQProperty_plane hcomp hconv hne hpq)

end PlanarProjection

/-! ### 4. Sharpness and non-convex counterexample -/

section Sharpness

/-- Finite family of `k` pairwise disjoint unit-length compact intervals `[2i, 2i + 1]`
(`0 ≤ i < k`) in `ℝ`. -/
noncomputable def disjointCompactIntervals (k : ℕ) : Finset (Set ℝ) := by
  classical
  exact (Finset.range k).image fun i : ℕ ↦ Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1)

theorem disjointCompactIntervals_def [DecidableEq (Set ℝ)] (k : ℕ) :
    disjointCompactIntervals k =
      (Finset.range k).image fun i : ℕ ↦ Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1) := by
  classical
  ext I
  simp [disjointCompactIntervals]

@[grind =]
theorem mem_disjointCompactIntervals_iff {k : ℕ} {I : Set ℝ} :
    I ∈ disjointCompactIntervals k ↔
      ∃ i < k, Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1) = I := by
  classical
  simp [disjointCompactIntervals]

private lemma disjoint_Icc_two_mul_of_lt {i j : ℕ} (hij : i < j) :
    Disjoint (Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1))
      (Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 1)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  linarith [hxi.2, hxj.1]

private lemma disjoint_Icc_two_mul_of_ne {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1))
      (Set.Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 1)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_Icc_two_mul_of_lt hlt
  · exact absurd rfl hij
  · exact (disjoint_Icc_two_mul_of_lt hgt).symm

/-- For every `k : ℕ`, `disjointCompactIntervals k` consists of `k` nonempty compact intervals
achieving `matchingNumber = natPiercingNumber = k` and `piercingNumber = k`. -/
theorem piercingNumber_disjointCompactIntervals (k : ℕ) :
    (∀ I ∈ disjointCompactIntervals k, IsCompactInterval I) ∧
      (disjointCompactIntervals k).card = k ∧
      matchingNumber (disjointCompactIntervals k) = k ∧
      piercingNumber (disjointCompactIntervals k) = k ∧
      natPiercingNumber (disjointCompactIntervals k) = k := by
  classical
  let f : ℕ → Set ℝ := fun i ↦ Set.Icc (2 * (i : ℝ)) (2 * (i : ℝ) + 1)
  have hint : ∀ I ∈ disjointCompactIntervals k, IsCompactInterval I := by
    intro I hI
    obtain ⟨i, -, rfl⟩ := mem_disjointCompactIntervals_iff.mp hI
    exact isCompactInterval_Icc (by linarith)
  have hinj : Function.Injective f := by
    intro i j hEq
    by_contra hij
    have hd := disjoint_Icc_two_mul_of_ne hij
    have hmem : 2 * (i : ℝ) ∈ f i := ⟨le_rfl, by linarith⟩
    have hmem_j : 2 * (i : ℝ) ∈ f j := hEq ▸ hmem
    exact Set.disjoint_left.mp hd hmem hmem_j
  have hcard : (disjointCompactIntervals k).card = k := by
    rw [disjointCompactIntervals_def, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hdisj :
      ((disjointCompactIntervals k : Finset (Set ℝ)) : Set (Set ℝ)).Pairwise Disjoint := by
    intro I₁ hI₁ I₂ hI₂ hne
    obtain ⟨i₁, -, rfl⟩ := mem_disjointCompactIntervals_iff.mp (Finset.mem_coe.mp hI₁)
    obtain ⟨i₂, -, rfl⟩ := mem_disjointCompactIntervals_iff.mp (Finset.mem_coe.mp hI₂)
    exact disjoint_Icc_two_mul_of_ne fun heq ↦ hne (congrArg f heq)
  have hmatch : matchingNumber (disjointCompactIntervals k) = k := by
    apply le_antisymm
    · exact (matchingNumber_le_card (disjointCompactIntervals k)).trans_eq hcard
    · exact hcard.symm.trans_le
        (card_le_matchingNumber_of_pairwiseDisjoint Finset.Subset.rfl hdisj)
  refine ⟨hint, hcard, hmatch, ?_, ?_⟩
  · rw [piercingNumber_eq_matchingNumber_of_isCompactInterval hint, hmatch]
  · rw [natPiercingNumber_eq_matchingNumber_of_isCompactInterval hint, hmatch]

/-- Three pairwise-intersecting compact `2`-point subsets `{{0, 1}, {1, 2}, {0, 2}}` of `ℝ`,
witnessing sharpness of the convexity requirement in `SetFamily.IsCompactInterval`. -/
noncomputable def nonconvexCompactPairs : Finset (Set ℝ) := by
  classical
  exact {{(0 : ℝ), 1}, {(1 : ℝ), 2}, {(0 : ℝ), 2}}

theorem nonconvexCompactPairs_def [DecidableEq (Set ℝ)] :
    nonconvexCompactPairs = {{(0 : ℝ), 1}, {(1 : ℝ), 2}, {(0 : ℝ), 2}} := by
  classical
  ext S
  simp [nonconvexCompactPairs]

@[simp, grind =]
theorem mem_nonconvexCompactPairs_iff {S : Set ℝ} :
    S ∈ nonconvexCompactPairs ↔
      S = {(0 : ℝ), 1} ∨ S = {(1 : ℝ), 2} ∨ S = {(0 : ℝ), 2} := by
  classical
  simp [nonconvexCompactPairs]

private lemma not_convex_pair_of_lt {a b : ℝ} (hab : a < b) :
    ¬ Convex ℝ ({a, b} : Set ℝ) := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ ({a, b} : Set ℝ) :=
    hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
  rcases Set.mem_insert_iff.mp hmid with h1 | h2
  · rw [smul_eq_mul, smul_eq_mul] at h1; linarith
  · rw [Set.mem_singleton_iff, smul_eq_mul, smul_eq_mul] at h2; linarith

/-- The family `nonconvexCompactPairs = {{0, 1}, {1, 2}, {0, 2}}` consists of nonempty compact
sets in `ℝ` (each failing convexity), satisfies `HasPQProperty 2 2` with `matchingNumber = 1`, yet
has `piercingNumber = 2` (refuting `piercingNumber = matchingNumber` without convexity). -/
theorem piercingNumber_nonconvexCompactPairs :
    (∀ S ∈ nonconvexCompactPairs, S.Nonempty ∧ IsCompact S ∧ ¬ Convex ℝ S) ∧
      HasPQProperty 2 2 nonconvexCompactPairs ∧
      matchingNumber nonconvexCompactPairs = 1 ∧
      piercingNumber nonconvexCompactPairs = 2 ∧
      natPiercingNumber nonconvexCompactPairs = 2 := by
  have hprops : ∀ S ∈ nonconvexCompactPairs, S.Nonempty ∧ IsCompact S ∧ ¬ Convex ℝ S := by
    intro S hS
    rcases mem_nonconvexCompactPairs_iff.mp hS with rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩, (Set.finite_singleton 1 |>.insert 0).isCompact,
        not_convex_pair_of_lt (by norm_num)⟩
    · exact ⟨⟨1, by simp⟩, (Set.finite_singleton 2 |>.insert 1).isCompact,
        not_convex_pair_of_lt (by norm_num)⟩
    · exact ⟨⟨0, by simp⟩, (Set.finite_singleton 2 |>.insert 0).isCompact,
        not_convex_pair_of_lt (by norm_num)⟩
  have hinter : ∀ A ∈ nonconvexCompactPairs, ∀ B ∈ nonconvexCompactPairs, (A ∩ B).Nonempty := by
    intro A hA B hB
    rcases mem_nonconvexCompactPairs_iff.mp hA with rfl | rfl | rfl <;>
      rcases mem_nonconvexCompactPairs_iff.mp hB with rfl | rfl | rfl <;>
      first
      | ((refine ⟨0, ?_, ?_⟩ <;> simp); done)
      | ((refine ⟨1, ?_, ?_⟩ <;> simp); done)
      | (refine ⟨2, ?_, ?_⟩ <;> simp)
  have hpq : HasPQProperty 2 2 nonconvexCompactPairs := by
    rw [hasPQProperty_iff]
    intro 𝒢 h𝒢 hcard
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hcard
    refine ⟨{A, B}, Finset.Subset.rfl, Finset.card_pair hAB, ?_⟩
    simpa using hinter A (h𝒢 (Finset.mem_insert_self A {B})) B (h𝒢 (by simp))
  have hmatch_le : matchingNumber nonconvexCompactPairs ≤ 1 :=
    hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq
  have hmatch_ge : 1 ≤ matchingNumber nonconvexCompactPairs := by
    have hsub : ({({(0 : ℝ), 1} : Set ℝ)} : Finset (Set ℝ)) ⊆ nonconvexCompactPairs := by
      intro S hS
      rw [Finset.mem_singleton.mp hS]
      exact mem_nonconvexCompactPairs_iff.mpr (Or.inl rfl)
    have hpdisj :
        (({({(0 : ℝ), 1} : Set ℝ)} : Finset (Set ℝ)) : Set (Set ℝ)).Pairwise Disjoint := by
      simp
    simpa using card_le_matchingNumber_of_pairwiseDisjoint hsub hpdisj
  have hmatch : matchingNumber nonconvexCompactPairs = 1 := le_antisymm hmatch_le hmatch_ge
  have hpierce_le2 : piercingNumber nonconvexCompactPairs ≤ (2 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]
    refine ⟨{(0 : ℝ), 1}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
    intro S hS
    rcases mem_nonconvexCompactPairs_iff.mp hS with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have hpierce_not1 : ¬ piercingNumber nonconvexCompactPairs ≤ (1 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]
    rintro ⟨C, hcard, hhit⟩
    obtain ⟨x₁, hx₁S, hx₁C⟩ := hhit {0, 1} (mem_nonconvexCompactPairs_iff.mpr (Or.inl rfl))
    obtain ⟨x₂, hx₂S, hx₂C⟩ :=
      hhit {1, 2} (mem_nonconvexCompactPairs_iff.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨x₃, hx₃S, hx₃C⟩ :=
      hhit {0, 2} (mem_nonconvexCompactPairs_iff.mpr (Or.inr (Or.inr rfl)))
    have hsub := Finset.card_le_one.mp hcard
    have h12 : x₁ = x₂ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₂ (Finset.mem_coe.mp hx₂C)
    have h13 : x₁ = x₃ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₃ (Finset.mem_coe.mp hx₃C)
    rw [← h12] at hx₂S
    rw [← h13] at hx₃S
    rcases hx₁S with rfl | h1
    · rcases hx₂S with h01 | h02
      · norm_num at h01
      · norm_num at h02
    · rw [Set.mem_singleton_iff] at h1
      subst h1
      rcases hx₃S with h10 | h12'
      · norm_num at h10
      · norm_num at h12'
  have hemp : ∅ ∉ nonconvexCompactPairs := fun h ↦ Set.not_nonempty_empty (hprops ∅ h).1
  have hpierce_eq2 : piercingNumber nonconvexCompactPairs = 2 := by
    apply le_antisymm hpierce_le2
    by_contra! hlt
    rw [← coe_natPiercingNumber hemp] at hlt hpierce_not1
    have hlt_nat : natPiercingNumber nonconvexCompactPairs < 2 := by exact_mod_cast hlt
    exact hpierce_not1 (by exact_mod_cast Nat.le_of_lt_succ hlt_nat)
  have hnat_eq2 : natPiercingNumber nonconvexCompactPairs = 2 := by
    exact Nat.cast_injective (R := ℕ∞) ((coe_natPiercingNumber hemp).trans hpierce_eq2)
  exact ⟨hprops, hpq, hmatch, hpierce_eq2, hnat_eq2⟩

end Sharpness

end SetFamily
