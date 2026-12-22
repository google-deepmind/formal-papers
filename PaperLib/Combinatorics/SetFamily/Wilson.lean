module

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Wilson's Exact $t$-Intersecting Erdős–Ko–Rado Theorem and Star Equality Rigidity

Trivially and nontrivially $t$-intersecting set families, Wilson's spectral matrix method on the
Johnson scheme up to $n \ge (t + 1)(k - t + 1)$, the Ahlswede–Khachatrian first family below and at
threshold, and strict star equality rigidity when $n > 2k$.

## Main declarations

- `Set.IsTriviallyTIntersecting`, `Set.isTriviallyTIntersecting_one_iff_isStarFamily`,
  `Finset.IsNontriviallyTIntersecting`, `Finset.isTriviallyTIntersecting_coe_iff_le_card_inf`,
  `Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting`,
  `Finset.trivialIntersectingStar`, `Finset.card_trivialIntersectingStar`.
- `Johnson.sliceIndicator`, `Johnson.wilsonCoeff`, `Johnson.wilsonMu`, `Johnson.wilsonOp`,
  `Johnson.wilsonOp_apply_of_mem_harmonicSubspace`, `Johnson.neg_one_le_wilsonMu`,
  `Johnson.neg_one_lt_wilsonMu`, `Johnson.sliceIndicator_mem_inclSubspace_of_card_eq_choose_sub`.
- `Finset.card_le_choose_sub_of_sized_isTIntersecting`, `Finset.akFirstFamily`,
  `Finset.card_akFirstFamily_add_choose_eq`, `Finset.choose_sub_lt_card_akFirstFamily_iff`,
  `Finset.card_akFirstFamily_eq_choose_sub_iff`, `Finset.forall_card_le_choose_sub_iff`,
  `Finset.exists_isTriviallyTIntersecting_forall_card_le_iff`.
- `Finset.card_eq_choose_pred_iff_exists_starFamily`,
  `Finset.isStarFamily_of_sized_intersecting_card_eq`.
-/

@[expose] public section

open Finset

/-! ### 1. Trivially and nontrivially `t`-intersecting families and trivial stars -/

namespace Set
section IsTriviallyTIntersecting
variable {α : Type*} {t : ℕ} {𝒜 : Set (Finset α)}

/-- A family `𝒜` is *trivially `t`-intersecting* if some `t`-subset `T` lies in all `F ∈ 𝒜`. -/
def IsTriviallyTIntersecting (t : ℕ) (𝒜 : Set (Finset α)) : Prop :=
  ∃ T : Finset α, #T = t ∧ ∀ ⦃F⦄, F ∈ 𝒜 → T ⊆ F

/-- Definitional unfolding of `Set.IsTriviallyTIntersecting`. -/
theorem isTriviallyTIntersecting_def (t : ℕ) (𝒜 : Set (Finset α)) :
    IsTriviallyTIntersecting t 𝒜 = (∃ T : Finset α, #T = t ∧ ∀ ⦃F⦄, F ∈ 𝒜 → T ⊆ F) := rfl

@[grind =] theorem isTriviallyTIntersecting_iff :
    𝒜.IsTriviallyTIntersecting t ↔ ∃ T : Finset α, #T = t ∧ ∀ ⦃F⦄, F ∈ 𝒜 → T ⊆ F := Iff.rfl

/-- Every trivially `t`-intersecting family is `t`-intersecting. -/
theorem IsTriviallyTIntersecting.isTIntersecting [DecidableEq α]
    (h𝒜 : 𝒜.IsTriviallyTIntersecting t) : 𝒜.IsTIntersecting t :=
  let ⟨_T, hT, hsub⟩ := h𝒜
  fun _A hA _B hB ↦ hT ▸ Finset.card_le_card (Finset.subset_inter (hsub hA) (hsub hB))

/-- When `Fintype.card α < t`, no family on `α` is trivially `t`-intersecting. -/
theorem not_isTriviallyTIntersecting_of_card_lt [Fintype α] (ht : Fintype.card α < t)
    (𝒜 : Set (Finset α)) : ¬ 𝒜.IsTriviallyTIntersecting t := by
  rintro ⟨T, rfl, -⟩; exact absurd T.card_le_univ (not_le_of_gt ht)

/-- Trivial `1`-intersection coincides unconditionally with `Set.IsStarFamily`. -/
@[simp] theorem isTriviallyTIntersecting_one_iff_isStarFamily :
    𝒜.IsTriviallyTIntersecting 1 ↔ 𝒜.IsStarFamily := by
  rw [isTriviallyTIntersecting_iff, isStarFamily_iff]
  refine ⟨fun ⟨T, hT, hsub⟩ ↦ ?_, fun ⟨x₀, hx₀⟩ ↦
    ⟨{x₀}, Finset.card_singleton x₀, fun _F hF ↦ Finset.singleton_subset_iff.mpr (hx₀ hF)⟩⟩
  obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hT
  exact ⟨x₀, fun _F hF ↦ Finset.singleton_subset_iff.mp (hsub hF)⟩

end IsTriviallyTIntersecting
end Set

namespace Finset
open PaperLib.Finset
section TrivialAndNontrivialDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a finite ground type `α`, `𝒜` is trivially `t`-intersecting iff `t ≤ #(𝒜.inf id)`. -/
theorem isTriviallyTIntersecting_coe_iff_le_card_inf {t : ℕ} {𝒜 : Finset (Finset α)} :
    (𝒜 : Set (Finset α)).IsTriviallyTIntersecting t ↔ t ≤ #(𝒜.inf id) := by
  rw [Set.isTriviallyTIntersecting_iff]
  refine ⟨fun ⟨T, hT, hsub⟩ ↦
    hT ▸ card_le_card (Finset.le_inf fun F hF ↦ hsub hF), fun ht ↦ ?_⟩
  obtain ⟨T, hTinf, hT⟩ := exists_subset_card_eq ht
  exact ⟨T, hT, fun F hF ↦ hTinf.trans (Finset.inf_le hF)⟩

/-- A finite family `𝒜` is *nontrivially `t`-intersecting* if it is `t`-intersecting and
`#(𝒜.inf id) < t`. -/
def IsNontriviallyTIntersecting (t : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  (𝒜 : Set (Finset α)).IsTIntersecting t ∧ #(𝒜.inf id) < t

/-- Definitional unfolding of `Finset.IsNontriviallyTIntersecting`. -/
theorem isNontriviallyTIntersecting_def (t : ℕ) (𝒜 : Finset (Finset α)) :
    IsNontriviallyTIntersecting t 𝒜 =
      ((𝒜 : Set (Finset α)).IsTIntersecting t ∧ #(𝒜.inf id) < t) := rfl

@[grind =] theorem isNontriviallyTIntersecting_iff {t : ℕ} {𝒜 : Finset (Finset α)} :
    𝒜.IsNontriviallyTIntersecting t ↔
      (𝒜 : Set (Finset α)).IsTIntersecting t ∧ #(𝒜.inf id) < t := Iff.rfl

/-- Every nontrivially `t`-intersecting family is `t`-intersecting. -/
theorem IsNontriviallyTIntersecting.isTIntersecting {t : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsNontriviallyTIntersecting t) : (𝒜 : Set (Finset α)).IsTIntersecting t := h𝒜.1

/-- `𝒜` is nontrivially `t`-intersecting iff it is `t`-intersecting and not trivially so. -/
theorem isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting {t : ℕ}
    {𝒜 : Finset (Finset α)} :
    𝒜.IsNontriviallyTIntersecting t ↔
      (𝒜 : Set (Finset α)).IsTIntersecting t ∧
        ¬ (𝒜 : Set (Finset α)).IsTriviallyTIntersecting t := by
  rw [isNontriviallyTIntersecting_iff, isTriviallyTIntersecting_coe_iff_le_card_inf, not_le]

/-- No nontrivially `t`-intersecting family is trivially `t`-intersecting. -/
theorem IsNontriviallyTIntersecting.not_isTriviallyTIntersecting {t : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.IsNontriviallyTIntersecting t) :
    ¬ (𝒜 : Set (Finset α)).IsTriviallyTIntersecting t :=
  (isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mp h𝒜).2

/-- Totalized-value guard: for nonempty `𝒜`, `IsNontriviallyTIntersecting` agrees with `inf'`. -/
theorem isNontriviallyTIntersecting_iff_card_inf'_lt {t : ℕ} {𝒜 : Finset (Finset α)}
    (hne : 𝒜.Nonempty) :
    𝒜.IsNontriviallyTIntersecting t ↔
      (𝒜 : Set (Finset α)).IsTIntersecting t ∧ #(𝒜.inf' hne id) < t := by
  have heq : 𝒜.inf id = 𝒜.inf' hne id := le_antisymm
    (le_inf' hne id fun _ hF ↦ Finset.inf_le hF) (Finset.le_inf fun _ hF ↦ inf'_le id hF)
  rw [isNontriviallyTIntersecting_iff, heq]

/-- The `k`-uniform *trivial `t`-star* `{F ∈ univ.powersetCard k | T ⊆ F}`. -/
def trivialIntersectingStar (T : Finset α) (k : ℕ) : Finset (Finset α) :=
  ((univ : Finset α).powersetCard k).filter (T ⊆ ·)

/-- Definitional unfolding of `Finset.trivialIntersectingStar`. -/
theorem trivialIntersectingStar_def (T : Finset α) (k : ℕ) :
    trivialIntersectingStar T k = ((univ : Finset α).powersetCard k).filter (T ⊆ ·) := rfl

@[simp, grind =] theorem mem_trivialIntersectingStar {T : Finset α} {k : ℕ} {F : Finset α} :
    F ∈ trivialIntersectingStar T k ↔ #F = k ∧ T ⊆ F := by simp [trivialIntersectingStar_def]

/-- When `k < #T`, `trivialIntersectingStar T k` is empty. -/
theorem trivialIntersectingStar_eq_empty_of_lt {T : Finset α} {k : ℕ} (hk : k < #T) :
    trivialIntersectingStar T k = ∅ := by
  ext F; simp only [mem_trivialIntersectingStar, notMem_empty, iff_false, not_and]
  rintro rfl hTF; exact absurd (card_le_card hTF) (not_le_of_gt hk)

/-- Every `trivialIntersectingStar T k` is `k`-sized. -/
theorem sized_trivialIntersectingStar (T : Finset α) (k : ℕ) :
    (trivialIntersectingStar T k : Set (Finset α)).Sized k :=
  fun _F hF ↦ (mem_trivialIntersectingStar.mp hF).1

/-- For `#T = t`, `trivialIntersectingStar T k` is trivially `t`-intersecting. -/
theorem isTriviallyTIntersecting_trivialIntersectingStar {T : Finset α} {t : ℕ} (hT : #T = t)
    (k : ℕ) : (trivialIntersectingStar T k : Set (Finset α)).IsTriviallyTIntersecting t :=
  ⟨T, hT, fun _F hF ↦ (mem_trivialIntersectingStar.mp hF).2⟩

/-- Every `trivialIntersectingStar T k` is `#T`-intersecting. -/
theorem isTIntersecting_trivialIntersectingStar (T : Finset α) (k : ℕ) :
    (trivialIntersectingStar T k : Set (Finset α)).IsTIntersecting #T :=
  (isTriviallyTIntersecting_trivialIntersectingStar rfl k).isTIntersecting

/-- Exact cardinality of `trivialIntersectingStar T k` when `#T = t` and `t ≤ k`. -/
theorem card_trivialIntersectingStar {T : Finset α} {t k : ℕ} (hT : #T = t) (htk : t ≤ k) :
    #(trivialIntersectingStar T k) = (Fintype.card α - t).choose (k - t) := by
  rw [trivialIntersectingStar_def, Johnson.card_powersetCard_filter_subset (subset_univ T) k, hT,
    card_univ, ite_eq_left htk]

@[simp] theorem trivialIntersectingStar_singleton_eq_starFamily (x₀ : α) (k : ℕ) :
    trivialIntersectingStar {x₀} k = starFamily x₀ k := by ext F; simp

/-- Every `k`-sized family whose members contain `T` lies in `trivialIntersectingStar T k`. -/
theorem subset_trivialIntersectingStar_of_sized {ℱ : Finset (Finset α)} {T : Finset α} {k : ℕ}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hT : ∀ ⦃F⦄, F ∈ ℱ → T ⊆ F) :
    ℱ ⊆ trivialIntersectingStar T k :=
  fun _F hF ↦ mem_trivialIntersectingStar.mpr ⟨hsz hF, hT hF⟩

end TrivialAndNontrivialDecidable

/-- Every `k`-sized trivially `t`-intersecting family (`t ≤ k`) has cardinality at most
`(Fintype.card α - t).choose (k - t)`. -/
theorem card_le_choose_sub_of_sized_isTriviallyTIntersecting {α : Type*} [Fintype α]
    {ℱ : Finset (Finset α)} {t k : ℕ} (htk : t ≤ k) (hsz : (ℱ : Set (Finset α)).Sized k)
    (htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t) :
    #ℱ ≤ (Fintype.card α - t).choose (k - t) := by
  classical
  obtain ⟨T, hT, hsub⟩ := htriv
  exact (card_le_card (subset_trivialIntersectingStar_of_sized hsz hsub)).trans_eq
    (card_trivialIntersectingStar hT htk)

end Finset

/-! ### 2. Wilson's spectral operator, eigenvalue bounds, and upper bound -/

namespace Johnson

open scoped RealInnerProductSpace

private lemma threshold_decomp {t k : ℕ} (ht : 1 ≤ t) (htk : t < k) :
    2 * k ≤ (t + 1) * (k - t + 1) ∧
      t * (k - t - 1) + 1 + k + t = (t + 1) * (k - t + 1) := by
  have h1 : (t - 1) * (k - t - 1) + 2 * k = (t + 1) * (k - t + 1) := by
    zify [ht, show t ≤ k by omega, show 1 ≤ k - t by omega]; ring
  have h2 : t * (k - t - 1) + 1 + k + t = (t + 1) * (k - t + 1) := by
    zify [show t ≤ k by omega, show 1 ≤ k - t by omega]; ring
  exact ⟨by omega, h2⟩

/-- The `{0, 1}`-valued indicator vector of `ℱ : Finset (Finset α)` in `Space α k`. -/
noncomputable def sliceIndicator {α : Type*} [DecidableEq α] (k : ℕ)
    (ℱ : Finset (Finset α)) : Space α k :=
  WithLp.toLp 2 fun A ↦ if A.val ∈ ℱ then (1 : ℝ) else 0

/-- Definitional unfolding of `Johnson.sliceIndicator`. -/
theorem sliceIndicator_def {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) :
    sliceIndicator k ℱ = WithLp.toLp 2 fun A ↦ if A.val ∈ ℱ then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem sliceIndicator_apply {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α))
    (A : Slice α k) : sliceIndicator k ℱ A = if A.val ∈ ℱ then (1 : ℝ) else 0 := rfl

/-- Coefficient `c_r` in Wilson's spectral linear combination of `disjPairOp k r`. -/
noncomputable def wilsonCoeff (n k t r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (t - 1 - r) *
    (((k - 1 - r).choose (t - 1 - r) : ℝ) / ((n - k - t + r).choose (k - t) : ℝ))

/-- Definitional unfolding of `Johnson.wilsonCoeff`. -/
theorem wilsonCoeff_def (n k t r : ℕ) :
    wilsonCoeff n k t r = (-1 : ℝ) ^ (t - 1 - r) *
      (((k - 1 - r).choose (t - 1 - r) : ℝ) / ((n - k - t + r).choose (k - t) : ℝ)) := rfl

/-- The `i`-th eigenvalue `μ_i(n, k, t)` of Wilson's operator on `harmonicSubspace α k i`. -/
noncomputable def wilsonMu (n k t i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ∑ r ∈ range t, wilsonCoeff n k t r *
    ((k - i).choose r : ℝ) * ((n - k - i + r).choose (k - i) : ℝ)

/-- Definitional unfolding of `Johnson.wilsonMu`. -/
theorem wilsonMu_def (n k t i : ℕ) :
    wilsonMu n k t i = (-1 : ℝ) ^ i * ∑ r ∈ range t, wilsonCoeff n k t r *
      ((k - i).choose r : ℝ) * ((n - k - i + r).choose (k - i) : ℝ) := rfl

section WilsonOperator
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Coordinate sum of `sliceIndicator k ℱ` for a `k`-sized family `ℱ`. -/
theorem sum_sliceIndicator {k : ℕ} {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ∑ A : Slice α k, sliceIndicator k ℱ A = (#ℱ : ℝ) := by
  simp only [sliceIndicator_apply]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 1
  exact Finset.card_bij (fun A _ ↦ A.val) (fun A hA ↦ (mem_filter.mp hA).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun A hA ↦ ⟨⟨A, hsz hA⟩, by simp [hA], rfl⟩)

/-- Squared Euclidean norm of `sliceIndicator k ℱ` for a `k`-sized family `ℱ`. -/
theorem norm_sq_sliceIndicator {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) : ‖sliceIndicator k ℱ‖ ^ 2 = (#ℱ : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_space_eq]
  have hsq (A : Slice α k) : sliceIndicator k ℱ A * sliceIndicator k ℱ A = sliceIndicator k ℱ A :=
    by simp only [sliceIndicator_apply]; split_ifs <;> ring
  simp_rw [hsq]; exact sum_sliceIndicator hsz

/-- Wilson's linear operator `M_{k, t} = ∑_{r < t} c_r Q_{k, r}` on `Space α k`. -/
noncomputable def wilsonOp (k t : ℕ) : Space α k →ₗ[ℝ] Space α k where
  toFun v := ∑ r ∈ range t, wilsonCoeff (Fintype.card α) k t r • disjPairOp k r v
  map_add' _ _ := by simp only [map_add, smul_add, sum_add_distrib]
  map_smul' c _ := by simp only [map_smul, RingHom.id_apply, smul_sum, smul_comm c]

/-- Definitional unfolding of `Johnson.wilsonOp`. -/
theorem wilsonOp_def (k t : ℕ) (v : Space α k) :
    wilsonOp k t v = ∑ r ∈ range t, wilsonCoeff (Fintype.card α) k t r • disjPairOp k r v := rfl

/-- Spectral action of `wilsonOp k t` on `harmonicSubspace α k i`. -/
theorem wilsonOp_apply_of_mem_harmonicSubspace {k t i : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (htk : t ≤ k) (hik : i ≤ k) {v : Space α k} (hv : v ∈ harmonicSubspace α k i) :
    wilsonOp k t v = wilsonMu (Fintype.card α) k t i • v := by
  rw [wilsonOp_def]
  have hterm : ∀ r ∈ range t, wilsonCoeff (Fintype.card α) k t r • disjPairOp k r v =
      (wilsonCoeff (Fintype.card α) k t r * (-1 : ℝ) ^ i * ((k - i).choose r : ℝ) *
        ((Fintype.card α - k - i + r).choose (k - i) : ℝ)) • v := fun r hr ↦ by
    rw [disjPairOp_apply_of_mem_harmonicSubspace h2k (by have := mem_range.mp hr; omega) hik hv,
      smul_smul]; congr 1; ring
  rw [sum_congr rfl hterm, ← sum_smul, wilsonMu_def, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sq_eq_sum_wilsonMu_add_one {k t m : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (htk : t ≤ k) (hmk : m ≤ k) {v : Space α k} {f : ℕ → Space α k}
    (hfV : ∀ i ≤ m, f i ∈ harmonicSubspace α k i) (hv : v = ∑ i ∈ range (m + 1), f i)
    (hM0 : ⟪v, wilsonOp k t v⟫ = 0) :
    ‖v‖ ^ 2 = ∑ i ∈ range (m + 1), (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 := by
  have hM : ⟪v, wilsonOp k t v⟫ =
      ∑ i ∈ range (m + 1), wilsonMu (Fintype.card α) k t i * ‖f i‖ ^ 2 := by
    conv_lhs => rw [hv]
    rw [map_sum, sum_inner]; refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi; rw [inner_sum, sum_eq_single i]
    · rw [wilsonOp_apply_of_mem_harmonicSubspace h2k htk (by omega) (hfV i (by omega)),
        inner_smul_right, real_inner_self_eq_norm_sq]
    · intro j hj hji; rw [mem_range] at hj
      rw [wilsonOp_apply_of_mem_harmonicSubspace h2k htk (by omega) (hfV j (by omega)),
        inner_smul_right, harmonicSubspace_orthogonal (by omega) (by omega) (Ne.symm hji)
          (hfV i (by omega)) (hfV j (by omega)), mul_zero]
    · intro h; exact absurd (mem_range.mpr hi) h
  have h0 : 0 + ‖v‖ ^ 2 =
      ∑ i ∈ range (m + 1), (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 := by
    rw [← hM0, hM, norm_sq_eq_sum_of_decomp hmk hfV hv, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Orthogonal vanishing `⟪sliceIndicator k ℱ, wilsonOp k t (sliceIndicator k ℱ)⟫ = 0` for
`t`-intersecting `ℱ`. -/
theorem inner_wilsonOp_sliceIndicator_eq_zero {k t : ℕ} {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ⟪sliceIndicator k ℱ, wilsonOp k t (sliceIndicator k ℱ)⟫ = 0 := by
  rw [wilsonOp_def, inner_sum]; refine sum_eq_zero fun r hr ↦ ?_
  rw [mem_range] at hr; rw [inner_smul_right]
  suffices h : ⟪sliceIndicator k ℱ, disjPairOp k r (sliceIndicator k ℱ)⟫ = 0 by rw [h, mul_zero]
  rw [inner_space_eq]; refine sum_eq_zero fun A _ ↦ ?_
  by_cases hA : A.val ∈ ℱ
  · rw [disjPairOp_apply]
    suffices hsum : ∑ B : Slice α k,
        ((k - #(A.val ∩ B.val)).choose (k - r) : ℝ) * sliceIndicator k ℱ B =
            0 by rw [hsum, mul_zero]
    refine sum_eq_zero fun B _ ↦ ?_
    by_cases hB : B.val ∈ ℱ
    · have hab := hint hA hB
      have hle : #(A.val ∩ B.val) ≤ k := (card_le_card inter_subset_left).trans_eq A.property
      rw [Nat.choose_eq_zero_of_lt (by omega : k - #(A.val ∩ B.val) < k -
          r), Nat.cast_zero, zero_mul]
    · simp [hB]
  · simp [hA]

end WilsonOperator

/-- Exact evaluation `wilsonMu n k t i = -1` for `1 ≤ i ≤ t ≤ k` and `2 * k ≤ n`. -/
theorem wilsonMu_eq_neg_one {n k t i : ℕ} (h2k : 2 * k ≤ n) (hi : 1 ≤ i)
    (hit : i ≤ t) (htk : t ≤ k) : wilsonMu n k t i = -1 := by
  rw [wilsonMu_def]
  have hterm (r : ℕ) : wilsonCoeff n k t r * ((k - i).choose r : ℝ) *
      ((n - k - i + r).choose (k - i) : ℝ) = (((k - i).choose (t - i) : ℝ)⁻¹) *
      ((-1 : ℝ) ^ (t - 1 - r) * ((k - 1 - r).choose (t - 1 - r) : ℝ) *
        ((k - i).choose r : ℝ) * ((n - k - i + r).choose (t - i) : ℝ)) := by
    rw [wilsonCoeff_def]
    have hrat : ((n - k - i + r).choose (k - i) : ℝ) / ((n - k - t + r).choose (k - t) : ℝ) =
        ((n - k - i + r).choose (t - i) : ℝ) / ((k - i).choose (t - i) : ℝ) := by
      rw [choose_cast_eq_div (by omega), choose_cast_eq_div (by omega),
        choose_cast_eq_div (by omega), choose_cast_eq_div (by omega),
        show n - k - i + r - (k - i) = n - 2 * k + r by omega,
        show n - k - t + r - (k - t) = n - 2 * k + r by omega,
        show n - k - i + r - (t - i) = n - k - t + r by omega,
        show k - i - (t - i) = k - t by omega]; field_simp
    linear_combination (-1 : ℝ) ^ (t - 1 - r) *
      ((k - 1 - r).choose (t - 1 - r) : ℝ) * ((k - i).choose r : ℝ) * hrat
  have hvand (r : ℕ) : ((n - k - i + r).choose (t - i) : ℝ) =
      ∑ s ∈ range (t - i + 1), ((n - k - i).choose (t - i - s) : ℝ) * (r.choose s : ℝ) := by
    have h := add_comm r (n - k - i) ▸ Nat.add_choose_eq r (n - k - i) (t - i)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ r.choose x * (n - k - i).choose y)] at h
    exact_mod_cast h.trans (sum_congr rfl fun _ _ ↦ mul_comm _ _)
  simp_rw [hterm]; rw [← mul_sum]
  have hinner : ∀ s ∈ range (t - i + 1),
      ∑ r ∈ range t, (-1 : ℝ) ^ (t - 1 - r) * ((k - 1 - r).choose (t - 1 - r) : ℝ) *
        ((k - i).choose r : ℝ) * (((n - k - i).choose (t - i - s) : ℝ) * (r.choose s : ℝ)) =
      if s = t - i then (-1 : ℝ) ^ (i - 1) * ((k - i).choose (t - i) : ℝ) else 0 := by
    intro s hs; rw [mem_range] at hs
    trans ((n - k - i).choose (t - i - s) : ℝ) * ((k - i).choose s : ℝ) *
      (-1 : ℝ) ^ (t - 1 - s) * (altVandermonde (k - t) (k - i - s) (t - 1 - s) : ℝ)
    · rw [altVandermonde_def]; push_cast; rw [mul_sum]
      rw [← sum_subset (fun r hr ↦ mem_range.mpr (mem_Ico.mp hr).2 : Ico s t ⊆ range t)
        (fun r hr hr' ↦ by
          rw [mem_range] at hr; rw [mem_Ico] at hr'
          rw [Nat.choose_eq_zero_of_lt (by omega : r < s), Nat.cast_zero, mul_zero, mul_zero])]
      refine sum_bij (fun r _ ↦ r - s) (fun r hr ↦ by rw [mem_Ico] at hr; rw [mem_range]; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [mem_Ico] at hr₁ hr₂; omega)
        (fun u hu ↦ ⟨u + s, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hu; omega⟩, by omega⟩)
        fun r hr ↦ ?_
      rw [mem_Ico] at hr
      have hpow : (-1 : ℝ) ^ (t - 1 - r) = (-1 : ℝ) ^ (t - 1 - s) * (-1 : ℝ) ^ (r - s) := by
        have h1 : (-1 : ℝ) ^ (t - 1 - s) = (-1 : ℝ) ^ (t - 1 - r) * (-1 : ℝ) ^ (r - s) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, mul_assoc, ← pow_add, show (r - s) + (r - s) = 2 * (r - s) by omega,
          pow_mul, neg_one_sq, one_pow, mul_one]
      have hch : ((k - i).choose r : ℝ) * (r.choose s : ℝ) =
          ((k - i).choose s : ℝ) * ((k - i - s).choose (r - s) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := k - i) (by omega : s ≤ r)
      rw [show k - t + (t - 1 - s) - (r - s) = k - 1 - r by omega,
        show t - 1 - s - (r - s) = t - 1 - r by omega, hpow]
      linear_combination ((n - k - i).choose (t - i - s) : ℝ) * (-1 : ℝ) ^ (t - 1 - s) *
        (-1 : ℝ) ^ (r - s) * ((k - 1 - r).choose (t - 1 - r) : ℝ) * hch
    · rw [altVandermonde_eval]
      by_cases hsti : s = t - i
      · subst hsti
        simp only [↓reduceIte, show ¬ k - t < k - i - (t - i) by omega,
          show k - t - (k - i - (t - i)) = 0 by omega, zero_add,
          show t - 1 - (t - i) = i - 1 by omega, Nat.sub_self, Nat.choose_zero_right,
          Nat.choose_self]; push_cast; ring
      · simp only [hsti, ↓reduceIte, show k - t < k - i - s by omega]
        rw [Nat.choose_eq_zero_of_lt (by omega : k - i - s - (k - t) - 1 < t - 1 - s)]; simp
  have hsum_eval : ∑ r ∈ range t, (-1 : ℝ) ^ (t - 1 - r) *
      ((k - 1 - r).choose (t - 1 - r) : ℝ) * ((k - i).choose r : ℝ) *
      ((n - k - i + r).choose (t - i) : ℝ) =
      (-1 : ℝ) ^ (i - 1) * ((k - i).choose (t - i) : ℝ) := by
    simp_rw [hvand, mul_sum]
    rw [sum_comm, sum_congr rfl hinner, sum_ite_eq' (range (t - i + 1)) (t - i)]
    simp only [mem_range.mpr (Nat.lt_succ_self _), ↓reduceIte]
  rw [hsum_eval]
  have hpos : (0 : ℝ) < ((k - i).choose (t - i) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1) = -1 := by
    rw [← pow_add, show i + (i - 1) = 2 * (i - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  linear_combination ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1)) * inv_mul_cancel₀ hpos.ne' + hsign

/-- Principal eigenvalue `wilsonMu (Fintype.card α) k t 0 + 1` calibrated via a trivial star. -/
theorem wilsonMu_zero_add_one {α : Type*} [Fintype α] {k t : ℕ}
    (h2k : 2 * k ≤ Fintype.card α) (htk : t ≤ k) :
    wilsonMu (Fintype.card α) k t 0 + 1 =
      ((Fintype.card α).choose k : ℝ) / ((Fintype.card α - t).choose (k - t) : ℝ) := by
  classical
  rcases exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using (by omega : t ≤ Fintype.card α)) with ⟨T, _, hTcard⟩
  let 𝒮 : Finset (Finset α) := trivialIntersectingStar T k
  let χ : Space α k := sliceIndicator k 𝒮
  have hχ_mem : χ ∈ inclSubspace α k t :=
    ⟨WithLp.toLp 2 fun S ↦ if S.val = T then (1 : ℝ) else 0, by
      ext A; rw [inclOpAdj_apply, show χ A = if T ⊆ A.val then 1 else 0 by simp [χ, 𝒮, A.property],
        sum_eq_single ⟨T, hTcard⟩
          (fun S _ hST ↦ by simp [show S.val ≠ T from fun h ↦ hST (Subtype.ext h)])
          (fun h ↦ absurd (mem_univ _) h)]; simp⟩
  have hinter := (isTriviallyTIntersecting_trivialIntersectingStar hTcard k).isTIntersecting
  rcases exists_decomp_inclSubspace htk hχ_mem with ⟨f, hfV, hfsum⟩
  have hadd : ‖χ‖ ^ 2 = (wilsonMu (Fintype.card α) k t 0 + 1) * ‖f 0‖ ^ 2 := by
    rw [norm_sq_eq_sum_wilsonMu_add_one h2k htk htk hfV hfsum
      (inner_wilsonOp_sliceIndicator_eq_zero hinter), sum_eq_single 0]
    · intro i hi hi0
      rw [wilsonMu_eq_neg_one h2k (by omega) (by have := mem_range.mp hi; omega) htk]; ring
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos t)) h
  have hszS := sized_trivialIntersectingStar T k
  rw [norm_sq_sliceIndicator hszS, norm_sq_harmonic_zero htk (by omega) hfV hfsum,
    sum_sliceIndicator hszS, card_trivialIntersectingStar hTcard htk] at hadd
  have hpos1 : (0 : ℝ) < ((Fintype.card α - t).choose (k - t) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  field_simp [hpos1.ne', hpos2.ne'] at hadd ⊢; nlinarith

private noncomputable def wilsonTerm (a x t d m : ℕ) : ℝ :=
  ((d + t - 1).choose (t - 1 - m) : ℝ) * ((d + m - 1).choose m : ℝ) *
    ((x.choose (d + m) : ℝ) / ((a + m).choose (d + m) : ℝ))

private lemma wilsonMu_eq_alt_sum {n k t i : ℕ} (h2k : 2 * k ≤ n) (hti : t + 1 ≤ i)
    (hik : i ≤ k) :
    wilsonMu n k t i = (-1 : ℝ) ^ (i + t - 1) *
      ∑ m ∈ range t, wilsonTerm (n - k - t) (k - t) t (i - t) m := by
  let a := n - k - i; let b := i - t - 1
  have hab1 : a + b + 1 = n - k - t := by omega
  have hmu_beta : wilsonMu n k t i = (-1 : ℝ) ^ (i + t - 1) *
      (((k - t).factorial : ℝ) / (((k - i).factorial : ℝ) * (b.factorial : ℝ))) *
      betaEval a b (∑ r ∈ range t, ((-1 : ℝ) ^ r * ((k - 1 - r).choose (t - 1 - r) : ℝ) *
        ((k - i).choose r : ℝ)) • (Polynomial.X : Polynomial ℝ) ^ r) := by
    rw [wilsonMu_def]; simp only [wilsonCoeff_def]; rw [map_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [map_smul, smul_eq_mul]; have hrt := mem_range.mp hr
    have hfr : ((n - k - i + r).choose (k - i) : ℝ) / ((n - k - t + r).choose (k - t) : ℝ) =
        (((k - t).factorial : ℝ) / (((k - i).factorial : ℝ) * (b.factorial : ℝ))) *
          betaEval a b (Polynomial.X ^ r) := by
      rw [betaEval_X_pow, hab1, choose_cast_eq_div (by omega), choose_cast_eq_div (by omega),
        show n - k - i + r - (k - i) = n - 2 * k + r by omega,
        show n - k - t + r - (k - t) = n - 2 * k + r by omega,
        show a + r = n - k - i + r by omega]; field_simp
    have hpow :
        (-1 : ℝ) ^ i * (-1 : ℝ) ^ (t - 1 - r) = (-1 : ℝ) ^ (i + t - 1) * (-1 : ℝ) ^ r := by
      have h1 : (-1 : ℝ) ^ (i + t - 1) =
          (-1 : ℝ) ^ i * (-1 : ℝ) ^ (t - 1 - r) * (-1 : ℝ) ^ r := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, show r + r = 2 * r by omega, pow_mul, neg_one_sq, one_pow]
      linear_combination -((-1 : ℝ) ^ r * h1) - ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (t - 1 - r) * h2)
    linear_combination ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (t - 1 - r)) *
      ((k - 1 - r).choose (t - 1 - r) : ℝ) * ((k - i).choose r : ℝ) * hfr +
      ((k - 1 - r).choose (t - 1 - r) : ℝ) * ((k - i).choose r : ℝ) *
      (((k - t).factorial : ℝ) / (((k - i).factorial : ℝ) * (b.factorial : ℝ))) *
      betaEval a b (Polynomial.X ^ r) * hpow
  rw [hmu_beta, poly_choose_eq_one_sub_X (by omega) hik, map_sum, mul_assoc, mul_sum]; congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm; rw [map_smul, smul_eq_mul, betaEval_one_sub_X_pow, hab1]
  unfold wilsonTerm
  rw [show i - t + t - 1 = i - 1 by omega, show i - t + m - 1 = b + m by omega]
  by_cases hmki : m ≤ k - i
  · rw [choose_cast_eq_div hmki, choose_cast_eq_div (Nat.le_add_left m b),
      choose_cast_eq_div (by omega : i - t + m ≤ k - t),
      choose_cast_eq_div (by omega : i - t + m ≤ n - k - t + m), Nat.add_sub_cancel,
      show k - t - (i - t + m) = k - i - m by omega,
      show n - k - t + m - (i - t + m) = a by omega]; field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : k - i < m),
      Nat.choose_eq_zero_of_lt (by omega : k - t < i - t + m)]; simp

private lemma wilsonTerm_anti_a {a₁ a₂ x t d m : ℕ} (ha : a₁ ≤ a₂) (hx : x ≤ a₁) :
    wilsonTerm a₂ x t d m ≤ wilsonTerm a₁ x t d m := by
  unfold wilsonTerm
  by_cases hdm : d + m ≤ x
  · have hpos1 : (0 : ℝ) < ((a₁ + m).choose (d + m) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hle : ((a₁ + m).choose (d + m) : ℝ) ≤ ((a₂ + m).choose (d + m) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (d + m) (by omega)
    gcongr
  · rw [Nat.choose_eq_zero_of_lt (by omega : x < d + m)]; simp

private lemma wilsonTerm_step_d {x t d m : ℕ} (ht : 1 ≤ t) (hd : 2 ≤ d) (hm : m < t) :
    wilsonTerm (t * (x - 1) + 1) x t (d + 1) m ≤ wilsonTerm (t * (x - 1) + 1) x t d m := by
  set a := t * (x - 1) + 1
  by_cases hdm : d + 1 + m ≤ x
  · have hxa : d + 1 ≤ a := by have := Nat.mul_le_mul_right (x - 1) ht; omega
    have hpos_ad : (0 : ℝ) < (a : ℝ) - d := by
      linarith [show (d : ℝ) < a by exact_mod_cast (show d < a by omega)]
    have hpos_cm : (0 : ℝ) < ((a + m).choose (d + m) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hratio : wilsonTerm a x t (d + 1) m =
        (((d + t : ℝ) * (d + m : ℝ) * (x - d - m : ℝ)) /
          ((d : ℝ) * (d + m + 1 : ℝ) * (a - d : ℝ))) * wilsonTerm a x t d m := by
      have hc1 : ((d + 1 + t - 1).choose (t - 1 - m) : ℝ) =
          ((d + t : ℝ) / (d + m + 1 : ℝ)) * ((d + t - 1).choose (t - 1 - m) : ℝ) := by
        rw [show d + 1 + t - 1 = (d + t - 1) + 1 by omega,
          choose_succ_left_ratio (by omega : t - 1 - m ≤ d + t - 1),
          Nat.cast_sub (by omega : 1 ≤ d + t), Nat.cast_sub (by omega : m ≤ t - 1),
          Nat.cast_sub ht]; push_cast; congr 2 <;> ring
      have hc2 : ((d + 1 + m - 1).choose m : ℝ) =
          ((d + m : ℝ) / (d : ℝ)) * ((d + m - 1).choose m : ℝ) := by
        rw [show d + 1 + m - 1 = (d + m - 1) + 1 by omega,
          choose_succ_left_ratio (by omega : m ≤ d + m - 1),
          Nat.cast_sub (by omega : 1 ≤ d + m)]; push_cast; congr 2 <;> ring
      have hc3 : (x.choose (d + 1 + m) : ℝ) =
          (((x : ℝ) - d - m) / (d + m + 1 : ℝ)) * (x.choose (d + m) : ℝ) := by
        rw [show d + 1 + m = (d + m) + 1 by omega,
          choose_succ_right_ratio (by omega : d + m ≤ x)]; push_cast; congr 2; ring
      have hc4 : ((a + m).choose (d + 1 + m) : ℝ) =
          (((a : ℝ) - d) / (d + m + 1 : ℝ)) * ((a + m).choose (d + m) : ℝ) := by
        rw [show d + 1 + m = (d + m) + 1 by omega,
          choose_succ_right_ratio (by omega : d + m ≤ a + m)]; push_cast; congr 2; ring
      unfold wilsonTerm; rw [hc1, hc2, hc3, hc4]
      field_simp [(show (0 : ℝ) < d by positivity).ne',
        (show (0 : ℝ) < d + m + 1 by positivity).ne', hpos_ad.ne', hpos_cm.ne']
    rw [hratio]; have hw_nonneg : 0 ≤ wilsonTerm a x t d m := by unfold wilsonTerm; positivity
    suffices hfrac : ((d + t : ℝ) * (d + m : ℝ) * (x - d - m : ℝ)) /
        ((d : ℝ) * (d + m + 1 : ℝ) * (a - d : ℝ)) ≤ 1 by
      exact (mul_le_mul_of_nonneg_right hfrac hw_nonneg).trans_eq (one_mul _)
    rw [div_le_one (by positivity)]; set y : ℕ := x - d - m
    have hdiff : (d : ℝ) * (d + m + 1 : ℝ) * (a - d : ℝ) -
        (d + t : ℝ) * (d + m : ℝ) * (x - d - m : ℝ) =
        (d : ℝ) * (d + m + 1 : ℝ) * (((t : ℝ) - 1) * ((d : ℝ) - 1) + t * m) +
        (((t : ℝ) - 1) * (d : ℝ) ^ 2 + (m : ℝ) * (((t : ℝ) - 1) * d - t)) * (y : ℝ) := by
      rw [show (a : ℝ) = (t : ℝ) * ((x : ℝ) - 1) + 1 by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one],
        show (x : ℝ) = (d : ℝ) + m + y by exact_mod_cast (show x = d + m + y by omega)]; ring
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
    have hterm2 : 0 ≤ ((t : ℝ) - 1) * (d : ℝ) ^ 2 + (m : ℝ) * (((t : ℝ) - 1) * d - t) := by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.cast_zero, zero_mul, add_zero]; positivity
      · have : 0 ≤ ((t : ℝ) - 1) * d - t := by
          nlinarith [show (2 : ℝ) ≤ t by exact_mod_cast (show 2 ≤ t by omega),
            show (2 : ℝ) ≤ d by exact_mod_cast hd]
        positivity
    linarith [show 0 ≤ (d : ℝ) * (d + m + 1 : ℝ) * (a - d : ℝ) -
        (d + t : ℝ) * (d + m : ℝ) * (x - d - m : ℝ) by rw [hdiff]; positivity]
  · unfold wilsonTerm
    rw [Nat.choose_eq_zero_of_lt (by omega : x < d + 1 + m), Nat.cast_zero, zero_div, mul_zero]
    positivity

private lemma wilsonTerm_le_two {a x t d m : ℕ} (ht : 1 ≤ t) (hd : 2 ≤ d) (hm : m < t)
    (ha : t * (x - 1) + 1 ≤ a) : wilsonTerm a x t d m ≤ wilsonTerm (t * (x - 1) + 1) x t 2 m := by
  have hx_le : x ≤ t * (x - 1) + 1 := by
    cases x with
    | zero => omega
    | succ x' =>
      have := Nat.mul_le_mul_right x' ht
      simpa [Nat.add_sub_cancel] using (show x' + 1 ≤ t * x' + 1 by omega)
  refine (wilsonTerm_anti_a ha hx_le).trans ?_; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 + (r + 1) = (2 + r) + 1 by omega]
    exact (wilsonTerm_step_d ht (by omega) hm).trans (ih (by omega))

private lemma choose_add_two_of_pos {n m : ℕ} (hn : 1 ≤ n) :
    (n.choose (m + 2) : ℝ) = ((n : ℝ) / (m + 2 : ℝ)) * ((n - 1).choose (m + 1) : ℝ) := by
  have h := choose_add_one_ratio (n - 1) (m + 1)
  rw [Nat.sub_add_cancel hn, show m + 1 + 1 = m + 2 by omega] at h; rw [h, Nat.cast_sub hn]
  push_cast; ring

private lemma sum_wilsonTerm_two_eq_one {x t : ℕ} (ht : 1 ≤ t) (hx : 2 ≤ x) :
    ∑ m ∈ range t, wilsonTerm (t * (x - 1) + 1) x t 2 m = 1 := by
  set a := t * (x - 1) + 1; have ha2 : 2 ≤ a := by have := Nat.mul_le_mul_right (x - 1) ht; omega
  let G (m : ℕ) : ℝ :=
    (t.choose (m + 1) : ℝ) * (((x - 1).choose (m + 1) : ℝ) / ((a + m - 1).choose (m + 1) : ℝ))
  have hstep : ∀ m ∈ range t, wilsonTerm a x t 2 m = G m - G (m + 1) := by
    intro m hm; rw [mem_range] at hm; unfold wilsonTerm; simp only [G]
    rw [show 2 + t - 1 = t + 1 by omega, show 2 + m - 1 = m + 1 by omega,
      show 2 + m = m + 2 by omega, show a + (m + 1) - 1 = a + m by omega,
      show (t + 1).choose (t - 1 - m) = (t + 1).choose (m + 2) by
        rw [← Nat.choose_symm (by omega : t - 1 - m ≤ t + 1)]; congr 1; omega,
      show (m + 1).choose m = m + 1 by
        rw [← Nat.choose_symm (Nat.le_succ m), show m + 1 - m = 1 by omega, Nat.choose_one_right]]
    by_cases hmx : m + 2 ≤ x
    · have hpos_a2 : (0 : ℝ) < ((a + m).choose (m + 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hpos_a1 : (0 : ℝ) < ((a + m - 1).choose (m + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h_x2 : ((x - 1).choose (m + 2) : ℝ) =
          (((x : ℝ) - m - 2) / (m + 2 : ℝ)) * ((x - 1).choose (m + 1) : ℝ) := by
        have h := choose_succ_right_ratio (by omega : m + 1 ≤ x - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ x)] at h
        rw [show m + 2 = m + 1 + 1 by omega, h]; push_cast; ring
      have h_t1 : ((t + 1).choose (m + 2) : ℝ) =
          ((t + 1 : ℝ) / (m + 2 : ℝ)) * (t.choose (m + 1) : ℝ) := by
        rw [show m + 2 = m + 1 + 1 by omega, choose_add_one_ratio t (m + 1)]; push_cast; ring
      have h_t2 : (t.choose (m + 2) : ℝ) =
          ((t + 1).choose (m + 2) : ℝ) - (t.choose (m + 1) : ℝ) := by
        linarith [show ((t + 1).choose (m + 2) : ℝ) =
            (t.choose (m + 1) : ℝ) + (t.choose (m + 2) : ℝ) by
          exact_mod_cast Nat.choose_succ_succ t (m + 1)]
      rw [choose_add_two_of_pos (by omega : 1 ≤ x), h_x2, h_t2, h_t1,
        choose_add_two_of_pos (by omega : 1 ≤ a + m)]
      field_simp [hpos_a1.ne', hpos_a2.ne']; push_cast
      rw [show (a : ℝ) = (t : ℝ) * ((x : ℝ) - 1) + 1 by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : x < m + 2),
        Nat.choose_eq_zero_of_lt (by omega : x - 1 < m + 1),
        Nat.choose_eq_zero_of_lt (by omega : x - 1 < m + 2)]; simp
  rw [sum_congr rfl hstep, sum_range_sub']
  have hG0 : G 0 = 1 := by
    simp only [G, zero_add, add_zero, Nat.choose_one_right, show a - 1 = t * (x - 1) by omega,
      Nat.cast_mul]
    have hpos_t : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hpos_x : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x - 1 by omega)
    field_simp [hpos_t.ne', hpos_x.ne']
  rw [hG0, show G t = 0 by simp [G], sub_zero]

private lemma odd_i_add_t_sub_one_imp_two_le {t i : ℕ} (hti : t + 1 ≤ i)
    (hodd : Odd (i + t - 1)) : 2 ≤ i - t := by
  by_contra hlt; have hit1 : i = t + 1 := by omega
  rw [hit1, show t + 1 + t - 1 = 2 * t by omega] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul t)

/-- Spectral bound `-1 ≤ wilsonMu n k t i` for `t + 1 ≤ i ≤ k`, `1 ≤ t`, and
`(t + 1) * (k - t + 1) ≤ n`. -/
theorem neg_one_le_wilsonMu {n k t i : ℕ} (ht : 1 ≤ t) (hti : t + 1 ≤ i) (hik : i ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) : -1 ≤ wilsonMu n k t i := by
  obtain ⟨h2k_thr, hthr_eq⟩ := threshold_decomp ht (by omega : t < k)
  rw [wilsonMu_eq_alt_sum (h2k_thr.trans hn) hti hik]
  have hsum_nonneg : 0 ≤ ∑ m ∈ range t, wilsonTerm (n - k - t) (k - t) t (i - t) m :=
    sum_nonneg fun _ _ ↦ by unfold wilsonTerm; positivity
  rcases Nat.even_or_odd (i + t - 1) with heven | hodd
  · rw [heven.neg_one_pow, one_mul]; linarith
  · rw [hodd.neg_one_pow]
    have hd2 := odd_i_add_t_sub_one_imp_two_le hti hodd
    have hle1 : ∑ m ∈ range t, wilsonTerm (n - k - t) (k - t) t (i - t) m ≤ 1 :=
      (sum_le_sum fun m hm ↦ wilsonTerm_le_two ht hd2 (mem_range.mp hm) (by omega)).trans_eq
        (sum_wilsonTerm_two_eq_one ht (by omega))
    linarith

/-- Strict spectral gap `-1 < wilsonMu n k t i` for `t + 1 ≤ i ≤ k`, `1 ≤ t`, and
`(t + 1) * (k - t + 1) < n`. -/
theorem neg_one_lt_wilsonMu {n k t i : ℕ} (ht : 1 ≤ t) (hti : t + 1 ≤ i) (hik : i ≤ k)
    (hn : (t + 1) * (k - t + 1) < n) : -1 < wilsonMu n k t i := by
  obtain ⟨h2k_thr, hthr_eq⟩ := threshold_decomp ht (by omega : t < k)
  rw [wilsonMu_eq_alt_sum (h2k_thr.trans hn.le) hti hik]
  have hsum_nonneg : 0 ≤ ∑ m ∈ range t, wilsonTerm (n - k - t) (k - t) t (i - t) m :=
    sum_nonneg fun _ _ ↦ by unfold wilsonTerm; positivity
  rcases Nat.even_or_odd (i + t - 1) with heven | hodd
  · rw [heven.neg_one_pow, one_mul]; linarith
  · rw [hodd.neg_one_pow]
    have hd2 := odd_i_add_t_sub_one_imp_two_le hti hodd
    have ha_lt : t * (k - t - 1) + 1 < n - k - t := by omega
    have hx_le : k - t ≤ t * (k - t - 1) + 1 := by
      have := Nat.mul_le_mul_right (k - t - 1) ht; omega
    have hlt0 : wilsonTerm (n - k - t) (k - t) t (i - t) 0 <
        wilsonTerm (t * (k - t - 1) + 1) (k - t) t (i - t) 0 := by
      unfold wilsonTerm
      simp only [Nat.sub_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hnum_pos :
          (0 : ℝ) < ((i - t + t - 1).choose (t - 1) : ℝ) * ((k - t).choose (i - t) : ℝ) :=
        mul_pos (by exact_mod_cast Nat.choose_pos (by omega))
          (by exact_mod_cast Nat.choose_pos (by omega))
      have hden_pos : (0 : ℝ) < ((t * (k - t - 1) + 1).choose (i - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      obtain ⟨d', hd'⟩ : ∃ d', i - t = d' + 1 := ⟨i - t - 1, by omega⟩
      have hden_lt : ((t * (k - t - 1) + 1).choose (i - t) : ℝ) <
          ((n - k - t).choose (i - t) : ℝ) := by
        rw [hd']; exact_mod_cast lt_of_lt_of_le
          (by rw [Nat.choose_succ_succ (t * (k - t - 1) + 1) d']
              exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
          (Nat.choose_le_choose (d' + 1) ha_lt)
      rw [mul_div_assoc', mul_div_assoc']
      exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
    have hsum_lt : ∑ m ∈ range t, wilsonTerm (n - k - t) (k - t) t (i - t) m <
        ∑ m ∈ range t, wilsonTerm (t * (k - t - 1) + 1) (k - t) t (i - t) m :=
      sum_lt_sum (fun m _ ↦ wilsonTerm_anti_a ha_lt.le hx_le) ⟨0, mem_range.mpr ht, hlt0⟩
    have hle1 : ∑ m ∈ range t, wilsonTerm (t * (k - t - 1) + 1) (k - t) t (i - t) m ≤ 1 :=
      (sum_le_sum fun m hm ↦ wilsonTerm_le_two ht hd2 (mem_range.mp hm) le_rfl).trans_eq
        (sum_wilsonTerm_two_eq_one ht (by omega))
    linarith

private lemma wilsonMu_add_one_nonneg {n k t i : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (h2k : 2 * k ≤ n) (hn : (t + 1) * (k - t + 1) ≤ n) (hi : i ∈ (range (k + 1)).erase 0) :
    0 ≤ wilsonMu n k t i + 1 := by
  obtain ⟨hi0, hir⟩ := mem_erase.mp hi; rw [mem_range] at hir
  by_cases hit : i ≤ t
  · rw [wilsonMu_eq_neg_one h2k (by omega) hit htk]; linarith
  · have hmu := neg_one_le_wilsonMu ht (by omega : t + 1 ≤ i) (by omega : i ≤ k) hn; linarith

private lemma wilson_defect_eq {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    {t k : ℕ} (htk : t ≤ k) (h2k : 2 * k ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    {f : ℕ → Space α k} (hfV : ∀ i ≤ k, f i ∈ harmonicSubspace α k i)
    (hfsum : sliceIndicator k ℱ = ∑ i ∈ range (k + 1), f i) :
    (#ℱ : ℝ) - (#ℱ : ℝ) ^ 2 / ((Fintype.card α - t).choose (k - t) : ℝ) =
      ∑ i ∈ (range (k + 1)).erase 0, (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 := by
  have hnorm_eq := norm_sq_eq_sum_wilsonMu_add_one h2k htk le_rfl hfV hfsum
    (inner_wilsonOp_sliceIndicator_eq_zero hint)
  have hf0 : (wilsonMu (Fintype.card α) k t 0 + 1) * ‖f 0‖ ^ 2 =
      (#ℱ : ℝ) ^ 2 / ((Fintype.card α - t).choose (k - t) : ℝ) := by
    rw [wilsonMu_zero_add_one h2k htk, norm_sq_harmonic_zero le_rfl (by omega) hfV hfsum,
      sum_sliceIndicator hsz]
    have hpos1 : (0 : ℝ) < ((Fintype.card α - t).choose (k - t) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpos2 : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    field_simp [hpos1.ne', hpos2.ne']
  have hadd := add_sum_erase (range (k + 1))
    (fun i ↦ (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2) (mem_range.mpr (Nat.succ_pos k))
  rw [norm_sq_sliceIndicator hsz] at hnorm_eq; linarith

/-- **Wilson's Spectral Subspace Rigidity Theorem**: when `(t + 1) * (k - t + 1) < Fintype.card α`
(`1 ≤ t ≤ k`), any `k`-sized `t`-intersecting family `ℱ` attaining
`#ℱ = (Fintype.card α - t).choose (k - t)` has `sliceIndicator k ℱ ∈ inclSubspace α k t`. -/
theorem sliceIndicator_mem_inclSubspace_of_card_eq_choose_sub
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {t k : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcard : #ℱ = (Fintype.card α - t).choose (k - t)) :
    sliceIndicator k ℱ ∈ inclSubspace α k t := by
  rcases eq_or_lt_of_le htk with rfl | htk_lt
  · simp
  · have h2k : 2 * k ≤ Fintype.card α := (threshold_decomp ht htk_lt).1.trans hn.le
    rcases exists_decomp_space k (sliceIndicator k ℱ) with ⟨f, hfV, hfsum⟩
    have hdef := wilson_defect_eq htk h2k hsz hint hfV hfsum
    have hpos1 : (0 : ℝ) < ((Fintype.card α - t).choose (k - t) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have herase_zero : ∑ i ∈ (range (k + 1)).erase 0,
        (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 = 0 :=
      hdef.symm.trans (by rw [hcard]; field_simp [hpos1.ne']; ring)
    have hnonneg : ∀ i ∈ (range (k + 1)).erase 0,
        0 ≤ (wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 :=
      fun i hi ↦ mul_nonneg (wilsonMu_add_one_nonneg ht htk h2k hn.le hi) (sq_nonneg _)
    rw [hfsum]; refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [mem_range] at hi
    by_cases hit : i ≤ t
    · exact inclSubspace_mono hit htk (harmonicSubspace_le_inclSubspace k i (hfV i (by omega)))
    · have hi_mem : i ∈ (range (k + 1)).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr hi⟩
      have hmul0 := (sum_eq_zero_iff_of_nonneg hnonneg).mp herase_zero i hi_mem
      have hmu_pos : 0 < wilsonMu (Fintype.card α) k t i + 1 := by
        linarith [neg_one_lt_wilsonMu ht (by omega : t + 1 ≤ i) (by omega : i ≤ k) hn]
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hmu_pos.ne'))]
      exact Submodule.zero_mem _

end Johnson

namespace Finset
open PaperLib.Finset

/-- **Wilson's Exact `t`-Intersecting Erdős–Ko–Rado Theorem (Upper Bound)**: if `t ≤ k` and
`(t + 1) * (k - t + 1) ≤ Fintype.card α`, every `k`-sized `t`-intersecting family `ℱ` on `α`
satisfies `#ℱ ≤ (Fintype.card α - t).choose (k - t)`. -/
theorem card_le_choose_sub_of_sized_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {t k : ℕ} (htk : t ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #ℱ ≤ (Fintype.card α - t).choose (k - t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simpa using hsz.card_le
  · rcases eq_or_lt_of_le htk with rfl | htk_lt
    · rw [Nat.sub_self, Nat.choose_zero_right]
      refine card_le_one.mpr fun A hA B hB ↦ ?_
      have hAB := eq_of_subset_of_card_le inter_subset_left (by rw [hsz hA]; exact hint hA hB)
      have hBA := eq_of_subset_of_card_le inter_subset_right (by rw [hsz hB]; exact hint hA hB)
      exact hAB.symm.trans hBA
    · have h2k : 2 * k ≤ Fintype.card α := (Johnson.threshold_decomp ht1 htk_lt).1.trans hn
      rcases Johnson.exists_decomp_space k (Johnson.sliceIndicator k ℱ) with ⟨f, hfV, hfsum⟩
      have hdef := Johnson.wilson_defect_eq htk h2k hsz hint hfV hfsum
      have hrhs : 0 ≤ ∑ i ∈ (range (k + 1)).erase 0,
          (Johnson.wilsonMu (Fintype.card α) k t i + 1) * ‖f i‖ ^ 2 :=
        sum_nonneg fun i hi ↦
          mul_nonneg (Johnson.wilsonMu_add_one_nonneg ht1 htk h2k hn hi) (sq_nonneg _)
      have hpos1 : (0 : ℝ) < ((Fintype.card α - t).choose (k - t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hsq : (#ℱ : ℝ) ^ 2 ≤ (#ℱ : ℝ) * ((Fintype.card α - t).choose (k - t) : ℝ) :=
        (div_le_iff₀ hpos1).mp (by linarith)
      by_cases hF0 : #ℱ = 0
      · simp [hF0]
      · have hFpos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hF0
        have hle : (#ℱ : ℝ) ≤ ((Fintype.card α - t).choose (k - t) : ℝ) := by nlinarith
        exact_mod_cast hle

/-! ### 3. Ahlswede–Khachatrian first family and exact Wilson threshold equivalence -/

section AhlswedeKhachatrianDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Ahlswede–Khachatrian first family `{F ∈ univ.powersetCard k | t + 1 ≤ #(F ∩ X)}`. -/
def akFirstFamily (X : Finset α) (t k : ℕ) : Finset (Finset α) :=
  ((univ : Finset α).powersetCard k).filter fun F ↦ t + 1 ≤ #(F ∩ X)

/-- Definitional unfolding of `Finset.akFirstFamily`. -/
theorem akFirstFamily_def (X : Finset α) (t k : ℕ) :
    akFirstFamily X t k = ((univ : Finset α).powersetCard k).filter fun F ↦ t + 1 ≤ #(F ∩ X) := rfl

@[simp, grind =] theorem mem_akFirstFamily {X : Finset α} {t k : ℕ} {F : Finset α} :
    F ∈ akFirstFamily X t k ↔ #F = k ∧ t + 1 ≤ #(F ∩ X) := by simp [akFirstFamily_def]

/-- Every `akFirstFamily X t k` is `k`-sized. -/
theorem sized_akFirstFamily (X : Finset α) (t k : ℕ) :
    (akFirstFamily X t k : Set (Finset α)).Sized k := fun _F hF ↦ (mem_akFirstFamily.mp hF).1

/-- Whenever `#X ≤ t + 2`, `akFirstFamily X t k` is `t`-intersecting. -/
theorem isTIntersecting_akFirstFamily {X : Finset α} {t : ℕ} (hX : #X ≤ t + 2) (k : ℕ) :
    (akFirstFamily X t k : Set (Finset α)).IsTIntersecting t := by
  intro A hA B hB
  have hAX := (mem_akFirstFamily.mp hA).2; have hBX := (mem_akFirstFamily.mp hB).2
  have hunion : #((A ∩ X) ∪ (B ∩ X)) ≤ t + 2 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hX
  have hsum := card_union_add_card_inter (A ∩ X) (B ∩ X)
  exact (show t ≤ #((A ∩ X) ∩ (B ∩ X)) by omega).trans
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))

/-- When `t < k < Fintype.card α` and `#X = t + 2`, `(akFirstFamily X t k).inf id = ∅`. -/
theorem inf_akFirstFamily_eq_empty {X : Finset α} {t k : ℕ} (htk : t < k)
    (hkn : k < Fintype.card α) (hX : #X = t + 2) : (akFirstFamily X t k).inf id = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  have hX'_ge : t + 1 ≤ #(X.erase z) := by
    by_cases hzX : z ∈ X
    · rw [card_erase_of_mem hzX, hX]; omega
    · rw [erase_eq_of_notMem hzX, hX]; omega
  obtain ⟨A, hAX', hAcard⟩ := exists_subset_card_eq hX'_ge
  have hAU : A ⊆ univ.erase z := hAX'.trans (erase_subset_erase z (subset_univ X))
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (s := univ.erase z \ A)
    (show k - (t + 1) ≤ #(univ.erase z \ A) by
      rw [card_sdiff_of_subset hAU, card_erase_of_mem (mem_univ z), card_univ, hAcard]; omega)
  have hFmem : A ∪ B ∈ akFirstFamily X t k := mem_akFirstFamily.mpr
    ⟨by rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hBU), hAcard, hBcard]
        omega,
     hAcard ▸ card_le_card (subset_inter subset_union_left (hAX'.trans (erase_subset z X)))⟩
  exact notMem_erase z univ (union_subset hAU (hBU.trans sdiff_subset)
    ((Finset.inf_le hFmem : (akFirstFamily X t k).inf id ⊆ A ∪ B) hz))

/-- For `1 ≤ t < k < Fintype.card α` and `#X = t + 2`, `akFirstFamily X t k` is nontrivially
`t`-intersecting. -/
theorem isNontriviallyTIntersecting_akFirstFamily {X : Finset α} {t k : ℕ} (ht : 1 ≤ t)
    (htk : t < k) (hkn : k < Fintype.card α) (hX : #X = t + 2) :
    (akFirstFamily X t k).IsNontriviallyTIntersecting t := by
  rw [isNontriviallyTIntersecting_iff, inf_akFirstFamily_eq_empty htk hkn hX, card_empty]
  exact ⟨isTIntersecting_akFirstFamily hX.le k, ht⟩

/-- Exact Pascal comparison identity for `#(akFirstFamily X t k)` (`#X = t + 2`, `t < k`). -/
theorem card_akFirstFamily_add_choose_eq {X : Finset α} {t k : ℕ} (htk : t < k) (hX : #X = t + 2) :
    #(akFirstFamily X t k) + (Fintype.card α - t - 2).choose (k - t) =
      (Fintype.card α - t).choose (k - t) + t * (Fintype.card α - t - 2).choose (k - t - 1) := by
  have hXn : t + 2 ≤ Fintype.card α := hX ▸ X.card_le_univ; set m := Fintype.card α - t - 2
  have hpart := card_filter_add_card_filter_not (s := akFirstFamily X t k) (fun F ↦ X ⊆ F)
  have hsub_eq : {F ∈ akFirstFamily X t k | X ⊆ F} = trivialIntersectingStar X k := by
    ext F; simp only [mem_filter, mem_akFirstFamily, mem_trivialIntersectingStar]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hFk, hXF⟩ ↦ ⟨⟨hFk, ?_⟩, hXF⟩⟩
    have : #X ≤ #(F ∩ X) := card_le_card (subset_inter hXF (Subset.refl X)); omega
  have hexact_eq : {F ∈ akFirstFamily X t k | ¬ X ⊆ F} =
      ((univ : Finset α).powersetCard k).filter (fun F ↦ #(F ∩ X) = t + 1) := by
    ext F; simp only [mem_filter, mem_akFirstFamily, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun ⟨⟨hFk, hge⟩, hnot⟩ ↦
      ⟨hFk, ?_⟩, fun ⟨hFk, heq⟩ ↦ ⟨⟨hFk, heq.ge⟩, fun hXF ↦ ?_⟩⟩
    · by_contra hne
      exact hnot ((eq_of_subset_of_card_le (inter_subset_right : F ∩ X ⊆ X) (by omega)) ▸
        inter_subset_left)
    · have : #X ≤ #(F ∩ X) := card_le_card (subset_inter hXF (Subset.refl X)); omega
  have hexact_card : #(((univ : Finset α).powersetCard k).filter (fun F ↦ #(F ∩ X) = t + 1)) =
      (t + 2) * m.choose (k - t - 1) := by
    have hbij : #(((univ : Finset α).powersetCard k).filter (fun F ↦ #(F ∩ X) = t + 1)) =
        #(X.powersetCard (t + 1) ×ˢ (univ \ X).powersetCard (k - t - 1)) := by
      refine Finset.card_bij (fun F _ ↦ (F ∩ X, F \ X)) ?_ ?_ ?_
      · intro F hF
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hF
        have hsd := card_sdiff_add_card_inter F X
        rw [mem_product]; exact ⟨mem_powersetCard.mpr ⟨inter_subset_right, hF.2⟩,
          mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ F) Subset.rfl,
            (by omega : #(F \ X) = k - t - 1)⟩⟩
      · intro F₁ _ F₂ _ h
        have hsplit (F : Finset α) : F = F ∩ X ∪ F \ X := by
          ext x; by_cases hx : x ∈ X <;> simp
        rw [hsplit F₁, hsplit F₂, (Prod.mk.injEq ..).mp h |>.1, (Prod.mk.injEq ..).mp h |>.2]
      · rintro ⟨A, B⟩ hp
        simp only [mem_product, mem_powersetCard] at hp
        have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono hp.1.1 hp.2.1
        have hdisjBX : Disjoint B X := disjoint_sdiff_self_left.mono_left hp.2.1
        have hAB_inter : (A ∪ B) ∩ X = A := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hp.1.1,
            disjoint_iff_inter_eq_empty.mp hdisjBX, union_empty]
        have hAB_sdiff : (A ∪ B) \ X = B := by
          ext x; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim (fun hA ↦ False.elim (hxX (hp.1.1 hA))) id,
            fun hxB ↦ ⟨Or.inr hxB, (mem_sdiff.mp (hp.2.1 hxB)).2⟩⟩
        refine ⟨A ∪ B, ?_, Prod.ext hAB_inter hAB_sdiff⟩
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
        rw [card_union_of_disjoint hdisj, hp.1.2, hp.2.2, hAB_inter, hp.1.2]
        exact ⟨by omega, rfl⟩
    rw [hbij, card_product, card_powersetCard, card_powersetCard, hX,
      card_sdiff_of_subset (subset_univ X), card_univ, hX,
      show Fintype.card α - (t + 2) = m by omega,
      ← Nat.choose_symm (Nat.le_succ (t + 1)), show t + 2 - (t + 1) = 1 by omega,
      Nat.choose_one_right]
  rw [hsub_eq, hexact_eq, hexact_card] at hpart
  by_cases hk2 : t + 2 ≤ k
  · rw [card_trivialIntersectingStar hX hk2, show Fintype.card α - (t + 2) = m by rfl,
      show k - (t + 2) = k - t - 2 by rfl] at hpart
    set d' := k - t - 2
    rw [show k - t - 1 = d' + 1 by omega] at hpart
    rw [show Fintype.card α - t = m + 2 by omega, show k - t - 1 = d' + 1 by omega,
      show k - t = d' + 2 by omega]
    have hp1 : (m + 2).choose (d' + 2) = (m + 1).choose (d' + 1) + (m + 1).choose (d' + 2) :=
      Nat.choose_succ_succ (m + 1) (d' + 1)
    have hp2 : (m + 1).choose (d' + 2) = m.choose (d' + 1) + m.choose (d' + 2) :=
      Nat.choose_succ_succ m (d' + 1)
    have hp3 : (m + 1).choose (d' + 1) = m.choose d' + m.choose (d' + 1) :=
      Nat.choose_succ_succ m d'
    have hmul :
        (t + 2) * m.choose (d' + 1) = t * m.choose (d' + 1) + 2 * m.choose (d' + 1) := by ring
    omega
  · rw [trivialIntersectingStar_eq_empty_of_lt (by omega : k < #X), card_empty] at hpart
    obtain rfl : k = t + 1 := by omega
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
      mul_one] at hpart ⊢; omega

private lemma akFirstFamily_mul_rel {X : Finset α} {t k : ℕ} (htk : t < k)
    (hkn : k < Fintype.card α) (hX : #X = t + 2) :
    ∃ C : ℕ, 0 < C ∧ 0 < k - t ∧ k + 1 ≤ (t + 1) * (k - t + 1) ∧
      #(akFirstFamily X t k) * (k - t) + (Fintype.card α - k - 1) * C =
        (Fintype.card α - t).choose (k - t) * (k - t) + ((t + 1) * (k - t + 1) - k - 1) * C := by
  have hid := congrArg (· * (k - t)) (card_akFirstFamily_add_choose_eq htk hX)
  set m := Fintype.card α - t - 2; set d := k - t - 1
  have hd1 : k - t = d + 1 := by omega
  have habs : m.choose (k - t) * (k - t) = (Fintype.card α - k - 1) * m.choose d := by
    rw [hd1, Nat.choose_succ_right_eq m d, show m - d = Fintype.card α - k - 1 by omega]
    exact mul_comm _ _
  have hexp : (t + 1) * (k - t + 1) = t * (k - t) + k + 1 := by
    rw [hd1, show k = t + d + 1 by omega]; ring
  have hprod : (t + 1) * (k - t + 1) - k - 1 = t * (k - t) := by omega
  refine ⟨m.choose d, Nat.choose_pos (by omega : d ≤ m), by omega, by omega, ?_⟩
  rw [add_mul, add_mul, habs] at hid
  rw [hprod, show t * (k - t) * m.choose d = t * m.choose d * (k - t) by ring]; exact hid

/-- Below-threshold comparison for `akFirstFamily` (`t < k < Fintype.card α`, `#X = t + 2`). -/
theorem choose_sub_lt_card_akFirstFamily_iff {X : Finset α} {t k : ℕ} (htk : t < k)
    (hkn : k < Fintype.card α) (hX : #X = t + 2) :
    (Fintype.card α - t).choose (k - t) < #(akFirstFamily X t k) ↔
      Fintype.card α < (t + 1) * (k - t + 1) := by
  obtain ⟨C, hC, hkt, hthr_ge, hrel⟩ := akFirstFamily_mul_rel htk hkn hX
  rw [← Nat.mul_lt_mul_right hkt]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have := (Nat.mul_lt_mul_right hC).mp
      (show (Fintype.card α - k - 1) * C < ((t + 1) * (k - t + 1) - k - 1) * C by omega); omega
  · have := (Nat.mul_lt_mul_right hC).mpr
      (show Fintype.card α - k - 1 < (t + 1) * (k - t + 1) - k - 1 by omega); omega

/-- Threshold-tie characterization for `akFirstFamily` (`t < k < Fintype.card α`, `#X = t + 2`). -/
theorem card_akFirstFamily_eq_choose_sub_iff {X : Finset α} {t k : ℕ} (htk : t < k)
    (hkn : k < Fintype.card α) (hX : #X = t + 2) :
    #(akFirstFamily X t k) = (Fintype.card α - t).choose (k - t) ↔
      Fintype.card α = (t + 1) * (k - t + 1) := by
  obtain ⟨C, hC, hkt, hthr_ge, hrel⟩ := akFirstFamily_mul_rel htk hkn hX
  rw [← Nat.mul_right_cancel_iff hkt]; refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have := (Nat.mul_right_cancel_iff hC).mp
      (show (Fintype.card α - k - 1) * C = ((t + 1) * (k - t + 1) - k - 1) * C by omega); omega
  · rw [show Fintype.card α - k - 1 = (t + 1) * (k - t + 1) - k - 1 by omega] at hrel; omega

/-- Existence of a `k`-sized nontrivially `t`-intersecting family tying
`(Fintype.card α - t).choose (k - t)` at `Fintype.card α = (t + 1) * (k - t + 1)` (`1 ≤ t < k`). -/
theorem exists_sized_isNontriviallyTIntersecting_eq_choose_sub {t k : ℕ} (ht : 1 ≤ t)
    (htk : t < k) (heq : Fintype.card α = (t + 1) * (k - t + 1)) :
    ∃ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized k ∧
      ℱ.IsNontriviallyTIntersecting t ∧ #ℱ = (Fintype.card α - t).choose (k - t) := by
  have hkn : k < Fintype.card α := by have := (Johnson.threshold_decomp ht htk).2; omega
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using (by omega : t + 2 ≤ Fintype.card α))
  exact ⟨akFirstFamily X t k, sized_akFirstFamily X t k,
    isNontriviallyTIntersecting_akFirstFamily ht htk hkn hX,
    (card_akFirstFamily_eq_choose_sub_iff htk hkn hX).mpr heq⟩

/-- **Wilson's Exact Threshold Equivalence (Binomial Bound Form)**: for `t < k < Fintype.card α`,
every `k`-sized `t`-intersecting family on `α` has size at most
`(Fintype.card α - t).choose (k - t)` iff `(t + 1) * (k - t + 1) ≤ Fintype.card α`. -/
theorem forall_card_le_choose_sub_iff {t k : ℕ} (htk : t < k) (hkn : k < Fintype.card α) :
    (∀ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized k →
      (ℱ : Set (Finset α)).IsTIntersecting t → #ℱ ≤ (Fintype.card α - t).choose (k - t)) ↔
    (t + 1) * (k - t + 1) ≤ Fintype.card α := by
  refine ⟨fun hall ↦ ?_, fun hn ℱ hsz hint ↦
    card_le_choose_sub_of_sized_isTIntersecting htk.le hn hsz hint⟩
  by_contra! hlt
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using (by omega : t + 2 ≤ Fintype.card α))
  exact (not_le_of_gt ((choose_sub_lt_card_akFirstFamily_iff htk hkn hX).mpr hlt))
    (hall (akFirstFamily X t k) (sized_akFirstFamily X t k) (isTIntersecting_akFirstFamily hX.le k))

/-- **Wilson's Exact Threshold Equivalence (Maximal Trivial Star Form)**: for
`t < k < Fintype.card α`, a `k`-sized trivially `t`-intersecting family maximizes `#ℱ` over all
`k`-sized `t`-intersecting families on `α` iff `(t + 1) * (k - t + 1) ≤ Fintype.card α`. -/
theorem exists_isTriviallyTIntersecting_forall_card_le_iff {t k : ℕ} (htk : t < k)
    (hkn : k < Fintype.card α) :
    (∃ 𝒢 : Finset (Finset α), (𝒢 : Set (Finset α)).Sized k ∧
      (𝒢 : Set (Finset α)).IsTriviallyTIntersecting t ∧ ∀ ℱ : Finset (Finset α),
        (ℱ : Set (Finset α)).Sized k → (ℱ : Set (Finset α)).IsTIntersecting t → #ℱ ≤ #𝒢) ↔
    (t + 1) * (k - t + 1) ≤ Fintype.card α := by
  rw [← forall_card_le_choose_sub_iff htk hkn]
  refine ⟨fun ⟨𝒢, h𝒢sz, h𝒢triv, hmax⟩ ℱ hℱsz hℱint ↦ (hmax ℱ hℱsz hℱint).trans
    (card_le_choose_sub_of_sized_isTriviallyTIntersecting htk.le h𝒢sz h𝒢triv), fun hall ↦ ?_⟩
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using (by omega : t ≤ Fintype.card α))
  exact ⟨trivialIntersectingStar T k, sized_trivialIntersectingStar T k,
    isTriviallyTIntersecting_trivialIntersectingStar hT k, fun ℱ hℱsz hℱint ↦
      (hall ℱ hℱsz hℱint).trans_eq (card_trivialIntersectingStar hT htk.le).symm⟩

end AhlswedeKhachatrianDecidable

/-- Boundary regime `t ≤ Fintype.card α ≤ k`: `univ.powersetCard k` is trivially `t`-intersecting
and maximizes `#ℱ` over all `k`-sized families. -/
theorem exists_isTriviallyTIntersecting_forall_card_le_of_card_le {α : Type*} [Fintype α]
    {t k : ℕ} (ht : t ≤ Fintype.card α) (hkn : Fintype.card α ≤ k) :
    ∃ 𝒢 : Finset (Finset α), (𝒢 : Set (Finset α)).Sized k ∧
      (𝒢 : Set (Finset α)).IsTriviallyTIntersecting t ∧
      ∀ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized k → #ℱ ≤ #𝒢 := by
  classical
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset α)) (by simpa using ht)
  refine ⟨univ.powersetCard k, Set.sized_powersetCard univ k, ⟨T, hT, fun F hF ↦ ?_⟩,
    fun ℱ hℱsz ↦ card_le_card fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hℱsz hF⟩⟩
  have hFk : #F = k := (mem_powersetCard.mp hF).2
  exact (eq_of_subset_of_card_le (subset_univ F) (by rw [card_univ]; omega)) ▸ subset_univ T

/-! ### 4. Erdős–Ko–Rado strict star equality rigidity -/

section StarRigidity
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Erdős–Ko–Rado Strict Star Equality Rigidity**: for `1 ≤ k` and `2 * k < Fintype.card α`, a
`k`-sized intersecting family `ℱ` attains `#ℱ = (Fintype.card α - 1).choose (k - 1)` iff
`ℱ = starFamily x₀ k` for some `x₀ : α`. -/
theorem card_eq_choose_pred_iff_exists_starFamily {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    #ℱ = (Fintype.card α - 1).choose (k - 1) ↔ ∃ x₀ : α, ℱ = starFamily x₀ k := by
  refine ⟨fun hcard ↦ ?_, fun ⟨x₀, hEq⟩ ↦ hEq ▸ card_starFamily x₀ hk⟩
  have hint1 : (ℱ : Set (Finset α)).IsTIntersecting 1 := Set.isTIntersecting_one_iff.mpr hint
  obtain ⟨w, hw_slice⟩ := Johnson.mem_inclSubspace_one_iff.mp
    (Johnson.sliceIndicator_mem_inclSubspace_of_card_eq_choose_sub le_rfl hk
      (by omega : (1 + 1) * (k - 1 + 1) < Fintype.card α) hsz hint1 hcard)
  have hw (A : Finset α) (hAk : #A = k) :
      (if A ∈ ℱ then (1 : ℝ) else 0) = ∑ x ∈ A, w x := hw_slice ⟨A, hAk⟩
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (hcard ▸ Nat.choose_pos (by omega))
  have hA₀k : #A₀ = k := hsz hA₀
  have hcompl_card : #(univ \ A₀) = Fintype.card α - k := by
    rw [card_sdiff_of_subset (subset_univ A₀), card_univ, hA₀k]
  have hsum_compl_zero (B : Finset α) (hBsub : B ⊆ univ \ A₀) (hBk : #B = k) :
      ∑ y ∈ B, w y = 0 := by
    have hBnot : B ∉ ℱ := fun hB ↦ by
      have h1 := hint1 hA₀ hB
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_right.mono_right hBsub),
        card_empty] at h1; omega
    have heq := hw B hBk; rw [ite_eq_right hBnot] at heq; exact heq.symm
  have hw_out : ∀ y ∈ univ \ A₀, w y = 0 := fun y hy ↦ by
    have heq_out : ∀ z ∈ univ \ A₀, w z = w y := fun z hz ↦ by
      by_cases hzy : z = y
      · rw [hzy]
      · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (s := ((univ \ A₀).erase y).erase z)
          (show k - 1 ≤ #(((univ \ A₀).erase y).erase z) by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hzy, hz⟩), card_erase_of_mem hy, hcompl_card]
            omega)
        have hzS : z ∉ S := fun h ↦ notMem_erase z _ (hSsub h)
        have hyS : y ∉ S := fun h ↦ notMem_erase y _ (erase_subset z _ (hSsub h))
        have hSU : S ⊆ univ \ A₀ := hSsub.trans ((erase_subset z _).trans (erase_subset y _))
        have hy0 := hsum_compl_zero (insert y S) (insert_subset_iff.mpr ⟨hy, hSU⟩)
          (by rw [card_insert_of_notMem hyS, hScard]; omega)
        have hz0 := hsum_compl_zero (insert z S) (insert_subset_iff.mpr ⟨hz, hSU⟩)
          (by rw [card_insert_of_notMem hzS, hScard]; omega)
        rw [sum_insert hyS] at hy0; rw [sum_insert hzS] at hz0; linarith
    obtain ⟨B, hBsub, hBk⟩ := exists_subset_card_eq (s := univ \ A₀) (by omega : k ≤ #(univ \ A₀))
    have hB0 := hsum_compl_zero B hBsub hBk
    rw [sum_congr rfl fun z hz ↦ heq_out z (hBsub hz), sum_const, hBk, nsmul_eq_mul] at hB0
    exact (mul_eq_zero.mp hB0).resolve_left (by exact_mod_cast (show k ≠ 0 by omega))
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (s := univ \ A₀)
    (show k - 1 ≤ #(univ \ A₀) by omega)
  have hw_in : ∀ x ∈ A₀, w x = 0 ∨ w x = 1 := fun x hx ↦ by
    have hxS₀ : x ∉ S₀ := fun hxS ↦ (mem_sdiff.mp (hS₀sub hxS)).2 hx
    have heq := hw (insert x S₀) (by rw [card_insert_of_notMem hxS₀, hS₀card]; omega)
    rw [sum_insert hxS₀, sum_eq_zero fun y hy ↦ hw_out y (hS₀sub hy), add_zero] at heq
    by_cases hmem : insert x S₀ ∈ ℱ
    · right; rw [ite_eq_left hmem] at heq; exact heq.symm
    · left; rw [ite_eq_right hmem] at heq; exact heq.symm
  have hsum_A₀ : ∑ x ∈ A₀, w x = 1 := by
    have heq := hw A₀ hA₀k; rw [ite_eq_left hA₀] at heq; exact heq.symm
  obtain ⟨x₀, hx₀A₀, hx₀ne⟩ : ∃ x₀ ∈ A₀, w x₀ ≠ 0 := by
    by_contra! hall0; rw [sum_eq_zero hall0] at hsum_A₀; norm_num at hsum_A₀
  have hx₀1 : w x₀ = 1 := (hw_in x₀ hx₀A₀).resolve_left hx₀ne
  have herase0 : ∀ x ∈ A₀.erase x₀, w x = 0 := by
    have hadd := add_sum_erase A₀ w hx₀A₀; rw [hsum_A₀, hx₀1] at hadd
    exact (sum_eq_zero_iff_of_nonneg fun x hx ↦ by
      rcases hw_in x (mem_of_mem_erase hx) with h | h <;> linarith).mp (by linarith)
  have hw_char (z : α) : w z = if z = x₀ then 1 else 0 := by
    by_cases hzx₀ : z = x₀
    · simp [hzx₀, hx₀1]
    · rw [ite_eq_right hzx₀]
      exact if hzA₀ : z ∈ A₀ then herase0 z (mem_erase.mpr ⟨hzx₀, hzA₀⟩)
        else hw_out z (mem_sdiff.mpr ⟨mem_univ z, hzA₀⟩)
  refine ⟨x₀, ?_⟩; ext A; rw [mem_starFamily]
  have hA_eval (hAk : #A = k) : (if A ∈ ℱ then (1 : ℝ) else 0) = if x₀ ∈ A then 1 else 0 := by
    rw [hw A hAk, sum_congr rfl fun z _ ↦ hw_char z, sum_ite_eq' A x₀]
  refine ⟨fun hA ↦ ⟨hsz hA, ?_⟩, fun ⟨hAk, hx₀A⟩ ↦ ?_⟩
  · have heq := hA_eval (hsz hA); rw [ite_eq_left hA] at heq
    by_contra hx₀not; rw [ite_eq_right hx₀not] at heq; norm_num at heq
  · have heq := hA_eval hAk; rw [ite_eq_left hx₀A] at heq
    by_contra hAnot; rw [ite_eq_right hAnot] at heq; norm_num at heq

/-- For `1 ≤ k` and `2 * k < Fintype.card α`, any `k`-sized intersecting family attaining
`#ℱ = (Fintype.card α - 1).choose (k - 1)` satisfies `Set.IsStarFamily`. -/
theorem isStarFamily_of_sized_intersecting_card_eq {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (hcard : #ℱ = (Fintype.card α - 1).choose (k - 1)) :
    (ℱ : Set (Finset α)).IsStarFamily := by
  obtain ⟨x₀, rfl⟩ := (card_eq_choose_pred_iff_exists_starFamily hk h2k hsz hint).mp hcard
  exact ⟨x₀, fun _A hA ↦ (mem_starFamily.mp hA).2⟩

end StarRigidity
end Finset

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses for `Set.IsTriviallyTIntersecting 2` on `Fin 4`. -/
theorem Set.exists_isTriviallyTIntersecting_and_not_fin_four :
    Nontrivial (Fin 4) ∧
      (({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).IsTriviallyTIntersecting 2 ∧
      ¬ (({{0, 1, 2}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).IsTriviallyTIntersecting 2 := by
  refine ⟨inferInstance, ⟨{0, 1}, by decide, fun F hF ↦ by revert F hF; decide⟩, ?_⟩
  rw [Finset.isTriviallyTIntersecting_coe_iff_le_card_inf]; decide

/-- Concrete `[Nontrivial]` witnesses for `Finset.IsNontriviallyTIntersecting 1` on `Fin 4`. -/
theorem Finset.exists_isNontriviallyTIntersecting_and_not_fin_four :
    Nontrivial (Fin 4) ∧
      ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))).IsNontriviallyTIntersecting 1 ∧
      ¬ (PaperLib.Finset.starFamily (0 : Fin 4) 2).IsNontriviallyTIntersecting 1 := by
  refine ⟨inferInstance, ⟨fun A hA B hB ↦ by revert A B hA hB; decide, by decide⟩, fun h ↦ ?_⟩
  exact h.not_isTriviallyTIntersecting
    (Finset.trivialIntersectingStar_singleton_eq_starFamily (0 : Fin 4) 2 ▸
      Finset.isTriviallyTIntersecting_trivialIntersectingStar (by decide) 2)

/-- Concrete `[Nontrivial]` witness below Wilson's threshold on `Fin 5` (`t = 1, k = 3`). -/
theorem Finset.exists_akFirstFamily_gt_choose_sub_fin_five :
    let ℱ := Finset.akFirstFamily ({0, 1, 2} : Finset (Fin 5)) 1 3
    Nontrivial (Fin 5) ∧ (ℱ : Set (Finset (Fin 5))).Sized 3 ∧ ℱ.IsNontriviallyTIntersecting 1 ∧
      #ℱ = 7 ∧ (Fintype.card (Fin 5) - 1).choose (3 - 1) < #ℱ := by
  dsimp only; have hX : #({0, 1, 2} : Finset (Fin 5)) = 3 := by decide
  exact ⟨inferInstance, Finset.sized_akFirstFamily _ 1 3,
    Finset.isNontriviallyTIntersecting_akFirstFamily le_rfl (by decide) (by decide) hX,
    by decide, by decide⟩

/-- Concrete `[Nontrivial]` witnesses on `Fin 6`, `Fin 5`, and `Fin 4` certifying threshold ties
(`Fin 6`, `t = 2, k = 3`, size `4`) and sharpness of `2 * k < n` (`Fin 4`, `k = 2`, size `3`). -/
theorem Finset.exists_wilson_tie_and_strict_rigidity_fin_six :
    let 𝒮₆ := Finset.trivialIntersectingStar ({0, 1} : Finset (Fin 6)) 3
    let 𝒜₆ := Finset.akFirstFamily ({0, 1, 2, 3} : Finset (Fin 6)) 2 3
    let 𝒜₄ := Finset.akFirstFamily ({0, 1, 2} : Finset (Fin 4)) 1 2
    Nontrivial (Fin 6) ∧ (𝒮₆ : Set (Finset (Fin 6))).IsTriviallyTIntersecting 2 ∧
      𝒜₆.IsNontriviallyTIntersecting 2 ∧ #𝒮₆ = 4 ∧ #𝒜₆ = 4 ∧
      #(PaperLib.Finset.starFamily (0 : Fin 5) 2) = 4 ∧
      #𝒜₄ = (Fintype.card (Fin 4) - 1).choose (2 - 1) ∧
      (∀ x₀ : Fin 4, 𝒜₄ ≠ PaperLib.Finset.starFamily x₀ 2) := by
  dsimp only
  have hX₆ : #({0, 1, 2, 3} : Finset (Fin 6)) = 4 := by decide
  have hX₄ : #({0, 1, 2} : Finset (Fin 4)) = 3 := by decide
  have hnt₄ :=
    Finset.isNontriviallyTIntersecting_akFirstFamily (k := 2) le_rfl (by decide) (by decide) hX₄
  refine ⟨inferInstance, Finset.isTriviallyTIntersecting_trivialIntersectingStar (by decide) 3,
    Finset.isNontriviallyTIntersecting_akFirstFamily (by decide) (by decide) (by decide) hX₆,
    by decide, by decide, by decide, by decide, fun x₀ hEq ↦ ?_⟩
  exact hnt₄.not_isTriviallyTIntersecting (hEq ▸
    Finset.trivialIntersectingStar_singleton_eq_starFamily x₀ 2 ▸
      Finset.isTriviallyTIntersecting_trivialIntersectingStar (Finset.card_singleton x₀) 2)

end Witnesses
end
