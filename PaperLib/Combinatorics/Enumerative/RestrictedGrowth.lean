module

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Restricted Growth Sequences, Set Partitions, and Dobiński's Formula

This module develops restricted growth sequences on `Fin n`, establishes the canonical bijection
between finite set partitions of `Finset.univ : Finset (Fin n)` and restricted growth sequences,
deduces their enumeration by Bell numbers and Stirling numbers of the second kind, characterizes
fixed-index and record prefixes, and proves Dobiński's series identities for Bell numbers and
shifted Bell polynomials.

## Main declarations

- `Combinatorics.IsRestrictedGrowth`, `Combinatorics.IsOneBasedRestrictedGrowth`,
  `Combinatorics.isOneBasedRestrictedGrowth_iff_isRestrictedGrowth_sub_one`: $0$-based and
  $1$-based restricted growth predicates on `Fin n → ℕ`.
- `Combinatorics.RestrictedGrowthSeq`, `Combinatorics.RestrictedGrowthSeq.numBlocks`,
  `Combinatorics.RestrictedGrowthSeq.oneBased`,
  `Combinatorics.RestrictedGrowthSeq.image_eq_range_numBlocks`: the finite type of restricted
  growth sequences of length `n` and its block-count API.
- `Combinatorics.RestrictedGrowthSeq.IsRecord`,
  `Combinatorics.RestrictedGrowthSeq.eq_coe_of_lt_of_eq_coe`,
  `Combinatorics.RestrictedGrowthSeq.isRecord_of_eq_coe`,
  `Combinatorics.RestrictedGrowthSeq.eq_coe_iff_forall_le_isRecord`: prefix and record
  characterization of fixed positions $\pi(i) = i$.
- `Finpartition.equivRestrictedGrowthSeq`,
  `Finpartition.numBlocks_equivRestrictedGrowthSeq`,
  `Combinatorics.RestrictedGrowthSeq.card_eq_bell`,
  `Combinatorics.RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond`: canonical
  equivalence with `Finpartition (Finset.univ : Finset (Fin n))` and Bell/Stirling counts.
- `Real.hasSum_pow_div_factorial_bell`, `Nat.bell_eq_exp_neg_one_mul_tsum`,
  `Real.hasSum_shifted_pow_div_factorial_bell`, `Real.hasSum_sub_factorial_pow_bell`:
  Dobiński's series for $B_n$ and shifted Bell sums $\Theta_n(t)$.
- `Combinatorics.exists_restrictedGrowth_witness`: non-vacuity and concrete separation witness.

## References

* Toufik Mansour, Reza Rastegar, *Fixed points of a random restricted growth sequence*,
  arXiv:2012.06891 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Nat

namespace Combinatorics

/-- A $0$-based sequence `f : Fin n → ℕ` satisfies the restricted growth condition if every
entry `f i` is at most $1 + \max_{j < i} f j$ (interpreting the empty supremum at `i = 0` as `0`,
forcing `f 0 = 0`). -/
@[expose] def IsRestrictedGrowth {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, f i ≤ (Finset.univ.filter (· < i)).sup (fun j ↦ f j + 1)

/-- Definitional unfolding of `Combinatorics.IsRestrictedGrowth`. -/
theorem isRestrictedGrowth_def {n : ℕ} (f : Fin n → ℕ) :
    IsRestrictedGrowth f ↔ ∀ i : Fin n, f i ≤ (Finset.univ.filter (· < i)).sup (fun j ↦ f j + 1) :=
  Iff.rfl

/-- Decidability of `Combinatorics.IsRestrictedGrowth`. -/
instance instDecidablePredIsRestrictedGrowth (n : ℕ) :
    DecidablePred (IsRestrictedGrowth (n := n)) :=
  fun f ↦ inferInstanceAs
    (Decidable (∀ i : Fin n, f i ≤ (Finset.univ.filter (· < i)).sup (fun j ↦ f j + 1)))

/-- A $1$-based sequence `g : Fin n → ℕ` satisfies the classical restricted growth condition if
all entries are at least `1`, `g 0 = 1` when `0 < n`, and `g (j + 1) ≤ 1 + max_{r ≤ j} g r`. -/
@[expose] def IsOneBasedRestrictedGrowth {n : ℕ} (g : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ g i) ∧
    (∀ hn : 0 < n, g ⟨0, hn⟩ = 1) ∧
    ∀ (j : ℕ) (hj : j + 1 < n),
      g ⟨j + 1, hj⟩ ≤ 1 + (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup g

/-- Definitional unfolding of `Combinatorics.IsOneBasedRestrictedGrowth`. -/
theorem isOneBasedRestrictedGrowth_def {n : ℕ} (g : Fin n → ℕ) :
    IsOneBasedRestrictedGrowth g ↔
      (∀ i : Fin n, 1 ≤ g i) ∧
        (∀ hn : 0 < n, g ⟨0, hn⟩ = 1) ∧
        ∀ (j : ℕ) (hj : j + 1 < n),
          g ⟨j + 1, hj⟩ ≤ 1 + (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup g :=
  Iff.rfl

private lemma sup_add_one_eq_succ_sup {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    s.sup (fun x ↦ f x + 1) = s.sup f + 1 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun x hx ↦ Nat.add_le_add_right (Finset.le_sup hx) 1
  · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup s hs f
    rw [hmax]
    exact Finset.le_sup (f := fun x ↦ f x + 1) hx₀

/-- Equivalence between $1$-based restricted growth sequences and positive shifts of $0$-based
restricted growth sequences. -/
theorem isOneBasedRestrictedGrowth_iff_isRestrictedGrowth_sub_one {n : ℕ} (g : Fin n → ℕ) :
    IsOneBasedRestrictedGrowth g ↔
      (∀ i : Fin n, 1 ≤ g i) ∧ IsRestrictedGrowth (fun i ↦ g i - 1) := by
  constructor
  · rintro ⟨hpos, hzero, hstep⟩
    refine ⟨hpos, fun i ↦ ?_⟩
    dsimp only
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi, hzero i.pos]
      simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hj1 : j + 1 < n := by have := i.isLt; omega
      have hi : i = ⟨j + 1, hj1⟩ := Fin.ext hj
      have hne : (Finset.univ.filter (· < i)).Nonempty :=
        ⟨⟨0, i.pos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def]; omega⟩⟩
      have hfilt : Finset.univ.filter (· < i) =
          Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j) := by
        ext r; simp [Fin.lt_def, hj]
      rw [hfilt, sup_add_one_eq_succ_sup _ (by rw [← hfilt]; exact hne)]
      have hs : g ⟨j + 1, hj1⟩ ≤ 1 + (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup g :=
        hstep j hj1
      have hsup_eq : (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup (fun r ↦ g r - 1) + 1 =
          (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup g := by
        refine le_antisymm ?_ ?_
        · obtain ⟨r₀, hr₀, hr₀max⟩ := Finset.exists_mem_eq_sup
            (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j))
            (by rw [← hfilt]; exact hne) (fun r ↦ g r - 1)
          rw [hr₀max, Nat.sub_add_cancel (hpos r₀)]
          exact Finset.le_sup hr₀
        · obtain ⟨r₀, hr₀, hr₀max⟩ := Finset.exists_mem_eq_sup
            (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j))
            (by rw [← hfilt]; exact hne) g
          rw [hr₀max]
          have := Finset.le_sup (f := fun r ↦ g r - 1) hr₀
          omega
      rw [hi]
      omega
  · rintro ⟨hpos, hrg⟩
    refine ⟨hpos, fun hn ↦ ?_, fun j hj ↦ ?_⟩
    · have h0 := hrg ⟨0, hn⟩
      dsimp only at h0
      have hemp : Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)) = ∅ := by
        ext r; simp [Fin.lt_def]
      rw [hemp] at h0
      simp only [Finset.sup_empty, Nat.bot_eq_zero] at h0
      have h1 := hpos ⟨0, hn⟩
      omega
    · have hi := hrg ⟨j + 1, hj⟩
      dsimp only at hi
      have hfilt : Finset.univ.filter (· < (⟨j + 1, hj⟩ : Fin n)) =
          Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j) := by
        ext r; simp [Fin.lt_def]
      have hne : (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
      rw [hfilt, sup_add_one_eq_succ_sup _ hne] at hi
      have hsup_le : (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup (fun r ↦ g r - 1) + 1 ≤
          (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)).sup g := by
        obtain ⟨r₀, hr₀, hr₀max⟩ := Finset.exists_mem_eq_sup
          (Finset.univ.filter (fun r : Fin n ↦ r.val ≤ j)) hne (fun r ↦ g r - 1)
        rw [hr₀max, Nat.sub_add_cancel (hpos r₀)]
        exact Finset.le_sup hr₀
      have hg1 := hpos ⟨j + 1, hj⟩
      omega

/-- A $0$-based restricted growth sequence of length `n`, encoding a set partition of `Fin n` in
standard sequential form. -/
@[ext] structure RestrictedGrowthSeq (n : ℕ) where
  /-- The underlying sequence of block labels on `Fin n`. -/
  toFun : Fin n → ℕ
  /-- The restricted growth bound at every position. -/
  isRestrictedGrowth' : IsRestrictedGrowth toFun

namespace RestrictedGrowthSeq

section Basic
variable {n : ℕ}

private lemma fin_strong_induction (P : Fin n → Prop)
    (ih : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) (i : Fin n) : P i := by
  suffices ∀ k (hk : k < n), P ⟨k, hk⟩ from this i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro hk
    exact ih ⟨k, hk⟩ fun j hj ↦ ihk j.val (Fin.lt_def.1 hj) j.isLt

instance instFunLike : FunLike (RestrictedGrowthSeq n) (Fin n) ℕ where
  coe := toFun
  coe_injective π₁ π₂ h := by cases π₁; cases π₂; congr

@[simp]
theorem coe_mk (f : Fin n → ℕ) (hf : IsRestrictedGrowth f) :
    ((⟨f, hf⟩ : RestrictedGrowthSeq n) : Fin n → ℕ) = f := by
  rfl

/-- Every restricted growth sequence satisfies `Combinatorics.IsRestrictedGrowth`. -/
theorem isRestrictedGrowth (π : RestrictedGrowthSeq n) : IsRestrictedGrowth π :=
  π.isRestrictedGrowth'

/-- At index `0`, a nonempty restricted growth sequence takes value `0`. -/
@[simp]
theorem apply_zero (π : RestrictedGrowthSeq n) (hn : 0 < n) : π ⟨0, hn⟩ = 0 := by
  have h := π.isRestrictedGrowth ⟨0, hn⟩
  have hemp : Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)) = ∅ := by
    ext j; simp [Fin.lt_def]
  rw [hemp] at h
  simp only [Finset.sup_empty, Nat.bot_eq_zero] at h
  omega

/-- Every entry `π i` is bounded above by the index `i.1`. -/
theorem apply_le_coe (π : RestrictedGrowthSeq n) (i : Fin n) : π i ≤ i.val := by
  refine fin_strong_induction (fun i ↦ π i ≤ i.val) (fun i ih ↦ ?_) i
  have h := π.isRestrictedGrowth i
  refine h.trans (Finset.sup_le fun j hj ↦ ?_)
  have hji : j < i := (Finset.mem_filter.1 hj).2
  have hjle := ih j hji
  exact Nat.succ_le_of_lt (hjle.trans_lt (Fin.lt_def.1 hji))

/-- Every entry `π i` is strictly less than `n`. -/
theorem apply_lt (π : RestrictedGrowthSeq n) (i : Fin n) : π i < n :=
  (π.apply_le_coe i).trans_lt i.isLt

/-- The $1$-based restricted growth sequence `i ↦ π i + 1` associated to `π`. -/
def oneBased (π : RestrictedGrowthSeq n) (i : Fin n) : ℕ := π i + 1

/-- Definitional unfolding of `oneBased`. -/
theorem oneBased_def (π : RestrictedGrowthSeq n) (i : Fin n) : π.oneBased i = π i + 1 := by
  rfl

@[simp]
theorem oneBased_apply (π : RestrictedGrowthSeq n) (i : Fin n) : π.oneBased i = π i + 1 := by
  rfl

/-- The $1$-based shift `π.oneBased` satisfies `IsOneBasedRestrictedGrowth`. -/
theorem isOneBasedRestrictedGrowth_oneBased (π : RestrictedGrowthSeq n) :
    IsOneBasedRestrictedGrowth π.oneBased := by
  rw [isOneBasedRestrictedGrowth_iff_isRestrictedGrowth_sub_one]
  refine ⟨fun i ↦ by simp [oneBased], ?_⟩
  simpa [oneBased] using π.isRestrictedGrowth

/-- The canonical bounded map `Fin n → Fin n` underlying `π`. -/
def toFinFin (π : RestrictedGrowthSeq n) (i : Fin n) : Fin n :=
  ⟨π i, π.apply_lt i⟩

@[simp]
theorem toFinFin_val (π : RestrictedGrowthSeq n) (i : Fin n) : (π.toFinFin i).val = π i := by
  rfl

instance instDecidableEq : DecidableEq (RestrictedGrowthSeq n) :=
  fun π₁ π₂ ↦ decidable_of_iff (∀ i : Fin n, π₁ i = π₂ i) DFunLike.ext_iff.symm

noncomputable instance instFintype : Fintype (RestrictedGrowthSeq n) :=
  Fintype.ofEquiv {f : Fin n → Fin n // IsRestrictedGrowth (fun i ↦ (f i).val)}
    { toFun := fun f ↦ ⟨fun i ↦ (f.val i).val, f.property⟩
      invFun := fun π ↦ ⟨π.toFinFin, by simpa using π.isRestrictedGrowth⟩
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun π ↦ DFunLike.ext _ _ fun i ↦ toFinFin_val π i }

/-- Every value strictly smaller than `π i` already appears strictly before `i`. -/
theorem exists_lt_apply_eq_of_lt (π : RestrictedGrowthSeq n) (i : Fin n) {c : ℕ} (hc : c < π i) :
    ∃ j : Fin n, j < i ∧ π j = c := by
  refine fin_strong_induction (fun i ↦ ∀ {c : ℕ}, c < π i → ∃ j : Fin n, j < i ∧ π j = c)
    (fun i ih {c} hc ↦ ?_) i hc
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [hi, π.apply_zero i.pos] at hc
    omega
  · have hne : (Finset.univ.filter (· < i)).Nonempty :=
      ⟨⟨0, i.pos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hipos⟩⟩
    have hbd := π.isRestrictedGrowth i
    rw [sup_add_one_eq_succ_sup _ hne] at hbd
    obtain ⟨r, hr, hrmax⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ.filter (· < i)) hne (⇑π)
    have hri : r < i := (Finset.mem_filter.1 hr).2
    rw [hrmax] at hbd
    have hcr : c ≤ π r := by omega
    rcases eq_or_lt_of_le hcr with rfl | hlt
    · exact ⟨r, hri, rfl⟩
    · obtain ⟨j, hjr, hjc⟩ := ih r hri hlt
      exact ⟨j, hjr.trans hri, hjc⟩

/-- The number of distinct blocks (distinct values) in a restricted growth sequence `π`. -/
def numBlocks (π : RestrictedGrowthSeq n) : ℕ :=
  (Finset.univ.image π).card

/-- Definitional unfolding of `numBlocks`. -/
theorem numBlocks_def (π : RestrictedGrowthSeq n) :
    π.numBlocks = (Finset.univ.image π).card := by
  rfl

private lemma finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ {a b : ℕ}, b ∈ S → a < b → a ∈ S) :
    S = Finset.range S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hm, hmmax⟩ := S.exists_max_image id hne
    have hsub : Finset.range (m + 1) = S := by
      ext x
      rw [Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact hm
        · exact hdown hm hlt
      · intro hx
        exact hmmax x hx
    rw [← hsub, Finset.card_range]

/-- The image of a restricted growth sequence `π` is `{0, ..., π.numBlocks - 1}`. -/
theorem image_eq_range_numBlocks (π : RestrictedGrowthSeq n) :
    Finset.univ.image π = Finset.range π.numBlocks := by
  rw [numBlocks_def]
  refine finset_eq_range_card_of_downward fun {a b} hb hab ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨j, -, hj⟩ := π.exists_lt_apply_eq_of_lt i hab
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩

/-- Every entry `π i` is strictly less than `π.numBlocks`. -/
theorem apply_lt_numBlocks (π : RestrictedGrowthSeq n) (i : Fin n) : π i < π.numBlocks := by
  rw [← Finset.mem_range, ← π.image_eq_range_numBlocks]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The number of blocks is at most the length `n`. -/
theorem numBlocks_le (π : RestrictedGrowthSeq n) : π.numBlocks ≤ n := by
  simpa [numBlocks_def] using (Finset.card_image_le (f := π) (s := Finset.univ)).trans_eq
    (by simp)

/-- For `n = 0`, the unique empty restricted growth sequence has `0` blocks. -/
@[simp]
theorem numBlocks_zero {π : RestrictedGrowthSeq 0} : π.numBlocks = 0 := by
  have := π.numBlocks_le; omega

/-- A restricted growth sequence has positive block count if and only if `0 < n`. -/
theorem numBlocks_pos_iff (π : RestrictedGrowthSeq n) : 0 < π.numBlocks ↔ 0 < n := by
  constructor
  · intro h; by_contra hn; have hn0 : n = 0 := by omega
    subst hn0; simp at h
  · intro hn; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (π.apply_lt_numBlocks ⟨0, hn⟩)

/-- An index `i : Fin n` is a record of `π` if `π j < π i` for every `j < i`. -/
def IsRecord (π : RestrictedGrowthSeq n) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → π j < π i

/-- Definitional unfolding of `IsRecord`. -/
theorem isRecord_def (π : RestrictedGrowthSeq n) (i : Fin n) :
    π.IsRecord i ↔ ∀ j : Fin n, j < i → π j < π i := by
  rfl

/-- Every index smaller than a fixed position `π i = i` is also a fixed position. -/
theorem eq_coe_of_lt_of_eq_coe (π : RestrictedGrowthSeq n) {i j : Fin n}
    (hi : π i = i.val) (hji : j < i) : π j = j.val := by
  refine fin_strong_induction
    (fun i ↦ ∀ {j : Fin n}, π i = i.val → j < i → π j = j.val)
    (fun i ih {j} hi hji ↦ ?_) i hi hji
  have hbd := π.isRestrictedGrowth i
  have hne : (Finset.univ.filter (· < i)).Nonempty :=
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hji⟩⟩
  rw [sup_add_one_eq_succ_sup _ hne, hi] at hbd
  obtain ⟨r, hr, hrmax⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ.filter (· < i)) hne (⇑π)
  have hri : r < i := (Finset.mem_filter.1 hr).2
  rw [hrmax] at hbd
  have hr_le : π r ≤ r.val := π.apply_le_coe r
  have hlt_ri : r.val < i.val := Fin.lt_def.1 hri
  have hlt_ji : j.val < i.val := Fin.lt_def.1 hji
  have h_r_eq_pred : r.val = i.val - 1 := by omega
  have h_pi_r : π r = r.val := by omega
  have hj_le_r : j.val ≤ r.val := by omega
  rcases eq_or_lt_of_le hj_le_r with heq | hj_lt_r
  · have : j = r := Fin.ext heq
    exact this ▸ h_pi_r
  · exact ih r hri h_pi_r (Fin.lt_def.2 hj_lt_r)

/-- Every fixed position `π i = i` is a record of `π`. -/
theorem isRecord_of_eq_coe (π : RestrictedGrowthSeq n) {i : Fin n} (hi : π i = i.val) :
    π.IsRecord i := by
  intro j hji
  rw [π.eq_coe_of_lt_of_eq_coe hi hji, hi]
  exact Fin.lt_def.1 hji

/-- An index `i` is a fixed position `π i = i` if and only if every index `j ≤ i` is a record
of `π`. -/
theorem eq_coe_iff_forall_le_isRecord (π : RestrictedGrowthSeq n) (i : Fin n) :
    π i = i.val ↔ ∀ j : Fin n, j ≤ i → π.IsRecord j := by
  constructor
  · intro hi j hji
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact π.isRecord_of_eq_coe hi
    · exact π.isRecord_of_eq_coe (π.eq_coe_of_lt_of_eq_coe hi hlt)
  · intro hrec
    refine fin_strong_induction
      (fun i ↦ (∀ j : Fin n, j ≤ i → π.IsRecord j) → π i = i.val)
      (fun i ih hrec ↦ ?_) i hrec
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, i.pos⟩ := Fin.ext hi0
      rw [hi, π.apply_zero i.pos]
    · have hle := π.apply_le_coe i
      have hpred_lt : (⟨i.val - 1, by omega⟩ : Fin n) < i := by
        rw [Fin.lt_def]; exact Nat.sub_lt hipos Nat.one_pos
      have hpred_eq := ih ⟨i.val - 1, by omega⟩ hpred_lt fun j hj ↦ hrec j (hj.trans hpred_lt.le)
      have hlt := hrec i (le_refl i) ⟨i.val - 1, by omega⟩ hpred_lt
      rw [hpred_eq] at hlt
      dsimp at hlt
      omega

end Basic
end RestrictedGrowthSeq

end Combinatorics

/-! ### Equivalence with Finite Set Partitions -/

namespace Finpartition

open Combinatorics

section Equiv
variable {n : ℕ}

private lemma min_injOn_parts (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn Finset.min (P.parts : Set (Finset (Fin n))) := by
  intro B₁ hB₁ B₂ hB₂ hmin
  have hne₁ : B₁.Nonempty := P.nonempty_of_mem_parts hB₁
  have hne₂ : B₂.Nonempty := P.nonempty_of_mem_parts hB₂
  rw [← Finset.coe_min' hne₁, ← Finset.coe_min' hne₂] at hmin
  have heq : B₁.min' hne₁ = B₂.min' hne₂ := WithTop.coe_inj.1 hmin
  have hmem₁ := B₁.min'_mem hne₁
  have hmem₂ := B₂.min'_mem hne₂
  rw [← heq] at hmem₂
  exact P.eq_of_mem_parts hB₁ hB₂ hmem₁ hmem₂

private noncomputable def toRGSToFun (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : ℕ :=
  #{B ∈ P.parts | B.min < (P.part i).min}

private lemma toRGSToFun_eq_of_part_eq {P : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} (h : P.part i = P.part j) : toRGSToFun P i = toRGSToFun P j := by
  simp [toRGSToFun, h]

private lemma toRGSToFun_eq_iff_part_eq {P : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} : toRGSToFun P i = toRGSToFun P j ↔ P.part i = P.part j := by
  constructor
  · intro heq
    have hPi : P.part i ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
    have hPj : P.part j ∈ P.parts := P.part_mem.2 (Finset.mem_univ j)
    rcases lt_trichotomy (P.part i).min (P.part j).min with hlt | hmeq | hgt
    · have hsub : P.parts.filter (fun B ↦ B.min < (P.part i).min) ⊂
          P.parts.filter (fun B ↦ B.min < (P.part j).min) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨P.part i, Finset.mem_filter.2 ⟨hPi, hlt⟩, by simp⟩
        · intro B hB
          obtain ⟨hBP, hBm⟩ := Finset.mem_filter.1 hB
          exact Finset.mem_filter.2 ⟨hBP, hBm.trans hlt⟩
      exact absurd heq (Finset.card_lt_card hsub).ne
    · exact min_injOn_parts P hPi hPj hmeq
    · have hsub : P.parts.filter (fun B ↦ B.min < (P.part j).min) ⊂
          P.parts.filter (fun B ↦ B.min < (P.part i).min) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨P.part j, Finset.mem_filter.2 ⟨hPj, hgt⟩, by simp⟩
        · intro B hB
          obtain ⟨hBP, hBm⟩ := Finset.mem_filter.1 hB
          exact Finset.mem_filter.2 ⟨hBP, hBm.trans hgt⟩
      exact absurd heq.symm (Finset.card_lt_card hsub).ne
  · exact toRGSToFun_eq_of_part_eq

private lemma toRGSToFun_isRestrictedGrowth (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsRestrictedGrowth (toRGSToFun P) := by
  intro i
  have hPi_ne : (P.part i).Nonempty := ⟨i, P.mem_part (Finset.mem_univ i)⟩
  let m : Fin n := (P.part i).min' hPi_ne
  have hm_mem : m ∈ P.part i := Finset.min'_mem _ hPi_ne
  have hm_le : m ≤ i := Finset.min'_le _ i (P.mem_part (Finset.mem_univ i))
  have hpart_m : P.part m = P.part i :=
    P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ m)) (P.part_mem.2 (Finset.mem_univ i))
      (P.mem_part (Finset.mem_univ m)) hm_mem
  rcases lt_or_eq_of_le hm_le with hlt | heq
  · rw [toRGSToFun_eq_of_part_eq hpart_m.symm]
    exact (Finset.le_sup (f := fun j ↦ toRGSToFun P j + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ m, hlt⟩)).trans' (Nat.le_succ _)
  · have hPi_min : (P.part i).min = (i : WithTop (Fin n)) := by
      rw [← Finset.coe_min' hPi_ne]
      exact congrArg (fun x : Fin n ↦ (x : WithTop (Fin n))) heq
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hemp : P.parts.filter (fun B ↦ B.min < (P.part i).min) = ∅ := by
        ext B
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hBP
        have hB_ne : B.Nonempty := P.nonempty_of_mem_parts hBP
        rw [hPi_min, ← Finset.coe_min' hB_ne]
        exact not_lt.2 (WithTop.coe_le_coe.2 (Fin.le_def.2 (by omega)))
      simp [toRGSToFun, hemp]
    · have hS_eq : P.parts.filter (fun B ↦ B.min < (P.part i).min) =
          (Finset.univ.filter (· < i)).image P.part := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hBP, hBm⟩
          have hB_ne : B.Nonempty := P.nonempty_of_mem_parts hBP
          let mx := B.min' hB_ne
          have hmx_lt : mx < i := by
            rw [← Finset.coe_min' hB_ne, hPi_min] at hBm
            exact WithTop.coe_lt_coe.1 hBm
          refine ⟨mx, hmx_lt, ?_⟩
          exact P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ mx)) hBP
            (P.mem_part (Finset.mem_univ mx)) (B.min'_mem hB_ne)
        · rintro ⟨j, hji, rfl⟩
          refine ⟨P.part_mem.2 (Finset.mem_univ j), ?_⟩
          have hPj_ne : (P.part j).Nonempty := ⟨j, P.mem_part (Finset.mem_univ j)⟩
          let mj := (P.part j).min' hPj_ne
          have hmj_le : mj ≤ j := Finset.min'_le _ j (P.mem_part (Finset.mem_univ j))
          rw [← Finset.coe_min' hPj_ne, hPi_min]
          exact WithTop.coe_lt_coe.2 (hmj_le.trans_lt hji)
      rcases (P.parts.filter (fun B ↦ B.min < (P.part i).min)).eq_empty_or_nonempty with hemp | hne
      · simp [toRGSToFun, hemp]
      · obtain ⟨B₀, hB₀, hB₀max⟩ := Finset.exists_max_image
          (P.parts.filter (fun B ↦ B.min < (P.part i).min))
          (fun B ↦ #{C ∈ P.parts | C.min < B.min}) hne
        have hB₀mem := Finset.mem_filter.1 hB₀
        have hcard_le : #{B ∈ P.parts | B.min < (P.part i).min} ≤
            #{C ∈ P.parts | C.min < B₀.min} + 1 := by
          have hsub : P.parts.filter (fun B ↦ B.min < (P.part i).min) ⊆
              insert B₀ (P.parts.filter (fun C ↦ C.min < B₀.min)) := by
            intro B hB
            rcases eq_or_ne B B₀ with rfl | hneB
            · exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem
                (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hB).1, ?_⟩)
              rcases lt_trichotomy B.min B₀.min with hlt | hmeq | hgt
              · exact hlt
              · exact absurd (min_injOn_parts P (Finset.mem_filter.1 hB).1 hB₀mem.1 hmeq) hneB
              · exfalso
                have hlt1 : #{C ∈ P.parts | C.min < B₀.min} <
                    #{C ∈ P.parts | C.min < B.min} := by
                  refine Finset.card_lt_card ?_
                  rw [Finset.ssubset_iff_of_subset]
                  · exact ⟨B₀, Finset.mem_filter.2 ⟨hB₀mem.1, hgt⟩, by simp⟩
                  · intro C hC
                    obtain ⟨hCP, hCm⟩ := Finset.mem_filter.1 hC
                    exact Finset.mem_filter.2 ⟨hCP, hCm.trans hgt⟩
                exact absurd (hB₀max B hB) (not_le_of_gt hlt1)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hB₀' := hS_eq ▸ hB₀
        obtain ⟨j₀, hj₀lt, hj₀eq⟩ := Finset.mem_image.1 hB₀'
        have hle_j₀ : #{C ∈ P.parts | C.min < B₀.min} + 1 ≤
            (Finset.univ.filter (· < i)).sup (fun j ↦ toRGSToFun P j + 1) := by
          rw [← hj₀eq]
          exact Finset.le_sup (f := fun j ↦ toRGSToFun P j + 1)
            (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, (Finset.mem_filter.1 hj₀lt).2⟩)
        exact hcard_le.trans hle_j₀

private noncomputable def toRestrictedGrowthSeq (P : Finpartition (Finset.univ : Finset (Fin n))) :
    RestrictedGrowthSeq n :=
  ⟨toRGSToFun P, toRGSToFun_isRestrictedGrowth P⟩

private def ofRestrictedGrowthSeq (π : RestrictedGrowthSeq n) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ.image π).image fun c ↦ Finset.univ.filter fun i ↦ π i = c
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
    have h₁ : π x = c₁ := (Finset.mem_filter.1 hx₁).2
    have h₂ : π x = c₂ := (Finset.mem_filter.1 hx₂).2
    rw [← h₁, h₂]
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, exists_exists_eq_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨c, hc, hemp⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ π j = π i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
    exact Finset.ne_empty_of_mem hmem hemp

private lemma min_ofRestrictedGrowthSeq_lt_iff (π : RestrictedGrowthSeq n)
    {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ Finset.univ.image π) (hc₂ : c₂ ∈ Finset.univ.image π) :
    (Finset.univ.filter fun i : Fin n ↦ π i = c₁).min <
      (Finset.univ.filter fun i : Fin n ↦ π i = c₂).min ↔ c₁ < c₂ := by
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.1 hc₁
  obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.1 hc₂
  let B₁ := Finset.univ.filter fun i : Fin n ↦ π i = π i₁
  let B₂ := Finset.univ.filter fun i : Fin n ↦ π i = π i₂
  have hB₁ : B₁.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hB₂ : B₂.Nonempty := ⟨i₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  let m₁ := B₁.min' hB₁
  let m₂ := B₂.min' hB₂
  have hm₁_mem : π m₁ = π i₁ := (Finset.mem_filter.1 (B₁.min'_mem hB₁)).2
  have hm₂_mem : π m₂ = π i₂ := (Finset.mem_filter.1 (B₂.min'_mem hB₂)).2
  rw [← Finset.coe_min' hB₁, ← Finset.coe_min' hB₂, WithTop.coe_lt_coe]
  constructor
  · intro hm_lt
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hgt
    · have hB_eq : B₁ = B₂ := by ext x; simp [B₁, B₂, heq]
      have hm_eq : m₁ = m₂ := le_antisymm
        (Finset.min'_le B₁ m₂ (hB_eq ▸ B₂.min'_mem hB₂))
        (Finset.min'_le B₂ m₁ (hB_eq.symm ▸ B₁.min'_mem hB₁))
      exact hm_lt.ne hm_eq
    · rw [← hm₁_mem, ← hm₂_mem] at hgt
      obtain ⟨j, hjm₁, hj⟩ := π.exists_lt_apply_eq_of_lt m₁ hgt
      have hjB₂ : j ∈ B₂ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans hm₂_mem⟩
      have hm₂_le : m₂ ≤ j := Finset.min'_le B₂ j hjB₂
      exact (hm_lt.trans_le hm₂_le).not_gt hjm₁
  · intro hc_lt
    rw [← hm₁_mem, ← hm₂_mem] at hc_lt
    obtain ⟨j, hjm₂, hj⟩ := π.exists_lt_apply_eq_of_lt m₂ hc_lt
    have hjB₁ : j ∈ B₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans hm₁_mem⟩
    exact (Finset.min'_le B₁ j hjB₁).trans_lt hjm₂

/-- Canonical equivalence between finite set partitions of `Finset.univ : Finset (Fin n)` and
restricted growth sequences of length `n`. -/
noncomputable def equivRestrictedGrowthSeq (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) ≃ RestrictedGrowthSeq n where
  toFun := toRestrictedGrowthSeq
  invFun := ofRestrictedGrowthSeq
  left_inv P := by
    refine Finpartition.ext ?_
    ext B
    simp only [ofRestrictedGrowthSeq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    constructor
    · rintro ⟨i, hBi⟩
      have hB : B = P.part i := by
        rw [← hBi]
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine (toRGSToFun_eq_iff_part_eq (P := P)).trans ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
        · rw [← h]; exact P.mem_part (Finset.mem_univ j)
        · exact P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ i)) hj
      rw [hB]
      exact P.part_mem.2 (Finset.mem_univ i)
    · intro hB
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
      refine ⟨i, ?_⟩
      have hPi : P.part i = B := P.part_eq_of_mem hB hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (toRGSToFun_eq_iff_part_eq (P := P)).trans ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
      · rw [← hPi, ← h]; exact P.mem_part (Finset.mem_univ j)
      · rw [hPi]; exact P.part_eq_of_mem hB hj
  right_inv π := by
    ext i
    change #{B ∈ (ofRestrictedGrowthSeq π).parts |
      B.min < ((ofRestrictedGrowthSeq π).part i).min} = π i
    have hpart_i : (ofRestrictedGrowthSeq π).part i = Finset.univ.filter fun j ↦ π j = π i := by
      have hmem : (Finset.univ.filter fun j ↦ π j = π i) ∈ (ofRestrictedGrowthSeq π).parts :=
        Finset.mem_image.2 ⟨π i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
      exact (ofRestrictedGrowthSeq π).part_eq_of_mem hmem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    rw [hpart_i]
    have hbij : #{B ∈ (ofRestrictedGrowthSeq π).parts |
        B.min < (Finset.univ.filter fun j ↦ π j = π i).min} =
        #((Finset.univ.image π).filter fun c ↦ c < π i) := by
      symm
      refine Finset.card_bij (fun c _ ↦ Finset.univ.filter fun j ↦ π j = c) ?_ ?_ ?_
      · intro c hc
        obtain ⟨hc_img, hc_lt⟩ := Finset.mem_filter.1 hc
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨c, hc_img, rfl⟩, ?_⟩
        exact (min_ofRestrictedGrowthSeq_lt_iff π hc_img
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2 hc_lt
      · intro c₁ hc₁ c₂ hc₂ heq
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc₁).1
        have hj₁ : j ∈ Finset.univ.filter fun r ↦ π r = c₁ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
        rw [heq] at hj₁
        exact hj.symm.trans (Finset.mem_filter.1 hj₁).2
      · intro B hB
        obtain ⟨hB_parts, hB_min⟩ := Finset.mem_filter.1 hB
        obtain ⟨c, hc_img, rfl⟩ := Finset.mem_image.1 hB_parts
        refine ⟨c, Finset.mem_filter.2 ⟨hc_img, ?_⟩, rfl⟩
        exact (min_ofRestrictedGrowthSeq_lt_iff π hc_img
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 hB_min
    rw [hbij, π.image_eq_range_numBlocks]
    have hflt : ((Finset.range π.numBlocks).filter fun c ↦ c < π i) = Finset.range (π i) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (π.apply_lt_numBlocks i), h⟩⟩
    rw [hflt, Finset.card_range]

/-- Unfolding of `Finpartition.equivRestrictedGrowthSeq` at each index `i`. -/
@[simp]
theorem equivRestrictedGrowthSeq_apply_apply (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) :
    (equivRestrictedGrowthSeq n P) i = #{B ∈ P.parts | B.min < (P.part i).min} := by
  rfl

/-- Unfolding of `(equivRestrictedGrowthSeq n).symm π` block containing `i`. -/
@[simp]
theorem equivRestrictedGrowthSeq_symm_part (π : RestrictedGrowthSeq n) (i : Fin n) :
    ((equivRestrictedGrowthSeq n).symm π).part i = Finset.univ.filter fun j ↦ π j = π i := by
  have hmem : (Finset.univ.filter fun j ↦ π j = π i) ∈
      ((equivRestrictedGrowthSeq n).symm π).parts :=
    Finset.mem_image.2 ⟨π i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
  exact ((equivRestrictedGrowthSeq n).symm π).part_eq_of_mem hmem
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

/-- The equivalence `equivRestrictedGrowthSeq` preserves the number of blocks. -/
@[simp]
theorem numBlocks_equivRestrictedGrowthSeq (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (equivRestrictedGrowthSeq n P).numBlocks = #P.parts := by
  obtain ⟨π, rfl⟩ := (equivRestrictedGrowthSeq n).symm.surjective P
  rw [Equiv.apply_symm_apply, RestrictedGrowthSeq.numBlocks_def]
  symm
  refine Finset.card_image_of_injOn ?_
  intro c₁ hc₁ c₂ hc₂ heq
  dsimp only at heq
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc₁
  have hj₁ : j ∈ Finset.univ.filter fun r ↦ π r = c₁ :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  rw [heq] at hj₁
  exact hj.symm.trans (Finset.mem_filter.1 hj₁).2

/-- The inverse equivalence `(equivRestrictedGrowthSeq n).symm` also preserves block counts. -/
@[simp]
theorem card_parts_equivRestrictedGrowthSeq_symm (π : RestrictedGrowthSeq n) :
    #((equivRestrictedGrowthSeq n).symm π).parts = π.numBlocks := by
  have h := numBlocks_equivRestrictedGrowthSeq ((equivRestrictedGrowthSeq n).symm π)
  simpa using h.symm

end Equiv
end Finpartition

namespace Combinatorics
namespace RestrictedGrowthSeq

/-- The number of restricted growth sequences of length `n` equals the `n`-th Bell number
`n.bell`. -/
theorem card_eq_bell (n : ℕ) : Fintype.card (RestrictedGrowthSeq n) = n.bell := by
  rw [← Fintype.card_congr (Finpartition.equivRestrictedGrowthSeq n)]
  simpa using Finpartition.card_finpartition (Finset.univ : Finset (Fin n))

/-- The number of restricted growth sequences of length `n` with `k` blocks equals the Stirling
number of the second kind `n.stirlingSecond k`. -/
theorem card_filter_numBlocks_eq_stirlingSecond (n k : ℕ) :
    #{π : RestrictedGrowthSeq n | π.numBlocks = k} = n.stirlingSecond k := by
  have hbij : #{π : RestrictedGrowthSeq n | π.numBlocks = k} =
      #{P : Finpartition (Finset.univ : Finset (Fin n)) | #P.parts = k} := by
    symm
    refine Finset.card_bij (fun P _ ↦ Finpartition.equivRestrictedGrowthSeq n P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      rw [Finpartition.numBlocks_equivRestrictedGrowthSeq, hP]
    · intro P₁ _ P₂ _ h
      exact (Finpartition.equivRestrictedGrowthSeq n).injective h
    · intro π hπ
      refine ⟨(Finpartition.equivRestrictedGrowthSeq n).symm π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        rw [Finpartition.card_parts_equivRestrictedGrowthSeq_symm, hπ]
      · exact (Finpartition.equivRestrictedGrowthSeq n).apply_symm_apply π
  rw [hbij]
  simpa using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k

end RestrictedGrowthSeq
end Combinatorics

/-! ### Dobiński's Formula and Shifted Bell Series -/

namespace Real

private lemma hasSum_descFactorial_div_factorial_one (j : ℕ) :
    HasSum (fun m : ℕ ↦ (m.descFactorial j : ℝ) / (m ! : ℝ)) (Real.exp 1) := by
  have hexp : HasSum (fun k : ℕ ↦ (1 : ℝ) ^ k / (k ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  refine (hasSum_nat_add_iff' j).mp ?_
  have hzero : ∑ m ∈ Finset.range j, (m.descFactorial j : ℝ) / (m ! : ℝ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hm), Nat.cast_zero, zero_div]
  rw [hzero, sub_zero]
  refine hexp.congr_fun fun k ↦ ?_
  have hmul : k ! * (k + j).descFactorial j = (k + j)! := by
    simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left j k)
  have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hkj0 : ((k + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + j))
  have hmulR : ((k + j).descFactorial j : ℝ) * (k ! : ℝ) = ((k + j)! : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using hmul)
  rw [one_pow, one_div]
  field_simp [hk0, hkj0]
  exact hmulR

/-- Dobiński's series identity: $\sum_{m=0}^{\infty} \frac{m^n}{m!} = e \, B_n$ for every
`n : ℕ`. -/
theorem hasSum_pow_div_factorial_bell (n : ℕ) :
    HasSum (fun m : ℕ ↦ (m : ℝ) ^ n / (m ! : ℝ)) (Real.exp 1 * (n.bell : ℝ)) := by
  have hsum : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℝ) * ((m.descFactorial j : ℝ) / (m ! : ℝ)))
      (∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * Real.exp 1) :=
    hasSum_sum fun j _ ↦
      (hasSum_descFactorial_div_factorial_one j).mul_left (n.stirlingSecond j : ℝ)
  have hrhs : ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * Real.exp 1 =
      Real.exp 1 * (n.bell : ℝ) := by
    rw [← Finset.sum_mul, Nat.bell_eq_sum_stirlingSecond]
    push_cast
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hpow := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m n)
  push_cast at hpow
  rw [hpow, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shifted Dobiński identity: for all `n t : ℕ`,
$\sum_{m=0}^{\infty} \frac{(m + t)^n}{m!} =
e \sum_{\ell=0}^n \binom{n}{\ell} t^{n - \ell} B_\ell$. -/
theorem hasSum_shifted_pow_div_factorial_bell (n t : ℕ) :
    HasSum (fun m : ℕ ↦ ((m + t : ℕ) : ℝ) ^ n / (m ! : ℝ))
      (Real.exp 1 * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (t : ℝ) ^ (n - l) * (l.bell : ℝ)) := by
  have hsum : HasSum (fun m : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℝ) * (t : ℝ) ^ (n - l)) * ((m : ℝ) ^ l / (m ! : ℝ)))
      (∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℝ) * (t : ℝ) ^ (n - l)) * (Real.exp 1 * (l.bell : ℝ))) :=
    hasSum_sum fun l _ ↦ (hasSum_pow_div_factorial_bell l).mul_left _
  have hrhs : ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℝ) * (t : ℝ) ^ (n - l)) * (Real.exp 1 * (l.bell : ℝ)) =
      Real.exp 1 * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (t : ℝ) ^ (n - l) * (l.bell : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hbin : ((m + t : ℕ) : ℝ) ^ n =
      ∑ l ∈ Finset.range (n + 1), (m : ℝ) ^ l * (t : ℝ) ^ (n - l) * (n.choose l : ℝ) := by
    push_cast
    exact add_pow (m : ℝ) (t : ℝ) n
  rw [hbin, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tail-indexed shifted Dobiński identity:
$\sum_{m=t}^{\infty} \frac{m^n}{(m - t)!} =
e \sum_{\ell=0}^n \binom{n}{\ell} t^{n - \ell} B_\ell$. -/
theorem hasSum_sub_factorial_pow_bell (n t : ℕ) :
    HasSum (fun m : ℕ ↦ if m < t then (0 : ℝ) else (m : ℝ) ^ n / ((m - t).factorial : ℝ))
      (Real.exp 1 * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (t : ℝ) ^ (n - l) * (l.bell : ℝ)) := by
  refine (hasSum_nat_add_iff' t).1 ?_
  have hzero : ∑ m ∈ Finset.range t,
      (if m < t then (0 : ℝ) else (m : ℝ) ^ n / ((m - t).factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [Finset.mem_range.1 hm]
  rw [hzero, sub_zero]
  refine (hasSum_shifted_pow_div_factorial_bell n t).congr_fun fun m ↦ ?_
  have hnot : ¬ m + t < t := by omega
  simp [hnot]

end Real

namespace Nat

/-- Dobiński's formula for the `n`-th Bell number:
$B_n = e^{-1} \sum_{m=0}^{\infty} \frac{m^n}{m!}$. -/
theorem bell_eq_exp_neg_one_mul_tsum (n : ℕ) :
    (n.bell : ℝ) = Real.exp (-1) * ∑' m : ℕ, (m : ℝ) ^ n / (m ! : ℝ) := by
  rw [(Real.hasSum_pow_div_factorial_bell n).tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

end Nat

namespace Combinatorics

/-- Non-vacuity and separation witness for restricted growth sequences, set partitions, and
Dobiński's formula at `n = 3`. -/
theorem exists_restrictedGrowth_witness :
    Nontrivial (RestrictedGrowthSeq 3) ∧
      Fintype.card (RestrictedGrowthSeq 3) = 5 ∧
      #{π : RestrictedGrowthSeq 3 | π.numBlocks = 2} = 3 ∧
      (∃ π₁ π₂ : RestrictedGrowthSeq 3,
        π₁.numBlocks = 2 ∧ π₂.numBlocks = 3 ∧
          (∀ i : Fin 3, π₂.IsRecord i) ∧ ¬ π₁.IsRecord ⟨1, by omega⟩) ∧
      (2 : ℝ) ≤ (Nat.bell 2 : ℝ) ∧
      (Nat.bell 3 : ℝ) = Real.exp (-1) * ∑' m : ℕ, (m : ℝ) ^ 3 / (m ! : ℝ) := by
  let f₁ : Fin 3 → ℕ := ![0, 0, 1]
  let f₂ : Fin 3 → ℕ := ![0, 1, 2]
  have hf₁ : IsRestrictedGrowth f₁ := by decide
  have hf₂ : IsRestrictedGrowth f₂ := by decide
  let π₁ : RestrictedGrowthSeq 3 := ⟨f₁, hf₁⟩
  let π₂ : RestrictedGrowthSeq 3 := ⟨f₂, hf₂⟩
  have hne : π₁ ≠ π₂ := fun h ↦ by
    have := congrArg (fun π : RestrictedGrowthSeq 3 ↦ π ⟨1, by omega⟩) h
    simp [π₁, π₂, f₁, f₂] at this
  have hcard : Fintype.card (RestrictedGrowthSeq 3) = 5 := by
    rw [RestrictedGrowthSeq.card_eq_bell, Nat.bell_eq_sum_stirlingSecond]
    decide
  have hstirling : #{π : RestrictedGrowthSeq 3 | π.numBlocks = 2} = 3 := by
    rw [RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond]
    decide
  have hb₁ : π₁.numBlocks = 2 := by
    have hgt : 1 < π₁.numBlocks := by
      simpa [π₁, f₁] using π₁.apply_lt_numBlocks ⟨2, by omega⟩
    have hsub : Finset.univ.image π₁ ⊆ {0, 1} := by
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      fin_cases i <;> simp [π₁, f₁]
    have hle : π₁.numBlocks ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    omega
  have hb₂ : π₂.numBlocks = 3 := by
    have hgt : 2 < π₂.numBlocks := by
      simpa [π₂, f₂] using π₂.apply_lt_numBlocks ⟨2, by omega⟩
    have hle := π₂.numBlocks_le
    omega
  have hrec₂ : ∀ i : Fin 3, π₂.IsRecord i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [π₂, f₂]
  have hnotrec₁ : ¬ π₁.IsRecord ⟨1, by omega⟩ := fun h ↦ by
    have hlt : (⟨0, by omega⟩ : Fin 3) < ⟨1, by omega⟩ := by simp
    have := h ⟨0, by omega⟩ hlt
    simp [π₁, f₁] at this
  exact ⟨⟨⟨π₁, π₂, hne⟩⟩, hcard, hstirling, ⟨π₁, π₂, hb₁, hb₂, hrec₂, hnotrec₁⟩,
    by simp [Nat.bell_two], Nat.bell_eq_exp_neg_one_mul_tsum 3⟩

end Combinatorics

