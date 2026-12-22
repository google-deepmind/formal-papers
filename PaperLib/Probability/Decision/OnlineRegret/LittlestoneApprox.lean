module

public import PaperLib.Probability.Decision.OnlineRegret.WeightedLittlestone
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Numerical Littlestone Dimension and Dense Constant-Value Approximations

This module develops the numerical `littlestoneDim` API on top of `Littlestone` and
`WeightedLittlestone` and proves the binary and $\alpha$-weighted dense constant-value
approximation theorems of Goh and Hatami.

## Main declarations

- `ProbabilityTheory.two_pow_le_ncard_of_shatteredBy`,
  `ProbabilityTheory.two_pow_le_card_of_shatteredBy`, `ProbabilityTheory.littlestoneDim`,
  `ProbabilityTheory.littlestoneDim_def`,
  `ProbabilityTheory.bddAbove_hasLittlestoneDimGe_of_finite`,
  `ProbabilityTheory.le_littlestoneDim_iff`, `ProbabilityTheory.littlestoneDim_le_iff`,
  `ProbabilityTheory.littlestoneDim_mono_set`, `ProbabilityTheory.two_pow_littlestoneDim_le_ncard`,
  `ProbabilityTheory.hasLittlestoneDimGe_of_le_littlestoneDim`: numerical binary Littlestone
  dimension, exponential cardinality lower bounds, and boundedness/monotonicity API.
- `ProbabilityTheory.exists_dense_subset_const_approx_of_littlestoneDim_le`: dense constant-value
  approximation for finite families of binary functions with bounded Littlestone dimension.
- `ProbabilityTheory.exists_dense_subset_approx_of_weightedLittlestoneDim_le`: dense constant-value
  approximation for finite families of bounded real-valued functions with bounded $\alpha$-weighted
  Littlestone dimension.
- `ProbabilityTheory.exists_nontrivial_littlestoneDim`,
  `ProbabilityTheory.exists_nontrivial_littlestoneDim_eq_zero`,
  `ProbabilityTheory.exists_nontrivial_dense_subset_approx`,
  `ProbabilityTheory.exists_nontrivial_not_dense_subset_const_approx`: nontrivial positive and
  negative witnesses on `Bool` for `littlestoneDim` and dense approximations.

## Source correspondence

- Section Definition:
  `ProbabilityTheory.littlestoneDim`, `ProbabilityTheory.littlestoneDim_def`.
- Theorem:
  `ProbabilityTheory.two_pow_le_ncard_of_shatteredBy`,
  `ProbabilityTheory.two_pow_le_card_of_shatteredBy`,
  `ProbabilityTheory.bddAbove_hasLittlestoneDimGe_of_finite`,
  `ProbabilityTheory.le_littlestoneDim_iff`, `ProbabilityTheory.littlestoneDim_le_iff`,
  `ProbabilityTheory.littlestoneDim_mono_set`, `ProbabilityTheory.two_pow_littlestoneDim_le_ncard`,
  `ProbabilityTheory.hasLittlestoneDimGe_of_le_littlestoneDim`.
- Proposition:
  `ProbabilityTheory.exists_dense_subset_const_approx_of_littlestoneDim_le`.
- Proposition:
  `ProbabilityTheory.exists_dense_subset_approx_of_weightedLittlestoneDim_le`.
- Example:
  `ProbabilityTheory.exists_nontrivial_littlestoneDim`,
  `ProbabilityTheory.exists_nontrivial_littlestoneDim_eq_zero`,
  `ProbabilityTheory.exists_nontrivial_dense_subset_approx`,
  `ProbabilityTheory.exists_nontrivial_not_dense_subset_const_approx`.

## References

* Marcel K. Goh, Hamed Hatami, *Block complexity and idempotent Schur multipliers*,
  arXiv:2506.21752 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Numerical Littlestone Dimension API -/

section LittlestoneDim

/-- **Exponential cardinality lower bound for binary shattering**: if a finite concept class
$H \subseteq \mathrm{Bool}^X$ shatters a mistake tree of depth $d$, then $2^d \le |H|$. -/
theorem two_pow_le_ncard_of_shatteredBy {X : Type*} {d : ℕ}
    {T : MistakeTree X d} {H : Set (X → Bool)}
    (hT : T.ShatteredBy H) (hH : H.Finite) : 2 ^ d ≤ H.ncard := by
  have hWT : T.toWeightedMistakeTree.AlphaShatteredBy 2
      ((fun h x ↦ if h x then (1 : ℝ) else -1) '' H) :=
    (T.toWeightedMistakeTree_alphaShatteredBy_iff H).mpr hT
  have hcard := two_pow_le_ncard_of_alphaShatteredBy hWT (by norm_num) (hH.image _)
  exact hcard.trans (Set.ncard_image_le hH)

/-- **Indexed cardinality lower bound for binary shattering**: if the range of
$f : Y \to X \to \mathrm{Bool}$ with finite index type $Y$ shatters depth $d$, then
$2^d \le |Y|$. -/
theorem two_pow_le_card_of_shatteredBy {X Y : Type*} [Fintype Y] {d : ℕ}
    (f : Y → X → Bool) (h : HasLittlestoneDimGe (Set.range f) d) :
    2 ^ d ≤ Fintype.card Y := by
  rw [hasLittlestoneDimGe_def] at h
  obtain ⟨T, hT⟩ := h
  have hncard := two_pow_le_ncard_of_shatteredBy hT (Set.finite_range f)
  have hle : (Set.range f).ncard ≤ Fintype.card Y := by
    rw [← Set.image_univ]
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_image_le (f := f) (s := Set.univ)
  exact hncard.trans hle

/-- The numerical Littlestone dimension of a binary concept class $H \subseteq \mathrm{Bool}^X$,
defined as the supremum of all depths $d \in \mathbb{N}$ of shattered mistake trees (taking the
junk value $0$ in $\mathbb{N}$ when $H = \emptyset$ or unbounded). -/
noncomputable def littlestoneDim {X : Type*} (H : Set (X → Bool)) : ℕ :=
  sSup { d : ℕ | HasLittlestoneDimGe H d }

/-- Definitional equality for `ProbabilityTheory.littlestoneDim`. -/
lemma littlestoneDim_def {X : Type*} (H : Set (X → Bool)) :
    littlestoneDim H = sSup { d : ℕ | HasLittlestoneDimGe H d } := by rfl

/-- For a finite binary concept class $H$, the set of shatterable depths is bounded above by
`H.ncard`. -/
lemma bddAbove_hasLittlestoneDimGe_of_finite {X : Type*} {H : Set (X → Bool)}
    (hH : H.Finite) : BddAbove { d : ℕ | HasLittlestoneDimGe H d } := by
  refine ⟨H.ncard, fun d hd ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hasLittlestoneDimGe_def] at hd
  obtain ⟨T, hT⟩ := hd
  exact (Nat.lt_two_pow_self.le).trans (two_pow_le_ncard_of_shatteredBy hT hH)

/-- When $H$ is nonempty and its shatterable depths are bounded above, $d \le \mathrm{Ldim}(H)$
holds if and only if $H$ shatters depth $d$. -/
lemma le_littlestoneDim_iff {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hne : H.Nonempty) (hbdd : BddAbove { k : ℕ | HasLittlestoneDimGe H k }) :
    d ≤ littlestoneDim H ↔ HasLittlestoneDimGe H d := by
  have hS_ne : { k : ℕ | HasLittlestoneDimGe H k }.Nonempty :=
    ⟨0, hasLittlestoneDimGe_zero_iff.mpr hne⟩
  rw [littlestoneDim_def]
  exact ⟨fun hd ↦ (Nat.sSup_mem hS_ne hbdd).anti_depth hd, fun hd ↦ le_csSup hbdd hd⟩

/-- When the shatterable depths of $H$ are bounded above, $\mathrm{Ldim}(H) \le d$ holds if and
only if $H$ does not shatter depth $d + 1$. -/
lemma littlestoneDim_le_iff {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hbdd : BddAbove { k : ℕ | HasLittlestoneDimGe H k }) :
    littlestoneDim H ≤ d ↔ ¬ HasLittlestoneDimGe H (d + 1) := by
  by_cases hne : H.Nonempty
  · rw [← Nat.lt_succ_iff, ← not_le, le_littlestoneDim_iff hne hbdd]
  · have hemp : { k : ℕ | HasLittlestoneDimGe H k } = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk; exact hne (hasLittlestoneDimGe_zero_iff.mp (hk.anti_depth (Nat.zero_le k)))
    rw [littlestoneDim_def, hemp, sSup_empty]
    exact ⟨fun _ h ↦ hne (hasLittlestoneDimGe_zero_iff.mp (h.anti_depth (Nat.zero_le _))),
      fun _ ↦ Nat.zero_le d⟩

/-- `ProbabilityTheory.littlestoneDim` is monotone with respect to class inclusion when the
larger class has bounded shatterable depths. -/
lemma littlestoneDim_mono_set {X : Type*} {H₁ H₂ : Set (X → Bool)}
    (hsub : H₁ ⊆ H₂) (hbdd : BddAbove { d : ℕ | HasLittlestoneDimGe H₂ d }) :
    littlestoneDim H₁ ≤ littlestoneDim H₂ := by
  by_cases hne : H₁.Nonempty
  · rw [littlestoneDim_def, littlestoneDim_def]
    exact csSup_le_csSup hbdd ⟨0, hasLittlestoneDimGe_zero_iff.mpr hne⟩
      fun _ hd ↦ hd.mono_set hsub
  · have hemp : { d : ℕ | HasLittlestoneDimGe H₁ d } = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hd; exact hne (hasLittlestoneDimGe_zero_iff.mp (hd.anti_depth (Nat.zero_le d)))
    rw [littlestoneDim_def, hemp, sSup_empty]
    exact Nat.zero_le _

/-- Exponential upper bound $2^{\mathrm{Ldim}(H)} \le |H|$ for a nonempty finite concept
class. -/
theorem two_pow_littlestoneDim_le_ncard {X : Type*} {H : Set (X → Bool)}
    (hne : H.Nonempty) (hH : H.Finite) : 2 ^ littlestoneDim H ≤ H.ncard := by
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite hH
  have hge := (le_littlestoneDim_iff hne hbdd).mp le_rfl
  rw [hasLittlestoneDimGe_def] at hge
  obtain ⟨T, hT⟩ := hge
  exact two_pow_le_ncard_of_shatteredBy hT hH

/-- Any depth $d \le \mathrm{Ldim}(H)$ for a nonempty class with bounded shatterable depths is
witnessed by a shattered mistake tree. -/
lemma hasLittlestoneDimGe_of_le_littlestoneDim {X : Type*} {H : Set (X → Bool)}
    (hne : H.Nonempty) (hbdd : BddAbove { k : ℕ | HasLittlestoneDimGe H k }) {d : ℕ}
    (hd : d ≤ littlestoneDim H) : HasLittlestoneDimGe H d :=
  (le_littlestoneDim_iff hne hbdd).mp hd

end LittlestoneDim

/-! ### Dense Constant-Value Approximation for Binary Littlestone Classes -/

section BinaryApprox

private lemma image_filter_bool_eq {X Y : Type*} (f : Y → X → Bool) (S₀ : Finset Y)
    (x : X) (b : Bool) :
    {h ∈ f '' (S₀ : Set Y) | h x = b} = f '' ((S₀.filter fun y ↦ f y x = b) : Set Y) := by
  ext h
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun ⟨⟨y, hy, hyh⟩, hxb⟩ ↦ ⟨y, ⟨hy, by rw [hyh, hxb]⟩, hyh⟩,
    fun ⟨y, ⟨hy, hyb⟩, hyh⟩ ↦ ⟨⟨y, hy, hyh⟩, by rw [← hyh, hyb]⟩⟩

private lemma exists_dense_subset_const_approx_aux {X Y : Type*} (f : Y → X → Bool)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∀ (d : ℕ) (S₀ : Finset Y), S₀.Nonempty →
      ¬ HasLittlestoneDimGe (f '' (S₀ : Set Y)) (d + 1) →
      ∃ (σ : X → Bool) (S : Finset Y), S.Nonempty ∧
        ε ^ d * (S₀.card : ℝ) ≤ (S.card : ℝ) ∧
        ∀ x : X, ((S.filter fun y ↦ f y x ≠ σ x).card : ℝ) ≤ ε * (S.card : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro S₀ hS₀_ne hnot
    obtain ⟨y₀, hy₀⟩ := hS₀_ne
    refine ⟨f y₀, S₀, ⟨y₀, hy₀⟩, by simp, fun x ↦ ?_⟩
    have hempty : S₀.filter (fun y ↦ f y x ≠ f y₀ x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy
      by_contra hne
      have h0 : ({h ∈ f '' (S₀ : Set Y) | h x = false}).Nonempty := by
        cases h0b : f y₀ x
        · exact ⟨f y₀, ⟨y₀, hy₀, rfl⟩, h0b⟩
        · have hyb : f y x = false := by cases hy' : f y x <;> simp_all
          exact ⟨f y, ⟨y, hy, rfl⟩, hyb⟩
      have h1 : ({h ∈ f '' (S₀ : Set Y) | h x = true}).Nonempty := by
        cases h0b : f y₀ x
        · have hyb : f y x = true := by cases hy' : f y x <;> simp_all
          exact ⟨f y, ⟨y, hy, rfl⟩, hyb⟩
        · exact ⟨f y₀, ⟨y₀, hy₀, rfl⟩, h0b⟩
      exact hnot (hasLittlestoneDimGe_succ_iff.mpr
        ⟨x, hasLittlestoneDimGe_zero_iff.mpr h0, hasLittlestoneDimGe_zero_iff.mpr h1⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ d ih =>
    intro S₀ hS₀_ne hnot
    let σ : X → Bool := fun x ↦
      decide ((S₀.filter fun y ↦ f y x = false).card ≤ (S₀.filter fun y ↦ f y x = true).card)
    by_cases hgood : ∀ x : X, ((S₀.filter fun y ↦ f y x ≠ σ x).card : ℝ) ≤ ε * (S₀.card : ℝ)
    · have hpow : ε ^ (d + 1) ≤ 1 := pow_le_one₀ hε0.le (hεhalf.trans (by norm_num))
      refine ⟨σ, S₀, hS₀_ne, ?_, hgood⟩
      calc
        ε ^ (d + 1) * (S₀.card : ℝ) ≤ 1 * (S₀.card : ℝ) := by gcongr
        _ = (S₀.card : ℝ) := one_mul _
    · push Not at hgood
      obtain ⟨x, hx⟩ := hgood
      let S_F := S₀.filter fun y ↦ f y x = false
      let S_T := S₀.filter fun y ↦ f y x = true
      have hpart : S_F.card + S_T.card = S₀.card := by
        have hunion : S_F ∪ S_T = S₀ := by
          ext y; simp only [S_F, S_T, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
          · intro hy; cases hyx : f y x <;> [exact Or.inl ⟨hy, rfl⟩; exact Or.inr ⟨hy, rfl⟩]
        have hdisj : Disjoint S_F S_T := Finset.disjoint_left.mpr fun y hyF hyT ↦ by
          have h1 := (Finset.mem_filter.mp hyF).2
          have h2 := (Finset.mem_filter.mp hyT).2
          rw [h1] at h2; cases h2
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hS₀_nonneg : (0 : ℝ) ≤ (S₀.card : ℝ) := Nat.cast_nonneg _
      have hmaj : ε * (S₀.card : ℝ) ≤ (S_F.card : ℝ) ∧ ε * (S₀.card : ℝ) ≤ (S_T.card : ℝ) := by
        cases hσ : σ x
        · have hnotle : ¬ S_F.card ≤ S_T.card := fun h ↦ by
            have : σ x = true := by simp [σ, S_F, S_T, h]
            rw [hσ] at this; cases this
          have hlt : S_T.card < S_F.card := lt_of_not_ge hnotle
          have hmin : S_T = S₀.filter fun y ↦ f y x ≠ σ x := by
            ext y; simp [S_T, hσ]
          have hmin_gt : ε * (S₀.card : ℝ) < (S_T.card : ℝ) := by simpa [hmin] using hx
          have hmaj_ge : (S₀.card : ℝ) ≤ 2 * (S_F.card : ℝ) := by
            exact_mod_cast (by omega : S₀.card ≤ 2 * S_F.card)
          have hF_ge : ε * (S₀.card : ℝ) ≤ (S_F.card : ℝ) := by nlinarith
          exact ⟨hF_ge, hmin_gt.le⟩
        · have hle : S_F.card ≤ S_T.card := by
            by_contra h
            have : σ x = false := by simp [σ, S_F, S_T, h]
            rw [hσ] at this; cases this
          have hmin : S_F = S₀.filter fun y ↦ f y x ≠ σ x := by
            ext y; simp [S_F, hσ]
          have hmin_gt : ε * (S₀.card : ℝ) < (S_F.card : ℝ) := by simpa [hmin] using hx
          have hmaj_ge : (S₀.card : ℝ) ≤ 2 * (S_T.card : ℝ) := by
            exact_mod_cast (by omega : S₀.card ≤ 2 * S_T.card)
          have hT_ge : ε * (S₀.card : ℝ) ≤ (S_T.card : ℝ) := by nlinarith
          exact ⟨hmin_gt.le, hT_ge⟩
      have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀_ne.card_pos
      have hSF_ne : S_F.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (S_F.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hS₀_pos) hmaj.1
        exact_mod_cast hpos)
      have hST_ne : S_T.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (S_T.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hS₀_pos) hmaj.2
        exact_mod_cast hpos)
      have hnot_both : ¬ (HasLittlestoneDimGe (f '' (S_F : Set Y)) (d + 1) ∧
          HasLittlestoneDimGe (f '' (S_T : Set Y)) (d + 1)) := by
        rintro ⟨hL, hR⟩
        rw [← image_filter_bool_eq f S₀ x false] at hL
        rw [← image_filter_bool_eq f S₀ x true] at hR
        exact hnot (hasLittlestoneDimGe_succ_iff.mpr ⟨x, hL, hR⟩)
      rw [not_and_or] at hnot_both
      rcases hnot_both with hnot_F | hnot_T
      · obtain ⟨σ', S, hSne, hScard, hSerr⟩ := ih S_F hSF_ne hnot_F
        refine ⟨σ', S, hSne, ?_, hSerr⟩
        calc
          ε ^ (d + 1) * (S₀.card : ℝ) = ε ^ d * (ε * (S₀.card : ℝ)) := by ring
          _ ≤ ε ^ d * (S_F.card : ℝ) := by gcongr; exact hmaj.1
          _ ≤ (S.card : ℝ) := hScard
      · obtain ⟨σ', S, hSne, hScard, hSerr⟩ := ih S_T hST_ne hnot_T
        refine ⟨σ', S, hSne, ?_, hSerr⟩
        calc
          ε ^ (d + 1) * (S₀.card : ℝ) = ε ^ d * (ε * (S₀.card : ℝ)) := by ring
          _ ≤ ε ^ d * (S_T.card : ℝ) := by gcongr; exact hmaj.2
          _ ≤ (S.card : ℝ) := hScard

/-- **Dense constant-value approximation for bounded binary Littlestone dimension**: given a
finite nonempty family $f : Y \to X \to \mathrm{Bool}$ with $\mathrm{Ldim}(\mathrm{range}\,f)
\le d$ and $0 < \varepsilon \le 1/2$, there exist $\sigma : X \to \mathrm{Bool}$ and a nonempty
subset $S \subseteq Y$ of size $|S| \ge \varepsilon^d |Y|$ such that at every $x \in X$ at most
an $\varepsilon$-fraction of $y \in S$ satisfy $f(y)(x) \neq \sigma(x)$. -/
theorem exists_dense_subset_const_approx_of_littlestoneDim_le {X Y : Type*}
    [Fintype Y] [Nonempty Y] (f : Y → X → Bool) {d : ℕ}
    (hd : littlestoneDim (Set.range f) ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ (σ : X → Bool) (S : Finset Y), S.Nonempty ∧
      ε ^ d * (Fintype.card Y : ℝ) ≤ (S.card : ℝ) ∧
      ∀ x : X, ((S.filter fun y ↦ f y x ≠ σ x).card : ℝ) ≤ ε * (S.card : ℝ) := by
  have hnot : ¬ HasLittlestoneDimGe (f '' ((Finset.univ : Finset Y) : Set Y)) (d + 1) := by
    rw [Finset.coe_univ, Set.image_univ]
    exact (littlestoneDim_le_iff (bddAbove_hasLittlestoneDimGe_of_finite
      (Set.finite_range f))).mp hd
  simpa using exists_dense_subset_const_approx_aux f hε0 hεhalf d Finset.univ
    Finset.univ_nonempty hnot

end BinaryApprox

/-! ### Dense Constant-Value Approximation for Weighted Littlestone Classes -/

section WeightedApprox

private def inBin (N : ℕ) (M α : ℝ) (j : Fin N) (t : ℝ) : Prop :=
  if j.val + 1 < N then t ∈ Set.Ico (-M + (j : ℝ) * α) (-M + ((j : ℝ) + 1) * α)
  else t ∈ Set.Icc (-M + (j : ℝ) * α) (-M + ((j : ℝ) + 1) * α)

private noncomputable instance instDecidableInBin (N : ℕ) (M α : ℝ) (j : Fin N) (t : ℝ) :
    Decidable (inBin N M α j t) := by
  unfold inBin
  infer_instance

private lemma inBin_bounds {N : ℕ} {M α : ℝ} {j : Fin N} {t : ℝ}
    (ht : inBin N M α j t) : -M + (j : ℝ) * α ≤ t ∧ t ≤ -M + ((j : ℝ) + 1) * α := by
  unfold inBin at ht
  split_ifs at ht
  · exact ⟨ht.1, ht.2.le⟩
  · exact ht

private lemma exists_inBin_of_mem_Icc {N : ℕ} {M α : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hcov : 2 * M ≤ (N : ℝ) * α) {t : ℝ} (ht : t ∈ Set.Icc (-M) M) :
    ∃ j : Fin N, inBin N M α j t := by
  have h0 : 0 ≤ (t + M) / α := div_nonneg (by linarith [ht.1]) hα.le
  have htop : (t + M) / α ≤ (N : ℝ) := by
    rw [div_le_iff₀ hα]
    linarith [ht.2, hcov]
  let k : ℕ := Nat.floor ((t + M) / α)
  have hk_le_real : (k : ℝ) ≤ (t + M) / α := Nat.floor_le h0
  have hk_le : k ≤ N := by exact_mod_cast hk_le_real.trans htop
  by_cases hk_lt : k < N
  · refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hlt_real : (t + M) / α < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : -M + (k : ℝ) * α ≤ t := by
      have := (le_div_iff₀ hα).mp hk_le_real
      linarith
    have hhigh : t < -M + ((k : ℝ) + 1) * α := by
      have := (div_lt_iff₀ hα).mp hlt_real
      linarith
    unfold inBin
    split_ifs
    · exact ⟨hlow, hhigh⟩
    · exact ⟨hlow, hhigh.le⟩
  · have hk_eq : k = N := by omega
    have hEq : (t + M) / α = (N : ℝ) := le_antisymm htop (by simpa [hk_eq] using hk_le_real)
    have ht_eq : t = -M + (N : ℝ) * α := by
      have := (div_eq_iff hα.ne').mp hEq
      linarith
    have hN1 : N - 1 < N := Nat.sub_lt hN Nat.one_pos
    refine ⟨⟨N - 1, hN1⟩, ?_⟩
    have hnot : ¬ (N - 1 + 1 < N) := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
      ring
    simp only [inBin, hnot, ↓reduceIte]
    constructor
    · rw [ht_eq]
      have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      nlinarith [hα.le]
    · rw [ht_eq, hcast]

private lemma abs_sub_binCenter_lt_two_mul {N : ℕ} {M α : ℝ} (hα : 0 < α)
    {j k : Fin N} {t : ℝ} (htM : t ≤ M) (ht : inBin N M α j t)
    (hjk : |(j : ℤ) - (k : ℤ)| ≤ 1) :
    |t - min M (-M + ((k : ℝ) + 1 / 2) * α)| < 2 * α := by
  obtain ⟨ht_lo, ht_hi⟩ := inBin_bounds ht
  have h1 : -(1 : ℤ) ≤ (j : ℤ) - (k : ℤ) ∧ (j : ℤ) - (k : ℤ) ≤ 1 := abs_le.mp hjk
  have hjk_r : ((k : ℝ) - 1 ≤ (j : ℝ)) ∧ ((j : ℝ) ≤ (k : ℝ) + 1) := by
    refine ⟨?_, ?_⟩
    · exact_mod_cast (by omega : (k : ℤ) - 1 ≤ (j : ℤ))
    · exact_mod_cast (by omega : (j : ℤ) ≤ (k : ℤ) + 1)
  have hlo : -M + ((k : ℝ) - 1) * α ≤ t := by nlinarith [hjk_r.1, hα.le]
  have hhi : t ≤ -M + ((k : ℝ) + 2) * α := by nlinarith [hjk_r.2, hα.le]
  rcases min_cases M (-M + ((k : ℝ) + 1 / 2) * α) with ⟨hmin, hle⟩ | ⟨hmin, hlt⟩
  · rw [hmin, abs_lt]
    constructor <;> linarith
  · rw [hmin, abs_lt]
    constructor <;> linarith

private lemma exists_dense_subset_approx_zero {X Y : Type*} (f : Y → X → ℝ)
    {α ε M : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hbound : ∀ x y, |f y x| ≤ M)
    (S₀ : Finset Y) (hS₀_ne : S₀.Nonempty)
    (hnot : ¬ HasWeightedLittlestoneDimGe (f '' (S₀ : Set Y)) α 1) :
    ∃ (S : Finset Y) (g : X → ℝ), S.Nonempty ∧
      (S₀.card : ℝ) * (ε / (Nat.ceil (2 * M / α) : ℝ)) ^ 0 ≤ (S.card : ℝ) ∧
      (∀ x, g x ∈ Set.Icc (-M) M) ∧
      ∀ x, ((S.filter fun y ↦ 2 * α ≤ |f y x - g x|).card : ℝ) ≤ ε * (S.card : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hS₀_ne
  refine ⟨S₀, fun x ↦ f y₀ x, ⟨y₀, hy₀⟩, by simp,
    fun x ↦ abs_le.mp (hbound x y₀), fun x ↦ ?_⟩
  have hempty : S₀.filter (fun y ↦ 2 * α ≤ |f y x - f y₀ x|) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y hy
    rw [not_le]
    by_contra! hge
    have hα_le : α ≤ |f y x - f y₀ x| := by linarith
    let w : ℝ := (f y x + f y₀ x) / 2
    have hw : (w + α / 2 ≤ f y x ∧ f y₀ x ≤ w - α / 2) ∨
        (w + α / 2 ≤ f y₀ x ∧ f y x ≤ w - α / 2) := by
      rcases le_total (f y₀ x) (f y x) with hle | hle
      · left
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hα_le
        constructor <;> dsimp only [w] <;> linarith
      · right
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hα_le
        constructor <;> dsimp only [w] <;> linarith
    have h1 : HasWeightedLittlestoneDimGe {h ∈ f '' (S₀ : Set Y) | w + α / 2 ≤ h x} α 0 := by
      rw [hasWeightedLittlestoneDimGe_zero_iff]
      rcases hw with ⟨hL, _⟩ | ⟨hL, _⟩
      · exact ⟨f y, ⟨y, hy, rfl⟩, hL⟩
      · exact ⟨f y₀, ⟨y₀, hy₀, rfl⟩, hL⟩
    have h2 : HasWeightedLittlestoneDimGe {h ∈ f '' (S₀ : Set Y) | h x ≤ w - α / 2} α 0 := by
      rw [hasWeightedLittlestoneDimGe_zero_iff]
      rcases hw with ⟨_, hR⟩ | ⟨_, hR⟩
      · exact ⟨f y₀, ⟨y₀, hy₀, rfl⟩, hR⟩
      · exact ⟨f y, ⟨y, hy, rfl⟩, hR⟩
    exact hnot (hasWeightedLittlestoneDimGe_succ_iff.mpr ⟨x, w, h1, h2⟩)
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  positivity

private lemma exists_inBin_pair_of_not_good {X Y : Type*} (f : Y → X → ℝ)
    {α ε M : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hbound : ∀ x y, |f y x| ≤ M)
    {N : ℕ} (hN_pos : 0 < N) (hcov : 2 * M ≤ (N : ℝ) * α)
    (S₀ : Finset Y) (hS₀_ne : S₀.Nonempty) (x : X)
    (hx : ∀ k : Fin N, ε * (S₀.card : ℝ) <
      ((S₀.filter fun y ↦ 2 * α ≤ |f y x - min M (-M + ((k : ℝ) + 1 / 2) * α)|).card : ℝ)) :
    ∃ i j : Fin N,
      (S₀.filter fun y ↦ inBin N M α i (f y x)).Nonempty ∧
      (S₀.filter fun y ↦ inBin N M α j (f y x)).Nonempty ∧
      (S₀.card : ℝ) * (ε / (N : ℝ)) ≤
        ((S₀.filter fun y ↦ inBin N M α i (f y x)).card : ℝ) ∧
      (S₀.card : ℝ) * (ε / (N : ℝ)) ≤
        ((S₀.filter fun y ↦ inBin N M α j (f y x)).card : ℝ) ∧
      2 ≤ |(j : ℤ) - (i : ℤ)| := by
  classical
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hS₀_pos_r : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀_ne.card_pos
  let c : Fin N → ℝ := fun k ↦ min M (-M + ((k : ℝ) + 1 / 2) * α)
  let bin : Fin N → Finset Y := fun j ↦ S₀.filter fun y ↦ inBin N M α j (f y x)
  have hcov_S₀ : S₀ ⊆ Finset.univ.biUnion bin := by
    intro y hy
    obtain ⟨j, hj⟩ := exists_inBin_of_mem_Icc hN_pos hα hcov (abs_le.mp (hbound x y))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hy, hj⟩⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun j ↦ (bin j).card) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  have hS₀_le_Ni : S₀.card ≤ N * (bin i).card := by
    calc
      S₀.card ≤ ∑ j : Fin N, (bin j).card :=
        (Finset.card_le_card hcov_S₀).trans Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, (bin i).card :=
        Finset.sum_le_sum fun j _ ↦ hi_max j (Finset.mem_univ j)
      _ = N * (bin i).card := by simp [Finset.sum_const]
  have hi_card_r : (S₀.card : ℝ) * (ε / (N : ℝ)) ≤ ((bin i).card : ℝ) := by
    have h1 : (S₀.card : ℝ) ≤ (N : ℝ) * ((bin i).card : ℝ) := by exact_mod_cast hS₀_le_Ni
    have h2 : (S₀.card : ℝ) * (1 / (N : ℝ)) ≤ ((bin i).card : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hN_pos_r]; linarith
    have h3 : (S₀.card : ℝ) * (ε / (N : ℝ)) ≤ (S₀.card : ℝ) * (1 / (N : ℝ)) := by gcongr
    exact h3.trans h2
  have hi_ne : (bin i).Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < ((bin i).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hS₀_pos_r (div_pos hε0 hN_pos_r)) hi_card_r
    exact_mod_cast hpos)
  let J : Finset (Fin N) := Finset.univ.filter fun m : Fin N ↦ 2 ≤ |(m : ℤ) - (i : ℤ)|
  have hbad_sub : S₀.filter (fun y ↦ 2 * α ≤ |f y x - c i|) ⊆ J.biUnion bin := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨m, hm⟩ := exists_inBin_of_mem_Icc hN_pos hα hcov (abs_le.mp (hbound x y))
    have hmJ : m ∈ J := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ m, ?_⟩
      by_contra! hlt
      have hle1 : |(m : ℤ) - (i : ℤ)| ≤ 1 := by omega
      have hlt2 := abs_sub_binCenter_lt_two_mul hα (abs_le.mp (hbound x y)).2 hm hle1
      exact absurd hy.2 (not_le_of_gt hlt2)
    exact Finset.mem_biUnion.mpr ⟨m, hmJ, Finset.mem_filter.mpr ⟨hy.1, hm⟩⟩
  have hbad_le_sum :
      ((S₀.filter fun y ↦ 2 * α ≤ |f y x - c i|).card : ℝ) ≤ ∑ m ∈ J, ((bin m).card : ℝ) := by
    have hnat : (S₀.filter fun y ↦ 2 * α ≤ |f y x - c i|).card ≤ ∑ m ∈ J, (bin m).card :=
      (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have hcast : ((∑ m ∈ J, (bin m).card : ℕ) : ℝ) = ∑ m ∈ J, ((bin m).card : ℝ) :=
      map_sum (Nat.castRingHom ℝ) (fun m ↦ (bin m).card) J
    calc ((S₀.filter fun y ↦ 2 * α ≤ |f y x - c i|).card : ℝ)
        ≤ ((∑ m ∈ J, (bin m).card : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∑ m ∈ J, ((bin m).card : ℝ) := hcast
  have hsumJ_gt : ε * (S₀.card : ℝ) < ∑ m ∈ J, ((bin m).card : ℝ) :=
    lt_of_lt_of_le (hx i) hbad_le_sum
  have hJ_ne : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp hJ_empty, Finset.sum_empty] at hsumJ_gt
    linarith [mul_pos hε0 hS₀_pos_r]
  obtain ⟨j, hjJ, hj_max⟩ := Finset.exists_max_image J (fun m ↦ (bin m).card) hJ_ne
  have hsumJ_le : ∑ m ∈ J, ((bin m).card : ℝ) ≤ (N : ℝ) * ((bin j).card : ℝ) := by
    have h1 : ∑ m ∈ J, (bin m).card ≤ J.card * (bin j).card := by
      calc
        ∑ m ∈ J, (bin m).card ≤ ∑ _m ∈ J, (bin j).card :=
          Finset.sum_le_sum fun m hm ↦ hj_max m hm
        _ = J.card * (bin j).card := by simp [Finset.sum_const]
    have hJ_le_N : J.card ≤ N := by
      simpa [Finset.card_fin] using Finset.card_le_univ J
    have h2 : J.card * (bin j).card ≤ N * (bin j).card := Nat.mul_le_mul_right _ hJ_le_N
    have hcast : ((∑ m ∈ J, (bin m).card : ℕ) : ℝ) = ∑ m ∈ J, ((bin m).card : ℝ) :=
      map_sum (Nat.castRingHom ℝ) (fun m ↦ (bin m).card) J
    calc ∑ m ∈ J, ((bin m).card : ℝ)
        = ((∑ m ∈ J, (bin m).card : ℕ) : ℝ) := hcast.symm
      _ ≤ ((N * (bin j).card : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ = (N : ℝ) * ((bin j).card : ℝ) := by push_cast; rfl
  have hj_card_r : (S₀.card : ℝ) * (ε / (N : ℝ)) ≤ ((bin j).card : ℝ) := by
    have h1 : ε * (S₀.card : ℝ) < (N : ℝ) * ((bin j).card : ℝ) :=
      lt_of_lt_of_le hsumJ_gt hsumJ_le
    rw [mul_div_assoc', div_le_iff₀ hN_pos_r]
    linarith
  have hj_ne : (bin j).Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < ((bin j).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hS₀_pos_r (div_pos hε0 hN_pos_r)) hj_card_r
    exact_mod_cast hpos)
  exact ⟨i, j, hi_ne, hj_ne, hi_card_r, hj_card_r, (Finset.mem_filter.mp hjJ).2⟩

private lemma not_both_alphaShattered_bin_pair {X Y : Type*} (f : Y → X → ℝ)
    {α M : ℝ} (hα : 0 < α) {N : ℕ} (S₀ : Finset Y) (x : X) {d : ℕ}
    (hnot : ¬ HasWeightedLittlestoneDimGe (f '' (S₀ : Set Y)) α (d + 2))
    {i j : Fin N} (hij : 2 ≤ |(j : ℤ) - (i : ℤ)|) :
    ¬ HasWeightedLittlestoneDimGe (f '' ((S₀.filter fun y ↦ inBin N M α i (f y x)) : Set Y))
        α (d + 1) ∨
      ¬ HasWeightedLittlestoneDimGe (f '' ((S₀.filter fun y ↦ inBin N M α j (f y x)) : Set Y))
        α (d + 1) := by
  classical
  rw [← not_and_or]
  rintro ⟨hi_dim, hj_dim⟩
  have hcases : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
    rcases abs_cases ((j : ℤ) - (i : ℤ)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
  have hsep : ∃ w : ℝ,
      (f '' ((S₀.filter fun y ↦ inBin N M α i (f y x)) : Set Y) ⊆
          {h ∈ f '' (S₀ : Set Y) | w + α / 2 ≤ h x} ∧
        f '' ((S₀.filter fun y ↦ inBin N M α j (f y x)) : Set Y) ⊆
          {h ∈ f '' (S₀ : Set Y) | h x ≤ w - α / 2}) ∨
      (f '' ((S₀.filter fun y ↦ inBin N M α j (f y x)) : Set Y) ⊆
          {h ∈ f '' (S₀ : Set Y) | w + α / 2 ≤ h x} ∧
        f '' ((S₀.filter fun y ↦ inBin N M α i (f y x)) : Set Y) ⊆
          {h ∈ f '' (S₀ : Set Y) | h x ≤ w - α / 2}) := by
    rcases hcases with hij' | hji'
    · refine ⟨-M + ((i : ℝ) + 3 / 2) * α, Or.inr ⟨?_, ?_⟩⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        refine ⟨⟨y, hy'.1, rfl⟩, ?_⟩
        have hlo := (inBin_bounds hy'.2).1
        have hij_r : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij'
        nlinarith [hα.le]
      · rintro _ ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        refine ⟨⟨y, hy'.1, rfl⟩, ?_⟩
        have hhi := (inBin_bounds hy'.2).2
        linarith
    · refine ⟨-M + ((j : ℝ) + 3 / 2) * α, Or.inl ⟨?_, ?_⟩⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        refine ⟨⟨y, hy'.1, rfl⟩, ?_⟩
        have hlo := (inBin_bounds hy'.2).1
        have hji_r : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hji'
        nlinarith [hα.le]
      · rintro _ ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        refine ⟨⟨y, hy'.1, rfl⟩, ?_⟩
        have hhi := (inBin_bounds hy'.2).2
        linarith
  obtain ⟨w, hleft | hright⟩ := hsep
  · exact hnot (hasWeightedLittlestoneDimGe_succ_iff.mpr
      ⟨x, w, hi_dim.mono_set hleft.1, hj_dim.mono_set hleft.2⟩)
  · exact hnot (hasWeightedLittlestoneDimGe_succ_iff.mpr
      ⟨x, w, hj_dim.mono_set hright.1, hi_dim.mono_set hright.2⟩)

private lemma exists_dense_subset_approx_aux {X Y : Type*} (f : Y → X → ℝ)
    {α ε M : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M)
    (hbound : ∀ x y, |f y x| ≤ M) :
    ∀ (d : ℕ) (S₀ : Finset Y), S₀.Nonempty →
      ¬ HasWeightedLittlestoneDimGe (f '' (S₀ : Set Y)) α (d + 1) →
      ∃ (S : Finset Y) (g : X → ℝ), S.Nonempty ∧
        (S₀.card : ℝ) * (ε / (Nat.ceil (2 * M / α) : ℝ)) ^ d ≤ (S.card : ℝ) ∧
        (∀ x, g x ∈ Set.Icc (-M) M) ∧
        ∀ x, ((S.filter fun y ↦ 2 * α ≤ |f y x - g x|).card : ℝ) ≤ ε * (S.card : ℝ) := by
  classical
  let N : ℕ := Nat.ceil (2 * M / α)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by linarith
  have hcov : 2 * M ≤ (N : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)
  intro d
  induction d with
  | zero =>
      exact fun S₀ hS₀_ne hnot ↦ exists_dense_subset_approx_zero f hα hε0 hbound S₀ hS₀_ne hnot
  | succ d ih =>
    intro S₀ hS₀_ne hnot
    let c : Fin N → ℝ := fun k ↦ min M (-M + ((k : ℝ) + 1 / 2) * α)
    have hc_mem : ∀ k : Fin N, c k ∈ Set.Icc (-M) M := fun k ↦ by
      refine ⟨le_min (by linarith) ?_, min_le_left _ _⟩
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith [hα.le]
    by_cases hgood : ∀ x : X, ∃ k : Fin N,
        ((S₀.filter fun y ↦ 2 * α ≤ |f y x - c k|).card : ℝ) ≤ ε * (S₀.card : ℝ)
    · choose k hk using hgood
      have hdiv_le : ε / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (hε1.trans hN_real) hN_pos_r.le
      have hpow : (ε / (N : ℝ)) ^ (d + 1) ≤ 1 := pow_le_one₀ (by positivity) hdiv_le
      refine ⟨S₀, fun x ↦ c (k x), hS₀_ne, ?_, fun x ↦ hc_mem (k x), fun x ↦ hk x⟩
      calc
        (S₀.card : ℝ) * (ε / (N : ℝ)) ^ (d + 1) ≤ (S₀.card : ℝ) * 1 := by gcongr
        _ = (S₀.card : ℝ) := mul_one _
    · push Not at hgood
      obtain ⟨x, hx⟩ := hgood
      obtain ⟨i, j, hi_ne, hj_ne, hi_card_r, hj_card_r, hij⟩ :=
        exists_inBin_pair_of_not_good f hα hε0 hε1 hbound hN_pos hcov S₀ hS₀_ne x hx
      rcases not_both_alphaShattered_bin_pair f hα S₀ x hnot hij with hnot_i | hnot_j
      · obtain ⟨S, g, hSne, hScard, hg_mem, hSerr⟩ :=
          ih (S₀.filter fun y ↦ inBin N M α i (f y x)) hi_ne hnot_i
        refine ⟨S, g, hSne, ?_, hg_mem, hSerr⟩
        calc
          (S₀.card : ℝ) * (ε / (N : ℝ)) ^ (d + 1) =
              ((S₀.card : ℝ) * (ε / (N : ℝ))) * (ε / (N : ℝ)) ^ d := by ring
          _ ≤ ((S₀.filter fun y ↦ inBin N M α i (f y x)).card : ℝ) * (ε / (N : ℝ)) ^ d := by
            gcongr
          _ ≤ (S.card : ℝ) := hScard
      · obtain ⟨S, g, hSne, hScard, hg_mem, hSerr⟩ :=
          ih (S₀.filter fun y ↦ inBin N M α j (f y x)) hj_ne hnot_j
        refine ⟨S, g, hSne, ?_, hg_mem, hSerr⟩
        calc
          (S₀.card : ℝ) * (ε / (N : ℝ)) ^ (d + 1) =
              ((S₀.card : ℝ) * (ε / (N : ℝ))) * (ε / (N : ℝ)) ^ d := by ring
          _ ≤ ((S₀.filter fun y ↦ inBin N M α j (f y x)).card : ℝ) * (ε / (N : ℝ)) ^ d := by
            gcongr
          _ ≤ (S.card : ℝ) := hScard

/-- **Dense constant-value approximation for bounded $\alpha$-weighted Littlestone dimension**:
given a finite nonempty family $f : Y \to X \to \mathbb{R}$ uniformly bounded by $M \ge 0$ with
$\mathrm{WLdim}_\alpha(\mathrm{range}\,f) \le d$, $\alpha > 0$, and $0 < \varepsilon \le 1$,
there exist a nonempty subset $S \subseteq Y$ of size
$|S| \ge |Y| (\varepsilon / \max\{1, \lceil 2M/\alpha \rceil\})^d$ and a function
$g : X \to [-M, M]$ such that at every $x \in X$ at most an $\varepsilon$-fraction of $y \in S$
satisfy $|f(y)(x) - g(x)| \ge 2\alpha$. -/
theorem exists_dense_subset_approx_of_weightedLittlestoneDim_le {X Y : Type*}
    [Fintype Y] [Nonempty Y] (f : Y → X → ℝ) {α ε M : ℝ}
    (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M) (hbound : ∀ x y, |f y x| ≤ M)
    {d : ℕ} (hd : weightedLittlestoneDim (Set.range f) α ≤ d) :
    ∃ (S : Finset Y) (g : X → ℝ), S.Nonempty ∧
      (Fintype.card Y : ℝ) * (ε / ((max 1 (Nat.ceil (2 * M / α)) : ℕ) : ℝ)) ^ d ≤
        (S.card : ℝ) ∧
      (∀ x, g x ∈ Set.Icc (-M) M) ∧
      ∀ x, ((S.filter fun y ↦ 2 * α ≤ |f y x - g x|).card : ℝ) ≤ ε * (S.card : ℝ) := by
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨Finset.univ, fun _ ↦ 0, Finset.univ_nonempty, ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun x ↦ ?_⟩
    · simp only [mul_zero, zero_div, Nat.ceil_zero, Nat.max_zero, Nat.cast_one, div_one,
        Finset.card_univ]
      have hpow : ε ^ d ≤ 1 := pow_le_one₀ hε0.le hε1
      nlinarith [show (0 : ℝ) ≤ (Fintype.card Y : ℝ) by positivity]
    · have hempty : Finset.univ.filter (fun y : Y ↦ 2 * α ≤ |f y x - 0|) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _
        have hfy : f y x = 0 := abs_nonpos_iff.mp (hbound x y)
        rw [hfy, sub_zero, abs_zero]
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hnot : ¬ HasWeightedLittlestoneDimGe (f '' ((Finset.univ : Finset Y) : Set Y)) α
        (d + 1) := by
      rw [Finset.coe_univ, Set.image_univ]
      exact (weightedLittlestoneDim_le_iff (bddAbove_hasWeightedLittlestoneDimGe_of_finite
        (Set.finite_range f) hα)).mp hd
    have hmax : max 1 (Nat.ceil (2 * M / α)) = Nat.ceil (2 * M / α) :=
      max_eq_right (Nat.ceil_pos.mpr (by positivity))
    simpa [hmax] using exists_dense_subset_approx_aux f hα hε0 hε1 hM_pos hbound d Finset.univ
      Finset.univ_nonempty hnot

end WeightedApprox

/-! ### Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Nontrivial positive witness on `Bool`: the full concept class `Set.univ : Set (Bool → Bool)`
has Littlestone dimension $2$. -/
lemma exists_nontrivial_littlestoneDim :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)), H.Nonempty ∧ littlestoneDim H = 2 := by
  let T : MistakeTree Bool 2 := .node false (.node true .leaf .leaf) (.node true .leaf .leaf)
  have hT : T.ShatteredBy Set.univ := by
    rw [MistakeTree.shatteredBy_iff_forall_path]
    intro b
    refine ⟨fun x ↦ if x = false then b 0 else b 1, trivial, fun i ↦ ?_⟩
    fin_cases i
    · simp [T]
    · have hq : T.queryAt b 1 = true := by
        change T.queryAt b (0 : Fin 1).succ = true
        rw [MistakeTree.queryAt_node_succ]
        cases b 0 <;> simp
      simp [hq]
  have hge2 : HasLittlestoneDimGe (Set.univ : Set (Bool → Bool)) 2 := by
    rw [hasLittlestoneDimGe_def]; exact ⟨T, hT⟩
  have hfin : (Set.univ : Set (Bool → Bool)).Finite := Set.finite_univ
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite hfin
  have hdim_ge : 2 ≤ littlestoneDim (Set.univ : Set (Bool → Bool)) :=
    (le_littlestoneDim_iff Set.univ_nonempty hbdd).mpr hge2
  have hnot3 : ¬ HasLittlestoneDimGe (Set.univ : Set (Bool → Bool)) 3 := by
    rw [hasLittlestoneDimGe_def]
    rintro ⟨T3, hT3⟩
    have hcard := two_pow_le_ncard_of_shatteredBy hT3 hfin
    have huniv : (Set.univ : Set (Bool → Bool)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
      norm_num
    omega
  have hdim_le : littlestoneDim (Set.univ : Set (Bool → Bool)) ≤ 2 :=
    (littlestoneDim_le_iff hbdd).mpr hnot3
  exact ⟨Bool, inferInstance, Set.univ, Set.univ_nonempty, le_antisymm hdim_le hdim_ge⟩

/-- Nontrivial negative witness on `Bool`: the nonempty singleton class `{id}` has Littlestone
dimension $0$. -/
lemma exists_nontrivial_littlestoneDim_eq_zero :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)), H.Nonempty ∧ littlestoneDim H = 0 := by
  have hnot1 : ¬ HasLittlestoneDimGe ({id} : Set (Bool → Bool)) 1 := by
    rw [hasLittlestoneDimGe_def]
    rintro ⟨T, hT⟩
    have hcard := two_pow_le_ncard_of_shatteredBy hT (Set.finite_singleton id)
    norm_num at hcard
  have hdim0 : littlestoneDim ({id} : Set (Bool → Bool)) ≤ 0 :=
    (littlestoneDim_le_iff (bddAbove_hasLittlestoneDimGe_of_finite
      (Set.finite_singleton id))).mpr hnot1
  exact ⟨Bool, inferInstance, {id}, Set.singleton_nonempty id, Nat.eq_zero_of_le_zero hdim0⟩

/-- Nontrivial active witness on `Bool` for both binary and weighted dense constant-value
approximation: the diagonal family $f(y)(x) = \mathbf{1}_{\{x = y\}}$ and its $\{-1, 1\}$-valued
counterpart have dimension $1$ and satisfy the hypotheses and conclusions of both approximation
theorems. -/
lemma exists_nontrivial_dense_subset_approx :
    ∃ (X : Type) (_ : Nontrivial X) (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (f : Y → X → Bool) (fR : Y → X → ℝ),
      littlestoneDim (Set.range f) ≤ 1 ∧
      weightedLittlestoneDim (Set.range fR) 2 ≤ 1 ∧
      (∃ (σ : X → Bool) (S : Finset Y), S.Nonempty ∧
        (1 / 4 : ℝ) ^ 1 * (Fintype.card Y : ℝ) ≤ (S.card : ℝ) ∧
        ∀ x : X, ((S.filter fun y ↦ f y x ≠ σ x).card : ℝ) ≤ (1 / 4 : ℝ) * (S.card : ℝ)) ∧
      (∃ (S : Finset Y) (g : X → ℝ), S.Nonempty ∧
        (Fintype.card Y : ℝ) *
            ((1 / 2 : ℝ) / (max 1 (Nat.ceil (2 * 1 / (2 : ℝ))) : ℝ)) ^ 1 ≤ (S.card : ℝ) ∧
        (∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ x, ((S.filter fun y ↦ 2 * (2 : ℝ) ≤ |fR y x - g x|).card : ℝ) ≤
          (1 / 2 : ℝ) * (S.card : ℝ)) := by
  let f : Bool → Bool → Bool := fun y x ↦ decide (x = y)
  let fR : Bool → Bool → ℝ := fun y x ↦ if x = y then 1 else -1
  have hnot2_bin : ¬ HasLittlestoneDimGe (Set.range f) 2 := by
    intro h2
    have hcard := two_pow_le_card_of_shatteredBy f h2
    norm_num at hcard
  have hdim_bin : littlestoneDim (Set.range f) ≤ 1 :=
    (littlestoneDim_le_iff (bddAbove_hasLittlestoneDimGe_of_finite
      (Set.finite_range f))).mpr hnot2_bin
  have hnot2_wt : ¬ HasWeightedLittlestoneDimGe (Set.range fR) 2 2 := by
    rw [hasWeightedLittlestoneDimGe_def]
    rintro ⟨T, hT⟩
    have hcard := two_pow_le_card_of_alphaShatteredBy (Matrix.of fun x y ↦ fR y x) hT (by norm_num)
    norm_num at hcard
  have hdim_wt : weightedLittlestoneDim (Set.range fR) 2 ≤ 1 :=
    (weightedLittlestoneDim_le_iff (bddAbove_hasWeightedLittlestoneDimGe_of_finite
      (Set.finite_range fR) (by norm_num))).mpr hnot2_wt
  have hbound : ∀ x y, |fR y x| ≤ (1 : ℝ) := fun x y ↦ by
    dsimp only [fR]; split_ifs <;> norm_num
  exact ⟨Bool, inferInstance, Bool, inferInstance, inferInstance, f, fR, hdim_bin, hdim_wt,
    exists_dense_subset_const_approx_of_littlestoneDim_le f hdim_bin (by norm_num) (by norm_num),
    (by
      have h := exists_dense_subset_approx_of_weightedLittlestoneDim_le fR
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) hbound hdim_wt
      simpa [show max 1 (Nat.ceil (2 * 1 / (2 : ℝ))) = Nat.ceil (2 * 1 / (2 : ℝ)) by norm_num]
        using h)⟩

/-- Nontrivial sharpness witness on `Bool`: dropping the dimension bound $d \ge \mathrm{Ldim}$ in
`exists_dense_subset_const_approx_of_littlestoneDim_le` invalidates the conclusion (for $d = 0$,
$\varepsilon = 1/3$, and the diagonal family of dimension $1$). -/
lemma exists_nontrivial_not_dense_subset_const_approx :
    ∃ (X : Type) (_ : Nontrivial X) (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (f : Y → X → Bool),
      littlestoneDim (Set.range f) = 1 ∧
      ¬ (∃ (σ : X → Bool) (S : Finset Y), S.Nonempty ∧
        (1 / 3 : ℝ) ^ 0 * (Fintype.card Y : ℝ) ≤ (S.card : ℝ) ∧
        ∀ x : X, ((S.filter fun y ↦ f y x ≠ σ x).card : ℝ) ≤ (1 / 3 : ℝ) * (S.card : ℝ)) := by
  let f : Bool → Bool → Bool := fun y x ↦ decide (x = y)
  have hge1 : HasLittlestoneDimGe (Set.range f) 1 := by
    rw [hasLittlestoneDimGe_succ_iff]
    refine ⟨false, ?_, ?_⟩
    · rw [hasLittlestoneDimGe_zero_iff]
      exact ⟨f true, ⟨true, rfl⟩, by simp [f]⟩
    · rw [hasLittlestoneDimGe_zero_iff]
      exact ⟨f false, ⟨false, rfl⟩, by simp [f]⟩
  have hnot2 : ¬ HasLittlestoneDimGe (Set.range f) 2 := by
    intro h2
    have hcard := two_pow_le_card_of_shatteredBy f h2
    norm_num at hcard
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite (Set.finite_range f)
  have hdim1 : littlestoneDim (Set.range f) = 1 :=
    le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot2)
      ((le_littlestoneDim_iff (Set.range_nonempty f) hbdd).mpr hge1)
  refine ⟨Bool, inferInstance, Bool, inferInstance, inferInstance, f, hdim1, ?_⟩
  rintro ⟨σ, S, _, hScard, hSerr⟩
  have hS_ge2 : 2 ≤ S.card := by
    have h1 : (2 : ℝ) ≤ (S.card : ℝ) := by simpa using hScard
    exact_mod_cast h1
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS_ge2))
  have herr0 := hSerr false
  rw [hS_univ] at herr0
  have hcard1 : (Finset.univ.filter fun y : Bool ↦ f y false ≠ σ false).card = 1 := by
    cases hσ0 : σ false <;> decide
  rw [hcard1, Finset.card_univ, Fintype.card_bool] at herr0
  norm_num at herr0

end Witnesses

end ProbabilityTheory
