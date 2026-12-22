module

public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBand
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBandArrangement
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarBandRefinement
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log

/-!
# Weighted Planar $(1/s)$-Cuttings via Two-Stage Clarkson--Shor Refinement

This module proves the weighted Clarkson--Shor planar $(1/s)$-cutting theorem
(`Convex.exists_weighted_planarLineCutting`) for finite sets of non-vertical lines in
$\mathbb{R}^2$, building on `Convex.maximalBands` and the band intersection refinement
`Convex.interBands` from `PlanarBandRefinement`.

## Main declarations

- `Convex.cuttingConst`, `Convex.cuttingConst_def`: explicit constant factor $10^{11}$ in the
  quadratic cutting-size bound.
- `Convex.exists_weighted_planarLineCutting`: weighted planar $(1/s)$-cutting of size
  $O(s^2)$ covering $\mathbb{R}^2$ by closed bands with nonempty open interiors.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Convex

/-! ### Weighted Planar $(1/s)$-Cuttings via Two-Stage Clarkson--Shor Refinement -/

section PlanarCutting

private lemma one_sub_le_half_mul_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ (1 - x / 2) * Real.exp (-x / 2) := by
  have h1 : 1 - x / 2 ≤ Real.exp (-x / 2) := by linarith [Real.add_one_le_exp (-x / 2)]
  have h0 : 0 ≤ 1 - x / 2 := by linarith
  calc 1 - x ≤ (1 - x / 2) * (1 - x / 2) := by nlinarith
    _ ≤ (1 - x / 2) * Real.exp (-x / 2) := mul_le_mul_of_nonneg_left h1 h0

private lemma one_add_cube_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 3 ≤ Real.exp (8 * t) := by
  have h1 : 1 + t ≤ Real.exp (8 / 3 * t) := by linarith [Real.add_one_le_exp (8 / 3 * t)]
  calc (1 + t) ^ 3 ≤ Real.exp (8 / 3 * t) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = Real.exp ((3 : ℕ) * (8 / 3 * t)) := (Real.exp_natCast_mul 3 (8 / 3 * t)).symm
    _ = Real.exp (8 * t) := by push_cast; ring_nf

private lemma add_twelve_sq_le (k : ℕ) : (k + 12) ^ 2 ≤ 144 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hstep : (k + 1 + 12) ^ 2 ≤ 2 * (k + 12) ^ 2 := by
      have hmul : 2 * (k + 12) + 1 ≤ (k + 12) * (k + 12) := by
        calc 2 * (k + 12) + 1 ≤ 3 * (k + 12) := by omega
          _ ≤ (k + 12) * (k + 12) := Nat.mul_le_mul_right _ (by omega)
      calc (k + 1 + 12) ^ 2 = (k + 12) ^ 2 + (2 * (k + 12) + 1) := by ring
        _ ≤ (k + 12) ^ 2 + (k + 12) * (k + 12) := Nat.add_le_add_left hmul _
        _ = 2 * (k + 12) ^ 2 := by ring
    calc (k + 1 + 12) ^ 2 ≤ 2 * (k + 12) ^ 2 := hstep
      _ ≤ 2 * (144 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = 144 * (2 ^ k * 2) := by ring

private lemma two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = Real.exp ((m : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul m 1).symm
    _ = Real.exp (m : ℝ) := by rw [mul_one]

private lemma sum_powerset_prod_mul_prod {α : Type*} [DecidableEq α]
    (U : Finset α) (f g : α → ℝ) :
    ∑ V ∈ U.powerset, (∏ x ∈ V, f x) * (∏ x ∈ U \ V, g x) = ∏ x ∈ U, (f x + g x) := by
  induction U using Finset.induction with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) :=
      Finset.disjoint_right.mpr fun W hW hU ↦ by
        rcases Finset.mem_image.mp hW with ⟨V, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
    rw [Finset.sum_union hdisj]
    have h1 : ∑ V ∈ U.powerset, (∏ x ∈ V, f x) * (∏ x ∈ insert a U \ V, g x) =
        g a * ∑ V ∈ U.powerset, (∏ x ∈ V, f x) * (∏ x ∈ U \ V, g x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      have haV : a ∉ V := fun h ↦ ha (Finset.mem_powerset.mp hV h)
      have haU : a ∉ U \ V := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_of_notMem _ haV, Finset.prod_insert haU]; ring
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset α)) := fun V₁ h₁ V₂ h₂ heq ↦ by
      have ha₁ : a ∉ V₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁) h)
      have ha₂ : a ∉ V₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂) h)
      have := congrArg (fun s : Finset α ↦ s.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    have h2 : ∑ W ∈ U.powerset.image (insert a), (∏ x ∈ W, f x) * (∏ x ∈ insert a U \ W, g x) =
        f a * ∑ V ∈ U.powerset, (∏ x ∈ V, f x) * (∏ x ∈ U \ V, g x) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      have haV : a ∉ V := fun h ↦ ha (Finset.mem_powerset.mp hV h)
      have hs : insert a U \ insert a V = U \ V := by
        ext x; by_cases hx : x = a <;> simp [hx, haV, ha]
      rw [Finset.prod_insert haV, hs]; ring
    rw [h1, h2, ← add_mul, ih, Finset.prod_insert ha]; ring

private noncomputable def bernoulliWt {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α → ℝ) (R : Finset α) : ℝ :=
  (∏ x ∈ R, p x) * (∏ x ∈ S \ R, (1 - p x))

private lemma bernoulliWt_nonneg {α : Type*} [DecidableEq α] {S : Finset α} {p : α → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x ∧ p x ≤ 1) {R : Finset α} (hR : R ⊆ S) :
    0 ≤ bernoulliWt S p R :=
  mul_nonneg (Finset.prod_nonneg fun x hx ↦ (hp x (hR hx)).1)
    (Finset.prod_nonneg fun x hx ↦ sub_nonneg.mpr (hp x (Finset.mem_sdiff.mp hx).1).2)

private lemma sum_bernoulliWt_eq_one {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ) :
    ∑ R ∈ S.powerset, bernoulliWt S p R = 1 := by
  simpa [bernoulliWt] using sum_powerset_prod_mul_prod S p (fun x ↦ 1 - p x)

private lemma bernoulli_moments {α : Type*} [DecidableEq α] (S : Finset α) (q : α → ℝ)
    (hq : ∀ x ∈ S, 0 ≤ q x ∧ q x ≤ 1) :
    (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) = ∑ x ∈ S, q x) ∧
    (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2 ≤
      (∑ x ∈ S, q x) ^ 2 + ∑ x ∈ S, q x) := by
  induction S using Finset.induction with
  | empty => simp [bernoulliWt]
  | insert a S ha ih =>
    have hqS : ∀ x ∈ S, 0 ≤ q x ∧ q x ≤ 1 := fun x hx ↦ hq x (Finset.mem_insert_of_mem hx)
    obtain ⟨ih1, ih2⟩ := ih hqS
    have hqa := hq a (Finset.mem_insert_self a S)
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) :=
      Finset.disjoint_right.mpr fun W hW hU ↦ by
        rcases Finset.mem_image.mp hW with ⟨V, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := fun V₁ h₁ V₂ h₂ heq ↦ by
      have ha₁ : a ∉ V₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁) h)
      have ha₂ : a ∉ V₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂) h)
      have := congrArg (fun s : Finset α ↦ s.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    have hw_stay : ∀ R ∈ S.powerset,
        bernoulliWt (insert a S) q R = (1 - q a) * bernoulliWt S q R := fun R hR ↦ by
      have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
      have haS : a ∉ S \ R := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      simp only [bernoulliWt, Finset.insert_sdiff_of_notMem _ haR, Finset.prod_insert haS]; ring
    have hw_ins : ∀ R ∈ S.powerset,
        bernoulliWt (insert a S) q (insert a R) = q a * bernoulliWt S q R := fun R hR ↦ by
      have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
      have hs : insert a S \ insert a R = S \ R := by
        ext x; by_cases hx : x = a <;> simp [hx, haR, ha]
      simp only [bernoulliWt, Finset.prod_insert haR, hs]; ring
    have hcard_ins : ∀ R ∈ S.powerset, ((insert a R).card : ℝ) = (R.card : ℝ) + 1 :=
      fun R hR ↦ by
        have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem haR, Nat.cast_add, Nat.cast_one]
    have h0 := sum_bernoulliWt_eq_one S q
    have hM1 : ∑ R ∈ (insert a S).powerset, bernoulliWt (insert a S) q R * (R.card : ℝ) =
        ∑ x ∈ insert a S, q x := by
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have s1 : ∑ R ∈ S.powerset, bernoulliWt (insert a S) q R * (R.card : ℝ) =
          (1 - q a) * ∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R hR ↦ by rw [hw_stay R hR]; ring
      have s2 : ∑ R ∈ S.powerset,
            bernoulliWt (insert a S) q (insert a R) * ((insert a R).card : ℝ) =
          q a * ∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) +
            q a * ∑ R ∈ S.powerset, bernoulliWt S q R := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun R hR ↦ by rw [hw_ins R hR, hcard_ins R hR]; ring
      rw [s1, s2, ih1, h0, Finset.sum_insert ha]; ring
    refine ⟨hM1, ?_⟩
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have t1 : ∑ R ∈ S.powerset, bernoulliWt (insert a S) q R * (R.card : ℝ) ^ 2 =
        (1 - q a) * ∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R hR ↦ by rw [hw_stay R hR]; ring
    have t2 : ∑ R ∈ S.powerset,
          bernoulliWt (insert a S) q (insert a R) * ((insert a R).card : ℝ) ^ 2 =
        q a * (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2) +
          2 * q a * (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ)) +
          q a * ∑ R ∈ S.powerset, bernoulliWt S q R := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R hR ↦ by rw [hw_ins R hR, hcard_ins R hR]; ring
    rw [t1, t2, ih1, h0, Finset.sum_insert ha]
    have hle1 : (1 - q a) * ∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2 ≤
        (1 - q a) * ((∑ x ∈ S, q x) ^ 2 + ∑ x ∈ S, q x) :=
      mul_le_mul_of_nonneg_left ih2 (sub_nonneg.mpr hqa.2)
    have hle2 : q a * ∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2 ≤
        q a * ((∑ x ∈ S, q x) ^ 2 + ∑ x ∈ S, q x) :=
      mul_le_mul_of_nonneg_left ih2 hqa.1
    nlinarith [sq_nonneg (q a)]

private lemma bernoulli_card_add_one_sq {α : Type*} [DecidableEq α] (S : Finset α) (q : α → ℝ)
    (hq : ∀ x ∈ S, 0 ≤ q x ∧ q x ≤ 1) :
    ∑ R ∈ S.powerset, bernoulliWt S q R * ((R.card : ℝ) + 1) ^ 2 ≤
      2 * (1 + ∑ x ∈ S, q x) ^ 2 := by
  have h0 := sum_bernoulliWt_eq_one S q
  obtain ⟨h1, h2⟩ := bernoulli_moments S q hq
  have hexp : ∑ R ∈ S.powerset, bernoulliWt S q R * ((R.card : ℝ) + 1) ^ 2 =
      (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ) ^ 2) +
        2 * (∑ R ∈ S.powerset, bernoulliWt S q R * (R.card : ℝ)) +
        ∑ R ∈ S.powerset, bernoulliWt S q R := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ ↦ by ring
  rw [hexp, h0, h1]
  have hμ : 0 ≤ ∑ x ∈ S, q x := Finset.sum_nonneg fun x hx ↦ (hq x hx).1
  nlinarith

private lemma exists_blocker_subset_of_mem_maximalBands {R : Finset AffineLine2D} {B : PlanarBand}
    (hBR : B ∈ maximalBands R) : ∃ A ⊆ R, A.card ≤ 4 ∧ B ∈ maximalBands A := by
  classical
  have hL_wit : B.xLeft = ⊥ ∨ ∃ L₁ ∈ R, ∃ L₂ ∈ R, B.BlocksLeft L₁ L₂ := by
    by_cases h : B.xLeft = ⊥
    · exact Or.inl h
    · exact Or.inr (exists_left_blocker_of_mem_maximalBands hBR h)
  have hR_wit : B.xRight = ⊤ ∨ ∃ L₁ ∈ R, ∃ L₂ ∈ R, B.BlocksRight L₁ L₂ := by
    by_cases h : B.xRight = ⊤
    · exact Or.inl h
    · exact Or.inr (exists_right_blocker_of_mem_maximalBands hBR h)
  let SL : Finset AffineLine2D :=
    if h : B.xLeft = ⊥ then ∅ else {(hL_wit.resolve_left h).choose_spec.2.choose}
  let SR : Finset AffineLine2D :=
    if h : B.xRight = ⊤ then ∅ else {(hR_wit.resolve_left h).choose_spec.2.choose}
  let A : Finset AffineLine2D := B.bot.toFinset ∪ B.top.toFinset ∪ SL ∪ SR
  have hAR : A ⊆ R := by
    intro L hL
    simp only [A, Finset.mem_union] at hL
    rcases hL with ((h1 | h2) | h3) | h4
    · exact bot_mem_of_mem_maximalBands hBR (Option.mem_toFinset.mp h1)
    · exact top_mem_of_mem_maximalBands hBR (Option.mem_toFinset.mp h2)
    · dsimp [SL] at h3; split_ifs at h3 with hl
      · simp at h3
      · rw [Finset.mem_singleton] at h3; subst h3
        exact (hL_wit.resolve_left hl).choose_spec.2.choose_spec.1
    · dsimp [SR] at h4; split_ifs at h4 with hr
      · simp at h4
      · rw [Finset.mem_singleton] at h4; subst h4
        exact (hR_wit.resolve_left hr).choose_spec.2.choose_spec.1
  have hcard : A.card ≤ 4 := by
    have hb : B.bot.toFinset.card ≤ 1 := by cases B.bot <;> simp
    have ht : B.top.toFinset.card ≤ 1 := by cases B.top <;> simp
    have hl : SL.card ≤ 1 := by dsimp [SL]; split_ifs <;> simp
    have hr : SR.card ≤ 1 := by dsimp [SR]; split_ifs <;> simp
    calc A.card ≤ (B.bot.toFinset ∪ B.top.toFinset ∪ SL).card + SR.card := Finset.card_union_le _ _
      _ ≤ (B.bot.toFinset ∪ B.top.toFinset).card + SL.card + SR.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ B.bot.toFinset.card + B.top.toFinset.card + SL.card + SR.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 4 := by omega
  have hbotA : ∀ L ∈ B.bot, L ∈ A := fun L hL ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Option.mem_toFinset.mpr hL)))
  have htopA : ∀ L ∈ B.top, L ∈ A := fun L hL ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Option.mem_toFinset.mpr hL)))
  have hleftA : B.xLeft = ⊥ ∨ ∃ L₁ ∈ A, ∃ L₂ ∈ A, B.BlocksLeft L₁ L₂ := by
    by_cases hl : B.xLeft = ⊥
    · exact Or.inl hl
    · right
      have hspec := (hL_wit.resolve_left hl).choose_spec.2.choose_spec.2
      have hblk := (PlanarBand.blocksLeft_iff _ _ _).mp hspec
      have hL₁A : (hL_wit.resolve_left hl).choose ∈ A := by
        rcases hblk.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hbotA _ h1
        · exact hbotA _ h1
        · exact htopA _ h1
      have hL₂A : (hL_wit.resolve_left hl).choose_spec.2.choose ∈ A :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [SL, hl]))
      exact ⟨_, hL₁A, _, hL₂A, hspec⟩
  have rightA : B.xRight = ⊤ ∨ ∃ L₁ ∈ A, ∃ L₂ ∈ A, B.BlocksRight L₁ L₂ := by
    by_cases hr : B.xRight = ⊤
    · exact Or.inl hr
    · right
      have hspec := (hR_wit.resolve_left hr).choose_spec.2.choose_spec.2
      have hblk := (PlanarBand.blocksRight_iff _ _ _).mp hspec
      have hL₁A : (hR_wit.resolve_left hr).choose ∈ A := by
        rcases hblk.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hbotA _ h1
        · exact hbotA _ h1
        · exact htopA _ h1
      have hL₂A : (hR_wit.resolve_left hr).choose_spec.2.choose ∈ A :=
        Finset.mem_union_right _ (by simp [SR, hr])
      exact ⟨_, hL₁A, _, hL₂A, hspec⟩
  exact ⟨A, hAR, hcard, mem_maximalBands_of_blockers hBR hbotA htopA
    (fun L hL ↦ openSet_disjoint_carrier R hBR (hAR hL)) hleftA rightA⟩

private noncomputable def crossSet (S : Finset AffineLine2D) (B : PlanarBand) :
    Finset AffineLine2D :=
  @Finset.filter _ (fun L ↦ L.Crosses B.openSet) (Classical.decPred _) S

private noncomputable def tCross (S : Finset AffineLine2D) (p : AffineLine2D → ℝ)
    (B : PlanarBand) : ℝ :=
  ∑ L ∈ crossSet S B, p L

private lemma disjoint_crossSet_of_mem_maximalBands {S R : Finset AffineLine2D} {B : PlanarBand}
    (hBR : B ∈ maximalBands R) : Disjoint (crossSet S B) R := by
  classical
  refine Finset.disjoint_left.mpr fun L hLK hLR ↦ ?_
  rw [crossSet, Finset.mem_filter] at hLK
  obtain ⟨x, hxL, hxB⟩ := (AffineLine2D.crosses_iff _ _).mp hLK.2
  exact (Set.disjoint_left.mp (openSet_disjoint_carrier R hBR hLR)) hxB hxL

private lemma clarkson_shor_single_band [DecidableEq AffineLine2D]
    (S : Finset AffineLine2D) (p : AffineLine2D → ℝ)
    (hp : ∀ L ∈ S, 0 ≤ p L ∧ p L ≤ 1) (B : PlanarBand)
    [DecidablePred fun R : Finset AffineLine2D ↦ B ∈ maximalBands R] :
    Real.exp (tCross S p B / 2) *
        ∑ R ∈ S.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt S p R ≤
      16 * ∑ R' ∈ S.powerset.filter (fun R' ↦ B ∈ maximalBands R'),
        bernoulliWt S (fun L ↦ p L / 2) R' := by
  classical
  let p' : AffineLine2D → ℝ := fun L ↦ p L / 2
  have hp' : ∀ L ∈ S, 0 ≤ p' L ∧ p' L ≤ 1 := fun L hL ↦ by
    dsimp [p']; constructor <;> linarith [(hp L hL).1, (hp L hL).2]
  let K := crossSet S B
  let T := S \ K
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hdisjKT : Disjoint K T := disjoint_sdiff_self_right
  have hSplit : ∀ R ⊆ T, S \ R = K ∪ (T \ R) := fun R hRT ↦ by
    ext L; simp only [T, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro ⟨hLS, hLR⟩
      by_cases hLK : L ∈ K
      · exact Or.inl hLK
      · exact Or.inr ⟨⟨hLS, hLK⟩, hLR⟩
    · rintro (hLK | ⟨⟨hLS, _⟩, hLR⟩)
      · exact ⟨hKS hLK, fun hLR ↦ Finset.disjoint_left.mp hdisjKT hLK (hRT hLR)⟩
      · exact ⟨hLS, hLR⟩
  have hWt_factor : ∀ (q : AffineLine2D → ℝ) (R : Finset AffineLine2D), R ⊆ T →
      bernoulliWt S q R = (∏ L ∈ K, (1 - q L)) * bernoulliWt T q R := fun q R hRT ↦ by
    have hdisj_KR : Disjoint K (T \ R) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset hdisjKT
    simp only [bernoulliWt, hSplit R hRT, Finset.prod_union hdisj_KR]; ring
  have hfilt_eq : ∀ q : AffineLine2D → ℝ,
      ∑ R ∈ S.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt S q R =
        (∏ L ∈ K, (1 - q L)) *
          ∑ R ∈ T.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt T q R := by
    intro q
    have hset : S.powerset.filter (fun R ↦ B ∈ maximalBands R) =
        T.powerset.filter (fun R ↦ B ∈ maximalBands R) := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨hRS, hBR⟩ ↦ ⟨fun L hLR ↦ Finset.mem_sdiff.mpr ⟨hRS hLR, fun hLK ↦
          Finset.disjoint_left.mp (disjoint_crossSet_of_mem_maximalBands hBR) hLK hLR⟩, hBR⟩,
        fun ⟨hRT, hBR⟩ ↦ ⟨hRT.trans hTS, hBR⟩⟩
    rw [hset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun R hR ↦
      hWt_factor q R (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)
  rw [hfilt_eq p, hfilt_eq p']
  have hexp_prod : Real.exp (tCross S p B / 2) * (∏ L ∈ K, (1 - p L)) ≤
      ∏ L ∈ K, (1 - p' L) := by
    have hprod_le : ∏ L ∈ K, (1 - p L) ≤ ∏ L ∈ K, ((1 - p' L) * Real.exp (-p L / 2)) :=
      Finset.prod_le_prod₀ (fun L hL ↦ sub_nonneg.mpr (hp L (hKS hL)).2)
        fun L hL ↦ one_sub_le_half_mul_exp (hp L (hKS hL)).1 (hp L (hKS hL)).2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
    have hsum_neg : ∑ L ∈ K, -p L / 2 = -(tCross S p B / 2) := by
      simp only [tCross, K, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum_neg] at hprod_le
    calc Real.exp (tCross S p B / 2) * ∏ L ∈ K, (1 - p L)
        ≤ Real.exp (tCross S p B / 2) *
            ((∏ L ∈ K, (1 - p' L)) * Real.exp (-(tCross S p B / 2))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = ∏ L ∈ K, (1 - p' L) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hK_nonneg : 0 ≤ ∏ L ∈ K, (1 - p' L) :=
    Finset.prod_nonneg fun L hL ↦ sub_nonneg.mpr (hp' L (hKS hL)).2
  let prodWt (R R' : Finset AffineLine2D) : ℝ :=
    (∏ L ∈ R', p' L) * (∏ L ∈ R \ R', p' L) * (∏ L ∈ T \ R, (1 - p L))
  have hprodWt_nn : ∀ {R R'}, R' ⊆ R → R ⊆ T → 0 ≤ prodWt R R' := by
    intro R R' hR'R hRT
    exact mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun L hL ↦ (hp' L (hTS (hRT (hR'R hL)))).1)
      (Finset.prod_nonneg fun L hL ↦ (hp' L (hTS (hRT (Finset.mem_sdiff.mp hL).1))).1))
      (Finset.prod_nonneg fun L hL ↦ sub_nonneg.mpr (hp L (hTS (Finset.mem_sdiff.mp hL).1)).2)
  have hR_step : ∀ R ∈ T.powerset.filter (fun R ↦ B ∈ maximalBands R),
      bernoulliWt T p R ≤
        16 * ∑ R' ∈ T.powerset.filter (fun R' ↦ B ∈ maximalBands R' ∧ R' ⊆ R), prodWt R R' := by
    intro R hR
    have hRT : R ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    have hBR : B ∈ maximalBands R := (Finset.mem_filter.mp hR).2
    obtain ⟨A, hAR, hAcard, hBA⟩ := exists_blocker_subset_of_mem_maximalBands hBR
    let g : Finset AffineLine2D → Finset AffineLine2D := fun V ↦ A ∪ V
    have hginj : Set.InjOn g (R \ A).powerset := fun V₁ h₁ V₂ h₂ heq ↦ by
      have hd₁ : Disjoint A V₁ := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁)) disjoint_sdiff_self_right
      have hd₂ : Disjoint A V₂ := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂)) disjoint_sdiff_self_right
      have := congrArg (fun s : Finset AffineLine2D ↦ s \ A) heq
      simpa [g, Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using this
    have hg_sub : (R \ A).powerset.image g ⊆
        T.powerset.filter (fun R' ↦ B ∈ maximalBands R' ∧ R' ⊆ R) := by
      intro R' hR'
      rcases Finset.mem_image.mp hR' with ⟨V, hV, rfl⟩
      have hVR : V ⊆ R \ A := Finset.mem_powerset.mp hV
      have hR'R : A ∪ V ⊆ R := Finset.union_subset hAR (hVR.trans Finset.sdiff_subset)
      have hB_mem : B ∈ maximalBands (A ∪ V) := by
        refine mem_maximalBands_of_blockers hBA
          (fun L hL ↦ Finset.mem_union_left _ (bot_mem_of_mem_maximalBands hBA hL))
          (fun L hL ↦ Finset.mem_union_left _ (top_mem_of_mem_maximalBands hBA hL))
          (fun L hL ↦ openSet_disjoint_carrier R hBR (hR'R hL)) ?_ ?_
        · by_cases hx : B.xLeft = ⊥
          · exact Or.inl hx
          · obtain ⟨L₁, hL₁, L₂, hL₂, hblk⟩ := exists_left_blocker_of_mem_maximalBands hBA hx
            exact Or.inr ⟨L₁, Finset.mem_union_left _ hL₁, L₂, Finset.mem_union_left _ hL₂, hblk⟩
        · by_cases hx : B.xRight = ⊤
          · exact Or.inl hx
          · obtain ⟨L₁, hL₁, L₂, hL₂, hblk⟩ := exists_right_blocker_of_mem_maximalBands hBA hx
            exact Or.inr ⟨L₁, Finset.mem_union_left _ hL₁, L₂, Finset.mem_union_left _ hL₂, hblk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hR'R.trans hRT), hB_mem, hR'R⟩
    have hsum_img : ∑ R' ∈ (R \ A).powerset.image g, prodWt R R' =
        (1 / 2 : ℝ) ^ A.card * bernoulliWt T p R := by
      rw [Finset.sum_image hginj]
      have hterm : ∀ V ∈ (R \ A).powerset, prodWt R (A ∪ V) =
          (∏ L ∈ A, p' L) * (∏ L ∈ T \ R, (1 - p L)) *
            ((∏ L ∈ V, p' L) * (∏ L ∈ (R \ A) \ V, p' L)) := fun V hV ↦ by
        have hdisjAV : Disjoint A V :=
          Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hV) disjoint_sdiff_self_right
        have hsdiff : R \ (A ∪ V) = (R \ A) \ V := by
          ext L; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        simp only [prodWt, Finset.prod_union hdisjAV, hsdiff]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_prod_mul_prod]
      have hp_double : ∏ L ∈ R \ A, (p' L + p' L) = ∏ L ∈ R \ A, p L :=
        Finset.prod_congr rfl fun L _ ↦ by dsimp [p']; ring
      have hpA : ∏ L ∈ A, p' L = (1 / 2 : ℝ) ^ A.card * ∏ L ∈ A, p L := by
        have hmul : ∀ L ∈ A, p' L = (1 / 2 : ℝ) * p L := fun L _ ↦ by dsimp [p']; ring
        rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const]
      have hdisjA : Disjoint A (R \ A) := disjoint_sdiff_self_right
      have hprodR : (∏ L ∈ A, p L) * (∏ L ∈ R \ A, p L) = ∏ L ∈ R, p L := by
        rw [← Finset.prod_union hdisjA, Finset.union_sdiff_of_subset hAR]
      rw [hp_double, hpA, bernoulliWt]
      linear_combination (1 / 2 : ℝ) ^ A.card * (∏ L ∈ T \ R, (1 - p L)) * hprodR
    have hle_sum : (1 / 2 : ℝ) ^ A.card * bernoulliWt T p R ≤
        ∑ R' ∈ T.powerset.filter (fun R' ↦ B ∈ maximalBands R' ∧ R' ⊆ R), prodWt R R' := by
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun R' hR' _ ↦
        hprodWt_nn (Finset.mem_filter.mp hR').2.2 hRT
    have hpow : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) ^ A.card := by
      have : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ A.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hAcard
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    have hnn_wt : 0 ≤ bernoulliWt T p R := bernoulliWt_nonneg (fun L hL ↦ hp L (hTS hL)) hRT
    have hmul_16 :
        (1 / 16 : ℝ) * bernoulliWt T p R ≤ (1 / 2 : ℝ) ^ A.card * bernoulliWt T p R :=
      mul_le_mul_of_nonneg_right hpow hnn_wt
    linarith
  have hT_bound : ∑ R ∈ T.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt T p R ≤
      16 * ∑ R' ∈ T.powerset.filter (fun R' ↦ B ∈ maximalBands R'), bernoulliWt T p' R' := by
    let FT := T.powerset.filter (fun R ↦ B ∈ maximalBands R)
    calc ∑ R ∈ FT, bernoulliWt T p R
        ≤ ∑ R ∈ FT, 16 * ∑ R' ∈ FT.filter (fun R' ↦ R' ⊆ R), prodWt R R' := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          have hsub : T.powerset.filter (fun R' ↦ B ∈ maximalBands R' ∧ R' ⊆ R) =
              FT.filter (fun R' ↦ R' ⊆ R) := by
            ext R'; simp only [FT, Finset.mem_filter]; tauto
          rw [← hsub]; exact hR_step R hR
      _ ≤ ∑ R ∈ T.powerset, 16 * ∑ R' ∈ FT.filter (fun R' ↦ R' ⊆ R), prodWt R R' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun R hR _ ↦
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun R' hR' ↦
              hprodWt_nn (Finset.mem_filter.mp hR').2 (Finset.mem_powerset.mp hR))
      _ = 16 * ∑ R ∈ T.powerset, ∑ R' ∈ FT.filter (fun R' ↦ R' ⊆ R), prodWt R R' := by
          rw [← Finset.mul_sum]
      _ = 16 * ∑ R' ∈ FT, ∑ R ∈ T.powerset.filter (fun R ↦ R' ⊆ R), prodWt R R' := by
          congr 1
          have hL : ∑ R ∈ T.powerset, ∑ R' ∈ FT.filter (fun R' ↦ R' ⊆ R), prodWt R R' =
              ∑ R ∈ T.powerset, ∑ R' ∈ FT, if R' ⊆ R then prodWt R R' else 0 :=
            Finset.sum_congr rfl fun R _ ↦ Finset.sum_filter _ _
          have hR : ∑ R' ∈ FT, ∑ R ∈ T.powerset.filter (fun R ↦ R' ⊆ R), prodWt R R' =
              ∑ R' ∈ FT, ∑ R ∈ T.powerset, if R' ⊆ R then prodWt R R' else 0 :=
            Finset.sum_congr rfl fun R' _ ↦ Finset.sum_filter _ _
          rw [hL, hR, Finset.sum_comm]
      _ = 16 * ∑ R' ∈ FT, bernoulliWt T p' R' := by
          congr 1
          refine Finset.sum_congr rfl fun R' hR' ↦ ?_
          have hR'T : R' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hR').1
          let h : Finset AffineLine2D → Finset AffineLine2D := fun V ↦ R' ∪ V
          have h_bij : T.powerset.filter (fun R ↦ R' ⊆ R) = (T \ R').powerset.image h := by
            ext R
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
            refine ⟨fun ⟨hRT, hR'R⟩ ↦ ⟨R \ R', Finset.sdiff_subset_sdiff hRT subset_rfl,
                Finset.union_sdiff_of_subset hR'R⟩, ?_⟩
            rintro ⟨V, hV, rfl⟩
            exact ⟨Finset.union_subset hR'T (hV.trans Finset.sdiff_subset),
              Finset.subset_union_left⟩
          have h_inj : Set.InjOn h (T \ R').powerset := fun V₁ h₁ V₂ h₂ heq ↦ by
            have hd₁ : Disjoint R' V₁ := Finset.disjoint_of_subset_right
              (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁)) disjoint_sdiff_self_right
            have hd₂ : Disjoint R' V₂ := Finset.disjoint_of_subset_right
              (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂)) disjoint_sdiff_self_right
            have := congrArg (fun s : Finset AffineLine2D ↦ s \ R') heq
            simpa [h, Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
              this
          rw [h_bij, Finset.sum_image h_inj]
          have hterm : ∀ V ∈ (T \ R').powerset, prodWt (R' ∪ V) R' =
              (∏ L ∈ R', p' L) * ((∏ L ∈ V, p' L) * (∏ L ∈ (T \ R') \ V, (1 - p L))) :=
            fun V hV ↦ by
              have hd : Disjoint R' V := Finset.disjoint_of_subset_right
                (Finset.mem_powerset.mp hV) disjoint_sdiff_self_right
              have hs1 : (R' ∪ V) \ R' = V := Finset.union_sdiff_cancel_left hd
              have hs2 : T \ (R' ∪ V) = (T \ R') \ V := by
                ext L; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
              simp only [prodWt, hs1, hs2]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_prod_mul_prod]
          have hs3 : ∏ L ∈ T \ R', (p' L + (1 - p L)) = ∏ L ∈ T \ R', (1 - p' L) :=
            Finset.prod_congr rfl fun L _ ↦ by dsimp [p']; ring
          rw [hs3, bernoulliWt]
  have hLHS_nn : 0 ≤ ∑ R ∈ T.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt T p R :=
    Finset.sum_nonneg fun R hR ↦
      bernoulliWt_nonneg (fun L hL ↦ hp L (hTS hL))
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)
  have h1 := mul_le_mul hexp_prod hT_bound hLHS_nn hK_nonneg
  linarith

private lemma exists_clarkson_sample [DecidableEq AffineLine2D]
    (S : Finset AffineLine2D) (p : AffineLine2D → ℝ)
    (hp : ∀ L ∈ S, 0 ≤ p L ∧ p L ≤ 1) :
    ∃ R ∈ S.powerset, 0 < bernoulliWt S p R ∧
      ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤ 128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 := by
  classical
  let p' : AffineLine2D → ℝ := fun L ↦ p L / 2
  have hp' : ∀ L ∈ S, 0 ≤ p' L ∧ p' L ≤ 1 := fun L hL ↦ by
    dsimp [p']; constructor <;> linarith [(hp L hL).1, (hp L hL).2]
  let Cand : Finset PlanarBand := S.powerset.biUnion maximalBands
  have hLHS_eq :
      ∑ R ∈ S.powerset, bernoulliWt S p R * ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) =
        ∑ B ∈ Cand, Real.exp (tCross S p B / 2) *
          ∑ R ∈ S.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt S p R := by
    have hsub : ∀ R ∈ S.powerset,
        ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) =
          ∑ B ∈ Cand, if B ∈ maximalBands R then Real.exp (tCross S p B / 2) else 0 :=
      fun R hR ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext B; simp only [Cand, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h ↦ ⟨⟨R, hR, h⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
    calc ∑ R ∈ S.powerset, bernoulliWt S p R * ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2)
        = ∑ R ∈ S.powerset, ∑ B ∈ Cand,
            if B ∈ maximalBands R then bernoulliWt S p R * Real.exp (tCross S p B / 2) else 0 :=
          Finset.sum_congr rfl fun R hR ↦ by
            rw [hsub R hR, Finset.mul_sum]
            exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> ring
      _ = ∑ B ∈ Cand, ∑ R ∈ S.powerset,
            if B ∈ maximalBands R then bernoulliWt S p R * Real.exp (tCross S p B / 2) else 0 :=
          Finset.sum_comm
      _ = ∑ B ∈ Cand, Real.exp (tCross S p B / 2) *
            ∑ R ∈ S.powerset.filter (fun R ↦ B ∈ maximalBands R), bernoulliWt S p R :=
          Finset.sum_congr rfl fun B _ ↦ by
            rw [Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> ring
  have hRHS_eq :
      ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((maximalBands R').card : ℝ) =
        ∑ B ∈ Cand, ∑ R' ∈ S.powerset.filter (fun R' ↦ B ∈ maximalBands R'),
          bernoulliWt S p' R' := by
    have hcard : ∀ R' ∈ S.powerset, ((maximalBands R').card : ℝ) =
        ∑ B ∈ Cand, if B ∈ maximalBands R' then (1 : ℝ) else 0 := fun R' hR' ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext B; simp only [Cand, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨⟨R', hR', h⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
    calc ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((maximalBands R').card : ℝ)
        = ∑ R' ∈ S.powerset, ∑ B ∈ Cand,
            if B ∈ maximalBands R' then bernoulliWt S p' R' else 0 :=
          Finset.sum_congr rfl fun R' hR' ↦ by
            rw [hcard R' hR', Finset.mul_sum]
            exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> ring
      _ = ∑ B ∈ Cand, ∑ R' ∈ S.powerset,
            if B ∈ maximalBands R' then bernoulliWt S p' R' else 0 := Finset.sum_comm
      _ = ∑ B ∈ Cand, ∑ R' ∈ S.powerset.filter (fun R' ↦ B ∈ maximalBands R'),
            bernoulliWt S p' R' :=
          Finset.sum_congr rfl fun B _ ↦ (Finset.sum_filter _ _).symm
  have hCS : ∑ R ∈ S.powerset,
      bernoulliWt S p R * ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤
      16 * ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((maximalBands R').card : ℝ) := by
    rw [hLHS_eq, hRHS_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun B _ ↦ clarkson_shor_single_band S p hp B
  have hRHS_bound :
      16 * ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((maximalBands R').card : ℝ) ≤
        128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 := by
    have hle1 : ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((maximalBands R').card : ℝ) ≤
        4 * ∑ R' ∈ S.powerset, bernoulliWt S p' R' * ((R'.card : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun R' hR' ↦ ?_
      have hw : 0 ≤ bernoulliWt S p' R' := bernoulliWt_nonneg hp' (Finset.mem_powerset.mp hR')
      have hc : ((maximalBands R').card : ℝ) ≤ 4 * ((R'.card : ℝ) + 1) ^ 2 := by
        exact_mod_cast card_maximalBands_le_four_mul R'
      nlinarith
    have hle2 := bernoulli_card_add_one_sq S p' hp'
    have hsum_p' : ∑ L ∈ S, p' L = (∑ L ∈ S, p L) / 2 := by simp [p', Finset.sum_div]
    linarith [hsum_p' ▸ hle2]
  have hExp : ∑ R ∈ S.powerset,
      bernoulliWt S p R * ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤
      128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 := hCS.trans hRHS_bound
  let Ppos := S.powerset.filter fun R ↦ 0 < bernoulliWt S p R
  have hPpos_sum : ∑ R ∈ Ppos, bernoulliWt S p R = 1 := by
    have hsub : ∀ R ∈ S.powerset, bernoulliWt S p R =
        if 0 < bernoulliWt S p R then bernoulliWt S p R else 0 := fun R hR ↦ by
      split_ifs with hpos
      · rfl
      · exact le_antisymm (not_lt.mp hpos) (bernoulliWt_nonneg hp (Finset.mem_powerset.mp hR))
    rw [← sum_bernoulliWt_eq_one S p, Finset.sum_filter]
    exact (Finset.sum_congr rfl hsub).symm
  have hPpos_exp : ∑ R ∈ Ppos, bernoulliWt S p R *
      ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤
      128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun R hR _ ↦ mul_nonneg (bernoulliWt_nonneg hp (Finset.mem_powerset.mp hR))
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hExp
  by_contra hno
  push Not at hno
  have hlt : 128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 <
      ∑ R ∈ Ppos, bernoulliWt S p R * ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) := by
    calc 128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2
        = ∑ R ∈ Ppos, bernoulliWt S p R * (128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2) := by
          rw [← Finset.sum_mul, hPpos_sum, one_mul]
      _ < ∑ R ∈ Ppos, bernoulliWt S p R *
            ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) := by
          refine Finset.sum_lt_sum (fun R hR ↦ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hno R (Finset.mem_filter.mp hR).1
              (Finset.mem_filter.mp hR).2).le (Finset.mem_filter.mp hR).2.le
          · have hne : Ppos.Nonempty := by
              by_contra hem
              rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hPpos_sum
              linarith
            obtain ⟨R₀, hR₀⟩ := hne
            exact ⟨R₀, hR₀, mul_lt_mul_of_pos_left
              (hno R₀ (Finset.mem_filter.mp hR₀).1 (Finset.mem_filter.mp hR₀).2)
              (Finset.mem_filter.mp hR₀).2⟩
  linarith

private lemma tCross_eq_of_bernoulliWt_pos [DecidableEq AffineLine2D]
    {S R : Finset AffineLine2D} {w : AffineLine2D → ℝ}
    {r W : ℝ} (hW : 0 < W) (hw : ∀ L ∈ S, 0 ≤ w L) (hr : 0 ≤ r)
    (hR_pos : 0 < bernoulliWt S (fun L ↦ min 1 (r * w L / W)) R)
    {B : PlanarBand} (hBR : B ∈ maximalBands R) :
    tCross S (fun L ↦ min 1 (r * w L / W)) B = r * (∑ L ∈ crossSet S B, w L) / W := by
  classical
  let p : AffineLine2D → ℝ := fun L ↦ min 1 (r * w L / W)
  have hp_eq : ∀ L ∈ crossSet S B, p L = r * w L / W := fun L hL ↦ by
    have hLS : L ∈ S := (Finset.mem_filter.mp hL).1
    have hL_notR : L ∉ R := fun hLR ↦
      Finset.disjoint_left.mp (disjoint_crossSet_of_mem_maximalBands hBR) hL hLR
    have hne : 1 - p L ≠ 0 := fun hzero ↦ by
      have hmem : L ∈ S \ R := Finset.mem_sdiff.mpr ⟨hLS, hL_notR⟩
      have hprod0 : ∏ x ∈ S \ R, (1 - p x) = 0 := Finset.prod_eq_zero hmem hzero
      have hwt0 : bernoulliWt S p R = 0 := by rw [bernoulliWt, hprod0, mul_zero]
      linarith
    have hp_le : p L ≤ 1 := min_le_left _ _
    have hp_lt : p L < 1 := lt_of_le_of_ne hp_le fun h1 ↦ hne (by linarith)
    exact min_eq_right (not_lt.mp fun hgt ↦ hp_lt.ne (min_eq_left hgt.le))
  have _ := hw; have _ := hr; have _ := hW
  rw [tCross, Finset.sum_congr rfl hp_eq, ← Finset.sum_div, ← Finset.mul_sum]

private lemma exists_cutting_stageB (S : Finset AffineLine2D) (w : AffineLine2D → ℝ)
    (hw : ∀ L ∈ S, 0 ≤ w L) (hW : 0 < ∑ L ∈ S, w L) {u : ℝ} (hu : 1 ≤ u) :
    ∃ C : Finset PlanarBand,
      (C.card : ℝ) ≤ 2359296 * u ^ 3 ∧
      (∀ B ∈ C, B.openSet.Nonempty) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ∃ B ∈ C, p ∈ B.closedSet) ∧
      (∀ B ∈ C,
        ∑ L ∈ @Finset.filter _ (fun L ↦ L.Crosses B.openSet) (Classical.decPred _) S, w L ≤
          (∑ L ∈ S, w L) / u) := by
  classical
  let W := ∑ L ∈ S, w L
  let k := Nat.log 2 (Nat.ceil u)
  let r : ℝ := 8 * u * ((k : ℝ) + 12)
  have hr_pos : 0 < r := by positivity
  let p : AffineLine2D → ℝ := fun L ↦ min 1 (r * w L / W)
  have hp : ∀ L ∈ S, 0 ≤ p L ∧ p L ≤ 1 := fun L hL ↦
    ⟨le_min zero_le_one (div_nonneg (mul_nonneg hr_pos.le (hw L hL)) hW.le), min_le_left _ _⟩
  obtain ⟨R, hRS, hR_pos, hR_sum⟩ := exists_clarkson_sample S p hp
  have hμ_le : ∑ L ∈ S, p L ≤ r := calc
    ∑ L ∈ S, p L ≤ ∑ L ∈ S, r * w L / W := Finset.sum_le_sum fun L _ ↦ min_le_right _ _
    _ = r * (∑ L ∈ S, w L) / W := by rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = r := by dsimp [W]; field_simp
  have hr2 : (2 : ℝ) ≤ r := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h128 : ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤ 128 * r ^ 2 := by
    have hnn : 0 ≤ 1 + (∑ L ∈ S, p L) / 2 :=
      add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun L hL ↦ (hp L hL).1) (by norm_num))
    exact hR_sum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (by linarith) 2)
      (by norm_num))
  have hceil_nz : Nat.ceil u ≠ 0 := by
    have : 1 ≤ Nat.ceil u := Nat.one_le_ceil_iff.mpr (by linarith); omega
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * u := by
    have hnat : 2 ^ k ≤ Nat.ceil u := Nat.pow_log_le_self 2 hceil_nz
    have hlt : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (by exact_mod_cast hnat : (2 : ℝ) ^ k ≤ Nat.ceil u) |>.trans (by linarith)
  have hu_lt : u ≤ 2 * (2 : ℝ) ^ k := by
    have hlt : Nat.ceil u < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have h1 : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
    have h2 : ((Nat.ceil u : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at h2
    linarith
  have hk12_le : ((k : ℝ) + 12) ^ 2 ≤ 144 * (2 : ℝ) ^ k := by
    exact_mod_cast add_twelve_sq_le k
  have h128_u3 : 128 * r ^ 2 ≤ 2359296 * u ^ 3 := calc
    128 * r ^ 2 = 8192 * u ^ 2 * ((k : ℝ) + 12) ^ 2 := by dsimp [r]; ring
    _ ≤ 8192 * u ^ 2 * (144 * (2 : ℝ) ^ k) := by gcongr
    _ ≤ 8192 * u ^ 2 * (144 * (2 * u)) := by gcongr
    _ = 2359296 * u ^ 3 := by ring
  have h128_exp : 128 * r ^ 2 ≤ Real.exp (r / (2 * u)) := by
    have hpow : 128 * r ^ 2 ≤ (2 : ℝ) ^ (4 * k + 48) := calc
      128 * r ^ 2 = 8192 * u ^ 2 * ((k : ℝ) + 12) ^ 2 := by dsimp [r]; ring
      _ ≤ 8192 * (2 * (2 : ℝ) ^ k) ^ 2 * (144 * (2 : ℝ) ^ k) := by gcongr
      _ = 4718592 * ((2 : ℝ) ^ k) ^ 3 := by ring
      _ = 4718592 * (2 : ℝ) ^ (3 * k) := by rw [← pow_mul, mul_comm k 3]
      _ ≤ (2 : ℝ) ^ 23 * (2 : ℝ) ^ (3 * k) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (23 + 3 * k) := (pow_add 2 23 (3 * k)).symm
      _ ≤ (2 : ℝ) ^ (4 * k + 48) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hru_eq : r / (2 * u) = ((4 * k + 48 : ℕ) : ℝ) := by
      have hu_ne : u ≠ 0 := by linarith
      dsimp [r]; push_cast; field_simp; ring
    rw [hru_eq]
    exact hpow.trans (two_pow_le_exp (4 * k + 48))
  refine ⟨maximalBands R, ?_, fun B hB ↦ openSet_nonempty_of_mem_maximalBands R hB,
    mem_closedSet_maximalBands R, fun B hB ↦ ?_⟩
  · calc ((maximalBands R).card : ℝ)
        = ∑ _B ∈ maximalBands R, (1 : ℝ) := by simp
      _ ≤ ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) :=
          Finset.sum_le_sum fun B _ ↦ by
            have : 0 ≤ tCross S p B / 2 := div_nonneg
              (Finset.sum_nonneg fun L hL ↦ (hp L (Finset.filter_subset _ _ hL)).1) (by norm_num)
            linarith [Real.add_one_le_exp (tCross S p B / 2)]
      _ ≤ 128 * r ^ 2 := h128
      _ ≤ 2359296 * u ^ 3 := h128_u3
  · have hexp_B : Real.exp (tCross S p B / 2) ≤ Real.exp (r / (2 * u)) :=
      (Finset.single_le_sum (f := fun B' ↦ Real.exp (tCross S p B' / 2))
        (fun _ _ ↦ (Real.exp_pos _).le) hB).trans (h128.trans h128_exp)
    have ht_le : tCross S p B ≤ r / u := by
      have := Real.exp_le_exp.mp hexp_B
      have hu_pos : 0 < u := by linarith
      nlinarith [show r / (2 * u) = (r / u) / 2 by ring]
    have ht_eq := tCross_eq_of_bernoulliWt_pos hW hw hr_pos.le hR_pos hB
    have hmul : r * (∑ L ∈ crossSet S B, w L) / W ≤ r / u := ht_eq ▸ ht_le
    rw [div_le_div_iff₀ hW (by linarith)] at hmul
    rw [show (@Finset.filter _ (fun L ↦ L.Crosses B.openSet) (Classical.decPred _) S) =
      crossSet S B from rfl, le_div_iff₀ (by linarith : 0 < u)]
    nlinarith

/-- Universal constant factor in `Convex.exists_weighted_planarLineCutting`. -/
def cuttingConst : ℕ := 10 ^ 11

/-- Definitional value of `Convex.cuttingConst`. -/
@[simp]
theorem cuttingConst_def : cuttingConst = 10 ^ 11 := by rfl

/-- **Weighted planar `(1/s)`-cutting**: for any finite set `S` of non-vertical lines,
nonnegative weight function `w`, and parameter `s ≥ 1`, there exists a cover `C` of `ℝ²` by
`≤ cuttingConst * s^2` closed planar bands, each with nonempty open interior and crossing weight
`∑_{L ∈ S, L crosses B°} w L ≤ (∑_{L ∈ S} w L) / s`. -/
theorem exists_weighted_planarLineCutting (S : Finset AffineLine2D) (w : AffineLine2D → ℝ)
    (hw : ∀ L ∈ S, 0 ≤ w L) {s : ℝ} (hs : 1 ≤ s) :
    ∃ C : Finset PlanarBand,
      (C.card : ℝ) ≤ (cuttingConst : ℝ) * s ^ 2 ∧
      (∀ B ∈ C, B.openSet.Nonempty) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ∃ B ∈ C, p ∈ B.closedSet) ∧
      (∀ B ∈ C,
        ∑ L ∈ @Finset.filter _ (fun L ↦ L.Crosses B.openSet) (Classical.decPred _) S, w L ≤
          (∑ L ∈ S, w L) / s) := by
  classical
  let W : ℝ := ∑ L ∈ S, w L
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nn with hW0 | hW
  · let B₀ : PlanarBand := ⟨none, none, ⊥, ⊤⟩
    refine ⟨{B₀}, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, cuttingConst_def, Nat.cast_pow,
        Nat.cast_ofNat]
      nlinarith [sq_nonneg s]
    · intro B hB; rw [Finset.mem_singleton.mp hB]
      exact ⟨0, (PlanarBand.mem_openSet_iff B₀ 0).mpr
        ⟨WithBot.bot_lt_coe _, WithTop.coe_lt_top _, by simp [B₀], by simp [B₀]⟩⟩
    · intro p
      exact ⟨B₀, Finset.mem_singleton_self _, (PlanarBand.mem_closedSet_iff B₀ p).mpr
        ⟨bot_le, le_top, by simp [B₀], by simp [B₀]⟩⟩
    · intro B _
      have hw0 : ∀ L ∈ S, w L = 0 := fun L hL ↦
        (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm L hL
      have hsum0 : ∑ L ∈ S with L.Crosses B.openSet, w L = 0 :=
        Finset.sum_eq_zero fun L hL ↦ hw0 L (Finset.filter_subset _ _ hL)
      rw [hsum0, show (∑ L ∈ S, w L) = W by rfl, ← hW0, zero_div]
  · let rA : ℝ := 16 * s
    let p : AffineLine2D → ℝ := fun L ↦ min 1 (rA * w L / W)
    have hrA_pos : 0 < rA := by positivity
    have hp : ∀ L ∈ S, 0 ≤ p L ∧ p L ≤ 1 := fun L hL ↦
      ⟨le_min zero_le_one (div_nonneg (mul_nonneg hrA_pos.le (hw L hL)) hW.le), min_le_left _ _⟩
    obtain ⟨R, _, hR_pos, hR_sum⟩ := exists_clarkson_sample S p hp
    have hμ_le : ∑ L ∈ S, p L ≤ 16 * s := calc
      ∑ L ∈ S, p L ≤ ∑ L ∈ S, rA * w L / W := Finset.sum_le_sum fun L _ ↦ min_le_right _ _
      _ = rA * W / W := by rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = 16 * s := by dsimp [rA]; field_simp
    have hR_bound : ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) ≤ 10368 * s ^ 2 := by
      have hnn : 0 ≤ 1 + (∑ L ∈ S, p L) / 2 :=
        add_nonneg zero_le_one
          (div_nonneg (Finset.sum_nonneg fun L hL ↦ (hp L hL).1) (by norm_num))
      calc ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2)
          ≤ 128 * (1 + (∑ L ∈ S, p L) / 2) ^ 2 := hR_sum
        _ ≤ 128 * (9 * s) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hnn (by linarith) 2) (by norm_num)
        _ = 10368 * s ^ 2 := by ring
    let WB (B : PlanarBand) : ℝ := ∑ L ∈ crossSet S B, w L
    let tB (B : PlanarBand) : ℝ := s * WB B / W
    have htB_nn (B : PlanarBand) : 0 ≤ tB B :=
      div_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun L hL ↦ hw L (Finset.filter_subset _ _ hL))) hW.le
    have hper_B : ∀ B ∈ maximalBands R, ∃ FB : Finset PlanarBand,
        (FB.card : ℝ) ≤ 7077888 * (1 + tB B) ^ 3 ∧
        (∀ B' ∈ FB, B'.openSet.Nonempty) ∧
        (∀ q ∈ B.closedSet, ∃ B' ∈ FB, q ∈ B'.closedSet) ∧
        (∀ B' ∈ FB, ∑ L ∈ S with L.Crosses B'.openSet, w L ≤ W / s) := by
      intro B hBR
      by_cases ht1 : tB B ≤ 1
      · refine ⟨{B}, ?_, ?_, ?_, ?_⟩
        · have h1t : (1 : ℝ) ≤ (1 + tB B) ^ 3 := one_le_pow₀ (by linarith [htB_nn B])
          simp only [Finset.card_singleton, Nat.cast_one]; linarith
        · intro B' hB'; rw [Finset.mem_singleton.mp hB']
          exact openSet_nonempty_of_mem_maximalBands R hBR
        · intro q hq; exact ⟨B, Finset.mem_singleton_self _, hq⟩
        · intro B' hB'; rw [Finset.mem_singleton.mp hB']
          have hdiv : WB B ≤ W / s := by
            have : s * WB B / W ≤ 1 := ht1
            rw [div_le_iff₀ hW] at this
            exact (le_div_iff₀ (by positivity : 0 < s)).mpr (by linarith)
          exact hdiv
      · have ht_gt : 1 < tB B := lt_of_not_ge ht1
        have hWB_pos : 0 < WB B := by
          by_contra hle; push Not at hle
          have : tB B ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hW.le
          linarith
        obtain ⟨CB, hCB_card, _, hCB_cov, hCB_wt⟩ :=
          exists_cutting_stageB (crossSet S B) w (fun L hL ↦ hw L (Finset.filter_subset _ _ hL))
            hWB_pos ht_gt.le
        let FB := (CB.biUnion (interBands B)).filter fun B' ↦ B'.openSet.Nonempty
        refine ⟨FB, ?_, fun B' hB' ↦ (Finset.mem_filter.mp hB').2,
          fun q hq ↦ ?_, fun B' hB' ↦ ?_⟩
        · have hcard : FB.card ≤ ∑ B₂ ∈ CB, (interBands B B₂).card :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_biUnion_le
          have hcard3 : (FB.card : ℝ) ≤ 3 * (CB.card : ℝ) := by
            have : FB.card ≤ ∑ _B₂ ∈ CB, 3 :=
              hcard.trans (Finset.sum_le_sum fun B₂ _ ↦ card_interBands_le B B₂)
            exact_mod_cast this.trans_eq (by simp [mul_comm])
          have hpow3 : tB B ^ 3 ≤ (1 + tB B) ^ 3 := pow_le_pow_left₀ (htB_nn B) (by linarith) 3
          linarith [show 3 * (2359296 * tB B ^ 3) ≤ 7077888 * (1 + tB B) ^ 3 by linarith]
        · obtain ⟨B₂, hB₂, B', hB'_mem, hne', _, hq'⟩ :=
            exists_mem_interBands_openSet_nonempty (openSet_nonempty_of_mem_maximalBands R hBR)
              hCB_cov hq
          exact ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B₂, hB₂, hB'_mem⟩, hne'⟩, hq'⟩
        · obtain ⟨B₂, hB₂, hB'_mem⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hB').1
          have hsub_open := openSet_subset_inter_of_mem_interBands B B₂ B' hB'_mem
          have hsub_cross : (S.filter fun L ↦ L.Crosses B'.openSet) ⊆
              ((crossSet S B).filter fun L ↦ L.Crosses B₂.openSet) := by
            intro L hL
            rcases Finset.mem_filter.mp hL with ⟨hLS, hcr⟩
            obtain ⟨x, hxL, hxB'⟩ := (AffineLine2D.crosses_iff _ _).mp hcr
            have hx12 := hsub_open hxB'
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hLS, (AffineLine2D.crosses_iff _ _).mpr ⟨x, hxL, hx12.1⟩⟩,
                (AffineLine2D.crosses_iff _ _).mpr ⟨x, hxL, hx12.2⟩⟩
          have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub_cross fun L hL _ ↦
            hw L (Finset.filter_subset _ _ (Finset.filter_subset _ _ hL))
          have hWB_eq : WB B / tB B = W / s := by
            have hs0 : s ≠ 0 := by linarith
            have hWB0 : WB B ≠ 0 := hWB_pos.ne'
            have hW0' : W ≠ 0 := hW.ne'
            dsimp [tB]; field_simp
          exact hle_sum.trans ((hCB_wt B₂ hB₂).trans_eq hWB_eq)
    let FB : PlanarBand → Finset PlanarBand := fun B ↦
      if h : B ∈ maximalBands R then (hper_B B h).choose else ∅
    let C : Finset PlanarBand := (maximalBands R).biUnion FB
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · have hcardC : (C.card : ℝ) ≤ ∑ B ∈ maximalBands R, ((FB B).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : C.card ≤ ∑ B ∈ maximalBands R, (FB B).card)
      have hsum_FB : ∑ B ∈ maximalBands R, ((FB B).card : ℝ) ≤
          7077888 * ∑ B ∈ maximalBands R, (1 + tB B) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun B hBR ↦ ?_
        simp only [FB, hBR, ↓reduceDIte]
        exact (hper_B B hBR).choose_spec.1
      have hexp_tB : ∑ B ∈ maximalBands R, (1 + tB B) ^ 3 ≤
          ∑ B ∈ maximalBands R, Real.exp (tCross S p B / 2) := by
        refine Finset.sum_le_sum fun B hBR ↦ ?_
        have ht_eq : tCross S p B / 2 = 8 * tB B := by
          rw [tCross_eq_of_bernoulliWt_pos hW hw hrA_pos.le hR_pos hBR]; dsimp [rA, tB]; ring
        rw [ht_eq]; exact one_add_cube_le_exp (htB_nn B)
      calc (C.card : ℝ) ≤ 7077888 * (10368 * s ^ 2) :=
            hcardC.trans (hsum_FB.trans (mul_le_mul_of_nonneg_left
              (hexp_tB.trans hR_bound) (by norm_num)))
        _ = 73383542784 * s ^ 2 := by ring
        _ ≤ (cuttingConst : ℝ) * s ^ 2 := by
            simp only [cuttingConst_def, Nat.cast_pow, Nat.cast_ofNat]
            gcongr; norm_num
    · intro B' hB'
      rcases Finset.mem_biUnion.mp hB' with ⟨B, hBR, hB'F⟩
      simp only [FB, hBR, ↓reduceDIte] at hB'F
      exact (hper_B B hBR).choose_spec.2.1 B' hB'F
    · intro q
      obtain ⟨B, hBR, hqB⟩ := mem_closedSet_maximalBands R q
      obtain ⟨B', hB'F, hqB'⟩ := (hper_B B hBR).choose_spec.2.2.1 q hqB
      exact ⟨B', Finset.mem_biUnion.mpr ⟨B, hBR, by simp only [FB, hBR, ↓reduceDIte]; exact hB'F⟩,
        hqB'⟩
    · intro B' hB'
      rcases Finset.mem_biUnion.mp hB' with ⟨B, hBR, hB'F⟩
      simp only [FB, hBR, ↓reduceDIte] at hB'F
      exact (hper_B B hBR).choose_spec.2.2.2 B' hB'F

end PlanarCutting

end Convex

end


