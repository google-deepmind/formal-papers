module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory

import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import PaperLib.Probability.FunctionalLimit.MarginalConvergence
import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Barrier Alternating Reflection and Wiener Barrier-Endpoint Law

This module establishes the Siegmund–Lévy alternating two-barrier reflection principle for
symmetric nearest-neighbor lattice walks and passes to the continuum limit via Donsker's
invariance principle to obtain the exact joint law of `(‖γ‖, |γ 1|)` under standard Wiener
measure on `C(unitInterval, ℝ)`:

1. **Finite-lattice two-barrier alternating reflection
   (`ProbabilityTheory.card_binaryWalkPos_end_and_forall_abs_lt`,
   `ProbabilityTheory.real_card_binaryWalkPos_end_and_forall_abs_lt`)**:
   iterated post-hitting suffix reflection and pathwise alternating telescoping on `Fin n → Bool`
   express `#({ε : Fin n → Bool | S_n(ε) = y ∧ ∀ j ≤ n, |S_j(ε)| < M})` as
   `∑_{k = -n}^n (-1)^|k| #{ε | S_n(ε) = 2 * k * M + y}` for every `1 ≤ M` and `|y| < M`.
2. **Exact two-barrier formula for standard Wiener measure
   (`ProbabilityTheory.stdWienerMeasure_norm_le_and_abs_eval_one_le`)**:
   Donsker weak convergence of Rademacher polygonal walks paired with Hoeffding sub-Gaussian
   domination proves that for all `0 < ε < x`,
   `(stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x ∧ |γ 1| ≤ ε}` equals
   `∑' k : ℤ, (-1)^k * (gaussianReal 0 1).real (Set.Icc (2 * k * x - ε) (2 * k * x + ε))`.
3. **Domain-authentic `[Nontrivial]` witnesses
   (`ProbabilityTheory.exists_twoBarrierReflection_witness`)**:
   concrete lattice reflection realization (`n = 2, M = 1, y = 0`) together with strict
   positivity and proper sub-unit probability on `C(unitInterval, ℝ)` under `stdWienerMeasure`,
   and sharp collapse at radius `0`.

## Main declarations

* `ProbabilityTheory.card_binaryWalkPos_end_and_forall_abs_lt`
* `ProbabilityTheory.real_card_binaryWalkPos_end_and_forall_abs_lt`
* `ProbabilityTheory.stdWienerMeasure_norm_le_and_abs_eval_one_le`
* `ProbabilityTheory.exists_twoBarrierReflection_witness`

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Lattice Two-Barrier Alternating Reflection Identity -/

section LatticeTwoBarrierReflection

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_eq_pow_natAbs (k : ℤ) : (-1 : ℝ) ^ k = (-1 : ℝ) ^ k.natAbs := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    exact zpow_natCast (-1 : ℝ) k.natAbs
  · conv_lhs => rw [h]
    rw [neg_one_zpow_neg, zpow_natCast]

private lemma norm_neg_one_zpow (k : ℤ) : ‖(-1 : ℝ) ^ k‖ = 1 := by
  rw [Real.norm_eq_abs, neg_one_zpow_eq_pow_natAbs, abs_pow, abs_neg, abs_one, one_pow]

/-- Monotone barrier-visit predicate on `[s, n]` for `f : ℕ → ℤ`. -/
private def HitsSubseqFrom (f : ℕ → ℤ) : ℕ → ℕ → List ℤ → Prop
  | _, _, [] => True
  | s, n, b :: bs => ∃ t ∈ Finset.Icc s n, f t = b ∧ HitsSubseqFrom f t n bs

private noncomputable instance instDecidableHitsSubseqFrom (f : ℕ → ℤ) (s n : ℕ) (bs : List ℤ) :
    Decidable (HitsSubseqFrom f s n bs) :=
  Classical.propDecidable _

private def twoLevelList (a b : ℤ) : ℕ → List ℤ
  | 0 => []
  | r + 1 => a :: twoLevelList b a r

private def twoLevelTarget (a b z : ℤ) : ℕ → ℤ
  | 0 => z
  | r + 1 => twoLevelTarget (2 * a - b) a (2 * a - z) r

private lemma map_twoLevelList (a b : ℤ) :
    ∀ r : ℕ, (twoLevelList b a r).map (fun c ↦ 2 * a - c) = twoLevelList (2 * a - b) a r
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
      simp only [twoLevelList, List.map_cons, show 2 * a - a = a by ring, map_twoLevelList a b r]

private lemma twoLevelTarget_eq (a b z : ℤ) :
    ∀ r : ℕ, twoLevelTarget a b z r =
      if Even r then z + (r : ℤ) * (a - b) else ((r : ℤ) + 1) * a - ((r : ℤ) - 1) * b - z
  | 0 => by simp [twoLevelTarget]
  | r + 1 => by
      rw [twoLevelTarget, twoLevelTarget_eq (2 * a - b) a (2 * a - z) r]
      by_cases hr : Even r
      · have hodd : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
        simp only [hr, hodd, ↓reduceIte]; push_cast; ring
      · have hev : Even (r + 1) := by rwa [Nat.even_add_one]
        simp only [hr, hev, ↓reduceIte]; push_cast; ring

private lemma hitsSubseqFrom_mono_start {f : ℕ → ℤ} {s₁ s₂ n : ℕ} (hs : s₁ ≤ s₂) :
    ∀ {bs : List ℤ}, HitsSubseqFrom f s₂ n bs → HitsSubseqFrom f s₁ n bs
  | [], _ => trivial
  | _ :: _, ⟨t, ht, hft, hrest⟩ =>
      ⟨t, Finset.mem_Icc.mpr ⟨hs.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩,
        hft, hrest⟩

private lemma hitsSubseqFrom_reflect_after {f g : ℕ → ℤ} {a : ℤ} {τ n : ℕ}
    (hfg : ∀ t, τ ≤ t → g t = 2 * a - f t) :
    ∀ {s : ℕ} {bs : List ℤ}, τ ≤ s → HitsSubseqFrom f s n bs →
      HitsSubseqFrom g s n (bs.map (fun c ↦ 2 * a - c))
  | _, [], _, _ => trivial
  | _, _ :: _, hτs, ⟨t, ht, hft, hrest⟩ => by
      have hst : τ ≤ t := hτs.trans (Finset.mem_Icc.mp ht).1
      exact ⟨t, ht, by rw [hfg t hst, hft], hitsSubseqFrom_reflect_after hfg hst hrest⟩

private lemma hitsSubseqFrom_reflect_back {f g : ℕ → ℤ} {a : ℤ} {τ n : ℕ}
    (hfg : ∀ t, τ ≤ t → g t = 2 * a - f t) :
    ∀ {s : ℕ} {bs : List ℤ}, τ ≤ s → HitsSubseqFrom f s n (bs.map (fun c ↦ 2 * a - c)) →
      HitsSubseqFrom g s n bs
  | _, [], _, _ => trivial
  | _, _ :: _, hτs, ⟨t, ht, hft, hrest⟩ => by
      have hst : τ ≤ t := hτs.trans (Finset.mem_Icc.mp ht).1
      exact ⟨t, ht, by rw [hfg t hst, hft]; ring, hitsSubseqFrom_reflect_back hfg hst hrest⟩

private lemma hitsSubseqFrom_neg_iff {f : ℕ → ℤ} :
    ∀ {s n : ℕ} {a b : ℤ} {r : ℕ},
      HitsSubseqFrom (fun t ↦ -f t) s n (twoLevelList a b r) ↔
        HitsSubseqFrom f s n (twoLevelList (-a) (-b) r)
  | _, _, _, _, 0 => Iff.rfl
  | _, _, _, _, r + 1 => by
      simp only [twoLevelList, HitsSubseqFrom]
      refine exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [neg_eq_iff_eq_neg]
      exact and_congr_right fun _ ↦ hitsSubseqFrom_neg_iff

private noncomputable def reflectHitsSubseqConsEquiv {n : ℕ} {b z : ℤ} (hb : 0 ≤ b)
    (bs : List ℤ) (hnext : match bs with | [] => z ≤ b | b₂ :: _ => b₂ ≤ b) :
    {ε : Fin n → Bool //
        HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (b :: bs) ∧ binaryWalkPos 0 ε n = z} ≃
      {η : Fin n → Bool //
        HitsSubseqFrom (binaryWalkPos 0 η) 0 n (bs.map (fun c ↦ 2 * b - c)) ∧
          binaryWalkPos 0 η n = 2 * b - z} where
  toFun hε := ⟨reflectBinarySteps 0 b hε.val, by
    obtain ⟨⟨t₁, ht₁, hft₁, hrest⟩, hend⟩ := hε.property
    have hτ_le_t₁ :
        Function.hittingAfter (binaryWalkPos 0 hε.val) {b} 0 ≤ (t₁ : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le t₁) hft₁
    have hτ_le_n := hτ_le_t₁.trans (WithTop.coe_le_coe.mpr (Finset.mem_Icc.mp ht₁).2)
    cases hτ : Function.hittingAfter (binaryWalkPos 0 hε.val) {b} 0 with
    | top => rw [hτ] at hτ_le_t₁; exact absurd hτ_le_t₁ (by simp)
    | coe m =>
      have hmt₁ : m ≤ t₁ := WithTop.coe_le_coe.mp (hτ ▸ hτ_le_t₁)
      have hfg : ∀ t, m ≤ t →
          binaryWalkPos 0 (reflectBinarySteps 0 b hε.val) t = 2 * b - binaryWalkPos 0 hε.val t :=
        fun t hmt ↦ binaryWalkPos_reflectBinarySteps_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hmt)
      exact ⟨hitsSubseqFrom_mono_start (Nat.zero_le t₁)
        (hitsSubseqFrom_reflect_after hfg hmt₁ hrest),
        by rw [binaryWalkPos_reflectBinarySteps_of_ge hτ_le_n, hend]⟩⟩
  invFun hη := ⟨reflectBinarySteps 0 b hη.val, by
    obtain ⟨hrest, hend⟩ := hη.property
    cases bs with
    | nil =>
      have hhit : Function.hittingAfter (binaryWalkPos 0 hη.val) {b} 0 ≤ (n : WithTop ℕ) :=
        hittingAfter_binaryWalkPos_le_of_le_end hb (by rw [hend]; omega)
      obtain ⟨t₁, ht₁n, hft₁⟩ := hittingAfter_binaryWalkPos_le_nat_iff.mp
        (by rwa [hittingAfter_reflectBinarySteps])
      exact ⟨⟨t₁, Finset.mem_Icc.mpr ⟨Nat.zero_le t₁, ht₁n⟩, hft₁, trivial⟩,
        by rw [binaryWalkPos_reflectBinarySteps_of_ge hhit, hend]; ring⟩
    | cons b₂ bs' =>
      obtain ⟨t₂, ht₂, hft₂, hrest'⟩ := hrest
      have ht₂n : t₂ ≤ n := (Finset.mem_Icc.mp ht₂).2
      dsimp only at hft₂ hnext
      obtain ⟨m, hmt₂, hfm⟩ := exists_eq_of_unit_step (f := binaryWalkPos 0 hη.val)
        (by simpa using hb) (by rw [hft₂]; omega)
        (fun k _ ↦ abs_binaryWalkPos_succ_sub_le_one 0 hη.val k)
      have hτ_le_t₂ :
          Function.hittingAfter (binaryWalkPos 0 hη.val) {b} 0 ≤ (t₂ : WithTop ℕ) :=
        (Function.hittingAfter_le_of_mem (Nat.zero_le m) hfm).trans (WithTop.coe_le_coe.mpr hmt₂)
      cases hτ : Function.hittingAfter (binaryWalkPos 0 hη.val) {b} 0 with
      | top => rw [hτ] at hτ_le_t₂; exact absurd hτ_le_t₂ (by simp)
      | coe τ =>
        have hτt₂ : τ ≤ t₂ := WithTop.coe_le_coe.mp (hτ ▸ hτ_le_t₂)
        have hτn : τ ≤ n := hτt₂.trans ht₂n
        have hmem_τ : binaryWalkPos 0 hη.val τ = b := by
          have hm' := Function.hittingAfter_mem_of_ne_top
            (f := binaryWalkPos 0 hη.val) (A := {b}) (t₀ := 0) (by simp [hτ])
          rw [hτ] at hm'; exact hm'
        have hτ_refl : binaryWalkPos 0 (reflectBinarySteps 0 b hη.val) τ = b := by
          rw [binaryWalkPos_reflectBinarySteps_of_le (le_of_eq hτ.symm), hmem_τ]
        have hfg : ∀ t, τ ≤ t →
            binaryWalkPos 0 (reflectBinarySteps 0 b hη.val) t = 2 * b - binaryWalkPos 0 hη.val t :=
          fun t hτt ↦ binaryWalkPos_reflectBinarySteps_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hτt)
        refine ⟨⟨τ, Finset.mem_Icc.mpr ⟨Nat.zero_le τ, hτn⟩, hτ_refl,
          ⟨t₂, Finset.mem_Icc.mpr ⟨hτt₂, ht₂n⟩, by rw [hfg t₂ hτt₂, hft₂]; ring,
            hitsSubseqFrom_reflect_back hfg hτt₂ hrest'⟩⟩, ?_⟩
        rw [hfg n hτn, hend]; ring⟩
  left_inv hε := Subtype.ext (reflectBinarySteps_involutive 0 b hε.val)
  right_inv hη := Subtype.ext (reflectBinarySteps_involutive 0 b hη.val)

private noncomputable def reflectTwoLevelEquiv {n : ℕ} :
    ∀ (r : ℕ) {a b z : ℤ}, 0 ≤ a → b ≤ z → z ≤ a →
      {ε : Fin n → Bool //
          HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList a b r) ∧
            binaryWalkPos 0 ε n = z} ≃
        {ε : Fin n → Bool // binaryWalkPos 0 ε n = twoLevelTarget a b z r}
  | 0, _, _, _, _, _, _ =>
      { toFun := fun ⟨ε, _, hz⟩ ↦ ⟨ε, hz⟩
        invFun := fun ⟨ε, hz⟩ ↦ ⟨ε, ⟨trivial, hz⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  | r + 1, a, b, z, ha, hbz, hza => by
      have hnext : (match twoLevelList b a r with | [] => z ≤ a | b₂ :: _ => b₂ ≤ a) := by
        cases r <;> [exact hza; exact hbz.trans hza]
      refine (reflectHitsSubseqConsEquiv ha (twoLevelList b a r) hnext).trans ?_
      refine (Equiv.subtypeEquivRight fun _ ↦ ?_).trans
        (reflectTwoLevelEquiv r (a := 2 * a - b) (b := a) (z := 2 * a - z)
          (by omega) (by omega) (by omega))
      rw [map_twoLevelList]

private lemma card_binaryWalkPos_end_neg (n : ℕ) (w : ℤ) :
    #{ε : Fin n → Bool | binaryWalkPos 0 ε n = -w} =
      #{ε : Fin n → Bool | binaryWalkPos 0 ε n = w} := by
  refine Finset.card_bij (fun ε _ ↦ fun j ↦ !ε j) (fun ε hε ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun j ↦ Bool.not_inj (congrFun h j))
    (fun η hη ↦ ⟨fun j ↦ !η j, ?_, by ext j; simp⟩)
  · rw [Finset.mem_filter] at hε ⊢
    have hfn := binaryWalkPos_neg 0 ε n
    simp only [neg_zero] at hfn
    exact ⟨Finset.mem_univ _, by rw [hfn, hε.2, neg_neg]⟩
  · rw [Finset.mem_filter] at hη ⊢
    have hfn := binaryWalkPos_neg 0 η n
    simp only [neg_zero] at hfn
    exact ⟨Finset.mem_univ _, by rw [hfn, hη.2]⟩

private lemma card_alt_pos_add_neg (n : ℕ) {M y : ℤ} (hM : 1 ≤ M) (hy : |y| < M) (k : ℕ) :
    #{ε : Fin n → Bool |
        HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) ∧
          binaryWalkPos 0 ε n = y} +
      #{ε : Fin n → Bool |
        HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) ∧
          binaryWalkPos 0 ε n = y} =
      #{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * (k : ℤ) * M + y} +
        #{ε : Fin n → Bool | binaryWalkPos 0 ε n = -2 * (k : ℤ) * M + y} := by
  have hy_lt := abs_lt.mp hy
  have hpos_eq : #{ε : Fin n → Bool |
      HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) ∧
        binaryWalkPos 0 ε n = y} =
      #{ε : Fin n → Bool | binaryWalkPos 0 ε n = twoLevelTarget M (-M) y k} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      (reflectTwoLevelEquiv k (n := n) (a := M) (b := -M) (z := y)
        (by omega) (by omega) (by omega))
  have hneg_bij : #{ε : Fin n → Bool |
      HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) ∧
        binaryWalkPos 0 ε n = y} =
      #{ε : Fin n → Bool |
        HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) ∧
          binaryWalkPos 0 ε n = -y} := by
    refine Finset.card_bij (fun ε _ ↦ fun j ↦ !ε j) (fun ε hε ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun j ↦ Bool.not_inj (congrFun h j))
      (fun η hη ↦ ⟨fun j ↦ !η j, ?_, by ext j; simp⟩)
    · rw [Finset.mem_filter] at hε ⊢
      have hfn : binaryWalkPos 0 (fun j ↦ !ε j) = fun t ↦ -binaryWalkPos 0 ε t :=
        funext fun t ↦ by simpa using binaryWalkPos_neg 0 ε t
      exact ⟨Finset.mem_univ _, by simpa [hfn, hitsSubseqFrom_neg_iff] using hε.2.1,
        by rw [congrFun hfn n, hε.2.2]⟩
    · rw [Finset.mem_filter] at hη ⊢
      have hfn : binaryWalkPos 0 (fun j ↦ !η j) = fun t ↦ -binaryWalkPos 0 η t :=
        funext fun t ↦ by simpa using binaryWalkPos_neg 0 η t
      exact ⟨Finset.mem_univ _, by simpa [hfn, hitsSubseqFrom_neg_iff] using hη.2.1,
        by rw [congrFun hfn n, hη.2.2, neg_neg]⟩
  have hneg_eq : #{ε : Fin n → Bool |
      HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) ∧
        binaryWalkPos 0 ε n = y} =
      #{ε : Fin n → Bool | binaryWalkPos 0 ε n = twoLevelTarget M (-M) (-y) k} := by
    rw [hneg_bij, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      (reflectTwoLevelEquiv k (n := n) (a := M) (b := -M) (z := -y)
        (by omega) (by omega) (by omega))
  rw [hpos_eq, hneg_eq, twoLevelTarget_eq, twoLevelTarget_eq]
  by_cases hev : Even k
  · simp only [hev, ↓reduceIte]
    rw [show y + (k : ℤ) * (M - -M) = 2 * (k : ℤ) * M + y by ring,
      show -y + (k : ℤ) * (M - -M) = -(-2 * (k : ℤ) * M + y) by ring, card_binaryWalkPos_end_neg]
  · simp only [hev, ↓reduceIte]
    rw [show ((k : ℤ) + 1) * M - ((k : ℤ) - 1) * -M - y = -(-2 * (k : ℤ) * M + y) by ring,
      show ((k : ℤ) + 1) * M - ((k : ℤ) - 1) * -M - -y = 2 * (k : ℤ) * M + y by ring,
      card_binaryWalkPos_end_neg, add_comm]

private lemma hitsSubseqFrom_time_lower_bound {f : ℕ → ℤ} {n : ℕ} :
    ∀ (r : ℕ) {a b : ℤ} {s : ℕ}, a ≠ b → f s ≠ a →
      HitsSubseqFrom f s n (twoLevelList a b (r + 1)) → s + r + 1 ≤ n
  | 0, _, _, s, _, hfs, ⟨t, ht, hft, _⟩ => by
      have hst := (Finset.mem_Icc.mp ht).1
      have htn := (Finset.mem_Icc.mp ht).2
      have hlt : s + 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_ne hst fun heq ↦ hfs (heq ▸ hft))
      omega
  | r + 1, a, b, s, hab, hfs, ⟨t, ht, hft, hrest⟩ => by
      have hst := (Finset.mem_Icc.mp ht).1
      have hlt : s + 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_ne hst fun heq ↦ hfs (heq ▸ hft))
      have hstep := hitsSubseqFrom_time_lower_bound r hab.symm (by rw [hft]; exact hab) hrest
      omega

private lemma not_hitsSubseqFrom_succ_horizon {n : ℕ} {M : ℤ} (hM : 1 ≤ M) (ε : Fin n → Bool) :
    ¬ HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (n + 1)) ∧
      ¬ HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (n + 1)) := by
  constructor <;> intro h
  · have := hitsSubseqFrom_time_lower_bound n (a := M) (b := -M) (by omega) (by simp; omega) h
    omega
  · have := hitsSubseqFrom_time_lower_bound n (a := -M) (b := M) (by omega) (by simp; omega) h
    omega

private lemma alternating_indicator_sum_of_first_hit_pos {f : ℕ → ℤ} {n τ₀ : ℕ} {M : ℤ}
    (hτ₀_le : τ₀ ≤ n) (hτ₀_eq : f τ₀ = M) (hmin : ∀ t < τ₀, f t ≠ M ∧ f t ≠ -M)
    (hno_top : ¬ HitsSubseqFrom f 0 n (twoLevelList M (-M) (n + 1))) :
    ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
      ((if HitsSubseqFrom f 0 n (twoLevelList M (-M) (j + 1)) then (1 : ℤ) else 0) +
        (if HitsSubseqFrom f 0 n (twoLevelList (-M) M (j + 1)) then (1 : ℤ) else 0)) = 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · have h0 : f 0 = M := by simpa [Nat.le_zero.mp hτ₀_le] using hτ₀_eq
    exact absurd ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, h0, trivial⟩ hno_top
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hiff : ∀ k : ℕ, 1 ≤ k →
        (HitsSubseqFrom f 0 (m + 1) (twoLevelList M (-M) (k + 1)) ↔
          HitsSubseqFrom f 0 (m + 1) (twoLevelList (-M) M k)) := fun k hk ↦ by
      constructor
      · rintro ⟨t₁, _, _, hrest⟩; exact hitsSubseqFrom_mono_start (Nat.zero_le t₁) hrest
      · intro hQ
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        obtain ⟨t₂, ht₂, hft₂, hrest⟩ := hQ
        exact ⟨τ₀, Finset.mem_Icc.mpr ⟨Nat.zero_le τ₀, hτ₀_le⟩, hτ₀_eq,
          ⟨t₂, Finset.mem_Icc.mpr ⟨not_lt.mp fun hlt ↦ (hmin t₂ hlt).2 hft₂,
            (Finset.mem_Icc.mp ht₂).2⟩, hft₂, hrest⟩⟩
    have hP1 : HitsSubseqFrom f 0 (m + 1) (twoLevelList M (-M) 1) :=
      ⟨τ₀, Finset.mem_Icc.mpr ⟨Nat.zero_le τ₀, hτ₀_le⟩, hτ₀_eq, trivial⟩
    have hQm1 : ¬ HitsSubseqFrom f 0 (m + 1) (twoLevelList (-M) M (m + 1)) :=
      fun hQ ↦ hno_top ((hiff (m + 1) (Nat.succ_pos m)).mpr hQ)
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    have hcancel :
        ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) *
            (if HitsSubseqFrom f 0 (m + 1) (twoLevelList M (-M) (k + 1 + 1)) then (1 : ℤ) else 0) +
          ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k *
            (if HitsSubseqFrom f 0 (m + 1) (twoLevelList (-M) M (k + 1)) then (1 : ℤ)
              else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [if_ctx_congr (hiff (k + 1) (Nat.succ_pos k)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hP1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hQm1]
    simp only [pow_zero, one_mul, mul_zero, add_zero]
    linarith

private lemma indicator_forall_abs_lt_eq_one_add_sum {n : ℕ} {M : ℤ} (hM : 1 ≤ M)
    (ε : Fin n → Bool) :
    (if ∀ j ≤ n, |binaryWalkPos 0 ε j| < M then (1 : ℤ) else 0) =
      1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
        ((if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) then 1 else 0) +
          (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) then 1 else 0)) := by
  have hbij_sum :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ k *
          ((if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) then 1 else 0) +
            (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) then 1 else 0)) =
        -∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
          ((if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (j + 1)) then 1 else 0) +
            (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (j + 1)) then 1
              else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by
        have hk1 : k - 1 + 1 = k := by rw [Finset.mem_Icc] at hk; omega
        conv_lhs => rw [← hk1]
        ring)
  rw [hbij_sum]
  by_cases hstay : ∀ j ≤ n, |binaryWalkPos 0 ε j| < M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstay h]
    have hzero : ∀ j ∈ Finset.range n,
        ¬ HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (j + 1)) ∧
          ¬ HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (j + 1)) := fun j _ ↦ by
      constructor <;> rintro ⟨t, ht, hft, _⟩
      · have := hstay t (Finset.mem_Icc.mp ht).2
        rw [hft, abs_of_pos (by omega)] at this; exact lt_irrefl _ this
      · have := hstay t (Finset.mem_Icc.mp ht).2
        rw [hft, abs_neg, abs_of_pos (by omega)] at this; exact lt_irrefl _ this
    have hsum0 : ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
        ((if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (j + 1)) then 1 else 0) +
          (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (j + 1)) then 1
            else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hzero j hj).1,
          ite_eq_right_iff.mpr fun h ↦ absurd h (hzero j hj).2]; simp
    rw [hsum0]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstay]
    push Not at hstay
    obtain ⟨j₀, hj₀n, hj₀⟩ := hstay
    have hex_hit : ∃ t, t ≤ n ∧ (binaryWalkPos 0 ε t = M ∨ binaryWalkPos 0 ε t = -M) := by
      rcases le_abs.mp hj₀ with hge | hge
      · obtain ⟨t, htj, hft⟩ := exists_eq_of_unit_step (f := binaryWalkPos 0 ε)
          (by simp; omega) hge (fun k _ ↦ abs_binaryWalkPos_succ_sub_le_one 0 ε k)
        exact ⟨t, htj.trans hj₀n, Or.inl hft⟩
      · obtain ⟨t, htj, hft⟩ := exists_eq_of_unit_step (f := fun k ↦ -binaryWalkPos 0 ε k)
          (by simp; omega) hge (fun k _ ↦ by
            have := abs_binaryWalkPos_succ_sub_le_one 0 ε k
            rwa [show -binaryWalkPos 0 ε (k + 1) - -binaryWalkPos 0 ε k =
              -(binaryWalkPos 0 ε (k + 1) - binaryWalkPos 0 ε k) by ring, abs_neg])
        exact ⟨t, htj.trans hj₀n, Or.inr (neg_eq_iff_eq_neg.mp hft)⟩
    let τ₀ := Nat.find hex_hit
    have hτ₀_spec := Nat.find_spec hex_hit
    have hτ₀_min : ∀ t < τ₀, binaryWalkPos 0 ε t ≠ M ∧ binaryWalkPos 0 ε t ≠ -M := fun t ht ↦ by
      have hnot := Nat.find_min hex_hit ht
      exact ⟨fun h1 ↦ hnot ⟨ht.le.trans hτ₀_spec.1, Or.inl h1⟩,
        fun h2 ↦ hnot ⟨ht.le.trans hτ₀_spec.1, Or.inr h2⟩⟩
    have hno := not_hitsSubseqFrom_succ_horizon hM ε
    rcases hτ₀_spec.2 with hpos | hneg
    · rw [alternating_indicator_sum_of_first_hit_pos hτ₀_spec.1 hpos hτ₀_min hno.1]; ring
    · have hsum1 := alternating_indicator_sum_of_first_hit_pos
        (f := fun k ↦ -binaryWalkPos 0 ε k) hτ₀_spec.1 (by rw [hneg, neg_neg])
        (fun t ht ↦ ⟨by have := (hτ₀_min t ht).2; omega, by have := (hτ₀_min t ht).1; omega⟩)
        (fun h ↦ hno.2 (by
          have h' := (hitsSubseqFrom_neg_iff (f := binaryWalkPos 0 ε)
            (s := 0) (n := n) (a := M) (b := -M) (r := n + 1)).mp h
          rwa [neg_neg] at h'))
      have hconv : ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j *
          ((if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (j + 1)) then 1 else 0) +
            (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (j + 1)) then 1
              else 0)) = 1 := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum1
        have h1 : (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M (j + 1))
              then (1 : ℤ) else 0) =
            if HitsSubseqFrom (fun k ↦ -binaryWalkPos 0 ε k) 0 n (twoLevelList M (-M) (j + 1))
              then 1 else 0 :=
          if_ctx_congr (by rw [hitsSubseqFrom_neg_iff, neg_neg]) (fun _ ↦ rfl) (fun _ ↦ rfl)
        have h2 : (if HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) (j + 1))
              then (1 : ℤ) else 0) =
            if HitsSubseqFrom (fun k ↦ -binaryWalkPos 0 ε k) 0 n (twoLevelList (-M) M (j + 1))
              then 1 else 0 :=
          if_ctx_congr (by rw [hitsSubseqFrom_neg_iff, neg_neg]) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [h1, h2]; ring
      rw [hconv]; ring

/-- **Two-Barrier Alternating Reflection Identity for Lattice Walks (`ℤ` form)**:
for `n : ℕ`, barrier `1 ≤ M`, and endpoint `|y| < M`, the number of binary step words
`ε : Fin n → Bool` ending at `y` and remaining strictly inside `(-M, M)` at all times `0 ≤ j ≤ n`
equals `∑_{k = -n}^n (-1)^|k| #{ε | binaryWalkPos 0 ε n = 2 * k * M + y}`. -/
theorem card_binaryWalkPos_end_and_forall_abs_lt (n : ℕ) {M y : ℤ} (hM : 1 ≤ M) (hy : |y| < M) :
    (#{ε : Fin n → Bool |
        binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} : ℤ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (-1 : ℤ) ^ k.natAbs *
        (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : ℤ) := by
  let Ey : Finset (Fin n → Bool) := {ε : Fin n → Bool | binaryWalkPos 0 ε n = y}
  have hlhs : (#{ε : Fin n → Bool |
      binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} : ℤ) =
      ∑ ε ∈ Ey, (if ∀ j ≤ n, |binaryWalkPos 0 ε j| < M then (1 : ℤ) else 0) := by
    rw [← Finset.filter_filter, ← Finset.sum_boole]
  rw [hlhs]
  simp_rw [indicator_forall_abs_lt_eq_one_add_sum hM]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∑ x ∈ Ey, (-1 : ℤ) ^ k *
          ((if HitsSubseqFrom (binaryWalkPos 0 x) 0 n (twoLevelList M (-M) k) then (1 : ℤ) else 0) +
            (if HitsSubseqFrom (binaryWalkPos 0 x) 0 n (twoLevelList (-M) M k) then 1 else 0)) =
        (-1 : ℤ) ^ k *
          ((#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * (k : ℤ) * M + y} : ℤ) +
            (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = -2 * (k : ℤ) * M + y} : ℤ)) := by
    intro k _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : Ey.filter (fun x ↦ HitsSubseqFrom (binaryWalkPos 0 x) 0 n (twoLevelList M (-M) k)) =
        ({ε : Fin n → Bool | HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList M (-M) k) ∧
          binaryWalkPos 0 ε n = y} : Finset (Fin n → Bool)) := by ext ε; simp [Ey, and_comm]
    have h2 : Ey.filter (fun x ↦ HitsSubseqFrom (binaryWalkPos 0 x) 0 n (twoLevelList (-M) M k)) =
        ({ε : Fin n → Bool | HitsSubseqFrom (binaryWalkPos 0 ε) 0 n (twoLevelList (-M) M k) ∧
          binaryWalkPos 0 ε n = y} : Finset (Fin n → Bool)) := by ext ε; simp [Ey, and_comm]
    rw [h1, h2]
    exact congrArg ((-1 : ℤ) ^ k * ·) (by exact_mod_cast card_alt_pos_add_neg n hM hy k)
  rw [Finset.sum_congr rfl hinner]
  let embPos : ℕ ↪ ℤ := ⟨fun k : ℕ ↦ (k : ℤ), Nat.cast_injective⟩
  let embNeg : ℕ ↪ ℤ := ⟨fun k : ℕ ↦ -(k : ℤ), neg_injective.comp Nat.cast_injective⟩
  have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      insert (0 : ℤ) ((Finset.Icc 1 n).map embPos ∪ (Finset.Icc 1 n).map embNeg) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      embPos, embNeg, Function.Embedding.coeFn_mk]
    refine ⟨fun hk ↦ ?_, by rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega⟩
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · exact Or.inr (Or.inr ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩)
  have hdisj0 : (0 : ℤ) ∉ (Finset.Icc 1 n).map embPos ∪ (Finset.Icc 1 n).map embNeg := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Icc, embPos, embNeg,
      Function.Embedding.coeFn_mk, not_or, not_exists, not_and]
    exact ⟨fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩
  have hdisj_pn : Disjoint ((Finset.Icc 1 n).map embPos) ((Finset.Icc 1 n).map embNeg) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, Finset.mem_Icc, embPos, embNeg, Function.Embedding.coeFn_mk]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; omega
  rw [hsplit, Finset.sum_insert hdisj0, Finset.sum_union hdisj_pn, Finset.sum_map, Finset.sum_map]
  simp only [embPos, embNeg, Function.Embedding.coeFn_mk, Int.natAbs_zero, pow_zero, mul_zero,
    zero_mul, zero_add, one_mul, Int.natAbs_neg, Int.natAbs_natCast, Ey]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show 2 * -(k : ℤ) * M + y = -2 * (k : ℤ) * M + y by ring, mul_add]

private lemma card_binaryWalkPos_shifted_eq_zero (n : ℕ) {M y k : ℤ} (hM : 1 ≤ M) (hy : |y| < M)
    (hk : k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    #{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ε _ hend
  have habs_end : |binaryWalkPos 0 ε n| ≤ (n : ℤ) := by
    rw [binaryWalkPos_end 0 ε]
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ ε j = true)
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hy_lt := abs_lt.mp hy
  rw [Finset.mem_Icc, not_and_or] at hk
  rcases hk with hlt | hgt
  · have : 2 * k * M + y < -(n : ℤ) := by nlinarith [show k ≤ -((n : ℤ) + 1) by omega]
    linarith [neg_le_of_abs_le habs_end]
  · have : (n : ℤ) < 2 * k * M + y := by nlinarith [show (n : ℤ) + 1 ≤ k by omega]
    linarith [le_of_abs_le habs_end]

/-- Real-valued infinite-sum form of `card_binaryWalkPos_end_and_forall_abs_lt`. -/
theorem real_card_binaryWalkPos_end_and_forall_abs_lt (n : ℕ) {M y : ℤ} (hM : 1 ≤ M)
    (hy : |y| < M) :
    (#{ε : Fin n → Bool |
        binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} : ℝ) =
      ∑' k : ℤ, (-1 : ℝ) ^ k *
        (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : ℝ) := by
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by
    simp [card_binaryWalkPos_shifted_eq_zero n hM hy hk]]
  have hcast := congrArg (Int.cast (R := ℝ)) (card_binaryWalkPos_end_and_forall_abs_lt n hM hy)
  push_cast at hcast
  rw [hcast]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_eq_pow_natAbs]

end LatticeTwoBarrierReflection

/-! ### 2. Exact Two-Barrier Formula for Standard Wiener Measure -/

section WienerTwoBarrierFormula

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · norm_num
      · exact le_self_pow₀ (by exact_mod_cast hpos) (by norm_num)
    nlinarith
  refine Summable.of_nat_of_neg_add_one hnat ?_
  refine ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ ?_
  congr 2; push_cast; ring

private lemma gaussianReal_real_Icc_eq_integral (a b : ℝ) :
    (gaussianReal 0 1).real (Set.Icc a b) = ∫ u in Set.Icc a b, gaussianPDFReal 0 1 u := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Icc fun u _ ↦ gaussianPDFReal_nonneg 0 1 u)]

private lemma gaussianPDFReal_std_le_one (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
  rw [gaussianPDFReal_def]
  have h1 : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by simp; linarith [Real.pi_gt_three]))
  have h2 : Real.exp (-(u - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  simpa using mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one

private lemma gaussianReal_real_Icc_le_sub {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) ≤ b - a := by
  rw [gaussianReal_real_Icc_eq_integral]
  have hmono := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (s := Set.Icc a b) (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
    measurableSet_Icc fun u _ ↦ gaussianPDFReal_std_le_one u
  simpa [Real.volume_real_Icc_of_le hab] using hmono

private lemma abs_gaussianReal_Icc_sub_le (c d c' d' : ℝ) :
    |(gaussianReal 0 1).real (Set.Icc c' d') - (gaussianReal 0 1).real (Set.Icc c d)| ≤
      |c' - c| + |d' - d| := by
  have haux : ∀ p q p' q' : ℝ,
      (gaussianReal 0 1).real (Set.Icc p' q') - (gaussianReal 0 1).real (Set.Icc p q) ≤
        |p' - p| + |q' - q| := fun p q p' q' ↦ by
    have hsub : Set.Icc p' q' ⊆
        Set.Icc p q ∪ Set.Icc (min p' p) (max p' p) ∪ Set.Icc (min q q') (max q q') := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_cases hp : t < p
      · exact Or.inl (Or.inr ⟨(min_le_left _ _).trans ht.1, hp.le.trans (le_max_right _ _)⟩)
      · by_cases hq : q < t
        · exact Or.inr ⟨(min_le_left _ _).trans hq.le, ht.2.trans (le_max_right _ _)⟩
        · exact Or.inl (Or.inl ⟨not_lt.mp hp, not_lt.mp hq⟩)
    have hu1 := (measureReal_mono (μ := gaussianReal 0 1) hsub).trans
      (measureReal_union_le (μ := gaussianReal 0 1)
        (Set.Icc p q ∪ Set.Icc (min p' p) (max p' p)) (Set.Icc (min q q') (max q q')))
    have hu2 := measureReal_union_le (μ := gaussianReal 0 1) (Set.Icc p q)
      (Set.Icc (min p' p) (max p' p))
    have hp_bd : (gaussianReal 0 1).real (Set.Icc (min p' p) (max p' p)) ≤ |p' - p| :=
      (gaussianReal_real_Icc_le_sub (min_le_max (a := p') (b := p))).trans_eq
        ((max_sub_min_eq_abs p' p).trans (abs_sub_comm p p'))
    have hq_bd : (gaussianReal 0 1).real (Set.Icc (min q q') (max q q')) ≤ |q' - q| :=
      (gaussianReal_real_Icc_le_sub (min_le_max (a := q) (b := q'))).trans_eq
        (max_sub_min_eq_abs q q')
    linarith
  exact abs_sub_le_iff.mpr ⟨haux c d c' d', by
    rw [abs_sub_comm c' c, abs_sub_comm d' d]; exact haux c' d' c d⟩

private noncomputable def rademacherHalf : unitInterval := ⟨1 / 2, by norm_num⟩

private noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false rademacherHalf

private instance : IsProbabilityMeasure rademacherMeasure := by
  dsimp [rademacherMeasure]; infer_instance

private def rademacherStep (j : ℕ) (ω : ℕ → Bool) : ℝ :=
  (binaryStep (ω j) : ℝ)

private lemma rademacherStep_measurable (j : ℕ) : Measurable (rademacherStep j) :=
  Measurable.comp (g := fun b : Bool ↦ (binaryStep b : ℝ))
    (fun _ _ ↦ MeasurableSet.of_discrete) (measurable_pi_apply j)

private lemma rademacher_iid_props :
    iIndepFun rademacherStep rademacherMeasure ∧
      (∀ j, IdentDistrib (rademacherStep j) (rademacherStep 0)
        rademacherMeasure rademacherMeasure) ∧
      MemLp (rademacherStep 0) 2 rademacherMeasure ∧
      rademacherMeasure[rademacherStep 0] = 0 ∧
      Var[rademacherStep 0; rademacherMeasure] = (1 : ℝ≥0) ∧
      (∀ j, HasSubgaussianMGF (rademacherStep j) 1 rademacherMeasure) := by
  let ν := bernoulliMeasure true false rademacherHalf
  have hm_step : Measurable fun b : Bool ↦ (binaryStep b : ℝ) := fun _ _ ↦ MeasurableSet.of_discrete
  have hindep : iIndepFun rademacherStep rademacherMeasure :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).comp
      (fun _ b ↦ (binaryStep b : ℝ)) (fun _ ↦ hm_step)
  have hident : ∀ j, IdentDistrib (rademacherStep j) (rademacherStep 0)
      rademacherMeasure rademacherMeasure := fun j ↦
    (Measure.identDistrib_eval_infinitePi ν j 0).comp hm_step
  have hIcc : ∀ j ω, rademacherStep j ω ∈ Set.Icc (-1 : ℝ) 1 := fun j ω ↦ by
    cases h : ω j <;> simp [rademacherStep, h]
  have hL2 : MemLp (rademacherStep 0) 2 rademacherMeasure :=
    MemLp.of_bound (rademacherStep_measurable 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rcases hIcc 0 ω with ⟨h1, h2⟩; rw [Real.norm_eq_abs, abs_le]; exact ⟨h1, h2⟩)
  have hmean_j : ∀ j, rademacherMeasure[rademacherStep j] = 0 := fun j ↦ by
    have hmp : rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω j) = ν :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).map_eq
    have heq : rademacherMeasure[rademacherStep j] = ∫ b : Bool, (binaryStep b : ℝ) ∂ν := by
      have hmap := integral_map (μ := rademacherMeasure) (measurable_pi_apply j).aemeasurable
        hm_step.aestronglyMeasurable
      rw [hmp] at hmap; exact hmap.symm
    rw [heq, integral_fintype Integrable.of_finite]
    have htrue : ν.real {true} = 1 / 2 := by
      rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem rademacherHalf
        (measurableSet_singleton _) rfl (by simp)]
      simp [rademacherHalf]
    have hfalse : ν.real {false} = 1 / 2 := by
      rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem rademacherHalf
        (measurableSet_singleton _) (by simp) rfl]
      simp [rademacherHalf]; norm_num
    simp [Fintype.univ_bool, htrue, hfalse, smul_eq_mul]
  have hvar : Var[rademacherStep 0; rademacherMeasure] = (1 : ℝ≥0) := by
    rw [variance_eq_integral (rademacherStep_measurable 0).aemeasurable, hmean_j 0]
    simp_rw [sub_zero, show ∀ ω, rademacherStep 0 ω ^ 2 = 1 from fun ω ↦ by
      cases h : ω 0 <;> simp [rademacherStep, h]]
    simp
  have hsubG : ∀ j, HasSubgaussianMGF (rademacherStep j) 1 rademacherMeasure := fun j ↦ by
    have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; norm_num
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (rademacherStep_measurable j).aemeasurable (Eventually.of_forall (hIcc j)) (hmean_j j)
  exact ⟨hindep, hident, hL2, hmean_j 0, hvar, hsubG⟩

private lemma rademacher_abs_sum_ge_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rademacherMeasure.real {ω | t ≤ |∑ j ∈ Finset.range n, rademacherStep j ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * n)) := by
  obtain ⟨hindep, _, _, _, _, hsubG⟩ := rademacher_iid_props
  have hpos : rademacherMeasure.real {ω | t ≤ ∑ j ∈ Finset.range n, rademacherStep j ω} ≤
      Real.exp (-t ^ 2 / (2 * n)) := by
    simpa only [NNReal.coe_one, mul_one] using
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep (c := 1) (n := n)
        (fun i _ ↦ hsubG i) ht
  have hneg : rademacherMeasure.real {ω | t ≤ -∑ j ∈ Finset.range n, rademacherStep j ω} ≤
      Real.exp (-t ^ 2 / (2 * n)) := by
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (c := 1) (n := n) (fun i _ ↦ (hsubG i).neg) ht
    simpa [Finset.sum_neg_distrib] using h
  have hsub : {ω | t ≤ |∑ j ∈ Finset.range n, rademacherStep j ω|} ⊆
      {ω | t ≤ ∑ j ∈ Finset.range n, rademacherStep j ω} ∪
        {ω | t ≤ -∑ j ∈ Finset.range n, rademacherStep j ω} := fun ω hω ↦ by
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hω) with h | h <;> [exact Or.inl h; exact Or.inr h]
  linarith [(measureReal_mono (μ := rademacherMeasure) hsub).trans
    (measureReal_union_le (μ := rademacherMeasure) _ _)]

private lemma rademacher_prefix_finset_real (n : ℕ) (S : Finset (Fin n → Bool)) :
    rademacherMeasure.real {ω | (fun i : Fin n ↦ ω i.val) ∈ S} =
      (#S : ℝ) * (1 / 2 : ℝ) ^ n := by
  let proj : (ℕ → Bool) → (Fin n → Bool) := fun ω i ↦ ω i.val
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hpi : rademacherMeasure.map proj =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false rademacherHalf := by
    dsimp [rademacherMeasure, proj]
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hpre : {ω | proj ω ∈ S} = proj ⁻¹' (S : Set (Fin n → Bool)) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hproj MeasurableSet.of_discrete, hpi,
    ← sum_measure_singleton]
  have hterm : ∀ ε ∈ S,
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false rademacherHalf) {ε} =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun ε _ ↦ by
    rw [pi_bernoulliMeasure_singleton]
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ ε j = true)
    congr 1
    have hp : (rademacherHalf : ℝ) = 1 / 2 := rfl
    rw [hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by positivity))]

private lemma binaryWalkPos_prefix_eq_sum_rademacher {n j : ℕ} (hj : j ≤ n) (ω : ℕ → Bool) :
    (binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) j : ℝ) =
      ∑ i ∈ Finset.range j, rademacherStep i ω := by
  rw [binaryWalkPos_def, zero_add, Int.cast_sum]
  exact Finset.sum_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma rademacher_donskerWalk_two_barrier_eq_tsum {n : ℕ} (hn : 1 ≤ n) {u' η' : ℝ}
    (hu' : 0 < u') (hEM : ⌊η' * √(n : ℝ)⌋ < ⌈u' * √(n : ℝ)⌉) :
    let M : ℤ := ⌈u' * √(n : ℝ)⌉
    let E : ℤ := ⌊η' * √(n : ℝ)⌋
    rademacherMeasure.real
        {ω | ‖donskerWalk n rademacherStep ω‖ < u' ∧ |donskerWalk n rademacherStep ω 1| ≤ η'} =
      ∑' k : ℤ, (-1 : ℝ) ^ k * rademacherMeasure.real
        {ω | donskerWalk n rademacherStep ω 1 ∈
          Set.Icc (((2 * k * M - E : ℤ) : ℝ) / √(n : ℝ))
            (((2 * k * M + E : ℤ) : ℝ) / √(n : ℝ))} := by
  intro M E
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hM1 : 1 ≤ M := Int.one_le_ceil_iff.mpr (mul_pos hu' hsq_pos)
  let S_lhs : Finset (Fin n → Bool) :=
    {ε : Fin n → Bool | |binaryWalkPos 0 ε n| ≤ E ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M}
  have hlhs_eq : {ω | ‖donskerWalk n rademacherStep ω‖ < u' ∧
      |donskerWalk n rademacherStep ω 1| ≤ η'} = {ω | (fun i : Fin n ↦ ω i.val) ∈ S_lhs} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S_lhs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [norm_donskerWalk_eq_mul_sup'_abs hn, donskerWalk_def, smul_apply,
      smul_eq_mul, brokenLine_apply_one, abs_mul, abs_of_pos (inv_pos.mpr hsq_pos)]
    have h1 : (√(n : ℝ))⁻¹ * (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ |∑ i ∈ Finset.range j, rademacherStep i ω|) < u' ↔
        ∀ j ≤ n, |binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) j| < M := by
      rw [inv_mul_lt_iff₀ hsq_pos, mul_comm √(n : ℝ) u', Finset.sup'_lt_iff]
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have hj' := h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        rw [← binaryWalkPos_prefix_eq_sum_rademacher hj, ← Int.cast_abs] at hj'
        exact Int.lt_ceil.mpr hj'
      · have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← binaryWalkPos_prefix_eq_sum_rademacher hj_le, ← Int.cast_abs]
        exact Int.lt_ceil.mp (h j hj_le)
    have h2 : (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range n, rademacherStep i ω| ≤ η' ↔
        |binaryWalkPos 0 (fun i : Fin n ↦ ω i.val) n| ≤ E := by
      rw [inv_mul_le_iff₀ hsq_pos, mul_comm √(n : ℝ) η',
        ← binaryWalkPos_prefix_eq_sum_rademacher le_rfl, ← Int.cast_abs]
      exact Int.le_floor.symm
    rw [h1, h2, and_comm]
  let S_rhs (k : ℤ) : Finset (Fin n → Bool) :=
    {ε : Fin n → Bool | 2 * k * M - E ≤ binaryWalkPos 0 ε n ∧
      binaryWalkPos 0 ε n ≤ 2 * k * M + E}
  have hrhs_eq : ∀ k : ℤ,
      {ω | donskerWalk n rademacherStep ω 1 ∈
        Set.Icc (((2 * k * M - E : ℤ) : ℝ) / √(n : ℝ))
          (((2 * k * M + E : ℤ) : ℝ) / √(n : ℝ))} =
        {ω | (fun i : Fin n ↦ ω i.val) ∈ S_rhs k} := fun k ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, S_rhs, Finset.mem_filter, Finset.mem_univ, true_and,
      donskerWalk_def, smul_apply, smul_eq_mul, brokenLine_apply_one,
      ← binaryWalkPos_prefix_eq_sum_rademacher le_rfl, div_eq_inv_mul]
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr hsq_pos), mul_le_mul_iff_right₀ (inv_pos.mpr hsq_pos)]
    exact_mod_cast Iff.rfl
  rw [hlhs_eq, rademacher_prefix_finset_real]
  simp_rw [hrhs_eq, rademacher_prefix_finset_real]
  have hpart_lhs : (#S_lhs : ℝ) = ∑ y ∈ Finset.Icc (-E) E,
      (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} : ℝ) := by
    have hbiU : S_lhs = (Finset.Icc (-E) E).biUnion fun y ↦
        ({ε : Fin n → Bool | binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} :
          Finset _) := by
      ext ε; simp only [S_lhs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_univ, true_and, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨binaryWalkPos 0 ε n, h1, rfl, h2⟩, fun ⟨_, hy, hend, h2⟩ ↦
        ⟨hend ▸ hy, h2⟩⟩
    rw [hbiU, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)]; push_cast; rfl
  have hpart_rhs : ∀ k : ℤ, (#(S_rhs k) : ℝ) = ∑ y ∈ Finset.Icc (-E) E,
      (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : ℝ) := fun k ↦ by
    have hbiU : S_rhs k = (Finset.Icc (-E) E).biUnion fun y ↦
        ({ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : Finset _) := by
      ext ε; simp only [S_rhs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨binaryWalkPos 0 ε n - 2 * k * M, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hbiU, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne (by have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; omega)]
    push_cast; rfl
  have hy_step : ∀ y ∈ Finset.Icc (-E) E,
      (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = y ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < M} : ℝ) =
      ∑' k : ℤ, (-1 : ℝ) ^ k * (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : ℝ) :=
    fun y hy ↦ real_card_binaryWalkPos_end_and_forall_abs_lt n hM1
      ((abs_le.mpr (Finset.mem_Icc.mp hy)).trans_lt hEM)
  have hfin_supp : ∀ y ∈ Finset.Icc (-E) E,
      Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k *
        (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 2 * k * M + y} : ℝ)) := fun y hy ↦
    summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by
      simp [card_binaryWalkPos_shifted_eq_zero n hM1
        ((abs_le.mpr (Finset.mem_Icc.mp hy)).trans_lt hEM) hk]
  rw [hpart_lhs, Finset.sum_congr rfl hy_step, ← Summable.tsum_finsetSum hfin_supp,
    ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [hpart_rhs k]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stdWienerMeasure_map_eval_one :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ γ 1) = gaussianReal 0 1 := by
  let R := unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess
  have hR := hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess
  have hcomp : ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘ R) = gluedWienerProcess 1 := by
    ext ω; simp only [Function.comp_apply, R, unitIntervalRestrict_apply]; rfl
  rw [← hR.map_eq, Measure.map_map (ContinuousMap.measurable_eval 1)
    (measurable_unitIntervalRestrict continuous_gluedWienerProcess
      measurable_gluedWienerProcess), hcomp]
  exact (isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1).map_eq

private lemma rademacher_donskerWalk_tendsto :
    Tendsto
      (fun n : ℕ ↦ (rademacherMeasure.map (donskerWalk n rademacherStep)).toProbabilityMeasure)
      atTop (𝓝 stdWienerMeasure) := by
  obtain ⟨hindep, hident, hL2, hmean, hvar, _⟩ := rademacher_iid_props
  refine (tendsto_donskerWalk_wienerMeasure hindep hident hL2 hmean hvar).congr fun n ↦
    ProbabilityMeasure.toMeasure_injective ?_
  have hW_ae : AEMeasurable (donskerWalk n rademacherStep) rademacherMeasure :=
    aemeasurable_donskerWalk fun j ↦ (rademacherStep_measurable j).aemeasurable
  have : IsProbabilityMeasure (rademacherMeasure.map (donskerWalk n rademacherStep)) :=
    (Measure.isProbabilityMeasure_map_iff hW_ae).mpr inferInstance
  simp

private lemma tendsto_rademacher_eval_one_Icc {a b : ℝ} (hab : a < b)
    {an bn : ℕ → ℝ} (ha : Tendsto an atTop (𝓝 a)) (hb : Tendsto bn atTop (𝓝 b)) :
    Tendsto (fun n ↦ rademacherMeasure.real
        {ω | donskerWalk n rademacherStep ω 1 ∈ Set.Icc (an n) (bn n)})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc a b))) := by
  let μn : ℕ → ProbabilityMeasure ℝ := fun n ↦
    (rademacherMeasure.map (donskerWalk n rademacherStep)).toProbabilityMeasure.map
      (fun γ : C(unitInterval, ℝ) ↦ γ 1)
  let γ01 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hweak : Tendsto μn atTop (𝓝 γ01) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      rademacher_donskerWalk_tendsto (continuous_eval_const (1 : unitInterval))
    have htarget : stdWienerMeasure.map (fun γ : C(unitInterval, ℝ) ↦ γ 1) = γ01 := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact stdWienerMeasure_map_eval_one
    simpa [μn, htarget] using h1
  have hμn_eq : ∀ n (c d : ℝ),
      rademacherMeasure.real {ω | donskerWalk n rademacherStep ω 1 ∈ Set.Icc c d} =
        (μn n : Measure ℝ).real (Set.Icc c d) := fun n c d ↦ by
    have hW_ae : AEMeasurable (donskerWalk n rademacherStep) rademacherMeasure :=
      aemeasurable_donskerWalk fun j ↦ (rademacherStep_measurable j).aemeasurable
    have : IsProbabilityMeasure (rademacherMeasure.map (donskerWalk n rademacherStep)) :=
      (Measure.isProbabilityMeasure_map_iff hW_ae).mpr inferInstance
    have hev : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ 1) := ContinuousMap.measurable_eval 1
    rw [measureReal_def, measureReal_def]
    congr 1
    change rademacherMeasure {ω | donskerWalk n rademacherStep ω 1 ∈ Set.Icc c d} =
      (((rademacherMeasure.map (donskerWalk n rademacherStep)).toProbabilityMeasure :
          Measure C(unitInterval, ℝ)).map (fun γ : C(unitInterval, ℝ) ↦ γ 1)) (Set.Icc c d)
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply hev measurableSet_Icc,
      Measure.map_apply_of_aemeasurable hW_ae (hev measurableSet_Icc)]
    rfl
  have hfixed : ∀ c d : ℝ,
      Tendsto (fun n ↦ (μn n : Measure ℝ).real (Set.Icc c d)) atTop
        (𝓝 ((gaussianReal 0 1).real (Set.Icc c d))) := fun c d ↦ by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hbdry : (γ01 : Measure ℝ) (frontier (Set.Icc c d)) = 0 := by
      by_cases hcd : c ≤ d
      · rw [frontier_Icc hcd]
        exact measure_mono_null Set.Subset.rfl
          ((measure_union_le {c} {d}).trans_eq (by simp [γ01]) |>.antisymm bot_le)
      · rw [Set.Icc_eq_empty (not_le.mp hcd).not_ge, frontier_empty, measure_empty]
    exact (ENNReal.tendsto_toReal (measure_ne_top (γ01 : Measure ℝ) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hbdry)
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  let δ : ℝ := min ((b - a) / 4) (ε' / 6)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le : δ ≤ ε' / 6 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hfixed (a + δ) (b - δ))) (ε' / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hfixed (a - δ) (b + δ))) (ε' / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp ha) δ hδ
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp hb) δ hδ
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
  have h1 := abs_lt.mp ((Real.dist_eq _ _).symm ▸
    hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
  have h2 := abs_lt.mp ((Real.dist_eq _ _).symm ▸
    hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  have han := abs_sub_lt_iff.mp ((Real.dist_eq _ _).symm ▸
    hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hbn := abs_sub_lt_iff.mp ((Real.dist_eq _ _).symm ▸
    hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hmon_lo : (μn n : Measure ℝ).real (Set.Icc (a + δ) (b - δ)) ≤
      rademacherMeasure.real {ω | donskerWalk n rademacherStep ω 1 ∈ Set.Icc (an n) (bn n)} := by
    rw [hμn_eq]; exact measureReal_mono (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hmon_hi : rademacherMeasure.real
      {ω | donskerWalk n rademacherStep ω 1 ∈ Set.Icc (an n) (bn n)} ≤
      (μn n : Measure ℝ).real (Set.Icc (a - δ) (b + δ)) := by
    rw [hμn_eq]; exact measureReal_mono (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hg1 : |(gaussianReal 0 1).real (Set.Icc (a + δ) (b - δ)) -
      (gaussianReal 0 1).real (Set.Icc a b)| ≤ 2 * δ := by
    refine (abs_gaussianReal_Icc_sub_le a b (a + δ) (b - δ)).trans ?_
    rw [show a + δ - a = δ by ring, show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ]
    linarith
  have hg2 : |(gaussianReal 0 1).real (Set.Icc (a - δ) (b + δ)) -
      (gaussianReal 0 1).real (Set.Icc a b)| ≤ 2 * δ := by
    refine (abs_gaussianReal_Icc_sub_le a b (a - δ) (b + δ)).trans ?_
    rw [show a - δ - a = -δ by ring, show b + δ - b = δ by ring, abs_neg, abs_of_pos hδ]
    linarith
  have hg1' := abs_le.mp hg1
  have hg2' := abs_le.mp hg2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_rademacher_donskerWalk_two_barrier {u' η' : ℝ}
    (hη' : 0 < η') (hηu : η' < u') :
    Tendsto (fun n ↦ rademacherMeasure.real
        {ω | ‖donskerWalk n rademacherStep ω‖ < u' ∧ |donskerWalk n rademacherStep ω 1| ≤ η'})
      atTop
      (𝓝 (∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * u' - η') (2 * (k : ℝ) * u' + η')))) ∧
    ∀ k : ℤ,
      (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * u' - η') (2 * (k : ℝ) * u' + η')) ≤
        2 * Real.exp (-(u' ^ 2 / 2) * (k : ℝ) ^ 2) := by
  have hu' : 0 < u' := hη'.trans hηu
  let M : ℕ → ℤ := fun n ↦ ⌈u' * √(n : ℝ)⌉
  let E : ℕ → ℤ := fun n ↦ ⌊η' * √(n : ℝ)⌋
  let fn : ℕ → ℤ → ℝ := fun n k ↦ (-1 : ℝ) ^ k * rademacherMeasure.real
    {ω | donskerWalk n rademacherStep ω 1 ∈
      Set.Icc (((2 * k * M n - E n : ℤ) : ℝ) / √(n : ℝ))
        (((2 * k * M n + E n : ℤ) : ℝ) / √(n : ℝ))}
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hM_lim : Tendsto (fun n : ℕ ↦ (M n : ℝ) / √(n : ℝ)) atTop (𝓝 u') :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv_sqrt)
      (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn
          exact (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (Int.le_ceil _))
      (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn
          have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          rw [div_le_iff₀ hsq, add_mul, inv_mul_cancel₀ hsq.ne']
          exact (Int.ceil_lt_add_one _).le)
  have hE_lim : Tendsto (fun n : ℕ ↦ (E n : ℝ) / √(n : ℝ)) atTop (𝓝 η') :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hinv_sqrt) tendsto_const_nhds
      (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn
          have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          rw [le_div_iff₀ hsq, sub_mul, inv_mul_cancel₀ hsq.ne']
          linarith [Int.sub_one_lt_floor (η' * √(n : ℝ))])
      (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn
          exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (Int.floor_le _))
  have hpt : ∀ k : ℤ,
      Tendsto (fun n ↦ rademacherMeasure.real
        {ω | donskerWalk n rademacherStep ω 1 ∈
          Set.Icc (((2 * k * M n - E n : ℤ) : ℝ) / √(n : ℝ))
            (((2 * k * M n + E n : ℤ) : ℝ) / √(n : ℝ))})
        atTop (𝓝 ((gaussianReal 0 1).real
          (Set.Icc (2 * (k : ℝ) * u' - η') (2 * (k : ℝ) * u' + η')))) := fun k ↦
    tendsto_rademacher_eval_one_Icc (by linarith)
      (((hM_lim.const_mul (2 * (k : ℝ))).sub hE_lim).congr fun n ↦ by push_cast; ring)
      (((hM_lim.const_mul (2 * (k : ℝ))).add hE_lim).congr fun n ↦ by push_cast; ring)
  have hbd : ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ,
      rademacherMeasure.real {ω | donskerWalk n rademacherStep ω 1 ∈
        Set.Icc (((2 * k * M n - E n : ℤ) : ℝ) / √(n : ℝ))
          (((2 * k * M n + E n : ℤ) : ℝ) / √(n : ℝ))} ≤
        2 * Real.exp (-(u' ^ 2 / 2) * (k : ℝ) ^ 2) := fun n hn k ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.cast_zero, sq, mul_zero, Real.exp_zero, mul_one]
      have hle1 : rademacherMeasure.real {ω | donskerWalk n rademacherStep ω 1 ∈
          Set.Icc (((2 * (0 : ℤ) * M n - E n : ℤ) : ℝ) / √(n : ℝ))
            (((2 * (0 : ℤ) * M n + E n : ℤ) : ℝ) / √(n : ℝ))} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
      linarith
    · have hk_abs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hsub : {ω | donskerWalk n rademacherStep ω 1 ∈
          Set.Icc (((2 * k * M n - E n : ℤ) : ℝ) / √(n : ℝ))
            (((2 * k * M n + E n : ℤ) : ℝ) / √(n : ℝ))} ⊆
          {ω | |(k : ℝ)| * u' * √(n : ℝ) ≤ |∑ j ∈ Finset.range n, rademacherStep j ω|} := by
        intro ω ⟨hlo, hhi⟩
        simp only [donskerWalk_def, smul_apply, smul_eq_mul, brokenLine_apply_one,
          div_eq_inv_mul] at hlo hhi
        rw [mul_le_mul_iff_right₀ (inv_pos.mpr hsq)] at hlo hhi
        have hMc : u' * √(n : ℝ) ≤ (M n : ℝ) := Int.le_ceil _
        have hEf : (E n : ℝ) ≤ η' * √(n : ℝ) := Int.floor_le _
        push_cast at hlo hhi
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have habs_k : |(k : ℝ)| = -(k : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hk_neg)
          have h1 := mul_le_mul_of_nonpos_left hMc (by linarith : 2 * (k : ℝ) ≤ 0)
          have h2 : (-(k : ℝ) - 1) * (u' * √(n : ℝ)) ≥ 0 := mul_nonneg (by linarith) (by positivity)
          have h3 : (u' - η') * √(n : ℝ) ≥ 0 := mul_nonneg (by linarith) hsq.le
          exact (by rw [habs_k]; linarith :
            |(k : ℝ)| * u' * √(n : ℝ) ≤ -∑ j ∈ Finset.range n, rademacherStep j ω).trans
            (neg_le_abs _)
        · exact absurd rfl hk0
        · have habs_k : |(k : ℝ)| = (k : ℝ) := abs_of_pos (Int.cast_pos.mpr hk_pos)
          have h1 := mul_le_mul_of_nonneg_left hMc (by positivity : 0 ≤ 2 * (k : ℝ))
          have h2 : ((k : ℝ) - 1) * (u' * √(n : ℝ)) ≥ 0 := mul_nonneg (by linarith) (by positivity)
          have h3 : (u' - η') * √(n : ℝ) ≥ 0 := mul_nonneg (by linarith) hsq.le
          exact (by rw [habs_k]; linarith :
            |(k : ℝ)| * u' * √(n : ℝ) ≤ ∑ j ∈ Finset.range n, rademacherStep j ω).trans
            (le_abs_self _)
      refine (measureReal_mono (μ := rademacherMeasure) hsub).trans ?_
      refine (rademacher_abs_sum_ge_le n (by positivity)).trans_eq ?_
      congr 2; rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hn_pos.le]; field_simp
  have htsum : Tendsto (fun n ↦ ∑' k : ℤ, fn n k) atTop
      (𝓝 (∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * u' - η') (2 * (k : ℝ) * u' + η')))) :=
    tendsto_tsum_of_dominated_convergence (f := fn)
      ((summable_exp_neg_mul_int_sq (c := u' ^ 2 / 2) (by positivity)).mul_left 2)
      (fun k ↦ (hpt k).const_mul ((-1 : ℝ) ^ k))
      (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn k
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((-1 : ℝ) ^ k), norm_neg_one_zpow,
            one_mul, abs_of_nonneg measureReal_nonneg]
          exact hbd n hn k)
  refine ⟨htsum.congr' ?_, fun k ↦ le_of_tendsto (hpt k)
    (by filter_upwards [Filter.Ici_mem_atTop 1] with n hn using hbd n hn k)⟩
  have hgap : Tendsto (fun n : ℕ ↦ (u' - η') * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr hηu)
  filter_upwards [Filter.Ici_mem_atTop 1, hgap.eventually_gt_atTop 1] with n hn hgt
  have hEM : E n < M n := by
    have hlt : (E n : ℝ) < (M n : ℝ) := by
      linarith [Int.floor_le (η' * √(n : ℝ)), Int.le_ceil (u' * √(n : ℝ))]
    exact_mod_cast hlt
  exact (rademacher_donskerWalk_two_barrier_eq_tsum hn hu' hEM).symm

/-- **Exact Two-Barrier Formula for Standard Wiener Measure**:
for `0 < ε < x`, the `stdWienerMeasure`-probability that `‖γ‖ ≤ x` and `|γ 1| ≤ ε` equals
`∑' k : ℤ, (-1)^k * (gaussianReal 0 1).real (Set.Icc (2 * k * x - ε) (2 * k * x + ε))`. -/
theorem stdWienerMeasure_norm_le_and_abs_eval_one_le {x ε : ℝ} (hε : 0 < ε) (hεx : ε < x) :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ x ∧ |γ 1| ≤ ε} =
      ∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * x - ε) (2 * (k : ℝ) * x + ε)) := by
  let μn : ℕ → ProbabilityMeasure C(unitInterval, ℝ) := fun n ↦
    (rademacherMeasure.map (donskerWalk n rademacherStep)).toProbabilityMeasure
  have hweak : Tendsto μn atTop (𝓝 stdWienerMeasure) := rademacher_donskerWalk_tendsto
  have hμn_apply : ∀ n {A : Set C(unitInterval, ℝ)}, MeasurableSet A →
      (μn n : Measure C(unitInterval, ℝ)) A =
        rademacherMeasure {ω | donskerWalk n rademacherStep ω ∈ A} := fun n {A} hA ↦ by
    have hW_ae : AEMeasurable (donskerWalk n rademacherStep) rademacherMeasure :=
      aemeasurable_donskerWalk fun j ↦ (rademacherStep_measurable j).aemeasurable
    have : IsProbabilityMeasure (rademacherMeasure.map (donskerWalk n rademacherStep)) :=
      (Measure.isProbabilityMeasure_map_iff hW_ae).mpr inferInstance
    change ((rademacherMeasure.map (donskerWalk n rademacherStep)).toProbabilityMeasure :
        Measure C(unitInterval, ℝ)) A = _
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply_of_aemeasurable hW_ae hA]; rfl
  let G : ℝ → ℝ → ℝ := fun u' η' ↦ ∑' k : ℤ, (-1 : ℝ) ^ k *
    (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * u' - η') (2 * (k : ℝ) * u' + η'))
  let K : Set C(unitInterval, ℝ) := {γ | ‖γ‖ ≤ x ∧ |γ 1| ≤ ε}
  have hK_closed : IsClosed K := by
    change IsClosed ({γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x} ∩ {γ | |γ 1| ≤ ε})
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
        continuous_const)
  have hlo_δ : ∀ δ : ℝ, 0 < δ → δ < ε →
      G x (ε - δ) ≤ (stdWienerMeasure : Measure C(unitInterval, ℝ)).real K := fun δ _ hδε ↦ by
    obtain ⟨ht, _⟩ :=
      tendsto_rademacher_donskerWalk_two_barrier (sub_pos.mpr hδε) (by linarith : ε - δ < x)
    let A : Set C(unitInterval, ℝ) := {γ | ‖γ‖ < x ∧ |γ 1| ≤ ε - δ}
    have hA_meas : MeasurableSet A := by
      change MeasurableSet ({γ : C(unitInterval, ℝ) | ‖γ‖ < x} ∩ {γ | |γ 1| ≤ ε - δ})
      exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (isClosed_le (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
          continuous_const).measurableSet
    have ht_enn : Tendsto (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) A) atTop
        (𝓝 (ENNReal.ofReal (G x (ε - δ)))) :=
      (ENNReal.tendsto_ofReal ht).congr fun n ↦ by
        rw [measureReal_def,
          show rademacherMeasure {ω | ‖donskerWalk n rademacherStep ω‖ < x ∧
            |(donskerWalk n rademacherStep ω) 1| ≤ ε - δ} =
            (μn n : Measure C(unitInterval, ℝ)) A from (hμn_apply n hA_meas).symm,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hle_enn : ENNReal.ofReal (G x (ε - δ)) ≤
        (stdWienerMeasure : Measure C(unitInterval, ℝ)) K :=
      calc ENNReal.ofReal (G x (ε - δ))
          = limsup (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) A) atTop := ht_enn.limsup_eq.symm
        _ ≤ limsup (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) K) atTop :=
            Filter.limsup_le_limsup (Eventually.of_forall fun n ↦
              measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.trans (by linarith)⟩)
        _ ≤ (stdWienerMeasure : Measure C(unitInterval, ℝ)) K :=
            ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hK_closed
    have hG_nn : 0 ≤ G x (ε - δ) :=
      ge_of_tendsto ht (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    simpa [measureReal_def, ENNReal.toReal_ofReal hG_nn] using
      ENNReal.toReal_mono (measure_ne_top _ K) hle_enn
  have hhi_δ : ∀ δ : ℝ, 0 < δ → δ < x - ε →
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real K ≤ G (x + 2 * δ) (ε + δ) :=
    fun δ hδ hδx ↦ by
    obtain ⟨ht, _⟩ := tendsto_rademacher_donskerWalk_two_barrier (by positivity : 0 < ε + δ)
      (by linarith : ε + δ < x + 2 * δ)
    let U : Set C(unitInterval, ℝ) := {γ | ‖γ‖ < x + δ ∧ |γ 1| < ε + δ}
    let B : Set C(unitInterval, ℝ) := {γ | ‖γ‖ < x + 2 * δ ∧ |γ 1| ≤ ε + δ}
    have hU_open : IsOpen U := by
      change IsOpen ({γ : C(unitInterval, ℝ) | ‖γ‖ < x + δ} ∩ {γ | |γ 1| < ε + δ})
      exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
          continuous_const)
    have hB_meas : MeasurableSet B := by
      change MeasurableSet ({γ : C(unitInterval, ℝ) | ‖γ‖ < x + 2 * δ} ∩ {γ | |γ 1| ≤ ε + δ})
      exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (isClosed_le (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
          continuous_const).measurableSet
    have ht_enn : Tendsto (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) B) atTop
        (𝓝 (ENNReal.ofReal (G (x + 2 * δ) (ε + δ)))) :=
      (ENNReal.tendsto_ofReal ht).congr fun n ↦ by
        rw [measureReal_def,
          show rademacherMeasure {ω | ‖donskerWalk n rademacherStep ω‖ < x + 2 * δ ∧
            |(donskerWalk n rademacherStep ω) 1| ≤ ε + δ} =
            (μn n : Measure C(unitInterval, ℝ)) B from (hμn_apply n hB_meas).symm,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hG_nn : 0 ≤ G (x + 2 * δ) (ε + δ) :=
      ge_of_tendsto ht (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    have hle_enn : (stdWienerMeasure : Measure C(unitInterval, ℝ)) K ≤
        ENNReal.ofReal (G (x + 2 * δ) (ε + δ)) :=
      calc (stdWienerMeasure : Measure C(unitInterval, ℝ)) K
          ≤ (stdWienerMeasure : Measure C(unitInterval, ℝ)) U :=
            measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
        _ ≤ liminf (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) U) atTop :=
            ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU_open
        _ ≤ liminf (fun n ↦ (μn n : Measure C(unitInterval, ℝ)) B) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
              measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, h2.le⟩)
        _ = ENNReal.ofReal (G (x + 2 * δ) (ε + δ)) := ht_enn.liminf_eq
    simpa [measureReal_def, ENNReal.toReal_ofReal hG_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  have hx_pos : 0 < x := hε.trans hεx
  have hG_cont : ∀ {un ηn : ℕ → ℝ},
      Tendsto un atTop (𝓝 x) → Tendsto ηn atTop (𝓝 ε) →
      (∀ m, 0 < ηn m ∧ ηn m < un m ∧ x ≤ un m) →
      Tendsto (fun m ↦ G (un m) (ηn m)) atTop (𝓝 (G x ε)) :=
    fun {un ηn} hun hηn hcond ↦ by
    let fm : ℕ → ℤ → ℝ := fun m k ↦ (-1 : ℝ) ^ k *
      (gaussianReal 0 1).real (Set.Icc (2 * (k : ℝ) * un m - ηn m) (2 * (k : ℝ) * un m + ηn m))
    refine tendsto_tsum_of_dominated_convergence (f := fm)
      ((summable_exp_neg_mul_int_sq (c := x ^ 2 / 2) (by positivity)).mul_left 2) (fun k ↦ ?_) ?_
    · refine Tendsto.const_mul ((-1 : ℝ) ^ k) (Metric.tendsto_atTop.mpr fun r hr ↦ ?_)
      obtain ⟨M₁, hM₁⟩ :=
        (Metric.tendsto_atTop.mp ((hun.const_mul (2 * (k : ℝ))).sub hηn)) (r / 2) (half_pos hr)
      obtain ⟨M₂, hM₂⟩ :=
        (Metric.tendsto_atTop.mp ((hun.const_mul (2 * (k : ℝ))).add hηn)) (r / 2) (half_pos hr)
      refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
      have h1 := hM₁ m ((le_max_left _ _).trans hm)
      have h2 := hM₂ m ((le_max_right _ _).trans hm)
      rw [Real.dist_eq] at h1 h2 ⊢
      linarith [abs_gaussianReal_Icc_sub_le (2 * (k : ℝ) * x - ε) (2 * (k : ℝ) * x + ε)
        (2 * (k : ℝ) * un m - ηn m) (2 * (k : ℝ) * un m + ηn m)]
    · refine Eventually.of_forall fun m k ↦ ?_
      obtain ⟨hη_m, hηu_m, _⟩ := hcond m
      obtain ⟨_, hbd_m⟩ := tendsto_rademacher_donskerWalk_two_barrier hη_m hηu_m
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs ((-1 : ℝ) ^ k), norm_neg_one_zpow,
        one_mul, abs_of_nonneg measureReal_nonneg]
      refine (hbd_m k).trans ?_; gcongr
  let c0 : ℝ := min ε (x - ε) / 2
  have hc0 : 0 < c0 := half_pos (lt_min hε (sub_pos.mpr hεx))
  have hc0_eps : c0 ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hc0_gap : c0 ≤ (x - ε) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  let δn : ℕ → ℝ := fun m ↦ c0 / ((m : ℝ) + 1)
  have hδn_pos : ∀ m, 0 < δn m := fun m ↦ div_pos hc0 (by positivity)
  have hδn_le : ∀ m, δn m ≤ c0 := fun m ↦
    div_le_self hc0.le (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have hδn_lim : Tendsto δn atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlo_lim : Tendsto (fun m ↦ G x (ε - δn m)) atTop (𝓝 (G x ε)) :=
    hG_cont tendsto_const_nhds (by simpa using tendsto_const_nhds.sub hδn_lim) fun m ↦
      ⟨by linarith [hδn_le m, hc0_eps], by linarith [hδn_pos m], le_rfl⟩
  have hhi_lim : Tendsto (fun m ↦ G (x + 2 * δn m) (ε + δn m)) atTop (𝓝 (G x ε)) :=
    hG_cont (by simpa using tendsto_const_nhds.add (hδn_lim.const_mul 2))
      (by simpa using tendsto_const_nhds.add hδn_lim) fun m ↦
      ⟨by linarith [hδn_pos m], by linarith [hδn_pos m], by linarith [hδn_pos m]⟩
  exact le_antisymm
    (ge_of_tendsto hhi_lim (Eventually.of_forall fun m ↦
      hhi_δ (δn m) (hδn_pos m) (by linarith [hδn_le m, hc0_gap])))
    (le_of_tendsto hlo_lim (Eventually.of_forall fun m ↦
      hlo_δ (δn m) (hδn_pos m) (by linarith [hδn_le m, hc0_eps])))

/-- **Domain-authentic `[Nontrivial]` witnesses for two-barrier lattice reflection and Wiener
measure**:
1. For `n = 2, M = 1, y = 0` (`4` walks of length `2`), `2` walks end at `0` while `0` stay strictly
   inside `(-1, 1)` (matching `card_binaryWalkPos_end_and_forall_abs_lt`).
2. On `Nontrivial C(unitInterval, ℝ)`, `{γ | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1}` has strictly positive and
   strictly sub-unit `stdWienerMeasure`-probability, whereas collapsing the barrier to `x = 0`
   yields probability `0`. -/
theorem exists_twoBarrierReflection_witness :
    Nontrivial C(unitInterval, ℝ) ∧
      (∀ (n : ℕ), n = 2 →
        (#{ε : Fin n → Bool |
            binaryWalkPos 0 ε n = 0 ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < 1} : ℤ) = 0 ∧
        (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 0} : ℤ) = 2) ∧
      0 < (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1} ∧
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1} < 1 ∧
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 0 ∧ |γ 1| ≤ 1} = 0 := by
  have hnt : Nontrivial C(unitInterval, ℝ) := ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun f : C(unitInterval, ℝ) ↦ f 0) h; norm_num at h0⟩⟩
  have hlattice : ∀ (n : ℕ), n = 2 →
      (#{ε : Fin n → Bool |
          binaryWalkPos 0 ε n = 0 ∧ ∀ j ≤ n, |binaryWalkPos 0 ε j| < 1} : ℤ) = 0 ∧
      (#{ε : Fin n → Bool | binaryWalkPos 0 ε n = 0} : ℤ) = 2 := by
    rintro _ rfl; refine ⟨?_, ?_⟩
    · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ε _ ⟨_, hstay⟩
      have h1 := hstay 1 (by norm_num)
      rw [binaryWalkPos_succ_of_lt 0 ε (by norm_num), binaryWalkPos_zero, zero_add, abs_binaryStep]
        at h1
      exact lt_irrefl 1 h1
    · have hset : ({ε : Fin 2 → Bool | binaryWalkPos 0 ε 2 = 0} : Finset (Fin 2 → Bool)) =
          {fun j ↦ decide (j = 0), fun j ↦ decide (j = 1)} := by
        ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [binaryWalkPos_end 0 ε, zero_add]
        constructor
        · intro hend
          have hc1 : #{j : Fin 2 | ε j = true} = 1 := by omega
          rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
          have hmem : ∀ j : Fin 2, ε j = true ↔ j = a := fun j ↦ by
            simpa [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp ha j
          fin_cases a
          · left; ext j; fin_cases j <;> simp_all
          · right; ext j; fin_cases j <;> simp_all
        · rintro (rfl | rfl) <;> decide
      have hne : (fun j : Fin 2 ↦ decide (j = 0)) ≠ fun j : Fin 2 ↦ decide (j = 1) := by
        intro h; have := congrFun h 0; revert this; decide
      rw [hset, Finset.card_pair hne]; norm_num
  let R := unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess
  have hR_law : HasLaw R stdWienerMeasure stdWienerInfinitePi :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
      continuous_gluedWienerProcess
  have hmeas_ev : MeasurableSet ({γ : C(unitInterval, ℝ) | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1}) := by
    change MeasurableSet ({γ : C(unitInterval, ℝ) | ‖γ‖ ≤ 2} ∩ {γ | |γ 1| ≤ 1})
    exact (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
        continuous_const).measurableSet
  have hwiener_pos :
      0 < (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1} := by
    rw [measureReal_def, ← hR_law.map_eq, Measure.map_apply (measurable_unitIntervalRestrict
      continuous_gluedWienerProcess measurable_gluedWienerProcess) hmeas_ev, ← measureReal_def]
    refine (isBrownianReal_gluedWienerProcess.probReal_stay_Icc_pos one_pos 1).trans_le
      (measureReal_mono fun ω hω ↦ ⟨?_, ?_⟩)
    · refine (ContinuousMap.norm_le (R ω) (by norm_num)).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs, unitIntervalRestrict_apply]
      exact (hω ⟨t.val, t.property.1⟩ (NNReal.coe_le_coe.mp (show t.val ≤
          1 from t.property.2))).trans (by norm_num)
    · change |R ω 1| ≤ 1
      rw [unitIntervalRestrict_apply,
        show (⟨(1 : unitInterval).val, (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 from rfl]
      exact hω 1 le_rfl
  have hwiener_lt :
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 2 ∧ |γ 1| ≤ 1} < 1 := by
    have hmap1 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
        ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' Set.Icc (-1) 1) =
        (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Icc,
        stdWienerMeasure_map_eval_one]
    have hpos_compl : 0 < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)ᶜ := by
      refine lt_of_lt_of_le ?_
        (measureReal_mono (μ := gaussianReal 0 1) fun x (hx : x ∈ Set.Ioo 1 2) ↦ by
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; exact Or.inr hx.1)
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top _ _⟩
      rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.ofReal_pos]
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
        (integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono fun x hx ↦
        ⟨(gaussianPDFReal_pos 0 1 x one_ne_zero).ne', hx⟩)
    have hlt1 : (gaussianReal 0 1).real (Set.Icc (-1) 1) < 1 := by
      linarith [measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
        (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc, probReal_univ (μ := gaussianReal 0 1)]
    exact (measureReal_mono fun _ hγ ↦ abs_le.mp (Set.mem_ofPred_eq.mp hγ).2).trans_lt
      (hmap1 ▸ hlt1)
  have hzero :
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real {γ | ‖γ‖ ≤ 0 ∧ |γ 1| ≤ 1} = 0 := by
    have hsub0 : {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ 0 ∧ |γ 1| ≤ 1} ⊆
        (fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' {0} := fun γ hγ ↦ by
      simp [norm_eq_zero.mp (le_antisymm hγ.1 (norm_nonneg _))]
    have hnull : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
        ((fun γ : C(unitInterval, ℝ) ↦ γ 1) ⁻¹' {0}) = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rw [measureReal_def, ← Measure.map_apply (ContinuousMap.measurable_eval 1)
        (measurableSet_singleton 0), stdWienerMeasure_map_eval_one, measure_singleton,
        ENNReal.toReal_zero]
    exact le_antisymm ((measureReal_mono hsub0).trans hnull.le) measureReal_nonneg
  exact ⟨hnt, hlattice, hwiener_pos, hwiener_lt, hzero⟩

end WienerTwoBarrierFormula

end ProbabilityTheory
