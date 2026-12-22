module

public import PaperLib.Analysis.FiniteFieldRestriction.Bilinear

import PaperLib.Combinatorics.FiniteFieldIncidence.LundPhamVinh
import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Dyadic Grid Incidence Bounds

Orthogonal-frame incidence transfer and dyadic grid intersection bounds over prime fields
`ZMod p` in which `-1` is not a square ($p \equiv 3 \pmod{4}$). By rotating each orthogonal
line pair via an orientation-preserving orthogonal frame and combining the Lund--Pham--Vinh
direction-sensitive incidence theorem, the symmetric Stevens--de Zeeuw Cartesian product
incidence theorem, and Vinh's point--line incidence bound across dyadic line-richness buckets,
we establish the dyadic grid intersection sum bound `exists_const_dyadicGridInter_sum_le` used
in the prime-field planar rectangle decomposition.

## Main declarations

* `FiniteFieldRestriction.dyadicLines`, `FiniteFieldRestriction.dyadicLines_def`,
  `FiniteFieldRestriction.mem_dyadicLines_iff`, `FiniteFieldRestriction.mem_dyadic_log`:
  dyadic line-richness buckets `[a, 2a)` in a fixed direction and logarithmic bucket membership.
* `FiniteFieldRestriction.gridInter`, `FiniteFieldRestriction.gridInter_def`,
  `FiniteFieldRestriction.mem_gridInter_iff`, `FiniteFieldRestriction.gridInter_comm`:
  points of `A` lying simultaneously on lines from two line families.
* `FiniteFieldRestriction.exists_const_dyadicGridInter_sum_le`: uniform dyadic grid intersection
  sum bound over prime fields `ZMod p` with `¬ IsSquare (-1 : ZMod p)` under standard Lean
  axioms.
* `FiniteFieldRestriction.exists_prime_zmod_dyadicGridInter_witness`,
  `FiniteFieldRestriction.gridInter_zmod3_witness`: joint-satisfiability witness for
  `exists_const_dyadicGridInter_sum_le` using primes `p ≡ 3 [MOD 4]` and concrete `ZMod 3`
  grid-intersection witness.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset FiniteFieldIncidence Real

namespace FiniteFieldRestriction

/-! ### 1. Orthogonal-Frame Bijection and Grid Incidence Transfer -/

section OrthoFrame

variable {F : Type*} [Field F]

private lemma one_add_sq_ne_zero (hns : ¬ IsSquare (-1 : F)) (m : F) : 1 + m ^ 2 ≠ 0 :=
  fun h0 ↦ hns ⟨m, by linear_combination -h0⟩

private def orthoTransform : Direction F → F × F → F × F
  | .vertical, p => p
  | .slope m, p => (-m * p.1 + p.2, p.1 + m * p.2)

private lemma orthoTransform_injective (hns : ¬ IsSquare (-1 : F)) (θ : Direction F) :
    Function.Injective (orthoTransform θ) := by
  cases θ with
  | vertical => exact fun _ _ h ↦ h
  | slope m =>
    intro p q h
    have hD := one_add_sq_ne_zero hns m
    have ⟨h1, h2⟩ := Prod.mk.inj h
    have hx : (1 + m ^ 2) * (p.1 - q.1) = 0 := by linear_combination -m * h1 + h2
    have hy : (1 + m ^ 2) * (p.2 - q.2) = 0 := by linear_combination h1 + m * h2
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hD))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hD))

private def lineOfEq [DecidableEq F] (A B C : F) : AffineLine F :=
  if B = 0 then .vertical (-C / A) else .nonVertical (-A / B) (-C / B)

private lemma mem_lineOfEq_iff [DecidableEq F] {A B C : F} (hAB : A ≠ 0 ∨ B ≠ 0) (p : F × F) :
    AffineLine.mem p (lineOfEq A B C) ↔ A * p.1 + B * p.2 + C = 0 := by
  dsimp only [lineOfEq]
  split_ifs with hB
  · have hA := hAB.resolve_right (not_not.mpr hB)
    simp only [AffineLine.mem_vertical, hB, zero_mul, add_zero]
    exact ⟨fun hp ↦ by rw [hp]; field_simp [hA]; ring,
      fun h ↦ by field_simp [hA]; linear_combination h⟩
  · simp only [AffineLine.mem_nonVertical]
    exact ⟨fun hp ↦ by
        have h := congrArg (B * ·) hp; field_simp [hB] at h; linear_combination h,
      fun h ↦ by field_simp [hB]; linear_combination h⟩

private def orthoMapLine [DecidableEq F] : Direction F → AffineLine F → AffineLine F
  | .vertical, ℓ => ℓ
  | .slope m, .vertical x₀ => lineOfEq (-m) 1 (-x₀ * (1 + m ^ 2))
  | .slope m, .nonVertical s b => lineOfEq (-s * m - 1) (s - m) (b * (1 + m ^ 2))

private lemma mem_orthoMapLine_iff [DecidableEq F] (hns : ¬ IsSquare (-1 : F)) (θ : Direction F)
    (ℓ : AffineLine F) (p : F × F) :
    (orthoMapLine θ ℓ).mem (orthoTransform θ p) ↔ ℓ.mem p := by
  cases θ with
  | vertical => rfl
  | slope m =>
    have hD := one_add_sq_ne_zero hns m
    cases ℓ with
    | vertical x₀ =>
      rw [orthoMapLine, mem_lineOfEq_iff (Or.inr one_ne_zero), orthoTransform,
        AffineLine.mem_vertical, show -m * (-m * p.1 + p.2) + 1 * (p.1 + m * p.2) +
          -x₀ * (1 + m ^ 2) = (1 + m ^ 2) * (p.1 - x₀) by ring,
        mul_eq_zero, or_iff_right hD, sub_eq_zero]
    | nonVertical s b =>
      have hAB : -s * m - 1 ≠ 0 ∨ s - m ≠ 0 := by
        by_cases hsm : s - m = 0
        · left
          have hs := sub_eq_zero.mp hsm
          subst s
          exact fun h0 ↦ hD (by linear_combination -h0)
        · exact Or.inr hsm
      rw [orthoMapLine, mem_lineOfEq_iff hAB, orthoTransform, AffineLine.mem_nonVertical,
        show (-s * m - 1) * (-m * p.1 + p.2) + (s - m) * (p.1 + m * p.2) + b * (1 + m ^ 2) =
          (1 + m ^ 2) * (s * p.1 + b - p.2) by ring,
        mul_eq_zero, or_iff_right hD, sub_eq_zero, eq_comm]

private lemma affineLine_eq_of_mem_iff {ℓ₁ ℓ₂ : AffineLine F}
    (h : ∀ p : F × F, AffineLine.mem p ℓ₁ ↔ AffineLine.mem p ℓ₂) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | vertical x₀ =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).2)
      rfl rfl ((h (x₀, 0)).mp rfl) ((h (x₀, 1)).mp rfl)
  | nonVertical m b =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).1)
      (by simp) (by simp) ((h (0, b)).mp (by simp)) ((h (1, m + b)).mp (by simp))

private lemma orthoMapLine_injective [DecidableEq F] (hns : ¬ IsSquare (-1 : F))
    (θ : Direction F) : Function.Injective (orthoMapLine θ) := fun ℓ₁ ℓ₂ h ↦
  affineLine_eq_of_mem_iff fun p ↦ by
    rw [← mem_orthoMapLine_iff hns θ ℓ₁ p, ← mem_orthoMapLine_iff hns θ ℓ₂ p, h]

private lemma pointLineIncidences_ortho_image [Fintype F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (θ : Direction F) (P : Finset (F × F))
    (L : Finset (AffineLine F)) :
    pointLineIncidences (P.image (orthoTransform θ)) (L.image (orthoMapLine θ)) =
      pointLineIncidences P L := by
  rw [pointLineIncidences_eq_card_filter, pointLineIncidences_eq_card_filter]
  symm
  refine Finset.card_bij (fun q _ ↦ (orthoTransform θ q.1, orthoMapLine θ q.2)) ?_ ?_ ?_
  · intro q hq
    rcases mem_filter.mp hq with ⟨hpℓ, hm⟩
    rcases mem_product.mp hpℓ with ⟨hp, hℓ⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hℓ⟩,
      (mem_orthoMapLine_iff hns θ q.2 q.1).mpr hm⟩
  · exact fun _ _ _ _ heq ↦ Prod.ext (orthoTransform_injective hns θ (Prod.mk.inj heq).1)
      (orthoMapLine_injective hns θ (Prod.mk.inj heq).2)
  · intro q hq
    rcases mem_filter.mp hq with ⟨hpℓ, hm⟩
    rcases mem_product.mp hpℓ with ⟨hp, hℓ⟩
    rcases mem_image.mp hp with ⟨p₀, hp₀, hp₀e⟩
    rcases mem_image.mp hℓ with ⟨ℓ₀, hℓ₀, hℓ₀e⟩
    exact ⟨(p₀, ℓ₀), mem_filter.mpr ⟨mem_product.mpr ⟨hp₀, hℓ₀⟩,
      (mem_orthoMapLine_iff hns θ ℓ₀ p₀).mp (hp₀e ▸ hℓ₀e ▸ hm)⟩, Prod.ext hp₀e hℓ₀e⟩

private def coordAlongPerp : Direction F → AffineLine F → F
  | .vertical, .vertical x₀ => x₀
  | .slope _, .nonVertical _ b => b
  | _, _ => 0

private def coordAlongDir : Direction F → AffineLine F → F
  | .vertical, .nonVertical _ b => b
  | .slope _, .vertical x₀ => x₀
  | .slope m, .nonVertical _ b => m * b
  | .vertical, .vertical _ => 0

private lemma orthoTransform_eq_coords [DecidableEq F] (θ : Direction F) {ℓ₁ ℓ₂ : AffineLine F}
    {x : F × F} (h₁ : ℓ₁.direction = θ) (hm₁ : ℓ₁.mem x) (h₂ : ℓ₂.direction = θ.perp)
    (hm₂ : ℓ₂.mem x) : orthoTransform θ x = (coordAlongPerp θ ℓ₁, coordAlongDir θ ℓ₂) := by
  cases θ with
  | vertical =>
    cases ℓ₁ with
    | nonVertical _ _ => simp at h₁
    | vertical x₀ =>
      cases ℓ₂ with
      | vertical _ => simp at h₂
      | nonVertical s b =>
        have hs : s = 0 := Direction.slope.inj (by simpa using h₂)
        subst s
        exact Prod.ext hm₁ (by simpa [orthoTransform, coordAlongDir] using hm₂)
  | slope m =>
    cases ℓ₁ with
    | vertical _ => simp at h₁
    | nonVertical s b =>
      have hs : s = m := Direction.slope.inj (by simpa using h₁)
      subst s
      have hfst : -m * x.1 + x.2 = b := by
        simp only [AffineLine.mem_nonVertical] at hm₁; linear_combination hm₁
      by_cases hm : m = 0
      · subst m
        cases ℓ₂ with
        | nonVertical _ _ => simp at h₂
        | vertical x₀ =>
          exact Prod.ext (by simpa [orthoTransform, coordAlongPerp] using hfst)
            (by simpa [orthoTransform, coordAlongDir] using hm₂)
      · rw [Direction.perp_slope_of_ne_zero hm] at h₂
        cases ℓ₂ with
        | vertical _ => simp at h₂
        | nonVertical s' b' =>
          have hs' : s' = -m⁻¹ := Direction.slope.inj (by simpa using h₂)
          subst s'
          refine Prod.ext hfst ?_
          simp only [AffineLine.mem_nonVertical] at hm₂
          simp only [orthoTransform, coordAlongDir]
          have hmul := congrArg (m * ·) hm₂
          field_simp [hm] at hmul
          linear_combination hmul

/-- Points of `A` covered simultaneously by a line in `L₁` and a line in `L₂`. -/
def gridInter [DecidableEq F] (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    Finset (F × F) :=
  A.filter fun x ↦ (∃ ℓ ∈ L₁, ℓ.mem x) ∧ (∃ ℓ' ∈ L₂, ℓ'.mem x)

/-- Definitional unfolding of `gridInter`. -/
theorem gridInter_def [DecidableEq F] (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    gridInter A L₁ L₂ =
      A.filter fun x ↦ (∃ ℓ ∈ L₁, ℓ.mem x) ∧ (∃ ℓ' ∈ L₂, ℓ'.mem x) := by
  rw [gridInter]

@[simp] theorem mem_gridInter_iff [DecidableEq F] {A : Finset (F × F)}
    {L₁ L₂ : Finset (AffineLine F)} {x : F × F} :
    x ∈ gridInter A L₁ L₂ ↔ x ∈ A ∧ (∃ ℓ ∈ L₁, ℓ.mem x) ∧ (∃ ℓ' ∈ L₂, ℓ'.mem x) := by
  simp [gridInter]

/-- Symmetry of `gridInter` in its two line-family arguments. -/
theorem gridInter_comm [DecidableEq F] (A : Finset (F × F))
    (L₁ L₂ : Finset (AffineLine F)) : gridInter A L₁ L₂ = gridInter A L₂ L₁ := by
  ext x; simp [gridInter, and_comm]

private lemma pointLineIncidences_gridInter_le_of_sdz {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) {C₀ C : ℝ} (hC : 0 ≤ C)
    (hSdZ : ∀ (X Y : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
      (min X.card Y.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
      (pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
        C * (min ((X.card : ℝ) ^ (3 / 4 : ℝ) * (Y.card : ℝ) ^ (1 / 2 : ℝ))
              ((X.card : ℝ) ^ (1 / 2 : ℝ) * (Y.card : ℝ) ^ (3 / 4 : ℝ)) *
            (L.card : ℝ) ^ (3 / 4 : ℝ) + (X.card : ℝ) * (Y.card : ℝ) + (L.card : ℝ)))
    (θ : Direction (ZMod p)) (A : Finset (ZMod p × ZMod p))
    (L₁ L₂ L : Finset (AffineLine (ZMod p)))
    (hL₁ : ∀ ℓ ∈ L₁, ℓ.direction = θ) (hL₂ : ∀ ℓ' ∈ L₂, ℓ'.direction = θ.perp)
    (hcut : (L₁.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (pointLineIncidences (gridInter A L₁ L₂) L : ℝ) ≤
      C * ((L₁.card : ℝ) ^ (3 / 4 : ℝ) * (L₂.card : ℝ) ^ (1 / 2 : ℝ) *
          (L.card : ℝ) ^ (3 / 4 : ℝ) + (L₁.card : ℝ) * (L₂.card : ℝ) + (L.card : ℝ)) := by
  let X := L₁.image (coordAlongPerp θ)
  let Y := L₂.image (coordAlongDir θ)
  let L' := L.image (orthoMapLine θ)
  have hXc : (X.card : ℝ) ≤ (L₁.card : ℝ) := Nat.cast_le.mpr card_image_le
  have hYc : (Y.card : ℝ) ≤ (L₂.card : ℝ) := Nat.cast_le.mpr card_image_le
  have hL'c : L'.card = L.card := card_image_of_injective L (orthoMapLine_injective hns θ)
  have hsub : (gridInter A L₁ L₂).image (orthoTransform θ) ⊆ X ×ˢ Y := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases (mem_gridInter_iff.mp hx).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    rw [orthoTransform_eq_coords θ (hL₁ ℓ₁ hℓ₁) hm₁ (hL₂ ℓ₂ hℓ₂) hm₂]
    exact mem_product.mpr ⟨mem_image_of_mem _ hℓ₁, mem_image_of_mem _ hℓ₂⟩
  have hinc : pointLineIncidences (gridInter A L₁ L₂) L ≤ pointLineIncidences (X ×ˢ Y) L' := by
    rw [← pointLineIncidences_ortho_image hns θ]
    exact pointLineIncidences_mono hsub Subset.rfl
  refine ((Nat.cast_le (α := ℝ)).mpr hinc).trans ((hSdZ X Y L' (by
    rw [hL'c]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hXc)
      (Nat.cast_nonneg _)).trans hcut)).trans ?_)
  rw [hL'c]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by gcongr)) (by positivity))
    (mul_le_mul hXc hYc (Nat.cast_nonneg _) (Nat.cast_nonneg _))) le_rfl) hC

end OrthoFrame

/-! ### 2. Exact Algebraic `rpow` Inequalities -/

section Algebra

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

private lemma rpow_pow_eq {x r : ℝ} {k m : ℕ} (hx : 0 ≤ x) (h : r * (k : ℝ) = m) :
    (x ^ r) ^ k = x ^ m := by rw [← rpow_natCast, ← rpow_mul hx, h, rpow_natCast]

private lemma rpow_le_of_le_rpow {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hab : a * b = 1) (h : x ≤ y ^ a) : x ^ b ≤ y := by
  have h1 := rpow_le_rpow hx h hb
  rwa [← rpow_mul hy, hab, rpow_one] at h1

private lemma pow_le_rpow_of_pow_le {x M : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : 0 < k)
    (h : x ^ k ≤ M) : x ≤ M ^ ((k : ℝ)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := rpow_le_rpow (pow_nonneg hx k) h (inv_nonneg.mpr hkpos.le)
  rwa [← rpow_natCast x k, ← rpow_mul hx, mul_inv_cancel₀ hkpos.ne', rpow_one] at h1

private lemma rpow_bound_of_pow_le {x C n e : ℝ} {k m : ℕ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hn : 1 ≤ n)
    (hk : 0 < k) (hm : (m : ℝ) * (k : ℝ)⁻¹ ≤ e) (h : x ^ k ≤ C * n ^ m) :
    x ≤ C ^ ((k : ℝ)⁻¹) * n ^ e := by
  have hn0 : 0 < n := by linarith
  have hr := pow_le_rpow_of_pow_le hx hk h
  rw [mul_rpow hC (pow_nonneg hn0.le _), ← rpow_natCast n m, ← rpow_mul hn0.le] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn hm) (by positivity))

private lemma ab_lower {n a b : ℝ} (hn0 : 0 < n) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) : n ^ (14 / 17 : ℝ) / 4 ≤ a * b := by
  have h := mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
  rwa [show n ^ (7 / 17 : ℝ) / 2 * (n ^ (7 / 17 : ℝ) / 2) =
    (n ^ (7 / 17 : ℝ) * n ^ (7 / 17 : ℝ)) / 4 by ring,
    rpow_mul_rpow_eq hn0 (by norm_num : (7 / 17 : ℝ) + 7 / 17 = 14 / 17)] at h

private lemma alg_case_vinh {n p t s₁ s₂ a b u : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (ht : 0 < t)
    (hs₂ : 0 < s₂) (hu0 : 0 < u) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) (hu : u ≤ 4 * s₁ * s₂) (hcut : p ^ 2 < t * n)
    (hv₁ : t * s₁ * a ^ 2 ≤ 4 * p * n) (hv₂ : t * s₂ * b ^ 2 ≤ 4 * p * n) :
    t * u * a * b ≤ 256 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hmul : (t * u * a * b) * (t * a * b) ≤ 64 * p ^ 2 * n ^ 2 :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * s₂) * a * b) * (t * a * b)).trans_eq
      (by ring : _ = 4 * ((t * s₁ * a ^ 2) * (t * s₂ * b ^ 2)))).trans
      ((by gcongr : _ ≤ 4 * ((4 * p * n) * (4 * p * n))).trans_eq (by ring))
  have hden : p ^ 2 * (n ^ (14 / 17 : ℝ) / (4 * n)) ≤ t * a * b :=
    (by ring : _ = (p ^ 2 / n) * (n ^ (14 / 17 : ℝ) / 4)).trans_le
      ((mul_le_mul ((div_lt_iff₀ hn0).mpr hcut).le (ab_lower hn0 ha hb)
        (by positivity) ht.le).trans_eq (by ring))
  have h2 : (256 * n ^ (37 / 17 : ℝ)) * (p ^ 2 * (n ^ (14 / 17 : ℝ) / (4 * n))) =
      64 * p ^ 2 * n ^ 2 :=
    (by ring : _ = 64 * p ^ 2 * ((n ^ (37 / 17 : ℝ) * n ^ (14 / 17 : ℝ)) / n)).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (37 / 17 : ℝ) + 14 / 17 = (3 : ℕ)), rpow_natCast]
      field_simp [hn0.ne'])
  exact (le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left hden
    (by positivity : 0 ≤ t * u * a * b)).trans hmul).trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1b {n t s₁ s₂ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hu0 : 0 < u) (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a)
    (hb : n ^ (7 / 17 : ℝ) / 2 ≤ b) (hu : u ≤ 4 * s₁ * s₂) (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2)
    (hb_lpv : t * s₁ * a ≤ K₁ * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ))) :
    t * u * a * b ≤ 64 * K₁ ^ 2 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hsa : s₁ * a ^ 2 ≤ K₁ ^ 2 * n := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (le_of_mul_le_mul_left (by linarith : t * (s₁ * a) ≤
        t * (K₁ * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ))) ht) 2
    simp only [mul_pow] at hsq
    rw [rpow_pow_eq hs₁.le (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)),
      rpow_pow_eq hn0.le (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)), pow_one, pow_one] at hsq
    exact le_of_mul_le_mul_left (by nlinarith : s₁ * (s₁ * a ^ 2) ≤ s₁ * (K₁ ^ 2 * n)) hs₁
  have hmul : (t * u * a * b) * (a * b) ≤ 16 * K₁ ^ 2 * n ^ 3 :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * s₂) * a * b) * (a * b)).trans_eq
      (by ring : _ = 4 * ((s₁ * a ^ 2) * (t * s₂ * b ^ 2)))).trans
      ((by gcongr : _ ≤ 4 * ((K₁ ^ 2 * n) * (4 * n ^ 2))).trans_eq (by ring))
  have h2 : (64 * K₁ ^ 2 * n ^ (37 / 17 : ℝ)) * (n ^ (14 / 17 : ℝ) / 4) = 16 * K₁ ^ 2 * n ^ 3 :=
    (by ring : _ = 16 * K₁ ^ 2 * (n ^ (37 / 17 : ℝ) * n ^ (14 / 17 : ℝ))).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (37 / 17 : ℝ) + 14 / 17 = (3 : ℕ)), rpow_natCast])
  exact (le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left (ab_lower hn0 ha hb)
    (by positivity : 0 ≤ t * u * a * b)).trans hmul).trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1c {n t s₁ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a) (hb_hi : b ≤ n ^ (1 / 2 : ℝ))
    (hu : u ≤ 4 * s₁ * a) (hb0 : 0 < b)
    (hc_lpv : t * s₁ * a ≤ K₁ * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))) :
    t * u * a * b ≤ 8 * K₁ ^ 3 * n ^ (41 / 17 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have htsa3 : t * s₁ * a ^ 3 ≤ K₁ ^ 3 * n ^ 2 := by
    have h3 := pow_le_pow_left₀ (by positivity) hc_lpv 3
    simp only [mul_pow] at h3
    rw [rpow_pow_eq ht.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ)),
      rpow_pow_eq hs₁.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ)),
      rpow_pow_eq hn0.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ))] at h3
    exact le_of_mul_le_mul_left (by nlinarith : (t ^ 2 * s₁ ^ 2) * (t * s₁ * a ^ 3) ≤
      (t ^ 2 * s₁ ^ 2) * (K₁ ^ 3 * n ^ 2)) (by positivity)
  have hmul : (t * u * a * b) * (n ^ (7 / 17 : ℝ) / 2) ≤ 4 * K₁ ^ 3 * n ^ (5 / 2 : ℝ) :=
    ((by gcongr : _ ≤ (t * (4 * s₁ * a) * a * b) * a).trans_eq
      (by ring : _ = 4 * (t * s₁ * a ^ 3) * b)).trans
      ((by gcongr : _ ≤ 4 * (K₁ ^ 3 * n ^ 2) * n ^ (1 / 2 : ℝ)).trans_eq
        ((by ring : _ = 4 * K₁ ^ 3 * (n ^ (2 : ℕ) * n ^ (1 / 2 : ℝ))).trans (by
          rw [← rpow_natCast n 2,
            rpow_mul_rpow_eq hn0 (by norm_num : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2)])))
  have h2 : (8 * K₁ ^ 3 * n ^ (71 / 34 : ℝ)) * (n ^ (7 / 17 : ℝ) / 2) =
      4 * K₁ ^ 3 * n ^ (5 / 2 : ℝ) :=
    (by ring : _ = 4 * K₁ ^ 3 * (n ^ (71 / 34 : ℝ) * n ^ (7 / 17 : ℝ))).trans (by
      rw [rpow_mul_rpow_eq hn0 (by norm_num : (71 / 34 : ℝ) + 7 / 17 = 5 / 2)])
  exact (le_of_mul_le_mul_right (hmul.trans_eq h2.symm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_branch_L1d {n t s₁ s₂ a b u K₁ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₂ : 0 < s₂)
    (ha0 : 0 < a) (hb0 : 0 < b) (hK₁ : 0 < K₁) (hu : u ≤ 4 * s₁ * s₂) (hs₂b : s₂ * b ≤ n)
    (hd_lpv : t * s₁ * a ≤ K₁ * n) : t * u * a * b ≤ 4 * K₁ * n ^ (41 / 17 : ℝ) :=
  (((by gcongr : _ ≤ t * (4 * s₁ * s₂) * a * b).trans_eq
    (by ring : _ = 4 * ((t * s₁ * a) * (s₂ * b)))).trans
    ((by gcongr : _ ≤ 4 * ((K₁ * n) * n)).trans_eq (by ring : _ = 4 * K₁ * n ^ 2))).trans
    (mul_le_mul_of_nonneg_left (by
      rw [← rpow_natCast n 2]; exact rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity))

private lemma alg_L1a_pow9 {n t s₁ a K₁ : ℝ} (hn0 : 0 < n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (ha0 : 0 < a)
    (ha_lpv : t * s₁ * a ≤ K₁ * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ))) :
    t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7 := by
  have h9 := pow_le_pow_left₀ (by positivity) ha_lpv 9
  simp only [mul_pow] at h9
  rw [rpow_pow_eq ht.le (by norm_num : (7 / 9 : ℝ) * (9 : ℕ) = (7 : ℕ)),
    rpow_pow_eq hs₁.le (by norm_num : (5 / 9 : ℝ) * (9 : ℕ) = (5 : ℕ)),
    rpow_pow_eq hn0.le (by norm_num : (7 / 9 : ℝ) * (9 : ℕ) = (7 : ℕ))] at h9
  exact le_of_mul_le_mul_left (by nlinarith : (t ^ 7 * s₁ ^ 5) * (t ^ 2 * s₁ ^ 4 * a ^ 9) ≤
    (t ^ 7 * s₁ ^ 5) * (K₁ ^ 9 * n ^ 7)) (by positivity)

private lemma alg_grid_cutoff {n p t s₁ a K₁ : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hK₁ : 0 < K₁) (ha : n ^ (7 / 17 : ℝ) / 2 ≤ a) (hnp : n ≤ p ^ (41 / 34 : ℝ))
    (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7) :
    4 * t * s₁ ^ 2 ≤ 4 * (512 * K₁ ^ 9) ^ (1 / 2 : ℝ) * p ^ 2 := by
  have hn0 : 0 < n := by linarith
  have ha9 : n ^ (63 / 17 : ℝ) / 512 ≤ a ^ 9 := by
    have h1 := pow_le_pow_left₀ (by positivity) ha 9
    rwa [div_pow, show (2 : ℝ) ^ 9 = 512 by norm_num, ← rpow_natCast, ← rpow_mul hn0.le,
      show (7 / 17 : ℝ) * (9 : ℕ) = 63 / 17 by norm_num] at h1
  have hts_sq : (t * s₁ ^ 2) ^ 2 ≤ 512 * K₁ ^ 9 * n ^ (56 / 17 : ℝ) := by
    have h1 : (t * s₁ ^ 2) ^ 2 * (n ^ (63 / 17 : ℝ) / 512) ≤ K₁ ^ 9 * n ^ 7 :=
      ((by gcongr : _ ≤ (t * s₁ ^ 2) ^ 2 * a ^ 9).trans_eq (by ring)).trans hL1a
    have h2 : (512 * K₁ ^ 9 * n ^ (56 / 17 : ℝ)) * (n ^ (63 / 17 : ℝ) / 512) = K₁ ^ 9 * n ^ 7 :=
      (by ring : _ = K₁ ^ 9 * (n ^ (56 / 17 : ℝ) * n ^ (63 / 17 : ℝ))).trans (by
        rw [rpow_mul_rpow_eq hn0 (by norm_num : (56 / 17 : ℝ) + 63 / 17 = (7 : ℕ)), rpow_natCast])
    exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) (by positivity)
  have hts : t * s₁ ^ 2 ≤ (512 * K₁ ^ 9) ^ (1 / 2 : ℝ) * n ^ (28 / 17 : ℝ) := by
    have h := pow_le_rpow_of_pow_le (by positivity) (by norm_num : 0 < 2) hts_sq
    rwa [show ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, mul_rpow (by positivity) (by positivity),
      ← rpow_mul hn0.le, show (56 / 17 : ℝ) * (1 / 2 : ℝ) = 28 / 17 by norm_num] at h
  have hnp2 : n ^ (28 / 17 : ℝ) ≤ p ^ 2 := by
    have h2 := rpow_le_rpow hn0.le hnp (by norm_num : (0 : ℝ) ≤ 68 / 41)
    rw [← rpow_mul hp.le, show (41 / 34 : ℝ) * (68 / 41 : ℝ) = (2 : ℕ) by norm_num,
      rpow_natCast] at h2
    exact (rpow_le_rpow_of_exponent_le hn (by norm_num)).trans h2
  exact (by ring : 4 * t * s₁ ^ 2 = 4 * (t * s₁ ^ 2)).trans_le
    ((mul_le_mul_of_nonneg_left (hts.trans (mul_le_mul_of_nonneg_left hnp2 (by positivity)))
      (by norm_num)).trans_eq (by ring))

private lemma alg_branch_g1 {n t s₁ s₂ a b u K₁ K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂) (hu_a : u ≤ 4 * s₁ * a) (hcs₁ : t * s₁ * a ^ 2 ≤ 4 * n ^ 2)
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7)
    (hg1 : t * u ^ 2 ≤ K₂ * n * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ))) :
    t * u * a * b ≤ (4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) ^ (1 / 34 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have htu8 : t * u ^ 8 ≤ K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) hg1 4
    simp only [mul_pow] at h4
    rw [rpow_pow_eq ht.le (by norm_num : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ)),
      rpow_pow_eq hs₁.le (by norm_num : (3 / 2 : ℝ) * (4 : ℕ) = (6 : ℕ)),
      rpow_pow_eq hs₂.le (by norm_num : (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ))] at h4
    exact le_of_mul_le_mul_left (by nlinarith : t ^ 3 * (t * u ^ 8) ≤
      t ^ 3 * (K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2)) (by positivity)
  have h34 : (t * u * a * b) ^ 34 ≤ (4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) * n ^ 82 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 34 * (s₁ ^ 26 * s₂ ^ 17 * a ^ 2) =
      u ^ 2 * s₁ ^ 9 * (t * s₁ * a ^ 2) ^ 9 * (t * s₂ * b ^ 2) ^ 17 *
        (t ^ 2 * s₁ ^ 4 * a ^ 9) ^ 2 * (t * u ^ 8) ^ 4).trans_le ((by gcongr : _ ≤
      (4 * s₁ * a) ^ 2 * s₂ ^ 9 * (4 * n ^ 2) ^ 9 * (4 * n ^ 2) ^ 17 *
        (K₁ ^ 9 * n ^ 7) ^ 2 * (K₂ ^ 4 * n ^ 4 * s₁ ^ 6 * s₂ ^ 2) ^ 4).trans_eq (by ring)))
      (by positivity)
  simpa only [show ((34 : ℕ) : ℝ)⁻¹ = (1 / 34 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 34) (by norm_num) h34

private lemma alg_branch_g2 {n t s₁ s₂ a b u K₁ K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂) (hs₂b : s₂ * b ≤ n) (hb_hi : b ≤ n ^ (1 / 2 : ℝ))
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hL1a : t ^ 2 * s₁ ^ 4 * a ^ 9 ≤ K₁ ^ 9 * n ^ 7)
    (hg2 : t * u ^ 2 ≤ K₂ * n * (s₁ * s₂)) :
    t * u * a * b ≤ (4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) ^ (1 / 36 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have hb2 : b ^ 2 ≤ n := by
    have h1 := pow_le_pow_left₀ hb0.le hb_hi 2
    rwa [rpow_pow_eq (by linarith) (by norm_num : (1 / 2 : ℝ) * (2 : ℕ) = (1 : ℕ)), pow_one] at h1
  have h36 : (t * u * a * b) ^ 36 ≤ (4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) * n ^ 79 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 36 * (s₁ ^ 18 * s₂ ^ 20) =
      s₁ ^ 2 * (s₂ * b) ^ 10 * (t * s₂ * b ^ 2) ^ 10 * (b ^ 2) ^ 3 *
        (t ^ 2 * s₁ ^ 4 * a ^ 9) ^ 4 * (t * u ^ 2) ^ 18).trans_le ((by gcongr : _ ≤
      s₂ ^ 2 * n ^ 10 * (4 * n ^ 2) ^ 10 * n ^ 3 *
        (K₁ ^ 9 * n ^ 7) ^ 4 * (K₂ * n * (s₁ * s₂)) ^ 18).trans_eq (by ring))) (by positivity)
  simpa only [show ((36 : ℕ) : ℝ)⁻¹ = (1 / 36 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 36) (by norm_num) h36

private lemma alg_branch_g3 {n t s₁ s₂ a b u K₂ : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (ha0 : 0 < a) (hb0 : 0 < b) (hu0 : 0 < u) (hK₂ : 0 < K₂) (hs12 : s₁ ≤ s₂)
    (hu_ss : u ≤ 4 * s₁ * s₂) (hcs₁ : t * s₁ * a ^ 2 ≤ 4 * n ^ 2)
    (hcs₂ : t * s₂ * b ^ 2 ≤ 4 * n ^ 2) (hg3 : t * u ^ 2 ≤ K₂ * n * (t * s₁)) :
    t * u * a * b ≤ (65536 * K₂ ^ 2) ^ (1 / 6 : ℝ) * n ^ (41 / 17 : ℝ) := by
  have hu2 : u ^ 2 ≤ K₂ * n * s₁ := le_of_mul_le_mul_left (by linarith) ht
  have h6 : (t * u * a * b) ^ 6 ≤ (65536 * K₂ ^ 2) * n ^ 14 :=
    le_of_mul_le_mul_right ((by ring : (t * u * a * b) ^ 6 * (s₁ ^ 4 * s₂ ^ 3) =
      u ^ 2 * s₁ * (t * s₁ * a ^ 2) ^ 3 * (t * s₂ * b ^ 2) ^ 3 * (u ^ 2) ^ 2).trans_le
      ((by gcongr : _ ≤ (4 * s₁ * s₂) ^ 2 * s₂ * (4 * n ^ 2) ^ 3 * (4 * n ^ 2) ^ 3 *
        (K₂ * n * s₁) ^ 2).trans_eq (by ring))) (by positivity)
  simpa only [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] using
    rpow_bound_of_pow_le (by positivity) (by positivity) hn (by norm_num : 0 < 6) (by norm_num) h6

end Algebra

/-! ### 3. Dyadic Grid Incidence Estimate -/

section DyadicGrid

private noncomputable def lpvConst : ℝ :=
  Classical.choose (exists_const_pointLineIncidences_le_lundPhamVinh (C₀ := 1) zero_le_one)

private lemma lpvConst_pos : 0 < lpvConst :=
  (Classical.choose_spec
    (exists_const_pointLineIncidences_le_lundPhamVinh (C₀ := 1) zero_le_one)).1

private lemma lpv_bound (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p × ZMod p))
    (L : Finset (AffineLine (ZMod p)))
    (hcut : ((L.image AffineLine.direction).card : ℝ) * (A.card : ℝ) ≤ 1 * (p : ℝ) ^ 2) :
    (pointLineIncidences A L : ℝ) ≤
      lpvConst * (((L.image AffineLine.direction).card : ℝ) ^ (2 / 9 : ℝ) *
        (L.card : ℝ) ^ (5 / 9 : ℝ) * (A.card : ℝ) ^ (7 / 9 : ℝ) +
        ((L.image AffineLine.direction).card : ℝ) ^ (1 / 2 : ℝ) *
        (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) +
        (L.card : ℝ) ^ (2 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) + (L.card : ℝ) + (A.card : ℝ)) :=
  (Classical.choose_spec
    (exists_const_pointLineIncidences_le_lundPhamVinh (C₀ := 1) zero_le_one)).2 p A L hcut

private noncomputable def sdzCut : ℝ :=
  4 * (512 * (16 * lpvConst) ^ 9) ^ (1 / 2 : ℝ)

private lemma sdzCut_nonneg : 0 ≤ sdzCut := by
  have := lpvConst_pos
  dsimp only [sdzCut]; positivity

private noncomputable def sdzConst : ℝ :=
  Classical.choose
    (exists_const_pointLineIncidences_product_le_zmod_symm (C₀ := sdzCut) sdzCut_nonneg)

private lemma sdzConst_pos : 0 < sdzConst :=
  (Classical.choose_spec
    (exists_const_pointLineIncidences_product_le_zmod_symm (C₀ := sdzCut) sdzCut_nonneg)).1

private lemma sdz_bound (p : ℕ) [Fact p.Prime] (X Y : Finset (ZMod p))
    (L : Finset (AffineLine (ZMod p)))
    (hcut : (min X.card Y.card : ℝ) * (L.card : ℝ) ≤ sdzCut * (p : ℝ) ^ 2) :
    (pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
      sdzConst * (min ((X.card : ℝ) ^ (3 / 4 : ℝ) * (Y.card : ℝ) ^ (1 / 2 : ℝ))
            ((X.card : ℝ) ^ (1 / 2 : ℝ) * (Y.card : ℝ) ^ (3 / 4 : ℝ)) *
          (L.card : ℝ) ^ (3 / 4 : ℝ) + (X.card : ℝ) * (Y.card : ℝ) + (L.card : ℝ)) :=
  (Classical.choose_spec
    (exists_const_pointLineIncidences_product_le_zmod_symm
      (C₀ := sdzCut) sdzCut_nonneg)).2 p X Y L hcut

private noncomputable def minCard : ℝ :=
  max 1024 ((max 1 (8 * lpvConst)) ^ (17 / 7 : ℝ))

private noncomputable def classConst : ℝ :=
  let K₁ := 16 * lpvConst
  let K₂ := 12 * sdzConst
  max 256 (max (64 * K₁ ^ 2) (max (8 * K₁ ^ 3) (max (4 * K₁)
    (max ((4 ^ 28 * K₁ ^ 18 * K₂ ^ 16) ^ (1 / 34 : ℝ))
      (max ((4 ^ 10 * K₁ ^ 36 * K₂ ^ 18) ^ (1 / 36 : ℝ)) ((65536 * K₂ ^ 2) ^ (1 / 6 : ℝ)))))))

private lemma classConst_pos : 0 < classConst :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Affine lines over `F` in direction `θ` meeting `A` in `[a, 2a)` points. -/
def dyadicLines {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (a : ℕ) (θ : Direction F) : Finset (AffineLine F) :=
  Finset.univ.filter fun ℓ ↦
    ℓ.direction = θ ∧ a ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * a

/-- Definitional unfolding of `dyadicLines`. -/
theorem dyadicLines_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (a : ℕ) (θ : Direction F) :
    dyadicLines A a θ = Finset.univ.filter fun ℓ ↦
      ℓ.direction = θ ∧ a ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * a := by
  rw [dyadicLines]

@[simp, grind =] theorem mem_dyadicLines_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A : Finset (F × F)} {a : ℕ} {θ : Direction F} {ℓ : AffineLine F} :
    ℓ ∈ dyadicLines A a θ ↔
      ℓ.direction = θ ∧ a ≤ (A ∩ lineFinset ℓ).card ∧ (A ∩ lineFinset ℓ).card < 2 * a := by
  simp [dyadicLines]

/-- Dyadic logarithmic bucket membership for a positive integer `r ≤ N`. -/
theorem mem_dyadic_log {r N : ℕ} (hr : 0 < r) (hN : r ≤ N) :
    Nat.log 2 r ∈ Finset.range (Nat.log 2 N + 1) ∧
      2 ^ Nat.log 2 r ≤ r ∧ r < 2 * 2 ^ Nat.log 2 r :=
  ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hN)), Nat.pow_log_le_self 2 hr.ne',
    by simpa [pow_succ', mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r⟩

private lemma card_dyadicLines_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (a : ℕ) (θ : Direction F) : (dyadicLines A a θ).card * a ≤ A.card := by
  rw [← smul_eq_mul, ← sum_const]
  exact (sum_le_sum fun ℓ hℓ ↦ (mem_dyadicLines_iff.mp hℓ).2.1).trans
    ((sum_le_sum_of_subset fun ℓ hℓ ↦
      mem_filter.mpr ⟨mem_univ _, (mem_dyadicLines_iff.mp hℓ).1⟩).trans_eq
      (sum_card_inter_lineFinset_direction A θ))

private lemma card_mul_sq_le_two_sq_of_rich {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (L : Finset (AffineLine F)) {a : ℕ} (ha : 2 ≤ a)
    (hrich : ∀ ℓ ∈ L, a ≤ (A ∩ lineFinset ℓ).card) :
    (L.card : ℝ) * (a : ℝ) ^ 2 ≤ 2 * (A.card : ℝ) ^ 2 := by
  have hall : ∑ ℓ : AffineLine F,
      ((A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) + (A ∩ lineFinset ℓ).card) =
      A.card ^ 2 + Fintype.card F * A.card := by
    rw [← sum_card_inter_lineFinset_sq A]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    cases (A ∩ lineFinset ℓ).card with | zero => simp | succ k => simp [sq]; ring
  rw [sum_add_distrib, sum_card_inter_lineFinset A, add_mul, one_mul] at hall
  have hLsum : L.card * (a * (a - 1)) ≤ A.card ^ 2 := by
    have h1 : L.card * (a * (a - 1)) ≤
        ∑ ℓ ∈ L, (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun ℓ hℓ ↦ Nat.mul_le_mul (hrich ℓ hℓ) (Nat.sub_le_sub_right (hrich ℓ hℓ) 1)
    have h2 := sum_le_univ_sum_of_nonneg (s := L)
      (f := fun ℓ : AffineLine F ↦ (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1))
      fun _ ↦ Nat.zero_le _
    omega
  have h2a : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ 2 * (a - 1))
  have hR : (L.card : ℝ) * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) ≤ (A.card : ℝ) ^ 2 :=
    by exact_mod_cast hLsum
  nlinarith [mul_nonneg (Nat.cast_nonneg L.card : (0 : ℝ) ≤ _) (Nat.cast_nonneg a)]

private lemma card_gridInter_le_mul_card {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (A : Finset (F × F)) (θ : Direction F)
    (L₁ L₂ : Finset (AffineLine F))
    (hL₁ : ∀ ℓ ∈ L₁, ℓ.direction = θ) (hL₂ : ∀ ℓ' ∈ L₂, ℓ'.direction = θ.perp) :
    (gridInter A L₁ L₂).card ≤ L₁.card * L₂.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x ↦ (lineAtDir x θ, lineAtDir x θ.perp)) ?_ ?_
  · intro x hx
    rcases (mem_gridInter_iff.mp hx).2 with ⟨⟨ℓ₁, hℓ₁, hm₁⟩, ⟨ℓ₂, hℓ₂, hm₂⟩⟩
    have e₁ : lineAtDir x θ = ℓ₁ := by rw [← hL₁ ℓ₁ hℓ₁, ← eq_lineAtDir_of_mem hm₁]
    have e₂ : lineAtDir x θ.perp = ℓ₂ := by rw [← hL₂ ℓ₂ hℓ₂, ← eq_lineAtDir_of_mem hm₂]
    exact mem_coe.mpr (mem_product.mpr
      ⟨show lineAtDir x θ ∈ L₁ from e₁ ▸ hℓ₁, show lineAtDir x θ.perp ∈ L₂ from e₂ ▸ hℓ₂⟩)
  · intro x _ y _ heq
    obtain ⟨_, _, huniq⟩ := exists_unique_inter_of_direction_ne (ℓ₁ := lineAtDir y θ)
      (ℓ₂ := lineAtDir y θ.perp) (by simp [(Direction.perp_ne_self hns θ).symm])
    exact (huniq x ⟨(Prod.mk.inj heq).1 ▸ mem_lineAtDir x θ,
      (Prod.mk.inj heq).2 ▸ mem_lineAtDir x θ.perp⟩).trans
      (huniq y ⟨mem_lineAtDir y θ, mem_lineAtDir y θ.perp⟩).symm

private lemma card_gridInter_le_sum_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    (gridInter A L₁ L₂).card ≤ ∑ ℓ ∈ L₁, (A ∩ lineFinset ℓ).card := by
  refine (card_le_card (fun x hx ↦ ?_)).trans card_biUnion_le
  rcases mem_gridInter_iff.mp hx with ⟨hxA, ⟨ℓ, hℓ, hm⟩, _⟩
  exact mem_biUnion.mpr ⟨ℓ, hℓ, mem_inter.mpr ⟨hxA, mem_lineFinset_iff.mpr hm⟩⟩

private lemma sq_sum_gridInter_le_card_mul_sum_incidences {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Finset (F × F)) (Θ : Finset (Direction F))
    (L_a L_b : Direction F → Finset (AffineLine F))
    (hdir : ∀ θ ∈ Θ, ∀ ℓ ∈ L_a θ, ℓ.direction = θ) :
    ((∑ θ ∈ Θ, (gridInter A (L_a θ) (L_b θ)).card : ℕ) : ℝ) ^ 2 ≤
      (A.card : ℝ) * ∑ θ ∈ Θ, (pointLineIncidences (gridInter A (L_a θ) (L_b θ))
        (Θ.biUnion L_a) : ℝ) := by
  let L₁ := Θ.biUnion L_a
  let d : F × F → ℕ := fun x ↦ (Θ.filter fun θ ↦ x ∈ gridInter A (L_a θ) (L_b θ)).card
  have hfilt : ∀ θ, A.filter (fun x ↦ x ∈ gridInter A (L_a θ) (L_b θ)) =
      gridInter A (L_a θ) (L_b θ) := fun θ ↦ by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ (mem_gridInter_iff.mp hx).1
  have hsum_d : ∑ x ∈ A, d x = ∑ θ ∈ Θ, (gridInter A (L_a θ) (L_b θ)).card := by
    simp only [d, card_filter]; rw [sum_comm]
    exact sum_congr rfl fun θ _ ↦ by rw [← card_filter, hfilt θ]
  have hd_le : ∀ x ∈ A, d x ≤ (L₁.filter fun ℓ ↦ ℓ.mem x).card := fun x _ ↦ by
    refine card_le_card_of_injOn (lineAtDir x) (fun θ hθ ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa [direction_lineAtDir] using congrArg AffineLine.direction h)
    rcases mem_filter.mp hθ with ⟨hθΘ, hx⟩
    rcases (mem_gridInter_iff.mp hx).2.1 with ⟨ℓ, hℓ, hm⟩
    have heq : lineAtDir x θ = ℓ := by rw [← hdir θ hθΘ ℓ hℓ, ← eq_lineAtDir_of_mem hm]
    exact mem_coe.mpr (mem_filter.mpr ⟨heq ▸ mem_biUnion.mpr ⟨θ, hθΘ, hℓ⟩, mem_lineAtDir x θ⟩)
  have hsum_inc : ∑ x ∈ A, d x ^ 2 ≤
      ∑ θ ∈ Θ, pointLineIncidences (gridInter A (L_a θ) (L_b θ)) L₁ := by
    refine (sum_le_sum (g := fun x ↦ d x * (L₁.filter fun ℓ ↦ ℓ.mem x).card)
      fun x hx ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (hd_le x hx)).trans_eq ?_
    rw [sum_congr rfl fun x _ ↦ (by
      dsimp only [d]; rw [← smul_eq_mul, ← sum_const, sum_filter] :
      d x * (L₁.filter fun ℓ ↦ ℓ.mem x).card = ∑ θ ∈ Θ, if x ∈ gridInter A (L_a θ) (L_b θ)
        then (L₁.filter fun ℓ ↦ ℓ.mem x).card else 0), sum_comm]
    exact sum_congr rfl fun θ _ ↦ by
      rw [pointLineIncidences_eq_sum_points, ← sum_filter, hfilt θ]
  have hcs : (∑ x ∈ A, (d x : ℝ)) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, (d x : ℝ) ^ 2 := by
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun x ↦ (d x : ℝ))
  rw [← hsum_d, Nat.cast_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_inc) (Nat.cast_nonneg _))

private lemma lpv_four_way {C d L t s₁ a n : ℝ} (hC : 0 < C) (ht : 0 < t) (hs₁ : 0 < s₁)
    (hn : 0 < n) (hd0 : 0 ≤ d) (hL0 : 0 ≤ L) (hd : d ≤ t) (hL : L ≤ 2 * t * s₁)
    (ha4 : 4 * C ≤ a)
    (hinc : t * s₁ * a ≤ C * (d ^ (2 / 9 : ℝ) * L ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
      d ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
      L ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + L + n)) :
    t * s₁ * a ≤ 16 * C * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) ∨
    t * s₁ * a ≤ 16 * C * n := by
  have hLpow : ∀ {e : ℝ}, 0 ≤ e → e ≤ 1 → L ^ e ≤ 2 * t ^ e * s₁ ^ e := fun {e} he0 he1 ↦
    (rpow_le_rpow hL0 hL he0).trans ((by rw [mul_rpow (by positivity) hs₁.le,
      mul_rpow (by norm_num) ht.le] : (2 * t * s₁) ^ e = (2 : ℝ) ^ e * t ^ e * s₁ ^ e).trans_le (by
      have h2 : (2 : ℝ) ^ e ≤ 2 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he1
      gcongr))
  have hT1 : d ^ (2 / 9 : ℝ) * L ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) ≤
      2 * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow hd0 hd (by norm_num))
      (hLpow (by norm_num) (by norm_num)) (by positivity) (by positivity)) (by positivity)).trans_eq
      (by rw [show t ^ (2 / 9 : ℝ) * (2 * t ^ (5 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ)) * n ^ (7 / 9 : ℝ) =
        2 * ((t ^ (2 / 9 : ℝ) * t ^ (5 / 9 : ℝ)) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ)) by ring,
        rpow_mul_rpow_eq ht (by norm_num : (2 / 9 : ℝ) + 5 / 9 = 7 / 9)])
  have hT2 : d ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) ≤
      2 * (t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow hd0 hd (by norm_num))
      (hLpow (by norm_num) (by norm_num)) (by positivity) (by positivity)) (by positivity)).trans_eq
      (by rw [show t ^ (1 / 2 : ℝ) * (2 * t ^ (1 / 2 : ℝ) * s₁ ^ (1 / 2 : ℝ)) * n ^ (1 / 2 : ℝ) =
        2 * ((t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) by ring,
        rpow_mul_rpow_eq ht (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), rpow_one])
  have hT3 : L ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) ≤
      2 * (t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (hLpow (by norm_num) (by norm_num)) (by positivity)).trans_eq
      (by ring)
  have hCL : C * L ≤ (1 / 2) * (t * s₁ * a) := by
    have := mul_le_mul_of_nonneg_left hL hC.le; nlinarith [mul_pos ht hs₁]
  have hcomb : t * s₁ * a ≤ 4 * C *
      (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
        t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
        t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + n) := by
    have h1 := hinc.trans (mul_le_mul_of_nonneg_left (by linarith :
      _ ≤ 2 * (t ^ (7 / 9 : ℝ) * s₁ ^ (5 / 9 : ℝ) * n ^ (7 / 9 : ℝ) +
        t * s₁ ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ) +
        t ^ (2 / 3 : ℝ) * s₁ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + n) + L) hC.le)
    rw [mul_add] at h1; linarith
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩; linarith

private lemma sdz_term_bound {C c1 c2 cL t s₁ s₂ : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2) (hcL0 : 0 ≤ cL)
    (hc1 : c1 ≤ 2 * s₁) (hc2 : c2 ≤ 2 * s₂) (hcL : cL ≤ 2 * t * s₁) :
    C * (c1 ^ (3 / 4 : ℝ) * c2 ^ (1 / 2 : ℝ) * cL ^ (3 / 4 : ℝ) + c1 * c2 + cL) ≤
      4 * C * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ) + s₁ * s₂ + t * s₁) := by
  have h1 : c1 ^ (3 / 4 : ℝ) * c2 ^ (1 / 2 : ℝ) * cL ^ (3 / 4 : ℝ) ≤
      4 * (t ^ (3 / 4 : ℝ) * s₁ ^ (3 / 2 : ℝ) * s₂ ^ (1 / 2 : ℝ)) :=
    (by gcongr : _ ≤ (2 * s₁) ^ (3 / 4 : ℝ) * (2 * s₂) ^ (1 / 2 : ℝ) *
      (2 * t * s₁) ^ (3 / 4 : ℝ)).trans_eq (by
      rw [mul_rpow (by norm_num) hs₁.le, mul_rpow (by norm_num) hs₂.le,
        mul_rpow (by positivity) hs₁.le, mul_rpow (by norm_num) ht.le]
      refine (by ring : _ =
        ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
        t ^ (3 / 4 : ℝ) * (s₁ ^ (3 / 4 : ℝ) * s₁ ^ (3 / 4 : ℝ)) * s₂ ^ (1 / 2 : ℝ)).trans (by
        rw [rpow_mul_rpow_eq (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (3 / 4 : ℝ) + 1 / 2 = 5 / 4),
          rpow_mul_rpow_eq (by norm_num : (0 : ℝ) < 2)
            (by norm_num : (5 / 4 : ℝ) + 3 / 4 = (2 : ℕ)),
          rpow_natCast, rpow_mul_rpow_eq hs₁ (by norm_num : (3 / 4 : ℝ) + 3 / 4 = 3 / 2)]; ring))
  have h2 : c1 * c2 ≤ 4 * (s₁ * s₂) :=
    (mul_le_mul hc1 hc2 hc20 (by positivity)).trans_eq (by ring)
  nlinarith [mul_pos ht hs₁]

private lemma sum_card_gridInter_class_le {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (hN₀ : minCard ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ))
    {a b s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs12 : s₁ ≤ s₂)
    (ha_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ))
    (hb_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ)) :
    let Θ := Finset.univ.filter fun θ : Direction (ZMod p) ↦
      s₁ ≤ (dyadicLines A a θ).card ∧ (dyadicLines A a θ).card < 2 * s₁ ∧
      s₂ ≤ (dyadicLines A b θ.perp).card ∧ (dyadicLines A b θ.perp).card < 2 * s₂
    (∑ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
      (a : ℝ) * (b : ℝ) ≤ classConst * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  intro Θ
  set n : ℝ := (A.card : ℝ); set pr : ℝ := (p : ℝ); set t : ℝ := (Θ.card : ℝ)
  set ar : ℝ := (a : ℝ); set br : ℝ := (b : ℝ); set s₁r : ℝ := (s₁ : ℝ); set s₂r : ℝ := (s₂ : ℝ)
  set K₁ : ℝ := 16 * lpvConst; set K₂ : ℝ := 12 * sdzConst
  set U : ℝ := ∑ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)
  have hn1024 : 1024 ≤ n := (le_max_left _ _).trans hN₀
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  have hK₁ : 0 < K₁ := mul_pos (by norm_num) lpvConst_pos
  have hK₂ : 0 < K₂ := mul_pos (by norm_num) sdzConst_pos
  by_cases hU0 : U = 0
  · rw [hU0, zero_mul, zero_mul]; exact mul_nonneg classConst_pos.le (rpow_nonneg hn0.le _)
  have hUpos : 0 < U := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hU0)
  have hΘne : Θ.Nonempty := by
    by_contra h; dsimp only [U] at hUpos; simp [not_nonempty_iff_eq_empty.mp h] at hUpos
  have ht0 : 0 < t := by dsimp only [t]; exact_mod_cast hΘne.card_pos
  set u : ℝ := U / t
  have hu0 : 0 < u := div_pos hUpos ht0
  rw [show U * ar * br = t * u * ar * br by rw [show t * u = U from mul_div_cancel₀ U ht0.ne']]
  have hs₁0 : 0 < s₁r := by dsimp only [s₁r]; exact_mod_cast (by omega : 0 < s₁)
  have hs₂0 : 0 < s₂r := by dsimp only [s₂r]; exact_mod_cast (by omega : 0 < s₂)
  have hs12r : s₁r ≤ s₂r := by dsimp only [s₁r, s₂r]; exact_mod_cast hs12
  have ha0 : 0 < ar := lt_of_lt_of_le (by positivity) ha_lo
  have hb0 : 0 < br := lt_of_lt_of_le (by positivity) hb_lo
  have h2pow : ∀ {k : ℕ} {e : ℝ}, (k : ℝ) ≤ 10 * e → 0 ≤ e → (2 : ℝ) ^ k ≤ n ^ e :=
    fun {k e} hke he ↦ by
      rw [← rpow_natCast (2 : ℝ) k]
      exact (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hke).trans
        (by rw [rpow_mul (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by
              rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num]
            exact rpow_le_rpow (by norm_num) hn1024 he)
  have hn7_ge : 8 ≤ n ^ (7 / 17 : ℝ) := by
    simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using h2pow (k := 3) (by norm_num) (by norm_num)
  have ha_ge2 : 2 ≤ a := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (a : ℝ))
  have hb_ge2 : 2 ≤ b := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (b : ℝ))
  obtain ⟨θ₀, hθ₀⟩ := hΘne
  have hs₂b_le : s₂r * br ≤ n := by
    dsimp only [s₂r, br, n]; exact_mod_cast (Nat.mul_le_mul_right b
      (mem_filter.mp hθ₀).2.2.2.1).trans (card_dyadicLines_mul_le A b θ₀.perp)
  have hu_le : ∀ {B : ℝ},
      (∀ θ ∈ Θ, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) ≤ B) →
      u ≤ B := fun hB ↦ (div_le_iff₀ ht0).mpr
    ((sum_le_sum hB).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))
  have hu_ss : u ≤ 4 * s₁r * s₂r := hu_le fun θ hθ ↦ by
    have hθ' := (mem_filter.mp hθ).2
    have hcard := card_gridInter_le_mul_card hns A θ (dyadicLines A a θ) (dyadicLines A b θ.perp)
      (fun _ h ↦ (mem_dyadicLines_iff.mp h).1) (fun _ h ↦ (mem_dyadicLines_iff.mp h).1)
    dsimp only [s₁r, s₂r]; exact_mod_cast hcard.trans (by nlinarith : _ ≤ 4 * s₁ * s₂)
  have hu_sa : u ≤ 4 * s₁r * ar := hu_le fun θ hθ ↦ by
    have hθ' := (mem_filter.mp hθ).2
    have h1 := (card_gridInter_le_sum_left A (dyadicLines A a θ) (dyadicLines A b θ.perp)).trans
      (sum_le_sum fun ℓ hℓ ↦ Nat.le_of_lt (mem_dyadicLines_iff.mp hℓ).2.2)
    rw [sum_const, smul_eq_mul] at h1
    dsimp only [s₁r, ar]; exact_mod_cast h1.trans (by nlinarith : _ ≤ 4 * s₁ * a)
  let L₁ := Θ.biUnion (dyadicLines A a)
  let L₂ := (Θ.image Direction.perp).biUnion (dyadicLines A b)
  have hdisj : ∀ (S : Finset (Direction (ZMod p))) (c : ℕ),
      (S : Set (Direction (ZMod p))).PairwiseDisjoint (dyadicLines A c) :=
    fun _ _ _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
      hne ((mem_dyadicLines_iff.mp h1).1.symm.trans (mem_dyadicLines_iff.mp h2).1)
  have hL₁_lo : t * s₁r ≤ (L₁.card : ℝ) := by
    dsimp only [t, s₁r]; exact_mod_cast (by
      rw [card_biUnion (hdisj Θ a), ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.1 : Θ.card * s₁ ≤ L₁.card)
  have hL₁_hi : (L₁.card : ℝ) ≤ 2 * t * s₁r := by
    dsimp only [t, s₁r]; exact_mod_cast (by
      rw [card_biUnion (hdisj Θ a)]
      exact (sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.2.1.le).trans_eq
        (by rw [sum_const, smul_eq_mul]; ring) : L₁.card ≤ 2 * Θ.card * s₁)
  have hL₂_lo : t * s₂r ≤ (L₂.card : ℝ) := by
    dsimp only [t, s₂r]; exact_mod_cast (by
      rw [card_biUnion (hdisj _ b), sum_image (fun _ _ _ _ h ↦ Direction.perp_injective h),
        ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun θ hθ ↦ (mem_filter.mp hθ).2.2.2.1 : Θ.card * s₂ ≤ L₂.card)
  have hrich : ∀ (S : Finset (Direction (ZMod p))) (c : ℕ),
      ∀ ℓ ∈ S.biUnion (dyadicLines A c), c ≤ (A ∩ lineFinset ℓ).card :=
    fun _ _ _ hℓ ↦ let ⟨_, _, h⟩ := mem_biUnion.mp hℓ; (mem_dyadicLines_iff.mp h).2.1
  have hcs : ∀ {L : Finset (AffineLine (ZMod p))} {c : ℕ} {sr : ℝ}, 2 ≤ c →
      t * sr ≤ (L.card : ℝ) → (∀ ℓ ∈ L, c ≤ (A ∩ lineFinset ℓ).card) →
      t * sr * (c : ℝ) ^ 2 ≤ 4 * n ^ 2 :=
    fun {L c _} hc hL hrc ↦ by
      have := card_mul_sq_le_two_sq_of_rich A L hc hrc
      have := mul_le_mul_of_nonneg_right hL (sq_nonneg (c : ℝ)); nlinarith
  have hcs₁ := hcs ha_ge2 hL₁_lo (hrich Θ a)
  have hcs₂ := hcs hb_ge2 hL₂_lo (hrich _ b)
  by_cases hcut : pr ^ 2 < t * n
  · have havg : 2 * n / pr ≤ n ^ (7 / 17 : ℝ) / 2 := by
      have hp_lo := rpow_le_of_le_rpow hn0.le hp0.le (by norm_num)
        (by norm_num : (41 / 34 : ℝ) * (34 / 41 : ℝ) = 1) hAp
      have h4_le : (4 : ℝ) ≤ n ^ (168 / 697 : ℝ) := by
        simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
          h2pow (k := 2) (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ hp0 (by norm_num)]
      exact ((by ring : 2 * n * 2 = 4 * n).trans_le (by gcongr : 4 * n ≤
        n ^ (168 / 697 : ℝ) * n)).trans ((by
          rw [rpow_mul_rpow_eq hn0 (by norm_num : (7 / 17 : ℝ) + 34 / 41 = 865 / 697),
            show n ^ (168 / 697 : ℝ) * n = n ^ (168 / 697 : ℝ) * n ^ (1 : ℝ) by rw [rpow_one],
            rpow_mul_rpow_eq hn0 (by norm_num : (168 / 697 : ℝ) + 1 = 865 / 697)] :
          _ = n ^ (7 / 17 : ℝ) * n ^ (34 / 41 : ℝ)).trans_le (by gcongr))
    have hv : ∀ {L : Finset (AffineLine (ZMod p))} {c : ℕ} {sr : ℝ},
        n ^ (7 / 17 : ℝ) / 2 ≤ (c : ℝ) → t * sr ≤ (L.card : ℝ) →
        (∀ ℓ ∈ L, c ≤ (A ∩ lineFinset ℓ).card) → t * sr * (c : ℝ) ^ 2 ≤ 4 * pr * n :=
      fun {L c sr} hc_lo hL_lo hrc ↦ by
        have hc0 : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le (by positivity) hc_lo
        have h := card_richLines_le_vinh A L hc0
          (by simpa [ZMod.card, n, pr] using havg.trans hc_lo)
          (fun ℓ hℓ ↦ Nat.cast_le.mpr (hrc ℓ hℓ))
        simp only [ZMod.card] at h
        rw [le_div_iff₀ (sq_pos_of_pos hc0)] at h
        exact (mul_le_mul_of_nonneg_right hL_lo (sq_nonneg _)).trans h
    exact (alg_case_vinh hn1 hp0 ht0 hs₂0 hu0 ha_lo hb_lo hu_ss hcut
      (hv ha_lo hL₁_lo (hrich Θ a)) (hv hb_lo hL₂_lo (hrich _ b))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hn0.le _))
  · push Not at hcut
    have hdir_le : ((L₁.image AffineLine.direction).card : ℝ) ≤ t := by
      dsimp only [t]
      exact_mod_cast card_le_card (fun θ hθ ↦ by
        rcases mem_image.mp hθ with ⟨ℓ, hℓ, rfl⟩
        rcases mem_biUnion.mp hℓ with ⟨_, hθ', hℓ'⟩
        rwa [(mem_dyadicLines_iff.mp hℓ').1])
    have hinc_lo : t * s₁r * ar ≤ (pointLineIncidences A L₁ : ℝ) :=
      (mul_le_mul_of_nonneg_right hL₁_lo ha0.le).trans (by
        rw [pointLineIncidences_def, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun ℓ hℓ ↦ by dsimp only [ar]; exact_mod_cast hrich Θ a ℓ hℓ)
    have ha_ge_4C : 4 * lpvConst ≤ ar := by
      have h2 := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hN₀)
        (by norm_num : (0 : ℝ) ≤ 7 / 17)
      rw [← rpow_mul (by positivity), show (17 / 7 : ℝ) * (7 / 17 : ℝ) = 1 by norm_num,
        rpow_one] at h2
      linarith [(le_max_right _ _).trans h2]
    have h4case := lpv_four_way lpvConst_pos ht0 hs₁0 hn0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hdir_le hL₁_hi ha_ge_4C (hinc_lo.trans (lpv_bound p A L₁
        ((mul_le_mul_of_nonneg_right hdir_le hn0.le).trans (by linarith))))
    have hM : ∀ {c : ℝ}, c ≤ classConst → t * u * ar * br ≤ c * n ^ (41 / 17 : ℝ) →
        t * u * ar * br ≤ classConst * n ^ (41 / 17 : ℝ) :=
      fun hc h ↦ h.trans (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le _))
    let R : ∀ {x y z : ℝ}, x ≤ z → x ≤ max y z := fun h ↦ le_max_of_le_right h
    rcases h4case with hL1a_raw | hL1b | hL1c | hL1d
    · have hL1a := alg_L1a_pow9 hn0 ht0 hs₁0 ha0 hL1a_raw
      have hgrid_cut := alg_grid_cutoff hn1 hp0 ht0 hs₁0 hK₁ ha_lo hAp hL1a
      have hsum_inc : ∑ θ ∈ Θ, (pointLineIncidences (gridInter A (dyadicLines A a θ)
          (dyadicLines A b θ.perp)) L₁ : ℝ) ≤
          4 * sdzConst * t * (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ) +
            s₁r * s₂r + t * s₁r) :=
        (sum_le_sum fun θ hθ ↦ by
          have hθ' := (mem_filter.mp hθ).2
          have h1c : ((dyadicLines A a θ).card : ℝ) ≤ 2 * s₁r := by
            dsimp only [s₁r]; exact_mod_cast hθ'.2.1.le
          have h2c : ((dyadicLines A b θ.perp).card : ℝ) ≤ 2 * s₂r := by
            dsimp only [s₂r]; exact_mod_cast hθ'.2.2.2.le
          have hcut_θ : ((dyadicLines A a θ).card : ℝ) * (L₁.card : ℝ) ≤ sdzCut * pr ^ 2 :=
            ((mul_le_mul h1c hL₁_hi (Nat.cast_nonneg _)
              (mul_nonneg (by norm_num) hs₁0.le)).trans_eq (by ring)).trans hgrid_cut
          exact (pointLineIncidences_gridInter_le_of_sdz hns sdzConst_pos.le (sdz_bound p) θ A
            (dyadicLines A a θ) (dyadicLines A b θ.perp) L₁
            (fun _ h ↦ (mem_dyadicLines_iff.mp h).1) (fun _ h ↦ (mem_dyadicLines_iff.mp h).1)
            hcut_θ).trans (sdz_term_bound sdzConst_pos ht0 hs₁0 hs₂0 (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1c h2c hL₁_hi)).trans_eq
          (by rw [sum_const, nsmul_eq_mul]; ring)
      have hcsU : t * u ^ 2 ≤ 4 * sdzConst * n *
          (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ) + s₁r * s₂r + t * s₁r) := by
        have hsq := sq_sum_gridInter_le_card_mul_sum_incidences A Θ (dyadicLines A a)
          (fun θ ↦ dyadicLines A b θ.perp) (fun _ _ _ h ↦ (mem_dyadicLines_iff.mp h).1)
        rw [show ((∑ θ ∈ Θ, (gridInter A (dyadicLines A a θ)
            (dyadicLines A b θ.perp)).card : ℕ) : ℝ) = t * u by
          rw [Nat.cast_sum]; exact (mul_div_cancel₀ U ht0.ne').symm] at hsq
        exact le_of_mul_le_mul_left ((by ring : t * (t * u ^ 2) = (t * u) ^ 2).trans_le
          ((hsq.trans (mul_le_mul_of_nonneg_left hsum_inc hn0.le)).trans_eq (by ring))) ht0
      have h3case :
          t * u ^ 2 ≤ K₂ * n * (t ^ (3 / 4 : ℝ) * s₁r ^ (3 / 2 : ℝ) * s₂r ^ (1 / 2 : ℝ)) ∨
          t * u ^ 2 ≤ K₂ * n * (s₁r * s₂r) ∨ t * u ^ 2 ≤ K₂ * n * (t * s₁r) := by
        by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3⟩
        dsimp only [K₂] at h1 h2 h3; linarith
      rcases h3case with hg1 | hg2 | hg3
      · exact hM (R (R (R (R (le_max_left _ _)))))
          (alg_branch_g1 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₁ hK₂ hs12r hu_sa hcs₁ hcs₂ hL1a hg1)
      · exact hM (R (R (R (R (R (le_max_left _ _))))))
          (alg_branch_g2 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₁ hK₂ hs12r hs₂b_le hb_hi hcs₂ hL1a
            hg2)
      · exact hM (R (R (R (R (R (le_max_right _ _))))))
          (alg_branch_g3 hn1 ht0 hs₁0 hs₂0 ha0 hb0 hu0 hK₂ hs12r hu_ss hcs₁ hcs₂ hg3)
    · exact hM (R (le_max_left _ _))
        (alg_branch_L1b hn1 ht0 hs₁0 hs₂0 hu0 hK₁ ha_lo hb_lo hu_ss hcs₂ hL1b)
    · exact hM (R (R (le_max_left _ _)))
        (alg_branch_L1c hn1 ht0 hs₁0 hK₁ ha_lo hb_hi hu_sa hb0 hL1c)
    · exact hM (R (R (R (le_max_left _ _))))
        (alg_branch_L1d hn1 ht0 hs₂0 ha0 hb0 hK₁ hu_ss hs₂b_le hL1d)

private lemma sum_card_gridInter_le {p : ℕ} [Fact p.Prime]
    (hns : ¬ IsSquare (-1 : ZMod p)) (A : Finset (ZMod p × ZMod p))
    (hN₀ : minCard ≤ (A.card : ℝ)) (hAp : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ))
    {a b : ℕ} (ha_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ))
    (hb_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ)) :
    (∑ θ : Direction (ZMod p),
        ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
      (a : ℝ) * (b : ℝ) ≤
      classConst * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  have hn0 : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hN₀)
  have ha_pos : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by positivity) ha_lo : (0 : ℝ) < a)
  have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity) hb_lo : (0 : ℝ) < b)
  let idx := Finset.range (Nat.log 2 A.card + 1)
  let Θij : ℕ × ℕ → Finset (Direction (ZMod p)) := fun ij ↦
    Finset.univ.filter fun θ ↦
      2 ^ ij.1 ≤ (dyadicLines A a θ).card ∧ (dyadicLines A a θ).card < 2 * 2 ^ ij.1 ∧
      2 ^ ij.2 ≤ (dyadicLines A b θ.perp).card ∧ (dyadicLines A b θ.perp).card < 2 * 2 ^ ij.2
  let act := Finset.univ.filter fun θ : Direction (ZMod p) ↦
    0 < (dyadicLines A a θ).card ∧ 0 < (dyadicLines A b θ.perp).card
  have hsum_le : ∑ θ : Direction (ZMod p),
      ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) ≤
      ∑ ij ∈ idx ×ˢ idx, ∑ θ ∈ Θij ij,
        ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) := by
    have hsum_act : ∑ θ : Direction (ZMod p),
        (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card =
        ∑ θ ∈ act, (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card := by
      symm
      refine sum_subset (subset_univ act) fun θ _ hnot ↦ ?_
      simp only [act, mem_filter, mem_univ, true_and, not_and_or, not_lt, Nat.le_zero] at hnot
      rcases hnot with h0 | h0 <;> (rw [card_eq_zero.mp h0]; simp [gridInter])
    have hact_sub : act ⊆ (idx ×ˢ idx).biUnion Θij := fun θ hθ ↦ by
      rcases (mem_filter.mp hθ).2 with ⟨h1pos, h2pos⟩
      obtain ⟨h1m, h1l, h1u⟩ := mem_dyadic_log (N := A.card) h1pos
        (by have := card_dyadicLines_mul_le A a θ; nlinarith)
      obtain ⟨h2m, h2l, h2u⟩ := mem_dyadic_log (N := A.card) h2pos
        (by have := card_dyadicLines_mul_le A b θ.perp; nlinarith)
      exact mem_biUnion.mpr ⟨(_, _), mem_product.mpr ⟨h1m, h2m⟩,
        mem_filter.mpr ⟨mem_univ _, h1l, h1u, h2l, h2u⟩⟩
    have hbi : ∀ S : Finset (ℕ × ℕ),
        ∑ θ ∈ S.biUnion Θij, (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card ≤
          ∑ ij ∈ S, ∑ θ ∈ Θij ij,
            (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card := fun S ↦ by
      induction S using Finset.induction_on with | empty => simp | insert k s hk ih =>
        rw [biUnion_insert, sum_insert hk]
        have := sum_union_inter (s₁ := Θij k) (s₂ := s.biUnion Θij)
          (f := fun θ ↦ (gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card); omega
    exact_mod_cast hsum_act.le.trans ((sum_le_sum_of_subset hact_sub).trans (hbi (idx ×ˢ idx)))
  have hterm_le : ∀ ij ∈ idx ×ˢ idx,
      (∑ θ ∈ Θij ij, ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
        (a : ℝ) * (b : ℝ) ≤ classConst * (A.card : ℝ) ^ (41 / 17 : ℝ) := fun ⟨i, j⟩ _ ↦ by
    rcases le_total i j with hij | hji
    · exact sum_card_gridInter_class_le hns A hN₀ hAp Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by norm_num) hij) ha_lo hb_lo hb_hi
    · have hswap := sum_card_gridInter_class_le hns A hN₀ hAp (a := b) (b := a)
        (s₁ := 2 ^ j) (s₂ := 2 ^ i) Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hji)
        hb_lo ha_lo ha_hi
      have hsum_eq : ∑ θ ∈ Θij (i, j),
          ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ) =
          ∑ θ ∈ Finset.univ.filter (fun θ : Direction (ZMod p) ↦
            2 ^ j ≤ (dyadicLines A b θ).card ∧ (dyadicLines A b θ).card < 2 * 2 ^ j ∧
            2 ^ i ≤ (dyadicLines A a θ.perp).card ∧ (dyadicLines A a θ.perp).card < 2 * 2 ^ i),
            ((gridInter A (dyadicLines A b θ) (dyadicLines A a θ.perp)).card : ℝ) :=
        sum_bij (fun θ _ ↦ θ.perp)
          (fun θ hθ ↦ let h := (mem_filter.mp hθ).2; mem_filter.mpr
            ⟨mem_univ _, h.2.2.1, h.2.2.2, by simpa using h.1, by simpa using h.2.1⟩)
          (fun _ _ _ _ h ↦ Direction.perp_injective h)
          (fun θ hθ ↦ let h := (mem_filter.mp hθ).2; ⟨θ.perp, mem_filter.mpr
            ⟨mem_univ _, h.2.2.1, h.2.2.2, by simpa using h.1, by simpa using h.2.1⟩,
            Direction.perp_perp θ⟩)
          (fun θ _ ↦ by rw [Direction.perp_perp, gridInter_comm])
      rw [hsum_eq, show (∑ θ ∈ _, _) * (a : ℝ) * (b : ℝ) = (∑ θ ∈ _, _) * (b : ℝ) * (a : ℝ) by ring]
      exact hswap
  exact ((by gcongr : _ ≤ (∑ ij ∈ idx ×ˢ idx, ∑ θ ∈ Θij ij,
      ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
        (a : ℝ) * (b : ℝ)).trans_eq (by rw [sum_mul, sum_mul])).trans
    ((sum_le_sum hterm_le).trans_eq
      (by rw [sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul, ← sq]; ring))

/-- **Dyadic grid intersection sum bound**: there exist absolute constants `N₀ ≥ 1024` and
`C > 0` such that over every prime field `ZMod p` in which `-1` is not a square and for every
`A ⊆ (ZMod p)²` with `N₀ ≤ |A| ≤ p^(41/34)` and dyadic scales
`|A|^(7/17)/2 ≤ a, b ≤ |A|^(1/2)`,
`∑ θ, |gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)| * a * b ≤
C * (Nat.log 2 |A| + 1)^2 * |A|^(41/17)`. -/
theorem exists_const_dyadicGridInter_sum_le :
    ∃ N₀ C : ℝ, 1024 ≤ N₀ ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ IsSquare (-1 : ZMod p) →
        ∀ A : Finset (ZMod p × ZMod p),
          N₀ ≤ (A.card : ℝ) → (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) →
            ∀ {a b : ℕ},
              (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ) →
              (a : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) →
              (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ) →
              (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) →
                (∑ θ : Direction (ZMod p),
                    ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
                  (a : ℝ) * (b : ℝ) ≤
                  C * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * (A.card : ℝ) ^ (41 / 17 : ℝ) :=
  ⟨minCard, classConst, le_max_left _ _, classConst_pos,
    fun _ _ hns A hN₀ hAp {_ _} ha_lo ha_hi hb_lo hb_hi ↦
      sum_card_gridInter_le hns A hN₀ hAp ha_lo ha_hi hb_lo hb_hi⟩

end DyadicGrid

/-! ### 4. Joint-Satisfiability and `ZMod 3` Witnesses -/

section Witnesses

/-- Joint-satisfiability witness for `exists_const_dyadicGridInter_sum_le`: using primes
`p ≡ 3 [MOD 4]` above `N₀`, all size and scale hypotheses hold simultaneously on a square grid
`A = S ×ˢ S ⊆ (ZMod p)²` with nonempty dyadic grid intersection and valid sum bound. -/
theorem exists_prime_zmod_dyadicGridInter_witness :
    ∃ N₀ C : ℝ, 1024 ≤ N₀ ∧ 0 < C ∧
      ∃ (p : ℕ) (_ : Fact p.Prime),
        ¬ IsSquare (-1 : ZMod p) ∧
        N₀ ≤ (p : ℝ) ∧
        ∃ (A : Finset (ZMod p × ZMod p)) (a b : ℕ),
          N₀ ≤ (A.card : ℝ) ∧
          (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) ∧
          (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (a : ℝ) ∧
          (a : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
          (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (b : ℝ) ∧
          (b : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) ∧
          (gridInter A (dyadicLines A a .vertical)
            (dyadicLines A b Direction.vertical.perp)).Nonempty ∧
          (∑ θ : Direction (ZMod p),
              ((gridInter A (dyadicLines A a θ) (dyadicLines A b θ.perp)).card : ℝ)) *
            (a : ℝ) * (b : ℝ) ≤
            C * ((Nat.log 2 A.card + 1 : ℕ) : ℝ) ^ 2 * (A.card : ℝ) ^ (41 / 17 : ℝ) := by
  obtain ⟨N₀, C, hN₀_ge, hC_pos, hbound⟩ := exists_const_dyadicGridInter_sum_le
  obtain ⟨k, hk⟩ := exists_nat_ge N₀
  have hk_ge : 1024 ≤ k := by exact_mod_cast hN₀_ge.trans hk
  have hk_pos : 0 < k := by omega
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (k ^ 2) (by decide) (by decide : Nat.Coprime 3 4)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hp_mod
  have hk_le_sq : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  have hk_lt_p : k < p := lt_of_le_of_lt hk_le_sq hp_gt
  let S : Finset (ZMod p) := (Finset.range k).image (Nat.cast : ℕ → ZMod p)
  let A : Finset (ZMod p × ZMod p) := S ×ˢ S
  have hS_inj : (Finset.range k : Set ℕ).InjOn (Nat.cast : ℕ → ZMod p) := by
    intro m hm n hn hmn
    have hm' : m < p := (mem_range.mp (mem_coe.mp hm)).trans hk_lt_p
    have hn' : n < p := (mem_range.mp (mem_coe.mp hn)).trans hk_lt_p
    have hval := congrArg ZMod.val hmn
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn'] at hval
  have hS_card : S.card = k := by
    rw [card_image_of_injOn hS_inj, card_range]
  have hA_card : A.card = k ^ 2 := by
    rw [card_product, hS_card, sq]
  have hp_ge_N₀ : N₀ ≤ (p : ℝ) := hk.trans (by exact_mod_cast hk_lt_p.le)
  have hA_lo : N₀ ≤ (A.card : ℝ) := hk.trans (by exact_mod_cast hA_card.symm ▸ hk_le_sq)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
  have hA_hi : (A.card : ℝ) ≤ (p : ℝ) ^ (41 / 34 : ℝ) := by
    have h1 : (A.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hA_card ▸ hp_gt.le
    exact h1.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (1 : ℝ) ≤ 41 / 34))
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hA_half : (A.card : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
    rw [hA_card, Nat.cast_pow, ← rpow_natCast (k : ℝ) 2, ← rpow_mul hk_nn]
    norm_num
  have ha_lo : (A.card : ℝ) ^ (7 / 17 : ℝ) / 2 ≤ (k : ℝ) := by
    rw [hA_card, Nat.cast_pow, ← rpow_natCast (k : ℝ) 2, ← rpow_mul hk_nn]
    have hr : (k : ℝ) ^ ((2 : ℕ) * (7 / 17 : ℝ)) ≤ (k : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (2 : ℕ) * (7 / 17 : ℝ) ≤ 1)
    linarith
  have ha_hi : (k : ℝ) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) := hA_half.ge
  have h0S : (0 : ZMod p) ∈ S := mem_image.mpr ⟨0, mem_range.mpr hk_pos, Nat.cast_zero⟩
  have hv0 : AffineLine.vertical (0 : ZMod p) ∈ dyadicLines A k .vertical := by
    have hcard : (A ∩ lineFinset (AffineLine.vertical (0 : ZMod p))).card = k := by
      have heq : A ∩ lineFinset (AffineLine.vertical (0 : ZMod p)) =
          S.image (fun y : ZMod p ↦ ((0 : ZMod p), y)) := by
        ext ⟨x, y⟩
        simp only [A, mem_inter, mem_product, mem_lineFinset_iff, AffineLine.mem_vertical,
          mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, hy⟩, hx0⟩ ↦ ⟨y, hy, hx0.symm, rfl⟩,
          fun ⟨y', hy', hx0, hyy⟩ ↦ ⟨⟨hx0 ▸ h0S, hyy ▸ hy'⟩, hx0.symm⟩⟩
      rw [heq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hS_card]
    exact mem_dyadicLines_iff.mpr ⟨rfl, hcard.ge, by rw [hcard]; omega⟩
  have hh0 : AffineLine.nonVertical (0 : ZMod p) 0 ∈ dyadicLines A k Direction.vertical.perp := by
    have hcard : (A ∩ lineFinset (AffineLine.nonVertical (0 : ZMod p) 0)).card = k := by
      have heq : A ∩ lineFinset (AffineLine.nonVertical (0 : ZMod p) 0) =
          S.image (fun x : ZMod p ↦ (x, (0 : ZMod p))) := by
        ext ⟨x, y⟩
        simp only [A, mem_inter, mem_product, mem_lineFinset_iff, AffineLine.mem_nonVertical,
          zero_mul, zero_add, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, _⟩, hy0⟩ ↦ ⟨x, hx, rfl, hy0.symm⟩,
          fun ⟨x', hx', hxx, hy0⟩ ↦ ⟨⟨hxx ▸ hx', hy0 ▸ h0S⟩, hy0.symm⟩⟩
      rw [heq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hS_card]
    exact mem_dyadicLines_iff.mpr ⟨rfl, hcard.ge, by rw [hcard]; omega⟩
  have hne : (gridInter A (dyadicLines A k .vertical)
      (dyadicLines A k Direction.vertical.perp)).Nonempty :=
    ⟨(0, 0), mem_gridInter_iff.mpr ⟨mem_product.mpr ⟨h0S, h0S⟩,
      ⟨.vertical 0, hv0, rfl⟩, ⟨.nonVertical 0 0, hh0, by simp⟩⟩⟩
  exact ⟨N₀, C, hN₀_ge, hC_pos, p, hfact, hns, hp_ge_N₀, A, k, k, hA_lo, hA_hi,
    ha_lo, ha_hi, ha_lo, ha_hi, hne, hbound p hns A hA_lo hA_hi ha_lo ha_hi ha_lo ha_hi⟩

/-- Concrete witness over `ZMod 3` evaluating `dyadicLines`, `gridInter`, and `gridInter_comm`
on the `2 × 2` grid `{(0, 0), (0, 1), (1, 0), (1, 1)}`. -/
theorem gridInter_zmod3_witness :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
    (gridInter A (dyadicLines A 2 .vertical)
        (dyadicLines A 2 Direction.vertical.perp)).card = 4 ∧
      gridInter A (dyadicLines A 2 .vertical) (dyadicLines A 2 Direction.vertical.perp) =
        gridInter A (dyadicLines A 2 Direction.vertical.perp) (dyadicLines A 2 .vertical) := by
  intro A
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have hv_mem : ∀ x ∈ ({0, 1} : Finset (ZMod 3)),
      AffineLine.vertical x ∈ dyadicLines A 2 .vertical := fun x hx ↦ by
    have heq : A ∩ lineFinset (AffineLine.vertical x) = {(x, 0), (x, 1)} := by
      ext ⟨u, v⟩
      simp only [A, mem_inter, mem_insert, mem_singleton, Prod.mk.injEq, mem_lineFinset_iff,
        AffineLine.mem_vertical]
      rcases mem_insert.mp hx with rfl | hx1
      · refine ⟨fun ⟨huv, hu⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hu.symm h01
          · exact absurd hu.symm h01
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
          · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      · rw [mem_singleton.mp hx1]
        refine ⟨fun ⟨huv, hu⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hu h01
          · exact absurd hu h01
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩
    have hcard : (A ∩ lineFinset (AffineLine.vertical x)).card = 2 := by
      rw [heq, card_pair (fun h ↦ h01 (Prod.mk.inj h).2)]
    exact mem_dyadicLines_iff.mpr ⟨rfl, hcard.ge, by rw [hcard]; decide⟩
  have hh_mem : ∀ y ∈ ({0, 1} : Finset (ZMod 3)),
      AffineLine.nonVertical 0 y ∈ dyadicLines A 2 Direction.vertical.perp := fun y hy ↦ by
    have heq : A ∩ lineFinset (AffineLine.nonVertical 0 y) = {(0, y), (1, y)} := by
      ext ⟨u, v⟩
      simp only [A, mem_inter, mem_insert, mem_singleton, Prod.mk.injEq, mem_lineFinset_iff,
        AffineLine.mem_nonVertical, zero_mul, zero_add]
      rcases mem_insert.mp hy with rfl | hy1
      · refine ⟨fun ⟨huv, hv⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd hv.symm h01
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hv.symm h01
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
      · rw [mem_singleton.mp hy1]
        refine ⟨fun ⟨huv, hv⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hv h01
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd hv h01
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩
    have hcard : (A ∩ lineFinset (AffineLine.nonVertical 0 y)).card = 2 := by
      rw [heq, card_pair (fun h ↦ h01 (Prod.mk.inj h).1)]
    exact mem_dyadicLines_iff.mpr ⟨rfl, hcard.ge, by rw [hcard]; decide⟩
  have hgrid : gridInter A (dyadicLines A 2 .vertical)
      (dyadicLines A 2 Direction.vertical.perp) = A := by
    apply subset_antisymm (fun x hx ↦ (mem_gridInter_iff.mp hx).1)
    intro ⟨u, v⟩ huv
    have hmem : u ∈ ({0, 1} : Finset (ZMod 3)) ∧ v ∈ ({0, 1} : Finset (ZMod 3)) := by
      simp only [A, mem_insert, mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact mem_gridInter_iff.mpr ⟨huv,
      ⟨.vertical u, hv_mem u hmem.1, rfl⟩,
      ⟨.nonVertical 0 v, hh_mem v hmem.2, by simp⟩⟩
  refine ⟨?_, gridInter_comm A _ _⟩
  rw [hgrid]; decide

end Witnesses

end FiniteFieldRestriction
