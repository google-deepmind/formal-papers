module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic

import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence
import Mathlib.Tactic.Positivity

/-!
# Stevens–de Zeeuw Incidence Bounds over Prime Fields

Unconditional (under standard Lean axioms) point–line incidence theorems over `ZMod p`, proved from
Rudnev's
three-dimensional point–plane incidence theorem (`Projectivization.rudnevPointPlaneMegatheorem`):
the Cartesian product point–line incidence bound (ordered and symmetric forms), the rich-line
cardinality bound, and a concrete prime-field witness on `ZMod 3`.

## Main declarations

- `FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod`
- `FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod_symm`
- `FiniteFieldIncidence.exists_const_card_richLines_le_stevensDeZeeuw`
- `FiniteFieldIncidence.witness_zmod3_stevensDeZeeuw`

## References

* Giorgis Petridis, *Collinear triples and quadruples for Cartesian products in
  $\mathbb{F}_p^2$*, arXiv:1610.05620 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

open Finset Real

/-! ### 1. Invertible affine transformations of `F × F` and algebraic helpers -/

section AffineTransform

private structure AffineEquiv2 (F : Type*) [Field F] where
  (a b c d e f : F)
  hdet : a * d - b * c ≠ 0

variable {F : Type*} [Field F]

private def AffineEquiv2.apply (T : AffineEquiv2 F) (p : F × F) : F × F :=
  (T.a * p.1 + T.b * p.2 + T.e, T.c * p.1 + T.d * p.2 + T.f)

private def AffineEquiv2.symm (T : AffineEquiv2 F) : AffineEquiv2 F :=
  let D := T.a * T.d - T.b * T.c
  ⟨T.d / D, -T.b / D, -T.c / D, T.a / D, -(T.d * T.e - T.b * T.f) / D,
    -(-T.c * T.e + T.a * T.f) / D, by
    have hD : D ≠ 0 := T.hdet
    rw [show T.d / D * (T.a / D) - -T.b / D * (-T.c / D) = 1 / D by
      field_simp [hD]; dsimp only [D]; ring]; exact one_div_ne_zero hD⟩

private lemma AffineEquiv2.symm_apply (T : AffineEquiv2 F) (p : F × F) :
    T.symm.apply (T.apply p) = p := by
  set D : F := T.a * T.d - T.b * T.c; have hD : D ≠ 0 := T.hdet
  refine Prod.ext ?_ ?_ <;> (
    simp only [AffineEquiv2.apply, AffineEquiv2.symm]
    change _ / D * _ + _ / D * _ + _ / D = _; field_simp [hD]; dsimp only [D]; ring)

private lemma AffineEquiv2.apply_symm (T : AffineEquiv2 F) (p : F × F) :
    T.apply (T.symm.apply p) = p := by
  set D : F := T.a * T.d - T.b * T.c; have hD : D ≠ 0 := T.hdet
  refine Prod.ext ?_ ?_ <;> (
    simp only [AffineEquiv2.apply, AffineEquiv2.symm]
    change _ * (_ / D * _ + _ / D * _ + _ / D) + _ * (_ / D * _ + _ / D * _ + _ / D) + _ = _
    field_simp [hD]; dsimp only [D]; ring)

private lemma AffineEquiv2.injective (T : AffineEquiv2 F) : Function.Injective T.apply :=
  Function.LeftInverse.injective T.symm_apply

private lemma affineLine_eq_of_mem_iff {ℓ₁ ℓ₂ : AffineLine F}
    (h : ∀ p : F × F, AffineLine.mem p ℓ₁ ↔ AffineLine.mem p ℓ₂) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | vertical x₀ =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).2)
      rfl rfl ((h (x₀, 0)).mp rfl) ((h (x₀, 1)).mp rfl)
  | nonVertical m b =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).1)
      (by simp) (by simp) ((h (0, b)).mp (by simp)) ((h (1, m + b)).mp (by simp))

private def lineCoeffs : AffineLine F → F × F × F
  | .vertical x₀ => (1, 0, -x₀) | .nonVertical m b => (m, -1, b)

private lemma mem_lineCoeffs_iff (ℓ : AffineLine F) (p : F × F) :
    ℓ.mem p ↔ (lineCoeffs ℓ).1 * p.1 + (lineCoeffs ℓ).2.1 * p.2 + (lineCoeffs ℓ).2.2 = 0 := by
  cases ℓ with
  | vertical x₀ => simp [lineCoeffs, add_neg_eq_zero]
  | nonVertical m b => simp only [lineCoeffs, AffineLine.mem_nonVertical]
                       exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private def lineOfEq [DecidableEq F] (A B C : F) : AffineLine F :=
  if B = 0 then .vertical (-C / A) else .nonVertical (-A / B) (-C / B)

private lemma mem_lineOfEq_iff [DecidableEq F] {A B C : F} (hAB : A ≠ 0 ∨ B ≠ 0) (p : F × F) :
    AffineLine.mem p (lineOfEq A B C) ↔ A * p.1 + B * p.2 + C = 0 := by
  unfold lineOfEq; split_ifs with hB
  · have hA : A ≠ 0 := hAB.resolve_right (not_not.mpr hB)
    simp only [AffineLine.mem_vertical, hB, zero_mul, add_zero]
    exact ⟨fun hp ↦ by rw [hp]; field_simp [hA]; ring,
      fun h ↦ by field_simp [hA]; linear_combination h⟩
  · simp only [AffineLine.mem_nonVertical]
    exact ⟨fun hp ↦ by have h := congrArg (B * ·) hp; field_simp [hB] at h; linear_combination h,
      fun h ↦ by field_simp [hB]; linear_combination h⟩

private def AffineEquiv2.mapLine [DecidableEq F] (T : AffineEquiv2 F) (ℓ : AffineLine F) :
    AffineLine F :=
  let S := T.symm; let c := lineCoeffs ℓ
  lineOfEq (c.1 * S.a + c.2.1 * S.c) (c.1 * S.b + c.2.1 * S.d) (c.1 * S.e + c.2.1 * S.f + c.2.2)

private lemma AffineEquiv2.mem_mapLine_iff [DecidableEq F] (T : AffineEquiv2 F) (p : F × F)
    (ℓ : AffineLine F) : AffineLine.mem (T.apply p) (T.mapLine ℓ) ↔ AffineLine.mem p ℓ := by
  let S := T.symm; let c := lineCoeffs ℓ
  have hAB : c.1 * S.a + c.2.1 * S.c ≠ 0 ∨ c.1 * S.b + c.2.1 * S.d ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h1, h2⟩
    rcases (by cases ℓ <;> simp [c, lineCoeffs] : c.1 ≠ 0 ∨ c.2.1 ≠ 0) with hne | hne
    · exact hne ((mul_eq_zero.mp (by linear_combination S.d * h1 - S.c * h2 :
        c.1 * (S.a * S.d - S.b * S.c) = 0)).resolve_right S.hdet)
    · exact hne ((mul_eq_zero.mp (by linear_combination -S.b * h1 + S.a * h2 :
        c.2.1 * (S.a * S.d - S.b * S.c) = 0)).resolve_right S.hdet)
  have h1 : S.a * (T.apply p).1 + S.b * (T.apply p).2 + S.e = p.1 :=
    congrArg Prod.fst (T.symm_apply p)
  have h2 : S.c * (T.apply p).1 + S.d * (T.apply p).2 + S.f = p.2 :=
    congrArg Prod.snd (T.symm_apply p)
  rw [AffineEquiv2.mapLine, mem_lineOfEq_iff hAB, mem_lineCoeffs_iff, show
    (c.1 * S.a + c.2.1 * S.c) * (T.apply p).1 + (c.1 * S.b + c.2.1 * S.d) * (T.apply p).2 +
    (c.1 * S.e + c.2.1 * S.f + c.2.2) = c.1 * p.1 + c.2.1 * p.2 + c.2.2 by
      linear_combination c.1 * h1 + c.2.1 * h2]

private lemma AffineEquiv2.mapLine_injective [DecidableEq F] (T : AffineEquiv2 F) :
    Function.Injective T.mapLine := fun ℓ₁ ℓ₂ h ↦
  affineLine_eq_of_mem_iff fun p ↦ by rw [← T.mem_mapLine_iff p ℓ₁, h, T.mem_mapLine_iff p ℓ₂]

private lemma AffineEquiv2.mapLine_eq_iff [DecidableEq F] (T : AffineEquiv2 F)
    (ℓ ℓ' : AffineLine F) :
    T.mapLine ℓ = ℓ' ↔ ∀ p : F × F, AffineLine.mem p ℓ ↔ AffineLine.mem (T.apply p) ℓ' :=
  ⟨fun h p ↦ by rw [← h, T.mem_mapLine_iff], fun h ↦ affineLine_eq_of_mem_iff fun q ↦ by
    rw [← T.apply_symm q, T.mem_mapLine_iff, h (T.symm.apply q)]⟩

private lemma AffineEquiv2.pointLineIncidences_image [Fintype F] [DecidableEq F]
    (T : AffineEquiv2 F) (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences (A.image T.apply) (L.image T.mapLine) = pointLineIncidences A L := by
  rw [pointLineIncidences_eq_card_filter, pointLineIncidences_eq_card_filter]
  refine (card_bij (fun x _ ↦ (T.apply x.1, T.mapLine x.2)) (fun ⟨p, ℓ⟩ hx ↦ by
    rcases mem_filter.mp hx with ⟨hp, hm⟩; rcases mem_product.mp hp with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩,
      (T.mem_mapLine_iff p ℓ).mpr hm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (T.injective (Prod.mk.inj h).1)
      (T.mapLine_injective (Prod.mk.inj h).2))
    fun ⟨_, _⟩ hx ↦ by
      rcases mem_filter.mp hx with ⟨hp, hm⟩
      obtain ⟨p, hpA, rfl⟩ := mem_image.mp (mem_product.mp hp).1
      obtain ⟨ℓ, hℓL, rfl⟩ := mem_image.mp (mem_product.mp hp).2
      exact ⟨(p, ℓ), mem_filter.mpr ⟨mem_product.mpr ⟨hpA, hℓL⟩,
        (T.mem_mapLine_iff p ℓ).mp hm⟩, rfl⟩).symm

private lemma AffineEquiv2.exists_map_parallel_to_vertical [DecidableEq F] {ℓ₁ ℓ₂ : AffineLine F}
    (hne : ℓ₁ ≠ ℓ₂) (hdir : ℓ₁.direction = ℓ₂.direction) :
    ∃ T : AffineEquiv2 F, T.mapLine ℓ₁ = .vertical 0 ∧ T.mapLine ℓ₂ = .vertical 1 := by
  cases ℓ₁ with
  | vertical x₁ => cases ℓ₂ with
    | nonVertical _ _ => simp at hdir
    | vertical x₂ =>
      have hx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (congrArg AffineLine.vertical h.symm)
      refine ⟨⟨(x₂ - x₁)⁻¹, 0, 0, 1, -x₁ / (x₂ - x₁), 0, by simp [hx]⟩,
        (mapLine_eq_iff ..).mpr fun ⟨x, y⟩ ↦ ?_, (mapLine_eq_iff ..).mpr fun ⟨x, y⟩ ↦ ?_⟩ <;>
        (simp only [AffineLine.mem_vertical, AffineEquiv2.apply, zero_mul, add_zero]
         exact ⟨fun h ↦ by rw [h]; field_simp [hx]; ring,
           fun h ↦ by field_simp [hx] at h; linear_combination h⟩)
  | nonVertical m₁ b₁ => cases ℓ₂ with
    | vertical _ => simp at hdir
    | nonVertical m₂ b₂ =>
      obtain rfl : m₁ = m₂ := Direction.slope.inj hdir
      have hb : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
      refine ⟨⟨-m₁ / (b₂ - b₁), (b₂ - b₁)⁻¹, 1, 0, -b₁ / (b₂ - b₁), 0, by simp [hb]⟩,
        (mapLine_eq_iff ..).mpr fun ⟨x, y⟩ ↦ ?_, (mapLine_eq_iff ..).mpr fun ⟨x, y⟩ ↦ ?_⟩ <;>
        (simp only [AffineLine.mem_nonVertical, AffineLine.mem_vertical, AffineEquiv2.apply]
         exact ⟨fun h ↦ by rw [h]; field_simp [hb]; ring,
           fun h ↦ by field_simp [hb] at h; linear_combination h⟩)

private lemma AffineEquiv2.exists_map_intersecting_to_axes [DecidableEq F] {ℓ₁ ℓ₂ : AffineLine F}
    (hdir : ℓ₁.direction ≠ ℓ₂.direction) :
    ∃ T : AffineEquiv2 F, T.mapLine ℓ₁ = .nonVertical 0 0 ∧ T.mapLine ℓ₂ = .vertical 0 := by
  let c₁ := lineCoeffs ℓ₁; let c₂ := lineCoeffs ℓ₂
  have hdet : c₂.1 * c₁.2.1 - c₂.2.1 * c₁.1 ≠ 0 := by
    cases ℓ₁ with
    | vertical _ => cases ℓ₂ <;> simp [c₁, c₂, lineCoeffs] at hdir ⊢
    | nonVertical m₁ _ => cases ℓ₂ with
      | vertical _ => simp [c₁, c₂, lineCoeffs]
      | nonVertical m₂ _ =>
        have hm : m₁ ≠ m₂ := fun h ↦ hdir (by simp [h])
        change m₂ * -1 - -1 * m₁ ≠ 0
        rw [show m₂ * -1 - -1 * m₁ = m₁ - m₂ by ring]
        exact sub_ne_zero.mpr hm
  exact ⟨⟨c₂.1, c₂.2.1, c₁.1, c₁.2.1, c₂.2.2, c₁.2.2, hdet⟩,
    (mapLine_eq_iff ..).mpr fun p ↦ by simpa [AffineEquiv2.apply, c₁] using mem_lineCoeffs_iff ℓ₁ p,
    (mapLine_eq_iff ..).mpr fun p ↦ by simpa [AffineEquiv2.apply, c₂] using mem_lineCoeffs_iff ℓ₂ p⟩

private lemma rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {a b : ℝ} (c : ℝ) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

private lemma pow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {n : ℕ} {b : ℝ} (c : ℝ) (h : (n : ℝ) + b = c) :
    x ^ n * x ^ b = x ^ c := by rw [← rpow_natCast, ← rpow_add hx, h]

private lemma rpow_mul_pow_eq {x : ℝ} (hx : 0 < x) {a : ℝ} {n : ℕ} (c : ℝ) (h : a + (n : ℝ) = c) :
    x ^ a * x ^ n = x ^ c := by rw [← rpow_natCast, ← rpow_add hx, h]

private lemma pow_rpow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {b : ℝ} (c : ℝ) (h : (n : ℝ) * b = c) :
    (x ^ n) ^ b = x ^ c := by rw [← rpow_natCast, ← rpow_mul hx, h]

private lemma sum_mul_sub_one_ge_sq_div {α : Type*} (s : Finset α) (f : α → ℕ)
    (hs : 0 < s.card) (hsum : 2 * (s.card : ℝ) ≤ ∑ x ∈ s, (f x : ℝ)) :
    (∑ x ∈ s, (f x : ℝ)) ^ 2 / (2 * (s.card : ℝ)) ≤ ∑ x ∈ s, ((f x * (f x - 1) : ℕ) : ℝ) := by
  have hcs : (∑ x ∈ s, (f x : ℝ)) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x : ℝ) ^ 2 := by
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun x ↦ (f x : ℝ))
  have hcast : ∑ x ∈ s, ((f x * (f x - 1) : ℕ) : ℝ) =
      (∑ x ∈ s, (f x : ℝ) ^ 2) - ∑ x ∈ s, (f x : ℝ) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ ↦ ?_
    rcases Nat.eq_zero_or_pos (f x) with h0 | hp; · simp [h0]
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]; ring
  have hsR : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs
  rw [hcast, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s.card : ℝ))]; nlinarith

end AffineTransform

/-! ### 2. Stevens–de Zeeuw Cartesian product point–line incidence bound -/

section StevensDeZeeuwProduct

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def nonVerticalLines (S : Finset (F × F)) : Finset (AffineLine F) :=
  S.image fun st ↦ AffineLine.nonVertical st.1 st.2

private lemma pointLineIncidences_nonVerticalLines_eq (A B : Finset F) (S : Finset (F × F)) :
    pointLineIncidences (A ×ˢ B) (nonVerticalLines S) =
      (((A ×ˢ B) ×ˢ S).filter fun p ↦ p.1.2 = p.2.1 * p.1.1 + p.2.2).card := by
  rw [pointLineIncidences_eq_card_filter]
  refine (card_bij (fun p _ ↦ (p.1, AffineLine.nonVertical p.2.1 p.2.2))
    (fun ⟨_, ⟨_, _⟩⟩ hx ↦ by
      simp only [mem_filter, mem_product, nonVerticalLines, mem_image] at hx ⊢
      exact ⟨⟨hx.1.1, _, hx.1.2, rfl⟩, hx.2⟩)
    (fun _ _ _ _ h ↦ have h2 := AffineLine.nonVertical.inj (Prod.mk.inj h).2
      Prod.ext (Prod.mk.inj h).1 (Prod.ext h2.1 h2.2)) fun ⟨xy, _⟩ hx ↦ by
      simp only [mem_filter, mem_product, nonVerticalLines, mem_image] at hx
      rcases hx with ⟨⟨hxy, ⟨s, t⟩, hst, rfl⟩, hm⟩
      exact ⟨(xy, (s, t)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr hxy, hst⟩, hm⟩, rfl⟩)
    |>.symm

private lemma pointLineIncidences_nonVerticalLines_le_mul (A B : Finset F) (S : Finset (F × F)) :
    pointLineIncidences (A ×ˢ B) (nonVerticalLines S) ≤ A.card * S.card := by
  rw [pointLineIncidences_nonVerticalLines_eq, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ (p.1.1, p.2)) (fun p hp ↦ by
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢; exact ⟨hp.1.1.1, hp.1.2⟩)
    fun _ h₁ _ h₂ heq ↦ by
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext h1 (by rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, h1, h2])) h2

private lemma pointLineIncidences_collinear_nonVertical_le (A B : Finset F) {S : Finset (F × F)}
    {m : AffineLine F} (hm : S ⊆ lineFinset m) :
    pointLineIncidences (A ×ˢ B) (nonVerticalLines S) ≤ A.card * B.card + S.card := by
  cases m with
  | vertical s₀ =>
    have hdir : nonVerticalLines S ⊆ univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = .slope s₀) :=
      fun _ hℓ ↦ by
        obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hℓ
        exact mem_filter.mpr ⟨mem_univ _, by
          rw [(mem_lineFinset_iff.mp (hm hst) : s = s₀), AffineLine.direction_nonVertical]⟩
    exact ((pointLineIncidences_mono Finset.Subset.rfl hdir).trans_eq (by
      rw [pointLineIncidences_def, sum_card_inter_lineFinset_direction, card_product])).trans
      (Nat.le_add_right _ _)
  | nonVertical c d =>
    rw [pointLineIncidences_nonVerticalLines_eq]
    let E := ((A ×ˢ B) ×ˢ S).filter fun p ↦ p.1.2 = p.2.1 * p.1.1 + p.2.2
    have hcard := (card_filter_add_card_filter_not (s := E) (p := fun p ↦ p.1 = (-c, d))).symm
    have hE₁ : (E.filter fun p ↦ p.1 = (-c, d)).card ≤ S.card := card_le_card_of_injOn Prod.snd
      (fun _ hp ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
      fun _ h₁ _ h₂ h ↦ Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h
    have hE₂ : (E.filter fun p ↦ ¬ p.1 = (-c, d)).card ≤ A.card * B.card := by
      rw [← card_product]; refine card_le_card_of_injOn Prod.fst
        (fun _ hp ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)
        fun ⟨⟨x₁, _⟩, ⟨s₁, t₁⟩⟩ h₁ ⟨⟨_, _⟩, ⟨s₂, t₂⟩⟩ h₂ hxy ↦ ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      simp only [mem_coe, mem_filter, mem_product, E] at h₁ h₂
      have ht₁ : t₁ = c * s₁ + d := mem_lineFinset_iff.mp (hm h₁.1.1.2)
      have ht₂ : t₂ = c * s₂ + d := mem_lineFinset_iff.mp (hm h₂.1.1.2)
      have hxc : x₁ + c ≠ 0 := fun h0 ↦ h₁.2 (Prod.ext (eq_neg_of_add_eq_zero_left h0)
        (by rw [h₁.1.2, ht₁, eq_neg_of_add_eq_zero_left h0]; ring))
      have hs : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination h₂.1.2 - h₁.1.2 - ht₁ + ht₂ :
          (s₁ - s₂) * (x₁ + c) = 0)).resolve_right hxc)
      exact Prod.ext rfl (Prod.ext hs (by rw [ht₁, ht₂, hs]))
    change E.card ≤ A.card * B.card + S.card; omega

private lemma exists_pruned_nonVertical_subset (A B : Finset F) {M : ℕ} (hM : 0 < M) :
    ∀ n : ℕ, ∀ S : Finset (F × F), S.card ≤ n →
      ∃ S' ⊆ S, (∀ m : AffineLine F, (S' ∩ lineFinset m).card ≤ M) ∧
        (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) ≤
          (pointLineIncidences (A ×ˢ B) (nonVerticalLines S') : ℝ) +
            (((S.card - S'.card : ℕ) : ℝ) / (M : ℝ)) * ((A.card : ℝ) * (B.card : ℝ)) +
            ((S.card - S'.card : ℕ) : ℝ)
  | 0, S, hS => by
    obtain rfl : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
    exact ⟨∅, Finset.Subset.rfl, fun _ ↦ by simp, by simp⟩
  | n + 1, S, hS => by
    by_cases hall : ∀ m : AffineLine F, (S ∩ lineFinset m).card ≤ M
    · exact ⟨S, Finset.Subset.rfl, hall, by simp⟩
    push Not at hall; obtain ⟨m, hm⟩ := hall
    let S₁ := S ∩ lineFinset m; let S₂ := S \ S₁
    have hS₁sub : S₁ ⊆ S := inter_subset_left; have hS₁pos : 0 < S₁.card := lt_trans hM hm
    have hS₂eq : S₂.card = S.card - S₁.card := card_sdiff_of_subset hS₁sub
    obtain ⟨S', hS'sub, hS'line, hS'inc⟩ := exists_pruned_nonVertical_subset A B hM n S₂ (by omega)
    have hcard_split : ((S.card - S'.card : ℕ) : ℝ) =
        (S₁.card : ℝ) + ((S₂.card - S'.card : ℕ) : ℝ) := by
      have := card_le_card hS'sub; have := card_le_card hS₁sub
      exact_mod_cast (by omega : S.card - S'.card = S₁.card + (S₂.card - S'.card))
    have hinc_split : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) ≤
        (pointLineIncidences (A ×ˢ B) (nonVerticalLines S₁) : ℝ) +
          (pointLineIncidences (A ×ˢ B) (nonVerticalLines S₂) : ℝ) := by
      rw [show nonVerticalLines S = nonVerticalLines S₁ ∪ nonVerticalLines S₂ by
        simp only [nonVerticalLines, ← image_union, S₂, union_sdiff_of_subset hS₁sub]]
      exact_mod_cast pointLineIncidences_union_right_le (A ×ˢ B) _ _
    have hcol : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S₁) : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) + (S₁.card : ℝ) := by
      exact_mod_cast pointLineIncidences_collinear_nonVertical_le A B inter_subset_right
    have hmul : (A.card : ℝ) * (B.card : ℝ) ≤
        ((S₁.card : ℝ) / (M : ℝ)) * ((A.card : ℝ) * (B.card : ℝ)) :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((one_le_div (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hm.le)) (by positivity))
    exact ⟨S', hS'sub.trans sdiff_subset, hS'line, by rw [hcard_split, add_div, add_mul]; linarith⟩

private lemma affineMaxCollinear_prod_le_of_line_le (A : Finset F) (S' : Finset (F × F)) {M : ℕ}
    (hM : ∀ m : AffineLine F, (S' ∩ lineFinset m).card ≤ M) :
    Projectivization.affineMaxCollinear (A ×ˢ S') ≤ max A.card M := by
  rw [Projectivization.affineMaxCollinear_le_iff]; intro K hKsub hKcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hKcol; obtain ⟨p₀, v, hv⟩ := hKcol
  by_cases hv2 : v.2 = (0 : F × F)
  · refine (card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_product.mp (hKsub hp)).1)
      fun p hp q hq hfst ↦ ?_).trans (le_max_left _ _)
    obtain ⟨_, rfl⟩ := hv p hp; obtain ⟨_, rfl⟩ := hv q hq
    exact Prod.ext hfst (by simp [vadd_eq_add, hv2])
  let m : AffineLine F := if v.2.1 = 0 then .vertical p₀.2.1
    else .nonVertical (v.2.2 / v.2.1) (p₀.2.2 - (v.2.2 / v.2.1) * p₀.2.1)
  refine ((card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) fun p hp q hq hsnd ↦ ?_).trans
    (hM m)).trans (le_max_right _ _)
  · refine mem_inter.mpr ⟨(mem_product.mp (hKsub hp)).2, mem_lineFinset_iff.mpr ?_⟩
    obtain ⟨r, rfl⟩ := hv p hp; simp only [m]; split_ifs with hv21
    · simp [vadd_eq_add, hv21]
    · simp only [AffineLine.mem_nonVertical, vadd_eq_add, Prod.snd_add, Prod.fst_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hv21]; ring
  · obtain ⟨r₁, rfl⟩ := hv p hp; obtain ⟨r₂, rfl⟩ := hv q hq
    have h0 : (r₁ - r₂) • v.2 = 0 := by simpa [vadd_eq_add, sub_smul] using sub_eq_zero.mpr hsnd
    rw [sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv2)]

private lemma sq_pointLineIncidences_nonVertical_le_affinePlaneIncidences (A B : Finset F)
    (S' : Finset (F × F)) :
    let P : Finset (F × F × F) := A ×ˢ S'
    let Q : Finset (F × F × F) := (S' ×ˢ A).image fun x ↦ (x.1.1, -x.2, x.1.2)
    (pointLineIncidences (A ×ˢ B) (nonVerticalLines S') : ℝ) ^ 2 ≤
      (B.card : ℝ) * (Projectivization.affinePlaneIncidences P Q : ℝ) := by
  intro P Q
  let f : F → Finset (F × F × F) := fun y ↦ (A ×ˢ S').filter fun x ↦ y = x.2.1 * x.1 + x.2.2
  have hcs : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S') : ℝ) ^ 2 ≤
      (B.card : ℝ) * ∑ y ∈ B, ((f y).card : ℝ) ^ 2 := by
    rw [show pointLineIncidences (A ×ˢ B) (nonVerticalLines S') = ∑ y ∈ B, (f y).card by
      rw [pointLineIncidences_nonVerticalLines_eq, card_filter, sum_product, sum_product_right]
      exact sum_congr rfl fun _ _ ↦ by rw [card_filter, sum_product], Nat.cast_sum]
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun y ↦ ((f y).card : ℝ))
  have hsq_nat : ∑ y ∈ B, (f y).card ^ 2 ≤ Projectivization.affinePlaneIncidences P Q := by
    rw [Projectivization.affinePlaneIncidences_eq_card_filter,
      show ∑ y ∈ B, (f y).card ^ 2 = (B.biUnion fun y ↦ f y ×ˢ f y).card by
        rw [card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne
          ((mem_filter.mp (mem_product.mp h₁).1).2.trans
            (mem_filter.mp (mem_product.mp h₂).1).2.symm)]
        exact sum_congr rfl fun _ _ ↦ by rw [card_product, sq]]
    refine card_le_card_of_injOn
      (fun z ↦ ((z.1.1, z.2.2.1, z.2.2.2), (z.1.2.1, -z.2.1, z.1.2.2))) (fun z hz ↦ ?_)
      fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ heq ↦ by
        simp only [Prod.mk.injEq, neg_inj] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
    simp only [mem_coe, mem_biUnion, mem_product, mem_filter, mem_image, f, P, Q] at hz ⊢
    rcases hz with ⟨_, _, ⟨h1, h1eq⟩, ⟨h2, h2eq⟩⟩
    exact ⟨⟨⟨h1.1, h2.2⟩, ⟨(z.1.2, z.2.1), ⟨h1.2, h2.1⟩, rfl⟩⟩, by
      linear_combination h2eq.symm.trans h1eq⟩
  exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsq_nat) (Nat.cast_nonneg B.card))

private lemma two_thirds_le_sdz_main {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hbn : b ^ 2 ≤ a * n) :
    (a * b * n) ^ (2 / 3 : ℝ) ≤ a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ) := by
  have hbn_pow : b ^ (1 / 6 : ℝ) ≤ (a * n) ^ (1 / 12 : ℝ) := by
    rw [← pow_rpow_eq hb.le (n := 2) (b := 1 / 12) (1 / 6) (by norm_num)]
    exact rpow_le_rpow (by positivity) hbn (by norm_num)
  rw [mul_rpow (by positivity) hn.le, mul_rpow ha.le hb.le,
    ← rpow_mul_rpow_eq hb (a := 1 / 2) (b := 1 / 6) (2 / 3) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left hbn_pow
    (by positivity : 0 ≤ a ^ (2 / 3 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (2 / 3 : ℝ))
  rw [mul_rpow ha.le hn.le] at h
  rw [← rpow_mul_rpow_eq ha (a := 2 / 3) (b := 1 / 12) (3 / 4) (by norm_num),
    ← rpow_mul_rpow_eq hn (a := 2 / 3) (b := 1 / 12) (3 / 4) (by norm_num)]; linarith

private lemma sdz_rudnev_algebra {a b n M K_rud : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hK : 0 < K_rud) (hbn : b ^ 2 < a * n) (hM_up : M ≤ 2 * (a * b * n) ^ (1 / 3 : ℝ)) :
    b * (K_rud * (2 * (a * n) * sqrt (a * n) + 2 * M * (a * n))) ≤
      6 * K_rud * (a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)) ^ 2 := by
  set mainTerm : ℝ := a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)
  have hmain_sq : mainTerm ^ 2 = a * n * sqrt (a * n) * b := by
    rw [sqrt_eq_rpow, mul_rpow ha.le hn.le]
    have hsq34 : ∀ {x : ℝ}, 0 < x → (x ^ (3 / 4 : ℝ)) ^ 2 = x * x ^ (1 / 2 : ℝ) := fun {x} hx ↦ by
      rw [← rpow_natCast (x ^ _), ← rpow_mul hx.le,
        ← pow_mul_rpow_eq hx (n := 1) (b := 1 / 2) ((3 / 4 : ℝ) * (2 : ℕ)) (by norm_num), pow_one]
    rw [show mainTerm ^ 2 = (a ^ (3 / 4 : ℝ)) ^ 2 * (b ^ (1 / 2 : ℝ)) ^ 2 *
      (n ^ (3 / 4 : ℝ)) ^ 2 by dsimp [mainTerm]; ring, hsq34 ha, hsq34 hn,
      show (b ^ (1 / 2 : ℝ)) ^ 2 = b by rw [← rpow_natCast (b ^ _), ← rpow_mul hb.le]; norm_num]
    ring
  have h1 : (a * b * n) ^ (4 / 3 : ℝ) ≤ mainTerm ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (two_thirds_le_sdz_main ha hb hn hbn.le) 2
    rwa [← rpow_natCast ((a * b * n) ^ _), ← rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (2 : ℕ) = (4 / 3 : ℝ) by norm_num] at hsq
  have hM_term : b * (2 * M * (a * n)) ≤ 4 * mainTerm ^ 2 := by
    have h43 := rpow_mul_pow_eq (by positivity : 0 < a * b * n) (a := 1 / 3) (n := 1) (4 / 3)
      (by norm_num)
    rw [pow_one] at h43
    have := mul_le_mul_of_nonneg_left hM_up (by positivity : 0 ≤ 2 * b * (a * n))
    nlinarith
  nlinarith

private lemma pointLineIncidences_nonVertical_sdz_bound {C_rud C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {p : ℕ} [Fact p.Prime] (hRud : Projectivization.RudnevPointPlaneBound (ZMod p) p C_rud)
    (A B : Finset (ZMod p)) (S : Finset (ZMod p × ZMod p))
    (hAB : A.card ≤ B.card) (hAL : (A.card : ℝ) * (S.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) ≤
      (sqrt (6 * Projectivization.rudnevPartitionConst C_rud C₀) + 1) *
        ((A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (3 / 4 : ℝ) +
          (S.card : ℝ)) := by
  set K_rud := Projectivization.rudnevPartitionConst C_rud C₀
  have hKpos : 0 < K_rud := Projectivization.rudnevPartitionConst_pos hRud.pos hC₀
  set a : ℝ := (A.card : ℝ); set b : ℝ := (B.card : ℝ); set n : ℝ := (S.card : ℝ)
  set mainTerm : ℝ := a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)
  by_cases hzero : A.card = 0 ∨ B.card = 0 ∨ S.card = 0
  · rw [show pointLineIncidences (A ×ˢ B) (nonVerticalLines S) = 0 by
      rcases hzero with h | h | h <;> simp [card_eq_zero.mp h, nonVerticalLines],
      Nat.cast_zero]; positivity
  push Not at hzero; rcases hzero with ⟨hA0, hB0, hS0⟩
  have ⟨ha, hb, hn⟩ : 0 < a ∧ 0 < b ∧ 0 < n := ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0),
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0), Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)⟩
  by_cases hbigB : a * n ≤ b ^ 2
  · have htriv : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) ≤ a * n := by
      dsimp only [a, n]; exact_mod_cast pointLineIncidences_nonVerticalLines_le_mul A B S
    have hpow : a ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) ≤ b ^ (1 / 2 : ℝ) := by
      rw [← mul_rpow ha.le hn.le, ← pow_rpow_eq hb.le (n := 2) (b := 1 / 4) (1 / 2) (by norm_num)]
      exact rpow_le_rpow (by positivity) hbigB (by norm_num)
    have hle : a * n ≤ mainTerm := by
      have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ a ^ (3 / 4 : ℝ) * n ^ (3 / 4 : ℝ))
      rw [show a * n = (a ^ (3 / 4 : ℝ) * a ^ (1 / 4 : ℝ)) * (n ^ (3 / 4 : ℝ) * n ^ (1 / 4 : ℝ)) by
        rw [rpow_mul_rpow_eq ha 1 (by norm_num), rpow_mul_rpow_eq hn 1 (by norm_num),
          rpow_one, rpow_one]]; linarith
    nlinarith [sqrt_nonneg (6 * K_rud), show 0 ≤ mainTerm by positivity]
  push Not at hbigB
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast hAB
  have hge1 : (1 : ℝ) ≤ a * b * n := by
    dsimp only [a, b, n]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hA0) (Nat.pos_of_ne_zero hB0))
      (Nat.pos_of_ne_zero hS0)
  let M : ℕ := Nat.ceil ((a * b * n) ^ (1 / 3 : ℝ))
  have hM_low : (a * b * n) ^ (1 / 3 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := by
    exact_mod_cast lt_of_lt_of_le one_pos ((one_le_rpow hge1 (by norm_num)).trans hM_low)
  have hM_up : (M : ℝ) ≤ 2 * (a * b * n) ^ (1 / 3 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (a * b * n) ^ (1 / 3 : ℝ)),
      one_le_rpow hge1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have ha_le_M : A.card ≤ M := by
    have h := rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hab ha.le] : a ^ 3 ≤ a * b * n)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [pow_rpow_eq ha.le 1 (by norm_num), rpow_one] at h
    dsimp only [a] at h; exact_mod_cast h.trans hM_low
  obtain ⟨S', hS'sub, hS'line, hS'inc⟩ :=
    exists_pruned_nonVertical_subset A B hM_pos S.card S le_rfl
  have hrem_le : (((S.card - S'.card : ℕ) : ℝ) / (M : ℝ)) * (a * b) +
      ((S.card - S'.card : ℕ) : ℝ) ≤ mainTerm + n := by
    have hdiff_le : ((S.card - S'.card : ℕ) : ℝ) ≤ n := by
      dsimp only [n]; exact_mod_cast Nat.sub_le S.card S'.card
    have hdiv : (((S.card - S'.card : ℕ) : ℝ) / (M : ℝ)) * (a * b) ≤ (a * b * n) ^ (2 / 3 : ℝ) :=
      calc _ ≤ (a * b * n) / (M : ℝ) := by
            rw [show (a * b * n) / (M : ℝ) = (n / (M : ℝ)) * (a * b) by ring]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hdiff_le (Nat.cast_nonneg M)) (by positivity)
        _ ≤ (a * b * n) / (a * b * n) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM_low
        _ = (a * b * n) ^ (2 / 3 : ℝ) := by
            rw [div_eq_iff (by positivity : (a * b * n) ^ (1 / 3 : ℝ) ≠ 0),
              rpow_mul_rpow_eq (by positivity) 1 (by norm_num), rpow_one]
    linarith [two_thirds_le_sdz_main ha hb hn hbigB.le]
  let P : Finset (ZMod p × ZMod p × ZMod p) := A ×ˢ S'
  let Q : Finset (ZMod p × ZMod p × ZMod p) := (S' ×ˢ A).image fun x ↦ (x.1.1, -x.2, x.1.2)
  have hPle : (P.card : ℝ) ≤ a * n := by
    rw [card_product, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by dsimp only [n]; exact_mod_cast card_le_card hS'sub) ha.le
  have hRud_bound : (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
      K_rud * (2 * (a * n) * sqrt (a * n) + 2 * (M : ℝ) * (a * n)) := by
    refine (Projectivization.affinePlaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
      hRud hC₀ (P := P) (Q := Q) (hPle.trans hAL)).trans (mul_le_mul_of_nonneg_left ?_ hKpos.le)
    rw [show Q.card = P.card by
      rw [card_image_of_injective _ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq, neg_inj] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl),
        card_product, card_product, Nat.mul_comm]]
    have hcoll : (Projectivization.affineMaxCollinear P : ℝ) ≤ (M : ℝ) := by
      have h1 := affineMaxCollinear_prod_le_of_line_le A S' hS'line
      rw [max_eq_right ha_le_M] at h1; exact_mod_cast h1
    linarith [mul_le_mul hPle (sqrt_le_sqrt hPle) (sqrt_nonneg _) (by positivity),
      mul_le_mul hcoll (add_le_add hPle hPle) (by positivity) (Nat.cast_nonneg M)]
  have hS'lin : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S') : ℝ) ≤
      sqrt (6 * K_rud) * mainTerm := by
    rw [← sqrt_sq (Nat.cast_nonneg _)]
    exact (sqrt_le_sqrt ((sq_pointLineIncidences_nonVertical_le_affinePlaneIncidences A B S').trans
      ((mul_le_mul_of_nonneg_left hRud_bound hb.le).trans
      (sdz_rudnev_algebra ha hb hn hKpos hbigB hM_up)))).trans_eq
      (by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)])
  nlinarith [sqrt_nonneg (6 * K_rud)]

/-- **Stevens–de Zeeuw Cartesian product point–line incidence bound over prime fields**:
for every `C₀ ≥ 0`, there exists `C > 0` such that for every prime `p`, finite subsets
`A, B ⊆ ZMod p` with `A.card ≤ B.card`, and line family `L ⊆ AffineLine (ZMod p)` satisfying
`A.card * L.card ≤ C₀ * p ^ 2`, the incidence count satisfies
`I(A × B, L) ≤ C * (|A|^(3/4) * |B|^(1/2) * |L|^(3/4) + |A| * |B| + |L|)`. -/
theorem exists_const_pointLineIncidences_product_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
        A.card ≤ B.card → (A.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (pointLineIncidences (A ×ˢ B) L : ℝ) ≤
            C * ((A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ) *
                (L.card : ℝ) ^ (3 / 4 : ℝ) +
              (A.card : ℝ) * (B.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C_rud, hU⟩ := Projectivization.rudnevPointPlaneMegatheorem.{0}
  let C : ℝ := sqrt (6 * Projectivization.rudnevPartitionConst C_rud C₀) + 1
  have h1leC : (1 : ℝ) ≤ C := by
    dsimp [C]; linarith [sqrt_nonneg (6 * Projectivization.rudnevPartitionConst C_rud C₀)]
  refine ⟨C, by linarith, fun p _ A B L hAB hAL ↦ ?_⟩
  let Lv := L.filter fun ℓ ↦ ℓ.direction = .vertical
  let Lnv := L.filter fun ℓ ↦ ℓ.direction ≠ .vertical
  have hLv_inc : (pointLineIncidences (A ×ˢ B) Lv : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast (pointLineIncidences_mono Finset.Subset.rfl
      (filter_subset_filter _ (subset_univ L))).trans_eq
      (by rw [pointLineIncidences_def, sum_card_inter_lineFinset_direction, card_product])
  let S : Finset (ZMod p × ZMod p) :=
    Lnv.image fun ℓ ↦ match ℓ with | .vertical _ => (0, 0) | .nonVertical s t => (s, t)
  have hLnv_eq : Lnv = nonVerticalLines S := by
    ext ℓ; simp only [nonVerticalLines, S, mem_image]
    refine ⟨fun hℓ ↦ ?_, fun ⟨_, ⟨ℓ', hℓ', h1⟩, h2⟩ ↦ ?_⟩
    · cases ℓ with
      | vertical _ => exact ((mem_filter.mp hℓ).2 rfl).elim
      | nonVertical s t => exact ⟨(s, t), ⟨_, hℓ, rfl⟩, rfl⟩
    · cases ℓ' with
      | vertical _ => exact ((mem_filter.mp hℓ').2 rfl).elim
      | nonVertical _ _ => rw [← h2, ← h1]; exact hℓ'
  have hSmono : (S.card : ℝ) ≤ (L.card : ℝ) := by
    have hcard : S.card = Lnv.card := by
      rw [hLnv_eq, nonVerticalLines, card_image_of_injective S fun _ _ h ↦
        Prod.ext (AffineLine.nonVertical.inj h).1 (AffineLine.nonVertical.inj h).2]
    exact_mod_cast hcard.le.trans (card_filter_le L _)
  have hsplit : (pointLineIncidences (A ×ˢ B) L : ℝ) ≤
      (pointLineIncidences (A ×ˢ B) Lv : ℝ) +
        (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) := by
    rw [show L = Lv ∪ Lnv by ext ℓ; simp only [Lv, Lnv, mem_union, mem_filter]; tauto, ← hLnv_eq]
    exact_mod_cast pointLineIncidences_union_right_le (A ×ˢ B) Lv Lnv
  have hnv_C : (pointLineIncidences (A ×ˢ B) (nonVerticalLines S) : ℝ) ≤
      C * ((A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) +
        (L.card : ℝ)) :=
    (pointLineIncidences_nonVertical_sdz_bound hC₀ (hU.rudnevPointPlaneBound_zmod p) A B S hAB
      ((mul_le_mul_of_nonneg_left hSmono (Nat.cast_nonneg A.card)).trans hAL)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (Nat.cast_nonneg _) hSmono (by norm_num))
        (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (Nat.cast_nonneg _) _)))
        hSmono) (by linarith))
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (Nat.cast_nonneg (α := ℝ) B.card)]

/-- Symmetric **Stevens–de Zeeuw Cartesian product point–line incidence bound** over `ZMod p`
without ordering `A.card ≤ B.card`: whenever `min |A| |B| * |L| ≤ C₀ * p ^ 2`,
`I(A × B, L) ≤ C * (min (|A|^(3/4) |B|^(1/2)) (|A|^(1/2) |B|^(3/4)) * |L|^(3/4) + |A||B| + |L|)`. -/
theorem exists_const_pointLineIncidences_product_le_zmod_symm {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
        (min A.card B.card : ℝ) * (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (pointLineIncidences (A ×ˢ B) L : ℝ) ≤
            C * (min ((A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ))
                  ((A.card : ℝ) ^ (1 / 2 : ℝ) * (B.card : ℝ) ^ (3 / 4 : ℝ)) *
                (L.card : ℝ) ^ (3 / 4 : ℝ) +
              (A.card : ℝ) * (B.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C, hCpos, hSdZ⟩ := exists_const_pointLineIncidences_product_le_zmod hC₀
  refine ⟨C, hCpos, fun p _ A B L hmin ↦ ?_⟩
  have hpow_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      x ^ (3 / 4 : ℝ) * y ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * y ^ (3 / 4 : ℝ) := fun {x y} hx hxy ↦ by
    rcases eq_or_lt_of_le hx with rfl | hxpos; · norm_num
    have hy : 0 < y := lt_of_lt_of_le hxpos hxy
    rw [← rpow_mul_rpow_eq hxpos (a := 1 / 2) (b := 1 / 4) (3 / 4) (by norm_num),
      ← rpow_mul_rpow_eq hy (a := 1 / 2) (b := 1 / 4) (3 / 4) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (by positivity : 0 ≤ x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)); linarith
  rcases le_total A.card B.card with hAB | hBA
  · rw [min_eq_left (hpow_le (Nat.cast_nonneg _) (by exact_mod_cast hAB))]
    exact hSdZ p A B L hAB (by rwa [min_eq_left (by exact_mod_cast hAB)] at hmin)
  · let T : AffineEquiv2 (ZMod p) := ⟨0, 1, 1, 0, 0, 0, by simp⟩
    have hswap : (A ×ˢ B).image T.apply = B ×ˢ A := by
      ext ⟨x, y⟩; simp only [mem_image, mem_product, T, AffineEquiv2.apply, zero_mul, one_mul,
        zero_add, add_zero]
      exact ⟨fun ⟨⟨_, _⟩, ⟨ha, hb⟩, h⟩ ↦ ⟨(Prod.mk.inj h).1 ▸ hb, (Prod.mk.inj h).2 ▸ ha⟩,
        fun ⟨hx, hy⟩ ↦ ⟨(y, x), ⟨hy, hx⟩, rfl⟩⟩
    have hLcard : (L.image T.mapLine).card = L.card := card_image_of_injective L T.mapLine_injective
    have hbound := hSdZ p B A (L.image T.mapLine) hBA (by
      rw [hLcard]; rwa [min_eq_right (by exact_mod_cast hBA)] at hmin)
    rw [hLcard] at hbound; rw [← T.pointLineIncidences_image, hswap, min_eq_right (by
      simpa [mul_comm] using hpow_le (Nat.cast_nonneg _) (by exact_mod_cast hBA))]
    exact hbound.trans_eq (by ring)

end StevensDeZeeuwProduct

/-! ### 3. Stevens–de Zeeuw rich-line bound -/

section StevensDeZeeuwRichLines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma card_richLines_le_four_mul_sq_div (P : Finset (F × F)) (L : Finset (AffineLine F))
    {k : ℕ} (hk : 2 ≤ k) (hrich : ∀ ℓ ∈ L, k ≤ (P ∩ lineFinset ℓ).card) :
    (L.card : ℝ) ≤ 4 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hkL : (k : ℝ) * (L.card : ℝ) ≤ (pointLineIncidences P L : ℝ) := by
    exact_mod_cast (show k * L.card ≤ pointLineIncidences P L by
      rw [pointLineIncidences_def, ← mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hrich)
  have hcs := hkL.trans (pointLineIncidences_le_cs_right P L)
  have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hsq := pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) L.card] :
    (k : ℝ) / 2 * (L.card : ℝ) ≤ (P.card : ℝ) * sqrt (L.card : ℝ)) 2
  rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), div_pow] at hsq
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) L.card) with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  exact le_of_mul_le_mul_right (by linarith : (L.card : ℝ) * (k : ℝ) ^ 2 * (L.card : ℝ) ≤
    4 * (P.card : ℝ) ^ 2 * (L.card : ℝ)) hpos

private lemma sq_sum_erase_max_le_sum_offDiag {α : Type*} [DecidableEq α] (T : Finset α)
    (a : α → ℕ) {i₀ : α} (hi₀ : i₀ ∈ T) (hmax : ∀ i ∈ T, a i ≤ a i₀) :
    (∑ i ∈ T.erase i₀, a i) ^ 2 ≤ ∑ p ∈ T.offDiag, a p.1 * a p.2 := by
  set R := ∑ i ∈ T.erase i₀, a i
  have hsplit : (∑ i ∈ T, a i) ^ 2 = ∑ p ∈ T.offDiag, a p.1 * a p.2 + ∑ i ∈ T, a i ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_product',
      show T ×ˢ T = T.offDiag ∪ T.diag by ext ⟨x, y⟩; by_cases h : x = y <;> simp [h],
      sum_union (disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ (mem_offDiag.mp h1).2.2 (mem_diag.mp h2).2),
      sum_diag]
    congr 1; exact sum_congr rfl fun _ _ ↦ (sq _).symm
  have hsum : ∑ i ∈ T, a i = a i₀ + R := (add_sum_erase T a hi₀).symm
  have hsq : ∑ i ∈ T, a i ^ 2 ≤ a i₀ ^ 2 + a i₀ * R := by
    rw [← add_sum_erase T (fun i ↦ a i ^ 2) hi₀, mul_sum]
    exact Nat.add_le_add_left (sum_le_sum fun i hi ↦ by
      rw [sq]; exact Nat.mul_le_mul_right _ (hmax i (mem_of_mem_erase hi))) _
  nlinarith

private lemma finset_subadditive_le_mul_of_card_le_mul {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf0 : f ∅ ≤ 0) (hfU : ∀ A B : Finset α, f (A ∪ B) ≤ f A + f B)
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ} :
    ∀ {r : ℕ} {P : Finset α}, P.card ≤ r * m → (∀ S ⊆ P, S.card ≤ m → f S ≤ B) → f P ≤ (r : ℝ) * B
  | 0, P, hc, _ => by
    obtain rfl : P = ∅ := card_eq_zero.mp (Nat.le_zero.mp (by simpa using hc)); simpa using hf0
  | r + 1, P, hc, hsmall => by
    by_cases hPm : P.card ≤ m
    · exact (hsmall P Finset.Subset.rfl hPm).trans ((one_mul B).symm.trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos r) hB))
    obtain ⟨S, hSP, hSc⟩ := exists_subset_card_eq (Nat.le_of_lt (not_le.mp hPm))
    have hdiff : (P \ S).card ≤ r * m := by
      rw [card_sdiff_of_subset hSP, hSc]; rw [Nat.succ_mul] at hc; omega
    have hrec := finset_subadditive_le_mul_of_card_le_mul hf0 hfU hB hdiff
      fun T hT hTm ↦ hsmall T (hT.trans sdiff_subset) hTm
    have hU : f P ≤ f S + f (P \ S) := by
      conv_lhs => rw [← union_sdiff_of_subset hSP]
      exact hfU S (P \ S)
    have := hsmall S hSP hSc.le; push_cast; linarith

private def joinedLines (L : Finset (AffineLine F)) (S : AffineLine F → Finset (F × F))
    (ℓ₁ ℓ₂ : AffineLine F) : Finset (AffineLine F) :=
  L.filter fun ℓ ↦ ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂ ∧ ∃ x₁ ∈ S ℓ₁, ∃ x₂ ∈ S ℓ₂, x₁ ≠ x₂ ∧ ℓ = lineThrough x₁ x₂

private lemma sum_offDiag_deg_le_card_joinedLines (L : Finset (AffineLine F))
    (S : AffineLine F → Finset (F × F)) (hS : ∀ ℓ ∈ L, S ℓ ⊆ lineFinset ℓ) :
    ∑ ℓ ∈ L, ∑ p ∈ (S ℓ).offDiag,
        ((L.filter fun m ↦ p.1 ∈ S m).card - 1) * ((L.filter fun m ↦ p.2 ∈ S m).card - 1) ≤
      ∑ q ∈ L.offDiag, (joinedLines L S q.1 q.2).card := by
  let g : AffineLine F → (F × F) × (F × F) → Finset (AffineLine F × AffineLine F) := fun ℓ p ↦
    ((L.erase ℓ).filter fun ℓ₁ ↦ p.1 ∈ S ℓ₁) ×ˢ ((L.erase ℓ).filter fun ℓ₂ ↦ p.2 ∈ S ℓ₂)
  rw [show ∑ ℓ ∈ L, ∑ p ∈ (S ℓ).offDiag,
        ((L.filter fun m ↦ p.1 ∈ S m).card - 1) * ((L.filter fun m ↦ p.2 ∈ S m).card - 1) =
        (L.sigma fun ℓ ↦ (S ℓ).offDiag.sigma fun p ↦ g ℓ p).card by
      rw [card_sigma]; refine sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [card_sigma]; refine sum_congr rfl fun p hp ↦ ?_
      rw [card_product, filter_erase, filter_erase,
        card_erase_of_mem (mem_filter.mpr ⟨hℓ, (mem_offDiag.mp hp).1⟩),
        card_erase_of_mem (mem_filter.mpr ⟨hℓ, (mem_offDiag.mp hp).2.1⟩)], ← card_sigma]
  refine card_le_card_of_injOn (fun z ↦ ⟨z.2.2, z.1⟩) (fun ⟨ℓ, ⟨⟨x₁, x₂⟩, ⟨ℓ₁, ℓ₂⟩⟩⟩ hz ↦ ?_)
    (fun ⟨ℓ, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h₁ ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h₂ heq ↦ ?_)
  · simp only [mem_coe, mem_sigma, g, joinedLines, mem_offDiag, mem_product, mem_filter,
      mem_erase] at hz ⊢
    rcases hz with ⟨hℓL, ⟨hx₁, hx₂, hne⟩, ⟨⟨hℓ₁ne, hℓ₁L⟩, hx₁'⟩, ⟨hℓ₂ne, hℓ₂L⟩, hx₂'⟩
    have hℓ₁₂ : ℓ₁ ≠ ℓ₂ := fun heq ↦ by
      subst heq; exact hℓ₁ne (eq_of_mem_of_mem_of_ne hne (mem_lineFinset_iff.mp (hS ℓ₁ hℓ₁L hx₁'))
        (mem_lineFinset_iff.mp (hS ℓ₁ hℓ₁L hx₂')) (mem_lineFinset_iff.mp (hS ℓ hℓL hx₁))
        (mem_lineFinset_iff.mp (hS ℓ hℓL hx₂)))
    exact ⟨⟨hℓ₁L, hℓ₂L, hℓ₁₂⟩, hℓL, hℓ₁ne.symm, hℓ₂ne.symm, x₁, hx₁', x₂, hx₂', hne,
      eq_lineThrough_of_mem hne (mem_lineFinset_iff.mp (hS ℓ hℓL hx₁))
        (mem_lineFinset_iff.mp (hS ℓ hℓL hx₂))⟩
  · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [mem_coe, mem_sigma, g, mem_offDiag, mem_product, mem_filter, mem_erase] at h₁ h₂
    have huniq : ∀ {m : AffineLine F} {a b : F × F}, m ∈ L → m ≠ ℓ →
        a ∈ S m → b ∈ S m → a ∈ S ℓ → b ∈ S ℓ → a = b := fun {m a b} hm hne ha hb ha' hb' ↦
      by_contra fun hab ↦ hne (eq_of_mem_of_mem_of_ne hab (mem_lineFinset_iff.mp (hS m hm ha))
        (mem_lineFinset_iff.mp (hS m hm hb)) (mem_lineFinset_iff.mp (hS ℓ h₁.1 ha'))
        (mem_lineFinset_iff.mp (hS ℓ h₁.1 hb')))
    obtain rfl := huniq h₁.2.2.1.1.2 h₁.2.2.1.1.1 h₁.2.2.1.2 h₂.2.2.1.2 h₁.2.1.1 h₂.2.1.1
    obtain rfl := huniq h₁.2.2.2.1.2 h₁.2.2.2.1.1 h₁.2.2.2.2 h₂.2.2.2.2 h₁.2.1.2.1 h₂.2.1.2.1; rfl

private lemma sum_pointLineIncidences_joinedLines_ge (P : Finset (F × F))
    (L : Finset (AffineLine F)) {k : ℕ} (hk : 2 ≤ k)
    (hrich : ∀ ℓ ∈ L, k ≤ (P ∩ lineFinset ℓ).card) (S : AffineLine F → Finset (F × F))
    (hS : ∀ ℓ ∈ L, S ℓ ⊆ P ∩ lineFinset ℓ ∧ (S ℓ).card = k) (hbig : 4 * P.card < k * L.card) :
    (k : ℝ) ^ 5 * (L.card : ℝ) ^ 3 / (64 * (P.card : ℝ) ^ 2) ≤
      ∑ q ∈ L.offDiag, (pointLineIncidences P (joinedLines L S q.1 q.2) : ℝ) := by
  have hLpos : 0 < L.card := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hbig; omega
  have hPpos : 0 < P.card := by
    obtain ⟨ℓ, hℓ⟩ := card_pos.mp hLpos
    have := (hrich ℓ hℓ).trans (card_le_card inter_subset_left); omega
  let d : F × F → ℕ := fun x ↦ (L.filter fun ℓ ↦ x ∈ S ℓ).card
  have hxmax : ∀ ℓ ∈ L, ∃ x₀ ∈ S ℓ, ∀ x ∈ S ℓ, d x ≤ d x₀ := fun ℓ hℓ ↦
    exists_max_image (S ℓ) d (card_pos.mp (by rw [(hS ℓ hℓ).2]; omega))
  let S' : AffineLine F → Finset (F × F) := fun ℓ ↦
    if hℓ : ℓ ∈ L then (S ℓ).erase (hxmax ℓ hℓ).choose else ∅
  let d' : F × F → ℕ := fun x ↦ (L.filter fun ℓ ↦ x ∈ S' ℓ).card
  have hS'sub : ∀ ℓ ∈ L, S' ℓ ⊆ S ℓ := fun ℓ hℓ ↦ by
    simp only [S', hℓ, ↓reduceDIte]; exact erase_subset _ _
  have hS'P : ∀ ℓ ∈ L, P.filter (fun x ↦ x ∈ S' ℓ) = S' ℓ := fun ℓ hℓ ↦ by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hx ↦ (mem_inter.mp ((hS ℓ hℓ).1 (hS'sub ℓ hℓ hx))).1
  have hsum_d' : ∑ x ∈ P, d' x = (k - 1) * L.card := by
    calc ∑ x ∈ P, d' x = ∑ ℓ ∈ L, (S' ℓ).card := by
          simp only [d', card_filter]; rw [sum_comm]
          exact sum_congr rfl fun ℓ hℓ ↦ by rw [← card_filter, hS'P ℓ hℓ]
      _ = (k - 1) * L.card := by
          rw [sum_congr rfl fun ℓ hℓ ↦ by
            simp only [S', hℓ, ↓reduceDIte]
            rw [card_erase_of_mem (hxmax ℓ hℓ).choose_spec.1, (hS ℓ hℓ).2],
            sum_const, smul_eq_mul, mul_comm]
  have hsum_pair : ∑ x ∈ P, d' x * (d' x - 1) ≤ ∑ ℓ ∈ L, ∑ x ∈ S' ℓ, (d x - 1) := by
    rw [show ∑ x ∈ P, d' x * (d' x - 1) = ∑ ℓ ∈ L, ∑ x ∈ S' ℓ, (d' x - 1) by
      calc _ = ∑ x ∈ P, ∑ ℓ ∈ L, if x ∈ S' ℓ then (d' x - 1) else 0 := sum_congr rfl
              fun _ _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul]
        _ = ∑ ℓ ∈ L, ∑ x ∈ P, if x ∈ S' ℓ then (d' x - 1) else 0 := sum_comm
        _ = _ := sum_congr rfl fun ℓ hℓ ↦ by rw [← sum_filter, hS'P ℓ hℓ]]
    exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ Nat.sub_le_sub_right (card_le_card fun m hm ↦
      mem_filter.mpr ⟨(mem_filter.mp hm).1, hS'sub m (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩) 1
  have hPposR : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPpos
  have hLposR : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hLpos
  have hpair_low : (k : ℝ) ^ 2 * (L.card : ℝ) ^ 2 / (8 * (P.card : ℝ)) ≤
      ∑ ℓ ∈ L, ∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ) := by
    have hlow : (k : ℝ) * (L.card : ℝ) / 2 ≤ ∑ x ∈ P, (d' x : ℝ) := by
      have h1 : ∑ x ∈ P, (d' x : ℝ) = ((k - 1 : ℕ) : ℝ) * (L.card : ℝ) := by exact_mod_cast hsum_d'
      have h2 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
      rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) L.card]
    have hbigR : 4 * (P.card : ℝ) < (k : ℝ) * (L.card : ℝ) := by exact_mod_cast hbig
    exact (show (k : ℝ) ^ 2 * (L.card : ℝ) ^ 2 / (8 * (P.card : ℝ)) ≤
        (∑ x ∈ P, (d' x : ℝ)) ^ 2 / (2 * (P.card : ℝ)) by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith).trans
      ((sum_mul_sub_one_ge_sq_div P d' hPpos (by linarith)).trans (by exact_mod_cast hsum_pair))
  have hcsL : (k : ℝ) ^ 4 * (L.card : ℝ) ^ 3 / (64 * (P.card : ℝ) ^ 2) ≤
      ∑ ℓ ∈ L, (∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ)) ^ 2 := by
    have hcs : (∑ ℓ ∈ L, ∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ)) ^ 2 ≤
        (L.card : ℝ) * ∑ ℓ ∈ L, (∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ)) ^ 2 := by
      simpa [sum_const, nsmul_eq_mul] using
        sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℝ)) (fun ℓ ↦ ∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ))
    have hsq := pow_le_pow_left₀ (by positivity) hpair_low 2
    rw [show ((k : ℝ) ^ 2 * (L.card : ℝ) ^ 2 / (8 * (P.card : ℝ))) ^ 2 =
        (k : ℝ) ^ 4 * (L.card : ℝ) ^ 4 / (64 * (P.card : ℝ) ^ 2) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (P.card : ℝ) ^ 2)] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (P.card : ℝ) ^ 2)]
    exact le_of_mul_le_mul_left (by nlinarith : (L.card : ℝ) * ((k : ℝ) ^ 4 * (L.card : ℝ) ^ 3) ≤ _)
      hLposR
  have hcount_real : ∑ ℓ ∈ L, (∑ x ∈ S' ℓ, ((d x - 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ q ∈ L.offDiag, ((joinedLines L S q.1 q.2).card : ℝ) := by
    exact_mod_cast (sum_le_sum fun ℓ hℓ ↦ by
      simp only [S', hℓ, ↓reduceDIte]
      exact sq_sum_erase_max_le_sum_offDiag (S ℓ) (fun x ↦ d x - 1) (hxmax ℓ hℓ).choose_spec.1
        fun x hx ↦ Nat.sub_le_sub_right ((hxmax ℓ hℓ).choose_spec.2 x hx) 1).trans
      (sum_offDiag_deg_le_card_joinedLines L S fun ℓ hℓ ↦ (hS ℓ hℓ).1.trans inter_subset_right)
  exact (show (k : ℝ) ^ 5 * (L.card : ℝ) ^ 3 / (64 * (P.card : ℝ) ^ 2) =
      (k : ℝ) * ((k : ℝ) ^ 4 * (L.card : ℝ) ^ 3 / (64 * (P.card : ℝ) ^ 2)) by ring).trans_le <|
    (mul_le_mul_of_nonneg_left (hcsL.trans hcount_real) (by positivity)).trans <| by
      rw [mul_sum]; exact sum_le_sum fun q _ ↦ by
        exact_mod_cast (show k * (joinedLines L S q.1 q.2).card ≤ _ by
          rw [pointLineIncidences_def, ← mul_comm, ← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun ℓ hℓ ↦ hrich ℓ (mem_filter.mp hℓ).1)

private lemma pointLineIncidences_split_axis_le (P₁ : Finset (F × F)) (G₁ : Finset (AffineLine F))
    (ℓ₀ : AffineLine F) {k : ℕ} (A_g B_g : Finset F) (hAc : A_g.card ≤ k) (hBc : B_g.card ≤ k)
    (toPair : AffineLine F → F × F) (dual : F × F → AffineLine F)
    (hGne : ∀ m ∈ G₁, m ≠ ℓ₀) (htoMem : ∀ m ∈ G₁, toPair m ∈ A_g ×ˢ B_g)
    (htoInj : Set.InjOn toPair G₁) (hdualInj : Set.InjOn dual (P₁.filter fun p ↦ ¬ ℓ₀.mem p))
    (hinc : ∀ p ∈ P₁.filter fun p ↦ ¬ ℓ₀.mem p, ∀ m ∈ G₁, m.mem p → (dual p).mem (toPair m)) :
    pointLineIncidences P₁ G₁ ≤
      k ^ 2 + pointLineIncidences (A_g ×ˢ B_g) ((P₁.filter fun p ↦ ¬ ℓ₀.mem p).image dual) := by
  let P_on := P₁.filter fun p ↦ ℓ₀.mem p; let P_nz := P₁.filter fun p ↦ ¬ ℓ₀.mem p
  have hon : pointLineIncidences P_on G₁ ≤ k ^ 2 := by
    have hG₁c : G₁.card ≤ k ^ 2 := by
      have h := card_le_card_of_injOn toPair htoMem htoInj
      rw [card_product] at h; rw [sq]; exact h.trans (Nat.mul_le_mul hAc hBc)
    rw [pointLineIncidences_def]
    exact (sum_le_sum fun m hm ↦ (card_le_card fun p hp ↦ mem_inter.mpr
      ⟨mem_lineFinset_iff.mpr (mem_filter.mp (mem_inter.mp hp).1).2, (mem_inter.mp hp).2⟩).trans
      (card_inter_lineFinset_le_one (hGne m hm).symm)).trans (by simpa using hG₁c)
  have hnz : pointLineIncidences P_nz G₁ ≤ pointLineIncidences (A_g ×ˢ B_g) (P_nz.image dual) := by
    rw [pointLineIncidences_eq_card_filter, pointLineIncidences_eq_card_filter]
    refine card_le_card_of_injOn (fun x ↦ (toPair x.2, dual x.1)) (fun ⟨p, m⟩ hx ↦ by
      simp only [mem_coe, mem_filter, mem_product] at hx ⊢
      exact ⟨⟨mem_product.mp (htoMem m hx.1.2), mem_image_of_mem _ hx.1.1⟩,
        hinc p hx.1.1 m hx.1.2 hx.2⟩) fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ Prod.ext
      (hdualInj (mem_product.mp (mem_filter.mp h₁).1).1 (mem_product.mp (mem_filter.mp h₂).1).1
        (Prod.mk.inj heq).2)
      (htoInj (mem_product.mp (mem_filter.mp h₁).1).2 (mem_product.mp (mem_filter.mp h₂).1).2
        (Prod.mk.inj heq).1)
  exact ((show P₁ = P_on ∪ P_nz by ext p; simp only [P_on, P_nz, mem_union, mem_filter]; tauto) ▸
    pointLineIncidences_union_left_le P_on P_nz G₁).trans (Nat.add_le_add hon hnz)

private lemma pointLineIncidences_joinedLines_le_product (P : Finset (F × F)) {k : ℕ}
    {ℓ₁ ℓ₂ : AffineLine F} (hne : ℓ₁ ≠ ℓ₂) {S₁ S₂ : Finset (F × F)}
    (hS₁ : S₁ ⊆ lineFinset ℓ₁) (hS₂ : S₂ ⊆ lineFinset ℓ₂) (hS₁c : S₁.card ≤ k) (hS₂c : S₂.card ≤ k)
    {G : Finset (AffineLine F)}
    (hG : ∀ ℓ ∈ G, ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₂ ∧ ∃ x₁ ∈ S₁, ∃ x₂ ∈ S₂, x₁ ≠ x₂ ∧ ℓ = lineThrough x₁ x₂) :
    ∃ (A_g B_g : Finset F) (P_dual : Finset (AffineLine F)),
      A_g.card ≤ k ∧ B_g.card ≤ k ∧ P_dual.card ≤ P.card ∧
        pointLineIncidences P G ≤ k ^ 2 + pointLineIncidences (A_g ×ˢ B_g) P_dual := by
  have hmap_eq : ∀ (T : AffineEquiv2 F) {x₁ x₂ : F × F} (hxne : x₁ ≠ x₂) (m : AffineLine F),
      m.mem (T.apply x₁) → m.mem (T.apply x₂) → T.mapLine (lineThrough x₁ x₂) = m :=
    fun T {_ _} hxne _ hm₁ hm₂ ↦ eq_of_mem_of_mem_of_ne (fun e ↦ hxne (T.injective e))
      ((T.mem_mapLine_iff _ _).mpr (left_mem_lineThrough _ _))
      ((T.mem_mapLine_iff _ _).mpr (right_mem_lineThrough _ _)) hm₁ hm₂
  by_cases hdir : ℓ₁.direction = ℓ₂.direction
  · obtain ⟨T, hT₁, hT₂⟩ := AffineEquiv2.exists_map_parallel_to_vertical hne hdir
    let P₁ := P.image T.apply; let G₁ := G.image T.mapLine
    let A_g := (S₁.image T.apply).image Prod.snd; let B_g := (S₂.image T.apply).image Prod.snd
    let dual : F × F → AffineLine F := fun p ↦ AffineLine.nonVertical ((p.1 - 1) / p.1) (p.2 / p.1)
    let toPair : AffineLine F → F × F | .vertical _ => (0, 0) | .nonVertical s t => (t, s + t)
    have hAc : A_g.card ≤ k := card_image_le.trans (card_image_le.trans hS₁c)
    have hBc : B_g.card ≤ k := card_image_le.trans (card_image_le.trans hS₂c)
    have hG₁_form : ∀ m ∈ G₁, ∃ a ∈ A_g, ∃ b ∈ B_g, m = AffineLine.nonVertical (b - a) a := by
      intro m hm; obtain ⟨ℓ, hℓG, rfl⟩ := mem_image.mp hm
      obtain ⟨_, _, x₁, hx₁, x₂, hx₂, hxne, rfl⟩ := hG ℓ hℓG
      have h1 : (T.apply x₁).1 = 0 := by
        simpa [hT₁] using (T.mem_mapLine_iff x₁ ℓ₁).mpr (mem_lineFinset_iff.mp (hS₁ hx₁))
      have h2 : (T.apply x₂).1 = 1 := by
        simpa [hT₂] using (T.mem_mapLine_iff x₂ ℓ₂).mpr (mem_lineFinset_iff.mp (hS₂ hx₂))
      exact ⟨(T.apply x₁).2, mem_image_of_mem _ (mem_image_of_mem _ hx₁), (T.apply x₂).2,
        mem_image_of_mem _ (mem_image_of_mem _ hx₂), hmap_eq T hxne _ (by simp [h1]) (by simp [h2])⟩
    refine ⟨A_g, B_g, (P₁.filter fun p ↦ ¬ (AffineLine.vertical (0 : F)).mem p).image dual, hAc,
      hBc, card_image_le.trans ((card_filter_le _ _).trans card_image_le), ?_⟩
    rw [← T.pointLineIncidences_image]
    refine pointLineIncidences_split_axis_le P₁ G₁ (.vertical 0) A_g B_g hAc hBc toPair dual
      (fun m hm ↦ by obtain ⟨_, _, _, _, rfl⟩ := hG₁_form m hm; simp)
      (fun m hm ↦ by obtain ⟨a, ha, b, hb, rfl⟩ := hG₁_form m hm; simp [toPair, ha, hb])
      (fun m₁ h₁ m₂ h₂ heq ↦ by
        obtain ⟨a₁, _, b₁, _, rfl⟩ := hG₁_form m₁ h₁; obtain ⟨a₂, _, b₂, _, rfl⟩ := hG₁_form m₂ h₂
        simp only [toPair, sub_add_cancel, Prod.mk.injEq] at heq; rw [heq.1, heq.2])
      (fun ⟨x₁, _⟩ h₁ ⟨x₂, _⟩ h₂ heq ↦ by
        have hx₁ : x₁ ≠ 0 := (mem_filter.mp h₁).2; have hx₂ : x₂ ≠ 0 := (mem_filter.mp h₂).2
        have hd := AffineLine.nonVertical.inj heq
        have hx : x₁ = x₂ := by have h := hd.1; field_simp [hx₁, hx₂] at h; linear_combination h
        subst hx; have h := hd.2; field_simp [hx₁] at h; rw [h])
      fun ⟨x, y⟩ hp m hm hmem ↦ by
        have hx0 : x ≠ 0 := (mem_filter.mp hp).2
        obtain ⟨a, _, b, _, rfl⟩ := hG₁_form m hm; have hm' : y = (b - a) * x + a := hmem
        simp only [toPair, sub_add_cancel, dual, AffineLine.mem_nonVertical]
        field_simp [hx0]; linear_combination -hm'
  · obtain ⟨T, hT₁, hT₂⟩ := AffineEquiv2.exists_map_intersecting_to_axes hdir
    let P₁ := P.image T.apply; let G₁ := G.image T.mapLine
    let A_g := ((S₁.image T.apply).filter fun p ↦ p.1 ≠ 0).image fun p ↦ p.1⁻¹
    let B_g := ((S₂.image T.apply).filter fun p ↦ p.2 ≠ 0).image fun p ↦ p.2⁻¹
    let dual : F × F → AffineLine F := fun p ↦ AffineLine.nonVertical (-p.1 / p.2) (1 / p.2)
    let toPair : AffineLine F → F × F | .vertical _ => (0, 0) | .nonVertical s t => (-s / t, t⁻¹)
    have hto : ∀ {α β : F}, β ≠ 0 → toPair (.nonVertical (-α / β) β⁻¹) = (α, β) := fun {α β} hβ ↦
      Prod.ext (by simp only [toPair]; field_simp [hβ]) (inv_inv β)
    have hAc : A_g.card ≤ k :=
      card_image_le.trans ((card_filter_le _ _).trans (card_image_le.trans hS₁c))
    have hBc : B_g.card ≤ k :=
      card_image_le.trans ((card_filter_le _ _).trans (card_image_le.trans hS₂c))
    have hG₁_form : ∀ m ∈ G₁, ∃ α ∈ A_g, ∃ β ∈ B_g, β ≠ 0 ∧
        m = AffineLine.nonVertical (-α / β) β⁻¹ := by
      intro m hm; obtain ⟨ℓ, hℓG, rfl⟩ := mem_image.mp hm
      obtain ⟨hℓ₁, hℓ₂, x₁, hx₁, x₂, hx₂, hxne, rfl⟩ := hG ℓ hℓG
      have hy₁ : (T.apply x₁).2 = 0 := by
        simpa [hT₁] using (T.mem_mapLine_iff x₁ ℓ₁).mpr (mem_lineFinset_iff.mp (hS₁ hx₁))
      have hx₂0 : (T.apply x₂).1 = 0 := by
        simpa [hT₂] using (T.mem_mapLine_iff x₂ ℓ₂).mpr (mem_lineFinset_iff.mp (hS₂ hx₂))
      have hx₁ne : (T.apply x₁).1 ≠ 0 := fun h0 ↦ hℓ₂ (T.mapLine_injective
        (hmap_eq T hxne (T.mapLine ℓ₂) (by simp [hT₂, h0]) (by simp [hT₂, hx₂0])))
      have hy₂ne : (T.apply x₂).2 ≠ 0 := fun h0 ↦ hℓ₁ (T.mapLine_injective
        (hmap_eq T hxne (T.mapLine ℓ₁) (by simp [hT₁, hy₁]) (by simp [hT₁, h0])))
      have hmem₁ : (AffineLine.nonVertical (-(T.apply x₁).1⁻¹ / (T.apply x₂).2⁻¹)
          (T.apply x₂).2⁻¹⁻¹).mem (T.apply x₁) := by
        simp only [AffineLine.mem_nonVertical, hy₁, inv_inv]; field_simp [hx₁ne, hy₂ne]; ring
      exact ⟨(T.apply x₁).1⁻¹, mem_image_of_mem _ (mem_filter.mpr ⟨mem_image_of_mem _ hx₁, hx₁ne⟩),
        (T.apply x₂).2⁻¹, mem_image_of_mem _ (mem_filter.mpr ⟨mem_image_of_mem _ hx₂, hy₂ne⟩),
        inv_ne_zero hy₂ne, hmap_eq T hxne _ hmem₁ (by simp [hx₂0])⟩
    refine ⟨A_g, B_g, (P₁.filter fun p ↦ ¬ (AffineLine.nonVertical (0 : F) 0).mem p).image dual,
      hAc, hBc, card_image_le.trans ((card_filter_le _ _).trans card_image_le), ?_⟩
    rw [← T.pointLineIncidences_image]
    refine pointLineIncidences_split_axis_le P₁ G₁ (.nonVertical 0 0) A_g B_g hAc hBc toPair dual
      (fun m hm heq ↦ by
        obtain ⟨_, _, β, _, hβ, rfl⟩ := hG₁_form m hm
        exact inv_ne_zero hβ (AffineLine.nonVertical.inj heq).2)
      (fun m hm ↦ by
        obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := hG₁_form m hm
        rw [hto hβ0]; exact mem_product.mpr ⟨hα, hβ⟩)
      (fun m₁ h₁ m₂ h₂ heq ↦ by
        obtain ⟨α₁, _, β₁, _, hβ₁, rfl⟩ := hG₁_form m₁ h₁
        obtain ⟨α₂, _, β₂, _, hβ₂, rfl⟩ := hG₁_form m₂ h₂
        rw [hto hβ₁, hto hβ₂] at heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)
      (fun ⟨_, y₁⟩ h₁ ⟨_, y₂⟩ h₂ heq ↦ by
        have hy₁ : y₁ ≠ 0 := by simpa using (mem_filter.mp h₁).2
        have hy₂ : y₂ ≠ 0 := by simpa using (mem_filter.mp h₂).2
        have hd := AffineLine.nonVertical.inj heq
        have hy : y₁ = y₂ := by have h := hd.2; field_simp [hy₁, hy₂] at h; exact h.symm
        subst hy; have h := hd.1; field_simp [hy₁] at h; congr 1; linear_combination -h)
      fun ⟨x, y⟩ hp m hm hmem ↦ by
        have hy0 : y ≠ 0 := by simpa using (mem_filter.mp hp).2
        obtain ⟨α, _, β, _, hβ0, rfl⟩ := hG₁_form m hm; have hm' : y = (-α / β) * x + β⁻¹ := hmem
        rw [hto hβ0]; simp only [dual, AffineLine.mem_nonVertical]
        field_simp [hy0]; field_simp [hβ0] at hm'; linear_combination hm'

private lemma sdz_richLines_absorb {M N k B C₂ : ℝ} (hk : 1 ≤ k) (hN : 0 < N) (hC₂ : 0 < C₂)
    (hB : 0 ≤ B) (hM_univ : M ≤ 4 * N ^ 2 / k ^ 2) (hM_le : M ≤ B + C₂ * (N ^ 3 * k ^ (-5 : ℝ))) :
    M ≤ max 2 (4 * C₂ ^ (3 / 4 : ℝ)) * (B + N ^ (11 / 4 : ℝ) * k ^ (-15 / 4 : ℝ)) := by
  have hkpos : 0 < k := by linarith
  by_cases hcmp : C₂ * (N ^ 3 * k ^ (-5 : ℝ)) ≤ B
  · exact (by linarith : M ≤ 2 * B).trans
      (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity)) hB (by positivity))
  push Not at hcmp; rcases le_or_gt M 0 with hM0 | hM0; · exact hM0.trans (by positivity)
  have h1 : M ^ (3 / 4 : ℝ) ≤ (4 * C₂ * (N ^ 3 * k ^ (-5 : ℝ))) ^ (3 / 4 : ℝ) :=
    rpow_le_rpow hM0.le (by nlinarith [show 0 ≤ C₂ * (N ^ 3 * k ^ (-5 : ℝ)) by positivity])
      (by norm_num)
  have h2 : M ^ (1 / 4 : ℝ) ≤ (4 * (N ^ 2 * k ^ (-2 : ℝ))) ^ (1 / 4 : ℝ) := rpow_le_rpow hM0.le
    (by rwa [div_eq_mul_inv, ← rpow_natCast k 2, ← rpow_neg hkpos.le, mul_assoc] at hM_univ)
    (by norm_num)
  have hprod : M ≤ 4 * C₂ ^ (3 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) * k ^ (-17 / 4 : ℝ)) := by
    rw [← rpow_one M, ← rpow_mul_rpow_eq hM0 (a := 3 / 4) (b := 1 / 4) 1 (by norm_num)]
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) hC₂.le,
      mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) (by positivity),
      mul_rpow (by positivity) (by positivity), pow_rpow_eq hN.le (9 / 4) (by norm_num),
      pow_rpow_eq hN.le (1 / 2) (by norm_num), ← rpow_mul hkpos.le, ← rpow_mul hkpos.le]
    calc _ = ((4 : ℝ) ^ (3 / 4 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ)) * C₂ ^ (3 / 4 : ℝ) *
          ((N ^ (9 / 4 : ℝ) * N ^ (1 / 2 : ℝ)) *
            (k ^ ((-5 : ℝ) * (3 / 4 : ℝ)) * k ^ ((-2 : ℝ) * (1 / 4 : ℝ)))) := by ring
      _ = _ := by
          rw [rpow_mul_rpow_eq (by norm_num : (0 : ℝ) < 4) 1 (by norm_num), rpow_one,
            rpow_mul_rpow_eq hN (11 / 4) (by norm_num),
            rpow_mul_rpow_eq hkpos (-17 / 4) (by norm_num)]
  exact (hprod.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hk (by norm_num : (-17 / 4 : ℝ) ≤ -15 / 4)) (by positivity))
    (by positivity))).trans (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hB)
    (by positivity) (by positivity))

private abbrev SdZUnitBound (C₁ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (L : Finset (AffineLine (ZMod p))),
    (min A.card B.card : ℝ) * (L.card : ℝ) ≤ 1 * (p : ℝ) ^ 2 →
    (pointLineIncidences (A ×ˢ B) L : ℝ) ≤ C₁ *
      (min ((A.card : ℝ) ^ (3 / 4 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ))
        ((A.card : ℝ) ^ (1 / 2 : ℝ) * (B.card : ℝ) ^ (3 / 4 : ℝ)) * (L.card : ℝ) ^ (3 / 4 : ℝ) +
        (A.card : ℝ) * (B.card : ℝ) + (L.card : ℝ))

private lemma sdz_richLines_pair_small_cut {C₁ : ℝ} (hC₁ : 0 < C₁) (hSdZ : SdZUnitBound C₁)
    (p : ℕ) [Fact p.Prime] {k : ℕ} {Nr : ℝ} (hk : 0 < k) (A_g B_g : Finset (ZMod p))
    (P_dual : Finset (AffineLine (ZMod p))) (hAc : A_g.card ≤ k) (hBc : B_g.card ≤ k)
    (hPc : (P_dual.card : ℝ) ≤ Nr) (hcut : (k : ℝ) * Nr ≤ (p : ℝ) ^ 2) :
    (pointLineIncidences (A_g ×ˢ B_g) P_dual : ℝ) ≤
      C₁ * ((k : ℝ) ^ (5 / 4 : ℝ) * Nr ^ (3 / 4 : ℝ) + (k : ℝ) ^ 2 + Nr) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hAcR : (A_g.card : ℝ) ≤ k := Nat.cast_le.mpr hAc
  have hBcR : (B_g.card : ℝ) ≤ k := Nat.cast_le.mpr hBc
  have hmin_le : min ((A_g.card : ℝ) ^ (3 / 4 : ℝ) * (B_g.card : ℝ) ^ (1 / 2 : ℝ))
      ((A_g.card : ℝ) ^ (1 / 2 : ℝ) * (B_g.card : ℝ) ^ (3 / 4 : ℝ)) ≤ (k : ℝ) ^ (5 / 4 : ℝ) :=
    (min_le_left _ _).trans <| (mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) hAcR (by norm_num))
      (rpow_le_rpow (Nat.cast_nonneg _) hBcR (by norm_num)) (by positivity)
      (by positivity)).trans_eq (rpow_mul_rpow_eq hkpos (5 / 4) (by norm_num))
  exact (hSdZ p A_g B_g P_dual (by rw [one_mul]; exact (mul_le_mul ((min_le_left _ _).trans hAcR)
    hPc (Nat.cast_nonneg _) hkpos.le).trans hcut)).trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul hmin_le (rpow_le_rpow (Nat.cast_nonneg _) hPc (by norm_num))
      (by positivity) (by positivity))
    (by rw [sq]; exact mul_le_mul hAcR hBcR (Nat.cast_nonneg _) hkpos.le)) hPc) hC₁.le)

private lemma sdz_richLines_pair_large_cut {C₁ : ℝ} (hC₁ : 0 < C₁) (hSdZ : SdZUnitBound C₁)
    (p : ℕ) [Fact p.Prime] {k N_nat : ℕ} (hk : 0 < k) (hkp : k ≤ p)
    (A_g B_g : Finset (ZMod p)) (P_dual : Finset (AffineLine (ZMod p)))
    (hAc : A_g.card ≤ k) (hBc : B_g.card ≤ k) (hPc : P_dual.card ≤ N_nat)
    (hcut : (p : ℝ) ^ 2 < (k : ℝ) * (N_nat : ℝ)) :
    (pointLineIncidences (A_g ×ˢ B_g) P_dual : ℝ) ≤
      4 * C₁ * ((k : ℝ) ^ (3 / 2 : ℝ) * (N_nat : ℝ) * (p : ℝ) ^ (-1 / 2 : ℝ) +
        (k : ℝ) ^ 3 * (N_nat : ℝ) * (p : ℝ) ^ (-2 : ℝ) + (N_nat : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let m : ℕ := p ^ 2 / k
  have hm_pos : 0 < m := lt_of_lt_of_le (Fact.out : p.Prime).pos
    ((Nat.le_div_iff_mul_le hk).mpr (by rw [sq]; exact Nat.mul_le_mul_left p hkp))
  have hm_mul_le : (m : ℝ) * k ≤ (p : ℝ) ^ 2 := by exact_mod_cast Nat.div_mul_le_self (p ^ 2) k
  have hm_low : (p : ℝ) ^ 2 / (2 * k) ≤ m := by
    have hlt : p ^ 2 < (m + 1) * k := by rw [mul_comm]; exact Nat.lt_mul_div_succ (p ^ 2) hk
    have : (p : ℝ) ^ 2 ≤ 2 * (m : ℝ) * k := by
      exact_mod_cast hlt.le.trans (Nat.mul_le_mul_right k (by omega))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)]; linarith
  let r : ℕ := P_dual.card / m + 1
  have hpart := finset_subadditive_le_mul_of_card_le_mul
    (f := fun Q ↦ (pointLineIncidences (A_g ×ˢ B_g) Q : ℝ)) (by simp)
    (fun Q₁ Q₂ ↦ by exact_mod_cast pointLineIncidences_union_right_le (A_g ×ˢ B_g) Q₁ Q₂)
    (by positivity : 0 ≤ C₁ * ((k : ℝ) ^ (5 / 4 : ℝ) * ((p : ℝ) ^ 2 / k) ^ (3 / 4 : ℝ) +
      (k : ℝ) ^ 2 + (p : ℝ) ^ 2 / k))
    ((Nat.lt_mul_div_succ P_dual.card hm_pos).le.trans_eq (Nat.mul_comm m r)) fun Q _ hQm ↦
      sdz_richLines_pair_small_cut hC₁ hSdZ p hk A_g B_g Q hAc hBc
        ((le_div_iff₀ hkpos).mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQm) hkpos.le).trans
          hm_mul_le)) (by rw [mul_div_cancel₀ _ hkpos.ne'])
  have hr_le : (r : ℝ) ≤ 4 * k * N_nat / (p : ℝ) ^ 2 := by
    have h1 : ((P_dual.card / m : ℕ) : ℝ) ≤ (N_nat : ℝ) / m :=
      (le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr
        (by exact_mod_cast (Nat.div_mul_le_self P_dual.card m).trans hPc)
    have h2 : (1 : ℝ) ≤ (N_nat : ℝ) / m :=
      (one_le_div (Nat.cast_pos.mpr hm_pos)).mpr (le_of_mul_le_mul_right (by linarith) hkpos)
    exact (show (r : ℝ) ≤ 2 * N_nat / m by
      dsimp only [r]; push_cast
      linarith [show 2 * (N_nat : ℝ) / m = (N_nat : ℝ) / m + (N_nat : ℝ) / m by ring]).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hm_low).trans_eq
        (by field_simp [hppos.ne', hkpos.ne']; ring))
  refine hpart.trans ((mul_le_mul_of_nonneg_right hr_le (by positivity)).trans_eq ?_)
  set α : ℝ := 4 * k * N_nat / (p : ℝ) ^ 2
  have h1 : α * ((k : ℝ) ^ (5 / 4 : ℝ) * ((p : ℝ) ^ 2 / k) ^ (3 / 4 : ℝ)) =
      4 * ((k : ℝ) ^ (3 / 2 : ℝ) * N_nat * (p : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [div_rpow (by positivity) hkpos.le, pow_rpow_eq hppos.le (3 / 2) (by norm_num)]
    have hk1 : (k : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ) / (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_eq_iff (by positivity : (k : ℝ) ^ (3 / 4 : ℝ) ≠ 0),
        show (k : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ) = (k : ℝ) ^ 1 * (k : ℝ) ^ (5 / 4 : ℝ) by ring,
        pow_mul_rpow_eq hkpos (9 / 4) (by norm_num), rpow_mul_rpow_eq hkpos (9 / 4) (by norm_num)]
    have hp1 : (p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← rpow_natCast (p : ℝ) 2, ← rpow_sub hppos]; norm_num
    rw [show α * ((k : ℝ) ^ (5 / 4 : ℝ) * ((p : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (3 / 4 : ℝ))) =
      4 * (((k : ℝ) * (k : ℝ) ^ (5 / 4 : ℝ) / (k : ℝ) ^ (3 / 4 : ℝ)) * N_nat *
        ((p : ℝ) ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2)) by dsimp only [α]; ring, hk1, hp1]
  have h2 : α * (k : ℝ) ^ 2 = 4 * ((k : ℝ) ^ 3 * N_nat * (p : ℝ) ^ (-2 : ℝ)) := by
    dsimp only [α]; rw [rpow_neg hppos.le, rpow_two]; ring
  have h3 : α * ((p : ℝ) ^ 2 / k) = 4 * N_nat := by
    dsimp only [α]; field_simp [hppos.ne', hkpos.ne']
  rw [show α * (C₁ * ((k : ℝ) ^ (5 / 4 : ℝ) * ((p : ℝ) ^ 2 / k) ^ (3 / 4 : ℝ) + (k : ℝ) ^ 2 +
      (p : ℝ) ^ 2 / k)) = C₁ * (α * ((k : ℝ) ^ (5 / 4 : ℝ) * ((p : ℝ) ^ 2 / k) ^ (3 / 4 : ℝ)) +
      α * (k : ℝ) ^ 2 + α * ((p : ℝ) ^ 2 / k)) by ring, h1, h2, h3]; ring

private lemma sdz_richLines_large_cut_algebra {N kr pr : ℝ} (hN : 0 < N) (hk : 0 < kr)
    (hp : 0 < pr) (hkp : kr ≤ pr) (hcut : pr ^ 2 < kr * N) :
    N ^ 2 * kr ^ (-5 : ℝ) * (kr ^ (3 / 2 : ℝ) * N * pr ^ (-1 / 2 : ℝ) +
        kr ^ 3 * N * pr ^ (-2 : ℝ) + N + kr ^ 2) ≤
      2 * (N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)) + N ^ 2 * kr ^ (-3 : ℝ) +
        N ^ 3 * kr ^ (-5 : ℝ) := by
  have hkinv : kr ^ (-1 : ℝ) ≤ N * pr ^ (-2 : ℝ) := by
    rw [rpow_neg_one, rpow_neg hp.le, rpow_two, inv_eq_one_div,
      ← div_eq_mul_inv, div_le_div_iff₀ hk (by positivity)]; linarith
  have hpN : pr ≤ N := by
    have : pr ^ 2 < pr * N := hcut.trans_le (mul_le_mul_of_nonneg_right hkp hN.le); nlinarith
  have hkinv_pow : ∀ {e : ℝ}, 0 ≤ e → kr ^ (-e) ≤ N ^ e * pr ^ (-2 * e) := fun {e} he ↦ by
    have h := rpow_le_rpow (by positivity) hkinv he
    rwa [← rpow_mul hk.le, mul_rpow hN.le (by positivity), ← rpow_mul hp.le, neg_one_mul] at h
  have ht1 : N ^ 2 * kr ^ (-5 : ℝ) * (kr ^ (3 / 2 : ℝ) * N * pr ^ (-1 / 2 : ℝ)) ≤
      N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) :=
    calc _ = N ^ 3 * pr ^ (-1 / 2 : ℝ) * (kr ^ (-5 : ℝ) * kr ^ (3 / 2 : ℝ)) := by ring
      _ ≤ N ^ 3 * pr ^ (-1 / 2 : ℝ) * (N ^ (7 / 2 : ℝ) * pr ^ (-2 * (7 / 2 : ℝ))) := by
          rw [rpow_mul_rpow_eq hk (-(7 / 2)) (by norm_num)]
          exact mul_le_mul_of_nonneg_left (hkinv_pow (by norm_num)) (by positivity)
      _ = _ := by
          rw [show N ^ 3 * pr ^ (-1 / 2 : ℝ) * (N ^ (7 / 2 : ℝ) * pr ^ (-2 * (7 / 2 : ℝ))) =
              (N ^ 3 * N ^ (7 / 2 : ℝ)) * (pr ^ (-1 / 2 : ℝ) * pr ^ (-2 * (7 / 2 : ℝ))) by ring,
            pow_mul_rpow_eq hN (13 / 2) (by norm_num), rpow_mul_rpow_eq hp (-15 / 2) (by norm_num)]
  have ht2 : N ^ 2 * kr ^ (-5 : ℝ) * (kr ^ 3 * N * pr ^ (-2 : ℝ)) ≤
      N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) :=
    calc _ = N ^ 3 * pr ^ (-2 : ℝ) * (kr ^ (-5 : ℝ) * kr ^ 3) := by ring
      _ ≤ N ^ 3 * pr ^ (-2 : ℝ) * (N ^ (2 : ℝ) * pr ^ (-2 * (2 : ℝ))) := by
          rw [rpow_mul_pow_eq hk (-2) (by norm_num)]
          exact mul_le_mul_of_nonneg_left (hkinv_pow (by norm_num)) (by positivity)
      _ = N ^ 5 * pr ^ (-15 / 2 : ℝ) * pr ^ (3 / 2 : ℝ) := by
          rw [rpow_two, show N ^ 3 * pr ^ (-2 : ℝ) * (N ^ 2 * pr ^ (-2 * (2 : ℝ))) =
            N ^ 5 * (pr ^ (-2 : ℝ) * pr ^ (-2 * (2 : ℝ))) by ring,
            rpow_mul_rpow_eq hp (-6) (by norm_num),
            ← rpow_mul_rpow_eq hp (a := -15 / 2) (b := 3 / 2) (-6) (by norm_num)]; ring
      _ ≤ N ^ 5 * pr ^ (-15 / 2 : ℝ) * N ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hpN (by norm_num)) (by positivity)
      _ = _ := by rw [show N ^ 5 * pr ^ (-15 / 2 : ℝ) * N ^ (3 / 2 : ℝ) =
          (N ^ 5 * N ^ (3 / 2 : ℝ)) * pr ^ (-15 / 2 : ℝ) by ring,
          pow_mul_rpow_eq hN (13 / 2) (by norm_num)]
  have ht4 : N ^ 2 * kr ^ (-5 : ℝ) * kr ^ 2 = N ^ 2 * kr ^ (-3 : ℝ) := by
    rw [mul_assoc, rpow_mul_pow_eq hk (-3) (by norm_num)]
  linarith

/-- **Stevens–de Zeeuw rich-line bound over prime fields**: there exists an absolute constant
`C > 0` such that for every prime `p`, point set `P ⊆ (ZMod p)²`, `k ≥ 2`, and family `L` of
lines each containing at least `k` points of `P`,
`|L| ≤ C * (|P|^(11/4) * k^(-15/4) + |P| * k^(-1) + |P|^(13/2) * p^(-15/2))`. -/
theorem exists_const_card_richLines_le_stevensDeZeeuw :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
        (L : Finset (AffineLine (ZMod p))) (k : ℕ),
        2 ≤ k → (∀ ℓ ∈ L, k ≤ (P ∩ lineFinset ℓ).card) →
          (L.card : ℝ) ≤
            C * ((P.card : ℝ) ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) +
              (P.card : ℝ) * (k : ℝ) ^ (-1 : ℝ) +
              (P.card : ℝ) ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ :=
    exists_const_pointLineIncidences_product_le_zmod_symm (C₀ := 1) zero_le_one
  let C₂ : ℝ := 64 * (4 * C₁ + 1); have hC₂pos : 0 < C₂ := by positivity
  refine ⟨max 4 (max 2 (4 * C₂ ^ (3 / 4 : ℝ)) * (2 * C₂ + 1)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p _ P L k hk hrich ↦ ?_⟩
  set N : ℝ := (P.card : ℝ); set M : ℝ := (L.card : ℝ); set kr : ℝ := (k : ℝ); set pr : ℝ := (p : ℝ)
  set R : ℝ := N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) + N * kr ^ (-1 : ℝ) +
    N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)
  have hkpos : 0 < kr := by dsimp only [kr]; exact_mod_cast (by omega : 0 < k)
  have hk1 : 1 ≤ kr := by dsimp only [kr]; exact_mod_cast (by omega : 1 ≤ k)
  have hppos : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hM0 : L.card = 0; · rw [show M = 0 by simp [M, hM0]]; positivity
  by_cases hsmall : k * L.card ≤ 4 * P.card
  · exact (show M ≤ 4 * (N * kr ^ (-1 : ℝ)) by
      rw [rpow_neg_one, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hkpos]
      have : kr * M ≤ 4 * N := by dsimp only [kr, M, N]; exact_mod_cast hsmall
      linarith).trans (mul_le_mul (le_max_left _ _) (by
      have : 0 ≤ N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) := by positivity
      have : 0 ≤ N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) := by positivity
      dsimp only [R]; linarith) (by positivity) (by positivity))
  push Not at hsmall; obtain ⟨ℓ₀, hℓ₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hM0)
  have hk_le_N_nat : k ≤ P.card := (hrich ℓ₀ hℓ₀).trans (card_le_card inter_subset_left)
  have hk_le_p_nat : k ≤ p := (hrich ℓ₀ hℓ₀).trans
    ((card_le_card inter_subset_right).trans_eq (by rw [card_lineFinset, ZMod.card]))
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < P.card)
  have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.pos_of_ne_zero hM0
  let S : AffineLine (ZMod p) → Finset (ZMod p × ZMod p) := fun ℓ ↦
    if hℓ : ℓ ∈ L then (exists_subset_card_eq (hrich ℓ hℓ)).choose else ∅
  have hS_spec : ∀ ℓ ∈ L, S ℓ ⊆ P ∩ lineFinset ℓ ∧ (S ℓ).card = k := fun ℓ hℓ ↦ by
    simp only [S, hℓ, ↓reduceDIte]; exact (exists_subset_card_eq (hrich ℓ hℓ)).choose_spec
  have hlow := sum_pointLineIncidences_joinedLines_ge P L hk hrich S hS_spec hsmall
  have hN2k3 : N ^ 2 * kr ^ (-3 : ℝ) ≤ N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) := by
    have hkN : kr ≤ N := by dsimp only [kr, N]; exact_mod_cast hk_le_N_nat
    rw [← pow_mul_rpow_eq hNpos (n := 2) (b := 3 / 4) (11 / 4) (by norm_num),
      ← rpow_mul_rpow_eq hkpos (a := -15 / 4) (b := 3 / 4) (-3) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (rpow_le_rpow hkpos.le hkN (by norm_num : (0 : ℝ) ≤ 3 / 4))
      (by positivity : 0 ≤ N ^ 2 * kr ^ (-15 / 4 : ℝ)); linarith
  have hmain_from_pair : ∀ U : ℝ, 0 ≤ U →
      (∀ q ∈ L.offDiag, (pointLineIncidences P (joinedLines L S q.1 q.2) : ℝ) ≤ U) →
      M ≤ 64 * N ^ 2 * kr ^ (-5 : ℝ) * U := fun U hU hpairU ↦ by
    have hoff : (L.offDiag.card : ℝ) ≤ M ^ 2 := by
      dsimp only [M]; rw [sq]; exact_mod_cast (by rw [offDiag_card]; exact Nat.sub_le _ _)
    have hsumU : ∑ _ ∈ L.offDiag, U ≤ M ^ 2 * U := by
      rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hoff hU
    have hcomb : kr ^ 5 * M ^ 3 / (64 * N ^ 2) ≤ M ^ 2 * U :=
      hlow.trans ((sum_le_sum hpairU).trans hsumU)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * N ^ 2)] at hcomb
    have hcancel : kr ^ 5 * M ≤ 64 * N ^ 2 * U := le_of_mul_le_mul_right
      (by nlinarith : (kr ^ 5 * M) * M ^ 2 ≤ (64 * N ^ 2 * U) * M ^ 2) (pow_pos hMpos 2)
    have hk5inv : kr ^ (-5 : ℝ) * kr ^ 5 = 1 := by
      rw [rpow_mul_pow_eq hkpos 0 (by norm_num), rpow_zero]
    exact (show M = kr ^ (-5 : ℝ) * (kr ^ 5 * M) by linear_combination -M * hk5inv).trans_le
      ((mul_le_mul_of_nonneg_left hcancel (by positivity)).trans_eq (by ring))
  have hpair_prod : ∀ q ∈ L.offDiag, ∃ (A_g B_g : Finset (ZMod p))
      (P_dual : Finset (AffineLine (ZMod p))), A_g.card ≤ k ∧ B_g.card ≤ k ∧
        P_dual.card ≤ P.card ∧ (pointLineIncidences P (joinedLines L S q.1 q.2) : ℝ) ≤
          kr ^ 2 + (pointLineIncidences (A_g ×ˢ B_g) P_dual : ℝ) := fun q hq ↦ by
    rcases mem_offDiag.mp hq with ⟨h1, h2, hne⟩
    obtain ⟨A_g, B_g, P_dual, hAc, hBc, hPc, hinc⟩ :=
      pointLineIncidences_joinedLines_le_product P hne
        ((hS_spec q.1 h1).1.trans inter_subset_right)
        ((hS_spec q.2 h2).1.trans inter_subset_right)
        (hS_spec q.1 h1).2.le (hS_spec q.2 h2).2.le fun ℓ hℓ ↦ (mem_filter.mp hℓ).2
    exact ⟨A_g, B_g, P_dual, hAc, hBc, hPc, by dsimp only [kr]; exact_mod_cast hinc⟩
  have hcore : M ≤ 2 * C₂ * (N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) +
      N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)) + C₂ * (N ^ 3 * kr ^ (-5 : ℝ)) := by
    by_cases hcut : kr * N ≤ pr ^ 2
    · have hM_step := hmain_from_pair ((4 * C₁ + 1) * (kr ^ (5 / 4 : ℝ) * N ^ (3 / 4 : ℝ) +
          kr ^ 2 + N)) (by positivity) fun q hq ↦ by
        obtain ⟨A_g, B_g, P_dual, hAc, hBc, hPc, hinc⟩ := hpair_prod q hq
        have hprod := sdz_richLines_pair_small_cut hC₁pos hSdZ p (by omega) A_g B_g P_dual
          hAc hBc (Nat.cast_le.mpr hPc) hcut
        nlinarith [show 0 ≤ kr ^ (5 / 4 : ℝ) * N ^ (3 / 4 : ℝ) by positivity]
      have hM_exp : M ≤ C₂ * (N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) + N ^ 2 * kr ^ (-3 : ℝ) +
          N ^ 3 * kr ^ (-5 : ℝ)) := hM_step.trans_eq (by
        rw [show 64 * N ^ 2 * kr ^ (-5 : ℝ) * ((4 * C₁ + 1) * (kr ^ (5 / 4 : ℝ) * N ^ (3 / 4 : ℝ) +
            kr ^ 2 + N)) = C₂ * ((N ^ 2 * N ^ (3 / 4 : ℝ)) * (kr ^ (-5 : ℝ) * kr ^ (5 / 4 : ℝ)) +
            N ^ 2 * (kr ^ (-5 : ℝ) * kr ^ 2) + N ^ 3 * kr ^ (-5 : ℝ)) by dsimp only [C₂]; ring,
          pow_mul_rpow_eq hNpos (11 / 4) (by norm_num),
          rpow_mul_rpow_eq hkpos (-15 / 4) (by norm_num), rpow_mul_pow_eq hkpos (-3) (by norm_num)])
      nlinarith [show 0 ≤ N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) by positivity]
    · push Not at hcut
      have hM_step := hmain_from_pair ((4 * C₁ + 1) * (kr ^ (3 / 2 : ℝ) * N * pr ^ (-1 / 2 : ℝ) +
          kr ^ 3 * N * pr ^ (-2 : ℝ) + N + kr ^ 2)) (by positivity) fun q hq ↦ by
        obtain ⟨A_g, B_g, P_dual, hAc, hBc, hPc, hinc⟩ := hpair_prod q hq
        have hprod := sdz_richLines_pair_large_cut hC₁pos hSdZ p (by omega) hk_le_p_nat
          A_g B_g P_dual hAc hBc hPc hcut
        nlinarith [show 0 ≤ kr ^ (3 / 2 : ℝ) * N * pr ^ (-1 / 2 : ℝ) by positivity,
          show 0 ≤ kr ^ 3 * N * pr ^ (-2 : ℝ) by positivity]
      have halg := sdz_richLines_large_cut_algebra hNpos hkpos hppos
        (by dsimp only [kr, pr]; exact_mod_cast hk_le_p_nat) hcut
      have hM_exp : M ≤ C₂ * (2 * (N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)) +
          N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) + N ^ 3 * kr ^ (-5 : ℝ)) :=
        calc M ≤ 64 * N ^ 2 * kr ^ (-5 : ℝ) * ((4 * C₁ + 1) * (kr ^ (3 / 2 : ℝ) * N *
              pr ^ (-1 / 2 : ℝ) + kr ^ 3 * N * pr ^ (-2 : ℝ) + N + kr ^ 2)) := hM_step
          _ = C₂ * (N ^ 2 * kr ^ (-5 : ℝ) * (kr ^ (3 / 2 : ℝ) * N * pr ^ (-1 / 2 : ℝ) +
              kr ^ 3 * N * pr ^ (-2 : ℝ) + N + kr ^ 2)) := by dsimp only [C₂]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC₂pos.le
      nlinarith [show 0 ≤ N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) by positivity]
  have habs := sdz_richLines_absorb hk1 hNpos hC₂pos (by positivity)
    (card_richLines_le_four_mul_sq_div P L hk hrich) hcore
  have hB_le : 2 * C₂ * (N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) +
      N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)) + N ^ (11 / 4 : ℝ) * kr ^ (-15 / 4 : ℝ) ≤
      (2 * C₂ + 1) * R := by
    dsimp only [R]
    nlinarith [show 0 ≤ N * kr ^ (-1 : ℝ) by positivity,
      show 0 ≤ N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) by positivity]
  exact (habs.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end StevensDeZeeuwRichLines

/-! ### 4. Prime-field witness on `ZMod 3` -/

section Witnesses

/-- Concrete nontrivial witness on `ZMod 3` certifying non-vacuity of the hypotheses of
`exists_const_pointLineIncidences_product_le_zmod` (with `C₀ = 1`) and
`exists_const_card_richLines_le_stevensDeZeeuw` (with `k = 2`), with positive incidence and
rich-line counts. -/
theorem witness_zmod3_stevensDeZeeuw :
    let A : Finset (ZMod 3) := {0, 1}
    let B : Finset (ZMod 3) := {0, 1, 2}
    let L : Finset (AffineLine (ZMod 3)) :=
      {.nonVertical 0 0, .nonVertical 0 1, .vertical 0}
    Nat.Prime 3 ∧ A.card ≤ B.card ∧
      (A.card : ℝ) * (L.card : ℝ) ≤ 1 * (3 : ℝ) ^ 2 ∧
      pointLineIncidences (A ×ˢ B) L = 7 ∧
      (∀ ℓ ∈ L, 2 ≤ ((A ×ˢ B) ∩ lineFinset ℓ).card) ∧
      L.card = 3 := by
  intro A B L
  have hA : A.card = 2 := by decide
  have hB : B.card = 3 := by decide
  have hL : L.card = 3 := by decide
  refine ⟨by decide, by omega, ?_, by decide, by decide, hL⟩
  rw [hA, hL]; norm_num

end Witnesses

end FiniteFieldIncidence
