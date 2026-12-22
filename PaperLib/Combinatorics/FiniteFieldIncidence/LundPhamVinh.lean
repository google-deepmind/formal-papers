module

public import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw

import Mathlib.Tactic.Positivity

/-!
# Lund–Pham–Vinh Direction-Sensitive Incidence Bound over Prime Fields

Unconditional (under standard Lean axioms) direction-sensitive point–line incidence bound over `ZMod
p` (Lund–Pham–Vinh,
Theorem 1.5), proved from the symmetric Stevens–de Zeeuw Cartesian product incidence bound
(`FiniteFieldIncidence.exists_const_pointLineIncidences_product_le_zmod_symm`), together with a
concrete prime-field witness on `ZMod 3`.

## Main declarations

- `FiniteFieldIncidence.exists_const_pointLineIncidences_le_lundPhamVinh`
- `FiniteFieldIncidence.witness_zmod3_lundPhamVinh`

## References

* Mark Lewko, *A bilinear approach to the finite field restriction problem, II*,
  arXiv:2606.22882 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

open Finset Real

/-! ### 1. Affine reduction to the x-axis and elementary inequalities -/

section Helpers

variable {F : Type*} [Field F]

private def swapLine [DecidableEq F] : AffineLine F → AffineLine F
  | .vertical x => .nonVertical 0 x
  | .nonVertical m b => if m = 0 then .vertical b else .nonVertical m⁻¹ (-b / m)

private def swapDir [DecidableEq F] : Direction F → Direction F
  | .vertical => .slope 0
  | .slope m => if m = 0 then .vertical else .slope m⁻¹

private lemma swapLine_involutive [DecidableEq F] : Function.Involutive (swapLine (F := F))
  | .vertical _ => by simp [swapLine]
  | .nonVertical m b => by
    by_cases hm : m = 0
    · subst hm; simp [swapLine]
    · simp only [swapLine, hm, inv_ne_zero hm, ↓reduceIte, inv_inv]
      congr 1; field_simp [hm]

private lemma swapDir_involutive [DecidableEq F] : Function.Involutive (swapDir (F := F))
  | .vertical => by simp [swapDir]
  | .slope m => by by_cases hm : m = 0 <;> simp [swapDir, hm]

private lemma mem_swapLine_iff [DecidableEq F] (p : F × F) :
    ∀ ℓ : AffineLine F, (swapLine ℓ).mem (p.2, p.1) ↔ ℓ.mem p
  | .vertical _ => by simp [swapLine]
  | .nonVertical m b => by
    by_cases hm : m = 0
    · subst hm; simp [swapLine]
    · simp only [swapLine, hm, ↓reduceIte, AffineLine.mem_nonVertical]
      exact ⟨fun h ↦ by field_simp [hm] at h; linear_combination -h,
        fun h ↦ by field_simp [hm]; linear_combination -h⟩

private lemma exists_equiv_shear (m₀ b₀ : F) :
    ∃ (f : F × F ≃ F × F) (g : AffineLine F ≃ AffineLine F) (h : Direction F ≃ Direction F),
      g (.nonVertical m₀ b₀) = .nonVertical 0 0 ∧
      (∀ p ℓ, (g ℓ).mem (f p) ↔ ℓ.mem p) ∧ (∀ ℓ, (g ℓ).direction = h ℓ.direction) := by
  let f : F × F ≃ F × F := ⟨fun p ↦ (p.1, p.2 - m₀ * p.1 - b₀),
    fun p ↦ (p.1, p.2 + m₀ * p.1 + b₀), fun _ ↦ Prod.ext rfl (by ring),
    fun _ ↦ Prod.ext rfl (by ring)⟩
  let g : AffineLine F ≃ AffineLine F :=
    ⟨fun | .vertical x => .vertical x | .nonVertical m b => .nonVertical (m - m₀) (b - b₀),
     fun | .vertical x => .vertical x | .nonVertical m b => .nonVertical (m + m₀) (b + b₀),
     fun ℓ ↦ by cases ℓ <;> simp, fun ℓ ↦ by cases ℓ <;> simp⟩
  let h : Direction F ≃ Direction F :=
    ⟨fun | .vertical => .vertical | .slope m => .slope (m - m₀),
     fun | .vertical => .vertical | .slope m => .slope (m + m₀),
     fun θ ↦ by cases θ <;> simp, fun θ ↦ by cases θ <;> simp⟩
  refine ⟨f, g, h, by simp [g], fun ⟨x, y⟩ ℓ ↦ ?_, fun ℓ ↦ by cases ℓ <;> rfl⟩
  cases ℓ with
  | vertical _ => simp [f, g]
  | nonVertical m b =>
    simp only [f, g, Equiv.coe_fn_mk, AffineLine.mem_nonVertical]
    exact ⟨fun hm ↦ by linear_combination hm, fun hm ↦ by linear_combination hm⟩

private lemma exists_equiv_to_xAxis (ℓ₀ : AffineLine F) :
    ∃ (f : F × F ≃ F × F) (g : AffineLine F ≃ AffineLine F) (h : Direction F ≃ Direction F),
      g ℓ₀ = .nonVertical 0 0 ∧
      (∀ p ℓ, (g ℓ).mem (f p) ↔ ℓ.mem p) ∧ (∀ ℓ, (g ℓ).direction = h ℓ.direction) := by
  classical
  cases ℓ₀ with
  | nonVertical m₀ b₀ => exact exists_equiv_shear m₀ b₀
  | vertical x₀ =>
    obtain ⟨f₂, g₂, h₂, hg₂, hmem₂, hdir₂⟩ := exists_equiv_shear (0 : F) x₀
    refine ⟨(Equiv.prodComm F F).trans f₂, swapLine_involutive.toPerm.trans g₂,
      swapDir_involutive.toPerm.trans h₂, by simpa [swapLine] using hg₂,
      fun p ℓ ↦ by simpa [hmem₂, Prod.swap] using mem_swapLine_iff p ℓ, fun ℓ ↦ ?_⟩
    simp only [Equiv.trans_apply, hdir₂, Function.Involutive.coe_toPerm]
    congr 1; cases ℓ with
    | vertical _ => rfl
    | nonVertical m _ => by_cases hm : m = 0 <;> simp [swapLine, swapDir, hm]

private lemma pointLineIncidences_image_equiv [Fintype F] [DecidableEq F]
    (f : F × F ≃ F × F) (g : AffineLine F ≃ AffineLine F)
    (hmem : ∀ p ℓ, (g ℓ).mem (f p) ↔ ℓ.mem p)
    (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences (A.image f) (L.image g) = pointLineIncidences A L := by
  rw [pointLineIncidences_eq_card_filter, pointLineIncidences_eq_card_filter]
  refine (card_bij (fun x _ ↦ (f x.1, g x.2)) (fun ⟨p, ℓ⟩ hx ↦ by
    rcases mem_filter.mp hx with ⟨hp, hm⟩; rcases mem_product.mp hp with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩,
      (hmem p ℓ).mpr hm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (f.injective (Prod.mk.inj h).1) (g.injective (Prod.mk.inj h).2))
    fun ⟨_, _⟩ hx ↦ by
      rcases mem_filter.mp hx with ⟨hp, hm⟩
      obtain ⟨p, hpA, rfl⟩ := mem_image.mp (mem_product.mp hp).1
      obtain ⟨ℓ, hℓL, rfl⟩ := mem_image.mp (mem_product.mp hp).2
      exact ⟨(p, ℓ), mem_filter.mpr ⟨mem_product.mpr ⟨hpA, hℓL⟩, (hmem p ℓ).mp hm⟩, rfl⟩).symm

private lemma rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {a b : ℝ} (c : ℝ) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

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

end Helpers

/-! ### 2. Lund–Pham–Vinh direction-sensitive point–line incidence bound -/

section LundPhamVinh

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_rpow_three_fourths_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ (3 / 4 : ℝ) ≤ (s.card : ℝ) ^ (1 / 4 : ℝ) * (∑ i ∈ s, f i) ^ (3 / 4 : ℝ) := by
  have hS1 : 0 ≤ ∑ i ∈ s, f i ^ (3 / 4 : ℝ) := sum_nonneg fun i hi ↦ rpow_nonneg (hf i hi) _
  have hSf : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hf
  have hsq : ∀ e : ℝ, ∑ i ∈ s, (f i ^ e) ^ 2 = ∑ i ∈ s, f i ^ (2 * e) := fun e ↦
    sum_congr rfl fun i hi ↦ by rw [← rpow_natCast _ 2, ← rpow_mul (hf i hi), mul_comm]; norm_cast
  have hsq2 : ∑ i ∈ s, (f i ^ (1 / 2 : ℝ)) ^ 2 = ∑ i ∈ s, f i := by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hsq (1 / 2)
  have hcs1 : (∑ i ∈ s, f i ^ (3 / 4 : ℝ)) ^ 2 ≤ (∑ i ∈ s, f i ^ (1 / 2 : ℝ)) * ∑ i ∈ s, f i := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i ↦ f i ^ (1 / 4 : ℝ)) (fun i ↦ f i ^ (1 / 2 : ℝ))
    rwa [show ∑ i ∈ s, f i ^ (1 / 4 : ℝ) * f i ^ (1 / 2 : ℝ) = ∑ i ∈ s, f i ^ (3 / 4 : ℝ) from
      sum_congr rfl fun i hi ↦ (eq_or_lt_of_le (hf i hi)).elim
        (fun h0 ↦ by rw [← h0]; norm_num) (fun hp ↦ rpow_mul_rpow_eq hp (3 / 4) (by norm_num)),
      hsq (1 / 4), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, hsq2] at h
  have hcs2 : (∑ i ∈ s, f i ^ (1 / 2 : ℝ)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ^ (1 / 2 : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h; rwa [hsq2] at h
  have hr := rpow_le_rpow (by positivity) (show (∑ i ∈ s, f i ^ (3 / 4 : ℝ)) ^ 4 ≤
    (s.card : ℝ) * (∑ i ∈ s, f i) ^ 3 by
      have := pow_le_pow_left₀ (by positivity) hcs1 2
      have := mul_le_mul_of_nonneg_right hcs2 (sq_nonneg (∑ i ∈ s, f i)); nlinarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [pow_rpow_eq hS1 1 (by norm_num), rpow_one, mul_rpow (Nat.cast_nonneg _) (by positivity),
    pow_rpow_eq hSf (3 / 4) (by norm_num)] at hr

private lemma pointLineIncidences_intersecting_le_product (A : Finset (F × F))
    (L : Finset (AffineLine F)) (ℓ₀ : AffineLine F) :
    ∃ (R A₀ : Finset F) (P_dual : Finset (AffineLine F)),
      R.card ≤ (L.image AffineLine.direction).card ∧ A₀.card ≤ (A ∩ lineFinset ℓ₀).card ∧
      P_dual.card ≤ A.card ∧
      pointLineIncidences A (L.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x) ≤
        pointLineIncidences (R ×ˢ A₀) P_dual := by
  obtain ⟨f, g, h, hT, hmem, hdir⟩ := exists_equiv_to_xAxis ℓ₀
  let L_int := L.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x
  let invSlope : Direction F → F | .vertical => 0 | .slope s => s⁻¹
  let xInt : AffineLine F → F | .vertical x₀ => x₀ | .nonVertical s b => -b / s
  let R := ((L.image g).image AffineLine.direction).image invSlope
  let A₀ := ((A ∩ lineFinset ℓ₀).image f).image Prod.fst
  let dual : F × F → AffineLine F := fun p ↦ AffineLine.nonVertical (-p.2) p.1
  have hL₁_spec : ∀ m ∈ L_int.image g,
      m.direction ≠ Direction.slope 0 ∧ invSlope m.direction ∈ R ∧ xInt m ∈ A₀ := by
    intro m hm; obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hm
    rcases mem_filter.mp hℓ with ⟨hℓL, hne, x, hx, hxm⟩
    have hx0 : (f x).2 = 0 := by
      simpa [hT] using (hmem x ℓ₀).mpr (mem_lineFinset_iff.mp (mem_inter.mp hx).2)
    have hxT := (hmem x ℓ).mpr hxm
    have ha : (f x).1 ∈ A₀ := mem_image_of_mem _ (mem_image_of_mem _ hx)
    have hR : invSlope (g ℓ).direction ∈ R :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hℓL))
    cases hm' : g ℓ with
    | vertical x₀ =>
      rw [hm'] at hxT; simp only [AffineLine.mem_vertical] at hxT
      exact ⟨by simp, hm' ▸ hR, by simpa [xInt, hxT] using ha⟩
    | nonVertical s b =>
      rw [hm'] at hxT; simp only [AffineLine.mem_nonVertical, hx0] at hxT
      have hs0 : s ≠ 0 := fun h0 ↦ by
        simp only [h0, zero_mul, zero_add] at hxT
        exact hne (g.injective (by rw [hm', hT, h0, ← hxT]))
      exact ⟨by simp [hs0], hm' ▸ hR, by
        simpa [xInt, show -b / s = (f x).1 by field_simp [hs0]; linear_combination hxT] using ha⟩
  have hRcard : R.card ≤ (L.image AffineLine.direction).card := by
    refine card_image_le.trans_eq ?_
    rw [image_image, show AffineLine.direction ∘ g = h ∘ AffineLine.direction from funext hdir,
      ← image_image, card_image_of_injective _ h.injective]
  refine ⟨R, A₀, (A.image f).image dual, hRcard,
    card_image_le.trans card_image_le, card_image_le.trans card_image_le, ?_⟩
  rw [← pointLineIncidences_image_equiv f g hmem, pointLineIncidences_eq_card_filter,
    pointLineIncidences_eq_card_filter]
  refine card_le_card_of_injOn (fun z ↦ ((invSlope z.2.direction, xInt z.2), dual z.1))
    (fun ⟨⟨x, y⟩, m⟩ hz ↦ ?_) (fun ⟨⟨_, _⟩, m₁⟩ h₁ ⟨⟨_, _⟩, m₂⟩ h₂ heq ↦ ?_)
  · rcases mem_filter.mp hz with ⟨hp, hmem'⟩; rcases mem_product.mp hp with ⟨hxA, hmL⟩
    obtain ⟨hdir', hR, hA₀⟩ := hL₁_spec m hmL
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hR, hA₀⟩, mem_image_of_mem _ hxA⟩, ?_⟩)
    cases m with
    | vertical x₀ => have hm' : x = x₀ := hmem'; simp [invSlope, xInt, dual, hm']
    | nonVertical s b =>
      have hs0 : s ≠ 0 := fun h0 ↦ hdir' (by simp [h0]); have hm' : y = s * x + b := hmem'
      simp only [invSlope, xInt, dual, AffineLine.direction_nonVertical, AffineLine.mem_nonVertical]
      field_simp [hs0]; linear_combination hm'
  · have hdir₁ := (hL₁_spec m₁ (mem_product.mp (mem_filter.mp h₁).1).2).1
    have hdir₂ := (hL₁_spec m₂ (mem_product.mp (mem_filter.mp h₂).1).2).1
    have hpair := Prod.mk.inj (Prod.mk.inj heq).1
    have hdual := AffineLine.nonVertical.inj (Prod.mk.inj heq).2
    have hm : m₁ = m₂ := by
      cases m₁ with
      | vertical _ => cases m₂ with
        | vertical _ => exact congrArg _ hpair.2
        | nonVertical _ _ =>
          exact absurd (inv_eq_zero.mp hpair.1.symm) fun h0 ↦ hdir₂ (by simp [h0])
      | nonVertical s₁ _ =>
        have hs₁ : s₁ ≠ 0 := fun h0 ↦ hdir₁ (by simp [h0])
        cases m₂ with
        | vertical _ => exact absurd (inv_eq_zero.mp hpair.1) hs₁
        | nonVertical s₂ _ =>
          obtain rfl : s₁ = s₂ := inv_inj.mp hpair.1
          have h := hpair.2; dsimp only [xInt] at h; field_simp [hs₁] at h
          congr 1; linear_combination -h
    exact Prod.ext (Prod.ext hdual.2 (neg_inj.mp hdual.1)) hm

private lemma sum_pointLineIncidences_intersecting_ge (A : Finset (F × F))
    (L : Finset (AffineLine F)) (hIA : 4 * A.card < pointLineIncidences A L) :
    let I := pointLineIncidences A L
    let L' := L.filter fun ℓ ↦ I ≤ 2 * L.card * (A ∩ lineFinset ℓ).card
    (I : ℝ) ^ 3 / (16 * (L.card : ℝ) * (A.card : ℝ)) ≤
      ∑ ℓ₀ ∈ L', (pointLineIncidences A
        (L'.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x) : ℝ) := by
  intro I L'
  have hIpos : 0 < I := by omega
  have hApos : 0 < A.card := Nat.pos_of_ne_zero fun h0 ↦ by simp [I, card_eq_zero.mp h0] at hIpos
  have hLpos : 0 < L.card := Nat.pos_of_ne_zero fun h0 ↦ by simp [I, card_eq_zero.mp h0] at hIpos
  have hI'_ge : I ≤ 2 * pointLineIncidences A L' := by
    let L_bad := L.filter fun ℓ ↦ ¬ I ≤ 2 * L.card * (A ∩ lineFinset ℓ).card
    have hsplit : I = pointLineIncidences A L' + pointLineIncidences A L_bad := by
      simp only [I, L', L_bad, pointLineIncidences_def]
      exact (sum_filter_add_sum_filter_not L _ _).symm
    have hbad : 2 * pointLineIncidences A L_bad ≤ I := by
      by_cases hne : L_bad.Nonempty
      · have hlt : 2 * L.card * pointLineIncidences A L_bad < L_bad.card * I := by
          rw [pointLineIncidences_def, mul_sum]
          exact (sum_lt_sum_of_nonempty hne fun ℓ hℓ ↦
            not_le.mp (mem_filter.mp hℓ).2).trans_eq (by rw [sum_const, smul_eq_mul])
        have hle : L_bad.card * I ≤ L.card * I := Nat.mul_le_mul_right I (card_filter_le _ _)
        exact (Nat.lt_of_mul_lt_mul_left (by linarith :
          L.card * (2 * pointLineIncidences A L_bad) < L.card * I)).le
      · rw [not_nonempty_iff_eq_empty.mp hne, pointLineIncidences_empty_right]; omega
    omega
  let d' : F × F → ℕ := fun x ↦ (L'.filter fun ℓ ↦ ℓ.mem x).card
  let N : AffineLine F → Finset (AffineLine F) := fun ℓ₀ ↦
    L'.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x
  have hcount : ∑ x ∈ A, d' x * (d' x - 1) ≤ ∑ ℓ₀ ∈ L', (N ℓ₀).card := by
    rw [show ∑ x ∈ A, d' x * (d' x - 1) =
        (A.sigma fun x ↦ (L'.filter fun ℓ ↦ ℓ.mem x).offDiag).card by
      rw [card_sigma]; exact sum_congr rfl fun _ _ ↦ by rw [offDiag_card, ← Nat.mul_sub_one],
      ← card_sigma]
    refine card_le_card_of_injOn (fun z ↦ ⟨z.2.1, z.2.2⟩) (fun ⟨x, ⟨ℓ₀, ℓ⟩⟩ hz ↦ by
      simp only [mem_coe, mem_sigma, mem_offDiag, mem_filter, N] at hz ⊢
      rcases hz with ⟨hxA, ⟨hℓ₀L', hxℓ₀⟩, ⟨hℓL', hxℓ⟩, hne⟩
      exact ⟨hℓ₀L', hℓL', hne.symm, x, mem_inter.mpr ⟨hxA, mem_lineFinset_iff.mpr hxℓ₀⟩, hxℓ⟩)
      fun ⟨x, ⟨_, _⟩⟩ h₁ ⟨y, ⟨_, _⟩⟩ h₂ heq ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; rcases heq with ⟨rfl, rfl⟩
        simp only [mem_coe, mem_sigma, mem_offDiag, mem_filter] at h₁ h₂
        obtain rfl : x = y := by_contra fun hne ↦
          h₁.2.2.2 (eq_of_mem_of_mem_of_ne hne h₁.2.1.2 h₂.2.1.2 h₁.2.2.1.2 h₂.2.2.1.2); rfl
  have hcs : (I : ℝ) ^ 2 / (8 * (A.card : ℝ)) ≤ ∑ ℓ₀ ∈ L', ((N ℓ₀).card : ℝ) := by
    have hSd : ∑ x ∈ A, (d' x : ℝ) = (pointLineIncidences A L' : ℝ) := by
      exact_mod_cast (pointLineIncidences_eq_sum_points A L').symm
    have hI'R : (I : ℝ) ≤ 2 * (pointLineIncidences A L' : ℝ) := by exact_mod_cast hI'_ge
    have hIAR : 4 * (A.card : ℝ) < (I : ℝ) := by exact_mod_cast hIA
    exact (show (I : ℝ) ^ 2 / (8 * (A.card : ℝ)) ≤ (∑ x ∈ A, (d' x : ℝ)) ^ 2 / (2 * (A.card : ℝ))
      by rw [div_le_div_iff₀ (by positivity) (by positivity), hSd]
         have := pow_le_pow_left₀ (Nat.cast_nonneg _) hI'R 2; nlinarith).trans
      ((sum_mul_sub_one_ge_sq_div A d' hApos (by linarith)).trans (by exact_mod_cast hcount))
  have hcomb : (I : ℝ) ^ 3 / (8 * (A.card : ℝ)) ≤
      2 * (L.card : ℝ) * ∑ ℓ₀ ∈ L', (pointLineIncidences A (N ℓ₀) : ℝ) :=
    (show (I : ℝ) ^ 3 / (8 * (A.card : ℝ)) = (I : ℝ) * ((I : ℝ) ^ 2 / (8 * (A.card : ℝ))) by
      ring).trans_le <| (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)).trans <| by
        rw [mul_sum, mul_sum]; exact sum_le_sum fun ℓ₀ _ ↦ by
          exact_mod_cast (show I * (N ℓ₀).card ≤ 2 * L.card * pointLineIncidences A (N ℓ₀) by
            rw [pointLineIncidences_def, mul_sum, ← mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun ℓ hℓ ↦ (mem_filter.mp (mem_filter.mp hℓ).1).2)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (L.card : ℝ) * (A.card : ℝ))]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (A.card : ℝ))] at hcomb; nlinarith

private lemma lpv_solve_cubic {I t ℓc m C₁ : ℝ} (hI : 0 < I) (ht : 0 ≤ t) (hℓ : 0 < ℓc)
    (hm : 0 < m) (hC₁ : 0 < C₁)
    (hI3 : I ^ 3 ≤ 16 * C₁ * (t ^ (1 / 2 : ℝ) * ℓc ^ (5 / 4 : ℝ) * m ^ (7 / 4 : ℝ) *
      I ^ (3 / 4 : ℝ) + t * ℓc * m * I + ℓc ^ 2 * m ^ 2)) :
    I ≤ max ((48 * C₁) ^ (4 / 9 : ℝ)) (max ((48 * C₁) ^ (1 / 2 : ℝ)) ((48 * C₁) ^ (1 / 3 : ℝ))) *
      (t ^ (2 / 9 : ℝ) * ℓc ^ (5 / 9 : ℝ) * m ^ (7 / 9 : ℝ) +
        t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) +
        ℓc ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)) := by
  have hK : (0 : ℝ) < 48 * C₁ := by positivity
  set S : ℝ := t ^ (2 / 9 : ℝ) * ℓc ^ (5 / 9 : ℝ) * m ^ (7 / 9 : ℝ) +
    t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) + ℓc ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)
  rcases (by by_contra hall; push Not at hall; nlinarith :
      I ^ 3 ≤ (48 * C₁) * (t ^ (1 / 2 : ℝ) * ℓc ^ (5 / 4 : ℝ) * m ^ (7 / 4 : ℝ) * I ^ (3 / 4 : ℝ)) ∨
      I ^ 3 ≤ (48 * C₁) * (t * ℓc * m * I) ∨ I ^ 3 ≤ (48 * C₁) * (ℓc ^ 2 * m ^ 2)) with
    h1 | h2 | h3
  · have hmul : I ^ (9 / 4 : ℝ) * I ^ (3 / 4 : ℝ) = I ^ 3 := by
      rw [rpow_mul_rpow_eq hI (a := 9 / 4) (b := 3 / 4) ((3 : ℕ) : ℝ) (by norm_num), rpow_natCast]
    have hpow := rpow_le_rpow (by positivity) (le_of_mul_le_mul_right (by linarith)
      (by positivity : 0 < I ^ (3 / 4 : ℝ)) :
      I ^ (9 / 4 : ℝ) ≤ (48 * C₁) * (t ^ (1 / 2 : ℝ) * ℓc ^ (5 / 4 : ℝ) * m ^ (7 / 4 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 4 / 9)
    rw [← rpow_mul hI.le, show (9 / 4 : ℝ) * (4 / 9 : ℝ) = 1 by norm_num, rpow_one,
      mul_rpow (x := 48 * C₁) hK.le (by positivity),
      mul_rpow (x := t ^ (1 / 2 : ℝ) * ℓc ^ (5 / 4 : ℝ)) (by positivity) (by positivity),
      mul_rpow (x := t ^ (1 / 2 : ℝ)) (by positivity) (by positivity), ← rpow_mul ht,
      ← rpow_mul hℓ.le, ← rpow_mul hm.le, show (1 / 2 : ℝ) * (4 / 9 : ℝ) = 2 / 9 by norm_num,
      show (5 / 4 : ℝ) * (4 / 9 : ℝ) = 5 / 9 by norm_num,
      show (7 / 4 : ℝ) * (4 / 9 : ℝ) = 7 / 9 by norm_num] at hpow
    exact hpow.trans (mul_le_mul (le_max_left _ _) (by
      dsimp only [S]; linarith [show 0 ≤ t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) by
        positivity, show 0 ≤ ℓc ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) by positivity])
      (by positivity) (by positivity))
  · have hpow := rpow_le_rpow (by positivity) (le_of_mul_le_mul_right
      (by nlinarith : I ^ 2 * I ≤ (48 * C₁) * (t * ℓc * m) * I) hI) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [pow_rpow_eq hI.le 1 (by norm_num), rpow_one, mul_rpow (x := 48 * C₁) hK.le (by positivity),
      mul_rpow (x := t * ℓc) (by positivity) hm.le, mul_rpow ht hℓ.le] at hpow
    exact hpow.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (by
      dsimp only [S]; linarith [show 0 ≤ t ^ (2 / 9 : ℝ) * ℓc ^ (5 / 9 : ℝ) * m ^ (7 / 9 : ℝ) by
        positivity, show 0 ≤ ℓc ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) by positivity])
      (by positivity) (by positivity))
  · have hpow := rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [pow_rpow_eq hI.le 1 (by norm_num), rpow_one, mul_rpow (x := 48 * C₁) hK.le (by positivity),
      mul_rpow (x := ℓc ^ 2) (by positivity) (by positivity),
      pow_rpow_eq hℓ.le (2 / 3) (by norm_num), pow_rpow_eq hm.le (2 / 3) (by norm_num)] at hpow
    exact hpow.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (by
      dsimp only [S]; linarith [show 0 ≤ t ^ (2 / 9 : ℝ) * ℓc ^ (5 / 9 : ℝ) * m ^ (7 / 9 : ℝ) by
        positivity, show 0 ≤ t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) by positivity])
      (by positivity) (by positivity))

/-- **Lund–Pham–Vinh direction-sensitive incidence bound**: for every `C₀ ≥ 0`, there exists a
constant `C > 0` such that for every prime `p`, point set `A ⊆ (ZMod p)²`, and line set `L` with
`|D(L)| * |A| ≤ C₀ * p²` (where `D(L) = L.image AffineLine.direction` is the set of directions),
`I(A, L) ≤ C * (|D(L)|^(2/9) * |L|^(5/9) * |A|^(7/9) + |D(L)|^(1/2) * |L|^(1/2) * |A|^(1/2) +
  |L|^(2/3) * |A|^(2/3) + |L| + |A|)`. -/
theorem exists_const_pointLineIncidences_le_lundPhamVinh {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p × ZMod p))
        (L : Finset (AffineLine (ZMod p))),
        ((L.image AffineLine.direction).card : ℝ) * (A.card : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (pointLineIncidences A L : ℝ) ≤
            C * (((L.image AffineLine.direction).card : ℝ) ^ (2 / 9 : ℝ) *
                  (L.card : ℝ) ^ (5 / 9 : ℝ) * (A.card : ℝ) ^ (7 / 9 : ℝ) +
                ((L.image AffineLine.direction).card : ℝ) ^ (1 / 2 : ℝ) *
                  (L.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) +
                (L.card : ℝ) ^ (2 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) +
                (L.card : ℝ) + (A.card : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ := exists_const_pointLineIncidences_product_le_zmod_symm hC₀
  refine ⟨max 4 (max ((48 * C₁) ^ (4 / 9 : ℝ))
      (max ((48 * C₁) ^ (1 / 2 : ℝ)) ((48 * C₁) ^ (1 / 3 : ℝ)))),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p _ A L hdirA ↦ ?_⟩
  set I : ℝ := (pointLineIncidences A L : ℝ); set m : ℝ := (A.card : ℝ); set ℓc : ℝ := (L.card : ℝ)
  set t : ℝ := ((L.image AffineLine.direction).card : ℝ)
  set S : ℝ := t ^ (2 / 9 : ℝ) * ℓc ^ (5 / 9 : ℝ) * m ^ (7 / 9 : ℝ) +
    t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) + ℓc ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)
  have hSnn : 0 ≤ S := by positivity
  by_cases hIL : pointLineIncidences A L ≤ 4 * L.card
  · exact (by dsimp only [I, ℓc]; exact_mod_cast hIL : I ≤ 4 * ℓc).trans
      (mul_le_mul (le_max_left _ _) (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
        (by positivity) (by positivity))
  by_cases hIA : pointLineIncidences A L ≤ 4 * A.card
  · exact (by dsimp only [I, m]; exact_mod_cast hIA : I ≤ 4 * m).trans
      (mul_le_mul (le_max_left _ _) (by linarith [Nat.cast_nonneg (α := ℝ) L.card])
        (by positivity) (by positivity))
  push Not at hIL hIA
  have hInat : 0 < pointLineIncidences A L := by omega
  have hIpos : 0 < I := Nat.cast_pos.mpr hInat
  have hLpos : 0 < ℓc := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦ by
    simp [card_eq_zero.mp h0] at hInat
  have hmpos : 0 < m := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦ by
    simp [card_eq_zero.mp h0] at hInat
  let L' := L.filter fun ℓ ↦ pointLineIncidences A L ≤ 2 * L.card * (A ∩ lineFinset ℓ).card
  have hL'sub : L' ⊆ L := filter_subset _ L
  have hterm : ∀ ℓ₀ ∈ L',
      (pointLineIncidences A (L'.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x) : ℝ) ≤
        C₁ * (t ^ (1 / 2 : ℝ) * ((A ∩ lineFinset ℓ₀).card : ℝ) ^ (3 / 4 : ℝ) * m ^ (3 / 4 : ℝ) +
          t * ((A ∩ lineFinset ℓ₀).card : ℝ) + m) := fun ℓ₀ _ ↦ by
    obtain ⟨R, A₀, P_dual, hRc, hA₀c, hPc, hinc⟩ :=
      pointLineIncidences_intersecting_le_product A L' ℓ₀
    have hRcL : (R.card : ℝ) ≤ t := by
      dsimp only [t]; exact_mod_cast hRc.trans (card_le_card (image_subset_image hL'sub))
    have hA₀R : (A₀.card : ℝ) ≤ ((A ∩ lineFinset ℓ₀).card : ℝ) := Nat.cast_le.mpr hA₀c
    have hPcR : (P_dual.card : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hPc
    have hmin : min ((R.card : ℝ) ^ (3 / 4 : ℝ) * (A₀.card : ℝ) ^ (1 / 2 : ℝ))
        ((R.card : ℝ) ^ (1 / 2 : ℝ) * (A₀.card : ℝ) ^ (3 / 4 : ℝ)) ≤
        t ^ (1 / 2 : ℝ) * ((A ∩ lineFinset ℓ₀).card : ℝ) ^ (3 / 4 : ℝ) :=
      (min_le_right _ _).trans <| mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) hRcL (by norm_num))
        (rpow_le_rpow (Nat.cast_nonneg _) hA₀R (by norm_num))
        (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (Nat.cast_nonneg _) _)
    exact ((Nat.cast_le (α := ℝ)).mpr hinc).trans ((hSdZ p R A₀ P_dual
      ((mul_le_mul ((min_le_left _ _).trans hRcL) hPcR (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)).trans hdirA)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul hmin (rpow_le_rpow (Nat.cast_nonneg _) hPcR (by norm_num))
        (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (mul_le_mul hRcL hA₀R (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hPcR) hC₁pos.le))
  have hsum_Aℓ : ∑ ℓ₀ ∈ L', ((A ∩ lineFinset ℓ₀).card : ℝ) ≤ I := by
    dsimp only [I]
    exact_mod_cast (by rw [pointLineIncidences_def]; exact sum_le_sum_of_subset hL'sub :
      ∑ ℓ₀ ∈ L', (A ∩ lineFinset ℓ₀).card ≤ pointLineIncidences A L)
  have hL'c : (L'.card : ℝ) ≤ ℓc := by dsimp only [ℓc]; exact_mod_cast card_le_card hL'sub
  have hupper : ∑ ℓ₀ ∈ L', (pointLineIncidences A
      (L'.filter fun ℓ ↦ ℓ ≠ ℓ₀ ∧ ∃ x ∈ A ∩ lineFinset ℓ₀, ℓ.mem x) : ℝ) ≤
      C₁ * (t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 4 : ℝ) * I ^ (3 / 4 : ℝ) * m ^ (3 / 4 : ℝ) +
        t * I + ℓc * m) := by
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul, ← mul_sum]
    have hsum34 := (sum_rpow_three_fourths_le L' (fun ℓ₀ ↦ ((A ∩ lineFinset ℓ₀).card : ℝ))
      fun _ _ ↦ Nat.cast_nonneg _).trans (mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) hL'c
        (by norm_num)) (rpow_le_rpow (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_Aℓ (by norm_num))
        (rpow_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _) (rpow_nonneg hLpos.le _))
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum34 (by positivity))
        (by positivity)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left hsum_Aℓ (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right hL'c hmpos.le)) hC₁pos.le
  have hI3 : I ^ 3 ≤ 16 * C₁ * (t ^ (1 / 2 : ℝ) * ℓc ^ (5 / 4 : ℝ) * m ^ (7 / 4 : ℝ) *
      I ^ (3 / 4 : ℝ) + t * ℓc * m * I + ℓc ^ 2 * m ^ 2) := by
    have hcomb := (sum_pointLineIncidences_intersecting_ge A L hIA).trans hupper
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * ℓc * m)] at hcomb
    exact hcomb.trans_eq (by
      rw [show C₁ * (t ^ (1 / 2 : ℝ) * ℓc ^ (1 / 4 : ℝ) * I ^ (3 / 4 : ℝ) * m ^ (3 / 4 : ℝ) +
          t * I + ℓc * m) * (16 * ℓc * m) = 16 * C₁ * (t ^ (1 / 2 : ℝ) *
          (ℓc ^ (1 / 4 : ℝ) * ℓc ^ 1) * (m ^ (3 / 4 : ℝ) * m ^ 1) * I ^ (3 / 4 : ℝ) +
          t * ℓc * m * I + ℓc ^ 2 * m ^ 2) by ring,
        rpow_mul_pow_eq hLpos (5 / 4) (by norm_num), rpow_mul_pow_eq hmpos (7 / 4) (by norm_num)])
  exact (lpv_solve_cubic hIpos (Nat.cast_nonneg _) hLpos hmpos hC₁pos hI3).trans
    (mul_le_mul (le_max_right _ _) (by linarith) hSnn (by positivity))

end LundPhamVinh

/-! ### 3. Prime-field witness on `ZMod 3` -/

section Witnesses

/-- Concrete nontrivial witness on `ZMod 3` certifying non-vacuity of the hypotheses of
`exists_const_pointLineIncidences_le_lundPhamVinh` (with `C₀ = 1`), where `|D(L)| = 2 < 3 = |L|`
and `|D(L)| * |A| = 8 ≤ 9 = 3² < 12 = |L| * |A|`. -/
theorem witness_zmod3_lundPhamVinh :
    let A : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (0, 1), (1, 1)}
    let L : Finset (AffineLine (ZMod 3)) :=
      {.nonVertical 0 0, .nonVertical 0 1, .vertical 0}
    Nat.Prime 3 ∧
      (L.image AffineLine.direction).card = 2 ∧
      ((L.image AffineLine.direction).card : ℝ) * (A.card : ℝ) ≤ 1 * (3 : ℝ) ^ 2 ∧
      pointLineIncidences A L = 6 := by
  intro A L
  have hA : A.card = 4 := by decide
  have hD : (L.image AffineLine.direction).card = 2 := by decide
  refine ⟨by decide, hD, ?_, by decide⟩
  rw [hD, hA]; norm_num

end Witnesses

end FiniteFieldIncidence
