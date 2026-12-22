module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.MenonDifferenceSet.ParabolaModFour

import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Case-(B) Parabolic Autocorrelation Obstruction on $(\mathbb{Z}/p\mathbb{Z})^2$

This module completes the two-dimensional Case-(B) parabolic autocorrelation obstruction in
$\mathbb{Z}[\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}]$ for every prime $p \ge 5$
across both congruence branches $p \equiv 1 \pmod{4}$ and $p \equiv 3 \pmod{4}$, building on
the mod-4/mod-8 parity analysis in `PaperLib.Combinatorics.MenonDifferenceSet.ParabolaModFour`.
All proofs use standard Lean axioms.

## Main declarations

- `Finset.not_exists_caseB_parabola_autocorr`: for every prime `p ≥ 5`, no pair of `{0, ±1}`-valued
  functions `A, C` on `(ZMod p) × (ZMod p)` supported on the punctured grid
  `{(x, y) | x ≠ 0 ∧ y ≠ 0} ∪ {(0, 0)}` and on the multiplicity-`1` locus of a `3`-line-free
  parabolic family of `p - 1` affine lines can satisfy
  `(A * A^{(-1)} + C * C^{(-1)})(g) = p^2 δ_{g,0}`.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

open CaseBParabola

/-! ### 4. Branch `p % 4 = 1` on the Normalized Parabola -/

private lemma card_nonSq_one_sub_unit_squares {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp1 : p % 4 = 1) [NeZero p] :
    #(((Finset.univ : Finset (ZMod p)ˣ).filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)).filter
      fun v : (ZMod p)ˣ ↦ ¬ IsSquare (1 - (v : ZMod p))) = (p - 1) / 4 := by
  have : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp5
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hi2 : i ^ 2 = -1 := by linear_combination -hi
  have hi0 : i ≠ 0 := fun h ↦ zero_ne_one (by rw [h] at hi2; linear_combination -hi2)
  let ui : (ZMod p)ˣ := Units.mk0 i hi0
  have hui2 : ui ^ 2 = -1 := Units.ext (by simp [ui, hi2])
  set Q : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)
  set A : Finset (ZMod p)ˣ := Q.filter fun v ↦ ¬ IsSquare (1 - (v : ZMod p))
  set B : Finset (ZMod p)ˣ := Q.filter fun v ↦ v ≠ 1 ∧ IsSquare (1 - (v : ZMod p))
  set S_circ := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
    fun q ↦ (q.1 : ZMod p) ^ 2 + (q.2 : ZMod p) ^ 2 = 1
  have h4B : 4 * #B = #S_circ := by
    have hmaps : ∀ q ∈ S_circ, q.1 ^ 2 ∈ B := fun ⟨y, z⟩ hq ↦ by
      have hyz : (y : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 1 := (mem_filter.mp hq).2
      simp only [B, Q, mem_filter, mem_univ, true_and, Units.val_pow_eq_pow_val]
      refine ⟨⟨_, sq _⟩, fun h1 ↦ z.ne_zero (sq_eq_zero_zmod hp (by
        have := congrArg Units.val h1; simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
        linear_combination hyz - this)), ⟨(z : ZMod p), by linear_combination -hyz⟩⟩
    have hfib : ∀ v ∈ B, #(S_circ.filter fun q ↦ q.1 ^ 2 = v) = 4 := fun v hv ↦ by
      rcases mem_filter.mp hv with ⟨hvQ, hv1, ⟨z₀, hz₀⟩⟩
      rcases (mem_filter.mp hvQ).2 with ⟨y₀, hy₀⟩
      let uy : (ZMod p)ˣ := Units.mk0 y₀ fun h0 ↦ v.ne_zero (by rw [hy₀, h0, mul_zero])
      let uz : (ZMod p)ˣ := Units.mk0 z₀ fun h0 ↦ hv1 (Units.ext (by
        rw [h0, mul_zero] at hz₀; exact (sub_eq_zero.mp hz₀).symm))
      have huy : uy ^ 2 = v := Units.ext (by simp [uy, sq, hy₀])
      have hprod_eq : S_circ.filter (fun q ↦ q.1 ^ 2 = v) =
          ({uy, -uy} : Finset _) ×ˢ {uz, -uz} := by
        ext ⟨y, z⟩
        simp only [S_circ, mem_filter, mem_univ, true_and, mem_product, mem_insert, mem_singleton]
        refine ⟨fun ⟨hyz, hy2⟩ ↦ ⟨(sq_eq_sq_units_iff hp y uy).mp (hy2.trans huy.symm),
          (sq_eq_sq_units_iff hp z uz).mp (Units.ext (by
            have h1 := congrArg Units.val hy2; simp only [Units.val_pow_eq_pow_val] at h1
            simp only [Units.val_pow_eq_pow_val, uz, Units.val_mk0]
            linear_combination hyz - h1 + hz₀))⟩, ?_⟩
        rintro ⟨rfl | rfl, rfl | rfl⟩ <;>
          exact ⟨by simp [uy, uz]; linear_combination -hy₀ - hz₀, by simp [huy]⟩
      rw [hprod_eq, card_product, card_pair (unit_ne_neg hp hp5 uy),
        card_pair (unit_ne_neg hp hp5 uz)]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (ZMod p)ˣ × (ZMod p)ˣ ↦ q.1 ^ 2) hmaps,
      sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  set R := (Finset.univ : Finset (ZMod p)ˣ).filter fun u : (ZMod p)ˣ ↦ u ^ 2 ≠ 1 ∧ u ^ 2 ≠ -1
  have hcardR : #R = p - 5 := by
    have hbad : (Finset.univ : Finset (ZMod p)ˣ).filter
        (fun u : (ZMod p)ˣ ↦ ¬ (u ^ 2 ≠ 1 ∧ u ^ 2 ≠ -1)) = {1, -1, ui, -ui} := by
      ext u; simp only [mem_filter, mem_univ, true_and, not_and_or, not_ne_iff,
        mem_insert, mem_singleton]
      rw [show u ^ 2 = 1 ↔ u ^ 2 = 1 ^ 2 by simp, sq_eq_sq_units_iff hp u 1,
        show u ^ 2 = -1 ↔ u ^ 2 = ui ^ 2 by rw [hui2], sq_eq_sq_units_iff hp u ui]; tauto
    have h1ui : (1 : (ZMod p)ˣ) ≠ ui := fun h ↦ unit_ne_neg hp hp5 1 (by
      have := congrArg (· ^ 2) h; simp only [one_pow, hui2] at this; exact this)
    have h1nui : (1 : (ZMod p)ˣ) ≠ -ui := fun h ↦ unit_ne_neg hp hp5 1 (by
      have := congrArg (· ^ 2) h; simp only [one_pow, neg_sq, hui2] at this; exact this)
    have hn1ui : (-1 : (ZMod p)ˣ) ≠ ui := fun h ↦ h1nui (by rw [← neg_neg (1 : (ZMod p)ˣ), h])
    have hn1nui : (-1 : (ZMod p)ˣ) ≠ -ui := fun h ↦ h1ui (neg_inj.mp h)
    have h4 : #({1, -1, ui, -ui} : Finset (ZMod p)ˣ) = 4 := by
      rw [card_insert_of_notMem (by simp [unit_ne_neg hp hp5 1, h1ui, h1nui]),
        card_insert_of_notMem (by simp [hn1ui, hn1nui]), card_pair (unit_ne_neg hp hp5 ui)]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)ˣ))
      (p := fun u : (ZMod p)ˣ ↦ u ^ 2 ≠ 1 ∧ u ^ 2 ≠ -1)
    rw [hbad, h4, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp] at htot
    change #R + 4 = p - 1 at htot; omega
  have hS_eq_R : #S_circ = #R := by
    have hinv : ∀ q ∈ S_circ, ((q.1 : ZMod p) + i * (q.2 : ZMod p)) *
        ((q.1 : ZMod p) - i * (q.2 : ZMod p)) = 1 := fun ⟨y, z⟩ hq ↦ by
      have hyz : (y : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 1 := (mem_filter.mp hq).2
      linear_combination hyz - (z : ZMod p) ^ 2 * hi2
    refine Finset.card_bij (fun q hq ↦ Units.mk0 ((q.1 : ZMod p) + i * (q.2 : ZMod p))
        fun h0 ↦ zero_ne_one (by have := hinv q hq; rwa [h0, zero_mul] at this)) ?_ ?_ ?_
    · intro ⟨y, z⟩ hq
      have hyz : (y : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 1 := (mem_filter.mp hq).2
      refine mem_filter.mpr ⟨mem_univ _, fun h1 ↦ z.ne_zero ?_, fun hn1 ↦ y.ne_zero ?_⟩
      · have hv := congrArg Units.val h1; simp only [Units.val_pow_eq_pow_val, Units.val_mk0,
          Units.val_one] at hv
        have hz2 : (z : ZMod p) ^ 2 = 0 := by
          have : 2 * i * (y : ZMod p) * (z : ZMod p) = 2 * (z : ZMod p) ^ 2 := by
            linear_combination hv - hyz - (z : ZMod p) ^ 2 * hi2
          have hsq : (2 * (z : ZMod p) ^ 2) ^ 2 = (2 * i * (y : ZMod p) * (z : ZMod p)) ^ 2 := by
            rw [this]
          exact (mul_eq_zero.mp (show 4 * (z : ZMod p) ^ 2 = 0 by
            linear_combination hsq + 4 * (y : ZMod p) ^ 2 * (z : ZMod p) ^ 2 * hi2 -
              4 * (z : ZMod p) ^ 2 * hyz)).resolve_left (four_ne_zero_zmod hp hp5)
        exact sq_eq_zero_zmod hp hz2
      · have hv := congrArg Units.val hn1; simp only [Units.val_pow_eq_pow_val, Units.val_mk0,
          Units.val_neg, Units.val_one] at hv
        have hy2 : (y : ZMod p) ^ 2 = 0 := by
          have : 2 * i * (y : ZMod p) * (z : ZMod p) = -2 * (y : ZMod p) ^ 2 := by
            linear_combination hv + hyz - (z : ZMod p) ^ 2 * hi2
          have hsq : (-2 * (y : ZMod p) ^ 2) ^ 2 = (2 * i * (y : ZMod p) * (z : ZMod p)) ^ 2 := by
            rw [this]
          exact (mul_eq_zero.mp (show 4 * (y : ZMod p) ^ 2 = 0 by
            linear_combination hsq + 4 * (y : ZMod p) ^ 2 * (z : ZMod p) ^ 2 * hi2 -
              4 * (y : ZMod p) ^ 2 * hyz)).resolve_left (four_ne_zero_zmod hp hp5)
        exact sq_eq_zero_zmod hp hy2
    · intro ⟨y₁, z₁⟩ hq1 ⟨y₂, z₂⟩ hq2 heq
      have hsum : (y₁ : ZMod p) + i * (z₁ : ZMod p) = (y₂ : ZMod p) + i * (z₂ : ZMod p) :=
        congrArg Units.val heq
      have hdif : (y₁ : ZMod p) - i * (z₁ : ZMod p) = (y₂ : ZMod p) - i * (z₂ : ZMod p) := by
        have hne : (y₁ : ZMod p) + i * (z₁ : ZMod p) ≠ 0 := fun h0 ↦
          zero_ne_one (by have := hinv (y₁, z₁) hq1; rwa [h0, zero_mul] at this)
        exact mul_left_cancel₀ hne ((hinv (y₁, z₁) hq1).trans (by rw [hsum]; exact (hinv (y₂,
          z₂) hq2).symm))
      exact Prod.ext
        (Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * ((y₁ : ZMod p) - (y₂ : ZMod p)) = 0 by
          linear_combination hsum + hdif)).resolve_left h2)))
        (Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp
          (show 2 * i * ((z₁ : ZMod p) - (z₂ : ZMod p)) = 0 by
            linear_combination hsum - hdif)).resolve_left (mul_ne_zero h2 hi0))))
    · intro u hu; rcases (mem_filter.mp hu).2 with ⟨hu1, hun1⟩
      have hup : (u : ZMod p) + (u : ZMod p)⁻¹ ≠ 0 := fun h0 ↦ hun1 (Units.ext (by
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        linear_combination (u : ZMod p) * h0 - mul_inv_cancel₀ u.ne_zero))
      have hum : (u : ZMod p) - (u : ZMod p)⁻¹ ≠ 0 := fun h0 ↦ hu1 (Units.ext (by
        simp only [Units.val_pow_eq_pow_val, Units.val_one]
        linear_combination (u : ZMod p) * h0 + mul_inv_cancel₀ u.ne_zero))
      let y : (ZMod p)ˣ := Units.mk0 (((u : ZMod p) + (u : ZMod p)⁻¹) * 2⁻¹)
        (mul_ne_zero hup (inv_ne_zero h2))
      let z : (ZMod p)ˣ := Units.mk0 (((u : ZMod p) - (u : ZMod p)⁻¹) * (2 * i)⁻¹)
        (mul_ne_zero hum (inv_ne_zero (mul_ne_zero h2 hi0)))
      refine ⟨(y, z), mem_filter.mpr ⟨mem_univ _, ?_⟩, Units.ext ?_⟩
      · simp only [y, z, Units.val_mk0]
        field_simp [h2, hi0, u.ne_zero]
        linear_combination ((u : ZMod p) ^ 2 + 1) ^ 2 * hi2 - 4 * (u : ZMod p) ^ 2 * hi2
      · simp only [y, z, Units.val_mk0]; field_simp [h2, hi0, u.ne_zero]; ring
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ hvA hvB ↦
    (mem_filter.mp hvA).2 (mem_filter.mp hvB).2.2
  have hunion : A ∪ B = Q.erase 1 := by
    ext v; simp only [A, B, mem_union, mem_filter, mem_erase]
    refine ⟨?_, fun ⟨hv1, hvQ⟩ ↦ by
      by_cases hs : IsSquare (1 - (v : ZMod p)); · exact Or.inr ⟨hvQ, hv1, hs⟩
      · exact Or.inl ⟨hvQ, hs⟩⟩
    rintro (⟨hvQ, hns⟩ | ⟨hvQ, hv1, _⟩)
    · exact ⟨fun h1 ↦ hns (by rw [h1]; exact ⟨0, by simp⟩), hvQ⟩
    · exact ⟨hv1, hvQ⟩
  have hcard_ab := card_union_of_disjoint hdisj
  rw [hunion, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ⟨1, by simp⟩⟩),
    card_unit_squares hp hp5] at hcard_ab; omega

private lemma branch_mod4_eq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp1 : p % 4 = 1)
    [NeZero p] (u2 : (ZMod p)ˣ) (C₂ : ZMod p × ZMod p → ℤ) (s : (ZMod p)ˣ → ℤ)
    (hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1)
    (hC₂_parab : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), (u : ZMod p) ^ 2) = s u)
    (hC₂_axis : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = -s (u2 * u))
    (hC₂_off : ∀ pt : ZMod p × ZMod p, ¬ (pt.1 ≠ 0 ∧ (pt.2 = pt.1 ^ 2 ∨ pt.2 = 0)) → C₂ pt = 0)
    (hauto_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂))) % 4 = 1) :
    ∀ X : ZMod p, ∑ Y : ZMod p, C₂ (X, Y) = 0 := by
  have : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp5
  have hsq_neg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs_eq : ∀ x y : (ZMod p)ˣ,
      ¬ IsSquare ((x : ZMod p) ^ 2 - (y : ZMod p) ^ 2) → s x = s y := fun x y hns ↦ by
    set g₁ : ZMod p := (x : ZMod p) - (y : ZMod p)
    set g₂ : ZMod p := (x : ZMod p) ^ 2 - (y : ZMod p) ^ 2
    have hg₂ : g₂ ≠ 0 := fun h0 ↦ hns (by rw [h0]; exact ⟨0, by ring⟩)
    have hg₁ : g₁ ≠ 0 := fun h0 ↦ hg₂ (by simp [g₂, sub_eq_zero.mp h0])
    have hns_neg : ¬ IsSquare (-g₂) := fun ⟨r, hr⟩ ↦ by
      rcases hsq_neg1 with ⟨i, hi⟩; exact hns ⟨i * r, by linear_combination -g₂ * hi + i * i * hr⟩
    have honly : ∀ pt : ZMod p × ZMod p,
        pt ≠ ((x : ZMod p), (x : ZMod p) ^ 2) → C₂ pt * C₂ (pt - (g₁, g₂)) = 0 :=
      fun ⟨X, Y⟩ hpt ↦ by
        by_contra hne
        have h1 : X ≠ 0 ∧ (Y = X ^ 2 ∨ Y = 0) := by
          by_contra h; exact hne (by rw [hC₂_off (X, Y) h, zero_mul])
        have h2' : X - g₁ ≠ 0 ∧ (Y - g₂ = (X - g₁) ^ 2 ∨ Y - g₂ = 0) := by
          by_contra h; exact hne (by rw [hC₂_off ((X, Y) - (g₁, g₂)) h, mul_zero])
        rcases h1.2 with rfl | rfl <;> rcases h2'.2 with hY | hY
        · have hXx : X = (x : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp
            (show 2 * g₁ * (X - (x : ZMod p)) = 0 by linear_combination hY)).resolve_left
            (mul_ne_zero h2 hg₁))
          exact hpt (Prod.ext hXx (by rw [hXx]))
        · exact hns ⟨X, by linear_combination -hY⟩
        · exact hns_neg ⟨X - g₁, by linear_combination hY⟩
        · exact hg₂ (by linear_combination -hY)
    have hsum : ∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂)) = s x * s y := by
      rw [← add_sum_erase _ _ (mem_univ ((x : ZMod p), (x : ZMod p) ^ 2)),
        sum_eq_zero fun pt hpt ↦ honly pt (mem_erase.mp hpt).1, add_zero,
        show ((x : ZMod p), (x : ZMod p) ^ 2) - (g₁, g₂) = ((y : ZMod p), (y : ZMod p) ^ 2) by
          ext <;> simp [g₁, g₂], hC₂_parab x, hC₂_parab y]
    have hmod := hauto_off g₁ g₂ hg₁ hg₂; rw [hsum] at hmod
    rcases hs_pm x with hx | hx <;> rcases hs_pm y with hy | hy <;>
      rw [hx, hy] at hmod ⊢ <;> omega
  set Q : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)
  have hcardQ : #Q = (p - 1) / 2 := card_unit_squares hp hp5
  let NQ : (ZMod p)ˣ → Finset (ZMod p)ˣ := fun u ↦
    Q.filter fun w ↦ ¬ IsSquare ((u : ZMod p) - (w : ZMod p))
  have hcardNQ : ∀ u ∈ Q, #(NQ u) = (p - 1) / 4 := fun u hu ↦ by
    rw [← card_nonSq_one_sub_unit_squares hp hp5 hp1]
    rcases (mem_filter.mp hu).2 with ⟨a, ha⟩
    refine Finset.card_bij (fun w _ ↦ w * u⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro w hw; rcases mem_filter.mp hw with ⟨hwQ, hns⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp w u⁻¹]
        exact ⟨fun _ ↦ ⟨a⁻¹, by rw [Units.val_inv_eq_inv_val, ha, mul_inv]⟩,
          fun _ ↦ (mem_filter.mp hwQ).2⟩⟩, fun ⟨b, hb⟩ ↦ hns ⟨a * b, by
        rw [Units.val_mul, Units.val_inv_eq_inv_val] at hb
        field_simp [u.ne_zero] at hb; linear_combination hb + b ^ 2 * ha⟩⟩
    · intro v hv; rcases mem_filter.mp hv with ⟨hvQ, hns⟩
      refine ⟨v * u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp v u]
        exact ⟨fun _ ↦ ⟨a, ha⟩, fun _ ↦ (mem_filter.mp hvQ).2⟩⟩, fun ⟨b, hb⟩ ↦ hns ⟨a⁻¹ * b, by
        rw [Units.val_mul] at hb
        have ha0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [ha, h0, mul_zero])
        field_simp [ha0]; linear_combination hb - (1 - (v : ZMod p)) * ha⟩⟩,
        mul_inv_cancel_right v u⟩
  have hs_const : ∀ x y : (ZMod p)ˣ, s x = s y := fun x y ↦ by
    have hxQ : x ^ 2 ∈ Q := mem_filter.mpr ⟨mem_univ _, ⟨(x : ZMod p), by simp [sq]⟩⟩
    have hyQ : y ^ 2 ∈ Q := mem_filter.mpr ⟨mem_univ _, ⟨(y : ZMod p), by simp [sq]⟩⟩
    have hstep : ∀ u v : (ZMod p)ˣ, u ^ 2 ∈ NQ (v ^ 2) → s v = s u := fun u v hu ↦
      hs_eq v u (by simpa [NQ, Units.val_pow_eq_pow_val] using (mem_filter.mp hu).2)
    have hfrom_common : ∀ w, w ∈ NQ (x ^ 2) → w ∈ NQ (y ^ 2) → s x = s y := fun w hwx hwy ↦ by
      rcases (mem_filter.mp (mem_filter.mp hwx).1).2 with ⟨z, hz⟩
      let uz : (ZMod p)ˣ := Units.mk0 z fun h0 ↦ w.ne_zero (by rw [hz, h0, mul_zero])
      have huz : uz ^ 2 = w := Units.ext (by simp [uz, sq, hz])
      exact (hstep uz x (huz.symm ▸ hwx)).trans (hstep uz y (huz.symm ▸ hwy)).symm
    by_cases hxy : x ^ 2 = y ^ 2
    · obtain ⟨w, hw⟩ := card_pos.mp (by rw [hcardNQ _ hxQ]; omega)
      exact hfrom_common w hw (hxy ▸ hw)
    · by_cases hadj : y ^ 2 ∈ NQ (x ^ 2)
      · exact hstep y x hadj
      · have hsub : NQ (x ^ 2) ∪ NQ (y ^ 2) ⊆ (Q.erase (x ^ 2)).erase (y ^ 2) := by
          intro w hw; simp only [mem_union] at hw
          have hwQ : w ∈ Q := by rcases hw with h | h <;> exact (mem_filter.mp h).1
          have hwx : w ≠ x ^ 2 := by
            rintro rfl; rcases hw with h | h
            · exact (mem_filter.mp h).2 ⟨0, by simp⟩
            · have hsq : IsSquare (((x ^ 2 : (ZMod p)ˣ) : ZMod p) -
                  ((y ^ 2 : (ZMod p)ˣ) : ZMod p)) := by
                by_contra hns'; exact hadj (mem_filter.mpr ⟨hyQ, hns'⟩)
              rcases hsq_neg1 with ⟨i, hi⟩; rcases hsq with ⟨r, hr⟩
              exact (mem_filter.mp h).2 ⟨i * r, by linear_combination r * r * hi - hr⟩
          have hwy : w ≠ y ^ 2 := by
            rintro rfl; rcases hw with h | h; · exact hadj h
            · exact (mem_filter.mp h).2 ⟨0, by simp⟩
          exact mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hwQ⟩⟩
        have hle : #(NQ (x ^ 2) ∪ NQ (y ^ 2)) ≤ #Q - 2 := by
          have h1 := card_le_card hsub
          rwa [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, hyQ⟩), card_erase_of_mem hxQ] at h1
        have hinter_pos : 0 < #(NQ (x ^ 2) ∩ NQ (y ^ 2)) := by
          have hiu := card_inter_add_card_union (NQ (x ^ 2)) (NQ (y ^ 2))
          rw [hcardNQ _ hxQ, hcardNQ _ hyQ] at hiu; rw [hcardQ] at hle; omega
        obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
        exact hfrom_common w (mem_inter.mp hw).1 (mem_inter.mp hw).2
  intro X
  by_cases hX : X = 0
  · subst hX; exact sum_eq_zero fun Y _ ↦ hC₂_off (0, Y) (by simp)
  · let u : (ZMod p)ˣ := Units.mk0 X hX
    rw [← sum_subset (subset_univ ({X ^ 2, 0} : Finset (ZMod p))) fun Y _ hY ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hY
        exact hC₂_off (X, Y) (by simp [hY.1, hY.2]),
      sum_pair (pow_ne_zero 2 hX)]
    change C₂ ((u : ZMod p), (u : ZMod p) ^ 2) + C₂ ((u : ZMod p), 0) = 0
    rw [hC₂_parab u, hC₂_axis u, hs_const (u2 * u) u]; ring

/-! ### 5. Branch `p % 4 = 3` on the Normalized Parabola -/

private lemma zmod7_units_decomp (u2 : (ZMod 7)ˣ) (hu2 : (u2 : ZMod 7) = 2) :
    ((Finset.univ : Finset (ZMod 7)ˣ).filter fun u : (ZMod 7)ˣ ↦ IsSquare (u : ZMod 7)) =
      {1, u2, u2 * u2} ∧
    ((Finset.univ : Finset (ZMod 7)ˣ).filter fun u : (ZMod 7)ˣ ↦ ¬ IsSquare (u : ZMod 7)) =
      {-1, -u2, -(u2 * u2)} ∧
    ((2 : ZMod 7) ≠ 0 ∧ (2 : ZMod 7) ≠ 1 ∧ (2 : ZMod 7) ≠ -1 ∧
      ¬ IsSquare ((2 : ZMod 7) ^ 2 + 1)) := by
  have hu2_eq : u2 = ⟨(2 : ZMod 7), (4 : ZMod 7), by decide, by decide⟩ := Units.ext hu2
  subst hu2_eq
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma branch3_theta_and_s4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    [NeZero p] (u2 : (ZMod p)ˣ) (hu2 : (u2 : ZMod p) = 2)
    (C₂ : ZMod p × ZMod p → ℤ) (s : (ZMod p)ˣ → ℤ)
    (hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1)
    (hC₂_parab : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), (u : ZMod p) ^ 2) = s u)
    (hC₂_axis : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = s (u2 * u))
    (hC₂_off : ∀ pt : ZMod p × ZMod p, ¬ (pt.1 ≠ 0 ∧ (pt.2 = pt.1 ^ 2 ∨ pt.2 = 0)) → C₂ pt = 0)
    (hauto_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂))) % 4 = 1)
    (hauto_y : ∀ g₂ : ZMod p, g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (0, g₂))) % 4 = 2) :
    (∀ t : (ZMod p)ˣ, s (u2 * t) * s (-(u2 * t)) = s t * s (-t)) ∧
    (∀ u : (ZMod p)ˣ, s (u2 * u2 * u) = s u) := by
  have : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp5
  constructor
  · intro t
    have hgt : (t : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 t.ne_zero
    have hne_pt : ((t : ZMod p), (t : ZMod p) ^ 2) ≠ ((-(t : ZMod p)), (t : ZMod p) ^ 2) :=
      fun h ↦ unit_ne_neg hp hp5 t (Units.ext (congrArg Prod.fst h))
    have honly : ∀ pt : ZMod p × ZMod p,
        pt ∉ ({((t : ZMod p), (t : ZMod p) ^ 2), (-(t : ZMod p), (t : ZMod p) ^ 2)} : Finset _) →
        C₂ pt * C₂ (pt - (0, (t : ZMod p) ^ 2)) = 0 := fun ⟨X, Y⟩ hpt ↦ by
      by_contra hne
      have h1 : X ≠ 0 ∧ (Y = X ^ 2 ∨ Y = 0) := by
        by_contra h; exact hne (by rw [hC₂_off (X, Y) h, zero_mul])
      have h2' : X - 0 ≠ 0 ∧ (Y - (t : ZMod p) ^ 2 = (X - 0) ^ 2 ∨ Y - (t : ZMod p) ^ 2 = 0) := by
        by_contra h; exact hne (by rw [hC₂_off ((X, Y) - (0, (t : ZMod p) ^ 2)) h, mul_zero])
      rcases h1.2 with rfl | rfl <;> rcases h2'.2 with hY | hY
      · exact hgt (by linear_combination -hY)
      · rcases mul_eq_zero.mp (show (X - (t : ZMod p)) * (X + (t : ZMod p)) = 0 by
          linear_combination hY) with h | h
        · exact hpt (by simp [sub_eq_zero.mp h])
        · exact hpt (by simp [eq_neg_of_add_eq_zero_left h])
      · exact sq_add_sq_ne_zero_of_mod4_eq_three hp hp3 (b := X) t.ne_zero
          (by linear_combination -hY)
      · exact hgt (by linear_combination -hY)
    have hsum : ∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (0, (t : ZMod p) ^ 2)) =
        s t * s (u2 * t) + s (-t) * s (u2 * (-t)) := by
      rw [← sum_subset (subset_univ _) (fun pt _ hpt ↦ honly pt hpt), sum_pair hne_pt,
        show ((t : ZMod p), (t : ZMod p) ^ 2) - (0, (t : ZMod p) ^ 2) = ((t : ZMod p), 0) by
          ext <;> simp,
        show (-(t : ZMod p), (t : ZMod p) ^ 2) - (0, (t : ZMod p) ^ 2) =
          (((-t : (ZMod p)ˣ) : ZMod p), 0) by ext <;> simp,
        show (-(t : ZMod p), (t : ZMod p) ^ 2) = (((-t : (ZMod p)ˣ) : ZMod p),
          ((-t : (ZMod p)ˣ) : ZMod p) ^ 2) by ext <;> simp,
        hC₂_parab t, hC₂_axis t, hC₂_parab (-t), hC₂_axis (-t)]
    have hmod := hauto_y ((t : ZMod p) ^ 2) hgt
    rw [hsum, show u2 * (-t) = -(u2 * t) by simp] at hmod
    rcases hs_pm t with h1 | h1 <;> rcases hs_pm (-t) with h2' | h2' <;>
      rcases hs_pm (u2 * t) with h3 | h3 <;> rcases hs_pm (-(u2 * t)) with h4 | h4 <;>
      rw [h1, h2', h3, h4] at hmod ⊢ <;> omega
  · intro u
    set g₁ : ZMod p := -(u : ZMod p)
    have hg₁ : g₁ ≠ 0 := neg_ne_zero.mpr u.ne_zero
    have hg₂ : g₁ ^ 2 ≠ 0 := pow_ne_zero 2 hg₁
    have honly : ∀ pt : ZMod p × ZMod p, pt ≠ ((u : ZMod p), (u : ZMod p) ^ 2) →
        C₂ pt * C₂ (pt - (g₁, g₁ ^ 2)) = 0 := fun ⟨X, Y⟩ hpt ↦ by
      by_contra hne
      have h1 : X ≠ 0 ∧ (Y = X ^ 2 ∨ Y = 0) := by
        by_contra h; exact hne (by rw [hC₂_off (X, Y) h, zero_mul])
      have h2' : X - g₁ ≠ 0 ∧ (Y - g₁ ^ 2 = (X - g₁) ^ 2 ∨ Y - g₁ ^ 2 = 0) := by
        by_contra h; exact hne (by rw [hC₂_off ((X, Y) - (g₁, g₁ ^ 2)) h, mul_zero])
      rcases h1.2 with rfl | rfl <;> rcases h2'.2 with hY | hY
      · exact h2'.1 ((mul_eq_zero.mp (show 2 * g₁ * (X - g₁) = 0 by
          linear_combination hY)).resolve_left (mul_ne_zero h2 hg₁))
      · rcases mul_eq_zero.mp (show (X - g₁) * (X + g₁) = 0 by linear_combination hY) with h | h
        · exact h2'.1 h
        · have hXu : X = (u : ZMod p) := by linear_combination h
          exact hpt (Prod.ext hXu (by rw [hXu]))
      · exact sq_add_sq_ne_zero_of_mod4_eq_three hp hp3 (b := X - g₁) hg₁
          (by linear_combination -hY)
      · exact hg₂ (by linear_combination -hY)
    have hsum : ∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₁ ^ 2)) =
        s u * s (u2 * u2 * u) := by
      rw [← add_sum_erase _ _ (mem_univ ((u : ZMod p), (u : ZMod p) ^ 2)),
        sum_eq_zero fun pt hpt ↦ honly pt (mem_erase.mp hpt).1, add_zero,
        show ((u : ZMod p), (u : ZMod p) ^ 2) - (g₁, g₁ ^ 2) =
          (((u2 * u : (ZMod p)ˣ) : ZMod p), 0) by
          exact Prod.ext (by simp only [Prod.fst_sub, g₁, Units.val_mul, hu2]; ring)
            (by simp only [Prod.snd_sub, g₁]; ring),
        hC₂_parab u, hC₂_axis (u2 * u), mul_assoc]
    have hmod := hauto_off g₁ (g₁ ^ 2) hg₁ hg₂; rw [hsum] at hmod
    rcases hs_pm u with h1 | h1 <;> rcases hs_pm (u2 * u2 * u) with h2' | h2' <;>
      rw [h1, h2'] at hmod ⊢ <;> omega

private lemma branch3_six_prod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    [NeZero p] (u2 : (ZMod p)ˣ) (hu2 : (u2 : ZMod p) = 2)
    (C₂ : ZMod p × ZMod p → ℤ) (s : (ZMod p)ˣ → ℤ)
    (hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1)
    (hC₂_parab : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), (u : ZMod p) ^ 2) = s u)
    (hC₂_axis : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = s (u2 * u))
    (hC₂_off : ∀ pt : ZMod p × ZMod p, ¬ (pt.1 ≠ 0 ∧ (pt.2 = pt.1 ^ 2 ∨ pt.2 = 0)) → C₂ pt = 0)
    (hauto_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂))) % 4 = 1)
    (hθ2 : ∀ t : (ZMod p)ˣ, s (u2 * t) * s (-(u2 * t)) = s t * s (-t))
    (hs4 : ∀ u : (ZMod p)ˣ, s (u2 * u2 * u) = s u)
    (u ur ur2p ur2m urm urp : (ZMod p)ˣ) (r : ZMod p) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hur : (ur : ZMod p) = r) (hur2p : (ur2p : ZMod p) = r ^ 2 + 1)
    (hur2m : (ur2m : ZMod p) = r ^ 2 - 1) (hurm : (urm : ZMod p) = r - 1)
    (hurp : (urp : ZMod p) = r + 1) :
    s (u * ur2p) * s (u * ur2m) * (s (u * ur) * s (-(u * ur))) *
      s (u * urm) * s (-(u * urp)) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_zmod hp5; have h4 := four_ne_zero_zmod hp hp5
  let g : (ZMod p)ˣ := u2⁻¹ * u; let t : (ZMod p)ˣ := g * ur
  let x₁ : (ZMod p)ˣ := u * ur2p * (u2 * u2)⁻¹; let x₂ : (ZMod p)ˣ := u * ur2m * (u2 * u2)⁻¹
  let p₁ : ZMod p × ZMod p := ((x₁ : ZMod p), (x₁ : ZMod p) ^ 2)
  let p₂ : ZMod p × ZMod p := ((t : ZMod p), (t : ZMod p) ^ 2)
  let p₃ : ZMod p × ZMod p := ((-(t : ZMod p)), (t : ZMod p) ^ 2)
  have h22 : (2 : ZMod p) * 2 = 4 := by ring
  have hx1_val : (x₁ : ZMod p) = (u : ZMod p) * (r ^ 2 + 1) * 4⁻¹ := by
    simp only [x₁, Units.val_mul, Units.val_inv_eq_inv_val, hur2p, hu2, h22]
  have hx2_val : (x₂ : ZMod p) = (u : ZMod p) * (r ^ 2 - 1) * 4⁻¹ := by
    simp only [x₂, Units.val_mul, Units.val_inv_eq_inv_val, hur2m, hu2, h22]
  have hg_val : (g : ZMod p) = 2⁻¹ * (u : ZMod p) := by
    simp only [g, Units.val_mul, Units.val_inv_eq_inv_val, hu2]
  have ht_val : (t : ZMod p) = 2⁻¹ * (u : ZMod p) * r := by
    simp only [t, Units.val_mul, hg_val, hur]
  have hp12 : p₁ ≠ p₂ := fun h ↦ hr1 (sub_eq_zero.mp (sq_eq_zero_zmod hp
    ((mul_eq_zero.mp (show (2 : ZMod p) * (r - 1) ^ 2 = 0 by
      have hx := congrArg Prod.fst h; simp only [p₁, p₂, hx1_val, ht_val] at hx
      field_simp [h2, h4] at hx; linear_combination hx)).resolve_left h2)))
  have hp13 : p₁ ≠ p₃ := fun h ↦ hrn1 (eq_neg_of_add_eq_zero_left (sq_eq_zero_zmod hp
    ((mul_eq_zero.mp (show (2 : ZMod p) * (r + 1) ^ 2 = 0 by
      have hx := congrArg Prod.fst h; simp only [p₁, p₃, hx1_val, ht_val] at hx
      field_simp [h2, h4] at hx; linear_combination hx)).resolve_left h2)))
  have hp23 : p₂ ≠ p₃ := fun h ↦ unit_ne_neg hp hp5 t (Units.ext (congrArg Prod.fst h))
  have honly : ∀ pt : ZMod p × ZMod p, pt ∉ ({p₁, p₂, p₃} : Finset _) →
      C₂ pt * C₂ (pt - ((g : ZMod p), (t : ZMod p) ^ 2)) = 0 := fun ⟨X, Y⟩ hpt ↦ by
    by_contra hne
    have h1 : X ≠ 0 ∧ (Y = X ^ 2 ∨ Y = 0) := by
      by_contra h; exact hne (by rw [hC₂_off (X, Y) h, zero_mul])
    have h2' : X - (g : ZMod p) ≠ 0 ∧
        (Y - (t : ZMod p) ^ 2 = (X - (g : ZMod p)) ^ 2 ∨ Y - (t : ZMod p) ^ 2 = 0) := by
      by_contra h
      exact hne (by rw [hC₂_off ((X, Y) - ((g : ZMod p), (t : ZMod p) ^ 2)) h, mul_zero])
    rcases h1.2 with rfl | rfl <;> rcases h2'.2 with hY | hY
    · have hX : X = (x₁ : ZMod p) := by
        rw [hx1_val]
        have huX : (u : ZMod p) * X = (u : ZMod p) ^ 2 * (r ^ 2 + 1) * 4⁻¹ := by
          have hlin : 2 * (g : ZMod p) * X = (g : ZMod p) ^ 2 + (t : ZMod p) ^ 2 := by
            linear_combination hY
          rw [hg_val, ht_val] at hlin; field_simp [h2, h4] at hlin ⊢; linear_combination hlin
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (u : ZMod p) *
          (X - (u : ZMod p) * (r ^ 2 + 1) * 4⁻¹) = 0 by linear_combination huX)).resolve_left
          u.ne_zero)
      exact hpt (by simp [p₁, hX])
    · rcases mul_eq_zero.mp (show (X - (t : ZMod p)) * (X + (t : ZMod p)) = 0 by
        linear_combination hY) with h | h
      · exact hpt (by simp [p₂, sub_eq_zero.mp h])
      · exact hpt (by simp [p₃, eq_neg_of_add_eq_zero_left h])
    · exact sq_add_sq_ne_zero_of_mod4_eq_three hp hp3 (b := X - (g : ZMod p)) t.ne_zero
        (by linear_combination -hY)
    · exact pow_ne_zero 2 t.ne_zero (by linear_combination -hY)
  have hsum : ∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - ((g : ZMod p), (t : ZMod p) ^ 2)) =
      s (u * ur2p) * s (u * ur2m) + s t * s (u * urm) + s (-t) * s (-(u * urp)) := by
    rw [← sum_subset (subset_univ ({p₁, p₂, p₃} : Finset _)) (fun pt _ hpt ↦ honly pt hpt),
      sum_insert (by simp [hp12, hp13]), sum_pair hp23]
    have hT1 : C₂ p₁ * C₂ (p₁ - ((g : ZMod p), (t : ZMod p) ^ 2)) =
        s (u * ur2p) * s (u * ur2m) := by
      have hp1_sub : p₁ - ((g : ZMod p), (t : ZMod p) ^ 2) =
          ((x₂ : ZMod p), (x₂ : ZMod p) ^ 2) :=
        Prod.ext (by
            dsimp only [p₁, Prod.fst_sub]; rw [hx1_val, hg_val, hx2_val]; field_simp [h2, h4]; ring)
          (by
            dsimp only [p₁, Prod.snd_sub]; rw [hx1_val, ht_val, hx2_val]; field_simp [h2, h4]; ring)
      rw [hp1_sub, hC₂_parab x₁, hC₂_parab x₂, ← hs4 x₁, ← hs4 x₂]
      congr 2 <;> [change u2 * u2 * (u * ur2p * (u2 * u2)⁻¹) = u * ur2p;
        change u2 * u2 * (u * ur2m * (u2 * u2)⁻¹) = u * ur2m] <;>
        rw [mul_comm (u2 * u2), mul_assoc, inv_mul_cancel, mul_one]
    have hT2 : C₂ p₂ * C₂ (p₂ - ((g : ZMod p), (t : ZMod p) ^ 2)) = s t * s (u * urm) := by
      rw [show p₂ - ((g : ZMod p), (t : ZMod p) ^ 2) =
          (((u2⁻¹ * (u * urm) : (ZMod p)ˣ) : ZMod p), 0) from Prod.ext (by
          dsimp only [p₂, Prod.fst_sub]
          simp only [ht_val, hg_val, Units.val_mul, Units.val_inv_eq_inv_val, hu2, hurm]; ring)
          (by simp [p₂]), hC₂_parab t, hC₂_axis (u2⁻¹ * (u * urm)), ← mul_assoc,
        mul_inv_cancel, one_mul]
    have hT3 : C₂ p₃ * C₂ (p₃ - ((g : ZMod p), (t : ZMod p) ^ 2)) = s (-t) * s (-(u * urp)) := by
      rw [show p₃ - ((g : ZMod p), (t : ZMod p) ^ 2) =
          (((-(u2⁻¹ * (u * urp)) : (ZMod p)ˣ) : ZMod p), 0) from Prod.ext (by
          dsimp only [p₃, Prod.fst_sub]
          simp only [ht_val, hg_val, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val,
            hu2, hurp]; ring) (by simp [p₃]),
        show p₃ = (((-t : (ZMod p)ˣ) : ZMod p), ((-t : (ZMod p)ˣ) : ZMod p) ^ 2) by
          ext <;> simp [p₃],
        hC₂_parab (-t), hC₂_axis (-(u2⁻¹ * (u * urp))),
        show u2 * -(u2⁻¹ * (u * urp)) = -(u * urp) by
          rw [mul_neg, ← mul_assoc, mul_inv_cancel, one_mul]]
    rw [hT1, hT2, hT3, add_assoc]
  have hmod := hauto_off (g : ZMod p) ((t : ZMod p) ^ 2) g.ne_zero (pow_ne_zero 2 t.ne_zero)
  rw [hsum] at hmod
  rw [← show s t * s (-t) = s (u * ur) * s (-(u * ur)) by
    rw [show u * ur = u2 * t by simp only [t, g, ← mul_assoc, mul_inv_cancel, one_mul], hθ2 t]]
  rcases hs_pm (u * ur2p) with h1 | h1 <;> rcases hs_pm (u * ur2m) with h2' | h2' <;>
    rcases hs_pm t with h3 | h3 <;> rcases hs_pm (-t) with h4' | h4' <;>
    rcases hs_pm (u * urm) with h5 | h5 <;> rcases hs_pm (-(u * urp)) with h6 | h6 <;>
    rw [h1, h2', h3, h4', h5, h6] at hmod ⊢ <;> omega

private lemma branch3_s2_and_zmod2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    [NeZero p] (u2 : (ZMod p)ˣ) (hu2 : (u2 : ZMod p) = 2) (s : (ZMod p)ˣ → ℤ)
    (hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1)
    (hθ2 : ∀ t : (ZMod p)ˣ, s (u2 * t) * s (-(u2 * t)) = s t * s (-t))
    (hs4 : ∀ u : (ZMod p)ˣ, s (u2 * u2 * u) = s u)
    (hs_six : ∀ (u ur ur2p ur2m urm urp : (ZMod p)ˣ) (r : ZMod p), r ≠ 1 → r ≠ -1 →
      (ur : ZMod p) = r → (ur2p : ZMod p) = r ^ 2 + 1 → (ur2m : ZMod p) = r ^ 2 - 1 →
      (urm : ZMod p) = r - 1 → (urp : ZMod p) = r + 1 →
      s (u * ur2p) * s (u * ur2m) * (s (u * ur) * s (-(u * ur))) *
        s (u * urm) * s (-(u * urp)) = -1) :
    (∀ u : (ZMod p)ˣ, s (u2 * u) = s u) ∧
    (let h : (ZMod p)ˣ → ZMod 2 := fun u ↦ if s u = 1 then 0 else 1
     let HQ : ZMod 2 := ∑ u ∈ Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p), h u
     let HN : ZMod 2 := ∑ u ∈ Finset.univ.filter fun u : (ZMod p)ˣ ↦ ¬ IsSquare (u : ZMod p), h u
     ∀ r : ZMod p, r ≠ 0 → r ≠ 1 → r ≠ -1 →
       (if IsSquare (r ^ 2 + 1) then HQ else HN) + HQ = 1) := by
  have : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp5; have hp7 : 7 ≤ p := by omega
  have hni : ¬ IsSquare (-1 : ZMod p) := fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) hp3
  have hsq_add_ne : ∀ r : ZMod p, r ^ 2 + 1 ≠ 0 := fun r h0 ↦ hni ⟨r, by linear_combination -h0⟩
  have h3_0 : (3 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num)
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)); omega
  have hs2 : ∀ u : (ZMod p)ˣ, s (u2 * u) = s u := fun u ↦ by
    let u3 : (ZMod p)ˣ := Units.mk0 3 h3_0
    let u5 : (ZMod p)ˣ :=
      Units.mk0 5 (by rw [show (5 : ZMod p) = 2 ^ 2 + 1 by ring]; exact hsq_add_ne 2)
    let u10 : (ZMod p)ˣ := u2 * u5
    have hE2 := hs_six (u2 * u) u2 u5 u3 1 u3 (2 : ZMod p)
      (fun h ↦ one_ne_zero (show (1 : ZMod p) = 0 by linear_combination h))
      (fun h ↦ h3_0 (by linear_combination h)) hu2 (by simp [u5]; ring) (by simp [u3]; ring)
      (by simp; ring) (by simp [u3]; ring)
    have hE3 := hs_six u u3 u10 (u2 * u2 * u2) u2 (u2 * u2) (3 : ZMod p)
      (fun h ↦ h2 (by linear_combination h))
      (fun h ↦ four_ne_zero_zmod hp hp5 (by linear_combination h))
      (by simp [u3]) (by simp [u10, u5, hu2]; ring) (by simp [hu2]; ring)
      (by simp [hu2]; ring) (by simp [hu2]; ring)
    have hE2' : s (u10 * u) * s (u2 * u) * (s (u3 * u) * s (-(u3 * u))) * (s u * s (-u)) = -1 := by
      rw [show u2 * u * u5 = u10 * u from Units.ext (by simp [u10]; ring),
        show u2 * u * u3 = u2 * (u3 * u) from Units.ext (by simp; ring),
        show u2 * u * u2 = u2 * (u2 * u) from Units.ext (by simp; ring),
        mul_one, hθ2 (u2 * u), hθ2 u] at hE2
      linear_combination hE2 - s (u10 * u) * s (u2 * u) * (s u * s (-u)) * hθ2 (u3 * u)
    have hE3' : s (u10 * u) * (s (u3 * u) * s (-(u3 * u))) * s (-u) = -1 := by
      rw [mul_comm u u10, show u * (u2 * u2 * u2) =
        u2 * u2 * (u2 * u) from Units.ext (by simp; ring),
        mul_comm u u3, mul_comm u u2, show -(u * (u2 * u2)) = u2 * u2 * (-u) by simp [mul_comm],
        hs4 (u2 * u), hs4 (-u)] at hE3
      have hsq2 : s (u2 * u) * s (u2 * u) = 1 := by rcases hs_pm (u2 * u) with h | h <;> simp [h]
      linear_combination hE3 - s (u10 * u) * (s (u3 * u) * s (-(u3 * u))) * s (-u) * hsq2
    have hprod : (s (u10 * u) * s (u2 * u) * (s (u3 * u) * s (-(u3 * u))) * (s u * s (-u))) *
        (s (u10 * u) * (s (u3 * u) * s (-(u3 * u))) * s (-u)) = 1 := by rw [hE2', hE3']; norm_num
    rcases hs_pm (u10 * u) with h1 | h1 <;> rcases hs_pm (u3 * u) with h2' | h2' <;>
      rcases hs_pm (-(u3 * u)) with h3 | h3 <;> rcases hs_pm (-u) with h4 | h4 <;>
      rcases hs_pm (u2 * u) with h5 | h5 <;> rcases hs_pm u with h6 | h6 <;>
      (rw [h1, h2', h3, h4, h5, h6] at hprod; rw [h5, h6]) <;> omega
  refine ⟨hs2, fun r hr0 hr1 hrn1 ↦ ?_⟩
  let h : (ZMod p)ˣ → ZMod 2 := fun u ↦ if s u = 1 then 0 else 1
  set Q : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)
  set N : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ ¬ IsSquare (u : ZMod p)
  set HQ : ZMod 2 := ∑ u ∈ Q, h u; set HN : ZMod 2 := ∑ u ∈ N, h u
  change (if IsSquare (r ^ 2 + 1) then HQ else HN) + HQ = 1
  have hsum_shift : ∀ a : (ZMod p)ˣ,
      ∑ u ∈ Q, h (u * a) = if IsSquare (a : ZMod p) then HQ else HN := fun a ↦ by
    have hinv_sq : IsSquare ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ↔ IsSquare (a : ZMod p) := by
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨w⁻¹, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w⁻¹, ?_⟩⟩
      · rw [Units.val_inv_eq_inv_val] at hw
        have := congrArg (·⁻¹) hw; rw [inv_inv, mul_inv] at this; exact this
      · rw [Units.val_inv_eq_inv_val, hw, mul_inv]
    by_cases ha : IsSquare (a : ZMod p)
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd ha h']
      refine Finset.sum_bij (fun u _ ↦ u * a) (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, by
          rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp u a]
          exact ⟨fun _ ↦ ha, fun _ ↦ (mem_filter.mp hu).2⟩⟩) (fun _ _ _ _ h' ↦ mul_right_cancel h')
        (fun v hv ↦ ⟨v * a⁻¹, mem_filter.mpr ⟨mem_univ _, by
          rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp v a⁻¹]
          exact ⟨fun _ ↦ hinv_sq.mpr ha, fun _ ↦ (mem_filter.mp hv).2⟩⟩,
          inv_mul_cancel_right v a⟩) (fun _ _ ↦ rfl)
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' ha]
      refine Finset.sum_bij (fun u _ ↦ u * a) (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, by
          rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp u a]
          exact fun hiff ↦ ha (hiff.mp (mem_filter.mp hu).2)⟩)
            (fun _ _ _ _ h' ↦ mul_right_cancel h')
        (fun v hv ↦ ⟨v * a⁻¹, mem_filter.mpr ⟨mem_univ _, by
          rw [Units.val_mul, isSquare_zmod_unit_mul_iff hp v a⁻¹]
          exact ⟨fun hv' ↦ absurd hv' (mem_filter.mp hv).2,
            fun h' ↦ absurd (hinv_sq.mp h') ha⟩⟩, inv_mul_cancel_right v a⟩) (fun _ _ ↦ rfl)
  have hQ_zmod2 : (#Q : ZMod 2) = 1 := by
    rw [card_unit_squares hp hp5, ← Nat.div_add_mod ((p - 1) / 2) 2, show ((p - 1) / 2) % 2 =
      1 by omega]
    push_cast; change (2 : ZMod 2) * _ + 1 = 1; simp [show (2 : ZMod 2) = 0 from rfl]
  let ur : (ZMod p)ˣ := Units.mk0 r hr0
  let ur2p : (ZMod p)ˣ := Units.mk0 (r ^ 2 + 1) (hsq_add_ne r)
  let ur2m : (ZMod p)ˣ := Units.mk0 (r ^ 2 - 1) fun h' ↦ by
    rcases mul_eq_zero.mp (show (r - 1) * (r + 1) = 0 by linear_combination h') with h'' | h''
    · exact hr1 (sub_eq_zero.mp h'')
    · exact hrn1 (eq_neg_of_add_eq_zero_left h'')
  let urm : (ZMod p)ˣ := Units.mk0 (r - 1) (sub_ne_zero.mpr hr1)
  let urp : (ZMod p)ˣ := Units.mk0 (r + 1) fun h' ↦ hrn1 (eq_neg_of_add_eq_zero_left h')
  have hpt : ∀ u : (ZMod p)ˣ,
      h (u * ur2p) + h (u * ur2m) + h (u * ur) + h (u * (-ur)) + h (u * urm) + h (u * (-urp)) = 1 :=
    fun u ↦ by
      have h6 := hs_six u ur ur2p ur2m urm urp r hr1 hrn1 rfl rfl rfl rfl rfl
      rw [show -(u * ur) = u * (-ur) by simp, show -(u * urp) = u * (-urp) by simp] at h6
      dsimp only [h]
      rcases hs_pm (u * ur2p) with a1 | a1 <;> rcases hs_pm (u * ur2m) with a2 | a2 <;>
        rcases hs_pm (u * ur) with a3 | a3 <;> rcases hs_pm (u * (-ur)) with a4 | a4 <;>
        rcases hs_pm (u * urm) with a5 | a5 <;> rcases hs_pm (u * (-urp)) with a6 | a6 <;>
        rw [a1, a2, a3, a4, a5, a6] at h6 ⊢ <;> first | omega | decide
  have hsumQ := Finset.sum_congr rfl fun u (_ : u ∈ Q) ↦ hpt u
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hQ_zmod2, hsum_shift] at hsumQ
  have hr_pair : (if IsSquare (ur : ZMod p) then HQ else HN) +
      (if IsSquare ((-ur : (ZMod p)ˣ) : ZMod p) then HQ else HN) = HQ + HN := by
    have hneg : IsSquare ((-ur : (ZMod p)ˣ) : ZMod p) ↔ ¬ IsSquare (ur : ZMod p) := by
      rw [show ((-ur : (ZMod p)ˣ) : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) * (ur : ZMod p) by simp,
        isSquare_zmod_unit_mul_iff hp (-1) ur]; simp [hni]
    by_cases hsq : IsSquare (ur : ZMod p)
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hsq h',
        ite_eq_right_iff.mpr fun h' ↦ absurd (hneg.mp h') (not_not.mpr hsq)]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hsq,
        ite_eq_left_iff.mpr fun h' ↦ absurd (hneg.mpr hsq) h', add_comm]
  have htriple : (if IsSquare (ur2m : ZMod p) then HQ else HN) +
      (if IsSquare (urm : ZMod p) then HQ else HN) +
      (if IsSquare ((-urp : (ZMod p)ˣ) : ZMod p) then HQ else HN) = HN := by
    have hprod_ns : ¬ IsSquare ((ur2m : ZMod p) * ((urm * (-urp) : (ZMod p)ˣ) : ZMod p)) := by
      rw [show (ur2m : ZMod p) * ((urm * (-urp) : (ZMod p)ˣ) : ZMod p) =
        (-1 : ZMod p) * (ur2m : ZMod p) ^ 2 by simp [ur2m, urm, urp]; ring]
      rintro ⟨w, hw⟩
      exact hni ⟨w * (ur2m : ZMod p)⁻¹, by
        have hw2 : w ^ 2 = (-1 : ZMod p) * (ur2m : ZMod p) ^ 2 := by linear_combination -hw
        rw [← sq, mul_pow, inv_pow, hw2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ur2m.ne_zero),
          mul_one]⟩
    rw [isSquare_zmod_unit_mul_iff hp ur2m (urm * (-urp)), Units.val_mul,
      isSquare_zmod_unit_mul_iff hp urm (-urp)] at hprod_ns
    exact zmod2_triple_ite HQ HN _ _ _ hprod_ns
  have hcomb : (if IsSquare (ur2p : ZMod p) then HQ else HN) +
      (if IsSquare (ur2m : ZMod p) then HQ else HN) + (if IsSquare (ur : ZMod p) then HQ else HN) +
      (if IsSquare ((-ur : (ZMod p)ˣ) : ZMod p) then HQ else HN) +
      (if IsSquare (urm : ZMod p) then HQ else HN) +
      (if IsSquare ((-urp : (ZMod p)ˣ) : ZMod p) then HQ else HN) =
      (if IsSquare (ur2p : ZMod p) then HQ else HN) + HQ := by
    have h1 : (if IsSquare (ur2p : ZMod p) then HQ else HN) +
        (if IsSquare (ur2m : ZMod p) then HQ else HN) +
          (if IsSquare (ur : ZMod p) then HQ else HN) +
        (if IsSquare ((-ur : (ZMod p)ˣ) : ZMod p) then HQ else HN) +
        (if IsSquare (urm : ZMod p) then HQ else HN) +
        (if IsSquare ((-urp : (ZMod p)ˣ) : ZMod p) then HQ else HN) =
        (if IsSquare (ur2p : ZMod p) then HQ else HN) + HN + (HQ + HN) := by
      linear_combination htriple + hr_pair
    rw [h1, show (if IsSquare (ur2p : ZMod p) then HQ else HN) + HN + (HQ + HN) =
      (if IsSquare (ur2p : ZMod p) then HQ else HN) + HQ + (HN + HN) by ring,
      zmod2_add_self HN, add_zero]
  rw [hcomb] at hsumQ; exact hsumQ

private lemma branch_mod4_eq_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    [NeZero p] (u2 : (ZMod p)ˣ) (hu2 : (u2 : ZMod p) = 2)
    (C₂ : ZMod p × ZMod p → ℤ) (s : (ZMod p)ˣ → ℤ)
    (hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1)
    (hC₂_parab : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), (u : ZMod p) ^ 2) = s u)
    (hC₂_axis : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = s (u2 * u))
    (hC₂_off : ∀ pt : ZMod p × ZMod p, ¬ (pt.1 ≠ 0 ∧ (pt.2 = pt.1 ^ 2 ∨ pt.2 = 0)) → C₂ pt = 0)
    (hauto_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂))) % 4 = 1)
    (hauto_y : ∀ g₂ : ZMod p, g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (0, g₂))) % 4 = 2) :
    ∀ Y : ZMod p, ∑ X : ZMod p, C₂ (X, Y) = 0 := by
  have : Fact p.Prime := ⟨hp⟩; have h2 := two_ne_zero_zmod hp5
  obtain ⟨hθ2, hs4⟩ := branch3_theta_and_s4 hp hp5 hp3 u2 hu2 C₂ s hs_pm hC₂_parab hC₂_axis
    hC₂_off hauto_off hauto_y
  have hs_six := branch3_six_prod hp hp5 hp3 u2 hu2 C₂ s hs_pm hC₂_parab hC₂_axis hC₂_off
    hauto_off hθ2 hs4
  obtain ⟨hs2, hkey_r⟩ := branch3_s2_and_zmod2 hp hp5 hp3 u2 hu2 s hs_pm hθ2 hs4 hs_six
  let h : (ZMod p)ˣ → ZMod 2 := fun u ↦ if s u = 1 then 0 else 1
  set Q : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)
  set N : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ ¬ IsSquare (u : ZMod p)
  set HQ : ZMod 2 := ∑ u ∈ Q, h u; set HN : ZMod 2 := ∑ u ∈ N, h u
  by_cases hp11 : 11 ≤ p
  · exfalso
    let S0 := (Finset.univ : Finset (ZMod p)).filter fun t ↦ t ^ 2 + 0 * t + (-1) = 0
    let S1 := (Finset.univ : Finset (ZMod p)).filter fun t ↦ t ^ 2 + 2 * t + (-1) = 0
    let S2 := (Finset.univ : Finset (ZMod p)).filter fun t ↦ t ^ 2 + (-2) * t + (-1) = 0
    have hbad_le : #({0} ∪ S0 ∪ S1 ∪ S2 : Finset (ZMod p)) ≤ 7 := by
      have h1 := card_union_le ({0} : Finset (ZMod p)) S0
      have h2' := card_union_le ({0} ∪ S0) S1; have h3 := card_union_le ({0} ∪ S0 ∪ S1) S2
      have c0 : #S0 ≤ 2 := card_quad_roots_le_two hp (0 : ZMod p) (-1)
      have c1 : #S1 ≤ 2 := card_quad_roots_le_two hp (2 : ZMod p) (-1)
      have c2 : #S2 ≤ 2 := card_quad_roots_le_two hp (-2 : ZMod p) (-1)
      rw [card_singleton] at h1; omega
    obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card
      (show #({0} ∪ S0 ∪ S1 ∪ S2 : Finset (ZMod p)) < #(Finset.univ : Finset (ZMod p)) by
        rw [card_univ, ZMod.card]; omega)
    simp only [mem_union, mem_singleton, S0, S1, S2, mem_filter, mem_univ, true_and, not_or] at ht
    rcases ht with ⟨⟨⟨ht0, htS0⟩, htS1⟩, htS2⟩
    let r : ZMod p := (t⁻¹ - t) * 2⁻¹
    have hne_c : ∀ c : ZMod p, t ^ 2 + 2 * c * t + (-1) ≠ 0 → r ≠ c := fun c hc hrc ↦ hc (by
      have hm := congrArg (· * (2 * t)) hrc; dsimp only [r] at hm
      field_simp [h2, ht0] at hm; linear_combination -hm)
    have hrsq : IsSquare (r ^ 2 + 1) := ⟨(t⁻¹ + t) * 2⁻¹, by
      dsimp only [r]; field_simp [h2, ht0]; ring⟩
    have hbad : (if IsSquare (r ^ 2 + 1) then HQ else HN) + HQ = 1 := hkey_r r
      (hne_c 0 (by simpa using htS0)) (hne_c 1 (by simpa using htS1))
      (hne_c (-1) (by simpa using htS2))
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hrsq h', zmod2_add_self HQ] at hbad
    exact zero_ne_one hbad
  · have hp_eq7 : p = 7 := by
      rcases (show p = 7 ∨ p = 9 by omega) with rfl | rfl; · rfl
      · exact absurd hp (by decide)
    subst hp_eq7
    obtain ⟨hQ_eq, hN_eq, h2_0, h2_1, h2_n1, h5_ns⟩ := zmod7_units_decomp u2 hu2
    have hkey2 : (if IsSquare ((2 : ZMod 7) ^ 2 + 1) then HQ else HN) + HQ = 1 :=
      hkey_r (2 : ZMod 7) h2_0 h2_1 h2_n1
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h5_ns] at hkey2
    have hh2 : ∀ u : (ZMod 7)ˣ, h (u2 * u) = h u := fun u ↦ by dsimp only [h]; rw [hs2 u]
    have hQ_h : ∀ u ∈ Q, h u = h 1 := fun u hu ↦ by
      rw [show Q = {1, u2, u2 * u2} from hQ_eq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | hu | rfl; · rfl
      · rw [hu, ← mul_one u2, hh2 1]
      · rw [hh2 u2, ← mul_one u2, hh2 1]
    have hN_h : ∀ u ∈ N, h u = h (-1) := fun u hu ↦ by
      rw [show N = {-1, -u2, -(u2 * u2)} from hN_eq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; · rfl
      · rw [show -u2 = u2 * (-1) by simp, hh2 (-1)]
      · rw [show -(u2 * u2) = u2 * (-u2) by simp, hh2 (-u2),
          show -u2 = u2 * (-1) by simp, hh2 (-1)]
    have hQ_val : HQ = h 1 := by
      rw [show HQ = ∑ u ∈ Q, h 1 from sum_congr rfl hQ_h, sum_const, card_unit_squares hp hp5,
        show (7 - 1) / 2 = 3 by norm_num,
        show (3 : ℕ) • h 1 = h 1 + (h 1 + h 1) by rw [nsmul_eq_mul]; ring]
      exact zmod2_add_three (h 1)
    have hN_val : HN = h (-1) := by
      have hcardN : #N = 3 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 7)ˣ))
          (p := fun u : (ZMod 7)ˣ ↦ IsSquare (u : ZMod 7))
        rw [card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
        have hcardQ : #Q = 3 := card_unit_squares hp hp5
        change #Q + #N = 6 at this; omega
      rw [show HN = ∑ u ∈ N, h (-1) from sum_congr rfl hN_h, sum_const, hcardN,
        show (3 : ℕ) • h (-1) = h (-1) + (h (-1) + h (-1)) by rw [nsmul_eq_mul]; ring]
      exact zmod2_add_three (h (-1))
    rw [hN_val, hQ_val] at hkey2
    have hni7 : ¬ IsSquare (-1 : ZMod 7) := fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) hp3
    have hs_neg : ∀ u : (ZMod 7)ˣ, s (-u) = -s u := fun u ↦ by
      have hneg_sq : IsSquare ((-u : (ZMod 7)ˣ) : ZMod 7) ↔ ¬ IsSquare (u : ZMod 7) := by
        rw [show ((-u : (ZMod 7)ˣ) : ZMod 7) = ((-1 : (ZMod 7)ˣ) : ZMod 7) * (u : ZMod 7) by simp,
          isSquare_zmod_unit_mul_iff hp (-1) u]; simp [hni7]
      have hnu : h (-u) + h u = 1 := by
        by_cases hsq : IsSquare (u : ZMod 7)
        · rw [hQ_h u (mem_filter.mpr ⟨mem_univ _, hsq⟩),
            hN_h (-u) (mem_filter.mpr ⟨mem_univ _, fun h' ↦ (hneg_sq.mp h') hsq⟩)]; exact hkey2
        · rw [hN_h u (mem_filter.mpr ⟨mem_univ _, hsq⟩),
            hQ_h (-u) (mem_filter.mpr ⟨mem_univ _, hneg_sq.mpr hsq⟩), add_comm]; exact hkey2
      dsimp only [h] at hnu
      rcases hs_pm u with h1 | h1 <;> rcases hs_pm (-u) with h2' | h2'
      · rw [h1, h2'] at hnu; simp at hnu
      · rw [h1, h2']
      · rw [h1, h2']; norm_num
      · rw [h1, h2'] at hnu; simp at hnu
    intro Y
    by_cases hY : Y = 0
    · subst hY
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 7)), hC₂_off (0, 0) (by simp), zero_add,
        show ∑ X ∈ (Finset.univ : Finset (ZMod 7)).erase 0, C₂ (X, 0) =
            ∑ u : (ZMod 7)ˣ, s (u2 * u) from
          Finset.sum_bij (fun X hX ↦ Units.mk0 X (mem_erase.mp hX).1) (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h' ↦ congrArg Units.val h')
            (fun u _ ↦ ⟨(u : ZMod 7), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩)
            (fun X hX ↦ hC₂_axis (Units.mk0 X (mem_erase.mp hX).1))]
      have hneg_sum : ∑ u : (ZMod 7)ˣ, s (u2 * u) = -∑ u : (ZMod 7)ˣ, s (u2 * u) := by
        rw [← sum_neg_distrib]
        exact Fintype.sum_equiv (Equiv.neg (ZMod 7)ˣ) _ _ fun u ↦ by
          change s (u2 * u) = -s (u2 * (-u)); rw [mul_neg, hs_neg, neg_neg]
      omega
    · by_cases hsq : IsSquare Y
      · rcases hsq with ⟨x, hx⟩
        have hx0 : x ≠ 0 := fun h0 ↦ hY (by rw [hx, h0, mul_zero])
        let ux : (ZMod 7)ˣ := Units.mk0 x hx0
        rw [← sum_subset (subset_univ ({x, -x} : Finset (ZMod 7))) fun X _ hX ↦ by
            simp only [mem_insert, mem_singleton, not_or] at hX
            refine hC₂_off (X, Y) fun ⟨_, hYs⟩ ↦ ?_
            rcases hYs with hX2 | hY0
            · rcases mul_eq_zero.mp (show (X - x) * (X + x) = 0 by linear_combination -hX2 + hx)
                with h' | h'
              · exact hX.1 (sub_eq_zero.mp h')
              · exact hX.2 (eq_neg_of_add_eq_zero_left h')
            · exact hY hY0,
          sum_pair (show x ≠ -x from fun h' ↦ unit_ne_neg hp hp5 ux
            (Units.ext (by simpa [ux] using h'))),
          show (x, Y) = ((ux : ZMod 7), (ux : ZMod 7) ^ 2) from
            Prod.ext rfl (by simp [ux, sq, hx]),
          show (-x, Y) = (((-ux : (ZMod 7)ˣ) : ZMod 7), ((-ux : (ZMod 7)ˣ) : ZMod 7) ^ 2) from
            Prod.ext (by simp [ux]) (by simp [ux, sq, hx]),
          hC₂_parab ux, hC₂_parab (-ux), hs_neg ux]; ring
      · exact sum_eq_zero fun X _ ↦ hC₂_off (X, Y) fun ⟨_, hYs⟩ ↦ by
          dsimp only at hYs
          rcases hYs with hX2 | hY0; · exact hsq ⟨X, by rw [hX2, sq]⟩
          · exact hY hY0

/-! ### 6. Main Case-(B) Parabolic Autocorrelation Obstruction -/

private lemma caseB_parabola_branch1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [NeZero p]
    (b : (ZMod p)ˣ → ZMod p) (hno3 : ∀ pt : ZMod p × ZMod p, lineCount b pt ≤ 2)
    (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p)
    (hb : ∀ m : (ZMod p)ˣ, b m = y₀ - (m : ZMod p) * x₀ - (A₀ : ZMod p) * (m : ZMod p) ^ 2)
    (A C : ZMod p × ZMod p → ℤ)
    (hA_supp : HasSuppA A) (hC_supp : HasSuppC b C) (hautocorr : HasAutocorr A C) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_zmod hp5; have h4 := four_ne_zero_zmod hp hp5
  let c4 : ZMod p := 4 * (A₀ : ZMod p); have hc4 : c4 ≠ 0 := mul_ne_zero h4 A₀.ne_zero
  let C₂ : ZMod p × ZMod p → ℤ := fun pt ↦ C (c4 * pt.1 + x₀, c4 * pt.2 + y₀)
  have hlc_iff : ∀ X Y : ZMod p,
      lineCount b (c4 * X + x₀, c4 * Y + y₀) = 1 ↔ X ≠ 0 ∧ (Y = X ^ 2 ∨ Y = 0) := fun X Y ↦ by
    have hmem : ∀ m : (ZMod p)ˣ, c4 * Y + y₀ = (m : ZMod p) * (c4 * X + x₀) + b m ↔
        ((m : ZMod p) - 2 * X) ^ 2 = 4 * (X ^ 2 - Y) := fun m ↦ by
      rw [hb m]; refine ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (A₀ : ZMod p) *
        (((m : ZMod p) - 2 * X) ^ 2 - 4 * (X ^ 2 - Y)) = 0 by
          dsimp only [c4] at h; linear_combination h)).resolve_left A₀.ne_zero),
        fun h ↦ by dsimp only [c4]; linear_combination (A₀ : ZMod p) * h⟩
    let F := (Finset.univ : Finset (ZMod p)ˣ).filter
      fun m : (ZMod p)ˣ ↦ ((m : ZMod p) - 2 * X) ^ 2 = 4 * (X ^ 2 - Y)
    have hfilt_eq : (Finset.univ : Finset (ZMod p)ˣ).filter
        (fun m : (ZMod p)ˣ ↦ c4 * Y + y₀ = (m : ZMod p) * (c4 * X + x₀) + b m) = F := by
      ext m; simp only [F, mem_filter, mem_univ, true_and, hmem]
    rw [lineCount_def, hfilt_eq]
    constructor
    · intro hcard; obtain ⟨m₀, hm₀⟩ := card_eq_one.mp hcard
      have hm₀_mem : m₀ ∈ F := hm₀.symm ▸ mem_singleton_self m₀
      have hm₀_eq : ((m₀ : ZMod p) - 2 * X) ^ 2 = 4 * (X ^ 2 - Y) := (mem_filter.mp hm₀_mem).2
      let m₁ : ZMod p := 4 * X - (m₀ : ZMod p)
      have hm₁_eq : (m₁ - 2 * X) ^ 2 = 4 * (X ^ 2 - Y) := by
        dsimp only [m₁]; linear_combination hm₀_eq
      by_cases hm₁ : m₁ = 0
      · have hm₀_val : (m₀ : ZMod p) = 4 * X := by dsimp only [m₁] at hm₁; linear_combination -hm₁
        exact ⟨fun h0 ↦ m₀.ne_zero (by rw [hm₀_val, h0, mul_zero]),
          Or.inr ((mul_eq_zero.mp (show 4 * Y = 0 by
            rw [hm₀_val] at hm₀_eq; linear_combination hm₀_eq)).resolve_left h4)⟩
      · have hm₁_mem : Units.mk0 m₁ hm₁ ∈ F := mem_filter.mpr ⟨mem_univ _, by simpa using hm₁_eq⟩
        rw [hm₀] at hm₁_mem
        have hm₁_eq₀ : m₁ = (m₀ : ZMod p) := congrArg Units.val (mem_singleton.mp hm₁_mem)
        have hm₀_val : (m₀ : ZMod p) = 2 * X := sub_eq_zero.mp ((mul_eq_zero.mp
          (show (2 : ZMod p) * ((m₀ : ZMod p) - 2 * X) = 0 by
            dsimp only [m₁] at hm₁_eq₀; linear_combination -hm₁_eq₀)).resolve_left h2)
        exact ⟨fun h0 ↦ m₀.ne_zero (by rw [hm₀_val, h0, mul_zero]),
          Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (show 4 * (X ^ 2 - Y) = 0 by
            rw [hm₀_val] at hm₀_eq; linear_combination -hm₀_eq)).resolve_left h4)).symm⟩
    · rintro ⟨hX, rfl | rfl⟩
      · rw [show F = {Units.mk0 (2 * X) (mul_ne_zero h2 hX)} by
          ext m; simp only [F, mem_filter, mem_univ, true_and, sub_self, mul_zero, mem_singleton]
          exact ⟨fun h ↦ Units.ext (sub_eq_zero.mp (sq_eq_zero_zmod hp h)),
            fun h ↦ by rw [h]; simp⟩, card_singleton]
      · rw [show F = {Units.mk0 (4 * X) (mul_ne_zero h4 hX)} by
          ext m; simp only [F, mem_filter, mem_univ, true_and, sub_zero, mem_singleton]
          exact ⟨fun h ↦ Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp
            (show (m : ZMod p) * ((m : ZMod p) - 4 * X) = 0 by linear_combination h)).resolve_left
            m.ne_zero)), fun h ↦ by rw [h]; simp; ring⟩, card_singleton]
  let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2
  let s : (ZMod p)ˣ → ℤ := fun u ↦ C₂ ((u : ZMod p), (u : ZMod p) ^ 2)
  have hs_pm : ∀ u : (ZMod p)ˣ, s u = 1 ∨ s u = -1 := fun u ↦
    (hC_supp _).1 ((hlc_iff u (u ^ 2)).mpr ⟨u.ne_zero, Or.inl rfl⟩)
  have hC₂_off : ∀ pt : ZMod p × ZMod p, ¬ (pt.1 ≠ 0 ∧ (pt.2 = pt.1 ^ 2 ∨ pt.2 = 0)) → C₂ pt = 0 :=
    fun ⟨X, Y⟩ h ↦ (hC_supp _).2 (mt (hlc_iff X Y).mp h)
  let aff (z₀ : ZMod p) : ZMod p ≃ ZMod p :=
    { toFun := fun X ↦ c4 * X + z₀, invFun := fun x ↦ c4⁻¹ * (x - z₀)
      left_inv := fun _ ↦ by field_simp [hc4]; ring
      right_inv := fun _ ↦ by field_simp [hc4]; ring }
  have hline_C₂ : ∀ u : (ZMod p)ˣ,
      ∑ x : ZMod p, C (x, ((u2 * u2 * u : (ZMod p)ˣ) : ZMod p) * x + b (u2 * u2 * u)) =
        s (u2 * u) + C₂ ((u : ZMod p), 0) := fun u ↦ by
    rw [show ∑ x : ZMod p, C (x, ((u2 * u2 * u : (ZMod p)ˣ) : ZMod p) * x + b (u2 * u2 * u)) =
        ∑ X : ZMod p, C₂ (X, 4 * (u : ZMod p) * X - 4 * (u : ZMod p) ^ 2) from
      (Fintype.sum_equiv (aff x₀) _ _ fun X ↦ by
        change C (c4 * X + x₀, c4 * (4 * (u : ZMod p) * X - 4 * (u : ZMod p) ^ 2) + y₀) =
          C (c4 * X + x₀, ((u2 * u2 * u : (ZMod p)ˣ) : ZMod p) * (c4 * X + x₀) + b (u2 * u2 * u))
        rw [hb (u2 * u2 * u)]
        exact congrArg C (Prod.ext rfl (by
          dsimp only [c4]; simp only [u2, Units.val_mul, Units.val_mk0]; ring))).symm]
    have h2u_ne : ((u2 * u : (ZMod p)ˣ) : ZMod p) ≠ (u : ZMod p) := fun h ↦ u.ne_zero (by
      simp only [u2, Units.val_mul, Units.val_mk0] at h; linear_combination h)
    rw [← sum_subset (subset_univ ({((u2 * u : (ZMod p)ˣ) : ZMod p), (u : ZMod p)} : Finset _))
      fun X _ hX ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hX
        refine hC₂_off _ fun ⟨_, hYs⟩ ↦ ?_
        rcases hYs with hX2 | hY0
        · exact hX.1 (by
            simp only [u2, Units.val_mul, Units.val_mk0]
            exact sub_eq_zero.mp (sq_eq_zero_zmod hp (by linear_combination -hX2)))
        · exact hX.2 (sub_eq_zero.mp ((mul_eq_zero.mp
            (show 4 * (u : ZMod p) * (X - (u : ZMod p)) = 0 by
              linear_combination hY0)).resolve_left (mul_ne_zero h4 u.ne_zero))),
      sum_pair h2u_ne,
      show (((u2 * u : (ZMod p)ˣ) : ZMod p),
        4 * (u : ZMod p) * ((u2 * u : (ZMod p)ˣ) : ZMod p) - 4 * (u : ZMod p) ^ 2) =
        (((u2 * u : (ZMod p)ˣ) : ZMod p), ((u2 * u : (ZMod p)ˣ) : ZMod p) ^ 2) from
        Prod.ext rfl (by simp only [u2, Units.val_mul, Units.val_mk0]; ring),
      show ((u : ZMod p), 4 * (u : ZMod p) * (u : ZMod p) - 4 * (u : ZMod p) ^ 2) =
        ((u : ZMod p), 0) from Prod.ext rfl (by ring)]
  have hauto_C₂ : ∀ g₁ g₂ : ZMod p,
      ∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂)) =
        ∑ pt : ZMod p × ZMod p, C pt * C (pt - (c4 * g₁, c4 * g₂)) := fun g₁ g₂ ↦
    Fintype.sum_equiv ((aff x₀).prodCongr (aff y₀)) _ _ fun ⟨x, y⟩ ↦ by
      change C (c4 * x + x₀, c4 * y + y₀) * C (c4 * (x - g₁) + x₀, c4 * (y - g₂) + y₀) =
        C (c4 * x + x₀, c4 * y + y₀) * C ((c4 * x + x₀) - c4 * g₁, (c4 * y + y₀) - c4 * g₂)
      congr 1; congr 1; exact Prod.ext (by ring) (by ring)
  have hmod4 := autocorr_C_mod4 hp hp5 hno3 hA_supp hC_supp hautocorr
  have habsA := abs_sum_A_eq hp hp5 hno3 hA_supp hC_supp hautocorr
  have hauto2_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (g₁, g₂))) % 4 = 1 := fun g₁ g₂ hg₁ hg₂ ↦ by
    rw [hauto_C₂]; exact hmod4.1 _ _ (mul_ne_zero hc4 hg₁) (mul_ne_zero hc4 hg₂)
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
  · have hC₂_ax : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = -s (u2 * u) := fun u ↦ by
      have h0 := (c_lineProj_mod8 hp hp5 hno3 hA_supp hC_supp hautocorr (u2 * u2 * u)).1 hp1
      rw [hline_C₂ u] at h0; omega
    have hrow := branch_mod4_eq_one hp hp5 hp1 u2 C₂ s hs_pm (fun _ ↦ rfl) hC₂_ax hC₂_off hauto2_off
    exact false_of_rowSum_C_eq_zero hp hp5 hA_supp hautocorr habsA fun x ↦ by
      rw [← Fintype.sum_equiv (aff y₀) (fun Y ↦ C₂ (c4⁻¹ * (x - x₀), Y)) (fun y ↦ C (x, y)) fun _ ↦
        congrArg C (Prod.ext (by dsimp [aff]; field_simp [hc4]; ring) rfl)]
      exact hrow _
  · have hC₂_ax : ∀ u : (ZMod p)ˣ, C₂ ((u : ZMod p), 0) = s (u2 * u) := fun u ↦ by
      have h2m := (c_lineProj_mod8 hp hp5 hno3 hA_supp hC_supp hautocorr (u2 * u2 * u)).2 hp3
      rw [hline_C₂ u] at h2m
      rcases hs_pm (u2 * u) with h1 | h1 <;>
        rcases (hC_supp _).1 ((hlc_iff u 0).mpr ⟨u.ne_zero, Or.inr rfl⟩) with h2' | h2' <;>
        (change C₂ ((u : ZMod p), 0) = _ at h2'; rw [h1, h2'] at h2m ⊢) <;> omega
    have hauto2_y : ∀ g₂ : ZMod p, g₂ ≠ 0 →
        (∑ pt : ZMod p × ZMod p, C₂ pt * C₂ (pt - (0, g₂))) % 4 = 2 := fun g₂ hg₂ ↦ by
      rw [hauto_C₂, mul_zero, hmod4.2 _ (mul_ne_zero hc4 hg₂)]
      have hmul : ((p - 1 : ℤ) * (p - 2)) % 4 = 2 := by
        rw [Int.mul_emod, show (p - 1 : ℤ) % 4 = 2 by omega, show (p - 2 : ℤ) % 4 = 1 by omega]
        norm_num
      omega
    have hcol := branch_mod4_eq_three hp hp5 hp3 u2 rfl C₂ s hs_pm (fun _ ↦ rfl) hC₂_ax hC₂_off
      hauto2_off hauto2_y
    exact false_of_colSum_C_eq_zero hp hp5 hA_supp hautocorr habsA fun y ↦ by
      rw [← Fintype.sum_equiv (aff x₀) (fun X ↦ C₂ (X, c4⁻¹ * (y - y₀))) (fun x ↦ C (x, y)) fun _ ↦
        congrArg C (Prod.ext rfl (by dsimp [aff]; field_simp [hc4]; ring))]
      exact hcol _

/-- For any prime `p ≥ 5`, there is no Case-(B) parabolic autocorrelation solution `(A, C)` in
`ℤ[ZMod p × ZMod p]`: if `b : (ZMod p)ˣ → ZMod p` defines a `3`-line-free parabolic family of
`p - 1` affine lines, `A` is `±1`-supported on `{(x, y) | x ≠ 0 ∧ y ≠ 0} ∪ {(0, 0)}`, and `C`
is `±1`-supported on the multiplicity-`1` locus of the line family, then
`A * A^{(-1)} + C * C^{(-1)}` cannot equal `p ^ 2 * δ₀`. -/
theorem not_exists_caseB_parabola_autocorr {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    [NeZero p]
    (b : (ZMod p)ˣ → ZMod p)
    (hno3 : ∀ pt : ZMod p × ZMod p,
      #((Finset.univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
        pt.2 = (m : ZMod p) * pt.1 + b m) ≤ 2)
    (hparab : ∃ (A₀ : (ZMod p)ˣ) (x₀ y₀ : ZMod p),
      (∀ m : (ZMod p)ˣ,
        b m = y₀ - (m : ZMod p) * x₀ - (A₀ : ZMod p) * (m : ZMod p) ^ 2) ∨
      (∀ m : (ZMod p)ˣ,
        b m = y₀ - (m : ZMod p) * x₀ - (A₀ : ZMod p) * (m : ZMod p)⁻¹))
    (A C : ZMod p × ZMod p → ℤ)
    (hA_supp : ∀ pt : ZMod p × ZMod p,
      ((pt.1 ≠ 0 ∧ pt.2 ≠ 0) ∨ pt = (0, 0) → A pt = 1 ∨ A pt = -1) ∧
      (¬ ((pt.1 ≠ 0 ∧ pt.2 ≠ 0) ∨ pt = (0, 0)) → A pt = 0))
    (hC_supp : ∀ pt : ZMod p × ZMod p,
      (#((Finset.univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
          pt.2 = (m : ZMod p) * pt.1 + b m) = 1 → C pt = 1 ∨ C pt = -1) ∧
      (#((Finset.univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
          pt.2 = (m : ZMod p) * pt.1 + b m) ≠ 1 → C pt = 0))
    (hautocorr : ∀ g : ZMod p × ZMod p,
      (∑ pt : ZMod p × ZMod p, A pt * A (pt - g)) +
        (∑ pt : ZMod p × ZMod p, C pt * C (pt - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have hno3' : ∀ pt : ZMod p × ZMod p, lineCount b pt ≤ 2 := fun pt ↦ by
    rw [lineCount_def]; exact hno3 pt
  have hC_supp' : HasSuppC b C := fun pt ↦ by
    rw [lineCount_def]; exact hC_supp pt
  rcases hparab with ⟨A₀, x₀, y₀, hb1 | hb2⟩
  · exact caseB_parabola_branch1 hp hp5 b hno3' A₀ x₀ y₀ hb1 A C hA_supp hC_supp' hautocorr
  · let b' : (ZMod p)ˣ → ZMod p := fun m ↦ -((m : ZMod p) * b m⁻¹)
    have hlc_swap : ∀ pt : ZMod p × ZMod p, lineCount b' pt = lineCount b pt.swap := fun ⟨x, y⟩ ↦ by
      simp only [lineCount_def]
      refine Finset.card_bij (fun m _ ↦ m⁻¹) ?_ (fun _ _ _ _ h ↦ inv_injective h) ?_
      · intro m hm
        have hEq : y = (m : ZMod p) * x + b' m := (mem_filter.mp hm).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [b', Prod.swap] at hEq ⊢
        rw [Units.val_inv_eq_inv_val]; field_simp [m.ne_zero]; linear_combination -hEq
      · intro k hk
        have hEq : x = (k : ZMod p) * y + b k := (mem_filter.mp hk).2
        refine ⟨k⁻¹, mem_filter.mpr ⟨mem_univ _, ?_⟩, inv_inv k⟩
        dsimp only [b']; rw [inv_inv, Units.val_inv_eq_inv_val]
        field_simp [k.ne_zero]; linear_combination -hEq
    have hb' : ∀ m : (ZMod p)ˣ,
        b' m = x₀ - (m : ZMod p) * y₀ - ((-A₀ : (ZMod p)ˣ) : ZMod p) * (m : ZMod p) ^ 2 :=
      fun m ↦ by
        dsimp only [b']; rw [hb2 m⁻¹]
        simp only [Units.val_inv_eq_inv_val, Units.val_neg, inv_inv]
        linear_combination x₀ * mul_inv_cancel₀ m.ne_zero
    exact caseB_parabola_branch1 hp hp5 b' (fun pt ↦ by rw [hlc_swap]; exact hno3' pt.swap)
      (-A₀) y₀ x₀ hb' (fun pt ↦ A pt.swap) (fun pt ↦ C pt.swap)
      (hasSuppA_swap hA_supp) (fun pt ↦ by rw [hlc_swap]; exact hC_supp' pt.swap)
      (hasAutocorr_swap hautocorr)

end Finset
