module

public import PaperLib.Combinatorics.Additive.ConvexSqueezing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Two-Set Difference Convex Expanders and Shift-Difference Curvature

This module deduces the two-set difference convex expander inequality
`min #X #Y ^ (5 / 2) / 256 ≤ #(4 • (X - Y).image f - 3 • (X - Y).image f)` on convex domains
`D : Set ℝ` and globally on `ℝ` from the three-shift convex expander squeezing bound, constructs
the global exponential-sum witness `f(x) = e^x + e^{2x}` satisfying the shift-difference curvature
condition for every triple `h₁ < h₂ < h₃`, and establishes the quadratic sharpness counterexample
`f(x) = x^2` on `(0, ∞)` showing that non-affineness of the shift-difference curve is necessary
for fifth-power product growth, all under standard Lean axioms.

## Main declarations

* `Finset.card_four_nsmul_sub_three_nsmul_image_sub_ge`: two-set difference convex expander bound
  on a convex domain `D : Set ℝ`.
* `Finset.card_four_nsmul_sub_three_nsmul_image_sub_ge_univ`: global `ℝ` specialization of the
  two-set difference convex expander bound.
* `Finset.exp_add_exp_two_mul_shift_diff_strictConvexOn`: global strict monotonicity, strict
  convexity, and explicit strictly convex shift-difference graph function `φ` for
  `f(x) = e^x + e^{2x}` across all triples `h₁ < h₂ < h₃`.
* `Finset.threeShift_expander_witness_exp_add_exp_two_mul`: concrete expansion bounds on
  `f(x) = e^x + e^{2x}` for `A = {0, 2, 4}` and `X = {0, 2, 4, 6}`.
* `Finset.exists_sq_threeShift_expander_lt_mul_pow_five`: quadratic counterexample `f(x) = x^2` on
  `(0, ∞)` demonstrating necessity of shift-difference curve non-affineness.

## References

* Oliver Roche-Newton, *A lower bound for the number of pinned angles determined by a Cartesian
  product set*, arXiv:2406.06206 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Two-Set Difference Convex Expander -/

section DifferenceExpander

private lemma threeShift_subset_four_nsmul_sub_three_nsmul {α : Type*} [DecidableEq α]
    [AddCommGroup α] {U V Z : Finset α} (hU : U ⊆ Z) (hV : V ⊆ Z) :
    2 • U - 2 • U + 2 • V - V ⊆ 4 • Z - 3 • Z := by
  intro w hw
  rcases Finset.mem_sub.mp hw with ⟨y, hy, d₁, hd₁, rfl⟩
  rcases Finset.mem_add.mp hy with ⟨x, hx, c₁, hc₁, rfl⟩
  rcases Finset.mem_sub.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  have h2U : 2 • U ⊆ 2 • Z := by rw [two_nsmul, two_nsmul]; exact Finset.add_subset_add hU hU
  have h2V : 2 • V ⊆ 2 • Z := by rw [two_nsmul, two_nsmul]; exact Finset.add_subset_add hV hV
  have h4 : a₁ + c₁ ∈ 4 • Z := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]
    exact Finset.add_mem_add (h2U ha₁) (h2V hc₁)
  have h3 : b₁ + d₁ ∈ 3 • Z := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]
    exact Finset.add_mem_add (h2U hb₁) (hV hd₁)
  rw [show a₁ - b₁ + c₁ - d₁ = (a₁ + c₁) - (b₁ + d₁) by abel]
  exact Finset.sub_mem_sub h4 h3

private lemma min_pow_five_le_of_gap_left {D : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hcurve : ∀ h₁ h₂ h₃ : ℝ, h₁ < h₂ → h₂ < h₃ →
      ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, (StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) ∧
        ∀ t : ℝ, t + h₁ ∈ D ∧ t + h₂ ∈ D ∧ t + h₃ ∈ D →
          f (t + h₂) - f (t + h₁) ∈ I ∧ f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    {P Q : Finset ℝ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p + q ∈ D)
    {i₀ : Fin (#P - 2)}
    (hu_Q : ∀ (j : ℕ) (hj : j + 2 < #Q),
      P.orderEmbOfFin rfl ⟨i₀.val + 2, by omega⟩ - P.orderEmbOfFin rfl ⟨i₀.val, by omega⟩ ≤
        Q.orderEmbOfFin rfl ⟨j + 2, hj⟩ - Q.orderEmbOfFin rfl ⟨j, by omega⟩) :
    (min #P #Q) ^ 5 ≤ 65536 * #(4 • (P + Q).image f - 3 • (P + Q).image f) ^ 2 := by
  let p := P.orderEmbOfFin rfl
  let q := Q.orderEmbOfFin rfl
  have hp_mem : ∀ i : Fin #P, p i ∈ P := Finset.orderEmbOfFin_mem P rfl
  have hq_mem : ∀ j : Fin #Q, q j ∈ Q := Finset.orderEmbOfFin_mem Q rfl
  let h₁ : ℝ := p ⟨i₀.val, by omega⟩
  let h₂ : ℝ := p ⟨i₀.val + 1, by omega⟩
  let h₃ : ℝ := p ⟨i₀.val + 2, by omega⟩
  have hh₁₂ : h₁ < h₂ := p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₀.val))
  have hh₂₃ : h₂ < h₃ := p.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i₀.val + 1)))
  have hmax_le : max (h₂ - h₁) (h₃ - h₂) ≤ h₃ - h₁ := by
    rw [max_le_iff]; constructor <;> linarith
  let mQ : ℕ := (#Q + 1) / 2
  let embQ : Fin mQ → ℝ := fun j ↦ q ⟨2 * j.val, by omega⟩
  have hembQ_inj : Function.Injective embQ := fun j₁ j₂ heq ↦ by
    have hfin := q.injective heq
    exact Fin.ext (by simp only [Fin.mk.injEq] at hfin; omega)
  let A : Finset ℝ := Finset.univ.image embQ
  have hcardA : #A = mQ := by rw [Finset.card_image_of_injective _ hembQ_inj, Finset.card_fin]
  have hkA : min #P #Q ≤ 2 * #A := by rw [hcardA]; have := min_le_right #P #Q; omega
  have hAD : ∀ a ∈ A, a + h₁ ∈ D ∧ a + h₂ ∈ D ∧ a + h₃ ∈ D := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    rw [add_comm _ h₁, add_comm _ h₂, add_comm _ h₃]
    exact ⟨hPQ _ (hp_mem _) _ (hq_mem _), hPQ _ (hp_mem _) _ (hq_mem _),
      hPQ _ (hp_mem _) _ (hq_mem _)⟩
  let Z : Finset ℝ := (P + Q).image f
  have hAZ : ∀ a ∈ A, f (a + h₁) ∈ Z ∧ f (a + h₂) ∈ Z ∧ f (a + h₃) ∈ Z := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    rw [add_comm _ h₁, add_comm _ h₂, add_comm _ h₃]
    exact ⟨Finset.mem_image_of_mem f (Finset.add_mem_add (hp_mem _) (hq_mem _)),
      Finset.mem_image_of_mem f (Finset.add_mem_add (hp_mem _) (hq_mem _)),
      Finset.mem_image_of_mem f (Finset.add_mem_add (hp_mem _) (hq_mem _))⟩
  have hpair : ∀ a ∈ A, ∀ b ∈ A, a < b → max (h₂ - h₁) (h₃ - h₂) ≤ b - a := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j₂, _, rfl⟩
    dsimp only [embQ] at hab ⊢
    have hj_lt : 2 * j₁.val < 2 * j₂.val := q.lt_iff_lt.mp hab
    have hj_step : 2 * j₁.val + 2 < #Q := by omega
    have hu_step : h₃ - h₁ ≤ q ⟨2 * j₁.val + 2, hj_step⟩ - q ⟨2 * j₁.val, by omega⟩ :=
      hu_Q (2 * j₁.val) hj_step
    have hq_mono : q ⟨2 * j₁.val + 2, hj_step⟩ ≤ q ⟨2 * j₂.val, by omega⟩ :=
      q.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  obtain ⟨I, φ, hφ, hIφ⟩ := hcurve h₁ h₂ h₃ hh₁₂ hh₂₃
  have hsp := forall_le_sub_orderEmbOfFin_iff.mpr hpair
  have hbd := card_threeShift_expander_ge_nat hf_mono hf_conv hφ hh₁₂ hh₂₃ hAD
    (fun a ha ↦ (hIφ a (hAD a ha)).1) (fun a ha ↦ (hIφ a (hAD a ha)).2) hsp
  let U₁ := A.image fun a ↦ f (a + h₁)
  let U₂ := A.image fun a ↦ f (a + h₂)
  let U₃ := A.image fun a ↦ f (a + h₃)
  have hS₁ : #(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) ≤ #(4 • Z - 3 • Z) := Finset.card_le_card
    (threeShift_subset_four_nsmul_sub_three_nsmul
      (Finset.image_subset_iff.mpr fun a ha ↦ (hAZ a ha).1)
      (Finset.image_subset_iff.mpr fun a ha ↦ (hAZ a ha).2.1))
  have hS₂ : #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) ≤ #(4 • Z - 3 • Z) := Finset.card_le_card
    (threeShift_subset_four_nsmul_sub_three_nsmul
      (Finset.image_subset_iff.mpr fun a ha ↦ (hAZ a ha).2.2)
      (Finset.image_subset_iff.mpr fun a ha ↦ (hAZ a ha).2.1))
  have hprod : #(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) ≤
      #(4 • Z - 3 • Z) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hS₁ hS₂
  have hk5 : (min #P #Q) ^ 5 ≤ 32 * #A ^ 5 := by
    calc (min #P #Q) ^ 5 ≤ (2 * #A) ^ 5 := Nat.pow_le_pow_left hkA 5
      _ = 32 * #A ^ 5 := by ring
  calc (min #P #Q) ^ 5 ≤ 32 * #A ^ 5 := hk5
    _ ≤ 32 * (1728 * (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂))) :=
      Nat.mul_le_mul_left 32 hbd
    _ ≤ 32 * (1728 * #(4 • Z - 3 • Z) ^ 2) :=
      Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left 1728 hprod)
    _ = 55296 * #(4 • Z - 3 • Z) ^ 2 := by ring
    _ ≤ 65536 * #(4 • Z - 3 • Z) ^ 2 := Nat.mul_le_mul_right _ (by omega)

/-- **Two-set difference convex expander bound**: let `f` be strictly increasing and strictly
convex on `D : Set ℝ`, and suppose that for every triple of shifts `h₁ < h₂ < h₃` the consecutive
shift differences on `{t | t + h₁ ∈ D ∧ t + h₂ ∈ D ∧ t + h₃ ∈ D}` satisfy
`f(t + h₃) - f(t + h₂) = φ(f(t + h₂) - f(t + h₁))` for some `φ` strictly convex or strictly
concave on a domain `I`. Then for all `X, Y : Finset ℝ` with `X - Y ⊆ D`,
`(min #X #Y : ℝ) ^ (5 / 2) / 256 ≤ #(4 • (X - Y).image f - 3 • (X - Y).image f)`. -/
theorem card_four_nsmul_sub_three_nsmul_image_sub_ge {D : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f D) (hf_conv : StrictConvexOn ℝ D f)
    (hcurve : ∀ h₁ h₂ h₃ : ℝ, h₁ < h₂ → h₂ < h₃ →
      ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, (StrictConvexOn ℝ I φ ∨ StrictConcaveOn ℝ I φ) ∧
        ∀ t : ℝ, t + h₁ ∈ D ∧ t + h₂ ∈ D ∧ t + h₃ ∈ D →
          f (t + h₂) - f (t + h₁) ∈ I ∧ f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    (X Y : Finset ℝ) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x - y ∈ D) :
    ((min #X #Y : ℝ) ^ (5 / 2 : ℝ)) / 256 ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) := by
  rw [← Nat.cast_min]
  let Z : Finset ℝ := (X - Y).image f
  let W : Finset ℝ := 4 • Z - 3 • Z
  let k : ℕ := min #X #Y
  change ((k : ℝ) ^ (5 / 2 : ℝ)) / 256 ≤ (#W : ℝ)
  rcases eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, Nat.cast_zero, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), zero_div]
    exact Nat.cast_nonneg _
  rcases lt_or_ge k 4 with hk_lt4 | hk4
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hk_pos.trans_le (min_le_left _ _))
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hk_pos.trans_le (min_le_right _ _))
    have hZ_ne : Z.Nonempty := ⟨f (x₀ - y₀), Finset.mem_image_of_mem f (Finset.sub_mem_sub hx₀ hy₀)⟩
    have hW_one : (1 : ℝ) ≤ (#W : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr (hZ_ne.nsmul.sub hZ_ne.nsmul))
    have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk_lt4.le
    have hrpow_le : (k : ℝ) ^ (5 / 2 : ℝ) ≤ 32 := by
      calc (k : ℝ) ^ (5 / 2 : ℝ) ≤ (4 : ℝ) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le4 (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (5 / 2 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℝ) * (5 / 2 : ℝ)) := (Real.rpow_mul zero_le_two 2 (5 / 2)).symm
        _ = 32 := by norm_num
    linarith
  have hm4 : 4 ≤ #X := hk4.trans (min_le_left _ _)
  let Y' : Finset ℝ := -Y
  have hcardY' : #Y' = #Y := Finset.card_neg Y
  have hn4 : 4 ≤ #Y' := by rw [hcardY']; exact hk4.trans (min_le_right _ _)
  have hXY' : ∀ x ∈ X, ∀ y' ∈ Y', x + y' ∈ D := by
    intro x hx y' hy'
    rcases Finset.mem_neg.mp hy' with ⟨y, hy, rfl⟩
    simpa only [sub_eq_add_neg] using hXY x hx y hy
  have hsum_eq : X + Y' = X - Y := (sub_eq_add_neg X Y).symm
  let GX : Finset ℝ := Finset.univ.image fun i : Fin (#X - 2) ↦
    X.orderEmbOfFin rfl ⟨i.val + 2, by omega⟩ - X.orderEmbOfFin rfl ⟨i.val, by omega⟩
  let GY' : Finset ℝ := Finset.univ.image fun j : Fin (#Y' - 2) ↦
    Y'.orderEmbOfFin rfl ⟨j.val + 2, by omega⟩ - Y'.orderEmbOfFin rfl ⟨j.val, by omega⟩
  have hGX_ne : GX.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (#X - 2)))⟩
  let G₂ : Finset ℝ := GX ∪ GY'
  let u : ℝ := G₂.min' (hGX_ne.mono Finset.subset_union_left)
  have hu_le_X : ∀ (i : ℕ) (hi : i + 2 < #X),
      u ≤ X.orderEmbOfFin rfl ⟨i + 2, hi⟩ - X.orderEmbOfFin rfl ⟨i, by omega⟩ := fun i hi ↦
    Finset.min'_le G₂ _ (Finset.subset_union_left
      (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, by omega⟩ : Fin (#X - 2)))))
  have hu_le_Y' : ∀ (j : ℕ) (hj : j + 2 < #Y'),
      u ≤ Y'.orderEmbOfFin rfl ⟨j + 2, hj⟩ - Y'.orderEmbOfFin rfl ⟨j, by omega⟩ := fun j hj ↦
    Finset.min'_le G₂ _ (Finset.subset_union_right
      (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨j, by omega⟩ : Fin (#Y' - 2)))))
  have hk5_le : k ^ 5 ≤ 65536 * #W ^ 2 := by
    rcases Finset.mem_union.mp (Finset.min'_mem G₂ _) with huX | huY'
    · rcases Finset.mem_image.mp huX with ⟨i₀, _, hu_eq⟩
      have h := min_pow_five_le_of_gap_left hf_mono hf_conv hcurve hXY' (i₀ := i₀)
        (fun j hj ↦ hu_eq ▸ hu_le_Y' j hj)
      simpa only [hcardY', hsum_eq, k, Z, W] using h
    · rcases Finset.mem_image.mp huY' with ⟨j₀, _, hu_eq⟩
      have hY'X : ∀ y' ∈ Y', ∀ x ∈ X, y' + x ∈ D := fun y' hy' x hx ↦
        add_comm y' x ▸ hXY' x hx y' hy'
      have h := min_pow_five_le_of_gap_left hf_mono hf_conv hcurve hY'X (i₀ := j₀)
        (fun i hi ↦ hu_eq ▸ hu_le_X i hi)
      rwa [min_comm, hcardY', add_comm Y' X, hsum_eq] at h
  have hk5_real : (k : ℝ) ^ 5 ≤ (256 * (#W : ℝ)) ^ 2 := by
    have hcast : (k : ℝ) ^ 5 ≤ 65536 * (#W : ℝ) ^ 2 := by exact_mod_cast hk5_le
    linarith
  have hrpow_sq : ((k : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg k) (5 / 2 : ℝ),
    show (0 : ℝ) ≤ 256 * (#W : ℝ) by positivity]

/-- Global `ℝ` specialization of `Finset.card_four_nsmul_sub_three_nsmul_image_sub_ge` when
`f : ℝ → ℝ` is strictly increasing and strictly convex on `ℝ` and every triple `h₁ < h₂ < h₃`
admits a strictly convex or strictly concave graph function `φ` on the shift-difference range. -/
theorem card_four_nsmul_sub_three_nsmul_image_sub_ge_univ {f : ℝ → ℝ}
    (hf_mono : StrictMono f) (hf_conv : StrictConvexOn ℝ Set.univ f)
    (hcurve : ∀ h₁ h₂ h₃ : ℝ, h₁ < h₂ → h₂ < h₃ →
      ∃ φ : ℝ → ℝ,
        (StrictConvexOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ ∨
          StrictConcaveOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ) ∧
        ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)))
    (X Y : Finset ℝ) :
    ((min #X #Y : ℝ) ^ (5 / 2 : ℝ)) / 256 ≤
      (#(4 • (X - Y).image f - 3 • (X - Y).image f) : ℝ) :=
  card_four_nsmul_sub_three_nsmul_image_sub_ge (hf_mono.strictMonoOn Set.univ) hf_conv
    (fun h₁ h₂ h₃ hh₁₂ hh₂₃ ↦ by
      obtain ⟨φ, hφ, hgr⟩ := hcurve h₁ h₂ h₃ hh₁₂ hh₂₃
      exact ⟨_, φ, hφ, fun t _ ↦ ⟨⟨t, rfl⟩, hgr t⟩⟩)
    X Y (fun _ _ _ _ ↦ trivial)

end DifferenceExpander

/-! ### Non-Vacuity Witnesses and Sharpness Counterexample -/

section Witnesses

/-- The function `f(x) = e^x + e^{2x}` is globally strictly increasing and strictly convex on `ℝ`,
and for every triple of shifts `h₁ < h₂ < h₃` its consecutive shift-difference range equals
`(0, ∞)` and carries an explicit strictly convex graph function `φ`. -/
theorem exp_add_exp_two_mul_shift_diff_strictConvexOn :
    let f : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (2 * x)
    StrictMono f ∧ StrictConvexOn ℝ Set.univ f ∧
      ∀ h₁ h₂ h₃ : ℝ, h₁ < h₂ → h₂ < h₃ →
        Set.range (fun t ↦ f (t + h₂) - f (t + h₁)) = Set.Ioi 0 ∧
          ∃ φ : ℝ → ℝ, StrictConvexOn ℝ (Set.range fun t ↦ f (t + h₂) - f (t + h₁)) φ ∧
            ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)) := by
  intro f
  have hf_mono : StrictMono f := fun x y hxy ↦
    add_lt_add (Real.exp_lt_exp.mpr hxy) (Real.exp_lt_exp.mpr (by linarith))
  have hf_conv : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have h1 := strictConvexOn_exp.2 trivial trivial hxy hα hβ hαβ
    have h2 := strictConvexOn_exp.2 (x := 2 * x) (y := 2 * y) trivial trivial
      (fun h ↦ hxy (by linarith)) hα hβ hαβ
    simp only [smul_eq_mul] at h1 h2
    rw [show 2 * (α * x + β * y) = α * (2 * x) + β * (2 * y) by ring]
    linarith
  refine ⟨hf_mono, hf_conv, fun h₁ h₂ h₃ hh₁₂ hh₂₃ ↦ ?_⟩
  let a₁ : ℝ := Real.exp h₂ - Real.exp h₁
  let b₁ : ℝ := Real.exp (2 * h₂) - Real.exp (2 * h₁)
  let a₂ : ℝ := Real.exp h₃ - Real.exp h₂
  let b₂ : ℝ := Real.exp (2 * h₃) - Real.exp (2 * h₂)
  have ha₁ : 0 < a₁ := sub_pos.mpr (Real.exp_lt_exp.mpr hh₁₂)
  have hb₁ : 0 < b₁ := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have ha₂ : 0 < a₂ := sub_pos.mpr (Real.exp_lt_exp.mpr hh₂₃)
  have hexp_sq : ∀ r : ℝ, Real.exp (2 * r) = Real.exp r ^ 2 := fun r ↦ by
    rw [two_mul, Real.exp_add, sq]
  have hf_diff₁ : ∀ t : ℝ, f (t + h₂) - f (t + h₁) = a₁ * Real.exp t + b₁ * Real.exp t ^ 2 :=
    fun t ↦ by simp only [f, a₁, b₁, Real.exp_add, hexp_sq]; ring
  have hf_diff₂ : ∀ t : ℝ, f (t + h₃) - f (t + h₂) = a₂ * Real.exp t + b₂ * Real.exp t ^ 2 :=
    fun t ↦ by simp only [f, a₂, b₂, Real.exp_add, hexp_sq]; ring
  have hrange : Set.range (fun t ↦ f (t + h₂) - f (t + h₁)) = Set.Ioi 0 := by
    ext x; simp only [Set.mem_range, Set.mem_Ioi]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ (hf_diff₁ t).symm ▸ by positivity, fun hx ↦ ?_⟩
    let disc : ℝ := a₁ ^ 2 + 4 * b₁ * x
    have ha₁_lt : a₁ < √disc := by
      rw [← Real.sqrt_sq ha₁.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg a₁) (by dsimp only [disc]; nlinarith)
    let z : ℝ := (-a₁ + √disc) / (2 * b₁)
    have hz_pos : 0 < z := div_pos (by linarith) (by positivity)
    refine ⟨Real.log z, ?_⟩
    rw [hf_diff₁, Real.exp_log hz_pos]
    have hcalc : a₁ * z + b₁ * z ^ 2 = (√disc ^ 2 - a₁ ^ 2) / (4 * b₁) := by
      dsimp only [z]; field_simp; ring
    rw [hcalc, Real.sq_sqrt (by dsimp only [disc]; positivity)]
    dsimp only [disc]; field_simp; ring
  let c : ℝ := (a₂ - a₁ * b₂ / b₁) / (2 * b₁)
  have hc_neg : c < 0 := by
    have hb₁_fac : b₁ = a₁ * (Real.exp h₂ + Real.exp h₁) := by
      dsimp only [a₁, b₁]; rw [hexp_sq, hexp_sq]; ring
    have hb₂_fac : b₂ = a₂ * (Real.exp h₃ + Real.exp h₂) := by
      dsimp only [a₂, b₂]; rw [hexp_sq, hexp_sq]; ring
    have hsum_pos : 0 < Real.exp h₂ + Real.exp h₁ := by positivity
    have hnum_eq : a₂ - a₁ * b₂ / b₁ =
        a₂ * (Real.exp h₁ - Real.exp h₃) / (Real.exp h₂ + Real.exp h₁) := by
      rw [hb₁_fac, hb₂_fac]; field_simp [ha₁.ne', hsum_pos.ne']; ring
    have hlt13 : Real.exp h₁ < Real.exp h₃ := Real.exp_lt_exp.mpr (hh₁₂.trans hh₂₃)
    have hnum_neg : a₂ - a₁ * b₂ / b₁ < 0 := hnum_eq ▸
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha₂ (by linarith)) hsum_pos
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  let φ : ℝ → ℝ := fun x ↦
    (b₂ / b₁) * x + (a₂ - a₁ * b₂ / b₁) * ((-a₁ + √(a₁ ^ 2 + 4 * b₁ * x)) / (2 * b₁))
  have hφ_conv : StrictConvexOn ℝ (Set.Ioi 0) φ := by
    refine ⟨convex_Ioi 0, fun u hu v hv huv α β hα hβ hαβ ↦ ?_⟩
    rw [Set.mem_Ioi] at hu hv
    simp only [smul_eq_mul]
    let gu : ℝ := a₁ ^ 2 + 4 * b₁ * u
    let gv : ℝ := a₁ ^ 2 + 4 * b₁ * v
    have hgu_mem : gu ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by dsimp only [gu]; positivity)
    have hgv_mem : gv ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by dsimp only [gv]; positivity)
    have hguv : gu ≠ gv := fun heq ↦ huv (by dsimp only [gu, gv] at heq; nlinarith)
    have hsqrt := @Real.strictConcaveOn_sqrt.2 gu hgu_mem gv hgv_mem hguv α β hα hβ hαβ
    simp only [smul_eq_mul] at hsqrt
    have hcomb : α * gu + β * gv = a₁ ^ 2 + 4 * b₁ * (α * u + β * v) := by
      calc α * gu + β * gv = (α + β) * a₁ ^ 2 + 4 * b₁ * (α * u + β * v) := by
            dsimp only [gu, gv]; ring
        _ = a₁ ^ 2 + 4 * b₁ * (α * u + β * v) := by rw [hαβ, one_mul]
    rw [hcomb] at hsqrt
    have hmul_lt := mul_lt_mul_of_neg_left hsqrt hc_neg
    have hφ_eq : ∀ w : ℝ, φ w = (b₂ / b₁) * w - c * a₁ + c * √(a₁ ^ 2 + 4 * b₁ * w) :=
      fun w ↦ by dsimp only [φ, c]; ring
    rw [hφ_eq, hφ_eq, hφ_eq]
    have haff : (b₂ / b₁) * (α * u + β * v) - c * a₁ =
        α * ((b₂ / b₁) * u - c * a₁) + β * ((b₂ / b₁) * v - c * a₁) := by
      calc (b₂ / b₁) * (α * u + β * v) - c * a₁
          = (b₂ / b₁) * (α * u + β * v) - (α + β) * (c * a₁) := by rw [hαβ, one_mul]
        _ = α * ((b₂ / b₁) * u - c * a₁) + β * ((b₂ / b₁) * v - c * a₁) := by ring
    linarith
  have hφ_graph : ∀ t : ℝ, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)) := fun t ↦ by
    rw [hf_diff₁ t, hf_diff₂ t]
    have hpos : 0 ≤ a₁ + 2 * b₁ * Real.exp t := by positivity
    dsimp only [φ]
    rw [show a₁ ^ 2 + 4 * b₁ * (a₁ * Real.exp t + b₁ * Real.exp t ^ 2) =
      (a₁ + 2 * b₁ * Real.exp t) ^ 2 by ring, Real.sqrt_sq hpos]
    field_simp [hb₁.ne']; ring
  exact ⟨hrange, φ, hrange ▸ hφ_conv, hφ_graph⟩

/-- Concrete non-vacuity witness for the three-shift and two-set difference convex expander
theorems: on `f(x) = e^x + e^{2x}` with shifts `(0, 1, 2)`, `A = {0, 2, 4}` (`#A = 3 ≥ 2`), and
`X = Y = {0, 2, 4, 6}` (`min #X #Y = 4`), all hypotheses hold actively and yield the concrete
expansion bounds `243 ≤ 1728 * (#S₁ * #S₂)` and
`1 / 8 ≤ #(4 • (X - Y).image f - 3 • (X - Y).image f)`. -/
theorem threeShift_expander_witness_exp_add_exp_two_mul :
    let f : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (2 * x)
    let A : Finset ℝ := {0, 2, 4}
    let U₁ := A.image fun a ↦ f (a + 0)
    let U₂ := A.image fun a ↦ f (a + 1)
    let U₃ := A.image fun a ↦ f (a + 2)
    let X : Finset ℝ := {0, 2, 4, 6}
    #A = 3 ∧
      243 ≤ 1728 * (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)) ∧
      (1 / 8 : ℝ) ≤ (#(4 • (X - X).image f - 3 • (X - X).image f) : ℝ) := by
  intro f A U₁ U₂ U₃ X
  obtain ⟨hf_mono, hf_conv, hshift⟩ := exp_add_exp_two_mul_shift_diff_strictConvexOn
  have hcardA : #A = 3 := by
    have hA_eq : A = ({0, 2, 4} : Finset ℕ).image (Nat.cast : ℕ → ℝ) := by
      ext x; simp only [A, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, by norm_num⟩
        · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨4, Or.inr (Or.inr rfl), by norm_num⟩
      · rintro ⟨k, rfl | rfl | rfl, rfl⟩ <;> norm_num
    rw [hA_eq, Finset.card_image_of_injective _ Nat.cast_injective]; decide
  have hsp : ∀ (i : ℕ) (hi : i + 1 < #A),
      max ((1 : ℝ) - 0) (2 - 1) ≤
        A.orderEmbOfFin rfl ⟨i + 1, hi⟩ - A.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    rw [forall_le_sub_orderEmbOfFin_iff]
    intro a ha b hb hab
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hmax : max ((1 : ℝ) - 0) (2 - 1) = 1 := by norm_num
    rw [hmax]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> linarith
  obtain ⟨_, φ, hφ, hgr⟩ := hshift 0 1 2 zero_lt_one one_lt_two
  have hbd := card_threeShift_expander_ge_nat_univ hf_mono hf_conv (Or.inl hφ)
    zero_lt_one one_lt_two hgr hsp
  rw [hcardA, show 3 ^ 5 = 243 by decide] at hbd
  have hcardX : #X = 4 := by
    have hX_eq : X = ({0, 2, 4, 6} : Finset ℕ).image (Nat.cast : ℕ → ℝ) := by
      ext x; simp only [X, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, by norm_num⟩
        · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
        · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
      · rintro ⟨k, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
    rw [hX_eq, Finset.card_image_of_injective _ Nat.cast_injective]; decide
  have hdiff := card_four_nsmul_sub_three_nsmul_image_sub_ge_univ hf_mono hf_conv
    (fun h₁ h₂ h₃ hh₁₂ hh₂₃ ↦ by
      obtain ⟨_, ψ, hψ, hψ_gr⟩ := hshift h₁ h₂ h₃ hh₁₂ hh₂₃
      exact ⟨ψ, Or.inl hψ, hψ_gr⟩) X X
  rw [min_self, hcardX] at hdiff
  have hrpow4 : ((4 : ℕ) : ℝ) ^ (5 / 2 : ℝ) / 256 = 1 / 8 := by
    calc ((4 : ℕ) : ℝ) ^ (5 / 2 : ℝ) / 256
        = ((2 : ℝ) ^ (2 : ℝ)) ^ (5 / 2 : ℝ) / 256 := by norm_num
      _ = (2 : ℝ) ^ ((2 : ℝ) * (5 / 2 : ℝ)) / 256 := by rw [← Real.rpow_mul zero_le_two]
      _ = 1 / 8 := by norm_num
  rw [hrpow4] at hdiff
  exact ⟨hcardA, hbd, hdiff⟩

/-- **Hypothesis-sharpness counterexample (`f(x) = x ^ 2` on `(0, ∞)`)**: the quadratic function
`f(x) = x ^ 2` is strictly increasing and strictly convex on `D = (0, ∞)`, and for every `N : ℕ`
the even-integer set `A_N = {2, 4, ..., 2N}` has cardinality `N`, satisfies `a + h_r ∈ D` for
`(h₁, h₂, h₃) = (0, 1, 2)`, and meets the spacing condition `max (1 - 0) (2 - 1) ≤ a_{i+1} - a_i`;
yet its shift-difference curve is affine (no `φ` strictly convex or strictly concave on `(1, ∞)`
satisfies `(t + 2)^2 - (t + 1)^2 = φ((t + 1)^2 - t^2)` for all `t > 0`), and for every `c > 0`
there exists `N ≥ 1` such that `(#S₁ : ℝ) * (#S₂ : ℝ) < c * (#A_N : ℝ) ^ 5`. -/
theorem exists_sq_threeShift_expander_lt_mul_pow_five :
    let D : Set ℝ := Set.Ioi 0
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let AN : ℕ → Finset ℝ := fun N ↦ (Finset.Icc 1 N).image fun k : ℕ ↦ (2 * (k : ℝ))
    StrictMonoOn f D ∧ StrictConvexOn ℝ D f ∧
      (∀ N : ℕ, #(AN N) = N ∧ (∀ a ∈ AN N, a + 0 ∈ D ∧ a + 1 ∈ D ∧ a + 2 ∈ D) ∧
        ∀ (i : ℕ) (hi : i + 1 < #(AN N)),
          max ((1 : ℝ) - 0) (2 - 1) ≤
            (AN N).orderEmbOfFin rfl ⟨i + 1, hi⟩ -
              (AN N).orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      (¬ ∃ φ : ℝ → ℝ, (StrictConvexOn ℝ (Set.Ioi 1) φ ∨ StrictConcaveOn ℝ (Set.Ioi 1) φ) ∧
        ∀ t ∈ D, f (t + 2) - f (t + 1) = φ (f (t + 1) - f t)) ∧
      ∀ c : ℝ, 0 < c → ∃ N : ℕ, 1 ≤ N ∧
        let U₁ := (AN N).image fun a ↦ f (a + 0)
        let U₂ := (AN N).image fun a ↦ f (a + 1)
        let U₃ := (AN N).image fun a ↦ f (a + 2)
        (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) <
          c * (#(AN N) : ℝ) ^ 5 := by
  intro D f AN
  have hf_mono : StrictMonoOn f D := fun x hx y hy hxy ↦ by
    rw [Set.mem_Ioi] at hx hy; dsimp only [f]; nlinarith
  have hf_conv : StrictConvexOn ℝ D f := by
    refine ⟨convex_Ioi 0, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hpos : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : α * x ^ 2 + β * y ^ 2 - (α * x + β * y) ^ 2 = α * β * (x - y) ^ 2 := by
      calc α * x ^ 2 + β * y ^ 2 - (α * x + β * y) ^ 2
          = (α + β) * (α * x ^ 2 + β * y ^ 2) - (α * x + β * y) ^ 2 := by rw [hαβ, one_mul]
        _ = α * β * (x - y) ^ 2 := by ring
    linarith
  have hAN_props : ∀ N : ℕ, #(AN N) = N ∧ (∀ a ∈ AN N, a + 0 ∈ D ∧ a + 1 ∈ D ∧ a + 2 ∈ D) ∧
      ∀ (i : ℕ) (hi : i + 1 < #(AN N)),
        max ((1 : ℝ) - 0) (2 - 1) ≤
          (AN N).orderEmbOfFin rfl ⟨i + 1, hi⟩ -
            (AN N).orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩ := fun N ↦ by
    have hinj : Function.Injective (fun k : ℕ ↦ (2 * (k : ℝ))) := fun k₁ k₂ h ↦
      Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
    have hcard : #(AN N) = N := by
      dsimp only [AN]; rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
    refine ⟨hcard, fun a ha ↦ ?_, forall_le_sub_orderEmbOfFin_iff.mpr fun a ha b hb hab ↦ ?_⟩
    · rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [D, Set.mem_Ioi]; exact ⟨by linarith, by linarith, by linarith⟩
    · rcases Finset.mem_image.mp ha with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨k₂, _, rfl⟩
      have hk_lt : k₁ < k₂ := Nat.cast_lt.mp (by linarith : (k₁ : ℝ) < (k₂ : ℝ))
      have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk_lt
      rw [show max ((1 : ℝ) - 0) (2 - 1) = 1 by norm_num]; linarith
  have hno_φ : ¬ ∃ φ : ℝ → ℝ, (StrictConvexOn ℝ (Set.Ioi 1) φ ∨ StrictConcaveOn ℝ (Set.Ioi 1) φ) ∧
      ∀ t ∈ D, f (t + 2) - f (t + 1) = φ (f (t + 1) - f t) := by
    rintro ⟨φ, hφ, hgr⟩
    have h2 : φ 2 = 4 := by
      have h := hgr (1 / 2) (Set.mem_Ioi.mpr (by norm_num))
      dsimp only [f] at h; norm_num at h; exact h.symm
    have h3 : φ 3 = 5 := by
      have h := hgr 1 (Set.mem_Ioi.mpr (by norm_num))
      dsimp only [f] at h; norm_num at h; exact h.symm
    have h4 : φ 4 = 6 := by
      have h := hgr (3 / 2) (Set.mem_Ioi.mpr (by norm_num))
      dsimp only [f] at h; norm_num at h; exact h.symm
    have h2_mem : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by norm_num)
    have h4_mem : (4 : ℝ) ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by norm_num)
    rcases hφ with hconv | hconc
    · have hmid := @hconv.2 2 h2_mem 4 h4_mem (by norm_num) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 4 = 3 by norm_num, h2, h3, h4] at hmid; linarith
    · have hmid := @hconc.2 2 h2_mem 4 h4_mem (by norm_num) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 4 = 3 by norm_num, h2, h3, h4] at hmid; linarith
  refine ⟨hf_mono, hf_conv, hAN_props, hno_φ, fun c hc ↦ ?_⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (12769 / c))
  have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_left 1 (12769 / c)).trans_lt hN_gt).le
  have hdiv_lt : 12769 / c < (N : ℝ) := (le_max_right 1 (12769 / c)).trans_lt hN_gt
  refine ⟨N, hN1, ?_⟩
  intro U₁ U₂ U₃
  let B : ℤ := ((2 * N + 2) ^ 2 : ℕ)
  let box₀ : Finset ℝ := (Finset.Icc (0 : ℤ) B).image (Int.cast : ℤ → ℝ)
  have hU_sub : ∀ r : ℕ, r ≤ 2 → ((AN N).image fun a ↦ f (a + (r : ℝ))) ⊆ box₀ := by
    intro r hr x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    let m : ℕ := (2 * k + r) ^ 2
    have hm_le : m ≤ (2 * N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine Finset.mem_image.mpr ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by positivity, ?_⟩, ?_⟩
    · dsimp only [B]; exact_mod_cast hm_le
    · dsimp only [f, m]; push_cast; ring
  let boxS : Finset ℝ := (Finset.Icc (-3 * B) (4 * B)).image (Int.cast : ℤ → ℝ)
  have hbox_comb : 2 • box₀ - 2 • box₀ + 2 • box₀ - box₀ ⊆ boxS := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨y, hy, v₃, hv₃, rfl⟩
    rcases Finset.mem_add.mp hy with ⟨x, hx, vv, hvv, rfl⟩
    rcases Finset.mem_sub.mp hx with ⟨uu₁, huu₁, uu₂, huu₂, rfl⟩
    rw [two_nsmul] at huu₁ huu₂ hvv
    rcases Finset.mem_add.mp huu₁ with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Finset.mem_add.mp huu₂ with ⟨u₃, hu₃, u₄, hu₄, rfl⟩
    rcases Finset.mem_add.mp hvv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Finset.mem_image.mp hu₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨z₂, hz₂, rfl⟩
    rcases Finset.mem_image.mp hu₃ with ⟨z₃, hz₃, rfl⟩
    rcases Finset.mem_image.mp hu₄ with ⟨z₄, hz₄, rfl⟩
    rcases Finset.mem_image.mp hv₁ with ⟨z₅, hz₅, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨z₆, hz₆, rfl⟩
    rcases Finset.mem_image.mp hv₃ with ⟨z₇, hz₇, rfl⟩
    rw [Finset.mem_Icc] at hz₁ hz₂ hz₃ hz₄ hz₅ hz₆ hz₇
    exact Finset.mem_image.mpr ⟨(z₁ + z₂) - (z₃ + z₄) + (z₅ + z₆) - z₇,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
  have hmono_comb : ∀ {V₁ V₂ : Finset ℝ}, V₁ ⊆ box₀ → V₂ ⊆ box₀ →
      #(2 • V₁ - 2 • V₁ + 2 • V₂ - V₂) ≤ #boxS := fun hV₁ hV₂ ↦ by
    refine Finset.card_le_card (Subset.trans ?_ hbox_comb)
    refine Finset.sub_subset_sub (Finset.add_subset_add (Finset.sub_subset_sub ?_ ?_) ?_) hV₂
    · rw [two_nsmul, two_nsmul]; exact Finset.add_subset_add hV₁ hV₁
    · rw [two_nsmul, two_nsmul]; exact Finset.add_subset_add hV₁ hV₁
    · rw [two_nsmul, two_nsmul]; exact Finset.add_subset_add hV₂ hV₂
  have hboxS_card : #boxS ≤ 113 * N ^ 2 := by
    have hcard_eq : #boxS = (4 * B + 1 - (-3 * B)).toNat := by
      dsimp only [boxS]; rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    have hZ_le : 4 * B + 1 - (-3 * B) ≤ ((113 * N ^ 2 : ℕ) : ℤ) := by
      dsimp only [B]; push_cast; nlinarith
    rw [hcard_eq]
    exact (Int.toNat_le).mpr hZ_le
  have hU₁_sub : U₁ ⊆ box₀ := by simpa only [Nat.cast_zero, U₁] using hU_sub 0 (by omega)
  have hU₂_sub : U₂ ⊆ box₀ := by simpa only [Nat.cast_one, U₂] using hU_sub 1 (by omega)
  have hU₃_sub : U₃ ⊆ box₀ := by simpa only [Nat.cast_ofNat, U₃] using hU_sub 2 (by omega)
  have hprod_nat : #(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) ≤
      12769 * N ^ 4 := by
    calc #(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂)
        ≤ (113 * N ^ 2) * (113 * N ^ 2) := Nat.mul_le_mul
          ((hmono_comb hU₁_sub hU₂_sub).trans hboxS_card)
          ((hmono_comb hU₃_sub hU₂_sub).trans hboxS_card)
      _ = 12769 * N ^ 4 := by ring
  have hprod_real :
      (#(2 • U₁ - 2 • U₁ + 2 • U₂ - U₂) : ℝ) * #(2 • U₃ - 2 • U₃ + 2 • U₂ - U₂) ≤
        12769 * (N : ℝ) ^ 4 := by exact_mod_cast hprod_nat
  have hcN : 12769 < c * (N : ℝ) := by linarith [(div_lt_iff₀ hc).mp hdiv_lt]
  have hstrict : 12769 * (N : ℝ) ^ 4 < c * (N : ℝ) ^ 5 := by
    calc 12769 * (N : ℝ) ^ 4
        < (c * (N : ℝ)) * (N : ℝ) ^ 4 := mul_lt_mul_of_pos_right hcN (pow_pos (by positivity) 4)
      _ = c * (N : ℝ) ^ 5 := by ring
  rw [(hAN_props N).1]
  exact hprod_real.trans_lt hstrict

end Witnesses

end Finset
