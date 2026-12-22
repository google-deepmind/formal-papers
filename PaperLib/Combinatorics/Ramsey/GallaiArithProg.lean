module

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gallai--van der Waerden Numbers and Rainbow Arithmetic Progressions

This module develops the finitary Ramsey theory of rainbow and monochromatic arithmetic
progressions (Gallai--van der Waerden theory) on initial intervals `Fin N` and `{1, ..., N}`:

1. **Rainbow and Gallai arithmetic progressions**: Positive-step rainbow arithmetic progressions
   (`Nat.HasRainbowArithProg`) and rainbow-or-monochromatic Gallai progressions
   (`Nat.HasGallaiArithProg`), with monotonicity, heredity along `Fin.castLE`, injectivity and
   surjectivity criteria, palette and reversal invariance, `Nat.finEquivIccOne` transfer, and
   explicit `3`-term and `4`-term characterizations.
2. **Exact and non-exact Gallai--van der Waerden numbers**: The surjective progression property
   (`Nat.IsExactGallaiArithProg`), its tail threshold (`Nat.IsGallaiArithProgThreshold`), the exact
   Gallai--van der Waerden number (`Nat.gallaiVanDerWaerden`), and the non-exact counterparts
   (`Nat.IsGallaiArithProg`, `Nat.nonExactGallaiVanDerWaerden`), with finiteness via
   `Nat.vanDerWaerden`, threshold equivalences, and comparison bounds.
3. **Restriction and color-image factorization**: Factoring `c : Fin N → κ` through its color
   image as `e ∘ f` (`f` surjective, `e` injective), prefix restriction principles lifting exact
   Gallai properties from `Fin m` to `Fin n`, and exact-vs-non-exact equivalence.
4. **Small exact evaluations and separation witnesses**: Exact values
   `Nat.gallaiVanDerWaerden 1 k l = max 1 l` (`2 ≤ k`), `Nat.gallaiVanDerWaerden 1 3 3 = 3`, and
   `Nat.gallaiVanDerWaerden 2 3 3 = 9`, plus nontrivial positive and negative witnesses.

## Main declarations

- `Nat.HasRainbowArithProg`, `Nat.HasGallaiArithProg`: rainbow and Gallai positive-step arithmetic
  progressions on `Fin N`, with `_def`/`_iff`, monotonicity, heredity, invariance, and `3`/`4`-term
  characterizations.
- `Nat.IsExactGallaiArithProg`, `Nat.IsGallaiArithProgThreshold`, `Nat.gallaiVanDerWaerden`,
  `Nat.IsGallaiArithProg`, `Nat.nonExactGallaiVanDerWaerden`: exact and non-exact Gallai--van der
  Waerden predicates, threshold numbers, finiteness, and van der Waerden bounds.
- `Nat.exists_surjective_factor`, `Nat.exists_surjective_factor_fin_le`,
  `Nat.hasGallaiArithProg_of_restrict_card_le`, `Nat.hasGallaiArithProg_of_restrict_exact`,
  `Nat.isExactGallaiArithProg_of_restrict_le`, `Nat.isGallaiArithProg_iff_forall_le_isExact`:
  color-image factorization and prefix restriction theorems.
- `Nat.gallaiVanDerWaerden_one_left`, `Nat.gallaiVanDerWaerden_one_three_three`,
  `Nat.gallaiVanDerWaerden_two_three_three`: small exact evaluations and separation witnesses.

## References

* Yuan Si, *Complete Determination of the Gallai--van der Waerden Number
  \(\mathrm{GW}(r;3,3)\)*, arXiv:2610.30711 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Rainbow arithmetic progressions and Gallai arithmetic progressions -/

section RainbowAndGallai

variable {κ κ' : Type*}

/-- A coloring `c : Fin N → κ` admits a rainbow positive-step `k`-term arithmetic progression if
there exist `a, d : ℕ` with `0 < d` such that `a + u * d < N` for all `u < k` and the colors
`c ⟨a + u * d, _⟩` are pairwise distinct for `u < k`. -/
def HasRainbowArithProg (N k : ℕ) (c : Fin N → κ) : Prop :=
  ∃ (a d : ℕ), 0 < d ∧ ∃ h : (∀ u : ℕ, u < k → a + u * d < N),
    ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
      c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂

theorem hasRainbowArithProg_def (N k : ℕ) (c : Fin N → κ) :
    HasRainbowArithProg N k c =
      (∃ (a d : ℕ), 0 < d ∧ ∃ h : (∀ u : ℕ, u < k → a + u * d < N),
        ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
          c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂) := rfl

@[simp, grind =] theorem hasRainbowArithProg_iff {N k : ℕ} {c : Fin N → κ} :
    HasRainbowArithProg N k c ↔
      ∃ (a d : ℕ), 0 < d ∧ ∃ h : (∀ u : ℕ, u < k → a + u * d < N),
        ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
          c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂ := Iff.rfl

theorem not_hasRainbowArithProg_iff {N k : ℕ} {c : Fin N → κ} :
    ¬ HasRainbowArithProg N k c ↔
      ∀ (a d : ℕ), 0 < d → ∀ h : (∀ u : ℕ, u < k → a + u * d < N),
        ∃ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
          c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ ∧ u₁ ≠ u₂ := by
  rw [hasRainbowArithProg_iff]; push Not; rfl

/-- A zero-length target vacuously witnesses `Nat.HasRainbowArithProg` on any `Fin N`. -/
theorem HasRainbowArithProg.of_zero {N k : ℕ} {c : Fin N → κ} (hk : k = 0) :
    HasRainbowArithProg N k c :=
  ⟨0, 1, Nat.zero_lt_one, fun _ hu ↦ absurd (hk ▸ hu) (Nat.not_lt_zero _),
    fun _ _ hu₁ _ _ ↦ absurd (hk ▸ hu₁) (Nat.not_lt_zero _)⟩

/-- A single point `x : Fin N` witnesses `Nat.HasRainbowArithProg` whenever `k ≤ 1`. -/
theorem HasRainbowArithProg.of_one {N k : ℕ} {c : Fin N → κ} (x : Fin N) (hk : k ≤ 1) :
    HasRainbowArithProg N k c := by
  refine ⟨x.val, 1, Nat.zero_lt_one, fun u hu ↦ ?_, fun u₁ u₂ hu₁ hu₂ _ ↦ by omega⟩
  obtain rfl : u = 0 := by omega
  simp

/-- Truncating the progression length preserves `Nat.HasRainbowArithProg`. -/
theorem HasRainbowArithProg.mono_length {N k₁ k₂ : ℕ} {c : Fin N → κ} (hk : k₁ ≤ k₂)
    (h : HasRainbowArithProg N k₂ c) : HasRainbowArithProg N k₁ c := by
  rcases h with ⟨a, d, hd, hlt, hinj⟩
  exact ⟨a, d, hd, fun u hu ↦ hlt u (lt_of_lt_of_le hu hk),
    fun u₁ u₂ hu₁ hu₂ heq ↦ hinj u₁ u₂ (lt_of_lt_of_le hu₁ hk) (lt_of_lt_of_le hu₂ hk) heq⟩

/-- Upward persistence of `Nat.HasRainbowArithProg` along `Fin.castLE hMN : Fin M → Fin N`. -/
theorem HasRainbowArithProg.of_castLE {M N k : ℕ} {c : Fin N → κ} (hMN : M ≤ N)
    (h : HasRainbowArithProg M k (fun x ↦ c (Fin.castLE hMN x))) : HasRainbowArithProg N k c := by
  rcases h with ⟨a, d, hd, hlt, hinj⟩
  exact ⟨a, d, hd, fun u hu ↦ lt_of_lt_of_le (hlt u hu) hMN,
    fun u₁ u₂ hu₁ hu₂ heq ↦ hinj u₁ u₂ hu₁ hu₂ heq⟩

/-- Any injective coloring `c : Fin N → κ` admits a rainbow `k`-term arithmetic progression
whenever `k ≤ N`. -/
theorem HasRainbowArithProg.of_injective {N k : ℕ} {c : Fin N → κ} (hc : Function.Injective c)
    (hk : k ≤ N) : HasRainbowArithProg N k c :=
  ⟨0, 1, Nat.zero_lt_one, fun u hu ↦ by omega,
    fun _ _ _ _ heq ↦ by simpa using congrArg Fin.val (hc heq)⟩

/-- A rainbow `k`-term progression into a finite palette `κ` forces `k ≤ Fintype.card κ`. -/
theorem HasRainbowArithProg.le_card [Fintype κ] {N k : ℕ} {c : Fin N → κ}
    (h : HasRainbowArithProg N k c) : k ≤ Fintype.card κ := by
  rcases h with ⟨a, d, _, hlt, hinj⟩
  have hf : Function.Injective (fun u : Fin k ↦ c ⟨a + u.val * d, hlt u.val u.isLt⟩) :=
      fun u₁ u₂ heq ↦
    Fin.ext (hinj u₁.val u₂.val u₁.isLt u₂.isLt heq)
  simpa using Fintype.card_le_of_injective _ hf

/-- No coloring `c : Fin N → Fin r` admits a rainbow `k`-term progression when `r < k`. -/
theorem not_hasRainbowArithProg_of_lt {N r k : ℕ} (hrk : r < k) (c : Fin N → Fin r) :
    ¬ HasRainbowArithProg N k c := fun h ↦ by
  have hle : k ≤ r := by simpa using h.le_card
  omega

/-- Pushforward of `Nat.HasRainbowArithProg` along an injective palette map `f : κ → κ'`. -/
theorem HasRainbowArithProg.map_color_injective {N k : ℕ} {c : Fin N → κ} (f : κ → κ')
    (hf : Function.Injective f) (h : HasRainbowArithProg N k c) :
    HasRainbowArithProg N k (f ∘ c) := by
  rcases h with ⟨a, d, hd, hlt, hinj⟩
  exact ⟨a, d, hd, hlt, fun u₁ u₂ hu₁ hu₂ heq ↦ hinj u₁ u₂ hu₁ hu₂ (hf heq)⟩

/-- Pullback of `Nat.HasRainbowArithProg` along any palette map `f : κ → κ'`. -/
theorem HasRainbowArithProg.of_comp {N k : ℕ} {c : Fin N → κ} (f : κ → κ')
    (h : HasRainbowArithProg N k (f ∘ c)) : HasRainbowArithProg N k c := by
  rcases h with ⟨a, d, hd, hlt, hinj⟩
  exact ⟨a, d, hd, hlt, fun u₁ u₂ hu₁ hu₂ heq ↦ hinj u₁ u₂ hu₁ hu₂ (congrArg f heq)⟩

/-- Equivalence invariance of `Nat.HasRainbowArithProg` under reindexing the color palette. -/
theorem hasRainbowArithProg_comp_equiv (e : κ ≃ κ') {N k : ℕ} {c : Fin N → κ} :
    HasRainbowArithProg N k (e ∘ c) ↔ HasRainbowArithProg N k c :=
  ⟨fun h ↦ h.of_comp e, fun h ↦ h.map_color_injective e e.injective⟩

/-- Order-reversal invariance of `Nat.HasRainbowArithProg` under `Fin.rev : Fin N → Fin N`. -/
theorem hasRainbowArithProg_comp_rev_iff {N k : ℕ} {c : Fin N → κ} :
    HasRainbowArithProg N k (c ∘ Fin.rev) ↔ HasRainbowArithProg N k c := by
  suffices himp : ∀ c' : Fin N → κ,
      HasRainbowArithProg N k (c' ∘ Fin.rev) → HasRainbowArithProg N k c' by
    refine ⟨himp c, fun h ↦ himp (c ∘ Fin.rev) ?_⟩
    have hrev : (c ∘ Fin.rev) ∘ Fin.rev = c := by ext x; simp
    rwa [hrev]
  rintro c' ⟨a, d, hd, hlt, hinj⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact HasRainbowArithProg.of_zero rfl
  · set m := k - 1
    have hm : a + m * d < N := hlt m (by omega)
    have hpt : ∀ (u : ℕ) (hu : u < k),
        N - 1 - (a + m * d) + u * d = N - (a + (m - u) * d + 1) := by
      intro u hu
      have hmul : (m - u) * d + u * d = m * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hlt' : ∀ u : ℕ, u < k → N - 1 - (a + m * d) + u * d < N := fun u hu ↦ by
      have := hlt (m - u) (by omega); have := hpt u hu; omega
    refine ⟨N - 1 - (a + m * d), d, hd, hlt', fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    have hfin : ∀ (u : ℕ) (hu : u < k),
        (⟨N - 1 - (a + m * d) + u * d, hlt' u hu⟩ : Fin N) =
          Fin.rev ⟨a + (m - u) * d, hlt (m - u) (by omega)⟩ := fun u hu ↦ by
      ext; simpa [Fin.val_rev] using hpt u hu
    have hrev_eq :
        (c' ∘ Fin.rev) ⟨a + (m - u₁) * d, hlt (m - u₁) (by omega)⟩ =
          (c' ∘ Fin.rev) ⟨a + (m - u₂) * d, hlt (m - u₂) (by omega)⟩ := by
      simpa [Function.comp_apply, ← hfin u₁ hu₁, ← hfin u₂ hu₂] using heq
    have hsub : m - u₁ = m - u₂ := hinj (m - u₁) (m - u₂) (by omega) (by omega) hrev_eq
    omega

/-- Pulling back `c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ` along `Nat.finEquivIccOne` identifies
positive-step rainbow progressions in `Fin N` with those in `{1, ..., N}`. -/
theorem hasRainbowArithProg_comp_finEquivIccOne_iff {N k : ℕ}
    {c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ} :
    HasRainbowArithProg N k (c ∘ finEquivIccOne N) ↔
      ∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
        ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ N),
          ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
            c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂ := by
  refine ⟨fun ⟨a, d, hd, hlt, hinj⟩ ↦ ?_, fun ⟨a, d, ha, hd, hmem, hinj⟩ ↦ ?_⟩
  · have hmem : ∀ u : ℕ, u < k → 1 ≤ a + 1 + u * d ∧ a + 1 + u * d ≤ N := fun u hu ↦ by
      have := hlt u hu; omega
    refine ⟨a + 1, d, by omega, hd, hmem, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    have hsub : ∀ (u : ℕ) (hu : u < k),
        (⟨a + 1 + u * d, hmem u hu⟩ : {x : ℕ // 1 ≤ x ∧ x ≤ N}) =
          finEquivIccOne N ⟨a + u * d, hlt u hu⟩ := fun u hu ↦ by
      ext; simp [Nat.add_right_comm]
    exact hinj u₁ u₂ hu₁ hu₂
      (by simpa [Function.comp_apply, ← hsub u₁ hu₁, ← hsub u₂ hu₂] using heq)
  · have hlt : ∀ u : ℕ, u < k → a - 1 + u * d < N := fun u hu ↦ by
      have := hmem u hu; omega
    refine ⟨a - 1, d, hd, hlt, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    have hsub : ∀ (u : ℕ) (hu : u < k),
        finEquivIccOne N ⟨a - 1 + u * d, hlt u hu⟩ = ⟨a + u * d, hmem u hu⟩ := fun u hu ↦ by
      ext; simp; omega
    exact hinj u₁ u₂ hu₁ hu₂
      (by simpa [Function.comp_apply, hsub u₁ hu₁, hsub u₂ hu₂] using heq)

/-- Explicit three-term characterization of `Nat.HasRainbowArithProg N 3 c`. -/
theorem hasRainbowArithProg_three_iff {N : ℕ} {c : Fin N → κ} :
    HasRainbowArithProg N 3 c ↔
      ∃ (a d : ℕ), 0 < d ∧ ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N),
        c ⟨a, ha⟩ ≠ c ⟨a + d, had⟩ ∧
        c ⟨a + d, had⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
        c ⟨a, ha⟩ ≠ c ⟨a + 2 * d, ha2d⟩ := by
  refine ⟨fun ⟨a, d, hd, hlt, hinj⟩ ↦ ?_, fun ⟨a, d, hd, ha, had, ha2d, h01, h12, h02⟩ ↦ ?_⟩
  · refine ⟨a, d, hd, by simpa using hlt 0 (by omega), by simpa using hlt 1 (by omega),
      hlt 2 (by omega),
      fun h ↦ absurd (hinj 0 1 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 1 2 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 0 2 (by omega) (by omega) (by simpa using h)) (by omega)⟩
  · have hlt : ∀ u : ℕ, u < 3 → a + u * d < N := fun u hu ↦ by
      rcases u with _ | _ | _ | u
      · simpa using ha
      · simpa using had
      · exact ha2d
      · omega
    refine ⟨a, d, hd, hlt, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    rcases u₁ with _ | _ | _ | u₁ <;> rcases u₂ with _ | _ | _ | u₂
    all_goals first
      | rfl | omega
      | exact absurd (by simpa using heq) h01 | exact absurd (by simpa using heq.symm) h01
      | exact absurd (by simpa using heq) h12 | exact absurd (by simpa using heq.symm) h12
      | exact absurd (by simpa using heq) h02 | exact absurd (by simpa using heq.symm) h02

/-- Explicit four-term characterization of `Nat.HasRainbowArithProg N 4 c`. -/
theorem hasRainbowArithProg_four_iff {N : ℕ} {c : Fin N → κ} :
    HasRainbowArithProg N 4 c ↔
      ∃ (a d : ℕ), 0 < d ∧
        ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N) (ha3d : a + 3 * d < N),
          c ⟨a, ha⟩ ≠ c ⟨a + d, had⟩ ∧
          c ⟨a, ha⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
          c ⟨a, ha⟩ ≠ c ⟨a + 3 * d, ha3d⟩ ∧
          c ⟨a + d, had⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
          c ⟨a + d, had⟩ ≠ c ⟨a + 3 * d, ha3d⟩ ∧
          c ⟨a + 2 * d, ha2d⟩ ≠ c ⟨a + 3 * d, ha3d⟩ := by
  refine ⟨fun ⟨a, d, hd, hlt, hinj⟩ ↦ ?_,
    fun ⟨a, d, hd, ha, had, ha2d, ha3d, h01, h02, h03, h12, h13, h23⟩ ↦ ?_⟩
  · refine ⟨a, d, hd, by simpa using hlt 0 (by omega), by simpa using hlt 1 (by omega),
      hlt 2 (by omega), hlt 3 (by omega),
      fun h ↦ absurd (hinj 0 1 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 0 2 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 0 3 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 1 2 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 1 3 (by omega) (by omega) (by simpa using h)) (by omega),
      fun h ↦ absurd (hinj 2 3 (by omega) (by omega) (by simpa using h)) (by omega)⟩
  · have hlt : ∀ u : ℕ, u < 4 → a + u * d < N := fun u hu ↦ by
      rcases u with _ | _ | _ | _ | u
      · simpa using ha
      · simpa using had
      · exact ha2d
      · exact ha3d
      · omega
    refine ⟨a, d, hd, hlt, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    rcases u₁ with _ | _ | _ | _ | u₁ <;> rcases u₂ with _ | _ | _ | _ | u₂
    all_goals first
      | rfl | omega
      | exact absurd (by simpa using heq) h01 | exact absurd (by simpa using heq.symm) h01
      | exact absurd (by simpa using heq) h02 | exact absurd (by simpa using heq.symm) h02
      | exact absurd (by simpa using heq) h03 | exact absurd (by simpa using heq.symm) h03
      | exact absurd (by simpa using heq) h12 | exact absurd (by simpa using heq.symm) h12
      | exact absurd (by simpa using heq) h13 | exact absurd (by simpa using heq.symm) h13
      | exact absurd (by simpa using heq) h23 | exact absurd (by simpa using heq.symm) h23

/-- Explicit three-term characterization of `Nat.HasMonoArithProg N (fun _ : κ ↦ 3) c`. -/
theorem hasMonoArithProg_three_iff {N : ℕ} {c : Fin N → κ} :
    HasMonoArithProg N (fun _ : κ ↦ 3) c ↔
      ∃ (a d : ℕ), 0 < d ∧ ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N),
        c ⟨a, ha⟩ = c ⟨a + d, had⟩ ∧ c ⟨a + d, had⟩ = c ⟨a + 2 * d, ha2d⟩ := by
  rw [hasMonoArithProg_iff]
  refine ⟨fun ⟨i, a, d, hd, hu⟩ ↦ ?_, fun ⟨a, d, hd, ha, had, ha2d, h01, h12⟩ ↦ ?_⟩
  · obtain ⟨h0, hc0⟩ := hu 0 (by omega)
    obtain ⟨h1, hc1⟩ := hu 1 (by omega)
    obtain ⟨h2, hc2⟩ := hu 2 (by omega)
    have ha : a < N := by simpa using h0
    have had : a + d < N := by simpa using h1
    exact ⟨a, d, hd, ha, had, h2,
      (by simpa using hc0 : c ⟨a, ha⟩ = i).trans (by simpa using hc1 : c ⟨a + d, had⟩ = i).symm,
      (by simpa using hc1 : c ⟨a + d, had⟩ = i).trans hc2.symm⟩
  · refine ⟨c ⟨a, ha⟩, a, d, hd, fun u hu ↦ ?_⟩
    rcases u with _ | _ | _ | u
    · exact ⟨by simpa using ha, by simp⟩
    · exact ⟨by simpa using had, by simpa using h01.symm⟩
    · exact ⟨ha2d, (h01.trans h12).symm⟩
    · omega

/-- Explicit four-term characterization of `Nat.HasMonoArithProg N (fun _ : κ ↦ 4) c`. -/
theorem hasMonoArithProg_four_iff {N : ℕ} {c : Fin N → κ} :
    HasMonoArithProg N (fun _ : κ ↦ 4) c ↔
      ∃ (a d : ℕ), 0 < d ∧
        ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N) (ha3d : a + 3 * d < N),
          c ⟨a, ha⟩ = c ⟨a + d, had⟩ ∧
          c ⟨a + d, had⟩ = c ⟨a + 2 * d, ha2d⟩ ∧
          c ⟨a + 2 * d, ha2d⟩ = c ⟨a + 3 * d, ha3d⟩ := by
  rw [hasMonoArithProg_iff]
  refine ⟨fun ⟨i, a, d, hd, hu⟩ ↦ ?_, fun ⟨a, d, hd, ha, had, ha2d, ha3d, h01, h12, h23⟩ ↦ ?_⟩
  · obtain ⟨h0, hc0⟩ := hu 0 (by omega)
    obtain ⟨h1, hc1⟩ := hu 1 (by omega)
    obtain ⟨h2, hc2⟩ := hu 2 (by omega)
    obtain ⟨h3, hc3⟩ := hu 3 (by omega)
    have ha : a < N := by simpa using h0
    have had : a + d < N := by simpa using h1
    exact ⟨a, d, hd, ha, had, h2, h3,
      (by simpa using hc0 : c ⟨a, ha⟩ = i).trans (by simpa using hc1 : c ⟨a + d, had⟩ = i).symm,
      (by simpa using hc1 : c ⟨a + d, had⟩ = i).trans hc2.symm, hc2.trans hc3.symm⟩
  · refine ⟨c ⟨a, ha⟩, a, d, hd, fun u hu ↦ ?_⟩
    rcases u with _ | _ | _ | _ | u
    · exact ⟨by simpa using ha, by simp⟩
    · exact ⟨by simpa using had, by simpa using h01.symm⟩
    · exact ⟨ha2d, (h01.trans h12).symm⟩
    · exact ⟨ha3d, (h01.trans (h12.trans h23)).symm⟩
    · omega

/-- A coloring `c : Fin N → κ` admits a Gallai `(k, l)`-arithmetic progression if it admits either
a rainbow `k`-term positive-step arithmetic progression or a monochromatic `l`-term positive-step
arithmetic progression. -/
def HasGallaiArithProg (N k l : ℕ) (c : Fin N → κ) : Prop :=
  HasRainbowArithProg N k c ∨ HasMonoArithProg N (fun _ : κ ↦ l) c

theorem hasGallaiArithProg_def (N k l : ℕ) (c : Fin N → κ) :
    HasGallaiArithProg N k l c =
      (HasRainbowArithProg N k c ∨ HasMonoArithProg N (fun _ : κ ↦ l) c) := rfl

@[simp, grind =] theorem hasGallaiArithProg_iff {N k l : ℕ} {c : Fin N → κ} :
    HasGallaiArithProg N k l c ↔
      HasRainbowArithProg N k c ∨ HasMonoArithProg N (fun _ : κ ↦ l) c := Iff.rfl

theorem not_hasGallaiArithProg_iff {N k l : ℕ} {c : Fin N → κ} :
    ¬ HasGallaiArithProg N k l c ↔
      ¬ HasRainbowArithProg N k c ∧ ¬ HasMonoArithProg N (fun _ : κ ↦ l) c := by
  rw [hasGallaiArithProg_iff, not_or]

theorem HasGallaiArithProg.of_rainbow {N k l : ℕ} {c : Fin N → κ}
    (h : HasRainbowArithProg N k c) : HasGallaiArithProg N k l c := Or.inl h

theorem HasGallaiArithProg.of_mono {N k l : ℕ} {c : Fin N → κ}
    (h : HasMonoArithProg N (fun _ : κ ↦ l) c) : HasGallaiArithProg N k l c := Or.inr h

/-- Decreasing either progression length preserves `Nat.HasGallaiArithProg`. -/
theorem HasGallaiArithProg.mono_length {N k₁ k₂ l₁ l₂ : ℕ} {c : Fin N → κ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (h : HasGallaiArithProg N k₂ l₂ c) :
    HasGallaiArithProg N k₁ l₁ c :=
  h.elim (fun hr ↦ Or.inl (hr.mono_length hk)) (fun hm ↦ Or.inr (hm.mono_length fun _ ↦ hl))

/-- Upward persistence (heredity) of `Nat.HasGallaiArithProg` along `Fin.castLE`. -/
theorem HasGallaiArithProg.of_castLE {M N k l : ℕ} {c : Fin N → κ} (hMN : M ≤ N)
    (h : HasGallaiArithProg M k l (fun x ↦ c (Fin.castLE hMN x))) : HasGallaiArithProg N k l c :=
  h.elim (fun hr ↦ Or.inl (hr.of_castLE hMN)) (fun hm ↦ Or.inr (hm.of_castLE hMN))

/-- An injective coloring `c : Fin N → κ` satisfies `Nat.HasGallaiArithProg N k l c` for `k ≤ N`. -/
theorem HasGallaiArithProg.of_injective {N k l : ℕ} {c : Fin N → κ}
    (hc : Function.Injective c) (hk : k ≤ N) : HasGallaiArithProg N k l c :=
  Or.inl (HasRainbowArithProg.of_injective hc hk)

/-- Every surjective coloring `c : Fin r → Fin r` is bijective and satisfies
`Nat.HasGallaiArithProg r k l c` whenever `k ≤ r`. -/
theorem HasGallaiArithProg.of_surjective_eq {r k l : ℕ} {c : Fin r → Fin r}
    (hc : Function.Surjective c) (hk : k ≤ r) : HasGallaiArithProg r k l c :=
  HasGallaiArithProg.of_injective (Finite.injective_iff_surjective.mpr hc) hk

/-- Pushforward of `Nat.HasGallaiArithProg` along an injective palette map `f : κ → κ'`. -/
theorem HasGallaiArithProg.map_color_injective {N k l : ℕ} {c : Fin N → κ} (f : κ → κ')
    (hf : Function.Injective f) (h : HasGallaiArithProg N k l c) :
    HasGallaiArithProg N k l (f ∘ c) :=
  h.elim (fun hr ↦ Or.inl (hr.map_color_injective f hf))
    (fun hm ↦ Or.inr (hm.map_color f fun _ ↦ le_rfl))

/-- Invariance of `Nat.HasGallaiArithProg` under composition with an injective palette map when
`κ` is nonempty. -/
theorem hasGallaiArithProg_comp_injective_iff [Nonempty κ] {N k l : ℕ} {c : Fin N → κ}
    {f : κ → κ'} (hf : Function.Injective f) :
    HasGallaiArithProg N k l (f ∘ c) ↔ HasGallaiArithProg N k l c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_color_injective f hf⟩
  rcases h with hr | hm
  · exact Or.inl (hr.of_comp f)
  · refine Or.inr ?_
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · exact HasMonoArithProg.of_zero (i := Classical.arbitrary κ) rfl
    · obtain ⟨i', a, d, hd, hu⟩ := hasMonoArithProg_iff.mp hm
      obtain ⟨h0, hc0⟩ := hu 0 hlpos
      have ha : a < N := by simpa using h0
      have hc0' : f (c ⟨a, ha⟩) = i' := by simpa [Function.comp_apply] using hc0
      refine hasMonoArithProg_iff.mpr ⟨c ⟨a, ha⟩, a, d, hd, fun u hlt ↦ ?_⟩
      obtain ⟨hN, hcu⟩ := hu u hlt
      exact ⟨hN, hf (hcu.trans hc0'.symm)⟩

/-- Equivalence invariance of `Nat.HasGallaiArithProg` under reindexing the color palette. -/
theorem hasGallaiArithProg_comp_equiv (e : κ ≃ κ') {N k l : ℕ} {c : Fin N → κ} :
    HasGallaiArithProg N k l (e ∘ c) ↔ HasGallaiArithProg N k l c := by
  rw [hasGallaiArithProg_iff, hasGallaiArithProg_iff, hasRainbowArithProg_comp_equiv e,
    hasMonoArithProg_comp_equiv e]
  rfl

/-- Order-reversal invariance of `Nat.HasGallaiArithProg` under `Fin.rev : Fin N → Fin N`. -/
theorem hasGallaiArithProg_comp_rev_iff {N k l : ℕ} {c : Fin N → κ} :
    HasGallaiArithProg N k l (c ∘ Fin.rev) ↔ HasGallaiArithProg N k l c := by
  rw [hasGallaiArithProg_iff, hasGallaiArithProg_iff, hasRainbowArithProg_comp_rev_iff,
    hasMonoArithProg_comp_rev_iff]

/-- Pulling back `c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ` along `Nat.finEquivIccOne` identifies Gallai
`(k, l)`-progressions in `Fin N` with those in `{1, ..., N}`. -/
theorem hasGallaiArithProg_comp_finEquivIccOne_iff {N k l : ℕ}
    {c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → κ} :
    HasGallaiArithProg N k l (c ∘ finEquivIccOne N) ↔
      (∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
        ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ N),
          ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
            c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂) ∨
      (∃ (i : κ) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
        ∀ u : ℕ, u < l →
          ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i) := by
  rw [hasGallaiArithProg_iff, hasRainbowArithProg_comp_finEquivIccOne_iff,
    hasMonoArithProg_comp_finEquivIccOne_iff]

/-- Explicit three-term characterization of `Nat.HasGallaiArithProg N 3 3 c`. -/
theorem hasGallaiArithProg_three_iff {N : ℕ} {c : Fin N → κ} :
    HasGallaiArithProg N 3 3 c ↔
      ∃ (a d : ℕ), 0 < d ∧ ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N),
        (c ⟨a, ha⟩ ≠ c ⟨a + d, had⟩ ∧ c ⟨a + d, had⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
          c ⟨a, ha⟩ ≠ c ⟨a + 2 * d, ha2d⟩) ∨
        (c ⟨a, ha⟩ = c ⟨a + d, had⟩ ∧ c ⟨a + d, had⟩ = c ⟨a + 2 * d, ha2d⟩) := by
  rw [hasGallaiArithProg_iff, hasRainbowArithProg_three_iff, hasMonoArithProg_three_iff]
  refine ⟨fun h ↦ h.elim
      (fun ⟨a, d, hd, ha, had, ha2d, hr⟩ ↦ ⟨a, d, hd, ha, had, ha2d, Or.inl hr⟩)
      (fun ⟨a, d, hd, ha, had, ha2d, hm⟩ ↦ ⟨a, d, hd, ha, had, ha2d, Or.inr hm⟩),
    fun ⟨a, d, hd, ha, had, ha2d, h⟩ ↦ h.elim
      (fun hr ↦ Or.inl ⟨a, d, hd, ha, had, ha2d, hr⟩)
      (fun hm ↦ Or.inr ⟨a, d, hd, ha, had, ha2d, hm⟩)⟩

/-- Explicit four-term characterization of `Nat.HasGallaiArithProg N 4 4 c`. -/
theorem hasGallaiArithProg_four_iff {N : ℕ} {c : Fin N → κ} :
    HasGallaiArithProg N 4 4 c ↔
      ∃ (a d : ℕ), 0 < d ∧
        ∃ (ha : a < N) (had : a + d < N) (ha2d : a + 2 * d < N) (ha3d : a + 3 * d < N),
          (c ⟨a, ha⟩ ≠ c ⟨a + d, had⟩ ∧ c ⟨a, ha⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
            c ⟨a, ha⟩ ≠ c ⟨a + 3 * d, ha3d⟩ ∧ c ⟨a + d, had⟩ ≠ c ⟨a + 2 * d, ha2d⟩ ∧
            c ⟨a + d, had⟩ ≠ c ⟨a + 3 * d, ha3d⟩ ∧ c ⟨a + 2 * d, ha2d⟩ ≠ c ⟨a + 3 * d, ha3d⟩) ∨
          (c ⟨a, ha⟩ = c ⟨a + d, had⟩ ∧ c ⟨a + d, had⟩ = c ⟨a + 2 * d, ha2d⟩ ∧
            c ⟨a + 2 * d, ha2d⟩ = c ⟨a + 3 * d, ha3d⟩) := by
  rw [hasGallaiArithProg_iff, hasRainbowArithProg_four_iff, hasMonoArithProg_four_iff]
  refine ⟨fun h ↦ h.elim
      (fun ⟨a, d, hd, ha, had, ha2d, ha3d, hr⟩ ↦ ⟨a, d, hd, ha, had, ha2d, ha3d, Or.inl hr⟩)
      (fun ⟨a, d, hd, ha, had, ha2d, ha3d, hm⟩ ↦ ⟨a, d, hd, ha, had, ha2d, ha3d, Or.inr hm⟩),
    fun ⟨a, d, hd, ha, had, ha2d, ha3d, h⟩ ↦ h.elim
      (fun hr ↦ Or.inl ⟨a, d, hd, ha, had, ha2d, ha3d, hr⟩)
      (fun hm ↦ Or.inr ⟨a, d, hd, ha, had, ha2d, ha3d, hm⟩)⟩

end RainbowAndGallai

/-! ### 2. Exact and non-exact Gallai--van der Waerden predicates and numbers -/

section PredicatesAndNumbers

/-- `N` satisfies the exact `r`-color Gallai `(k, l)`-progression property if every surjective
coloring `c : Fin N → Fin r` admits either a rainbow `k`-term progression or a monochromatic
`l`-term progression. -/
def IsExactGallaiArithProg (N r k l : ℕ) : Prop :=
  ∀ c : Fin N → Fin r, Function.Surjective c → HasGallaiArithProg N k l c

theorem isExactGallaiArithProg_def (N r k l : ℕ) :
    IsExactGallaiArithProg N r k l =
      ∀ c : Fin N → Fin r, Function.Surjective c → HasGallaiArithProg N k l c := rfl

@[simp, grind =] theorem isExactGallaiArithProg_iff {N r k l : ℕ} :
    IsExactGallaiArithProg N r k l ↔
      ∀ c : Fin N → Fin r, Function.Surjective c → HasGallaiArithProg N k l c := Iff.rfl

theorem not_isExactGallaiArithProg_iff {N r k l : ℕ} :
    ¬ IsExactGallaiArithProg N r k l ↔
      ∃ c : Fin N → Fin r, Function.Surjective c ∧ ¬ HasGallaiArithProg N k l c := by
  rw [isExactGallaiArithProg_iff]; push Not; rfl

/-- Equivalent formulation of `Nat.IsExactGallaiArithProg` on `{1, ..., N}` via
`Nat.finEquivIccOne`. -/
theorem isExactGallaiArithProg_iff_iccOne {N r k l : ℕ} :
    IsExactGallaiArithProg N r k l ↔
      ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r, Function.Surjective c →
        (∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ N),
            ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
              c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂) ∨
        (∃ (i : Fin r) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∀ u : ℕ, u < l →
            ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i) := by
  refine ⟨fun h c hc ↦ hasGallaiArithProg_comp_finEquivIccOne_iff.mp
      (h (c ∘ finEquivIccOne N) (hc.comp (finEquivIccOne N).surjective)),
    fun h c hc ↦ ?_⟩
  have h' := (hasGallaiArithProg_comp_finEquivIccOne_iff
    (c := c ∘ (finEquivIccOne N).symm)).mpr
      (h (c ∘ (finEquivIccOne N).symm) (hc.comp (finEquivIccOne N).symm.surjective))
  have hcomp : (c ∘ (finEquivIccOne N).symm) ∘ finEquivIccOne N = c := by ext x; simp
  rwa [hcomp] at h'

/-- When `N < r`, no surjective map `Fin N → Fin r` exists, so `Nat.IsExactGallaiArithProg N r k l`
holds vacuously. -/
theorem isExactGallaiArithProg_of_lt {N r k l : ℕ} (hNr : N < r) :
    IsExactGallaiArithProg N r k l := fun c hc ↦ by
  have hle : r ≤ N := by simpa using Fintype.card_le_of_surjective c hc
  omega

/-- At `N = r`, every surjective `r`-coloring is bijective and yields a rainbow `k`-term
progression whenever `k ≤ r`. -/
theorem isExactGallaiArithProg_self_of_le {r k l : ℕ} (hkr : k ≤ r) :
    IsExactGallaiArithProg r r k l :=
  fun _ hc ↦ HasGallaiArithProg.of_surjective_eq hc hkr

/-- Color-permutation symmetry of `Nat.IsExactGallaiArithProg`: for `1 ≤ N` and `1 ≤ r`, it suffices
to check surjective colorings with `c ⟨0, hN⟩ = ⟨0, hr⟩`. -/
theorem isExactGallaiArithProg_iff_first_zero {N r k l : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    IsExactGallaiArithProg N r k l ↔
      ∀ c : Fin N → Fin r, c ⟨0, hN⟩ = ⟨0, hr⟩ → Function.Surjective c →
        HasGallaiArithProg N k l c := by
  refine ⟨fun h c _ hc ↦ h c hc, fun h c hc ↦ ?_⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap (c ⟨0, hN⟩) ⟨0, hr⟩
  have h0 : (σ ∘ c) ⟨0, hN⟩ = ⟨0, hr⟩ := by simp [σ]
  exact (hasGallaiArithProg_comp_equiv σ).mp (h (σ ∘ c) h0 (σ.surjective.comp hc))

/-- `N` is an exact Gallai `(r; k, l)`-threshold if `r ≤ N` and every `n ≥ N` satisfies
`Nat.IsExactGallaiArithProg n r k l`. -/
def IsGallaiArithProgThreshold (N r k l : ℕ) : Prop :=
  r ≤ N ∧ ∀ n : ℕ, N ≤ n → IsExactGallaiArithProg n r k l

theorem isGallaiArithProgThreshold_def (N r k l : ℕ) :
    IsGallaiArithProgThreshold N r k l =
      (r ≤ N ∧ ∀ n : ℕ, N ≤ n → IsExactGallaiArithProg n r k l) := rfl

@[simp, grind =] theorem isGallaiArithProgThreshold_iff {N r k l : ℕ} :
    IsGallaiArithProgThreshold N r k l ↔
      r ≤ N ∧ ∀ n : ℕ, N ≤ n → IsExactGallaiArithProg n r k l := Iff.rfl

/-- Equivalent formulation of `Nat.IsGallaiArithProgThreshold` via surjective colorings of
`{1, ..., n}` for all `n ≥ N`. -/
theorem isGallaiArithProgThreshold_iff_iccOne {N r k l : ℕ} :
    IsGallaiArithProgThreshold N r k l ↔
      r ≤ N ∧ ∀ n : ℕ, N ≤ n →
        ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin r, Function.Surjective c →
          (∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
            ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ n),
              ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
                c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂) ∨
          (∃ (i : Fin r) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
            ∀ u : ℕ, u < l →
              ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ n, c ⟨a + u * d, h⟩ = i) := by
  simp_rw [isGallaiArithProgThreshold_iff, isExactGallaiArithProg_iff_iccOne]

/-- Upward persistence of `Nat.IsGallaiArithProgThreshold` in the threshold `N`. -/
theorem IsGallaiArithProgThreshold.mono_left {M N r k l : ℕ} (hMN : M ≤ N)
    (hM : IsGallaiArithProgThreshold M r k l) : IsGallaiArithProgThreshold N r k l :=
  ⟨le_trans hM.1 hMN, fun n hn ↦ hM.2 n (le_trans hMN hn)⟩

/-- The *exact Gallai--van der Waerden number* `G(r; k, l)`, defined as the least `N ≥ r` such that
for all `n ≥ N`, every surjective `r`-coloring of `Fin n` admits either a rainbow `k`-term
progression or a monochromatic `l`-term progression. -/
noncomputable def gallaiVanDerWaerden (r k l : ℕ) : ℕ :=
  sInf {N : ℕ | IsGallaiArithProgThreshold N r k l}

theorem gallaiVanDerWaerden_def (r k l : ℕ) :
    gallaiVanDerWaerden r k l = sInf {N : ℕ | IsGallaiArithProgThreshold N r k l} := rfl

/-- Finiteness of exact Gallai--van der Waerden thresholds, witnessed by
`max r (Nat.vanDerWaerden r l)`. -/
theorem exists_isGallaiArithProgThreshold (r k l : ℕ) :
    ∃ N : ℕ, IsGallaiArithProgThreshold N r k l :=
  ⟨max r (vanDerWaerden r l), le_max_left _ _, fun _ hn c _ ↦
    Or.inr ((isArithProgRamsey_vanDerWaerden r l).mono_left (le_trans (le_max_right _ _) hn) c)⟩

/-- Nonemptiness of the set of exact Gallai--van der Waerden thresholds. -/
theorem nonempty_setOf_isGallaiArithProgThreshold (r k l : ℕ) :
    {N : ℕ | IsGallaiArithProgThreshold N r k l}.Nonempty :=
  exists_isGallaiArithProgThreshold r k l

/-- Attainment of the exact Gallai--van der Waerden threshold. -/
theorem isGallaiArithProgThreshold_gallaiVanDerWaerden (r k l : ℕ) :
    IsGallaiArithProgThreshold (gallaiVanDerWaerden r k l) r k l :=
  Nat.sInf_mem (nonempty_setOf_isGallaiArithProgThreshold r k l)

/-- Lower bound `r ≤ Nat.gallaiVanDerWaerden r k l`. -/
theorem le_gallaiVanDerWaerden (r k l : ℕ) : r ≤ gallaiVanDerWaerden r k l :=
  (isGallaiArithProgThreshold_gallaiVanDerWaerden r k l).1

/-- Every exact Gallai threshold upper-bounds `Nat.gallaiVanDerWaerden`. -/
theorem gallaiVanDerWaerden_le {N r k l : ℕ} (h : IsGallaiArithProgThreshold N r k l) :
    gallaiVanDerWaerden r k l ≤ N :=
  Nat.sInf_le h

@[simp, grind =] theorem gallaiVanDerWaerden_le_iff {N r k l : ℕ} :
    gallaiVanDerWaerden r k l ≤ N ↔ IsGallaiArithProgThreshold N r k l :=
  ⟨fun h ↦ (isGallaiArithProgThreshold_gallaiVanDerWaerden r k l).mono_left h,
    gallaiVanDerWaerden_le⟩

theorem lt_gallaiVanDerWaerden_iff {N r k l : ℕ} :
    N < gallaiVanDerWaerden r k l ↔ ¬ IsGallaiArithProgThreshold N r k l := by
  rw [← not_le, gallaiVanDerWaerden_le_iff]

/-- Failure of `Nat.IsExactGallaiArithProg N r k l` strictly lower-bounds
`Nat.gallaiVanDerWaerden r k l`. -/
theorem lt_gallaiVanDerWaerden_of_not_isExactGallaiArithProg {N r k l : ℕ}
    (h : ¬ IsExactGallaiArithProg N r k l) : N < gallaiVanDerWaerden r k l :=
  lt_gallaiVanDerWaerden_iff.mpr fun hT ↦ h (hT.2 N le_rfl)

/-- Comparison upper bound `Nat.gallaiVanDerWaerden r k l ≤ max r (Nat.vanDerWaerden r l)`. -/
theorem gallaiVanDerWaerden_le_max_vanDerWaerden (r k l : ℕ) :
    gallaiVanDerWaerden r k l ≤ max r (vanDerWaerden r l) :=
  gallaiVanDerWaerden_le ⟨le_max_left _ _, fun _ hn c _ ↦
    Or.inr ((isArithProgRamsey_vanDerWaerden r l).mono_left (le_trans (le_max_right _ _) hn) c)⟩

/-- Exact pinning lemma: an upper bound `≤ N + 1` together with a counterexample on `Fin N` forces
`Nat.gallaiVanDerWaerden r k l = N + 1`. -/
theorem gallaiVanDerWaerden_eq_of_le_of_not_isExact {N r k l : ℕ}
    (hle : gallaiVanDerWaerden r k l ≤ N + 1) (hnot : ¬ IsExactGallaiArithProg N r k l) :
    gallaiVanDerWaerden r k l = N + 1 := by
  have hlt := lt_gallaiVanDerWaerden_of_not_isExactGallaiArithProg hnot
  omega

/-- `N` satisfies the non-exact `r`-color Gallai `(k, l)`-progression property if every (not
necessarily surjective) coloring `c : Fin N → Fin r` admits either a rainbow `k`-term progression
or a monochromatic `l`-term progression. -/
def IsGallaiArithProg (N r k l : ℕ) : Prop :=
  ∀ c : Fin N → Fin r, HasGallaiArithProg N k l c

theorem isGallaiArithProg_def (N r k l : ℕ) :
    IsGallaiArithProg N r k l = ∀ c : Fin N → Fin r, HasGallaiArithProg N k l c := rfl

@[simp, grind =] theorem isGallaiArithProg_iff {N r k l : ℕ} :
    IsGallaiArithProg N r k l ↔ ∀ c : Fin N → Fin r, HasGallaiArithProg N k l c := Iff.rfl

theorem not_isGallaiArithProg_iff {N r k l : ℕ} :
    ¬ IsGallaiArithProg N r k l ↔ ∃ c : Fin N → Fin r, ¬ HasGallaiArithProg N k l c := by
  rw [isGallaiArithProg_iff]; push Not; rfl

/-- Upward persistence of `Nat.IsGallaiArithProg` in the ambient interval length `N`. -/
theorem IsGallaiArithProg.mono_left {M N r k l : ℕ} (hMN : M ≤ N)
    (hM : IsGallaiArithProg M r k l) : IsGallaiArithProg N r k l :=
  fun c ↦ (hM (fun x ↦ c (Fin.castLE hMN x))).of_castLE hMN

/-- The non-exact Gallai `(k, l)`-progression property implies the exact property. -/
theorem IsGallaiArithProg.to_isExact {N r k l : ℕ} (h : IsGallaiArithProg N r k l) :
    IsExactGallaiArithProg N r k l :=
  fun c _ ↦ h c

/-- The *non-exact Gallai--van der Waerden number*, defined as the least `N : ℕ` such that every
coloring `c : Fin N → Fin r` admits either a rainbow `k`-term progression or a monochromatic
`l`-term progression. -/
noncomputable def nonExactGallaiVanDerWaerden (r k l : ℕ) : ℕ :=
  sInf {N : ℕ | IsGallaiArithProg N r k l}

theorem nonExactGallaiVanDerWaerden_def (r k l : ℕ) :
    nonExactGallaiVanDerWaerden r k l = sInf {N : ℕ | IsGallaiArithProg N r k l} := rfl

/-- Finiteness of non-exact Gallai--van der Waerden thresholds, witnessed by
`Nat.vanDerWaerden r l`. -/
theorem exists_isGallaiArithProg (r k l : ℕ) : ∃ N : ℕ, IsGallaiArithProg N r k l :=
  ⟨vanDerWaerden r l, fun c ↦ Or.inr (isArithProgRamsey_vanDerWaerden r l c)⟩

/-- Attainment of the non-exact Gallai--van der Waerden threshold. -/
theorem isGallaiArithProg_nonExactGallaiVanDerWaerden (r k l : ℕ) :
    IsGallaiArithProg (nonExactGallaiVanDerWaerden r k l) r k l :=
  Nat.sInf_mem (s := {N : ℕ | IsGallaiArithProg N r k l}) (exists_isGallaiArithProg r k l)

@[simp, grind =] theorem nonExactGallaiVanDerWaerden_le_iff {N r k l : ℕ} :
    nonExactGallaiVanDerWaerden r k l ≤ N ↔ IsGallaiArithProg N r k l :=
  ⟨fun h ↦ (isGallaiArithProg_nonExactGallaiVanDerWaerden r k l).mono_left h,
    fun h ↦ Nat.sInf_le (s := {M : ℕ | IsGallaiArithProg M r k l}) h⟩

/-- Upper bound `Nat.nonExactGallaiVanDerWaerden r k l ≤ Nat.vanDerWaerden r l`. -/
theorem nonExactGallaiVanDerWaerden_le_vanDerWaerden (r k l : ℕ) :
    nonExactGallaiVanDerWaerden r k l ≤ vanDerWaerden r l :=
  nonExactGallaiVanDerWaerden_le_iff.mpr fun c ↦ Or.inr (isArithProgRamsey_vanDerWaerden r l c)

/-- Comparison bound between exact and non-exact Gallai--van der Waerden numbers:
`Nat.gallaiVanDerWaerden r k l ≤ max r (Nat.nonExactGallaiVanDerWaerden r k l)`. -/
theorem gallaiVanDerWaerden_le_max_nonExact (r k l : ℕ) :
    gallaiVanDerWaerden r k l ≤ max r (nonExactGallaiVanDerWaerden r k l) :=
  gallaiVanDerWaerden_le ⟨le_max_left _ _, fun _ hn ↦
    ((isGallaiArithProg_nonExactGallaiVanDerWaerden r k l).mono_left
      (le_trans (le_max_right _ _) hn)).to_isExact⟩

end PredicatesAndNumbers

/-! ### 3. Restriction and color-image factorization -/

section Restriction

/-- Color-image factorization on `Fin N` using `(Finset.univ.image c).card`: every `c : Fin N → κ`
factors as `e ∘ f` with `f : Fin N → Fin (Finset.univ.image c).card` surjective and `e`
injective. -/
theorem exists_surjective_factor_card {N : ℕ} {κ : Type*} [DecidableEq κ] (c : Fin N → κ) :
    ∃ (f : Fin N → Fin (Finset.univ.image c).card)
      (e : Fin (Finset.univ.image c).card → κ),
      Function.Surjective f ∧ Function.Injective e ∧ c = e ∘ f := by
  let img : Finset κ := Finset.univ.image c
  let equiv : img ≃ Fin img.card := Fintype.equivFinOfCardEq (Fintype.card_coe img)
  refine ⟨fun x ↦ equiv ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩,
    fun y ↦ (equiv.symm y).val, ?_, fun _ _ h ↦ equiv.symm.injective (Subtype.ext h),
    funext fun x ↦ by simp⟩
  intro y
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (equiv.symm y).property
  have hsub : (⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩ : img) = equiv.symm y :=
    Subtype.ext hx
  exact ⟨x, by simp [hsub]⟩

/-- Color-image factorization on `Fin N` into `Fin s` with `s ≤ N`: every coloring `c : Fin N → κ`
factors as `c = e ∘ f` with `f : Fin N → Fin s` surjective and `e : Fin s → κ` injective. -/
theorem exists_surjective_factor {N : ℕ} {κ : Type*} (c : Fin N → κ) :
    ∃ (s : ℕ) (f : Fin N → Fin s) (e : Fin s → κ),
      s ≤ N ∧ Function.Surjective f ∧ Function.Injective e ∧ c = e ∘ f := by
  classical
  obtain ⟨f, e, hf, he, hce⟩ := exists_surjective_factor_card c
  have hle : (Finset.univ.image c).card ≤ N := by
    simpa using Finset.card_image_le (f := c) (s := Finset.univ)
  exact ⟨(Finset.univ.image c).card, f, e, hle, hf, he, hce⟩

/-- Color-image factorization on `Fin N → Fin r` bounding the effective palette size by
`min N r`. -/
theorem exists_surjective_factor_fin_le {N r : ℕ} (c : Fin N → Fin r) :
    ∃ (s : ℕ) (f : Fin N → Fin s) (e : Fin s → Fin r),
      s ≤ min N r ∧ Function.Surjective f ∧ Function.Injective e ∧ c = e ∘ f := by
  obtain ⟨f, e, hf, he, hce⟩ := exists_surjective_factor_card c
  refine ⟨(Finset.univ.image c).card, f, e, le_min ?_ ?_, hf, he, hce⟩
  · simpa using Finset.card_image_le (f := c) (s := Finset.univ)
  · simpa using Finset.card_le_univ (Finset.univ.image c)

/-- Restriction principle with a color-count cap `t`: if `1 ≤ m ≤ n`, the prefix restriction of
`c : Fin n → κ` to `Fin m` uses at most `t` colors, and `Nat.IsExactGallaiArithProg m s k l` holds
for all `1 ≤ s ≤ t`, then `c` admits a Gallai `(k, l)`-progression on `Fin n`. -/
theorem hasGallaiArithProg_of_restrict_card_le {m n t k l : ℕ} {κ : Type*} [DecidableEq κ]
    (hmn : m ≤ n) (hm : 1 ≤ m) {c : Fin n → κ}
    (hcard : (Finset.univ.image (fun x : Fin m ↦ c (Fin.castLE hmn x))).card ≤ t)
    (hexact : ∀ s : ℕ, 1 ≤ s → s ≤ t → IsExactGallaiArithProg m s k l) :
    HasGallaiArithProg n k l c := by
  let c₀ : Fin m → κ := fun x ↦ c (Fin.castLE hmn x)
  obtain ⟨f, e, hf, he, hce⟩ := exists_surjective_factor_card c₀
  have hs1 : 1 ≤ (Finset.univ.image c₀).card := Fin.pos (f ⟨0, hm⟩)
  have hg : HasGallaiArithProg m k l c₀ := by
    rw [hce]
    exact (hexact _ hs1 hcard f hf).map_color_injective e he
  exact hg.of_castLE hmn

/-- Prefix restriction principle for arbitrary palettes: if `1 ≤ m ≤ n` and
`Nat.IsExactGallaiArithProg m s k l` holds for every `1 ≤ s ≤ m`, then every coloring
`c : Fin n → κ` admits a Gallai `(k, l)`-progression on `Fin n`. -/
theorem hasGallaiArithProg_of_restrict_exact {m n k l : ℕ} {κ : Type*}
    (hmn : m ≤ n) (hm : 1 ≤ m) (c : Fin n → κ)
    (hexact : ∀ s : ℕ, 1 ≤ s → s ≤ m → IsExactGallaiArithProg m s k l) :
    HasGallaiArithProg n k l c := by
  classical
  let c₀ : Fin m → κ := fun x ↦ c (Fin.castLE hmn x)
  have hle : (Finset.univ.image c₀).card ≤ m := by
    simpa using Finset.card_image_le (f := c₀) (s := Finset.univ)
  exact hasGallaiArithProg_of_restrict_card_le hmn hm hle hexact

/-- Prefix restriction principle for `Nat.IsExactGallaiArithProg`: if `1 ≤ m ≤ n` and
`Nat.IsExactGallaiArithProg m s k l` holds for every `1 ≤ s ≤ min m r`, then
`Nat.IsExactGallaiArithProg n r k l` holds. -/
theorem isExactGallaiArithProg_of_restrict_le {m n r k l : ℕ}
    (hmn : m ≤ n) (hm : 1 ≤ m)
    (hexact : ∀ s : ℕ, 1 ≤ s → s ≤ min m r → IsExactGallaiArithProg m s k l) :
    IsExactGallaiArithProg n r k l := fun c _ ↦ by
  let c₀ : Fin m → Fin r := fun x ↦ c (Fin.castLE hmn x)
  have hle : (Finset.univ.image c₀).card ≤ min m r := le_min
    (by simpa using Finset.card_image_le (f := c₀) (s := Finset.univ))
    (by simpa using Finset.card_le_univ (Finset.univ.image c₀))
  exact hasGallaiArithProg_of_restrict_card_le hmn hm hle hexact

/-- Equivalence between non-exact and bounded-palette exact Gallai properties for `1 ≤ N`
(valid for every `r : ℕ`, generalizing `1 ≤ r` to include `r = 0`). -/
theorem isGallaiArithProg_iff_forall_le_isExact {N r k l : ℕ} (hN : 1 ≤ N) :
    IsGallaiArithProg N r k l ↔
      ∀ s : ℕ, 1 ≤ s → s ≤ min N r → IsExactGallaiArithProg N s k l := by
  refine ⟨fun h s hs1 hsmin c _ ↦ ?_, fun hexact c ↦ ?_⟩
  · have hsr : s ≤ r := le_trans hsmin (min_le_right N r)
    have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
    exact (hasGallaiArithProg_comp_injective_iff (Fin.castLE_injective hsr)).mp
      (h (Fin.castLE hsr ∘ c))
  · let c₀ : Fin N → Fin r := fun x ↦ c (Fin.castLE le_rfl x)
    have hle : (Finset.univ.image c₀).card ≤ min N r := le_min
      (by simpa using Finset.card_image_le (f := c₀) (s := Finset.univ))
      (by simpa using Finset.card_le_univ (Finset.univ.image c₀))
    exact hasGallaiArithProg_of_restrict_card_le le_rfl hN hle hexact

end Restriction

/-! ### 4. Small exact evaluations and separation witnesses -/

section SmallValues

/-- Exact evaluation `G(1; k, l) = max 1 l` for `1` color whenever `2 ≤ k`. -/
theorem gallaiVanDerWaerden_one_left {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    gallaiVanDerWaerden 1 k l = max 1 l := by
  apply le_antisymm
  · simpa using gallaiVanDerWaerden_le_max_vanDerWaerden 1 k l
  · refine max_le (le_gallaiVanDerWaerden 1 k l) ?_
    rcases le_or_gt l 1 with hl1 | hl2
    · exact le_trans hl1 (le_gallaiVanDerWaerden 1 k l)
    · have hnot : ¬ IsExactGallaiArithProg (l - 1) 1 k l := by
        rw [not_isExactGallaiArithProg_iff]
        refine ⟨fun _ ↦ 0, fun y ↦ ⟨⟨0, by omega⟩, Subsingleton.elim _ y⟩,
          not_hasGallaiArithProg_iff.mpr ⟨not_hasRainbowArithProg_of_lt (by omega) _, ?_⟩⟩
        intro hm
        obtain ⟨_, a, d, hd, hu⟩ := hasMonoArithProg_iff.mp hm
        obtain ⟨hbound, _⟩ := hu (l - 1) (by omega)
        have hmul : l - 1 ≤ (l - 1) * d := Nat.le_mul_of_pos_right _ hd
        omega
      have hlt := lt_gallaiVanDerWaerden_of_not_isExactGallaiArithProg hnot
      omega

/-- Exact evaluation `G(1; 3, 3) = 3`. -/
@[simp] theorem gallaiVanDerWaerden_one_three_three : gallaiVanDerWaerden 1 3 3 = 3 := by
  simpa using gallaiVanDerWaerden_one_left (by omega : 2 ≤ 3) 3

/-- `Nat.twoThreeLowerColoring` on `Fin 8` is surjective onto `Fin 2` and avoids both rainbow
`3`-term progressions and monochromatic `3`-term progressions. -/
theorem not_isExactGallaiArithProg_eight_two_three_three :
    ¬ IsExactGallaiArithProg 8 2 3 3 := by
  rw [not_isExactGallaiArithProg_iff]
  refine ⟨twoThreeLowerColoring, ?_, not_hasGallaiArithProg_iff.mpr
    ⟨not_hasRainbowArithProg_of_lt (by omega) twoThreeLowerColoring,
      not_hasMonoArithProg_twoThreeLowerColoring⟩⟩
  rintro ⟨_ | _ | n, hn⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · omega

/-- Exact evaluation `G(2; 3, 3) = 9`. -/
@[simp] theorem gallaiVanDerWaerden_two_three_three : gallaiVanDerWaerden 2 3 3 = 9 := by
  refine gallaiVanDerWaerden_eq_of_le_of_not_isExact ?_
    not_isExactGallaiArithProg_eight_two_three_three
  simpa using gallaiVanDerWaerden_le_max_vanDerWaerden 2 3 3

/-- Nontrivial positive witness for `Nat.HasRainbowArithProg` on `Fin 3 → Fin 3`. -/
theorem exists_surjective_hasRainbowArithProg_three :
    ∃ c : Fin 3 → Fin 3, Function.Surjective c ∧ HasRainbowArithProg 3 3 c :=
  ⟨id, Function.surjective_id, HasRainbowArithProg.of_injective Function.injective_id le_rfl⟩

/-- Nontrivial negative witness for `Nat.HasRainbowArithProg` on `Fin 8 → Fin 2`. -/
theorem exists_surjective_not_hasRainbowArithProg_eight_two :
    ∃ c : Fin 8 → Fin 2, Function.Surjective c ∧ ¬ HasRainbowArithProg 8 3 c := by
  obtain ⟨c, hc, hng⟩ := not_isExactGallaiArithProg_iff.mp
    not_isExactGallaiArithProg_eight_two_three_three
  exact ⟨c, hc, (not_hasGallaiArithProg_iff.mp hng).1⟩

/-- Nontrivial positive witness for `Nat.HasGallaiArithProg` on `Fin 3 → Fin 3`. -/
theorem exists_surjective_hasGallaiArithProg_three :
    ∃ c : Fin 3 → Fin 3, Function.Surjective c ∧ HasGallaiArithProg 3 3 3 c :=
  ⟨id, Function.surjective_id, HasGallaiArithProg.of_surjective_eq Function.surjective_id le_rfl⟩

/-- Nontrivial negative witness for `Nat.HasGallaiArithProg` on `Fin 8 → Fin 2`. -/
theorem exists_surjective_not_hasGallaiArithProg_eight_two :
    ∃ c : Fin 8 → Fin 2, Function.Surjective c ∧ ¬ HasGallaiArithProg 8 3 3 c :=
  not_isExactGallaiArithProg_iff.mp not_isExactGallaiArithProg_eight_two_three_three

/-- Nontrivial positive witness for `Nat.IsExactGallaiArithProg` on `2` colors at `(3, 3)`. -/
theorem exists_isExactGallaiArithProg_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ IsExactGallaiArithProg N 2 3 3 :=
  ⟨9, by omega, fun c _ ↦ Or.inr (isArithProgRamsey_nine_two_three c)⟩

/-- Nontrivial negative witness for `Nat.IsExactGallaiArithProg` on `2` colors at `(3, 3)`. -/
theorem exists_not_isExactGallaiArithProg_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ IsExactGallaiArithProg N 2 3 3 :=
  ⟨8, by omega, not_isExactGallaiArithProg_eight_two_three_three⟩

/-- Nontrivial positive witness for `Nat.IsGallaiArithProgThreshold` on `2` colors at `(3, 3)`. -/
theorem exists_isGallaiArithProgThreshold_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ IsGallaiArithProgThreshold N 2 3 3 :=
  ⟨9, by omega, gallaiVanDerWaerden_le_iff.mp (le_of_eq gallaiVanDerWaerden_two_three_three)⟩

/-- Nontrivial negative witness for `Nat.IsGallaiArithProgThreshold` on `2` colors at `(3, 3)`. -/
theorem exists_not_isGallaiArithProgThreshold_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ IsGallaiArithProgThreshold N 2 3 3 :=
  ⟨8, by omega, fun hT ↦ not_isExactGallaiArithProg_eight_two_three_three (hT.2 8 le_rfl)⟩

/-- Nontrivial positive witness for `Nat.IsGallaiArithProg` on `2` colors at `(3, 3)`. -/
theorem exists_isGallaiArithProg_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ IsGallaiArithProg N 2 3 3 :=
  ⟨9, by omega, fun c ↦ Or.inr (isArithProgRamsey_nine_two_three c)⟩

/-- Nontrivial negative witness for `Nat.IsGallaiArithProg` on `2` colors at `(3, 3)`. -/
theorem exists_not_isGallaiArithProg_two_three_three :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ IsGallaiArithProg N 2 3 3 := by
  obtain ⟨c, _, hng⟩ := not_isExactGallaiArithProg_iff.mp
    not_isExactGallaiArithProg_eight_two_three_three
  exact ⟨8, by omega, not_isGallaiArithProg_iff.mpr ⟨c, hng⟩⟩

end SmallValues

end Nat
