module

public import PaperLib.Combinatorics.Ramsey.GallaiArithProg

import PaperLib.Combinatorics.HypergraphRegularity.RemovalConsequences
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical van der Waerden Numbers and Anti-van der Waerden Numbers

This module develops the unrestricted-color canonical van der Waerden function `H(k)`
(`Nat.canonicalVanDerWaerden`) and the surjective anti-van der Waerden function `\aw([n], k)`
(`Nat.antiVanDerWaerden`) on `Fin N` and `{1, ..., N}`:

1. **Canonical arithmetic-progression Ramsey property (`Nat.IsCanonicalArithProgRamsey`)**:
   universally quantified over arbitrary finite colorings via `Nat.IsGallaiArithProg`, together
   with arbitrary-universe coloring equivalences
   (`Nat.isCanonicalArithProgRamsey_iff_forall_coloring`,
   `Nat.isCanonicalArithProgRamsey_iff_forall_finite`), `{1, ..., N}` transfer via
   `Nat.finEquivIccOne`, interval and length monotonicity, and the pigeonhole reduction to
   `Nat.IsArithProgRamsey` when `r < k`.
2. **Existence via Szemerédi's theorem and `Nat.canonicalVanDerWaerden`**: unconditional proof
   (under standard Lean axioms) of `Nat.exists_isCanonicalArithProgRamsey` from
   `Nat.szemeredi_arithProg_range`, threshold characterization `Nat.canonicalVanDerWaerden_le_iff`,
   the lower bound `Nat.vanDerWaerden_pred_le_canonicalVanDerWaerden` (`W(k - 1, k) ≤ H(k)` for
   `2 ≤ k`), exact values `H(0) = 1`, `H(1) = 1`, `H(2) = 2`, and `9 ≤ H(3)` with witnesses.
3. **Anti-van der Waerden numbers (`Nat.IsAntiVanDerWaerden`, `Nat.antiVanDerWaerden`)**:
   surjective colorings yielding rainbow `k`-term progressions, upward monotonicity in the color
   count via color merging, threshold characterization, the pigeonhole lower bound `k ≤ \aw([n], k)`
   for `k ≤ n`, and exact evaluations `\aw([3], 3) = 3` and `\aw([4], 3) = 4`.

## Main declarations

- `Nat.IsCanonicalArithProgRamsey`, `Nat.isCanonicalArithProgRamsey_def`,
  `Nat.isCanonicalArithProgRamsey_iff`, `Nat.isCanonicalArithProgRamsey_iff_forall_coloring`,
  `Nat.isCanonicalArithProgRamsey_iff_iccOne`, `Nat.IsCanonicalArithProgRamsey.mono_left`,
  `Nat.IsCanonicalArithProgRamsey.mono_length`: canonical Ramsey predicate and transfers.
- `Nat.exists_isCanonicalArithProgRamsey`, `Nat.canonicalVanDerWaerden`,
  `Nat.canonicalVanDerWaerden_def`, `Nat.canonicalVanDerWaerden_le_iff`,
  `Nat.one_le_canonicalVanDerWaerden`, `Nat.vanDerWaerden_pred_le_canonicalVanDerWaerden`,
  `Nat.canonicalVanDerWaerden_zero`, `Nat.canonicalVanDerWaerden_one`,
  `Nat.canonicalVanDerWaerden_two`, `Nat.le_canonicalVanDerWaerden_three`: canonical van der
  Waerden number `H(k)`, finiteness, van der Waerden lower bound, and small evaluations.
- `Nat.IsAntiVanDerWaerden`, `Nat.antiVanDerWaerden`, `Nat.antiVanDerWaerden_le_iff`,
  `Nat.le_antiVanDerWaerden`, `Nat.antiVanDerWaerden_three_three`,
  `Nat.antiVanDerWaerden_four_three`: anti-van der Waerden numbers and pigeonhole lower bound.

## References

* Ji Ho Bae, *A resolution of Erdős Problem #190 via Erdős-Lovász, BCT, and Baker-Harman-Pintz*,
  arXiv:2604.20588 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### 1. Canonical arithmetic-progression Ramsey predicate -/

section CanonicalPredicate

/-- A positive integer `N ≥ 1` is *canonical progression-Ramsey* for length `k` if for every
finite palette size `r : ℕ`, every `r`-coloring `Fin N → Fin r` admits either a positive-step
rainbow `k`-term arithmetic progression or a positive-step monochromatic `k`-term arithmetic
progression. -/
@[expose] def IsCanonicalArithProgRamsey (N k : ℕ) : Prop :=
  1 ≤ N ∧ ∀ r : ℕ, IsGallaiArithProg N r k k

/-- Definitional equality for `Nat.IsCanonicalArithProgRamsey`. -/
theorem isCanonicalArithProgRamsey_def (N k : ℕ) :
    IsCanonicalArithProgRamsey N k = (1 ≤ N ∧ ∀ r : ℕ, IsGallaiArithProg N r k k) := rfl

/-- Characterization of `Nat.IsCanonicalArithProgRamsey`. -/
@[simp, grind =]
theorem isCanonicalArithProgRamsey_iff {N k : ℕ} :
    IsCanonicalArithProgRamsey N k ↔ 1 ≤ N ∧ ∀ r : ℕ, IsGallaiArithProg N r k k := Iff.rfl

/-- Negation characterization of `Nat.IsCanonicalArithProgRamsey`. -/
theorem not_isCanonicalArithProgRamsey_iff {N k : ℕ} :
    ¬ IsCanonicalArithProgRamsey N k ↔
      N = 0 ∨ ∃ (r : ℕ) (c : Fin N → Fin r), ¬ HasGallaiArithProg N k k c := by
  rw [isCanonicalArithProgRamsey_iff, not_and_or, not_le, Nat.lt_one_iff]
  simp [isGallaiArithProg_iff]

/-- Equivalence with arbitrary (not necessarily `Fin r`-valued) colorings in any universe `u`. -/
theorem isCanonicalArithProgRamsey_iff_forall_coloring.{u} {N k : ℕ} :
    IsCanonicalArithProgRamsey N k ↔
      1 ≤ N ∧ ∀ (κ : Type u) (c : Fin N → κ), HasGallaiArithProg N k k c := by
  rw [isCanonicalArithProgRamsey_iff]
  refine and_congr_right fun _ ↦ ⟨fun hr κ c ↦ ?_, fun hκ r c ↦ ?_⟩
  · obtain ⟨s, f, e, _, _, he, rfl⟩ := exists_surjective_factor c
    exact (hr s f).map_color_injective e he
  · let e : Fin r ≃ ULift.{u} (Fin r) := Equiv.ulift.symm
    exact (hasGallaiArithProg_comp_equiv e).mp (hκ (ULift.{u} (Fin r)) (e ∘ c))

/-- Equivalence with colorings into arbitrary `[Finite κ]` types in any universe `u`. -/
theorem isCanonicalArithProgRamsey_iff_forall_finite.{u} {N k : ℕ} :
    IsCanonicalArithProgRamsey N k ↔
      1 ≤ N ∧ ∀ (κ : Type u) [Finite κ] (c : Fin N → κ), HasGallaiArithProg N k k c := by
  rw [isCanonicalArithProgRamsey_iff_forall_coloring.{u}]
  refine and_congr_right fun _ ↦ ⟨fun h κ _ c ↦ h κ c, fun h κ c ↦ ?_⟩
  obtain ⟨s, f, e, _, _, he, rfl⟩ := exists_surjective_factor c
  let uLift : Fin s ≃ ULift.{u} (Fin s) := Equiv.ulift.symm
  have hcol : HasGallaiArithProg N k k (uLift ∘ f) := h (ULift.{u} (Fin s)) (uLift ∘ f)
  exact ((hasGallaiArithProg_comp_equiv uLift).mp hcol).map_color_injective e he

/-- Equivalent formulation of `Nat.IsCanonicalArithProgRamsey` on `{1, ..., N}` via
`Nat.finEquivIccOne`. -/
theorem isCanonicalArithProgRamsey_iff_iccOne {N k : ℕ} :
    IsCanonicalArithProgRamsey N k ↔
      1 ≤ N ∧ ∀ (r : ℕ) (c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r),
        (∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ N),
            ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
              c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂) ∨
        (∃ (i : Fin r) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∀ u : ℕ, u < k →
            ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ N, c ⟨a + u * d, h⟩ = i) := by
  rw [isCanonicalArithProgRamsey_iff]
  refine and_congr_right fun _ ↦ ⟨fun hr r c ↦ ?_, fun hicc r c ↦ ?_⟩
  · exact hasGallaiArithProg_comp_finEquivIccOne_iff.mp (hr r (c ∘ finEquivIccOne N))
  · have h' := (hasGallaiArithProg_comp_finEquivIccOne_iff
        (c := c ∘ (finEquivIccOne N).symm)).mpr (hicc r (c ∘ (finEquivIccOne N).symm))
    have hcomp : (c ∘ (finEquivIccOne N).symm) ∘ finEquivIccOne N = c := by ext x; simp
    rwa [hcomp] at h'

/-- Upward persistence of `Nat.IsCanonicalArithProgRamsey` in the interval length `N`. -/
theorem IsCanonicalArithProgRamsey.mono_left {M N k : ℕ} (hMN : M ≤ N)
    (hM : IsCanonicalArithProgRamsey M k) : IsCanonicalArithProgRamsey N k :=
  ⟨le_trans hM.1 hMN, fun r ↦ (hM.2 r).mono_left hMN⟩

/-- Downward persistence of `Nat.IsCanonicalArithProgRamsey` under decreasing target length `k`. -/
theorem IsCanonicalArithProgRamsey.mono_length {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsCanonicalArithProgRamsey N k₂) : IsCanonicalArithProgRamsey N k₁ :=
  ⟨h.1, fun r c ↦ (h.2 r c).mono_length hk hk⟩

/-- Pigeonhole reduction from canonical Ramsey to monochromatic van der Waerden: when `r < k`,
every `r`-coloring avoids rainbow `k`-term progressions, so `IsCanonicalArithProgRamsey N k`
forces `IsArithProgRamsey N (fun _ : Fin r ↦ k)`. -/
theorem IsCanonicalArithProgRamsey.to_isArithProgRamsey {N r k : ℕ} (hr : r < k)
    (h : IsCanonicalArithProgRamsey N k) : IsArithProgRamsey N (fun _ : Fin r ↦ k) := by
  intro c
  rcases h.2 r c with hrain | hmono
  · exact absurd hrain (not_hasRainbowArithProg_of_lt hr c)
  · exact hmono

end CanonicalPredicate

/-! ### 2. Existence via Szemerédi's theorem and `Nat.canonicalVanDerWaerden` -/

section CanonicalExistence

private lemma coe_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℝ) = ∑ x ∈ s, (f x : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_isCanonicalArithProgRamsey_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ N : ℕ, IsCanonicalArithProgRamsey N k := by
  classical
  let η : ℝ := 1 / (24 * (k : ℝ) ^ 3)
  have hη : 0 < η := by positivity
  obtain ⟨M₀, _, hsz⟩ := Nat.szemeredi_arithProg_range (k := k) hk hη
  let N : ℕ := max M₀ (4 * k)
  have hN_ge_M₀ : M₀ ≤ N := le_max_left _ _
  have hN_ge_4k : 4 * k ≤ N := le_max_right _ _
  have hN_pos : 1 ≤ N := by omega
  refine ⟨N, hN_pos, fun r c ↦ ?_⟩
  by_contra hno
  rw [not_hasGallaiArithProg_iff] at hno
  rcases hno with ⟨hno_rain, hno_mono⟩
  let classSet (i : Fin r) : Finset ℕ :=
    (Finset.range N).filter fun x ↦ ∃ h : x < N, c ⟨x, h⟩ = i
  have hclass_lt : ∀ i : Fin r, ((classSet i).card : ℝ) < η * (N : ℝ) := by
    intro i
    by_contra hge
    push Not at hge
    obtain ⟨b, Δ, hΔ, hap⟩ :=
      hsz N hN_ge_M₀ (classSet i) (Finset.filter_subset _ _) hge
    apply hno_mono
    refine ⟨i, b, Δ, hΔ, fun u hu ↦ ?_⟩
    have hmem := Finset.mem_filter.mp (hap u hu)
    exact hmem.2
  let monoPairs : Finset (ℕ × ℕ) :=
    (Finset.range N ×ˢ Finset.range N).filter fun xy ↦
      ∃ (h₁ : xy.1 < N) (h₂ : xy.2 < N), c ⟨xy.1, h₁⟩ = c ⟨xy.2, h₂⟩
  have hcard_monoPairs_lt : (monoPairs.card : ℝ) < η * (N : ℝ) ^ 2 := by
    have hfiber : ∀ x ∈ Finset.range N,
        ((Finset.range N).filter fun y ↦
          ∃ (h₁ : x < N) (h₂ : y < N), c ⟨x, h₁⟩ = c ⟨y, h₂⟩) =
        if hx : x < N then classSet (c ⟨x, hx⟩) else ∅ := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp hx
      split_ifs
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, classSet]
      exact ⟨fun ⟨hy, h₁, h₂, hEq⟩ ↦ ⟨hy, h₂, hEq.symm⟩,
        fun ⟨hy, h₂, hEq⟩ ↦ ⟨hy, hxN, h₂, hEq.symm⟩⟩
    let rowEmbed (x : ℕ) : ℕ ↪ ℕ × ℕ :=
      ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let rowSet (x : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.range N).filter fun y ↦
        ∃ (h₁ : x < N) (h₂ : y < N), c ⟨x, h₁⟩ = c ⟨y, h₂⟩).map (rowEmbed x)
    have hmono_eq : monoPairs = (Finset.range N).biUnion rowSet := by
      ext ⟨x, y⟩
      rw [Finset.mem_biUnion]
      constructor
      · intro hmem
        rcases Finset.mem_filter.mp hmem with ⟨hxy, h⟩
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        exact ⟨x, hx, Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩, rfl⟩⟩
      · rintro ⟨x', hx', hmap⟩
        rcases Finset.mem_map.mp hmap with ⟨y', hy', heq⟩
        rcases Finset.mem_filter.mp hy' with ⟨hy', h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', hy'⟩, h⟩
    have hsum_eq : monoPairs.card = ∑ x ∈ Finset.range N,
        ((Finset.range N).filter fun y ↦
          ∃ (h₁ : x < N) (h₂ : y < N), c ⟨x, h₁⟩ = c ⟨y, h₂⟩).card := by
      rw [hmono_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
      · intro x _ x' _ hne
        dsimp only [Function.onFun, rowSet, rowEmbed]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ hab hab'
        rcases Finset.mem_map.mp hab with ⟨y, _, hy_eq⟩
        rcases Finset.mem_map.mp hab' with ⟨y', _, hy'_eq⟩
        have h1 : x = a := congrArg Prod.fst hy_eq
        have h2 : x' = a := congrArg Prod.fst hy'_eq
        exact hne (h1.trans h2.symm)
    have hsum_cast : (monoPairs.card : ℝ) =
        ∑ x ∈ Finset.range N,
          (((Finset.range N).filter fun y ↦
            ∃ (h₁ : x < N) (h₂ : y < N), c ⟨x, h₁⟩ = c ⟨y, h₂⟩).card : ℝ) := by
      rw [hsum_eq, coe_sum_finset]
    have hlt_each : ∀ x ∈ Finset.range N,
        (((Finset.range N).filter fun y ↦
          ∃ (h₁ : x < N) (h₂ : y < N), c ⟨x, h₁⟩ = c ⟨y, h₂⟩).card : ℝ) < η * (N : ℝ) := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp hx
      rw [hfiber x hx]
      split_ifs
      exact hclass_lt _
    have hneN : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN_pos⟩
    calc
      (monoPairs.card : ℝ) < ∑ _x ∈ Finset.range N, η * (N : ℝ) := by
        rw [hsum_cast]
        exact Finset.sum_lt_sum_of_nonempty hneN hlt_each
      _ = η * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  let apCand : Finset (ℕ × ℕ) :=
    Finset.range (N / 2) ×ˢ Finset.Icc 1 (N / (2 * k))
  have hap_lt : ∀ p ∈ apCand, ∀ u : ℕ, u < k → p.1 + u * p.2 < N := by
    intro ⟨a, d⟩ hp u hu
    dsimp only
    rcases Finset.mem_product.mp hp with ⟨ha, hd⟩
    have ha' : a < N / 2 := Finset.mem_range.mp ha
    have hd' : d ≤ N / (2 * k) := (Finset.mem_Icc.mp hd).2
    have hkd : u * d ≤ (k - 1) * (N / (2 * k)) := Nat.mul_le_mul (by omega) hd'
    have hk_div : k * (N / (2 * k)) ≤ N / 2 := by
      have h1 : 2 * (k * (N / (2 * k))) = 2 * k * (N / (2 * k)) := by ring
      have h2 : 2 * k * (N / (2 * k)) ≤ N := Nat.mul_div_le N (2 * k)
      omega
    have hle1 : (k - 1) * (N / (2 * k)) ≤ N / 2 :=
      le_trans (Nat.mul_le_mul_right _ (Nat.sub_le k 1)) hk_div
    omega
  have hcol_hit : ∀ p ∈ apCand, ∃ u₁ u₂ : ℕ, u₁ < u₂ ∧ u₂ < k ∧
      ∃ (h₁ : p.1 + u₁ * p.2 < N) (h₂ : p.1 + u₂ * p.2 < N),
        c ⟨p.1 + u₁ * p.2, h₁⟩ = c ⟨p.1 + u₂ * p.2, h₂⟩ := by
    intro ⟨a, d⟩ hp
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hlt_all : ∀ u : ℕ, u < k → a + u * d < N := fun u hu ↦ hap_lt (a, d) hp u hu
    have hnot := (not_hasRainbowArithProg_iff.mp hno_rain) a d hd_pos hlt_all
    rcases hnot with ⟨u₁, u₂, hu₁, hu₂, hEq, hne⟩
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ⟨u₁, u₂, h12, hu₂, hlt_all u₁ hu₁, hlt_all u₂ hu₂, hEq⟩
    · exact ⟨u₂, u₁, h21, hu₁, hlt_all u₂ hu₂, hlt_all u₁ hu₁, hEq.symm⟩
  let u₁Fn (p : apCand) : ℕ := Classical.choose (hcol_hit p.val p.property)
  let hu₁Spec (p : apCand) := Classical.choose_spec (hcol_hit p.val p.property)
  let u₂Fn (p : apCand) : ℕ := Classical.choose (hu₁Spec p)
  let hu₂Spec (p : apCand) := Classical.choose_spec (hu₁Spec p)
  let witnessMap : apCand → (ℕ × ℕ) × (ℕ × ℕ) := fun p ↦
    ((u₁Fn p, u₂Fn p), (p.val.1 + u₁Fn p * p.val.2, p.val.1 + u₂Fn p * p.val.2))
  have hwit_mem : ∀ p : apCand,
      witnessMap p ∈ (Finset.range k ×ˢ Finset.range k) ×ˢ monoPairs := by
    intro p
    obtain ⟨hu12, hu2k, hx1, hx2, hEq⟩ := hu₂Spec p
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_trans hu12 hu2k), Finset.mem_range.mpr hu2k⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx1, Finset.mem_range.mpr hx2⟩,
        hx1, hx2, hEq⟩
  have hwit_inj : Function.Injective witnessMap := by
    intro p q hEq
    have hu₁_eq : u₁Fn p = u₁Fn q := congrArg (fun x ↦ x.1.1) hEq
    have hu₂_eq : u₂Fn p = u₂Fn q := congrArg (fun x ↦ x.1.2) hEq
    have hx₁_eq : p.val.1 + u₁Fn p * p.val.2 = q.val.1 + u₁Fn q * q.val.2 :=
      congrArg (fun x ↦ x.2.1) hEq
    have hx₂_eq : p.val.1 + u₂Fn p * p.val.2 = q.val.1 + u₂Fn q * q.val.2 :=
      congrArg (fun x ↦ x.2.2) hEq
    have hu12 : u₁Fn p < u₂Fn p := (hu₂Spec p).1
    rw [← hu₁_eq] at hx₁_eq
    rw [← hu₂_eq] at hx₂_eq
    have hdiff : (u₂Fn p - u₁Fn p) * p.val.2 = (u₂Fn p - u₁Fn p) * q.val.2 := by
      have hm1 : u₁Fn p * p.val.2 + (u₂Fn p - u₁Fn p) * p.val.2 = u₂Fn p * p.val.2 := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hu12)]
      have hm2 : u₁Fn p * q.val.2 + (u₂Fn p - u₁Fn p) * q.val.2 = u₂Fn p * q.val.2 := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hu12)]
      omega
    have hd_eq : p.val.2 = q.val.2 := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hu12) hdiff
    have ha_eq : p.val.1 = q.val.1 := by
      rw [hd_eq] at hx₁_eq
      omega
    exact Subtype.ext (Prod.ext ha_eq hd_eq)
  have hcard_ap_le : apCand.card ≤ k ^ 2 * monoPairs.card := by
    have h1 : apCand.card ≤ ((Finset.range k ×ˢ Finset.range k) ×ˢ monoPairs).card := by
      simpa only [Fintype.card_coe] using
        Fintype.card_le_of_injective
          (fun p : apCand ↦
            (⟨witnessMap p, hwit_mem p⟩ :
              ↥((Finset.range k ×ˢ Finset.range k) ×ˢ monoPairs)))
          (fun _ _ h ↦ hwit_inj (congrArg Subtype.val h))
    calc
      apCand.card ≤ ((Finset.range k ×ˢ Finset.range k) ×ˢ monoPairs).card := h1
      _ = k ^ 2 * monoPairs.card := by
        simp only [Finset.card_product, Finset.card_range]
        ring
  have hcard_ap_eq : apCand.card = (N / 2) * (N / (2 * k)) := by
    simp [apCand, Finset.card_product, Finset.card_range, Nat.card_Icc]
  have hN_lower_1 : N ≤ 3 * (N / 2) := by omega
  have hN_lower_2 : N ≤ 4 * k * (N / (2 * k)) := by
    have hrem : N % (2 * k) < 2 * k := Nat.mod_lt N (by omega)
    have hdiv : 2 * k * (N / (2 * k)) + N % (2 * k) = N := Nat.div_add_mod N (2 * k)
    have hstep : 4 * k * (N / (2 * k)) = 2 * (2 * k * (N / (2 * k))) := by ring
    omega
  have hN2_le : N * N ≤ 12 * k * apCand.card := by
    calc
      N * N ≤ (3 * (N / 2)) * (4 * k * (N / (2 * k))) :=
        Nat.mul_le_mul hN_lower_1 hN_lower_2
      _ = 12 * k * ((N / 2) * (N / (2 * k))) := by ring
      _ = 12 * k * apCand.card := by rw [hcard_ap_eq]
  have hreal_bound : (N : ℝ) ^ 2 ≤ 12 * (k : ℝ) ^ 3 * (monoPairs.card : ℝ) := by
    have h1 : (N : ℝ) ^ 2 ≤ 12 * (k : ℝ) * (apCand.card : ℝ) := by
      have hsq : N ^ 2 ≤ 12 * k * apCand.card := by simpa [sq] using hN2_le
      exact_mod_cast hsq
    have h2 : (apCand.card : ℝ) ≤ (k : ℝ) ^ 2 * (monoPairs.card : ℝ) := by
      exact_mod_cast hcard_ap_le
    calc
      (N : ℝ) ^ 2 ≤ 12 * (k : ℝ) * (apCand.card : ℝ) := h1
      _ ≤ 12 * (k : ℝ) * ((k : ℝ) ^ 2 * (monoPairs.card : ℝ)) := by gcongr
      _ = 12 * (k : ℝ) ^ 3 * (monoPairs.card : ℝ) := by ring
  have hcontra : (N : ℝ) ^ 2 < (N : ℝ) ^ 2 / 2 := by
    have hk_pos : (0 : ℝ) < 12 * (k : ℝ) ^ 3 := by positivity
    calc
      (N : ℝ) ^ 2 ≤ 12 * (k : ℝ) ^ 3 * (monoPairs.card : ℝ) := hreal_bound
      _ < 12 * (k : ℝ) ^ 3 * (η * (N : ℝ) ^ 2) := mul_lt_mul_of_pos_left hcard_monoPairs_lt hk_pos
      _ = (N : ℝ) ^ 2 / 2 := by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        dsimp only [η]
        rw [show (12 : ℝ) * (k : ℝ) ^ 3 * (1 / (24 * (k : ℝ) ^ 3) * (N : ℝ) ^ 2) =
            ((k : ℝ) ^ 3 / (k : ℝ) ^ 3) * ((N : ℝ) ^ 2 / 2) by ring,
          div_self (pow_ne_zero 3 hk_ne), one_mul]
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  exact lt_irrefl _ (lt_trans hcontra (half_lt_self hN2_pos))

/-- **Existence of canonical van der Waerden numbers**: for every `k : ℕ`, there exists `N ≥ 1`
such that every finite coloring of `Fin N` contains either a monochromatic or a rainbow `k`-term
arithmetic progression. Proved unconditionally under standard Lean axioms via
`Nat.szemeredi_arithProg_range`. -/
theorem exists_isCanonicalArithProgRamsey (k : ℕ) :
    ∃ N : ℕ, IsCanonicalArithProgRamsey N k := by
  rcases Nat.lt_trichotomy k 3 with hk3 | rfl | hk3
  · interval_cases k
    · refine ⟨1, le_rfl, fun r c ↦ ?_⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Fin.elim0 (c 0)
      · exact HasGallaiArithProg.of_mono (HasMonoArithProg.of_zero (i := ⟨0, hr⟩) rfl)
    · refine ⟨1, le_rfl, fun r c ↦ ?_⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Fin.elim0 (c 0)
      · exact HasGallaiArithProg.of_mono (HasMonoArithProg.of_one 0 le_rfl)
    · refine ⟨2, by omega, fun r c ↦ ?_⟩
      by_cases h01 : c 0 = c 1
      · exact Or.inr ⟨c 0, 0, 1, Nat.zero_lt_one, fun u hu ↦ by
          dsimp only at hu
          rcases u with _ | _ | u
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, by simpa using h01.symm⟩
          · omega⟩
      · refine Or.inl ⟨0, 1, Nat.zero_lt_one, fun u hu ↦ by omega,
            fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
        rcases u₁ with _ | _ | u₁ <;> rcases u₂ with _ | _ | u₂
        · rfl
        · exact absurd (by simpa using heq) h01
        · omega
        · exact absurd (by simpa using heq.symm) h01
        · rfl
        · omega
        · omega
        · omega
        · omega
  · exact exists_isCanonicalArithProgRamsey_of_three_le (k := 3) le_rfl
  · exact exists_isCanonicalArithProgRamsey_of_three_le (k := k) (by omega)

/-- The **canonical van der Waerden number** `H(k)`: the least integer `N ≥ 1` such that every
finite coloring of `{1, ..., N}` (equivalently `Fin N`) contains either a monochromatic or a
rainbow positive-step `k`-term arithmetic progression. -/
@[expose] noncomputable def canonicalVanDerWaerden (k : ℕ) : ℕ :=
  sInf {N : ℕ | IsCanonicalArithProgRamsey N k}

/-- Definitional equality for `Nat.canonicalVanDerWaerden`. -/
theorem canonicalVanDerWaerden_def (k : ℕ) :
    canonicalVanDerWaerden k = sInf {N : ℕ | IsCanonicalArithProgRamsey N k} := rfl

/-- Nonemptiness of the set of canonical progression-Ramsey thresholds. -/
theorem nonempty_setOf_isCanonicalArithProgRamsey (k : ℕ) :
    {N : ℕ | IsCanonicalArithProgRamsey N k}.Nonempty :=
  exists_isCanonicalArithProgRamsey k

/-- Attainment of the canonical van der Waerden threshold. -/
theorem isCanonicalArithProgRamsey_canonicalVanDerWaerden (k : ℕ) :
    IsCanonicalArithProgRamsey (canonicalVanDerWaerden k) k :=
  Nat.sInf_mem (nonempty_setOf_isCanonicalArithProgRamsey k)

/-- Positivity bound `1 ≤ H(k)` for every `k : ℕ`. -/
theorem one_le_canonicalVanDerWaerden (k : ℕ) : 1 ≤ canonicalVanDerWaerden k :=
  (isCanonicalArithProgRamsey_canonicalVanDerWaerden k).1

/-- Every canonical progression-Ramsey threshold upper-bounds `Nat.canonicalVanDerWaerden`. -/
theorem canonicalVanDerWaerden_le {N k : ℕ} (h : IsCanonicalArithProgRamsey N k) :
    canonicalVanDerWaerden k ≤ N :=
  Nat.sInf_le h

/-- Threshold equivalence for `Nat.canonicalVanDerWaerden`: `H(k) ≤ N` if and only if `N` is
canonical progression-Ramsey for length `k`. -/
@[simp, grind =]
theorem canonicalVanDerWaerden_le_iff {N k : ℕ} :
    canonicalVanDerWaerden k ≤ N ↔ IsCanonicalArithProgRamsey N k :=
  ⟨fun h ↦ (isCanonicalArithProgRamsey_canonicalVanDerWaerden k).mono_left h,
    canonicalVanDerWaerden_le⟩

/-- Strict lower-bound characterization for `Nat.canonicalVanDerWaerden`. -/
theorem lt_canonicalVanDerWaerden_iff {N k : ℕ} :
    N < canonicalVanDerWaerden k ↔ ¬ IsCanonicalArithProgRamsey N k := by
  rw [← not_le, canonicalVanDerWaerden_le_iff]

/-- Monotonicity of `Nat.canonicalVanDerWaerden` in the progression length `k`. -/
theorem canonicalVanDerWaerden_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    canonicalVanDerWaerden k₁ ≤ canonicalVanDerWaerden k₂ :=
  canonicalVanDerWaerden_le ((isCanonicalArithProgRamsey_canonicalVanDerWaerden k₂).mono_length hk)

/-- **Pigeonhole reduction `W(k - 1, k) ≤ H(k)`**: for every `k ≥ 2`, every `(k - 1)`-coloring
of `[N]` cannot contain a rainbow `k`-term progression, so `H(k)` forces a monochromatic `k`-term
progression and hence `W(k - 1, k) ≤ H(k)`. -/
theorem vanDerWaerden_pred_le_canonicalVanDerWaerden {k : ℕ} (hk : 2 ≤ k) :
    vanDerWaerden (k - 1) k ≤ canonicalVanDerWaerden k :=
  vanDerWaerden_le_iff.mpr
    ((isCanonicalArithProgRamsey_canonicalVanDerWaerden k).to_isArithProgRamsey (by omega))

/-- Exact evaluation `H(0) = 1`. -/
@[simp]
theorem canonicalVanDerWaerden_zero : canonicalVanDerWaerden 0 = 1 := by
  apply le_antisymm
  · refine canonicalVanDerWaerden_le ⟨le_rfl, fun r c ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (c 0)
    · exact HasGallaiArithProg.of_mono (HasMonoArithProg.of_zero (i := ⟨0, hr⟩) rfl)
  · exact one_le_canonicalVanDerWaerden 0

/-- Exact evaluation `H(1) = 1`. -/
@[simp]
theorem canonicalVanDerWaerden_one : canonicalVanDerWaerden 1 = 1 := by
  apply le_antisymm
  · refine canonicalVanDerWaerden_le ⟨le_rfl, fun r c ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (c 0)
    · exact HasGallaiArithProg.of_mono (HasMonoArithProg.of_one 0 le_rfl)
  · exact one_le_canonicalVanDerWaerden 1

/-- Exact evaluation `H(2) = 2`. -/
@[simp]
theorem canonicalVanDerWaerden_two : canonicalVanDerWaerden 2 = 2 := by
  apply le_antisymm
  · refine canonicalVanDerWaerden_le ⟨by omega, fun r c ↦ ?_⟩
    by_cases h01 : c 0 = c 1
    · exact Or.inr ⟨c 0, 0, 1, Nat.zero_lt_one, fun u hu ↦ by
        dsimp only at hu
        rcases u with _ | _ | u
        · exact ⟨by omega, rfl⟩
        · exact ⟨by omega, by simpa using h01.symm⟩
        · omega⟩
    · refine Or.inl ⟨0, 1, Nat.zero_lt_one, fun u hu ↦ by omega,
          fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
      rcases u₁ with _ | _ | u₁ <;> rcases u₂ with _ | _ | u₂
      · rfl
      · exact absurd (by simpa using heq) h01
      · omega
      · exact absurd (by simpa using heq.symm) h01
      · rfl
      · omega
      · omega
      · omega
      · omega
  · have hlt : 1 < canonicalVanDerWaerden 2 := by
      rw [lt_canonicalVanDerWaerden_iff, not_isCanonicalArithProgRamsey_iff]
      refine Or.inr ⟨1, fun _ ↦ 0, not_hasGallaiArithProg_iff.mpr
        ⟨not_hasRainbowArithProg_of_lt (by omega) _, ?_⟩⟩
      rintro ⟨_, a, d, hd, hu⟩
      obtain ⟨h1, _⟩ := hu 1 (by dsimp only; omega)
      omega
    omega

/-- Explicit `2`-coloring witness on `Fin 8` showing `¬ IsCanonicalArithProgRamsey 8 3` and hence
`9 ≤ H(3)`. -/
theorem not_isCanonicalArithProgRamsey_eight_three :
    ¬ IsCanonicalArithProgRamsey 8 3 := by
  rw [not_isCanonicalArithProgRamsey_iff]
  exact Or.inr ⟨2, twoThreeLowerColoring, not_hasGallaiArithProg_iff.mpr
    ⟨not_hasRainbowArithProg_of_lt (by omega) twoThreeLowerColoring,
      not_hasMonoArithProg_twoThreeLowerColoring⟩⟩

/-- Lower bound `9 ≤ H(3)` (via `W(2, 3) = 9 ≤ H(3)`). -/
theorem le_canonicalVanDerWaerden_three : 9 ≤ canonicalVanDerWaerden 3 := by
  simpa using vanDerWaerden_pred_le_canonicalVanDerWaerden (k := 3) (by omega)

end CanonicalExistence

/-! ### 3. Anti-van der Waerden numbers -/

section AntiVanDerWaerden

/-- `t` colors suffice for the *anti-van der Waerden property* on `[n]` at progression length `k`
if (when `1 ≤ n`, `1 ≤ t` and) every surjective `t`-coloring `Fin n → Fin t` admits a rainbow
positive-step `k`-term arithmetic progression. -/
@[expose] def IsAntiVanDerWaerden (n k t : ℕ) : Prop :=
  (1 ≤ n → 1 ≤ t) ∧ ∀ c : Fin n → Fin t, Function.Surjective c → HasRainbowArithProg n k c

/-- Definitional equality for `Nat.IsAntiVanDerWaerden`. -/
theorem isAntiVanDerWaerden_def (n k t : ℕ) :
    IsAntiVanDerWaerden n k t =
      ((1 ≤ n → 1 ≤ t) ∧ ∀ c : Fin n → Fin t, Function.Surjective c → HasRainbowArithProg n k c) :=
  rfl

/-- Characterization of `Nat.IsAntiVanDerWaerden`. -/
@[simp, grind =]
theorem isAntiVanDerWaerden_iff {n k t : ℕ} :
    IsAntiVanDerWaerden n k t ↔
      (1 ≤ n → 1 ≤ t) ∧ ∀ c : Fin n → Fin t, Function.Surjective c → HasRainbowArithProg n k c :=
  Iff.rfl

/-- Equivalent formulation of `Nat.IsAntiVanDerWaerden` on `{1, ..., n}` via
`Nat.finEquivIccOne`. -/
theorem isAntiVanDerWaerden_iff_iccOne {n k t : ℕ} :
    IsAntiVanDerWaerden n k t ↔
      (1 ≤ n → 1 ≤ t) ∧ ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin t, Function.Surjective c →
        ∃ (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∃ h : (∀ u : ℕ, u < k → 1 ≤ a + u * d ∧ a + u * d ≤ n),
            ∀ (u₁ u₂ : ℕ) (hu₁ : u₁ < k) (hu₂ : u₂ < k),
              c ⟨a + u₁ * d, h u₁ hu₁⟩ = c ⟨a + u₂ * d, h u₂ hu₂⟩ → u₁ = u₂ := by
  rw [isAntiVanDerWaerden_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun hicc c hc ↦ ?_⟩
  · exact hasRainbowArithProg_comp_finEquivIccOne_iff.mp
      (h (c ∘ finEquivIccOne n) (hc.comp (finEquivIccOne n).surjective))
  · have h' := (hasRainbowArithProg_comp_finEquivIccOne_iff
        (c := c ∘ (finEquivIccOne n).symm)).mpr
      (hicc (c ∘ (finEquivIccOne n).symm) (hc.comp (finEquivIccOne n).symm.surjective))
    have hcomp : (c ∘ (finEquivIccOne n).symm) ∘ finEquivIccOne n = c := by ext x; simp
    rwa [hcomp] at h'

/-- When `n < t`, no surjective coloring `Fin n → Fin t` exists, so `Nat.IsAntiVanDerWaerden n k t`
holds vacuously. -/
theorem isAntiVanDerWaerden_of_lt {n k t : ℕ} (hnt : n < t) :
    IsAntiVanDerWaerden n k t := by
  refine ⟨fun _ ↦ by omega, fun c hc ↦ ?_⟩
  have hle : t ≤ n := by simpa using Fintype.card_le_of_surjective c hc
  omega

/-- Upward persistence of `Nat.IsAntiVanDerWaerden` in the color count `t`, proved by merging
colors `Fin t' → Fin t` via clamping `j ↦ min j (t - 1)`. -/
theorem IsAntiVanDerWaerden.mono_colors {n k t t' : ℕ} (htt' : t ≤ t')
    (ht : IsAntiVanDerWaerden n k t) : IsAntiVanDerWaerden n k t' := by
  refine ⟨fun hn ↦ le_trans (ht.1 hn) htt', fun c hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hn0 : n = 0 := by
      by_contra hne
      exact absurd (ht.1 (Nat.pos_of_ne_zero hne)) (by omega)
    subst hn0
    have hsurj : Function.Surjective (fun x : Fin 0 ↦ c x) := hc
    rcases Nat.eq_zero_or_pos t' with rfl | ht'
    · exact ht.2 c hc
    · obtain ⟨x, _⟩ := hsurj ⟨0, ht'⟩
      exact Fin.elim0 x
  · let q : Fin t' → Fin t := fun j ↦ ⟨min j.val (t - 1), by omega⟩
    have hq : Function.Surjective q := fun y ↦ by
      refine ⟨⟨y.val, lt_of_lt_of_le y.isLt htt'⟩, Fin.ext ?_⟩
      dsimp [q]
      omega
    exact (ht.2 (q ∘ c) (hq.comp hc)).of_comp q

/-- When `k ≤ n`, every surjective `n`-coloring of `Fin n` is bijective and admits a rainbow
`k`-term progression. -/
theorem isAntiVanDerWaerden_self_of_le {n k : ℕ} (hkn : k ≤ n) :
    IsAntiVanDerWaerden n k n :=
  ⟨fun h ↦ h,
    fun _ hc ↦ HasRainbowArithProg.of_injective (Finite.injective_iff_surjective.mpr hc) hkn⟩

/-- Existence of an anti-van der Waerden threshold for all `n, k : ℕ`, witnessed by `n + 1`. -/
theorem exists_isAntiVanDerWaerden (n k : ℕ) : ∃ t : ℕ, IsAntiVanDerWaerden n k t :=
  ⟨n + 1, isAntiVanDerWaerden_of_lt (Nat.lt_succ_self n)⟩

/-- The **anti-van der Waerden number** `\aw([n], k)`: the least number of colors `t` such that
every surjective `t`-coloring of `[n]` contains a rainbow positive-step `k`-term arithmetic
progression (equal to `n + 1` when `n < k` and `2 ≤ k`). -/
@[expose] noncomputable def antiVanDerWaerden (n k : ℕ) : ℕ :=
  sInf {t : ℕ | IsAntiVanDerWaerden n k t}

/-- Definitional equality for `Nat.antiVanDerWaerden`. -/
theorem antiVanDerWaerden_def (n k : ℕ) :
    antiVanDerWaerden n k = sInf {t : ℕ | IsAntiVanDerWaerden n k t} := rfl

/-- Attainment of the anti-van der Waerden number. -/
theorem isAntiVanDerWaerden_antiVanDerWaerden (n k : ℕ) :
    IsAntiVanDerWaerden n k (antiVanDerWaerden n k) :=
  Nat.sInf_mem (s := {t : ℕ | IsAntiVanDerWaerden n k t}) (exists_isAntiVanDerWaerden n k)

/-- Upper bound via any valid color count `t`. -/
theorem antiVanDerWaerden_le {n k t : ℕ} (h : IsAntiVanDerWaerden n k t) :
    antiVanDerWaerden n k ≤ t :=
  Nat.sInf_le h

/-- Threshold equivalence for `Nat.antiVanDerWaerden`. -/
@[simp, grind =]
theorem antiVanDerWaerden_le_iff {n k t : ℕ} :
    antiVanDerWaerden n k ≤ t ↔ IsAntiVanDerWaerden n k t :=
  ⟨fun h ↦ (isAntiVanDerWaerden_antiVanDerWaerden n k).mono_colors h, antiVanDerWaerden_le⟩

/-- Strict lower-bound characterization for `Nat.antiVanDerWaerden`. -/
theorem lt_antiVanDerWaerden_iff {n k t : ℕ} :
    t < antiVanDerWaerden n k ↔ ¬ IsAntiVanDerWaerden n k t := by
  rw [← not_le, antiVanDerWaerden_le_iff]

/-- Upper bound `\aw([n], k) ≤ n` whenever `k ≤ n`. -/
theorem antiVanDerWaerden_le_of_le {n k : ℕ} (hkn : k ≤ n) :
    antiVanDerWaerden n k ≤ n :=
  antiVanDerWaerden_le (isAntiVanDerWaerden_self_of_le hkn)

/-- **Pigeonhole lower bound `\aw([n], k) ≥ k`**: for all `k ≤ n`, any surjective `t`-coloring
with `t < k` colors cannot assign `k` distinct colors to a `k`-term progression. -/
theorem le_antiVanDerWaerden {n k : ℕ} (hkn : k ≤ n) :
    k ≤ antiVanDerWaerden n k := by
  by_contra! hlt
  set t : ℕ := antiVanDerWaerden n k
  have ht_spec : IsAntiVanDerWaerden n k t := isAntiVanDerWaerden_antiVanDerWaerden n k
  have ht_pos : 1 ≤ t := ht_spec.1 (by omega)
  let c : Fin n → Fin t := fun x ↦ ⟨min x.val (t - 1), by omega⟩
  have hsurj : Function.Surjective c := fun y ↦ by
    refine ⟨⟨y.val, lt_of_lt_of_le y.isLt (by omega : t ≤ n)⟩, Fin.ext ?_⟩
    dsimp [c]
    omega
  exact absurd (ht_spec.2 c hsurj) (not_hasRainbowArithProg_of_lt hlt c)

/-- Exact evaluation `\aw([3], 3) = 3`. -/
@[simp]
theorem antiVanDerWaerden_three_three : antiVanDerWaerden 3 3 = 3 :=
  le_antisymm (antiVanDerWaerden_le_of_le le_rfl) (le_antiVanDerWaerden le_rfl)

/-- Surjective `3`-coloring witness on `Fin 4` (`[0, 1, 1, 2]`) avoiding rainbow `3`-term
arithmetic progressions, showing `\aw([4], 3) = 4`. -/
@[simp]
theorem antiVanDerWaerden_four_three : antiVanDerWaerden 4 3 = 4 := by
  apply le_antisymm (antiVanDerWaerden_le_of_le (by omega))
  have hnot : ¬ IsAntiVanDerWaerden 4 3 3 := by
    intro h
    let c : Fin 4 → Fin 3 := fun i ↦
      match i.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | _ => 2
    have hsurj : Function.Surjective c := by
      rintro ⟨j, hj⟩
      rcases j with _ | _ | _ | j
      · exact ⟨0, Fin.ext rfl⟩
      · exact ⟨1, Fin.ext rfl⟩
      · exact ⟨3, Fin.ext rfl⟩
      · omega
    have hrain := h.2 c hsurj
    rw [hasRainbowArithProg_three_iff] at hrain
    rcases hrain with ⟨a, d, hd, ha, had, ha2d, h01, h12, _⟩
    have hd1 : d = 1 := by omega
    subst hd1
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact h12 (Fin.ext rfl)
    · exact h01 (Fin.ext rfl)
  have hlt := lt_antiVanDerWaerden_iff.mpr hnot
  omega

end AntiVanDerWaerden

end Nat
