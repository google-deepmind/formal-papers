module

public import PaperLib.Combinatorics.Additive.AdditiveDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative Rectification in Cyclic Groups via Additive Dimension

This module develops multiplicative rectification in cyclic groups `ZMod k` (`k ≥ 2`) controlled
by the additive dimension `Finset.addDim` (`PaperLib.Combinatorics.Additive.AdditiveDimension`):

1. **Cube span cardinality bound**: any finite subset `D` of a finite abelian group satisfies
   `#D.addSpan ≤ 3 ^ #D` (`Finset.card_addSpan_le_three_pow`), and consequently any finite subset
   `S` satisfies `#S ≤ 3 ^ S.addDim` (`Finset.card_le_three_pow_addDim`).
2. **Modular norm representative bound**: `ZMod.abs_valMinAbs_le_of_intCast_eq` proves
   `|x.valMinAbs| ≤ |y|` for any integer representative `(y : ZMod k) = x`.
3. **Combinatorial pigeonhole rectification in `ZMod k`**: for `k ≥ 2` and a finite subset
   `B : Finset (ZMod k)` of additive dimension `h = B.addDim`:
   - if `h = 0`, then `u = 1` gives `((u : ZMod k) * b).valMinAbs = 0` for all `b ∈ B`
     (`ZMod.exists_units_smul_valMinAbs_eq_zero`);
   - if `0 < h` and `1 ≤ m` satisfies `m ^ h < k.minFac`, pigeonholing `Fin k.minFac →
     (Fin h → Fin m)` on a maximal additively dissociated subset `D ⊆ B` yields a unit
     `u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| * m ≤ h * (k - 1) < h * k`
     (`ZMod.exists_units_smul_valMinAbs_mul_le`, `ZMod.exists_units_smul_valMinAbs_lt`), and
     taking `m = Nat.ceil (p ^ (1 / h)) - 1` yields the full `≤ 2 * h * k / p ^ (1 / h)` chain
     (`ZMod.exists_units_smul_valMinAbs_le_rpow`).
4. **Analytic rectification regimes**: explicit-constant thresholds for any `C₀ ≥ 1` (and
   existential corollaries for any `C > 0`) in:
   - the `(log p)^{1/2}` regime (`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_sqrt_log`,
     `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log`),
   - the `#B ≤ M` `(log p) / log M` regime
     (`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div`,
     `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_mul_log_div`,
     `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_log_div`) and combined `max` threshold
     (`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_max`,
     `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max`), and
   - the direct interval-denominator `(log p) / (3 * log M)` regime without `#B ≤ M`
     (`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div_three`,
     `ZMod.exists_units_smul_valMinAbs_lt_div_of_minFac_ge_and_sqrt_log_le`).
5. **Wraparound-free integer lifting**: `ZMod.sum_eq_zero_iff_sum_valMinAbs_eq_zero`.

## Main declarations

* `Finset.card_addSpan_le_three_pow`, `Finset.card_le_three_pow_addDim`: cube span and
  additive-dimension cardinality bounds.
* `ZMod.abs_valMinAbs_le_of_intCast_eq`, `ZMod.exists_units_smul_valMinAbs_eq_zero`,
  `ZMod.exists_units_smul_valMinAbs_mul_le`, `ZMod.exists_units_smul_valMinAbs_lt`,
  `ZMod.exists_units_smul_valMinAbs_le_rpow`: combinatorial pigeonhole rectification in `ZMod k`.
* `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_sqrt_log`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_mul_log_div`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_log_div`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_max`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div_three`,
  `ZMod.exists_units_smul_valMinAbs_lt_div_of_minFac_ge_and_sqrt_log_le`: analytic rectification.
* `ZMod.sum_eq_zero_iff_sum_valMinAbs_eq_zero`: wraparound-free integer lifting of modular sums.

## References

* Simone Costa, Stefano Della Fiore, *New bounds for (weak) sequenceability in $\mathbb{Z}_k$*,
  arXiv:2602.19989 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finset

/-- The additive cube `D.addSpan` of a finite subset `D` of a finite abelian group has
cardinality at most `3 ^ #D`. -/
theorem card_addSpan_le_three_pow {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (D : Finset G) : #D.addSpan ≤ 3 ^ #D := by
  let coeff : Fin 3 → ℤ := fun c ↦ if c = 0 then 0 else if c = 1 then 1 else -1
  let f : (D → Fin 3) → G := fun c ↦ ∑ d : D, coeff (c d) • d.val
  have hsub : D.addSpan ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨ε, hε, rfl⟩ := mem_addSpan.mp hx
    let c : D → Fin 3 := fun d ↦ if ε d.val = 0 then 0 else if ε d.val = 1 then 1 else 2
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
    have hterm : ∀ d : D, coeff (c d) • d.val = ε d.val • d.val := by
      intro d
      rcases hε d.val with h | h | h <;> simp [c, coeff, h]
    simp only [f, hterm]
    exact Finset.sum_coe_sort D (fun d ↦ ε d • d)
  calc
    #D.addSpan ≤ #(Finset.univ.image f) := card_le_card hsub
    _ ≤ #(Finset.univ : Finset (D → Fin 3)) := card_image_le
    _ = 3 ^ #D := by simp

/-- Any finite subset `S` of a finite abelian group has cardinality at most `3 ^ S.addDim`. -/
theorem card_le_three_pow_addDim {G : Type*} [AddCommGroup G] [Finite G]
    (S : Finset G) : #S ≤ 3 ^ S.addDim := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨D, hDS, hD, hcard⟩ := exists_addDissociated_card_eq_addDim S
  calc
    #S ≤ #D.addSpan := card_le_card (subset_addSpan_of_addDim hDS hD hcard)
    _ ≤ 3 ^ #D := card_addSpan_le_three_pow D
    _ = 3 ^ S.addDim := by rw [hcard]

end Finset

namespace ZMod

section CombinatorialRectification

/-- For any integer representative `y : ℤ` of `x : ZMod k` (`k ≥ 1`), `|x.valMinAbs| ≤ |y|`. -/
theorem abs_valMinAbs_le_of_intCast_eq {k : ℕ} [NeZero k] {x : ZMod k} {y : ℤ}
    (h : (y : ZMod k) = x) :
    |x.valMinAbs| ≤ |y| := by
  by_contra hlt
  push Not at hlt
  have hnat : x.valMinAbs.natAbs ≤ k / 2 := ZMod.natAbs_valMinAbs_le x
  have h2val : 2 * |x.valMinAbs| ≤ (k : ℤ) := by
    have h1 : (x.valMinAbs.natAbs : ℤ) ≤ ((k / 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
    have h2 : 2 * (k / 2) ≤ k := by omega
    have h3 : (2 * ((k / 2 : ℕ) : ℤ)) ≤ (k : ℤ) := by exact_mod_cast h2
    have habs_eq : (x.valMinAbs.natAbs : ℤ) = |x.valMinAbs| := by simp
    linarith
  have hsub_eq : ((y - x.valMinAbs : ℤ) : ZMod k) = 0 := by
    rw [Int.cast_sub, h, ZMod.coe_valMinAbs, sub_self]
  have hdvd : (k : ℤ) ∣ y - x.valMinAbs :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub_eq
  have hdvd_abs : (k : ℤ) ∣ |y - x.valMinAbs| := by
    rcases abs_choice (y - x.valMinAbs) with hpos | hneg
    · rwa [hpos]
    · rw [hneg]; exact dvd_neg.mpr hdvd
  have hne0 : y - x.valMinAbs ≠ 0 := fun h0 ↦ by
    have : y = x.valMinAbs := sub_eq_zero.mp h0
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have hle_diff : (k : ℤ) ≤ |y - x.valMinAbs| :=
    Int.le_of_dvd (abs_pos.mpr hne0) hdvd_abs
  have htri : |y - x.valMinAbs| ≤ |y| + |x.valMinAbs| := by
    simpa [sub_eq_add_neg] using abs_add_le y (-x.valMinAbs)
  linarith

private lemma coprime_of_pos_lt_minFac {δ k : ℕ} (hpos : 0 < δ) (hlt : δ < k.minFac) :
    Nat.Coprime δ k := by
  by_contra hnot
  set q := Nat.gcd δ k
  have hq_ne1 : q ≠ 1 := hnot
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left k hpos
  have hq_ge2 : 2 ≤ q := by omega
  have hmin_le : k.minFac ≤ q := Nat.minFac_le_of_dvd hq_ge2 (Nat.gcd_dvd_right δ k)
  have hq_le : q ≤ δ := Nat.le_of_dvd hpos (Nat.gcd_dvd_left δ k)
  omega

private lemma abs_valMinAbs_mul_le_of_div_eq {k m t₁ t₂ : ℕ} [NeZero k]
    (ht : t₁ < t₂) (u : (ZMod k)ˣ) (hu : (u : ZMod k) = ((t₂ - t₁ : ℕ) : ZMod k))
    (d : ZMod k)
    (hdiv : ((t₁ : ZMod k) * d).val * m / k = ((t₂ : ZMod k) * d).val * m / k) :
    |((u : ZMod k) * d).valMinAbs| * (m : ℤ) ≤ (k : ℤ) - 1 := by
  set a₁ := ((t₁ : ZMod k) * d).val
  set a₂ := ((t₂ : ZMod k) * d).val
  let dval : ℤ := (a₂ : ℤ) - (a₁ : ℤ)
  have hcoe : (dval : ZMod k) = (u : ZMod k) * d := by
    rw [hu, Nat.cast_sub ht.le]
    simp only [dval, Int.cast_sub, Int.cast_natCast, a₂, a₁, ZMod.natCast_zmod_val]
    ring
  set q := a₁ * m / k
  have h1 : k * q + a₁ * m % k = a₁ * m := Nat.div_add_mod (a₁ * m) k
  have h2 : k * q + a₂ * m % k = a₂ * m := by
    rw [hdiv]
    exact Nat.div_add_mod (a₂ * m) k
  let r₁ : ℤ := ((a₁ * m % k : ℕ) : ℤ)
  let r₂ : ℤ := ((a₂ * m % k : ℕ) : ℤ)
  have hr₁_nonneg : 0 ≤ r₁ := Nat.cast_nonneg _
  have hr₂_nonneg : 0 ≤ r₂ := Nat.cast_nonneg _
  have hr₁_lt : r₁ < (k : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt _ (NeZero.pos k))
  have hr₂_lt : r₂ < (k : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt _ (NeZero.pos k))
  have hdm : dval * (m : ℤ) = r₂ - r₁ := by
    have h1z : (k : ℤ) * (q : ℤ) + r₁ = (a₁ : ℤ) * (m : ℤ) := by
      simpa [r₁] using congrArg (Nat.cast : ℕ → ℤ) h1
    have h2z : (k : ℤ) * (q : ℤ) + r₂ = (a₂ : ℤ) * (m : ℤ) := by
      simpa [r₂] using congrArg (Nat.cast : ℕ → ℤ) h2
    dsimp [dval]
    linarith
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  have habs : |dval| * (m : ℤ) ≤ (k : ℤ) - 1 := by
    have habs_mul : |dval * (m : ℤ)| ≤ (k : ℤ) - 1 := by
      rw [hdm, abs_le]
      constructor <;> omega
    rwa [abs_mul, abs_of_nonneg hm_nonneg] at habs_mul
  exact (mul_le_mul_of_nonneg_right (abs_valMinAbs_le_of_intCast_eq hcoe) hm_nonneg).trans habs

private lemma abs_valMinAbs_mul_le_of_addSpan {k m : ℕ} [NeZero k] {D : Finset (ZMod k)}
    (u : (ZMod k)ˣ)
    (hd_bound : ∀ d ∈ D, |((u : ZMod k) * d).valMinAbs| * (m : ℤ) ≤ (k : ℤ) - 1)
    {b : ZMod k} (hb : b ∈ D.addSpan) :
    |((u : ZMod k) * b).valMinAbs| * (m : ℤ) ≤ (#D : ℤ) * ((k : ℤ) - 1) := by
  obtain ⟨μ, hμ, rfl⟩ := Finset.mem_addSpan.mp hb
  let y : ℤ := ∑ d ∈ D, μ d * ((u : ZMod k) * d).valMinAbs
  have hcoe : (y : ZMod k) = (u : ZMod k) * ∑ d ∈ D, μ d • d := by
    simp only [y, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs, Finset.mul_sum, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  have hy_mul : |y| * (m : ℤ) ≤ (#D : ℤ) * ((k : ℤ) - 1) := by
    calc
      |y| * (m : ℤ)
        ≤ (∑ d ∈ D, |μ d * ((u : ZMod k) * d).valMinAbs|) * (m : ℤ) :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ D) hm_nonneg
      _ = ∑ d ∈ D, |μ d * ((u : ZMod k) * d).valMinAbs| * (m : ℤ) :=
            Finset.sum_mul D _ (m : ℤ)
      _ ≤ ∑ _d ∈ D, ((k : ℤ) - 1) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hμ1 : |μ d| ≤ 1 := by
              rcases hμ d with h1 | h1 | h1 <;> simp [h1]
            have hterm : |μ d * ((u : ZMod k) * d).valMinAbs| ≤
                |((u : ZMod k) * d).valMinAbs| := by
              rw [abs_mul]
              simpa using mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)
            exact (mul_le_mul_of_nonneg_right hterm hm_nonneg).trans (hd_bound d hd)
      _ = (#D : ℤ) * ((k : ℤ) - 1) := by simp only [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (abs_valMinAbs_le_of_intCast_eq hcoe) hm_nonneg).trans hy_mul

/-- If `B : Finset (ZMod k)` has additive dimension `0`, then multiplication by the unit `1`
annihilates every element of `B`, so `((u : ZMod k) * b).valMinAbs = 0` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_eq_zero {k : ℕ} (B : Finset (ZMod k))
    (hh : B.addDim = 0) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B, ((u : ZMod k) * b).valMinAbs = 0 := by
  refine ⟨1, fun b hb ↦ ?_⟩
  rw [Finset.addDim_eq_zero_iff.mp hh b hb, mul_zero, valMinAbs_zero]

/-- **Combinatorial pigeonhole rectification in `ZMod k` (sharp `(k - 1)` bound)**: for `k ≥ 2`,
any `B : Finset (ZMod k)` of additive dimension `h = B.addDim`, and any `m ≥ 1` with
`m ^ h < k.minFac`, there exists `u : (ZMod k)ˣ` with
`|((u : ZMod k) * b).valMinAbs| * m ≤ h * (k - 1)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_mul_le {k m : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k))
    (hm_pos : 1 ≤ m) (hm_lt : m ^ B.addDim < k.minFac) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      |((u : ZMod k) * b).valMinAbs| * (m : ℤ) ≤ (B.addDim : ℤ) * ((k : ℤ) - 1) := by
  have : NeZero k := ⟨by omega⟩
  set h := B.addDim
  set p := k.minFac
  have hk_pos : 0 < k := by omega
  obtain ⟨D, hDB, hD, hDcard⟩ := Finset.exists_addDissociated_card_eq_addDim B
  let e : Fin h ≃ D := (Fintype.equivFinOfCardEq (by simpa using hDcard)).symm
  let bucket : Fin p → Fin h → Fin m := fun t i ↦
    ⟨((t.val : ZMod k) * (e i).val).val * m / k, by
      rw [Nat.div_lt_iff_lt_mul hk_pos, mul_comm m k]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hm_pos⟩
  have hcard_lt : Fintype.card (Fin h → Fin m) < Fintype.card (Fin p) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hm_lt
  obtain ⟨s₁, s₂, hs_ne, hs_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  have hval_ne : s₁.val ≠ s₂.val := Fin.val_ne_of_ne hs_ne
  obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ :
      ∃ t₁ t₂ : Fin p, t₁.val < t₂.val ∧ bucket t₁ = bucket t₂ := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨s₁, s₂, hlt, hs_eq⟩
    · exact ⟨s₂, s₁, hgt, hs_eq.symm⟩
  have hδ_pos : 0 < t₂.val - t₁.val := Nat.sub_pos_of_lt ht_lt
  have hδ_lt : t₂.val - t₁.val < p := lt_of_le_of_lt (Nat.sub_le _ _) t₂.isLt
  have hcop : Nat.Coprime (t₂.val - t₁.val) k := coprime_of_pos_lt_minFac hδ_pos hδ_lt
  let u : (ZMod k)ˣ := unitOfCoprime (t₂.val - t₁.val) hcop
  have hu : (u : ZMod k) = ((t₂.val - t₁.val : ℕ) : ZMod k) := coe_unitOfCoprime _ hcop
  have hd_bound : ∀ d ∈ D, |((u : ZMod k) * d).valMinAbs| * (m : ℤ) ≤ (k : ℤ) - 1 := by
    intro d hd
    obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
    have hid : (e i).val = d := congrArg Subtype.val hi
    have hdiv : ((t₁.val : ZMod k) * (e i).val).val * m / k =
        ((t₂.val : ZMod k) * (e i).val).val * m / k := by
      have hi' := congrArg (fun f ↦ (f i).val) ht_eq
      simpa [bucket] using hi'
    rw [← hid]
    exact abs_valMinAbs_mul_le_of_div_eq ht_lt u hu (e i).val hdiv
  refine ⟨u, fun b hb ↦ ?_⟩
  have hb_span : b ∈ D.addSpan := Finset.subset_addSpan_of_addDim hDB hD hDcard hb
  simpa [hDcard] using abs_valMinAbs_mul_le_of_addSpan u hd_bound hb_span

/-- **Combinatorial pigeonhole rectification in `ZMod k`**: for `k ≥ 2`, any `B : Finset (ZMod k)`
of additive dimension `h = B.addDim > 0`, and any `m ≥ 1` with `m ^ h < k.minFac`, there exists
`u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| * m < h * k` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt {k m : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k))
    (hh : 0 < B.addDim) (hm_pos : 1 ≤ m) (hm_lt : m ^ B.addDim < k.minFac) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      |((u : ZMod k) * b).valMinAbs| * (m : ℤ) < (B.addDim : ℤ) * (k : ℤ) := by
  obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_mul_le hk B hm_pos hm_lt
  refine ⟨u, fun b hb ↦ lt_of_le_of_lt (hu b hb) ?_⟩
  have hh_pos : (0 : ℤ) < (B.addDim : ℤ) := Nat.cast_pos.mpr hh
  nlinarith

/-- **Full pigeonhole rectification chain**: for `k ≥ 2` and `B : Finset (ZMod k)` with
`h = B.addDim ≥ 1`, setting `p = k.minFac` and `m = Nat.ceil (p ^ (1 / h)) - 1`, we have `1 ≤ m`
and there exists `u : (ZMod k)ˣ` satisfying
`|((u : ZMod k) * b).valMinAbs| ≤ h * (k - 1) / m < h * k / m ≤ 2 * h * k / p ^ (1 / h)`
for every `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_le_rpow {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k))
    (hh : 1 ≤ B.addDim) :
    let h := B.addDim
    let p := k.minFac
    let x : ℝ := (p : ℝ) ^ (1 / (h : ℝ))
    let m : ℕ := Nat.ceil x - 1
    1 ≤ m ∧ ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) ≤ (h : ℝ) * ((k : ℝ) - 1) / (m : ℝ) ∧
      (h : ℝ) * ((k : ℝ) - 1) / (m : ℝ) < (h : ℝ) * (k : ℝ) / (m : ℝ) ∧
      (h : ℝ) * (k : ℝ) / (m : ℝ) ≤ 2 * (h : ℝ) * (k : ℝ) / x := by
  intro h p x m
  have hp_ge2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hx_gt1 : 1 < x := Real.one_lt_rpow hp_gt1 (one_div_pos.mpr hh_pos)
  have hceil_ge2 : 2 ≤ Nat.ceil x := by
    by_contra hlt
    have h1 : Nat.ceil x ≤ 1 := by omega
    have h2 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h3 : (Nat.ceil x : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hm_ge1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (Nat.ceil x : ℝ) - 1 := by
    simp [m, Nat.cast_sub (by omega : 1 ≤ Nat.ceil x)]
  have hm_lt_x : (m : ℝ) < x := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_lt_p : m ^ h < p := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrpow_lt : (m : ℝ) ^ (h : ℝ) < x ^ (h : ℝ) :=
      Real.rpow_lt_rpow hm_nonneg hm_lt_x hh_pos
    have hx_pow : x ^ (h : ℝ) = (p : ℝ) := by
      dsimp [x]
      rw [← Real.rpow_mul hp_pos.le, one_div_mul_cancel hh_pos.ne', Real.rpow_one]
    have hcast : ((m ^ h : ℕ) : ℝ) < (p : ℝ) := by
      simpa [Real.rpow_natCast] using hrpow_lt.trans_eq hx_pow
    exact Nat.cast_lt.mp hcast
  obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_mul_le hk B hm_ge1 hm_lt_p
  refine ⟨hm_ge1, u, fun b hb ↦ ?_⟩
  have hmul : (|((u : ZMod k) * b).valMinAbs| : ℝ) * (m : ℝ) ≤ (h : ℝ) * ((k : ℝ) - 1) := by
    exact_mod_cast hu b hb
  have hx_le_2m : x ≤ 2 * (m : ℝ) := by
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    linarith
  refine ⟨(le_div_iff₀ hm_pos_r).mpr hmul, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by nlinarith) hm_pos_r
  · have hmul_le : ((h : ℝ) * (k : ℝ)) * x ≤ (2 * (h : ℝ) * (k : ℝ)) * (m : ℝ) := by
      calc
        ((h : ℝ) * (k : ℝ)) * x ≤ ((h : ℝ) * (k : ℝ)) * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hx_le_2m (by positivity)
        _ = (2 * (h : ℝ) * (k : ℝ)) * (m : ℝ) := by ring
    exact (div_le_div_iff₀ hm_pos_r (by positivity)).mpr hmul_le

end CombinatorialRectification

section AnalyticRectification

private lemma two_mul_le_two_pow : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
      have ih := two_mul_le_two_pow (n + 1) (by omega)
      rw [pow_succ']
      omega

private lemma rect_of_pow_le_minFac {k : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : 0 < D)
    (B : Finset (ZMod k)) (hh : 1 ≤ B.addDim)
    (hpow : (2 * (B.addDim : ℝ) * D) ^ B.addDim ≤ (k.minFac : ℝ)) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / D := by
  set h := B.addDim
  set p := k.minFac
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (Nat.minFac_prime (by omega)).pos
  obtain ⟨_, u, hu⟩ := exists_units_smul_valMinAbs_le_rpow hk B hh
  refine ⟨u, fun b hb ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hu b hb
  have hle_2m : 2 * (h : ℝ) * D ≤ (p : ℝ) ^ (1 / (h : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) hpow (one_div_nonneg.mpr hh_pos.le)
    rwa [← Real.rpow_natCast (2 * (h : ℝ) * D) h, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hr
  have hdiv_le : 2 * (h : ℝ) * (k : ℝ) / (p : ℝ) ^ (1 / (h : ℝ)) ≤ (k : ℝ) / D := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) hD]
    calc
      (2 * (h : ℝ) * (k : ℝ)) * D = (k : ℝ) * (2 * (h : ℝ) * D) := by ring
      _ ≤ (k : ℝ) * (p : ℝ) ^ (1 / (h : ℝ)) := mul_le_mul_of_nonneg_left hle_2m hk_nonneg
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_lt_of_le h2 h3) hdiv_le)

private lemma rect_of_addDim_zero {k : ℕ} (hk : 2 ≤ k) {D : ℝ} (hD : 0 < D)
    (B : Finset (ZMod k)) (h0 : B.addDim = 0) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / D := by
  obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_eq_zero B h0
  refine ⟨u, fun b hb ↦ ?_⟩
  simp only [hu b hb, abs_zero, Int.cast_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact div_pos hk_pos hD

/-- **Explicit `(log p)^{1/2}` rectification bound**: for `C₀ ≥ 1`, `k ≥ 2`, and
`B : Finset (ZMod k)` with `B.addDim ≤ Real.sqrt (Real.log k.minFac / Real.log (6 * C₀))`,
there exists `u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| < k / (C₀ * #B)` for all
`b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_le_sqrt_log {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k))
    (hdim : (B.addDim : ℝ) ≤ Real.sqrt (Real.log (k.minFac : ℝ) / Real.log (6 * C₀))) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C₀ * (#B : ℝ)) := by
  by_cases h0 : B.addDim = 0
  · by_cases hB : B.Nonempty
    · have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
      exact rect_of_addDim_zero hk (by positivity) B h0
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      exact ⟨1, fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩
  · have hh : 1 ≤ B.addDim := Nat.one_le_iff_ne_zero.mpr h0
    have hB_ne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hh (Finset.addDim_le_card B))
    have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
    set h := B.addDim
    set p := k.minFac
    have hp_ge2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog6C_pos : 0 < Real.log (6 * C₀) := Real.log_pos (by linarith)
    have hsq : (h : ℝ) ^ 2 ≤ Real.log (p : ℝ) / Real.log (6 * C₀) := by
      have hr := pow_le_pow_left₀ (Nat.cast_nonneg h) hdim 2
      rwa [Real.sq_sqrt (div_nonneg hlogp_pos.le hlog6C_pos.le)] at hr
    have hlog_bound : (h : ℝ) ^ 2 * Real.log (6 * C₀) ≤ Real.log (p : ℝ) :=
      (le_div_iff₀ hlog6C_pos).mp hsq
    have h2h : 2 * (h : ℝ) ≤ (2 : ℝ) ^ h := by
      exact_mod_cast two_mul_le_two_pow h hh
    have hC_pow : C₀ ≤ C₀ ^ h := le_self_pow₀ hC₀ (by omega)
    have : NeZero k := ⟨by omega⟩
    have hB_pow : (#B : ℝ) ≤ (3 : ℝ) ^ h := by exact_mod_cast Finset.card_le_three_pow_addDim B
    have hbase : 2 * (h : ℝ) * (C₀ * (#B : ℝ)) ≤ (6 * C₀) ^ h := by
      calc
        2 * (h : ℝ) * (C₀ * (#B : ℝ))
          = (2 * (h : ℝ)) * C₀ * (#B : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ h * C₀ ^ h * (3 : ℝ) ^ h := by gcongr
        _ = (6 * C₀) ^ h := by
            rw [show (6 * C₀ : ℝ) = 2 * C₀ * 3 by ring, mul_pow, mul_pow]
    have hpow : (2 * (h : ℝ) * (C₀ * (#B : ℝ))) ^ h ≤ (p : ℝ) := by
      calc
        (2 * (h : ℝ) * (C₀ * (#B : ℝ))) ^ h
          ≤ ((6 * C₀) ^ h) ^ h := pow_le_pow_left₀ (by positivity) hbase h
        _ = (6 * C₀) ^ (h ^ 2) := by rw [← pow_mul, sq]
        _ = Real.exp ((h : ℝ) ^ 2 * Real.log (6 * C₀)) := by
            rw [← Real.rpow_natCast (6 * C₀) (h ^ 2), Real.rpow_def_of_pos (by linarith)]
            push_cast
            ring_nf
        _ ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr hlog_bound
        _ = (p : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < p))
    exact rect_of_pow_le_minFac hk (by positivity) B hh hpow

/-- **Analytic rectification in the `(log p)^{1/2}` regime (existential `C > 0` form)**: for
every `C > 0`, there exists `c₁ > 0` such that for every `k ≥ 2` and nonempty `B : Finset (ZMod k)`
with `B.addDim < c₁ * (Real.log k.minFac) ^ (1 / 2)`, there exists `u : (ZMod k)ˣ` satisfying
`|((u : ZMod k) * b).valMinAbs| < k / (C * #B)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log {C : ℝ} (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ B : Finset (ZMod k), B.Nonempty →
        (B.addDim : ℝ) < c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C * (#B : ℝ)) := by
  let C₀ : ℝ := max C 1
  have hC₀ : 1 ≤ C₀ := le_max_right C 1
  have hCC₀ : C ≤ C₀ := le_max_left C 1
  have hlog6C_pos : 0 < Real.log (6 * C₀) := Real.log_pos (by linarith)
  let c₁ : ℝ := 1 / Real.sqrt (Real.log (6 * C₀))
  refine ⟨c₁, one_div_pos.mpr (Real.sqrt_pos.mpr hlog6C_pos), fun {k} hk B hB hdim ↦ ?_⟩
  have hle : (B.addDim : ℝ) ≤ Real.sqrt (Real.log (k.minFac : ℝ) / Real.log (6 * C₀)) := by
    have hp_ge2 : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le
    have hlogp_nn : 0 ≤ Real.log (k.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.minFac))
    rw [Real.sqrt_div hlogp_nn, Real.sqrt_eq_rpow (Real.log (k.minFac : ℝ))]
    have hmul : c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) =
        (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) / Real.sqrt (Real.log (6 * C₀)) := by
      dsimp [c₁]
      ring
    linarith [hdim, hmul]
  obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_lt_div_of_addDim_le_sqrt_log hC₀ hk B hle
  refine ⟨u, fun b hb ↦ lt_of_lt_of_le (hu b hb) ?_⟩
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  exact div_le_div_of_nonneg_left hk_nonneg (by positivity)
    (mul_le_mul_of_nonneg_right hCC₀ hB_pos.le)

/-- **Explicit `(log p) / (2 * log M + log (2 * C₀))` rectification bound**: for `M ≥ 2`, `C₀ ≥ 1`,
`k ≥ 2`, and `B : Finset (ZMod k)` with `(#B : ℝ) ≤ M` and
`B.addDim ≤ Real.log k.minFac / (2 * Real.log M + Real.log (2 * C₀))`, there exists
`u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| < k / (C₀ * M)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div {M C₀ : ℝ}
    (hM : 2 ≤ M) (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k)) (hBM : (#B : ℝ) ≤ M)
    (hdim : (B.addDim : ℝ) ≤ Real.log (k.minFac : ℝ) / (2 * Real.log M + Real.log (2 * C₀))) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C₀ * M) := by
  by_cases h0 : B.addDim = 0
  · exact rect_of_addDim_zero hk (by positivity) B h0
  · have hh : 1 ≤ B.addDim := Nat.one_le_iff_ne_zero.mpr h0
    set h := B.addDim
    set p := k.minFac
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have hlog2C_pos : 0 < Real.log (2 * C₀) := Real.log_pos (by linarith)
    have hden_pos : 0 < 2 * Real.log M + Real.log (2 * C₀) := by positivity
    have hlog_bound : (h : ℝ) * (2 * Real.log M + Real.log (2 * C₀)) ≤ Real.log (p : ℝ) :=
      (le_div_iff₀ hden_pos).mp hdim
    have hhM : (h : ℝ) ≤ M := (Nat.cast_le.mpr (Finset.addDim_le_card B)).trans hBM
    have hbase : 2 * (h : ℝ) * (C₀ * M) ≤ 2 * C₀ * M ^ 2 := by
      calc
        2 * (h : ℝ) * (C₀ * M) = 2 * C₀ * ((h : ℝ) * M) := by ring
        _ ≤ 2 * C₀ * (M * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhM (by linarith)) (by linarith)
        _ = 2 * C₀ * M ^ 2 := by ring
    have hpow : (2 * (h : ℝ) * (C₀ * M)) ^ h ≤ (p : ℝ) := by
      calc
        (2 * (h : ℝ) * (C₀ * M)) ^ h
          ≤ (2 * C₀ * M ^ 2) ^ h := pow_le_pow_left₀ (by positivity) hbase h
        _ = Real.exp ((h : ℝ) * Real.log (2 * C₀ * M ^ 2)) := by
            rw [← Real.rpow_natCast (2 * C₀ * M ^ 2) h, Real.rpow_def_of_pos (by positivity)]
            ring_nf
        _ = Real.exp ((h : ℝ) * (2 * Real.log M + Real.log (2 * C₀))) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            ring_nf
        _ ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr hlog_bound
        _ = (p : ℝ) := Real.exp_log (Nat.cast_pos.mpr (Nat.minFac_prime (by omega)).pos)
    exact rect_of_pow_le_minFac hk (by positivity) B hh hpow

/-- **Explicit constant `(2 + log(2 * C₀) / log 2)⁻¹ * (log p / log M)` rectification bound**:
for `M ≥ 2`, `C₀ ≥ 1`, `k ≥ 2`, and `B : Finset (ZMod k)` with `(#B : ℝ) ≤ M` and
`B.addDim ≤ (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ * Real.log k.minFac / Real.log M`, there exists
`u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| < k / (C₀ * M)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_le_mul_log_div {M C₀ : ℝ}
    (hM : 2 ≤ M) (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k)) (hBM : (#B : ℝ) ≤ M)
    (hdim : (B.addDim : ℝ) ≤
      (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ * Real.log (k.minFac : ℝ) / Real.log M) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C₀ * M) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlogM_ge : Real.log 2 ≤ Real.log M := Real.log_le_log zero_lt_two hM
  have hlog2C_nonneg : 0 ≤ Real.log (2 * C₀) := Real.log_nonneg (by linarith)
  have hratio_nn : 0 ≤ Real.log (2 * C₀) / Real.log 2 := div_nonneg hlog2C_nonneg hlog2_pos.le
  have hc2_pos : 0 < 2 + Real.log (2 * C₀) / Real.log 2 := by positivity
  have hden_pos : 0 < 2 * Real.log M + Real.log (2 * C₀) := by positivity
  have hden_le : 2 * Real.log M + Real.log (2 * C₀) ≤
      (2 + Real.log (2 * C₀) / Real.log 2) * Real.log M := by
    have h1 : Real.log (2 * C₀) ≤ (Real.log (2 * C₀) / Real.log 2) * Real.log M := by
      calc
        Real.log (2 * C₀) = (Real.log (2 * C₀) / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (Real.log (2 * C₀) / Real.log 2) * Real.log M :=
            mul_le_mul_of_nonneg_left hlogM_ge hratio_nn
    linarith
  have hlogp_nonneg : 0 ≤ Real.log (k.minFac : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime (by omega)).two_le.trans' (by omega))
  have hdim' : (B.addDim : ℝ) ≤
      Real.log (k.minFac : ℝ) / (2 * Real.log M + Real.log (2 * C₀)) := by
    refine hdim.trans ?_
    rw [show (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ * Real.log (k.minFac : ℝ) / Real.log M =
      Real.log (k.minFac : ℝ) / ((2 + Real.log (2 * C₀) / Real.log 2) * Real.log M) by
      field_simp]
    exact div_le_div_of_nonneg_left hlogp_nonneg hden_pos hden_le
  exact exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div hM hC₀ hk B hBM hdim'

/-- **Analytic rectification in the `(log p) / log M` regime (existential `C > 0` form)**: for
every `C > 0`, there exists `c₁ > 0` such that for every `k ≥ 2`, `M ≥ 2`, and `B : Finset (ZMod k)`
with `#B ≤ M` and `(B.addDim : ℝ) < c₁ * Real.log k.minFac / Real.log M`, there exists
`u : (ZMod k)ˣ` satisfying `|((u : ZMod k) * b).valMinAbs| < k / (C * M)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_lt_log_div {C : ℝ} (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k M : ℕ}, 2 ≤ k → 2 ≤ M → ∀ B : Finset (ZMod k), B.Nonempty → #B ≤ M →
        (B.addDim : ℝ) < c₁ * Real.log (k.minFac : ℝ) / Real.log (M : ℝ) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C * (M : ℝ)) := by
  let C₀ : ℝ := max C 1
  have hC₀ : 1 ≤ C₀ := le_max_right C 1
  have hCC₀ : C ≤ C₀ := le_max_left C 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2C_nonneg : 0 ≤ Real.log (2 * C₀) := Real.log_nonneg (by linarith)
  let c₁ : ℝ := (2 + Real.log (2 * C₀) / Real.log 2)⁻¹
  refine ⟨c₁, inv_pos.mpr (by positivity), fun {k M} hk hM B _ hBM hdim ↦ ?_⟩
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hBM_r : (#B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hBM
  obtain ⟨u, hu⟩ :=
    exists_units_smul_valMinAbs_lt_div_of_addDim_le_mul_log_div hM_r hC₀ hk B hBM_r hdim.le
  refine ⟨u, fun b hb ↦ lt_of_lt_of_le (hu b hb) ?_⟩
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  exact div_le_div_of_nonneg_left hk_nonneg (by positivity)
    (mul_le_mul_of_nonneg_right hCC₀ hM_pos.le)

/-- **Combined explicit rectification threshold**: for `M ≥ 2`, `C₀ ≥ 1`, `k ≥ 2`, and
`B : Finset (ZMod k)` with `(#B : ℝ) ≤ M` and
`B.addDim ≤ c * max ((log p) ^ (1 / 2)) ((log p) / log M)` where
`c = min ((log (6 * C₀)) ^ (-(1 / 2))) ((2 + log (2 * C₀) / log 2)⁻¹)`, there exists
`u : (ZMod k)ˣ` such that `|((u : ZMod k) * b).valMinAbs| < k / (C₀ * #B)` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_le_max {M C₀ : ℝ} (hM : 2 ≤ M)
    (hC₀ : 1 ≤ C₀) {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k)) (hBM : (#B : ℝ) ≤ M)
    (hdim : (B.addDim : ℝ) ≤
      min ((Real.log (6 * C₀)) ^ (-(1 / 2 : ℝ))) ((2 + Real.log (2 * C₀) / Real.log 2)⁻¹) *
        max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)) (Real.log (k.minFac : ℝ) / Real.log M)) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C₀ * (#B : ℝ)) := by
  have hp_ge2 : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlogp_pos : 0 < Real.log (k.minFac : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k.minFac))
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog6C_pos : 0 < Real.log (6 * C₀) := Real.log_pos (by linarith)
  rcases le_total ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
      (Real.log (k.minFac : ℝ) / Real.log M) with hle | hle
  · rw [max_eq_right hle] at hdim
    have hdiv_nonneg : 0 ≤ Real.log (k.minFac : ℝ) / Real.log M :=
      div_nonneg hlogp_pos.le hlogM_pos.le
    have hbound : (B.addDim : ℝ) ≤
        (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ * Real.log (k.minFac : ℝ) / Real.log M := by
      calc
        (B.addDim : ℝ)
          ≤ min ((Real.log (6 * C₀)) ^ (-(1 / 2 : ℝ)))
              ((2 + Real.log (2 * C₀) / Real.log 2)⁻¹) *
              (Real.log (k.minFac : ℝ) / Real.log M) := hdim
        _ ≤ (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ *
              (Real.log (k.minFac : ℝ) / Real.log M) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdiv_nonneg
        _ = (2 + Real.log (2 * C₀) / Real.log 2)⁻¹ * Real.log (k.minFac : ℝ) / Real.log M := by
            ring
    by_cases hB : B.Nonempty
    · obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_lt_div_of_addDim_le_mul_log_div hM hC₀ hk B hBM
        hbound
      refine ⟨u, fun b hb ↦ lt_of_lt_of_le (hu b hb) ?_⟩
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg k)
        (mul_pos (by linarith) (Nat.cast_pos.mpr hB.card_pos))
        (mul_le_mul_of_nonneg_left hBM (by linarith))
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      exact ⟨1, fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩
  · rw [max_eq_left hle] at hdim
    have hsqrt_nonneg : 0 ≤ (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hlogp_pos.le _
    have hbound : (B.addDim : ℝ) ≤ Real.sqrt (Real.log (k.minFac : ℝ) / Real.log (6 * C₀)) := by
      have h1 : (B.addDim : ℝ) ≤
          (Real.log (6 * C₀)) ^ (-(1 / 2 : ℝ)) * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) :=
        hdim.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt_nonneg)
      have h2 : (Real.log (6 * C₀)) ^ (-(1 / 2 : ℝ)) * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) =
          Real.sqrt (Real.log (k.minFac : ℝ) / Real.log (6 * C₀)) := by
        rw [Real.rpow_neg hlog6C_pos.le, Real.sqrt_div hlogp_pos.le, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, div_eq_mul_inv]
        ring
      exact h1.trans_eq h2
    exact exists_units_smul_valMinAbs_lt_div_of_addDim_le_sqrt_log hC₀ hk B hbound

/-- **Combined analytic rectification lemma (existential `C > 0` form)**: for every `C > 0`,
there exists `c₁ > 0` such that for every `k ≥ 2`, `M ≥ 2`, and nonempty `B : Finset (ZMod k)`
with `#B ≤ M` and
`(B.addDim : ℝ) < c₁ * max ((Real.log k.minFac) ^ (1 / 2)) (Real.log k.minFac / Real.log M)`,
there exists `u : (ZMod k)ˣ` satisfying `|((u : ZMod k) * b).valMinAbs| < k / (C * #B)` for all
`b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max {C : ℝ} (hC : 0 < C) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k M : ℕ}, 2 ≤ k → 2 ≤ M → ∀ B : Finset (ZMod k), B.Nonempty → #B ≤ M →
        (B.addDim : ℝ) <
          c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
            (Real.log (k.minFac : ℝ) / Real.log (M : ℝ)) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (C * (#B : ℝ)) := by
  let C₀ : ℝ := max C 1
  have hC₀ : 1 ≤ C₀ := le_max_right C 1
  have hCC₀ : C ≤ C₀ := le_max_left C 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2C_nonneg : 0 ≤ Real.log (2 * C₀) := Real.log_nonneg (by linarith)
  have hlog6C_pos : 0 < Real.log (6 * C₀) := Real.log_pos (by linarith)
  let c₁ : ℝ :=
    min ((Real.log (6 * C₀)) ^ (-(1 / 2 : ℝ))) ((2 + Real.log (2 * C₀) / Real.log 2)⁻¹)
  have hc₁_pos : 0 < c₁ := lt_min (Real.rpow_pos_of_pos hlog6C_pos _) (inv_pos.mpr (by positivity))
  refine ⟨c₁, hc₁_pos, fun {k M} hk hM B hB hBM hdim ↦ ?_⟩
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hBM_r : (#B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hBM
  obtain ⟨u, hu⟩ := exists_units_smul_valMinAbs_lt_div_of_addDim_le_max hM_r hC₀ hk B hBM_r hdim.le
  refine ⟨u, fun b hb ↦ lt_of_lt_of_le (hu b hb) ?_⟩
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
    (mul_le_mul_of_nonneg_right hCC₀ hB_pos.le)

/-- **Direct interval-denominator regime without `#B ≤ M`**: for `k ≥ 2`, `M ≥ 2`, if
`(2 / 3) * (Real.log k.minFac / Real.log M) ≤ M ^ 2` and
`B.addDim ≤ Real.log k.minFac / (3 * Real.log M)`, then there exists `u : (ZMod k)ˣ` such that
`|((u : ZMod k) * b).valMinAbs| < k / M` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div_three {M : ℝ} (hM : 2 ≤ M)
    {k : ℕ} (hk : 2 ≤ k) (B : Finset (ZMod k))
    (hquad : (2 / 3 : ℝ) * (Real.log (k.minFac : ℝ) / Real.log M) ≤ M ^ 2)
    (hdim : (B.addDim : ℝ) ≤ Real.log (k.minFac : ℝ) / (3 * Real.log M)) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / M := by
  by_cases h0 : B.addDim = 0
  · exact rect_of_addDim_zero hk (by linarith) B h0
  · have hh : 1 ≤ B.addDim := Nat.one_le_iff_ne_zero.mpr h0
    set h := B.addDim
    set p := k.minFac
    have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
    have h2h_le : 2 * (h : ℝ) ≤ M ^ 2 := by
      have h1 : 2 * (h : ℝ) ≤ (2 / 3 : ℝ) * (Real.log (p : ℝ) / Real.log M) := by
        have hmul : (h : ℝ) * (3 * Real.log M) ≤ Real.log (p : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hdim
        rw [mul_div_assoc', le_div_iff₀ hlogM_pos]
        linarith
      exact h1.trans hquad
    have hbase : 2 * (h : ℝ) * M ≤ M ^ 3 := by
      calc
        2 * (h : ℝ) * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right h2h_le (by linarith)
        _ = M ^ 3 := by ring
    have h3h_le : (3 * (h : ℝ)) * Real.log M ≤ Real.log (p : ℝ) := by
      have hmul : (h : ℝ) * (3 * Real.log M) ≤ Real.log (p : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hdim
      linarith
    have hpow : (2 * (h : ℝ) * M) ^ h ≤ (p : ℝ) := by
      calc
        (2 * (h : ℝ) * M) ^ h
          ≤ (M ^ 3) ^ h := pow_le_pow_left₀ (by positivity) hbase h
        _ = M ^ (3 * h) := by rw [← pow_mul]
        _ = Real.exp ((3 * (h : ℝ)) * Real.log M) := by
            rw [← Real.rpow_natCast M (3 * h), Real.rpow_def_of_pos (by linarith)]
            push_cast
            ring_nf
        _ ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr h3h_le
        _ = (p : ℝ) := Real.exp_log (Nat.cast_pos.mpr (Nat.minFac_prime (by omega)).pos)
    exact rect_of_pow_le_minFac hk (by linarith) B hh hpow

/-- **Direct interval-denominator regime for `k.minFac ≥ 55` and `M ≥ (log k.minFac) ^ (1 / 2)`**:
without assuming `#B ≤ M`, if `55 ≤ k.minFac`, `(Real.log k.minFac) ^ (1 / 2) ≤ M`, and
`B.addDim ≤ Real.log k.minFac / (3 * Real.log M)`, then there exists `u : (ZMod k)ˣ` such that
`|((u : ZMod k) * b).valMinAbs| < k / M` for all `b ∈ B`. -/
theorem exists_units_smul_valMinAbs_lt_div_of_minFac_ge_and_sqrt_log_le {M : ℝ}
    {k : ℕ} (hk : 2 ≤ k) (hp55 : 55 ≤ k.minFac)
    (hM_sqrt : (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) ≤ M) (B : Finset (ZMod k))
    (hdim : (B.addDim : ℝ) ≤ Real.log (k.minFac : ℝ) / (3 * Real.log M)) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
      (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / M := by
  have hp_real : (55 : ℝ) ≤ (k.minFac : ℝ) := by exact_mod_cast hp55
  have hexp4 : Real.exp 4 < (55 : ℝ) := by
    have he := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_natCast_mul 4 1]
      norm_num
    have hp4 : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 4 < (55 : ℝ) := by norm_num
    linarith
  have hlogp_gt4 : 4 < Real.log (k.minFac : ℝ) := by
    have hlt : Real.exp 4 < (k.minFac : ℝ) := hexp4.trans_le hp_real
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hlt
  have hlogp_nn : 0 ≤ Real.log (k.minFac : ℝ) := by linarith
  have hsqrt_gt2 : 2 < (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hlt := Real.sqrt_lt_sqrt (by norm_num) hlogp_gt4
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using hlt
  have hM : 2 ≤ M := (hsqrt_gt2.trans_le hM_sqrt).le
  have hexp_two_thirds : Real.exp (2 / 3 : ℝ) < 2 := by
    have he := Real.exp_one_lt_d9
    have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_natCast_mul 3 (2 / 3 : ℝ), ← Real.exp_natCast_mul 2 1]
      norm_num
    have hp3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
      rw [h3]
      nlinarith [Real.exp_pos 1]
    by_contra hge
    have hpow3 : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3
    linarith
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_two_thirds
  have hlogM_gt : (2 / 3 : ℝ) < Real.log M :=
    hlog2_gt.trans (Real.log_lt_log zero_lt_two (hsqrt_gt2.trans_le hM_sqrt))
  have hM2 : Real.log (k.minFac : ℝ) ≤ M ^ 2 := by
    have hr := pow_le_pow_left₀ (Real.rpow_nonneg hlogp_nn _) hM_sqrt 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hlogp_nn] at hr
  have hquad : (2 / 3 : ℝ) * (Real.log (k.minFac : ℝ) / Real.log M) ≤ M ^ 2 := by
    have h1 : (2 / 3 : ℝ) * (Real.log (k.minFac : ℝ) / Real.log M) =
        Real.log (k.minFac : ℝ) * ((2 / 3 : ℝ) / Real.log M) := by ring
    have hdiv_le : (2 / 3 : ℝ) / Real.log M ≤ 1 :=
      (div_le_one (by linarith)).mpr hlogM_gt.le
    calc
      (2 / 3 : ℝ) * (Real.log (k.minFac : ℝ) / Real.log M)
        = Real.log (k.minFac : ℝ) * ((2 / 3 : ℝ) / Real.log M) := h1
      _ ≤ Real.log (k.minFac : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiv_le hlogp_nn
      _ = Real.log (k.minFac : ℝ) := mul_one _
      _ ≤ M ^ 2 := hM2
  exact exists_units_smul_valMinAbs_lt_div_of_addDim_le_log_div_three hM hk B hquad hdim

/-- **Wraparound-free integer lifting in `ZMod k`**: if `∑ i ∈ s, |(f i).valMinAbs| < k`, then
`∑ i ∈ s, f i = 0` in `ZMod k` if and only if `∑ i ∈ s, (f i).valMinAbs = 0` in `ℤ`. -/
theorem sum_eq_zero_iff_sum_valMinAbs_eq_zero {ι : Type*} {k : ℕ}
    (s : Finset ι) (f : ι → ZMod k)
    (hlt : ∑ i ∈ s, |(f i).valMinAbs| < (k : ℤ)) :
    ∑ i ∈ s, f i = 0 ↔ ∑ i ∈ s, (f i).valMinAbs = 0 := by
  have hcoe : ((∑ i ∈ s, (f i).valMinAbs : ℤ) : ZMod k) = ∑ i ∈ s, f i := by
    simp only [Int.cast_sum, coe_valMinAbs]
  rw [← hcoe, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hdvd
    have habs : |∑ i ∈ s, (f i).valMinAbs| < (k : ℤ) :=
      lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ s) hlt
    exact Int.eq_zero_of_abs_lt_dvd hdvd habs
  · intro hsum
    rw [hsum]
    exact dvd_zero _

end AnalyticRectification

end ZMod
