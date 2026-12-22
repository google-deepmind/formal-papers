module

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import PaperLib.NumberTheory.AsymptoticBasis.Radix

/-!
# Growth Bounds and Sumset Completeness of g-Adic Partition Bases

This module establishes the counting formulas, asymptotic growth bounds, and `h`-fold sumset
completeness theorems of Lee (1993) for `g`-adic digit-support sets `Nat.gadicSet g W` associated
with subsets and finite partitions of `ℕ`, together with thinness of balanced and periodic `g`-adic
partition bases and the finite-part non-minimality counterexample.

## Main declarations

- `Nat.posNatCount_gadicSet_pow_sub_one`: exact power-threshold counting identity
  `(gadicSet g W).posNatCount (g ^ m - 1) = g ^ (W ∩ Set.Iio m).ncard - 1` for `g ≥ 2`.
- `Nat.le_one_of_isBigO_posRealCount_sub`, `Nat.exists_posRealCount_gadicSet_bounds_of_isBigO`:
  density upper bound `θ ≤ 1` and two-sided power-law growth `c₁ x ^ θ ≤ A_g(W)(x) ≤ c₂ x ^ θ`
  whenever `W(x) = θ x + O(1)` with `θ > 0`.
- `Nat.nsmul_iUnion_gadicSet_eq_Ici`, `Nat.isAsymptoticAddBasisOfOrder_iUnion_gadicSet`: exact
  `h`-fold sumset formula `h • (⋃ i, gadicSet g (W i)) = Set.Ici h` and the asymptotic additive
  basis property of order `h` whenever `⋃ i, W i = Set.univ` (`g ≥ 2`, `h ≥ 1`).
- `Nat.exists_posRealCount_iUnion_gadicSet_bounds_of_isBigO`,
  `Nat.isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO`,
  `Nat.isBigO_posNatCount_mod_sub`, `Nat.isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod`:
  two-sided `x ^ (1 / h)` growth and thinness for balanced pairwise disjoint `g`-adic partition
  bases, specialized in particular to the periodic residue-class partition modulo `h`.
- `Nat.gadicSet_two_singleton_zero`, `Nat.gadicSet_two_Ici_one`,
  `Nat.essentialSumset_two_gadicSet_two_union`,
  `Nat.not_isMinimalAsymptoticAddBasisOfOrder_gadicSet_two_union`,
  `Nat.exists_not_isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet`: explicit evaluation of the
  dyadic partition `ℕ = {0} ⊔ [1, ∞)`, its finite essential sumset `{3, 4, 6}` at `2`, and
  non-minimality of the resulting order-`2` asymptotic basis.

## References

* Min Tang, *Minimal asymptotic \(g\)-adic bases from arbitrary partitions*, arXiv:2610.23152
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open scoped Pointwise Asymptotics Topology

/-! ### 1. Exact Power-Threshold Counting -/

/-- Exact count of positive integers in `Nat.gadicSet g W` up to `g ^ m - 1` (`g ≥ 2`). -/
theorem posNatCount_gadicSet_pow_sub_one {g : ℕ} (hg : 2 ≤ g) (W : Set ℕ) (m : ℕ) :
    (gadicSet g W).posNatCount (g ^ m - 1) = g ^ (W ∩ Set.Iio m).ncard - 1 := by
  have hpow : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
  rw [Set.posNatCount_eq_ncard_Iio_of_zero_notMem (zero_notMem_gadicSet g W) hpow]
  let S : Set ℕ := {n : ℕ | n < g ^ m ∧ ∀ r < m, r ∉ W → radixDigit g r n = 0}
  have hS_fin : S.Finite := (Set.finite_Iio (g ^ m)).subset fun _ hn ↦ hn.1
  have h0S : 0 ∈ S := ⟨by omega, fun r _ _ ↦ radixDigit_zero g r⟩
  have hset : gadicSet g W ∩ Set.Iio (g ^ m) = S \ {0} := by
    ext n
    simp only [S, Set.mem_inter_iff, Set.mem_Iio, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred, mem_gadicSet_iff hg]
    constructor
    · rintro ⟨⟨hn0, hsupp⟩, hnm⟩
      refine ⟨⟨hnm, fun r _ hrW ↦ ?_⟩, by omega⟩
      by_contra hne
      exact hrW (hsupp r hne)
    · rintro ⟨⟨hnm, hzero⟩, hne0⟩
      refine ⟨⟨by omega, fun r hr_ne ↦ ?_⟩, hnm⟩
      have hrm : r < m := by
        by_contra hge
        have hle : g ^ m ≤ g ^ r := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
        exact hr_ne (radixDigit_of_lt_pow (lt_of_lt_of_le hnm hle))
      by_contra hrW
      exact hr_ne (hzero r hrm hrW)
  have hunion : S \ {0} ∪ {0} = S := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr h0S)
  have hdisj : Disjoint (S \ {0}) {0} := Set.disjoint_sdiff_left
  have hadd : (S \ {0}).ncard + 1 = S.ncard := by
    have hu := Set.ncard_union_eq hdisj (hS_fin.subset Set.sdiff_subset) (Set.finite_singleton 0)
    rw [hunion, Set.ncard_singleton] at hu
    omega
  rw [hset, ← ncard_lt_pow_radixDigit_eq_zero_off hg W]
  change (S \ {0}).ncard = S.ncard - 1
  omega

/-! ### 2. Asymptotic Growth of `g`-Adic Digit-Support Sets -/

/-- If `W.posRealCount x = θ * x + O(1)` as `x → ∞`, then the linear density `θ` satisfies
`θ ≤ 1`. -/
theorem le_one_of_isBigO_posRealCount_sub {W : Set ℕ} {θ : ℝ}
    (hW : (fun x : ℝ ↦ (W.posRealCount x : ℝ) - θ * x) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    θ ≤ 1 := by
  have hnat := (Set.isBigO_posRealCount_sub_iff_posNatCount_sub W θ).mp hW
  rw [Asymptotics.isBigO_iff] at hnat
  obtain ⟨c, hc⟩ := hnat
  simp only [norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop] at hc
  obtain ⟨M, hM⟩ := hc
  by_contra! hθ
  have hpos : 0 < θ - 1 := by linarith
  let B : ℝ := max c 0
  let m : ℕ := max M (⌊B / (θ - 1)⌋₊ + 1)
  have habs : |(W.posNatCount m : ℝ) - θ * (m : ℝ)| ≤ c := hM m (le_max_left _ _)
  have hle_B : θ * (m : ℝ) - (W.posNatCount m : ℝ) ≤ B := by
    have h1 : θ * (m : ℝ) - (W.posNatCount m : ℝ) ≤ c := by linarith [(abs_le.mp habs).1]
    exact h1.trans (le_max_left c 0)
  have hcount_le : (W.posNatCount m : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast W.posNatCount_le_self m
  have hmul_le : (θ - 1) * (m : ℝ) ≤ B := by nlinarith
  have hm_gt : B / (θ - 1) < (m : ℝ) := by
    have hfl : B / (θ - 1) < ((⌊B / (θ - 1)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (B / (θ - 1))
    exact hfl.trans_le (by exact_mod_cast le_max_right M _)
  have hmul_gt : B < (θ - 1) * (m : ℝ) := by
    have h := mul_lt_mul_of_pos_left hm_gt hpos
    rwa [mul_div_cancel₀ B hpos.ne'] at h
  linarith

private lemma posNatCount_pred_le_ncard_Iio (W : Set ℕ) (k : ℕ) :
    W.posNatCount (k - 1) ≤ (W ∩ Set.Iio k).ncard ∧
      (W ∩ Set.Iio k).ncard ≤ W.posNatCount (k - 1) + 1 := by
  rw [Set.posNatCount_def]
  have hfin : (W ∩ Set.Iio k).Finite := (Set.finite_Iio k).subset Set.inter_subset_right
  constructor
  · refine Set.ncard_le_ncard ?_ hfin
    rintro a ⟨haW, ha_mem⟩
    rw [Set.mem_Icc] at ha_mem
    exact ⟨haW, Set.mem_Iio.mpr (by omega)⟩
  · have hsub : W ∩ Set.Iio k ⊆ (W ∩ Set.Icc 1 (k - 1)) ∪ {0} := by
      rintro a ⟨haW, hak⟩
      rw [Set.mem_Iio] at hak
      rcases eq_or_ne a 0 with rfl | hne
      · exact Or.inr (Set.mem_singleton 0)
      · exact Or.inl ⟨haW, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hfin_u : ((W ∩ Set.Icc 1 (k - 1)) ∪ {0}).Finite :=
      ((Set.finite_Icc 1 (k - 1)).subset Set.inter_subset_right).union (Set.finite_singleton 0)
    calc
      (W ∩ Set.Iio k).ncard ≤ ((W ∩ Set.Icc 1 (k - 1)) ∪ {0}).ncard :=
        Set.ncard_le_ncard hsub hfin_u
      _ ≤ (W ∩ Set.Icc 1 (k - 1)).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
      _ = (W ∩ Set.Icc 1 (k - 1)).ncard + 1 := by rw [Set.ncard_singleton]

/-- Two-sided asymptotic growth `c₁ x ^ θ ≤ (gadicSet g W).posRealCount x ≤ c₂ x ^ θ` when
`g ≥ 2`, `θ > 0`, and `W.posRealCount x = θ * x + O(1)` as `x → ∞`. -/
theorem exists_posRealCount_gadicSet_bounds_of_isBigO {g : ℕ} (hg : 2 ≤ g) {W : Set ℕ} {θ : ℝ}
    (hθ : 0 < θ)
    (hW : (fun x : ℝ ↦ (W.posRealCount x : ℝ) - θ * x) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c₁ * x ^ θ ≤ ((gadicSet g W).posRealCount x : ℝ) ∧
        ((gadicSet g W).posRealCount x : ℝ) ≤ c₂ * x ^ θ := by
  have hnat := (Set.isBigO_posRealCount_sub_iff_posNatCount_sub W θ).mp hW
  rw [Asymptotics.isBigO_iff] at hnat
  obtain ⟨C₀, hC₀⟩ := hnat
  simp only [norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop] at hC₀
  obtain ⟨M₀, hM₀⟩ := hC₀
  let B : ℝ := max C₀ 0 + |θ| + 1
  have hncard_bounds : ∀ k : ℕ, M₀ + 1 ≤ k →
      θ * (k : ℝ) - B ≤ ((W ∩ Set.Iio k).ncard : ℝ) ∧
        ((W ∩ Set.Iio k).ncard : ℝ) ≤ θ * (k : ℝ) + B := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hstep : |(W.posNatCount (k - 1) : ℝ) - θ * ((k - 1 : ℕ) : ℝ)| ≤ max C₀ 0 :=
      (hM₀ (k - 1) (by omega)).trans (le_max_left C₀ 0)
    obtain ⟨hlo_abs, hhi_abs⟩ := abs_le.mp hstep
    obtain ⟨hlo_nc, hhi_nc⟩ := posNatCount_pred_le_ncard_Iio W k
    have hlo_ncR : (W.posNatCount (k - 1) : ℝ) ≤ ((W ∩ Set.Iio k).ncard : ℝ) := by
      exact_mod_cast hlo_nc
    have hhi_ncR : ((W ∩ Set.Iio k).ncard : ℝ) ≤ (W.posNatCount (k - 1) : ℝ) + 1 := by
      exact_mod_cast hhi_nc
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hk_cast] at hlo_abs hhi_abs
    have habs_theta1 : -|θ| ≤ θ := neg_abs_le θ
    have habs_theta2 : θ ≤ |θ| := le_abs_self θ
    exact ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
  let m₀ : ℕ := max (M₀ + 1) ⌈(B + 1) / θ⌉₊
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg_one : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  let c₁ : ℝ := (1 / 2 : ℝ) * (g : ℝ) ^ (-B - θ)
  let c₂ : ℝ := (g : ℝ) ^ (θ + B)
  have hc₁ : 0 < c₁ := mul_pos (by positivity) (Real.rpow_pos_of_pos hg_pos _)
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos hg_pos _
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨((g ^ m₀ : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hg1 : 1 < g := by omega
  have hpow_m0 : 1 ≤ g ^ m₀ := Nat.one_le_pow m₀ g (by omega)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hfloor_ge : g ^ m₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfloor_ne : ⌊x⌋₊ ≠ 0 := by omega
  let m : ℕ := Nat.log g ⌊x⌋₊
  have hm_ge : m₀ ≤ m := by
    rw [← Nat.log_pow hg1 m₀]
    exact Nat.log_mono_right hfloor_ge
  have hpow_le : g ^ m ≤ ⌊x⌋₊ := Nat.pow_log_le_self g hfloor_ne
  have hlt_pow : ⌊x⌋₊ < g ^ (m + 1) := Nat.lt_pow_succ_log_self hg1 ⌊x⌋₊
  have hx_ge_pow : (g : ℝ) ^ m ≤ x := by
    calc
      (g : ℝ) ^ m = ((g ^ m : ℕ) : ℝ) := by norm_cast
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpow_le
      _ ≤ x := Nat.floor_le hx0
  have hx_lt_pow : x < (g : ℝ) ^ (m + 1) := by
    calc
      x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((g ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
      _ = (g : ℝ) ^ (m + 1) := by norm_cast
  have hm_M0 : M₀ + 1 ≤ m := (le_max_left _ _).trans hm_ge
  obtain ⟨hk_lo, _⟩ := hncard_bounds m hm_M0
  obtain ⟨_, hk'_hi⟩ := hncard_bounds (m + 1) (by omega)
  let k : ℕ := (W ∩ Set.Iio m).ncard
  let k' : ℕ := (W ∩ Set.Iio (m + 1)).ncard
  have hk_one : 1 ≤ k := by
    have hm_ceil : ⌈(B + 1) / θ⌉₊ ≤ m := (le_max_right _ _).trans hm_ge
    have hm_div : (B + 1) / θ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
    have hmul : B + 1 ≤ θ * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hm_div hθ.le
      rwa [mul_div_cancel₀ _ hθ.ne'] at h
    have hk_oneR : (1 : ℝ) ≤ (k : ℝ) := by dsimp [k]; linarith
    exact_mod_cast hk_oneR
  rw [Set.posRealCount_eq_posNatCount_floor hx0]
  constructor
  · have hcount_ge : g ^ k - 1 ≤ (gadicSet g W).posNatCount ⌊x⌋₊ := by
      rw [← posNatCount_gadicSet_pow_sub_one hg W m]
      exact Set.posNatCount_mono (by omega)
    have hgk_two : 2 ≤ g ^ k := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_one
        _ ≤ g ^ k := Nat.pow_le_pow_left hg k
    have hgk_half : (1 / 2 : ℝ) * (g : ℝ) ^ (k : ℝ) ≤ ((g ^ k - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ g ^ k)]
      have hgk_twoR : (2 : ℝ) ≤ (g : ℝ) ^ k := by exact_mod_cast hgk_two
      push_cast
      linarith
    have hrpow_x : x ^ θ ≤ (g : ℝ) ^ (θ * (m : ℝ) + θ) := by
      calc
        x ^ θ ≤ ((g : ℝ) ^ (m + 1)) ^ θ := Real.rpow_le_rpow hx0 hx_lt_pow.le hθ.le
        _ = ((g : ℝ) ^ ((m + 1 : ℕ) : ℝ)) ^ θ := by rw [Real.rpow_natCast]
        _ = (g : ℝ) ^ (((m + 1 : ℕ) : ℝ) * θ) := (Real.rpow_mul hg_pos.le _ _).symm
        _ = (g : ℝ) ^ (θ * (m : ℝ) + θ) := by push_cast; ring_nf
    calc
      c₁ * x ^ θ
          ≤ (1 / 2 : ℝ) * (g : ℝ) ^ (-B - θ) * (g : ℝ) ^ (θ * (m : ℝ) + θ) :=
            mul_le_mul_of_nonneg_left hrpow_x hc₁.le
      _ = (1 / 2 : ℝ) * ((g : ℝ) ^ (-B - θ) * (g : ℝ) ^ (θ * (m : ℝ) + θ)) := by ring
      _ = (1 / 2 : ℝ) * (g : ℝ) ^ (θ * (m : ℝ) - B) := by
            rw [← Real.rpow_add hg_pos]
            ring_nf
      _ ≤ (1 / 2 : ℝ) * (g : ℝ) ^ (k : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hg_one hk_lo) (by positivity)
      _ ≤ ((g ^ k - 1 : ℕ) : ℝ) := hgk_half
      _ ≤ ((gadicSet g W).posNatCount ⌊x⌋₊ : ℝ) := by exact_mod_cast hcount_ge
  · have hcount_le : (gadicSet g W).posNatCount ⌊x⌋₊ ≤ g ^ k' := by
      calc
        (gadicSet g W).posNatCount ⌊x⌋₊
            ≤ (gadicSet g W).posNatCount (g ^ (m + 1) - 1) := Set.posNatCount_mono (by omega)
        _ = g ^ k' - 1 := posNatCount_gadicSet_pow_sub_one hg W (m + 1)
        _ ≤ g ^ k' := Nat.sub_le _ _
    have hrpow_gm : ((g : ℝ) ^ m) ^ θ ≤ x ^ θ :=
      Real.rpow_le_rpow (pow_nonneg hg_pos.le m) hx_ge_pow hθ.le
    calc
      ((gadicSet g W).posNatCount ⌊x⌋₊ : ℝ)
          ≤ ((g ^ k' : ℕ) : ℝ) := by exact_mod_cast hcount_le
      _ = (g : ℝ) ^ (k' : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (g : ℝ) ^ (θ * ((m + 1 : ℕ) : ℝ) + B) :=
            Real.rpow_le_rpow_of_exponent_le hg_one hk'_hi
      _ = (g : ℝ) ^ ((θ + B) + (m : ℝ) * θ) := by push_cast; ring_nf
      _ = c₂ * (g : ℝ) ^ ((m : ℝ) * θ) := Real.rpow_add hg_pos (θ + B) ((m : ℝ) * θ)
      _ = c₂ * ((g : ℝ) ^ m) ^ θ := by rw [Real.rpow_mul hg_pos.le, Real.rpow_natCast]
      _ ≤ c₂ * x ^ θ := mul_le_mul_of_nonneg_left hrpow_gm hc₂.le

/-! ### 3. Exact `h`-Fold Sumset and Basis Completeness -/

private lemma mul_pow_mem_iUnion_gadicSet {g : ℕ} {ι : Type*} {W : ι → Set ℕ}
    (hcov : ⋃ i, W i = Set.univ) {c : ℕ} (hc1 : 1 ≤ c) (hcg : c ≤ g - 1) (r : ℕ) :
    c * g ^ r ∈ ⋃ i, gadicSet g (W i) := by
  have hr_univ : r ∈ ⋃ i, W i := hcov.symm ▸ Set.mem_univ r
  obtain ⟨i, hri⟩ := Set.mem_iUnion.mp hr_univ
  exact Set.mem_iUnion.mpr ⟨i, mul_pow_mem_gadicSet hc1 hcg hri⟩

private lemma sum_radixDigit_filter_mem_gadicSet {g n : ℕ} (hg : 2 ≤ g) {W : Set ℕ}
    {F : Finset ℕ} (hF_ne : F.Nonempty)
    (hF_digit : ∀ r ∈ F, radixDigit g r n ≠ 0 ∧ r ∈ W) :
    ∑ r ∈ F, radixDigit g r n * g ^ r ∈ gadicSet g W := by
  rw [mem_gadicSet_iff hg]
  have ha_lt : ∀ r ∈ F, radixDigit g r n < g := fun r _ ↦ radixDigit_lt (by omega) r n
  refine ⟨?_, ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hF_ne
    have hpos_d : 0 < radixDigit g r₀ n := Nat.pos_of_ne_zero (hF_digit r₀ hr₀).1
    have hterm : 0 < radixDigit g r₀ n * g ^ r₀ := Nat.mul_pos hpos_d (Nat.pow_pos (by omega))
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun r ↦ radixDigit g r n * g ^ r)
        (fun _ _ ↦ Nat.zero_le _) hr₀)
  · intro r hr_ne
    rw [radixDigit_sum_finset hg F ha_lt r] at hr_ne
    by_cases hrF : r ∈ F
    · exact (hF_digit r hrF).2
    · simp [hrF] at hr_ne

private lemma exists_add_mem_iUnion_gadicSet_of_two_le {g : ℕ} (hg : 2 ≤ g) {ι : Type*}
    {W : ι → Set ℕ} (hcov : ⋃ i, W i = Set.univ) {y : ℕ}
    (hyA : y ∈ ⋃ i, gadicSet g (W i)) (hy2 : 2 ≤ y) :
    ∃ y₁ ∈ ⋃ i, gadicSet g (W i), ∃ y₂ ∈ ⋃ i, gadicSet g (W i), y = y₁ + y₂ := by
  classical
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyA
  obtain ⟨_, hsupp⟩ := (mem_gadicSet_iff hg).mp hyi
  have hy_pow : y < g ^ y := Nat.lt_pow_self (by omega)
  let F : Finset ℕ := (Finset.range y).filter fun r ↦ radixDigit g r y ≠ 0
  have hy_sum : y = ∑ r ∈ F, radixDigit g r y * g ^ r := by
    conv_lhs => rw [eq_sum_radixDigit_of_lt_pow (by omega) hy_pow]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotF ↦ ?_
    have hz : radixDigit g r y = 0 := by
      by_contra hne
      exact hnotF (Finset.mem_filter.mpr ⟨hr, hne⟩)
    rw [hz, zero_mul]
  have hF_ne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hy_sum
    omega
  by_cases hcard : 2 ≤ F.card
  · obtain ⟨f₀, hf₀⟩ := hF_ne
    have herase_ne : (F.erase f₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hf₀]
      omega
    have hf₀_ne : radixDigit g f₀ y ≠ 0 := (Finset.mem_filter.mp hf₀).2
    let y₁ : ℕ := radixDigit g f₀ y * g ^ f₀
    let y₂ : ℕ := ∑ r ∈ F.erase f₀, radixDigit g r y * g ^ r
    have hy₁ : y₁ ∈ ⋃ j, gadicSet g (W j) :=
      mul_pow_mem_iUnion_gadicSet hcov (Nat.pos_of_ne_zero hf₀_ne)
        (radixDigit_le_pred (by omega) f₀ y) f₀
    have hy₂_i : y₂ ∈ gadicSet g (W i) := by
      refine sum_radixDigit_filter_mem_gadicSet hg herase_ne fun r hr ↦ ?_
      have hrF : r ∈ F := Finset.mem_of_mem_erase hr
      have hr_ne : radixDigit g r y ≠ 0 := (Finset.mem_filter.mp hrF).2
      exact ⟨hr_ne, hsupp r hr_ne⟩
    refine ⟨y₁, hy₁, y₂, Set.mem_iUnion.mpr ⟨i, hy₂_i⟩, ?_⟩
    rw [hy_sum, ← Finset.add_sum_erase F (fun r ↦ radixDigit g r y * g ^ r) hf₀]
  · have hcard1 : F.card = 1 := by
      have hpos : 0 < F.card := Finset.card_pos.mpr hF_ne
      omega
    obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hf₀_mem : f₀ ∈ F := hf₀_eq ▸ Finset.mem_singleton_self f₀
    have hy_mono : y = radixDigit g f₀ y * g ^ f₀ := by
      conv_lhs => rw [hy_sum]
      rw [hf₀_eq, Finset.sum_singleton]
    have hd_pos : 1 ≤ radixDigit g f₀ y :=
      Nat.pos_of_ne_zero (Finset.mem_filter.mp hf₀_mem).2
    have hd_le : radixDigit g f₀ y ≤ g - 1 := radixDigit_le_pred (by omega) f₀ y
    by_cases hd2 : 2 ≤ radixDigit g f₀ y
    · refine ⟨1 * g ^ f₀, mul_pow_mem_iUnion_gadicSet hcov le_rfl (by omega) f₀,
        (radixDigit g f₀ y - 1) * g ^ f₀,
        mul_pow_mem_iUnion_gadicSet hcov (by omega) (by omega) f₀, ?_⟩
      conv_lhs => rw [hy_mono]
      rw [← add_mul, Nat.add_sub_of_le (by omega : 1 ≤ radixDigit g f₀ y)]
    · have hd1 : radixDigit g f₀ y = 1 := by omega
      have hf₀_pos : 1 ≤ f₀ := by
        by_contra hf₀0
        have hf0 : f₀ = 0 := by omega
        have hy1 : y = 1 := by
          calc
            y = radixDigit g f₀ y * g ^ f₀ := hy_mono
            _ = 1 * g ^ 0 := by rw [hd1, hf0]
            _ = 1 := by simp
        omega
      refine ⟨1 * g ^ (f₀ - 1), mul_pow_mem_iUnion_gadicSet hcov le_rfl (by omega) (f₀ - 1),
        (g - 1) * g ^ (f₀ - 1), mul_pow_mem_iUnion_gadicSet hcov (by omega) le_rfl (f₀ - 1), ?_⟩
      calc
        y = 1 * g ^ f₀ := by
              conv_lhs => rw [hy_mono]
              rw [hd1]
        _ = g * g ^ (f₀ - 1) := by
              conv_lhs => rw [one_mul, ← Nat.sub_add_cancel hf₀_pos, Nat.pow_succ, mul_comm]
        _ = (1 + (g - 1)) * g ^ (f₀ - 1) := by rw [Nat.add_sub_of_le (by omega : 1 ≤ g)]
        _ = 1 * g ^ (f₀ - 1) + (g - 1) * g ^ (f₀ - 1) := add_mul 1 (g - 1) (g ^ (f₀ - 1))

private lemma mem_nsmul_iUnion_gadicSet_of_le {g : ℕ} (hg : 2 ≤ g) {ι : Type*}
    {W : ι → Set ℕ} (hcov : ⋃ i, W i = Set.univ) {m h n : ℕ}
    (hmh : m ≤ h) (hn : h ≤ n) (hmem : n ∈ m • (⋃ i, gadicSet g (W i))) :
    n ∈ h • (⋃ i, gadicSet g (W i)) := by
  classical
  let A : Set ℕ := ⋃ i, gadicSet g (W i)
  have hstep : ∀ k m, h - m = k → m ≤ h → n ∈ m • A → n ∈ h • A := by
    intro k
    induction k with
    | zero =>
      intro m hkm hmh' hmem'
      have hmh_eq : m = h := by omega
      rwa [hmh_eq] at hmem'
    | succ k ih =>
      intro m hkm hmh' hmem'
      have hlt : m < h := by omega
      obtain ⟨x, hxA, hxsum⟩ := (Set.mem_nsmul_iff_exists_fin_sum A m n).mp hmem'
      have hex2 : ∃ p₀ : Fin m, 2 ≤ x p₀ := by
        by_contra! hall
        have hle_m : ∑ p : Fin m, x p ≤ m := by
          calc
            ∑ p : Fin m, x p ≤ ∑ _ : Fin m, 1 :=
              Finset.sum_le_sum fun p _ ↦ Nat.le_of_lt_succ (hall p)
            _ = m := by simp
        omega
      obtain ⟨p₀, hp₀⟩ := hex2
      obtain ⟨y₁, hy₁, y₂, hy₂, hsplit⟩ :=
        exists_add_mem_iUnion_gadicSet_of_two_le hg hcov (hxA p₀) hp₀
      let u : Fin m → ℕ := Function.update x p₀ y₁
      have huA : ∀ p, u p ∈ A := by
        intro p
        dsimp [u]
        by_cases hpp : p = p₀
        · rw [hpp, Function.update_self]
          exact hy₁
        · rw [Function.update_of_ne hpp]
          exact hxA p
      have husum : (∑ p : Fin m, u p) + y₂ = n := by
        have hsum_u := Finset.add_sum_erase Finset.univ u (Finset.mem_univ p₀)
        have herase_eq : ∑ i ∈ Finset.univ.erase p₀, u i = ∑ i ∈ Finset.univ.erase p₀, x i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have hsum_x := Finset.add_sum_erase Finset.univ x (Finset.mem_univ p₀)
        have hu_p0 : u p₀ = y₁ := Function.update_self p₀ y₁ x
        linarith
      have hmem_succ : n ∈ (m + 1) • A := by
        rw [succ_nsmul, Set.mem_add]
        exact ⟨∑ p : Fin m, u p,
          (Set.mem_nsmul_iff_exists_fin_sum A m _).mpr ⟨u, huA, rfl⟩, y₂, hy₂, husum⟩
      exact ih (m + 1) (by omega) (by omega) hmem_succ
  exact hstep (h - m) m rfl hmh hmem

/-- For `g ≥ 2`, `h ≥ 1`, and any cover `⋃ i : Fin h, W i = Set.univ`, the `h`-fold sumset of
`⋃ i, gadicSet g (W i)` equals `Set.Ici h = {n : ℕ | h ≤ n}`. -/
theorem nsmul_iUnion_gadicSet_eq_Ici {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) {W : Fin h → Set ℕ}
    (hcov : ⋃ i, W i = Set.univ) :
    h • (⋃ i, gadicSet g (W i)) = Set.Ici h := by
  classical
  let A : Set ℕ := ⋃ i, gadicSet g (W i)
  conv_rhs => rw [← Nat.sub_add_cancel hh]
  ext n
  rw [Set.mem_Ici, Nat.sub_add_cancel hh]
  constructor
  · intro hn
    obtain ⟨x, hxA, rfl⟩ := (Set.mem_nsmul_iff_exists_fin_sum A h n).mp hn
    calc
      h = ∑ _ : Fin h, 1 := by simp
      _ ≤ ∑ p : Fin h, x p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hxA p)
        exact pos_of_mem_gadicSet hxi
  · intro hn
    have hn_pow : n < g ^ n := Nat.lt_pow_self (by omega)
    let idx : ℕ → Fin h := fun r ↦
      (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)).choose
    have hidx : ∀ r, r ∈ W (idx r) := fun r ↦
      (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ r)).choose_spec
    let F : Finset ℕ := (Finset.range n).filter fun r ↦ radixDigit g r n ≠ 0
    have hn_sum : n = ∑ r ∈ F, radixDigit g r n * g ^ r := by
      conv_lhs => rw [eq_sum_radixDigit_of_lt_pow (by omega) hn_pow]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotF ↦ ?_
      have hz : radixDigit g r n = 0 := by
        by_contra hne
        exact hnotF (Finset.mem_filter.mpr ⟨hr, hne⟩)
      rw [hz, zero_mul]
    let part : Fin h → Finset ℕ := fun i ↦ F.filter fun r ↦ idx r = i
    let Ipos : Finset (Fin h) := Finset.univ.filter fun i ↦ (part i).Nonempty
    have hIpos_le : Ipos.card ≤ h := by
      calc
        Ipos.card ≤ (Finset.univ : Finset (Fin h)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = h := Fintype.card_fin h
    let z : Fin h → ℕ := fun i ↦ ∑ r ∈ part i, radixDigit g r n * g ^ r
    have hz_mem : ∀ i ∈ Ipos, z i ∈ A := by
      intro i hi
      have hne : (part i).Nonempty := (Finset.mem_filter.mp hi).2
      have hmem_i : z i ∈ gadicSet g (W i) := by
        refine sum_radixDigit_filter_mem_gadicSet hg hne fun r hr ↦ ?_
        have hrF : r ∈ F := (Finset.mem_filter.mp hr).1
        have hri : idx r = i := (Finset.mem_filter.mp hr).2
        exact ⟨(Finset.mem_filter.mp hrF).2, hri ▸ hidx r⟩
      exact Set.mem_iUnion.mpr ⟨i, hmem_i⟩
    have hz_sum : ∑ i ∈ Ipos, z i = n := by
      have hsub_zero : ∑ i ∈ Ipos, z i = ∑ i : Fin h, z i := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
        have hempty : part i = ∅ := by
          by_contra hne_e
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            Finset.ne_empty_iff_nonempty.mp hne_e⟩)
        simp [z, hempty]
      rw [hsub_zero]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ) (g := idx)
        (fun _ _ ↦ Finset.mem_univ _) (fun r ↦ radixDigit g r n * g ^ r)
      exact hfib.trans hn_sum.symm
    let e : ↥Ipos ≃ Fin Ipos.card := Ipos.equivFin
    have hmem_card : n ∈ Ipos.card • A := by
      rw [Set.mem_nsmul_iff_exists_fin_sum]
      refine ⟨fun p ↦ z (e.symm p).val, fun p ↦ hz_mem _ (e.symm p).property, ?_⟩
      calc
        ∑ p : Fin Ipos.card, z (e.symm p).val
            = ∑ x : ↥Ipos, z x.val := Equiv.sum_comp e.symm (fun x : ↥Ipos ↦ z x.val)
        _ = ∑ i ∈ Ipos, z i := Finset.sum_coe_sort Ipos z
        _ = n := hz_sum
    exact mem_nsmul_iUnion_gadicSet_of_le hg hcov hIpos_le hn hmem_card

/-- For `g ≥ 2`, `h ≥ 1`, and any cover `⋃ i : Fin h, W i = Set.univ`, the union
`⋃ i, gadicSet g (W i)` is an asymptotic additive basis of order `h`. -/
theorem isAsymptoticAddBasisOfOrder_iUnion_gadicSet {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h)
    {W : Fin h → Set ℕ} (hcov : ⋃ i, W i = Set.univ) :
    (⋃ i, gadicSet g (W i)).IsAsymptoticAddBasisOfOrder h := by
  rw [Set.isAsymptoticAddBasisOfOrder_def, nsmul_iUnion_gadicSet_eq_Ici hg hh hcov]
  refine (Set.finite_Iio h).subset fun n hn ↦ ?_
  rw [Set.mem_Iio]
  have hnot : ¬ h ≤ n := hn.2
  omega

/-! ### 4. Balanced Growth and Thin `g`-Adic Partition Bases -/

/-- Two-sided `x ^ (1 / h)` growth bounds for `⋃ i : Fin h, gadicSet g (W i)` when `W` is a
pairwise disjoint `h`-tuple of digit-position sets with `(W i).posNatCount m = m / h + O(1)`. -/
theorem exists_posRealCount_iUnion_gadicSet_bounds_of_isBigO {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hW : ∀ i, (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c₁ * x ^ (1 / (h : ℝ)) ≤ ((⋃ i, gadicSet g (W i)).posRealCount x : ℝ) ∧
        ((⋃ i, gadicSet g (W i)).posRealCount x : ℝ) ≤ c₂ * x ^ (1 / (h : ℝ)) := by
  classical
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hθ : 0 < 1 / (h : ℝ) := one_div_pos.mpr hh_pos
  have hbounds : ∀ i : Fin h, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c₁ * x ^ (1 / (h : ℝ)) ≤ ((gadicSet g (W i)).posRealCount x : ℝ) ∧
        ((gadicSet g (W i)).posRealCount x : ℝ) ≤ c₂ * x ^ (1 / (h : ℝ)) := by
    intro i
    have hWi_nat :
        (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (1 / (h : ℝ)) * (m : ℝ)) =O[Filter.atTop]
          (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine (hW i).congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards with m
      ring
    have hWi_real := (Set.isBigO_posRealCount_sub_iff_posNatCount_sub (W i) (1 / (h : ℝ))).mpr
      hWi_nat
    exact exists_posRealCount_gadicSet_bounds_of_isBigO hg hθ hWi_real
  let c₁ : Fin h → ℝ := fun i ↦ (hbounds i).choose
  have hc₁_pos : ∀ i, 0 < c₁ i := fun i ↦ (hbounds i).choose_spec.1
  let c₂ : Fin h → ℝ := fun i ↦ (hbounds i).choose_spec.2.choose
  have hc₂_pos : ∀ i, 0 < c₂ i := fun i ↦ (hbounds i).choose_spec.2.choose_spec.1
  have hev_i : ∀ i : Fin h, ∀ᶠ x : ℝ in Filter.atTop,
      c₁ i * x ^ (1 / (h : ℝ)) ≤ ((gadicSet g (W i)).posRealCount x : ℝ) ∧
        ((gadicSet g (W i)).posRealCount x : ℝ) ≤ c₂ i * x ^ (1 / (h : ℝ)) :=
    fun i ↦ (hbounds i).choose_spec.2.choose_spec.2
  have huniv_ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hsum_c₁ : 0 < ∑ i : Fin h, c₁ i :=
    Finset.sum_pos (fun i _ ↦ hc₁_pos i) huniv_ne
  have hsum_c₂ : 0 < ∑ i : Fin h, c₂ i :=
    Finset.sum_pos (fun i _ ↦ hc₂_pos i) huniv_ne
  have hdisj_gadic : Pairwise (Function.onFun Disjoint fun i ↦ gadicSet g (W i)) :=
    fun _ _ hij ↦ disjoint_gadicSet_of_disjoint hg (hdisj hij)
  refine ⟨∑ i, c₁ i, hsum_c₁, ∑ i, c₂ i, hsum_c₂, ?_⟩
  have hev_all : ∀ᶠ x : ℝ in Filter.atTop, ∀ i : Fin h,
      c₁ i * x ^ (1 / (h : ℝ)) ≤ ((gadicSet g (W i)).posRealCount x : ℝ) ∧
        ((gadicSet g (W i)).posRealCount x : ℝ) ≤ c₂ i * x ^ (1 / (h : ℝ)) :=
    Filter.eventually_all.mpr hev_i
  filter_upwards [hev_all] with x hx
  rw [Set.posRealCount_disjoint_iUnion hdisj_gadic x, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hx i).1, Finset.sum_le_sum fun i _ ↦ (hx i).2⟩

/-- Every balanced pairwise disjoint `h`-partition of `ℕ` (`(W i).posNatCount m = m / h + O(1)`)
induces a thin asymptotic additive basis `⋃ i, gadicSet g (W i)` of order `h` (`g ≥ 2`,
`h ≥ 1`). -/
theorem isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO {g h : ℕ} (hg : 2 ≤ g)
    (hh : 1 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ)
    (hW : ∀ i, (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    (⋃ i, gadicSet g (W i)).IsThinAsymptoticAddBasisOfOrder h := by
  have hbasis := isAsymptoticAddBasisOfOrder_iUnion_gadicSet hg hh hcov
  obtain ⟨_, _, c₂, hc₂, hev⟩ :=
    exists_posRealCount_iUnion_gadicSet_bounds_of_isBigO hg hh hdisj hW
  exact Set.IsThinAsymptoticAddBasisOfOrder.of_eventually_le hbasis hc₂ (hev.mono fun _ hx ↦ hx.2)

/-- Each residue class `{n : ℕ | n % h = i.1}` (`i : Fin h`) has positive counting function
`m / h + O(1)` as `m → ∞`. -/
theorem isBigO_posNatCount_mod_sub {h : ℕ} (i : Fin h) :
    (fun m : ℕ ↦ ({n : ℕ | n % h = i.val}.posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hh : 0 < h := Nat.zero_lt_of_lt i.isLt
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  simp only [norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop]
  refine ⟨0, fun m _ ↦ ?_⟩
  let W : Set ℕ := {n : ℕ | n % h = i.val}
  let q : ℕ := m / h
  let s : ℕ := m % h
  have hms : h * q + s = m := Nat.div_add_mod m h
  have hs_lt : s < h := Nat.mod_lt m hh
  let K : ℕ := if i.val ≤ s then q + 1 else q
  let f : ℕ → ℕ := fun t ↦ h * t + i.val
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    dsimp [f] at ht
    have hmul : h * t₁ = h * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hh hmul
  have himg : W ∩ Set.Iio (m + 1) = f '' Set.Iio K := by
    ext n
    simp only [W, f, Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨hn_mod, hn_lt⟩
      refine ⟨n / h, ?_, ?_⟩
      · have hndiv : h * (n / h) + i.val = n := by
          rw [← hn_mod]
          exact Nat.div_add_mod n h
        dsimp [K]
        split_ifs with his
        · have hi_lt : i.val < h := i.isLt
          nlinarith
        · have hi_gt : s < i.val := by omega
          nlinarith
      · rw [← hn_mod]
        exact Nat.div_add_mod n h
    · rintro ⟨t, htK, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      · dsimp [K] at htK
        split_ifs at htK with his
        · nlinarith
        · have hi_lt : i.val < h := i.isLt
          nlinarith
  have hncard_K : (W ∩ Set.Iio (m + 1)).ncard = K := by
    rw [himg, Set.ncard_image_of_injective _ hf_inj, ← Finset.coe_range, Set.ncard_coe_finset,
      Finset.card_range]
  have hcount_bounds : q ≤ W.posNatCount m ∧ W.posNatCount m ≤ q + 1 := by
    by_cases hi0 : i.val = 0
    · have h0W : 0 ∈ W ∩ Set.Iio (m + 1) := by
        simp [W, hi0]
      have hK_eq : K = q + 1 := by
        dsimp [K]
        rw [hi0, ite_eq_left (Nat.zero_le s)]
      have hunion : (W ∩ Set.Icc 1 m) ∪ {0} = W ∩ Set.Iio (m + 1) := by
        ext n
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff,
          Set.mem_Iio]
        constructor
        · rintro (⟨hnW, _, hnm⟩ | rfl)
          · exact ⟨hnW, by omega⟩
          · exact h0W
        · rintro ⟨hnW, hnm⟩
          rcases eq_or_ne n 0 with rfl | hne
          · exact Or.inr rfl
          · exact Or.inl ⟨hnW, by omega, by omega⟩
      have hdisj0 : Disjoint (W ∩ Set.Icc 1 m) {0} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨_, h1, _⟩
        omega
      have hu := Set.ncard_union_eq hdisj0
        ((Set.finite_Icc 1 m).subset Set.inter_subset_right) (Set.finite_singleton 0)
      rw [hunion, hncard_K, hK_eq, Set.ncard_singleton, ← Set.posNatCount_def] at hu
      omega
    · have h0notW : 0 ∉ W := fun h0 ↦ hi0 h0.symm
      have hpos_eq := Set.posNatCount_eq_ncard_Iio_of_zero_notMem h0notW (N := m + 1) (by omega)
      rw [Nat.add_sub_cancel, hncard_K] at hpos_eq
      rw [hpos_eq]
      dsimp [K]
      split_ifs <;> omega
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hdiv_lo : (q : ℝ) ≤ (m : ℝ) / (h : ℝ) := by
    rw [le_div_iff₀ hhR]
    have hle : h * q ≤ m := by omega
    exact_mod_cast (by simpa [mul_comm] using hle : q * h ≤ m)
  have hdiv_hi : (m : ℝ) / (h : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hhR]
    have hlt : m ≤ (q + 1) * h := by nlinarith
    exact_mod_cast hlt
  have hc_lo : (q : ℝ) ≤ (W.posNatCount m : ℝ) := by exact_mod_cast hcount_bounds.1
  have hc_hi : (W.posNatCount m : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hcount_bounds.2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The `g`-adic union over the periodic residue-class partition `{n : ℕ | n % h = i.1}`
(`i : Fin h`) is a thin asymptotic additive basis of order `h` (`g ≥ 2`, `h ≥ 1`). -/
theorem isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) :
    (⋃ i : Fin h, gadicSet g {n : ℕ | n % h = i.val}).IsThinAsymptoticAddBasisOfOrder h := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin h ↦ {n : ℕ | n % h = i.val}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    apply hij
    exact Fin.ext (hni.symm.trans hnj)
  have hcov : (⋃ i : Fin h, {n : ℕ | n % h = i.val}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_ofPred]
    exact ⟨⟨n % h, Nat.mod_lt n hh⟩, rfl⟩
  exact isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO hg hh hdisj hcov
    isBigO_posNatCount_mod_sub

/-! ### 5. Non-Minimality Witness for a Partition with a Finite Part -/

/-- The dyadic digit-support set `Nat.gadicSet 2 {0}` consists solely of `{1}`. -/
@[simp, grind =]
theorem gadicSet_two_singleton_zero : gadicSet 2 {0} = {1} := by
  ext n
  rw [mem_gadicSet_iff (by decide : 2 ≤ 2), Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn_pos, hsupp⟩
    apply eq_of_forall_radixDigit_eq (by decide : 2 ≤ 2)
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · have hd_lt : radixDigit 2 0 n < 2 := radixDigit_lt (by decide) 0 n
      have hd1 : radixDigit 2 0 1 = 1 := by
        simpa using radixDigit_mul_pow (g := 2) (r := 0) (c := 1) (by decide) (by decide) 0
      rw [hd1]
      by_contra hne1
      have hd0 : radixDigit 2 0 n = 0 := by omega
      have hn_zero : n = 0 := by
        apply eq_of_forall_radixDigit_eq (by decide : 2 ≤ 2)
        intro s
        rw [radixDigit_zero]
        rcases eq_or_ne s 0 with rfl | hs0
        · exact hd0
        · by_contra hs_ne
          exact hs0 (Set.mem_singleton_iff.mp (hsupp s hs_ne))
      omega
    · have hn_r : radixDigit 2 r n = 0 := by
        by_contra hne
        exact hr0 (Set.mem_singleton_iff.mp (hsupp r hne))
      have h1_r : radixDigit 2 r 1 = 0 := radixDigit_of_lt_pow (by
        calc
          1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega))
      rw [hn_r, h1_r]
  · rintro rfl
    refine ⟨by decide, fun r hr_ne ↦ ?_⟩
    rw [Set.mem_singleton_iff]
    by_contra hr0
    have hlt : 1 < 2 ^ r := by
      calc
        1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    exact hr_ne (radixDigit_of_lt_pow hlt)

/-- The dyadic digit-support set `Nat.gadicSet 2 (Set.Ici 1)` consists of all positive even natural
numbers `{n : ℕ | 2 ≤ n ∧ Even n}`. -/
theorem gadicSet_two_Ici_one : gadicSet 2 (Set.Ici 1) = {n : ℕ | 2 ≤ n ∧ Even n} := by
  ext n
  rw [mem_gadicSet_iff (by decide : 2 ≤ 2), Set.mem_ofPred, Nat.even_iff]
  have hmod : n % 2 = radixDigit 2 0 n := by
    have h := mod_pow_eq_sum_radixDigit (by decide : 0 < 2) 1 n
    simpa using h
  constructor
  · rintro ⟨hn_pos, hsupp⟩
    have hd0 : radixDigit 2 0 n = 0 := by
      by_contra hne
      have h1 : 1 ≤ 0 := hsupp 0 hne
      omega
    have hmod0 : n % 2 = 0 := hmod.trans hd0
    exact ⟨by omega, hmod0⟩
  · rintro ⟨hn2, hmod0⟩
    refine ⟨by omega, fun r hr_ne ↦ ?_⟩
    rw [Set.mem_Ici]
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, ← hmod] at hr_ne
    exact hr_ne hmod0

/-- For the dyadic partition `ℕ = {0} ⊔ [1, ∞)`, the essential sumset of `2` in the `2`-fold sumset
of `gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1)` is the finite set `{3, 4, 6}`. -/
theorem essentialSumset_two_gadicSet_two_union :
    (gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1)).essentialSumset 2 2 = {3, 4, 6} := by
  let W : Fin 2 → Set ℕ := ![({0} : Set ℕ), Set.Ici 1]
  have hcov : (⋃ i, W i) = Set.univ := by
    ext r
    simp only [W, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ, iff_true]
    omega
  have hunion_eq : gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1) = ⋃ i, gadicSet 2 (W i) := by
    ext n
    simp [W, Fin.exists_fin_two]
  have hsumA : 2 • (gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1)) = Set.Ici 2 := by
    rw [hunion_eq]
    exact nsmul_iUnion_gadicSet_eq_Ici (by decide) (by decide) hcov
  let B : Set ℕ := ({1} ∪ {n : ℕ | 2 ≤ n ∧ Even n}) \ {2}
  have hB_mem : ∀ x, x ∈ B ↔ x = 1 ∨ (4 ≤ x ∧ x % 2 = 0) := by
    intro x
    simp only [B, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred, Nat.even_iff]
    omega
  ext n
  rw [Set.mem_essentialSumset_iff, hsumA, gadicSet_two_singleton_zero, gadicSet_two_Ici_one]
  change (n ∈ Set.Ici 2 ∧ n ∉ 2 • B) ↔ n ∈ ({3, 4, 6} : Set ℕ)
  rw [two_nsmul, Set.mem_Ici]
  simp only [Set.mem_add, hB_mem, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn2, hnot⟩
    by_contra! hne
    obtain ⟨hne3, hne4, hne6⟩ := hne
    apply hnot
    by_cases hmod : n % 2 = 0
    · rcases eq_or_ne n 2 with rfl | hne2
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩
      · refine ⟨4, Or.inr ⟨le_rfl, rfl⟩, n - 4, Or.inr ⟨by omega, by omega⟩, by omega⟩
    · refine ⟨1, Or.inl rfl, n - 1, Or.inr ⟨by omega, by omega⟩, by omega⟩
  · rintro (rfl | rfl | rfl) <;>
    · refine ⟨by omega, ?_⟩
      rintro ⟨a, ha, b, hb, hab⟩
      rcases ha with rfl | ⟨ha4, hae⟩ <;> rcases hb with rfl | ⟨hb4, hbe⟩ <;> omega

/-- The dyadic partition basis `gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1)` is not a minimal
asymptotic additive basis of order `2`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_gadicSet_two_union :
    ¬ (gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1)).IsMinimalAsymptoticAddBasisOfOrder 2 := by
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  rintro ⟨_, hinf⟩
  have h2_mem : 2 ∈ gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1) := by
    rw [gadicSet_two_Ici_one]
    exact Or.inr ⟨le_rfl, even_two⟩
  have hess := hinf 2 h2_mem
  rw [essentialSumset_two_gadicSet_two_union] at hess
  exact hess (Set.toFinite ({3, 4, 6} : Set ℕ))

/-- Existence of a pairwise disjoint `2`-partition of `ℕ` whose dyadic union
`⋃ i, gadicSet 2 (W i)` is an asymptotic additive basis of order `2` that fails to be minimal. -/
theorem exists_not_isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet :
    ∃ W : Fin 2 → Set ℕ, Pairwise (Function.onFun Disjoint W) ∧ (⋃ i, W i = Set.univ) ∧
      (⋃ i, gadicSet 2 (W i)).IsAsymptoticAddBasisOfOrder 2 ∧
      ¬ (⋃ i, gadicSet 2 (W i)).IsMinimalAsymptoticAddBasisOfOrder 2 := by
  let W : Fin 2 → Set ℕ := ![({0} : Set ℕ), Set.Ici 1]
  have hdisj : Pairwise (Function.onFun Disjoint W) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [W, Function.onFun]
    · simp [W, Function.onFun]
    · exact absurd rfl hij
  have hcov : (⋃ i, W i) = Set.univ := by
    ext r
    simp only [W, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ, iff_true]
    omega
  have hunion_eq : (⋃ i, gadicSet 2 (W i)) = gadicSet 2 {0} ∪ gadicSet 2 (Set.Ici 1) := by
    ext n
    simp [W, Fin.exists_fin_two]
  refine ⟨W, hdisj, hcov, isAsymptoticAddBasisOfOrder_iUnion_gadicSet (by decide) (by decide) hcov,
    ?_⟩
  rw [hunion_eq]
  exact not_isMinimalAsymptoticAddBasisOfOrder_gadicSet_two_union

end Nat

end
