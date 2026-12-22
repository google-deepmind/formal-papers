module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonBlocks
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lower `4/3`-Estimate of `T` and `2`-Convexity of the Finite-Dimensional Dual Norm

Establishes the lower `4/3`-estimate for the Figiel–Johnson Tsirelson norm `tNorm` and the
`2`-convexity of its finite-dimensional dual norm `tDualNorm F`, completely elementarily (without
measure theory, integrals, or Hahn–Banach):
1. Basic `tNorm` seminorm lemmas and `norm_sq_eq_tNorm` for `TsirelsonConvexified 𝕜 2`,
2. Lower `4/3`-estimate of `T` on `[1, ∞)` (`lower_four_thirds_estimate_T`, constant `72`),
3. Finite-dimensional dual norm `tDualNorm F`, its upper `4`-estimate
   (`tDualNorm_upper_four_estimate`), `⋁`-bound (`tDualNorm_sup_le`), and `2`-convexity
   (`tDualNorm_two_convex`, constant `1080`) via a finite discrete Pareto averaging argument on
   `Fin m → Fin (2 * m)`.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-! ### Part 1: Seminorm properties of `tNorm` and connection to `TsirelsonConvexified 𝕜 2` -/

/-- `tNorm` is always nonnegative. -/
theorem tNorm_nonneg (x : ℕ → ℝ) : 0 ≤ tNorm x :=
  ENNReal.toReal_nonneg

/-- `tNorm` vanishes on the zero sequence. -/
@[simp]
theorem tNorm_zero : tNorm 0 = 0 := by
  rw [tNorm_def, tENorm_zero, ENNReal.toReal_zero]

/-- Coordinatewise monotonicity of `tENorm`. -/
theorem tENorm_mono {x y : ℕ → ℝ} (h : ∀ n, |x n| ≤ |y n|) : tENorm x ≤ tENorm y :=
  convexENorm_mono (p := 1) fun n ↦ by simpa only [Real.norm_eq_abs] using h n

/-- Subadditivity of `tENorm` over finite sums. -/
theorem tENorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    tENorm (fun n ↦ ∑ i ∈ s, f i n) ≤ ∑ i ∈ s, tENorm (f i) := by
  rw [← iSup_tStepENorm_eq_tENorm]
  refine iSup_le fun m ↦ ?_
  exact (tStepENorm_finset_sum_le m s f).trans
    (Finset.sum_le_sum fun i _ ↦ tStepENorm_le_tENorm m (f i))

/-- Subadditivity of `tNorm` for sequences of finite `tENorm`. -/
theorem tNorm_add_le {x y : ℕ → ℝ} (hx : tENorm x < ⊤) (hy : tENorm y < ⊤) :
    tNorm (x + y) ≤ tNorm x + tNorm y := by
  simp_rw [tNorm_def]
  rw [← ENNReal.toReal_add hx.ne hy.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx.ne, hy.ne⟩)
    (convexENorm_add_le (p := 1) x y)

/-- Finite subadditivity of `tNorm`. -/
theorem tNorm_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, tENorm (f i) < ⊤) :
    tNorm (fun n ↦ ∑ i ∈ s, f i n) ≤ ∑ i ∈ s, tNorm (f i) := by
  simp_rw [tNorm_def]
  rw [← ENNReal.toReal_sum fun i hi ↦ (hf i hi).ne]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi ↦ (hf i hi).ne)
    (tENorm_finset_sum_le s f)

/-- Scalar homogeneity of `tNorm`. -/
theorem tNorm_smul (c : ℝ) (x : ℕ → ℝ) : tNorm (c • x) = |c| * tNorm x := by
  simp_rw [tNorm_def]
  rw [show tENorm (c • x) = ‖c‖ₑ * tENorm x from convexENorm_smul (p := 1) c x,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- Monotonicity of `tNorm` under coordinatewise domination. -/
theorem tNorm_mono {x y : ℕ → ℝ} (hy : tENorm y < ⊤) (h : ∀ n, |x n| ≤ |y n|) :
    tNorm x ≤ tNorm y :=
  ENNReal.toReal_mono hy.ne (tENorm_mono h)

/-- Each coordinate is bounded by `tENorm`. -/
theorem ofReal_abs_le_tENorm (x : ℕ → ℝ) (n : ℕ) : ENNReal.ofReal |x n| ≤ tENorm x := by
  rw [← Real.norm_eq_abs, ofReal_norm]
  exact enorm_coord_le_convexENorm (p := 1) x n

/-- Each coordinate is bounded in absolute value by `tNorm` when `tENorm` is finite. -/
theorem abs_coord_le_tNorm {x : ℕ → ℝ} (hx : tENorm x < ⊤) (n : ℕ) : |x n| ≤ tNorm x := by
  have h := ENNReal.toReal_mono hx.ne (ofReal_abs_le_tENorm x n)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

/-- `tENorm` of a single coordinate vector `Pi.single n c` equals `ENNReal.ofReal |c|`. -/
theorem tENorm_single (n : ℕ) (c : ℝ) :
    tENorm (Pi.single n c) = ENNReal.ofReal |c| := by
  have h : (Pi.single n c : ℕ → ℝ) = c • Pi.single n (1 : ℝ) := by
    ext k; by_cases hk : k = n <;> simp [hk]
  rw [h, show tENorm (c • Pi.single n (1 : ℝ)) = ‖c‖ₑ * tENorm (Pi.single n (1 : ℝ)) from
    convexENorm_smul (p := 1) c _,
    show tENorm (Pi.single n (1 : ℝ)) = 1 from convexENorm_single (p := 1) n, mul_one,
    ← ofReal_norm, Real.norm_eq_abs]

/-- `tNorm` of a single coordinate vector `Pi.single n c` equals `|c|`. -/
theorem tNorm_single (n : ℕ) (c : ℝ) : tNorm (Pi.single n c) = |c| := by
  rw [tNorm_def, tENorm_single, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Scoped `Fact (1 ≤ (2 : ℝ))` instance for `TsirelsonConvexified 𝕜 2`. -/
scoped instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-- For `x : TsirelsonConvexified 𝕜 2`, the coordinatewise squared norm sequence has finite
`tENorm` equal to `‖x‖ₑ ^ (2 : ℝ)`. -/
theorem enorm_sq_eq_tENorm {𝕜 : Type*} [RCLike 𝕜] (x : TsirelsonConvexified 𝕜 2) :
    ‖x‖ₑ ^ (2 : ℝ) = tENorm (fun n ↦ ‖x n‖ ^ 2) := by
  rw [TsirelsonConvexified.enorm_eq_convexENorm, convexENorm_rpow_eq_one (p := 2)]
  congr 1; ext n; exact Real.rpow_two ‖x n‖

/-- For `x : TsirelsonConvexified 𝕜 2`, the squared coordinate sequence has finite `tENorm`. -/
theorem tENorm_sq_lt_top {𝕜 : Type*} [RCLike 𝕜] (x : TsirelsonConvexified 𝕜 2) :
    tENorm (fun n ↦ ‖x n‖ ^ 2) < ⊤ := by
  rw [← enorm_sq_eq_tENorm]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top

/-- For `x : TsirelsonConvexified 𝕜 2`, `‖x‖ ^ 2 = tNorm (fun n ↦ ‖x n‖ ^ 2)`. -/
theorem norm_sq_eq_tNorm {𝕜 : Type*} [RCLike 𝕜] (x : TsirelsonConvexified 𝕜 2) :
    ‖x‖ ^ 2 = tNorm (fun n ↦ ‖x n‖ ^ 2) := by
  have h := congrArg ENNReal.toReal (enorm_sq_eq_tENorm x)
  rw [← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two] at h
  exact h

/-! ### Part 2: Lower `4/3`-estimate of `T` on `[1, ∞)` (constant `72`) -/

private lemma inv_rpow_four_thirds_step (k : ℕ) :
    ((k + 2 : ℝ)⁻¹) ^ ((4 : ℝ) / 3) ≤
      3 * (((k + 1 : ℝ)⁻¹) ^ ((1 : ℝ) / 3) - ((k + 2 : ℝ)⁻¹) ^ ((1 : ℝ) / 3)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set a : ℝ := ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)
  set b : ℝ := ((k : ℝ) + 2) ^ ((1 : ℝ) / 3)
  have ha : 0 < a := Real.rpow_pos_of_pos hk1 _
  have hb : 0 < b := Real.rpow_pos_of_pos hk2 _
  have hab : a ≤ b := Real.rpow_le_rpow hk1.le (by linarith) (by norm_num)
  have ha3 : a ^ 3 = (k : ℝ) + 1 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hk1.le]; norm_num
  have hb3 : b ^ 3 = (k : ℝ) + 2 := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hk2.le]; norm_num
  have hdiff : (b - a) * (b ^ 2 + a * b + a ^ 2) = 1 := by
    have : (b - a) * (b ^ 2 + a * b + a ^ 2) = b ^ 3 - a ^ 3 := by ring
    rw [this, hb3, ha3]; ring
  have hba_nn : 0 ≤ b - a := sub_nonneg.2 hab
  have hquad : b ^ 2 + a * b + a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have h1 : 1 ≤ 3 * (b - a) * b ^ 2 := by
    have hmul : (b - a) * (b ^ 2 + a * b + a ^ 2) ≤ (b - a) * (3 * b ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hba_nn
    linarith
  have hab_b2 : a * b ≤ b ^ 2 := by nlinarith
  have hstep : 1 / b ^ 4 ≤ 3 * (a⁻¹ - b⁻¹) := by
    have hrhs : 3 * (a⁻¹ - b⁻¹) = 3 * (b - a) / (a * b) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : a * b ≤ 3 * (b - a) * b ^ 2 * b ^ 2 := by
      have h3 : 1 * (a * b) ≤ (3 * (b - a) * b ^ 2) * b ^ 2 :=
        mul_le_mul h1 hab_b2 (by positivity) (by positivity)
      linarith
    linarith
  have hlhs : (((k : ℝ) + 2)⁻¹) ^ ((4 : ℝ) / 3) = 1 / b ^ 4 := by
    rw [Real.inv_rpow hk2.le, one_div, ← Real.rpow_natCast b 4, ← Real.rpow_mul hk2.le]
    norm_num
  have hrhs1 : (((k : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3) = a⁻¹ := Real.inv_rpow hk1.le _
  have hrhs2 : (((k : ℝ) + 2)⁻¹) ^ ((1 : ℝ) / 3) = b⁻¹ := Real.inv_rpow hk2.le _
  rw [show (k + 2 : ℝ) = (k : ℝ) + 2 by ring, show (k + 1 : ℝ) = (k : ℝ) + 1 by ring,
    hlhs, hrhs1, hrhs2]
  exact hstep

private lemma sum_inv_rpow_four_thirds_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (((m : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3) ≤ 4 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, inv_one, Real.one_rpow]
    have hbound : ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3) ≤
        3 * ∑ k ∈ Finset.range n,
          ((((k : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3) - (((k : ℝ) + 2)⁻¹) ^ ((1 : ℝ) / 3)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hk]; exact inv_rpow_four_thirds_step k
    have htel : ∑ k ∈ Finset.range n,
        ((((k : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3) - (((k : ℝ) + 2)⁻¹) ^ ((1 : ℝ) / 3)) =
        (((0 : ℕ) : ℝ) + 1)⁻¹ ^ ((1 : ℝ) / 3) - (((n : ℕ) : ℝ) + 1)⁻¹ ^ ((1 : ℝ) / 3) := by
      let g : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3)
      have hsub : ∀ k, g k - g (k + 1) =
          (((k : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3) - (((k : ℝ) + 2)⁻¹) ^ ((1 : ℝ) / 3) := fun k ↦ by
        simp only [g, Nat.cast_add, Nat.cast_one]; ring_nf
      simp_rw [← hsub]
      exact Finset.sum_range_sub' g n
    rw [htel] at hbound
    simp only [Nat.cast_zero, zero_add, inv_one, Real.one_rpow] at hbound
    have hnn : 0 ≤ (((n : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 3) := by positivity
    linarith

/-- **Lower `4/3`-estimate of `T` on `[1, ∞)`**: for disjoint nonnegative sequences
`x : Fin N → ℕ → ℝ`
supported in `[1, ∞)` whose sum has finite `tENorm`,
`(∑ i, tNorm (x i) ^ (4 / 3)) ^ (3 / 4) ≤ 72 * tNorm (∑ i, x i)`. -/
theorem lower_four_thirds_estimate_T {N : ℕ} {x : Fin N → ℕ → ℝ}
    (hx_nn : ∀ i n, 0 ≤ x i n) (hx0 : ∀ i, x i 0 = 0)
    (hx_disj : ∀ i j, i ≠ j → ∀ n, x i n = 0 ∨ x j n = 0)
    (hx_sum_fin : tENorm (fun n ↦ ∑ i : Fin N, x i n) < ⊤) :
    (∑ i : Fin N, tNorm (x i) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤
      72 * tNorm (fun n ↦ ∑ i : Fin N, x i n) := by
  classical
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc (fun i : Fin N ↦ tNorm (x i))
  let y (m : Fin N) : ℕ → ℝ := x (σ m)
  let t (m : Fin N) : ℝ := tNorm (y m)
  have ht_anti : Antitone t := Tuple.antitone_sortDesc (fun i : Fin N ↦ tNorm (x i))
  have hsum_eq (n : ℕ) : ∑ m : Fin N, y m n = ∑ i : Fin N, x i n :=
    Equiv.sum_comp σ fun i ↦ x i n
  set S_tot : ℝ := tNorm (fun n ↦ ∑ i : Fin N, x i n)
  have hS_nn : 0 ≤ S_tot := tNorm_nonneg _
  have hy_fin (m : Fin N) : tENorm (y m) < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun n ↦ ?_) hx_sum_fin
    rw [abs_of_nonneg (hx_nn _ _), abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx_nn i n)]
    exact Finset.single_le_sum (f := fun i ↦ x i n) (fun i _ ↦ hx_nn i n) (Finset.mem_univ (σ m))
  have hm_bound (m : Fin N) : t m ≤ 24 * S_tot * ((m.val : ℝ) + 1)⁻¹ := by
    let r : ℕ := m.val / 2 + 1
    have hr1 : 1 ≤ r := by omega
    let seg : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val
    have hseg_card : seg.card = m.val + 1 := by
      have hbij : seg.card = (Finset.range (m.val + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2)
        · have hk_le : k ≤ m.val := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          have hklt : k < N := lt_of_le_of_lt hk_le m.isLt
          exact ⟨⟨k, hklt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk_le⟩, rfl⟩
      simpa using hbij
    let bad : Finset (Fin N) := seg.filter fun j ↦ ∃ n < r, y j n ≠ 0
    have hbad_card : bad.card ≤ r - 1 := by
      have hex (j : Fin N) (hj : j ∈ bad) : ∃ n ∈ Finset.Ico 1 r, y j n ≠ 0 := by
        obtain ⟨n, hnr, hne⟩ := (Finset.mem_filter.1 hj).2
        have hn1 : 1 ≤ n := by
          by_contra h0; push Not at h0
          have hn0 : n = 0 := by omega
          exact hne (hn0 ▸ hx0 (σ j))
        exact ⟨n, Finset.mem_Ico.2 ⟨hn1, hnr⟩, hne⟩
      let pick (j : Fin N) : ℕ := if h : j ∈ bad then Classical.choose (hex j h) else 0
      have hinj : Set.InjOn pick bad := by
        intro j₁ hj₁ j₂ hj₂ hpeq
        have hj₁' : j₁ ∈ bad := hj₁
        have hj₂' : j₂ ∈ bad := hj₂
        have h1 := Classical.choose_spec (hex j₁ hj₁')
        have h2 := Classical.choose_spec (hex j₂ hj₂')
        have hp1 : pick j₁ = Classical.choose (hex j₁ hj₁') := by
          simp only [pick, hj₁', ↓reduceDIte]
        have hp2 : pick j₂ = Classical.choose (hex j₂ hj₂') := by
          simp only [pick, hj₂', ↓reduceDIte]
        by_contra hne
        have hσne : σ j₁ ≠ σ j₂ := fun h ↦ hne (σ.injective h)
        rcases hx_disj (σ j₁) (σ j₂) hσne (pick j₁) with hz1 | hz2
        · exact h1.2 (hp1 ▸ hz1)
        · exact h2.2 (hp2 ▸ hpeq ▸ hz2)
      have hmaps : Set.MapsTo pick bad (Finset.Ico 1 r : Set ℕ) := fun j hj ↦ by
        have hj' : j ∈ bad := hj
        simp only [Finset.mem_coe, pick, hj', ↓reduceDIte]
        exact (Classical.choose_spec (hex j hj')).1
      exact (Finset.card_le_card_of_injOn pick hmaps hinj).trans_eq (by simp [Nat.card_Ico])
    let good : Finset (Fin N) := seg \ bad
    have hgood_card : r ≤ good.card := by
      have hsub : bad ⊆ seg := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, hseg_card]
      omega
    obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_card
    let e : Fin r ≃ G := (G.equivFinOfCardEq hGcard).symm
    let z (k : Fin r) : ℕ → ℝ := y (e k).val
    have hz_supp (k : Fin r) (n : ℕ) (hn : n < r) : z k n = 0 := by
      have hmem : (e k).val ∈ good := hGsub (e k).property
      have hnotbad : (e k).val ∉ bad := (Finset.mem_sdiff.1 hmem).2
      have hsegmem : (e k).val ∈ seg := (Finset.mem_sdiff.1 hmem).1
      by_contra hne
      exact hnotbad (Finset.mem_filter.2 ⟨hsegmem, n, hn, hne⟩)
    have hcotype :=
        sum_tENorm_le_twelve_mul_tENorm_sum hr1 (fun k n ↦ hx_nn (σ (e k).val) n) hz_supp
    have hsum_z_le : tENorm (fun n ↦ ∑ k : Fin r, z k n) ≤
        tENorm (fun n ↦ ∑ i : Fin N, x i n) := by
      refine tENorm_mono fun n ↦ ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hx_nn _ _),
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx_nn i n), ← hsum_eq n]
      have heq : ∑ k : Fin r, z k n = ∑ j ∈ G, y j n := by
        rw [← Finset.sum_coe_sort G]
        exact Equiv.sum_comp e fun j : G ↦ y j.val n
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun j _ _ ↦ hx_nn _ _
    have hcotype' : ∑ k : Fin r, tENorm (z k) ≤ 12 * tENorm (fun n ↦ ∑ i : Fin N, x i n) :=
      hcotype.trans (mul_le_mul_right hsum_z_le 12)
    have hreal : ∑ k : Fin r, t (e k).val ≤ 12 * S_tot := by
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hx_sum_fin.ne) hcotype'
      rw [ENNReal.toReal_sum fun k _ ↦ (hy_fin (e k).val).ne, ENNReal.toReal_mul,
        show (12 : ℝ≥0∞).toReal = 12 by norm_num] at hto
      exact hto
    have htm_le (k : Fin r) : t m ≤ t (e k).val := by
      have hmem : (e k).val ∈ seg := (Finset.mem_sdiff.1 (hGsub (e k).property)).1
      exact ht_anti (Finset.mem_filter.1 hmem).2
    have hrt : (r : ℝ) * t m ≤ 12 * S_tot := by
      calc (r : ℝ) * t m = ∑ _ : Fin r, t m := by simp
        _ ≤ ∑ k : Fin r, t (e k).val := Finset.sum_le_sum fun k _ ↦ htm_le k
        _ ≤ 12 * S_tot := hreal
    have hm_le_2r : (m.val : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have : m.val + 1 ≤ 2 * r := by omega
      exact_mod_cast this
    have hprod : ((m.val : ℝ) + 1) * t m ≤ 24 * S_tot := by
      calc ((m.val : ℝ) + 1) * t m ≤ (2 * (r : ℝ)) * t m :=
            mul_le_mul_of_nonneg_right hm_le_2r (tNorm_nonneg _)
        _ = 2 * ((r : ℝ) * t m) := by ring
        _ ≤ 2 * (12 * S_tot) := by linarith
        _ = 24 * S_tot := by ring
    have hm_pos : (0 : ℝ) < (m.val : ℝ) + 1 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]
    linarith
  have hsum_pow : ∑ i : Fin N, tNorm (x i) ^ ((4 : ℝ) / 3) ≤
      (24 * S_tot) ^ ((4 : ℝ) / 3) * 4 := by
    have hreidx : ∑ i : Fin N, tNorm (x i) ^ ((4 : ℝ) / 3) =
        ∑ m : Fin N, t m ^ ((4 : ℝ) / 3) :=
      (Equiv.sum_comp σ fun i ↦ tNorm (x i) ^ ((4 : ℝ) / 3)).symm
    rw [hreidx]
    calc ∑ m : Fin N, t m ^ ((4 : ℝ) / 3)
        ≤ ∑ m : Fin N, (24 * S_tot * ((m.val : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3) :=
          Finset.sum_le_sum fun m _ ↦
            Real.rpow_le_rpow (tNorm_nonneg _) (hm_bound m) (by norm_num)
      _ = (24 * S_tot) ^ ((4 : ℝ) / 3) *
            ∑ m : Fin N, (((m.val : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ Real.mul_rpow (by positivity) (by positivity)
      _ = (24 * S_tot) ^ ((4 : ℝ) / 3) *
            ∑ m ∈ Finset.range N, (((m : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3) := by
          congr 1; exact Fin.sum_univ_eq_sum_range (fun m ↦ (((m : ℝ) + 1)⁻¹) ^ ((4 : ℝ) / 3)) N
      _ ≤ (24 * S_tot) ^ ((4 : ℝ) / 3) * 4 :=
          mul_le_mul_of_nonneg_left (sum_inv_rpow_four_thirds_le N) (by positivity)
  have h434 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
    have hpow : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  calc (∑ i : Fin N, tNorm (x i) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4)
      ≤ ((24 * S_tot) ^ ((4 : ℝ) / 3) * 4) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (tNorm_nonneg _) _)
          hsum_pow (by norm_num)
    _ = ((24 * S_tot) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) * (4 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.mul_rpow (by positivity) (by norm_num)
    _ = (24 * S_tot) * (4 : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (24 * S_tot) * 3 := mul_le_mul_of_nonneg_left h434 (by positivity)
    _ = 72 * S_tot := by ring

/-! ### Part 3: Finite-dimensional dual norm `tDualNorm F` and `2`-convexity (constant `1080`) -/

/-- The finite-dimensional dual norm of `tNorm` on a finite coordinate set `F`. -/
noncomputable def tDualNorm (F : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ (∀ n, n ∉ F → x n = 0) ∧
    tNorm x ≤ 1 ∧ r = ∑ n ∈ F, |y n| * x n }

private lemma tDualNorm_set_nonempty (F : Finset ℕ) (y : ℕ → ℝ) :
    { r : ℝ | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ (∀ n, n ∉ F → x n = 0) ∧
      tNorm x ≤ 1 ∧ r = ∑ n ∈ F, |y n| * x n }.Nonempty :=
  ⟨0, 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp, by simp⟩

private lemma tDualNorm_set_bddAbove (F : Finset ℕ) (y : ℕ → ℝ) :
    BddAbove { r : ℝ | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ (∀ n, n ∉ F → x n = 0) ∧
      tNorm x ≤ 1 ∧ r = ∑ n ∈ F, |y n| * x n } := by
  refine ⟨∑ n ∈ F, |y n|, ?_⟩
  rintro r ⟨x, hx_nn, hx_supp, hx_norm, rfl⟩
  have hx_eq : x = Tsirelson.restrict F x := by
    ext n; simp only [restrict_apply]; split_ifs with hn
    · rfl
    · exact hx_supp n hn
  have hx_fin : tENorm x < ⊤ := hx_eq ▸ tENorm_restrict_lt_top F x
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hxn : x n ≤ 1 := by
    have := abs_coord_le_tNorm hx_fin n
    rw [abs_of_nonneg (hx_nn n)] at this
    exact this.trans hx_norm
  calc |y n| * x n ≤ |y n| * 1 := mul_le_mul_of_nonneg_left hxn (abs_nonneg _)
    _ = |y n| := mul_one _

/-- `tDualNorm F y` is nonnegative. -/
theorem tDualNorm_nonneg (F : Finset ℕ) (y : ℕ → ℝ) : 0 ≤ tDualNorm F y :=
  le_csSup (tDualNorm_set_bddAbove F y) ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp, by simp⟩

/-- `tDualNorm F 0 = 0`. -/
@[simp]
theorem tDualNorm_zero (F : Finset ℕ) : tDualNorm F 0 = 0 := by
  refine le_antisymm (csSup_le (tDualNorm_set_nonempty F 0) ?_) (tDualNorm_nonneg F 0)
  rintro r ⟨x, _, _, _, rfl⟩; simp

/-- Upper bound criterion for `tDualNorm F y`. -/
theorem tDualNorm_le {F : Finset ℕ} {y : ℕ → ℝ} {C : ℝ}
    (h : ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → (∀ n, n ∉ F → x n = 0) →
      tNorm x ≤ 1 → ∑ n ∈ F, |y n| * x n ≤ C) :
    tDualNorm F y ≤ C :=
  csSup_le (tDualNorm_set_nonempty F y) fun _ ⟨x, h1, h2, h3, hr⟩ ↦ hr ▸ h x h1 h2 h3

/-- Duality inequality for `tDualNorm F`. -/
theorem sum_abs_mul_le_tDualNorm_mul_tNorm (F : Finset ℕ) (y : ℕ → ℝ) {x : ℕ → ℝ}
    (hx_nn : ∀ n, 0 ≤ x n) (hx_supp : ∀ n, n ∉ F → x n = 0) :
    ∑ n ∈ F, |y n| * x n ≤ tDualNorm F y * tNorm x := by
  have hx_eq : x = Tsirelson.restrict F x := by
    ext n; simp only [restrict_apply]; split_ifs with hn
    · rfl
    · exact hx_supp n hn
  have hx_fin : tENorm x < ⊤ := hx_eq ▸ tENorm_restrict_lt_top F x
  by_cases h0 : tNorm x = 0
  · have hx0 : ∀ n, x n = 0 := fun n ↦ by
      have := abs_coord_le_tNorm hx_fin n
      rw [h0] at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    simp [hx0, h0]
  · have hpos : 0 < tNorm x := lt_of_le_of_ne (tNorm_nonneg x) (Ne.symm h0)
    let x' : ℕ → ℝ := (tNorm x)⁻¹ • x
    have hx'_mem : ∑ n ∈ F, |y n| * x' n ≤ tDualNorm F y := by
      refine le_csSup (tDualNorm_set_bddAbove F y) ⟨x', ?_, ?_, ?_, rfl⟩
      · intro n; exact mul_nonneg (inv_nonneg.2 hpos.le) (hx_nn n)
      · intro n hn; simp [x', hx_supp n hn]
      · rw [tNorm_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
    have hscale : ∑ n ∈ F, |y n| * x n = tNorm x * ∑ n ∈ F, |y n| * x' n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [x', Pi.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hx'_mem hpos.le

/-- Monotonicity of `tDualNorm F` on `F`. -/
theorem tDualNorm_mono {F : Finset ℕ} {y₁ y₂ : ℕ → ℝ} (h : ∀ n ∈ F, |y₁ n| ≤ |y₂ n|) :
    tDualNorm F y₁ ≤ tDualNorm F y₂ := by
  refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
  calc ∑ n ∈ F, |y₁ n| * x n
      ≤ ∑ n ∈ F, |y₂ n| * x n :=
        Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (h n hn) (hx_nn n)
    _ ≤ tDualNorm F y₂ * tNorm x := sum_abs_mul_le_tDualNorm_mul_tNorm F y₂ hx_nn hx_supp
    _ ≤ tDualNorm F y₂ * 1 := mul_le_mul_of_nonneg_left hx_norm (tDualNorm_nonneg F y₂)
    _ = tDualNorm F y₂ := mul_one _

/-- Scalar homogeneity of `tDualNorm F`. -/
theorem tDualNorm_smul (F : Finset ℕ) (c : ℝ) (y : ℕ → ℝ) :
    tDualNorm F (c • y) = |c| * tDualNorm F y := by
  refine le_antisymm ?_ ?_
  · refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
    have heq : ∑ n ∈ F, |(c • y) n| * x n = |c| * ∑ n ∈ F, |y n| * x n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact (sum_abs_mul_le_tDualNorm_mul_tNorm F y hx_nn hx_supp).trans
      ((mul_le_mul_of_nonneg_left hx_norm (tDualNorm_nonneg F y)).trans_eq (mul_one _))
  · by_cases hc : c = 0
    · simp [hc]
    · have hpos : 0 < |c| := abs_pos.2 hc
      rw [← le_div_iff₀' hpos]
      refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
      rw [le_div_iff₀' hpos, Finset.mul_sum]
      have heq : ∑ n ∈ F, |c| * (|y n| * x n) = ∑ n ∈ F, |(c • y) n| * x n :=
        Finset.sum_congr rfl fun n _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      rw [heq]
      exact (sum_abs_mul_le_tDualNorm_mul_tNorm F (c • y) hx_nn hx_supp).trans
        ((mul_le_mul_of_nonneg_left hx_norm (tDualNorm_nonneg F _)).trans_eq (mul_one _))

/-- Finite subadditivity of `tDualNorm F`. -/
theorem tDualNorm_finset_sum_le {ι : Type*} (F : Finset ℕ) (s : Finset ι) (y : ι → ℕ → ℝ) :
    tDualNorm F (fun n ↦ ∑ i ∈ s, y i n) ≤ ∑ i ∈ s, tDualNorm F (y i) := by
  refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
  calc ∑ n ∈ F, |∑ i ∈ s, y i n| * x n
      ≤ ∑ n ∈ F, (∑ i ∈ s, |y i n|) * x n :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (hx_nn n)
    _ = ∑ i ∈ s, ∑ n ∈ F, |y i n| * x n := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ i ∈ s, tDualNorm F (y i) * tNorm x :=
        Finset.sum_le_sum fun i _ ↦ sum_abs_mul_le_tDualNorm_mul_tNorm F (y i) hx_nn hx_supp
    _ ≤ ∑ i ∈ s, tDualNorm F (y i) * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left hx_norm (tDualNorm_nonneg F _)
    _ = ∑ i ∈ s, tDualNorm F (y i) := by simp

/-- Coordinate bound from `tDualNorm F`: for `n ∈ F`, `|y n| ≤ tDualNorm F y`. -/
theorem abs_le_tDualNorm {F : Finset ℕ} {y : ℕ → ℝ} {n : ℕ} (hn : n ∈ F) :
    |y n| ≤ tDualNorm F y := by
  classical
  let e : ℕ → ℝ := Pi.single n 1
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ by
    by_cases hk : k = n <;> simp [e, hk]
  have he_supp : ∀ k, k ∉ F → e k = 0 := fun k hk ↦ by
    have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
    simp [e, hkn]
  have he_norm : tNorm e ≤ 1 := by rw [tNorm_single]; norm_num
  have hsum : ∑ k ∈ F, |y k| * e k = |y n| := by
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [e, hkn])
      (fun h ↦ absurd hn h)]
    simp [e]
  calc |y n| = ∑ k ∈ F, |y k| * e k := hsum.symm
    _ ≤ tDualNorm F y * tNorm e := sum_abs_mul_le_tDualNorm_mul_tNorm F y he_nn he_supp
    _ ≤ tDualNorm F y * 1 := mul_le_mul_of_nonneg_left he_norm (tDualNorm_nonneg F y)
    _ = tDualNorm F y := mul_one _

/-- Every `KPlus` functional has `tDualNorm F f ≤ 1`. -/
theorem tDualNorm_kPlus_le_one (F : Finset ℕ) {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) :
    tDualNorm F f ≤ 1 := by
  classical
  refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
  have hx_eq : x = Tsirelson.restrict F x := by
    ext n; simp only [restrict_apply]; split_ifs with hn
    · rfl
    · exact hx_supp n hn
  have hx_fin : tENorm x < ⊤ := hx_eq ▸ tENorm_restrict_lt_top F x
  have hsum : ∑ n ∈ F, |f n| * x n ≤ ∑ n ∈ S, f n * |x n| := by
    calc ∑ n ∈ F, |f n| * x n
        = ∑ n ∈ F, f n * |x n| :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [abs_of_nonneg (hf.nonneg n), abs_of_nonneg (hx_nn n)]
      _ = ∑ n ∈ F ∩ S, f n * |x n| := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun n hnF hnot ↦ ?_
          have hnS : n ∉ S := fun h ↦ hnot (Finset.mem_inter.2 ⟨hnF, h⟩)
          rw [hf.eq_zero_of_not_mem hnS, zero_mul]
      _ ≤ ∑ n ∈ S, f n * |x n| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n _ _ ↦
            mul_nonneg (hf.nonneg n) (abs_nonneg _)
  exact hsum.trans ((hf.sum_mul_le_tNorm hx_fin).trans hx_norm)

/-- **Upper `4`-estimate for `tDualNorm F`**: if `F ⊆ [1, ∞)` and `y : Fin N → ℕ → ℝ` are pairwise
disjoint on `F`, then `tDualNorm F (∑ i, y i) ≤ 72 * (∑ i, tDualNorm F (y i) ^ 4) ^ (1 / 4)`. -/
theorem tDualNorm_upper_four_estimate {F : Finset ℕ} (hF : ∀ n ∈ F, 1 ≤ n)
    {N : ℕ} {y : Fin N → ℕ → ℝ}
    (hy_disj : ∀ i j, i ≠ j → ∀ n ∈ F, y i n = 0 ∨ y j n = 0) :
    tDualNorm F (fun n ↦ ∑ i : Fin N, y i n) ≤
      72 * (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
  classical
  refine tDualNorm_le fun x hx_nn hx_supp hx_norm ↦ ?_
  let x' (i : Fin N) (n : ℕ) : ℝ := if n ∈ F ∧ y i n ≠ 0 then x n else 0
  have hx'_nn (i : Fin N) (n : ℕ) : 0 ≤ x' i n := by
    simp only [x']; split_ifs <;> [exact hx_nn n; exact le_rfl]
  have hx'_supp (i : Fin N) (n : ℕ) (hn : n ∉ F) : x' i n = 0 := by
    simp [x', hn]
  have hx'_0 (i : Fin N) : x' i 0 = 0 := by
    have h0F : 0 ∉ F := fun h ↦ by have := hF 0 h; omega
    exact hx'_supp i 0 h0F
  have hx'_disj (i j : Fin N) (hij : i ≠ j) (n : ℕ) : x' i n = 0 ∨ x' j n = 0 := by
    by_cases hnF : n ∈ F
    · rcases hy_disj i j hij n hnF with hi0 | hj0
      · left; simp [x', hi0]
      · right; simp [x', hj0]
    · left; simp [x', hnF]
  have hsum_x'_le (n : ℕ) : ∑ i : Fin N, x' i n ≤ x n := by
    by_cases hex : ∃ i₀ : Fin N, x' i₀ n ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        rcases hx'_disj i i₀ hi n with h | h
        · exact h
        · exact absurd h hi₀) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [x']; split_ifs <;> [exact le_rfl; exact hx_nn n]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ hex i]; exact hx_nn n
  have hx_eq : x = Tsirelson.restrict F x := by
    ext n; simp only [restrict_apply]; split_ifs with hn
    · rfl
    · exact hx_supp n hn
  have hx_fin : tENorm x < ⊤ := hx_eq ▸ tENorm_restrict_lt_top F x
  have hx'_sum_fin : tENorm (fun n ↦ ∑ i : Fin N, x' i n) < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun n ↦ ?_) hx_fin
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx'_nn i n), abs_of_nonneg (hx_nn n)]
    exact hsum_x'_le n
  have hx'_sum_norm : tNorm (fun n ↦ ∑ i : Fin N, x' i n) ≤ 1 := by
    refine (tNorm_mono hx_fin fun n ↦ ?_).trans hx_norm
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx'_nn i n), abs_of_nonneg (hx_nn n)]
    exact hsum_x'_le n
  have hconj : Real.HolderConjugate (4 : ℝ) ((4 : ℝ) / 3) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hlow := lower_four_thirds_estimate_T hx'_nn hx'_0 hx'_disj hx'_sum_fin
  have hpair (i : Fin N) (n : ℕ) (hn : n ∈ F) : |y i n| * x n = |y i n| * x' i n := by
    by_cases hy0 : y i n = 0
    · simp [hy0]
    · simp [x', hn, hy0]
  have hlp_nn : 0 ≤ (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (tDualNorm_nonneg F _) _) _
  calc ∑ n ∈ F, |∑ i : Fin N, y i n| * x n
      ≤ ∑ n ∈ F, (∑ i : Fin N, |y i n|) * x n :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (hx_nn n)
    _ = ∑ n ∈ F, ∑ i : Fin N, |y i n| * x' i n :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ hpair i n hn
    _ = ∑ i : Fin N, ∑ n ∈ F, |y i n| * x' i n := Finset.sum_comm
    _ ≤ ∑ i : Fin N, tDualNorm F (y i) * tNorm (x' i) :=
        Finset.sum_le_sum fun i _ ↦
          sum_abs_mul_le_tDualNorm_mul_tNorm F (y i) (hx'_nn i) (hx'_supp i)
    _ ≤ (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) *
          (∑ i : Fin N, tNorm (x' i) ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / ((4 : ℝ) / 3)) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
          (fun i _ ↦ tDualNorm_nonneg F (y i)) (fun i _ ↦ tNorm_nonneg (x' i))
    _ = (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) *
          (∑ i : Fin N, tNorm (x' i) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
        congr 2; norm_num
    _ ≤ (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) *
          (72 * tNorm (fun n ↦ ∑ i : Fin N, x' i n)) :=
        mul_le_mul_of_nonneg_left hlow hlp_nn
    _ ≤ (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) * (72 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx'_sum_norm (by norm_num)) hlp_nn
    _ = 72 * (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by ring

/-- **`⋁`-bound for `tDualNorm F`**: for `F ⊆ [1, ∞)` and arbitrary `y : Fin N → ℕ → ℝ`, the
pointwise maximum `max_i |y i n|` satisfies
`tDualNorm F yMax ≤ 72 * (∑ i, tDualNorm F (y i) ^ 4) ^ (1 / 4)`. -/
theorem tDualNorm_sup_le {F : Finset ℕ} (hF : ∀ n ∈ F, 1 ≤ n)
    {N : ℕ} (hN : 0 < N) (y : Fin N → ℕ → ℝ) :
    tDualNorm F (fun n ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ |y i n|)) ≤
      72 * (∑ i : Fin N, tDualNorm F (y i) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let yMax (n : ℕ) : ℝ := Finset.univ.sup' hne fun i ↦ |y i n|
  have hex (n : ℕ) : ∃ i : Fin N, |y i n| = yMax n := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ |y i n|
    exact ⟨i, hi.symm⟩
  let pick (n : ℕ) : Fin N := Classical.choose (hex n)
  let z (i : Fin N) (n : ℕ) : ℝ := if i = pick n then yMax n else 0
  have hz_disj (i j : Fin N) (hij : i ≠ j) (n : ℕ) (_ : n ∈ F) : z i n = 0 ∨ z j n = 0 := by
    by_cases h : i = pick n
    · right; simp [z, h ▸ hij.symm]
    · left; simp [z, h]
  have hsum_z (n : ℕ) : ∑ i : Fin N, z i n = yMax n := by
    rw [Finset.sum_eq_single (pick n) (fun i _ hi ↦ by simp [z, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [z]
  have hz_le (i : Fin N) : tDualNorm F (z i) ≤ tDualNorm F (y i) := by
    refine tDualNorm_mono fun n _ ↦ ?_
    dsimp only [z]; split_ifs with hi
    · have hnn : 0 ≤ yMax n :=
        (abs_nonneg _).trans (Finset.le_sup' (f := fun j ↦ |y j n|) (Finset.mem_univ i))
      rw [abs_of_nonneg hnn, hi, ← Classical.choose_spec (hex n)]
    · simp
  have hupp := tDualNorm_upper_four_estimate hF hz_disj
  have hfun : (fun n ↦ ∑ i : Fin N, z i n) = yMax := funext hsum_z
  rw [hfun] at hupp
  refine hupp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (tDualNorm_nonneg F _) _)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (tDualNorm_nonneg F _) (hz_le i) (by norm_num))
    (by norm_num)) (by norm_num))

/-! #### Elementary finite Pareto averaging helpers for `2`-convexity of `tDualNorm F` -/

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    1 + ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 + p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hpa : 0 ≤ p a := hp a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hps
    have h1 := ih hps
    nlinarith

private lemma prod_one_sub_le_inv_one_add_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ (1 + ∑ i ∈ s, p i)⁻¹ := by
  have hpos : 0 < 1 + ∑ i ∈ s, p i := by
    have := Finset.sum_nonneg hp0; linarith
  have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - p i) :=
    Finset.prod_nonneg fun i hi ↦ sub_nonneg.2 (hp1 i hi)
  have hmul_le : (∏ i ∈ s, (1 - p i)) * (∏ i ∈ s, (1 + p i)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ p i) → (∀ i ∈ t, p i ≤ 1) →
        ∏ i ∈ t, (1 - p i) * (1 + p i) ≤ 1 := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a t ha ih =>
        intro ht0 ht1
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ p a := ht0 a (Finset.mem_insert_self a t)
        have ha1 : p a ≤ 1 := ht1 a (Finset.mem_insert_self a t)
        have h_a_le : (1 - p a) * (1 + p a) ≤ 1 := by nlinarith
        have h_a_nn : 0 ≤ (1 - p a) * (1 + p a) := by nlinarith
        have h_t_le : ∏ i ∈ t, (1 - p i) * (1 + p i) ≤ 1 :=
          ih (fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ ht1 i (Finset.mem_insert_of_mem hi))
        have h_t_nn : 0 ≤ ∏ i ∈ t, (1 - p i) * (1 + p i) :=
          Finset.prod_nonneg fun i hi ↦ by
            nlinarith [ht0 i (Finset.mem_insert_of_mem hi), ht1 i (Finset.mem_insert_of_mem hi)]
        nlinarith
    exact hstep s hp0 hp1
  rw [← one_div, le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left (one_add_sum_le_prod_one_add s hp0) hprod_nn).trans hmul_le

private lemma avg_coord_eq {m K : ℕ} (hK : 0 < K) (i : Fin m) (g : Fin K → ℝ) :
    (∑ ω : Fin m → Fin K, g (ω i)) / ((Fintype.card (Fin m → Fin K) : ℕ) : ℝ) =
      (∑ j : Fin K, g j) / (K : ℝ) := by
  let e := Equiv.funSplitAt i (Fin K)
  have hsum : ∑ ω : Fin m → Fin K, g (ω i) =
      ∑ p : Fin K × ({ j : Fin m // j ≠ i } → Fin K), g p.1 := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : (e.symm p) i = (e (e.symm p)).1 := rfl
    rw [h1, e.apply_symm_apply]
  have hsum2 : ∑ p : Fin K × ({ j : Fin m // j ≠ i } → Fin K), g p.1 =
      (Fintype.card ({ j : Fin m // j ≠ i } → Fin K) : ℝ) * ∑ j : Fin K, g j := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hcard : Fintype.card (Fin m → Fin K) =
      K * Fintype.card ({ j : Fin m // j ≠ i } → Fin K) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  have hcard_other_pos : (0 : ℝ) < (Fintype.card ({ j : Fin m // j ≠ i } → Fin K) : ℝ) := by
    have : 0 < Fintype.card ({ j : Fin m // j ≠ i } → Fin K) := by
      exact Fintype.card_pos_iff.2 ⟨fun _ ↦ ⟨0, hK⟩⟩
    exact_mod_cast this
  rw [hsum, hsum2, hcard, Nat.cast_mul, mul_comm (K : ℝ)]
  exact mul_div_mul_left _ _ hcard_other_pos.ne'

private noncomputable def paretoVal (K : ℕ) (j : Fin K) : ℝ :=
  Real.sqrt ((K : ℝ) / ((j.val : ℝ) + 1))

private lemma paretoVal_nonneg (K : ℕ) (j : Fin K) : 0 ≤ paretoVal K j :=
  Real.sqrt_nonneg _

private lemma pareto_tail_le {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    (((Finset.univ.filter fun j : Fin K ↦ t ≤ paretoVal K j).card : ℕ) : ℝ) / (K : ℝ) ≤
      1 / t ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let A : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ t ≤ paretoVal K j
  let L : ℕ := Nat.floor ((K : ℝ) / t ^ 2)
  have hcard : A.card ≤ L := by
    have hsub : A.image Fin.val ⊆ Finset.range L := by
      intro k hk
      obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.1 hk
      have hle : t ≤ paretoVal K j := (Finset.mem_filter.1 hjA).2
      have hsq : t ^ 2 ≤ (K : ℝ) / ((j.val : ℝ) + 1) := by
        have h1 := pow_le_pow_left₀ ht.le hle 2
        rwa [paretoVal, Real.sq_sqrt (by positivity)] at h1
      have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) / t ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (j.val : ℝ) + 1)).1 hsq
        linarith
      have hj1_le : j.val + 1 ≤ L := Nat.le_floor hj1
      exact Finset.mem_range.2 (by omega)
    calc A.card = (A.image Fin.val).card :=
        (Finset.card_image_of_injective A Fin.val_injective).symm
      _ ≤ (Finset.range L).card := Finset.card_le_card hsub
      _ = L := Finset.card_range L
  have hL : (L : ℝ) ≤ (K : ℝ) / t ^ 2 := Nat.floor_le (by positivity)
  rw [div_le_div_iff₀ hKpos (by positivity)]
  have hcardR : (A.card : ℝ) ≤ (K : ℝ) / t ^ 2 := (Nat.cast_le.2 hcard).trans hL
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 2)).1 hcardR
  linarith

private lemma pareto_tail_ge {K : ℕ} (hK : 0 < K) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ^ 2 - 1 / (K : ℝ) ≤
      (((Finset.univ.filter fun j : Fin K ↦ 1 ≤ c * paretoVal K j).card : ℕ) : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hc : c = 0
  · subst hc
    have hnn : (0 : ℝ) ≤ (((Finset.univ.filter fun j : Fin K ↦
        (1 : ℝ) ≤ 0 * paretoVal K j).card : ℕ) : ℝ) / (K : ℝ) := by positivity
    have hneg : (0 : ℝ) ^ 2 - 1 / (K : ℝ) ≤ 0 := by
      rw [zero_pow (by norm_num), zero_sub, neg_nonpos]; positivity
    exact hneg.trans hnn
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    let L : ℕ := Nat.floor ((K : ℝ) * c ^ 2)
    have hLK : L ≤ K := by
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      have hle : (K : ℝ) * c ^ 2 ≤ (K : ℝ) := by nlinarith
      have h1 : (L : ℝ) ≤ (K : ℝ) := (Nat.floor_le (by positivity)).trans hle
      exact_mod_cast h1
    let A : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ 1 ≤ c * paretoVal K j
    have hL_le : L ≤ A.card := by
      have hcard : (Finset.range L).card ≤ A.card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ if h : k < K then ⟨k, h⟩ else ⟨0, hK⟩)
          (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        · have hkL : k < L := Finset.mem_range.1 hk
          have hkK : k < K := lt_of_lt_of_le hkL hLK
          simp only [Finset.mem_coe, hkK, ↓reduceDIte, A, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) * c ^ 2 :=
            (Nat.cast_le.2 hkL).trans (Nat.floor_le (by positivity))
          rw [Nat.cast_add, Nat.cast_one] at hk1
          have hsq : 1 ≤ c ^ 2 * ((K : ℝ) / ((k : ℝ) + 1)) := by
            rw [mul_div_assoc', one_le_div (by positivity)]; linarith
          have hsqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_one, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0] at hsqrt
          exact hsqrt
        · have h1 : k₁ < K := lt_of_lt_of_le (Finset.mem_range.1 hk₁) hLK
          have h2 : k₂ < K := lt_of_lt_of_le (Finset.mem_range.1 hk₂) hLK
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
          exact heq
      simpa using hcard
    have hlt : (K : ℝ) * c ^ 2 - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    have hleA : (K : ℝ) * c ^ 2 - 1 ≤ (A.card : ℝ) := hlt.le.trans (Nat.cast_le.2 hL_le)
    have hdiv := div_le_div_of_nonneg_right hleA hKpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
    exact hdiv

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private lemma pareto_trunc_fourth_le {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 < T) :
    (∑ j : Fin K, if paretoVal K j ≤ T then paretoVal K j ^ 4 else 0) / (K : ℝ) ≤ 2 * T ^ 2 := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let A : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ paretoVal K j ≤ T
  have hsum_eq : (∑ j : Fin K, if paretoVal K j ≤ T then paretoVal K j ^ 4 else 0) =
      ∑ j ∈ A, (K : ℝ) ^ 2 / ((j.val : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : paretoVal K j ^ 2 = (K : ℝ) / ((j.val : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    calc paretoVal K j ^ 4 = (paretoVal K j ^ 2) ^ 2 := by ring
      _ = ((K : ℝ) / ((j.val : ℝ) + 1)) ^ 2 := by rw [h2]
      _ = (K : ℝ) ^ 2 / ((j.val : ℝ) + 1) ^ 2 := div_pow _ _ 2
  rw [hsum_eq]
  by_cases hA : A.Nonempty
  · let m₀ : Fin K := A.min' hA
    have hm₀A : m₀ ∈ A := Finset.min'_mem A hA
    have hm₀_le : paretoVal K m₀ ≤ T := (Finset.mem_filter.1 hm₀A).2
    have hm₀_sq : (K : ℝ) / ((m₀.val : ℝ) + 1) ≤ T ^ 2 := by
      have h1 := pow_le_pow_left₀ (paretoVal_nonneg K m₀) hm₀_le 2
      rwa [paretoVal, Real.sq_sqrt (by positivity)] at h1
    have hinv_le : ((m₀.val : ℝ) + 1)⁻¹ ≤ T ^ 2 / (K : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hKpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (m₀.val : ℝ) + 1)).1 hm₀_sq
      linarith
    have hsub : A.image Fin.val ⊆ Finset.Ico m₀.val K := by
      intro k hk
      obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_Ico.2 ⟨Finset.min'_le A j hjA, j.isLt⟩
    have hsum_inv : ∑ j ∈ A, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 ≤ 2 * ((m₀.val : ℝ) + 1)⁻¹ := by
      have himg : ∑ j ∈ A, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 =
          ∑ k ∈ A.image Fin.val, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
        (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
          fun _ _ _ _ h ↦ Fin.val_injective h).symm
      rw [himg]
      calc ∑ k ∈ A.image Fin.val, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
          ≤ ∑ k ∈ Finset.Ico m₀.val K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
        _ ≤ ∑ k ∈ Finset.Ico m₀.val K,
              2 * (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
                1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
              field_simp; ring
            rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = 2 * ∑ k ∈ Finset.Ico m₀.val K, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * (((m₀.val : ℝ) + 1)⁻¹ - ((K : ℝ) + 1)⁻¹) := by
            congr 1
            let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
            have hstep : ∀ k, g k - g (k + 1) = ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := fun k ↦ by
              simp only [g, Nat.cast_add, Nat.cast_one]; ring_nf
            simp_rw [← hstep]
            exact sum_Ico_sub_succ g m₀.isLt.le
        _ ≤ 2 * ((m₀.val : ℝ) + 1)⁻¹ := by
            have : (0 : ℝ) ≤ ((K : ℝ) + 1)⁻¹ := by positivity
            linarith
    have hfactor : (∑ j ∈ A, (K : ℝ) ^ 2 / ((j.val : ℝ) + 1) ^ 2) / (K : ℝ) =
        (K : ℝ) * ∑ j ∈ A, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hKpos.ne']
    rw [hfactor]
    calc (K : ℝ) * ∑ j ∈ A, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2
        ≤ (K : ℝ) * (2 * ((m₀.val : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left hsum_inv hKpos.le
      _ ≤ (K : ℝ) * (2 * (T ^ 2 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hKpos.le
      _ = 2 * T ^ 2 := by field_simp [hKpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.1 hA, Finset.sum_empty, zero_div]
    positivity

private lemma layer_cake_bound {x : ℝ} {N : ℕ} (hx : x ≤ (N : ℝ)) :
    x ≤ 2 + ∑ r ∈ Finset.Icc 2 N, if (r : ℝ) ≤ x then (1 : ℝ) else 0 := by
  by_cases h2 : x < 2
  · have hnn : 0 ≤ ∑ r ∈ Finset.Icc 2 N, if (r : ℝ) ≤ x then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun r _ ↦ by split_ifs <;> norm_num
    linarith
  · push Not at h2
    let q : ℕ := Nat.floor x
    have hq2 : 2 ≤ q := Nat.le_floor h2
    have hqN : q ≤ N := by
      have : (q : ℝ) ≤ (N : ℝ) := (Nat.floor_le (by linarith)).trans hx
      exact_mod_cast this
    have hxq : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsub : Finset.Icc 2 q ⊆ Finset.Icc 2 N := Finset.Icc_subset_Icc_right hqN
    have hge : ((Finset.Icc 2 q).card : ℝ) ≤
        ∑ r ∈ Finset.Icc 2 N, if (r : ℝ) ≤ x then (1 : ℝ) else 0 := by
      calc ((Finset.Icc 2 q).card : ℝ)
          = ∑ _ ∈ Finset.Icc 2 q, (1 : ℝ) := by simp
        _ = ∑ r ∈ Finset.Icc 2 q, if (r : ℝ) ≤ x then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun r hr ↦ by
              have hrq : (r : ℝ) ≤ x :=
                (Nat.cast_le.2 (Finset.mem_Icc.1 hr).2).trans (Nat.floor_le (by linarith))
              simp [hrq]
        _ ≤ ∑ r ∈ Finset.Icc 2 N, if (r : ℝ) ≤ x then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by split_ifs <;> norm_num
    have hcard : ((Finset.Icc 2 q).card : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.card_Icc]
      have : q + 1 - 2 = q - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith

private lemma sum_inv_sq_Icc_two_le (N : ℕ) :
    ∑ r ∈ Finset.Icc 2 N, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 := by
  by_cases hN : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · push Not at hN
    have hIcc : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := rfl
    rw [hIcc]
    calc ∑ r ∈ Finset.Ico 2 (N + 1), (1 : ℝ) / (r : ℝ) ^ 2
        ≤ ∑ r ∈ Finset.Ico 2 (N + 1), (((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr2 : 2 ≤ r := (Finset.mem_Ico.1 hr).1
          have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            linarith
          have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
          have hdiff : ((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹ = 1 / (((r : ℝ) - 1) * (r : ℝ)) := by
            field_simp; ring
          rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (((2 : ℕ) : ℝ) - 1)⁻¹ - (((N + 1 : ℕ) : ℝ) - 1)⁻¹ := by
          let g : ℕ → ℝ := fun r ↦ ((r : ℝ) - 1)⁻¹
          have hstep : ∀ r, g r - g (r + 1) = ((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹ := fun r ↦ by
            simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          simp_rw [← hstep]
          exact sum_Ico_sub_succ g (by omega)
      _ ≤ 1 := by norm_num

/-- **`2`-Convexity of `tDualNorm F`** (elementary finite Pareto version of LT 1.f.7):
for `F ⊆ [1, ∞)` and any `y : Fin m → ℕ → ℝ`,
`tDualNorm F (fun n ↦ √(∑ i, (y i n)^2)) ≤ 1080 * √(∑ i, (tDualNorm F (y i))^2)`. -/
theorem tDualNorm_two_convex {F : Finset ℕ} (hF : ∀ n ∈ F, 1 ≤ n)
    {m : ℕ} (y : Fin m → ℕ → ℝ) :
    tDualNorm F (fun n ↦ Real.sqrt (∑ i : Fin m, (y i n) ^ 2)) ≤
      1080 * Real.sqrt (∑ i : Fin m, (tDualNorm F (y i)) ^ 2) := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, mul_zero]
    exact (tDualNorm_zero F).le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set S : ℝ := Real.sqrt (∑ i : Fin m, (tDualNorm F (y i)) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  by_cases hS0 : S = 0
  · have hsum0 : ∑ i : Fin m, (tDualNorm F (y i)) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hS0
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), zero_pow (by norm_num)] at this
    have hall0 (i : Fin m) : tDualNorm F (y i) = 0 := by
      have hsq0 : (tDualNorm F (y i)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 hsq0
    have hy0 (i : Fin m) (n : ℕ) (hn : n ∈ F) : y i n = 0 := by
      have := abs_le_tDualNorm (y := y i) hn
      rw [hall0 i] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have hzero : tDualNorm F (fun n ↦ Real.sqrt (∑ i : Fin m, (y i n) ^ 2)) ≤ tDualNorm F 0 := by
      refine tDualNorm_mono fun n hn ↦ ?_
      simp [hy0 _ n hn]
    rw [tDualNorm_zero] at hzero
    rw [hS0, mul_zero]; exact hzero
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  -- Normalize `y` by `S⁻¹` so `∑ i, a_i^2 = 1`.
  let y' (i : Fin m) : ℕ → ℝ := S⁻¹ • y i
  let a (i : Fin m) : ℝ := tDualNorm F (y' i)
  have ha_nn (i : Fin m) : 0 ≤ a i := tDualNorm_nonneg F (y' i)
  have ha_sum : ∑ i : Fin m, (a i) ^ 2 = 1 := by
    have ha_eq (i : Fin m) : a i = S⁻¹ * tDualNorm F (y i) := by
      simp only [a, y', tDualNorm_smul, abs_of_pos (inv_pos.2 hS_pos)]
    simp_rw [ha_eq, mul_pow, ← Finset.mul_sum]
    have hS2 : S ^ 2 = ∑ i : Fin m, (tDualNorm F (y i)) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [← hS2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hS_pos.ne')]
  suffices hnorm : tDualNorm F (fun n ↦ Real.sqrt (∑ i : Fin m, (y' i n) ^ 2)) ≤ 1080 by
    have hscale : (fun n ↦ Real.sqrt (∑ i : Fin m, (y i n) ^ 2)) =
        S • fun n ↦ Real.sqrt (∑ i : Fin m, (y' i n) ^ 2) := by
      ext n
      simp only [Pi.smul_apply, smul_eq_mul, y', mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg S⁻¹), Real.sqrt_sq (inv_pos.2 hS_pos).le,
        ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
    rw [hscale, tDualNorm_smul, abs_of_pos hS_pos]
    nlinarith
  -- Finite Pareto space `Ω := Fin m → Fin K` with `K := 2 * m`.
  let K : ℕ := 2 * m
  have hK : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let Ω := Fin m → Fin K
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      exact Fintype.card_pos_iff.2 ⟨fun _ ↦ ⟨0, hK⟩⟩
    exact_mod_cast this
  let Z (i : Fin m) (ω : Ω) : ℝ := paretoVal K (ω i)
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let M_ω (ω : Ω) (n : ℕ) : ℝ := Finset.univ.sup' hne_m fun i ↦ |Z i ω * y' i n|
  let x (n : ℕ) : ℝ := Real.sqrt (∑ i : Fin m, (y' i n) ^ 2)
  -- Step 1: Pointwise lower bound `(1 / 3) * x n ≤ E_ω [M_ω ω n]`.
  have hpointwise (n : ℕ) :
      (1 / 3 : ℝ) * x n ≤ (∑ ω : Ω, M_ω ω n) / (Fintype.card Ω : ℝ) := by
    by_cases hxn : x n = 0
    · rw [hxn, mul_zero]
      exact div_nonneg (Finset.sum_nonneg fun ω _ ↦
        (abs_nonneg _).trans (Finset.le_sup' (f := fun i ↦ |Z i ω * y' i n|)
          (Finset.mem_univ ⟨0, hm_pos⟩))) hΩ_pos.le
    · have hx_pos : 0 < x n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxn)
      let c (i : Fin m) : ℝ := |y' i n| / x n
      have hc0 (i : Fin m) : 0 ≤ c i := div_nonneg (abs_nonneg _) hx_pos.le
      have hc_sum : ∑ i : Fin m, (c i) ^ 2 = 1 := by
        simp only [c, div_pow, sq_abs, ← Finset.sum_div]
        have hsq : x n ^ 2 = ∑ i : Fin m, (y' i n) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        rw [← hsq, div_self (pow_ne_zero 2 hx_pos.ne')]
      have hc1 (i : Fin m) : c i ≤ 1 := by
        have hsq : (c i) ^ 2 ≤ 1 := by
          rw [← hc_sum]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)
        nlinarith [hc0 i]
      let good (i : Fin m) : Finset (Fin K) :=
        Finset.univ.filter fun j : Fin K ↦ 1 ≤ c i * paretoVal K j
      let bad (i : Fin m) : Finset (Fin K) :=
        Finset.univ.filter fun j : Fin K ↦ ¬ (1 ≤ c i * paretoVal K j)
      let p (i : Fin m) : ℝ := ((good i).card : ℝ) / (K : ℝ)
      have hp0 (i : Fin m) : 0 ≤ p i := by positivity
      have hp1 (i : Fin m) : p i ≤ 1 := by
        rw [div_le_one hKpos]
        exact_mod_cast (Finset.card_le_univ (good i)).trans_eq (Fintype.card_fin K)
      have hp_ge (i : Fin m) : c i ^ 2 - 1 / (K : ℝ) ≤ p i :=
        pareto_tail_ge hK (hc0 i) (hc1 i)
      have hp_sum : (1 / 2 : ℝ) ≤ ∑ i : Fin m, p i := by
        calc (1 / 2 : ℝ) = 1 - (m : ℝ) / (K : ℝ) := by
              have hKm : (K : ℝ) = 2 * (m : ℝ) := by simp [K]
              have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
              rw [hKm]; field_simp; ring
          _ = ∑ i : Fin m, (c i ^ 2 - 1 / (K : ℝ)) := by
              rw [Finset.sum_sub_distrib, hc_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ i : Fin m, p i := Finset.sum_le_sum fun i _ ↦ hp_ge i
      let E_bad : Finset Ω := Fintype.piFinset bad
      have hbad_prob : ((E_bad.card : ℕ) : ℝ) / (Fintype.card Ω : ℝ) ≤ 2 / 3 := by
        have hbad_card (i : Fin m) : ((bad i).card : ℝ) / (K : ℝ) = 1 - p i := by
          have hdisj : (good i).card + (bad i).card = K := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
              (p := fun j ↦ 1 ≤ c i * paretoVal K j)
            simpa [good, bad] using this
          have hdisjR : ((good i).card : ℝ) + ((bad i).card : ℝ) = (K : ℝ) := by
            exact_mod_cast hdisj
          dsimp only [p]; field_simp [hKpos.ne']; linarith
        have hprob_eq : ((E_bad.card : ℕ) : ℝ) / (Fintype.card Ω : ℝ) =
            ∏ i : Fin m, (1 - p i) := by
          rw [Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Nat.cast_prod, Nat.cast_pow,
            show ((K : ℝ) ^ m) = ∏ _ : Fin m, (K : ℝ) by simp, ← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ hbad_card i
        rw [hprob_eq]
        refine (prod_one_sub_le_inv_one_add_sum Finset.univ (fun i _ ↦ hp0 i)
          (fun i _ ↦ hp1 i)).trans ?_
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
      let E_hit : Finset Ω := Finset.univ \ E_bad
      have hhit_prob : (1 / 3 : ℝ) ≤ ((E_hit.card : ℕ) : ℝ) / (Fintype.card Ω : ℝ) := by
        have hcard : E_hit.card + E_bad.card = Fintype.card Ω := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_bad)
          simpa [E_hit] using this
        have hcardR : (E_hit.card : ℝ) + (E_bad.card : ℝ) = (Fintype.card Ω : ℝ) := by
          exact_mod_cast hcard
        have hsum1 : (E_hit.card : ℝ) / (Fintype.card Ω : ℝ) +
            (E_bad.card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
          rw [← add_div, hcardR, div_self hΩ_pos.ne']
        linarith
      have hhit_val (ω : Ω) (hω : ω ∈ E_hit) : x n ≤ M_ω ω n := by
        have hnotbad : ω ∉ E_bad := (Finset.mem_sdiff.1 hω).2
        have hex : ∃ i : Fin m, ω i ∉ bad i := by
          by_contra hall; push Not at hall
          exact hnotbad (Fintype.mem_piFinset.2 hall)
        obtain ⟨i, hi⟩ := hex
        have hci : 1 ≤ c i * paretoVal K (ω i) := by
          by_contra hlt
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        have hle : x n ≤ |Z i ω * y' i n| := by
          rw [abs_mul, abs_of_nonneg (paretoVal_nonneg K (ω i))]
          have h1 := mul_le_mul_of_nonneg_right hci hx_pos.le
          simp only [one_mul, c] at h1
          have h2 : |y' i n| / x n * paretoVal K (ω i) * x n = paretoVal K (ω i) * |y' i n| := by
            field_simp [hx_pos.ne']
          linarith
        exact hle.trans (Finset.le_sup' (f := fun j ↦ |Z j ω * y' j n|) (Finset.mem_univ i))
      calc (1 / 3 : ℝ) * x n
          ≤ (((E_hit.card : ℕ) : ℝ) / (Fintype.card Ω : ℝ)) * x n :=
            mul_le_mul_of_nonneg_right hhit_prob hx_pos.le
        _ = (∑ _ ∈ E_hit, x n) / (Fintype.card Ω : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
        _ ≤ (∑ ω ∈ E_hit, M_ω ω n) / (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω hω ↦ hhit_val ω hω) hΩ_pos.le
        _ ≤ (∑ ω : Ω, M_ω ω n) / (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun ω _ _ ↦ (abs_nonneg _).trans
                (Finset.le_sup' (f := fun j ↦ |Z j ω * y' j n|)
                  (Finset.mem_univ ⟨0, hm_pos⟩))) hΩ_pos.le
  -- Step 2: Apply monotonicity, triangle inequality, and `⋁`-bound.
  let X (ω : Ω) : ℝ := (∑ i : Fin m, (a i * Z i ω) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)
  have hX_nn (ω : Ω) : 0 ≤ X ω := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (mul_nonneg (ha_nn i) (paretoVal_nonneg _ _)) _) _
  have hstep2 : (1 / 3 : ℝ) * tDualNorm F x ≤
      72 * ((∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ)) := by
    have h1 : tDualNorm F ((1 / 3 : ℝ) • x) ≤
        tDualNorm F (fun n ↦ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, M_ω ω n) := by
      refine tDualNorm_mono fun n _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 hΩ_pos.le) (Finset.sum_nonneg fun ω _ ↦
          (abs_nonneg _).trans (Finset.le_sup' (f := fun j ↦ |Z j ω * y' j n|)
            (Finset.mem_univ ⟨0, hm_pos⟩)))), ← div_eq_inv_mul]
      exact hpointwise n
    rw [tDualNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h1
    have h2 : tDualNorm F (fun n ↦ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, M_ω ω n) ≤
        (∑ ω : Ω, tDualNorm F (M_ω ω)) / (Fintype.card Ω : ℝ) := by
      change tDualNorm F ((Fintype.card Ω : ℝ)⁻¹ • fun n ↦ ∑ ω : Ω, M_ω ω n) ≤ _
      rw [tDualNorm_smul, abs_of_pos (inv_pos.2 hΩ_pos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (tDualNorm_finset_sum_le F Finset.univ M_ω) hΩ_pos.le
    have h3 (ω : Ω) : tDualNorm F (M_ω ω) ≤ 72 * X ω := by
      have hsup := tDualNorm_sup_le hF hm_pos (fun i ↦ Z i ω • y' i)
      refine hsup.trans_eq ?_
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tDualNorm_smul, abs_of_nonneg (paretoVal_nonneg K (ω i)), mul_comm]
    calc (1 / 3 : ℝ) * tDualNorm F x
        ≤ (∑ ω : Ω, tDualNorm F (M_ω ω)) / (Fintype.card Ω : ℝ) := h1.trans h2
      _ ≤ (∑ ω : Ω, 72 * X ω) / (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h3 ω) hΩ_pos.le
      _ = 72 * ((∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
  -- Step 3: Bound `E_ω [X ω] ≤ 5` via finite integer layer-cake + truncated 4th moment.
  have hEX_le : (∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ) ≤ 5 := by
    let Nmax : ℕ := Nat.ceil (∑ ω : Ω, X ω) + 2
    have hX_le_N (ω : Ω) : X ω ≤ (Nmax : ℝ) := by
      have hle_sum : X ω ≤ ∑ ω' : Ω, X ω' :=
        Finset.single_le_sum (fun ω' _ ↦ hX_nn ω') (Finset.mem_univ ω)
      have hceil : ∑ ω' : Ω, X ω' ≤ (Nat.ceil (∑ ω' : Ω, X ω') : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (∑ ω' : Ω, X ω') : ℝ) ≤ (Nmax : ℝ) := by
        simp only [Nmax, Nat.cast_add, Nat.cast_ofNat]; linarith
      linarith
    have htail_r (r : ℕ) (hr : 1 ≤ r) :
        (((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ X ω).card : ℕ) : ℝ) /
          (Fintype.card Ω : ℝ) ≤ 3 / (r : ℝ) ^ 2 := by
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      let E1 : Finset Ω := Finset.univ.filter fun ω : Ω ↦ ∃ i : Fin m, (r : ℝ) ≤ a i * Z i ω
      let E2 : Finset Ω := Finset.univ.filter fun ω : Ω ↦
        (∀ i : Fin m, a i * Z i ω < (r : ℝ)) ∧ (r : ℝ) ≤ X ω
      have hsub : (Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ X ω) ⊆ E1 ∪ E2 := by
        intro ω hω
        have hXr : (r : ℝ) ≤ X ω := (Finset.mem_filter.1 hω).2
        by_cases h1 : ∃ i : Fin m, (r : ℝ) ≤ a i * Z i ω
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        · push Not at h1
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hXr⟩)
      have hcard_add : ((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ X ω).card : ℝ) ≤
          (E1.card : ℝ) + (E2.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)
      -- Bound `P(E1) ≤ 1 / r^2`.
      have hE1 : (E1.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / (r : ℝ) ^ 2 := by
        have hbi : E1 ⊆ Finset.univ.biUnion (fun i : Fin m ↦
            Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ a i * Z i ω) := by
          intro ω hω
          obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hω).2
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
            Finset.mem_filter.2 ⟨Finset.mem_univ ω, hi⟩⟩
        have hE1_sum : (E1.card : ℝ) ≤ ∑ i : Fin m,
            ((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ a i * Z i ω).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        have hterm (i : Fin m) :
            ((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ a i * Z i ω).card : ℝ) /
              (Fintype.card Ω : ℝ) ≤ (a i) ^ 2 / (r : ℝ) ^ 2 := by
          by_cases hai : a i = 0
          · have hempty : (Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ a i * Z i ω) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro ω _
              rw [hai, zero_mul]; linarith
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, hai, zero_pow (by norm_num),
              zero_div]
          · have ha_pos : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm hai)
            have hconv : ((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ a i * Z i ω).card : ℝ) =
                ∑ ω : Ω, if (r : ℝ) / a i ≤ paretoVal K (ω i) then (1 : ℝ) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext ω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
              rw [div_le_iff₀ ha_pos, mul_comm]
            rw [hconv]
            dsimp only [Ω]
            rw [avg_coord_eq hK i (g := fun j ↦ if (r : ℝ) / a i ≤ paretoVal K j then 1 else 0),
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            calc (((Finset.univ.filter fun j : Fin K ↦
                    (r : ℝ) / a i ≤ paretoVal K j).card : ℕ) : ℝ) / (K : ℝ)
                ≤ 1 / ((r : ℝ) / a i) ^ 2 := pareto_tail_le hK (div_pos hrpos ha_pos)
              _ = (a i) ^ 2 / (r : ℝ) ^ 2 := by field_simp [hrpos.ne', ha_pos.ne']
        calc (E1.card : ℝ) / (Fintype.card Ω : ℝ)
            ≤ (∑ i : Fin m, ((Finset.univ.filter fun ω : Ω ↦
                (r : ℝ) ≤ a i * Z i ω).card : ℝ)) / (Fintype.card Ω : ℝ) :=
              div_le_div_of_nonneg_right hE1_sum hΩ_pos.le
          _ = ∑ i : Fin m, ((Finset.univ.filter fun ω : Ω ↦
                (r : ℝ) ≤ a i * Z i ω).card : ℝ) / (Fintype.card Ω : ℝ) := Finset.sum_div _ _ _
          _ ≤ ∑ i : Fin m, (a i) ^ 2 / (r : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin m, (a i) ^ 2) / (r : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
          _ = 1 / (r : ℝ) ^ 2 := by rw [ha_sum]
      -- Bound `P(E2) ≤ 2 / r^2` via Markov on truncated 4th moment.
      have hE2 : (E2.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 2 / (r : ℝ) ^ 2 := by
        let Sr (ω : Ω) : ℝ := ∑ i : Fin m, if a i * Z i ω ≤ (r : ℝ) then (a i * Z i ω) ^ 4 else 0
        have hSr_nn (ω : Ω) : 0 ≤ Sr ω :=
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
        have hSr_ge (ω : Ω) (hω : ω ∈ E2) : (r : ℝ) ^ 4 ≤ Sr ω := by
          obtain ⟨hlt, hXr⟩ := (Finset.mem_filter.1 hω).2
          have hpow : (r : ℝ) ^ 4 ≤ X ω ^ 4 := pow_le_pow_left₀ hrpos.le hXr 4
          have hX4 : X ω ^ 4 = ∑ i : Fin m, (a i * Z i ω) ^ 4 := by
            have h1 : X ω ^ 4 = X ω ^ (4 : ℝ) := (Real.rpow_natCast (X ω) 4).symm
            rw [h1, show X ω ^ (4 : ℝ) = ∑ i : Fin m, (a i * Z i ω) ^ (4 : ℝ) by
              dsimp only [X]
              rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
                (mul_nonneg (ha_nn i) (paretoVal_nonneg _ _)) _),
                show (1 : ℝ) / 4 * 4 = 1 by norm_num, Real.rpow_one]]
            exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast _ 4
          have hSr_eq : Sr ω = ∑ i : Fin m, (a i * Z i ω) ^ 4 :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [(hlt i).le, ↓reduceIte]
          linarith
        have hmarkov : (r : ℝ) ^ 4 * ((E2.card : ℝ) / (Fintype.card Ω : ℝ)) ≤
            (∑ ω : Ω, Sr ω) / (Fintype.card Ω : ℝ) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
          calc (r : ℝ) ^ 4 * (E2.card : ℝ) = ∑ _ ∈ E2, (r : ℝ) ^ 4 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ ω ∈ E2, Sr ω := Finset.sum_le_sum fun ω hω ↦ hSr_ge ω hω
            _ ≤ ∑ ω : Ω, Sr ω :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ ↦ hSr_nn ω
        have hESr : (∑ ω : Ω, Sr ω) / (Fintype.card Ω : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
          have hswap : (∑ ω : Ω, Sr ω) / (Fintype.card Ω : ℝ) =
              ∑ i : Fin m, (∑ ω : Ω, if a i * Z i ω ≤ (r : ℝ) then (a i * Z i ω) ^ 4 else 0) /
                (Fintype.card Ω : ℝ) := by
            simp only [Sr]; rw [Finset.sum_comm, Finset.sum_div]
          rw [hswap]
          have hterm (i : Fin m) :
              (∑ ω : Ω, if a i * Z i ω ≤ (r : ℝ) then (a i * Z i ω) ^ 4 else 0) /
                (Fintype.card Ω : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (a i) ^ 2 := by
            by_cases hai : a i = 0
            · simp [hai]
            · have ha_pos : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm hai)
              have hrew : (∑ ω : Ω, if a i * Z i ω ≤ (r : ℝ) then (a i * Z i ω) ^ 4 else 0) =
                  (a i) ^ 4 * ∑ ω : Ω,
                    if paretoVal K (ω i) ≤ (r : ℝ) / a i then paretoVal K (ω i) ^ 4 else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                have hiff : a i * Z i ω ≤ (r : ℝ) ↔ paretoVal K (ω i) ≤ (r : ℝ) / a i := by
                  simp only [Z]; rw [le_div_iff₀ ha_pos, mul_comm]
                by_cases h : a i * Z i ω ≤ (r : ℝ)
                · simp only [h, hiff.1 h, ↓reduceIte, mul_pow]; rfl
                · simp only [h, mt hiff.2 h, ↓reduceIte, mul_zero]
              rw [hrew, mul_div_assoc]
              dsimp only [Ω]
              rw [avg_coord_eq hK i
                (g := fun j ↦ if paretoVal K j ≤ (r : ℝ) / a i then paretoVal K j ^ 4 else 0)]
              calc (a i) ^ 4 * ((∑ j : Fin K, if paretoVal K j ≤ (r : ℝ) / a i then
                      paretoVal K j ^ 4 else 0) / (K : ℝ))
                  ≤ (a i) ^ 4 * (2 * ((r : ℝ) / a i) ^ 2) :=
                    mul_le_mul_of_nonneg_left (pareto_trunc_fourth_le hK (div_pos hrpos ha_pos))
                      (by positivity)
                _ = 2 * (r : ℝ) ^ 2 * (a i) ^ 2 := by field_simp [ha_pos.ne']
          calc ∑ i : Fin m, (∑ ω : Ω, if a i * Z i ω ≤ (r : ℝ) then
                  (a i * Z i ω) ^ 4 else 0) / (Fintype.card Ω : ℝ)
              ≤ ∑ i : Fin m, 2 * (r : ℝ) ^ 2 * (a i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 2 * (r : ℝ) ^ 2 * ∑ i : Fin m, (a i) ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = 2 * (r : ℝ) ^ 2 := by rw [ha_sum, mul_one]
        have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)]
        have hcomb : (r : ℝ) ^ 4 * ((E2.card : ℝ) / (Fintype.card Ω : ℝ)) ≤ 2 * (r : ℝ) ^ 2 :=
          hmarkov.trans hESr
        nlinarith [sq_pos_of_pos hrpos]
      calc (((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ X ω).card : ℕ) : ℝ) /
            (Fintype.card Ω : ℝ)
          ≤ ((E1.card : ℝ) + (E2.card : ℝ)) / (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_right hcard_add hΩ_pos.le
        _ = (E1.card : ℝ) / (Fintype.card Ω : ℝ) + (E2.card : ℝ) / (Fintype.card Ω : ℝ) :=
            add_div _ _ _
        _ ≤ 1 / (r : ℝ) ^ 2 + 2 / (r : ℝ) ^ 2 := add_le_add hE1 hE2
        _ = 3 / (r : ℝ) ^ 2 := by ring
    calc (∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ)
        ≤ (∑ ω : Ω, (2 + ∑ r ∈ Finset.Icc 2 Nmax, if (r : ℝ) ≤ X ω then (1 : ℝ) else 0)) /
            (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ layer_cake_bound (hX_le_N ω))
            hΩ_pos.le
      _ = 2 + ∑ r ∈ Finset.Icc 2 Nmax,
            (((Finset.univ.filter fun ω : Ω ↦ (r : ℝ) ≤ X ω).card : ℕ) : ℝ) /
              (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ hΩ_pos.ne', Finset.sum_comm, Finset.sum_div]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 + ∑ r ∈ Finset.Icc 2 Nmax, 3 / (r : ℝ) ^ 2 :=
          add_le_add le_rfl (Finset.sum_le_sum fun r hr ↦
            htail_r r (by have := (Finset.mem_Icc.1 hr).1; omega))
      _ = 2 + 3 * ∑ r ∈ Finset.Icc 2 Nmax, (1 : ℝ) / (r : ℝ) ^ 2 := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ 2 + 3 * 1 := by linarith [sum_inv_sq_Icc_two_le Nmax]
      _ = 5 := by norm_num
  linarith

end Tsirelson
