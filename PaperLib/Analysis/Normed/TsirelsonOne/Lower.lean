module

public import PaperLib.Analysis.Normed.TsirelsonOne.LatticeMax
import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonLower

/-!
# BCLT Lower Bound for `TsirelsonSpace 𝕜` (`p = 1`)

Establishes the lower estimate in the Bourgain–Casazza–Lindenstrauss–Tzafriri theorem
(Theorem 2.2) for every normalized unconditional Schauder basis `u` of `TsirelsonSpace 𝕜`:
- `bclt_one_lower_bound`: there exists `C > 0` such that for every finite set `A` and scalars
  `a : ℕ → 𝕜`, `‖∑ n ∈ A, a n • e_{π n}‖ ≤ C * ‖∑ n ∈ A, a n • u n‖` along `π = permEquiv1 u`.

The proof combines one-shot top-`r` coordinate peeling (`exists_subset_top_values`), the
generalized truncated lattice-maximum theorem (`norm_le_latticeMax_trunc`), the square-function
bound (`tNorm_sqFunc_le_one`), the right-supported `MPlus` master lemma
(`tENorm_le_modENorm_sum_of_right_supported`), `modENorm_le_six_mul_tENorm`, `tENorm_dilation_le`,
and strong induction on `A.card`.
-/

public section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal

open Tsirelson

namespace PaperLib.TsirelsonOne

section OneLower

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sq_le_two_pow_sub_one_one {B : ℕ} (hB : 5 ≤ B) : B * B ≤ 2 ^ B - 1 := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 * k + 1 ≤ k * k := by nlinarith
    have hstep : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma tENorm_le_tENorm_dilate_one {L : ℕ} (hL : 1 ≤ L) {x : ℕ → ℝ}
    (hx0 : x 0 = 0) (hx : ∀ q, 0 ≤ x q) :
    tENorm x ≤ tENorm (fun j ↦ if L ∣ j then x (j / L) else 0) := by
  classical
  let y : ℕ → ℝ := fun j ↦ if L ∣ j then x (j / L) else 0
  rw [tENorm_eq_iSup_kPlus hx0 hx]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  let A : Finset ℕ := S.image (L * ·)
  have hA1 : ∀ n ∈ A, 1 ≤ n := fun n hn ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.mul_le_mul hL (hf.one_le_of_mem hq)
  have hφ_mono : ∀ a ∈ A, ∀ b ∈ A, a < b → a / L < b / L := fun a ha b hb hab ↦ by
    obtain ⟨qa, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨qb, _, rfl⟩ := Finset.mem_image.1 hb
    rw [Nat.mul_div_cancel_left qa (by omega), Nat.mul_div_cancel_left qb (by omega)]
    exact (Nat.mul_lt_mul_left (by omega : 0 < L)).1 hab
  have hφ_pos : ∀ n ∈ A, 1 ≤ n / L := fun n hn ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    rw [Nat.mul_div_cancel_left q (by omega)]
    exact hf.one_le_of_mem hq
  have hφ_le : ∀ n ∈ A, n / L ≤ n := fun n _ ↦ Nat.div_le_self n L
  have hy_nn : ∀ n ∈ A, 0 ≤ y n := fun n _ ↦ by
    simp only [y]; split_ifs <;> [exact hx _; exact le_rfl]
  have hshift := tENorm_left_shift_le hA1 hφ_mono hφ_pos hφ_le hy_nn
  have hEq : (fun m ↦ ∑ n ∈ A, if m = n / L then y n else 0) = Tsirelson.restrict S x := by
    ext m
    simp only [restrict_apply]
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      have hLm : L * m ∈ A := Finset.mem_image.2 ⟨m, hm, rfl⟩
      rw [Finset.sum_eq_single (L * m)]
      · simp [y, Nat.mul_div_cancel_left m (by omega : 0 < L)]
      · intro n hn hne
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hn
        rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
        have hqm : m ≠ q := fun h ↦ hne (h ▸ rfl)
        simp [hqm]
      · intro h; exact absurd hLm h
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
      rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
      have hmq : m ≠ q := fun h ↦ hm (h ▸ hq)
      simp [hmq]
  rw [hEq] at hshift
  calc ENNReal.ofReal (∑ q ∈ S, f q * x q)
      = ∑ q ∈ S, ENNReal.ofReal (f q) * ‖Tsirelson.restrict S x q‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (hf.nonneg q) (hx q)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [ENNReal.ofReal_mul (hf.nonneg q), ← ofReal_norm, Real.norm_eq_abs]
        simp [restrict_apply, hq, abs_of_nonneg (hx q)]
    _ ≤ tENorm (Tsirelson.restrict S x) := hf.sum_le_tENorm _
    _ ≤ tENorm (Tsirelson.restrict A y) := hshift
    _ ≤ tENorm y := tENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp

private lemma tENorm_sqFunc_lt_top_one
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    tENorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)) < ⊤ := by
  have hpt (j : ℕ) :
      |Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)| ≤
        |∑ n ∈ A, ‖a n‖ * ‖u n j‖| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun n _ ↦ by positivity, ?_⟩
    have hsq : ∑ n ∈ A, (‖a n‖ * ‖u n j‖) ^ 2 ≤
        (∑ n ∈ A, ‖a n‖ * ‖u n j‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [norm_mul] using hsq
  have hsum_fin : tENorm (fun j ↦ ∑ n ∈ A, ‖a n‖ * ‖u n j‖) < ⊤ := by
    have hle : tENorm (fun j ↦ ∑ n ∈ A, ‖a n‖ * ‖u n j‖) ≤
        ∑ n ∈ A, ENNReal.ofReal ‖a n‖ * tENorm (fun j ↦ ‖u n j‖) := by
      refine (tENorm_finset_sum_le A fun n j ↦ ‖a n‖ * ‖u n j‖).trans
        (Finset.sum_le_sum fun n _ ↦ ?_)
      change tENorm (‖a n‖ • fun j ↦ ‖u n j‖) ≤ _
      have hsm : tENorm (‖a n‖ • fun j ↦ ‖u n j‖) =
          ‖‖a n‖‖ₑ * tENorm (fun j ↦ ‖u n j‖) := convexENorm_smul (p := 1) _ _
      rw [hsm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt hle (ENNReal.sum_lt_top.2 fun n _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tENorm_norm_lt_top_one (u n)))
  exact lt_of_le_of_lt (tENorm_mono hpt) hsum_fin

/-- If a predicate `P` captures at least `1 / 4` of the real-part biorthogonal mass of `u n`, then
the `P`-restriction of `‖u n ·‖` has `tNorm` at least `(4 * K)⁻¹`. -/
private lemma one_le_four_mul_K_tNorm_of_quarter_mass
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hu : u.IsNormalized)
    (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : (1 / 4 : ℝ) ≤ ∑' j, if P j then biorthRe u n j else 0) :
    1 ≤ (4 * (u.nnNormProjBound : ℝ)) * tNorm (fun j ↦ if P j then ‖u n j‖ else 0) := by
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  let v : ℕ → ℝ := fun j ↦ if P j then ‖u n j‖ else 0
  have hv_fin : tENorm v < ⊤ :=
    lt_of_le_of_lt (tENorm_mono fun j ↦ by simp only [v]; split_ifs <;> simp)
      (tENorm_norm_lt_top_one (u n))
  have hsumm : Summable fun j ↦ if P j then biorthRe u n j else 0 := by
    refine Summable.of_norm_bounded (g := biorthWeight1 u n)
      (summable_biorthWeight1_row u hu n) fun j ↦ ?_
    split_ifs
    · simpa [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
    · simp [biorthWeight1_nonneg]
  have hpartial (M : ℕ) :
      ∑ j ∈ Finset.range M, (if P j then biorthRe u n j else 0) ≤ K * tNorm v := by
    let S : Finset ℕ := (Finset.range M).filter P
    let y : TsirelsonSpace 𝕜 :=
      ∑ j ∈ S, (u n j) • TsirelsonConvexified.basisVec 𝕜 1 j
    have hsum_eq : ∑ j ∈ Finset.range M, (if P j then biorthRe u n j else 0) =
        RCLike.re (u.coord n y) := by
      rw [← Finset.sum_filter]
      simp only [y, map_sum, map_smul, smul_eq_mul, biorthRe_eq]
      rfl
    have hy_norm : ‖y‖ ≤ tNorm v := by
      rw [norm_eq_tNorm_one]
      refine tNorm_mono hv_fin fun j ↦ ?_
      have hcoord : y j = if j ∈ S then u n j else 0 := by
        simp only [y, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
          TsirelsonConvexified.basisVec_apply, Pi.single_apply]
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · intro h; exact absurd hj h
        · simp only [hj, ↓reduceIte]
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
            simp [hne]
      rw [hcoord]
      simp only [v]
      by_cases hj : j ∈ S
      · have hPj : P j := (Finset.mem_filter.1 hj).2
        simp [hj, hPj]
      · simp only [hj, ↓reduceIte, norm_zero, abs_zero]
        exact abs_nonneg _
    rw [hsum_eq]
    calc RCLike.re (u.coord n y)
        ≤ |RCLike.re (u.coord n y)| := le_abs_self _
      _ ≤ ‖u.coord n y‖ := RCLike.abs_re_le_norm _
      _ ≤ K * ‖y‖ := ((u.coord n).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu n) (norm_nonneg y))
      _ ≤ K * tNorm v := mul_le_mul_of_nonneg_left hy_norm (by positivity)
  have htsum_le : (∑' j, if P j then biorthRe u n j else 0) ≤ K * tNorm v :=
    le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)
  linarith

/-- **BCLT Lower Bound for `T`**: for every normalized unconditional Schauder basis `u` of
`TsirelsonSpace 𝕜`, there exists `C > 0` such that for every finite set `A` and scalars `a`,
`‖∑ n ∈ A, a n • e_{π n}‖ ≤ C * ‖∑ n ∈ A, a n • u n‖` along `π = permEquiv1 u`. -/
theorem bclt_one_lower_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) :
    ∃ C > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (permEquiv1 u n)‖ ≤
        C * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  obtain ⟨C_lm, hClm_pos, hlm⟩ := norm_le_latticeMax_trunc u hu
  set π := permEquiv1 u
  set m := medianIdx1 u
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set L : ℕ := 2 * countFactor1 u
  have hL1 : 1 ≤ L := by have := one_le_countFactor1 u; omega
  set B_dil : ℕ := max 5 L
  have hBdil1 : 1 ≤ B_dil := by omega
  have hBL : B_dil * L ≤ 2 ^ B_dil - 1 :=
    (Nat.mul_le_mul_left B_dil (le_max_right 5 L)).trans
      (sq_le_two_pow_sub_one_one (le_max_left 5 L))
  set r : ℕ := Nat.ceil ((8 * K * C_lm) ^ 2) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hsqrt_r_ge : 8 * K * C_lm ≤ Real.sqrt (r : ℝ) := by
    have hsq : (8 * K * C_lm) ^ 2 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [r]; push_cast; linarith)
    calc 8 * K * C_lm = Real.sqrt ((8 * K * C_lm) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt hsq
  set C_G : ℝ := ((countFactor1 u + 1 : ℕ) : ℝ) * K +
    6 * (B_dil : ℝ) * (4 * K) * Real.sqrt (r : ℝ) * (4 * K)
  have hCG_pos : 0 < C_G := by positivity
  -- Strong induction on `k = A.card`.
  have hind : ∀ (k : ℕ) (A : Finset ℕ), A.card ≤ k → ∀ (a : ℕ → 𝕜),
      ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (π n)‖ ≤
        (2 * C_G) * ‖∑ n ∈ A, a n • u n‖ := by
    intro k
    induction k with
    | zero =>
      intro A hA0 a
      have hA : A = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hA0)
      subst hA; simp
    | succ k ih =>
      intro A hAk a
      rw [norm_sum_basisVec_perm_eq_tNorm_one π A a]
      set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, a n • u n
      let c (j : ℕ) : ℝ := if π.symm j ∈ A then ‖a (π.symm j)‖ else 0
      have hc_nn (j : ℕ) : 0 ≤ c j := by simp only [c]; split_ifs <;> positivity
      -- For each coordinate `j`, pick the top `min r A.card` entries in `A`.
      have htop_ex (j : ℕ) :=
        exists_subset_top_values A (fun n ↦ ‖a n‖ * ‖u n j‖) r
      choose topR htop_sub htop_card htop_dom using htop_ex
      let Q_top (n j : ℕ) : Prop := m n ≤ j ∧ n ∈ topR j
      let Q_tail (n j : ℕ) : Prop := m n ≤ j ∧ n ∉ topR j
      let G : Finset ℕ := A.filter fun n ↦
        (1 / 4 : ℝ) ≤ ∑' j, if Q_top n j then biorthRe u n j else 0
      let B : Finset ℕ := A \ G
      have hG_sub : G ⊆ A := Finset.filter_subset _ A
      have hB_sub : B ⊆ A := Finset.sdiff_subset
      -- Bound `‖∑ n ∈ B, a n • u n‖ ≤ (1 / 2) * ‖x‖`.
      have hxB_le : ‖∑ n ∈ B, a n • u n‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
        have hB_mass (n : ℕ) (hn : n ∈ B) :
            (1 / 4 : ℝ) ≤ ∑' j, if Q_tail n j then biorthRe u n j else 0 := by
          have hnA : n ∈ A := (Finset.mem_sdiff.1 hn).1
          have hnotG : ¬ ((1 / 4 : ℝ) ≤ ∑' j, if Q_top n j then biorthRe u n j else 0) :=
            fun h ↦ (Finset.mem_sdiff.1 hn).2 (Finset.mem_filter.2 ⟨hnA, h⟩)
          have hsumm_top : Summable fun j ↦ if Q_top n j then biorthRe u n j else 0 :=
            Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
              split_ifs
              · simpa [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
              · simp [biorthWeight1_nonneg]
          have hsumm_tail : Summable fun j ↦ if Q_tail n j then biorthRe u n j else 0 :=
            Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
              split_ifs
              · simpa [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
              · simp [biorthWeight1_nonneg]
          have hsplit_j (j : ℕ) :
              (if m n ≤ j then biorthRe u n j else 0) =
                (if Q_top n j then biorthRe u n j else 0) +
                  (if Q_tail n j then biorthRe u n j else 0) := by
            by_cases hm : m n ≤ j <;> by_cases ht : n ∈ topR j <;> simp [Q_top, Q_tail, hm, ht]
          have hhalf := half_le_tsum_biorthRe_tail u hu (le_refl (m n))
          have htsum_eq : (∑' j, if m n ≤ j then biorthRe u n j else 0) =
              (∑' j, if Q_top n j then biorthRe u n j else 0) +
                (∑' j, if Q_tail n j then biorthRe u n j else 0) := by
            rw [← hsumm_top.tsum_add hsumm_tail]
            exact tsum_congr hsplit_j
          linarith
        have hlm_B := hlm B a Q_tail hB_mass
        have hlat_le (j : ℕ) :
            latticeMaxFun B a u Q_tail j ≤
              (Real.sqrt (r : ℝ))⁻¹ * Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2) := by
          rw [latticeMaxFun_eq]
          set rhs : ℝ := (Real.sqrt (r : ℝ))⁻¹ * Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)
          have hrhs_nn : 0 ≤ rhs := by positivity
          change ((B.sup fun n ↦ if Q_tail n j then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ) ≤ rhs
          suffices hsup :
              (B.sup fun n ↦ if Q_tail n j then ‖a n‖₊ * ‖u n j‖₊ else 0) ≤
                (⟨rhs, hrhs_nn⟩ : ℝ≥0) from hsup
          refine Finset.sup_le fun n hn ↦ ?_
          change ((if Q_tail n j then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ) ≤ rhs
          split_ifs with hq
          · push_cast
            have hnA : n ∈ A := hB_sub hn
            have hn_sdiff : n ∈ A \ topR j := Finset.mem_sdiff.2 ⟨hnA, hq.2⟩
            have htop_lt : (topR j).card < A.card := by
              have hsub := htop_sub j
              have hssub : topR j ⊂ A := Finset.ssubset_iff_subset_ne.2
                ⟨hsub, fun hEq ↦ hq.2 (hEq ▸ hnA)⟩
              exact Finset.card_lt_card hssub
            have hcard_r : (topR j).card = r := by
              have hmin := htop_card j
              omega
            have hsq_le :
                (r : ℝ) * (‖a n‖ * ‖u n j‖) ^ 2 ≤ ∑ i ∈ A, ‖a i * u i j‖ ^ 2 := by
              calc (r : ℝ) * (‖a n‖ * ‖u n j‖) ^ 2
                  = ∑ _i ∈ topR j, (‖a n‖ * ‖u n j‖) ^ 2 := by simp [hcard_r]
                _ ≤ ∑ i ∈ topR j, (‖a i‖ * ‖u i j‖) ^ 2 :=
                    Finset.sum_le_sum fun i hi ↦
                      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                        (htop_dom j i hi n hn_sdiff) 2
                _ = ∑ i ∈ topR j, ‖a i * u i j‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
                    rw [norm_mul]
                _ ≤ ∑ i ∈ A, ‖a i * u i j‖ ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (htop_sub j) fun _ _ _ ↦ sq_nonneg _
            have hrt_le := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_mul hr_real_pos.le,
              Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hrt_le
            dsimp only [rhs]
            rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.2 hr_real_pos)]
            exact hrt_le
          · simpa using hrhs_nn
        have hsq_fin : tENorm ((Real.sqrt (r : ℝ))⁻¹ •
            fun j ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)) < ⊤ := by
          rw [show tENorm ((Real.sqrt (r : ℝ))⁻¹ • _) =
            ‖(Real.sqrt (r : ℝ))⁻¹‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _]
          exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sqFunc_lt_top_one u A a)
        have htNorm_lat :
            tNorm (latticeMaxFun B a u Q_tail) ≤
              (Real.sqrt (r : ℝ))⁻¹ * (4 * K * ‖x‖) := by
          calc tNorm (latticeMaxFun B a u Q_tail)
              ≤ tNorm ((Real.sqrt (r : ℝ))⁻¹ •
                  fun j ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)) :=
                tNorm_mono hsq_fin fun j ↦ by
                  rw [abs_of_nonneg (latticeMaxFun_nonneg B a u Q_tail j),
                    Pi.smul_apply, smul_eq_mul,
                    abs_of_nonneg (by positivity)]
                  exact hlat_le j
            _ = (Real.sqrt (r : ℝ))⁻¹ *
                  tNorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n j‖ ^ 2)) := by
                rw [tNorm_smul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hr_real_pos))]
            _ ≤ (Real.sqrt (r : ℝ))⁻¹ * (4 * K * ‖x‖) :=
                mul_le_mul_of_nonneg_left (tNorm_sqFunc_le_one u A a) (by positivity)
        have hcoef : C_lm * ((Real.sqrt (r : ℝ))⁻¹ * (4 * K)) ≤ 1 / 2 := by
          have hr_p : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr_real_pos
          rw [show C_lm * ((Real.sqrt (r : ℝ))⁻¹ * (4 * K)) =
            (4 * K * C_lm) / Real.sqrt (r : ℝ) by ring, div_le_iff₀ hr_p]
          linarith
        calc ‖∑ n ∈ B, a n • u n‖
            ≤ C_lm * tNorm (latticeMaxFun B a u Q_tail) := hlm_B
          _ ≤ C_lm * ((Real.sqrt (r : ℝ))⁻¹ * (4 * K * ‖x‖)) :=
              mul_le_mul_of_nonneg_left htNorm_lat hClm_pos.le
          _ = (C_lm * ((Real.sqrt (r : ℝ))⁻¹ * (4 * K))) * ‖x‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)
      -- Handle `G = ∅` (`B = A` forces `x = 0`).
      by_cases hG_empty : G = ∅
      · have hBA : B = A := by simp [B, hG_empty]
        rw [hBA] at hxB_le
        have hx0 : x = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg x])
        have ha0 (n : ℕ) (hn : n ∈ A) : a n = 0 := by
          have hcoord : u.coord n x = a n := by
            simp only [x, map_sum, map_smul, smul_eq_mul]
            rw [Finset.sum_eq_single n]
            · simp [u.ortho]
            · intro i _ hni; simp [u.ortho, hni]
            · intro h; exact absurd hn h
          rw [← hcoord, hx0, map_zero]
        have hc0 : (fun j ↦ if π.symm j ∈ A then ‖a (π.symm j)‖ else 0) = 0 := by
          ext j; split_ifs with hj
          · simp [ha0 _ hj]
          · rfl
        rw [hc0, tNorm_zero]
        positivity
      -- Nonempty `G`: bound `G` via `MPlus` + dilation, then use IH on `B`.
      have hG_ne : G.Nonempty := Finset.ne_empty_iff_nonempty.1 hG_empty
      have hG_bound : tNorm (Tsirelson.restrict (G.image π) c) ≤ C_G * ‖x‖ := by
        let G_bad : Finset ℕ := G.filter fun n ↦ π n = 0 ∨ m n = 0
        let G_good : Finset ℕ := G.filter fun n ↦ 1 ≤ π n ∧ 1 ≤ m n
        let s_bad : Finset ℕ := G_bad.image π
        let s_good : Finset ℕ := G_good.image π
        have hsplit_G :
            tNorm (Tsirelson.restrict (G.image π) c) ≤
              tNorm (Tsirelson.restrict s_bad c) + tNorm (Tsirelson.restrict s_good c) := by
          have hfin_add : tENorm (Tsirelson.restrict s_bad c + Tsirelson.restrict s_good c) < ⊤ :=
            lt_of_le_of_lt (tENorm_add_le _ _)
              (ENNReal.add_lt_top.2 ⟨tENorm_restrict_lt_top _ _, tENorm_restrict_lt_top _ _⟩)
          refine (tNorm_mono hfin_add fun j ↦ ?_).trans
            (tNorm_add_le (tENorm_restrict_lt_top _ _) (tENorm_restrict_lt_top _ _))
          have hnn_b : 0 ≤ Tsirelson.restrict s_bad c j := by
            simp only [restrict_apply]; split_ifs <;> [exact hc_nn j; exact le_rfl]
          have hnn_g : 0 ≤ Tsirelson.restrict s_good c j := by
            simp only [restrict_apply]; split_ifs <;> [exact hc_nn j; exact le_rfl]
          have hnn_G : 0 ≤ Tsirelson.restrict (G.image π) c j := by
            simp only [restrict_apply]; split_ifs <;> [exact hc_nn j; exact le_rfl]
          rw [abs_of_nonneg hnn_G, Pi.add_apply, abs_of_nonneg (add_nonneg hnn_b hnn_g)]
          by_cases hj : j ∈ G.image π
          · obtain ⟨n, hnG, rfl⟩ := Finset.mem_image.1 hj
            have hG_eq : Tsirelson.restrict (G.image π) c (π n) = c (π n) := by
              simp [restrict_apply, hj]
            rw [hG_eq]
            by_cases hbad : π n = 0 ∨ m n = 0
            · have hmem : π n ∈ s_bad :=
                Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨hnG, hbad⟩, rfl⟩
              have hb_eq : Tsirelson.restrict s_bad c (π n) = c (π n) := by
                simp [restrict_apply, hmem]
              linarith
            · push Not at hbad
              have hgood : 1 ≤ π n ∧ 1 ≤ m n := by omega
              have hmem : π n ∈ s_good :=
                Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨hnG, hgood⟩, rfl⟩
              have hg_eq : Tsirelson.restrict s_good c (π n) = c (π n) := by
                simp [restrict_apply, hmem]
              linarith
          · have h0 : Tsirelson.restrict (G.image π) c j = 0 := by simp [restrict_apply, hj]
            linarith
        have ha_le (n : ℕ) (hn : n ∈ A) : ‖a n‖ ≤ K * ‖x‖ := by
          have hcoord : u.coord n x = a n := by
            simp only [x, map_sum, map_smul, smul_eq_mul]
            rw [Finset.sum_eq_single n]
            · simp [u.ortho]
            · intro i _ hni; simp [u.ortho, hni]
            · intro h; exact absurd hn h
          rw [← hcoord]
          exact ((u.coord n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu n) (norm_nonneg x))
        have hbad_card : G_bad.card ≤ countFactor1 u + 1 := by
          have hsub : G_bad ⊆ insert (π.symm 0) (G.filter fun n ↦ m n = 0) := by
            intro n hn
            rcases (Finset.mem_filter.1 hn).2 with h0 | hm0
            · exact Finset.mem_insert.2 (Or.inl (by rw [← h0]; simp))
            · exact Finset.mem_insert.2
                (Or.inr (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1, hm0⟩))
          have hm0_card : (G.filter fun n ↦ m n = 0).card ≤ countFactor1 u := by
            simpa using card_medianIdx1_le u 0 (G.filter fun n ↦ m n = 0)
              (fun n hn ↦ (Finset.mem_filter.1 hn).2.le)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        have hbad_bound :
            tNorm (Tsirelson.restrict s_bad c) ≤
              ((countFactor1 u + 1 : ℕ) : ℝ) * K * ‖x‖ := by
          have hsum_eq : Tsirelson.restrict s_bad c =
              fun j ↦ ∑ i ∈ s_bad, (Pi.single i (c i) : ℕ → ℝ) j := by
            ext j; simp only [restrict_apply, Pi.single_apply]
            by_cases hj : j ∈ s_bad
            · simp only [hj, ↓reduceIte]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij.symm]
              · intro h; exact absurd hj h
            · simp only [hj, ↓reduceIte]
              exact (Finset.sum_eq_zero fun i hi ↦ by
                simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]).symm
          rw [hsum_eq]
          calc tNorm (fun j ↦ ∑ i ∈ s_bad, (Pi.single i (c i) : ℕ → ℝ) j)
              ≤ ∑ i ∈ s_bad, tNorm (Pi.single i (c i) : ℕ → ℝ) :=
                tNorm_finset_sum_le s_bad fun i _ ↦ by
                  rw [tENorm_single]; exact ENNReal.ofReal_lt_top
            _ = ∑ i ∈ s_bad, c i := Finset.sum_congr rfl fun i _ ↦ by
                rw [tNorm_single, abs_of_nonneg (hc_nn i)]
            _ = ∑ n ∈ G_bad, ‖a n‖ := by
                rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
                exact Finset.sum_congr rfl fun n hn ↦ by
                  simp [c, hG_sub (Finset.mem_filter.1 hn).1]
            _ ≤ ∑ _n ∈ G_bad, K * ‖x‖ := Finset.sum_le_sum fun n hn ↦
                ha_le n (hG_sub (Finset.mem_filter.1 hn).1)
            _ = (G_bad.card : ℝ) * (K * ‖x‖) := by simp
            _ ≤ ((countFactor1 u + 1 : ℕ) : ℝ) * (K * ‖x‖) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
            _ = ((countFactor1 u + 1 : ℕ) : ℝ) * K * ‖x‖ := by ring
        -- Bound `s_good` via `tENorm_le_modENorm_sum_of_right_supported` + dilation.
        have hs_good_pos : ∀ j ∈ s_good, 1 ≤ j := fun j hj ↦ by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
          exact (Finset.mem_filter.1 hn).2.1
        have hs_good_mpos : ∀ j ∈ s_good, 1 ≤ m (π.symm j) := fun j hj ↦ by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
          simpa using (Finset.mem_filter.1 hn).2.2
        have hs_good_G : ∀ j ∈ s_good, π.symm j ∈ G := fun j hj ↦ by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
          simpa using (Finset.mem_filter.1 hn).1
        let v0 (j q : ℕ) : ℝ :=
          (4 * K) * (if Q_top (π.symm j) q then ‖u (π.symm j) q‖ else 0)
        let v (j t : ℕ) : ℝ := if L ∣ t then v0 j (t / L) else 0
        have hv0_nn (j q : ℕ) : 0 ≤ v0 j q := by simp only [v0]; split_ifs <;> positivity
        have hv_nn (j : ℕ) (_ : j ∈ s_good) (t : ℕ) : 0 ≤ v j t := by
          simp only [v]; split_ifs <;> [exact hv0_nn j _; exact le_rfl]
        have hv_supp (j : ℕ) (hj : j ∈ s_good) (t : ℕ) (ht : t < j) : v j t = 0 := by
          simp only [v]
          split_ifs with hdiv
          · obtain ⟨q, rfl⟩ := hdiv
            rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
            have hm1 : 1 ≤ m (π.symm j) := hs_good_mpos j hj
            have hadd : j + 1 ≤ countFactor1 u * (m (π.symm j) + 1) := by
              simpa [π, m] using permEquiv1_add_one_le u (π.symm j)
            have hj_le : j ≤ L * m (π.symm j) := by
              have : m (π.symm j) + 1 ≤ 2 * m (π.symm j) := by omega
              calc j ≤ j + 1 := Nat.le_succ j
                _ ≤ countFactor1 u * (m (π.symm j) + 1) := hadd
                _ ≤ countFactor1 u * (2 * m (π.symm j)) := Nat.mul_le_mul_left _ this
                _ = L * m (π.symm j) := by dsimp only [L]; ring
            have hq_lt : q < m (π.symm j) := by
              by_contra hge; push Not at hge
              have : L * m (π.symm j) ≤ L * q := Nat.mul_le_mul_left L hge
              omega
            simp [v0, Q_top, not_le.2 hq_lt]
          · rfl
        have hv_norm (j : ℕ) (hj : j ∈ s_good) : 1 ≤ modENorm (v j) := by
          have hmass : (1 / 4 : ℝ) ≤
              ∑' q, if Q_top (π.symm j) q then biorthRe u (π.symm j) q else 0 :=
            (Finset.mem_filter.1 (hs_good_G j hj)).2
          have hlb := one_le_four_mul_K_tNorm_of_quarter_mass u hu (π.symm j)
            (Q_top (π.symm j)) hmass
          let baseJ : ℕ → ℝ := fun q ↦ if Q_top (π.symm j) q then ‖u (π.symm j) q‖ else 0
          have hv0_fin : tENorm (v0 j) < ⊤ := by
            have hsub : tENorm baseJ < ⊤ :=
              lt_of_le_of_lt (tENorm_mono fun q ↦ by simp only [baseJ]; split_ifs <;> simp)
                (tENorm_norm_lt_top_one (u (π.symm j)))
            change tENorm ((4 * K) • baseJ) < ⊤
            have hsm : tENorm ((4 * K) • baseJ) = ‖4 * K‖ₑ * tENorm baseJ :=
              convexENorm_smul (p := 1) _ _
            rw [hsm]
            exact ENNReal.mul_lt_top eNorm_lt_top hsub
          have h1_le_tNorm : 1 ≤ tNorm (v0 j) := by
            change 1 ≤ tNorm ((4 * K) • baseJ)
            rw [tNorm_smul, abs_of_pos (by positivity : (0 : ℝ) < 4 * K)]
            exact hlb
          have h1_le_tENorm : 1 ≤ tENorm (v0 j) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hv0_fin.ne]
            exact ENNReal.ofReal_le_ofReal h1_le_tNorm
          have hv0_0 : v0 j 0 = 0 := by
            have hm1 := hs_good_mpos j hj
            simp [v0, Q_top, show ¬ m (π.symm j) ≤ 0 by omega]
          exact h1_le_tENorm.trans
            ((tENorm_le_tENorm_dilate_one hL1 hv0_0 (hv0_nn j)).trans (tENorm_le_modENorm (v j)))
        let W0 (q : ℕ) : ℝ := ∑ j ∈ s_good, c j * v0 j q
        have hW0_0 : W0 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hm1 := hs_good_mpos j hj
          simp [v0, Q_top, show ¬ m (π.symm j) ≤ 0 by omega]
        have hW0_nn (q : ℕ) : 0 ≤ W0 q :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nn j) (hv0_nn j q)
        have hsum_v_eq : (fun t ↦ ∑ j ∈ s_good, c j * v j t) =
            fun t ↦ if L ∣ t then W0 (t / L) else 0 := by
          ext t; simp only [v, W0]; split_ifs <;> simp
        have hW0_le (q : ℕ) :
            W0 q ≤
              (4 * K) * Real.sqrt (r : ℝ) * Real.sqrt (∑ n ∈ A, ‖a n * u n q‖ ^ 2) := by
          let S_q : Finset ℕ := G_good.filter fun n ↦ Q_top n q
          have hSq_sub_top : S_q ⊆ topR q := fun n hn ↦ (Finset.mem_filter.1 hn).2.2
          have hSq_sub_A : S_q ⊆ A :=
            (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hG_sub)
          have hSq_card : S_q.card ≤ r :=
            (Finset.card_le_card hSq_sub_top).trans ((htop_card q).le.trans (min_le_left _ _))
          have hW0_eq : W0 q = (4 * K) * ∑ n ∈ S_q, ‖a n * u n q‖ := by
            dsimp only [W0, v0]
            rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
            have h1 : ∑ n ∈ G_good,
                c (π n) *
                  (4 * K * if Q_top (π.symm (π n)) q then ‖u (π.symm (π n)) q‖ else 0) =
                (4 * K) * ∑ n ∈ G_good, if Q_top n q then ‖a n * u n q‖ else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hnA : n ∈ A := hG_sub (Finset.mem_filter.1 hn).1
              simp only [Equiv.symm_apply_apply, c, hnA, ↓reduceIte, norm_mul]
              split_ifs <;> ring
            rw [h1, ← Finset.sum_filter]
          rw [hW0_eq, mul_assoc (4 * K)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 4 * K)
          have hcs : (∑ n ∈ S_q, ‖a n * u n q‖) ^ 2 ≤
              (S_q.card : ℝ) * ∑ n ∈ S_q, ‖a n * u n q‖ ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq S_q
              (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n * u n q‖)
          have hsq :
              (∑ n ∈ S_q, ‖a n * u n q‖) ^ 2 ≤ (r : ℝ) * ∑ n ∈ A, ‖a n * u n q‖ ^ 2 := by
            calc (∑ n ∈ S_q, ‖a n * u n q‖) ^ 2
                ≤ (S_q.card : ℝ) * ∑ n ∈ S_q, ‖a n * u n q‖ ^ 2 := hcs
              _ ≤ (r : ℝ) * ∑ n ∈ S_q, ‖a n * u n q‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSq_card)
                    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              _ ≤ (r : ℝ) * ∑ n ∈ A, ‖a n * u n q‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hSq_sub_A fun _ _ _ ↦ sq_nonneg _)
                    hr_real_pos.le
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            Real.sqrt_mul hr_real_pos.le] at hrt
        have hgood_enorm :
            tENorm (Tsirelson.restrict s_good c) ≤
              ENNReal.ofReal
                (6 * (B_dil : ℝ) * (4 * K) * Real.sqrt (r : ℝ) * (4 * K) * ‖x‖) := by
          have hsq_bound := tNorm_sqFunc_le_one u A a
          have hsq_fin := tENorm_sqFunc_lt_top_one u A a
          have hsq_enorm : tENorm (fun q ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n q‖ ^ 2)) ≤
              ENNReal.ofReal (4 * K * ‖x‖) := by
            rw [← ENNReal.ofReal_toReal hsq_fin.ne]
            exact ENNReal.ofReal_le_ofReal hsq_bound
          set α : ℝ := (4 * K) * Real.sqrt (r : ℝ)
          have hα_pos : 0 < α := by positivity
          let sqF : ℕ → ℝ := fun q ↦ Real.sqrt (∑ n ∈ A, ‖a n * u n q‖ ^ 2)
          have hW0_enorm : tENorm W0 ≤ ENNReal.ofReal (α * (4 * K * ‖x‖)) := by
            calc tENorm W0
                ≤ tENorm (α • sqF) :=
                  tENorm_mono fun q ↦ by
                    simp only [Pi.smul_apply, smul_eq_mul, sqF]
                    rw [abs_of_nonneg (hW0_nn q),
                      abs_of_nonneg (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))]
                    exact hW0_le q
              _ = ENNReal.ofReal α * tENorm sqF := by
                  have hsm : tENorm (α • sqF) = ‖α‖ₑ * tENorm sqF :=
                    convexENorm_smul (p := 1) _ _
                  rw [hsm, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hα_pos]
              _ ≤ ENNReal.ofReal α * ENNReal.ofReal (4 * K * ‖x‖) :=
                  mul_le_mul_right hsq_enorm _
              _ = ENNReal.ofReal (α * (4 * K * ‖x‖)) := (ENNReal.ofReal_mul hα_pos.le).symm
          calc tENorm (Tsirelson.restrict s_good c)
              ≤ modENorm (fun t ↦ ∑ j ∈ s_good, c j * v j t) :=
                tENorm_le_modENorm_sum_of_right_supported hs_good_pos hv_nn hv_supp hv_norm hc_nn
            _ ≤ 6 * tENorm (fun t ↦ ∑ j ∈ s_good, c j * v j t) :=
                modENorm_le_six_mul_tENorm _
            _ = 6 * tENorm (fun t ↦ if L ∣ t then W0 (t / L) else 0) := by rw [hsum_v_eq]
            _ ≤ 6 * ((B_dil : ℝ≥0∞) * tENorm W0) :=
                mul_le_mul_right (tENorm_dilation_le hL1 hBdil1 hBL hW0_0 hW0_nn) _
            _ ≤ 6 * ((B_dil : ℝ≥0∞) * ENNReal.ofReal (α * (4 * K * ‖x‖))) :=
                mul_le_mul_right (mul_le_mul_right hW0_enorm _) _
            _ = ENNReal.ofReal
                  (6 * (B_dil : ℝ) * (4 * K) * Real.sqrt (r : ℝ) * (4 * K) * ‖x‖) := by
                rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
                  show (B_dil : ℝ≥0∞) = ENNReal.ofReal (B_dil : ℝ) by simp,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg B_dil),
                  ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; dsimp only [α]; ring
        have hgood_bound :
            tNorm (Tsirelson.restrict s_good c) ≤
              6 * (B_dil : ℝ) * (4 * K) * Real.sqrt (r : ℝ) * (4 * K) * ‖x‖ := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgood_enorm
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        calc tNorm (Tsirelson.restrict (G.image π) c)
            ≤ tNorm (Tsirelson.restrict s_bad c) + tNorm (Tsirelson.restrict s_good c) := hsplit_G
          _ ≤ ((countFactor1 u + 1 : ℕ) : ℝ) * K * ‖x‖ +
                6 * (B_dil : ℝ) * (4 * K) * Real.sqrt (r : ℝ) * (4 * K) * ‖x‖ :=
              add_le_add hbad_bound hgood_bound
          _ = C_G * ‖x‖ := by dsimp only [C_G]; ring
      -- Apply the induction hypothesis to `B` (`B.card ≤ k`).
      have hB_card_le : B.card ≤ k := by
        have hG_pos : 0 < G.card := Finset.Nonempty.card_pos hG_ne
        have hsum_card : B.card + G.card = A.card := Finset.card_sdiff_add_card_eq_card hG_sub
        omega
      have hB_ih := ih B hB_card_le a
      rw [norm_sum_basisVec_perm_eq_tNorm_one π B a] at hB_ih
      have hB_eq : (fun j ↦ if π.symm j ∈ B then ‖a (π.symm j)‖ else 0) =
          Tsirelson.restrict (B.image π) c := by
        ext j; simp only [restrict_apply, c]
        by_cases hj : π.symm j ∈ B
        · have hjA : π.symm j ∈ A := hB_sub hj
          have hjI : j ∈ B.image π := Finset.mem_image.2 ⟨π.symm j, hj, by simp⟩
          simp [hj, hjA, hjI]
        · have hjI : j ∉ B.image π := fun h ↦ by
            obtain ⟨n, hn, hEq⟩ := Finset.mem_image.1 h
            exact hj (hEq ▸ by simpa using hn)
          simp [hj, hjI]
      rw [hB_eq] at hB_ih
      have hB_bound : tNorm (Tsirelson.restrict (B.image π) c) ≤ C_G * ‖x‖ := by
        calc tNorm (Tsirelson.restrict (B.image π) c)
            ≤ (2 * C_G) * ‖∑ n ∈ B, a n • u n‖ := hB_ih
          _ ≤ (2 * C_G) * ((1 / 2 : ℝ) * ‖x‖) :=
              mul_le_mul_of_nonneg_left hxB_le (by positivity)
          _ = C_G * ‖x‖ := by ring
      -- Combine `G` and `B` to bound `tNorm c`.
      have hfin_GB :
          tENorm (Tsirelson.restrict (G.image π) c + Tsirelson.restrict (B.image π) c) < ⊤ :=
        lt_of_le_of_lt (tENorm_add_le _ _)
          (ENNReal.add_lt_top.2 ⟨tENorm_restrict_lt_top _ _, tENorm_restrict_lt_top _ _⟩)
      have hc_le_GB : tNorm c ≤
          tNorm (Tsirelson.restrict (G.image π) c) +
            tNorm (Tsirelson.restrict (B.image π) c) := by
        refine (tNorm_mono hfin_GB fun j ↦ ?_).trans
          (tNorm_add_le (tENorm_restrict_lt_top _ _) (tENorm_restrict_lt_top _ _))
        have hnnG : 0 ≤ Tsirelson.restrict (G.image π) c j := by
          simp only [restrict_apply]; split_ifs <;> [exact hc_nn j; exact le_rfl]
        have hnnB : 0 ≤ Tsirelson.restrict (B.image π) c j := by
          simp only [restrict_apply]; split_ifs <;> [exact hc_nn j; exact le_rfl]
        rw [abs_of_nonneg (hc_nn j), Pi.add_apply, abs_of_nonneg (add_nonneg hnnG hnnB)]
        by_cases hjA : π.symm j ∈ A
        · by_cases hjG : π.symm j ∈ G
          · have hmem : j ∈ G.image π := Finset.mem_image.2 ⟨π.symm j, hjG, by simp⟩
            have hEq : Tsirelson.restrict (G.image π) c j = c j := by simp [restrict_apply, hmem]
            linarith
          · have hjB : π.symm j ∈ B := Finset.mem_sdiff.2 ⟨hjA, hjG⟩
            have hmem : j ∈ B.image π := Finset.mem_image.2 ⟨π.symm j, hjB, by simp⟩
            have hEq : Tsirelson.restrict (B.image π) c j = c j := by simp [restrict_apply, hmem]
            linarith
        · have hc0 : c j = 0 := by simp [c, hjA]
          linarith
      calc tNorm c
          ≤ tNorm (Tsirelson.restrict (G.image π) c) +
              tNorm (Tsirelson.restrict (B.image π) c) := hc_le_GB
        _ ≤ C_G * ‖x‖ + C_G * ‖x‖ := add_le_add hG_bound hB_bound
        _ = (2 * C_G) * ‖x‖ := by ring
  exact ⟨2 * C_G, by positivity, fun A a ↦ hind A.card A le_rfl a⟩

end OneLower

end PaperLib.TsirelsonOne
