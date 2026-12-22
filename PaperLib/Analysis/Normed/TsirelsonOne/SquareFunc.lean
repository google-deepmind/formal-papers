module

public import PaperLib.Analysis.Normed.TsirelsonOne.Ordering
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lattice Maximum and Square-Function Bounds in `TsirelsonSpace 𝕜`

Helper definitions (`latticeMaxFun`, `tENorm_finset_sum_le`) and two-sided square-function
-/

public section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal InnerProductSpace

open Tsirelson

namespace PaperLib.TsirelsonOne

section SquareFunc

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `Q`-truncated lattice maximum coordinate function
`j ↦ max_{n ∈ A, Q n j} ‖a n‖ * ‖u n j‖` (zero when `A = ∅`). -/
@[expose] noncomputable def latticeMaxFun (A : Finset ℕ) (a : ℕ → 𝕜)
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)] (j : ℕ) : ℝ :=
  ((A.sup fun n ↦ if Q n j then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ)

/-- Definitional equation for `latticeMaxFun`. -/
theorem latticeMaxFun_eq (A : Finset ℕ) (a : ℕ → 𝕜)
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)] (j : ℕ) :
    latticeMaxFun A a u Q j =
      ((A.sup fun n ↦ if Q n j then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ) := rfl

@[simp]
theorem latticeMaxFun_nonneg (A : Finset ℕ) (a : ℕ → 𝕜)
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)] (j : ℕ) :
    0 ≤ latticeMaxFun A a u Q j :=
  NNReal.coe_nonneg _

theorem mul_norm_le_latticeMaxFun {A : Finset ℕ} {a : ℕ → 𝕜}
    {u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)}
    {Q : ℕ → ℕ → Prop} [∀ n j, Decidable (Q n j)] {n j : ℕ} (hn : n ∈ A) (hQ : Q n j) :
    ‖a n‖ * ‖u n j‖ ≤ latticeMaxFun A a u Q j := by
  have hle : ‖a n‖₊ * ‖u n j‖₊ ≤
      A.sup fun m ↦ if Q m j then ‖a m‖₊ * ‖u m j‖₊ else 0 := by
    have h1 := Finset.le_sup (f := fun m ↦ if Q m j then ‖a m‖₊ * ‖u m j‖₊ else 0) hn
    simpa only [hQ, ↓reduceIte] using h1
  exact_mod_cast hle

theorem tENorm_latticeMaxFun_lt_top (A : Finset ℕ) (a : ℕ → 𝕜)
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)] :
    tENorm (latticeMaxFun A a u Q) < ⊤ := by
  have hpt (j : ℕ) : |latticeMaxFun A a u Q j| ≤ |∑ n ∈ A, ‖a n‖ * ‖u n j‖| := by
    rw [abs_of_nonneg (latticeMaxFun_nonneg A a u Q j),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hnn : (A.sup fun n ↦ if Q n j then ‖a n‖₊ * ‖u n j‖₊ else 0) ≤
        ∑ n ∈ A, ‖a n‖₊ * ‖u n j‖₊ :=
      Finset.sup_le fun n hn ↦ by
        split_ifs
        · exact Finset.single_le_sum (f := fun n ↦ ‖a n‖₊ * ‖u n j‖₊) (fun _ _ ↦ bot_le) hn
        · exact bot_le
    unfold latticeMaxFun
    simpa only [NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm] using NNReal.coe_le_coe.2 hnn
  have hsum_fin : tENorm (fun j ↦ ∑ n ∈ A, ‖a n‖ * ‖u n j‖) < ⊤ := by
    have hle : tENorm (fun j ↦ ∑ n ∈ A, ‖a n‖ * ‖u n j‖) ≤
        ∑ n ∈ A, ENNReal.ofReal ‖a n‖ * tENorm (fun j ↦ ‖u n j‖) := by
      refine (tENorm_finset_sum_le A (fun n j ↦ ‖a n‖ * ‖u n j‖)).trans
        (Finset.sum_le_sum fun n _ ↦ ?_)
      change tENorm (‖a n‖ • fun j ↦ ‖u n j‖) ≤ _
      rw [show tENorm (‖a n‖ • fun j ↦ ‖u n j‖) = ‖‖a n‖‖ₑ * tENorm (fun j ↦ ‖u n j‖) from
        convexENorm_smul (p := 1) _ _, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt hle (ENNReal.sum_lt_top.2 fun n _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tENorm_norm_lt_top_one (u n)))
  exact lt_of_le_of_lt (tENorm_mono hpt) hsum_fin

/-- Square-function upper bound in `TsirelsonSpace 𝕜`:
`tNorm (fun j ↦ √(∑ n ∈ A, ‖b n * u n j‖ ^ 2)) ≤ 4 * K * ‖∑ n ∈ A, b n • u n‖`. -/
theorem tNorm_sqFunc_le_one (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (A : Finset ℕ) (b : ℕ → 𝕜) :
    tNorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)) ≤
      4 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, b n • u n‖ := by
  classical
  set K : ℝ := (u.nnNormProjBound : ℝ)
  set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, b n • u n
  set N : ℕ := Fintype.card (A → Bool)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := A → Bool)
  let sVec (ε : A → Bool) : TsirelsonSpace 𝕜 :=
    ∑ i : A, (boolSgn (ε i) : 𝕜) • b i.val • u i.val
  have hsVec_le (ε : A → Bool) : ‖sVec ε‖ ≤ 2 * K * ‖x‖ :=
    norm_signed_sum_le_one u A b ε
  have hpt (j : ℕ) : Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2) ≤
      (2 / (N : ℝ)) * ∑ ε : A → Bool, ‖sVec ε j‖ := by
    have hkh := (radAvg_norm_khintchine_bounds A (fun i : A ↦ b i.val * u i.val j)).2
    have hsum_eq : ∑ n ∈ A, ‖b n * u n j‖ ^ 2 = ∑ i : A, ‖b i.val * u i.val j‖ ^ 2 :=
      (Finset.sum_coe_sort A (fun n ↦ ‖b n * u n j‖ ^ 2)).symm
    rw [hsum_eq]
    rw [radAvg_def] at hkh
    calc Real.sqrt (∑ i : A, ‖b i.val * u i.val j‖ ^ 2)
        ≤ 2 * ((∑ ε : A → Bool, ‖∑ i : A, (boolSgn (ε i) : 𝕜) * (b i.val * u i.val j)‖) /
            (N : ℝ)) := hkh
      _ = (2 / (N : ℝ)) * ∑ ε : A → Bool, ‖sVec ε j‖ := by
          rw [mul_div_assoc', ← div_mul_eq_mul_div]; congr 1
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          simp only [sVec, TsirelsonConvexified.finset_sum_apply,
            TsirelsonConvexified.smul_apply]
  have henorm : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)) ≤
      ENNReal.ofReal (4 * K * ‖x‖) := by
    have h1 : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)) ≤
        tENorm ((2 / (N : ℝ)) • fun j ↦ ∑ ε : A → Bool, ‖sVec ε j‖) :=
      tENorm_mono fun j ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
        exact hpt j
    have h2 : tENorm ((2 / (N : ℝ)) • fun j ↦ ∑ ε : A → Bool, ‖sVec ε j‖) ≤
        ENNReal.ofReal (2 / (N : ℝ)) * ∑ ε : A → Bool, ENNReal.ofReal (2 * K * ‖x‖) := by
      rw [show tENorm ((2 / (N : ℝ)) • fun j ↦ ∑ ε : A → Bool, ‖sVec ε j‖) =
          ‖2 / (N : ℝ)‖ₑ * tENorm (fun j ↦ ∑ ε : A → Bool, ‖sVec ε j‖) from
        convexENorm_smul (p := 1) _ _, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_pos (div_pos two_pos hNpos)]
      refine mul_le_mul_right ((tENorm_finset_sum_le Finset.univ (fun ε j ↦ ‖sVec ε j‖)).trans
        (Finset.sum_le_sum fun ε _ ↦ ?_)) _
      rw [tENorm_norm_eq_enorm_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hsVec_le ε)
    refine (h1.trans h2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hNpos.ne']; ring
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

private noncomputable def unitPhaseLM (z : 𝕜) : 𝕜 :=
  if z = 0 then 0 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

private lemma norm_unitPhaseLM_le_one (z : 𝕜) : ‖unitPhaseLM z‖ ≤ 1 := by
  unfold unitPhaseLM; split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']

private lemma unitPhaseLM_mul_eq_norm (z : 𝕜) : unitPhaseLM z * z = (‖z‖ : 𝕜) := by
  unfold unitPhaseLM; split_ifs with hz
  · simp [hz]
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    have hne : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
    calc (starRingEnd 𝕜 z / (‖z‖ : 𝕜)) * z
        = (starRingEnd 𝕜 z * z) / (‖z‖ : 𝕜) := by rw [div_mul_eq_mul_div]
      _ = ((‖z‖ : 𝕜) ^ 2) / (‖z‖ : 𝕜) := by rw [RCLike.conj_mul]
      _ = (‖z‖ : 𝕜) := by rw [sq, mul_div_cancel_left₀ _ hne]

private lemma sum_boolSgn_pair_eq_zero_lm {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {i k : A} (hik : i ≠ k) :
    ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) = 0 := by
  let flip : (A → Bool) ≃ (A → Bool) :=
    { toFun := fun ε ↦ Function.update ε i (!ε i)
      invFun := fun ε ↦ Function.update ε i (!ε i)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
  have hneg : ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) =
      -(∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k)) := by
    calc _ = ∑ ε : A → Bool, boolSgn ((flip ε) i) * boolSgn ((flip ε) k) :=
              (Equiv.sum_comp flip _).symm
      _ = ∑ ε : A → Bool, -(boolSgn (ε i) * boolSgn (ε k)) :=
            Finset.sum_congr rfl fun ε _ ↦ by simp [flip, Function.update_of_ne hik.symm]
      _ = _ := by rw [Finset.sum_neg_distrib]
  linarith

/-- Truncated square-function lower bound in `TsirelsonSpace 𝕜`:
if `Q` captures at least `1 / 4` of the real-part biorthogonal row mass for each `n ∈ A`, then
`‖∑ n ∈ A, b n • u n‖ ≤ 17296 * K * tNorm (fun j ↦ √(∑ n ∈ A, if Q n j then ... else 0))`. -/
theorem norm_le_tNorm_sqFunc_trunc_one
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hu : u.IsNormalized)
    (A : Finset ℕ) (b : ℕ → 𝕜) (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)]
    (hQ : ∀ n ∈ A, (1 / 4 : ℝ) ≤ ∑' j, if Q n j then biorthRe u n j else 0) :
    ‖∑ n ∈ A, b n • u n‖ ≤
      17296 * (u.nnNormProjBound : ℝ) *
        tNorm (fun j ↦ Real.sqrt (∑ n ∈ A, if Q n j then ‖b n * u n j‖ ^ 2 else 0)) := by
  classical
  set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, b n • u n
  set K : ℝ := (u.nnNormProjBound : ℝ)
  set S_Q : ℕ → ℝ := fun j ↦ Real.sqrt (∑ n ∈ A, if Q n j then ‖b n * u n j‖ ^ 2 else 0)
  have hQ_wt (n : ℕ) (hn : n ∈ A) :
      (1 / 4 : ℝ) ≤ ∑' j, if Q n j then biorthWeight1 u n j else 0 := by
    have hsum_re : Summable (fun j ↦ if Q n j then biorthRe u n j else 0) :=
      Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
        split_ifs
        · simpa only [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
        · simp
    have hsum_wt : Summable (fun j ↦ if Q n j then biorthWeight1 u n j else 0) :=
      Summable.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> [exact biorthWeight1_nonneg u n j; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact biorthWeight1_nonneg u n j])
        (summable_biorthWeight1_row u hu n)
    refine (hQ n hn).trans (hsum_re.tsum_le_tsum (fun j ↦ ?_) hsum_wt)
    split_ifs <;> [exact biorthRe_le_biorthWeight1 u n j; exact le_rfl]
  -- Pick finite `F` capturing at least `1 / 8` of the `Q`-mass for every `n ∈ A`.
  have hexF (n : A) : ∃ F_n : Finset ℕ,
      (1 / 8 : ℝ) ≤ ∑ j ∈ F_n, if Q n.val j then biorthWeight1 u n.val j else 0 := by
    have hsumQ : Summable (fun j ↦ if Q n.val j then biorthWeight1 u n.val j else 0) :=
      Summable.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> [exact biorthWeight1_nonneg u n.val j; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact biorthWeight1_nonneg u n.val j])
        (summable_biorthWeight1_row u hu n.val)
    have hlt : (1 / 8 : ℝ) < ∑' j, if Q n.val j then biorthWeight1 u n.val j else 0 :=
      lt_of_lt_of_le (by norm_num) (hQ_wt n.val n.property)
    obtain ⟨F_n, hFn⟩ := (hsumQ.hasSum.eventually (lt_mem_nhds hlt)).exists
    exact ⟨F_n, hFn.le⟩
  choose F_sub hF_sub using hexF
  let F : Finset ℕ := Finset.univ.biUnion F_sub
  let w (n : ℕ) : ℝ := ∑ j ∈ F, if Q n j then biorthWeight1 u n j else 0
  have hw_ge (n : A) : (1 / 8 : ℝ) ≤ w n.val :=
    (hF_sub n).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_biUnion_of_mem F_sub (Finset.mem_univ n)) fun j _ _ ↦ by
        split_ifs <;> [exact biorthWeight1_nonneg u n.val j; exact le_rfl])
  let c (n j : ℕ) : 𝕜 := u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)
  let θ (n j : ℕ) : 𝕜 := ((1 / (8 * w n) : ℝ) : 𝕜) * unitPhaseLM (c n j)
  have hθ_norm (n : A) (j : ℕ) : ‖θ n.val j‖ ≤ 1 := by
    have hw8 : (1 : ℝ) ≤ 8 * w n.val := by linarith [hw_ge n]
    have hpos : (0 : ℝ) < 8 * w n.val := by linarith
    have hdiv_le : 1 / (8 * w n.val) ≤ 1 := (div_le_one hpos).2 hw8
    calc ‖θ n.val j‖ = (1 / (8 * w n.val)) * ‖unitPhaseLM (c n.val j)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos one_pos hpos)]
      _ ≤ 1 * 1 := mul_le_mul hdiv_le (norm_unitPhaseLM_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hθ_sum (n : A) :
      ∑ j ∈ F, (if Q n.val j then
          θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) =
        ((1 / 8 : ℝ) : 𝕜) := by
    have hpos : (0 : ℝ) < w n.val := lt_of_lt_of_le (by norm_num) (hw_ge n)
    have hterm (j : ℕ) :
        (if Q n.val j then
            θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 1 j) else 0) =
          ((1 / (8 * w n.val) : ℝ) : 𝕜) *
            ((if Q n.val j then biorthWeight1 u n.val j else 0 : ℝ) : 𝕜) := by
      split_ifs
      · simp only [θ, mul_assoc]; congr 1
        calc unitPhaseLM (c n.val j) * (u n.val j * u.coord n.val
            (TsirelsonConvexified.basisVec 𝕜 1 j))
            = unitPhaseLM (c n.val j) * c n.val j := rfl
          _ = (‖c n.val j‖ : 𝕜) := unitPhaseLM_mul_eq_norm (c n.val j)
          _ = (biorthWeight1 u n.val j : 𝕜) := by simp only [c, biorthWeight1_eq, norm_mul]
      · simp
    calc ∑ j ∈ F, (if Q n.val j then
            θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 1 j) else 0)
        = ∑ j ∈ F, ((1 / (8 * w n.val) : ℝ) : 𝕜) *
            ((if Q n.val j then biorthWeight1 u n.val j else 0 : ℝ) : 𝕜) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ((1 / (8 * w n.val) : ℝ) : 𝕜) * (w n.val : 𝕜) := by
          rw [← Finset.mul_sum]; congr 1; simp only [w, map_sum]
      _ = (((1 / (8 * w n.val)) * w n.val : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul]
      _ = ((1 / 8 : ℝ) : 𝕜) := by congr 1; field_simp [hpos.ne']
  obtain ⟨g, hg_norm, hg_x⟩ := exists_dual_vector'' 𝕜 x
  let z (ε : A → Bool) : TsirelsonSpace 𝕜 :=
    ∑ j ∈ F,
      (∑ n : A, if Q n.val j then (boolSgn (ε n) : 𝕜) * θ n.val j * b n.val * u n.val j else 0) •
        TsirelsonConvexified.basisVec 𝕜 1 j
  have hz_coord (ε : A → Bool) (k : ℕ) :
      z ε k = if k ∈ F then
        ∑ n : A, if Q n.val k then (boolSgn (ε n) : 𝕜) * θ n.val k * b n.val * u n.val k else 0
      else 0 := by
    simp only [z, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]
  let hval (ε : A → Bool) : 𝕜 :=
    g (∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val)
  have hhval_norm (ε : A → Bool) : ‖hval ε‖ ≤ 2 * K * ‖z ε‖ := by
    have htight : ‖∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val‖ ≤
        2 * K * ‖z ε‖ := by
      let A_pos : Finset ℕ := A.filter fun n ↦ if hn : n ∈ A then ε ⟨n, hn⟩ = true else false
      let A_neg : Finset ℕ := A.filter fun n ↦ if hn : n ∈ A then ε ⟨n, hn⟩ = false else false
      have hsplit : ∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val =
          u.proj A_pos (z ε) - u.proj A_neg (z ε) := by
        have hbt : boolSgn true = 1 := rfl
        have hbf : boolSgn false = -1 := rfl
        have hdisj : Disjoint A_pos A_neg := Finset.disjoint_filter.2 fun n hn h1 h2 ↦ by
          simp only [hn, ↓reduceDIte] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
        have hunion : A_pos ∪ A_neg = A := by
          ext n; simp only [Finset.mem_union, A_pos, A_neg, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hn; cases h : ε ⟨n, hn⟩
            · exact Or.inr ⟨hn, by simp [hn, h]⟩
            · exact Or.inl ⟨hn, by simp [hn, h]⟩
        let f (n : ℕ) : TsirelsonSpace 𝕜 :=
          (boolSgn (if hm : n ∈ A then ε ⟨n, hm⟩ else false) : 𝕜) • u.coord n (z ε) • u n
        have hcongr : ∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val =
            ∑ m : A, f m.val :=
          Finset.sum_congr rfl fun m _ ↦ by simp [f, m.property]
        rw [hcongr, Finset.sum_coe_sort A f, ← hunion, Finset.sum_union hdisj,
          GeneralSchauderBasis.proj_apply, GeneralSchauderBasis.proj_apply, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have ⟨hnA, hε⟩ := Finset.mem_filter.1 hn
          dsimp only [f]
          simp only [hnA, ↓reduceDIte] at hε ⊢; rw [hε]; simp [hbt]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have ⟨hnA, hε⟩ := Finset.mem_filter.1 hn
          dsimp only [f]
          simp only [hnA, ↓reduceDIte] at hε ⊢; rw [hε]; simp [hbf]
      rw [hsplit]
      have h1 : ‖u.proj A_pos (z ε)‖ ≤ K * ‖z ε‖ := ((u.proj A_pos).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound A_pos) (norm_nonneg _))
      have h2 : ‖u.proj A_neg (z ε)‖ ≤ K * ‖z ε‖ := ((u.proj A_neg).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound A_neg) (norm_nonneg _))
      calc ‖u.proj A_pos (z ε) - u.proj A_neg (z ε)‖
          ≤ ‖u.proj A_pos (z ε)‖ + ‖u.proj A_neg (z ε)‖ := norm_sub_le _ _
        _ ≤ K * ‖z ε‖ + K * ‖z ε‖ := add_le_add h1 h2
        _ = 2 * K * ‖z ε‖ := by ring
    calc ‖hval ε‖
        ≤ ‖g‖ * ‖∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val‖ := g.le_opNorm _
      _ ≤ 1 * (2 * K * ‖z ε‖) :=
          mul_le_mul hg_norm htight (norm_nonneg _) zero_le_one
      _ = 2 * K * ‖z ε‖ := one_mul _
  let B (m n : A) : 𝕜 :=
    g (u m.val) * b n.val *
      ∑ j ∈ F, if Q n.val j then
        θ n.val j * u n.val j * u.coord m.val (TsirelsonConvexified.basisVec 𝕜 1 j) else 0
  have hhval_expand (ε : A → Bool) :
      hval ε = ∑ m : A, ∑ n : A, ((boolSgn (ε m) * boolSgn (ε n) : ℝ) : 𝕜) * B m n := by
    simp only [hval, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcoord_z : u.coord m.val (z ε) =
        ∑ n : A, (boolSgn (ε n) : 𝕜) * b n.val *
          ∑ j ∈ F, if Q n.val j then
            θ n.val j * u n.val j * u.coord m.val (TsirelsonConvexified.basisVec 𝕜 1 j) else 0 := by
      simp only [z, map_sum, map_smul, smul_eq_mul]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hcoord_z, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by simp only [B, RCLike.ofReal_mul]; ring
  set N : ℕ := Fintype.card (A → Bool)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := A → Bool)
  have hsum_hval : ∑ ε : A → Bool, hval ε = (N : 𝕜) * (((1 / 8 : ℝ) * ‖x‖ : ℝ) : 𝕜) := by
    simp_rw [hhval_expand]; rw [Finset.sum_comm]
    calc ∑ m : A, ∑ ε : A → Bool, ∑ n : A,
            ((boolSgn (ε m) * boolSgn (ε n) : ℝ) : 𝕜) * B m n
        = ∑ m : A, (N : 𝕜) * B m m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_eq_single m]
          · simp only [boolSgn_sq, RCLike.ofReal_one, one_mul, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, N]
          · intro n _ hnm
            rw [← Finset.sum_mul, ← map_sum, sum_boolSgn_pair_eq_zero_lm A hnm.symm,
              map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ m) h
      _ = (N : 𝕜) * ∑ m : A, B m m := by rw [Finset.mul_sum]
      _ = (N : 𝕜) * (((1 / 8 : ℝ) * ‖x‖ : ℝ) : 𝕜) := by
          congr 1
          have hBmm (m : A) : B m m = ((1 / 8 : ℝ) : 𝕜) * (b m.val * g (u m.val)) := by
            simp only [B, hθ_sum m]; ring
          simp_rw [hBmm, ← Finset.mul_sum, RCLike.ofReal_mul]
          congr 1
          rw [Finset.sum_coe_sort A (fun m ↦ b m * g (u m)), ← hg_x]
          simp [x, map_sum, map_smul, smul_eq_mul]
  have hnorm_le_avg : ‖x‖ ≤ 16 * K * ((∑ ε : A → Bool, ‖z ε‖) / (N : ℝ)) := by
    have h1 : (N : ℝ) * ((1 / 8 : ℝ) * ‖x‖) ≤ ∑ ε : A → Bool, 2 * K * ‖z ε‖ := by
      have hnorm_eq : ‖∑ ε : A → Bool, hval ε‖ = (N : ℝ) * ((1 / 8 : ℝ) * ‖x‖) := by
        rw [hsum_hval, norm_mul, RCLike.norm_natCast, RCLike.norm_ofReal,
          abs_of_nonneg (by positivity)]
      rw [← hnorm_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ ↦ hhval_norm ε)
    rw [← Finset.mul_sum] at h1
    have h2 : (1 / 8 : ℝ) * ‖x‖ ≤ 2 * K * ((∑ ε : A → Bool, ‖z ε‖) / (N : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hN_pos]; linarith
    linarith
  -- Apply `2`-concavity (`sqrt_sum_norm_sq_le_two_concave`) to `(N ^ (-1/2) • z ε)_{ε}`.
  let eFin : Fin N ≃ (A → Bool) := (Fintype.equivFin (A → Bool)).symm
  have havg_le_l2 : (∑ ε : A → Bool, ‖z ε‖) / (N : ℝ) ≤
      Real.sqrt ((∑ ε : A → Bool, ‖z ε‖ ^ 2) / (N : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (A → Bool))
      (fun _ ↦ (1 : ℝ)) (fun ε ↦ ‖z ε‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hN_pos]
    calc (∑ ε : A → Bool, ‖z ε‖) ^ 2 * (N : ℝ)
        ≤ ((N : ℝ) * ∑ ε : A → Bool, ‖z ε‖ ^ 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hN_pos.le
      _ = (∑ ε : A → Bool, ‖z ε‖ ^ 2) * (N : ℝ) ^ 2 := by ring
  let zScaled (r : Fin N) : TsirelsonSpace 𝕜 := ((Real.sqrt (N : ℝ))⁻¹ : 𝕜) • z (eFin r)
  have hconc := sqrt_sum_norm_sq_le_two_concave zScaled
  have hlhs_eq : Real.sqrt (∑ r : Fin N, ‖zScaled r‖ ^ 2) =
      Real.sqrt ((∑ ε : A → Bool, ‖z ε‖ ^ 2) / (N : ℝ)) := by
    congr 1
    rw [← Equiv.sum_comp eFin (fun ε ↦ ‖z ε‖ ^ 2), div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.2 hN_pos), mul_pow,
      inv_pow, Real.sq_sqrt hN_pos.le]
  have hrhs_pt (k : ℕ) : Real.sqrt (∑ r : Fin N, ‖zScaled r k‖ ^ 2) ≤ S_Q k := by
    have hsq_eq : ∑ r : Fin N, ‖zScaled r k‖ ^ 2 =
        (∑ ε : A → Bool, ‖z ε k‖ ^ 2) / (N : ℝ) := by
      rw [← Equiv.sum_comp eFin (fun ε ↦ ‖z ε k‖ ^ 2), div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [zScaled, TsirelsonConvexified.smul_apply, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.2 hN_pos), mul_pow, inv_pow,
        Real.sq_sqrt hN_pos.le]
    rw [hsq_eq]
    refine Real.sqrt_le_sqrt ?_
    by_cases hk : k ∈ F
    · let v (n : A) : 𝕜 := if Q n.val k then θ n.val k * b n.val * u n.val k else 0
      have hz_eq (ε : A → Bool) : z ε k = ∑ n : A, (boolSgn (ε n) : 𝕜) * v n := by
        rw [hz_coord ε k]; simp only [hk, ↓reduceIte]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [v]; split_ifs <;> ring
      have hrad2 : (∑ ε : A → Bool, ‖z ε k‖ ^ 2) / (N : ℝ) = ∑ n : A, ‖v n‖ ^ 2 := by
        simpa only [radAvg_def, hz_eq] using radAvg_norm_sq_eq A v
      rw [hrad2, ← Finset.sum_coe_sort A (fun n ↦ if Q n k then ‖b n * u n k‖ ^ 2 else 0)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only [v]; split_ifs
      · rw [mul_assoc, norm_mul]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hθ_norm n k)) 2
      · simp
    · simp only [hz_coord _ k, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
        Finset.sum_const_zero, zero_div]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have htNorm_le : tNorm (fun k ↦ Real.sqrt (∑ r : Fin N, ‖zScaled r k‖ ^ 2)) ≤ tNorm S_Q := by
    have hSQ_fin : tENorm S_Q < ⊤ := by
      have hle : tENorm S_Q ≤ ENNReal.ofReal (4 * K * ‖x‖) := by
        have hpt' (k : ℕ) : |S_Q k| ≤ |Real.sqrt (∑ n ∈ A, ‖b n * u n k‖ ^ 2)| := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ ↦ by
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _)
        have hfull_fin : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)) < ⊤ := by
          have hle2 : tENorm (fun j ↦ Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)) ≤
              ∑ n ∈ A, ENNReal.ofReal ‖b n‖ * tENorm (fun j ↦ ‖u n j‖) := by
            have hpt2 (j : ℕ) : |Real.sqrt (∑ n ∈ A, ‖b n * u n j‖ ^ 2)| ≤
                |∑ n ∈ A, ‖b n‖ * ‖u n j‖| := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
              have h1 : ∀ n ∈ A, ‖b n * u n j‖ ^ 2 ≤
                  (‖b n‖ * ‖u n j‖) * ∑ m ∈ A, ‖b m‖ * ‖u m j‖ := by
                intro n hn
                rw [norm_mul, sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun m ↦ ‖b m‖ * ‖u m j‖)
                    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              exact (Finset.sum_le_sum h1).trans_eq (by rw [← Finset.sum_mul, sq])
            refine (tENorm_mono hpt2).trans ?_
            have hsum_le := tENorm_finset_sum_le A (fun n j ↦ ‖b n‖ * ‖u n j‖)
            refine hsum_le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
            change tENorm (‖b n‖ • fun j ↦ ‖u n j‖) ≤ _
            rw [show tENorm (‖b n‖ • fun j ↦ ‖u n j‖) = ‖‖b n‖‖ₑ * tENorm (fun j ↦ ‖u n j‖) from
              convexENorm_smul (p := 1) _ _, ← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _)]
          exact lt_of_le_of_lt hle2 (ENNReal.sum_lt_top.2 fun n _ ↦
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tENorm_norm_lt_top_one (u n)))
        refine (tENorm_mono hpt').trans ?_
        rw [← ENNReal.ofReal_toReal hfull_fin.ne]
        exact ENNReal.ofReal_le_ofReal (tNorm_sqFunc_le_one u A b)
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    exact ENNReal.toReal_mono hSQ_fin.ne (tENorm_mono fun k ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hrhs_pt k)
  rw [hlhs_eq] at hconc
  have havg_le : (∑ ε : A → Bool, ‖z ε‖) / (N : ℝ) ≤ 1081 * tNorm S_Q :=
    havg_le_l2.trans (hconc.trans (mul_le_mul_of_nonneg_left htNorm_le (by norm_num)))
  calc ‖x‖ ≤ 16 * K * ((∑ ε : A → Bool, ‖z ε‖) / (N : ℝ)) := hnorm_le_avg
    _ ≤ 16 * K * (1081 * tNorm S_Q) := mul_le_mul_of_nonneg_left havg_le (by positivity)
    _ = 17296 * K * tNorm S_Q := by ring


end SquareFunc

end PaperLib.TsirelsonOne
