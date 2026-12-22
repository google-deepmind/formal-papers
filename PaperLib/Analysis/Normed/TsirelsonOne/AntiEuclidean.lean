module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonConcavity
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonBlocks
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Anti-Euclideanity, Tail `ℓ^1`-Approximation, and `1/2`-Net on `T`

This module provides the geometric foundations for the Bourgain–Casazza–Lindenstrauss–Tzafriri
(1985) permutative uniqueness theorem on Figiel–Johnson Tsirelson space
`TsirelsonSpace 𝕜 = TsirelsonConvexified 𝕜 1` over `𝕜 ∈ {ℝ, ℂ}`:

1. **Norm, cotype-2, and unconditional multiplier bounds on `TsirelsonSpace 𝕜`**:
   identification `‖x‖ = tNorm (fun j ↦ ‖x j‖)`, coordinate `ℓ^2` domination from
   `tNorm_two_concave`, Rademacher Khintchine bounds over `RCLike 𝕜`, bounded scalar multipliers
   on unconditional bases, and cotype-2 for disjoint basis blocks.
2. **Grid-bucket quantization and 2-level dyadic tail `ℓ^1`-approximation**:
   `gridBucket_approx` (approximating `M` tail vectors in `T_{[d, ∞)}` by `d = (L^2)^M` disjoint
   positive blocks) and `exists_tail_l1_approx` (2-level dyadic `ℓ^1`-equivalence on `[N, D)` plus
   bucket quantization on `[D, ∞)` with constant `60`).
3. **Anti-Euclideanity of `TsirelsonSpace 𝕜` (`not_complemented_l2_tsirelson`)**:
   elementary proof via `gridBucket_approx` and Grothendieck's inequality
   (`Matrix.norm_sum_sum_mul_inner_le_sixteen_mul`) that `TsirelsonSpace 𝕜` contains no uniformly
   complemented copies of `ℓ^2_m`.
4. **Finite `1/2`-net on `B_{ℓ^2_m}`** (`exists_half_net_euclidean`).
-/

public section

noncomputable section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal InnerProductSpace

open Tsirelson

namespace PaperLib.TsirelsonOne

/-! ### Part 1: Basic Norm, Cotype-2, Khintchine, and Multiplier Bounds on `TsirelsonSpace 𝕜` -/

section BasicOne

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `x : TsirelsonSpace 𝕜`, `tENorm (fun j ↦ ‖x j‖) = ‖x‖ₑ`. -/
theorem tENorm_norm_eq_enorm_one (x : TsirelsonSpace 𝕜) :
    tENorm (fun j ↦ ‖x j‖) = ‖x‖ₑ := by
  have h1 := convexENorm_rpow_eq_one (p := 1) (x := (x : ℕ → 𝕜))
  simp only [ENNReal.rpow_one, Real.rpow_one] at h1
  change convexENorm 1 (fun j ↦ ‖x j‖) = ‖x‖ₑ
  rw [← h1, TsirelsonConvexified.enorm_eq_convexENorm]

/-- For `x : TsirelsonSpace 𝕜`, `tENorm (fun j ↦ ‖x j‖) < ⊤`. -/
theorem tENorm_norm_lt_top_one (x : TsirelsonSpace 𝕜) :
    tENorm (fun j ↦ ‖x j‖) < ⊤ := by
  rw [tENorm_norm_eq_enorm_one]; exact eNorm_lt_top

/-- For `x : TsirelsonSpace 𝕜`, `‖x‖ = tNorm (fun j ↦ ‖x j‖)`. -/
theorem norm_eq_tNorm_one (x : TsirelsonSpace 𝕜) :
    ‖x‖ = tNorm (fun j ↦ ‖x j‖) := by
  change (‖x‖ₑ).toReal = (tENorm (fun j ↦ ‖x j‖)).toReal
  rw [tENorm_norm_eq_enorm_one]

/-- Norm of a finite linear combination of permuted canonical basis vectors of
`TsirelsonSpace 𝕜`. -/
theorem norm_sum_basisVec_perm_eq_tNorm_one (π : ℕ ≃ ℕ) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (π n)‖ =
      tNorm (fun k ↦ if π.symm k ∈ A then ‖a (π.symm k)‖ else 0) := by
  rw [norm_eq_tNorm_one]
  congr 1; ext k
  have hcoord : (∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (π n)) k =
      if π.symm k ∈ A then a (π.symm k) else 0 := by
    simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : π.symm k ∈ A
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (π.symm k)]
      · simp
      · intro n _ hne
        have hne' : k ≠ π n := fun h ↦ hne (π.injective (by simp [h]))
        simp [hne']
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne' : k ≠ π n := fun h ↦ hk (by simpa [h] using hn)
      simp [hne']
  rw [hcoord]; split_ifs <;> simp

/-- `2`-concavity of `TsirelsonSpace 𝕜` for finite families of vectors. -/
theorem sqrt_sum_norm_sq_le_two_concave {m : ℕ} (x : Fin m → TsirelsonSpace 𝕜) :
    Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) ≤
      1081 * tNorm (fun j ↦ Real.sqrt (∑ i : Fin m, ‖x i j‖ ^ 2)) := by
  have h := tNorm_two_concave (x := fun i j ↦ ‖x i j‖)
    (fun _ _ ↦ norm_nonneg _) (fun i ↦ tENorm_norm_lt_top_one (x i))
  simpa only [← norm_eq_tNorm_one] using h

/-- Coordinate `ℓ^2` domination in `TsirelsonSpace 𝕜`:
`√(∑ j ∈ S, ‖x j‖ ^ 2) ≤ 1081 * ‖x‖`. -/
theorem sqrt_sum_coord_sq_le_two_concave (x : TsirelsonSpace 𝕜) (S : Finset ℕ) :
    Real.sqrt (∑ j ∈ S, ‖x j‖ ^ 2) ≤ 1081 * ‖x‖ := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let y : Fin S.card → TsirelsonSpace 𝕜 :=
    fun i ↦ x (e i).val • TsirelsonConvexified.basisVec 𝕜 1 (e i).val
  have hy_norm (i : Fin S.card) : ‖y i‖ = ‖x (e i).val‖ := by
    simp [y, norm_smul, TsirelsonConvexified.norm_basisVec]
  have hsq_eq : ∑ j ∈ S, ‖x j‖ ^ 2 = ∑ i : Fin S.card, ‖y i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S (fun j ↦ ‖x j‖ ^ 2), ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy_norm i]
  have hpt (k : ℕ) : Real.sqrt (∑ i : Fin S.card, ‖y i k‖ ^ 2) ≤ ‖x k‖ := by
    by_cases hk : k ∈ S
    · let i₀ : Fin S.card := e.symm ⟨k, hk⟩
      have hsum : ∑ i : Fin S.card, ‖y i k‖ ^ 2 = ‖x k‖ ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [y, i₀, TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply]
        · intro i _ hi
          have hne : (e i).val ≠ k :=
            fun h ↦ hi (e.injective (Subtype.ext (by simpa [i₀] using h)))
          simp [y, TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.sqrt_sq (norm_nonneg _)]
    · have hsum : ∑ i : Fin S.card, ‖y i k‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hne : k ≠ (e i).val := fun h ↦ hk (h ▸ (e i).property)
        simp [y, TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
      rw [hsum, Real.sqrt_zero]; exact norm_nonneg _
  rw [hsq_eq]
  refine (sqrt_sum_norm_sq_le_two_concave y).trans ?_
  rw [norm_eq_tNorm_one x]
  refine mul_le_mul_of_nonneg_left
    (tNorm_mono (tENorm_norm_lt_top_one x) fun k ↦ ?_) (by norm_num)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact hpt k

/-- Rademacher Khintchine `L^1`-`L^2` comparison over `𝕜 ∈ {ℝ, ℂ}` with elementary constants
`1` and `2`, deduced from `radAvg_norm_sq_eq` and `radAvg_norm_four_le`. -/
theorem radAvg_norm_khintchine_bounds {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (v : A → 𝕜) :
    radAvg A (fun ε ↦ ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖) ≤
        Real.sqrt (∑ i : A, ‖v i‖ ^ 2) ∧
      Real.sqrt (∑ i : A, ‖v i‖ ^ 2) ≤
        2 * radAvg A (fun ε ↦ ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖) := by
  let Z (ε : A → Bool) : ℝ := ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖
  set S : ℝ := ∑ i : A, ‖v i‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  have hrad2 : radAvg A (fun ε ↦ Z ε ^ 2) = S := radAvg_norm_sq_eq A v
  have hrad4 : radAvg A (fun ε ↦ Z ε ^ 4) ≤ 3 * S ^ 2 := radAvg_norm_four_le A v
  have hup : radAvg A Z ≤ Real.sqrt S := by
    have hcs : (∑ ε : A → Bool, Z ε) ^ 2 ≤
        (Fintype.card (A → Bool) : ℝ) * ∑ ε : A → Bool, Z ε ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (A → Bool))
        (fun _ ↦ (1 : ℝ)) Z
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        using h
    have hsq : (radAvg A Z) ^ 2 ≤ S := by
      rw [← hrad2, radAvg_def, radAvg_def, div_pow, div_le_div_iff₀ (by positivity) hcard]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨hup, ?_⟩
  by_cases hS0 : S = 0
  · rw [hS0, Real.sqrt_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      hcard.le)
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    -- For `a = √S > 0` and `x ≥ 0`: `x (x - 2 a)^2 (x + 4 a) = x^4 - 12 a^2 x^2 + 16 a^3 x ≥ 0`.
    -- Averaging gives `12 S^2 ≤ 3 S^2 + 16 S^(3/2) 𝔼[Z]`, hence `√S ≤ (16 / 9) 𝔼[Z] ≤ 2 𝔼[Z]`.
    set a : ℝ := Real.sqrt S
    have ha_pos : 0 < a := Real.sqrt_pos.2 hS_pos
    have ha_sq : a ^ 2 = S := Real.sq_sqrt hS_nn
    have hpt (ε : A → Bool) :
        12 * a ^ 2 * Z ε ^ 2 ≤ Z ε ^ 4 + 16 * a ^ 3 * Z ε := by
      have hnn : 0 ≤ Z ε * (Z ε - 2 * a) ^ 2 * (Z ε + 4 * a) := by
        have hZ : 0 ≤ Z ε := norm_nonneg _
        positivity
      nlinarith
    have havg : 12 * a ^ 2 * radAvg A (fun ε ↦ Z ε ^ 2) ≤
        radAvg A (fun ε ↦ Z ε ^ 4) + 16 * a ^ 3 * radAvg A Z := by
      simp only [radAvg_def]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hcard,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ε _ ↦ hpt ε
    rw [hrad2, ha_sq] at havg
    have h1 : 9 * S ^ 2 ≤ 16 * (a ^ 3) * radAvg A Z := by linarith
    have h2 : a ^ 3 = a * S := by rw [pow_succ, ha_sq]; ring
    rw [h2] at h1
    have h3 : 9 * S ≤ 16 * a * radAvg A Z := by nlinarith
    have h4 : 9 * a ≤ 16 * radAvg A Z := by nlinarith
    have hrad_nn : 0 ≤ radAvg A Z :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcard.le
    linarith

/-- For a normalized unconditional Schauder basis `u` of `TsirelsonSpace 𝕜`, every coordinate
functional has norm at most `u.nnNormProjBound`. -/
theorem norm_coord_le_one (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) (n : ℕ) :
    ‖u.coord n‖ ≤ (u.nnNormProjBound : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_
  have hproj : u.proj {n} x = u.coord n x • u n := by simp
  have hnorm : ‖u.coord n x‖ = ‖u.proj {n} x‖ := by
    rw [hproj, norm_smul, GeneralSchauderBasis.isNormalized_iff.1 hu n, mul_one]
  rw [hnorm]
  exact ((u.proj {n}).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound {n}) (norm_nonneg _))

/-- Signed sum bound for any unconditional Schauder basis:
`‖∑ n ∈ A, boolSgn (ε n) • a n • u n‖ ≤ 2 * K * ‖∑ n ∈ A, a n • u n‖`. -/
theorem norm_signed_sum_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (u : UnconditionalSchauderBasis ℕ 𝕜 X) (A : Finset ℕ) (a : ℕ → 𝕜)
    (ε : A → Bool) :
    ‖∑ i : A, (boolSgn (ε i) : 𝕜) • a i.val • u i.val‖ ≤
      2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  set x : X := ∑ n ∈ A, a n • u n
  let Ap : Finset ℕ := A.filter fun n ↦ ∃ h : n ∈ A, ε ⟨n, h⟩ = true
  let Am : Finset ℕ := A.filter fun n ↦ ∃ h : n ∈ A, ε ⟨n, h⟩ = false
  have hcoord (n : ℕ) : u.coord n x = if n ∈ A then a n else 0 := by
    simp only [x, map_sum, map_smul, smul_eq_mul]
    by_cases hn : n ∈ A
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single n (fun j _ hjn ↦ by simp [u.ortho, hjn]) (fun h ↦ absurd hn h)]
      simp [u.ortho]
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn : n ≠ j := fun h ↦ hn (h ▸ hj)
        simp [u.ortho, hjn]
  have hsum_eq : ∑ i : A, (boolSgn (ε i) : 𝕜) • a i.val • u i.val =
      u.proj Ap x - u.proj Am x := by
    have hAp : u.proj Ap x = ∑ n ∈ Ap, a n • u n := by
      rw [GeneralSchauderBasis.proj_apply]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [hcoord n, (Finset.mem_filter.1 hn).1]
    have hAm : u.proj Am x = ∑ n ∈ Am, a n • u n := by
      rw [GeneralSchauderBasis.proj_apply]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [hcoord n, (Finset.mem_filter.1 hn).1]
    rw [hAp, hAm]
    have hsplit : ∑ i : A, (boolSgn (ε i) : 𝕜) • a i.val • u i.val =
        (∑ i ∈ Finset.univ.filter (fun i : A ↦ ε i = true), a i.val • u i.val) -
        (∑ i ∈ Finset.univ.filter (fun i : A ↦ ε i = false), a i.val • u i.val) := by
      have hbt : boolSgn true = 1 := rfl
      have hbf : boolSgn false = -1 := rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : A ↦ ε i = true),
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [(Finset.mem_filter.1 hi).2, hbt]
      · refine Finset.sum_congr ?_ fun i hi ↦ ?_
        · ext i; simp
        · simp [(Finset.mem_filter.1 hi).2, hbf]
    rw [hsplit]; congr 1
    · refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_filter.2 ⟨i.property, ⟨i.property, (Finset.mem_filter.1 hi).2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun n hn ↦ by
          obtain ⟨hnA, _, hε⟩ := Finset.mem_filter.1 hn
          exact ⟨⟨n, hnA⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_filter.2 ⟨i.property, ⟨i.property, (Finset.mem_filter.1 hi).2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun n hn ↦ by
          obtain ⟨hnA, _, hε⟩ := Finset.mem_filter.1 hn
          exact ⟨⟨n, hnA⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  have hproj_le (S : Finset ℕ) : ‖u.proj S x‖ ≤ (u.nnNormProjBound : ℝ) * ‖x‖ :=
    ((u.proj S).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound S) (norm_nonneg _))
  rw [hsum_eq]
  calc ‖u.proj Ap x - u.proj Am x‖ ≤ ‖u.proj Ap x‖ + ‖u.proj Am x‖ := norm_sub_le _ _
    _ ≤ (u.nnNormProjBound : ℝ) * ‖x‖ + (u.nnNormProjBound : ℝ) * ‖x‖ :=
        add_le_add (hproj_le Ap) (hproj_le Am)
    _ = 2 * (u.nnNormProjBound : ℝ) * ‖x‖ := by ring

/-- General bounded scalar multiplier bound for any unconditional Schauder basis over
`𝕜 ∈ {ℝ, ℂ}`: if `∀ n ∈ A, ‖c n‖ ≤ B` (with `0 ≤ B`), then
`‖∑ n ∈ A, c n • u.coord n x • u n‖ ≤ 4 * B * K * ‖x‖`. -/
theorem norm_uncond_multiplier_le {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (u : UnconditionalSchauderBasis ℕ 𝕜 X) (A : Finset ℕ) (c : ℕ → 𝕜)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n ∈ A, ‖c n‖ ≤ B) (x : X) :
    ‖∑ n ∈ A, c n • u.coord n x • u n‖ ≤ 4 * B * (u.nnNormProjBound : ℝ) * ‖x‖ := by
  classical
  have hproj_le (S : Finset ℕ) : ‖u.proj S x‖ ≤ (u.nnNormProjBound : ℝ) * ‖x‖ :=
    ((u.proj S).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound S) (norm_nonneg _))
  have hnn_mult : ∀ (k : ℕ) (S : Finset ℕ) (s : ℕ → ℝ) (M : ℝ),
      0 ≤ M → S.card ≤ k → (∀ n ∈ S, 0 ≤ s n ∧ s n ≤ M) →
      ‖∑ n ∈ S, (s n : 𝕜) • u.coord n x • u n‖ ≤ M * (u.nnNormProjBound : ℝ) * ‖x‖ := by
    intro k
    induction k with
    | zero =>
      intro S s M hM hSc _
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hSc)
      subst hS0; simp only [Finset.sum_empty, norm_zero]; positivity
    | succ k ih =>
      intro S s M hM hSc hs
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.sum_empty, norm_zero]; positivity
      · obtain ⟨n₀, hn₀, hmin⟩ := S.exists_min_image s hne
        let m₀ : ℝ := s n₀
        have hm₀_nn : 0 ≤ m₀ := (hs n₀ hn₀).1
        have hm₀_le : m₀ ≤ M := (hs n₀ hn₀).2
        let S' : Finset ℕ := S.erase n₀
        let s' : ℕ → ℝ := fun n ↦ s n - m₀
        have hS'_card : S'.card ≤ k := by
          have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hn₀
          have h2 : 1 ≤ S.card := Finset.Nonempty.card_pos hne
          omega
        have hs' : ∀ n ∈ S', 0 ≤ s' n ∧ s' n ≤ M - m₀ := fun n hn ↦ by
          have hnS := Finset.mem_of_mem_erase hn
          exact ⟨sub_nonneg.2 (hmin n hnS), sub_le_sub_right (hs n hnS).2 m₀⟩
        have hsplit : ∑ n ∈ S, (s n : 𝕜) • u.coord n x • u n =
            (m₀ : 𝕜) • u.proj S x + ∑ n ∈ S', (s' n : 𝕜) • u.coord n x • u n := by
          rw [GeneralSchauderBasis.proj_apply, Finset.smul_sum]
          have hsub : ∑ n ∈ S', (s' n : 𝕜) • u.coord n x • u n =
              ∑ n ∈ S, (s' n : 𝕜) • u.coord n x • u n := by
            refine Finset.sum_subset (Finset.erase_subset n₀ S) fun n hnS hnot ↦ ?_
            have hEq : n = n₀ := by
              by_contra hne'; exact hnot (Finset.mem_erase.2 ⟨hne', hnS⟩)
            simp [hEq, s', m₀]
          rw [hsub, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp only [s']; push_cast; rw [sub_smul, add_sub_cancel]
        rw [hsplit]
        calc ‖(m₀ : 𝕜) • u.proj S x + ∑ n ∈ S', (s' n : 𝕜) • u.coord n x • u n‖
            ≤ ‖(m₀ : 𝕜) • u.proj S x‖ +
                ‖∑ n ∈ S', (s' n : 𝕜) • u.coord n x • u n‖ := norm_add_le _ _
          _ ≤ m₀ * ((u.nnNormProjBound : ℝ) * ‖x‖) +
                (M - m₀) * (u.nnNormProjBound : ℝ) * ‖x‖ := by
              refine add_le_add ?_ (ih S' s' (M - m₀) (sub_nonneg.2 hm₀_le) hS'_card hs')
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hm₀_nn]
              exact mul_le_mul_of_nonneg_left (hproj_le S) hm₀_nn
          _ = M * (u.nnNormProjBound : ℝ) * ‖x‖ := by ring
  let rp (n : ℕ) : ℝ := max (RCLike.re (c n)) 0
  let rm (n : ℕ) : ℝ := max (-RCLike.re (c n)) 0
  let ip (n : ℕ) : ℝ := max (RCLike.im (c n)) 0
  let im (n : ℕ) : ℝ := max (-RCLike.im (c n)) 0
  have hdecomp (n : ℕ) :
      c n = ((rp n : 𝕜) - (rm n : 𝕜)) +
        (RCLike.I : 𝕜) * ((ip n : 𝕜) - (im n : 𝕜)) := by
    have hre : RCLike.re (c n) = rp n - rm n := by
      dsimp only [rp, rm]; rw [max_def, max_def]; split_ifs <;> linarith
    have him : RCLike.im (c n) = ip n - im n := by
      dsimp only [ip, im]; rw [max_def, max_def]; split_ifs <;> linarith
    have h1 := (RCLike.re_add_im (c n)).symm
    rw [hre, him] at h1; push_cast at h1; linear_combination h1
  have hrp : ∀ n ∈ A, 0 ≤ rp n ∧ rp n ≤ B := fun n hn ↦
    ⟨le_max_right _ _,
      max_le ((le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (hc n hn))) hB⟩
  have hrm : ∀ n ∈ A, 0 ≤ rm n ∧ rm n ≤ B := fun n hn ↦
    ⟨le_max_right _ _,
      max_le ((neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (hc n hn))) hB⟩
  have hip : ∀ n ∈ A, 0 ≤ ip n ∧ ip n ≤ B := fun n hn ↦
    ⟨le_max_right _ _,
      max_le ((le_abs_self _).trans ((RCLike.abs_im_le_norm _).trans (hc n hn))) hB⟩
  have him : ∀ n ∈ A, 0 ≤ im n ∧ im n ≤ B := fun n hn ↦
    ⟨le_max_right _ _,
      max_le ((neg_le_abs _).trans ((RCLike.abs_im_le_norm _).trans (hc n hn))) hB⟩
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h0 : (RCLike.I : 𝕜) = 0 <;> [simp [h0]; rw [RCLike.norm_I_of_ne_zero h0]]
  set Sp : X := ∑ n ∈ A, (rp n : 𝕜) • u.coord n x • u n
  set Sm : X := ∑ n ∈ A, (rm n : 𝕜) • u.coord n x • u n
  set Tp : X := ∑ n ∈ A, (ip n : 𝕜) • u.coord n x • u n
  set Tm : X := ∑ n ∈ A, (im n : 𝕜) • u.coord n x • u n
  have hsum_eq : ∑ n ∈ A, c n • u.coord n x • u n =
      (Sp - Sm) + (RCLike.I : 𝕜) • (Tp - Tm) := by
    dsimp only [Sp, Sm, Tp, Tm]
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hdecomp n, add_smul, sub_smul, mul_smul, sub_smul, smul_sub]
  rw [hsum_eq]
  have h1 : ‖Sp‖ ≤ B * (u.nnNormProjBound : ℝ) * ‖x‖ := hnn_mult A.card A rp B hB le_rfl hrp
  have h2 : ‖Sm‖ ≤ B * (u.nnNormProjBound : ℝ) * ‖x‖ := hnn_mult A.card A rm B hB le_rfl hrm
  have h3 : ‖Tp‖ ≤ B * (u.nnNormProjBound : ℝ) * ‖x‖ := hnn_mult A.card A ip B hB le_rfl hip
  have h4 : ‖Tm‖ ≤ B * (u.nnNormProjBound : ℝ) * ‖x‖ := hnn_mult A.card A im B hB le_rfl him
  calc ‖(Sp - Sm) + (RCLike.I : 𝕜) • (Tp - Tm)‖
      ≤ ‖Sp - Sm‖ + ‖(RCLike.I : 𝕜)‖ * ‖Tp - Tm‖ := by
        rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ (‖Sp‖ + ‖Sm‖) + 1 * (‖Tp‖ + ‖Tm‖) :=
        add_le_add (norm_sub_le _ _) (mul_le_mul hI (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
    _ ≤ 4 * B * (u.nnNormProjBound : ℝ) * ‖x‖ := by linarith

/-- Cotype-2 inequality for arbitrary vectors in `TsirelsonSpace 𝕜`:
`√(∑ r, ‖y r‖ ^ 2) ≤ 2162 * radAvg Finset.univ (fun ε ↦ ‖∑ r, (boolSgn (ε r) : 𝕜) • y r‖)`. -/
theorem sqrt_sum_norm_sq_le_radAvg_one {m : ℕ} (y : Fin m → TsirelsonSpace 𝕜) :
    Real.sqrt (∑ r : Fin m, ‖y r‖ ^ 2) ≤
      2162 * radAvg (Finset.univ : Finset (Fin m))
        (fun ε ↦ ‖∑ r : (Finset.univ : Finset (Fin m)), (boolSgn (ε r) : 𝕜) • y r.val‖) := by
  classical
  let A : Finset (Fin m) := Finset.univ
  have hcard : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  let Z (ε : A → Bool) : TsirelsonSpace 𝕜 := ∑ r : A, (boolSgn (ε r) : 𝕜) • y r.val
  have hpt (j : ℕ) :
      Real.sqrt (∑ r : Fin m, ‖y r j‖ ^ 2) ≤ 2 * radAvg A (fun ε ↦ ‖Z ε j‖) := by
    have h := (radAvg_norm_khintchine_bounds A (fun r : A ↦ y r.val j)).2
    have hsum_eq : ∑ r : A, ‖y r.val j‖ ^ 2 = ∑ r : Fin m, ‖y r j‖ ^ 2 :=
      Finset.sum_coe_sort Finset.univ (fun r : Fin m ↦ ‖y r j‖ ^ 2)
    rw [hsum_eq] at h
    refine h.trans_eq ?_
    congr 1; simp only [radAvg_def]; congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    congr 1; simp only [Z, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
  have havg_fin : tENorm (fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) < ⊤ := by
    have hEq : (fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) =
        (Fintype.card (A → Bool) : ℝ)⁻¹ • fun j ↦ ∑ ε : A → Bool, ‖Z ε j‖ := by
      ext j; simp [radAvg_def, div_eq_inv_mul]
    rw [hEq, show tENorm (_ • _) = ‖(Fintype.card (A → Bool) : ℝ)⁻¹‖ₑ * tENorm _ from
      convexENorm_smul (p := 1) _ _]
    refine ENNReal.mul_lt_top eNorm_lt_top (lt_of_le_of_lt (tENorm_finset_sum_le Finset.univ _) ?_)
    exact ENNReal.sum_lt_top.2 fun ε _ ↦ tENorm_norm_lt_top_one (Z ε)
  have havg_le : tNorm (fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) ≤ radAvg A (fun ε ↦ ‖Z ε‖) := by
    have hEq : (fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) =
        (Fintype.card (A → Bool) : ℝ)⁻¹ • fun j ↦ ∑ ε : A → Bool, ‖Z ε j‖ := by
      ext j; simp [radAvg_def, div_eq_inv_mul]
    rw [hEq, tNorm_smul, abs_of_pos (inv_pos.2 hcard)]
    calc (Fintype.card (A → Bool) : ℝ)⁻¹ * tNorm (fun j ↦ ∑ ε : A → Bool, ‖Z ε j‖)
        ≤ (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ ε : A → Bool, tNorm (fun j ↦ ‖Z ε j‖) :=
          mul_le_mul_of_nonneg_left
            (tNorm_finset_sum_le Finset.univ fun ε _ ↦ tENorm_norm_lt_top_one (Z ε))
            (inv_nonneg.2 hcard.le)
      _ = radAvg A (fun ε ↦ ‖Z ε‖) := by
          simp_rw [← norm_eq_tNorm_one]; rw [radAvg_def, div_eq_inv_mul]
  calc Real.sqrt (∑ r : Fin m, ‖y r‖ ^ 2)
      ≤ 1081 * tNorm (fun j ↦ Real.sqrt (∑ r : Fin m, ‖y r j‖ ^ 2)) :=
        sqrt_sum_norm_sq_le_two_concave y
    _ ≤ 1081 * tNorm ((2 : ℝ) • fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) := by
        refine mul_le_mul_of_nonneg_left (tNorm_mono ?_ fun j ↦ ?_) (by norm_num)
        · rw [show tENorm ((2 : ℝ) • _) = ‖(2 : ℝ)‖ₑ * tENorm _ from
            convexENorm_smul (p := 1) _ _]
          exact ENNReal.mul_lt_top eNorm_lt_top havg_fin
        · have hrad_nn : 0 ≤ radAvg A (fun ε ↦ ‖Z ε j‖) :=
            div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcard.le
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul,
            abs_of_nonneg (mul_nonneg (by norm_num) hrad_nn)]
          exact hpt j
    _ = 2162 * tNorm (fun j ↦ radAvg A (fun ε ↦ ‖Z ε j‖)) := by
        rw [tNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ ≤ 2162 * radAvg A (fun ε ↦ ‖Z ε‖) := mul_le_mul_of_nonneg_left havg_le (by norm_num)

/-- Cotype-2 for disjoint blocks of an unconditional basis of `TsirelsonSpace 𝕜`:
given a partition `ω : A → Fin m` and `y r = ∑ n ∈ A.filter (ω · = r), a n • u n`,
`√(∑ r, ‖y r‖ ^ 2) ≤ 4324 * K * ‖∑ n ∈ A, a n • u n‖`. -/
theorem sqrt_sum_norm_partition_le_one
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    {m : ℕ} (A : Finset ℕ) (a : ℕ → 𝕜) (ω : A → Fin m) :
    let y : Fin m → TsirelsonSpace 𝕜 :=
      fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : A ↦ ω i = r), a i.val • u i.val
    Real.sqrt (∑ r : Fin m, ‖y r‖ ^ 2) ≤
      4324 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  intro y
  let U : Finset (Fin m) := Finset.univ
  have hcard : (0 : ℝ) < (Fintype.card (U → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := U → Bool)
  have hrad_le (ε : U → Bool) :
      ‖∑ r : U, (boolSgn (ε r) : 𝕜) • y r.val‖ ≤
        2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ := by
    let ε' : A → Bool := fun i ↦ ε ⟨ω i, Finset.mem_univ _⟩
    have hEq : ∑ r : U, (boolSgn (ε r) : 𝕜) • y r.val =
        ∑ i : A, (boolSgn (ε' i) : 𝕜) • a i.val • u i.val := by
      simp only [y, Finset.smul_sum]
      rw [Finset.sum_coe_sort U (fun r : Fin m ↦
        ∑ i ∈ Finset.univ.filter (fun i : A ↦ ω i = r),
          (boolSgn (ε ⟨r, Finset.mem_univ r⟩) : 𝕜) • a i.val • u i.val)]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := ω) (t := U)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      simp [ε', (Finset.mem_filter.1 hi).2]
    rw [hEq]; exact norm_signed_sum_le_one u A a ε'
  have havg : radAvg U
      (fun ε ↦ ‖∑ r : U, (boolSgn (ε r) : 𝕜) • y r.val‖) ≤
        2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ := by
    rw [radAvg_def, div_le_iff₀ hcard]
    calc ∑ ε : U → Bool, ‖∑ r : U, (boolSgn (ε r) : 𝕜) • y r.val‖
        ≤ ∑ _ε : U → Bool,
            (2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖) :=
          Finset.sum_le_sum fun ε _ ↦ hrad_le ε
      _ = 2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ *
            (Fintype.card (U → Bool) : ℝ) := by
          simp [mul_comm]
  calc Real.sqrt (∑ r : Fin m, ‖y r‖ ^ 2)
      ≤ 2162 * radAvg U (fun ε ↦ ‖∑ r : U, (boolSgn (ε r) : 𝕜) • y r.val‖) :=
        sqrt_sum_norm_sq_le_radAvg_one y
    _ ≤ 2162 * (2 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖) :=
        mul_le_mul_of_nonneg_left havg (by norm_num)
    _ = 4324 * (u.nnNormProjBound : ℝ) * ‖∑ n ∈ A, a n • u n‖ := by ring

end BasicOne

/-! ### Part 2: Grid-Bucket Quantization and 2-Level Dyadic Tail `ℓ^1`-Approximation -/

section TailL1Approx

variable {𝕜 : Type*} [RCLike 𝕜]

private def gridScalar (L : ℕ) (k : Fin L) : ℝ :=
  -1 + (2 * (k.val : ℝ) + 1) / (L : ℝ)

private def gridBucket {L : ℕ} (hL : 1 ≤ L) (x : ℝ) : Fin L :=
  ⟨min (Nat.floor ((x + 1) * (L : ℝ) / 2)) (L - 1), by omega⟩

private lemma abs_sub_gridScalar_le {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    |x - gridScalar L (gridBucket hL x)| ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hx' := abs_le.1 hx
  set u : ℝ := (x + 1) * (L : ℝ) / 2
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hLpos.le) (by norm_num)
  have hu_le : u ≤ (L : ℝ) := by dsimp only [u]; nlinarith
  set k : ℕ := Nat.floor u
  by_cases hlt : k < L
  · have hmin : (gridBucket hL x).val = k := Nat.min_eq_left (by omega : k ≤ L - 1)
    have hfl := Nat.floor_le hu_nn
    have hlt' := Nat.lt_floor_add_one u
    rw [gridScalar, hmin, abs_le]
    have hdiff : x - (-1 + (2 * (k : ℝ) + 1) / (L : ℝ)) =
        (2 * u - (2 * (k : ℝ) + 1)) / (L : ℝ) := by
      dsimp only [u]; field_simp [hLpos.ne']; ring
    rw [hdiff]
    exact ⟨by rw [← neg_div, div_le_div_iff_of_pos_right hLpos]; linarith,
      by rw [div_le_div_iff_of_pos_right hLpos]; linarith⟩
  · have hkL : L ≤ k := by omega
    have hmin : (gridBucket hL x).val = L - 1 := Nat.min_eq_right (by omega : L - 1 ≤ k)
    have hu_eq : u = (L : ℝ) := le_antisymm hu_le ((Nat.cast_le.2 hkL).trans (Nat.floor_le hu_nn))
    have hx1 : x = 1 := by
      have : (x + 1) * (L : ℝ) = 2 * (L : ℝ) := by dsimp only [u] at hu_eq; linarith
      nlinarith
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
    rw [gridScalar, hmin, hx1, hLm1]
    have hval : 1 - (-1 + (2 * ((L : ℝ) - 1) + 1) / (L : ℝ)) = 1 / (L : ℝ) := by
      field_simp [hLpos.ne']; ring
    rw [hval, abs_of_pos (div_pos zero_lt_one hLpos)]

private def gridVal (L : ℕ) (q : Fin L × Fin L) : 𝕜 :=
  (gridScalar L q.1 : 𝕜) + (gridScalar L q.2 : 𝕜) * RCLike.I

private def rcBucket {L : ℕ} (hL : 1 ≤ L) (z : 𝕜) : Fin L × Fin L :=
  (gridBucket hL (RCLike.re z), gridBucket hL (RCLike.im z))

private lemma norm_sub_gridVal_le {L : ℕ} (hL : 1 ≤ L) {z : 𝕜} (hz : ‖z‖ ≤ 1) :
    ‖z - gridVal (𝕜 := 𝕜) L (rcBucket hL z)‖ ≤ 2 / (L : ℝ) := by
  have hre : |RCLike.re z| ≤ 1 := (RCLike.abs_re_le_norm z).trans hz
  have him : |RCLike.im z| ≤ 1 := (RCLike.abs_im_le_norm z).trans hz
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h0 : (RCLike.I : 𝕜) = 0 <;> [simp [h0]; rw [RCLike.norm_I_of_ne_zero h0]]
  set dr : ℝ := RCLike.re z - gridScalar L (gridBucket hL (RCLike.re z))
  set di : ℝ := RCLike.im z - gridScalar L (gridBucket hL (RCLike.im z))
  have hsplit : z - gridVal (𝕜 := 𝕜) L (rcBucket hL z) = (dr : 𝕜) + (di : 𝕜) * RCLike.I := by
    have hz_eq : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
    dsimp only [gridVal, rcBucket, dr, di]; push_cast; linear_combination hz_eq
  rw [hsplit]
  calc ‖(dr : 𝕜) + (di : 𝕜) * RCLike.I‖ ≤ ‖(dr : 𝕜)‖ + ‖(di : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |dr| + |di| * ‖(RCLike.I : 𝕜)‖ := by rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ 1 / (L : ℝ) + (1 / (L : ℝ)) * 1 := add_le_add (abs_sub_gridScalar_le hL hre)
        (mul_le_mul (abs_sub_gridScalar_le hL him) hI (norm_nonneg _)
          (div_nonneg zero_le_one (Nat.cast_nonneg L)))
    _ = 2 / (L : ℝ) := by ring

/-- **Grid-bucket `ℓ^1`-approximation on tail subspaces `T_{[d, ∞)}`**:
for any `M`, `L ≥ 1`, `d = (L ^ 2) ^ M`, and vectors `y : Fin M → TsirelsonSpace 𝕜` supported
in `[d, ∞)`, there exist a finite index type `Γ` (with `Fintype.card Γ ≤ d`), normalized vectors
`e : Γ → TsirelsonSpace 𝕜` supported in `[d, ∞)`, and scalars `Y : Fin M → Γ → 𝕜` such that:
1. `∀ m, ‖y m - ∑ γ, Y m γ • e γ‖ ≤ (2 / L) * ∑ m', ‖y m'‖`, and
2. `∀ a : Γ → 𝕜, ∑ γ, ‖a γ‖ ≤ 12 * ‖∑ γ, a γ • e γ‖`. -/
theorem gridBucket_approx {M L : ℕ} (hL : 1 ≤ L) (y : Fin M → TsirelsonSpace 𝕜)
    (hy_tail : ∀ m n, n < (L ^ 2) ^ M → y m n = 0) :
    ∃ (Γ : Type) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (e : Γ → TsirelsonSpace 𝕜) (Y : Fin M → Γ → 𝕜),
      (∀ γ, ‖e γ‖ = 1) ∧
      (∀ γ n, n < (L ^ 2) ^ M → e γ n = 0) ∧
      (∀ m, ‖y m - ∑ γ, Y m γ • e γ‖ ≤ (2 / (L : ℝ)) * ∑ m' : Fin M, ‖y m'‖) ∧
      (∀ a : Γ → 𝕜, ∑ γ, ‖a γ‖ ≤ 12 * ‖∑ γ, a γ • e γ‖) := by
  classical
  set d : ℕ := (L ^ 2) ^ M
  have hd : 1 ≤ d := Nat.one_le_pow M (L ^ 2) (by positivity)
  let β := Fin M → Fin L × Fin L
  have hcard_β : Fintype.card β = d := by
    simp only [β, d, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_two]
  let g : ℕ → ℝ := fun n ↦ ∑ m : Fin M, ‖y m n‖
  have hg_nn (n : ℕ) : 0 ≤ g n := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg_tail {n : ℕ} (hn : n < d) : g n = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [hy_tail m n hn]
  have hg_enorm : tENorm g ≤ ENNReal.ofReal (∑ m : Fin M, ‖y m‖) := by
    calc tENorm g ≤ ∑ m : Fin M, tENorm (fun n ↦ ‖y m n‖) := tENorm_finset_sum_le _ _
      _ = ∑ m : Fin M, ENNReal.ofReal ‖y m‖ := Finset.sum_congr rfl fun m _ ↦ by
          rw [tENorm_norm_eq_enorm_one, ofReal_norm]
      _ = ENNReal.ofReal (∑ m : Fin M, ‖y m‖) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
  let bucketOf (n : ℕ) : β := fun m ↦
    if g n = 0 then (⟨0, hL⟩, ⟨0, hL⟩) else rcBucket hL (y m n / (g n : 𝕜))
  let uSeq (q : β) (n : ℕ) : ℝ := if bucketOf n = q then g n else 0
  have hu_nn (q : β) (n : ℕ) : 0 ≤ uSeq q n := by
    dsimp only [uSeq]; split_ifs <;> [exact hg_nn n; exact le_rfl]
  have hu_enorm (q : β) : convexENorm 1 (fun n ↦ (uSeq q n : 𝕜)) < ⊤ := by
    have hle : convexENorm 1 (fun n ↦ (uSeq q n : 𝕜)) ≤ tENorm g := by
      have h1 := convexENorm_rpow_eq_one (p := 1) (fun n : ℕ ↦ (uSeq q n : 𝕜))
      simp only [ENNReal.rpow_one, Real.rpow_one, RCLike.norm_ofReal] at h1
      rw [h1]
      exact tENorm_mono fun n ↦ by
        rw [abs_abs, abs_of_nonneg (hg_nn n)]
        dsimp only [uSeq]; split_ifs <;> [exact (abs_of_nonneg (hg_nn n)).le; simp [hg_nn n]]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hg_enorm ENNReal.ofReal_lt_top)
  let uVec (q : β) : TsirelsonSpace 𝕜 := ⟨fun n ↦ (uSeq q n : 𝕜), hu_enorm q⟩
  have hu_at (q : β) (n : ℕ) : uVec q n = (uSeq q n : 𝕜) := rfl
  let Γ := {q : β // uVec q ≠ 0}
  let e : Γ → TsirelsonSpace 𝕜 := fun γ ↦ ((‖uVec γ.val‖ : 𝕜)⁻¹) • uVec γ.val
  let Y : Fin M → Γ → 𝕜 := fun m γ ↦ gridVal (𝕜 := 𝕜) L (γ.val m) * (‖uVec γ.val‖ : 𝕜)
  have he_norm (γ : Γ) : ‖e γ‖ = 1 := by
    have hpos : 0 < ‖uVec γ.val‖ := norm_pos_iff.2 γ.property
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have he_tail (γ : Γ) (n : ℕ) (hn : n < d) : e γ n = 0 := by
    simp [e, TsirelsonConvexified.smul_apply, hu_at, uSeq, hg_tail hn]
  have hY_eq (m : Fin M) :
      ∑ γ : Γ, Y m γ • e γ = ∑ q : β, gridVal (𝕜 := 𝕜) L (q m) • uVec q := by
    have hterm (γ : Γ) : Y m γ • e γ = gridVal (𝕜 := 𝕜) L (γ.val m) • uVec γ.val := by
      have hne : (‖uVec γ.val‖ : 𝕜) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 γ.property).ne'
      dsimp only [Y, e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    simp_rw [hterm]
    have hbij : ∑ γ : Γ, gridVal (𝕜 := 𝕜) L (γ.val m) • uVec γ.val =
        ∑ q ∈ Finset.univ.filter (fun q : β ↦ uVec q ≠ 0),
          gridVal (𝕜 := 𝕜) L (q m) • uVec q :=
      Finset.sum_bij (fun γ _ ↦ γ.val)
        (fun γ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, γ.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ by
      have h0 : uVec q = 0 := by simpa using hnot
      simp [h0]
  have herr (m : Fin M) :
      ‖y m - ∑ γ : Γ, Y m γ • e γ‖ ≤ (2 / (L : ℝ)) * ∑ m' : Fin M, ‖y m'‖ := by
    rw [hY_eq m]
    have hpt (n : ℕ) :
        ‖(y m - ∑ q : β, gridVal (𝕜 := 𝕜) L (q m) • uVec q) n‖ ≤ (2 / (L : ℝ)) * g n := by
      rw [TsirelsonConvexified.sub_apply, TsirelsonConvexified.finset_sum_apply,
        Finset.sum_eq_single (bucketOf n)
          (fun q _ hne ↦ by simp [TsirelsonConvexified.smul_apply, hu_at, uSeq, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        TsirelsonConvexified.smul_apply, hu_at]
      simp only [uSeq, ↓reduceIte]
      have hle_g : ‖y m n‖ ≤ g n :=
        Finset.single_le_sum (f := fun m' : Fin M ↦ ‖y m' n‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ m)
      by_cases hg0 : g n = 0
      · have h0 : y m n = 0 := norm_le_zero_iff.1 (hle_g.trans_eq hg0)
        simp [h0, hg0]
      · have hg_pos : 0 < g n := lt_of_le_of_ne (hg_nn n) (Ne.symm hg0)
        have hgn0 : (g n : 𝕜) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hb : bucketOf n m = rcBucket hL (y m n / (g n : 𝕜)) := by simp [bucketOf, hg0]
        rw [hb]
        have hfac : y m n - gridVal (𝕜 := 𝕜) L (rcBucket hL (y m n / (g n : 𝕜))) * (g n : 𝕜) =
            (y m n / (g n : 𝕜) - gridVal (𝕜 := 𝕜) L (rcBucket hL (y m n / (g n : 𝕜)))) *
              (g n : 𝕜) := by
          field_simp [hgn0]
        have hrat : ‖y m n / (g n : 𝕜)‖ ≤ 1 := by
          rw [norm_div, RCLike.norm_ofReal, abs_of_pos hg_pos, div_le_one hg_pos]; exact hle_g
        rw [hfac, norm_mul, RCLike.norm_ofReal, abs_of_pos hg_pos]
        exact mul_le_mul_of_nonneg_right (norm_sub_gridVal_le hL hrat) hg_pos.le
    have henorm : ‖y m - ∑ q : β, gridVal (𝕜 := 𝕜) L (q m) • uVec q‖ₑ ≤
        ENNReal.ofReal ((2 / (L : ℝ)) * ∑ m' : Fin M, ‖y m'‖) := by
      rw [← tENorm_norm_eq_enorm_one]
      have hmono : tENorm (fun n ↦ ‖(y m - ∑ q : β, gridVal (𝕜 := 𝕜) L (q m) • uVec q) n‖) ≤
          tENorm ((2 / (L : ℝ)) • g) := tENorm_mono fun n ↦ by
        rw [abs_of_nonneg (norm_nonneg _), Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg (mul_nonneg (by positivity) (hg_nn n))]
        exact hpt n
      rw [show tENorm ((2 / (L : ℝ)) • g) = ‖2 / (L : ℝ)‖ₑ * tENorm g from
        convexENorm_smul (p := 1) _ _, Real.eNorm_eq_ofReal (by positivity)] at hmono
      exact (hmono.trans (mul_le_mul_right hg_enorm _)).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg L))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  have hl1 (a : Γ → 𝕜) : ∑ γ : Γ, ‖a γ‖ ≤ 12 * ‖∑ γ : Γ, a γ • e γ‖ := by
    let c : β → 𝕜 := fun q ↦ if h : uVec q ≠ 0 then a ⟨q, h⟩ / (‖uVec q‖ : 𝕜) else 0
    have hsum_eq : ∑ γ : Γ, a γ • e γ = ∑ q : β, c q • uVec q := by
      have hterm (γ : Γ) : a γ • e γ = c γ.val • uVec γ.val := by
        dsimp only [e, c]; rw [dite_eq_left γ.property, smul_smul, div_eq_mul_inv]
      simp_rw [hterm]
      have hbij : ∑ γ : Γ, c γ.val • uVec γ.val =
          ∑ q ∈ Finset.univ.filter (fun q : β ↦ uVec q ≠ 0), c q • uVec q :=
        Finset.sum_bij (fun γ _ ↦ γ.val)
          (fun γ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, γ.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ by
        have h0 : uVec q = 0 := by simpa using hnot
        simp [h0]
    have hnorm_sum_eq : ∑ γ : Γ, ‖a γ‖ = ∑ q : β, ‖c q‖ * ‖uVec q‖ := by
      have hterm (γ : Γ) : ‖a γ‖ = ‖c γ.val‖ * ‖uVec γ.val‖ := by
        have hpos : 0 < ‖uVec γ.val‖ := norm_pos_iff.2 γ.property
        dsimp only [c]
        rw [dite_eq_left γ.property, norm_div, RCLike.norm_ofReal,
          abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
      simp_rw [hterm]
      have hbij : ∑ γ : Γ, ‖c γ.val‖ * ‖uVec γ.val‖ =
          ∑ q ∈ Finset.univ.filter (fun q : β ↦ uVec q ≠ 0), ‖c q‖ * ‖uVec q‖ :=
        Finset.sum_bij (fun γ _ ↦ γ.val)
          (fun γ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, γ.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ by
        have h0 : uVec q = 0 := by simpa using hnot
        simp [h0]
    rw [hsum_eq, hnorm_sum_eq]
    set Za : TsirelsonSpace 𝕜 := ∑ q : β, c q • uVec q
    let eqv : Fin d ≃ β := (Fintype.equivFinOfCardEq hcard_β).symm
    let yDisj (i : Fin d) (n : ℕ) : ℝ := ‖c (eqv i)‖ * uSeq (eqv i) n
    have h12 := sum_tENorm_le_twelve_mul_tENorm_sum (y := yDisj) hd
      (fun i n ↦ mul_nonneg (norm_nonneg _) (hu_nn _ n))
      (fun i n hn ↦ by dsimp only [yDisj, uSeq]; rw [hg_tail hn]; split_ifs <;> simp)
    have hsum_coord (n : ℕ) : ∑ i : Fin d, yDisj i n = ‖Za n‖ := by
      rw [Equiv.sum_comp eqv (fun q : β ↦ ‖c q‖ * uSeq q n)]
      dsimp only [Za]
      rw [TsirelsonConvexified.finset_sum_apply,
        Finset.sum_eq_single (bucketOf n) (fun q _ hne ↦ by simp [uSeq, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (bucketOf n)
          (fun q _ hne ↦ by simp [TsirelsonConvexified.smul_apply, hu_at, uSeq, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        TsirelsonConvexified.smul_apply, hu_at, norm_mul, RCLike.norm_ofReal]
      simp [uSeq, abs_of_nonneg (hg_nn n)]
    have hterm_enorm (i : Fin d) :
        tENorm (yDisj i) = ENNReal.ofReal (‖c (eqv i)‖ * ‖uVec (eqv i)‖) := by
      have hu_abs : (fun n ↦ ‖(uVec (eqv i)) n‖) = uSeq (eqv i) := by
        ext n; rw [hu_at, RCLike.norm_ofReal, abs_of_nonneg (hu_nn _ n)]
      have hsm : tENorm (‖c (eqv i)‖ • uSeq (eqv i)) =
          ‖‖c (eqv i)‖‖ₑ * tENorm (uSeq (eqv i)) := convexENorm_smul (p := 1) _ _
      change tENorm (‖c (eqv i)‖ • uSeq (eqv i)) = _
      rw [hsm, Real.eNorm_eq_ofReal (norm_nonneg _), ← hu_abs,
        tENorm_norm_eq_enorm_one, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
    have hZa_enorm : tENorm (fun n ↦ ∑ i : Fin d, yDisj i n) = ‖Za‖ₑ := by
      rw [funext hsum_coord, tENorm_norm_eq_enorm_one]
    rw [← Equiv.sum_comp eqv (fun q : β ↦ ‖c q‖ * ‖uVec q‖)]
    simp_rw [hterm_enorm] at h12
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hZa_enorm, ← ofReal_norm,
      show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at h12
    exact ((ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h12)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨Γ, inferInstance, inferInstance, e, Y, he_norm, he_tail, herr, hl1⟩

private lemma sum_le_two_mul_tNorm_of_card_le_one {S : Finset ℕ} {y : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hS : ∀ j ∈ S, S.card ≤ j) :
    ∑ j ∈ S, y j ≤ 2 * tNorm (Tsirelson.restrict S y) := by
  classical
  by_cases hne : S.Nonempty
  · let k := S.card
    have hk1 : 1 ≤ k := Finset.Nonempty.card_pos hne
    let emb : Fin k ↪o ℕ := S.orderEmbOfFin rfl
    let E : Fin k → Finset ℕ := fun i ↦ {emb i}
    let f : Fin k → ℕ → ℝ := fun i n ↦ if n = emb i then 1 else 0
    have hE_adm : IsAdmissible E :=
      (isAdmissible_iff E).2 ⟨hk1, fun i ↦ Finset.singleton_nonempty _,
        fun i n hn ↦ by
          rw [Finset.mem_singleton.1 hn]
          exact hS _ (Finset.orderEmbOfFin_mem S rfl i),
        fun hij a ha b hb ↦ by
          rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
          exact emb.strictMono hij⟩
    have hfK (i : Fin k) : KPlus (f i) (E i) :=
      KPlus.single (emb i) (hk1.trans (hS _ (Finset.orderEmbOfFin_mem S rfl i)))
    have havg := KPlus.avg hE_adm hfK
    have hU : Finset.univ.biUnion E = S := by
      ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
      · intro hn
        have : n ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hn
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi.symm⟩
    have hval (n : ℕ) (hn : n ∈ S) : (1 / 2 : ℝ) * ∑ i : Fin k, f i n = 1 / 2 := by
      have : n ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hn
      obtain ⟨i₀, rfl⟩ := this
      rw [Finset.sum_eq_single i₀]
      · simp [f]
      · intro i _ hine; simp [f, emb.injective.ne hine.symm]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hpair :=
      havg.sum_mul_le_tNorm (x := Tsirelson.restrict S y) (tENorm_restrict_lt_top S y)
    rw [hU] at hpair
    have hlhs : ∑ j ∈ S, ((1 / 2 : ℝ) * ∑ i : Fin k, f i j) * |Tsirelson.restrict S y j| =
        (1 / 2 : ℝ) * ∑ j ∈ S, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hval j hj]
      simp only [restrict_apply, hj, ↓reduceIte, abs_of_nonneg (hy j)]
    rw [hlhs] at hpair
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (tNorm_nonneg _)

/-- **2-level dyadic `ℓ^1`-equivalence**: for `N ≥ 1` and `D ≤ N * 2 ^ (N * 2 ^ N)`,
every `x : TsirelsonSpace 𝕜` satisfies `∑ j ∈ Finset.Ico N D, ‖x j‖ ≤ 48 * ‖x‖`. -/
theorem sum_norm_Ico_le_fortyEight_mul_norm {N D : ℕ} (hN : 1 ≤ N)
    (hD : D ≤ N * 2 ^ (N * 2 ^ N)) (x : TsirelsonSpace 𝕜) :
    ∑ j ∈ Finset.Ico N D, ‖x j‖ ≤ 48 * ‖x‖ := by
  classical
  set R : ℕ := N * 2 ^ N
  have hNR : N ≤ R := Nat.le_mul_of_pos_right N (by positivity)
  let I (r : ℕ) : Finset ℕ := Finset.Ico (N * 2 ^ r) (N * 2 ^ (r + 1))
  have hsub : Finset.Ico N D ⊆ (Finset.range R).biUnion I := by
    intro j hj
    obtain ⟨hjN, hjD⟩ := Finset.mem_Ico.1 hj
    have hlt : j < N * 2 ^ R := lt_of_lt_of_le hjD hD
    have hex : ∃ r, j < N * 2 ^ (r + 1) := ⟨R, lt_of_lt_of_le hlt
      (Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ R)))⟩
    let r := Nat.find hex
    have hr_lt : j < N * 2 ^ (r + 1) := Nat.find_spec hex
    have hr_ge : N * 2 ^ r ≤ j := by
      cases hr0 : r with
      | zero => simpa using hjN
      | succ r' => exact not_lt.1 (Nat.find_min hex (by omega : r' < r))
    have hrR : r < R := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge)
      omega
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_range.2 hrR, Finset.mem_Ico.2 ⟨hr_ge, hr_lt⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range R) : Set ℕ) I := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j h1 h2
    obtain ⟨a1, b1⟩ := Finset.mem_Ico.1 h1
    obtain ⟨a2, b2⟩ := Finset.mem_Ico.1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_left N
        (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : r₁ + 1 ≤ r₂))
      omega
    · have := Nat.mul_le_mul_left N
        (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : r₂ + 1 ≤ r₁))
      omega
  have hdyadic (r : ℕ) :
      ∑ j ∈ I r, ‖x j‖ ≤ 2 * tNorm (Tsirelson.restrict (I r) (fun j ↦ ‖x j‖)) := by
    refine sum_le_two_mul_tNorm_of_card_le_one (fun _ ↦ norm_nonneg _) (S := I r) fun j hj ↦ ?_
    have h2 := (Finset.mem_Ico.1 hj).1
    rw [Nat.card_Ico, pow_succ, mul_two, mul_add]; omega
  have hband (a b : ℕ) (hab : a ≤ b) (hba : b - a ≤ N * 2 ^ a) :
      ∑ r ∈ Finset.Ico a b,
        tNorm (Tsirelson.restrict (I r) (fun j ↦ ‖x j‖)) ≤ 12 * ‖x‖ := by
    set K0 : ℕ := N * 2 ^ a
    have hK0 : 1 ≤ K0 := Nat.mul_pos hN (by positivity)
    have hba' : b - a ≤ K0 := hba
    let w (i : Fin K0) (j : ℕ) : ℝ :=
      if i.val < b - a then Tsirelson.restrict (I (a + i.val)) (fun k ↦ ‖x k‖) j else 0
    have hw_nn (i : Fin K0) (j : ℕ) : 0 ≤ w i j := by
      dsimp only [w]; split_ifs <;> [simp only [restrict_apply]; exact le_rfl]
      split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hw_supp (i : Fin K0) (j : ℕ) (hj : j < K0) : w i j = 0 := by
      dsimp only [w]; split_ifs with hi
      · simp only [restrict_apply]
        split_ifs with hjI
        · exfalso
          have h1 := (Finset.mem_Ico.1 hjI).1
          have h2 : K0 ≤ N * 2 ^ (a + i.val) := Nat.mul_le_mul_left N
            (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_add_right a i.val))
          omega
        · rfl
      · rfl
    have h12 := sum_tENorm_le_twelve_mul_tENorm_sum (y := w) hK0 hw_nn hw_supp
    have hsum_le (j : ℕ) : ∑ i : Fin K0, w i j ≤ ‖x j‖ := by
      by_cases hex : ∃ i : Fin K0, i.val < b - a ∧ j ∈ I (a + i.val)
      · obtain ⟨i₀, hi₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp [w, hi₀, restrict_apply, hj₀]
        · intro i _ hne
          dsimp only [w]; split_ifs with hi
          · simp only [restrict_apply]
            have hnot : j ∉ I (a + i.val) := by
              intro hj1
              have hdisj' : Disjoint (I (a + i₀.val)) (I (a + i.val)) := by
                rw [Finset.disjoint_left]; intro k hk1 hk2
                obtain ⟨c1, d1⟩ := Finset.mem_Ico.1 hk1
                obtain ⟨c2, d2⟩ := Finset.mem_Ico.1 hk2
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                · have := Nat.mul_le_mul_left N
                    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
                      (by omega : a + i.val + 1 ≤ a + i₀.val))
                  omega
                · have := Nat.mul_le_mul_left N
                    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
                      (by omega : a + i₀.val + 1 ≤ a + i.val))
                  omega
              exact Finset.disjoint_left.1 hdisj' hj₀ hj1
            simp [hnot]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∑ i : Fin K0, w i j = 0 := Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [w]; split_ifs with hi
          · simp [restrict_apply, hex i hi]
          · rfl
        rw [h0]; exact norm_nonneg _
    have hsum_enorm : tENorm (fun j ↦ ∑ i : Fin K0, w i j) ≤ ‖x‖ₑ := by
      rw [← tENorm_norm_eq_enorm_one]
      refine tENorm_mono fun j ↦ ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hw_nn i j), abs_of_nonneg (norm_nonneg _)]
      exact hsum_le j
    have hlhs : ∑ r ∈ Finset.Ico a b, ENNReal.ofReal
          (tNorm (Tsirelson.restrict (I r) (fun k ↦ ‖x k‖))) ≤
        ∑ i : Fin K0, tENorm (w i) := by
      have hsub_eq : ∑ r ∈ Finset.Ico a b, ENNReal.ofReal
            (tNorm (Tsirelson.restrict (I r) (fun k ↦ ‖x k‖))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin K0 ↦ i.val < b - a), tENorm (w i) := by
        refine Finset.sum_bij (fun r hr ↦ ⟨r - a, by
            obtain ⟨hra, hrb⟩ := Finset.mem_Ico.1 hr; omega⟩)
          (fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            obtain ⟨hra, hrb⟩ := Finset.mem_Ico.1 hr; dsimp only; omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have h1 := Finset.mem_Ico.1 hr₁
            have h2 := Finset.mem_Ico.1 hr₂
            have hv : r₁ - a = r₂ - a := congrArg Fin.val h
            omega)
          (fun i hi ↦ ⟨a + i.val, Finset.mem_Ico.2 ⟨by omega, by
              have := (Finset.mem_filter.1 hi).2; omega⟩,
            Fin.ext (by simp)⟩)
          (fun r hr ↦ by
            obtain ⟨hra, hrb⟩ := Finset.mem_Ico.1 hr
            have hw_eq : w ⟨r - a, by omega⟩ =
                Tsirelson.restrict (I r) (fun k ↦ ‖x k‖) := by
              ext j; dsimp only [w]
              simp only [show r - a < b - a by omega, ↓reduceIte,
                show a + (r - a) = r by omega]
            rw [hw_eq, tNorm_def, ENNReal.ofReal_toReal (tENorm_restrict_lt_top _ _).ne])
      rw [hsub_eq]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hcomb : ENNReal.ofReal (∑ r ∈ Finset.Ico a b,
          tNorm (Tsirelson.restrict (I r) (fun k ↦ ‖x k‖))) ≤
        ENNReal.ofReal (12 * ‖x‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ tNorm_nonneg _,
        ENNReal.ofReal_mul (by norm_num), ofReal_norm,
        show ENNReal.ofReal 12 = (12 : ℝ≥0∞) by norm_num]
      exact (hlhs.trans h12).trans (mul_le_mul_right hsum_enorm _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
  have hsplit_R : Finset.range R = Finset.Ico 0 N ∪ Finset.Ico N R := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_R : Disjoint (Finset.Ico 0 N) (Finset.Ico N R) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_Ico.1 h1).2; have := (Finset.mem_Ico.1 h2).1; omega
  calc ∑ j ∈ Finset.Ico N D, ‖x j‖
      ≤ ∑ j ∈ (Finset.range R).biUnion I, ‖x j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ∑ r ∈ Finset.range R, ∑ j ∈ I r, ‖x j‖ := Finset.sum_biUnion hdisj
    _ ≤ ∑ r ∈ Finset.range R, 2 * tNorm (Tsirelson.restrict (I r) (fun j ↦ ‖x j‖)) :=
        Finset.sum_le_sum fun r _ ↦ hdyadic r
    _ = 2 * ((∑ r ∈ Finset.Ico 0 N,
              tNorm (Tsirelson.restrict (I r) (fun j ↦ ‖x j‖))) +
            (∑ r ∈ Finset.Ico N R,
              tNorm (Tsirelson.restrict (I r) (fun j ↦ ‖x j‖)))) := by
        rw [← Finset.mul_sum, hsplit_R, Finset.sum_union hdisj_R]
    _ ≤ 2 * (12 * ‖x‖ + 12 * ‖x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (hband 0 N (Nat.zero_le N) (by simp))
          (hband N R hNR (by dsimp only [R]; omega))) (by norm_num)
    _ = 48 * ‖x‖ := by ring

/-- **Tail `ℓ^1`-Approximation Lemma**: for `N ≥ 1`, `M ≤ N`, `L ≥ 1` with
`L ^ 2 ≤ 2 ^ (2 ^ N)`, and `y : Fin M → TsirelsonSpace 𝕜` supported in `[N, ∞)`, there exist a
finite type `Γ`, normalized vectors `e : Γ → TsirelsonSpace 𝕜`, and scalars `Y : Fin M → Γ → 𝕜`
such that:
1. `∀ m, ‖y m - ∑ γ, Y m γ • e γ‖ ≤ (2 / L) * ∑ m', ‖y m'‖`, and
2. `∀ a : Γ → 𝕜, ∑ γ, ‖a γ‖ ≤ 60 * ‖∑ γ, a γ • e γ‖`. -/
theorem exists_tail_l1_approx {N M L : ℕ} (hN : 1 ≤ N) (hMN : M ≤ N) (hL : 1 ≤ L)
    (hL2 : L ^ 2 ≤ 2 ^ (2 ^ N)) (y : Fin M → TsirelsonSpace 𝕜)
    (hy_tail : ∀ m n, n < N → y m n = 0) :
    ∃ (Γ : Type) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (e : Γ → TsirelsonSpace 𝕜) (Y : Fin M → Γ → 𝕜),
      (∀ γ, ‖e γ‖ = 1) ∧
      (∀ m, ‖y m - ∑ γ, Y m γ • e γ‖ ≤
        (2 / (L : ℝ)) * ∑ m' : Fin M, ‖y m'‖) ∧
      (∀ a : Γ → 𝕜, ∑ γ, ‖a γ‖ ≤ 60 * ‖∑ γ, a γ • e γ‖) := by
  classical
  set D : ℕ := (L ^ 2) ^ M
  have hD_le : D ≤ N * 2 ^ (N * 2 ^ N) := by
    calc D = (L ^ 2) ^ M := rfl
      _ ≤ (2 ^ (2 ^ N)) ^ M := Nat.pow_le_pow_left hL2 M
      _ ≤ (2 ^ (2 ^ N)) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (2 ^ N * N) := (Nat.pow_mul 2 (2 ^ N) N).symm
      _ = 2 ^ (N * 2 ^ N) := by rw [mul_comm]
      _ ≤ N * 2 ^ (N * 2 ^ N) := Nat.le_mul_of_pos_left _ hN
  let P_low := (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.Ico N D)
  let yHigh (m : Fin M) : TsirelsonSpace 𝕜 := y m - P_low (y m)
  have hyHigh_tail (m : Fin M) (n : ℕ) (hn : n < D) : yHigh m n = 0 := by
    rw [TsirelsonConvexified.sub_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
      Tsirelson.restrict_apply]
    by_cases hNn : N ≤ n
    · have hmem : n ∈ Finset.Ico N D := Finset.mem_Ico.2 ⟨hNn, hn⟩
      simp [hmem]
    · have hnot : n ∉ Finset.Ico N D := fun h ↦ hNn (Finset.mem_Ico.1 h).1
      simp [hnot, hy_tail m n (not_le.1 hNn)]
  have hyHigh_norm (m : Fin M) : ‖yHigh m‖ ≤ ‖y m‖ := by
    refine TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ ?_
    rw [TsirelsonConvexified.sub_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
      Tsirelson.restrict_apply]
    split_ifs <;> simp
  obtain ⟨Γ₂, hF2, hD2, e₂, Y₂, he₂_norm, he₂_tail, he₂_err, he₂_l1⟩ :=
    gridBucket_approx hL yHigh hyHigh_tail
  let Γ₁ := {j : ℕ // j ∈ Finset.Ico N D}
  let Γ := Γ₁ ⊕ Γ₂
  let e : Γ → TsirelsonSpace 𝕜 :=
    Sum.elim (fun j ↦ TsirelsonConvexified.basisVec 𝕜 1 j.val) e₂
  let Y : Fin M → Γ → 𝕜 := fun m ↦ Sum.elim (fun j ↦ y m j.val) (Y₂ m)
  have he_norm (γ : Γ) : ‖e γ‖ = 1 := by
    cases γ with
    | inl j => exact TsirelsonConvexified.norm_basisVec 𝕜 1 j.val
    | inr γ₂ => exact he₂_norm γ₂
  have hPlow_eq (m : Fin M) :
      P_low (y m) = ∑ j : Γ₁, y m j.val • TsirelsonConvexified.basisVec 𝕜 1 j.val := by
    ext k
    rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply,
      TsirelsonConvexified.finset_sum_apply]
    by_cases hk : k ∈ Finset.Ico N D
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Γ₁)]
      · simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply]
      · intro j _ hj
        have hne : k ≠ j.val := fun h ↦ hj (Subtype.ext h.symm)
        simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ j.val := fun h ↦ hk (h ▸ j.property)
      simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
  have herr (m : Fin M) :
      ‖y m - ∑ γ : Γ, Y m γ • e γ‖ ≤
        (2 / (L : ℝ)) * ∑ m' : Fin M, ‖y m'‖ := by
    have hsplit : y m - ∑ γ : Γ, Y m γ • e γ =
        yHigh m - ∑ γ₂ : Γ₂, Y₂ m γ₂ • e₂ γ₂ := by
      rw [Fintype.sum_sum_type]; dsimp only [Y, e, yHigh]
      simp only [Sum.elim_inl, Sum.elim_inr, ← hPlow_eq m]; abel
    rw [hsplit]
    exact (he₂_err m).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m' _ ↦ hyHigh_norm m') (by positivity))
  have hl1 (a : Γ → 𝕜) :
      ∑ γ : Γ, ‖a γ‖ ≤ 60 * ‖∑ γ : Γ, a γ • e γ‖ := by
    set z : TsirelsonSpace 𝕜 := ∑ γ : Γ, a γ • e γ
    set z₁ : TsirelsonSpace 𝕜 :=
      ∑ j : Γ₁, a (Sum.inl j) • TsirelsonConvexified.basisVec 𝕜 1 j.val
    set z₂ : TsirelsonSpace 𝕜 := ∑ γ₂ : Γ₂, a (Sum.inr γ₂) • e₂ γ₂
    have hz_eq : z = z₁ + z₂ := by
      dsimp only [z, z₁, z₂, e]; rw [Fintype.sum_sum_type]; simp
    have hz₁_coord (k : ℕ) :
        z₁ k = if h : k ∈ Finset.Ico N D then a (Sum.inl ⟨k, h⟩) else 0 := by
      dsimp only [z₁]; rw [TsirelsonConvexified.finset_sum_apply]
      by_cases hk : k ∈ Finset.Ico N D
      · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Γ₁)]
        · simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply]
        · intro j _ hj
          have hne : k ≠ j.val := fun h ↦ hj (Subtype.ext h.symm)
          simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hk]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k ≠ j.val := fun h ↦ hk (h ▸ j.property)
        simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
    have hz₂_tail (k : ℕ) (hk : k < D) : z₂ k = 0 := by
      dsimp only [z₂]; rw [TsirelsonConvexified.finset_sum_apply]
      exact Finset.sum_eq_zero fun γ₂ _ ↦ by
        rw [TsirelsonConvexified.smul_apply, he₂_tail γ₂ k hk, mul_zero]
    have hz₁_le : ‖z₁‖ ≤ ‖z‖ :=
      TsirelsonConvexified.norm_le_of_norm_coord_le fun k ↦ by
        rw [hz_eq, TsirelsonConvexified.add_apply, hz₁_coord k]
        split_ifs with hk
        · rw [hz₂_tail k (Finset.mem_Ico.1 hk).2, add_zero]
        · simp
    have hz₂_le : ‖z₂‖ ≤ ‖z‖ :=
      TsirelsonConvexified.norm_le_of_norm_coord_le fun k ↦ by
        rw [hz_eq, TsirelsonConvexified.add_apply]
        by_cases hk : k < D
        · rw [hz₂_tail k hk, norm_zero]; exact norm_nonneg _
        · have hnot : k ∉ Finset.Ico N D := fun h ↦ hk (Finset.mem_Ico.1 h).2
          rw [hz₁_coord k, dite_eq_right hnot, zero_add]
    have hsum1 : ∑ j : Γ₁, ‖a (Sum.inl j)‖ ≤ 48 * ‖z‖ := by
      have hEq : ∑ j : Γ₁, ‖a (Sum.inl j)‖ = ∑ k ∈ Finset.Ico N D, ‖z₁ k‖ := by
        rw [← Finset.sum_coe_sort (Finset.Ico N D) (fun k ↦ ‖z₁ k‖)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hz₁_coord j.val, dite_eq_left j.property]
      rw [hEq]
      exact (sum_norm_Ico_le_fortyEight_mul_norm hN hD_le z₁).trans
        (mul_le_mul_of_nonneg_left hz₁_le (by norm_num))
    have hsum2 : ∑ γ₂ : Γ₂, ‖a (Sum.inr γ₂)‖ ≤ 12 * ‖z‖ :=
      (he₂_l1 (fun γ₂ ↦ a (Sum.inr γ₂))).trans
        (mul_le_mul_of_nonneg_left hz₂_le (by norm_num))
    rw [Fintype.sum_sum_type]; linarith
  exact ⟨Γ, inferInstance, inferInstance, e, Y, he_norm, herr, hl1⟩

end TailL1Approx

/-! ### Part 3: Anti-Euclideanity of `TsirelsonSpace 𝕜` -/

section AntiEuclidean

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Anti-Euclideanity of `TsirelsonSpace 𝕜`**: for every `C ≥ 1`, there exists `m : ℕ` such that
`TsirelsonSpace 𝕜` contains no `C`-complemented copy of `EuclideanSpace 𝕜 (Fin m)`. -/
theorem not_complemented_l2_tsirelson {C : ℝ} (hC : 1 ≤ C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (J : EuclideanSpace 𝕜 (Fin m) →L[𝕜] TsirelsonSpace 𝕜)
      (Q : TsirelsonSpace 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin m)),
      (∀ c, Q (J c) = c) → ‖J‖ ≤ C → ‖Q‖ ≤ C → False := by
  classical
  set M : ℕ := Nat.ceil ((769 * C ^ 2) ^ 2) + 1
  have hM1 : 1 ≤ M := by omega
  have hM_gt : 769 * C ^ 2 < Real.sqrt (M : ℝ) := by
    have h1 : (769 * C ^ 2) ^ 2 < (M : ℝ) := by
      have hle : (769 * C ^ 2) ^ 2 ≤ (Nat.ceil ((769 * C ^ 2) ^ 2) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil ((769 * C ^ 2) ^ 2) : ℝ) < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith
      linarith
    have h2 : Real.sqrt ((769 * C ^ 2) ^ 2) < Real.sqrt (M : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  set L : ℕ := Nat.ceil (4 * C ^ 2 * (M : ℝ) ^ 2) + 1
  have hL1 : 1 ≤ L := by omega
  set d : ℕ := (L ^ 2) ^ M
  set m : ℕ := M + d
  refine ⟨m, by omega, fun J Q hQJ hJ hQ ↦ ?_⟩
  -- Step 1: Restrict `J` to the kernel of the first `d` coordinates (`finrank ≥ M`).
  let Tlow : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] (Fin d → 𝕜) :=
    { toFun := fun c i ↦ J c i.val
      map_add' := fun c₁ c₂ ↦ by ext i; simp [TsirelsonConvexified.add_apply]
      map_smul' := fun r c ↦ by ext i; simp [TsirelsonConvexified.smul_apply] }
  let Ksub : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)) := LinearMap.ker Tlow
  have hfin_K : M ≤ Module.finrank 𝕜 Ksub := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Tlow
    have hdom : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = m := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hcod : Module.finrank 𝕜 (LinearMap.range Tlow) ≤ d := by
      calc Module.finrank 𝕜 (LinearMap.range Tlow)
          ≤ Module.finrank 𝕜 (Fin d → 𝕜) := Submodule.finrank_le _
        _ = d := by simp
    change M ≤ Module.finrank 𝕜 (LinearMap.ker Tlow)
    omega
  -- Pick an orthonormal family `b : Fin M → Ksub` via `stdOrthonormalBasis`.
  let ob := stdOrthonormalBasis 𝕜 Ksub
  let emb : Fin M ↪ Fin (Module.finrank 𝕜 Ksub) :=
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hfin_K⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let b : Fin M → EuclideanSpace 𝕜 (Fin m) := fun r ↦ (ob (emb r) : EuclideanSpace 𝕜 (Fin m))
  have hb_ortho : Orthonormal 𝕜 b := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_⟩
    · exact ob.orthonormal.1 (emb r)
    · simpa only [b, Submodule.coe_inner] using ob.orthonormal.2 (emb.injective.ne hne)
  -- Define `J₀ : ℓ₂^M → T_{[d, ∞)}` and `Q₀ : T → ℓ₂^M` with `Q₀ (J₀ e_r) = e_r`.
  let y : Fin M → TsirelsonSpace 𝕜 := fun r ↦ J (b r)
  have hy_tail (r : Fin M) (n : ℕ) (hn : n < d) : y r n = 0 := by
    have hmem : (ob (emb r) : EuclideanSpace 𝕜 (Fin m)) ∈ Ksub := (ob (emb r)).property
    have h0 : Tlow (b r) = 0 := hmem
    exact congrFun h0 ⟨n, hn⟩
  have hy_norm (r : Fin M) : ‖y r‖ ≤ C := by
    calc ‖J (b r)‖ ≤ ‖J‖ * ‖b r‖ := J.le_opNorm (b r)
      _ = ‖J‖ := by rw [hb_ortho.1 r, mul_one]
      _ ≤ C := hJ
  have hsum_y_norm : ∑ r : Fin M, ‖y r‖ ≤ (M : ℝ) * C := by
    calc ∑ r : Fin M, ‖y r‖ ≤ ∑ _r : Fin M, C := Finset.sum_le_sum fun r _ ↦ hy_norm r
      _ = (M : ℝ) * C := by simp
  obtain ⟨Γ, hFΓ, hDΓ, e, Y, he_norm, _, herr, hl1⟩ := gridBucket_approx hL1 y hy_tail
  have hL_ge : 4 * C ^ 2 * (M : ℝ) ^ 2 ≤ (L : ℝ) := by
    have h1 : 4 * C ^ 2 * (M : ℝ) ^ 2 ≤ (Nat.ceil (4 * C ^ 2 * (M : ℝ) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C ^ 2 * (M : ℝ) ^ 2) : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; linarith
    linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hCpos : 0 < C := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have herr_bound (r : Fin M) : ‖y r - ∑ γ : Γ, Y r γ • e γ‖ ≤ (2 * C * (M : ℝ))⁻¹ := by
    have hstep : (2 / (L : ℝ)) * ((M : ℝ) * C) ≤ (2 * C * (M : ℝ))⁻¹ := by
      rw [div_mul_eq_mul_div, le_inv_comm₀ (by positivity) (by positivity)]
      rw [inv_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact (herr r).trans ((mul_le_mul_of_nonneg_left hsum_y_norm (by positivity)).trans hstep)
  -- Apply Grothendieck's inequality to `Y : Matrix (Fin M) Γ 𝕜`.
  let uVec : Fin M → EuclideanSpace 𝕜 (Fin M) := fun r ↦ EuclideanSpace.single r 1
  let vVec : Γ → EuclideanSpace 𝕜 (Fin M) :=
    fun γ ↦ ((C : 𝕜)⁻¹) • WithLp.toLp 2 (fun r : Fin M ↦ ⟪b r, Q (e γ)⟫_𝕜)
  have hu_norm (r : Fin M) : ‖uVec r‖ ≤ 1 := by
    have hsq : ‖uVec r‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single r]
      · simp [uVec]
      · intro r' _ hr'; simp [uVec, hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq.le
  have hv_norm (γ : Γ) : ‖vVec γ‖ ≤ 1 := by
    have hbessel : ∑ r : Fin M, ‖⟪b r, Q (e γ)⟫_𝕜‖ ^ 2 ≤ ‖Q (e γ)‖ ^ 2 :=
      hb_ortho.sum_inner_products_le (Q (e γ))
    have hQ_le : ‖Q (e γ)‖ ≤ C := by
      calc ‖Q (e γ)‖ ≤ ‖Q‖ * ‖e γ‖ := Q.le_opNorm (e γ)
        _ = ‖Q‖ := by rw [he_norm γ, mul_one]
        _ ≤ C := hQ
    have hsq : ‖WithLp.toLp 2 (fun r : Fin M ↦ ⟪b r, Q (e γ)⟫_𝕜)‖ ≤ C := by
      refine (sq_le_sq₀ (norm_nonneg _) hCpos.le).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact hbessel.trans (pow_le_pow_left₀ (norm_nonneg _) hQ_le 2)
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hCpos, inv_mul_le_iff₀ hCpos, mul_one]
    exact hsq
  -- Bilinear norm bound of `Y`: `≤ 24 * C * √M`.
  have hbilin : ∀ (s : Fin M → 𝕜) (t : Γ → 𝕜), (∀ r, ‖s r‖ ≤ 1) → (∀ γ, ‖t γ‖ ≤ 1) →
      ‖∑ r : Fin M, ∑ γ : Γ, Y r γ * s r * t γ‖ ≤ 24 * C * Real.sqrt (M : ℝ) := by
    intro s t hs ht
    have h1 : ‖∑ r : Fin M, ∑ γ : Γ, Y r γ * s r * t γ‖ ≤
        ∑ γ : Γ, ‖∑ r : Fin M, s r * Y r γ‖ := by
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
      have hfac : ∑ r : Fin M, Y r γ * s r * t γ = (∑ r : Fin M, s r * Y r γ) * t γ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfac, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ht γ)
    have h2 : ∑ γ : Γ, ‖∑ r : Fin M, s r * Y r γ‖ ≤
        12 * ‖∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ‖ := by
      have hEq : ∑ γ : Γ, (∑ r : Fin M, s r * Y r γ) • e γ =
          ∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      rw [← hEq]; exact hl1 (fun γ ↦ ∑ r : Fin M, s r * Y r γ)
    have hJ_lin : ‖∑ r : Fin M, s r • y r‖ ≤ C * Real.sqrt (M : ℝ) := by
      have hEq : ∑ r : Fin M, s r • y r = J (∑ r : Fin M, s r • b r) := by
        simp only [y, map_sum, map_smul]
      rw [hEq]
      have hb_norm : ‖∑ r : Fin M, s r • b r‖ ≤ Real.sqrt (M : ℝ) := by
        have hsq_eq : ‖∑ r : Fin M, s r • b r‖ ^ 2 = ∑ r : Fin M, ‖s r‖ ^ 2 := by
          rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [inner_sum, map_sum, Finset.sum_eq_single r]
          · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb_ortho.1 r]
            simp [RCLike.conj_mul]
          · intro r' _ hr'
            rw [inner_smul_left, inner_smul_right, hb_ortho.2 hr'.symm, mul_zero, mul_zero,
              map_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsq : ‖∑ r : Fin M, s r • b r‖ ^ 2 ≤ (M : ℝ) := by
          rw [hsq_eq]
          calc ∑ r : Fin M, ‖s r‖ ^ 2 ≤ ∑ _r : Fin M, (1 : ℝ) ^ 2 :=
                Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hs r) 2
            _ = (M : ℝ) := by simp
        exact Real.le_sqrt_of_sq_le hsq
      exact (J.le_opNorm _).trans (mul_le_mul hJ hb_norm (norm_nonneg _) hCpos.le)
    have herr_sum : ‖(∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ) - ∑ r : Fin M, s r • y r‖ ≤
        C * Real.sqrt (M : ℝ) := by
      have hsub : (∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ) - ∑ r : Fin M, s r • y r =
          ∑ r : Fin M, s r • ((∑ γ : Γ, Y r γ • e γ) - y r) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
      rw [hsub]
      calc ‖∑ r : Fin M, s r • ((∑ γ : Γ, Y r γ • e γ) - y r)‖
          ≤ ∑ r : Fin M, ‖s r • ((∑ γ : Γ, Y r γ • e γ) - y r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin M, (2 * C * (M : ℝ))⁻¹ := Finset.sum_le_sum fun r _ ↦ by
            rw [norm_smul, norm_sub_rev]
            exact (mul_le_mul_of_nonneg_right (hs r) (norm_nonneg _)).trans
              ((one_mul _).le.trans (herr_bound r))
        _ = (M : ℝ) * (2 * C * (M : ℝ))⁻¹ := by simp
        _ = (2 * C)⁻¹ := by field_simp [hCpos.ne', hMpos.ne']
        _ ≤ C * Real.sqrt (M : ℝ) := by
            have h1 : (2 * C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have h2 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hM1)
            nlinarith
    have htri : ‖∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ‖ ≤ 2 * C * Real.sqrt (M : ℝ) := by
      have := norm_sub_norm_le
        (∑ r : Fin M, s r • ∑ γ : Γ, Y r γ • e γ) (∑ r : Fin M, s r • y r)
      linarith
    exact (h1.trans h2).trans (by linarith)
  have hgroth := Matrix.norm_sum_sum_mul_inner_le_sixteen_mul (Matrix.of Y)
    (fun s t hs ht ↦ by simpa only [Matrix.of_apply] using hbilin s t hs ht) hu_norm hv_norm
  -- Compute the inner product sum `≥ M / (2 * C)`.
  have hinner_eq : ∑ r : Fin M, ∑ γ : Γ, Y r γ * ⟪uVec r, vVec γ⟫_𝕜 =
      ((C : 𝕜)⁻¹) * ∑ r : Fin M, ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have h1 : ⟪uVec r, vVec γ⟫_𝕜 = ((C : 𝕜)⁻¹) * ⟪b r, Q (e γ)⟫_𝕜 := by
      dsimp only [uVec, vVec]
      rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h1, map_smul, inner_smul_right]; ring
  have hre_ge (r : Fin M) : (1 / 2 : ℝ) ≤ RCLike.re ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜 := by
    have hdiag : ⟪b r, Q (y r)⟫_𝕜 = 1 := by
      dsimp only [y]; rw [hQJ (b r), inner_self_eq_norm_sq_to_K, hb_ortho.1 r]; simp
    have herr_ip : ‖⟪b r, Q (y r)⟫_𝕜 - ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜‖ ≤ 1 / 2 := by
      rw [← inner_sub_right, ← map_sub]
      calc ‖⟪b r, Q (y r - ∑ γ : Γ, Y r γ • e γ)⟫_𝕜‖
          ≤ ‖b r‖ * ‖Q (y r - ∑ γ : Γ, Y r γ • e γ)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (C * ‖y r - ∑ γ : Γ, Y r γ • e γ‖) := by
            rw [hb_ortho.1 r]
            exact mul_le_mul_of_nonneg_left
              ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) zero_le_one
        _ ≤ C * (2 * C * (M : ℝ))⁻¹ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (herr_bound r) hCpos.le
        _ = (2 * (M : ℝ))⁻¹ := by field_simp [hCpos.ne', hMpos.ne']
        _ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by positivity) (by
              have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
              linarith)
    have hre_sub : |1 - RCLike.re ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜| ≤ 1 / 2 := by
      have h1 : 1 - RCLike.re ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜 =
          RCLike.re (⟪b r, Q (y r)⟫_𝕜 - ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜) := by
        rw [map_sub, hdiag, RCLike.one_re]
      rw [h1]; exact (RCLike.abs_re_le_norm _).trans herr_ip
    linarith [(abs_le.1 hre_sub).2]
  have hlhs_ge : (M : ℝ) / (2 * C) ≤ ‖∑ r : Fin M, ∑ γ : Γ, Y r γ * ⟪uVec r, vVec γ⟫_𝕜‖ := by
    rw [hinner_eq, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hCpos]
    have hsum_re :
        (M : ℝ) / 2 ≤ RCLike.re (∑ r : Fin M, ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜) := by
      rw [map_sum]
      calc (M : ℝ) / 2 = ∑ _r : Fin M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ r : Fin M, RCLike.re ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜 :=
            Finset.sum_le_sum fun r _ ↦ hre_ge r
    have hsum_norm : (M : ℝ) / 2 ≤ ‖∑ r : Fin M, ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜‖ :=
      hsum_re.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
    calc (M : ℝ) / (2 * C) = C⁻¹ * ((M : ℝ) / 2) := by ring
      _ ≤ C⁻¹ * ‖∑ r : Fin M, ⟪b r, Q (∑ γ : Γ, Y r γ • e γ)⟫_𝕜‖ :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.2 hCpos.le)
  have hcontra : (M : ℝ) / (2 * C) ≤ 384 * C * Real.sqrt (M : ℝ) := by
    have h1 : 16 * (24 * C * Real.sqrt (M : ℝ)) = 384 * C * Real.sqrt (M : ℝ) := by ring
    simpa only [Matrix.of_apply, h1] using hlhs_ge.trans hgroth
  have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
  have hle_sqrt : Real.sqrt (M : ℝ) ≤ 768 * C ^ 2 := by
    have h1 : (M : ℝ) ≤ 768 * C ^ 2 * Real.sqrt (M : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hcontra; linarith
    have hrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMpos
    nlinarith
  nlinarith

end AntiEuclidean

/-! ### Part 4: Finite Coordinate-Grid `1 / 2`-Net on `EuclideanSpace 𝕜 (Fin m)` -/

section HalfNet

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Elementary coordinate-grid `1 / 2`-net on the unit ball of `EuclideanSpace 𝕜 (Fin m)`**:
for `m ≥ 1`, there exists a finite set `S` of unit-ball vectors with
`S.card ≤ ((8 * m) ^ 2) ^ m` such that every `x` with `‖x‖ ≤ 1` lies within distance `1 / 2`
of some `y ∈ S`. -/
theorem exists_half_net_euclidean {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin m)),
      (∀ y ∈ S, ‖y‖ ≤ 1) ∧
      S.card ≤ ((8 * m) ^ 2) ^ m ∧
      (∀ x : EuclideanSpace 𝕜 (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 2) := by
  classical
  set L : ℕ := 8 * m
  have hL : 1 ≤ L := by omega
  let β := Fin m → Fin L × Fin L
  have hcard_β : Fintype.card β = ((8 * m) ^ 2) ^ m := by
    simp only [β, L, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_two]
  let rawPt (q : β) : EuclideanSpace 𝕜 (Fin m) :=
    WithLp.toLp 2 fun r : Fin m ↦ gridVal (𝕜 := 𝕜) L (q r)
  let netPt (q : β) : EuclideanSpace 𝕜 (Fin m) :=
    if ‖rawPt q‖ ≤ 1 then rawPt q else ((‖rawPt q‖ : 𝕜)⁻¹) • rawPt q
  let S : Finset (EuclideanSpace 𝕜 (Fin m)) := Finset.univ.image netPt
  refine ⟨S, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hy
    dsimp only [netPt]; split_ifs with hle
    · exact hle
    · have hpos : 0 < ‖rawPt q‖ := by linarith
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, hcard_β])
  · intro x hx
    let q : β := fun r ↦ rcBucket hL (x.ofLp r)
    refine ⟨netPt q, Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
    have hcoord_le (r : Fin m) : ‖x.ofLp r‖ ≤ 1 :=
      (PiLp.norm_apply_le x r).trans hx
    have hraw_dist : ‖x - rawPt q‖ ≤ 1 / 4 := by
      have hsq : ‖x - rawPt q‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ r : Fin m, ‖(x - rawPt q).ofLp r‖ ^ 2
            ≤ ∑ _r : Fin m, (2 / (L : ℝ)) ^ 2 := Finset.sum_le_sum fun r _ ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_sub_gridVal_le hL (hcoord_le r)) 2
          _ = (m : ℝ) * (2 / (8 * (m : ℝ))) ^ 2 := by
              simp [L]
          _ = 1 / (16 * (m : ℝ)) := by
              have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
              field_simp [hmpos.ne']; ring
          _ ≤ (1 / 4 : ℝ) ^ 2 := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
              exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
    dsimp only [netPt]; split_ifs with hle
    · linarith
    · have hgt : 1 < ‖rawPt q‖ := not_le.1 hle
      have hpos : 0 < ‖rawPt q‖ := by linarith
      have hproj_dist : ‖rawPt q - ((‖rawPt q‖ : 𝕜)⁻¹) • rawPt q‖ = ‖rawPt q‖ - 1 := by
        have hfac : rawPt q - ((‖rawPt q‖ : 𝕜)⁻¹) • rawPt q =
            (((‖rawPt q‖ - 1) / ‖rawPt q‖ : ℝ) : 𝕜) • rawPt q := by
          have hne : (‖rawPt q‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
          push_cast
          rw [sub_div, div_self hne, sub_smul, one_smul, one_div]
        rw [hfac, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos (by linarith) hpos),
          div_mul_cancel₀ _ hpos.ne']
      have hnorm_diff : ‖rawPt q‖ - 1 ≤ ‖x - rawPt q‖ := by
        have := norm_sub_norm_le (rawPt q) x
        rw [norm_sub_rev] at this; linarith
      calc ‖x - ((‖rawPt q‖ : 𝕜)⁻¹) • rawPt q‖
          ≤ ‖x - rawPt q‖ + ‖rawPt q - ((‖rawPt q‖ : 𝕜)⁻¹) • rawPt q‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖x - rawPt q‖ + (‖rawPt q‖ - 1) := by rw [hproj_dist]
        _ ≤ 2 * ‖x - rawPt q‖ := by linarith
        _ ≤ 1 / 2 := by linarith

end HalfNet

end PaperLib.TsirelsonOne

