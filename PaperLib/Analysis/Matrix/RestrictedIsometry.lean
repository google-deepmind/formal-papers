module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Optimization.FirstOrder.OptimalThresholding.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Restricted Isometry Property, Symmetric RIP Bounds, and Spark Rescaling

This module develops the Restricted Isometry Property (RIP) for finite-dimensional matrices over
`[RCLike 𝕜]`, the $k$-restricted isometry constant, canonical bridges to real and complex sparse
RIP carriers (`Matrix.IsRestrictedIsometry`, `PaperLib.Matrix.restrictedIsometryConst`, and
`Matrix.IsComplexRestrictedIsometry`), Eldar–Kutyniok symmetric tight RIP bounds, spark lower
bounds from RIP, and positive scalar rescaling from matrix spark to symmetric RIP.

## Main declarations

- `Matrix.HasRIPWith`, `Matrix.HasRIP`, `Matrix.ripConst`: the Restricted Isometry Property of
  sparsity order `k` with constant `δ ≥ 0`, existence of `δ ∈ (0, 1)`, and the $k$-restricted
  isometry constant.
- `Matrix.IsSymmetricRIP`: symmetric tight RIP of order `k`, requiring `G.HasRIP k` together with
  optimality of `1 - G.ripConst k` as greatest $k$-sparse lower bound and `1 + G.ripConst k`
  as least $k$-sparse upper bound.
- `Matrix.hasRIPWith_ripConst`, `Matrix.ripConst_lt_one_of_hasRIP`: attainment of
  `HasRIPWith` at `G.ripConst k` and strict bound `G.ripConst k < 1` under `G.HasRIP k`.
- `Matrix.hasRIPWith_real_iff_isRestrictedIsometry`,
  `Matrix.ripConst_real_eq_restrictedIsometryConst`,
  `Matrix.hasRIPWith_complex_iff_isComplexRestrictedIsometry`,
  `Matrix.hasRIPWith_map_ofReal_iff`: bridges connecting `Matrix.HasRIPWith` and
  `Matrix.ripConst` to `Matrix.IsRestrictedIsometry`, `PaperLib.Matrix.restrictedIsometryConst`,
  and `Matrix.IsComplexRestrictedIsometry`, plus real-to-`[RCLike 𝕜]` coefficient lifting.
- `Matrix.lt_spark_of_hasRIPWith`, `Matrix.min_le_card_of_hasRIPWith`: spark lower bound
  `(k : ℕ∞) < G.spark` and measurement dimension bound `min k (Fintype.card n) ≤ Fintype.card m`
  for `δ < 1`.
- `Matrix.exists_scaled_isSymmetricRIP_of_lt_spark`, `Matrix.exists_scaled_hasRIP_of_lt_spark`:
  every matrix `G` with `(k : ℕ∞) < G.spark` (`1 ≤ k`, `[Nonempty n]`) admits a positive real
  scalar `c > 0` such that `((c : 𝕜) • G).IsSymmetricRIP k` (and hence `((c : 𝕜) • G).HasRIP k`).
- `Matrix.exists_isSymmetricRIP_finTwo_finThree`, `Matrix.exists_hasRIP_and_not_isSymmetricRIP`:
  explicit `2 × 3` real witnesses separating `HasRIP` from `IsSymmetricRIP`.

## References

* Yahia Shabara, C. Emre Koksal, Eylem Ekici, *How Long to Estimate Sparse MIMO Channels*,
  arXiv:2101.07287 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Restricted Isometry Definitions and Basic API -/

section RIPDefinitions

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- A matrix `G : Matrix m n 𝕜` satisfies the Restricted Isometry Property (RIP) of order `k` with
constant `δ` if `0 ≤ δ` and every vector `x : n → 𝕜` of support size at most `k` satisfies
`(1 - δ) * ∑ j, ‖x j‖ ^ 2 ≤ ∑ i, ‖(G *ᵥ x) i‖ ^ 2 ≤ (1 + δ) * ∑ j, ‖x j‖ ^ 2`. -/
def HasRIPWith (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
    (1 - δ) * (∑ j : n, ‖x j‖ ^ 2) ≤ (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ∧
    (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ (1 + δ) * (∑ j : n, ‖x j‖ ^ 2)

theorem hasRIPWith_def (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) :
    G.HasRIPWith k δ =
      (0 ≤ δ ∧ ∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
        (1 - δ) * (∑ j : n, ‖x j‖ ^ 2) ≤ (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ∧
        (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ (1 + δ) * (∑ j : n, ‖x j‖ ^ 2)) := by rfl

@[grind =]
theorem hasRIPWith_iff {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ} :
    G.HasRIPWith k δ ↔
      0 ≤ δ ∧ ∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
        (1 - δ) * (∑ j : n, ‖x j‖ ^ 2) ≤ (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ∧
        (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ (1 + δ) * (∑ j : n, ‖x j‖ ^ 2) := Iff.rfl

/-- A matrix `G : Matrix m n 𝕜` satisfies the Restricted Isometry Property (RIP) of order `k` if
there exists `δ ∈ Set.Ioo (0 : ℝ) 1` such that `G.HasRIPWith k δ`. -/
def HasRIP (G : Matrix m n 𝕜) (k : ℕ) : Prop :=
  ∃ δ ∈ Set.Ioo (0 : ℝ) 1, G.HasRIPWith k δ

theorem hasRIP_def (G : Matrix m n 𝕜) (k : ℕ) :
    G.HasRIP k = (∃ δ ∈ Set.Ioo (0 : ℝ) 1, G.HasRIPWith k δ) := by rfl

@[simp, grind =]
theorem hasRIP_iff {G : Matrix m n 𝕜} {k : ℕ} :
    G.HasRIP k ↔ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, G.HasRIPWith k δ := Iff.rfl

/-- The $k$-restricted isometry constant of `G : Matrix m n 𝕜`, defined as the infimum of all
`δ : ℝ` such that `G.HasRIPWith k δ`. -/
noncomputable def ripConst (G : Matrix m n 𝕜) (k : ℕ) : ℝ :=
  sInf { δ : ℝ | G.HasRIPWith k δ }

theorem ripConst_def (G : Matrix m n 𝕜) (k : ℕ) :
    G.ripConst k = sInf { δ : ℝ | G.HasRIPWith k δ } := by rfl

/-- A matrix `G : Matrix m n 𝕜` satisfies the symmetric Restricted Isometry Property of order `k`
if `G.HasRIP k` holds and the tightest $k$-sparse lower and upper energy bounds of `G` are
symmetric about `1`, namely `1 - G.ripConst k` and `1 + G.ripConst k`. -/
def IsSymmetricRIP (G : Matrix m n 𝕜) (k : ℕ) : Prop :=
  G.HasRIP k ∧
    (∀ c : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
      c * (∑ j : n, ‖x j‖ ^ 2) ≤ ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) → c ≤ 1 - G.ripConst k) ∧
    (∀ C : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
      (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ C * (∑ j : n, ‖x j‖ ^ 2)) → 1 + G.ripConst k ≤ C)

theorem isSymmetricRIP_def (G : Matrix m n 𝕜) (k : ℕ) :
    G.IsSymmetricRIP k =
      (G.HasRIP k ∧
        (∀ c : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
          c * (∑ j : n, ‖x j‖ ^ 2) ≤ ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) → c ≤ 1 - G.ripConst k) ∧
        (∀ C : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
          (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ C * (∑ j : n, ‖x j‖ ^ 2)) →
          1 + G.ripConst k ≤ C)) := by rfl

@[simp, grind =]
theorem isSymmetricRIP_iff {G : Matrix m n 𝕜} {k : ℕ} :
    G.IsSymmetricRIP k ↔
      G.HasRIP k ∧
        (∀ c : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
          c * (∑ j : n, ‖x j‖ ^ 2) ≤ ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) → c ≤ 1 - G.ripConst k) ∧
        (∀ C : ℝ, (∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
          (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ C * (∑ j : n, ‖x j‖ ^ 2)) →
          1 + G.ripConst k ≤ C) := Iff.rfl

/-- Every matrix trivially satisfies `HasRIPWith 0 δ` for every `δ ≥ 0`. -/
@[simp]
theorem hasRIPWith_zero (G : Matrix m n 𝕜) {δ : ℝ} (hδ : 0 ≤ δ) : G.HasRIPWith 0 δ := by
  refine ⟨hδ, fun x hx ↦ ?_⟩
  have h0 : x = 0 := by
    ext j
    by_contra hj
    have hpos : 0 < (Function.support x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
    omega
  simp [h0]

/-- `HasRIPWith` is monotone downward in the sparsity order `k`. -/
theorem hasRIPWith_mono_order {G : Matrix m n 𝕜} {k₁ k₂ : ℕ} {δ : ℝ}
    (hk : k₁ ≤ k₂) (h : G.HasRIPWith k₂ δ) : G.HasRIPWith k₁ δ :=
  ⟨h.1, fun x hx ↦ h.2 x (hx.trans hk)⟩

/-- `HasRIPWith` is monotone upward in the constant `δ`. -/
theorem hasRIPWith_mono_const {G : Matrix m n 𝕜} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (h : G.HasRIPWith k δ₁) : G.HasRIPWith k δ₂ := by
  refine ⟨h.1.trans hδ, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h.2 x hx
  have hnorm : 0 ≤ ∑ j : n, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hδ 1) hnorm).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (add_le_add_right hδ 1) hnorm)⟩

/-- The identity matrix satisfies `HasRIPWith k δ` for every `k : ℕ` and `δ ≥ 0`. -/
theorem hasRIPWith_one [DecidableEq n] {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 : Matrix n n 𝕜).HasRIPWith k δ := by
  refine ⟨hδ, fun x _ ↦ ?_⟩
  have hnorm : 0 ≤ ∑ j : n, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [one_mulVec]
  constructor <;> nlinarith

/-- Characterization of `(c • G).HasRIPWith k δ` for any nonzero scalar `c : 𝕜`. -/
theorem hasRIPWith_smul_iff {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ} {c : 𝕜} (hc : c ≠ 0) :
    (c • G).HasRIPWith k δ ↔
      0 ≤ δ ∧ ∀ x : n → 𝕜, (Function.support x).ncard ≤ k →
        ((1 - δ) / ‖c‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) ≤ (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ∧
        (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ ((1 + δ) / ‖c‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) := by
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  rw [hasRIPWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have hsmul : ∑ i : m, ‖((c • G) *ᵥ x) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hsmul]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hc2]
      linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
      linarith
  · rintro ⟨hlo, hhi⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hc2] at hlo
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2] at hhi
    exact ⟨by linarith, by linarith⟩

/-- Scaling `G` by a unit-norm scalar `u : 𝕜` (`‖u‖ = 1`) preserves `HasRIPWith`. -/
theorem hasRIPWith_smul_of_norm_eq_one {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ} {u : 𝕜}
    (hu : ‖u‖ = 1) : (u • G).HasRIPWith k δ ↔ G.HasRIPWith k δ := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [hasRIPWith_smul_iff hu0, hu, one_pow, div_one, div_one, hasRIPWith_iff]

/-- Reindexing rows and columns by equivalences preserves `HasRIPWith`. -/
theorem hasRIPWith_reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) :
    (G.reindex em en).HasRIPWith k δ ↔ G.HasRIPWith k δ := by
  constructor
  · intro h
    refine ⟨h.1, fun x hx ↦ ?_⟩
    let x' : n' → 𝕜 := x ∘ en.symm
    have hx' : (Function.support x').ncard ≤ k := by
      have hsupp : Function.support x' = en '' Function.support x := by
        ext j'; simp [x', Function.mem_support]
      rw [hsupp, Set.ncard_image_of_injective _ en.injective]
      exact hx
    obtain ⟨hlo, hhi⟩ := h.2 x' hx'
    have hnx : ∑ j' : n', ‖x' j'‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 :=
      Fintype.sum_equiv en.symm (fun j' ↦ ‖x (en.symm j')‖ ^ 2) (fun j ↦ ‖x j‖ ^ 2) (fun _ ↦ rfl)
    have hnGx : ∑ i' : m', ‖((G.reindex em en) *ᵥ x') i'‖ ^ 2 =
        ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
      refine Fintype.sum_equiv em.symm _ _ fun i' ↦ ?_
      have hi : ((G.reindex em en) *ᵥ x') i' = (G *ᵥ x) (em.symm i') := by
        simp [Matrix.mulVec, dotProduct, x', ← en.sum_comp]
      rw [hi]
    rw [hnx, hnGx] at hlo hhi
    exact ⟨hlo, hhi⟩
  · intro h
    refine ⟨h.1, fun x' hx' ↦ ?_⟩
    let x : n → 𝕜 := x' ∘ en
    have hx : (Function.support x).ncard ≤ k := by
      have hsupp : Function.support x' = en '' Function.support x := by
        ext j'; simp [x, Function.mem_support]
      rw [hsupp, Set.ncard_image_of_injective _ en.injective] at hx'
      exact hx'
    obtain ⟨hlo, hhi⟩ := h.2 x hx
    have hnx : ∑ j' : n', ‖x' j'‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 :=
      (Fintype.sum_equiv en (fun j ↦ ‖x' (en j)‖ ^ 2) (fun j' ↦ ‖x' j'‖ ^ 2) (fun _ ↦ rfl)).symm
    have hnGx : ∑ i' : m', ‖((G.reindex em en) *ᵥ x') i'‖ ^ 2 =
        ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
      refine Fintype.sum_equiv em.symm _ _ fun i' ↦ ?_
      have hi : ((G.reindex em en) *ᵥ x') i' = (G *ᵥ x) (em.symm i') := by
        simp [Matrix.mulVec, dotProduct, x, ← en.sum_comp]
      rw [hi]
    rw [← hnx, ← hnGx] at hlo hhi
    exact ⟨hlo, hhi⟩

/-- Passing to a submatrix along row and column equivalences preserves `HasRIPWith`. -/
@[simp]
theorem hasRIPWith_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    (em : m' ≃ m) (en : n' ≃ n) (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) :
    (G.submatrix em en).HasRIPWith k δ ↔ G.HasRIPWith k δ :=
  hasRIPWith_reindex em.symm en.symm G k δ

/-- Entrywise star conjugation preserves `HasRIPWith`. -/
theorem hasRIPWith_map_star (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) :
    (G.map star).HasRIPWith k δ ↔ G.HasRIPWith k δ := by
  have hcore : ∀ M : Matrix m n 𝕜, M.HasRIPWith k δ → (M.map star).HasRIPWith k δ := by
    intro M hM
    refine ⟨hM.1, fun x hx ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hM.2 (fun j ↦ star (x j)) (by simpa [Function.support] using hx)
    have hnx : ∑ j : n, ‖star (x j)‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 := by simp
    have hnMx : ∑ i : m, ‖((M.map star) *ᵥ x) i‖ ^ 2 =
        ∑ i : m, ‖(M *ᵥ (fun j ↦ star (x j))) i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((M.map star) *ᵥ x) i = star ((M *ᵥ (fun j ↦ star (x j))) i) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hi, norm_star]
    rw [hnx] at hlo hhi
    rw [hnMx]
    exact ⟨hlo, hhi⟩
  refine ⟨fun h ↦ ?_, hcore G⟩
  have hss : (G.map star).map star = G := by ext i j; simp
  rw [← hss]
  exact hcore (G.map star) h

/-- Entrywise `starRingEnd` conjugation preserves `HasRIPWith`. -/
@[simp]
theorem hasRIPWith_map_starRingEnd (G : Matrix m n 𝕜) (k : ℕ) (δ : ℝ) :
    (G.map (starRingEnd 𝕜)).HasRIPWith k δ ↔ G.HasRIPWith k δ := by
  have hmap : G.map (starRingEnd 𝕜) = G.map star := by
    ext i j; simp [RCLike.star_def]
  rw [hmap]
  exact hasRIPWith_map_star G k δ

/-- `Matrix.ripConst G k` is always nonnegative. -/
theorem ripConst_nonneg (G : Matrix m n 𝕜) (k : ℕ) : 0 ≤ G.ripConst k := by
  rw [ripConst_def]
  exact Real.sInf_nonneg fun _ hδ ↦ hδ.1

/-- If `G.HasRIPWith k δ`, then `G.ripConst k ≤ δ`. -/
theorem ripConst_le_of_hasRIPWith {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ}
    (h : G.HasRIPWith k δ) : G.ripConst k ≤ δ :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ h

/-- Whenever `G.HasRIPWith k δ` holds for some `δ : ℝ`, `G` attains `HasRIPWith` at
`G.ripConst k`. -/
theorem hasRIPWith_ripConst {G : Matrix m n 𝕜} {k : ℕ}
    (hex : ∃ δ : ℝ, G.HasRIPWith k δ) :
    G.HasRIPWith k (G.ripConst k) := by
  refine ⟨ripConst_nonneg G k, fun x hx ↦ ?_⟩
  set S : Set ℝ := { δ : ℝ | G.HasRIPWith k δ }
  have hne : S.Nonempty := hex
  have hle : ∀ δ ∈ S,
      (1 - δ) * (∑ j : n, ‖x j‖ ^ 2) ≤ (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ∧
      (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) ≤ (1 + δ) * (∑ j : n, ‖x j‖ ^ 2) :=
    fun δ hδ ↦ hδ.2 x hx
  set N : ℝ := ∑ j : n, ‖x j‖ ^ 2
  set M : ℝ := ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun (j : n) _ ↦ sq_nonneg ‖x j‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun (i : m) _ ↦ sq_nonneg ‖(G *ᵥ x) i‖
  constructor
  · by_contra! hlt
    change M < (1 - G.ripConst k) * N at hlt
    have hNpos : 0 < N := by
      rcases eq_or_lt_of_le hN0 with h0 | hpos
      · rw [← h0, mul_zero] at hlt
        linarith
      · exact hpos
    set ε : ℝ := ((1 - G.ripConst k) * N - M) / (2 * N)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨δ, hδS, hδlt⟩ : ∃ δ ∈ S, δ < G.ripConst k + ε := by
      refine exists_lt_of_csInf_lt hne ?_
      rw [← ripConst_def]
      linarith
    have hlo : (1 - δ) * N ≤ M := (hle δ hδS).1
    have hmul := mul_lt_mul_of_pos_right hδlt hNpos
    have hcalc : (G.ripConst k + ε) * N =
        G.ripConst k * N + ((1 - G.ripConst k) * N - M) / 2 := by
      dsimp [ε]
      field_simp [hNpos.ne']
    linarith
  · by_contra! hlt
    change (1 + G.ripConst k) * N < M at hlt
    have hNpos : 0 < N := by
      rcases eq_or_lt_of_le hN0 with h0 | hpos
      · have hMx0 : M = 0 := by
          have hx0 : ∀ j : n, x j = 0 := fun j ↦ by
            have hj := (Finset.sum_eq_zero_iff_of_nonneg fun (u : n) _ ↦ sq_nonneg ‖x u‖).mp
              h0.symm j (Finset.mem_univ j)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
          have hxv0 : x = 0 := funext hx0
          simp [M, hxv0]
        rw [← h0, mul_zero, hMx0] at hlt
        linarith
      · exact hpos
    set ε : ℝ := (M - (1 + G.ripConst k) * N) / (2 * N)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨δ, hδS, hδlt⟩ : ∃ δ ∈ S, δ < G.ripConst k + ε := by
      refine exists_lt_of_csInf_lt hne ?_
      rw [← ripConst_def]
      linarith
    have hhi : M ≤ (1 + δ) * N := (hle δ hδS).2
    have hmul := mul_lt_mul_of_pos_right hδlt hNpos
    have hcalc : (G.ripConst k + ε) * N =
        G.ripConst k * N + (M - (1 + G.ripConst k) * N) / 2 := by
      dsimp [ε]
      field_simp [hNpos.ne']
    linarith

/-- If `G.HasRIP k`, then `G.ripConst k < 1`. -/
theorem ripConst_lt_one_of_hasRIP {G : Matrix m n 𝕜} {k : ℕ} (h : G.HasRIP k) :
    G.ripConst k < 1 := by
  obtain ⟨δ, ⟨_, hδ1⟩, hrip⟩ := h
  exact (ripConst_le_of_hasRIPWith hrip).trans_lt hδ1

/-- The order-`0` restricted isometry constant of any matrix is `0`. -/
@[simp]
theorem ripConst_zero (G : Matrix m n 𝕜) : G.ripConst 0 = 0 :=
  le_antisymm (ripConst_le_of_hasRIPWith (hasRIPWith_zero G le_rfl)) (ripConst_nonneg G 0)

/-- The $k$-restricted isometry constant of the identity matrix is `0`. -/
@[simp]
theorem ripConst_one [DecidableEq n] (k : ℕ) : (1 : Matrix n n 𝕜).ripConst k = 0 :=
  le_antisymm (ripConst_le_of_hasRIPWith (hasRIPWith_one le_rfl))
    (ripConst_nonneg (1 : Matrix n n 𝕜) k)

/-- Reindexing rows and columns by equivalences preserves `Matrix.ripConst`. -/
theorem ripConst_reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (G : Matrix m n 𝕜) (k : ℕ) :
    (G.reindex em en).ripConst k = G.ripConst k := by
  simp only [ripConst_def, hasRIPWith_reindex]

/-- Passing to a submatrix along row and column equivalences preserves `Matrix.ripConst`. -/
@[simp]
theorem ripConst_submatrix_equiv {m' n' : Type*} [Fintype m'] [Fintype n']
    (em : m' ≃ m) (en : n' ≃ n) (G : Matrix m n 𝕜) (k : ℕ) :
    (G.submatrix em en).ripConst k = G.ripConst k :=
  ripConst_reindex em.symm en.symm G k

/-- Entrywise star conjugation preserves `Matrix.ripConst`. -/
theorem ripConst_map_star (G : Matrix m n 𝕜) (k : ℕ) :
    (G.map star).ripConst k = G.ripConst k := by
  simp only [ripConst_def, hasRIPWith_map_star]

/-- Entrywise `starRingEnd` conjugation preserves `Matrix.ripConst`. -/
@[simp]
theorem ripConst_map_starRingEnd (G : Matrix m n 𝕜) (k : ℕ) :
    (G.map (starRingEnd 𝕜)).ripConst k = G.ripConst k := by
  simp only [ripConst_def, hasRIPWith_map_starRingEnd]

/-- For `[Nonempty n]` and `1 ≤ k`, the identity matrix satisfies `IsSymmetricRIP k`. -/
theorem isSymmetricRIP_one [DecidableEq n] [Nonempty n] {k : ℕ} (hk : 1 ≤ k) :
    (1 : Matrix n n 𝕜).IsSymmetricRIP k := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let e : n → 𝕜 := Pi.single j₀ 1
  have he_supp : (Function.support e).ncard ≤ k := by
    have hsub : Function.support e ⊆ ({j₀} : Set n) := by
      intro j hj
      by_contra hj0
      exact hj (Pi.single_eq_of_ne hj0 1)
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton j₀)).trans (by simpa using hk)
  have he_norm : ∑ j : n, ‖e j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [e]
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, hasRIPWith_one (by norm_num)⟩, ?_, ?_⟩
  · intro c hc
    have h1 := hc e he_supp
    simp only [one_mulVec, he_norm, mul_one, ripConst_one, sub_zero] at h1 ⊢
    exact h1
  · intro C hC
    have h1 := hC e he_supp
    simp only [one_mulVec, he_norm, mul_one, ripConst_one, add_zero] at h1 ⊢
    exact h1

end RIPDefinitions

/-! ### 2. Bridges with Real and Complex Sparse RIP Carriers -/

section RIPBridges

/-- Equivalence between `Matrix.HasRIPWith` over `ℝ` and `Matrix.IsRestrictedIsometry`. -/
theorem hasRIPWith_real_iff_isRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) (k : ℕ) (δ : ℝ) :
    G.HasRIPWith k δ ↔ G.IsRestrictedIsometry k δ := by
  rw [hasRIPWith_iff, isRestrictedIsometry_iff]
  have hsupp (x : n → ℝ) : (Function.support x).ncard ≤ k ↔ IsSparseVec k x := by
    rw [isSparseVec_iff_card_sparseSupport_le]
    have hset : Function.support x = (sparseSupport x : Set n) := by
      ext j
      simp [Function.mem_support, mem_sparseSupport_iff]
    rw [hset, Set.ncard_coe_finset]
  have hnorm_n (y : n → ℝ) : (∑ j : n, ‖y j‖ ^ 2) = vecL2NormSq y := by
    rw [vecL2NormSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hnorm_m (y : m → ℝ) : (∑ i : m, ‖y i‖ ^ 2) = vecL2NormSq y := by
    rw [vecL2NormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp_rw [hsupp x, hnorm_n x, hnorm_m (G *ᵥ x)]

/-- Over `ℝ`, `Matrix.ripConst` coincides with `PaperLib.Matrix.restrictedIsometryConst`. -/
theorem ripConst_real_eq_restrictedIsometryConst {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) (k : ℕ) :
    G.ripConst k = PaperLib.Matrix.restrictedIsometryConst G k := by
  rw [ripConst_def, PaperLib.Matrix.restrictedIsometryConst_def]
  simp_rw [hasRIPWith_real_iff_isRestrictedIsometry]

/-- Equivalence between `Matrix.HasRIPWith` over `ℂ` and
`Matrix.IsComplexRestrictedIsometry`. -/
theorem hasRIPWith_complex_iff_isComplexRestrictedIsometry {m n : Type*}
    [Fintype m] [Fintype n] (G : Matrix m n ℂ) (k : ℕ) (δ : ℝ) :
    G.HasRIPWith k δ ↔ G.IsComplexRestrictedIsometry k δ := by
  rw [hasRIPWith_iff, isComplexRestrictedIsometry_iff]
  have hsupp (x : n → ℂ) :
      (Function.support x).ncard ≤ k ↔ IsComplexSparseVec k x := by
    rw [isComplexSparseVec_iff]
    have hset : Function.support x = (complexSparseSupport x : Set n) := by
      ext j
      simp [Function.mem_support, mem_complexSparseSupport_iff]
    rw [hset, Set.ncard_coe_finset]
  have hnorm_n (y : n → ℂ) : (∑ j : n, ‖y j‖ ^ 2) = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hnorm_m (y : m → ℂ) : (∑ i : m, ‖y i‖ ^ 2) = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp_rw [hsupp x, hnorm_n x, hnorm_m (G *ᵥ x)]

/-- Real matrices preserve `Matrix.HasRIPWith` under scalar inclusion
`algebraMap ℝ 𝕜` into any `[RCLike 𝕜]`. -/
theorem hasRIPWith_map_ofReal_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) (k : ℕ) (δ : ℝ) :
    (G.map (algebraMap ℝ 𝕜)).HasRIPWith k δ ↔ G.HasRIPWith k δ := by
  constructor
  · intro h
    refine ⟨h.1, fun x hx ↦ ?_⟩
    let x' : n → 𝕜 := fun j ↦ algebraMap ℝ 𝕜 (x j)
    have hx' : (Function.support x').ncard ≤ k := by
      have hsupp : Function.support x' = Function.support x := by
        ext j
        simp [x', Function.mem_support, RCLike.algebraMap_eq_ofReal]
      rw [hsupp]
      exact hx
    have hnx : ∑ j : n, ‖x' j‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x', RCLike.algebraMap_eq_ofReal, Real.norm_eq_abs]
    have hnGx : ∑ i : m, ‖((G.map (algebraMap ℝ 𝕜)) *ᵥ x') i‖ ^ 2 =
        ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((G.map (algebraMap ℝ 𝕜)) *ᵥ x') i = algebraMap ℝ 𝕜 ((G *ᵥ x) i) := by
        simp [Matrix.mulVec, dotProduct, x', map_sum, map_mul]
      rw [hi, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs]
    have hbound := h.2 x' hx'
    rw [hnx, hnGx] at hbound
    exact hbound
  · intro h
    refine ⟨h.1, fun x hx ↦ ?_⟩
    let u : n → ℝ := fun j ↦ RCLike.re (x j)
    let v : n → ℝ := fun j ↦ RCLike.im (x j)
    have hu_supp : (Function.support u).ncard ≤ k := by
      have hsub : Function.support u ⊆ Function.support x := fun j hj hx0 ↦ by
        apply hj
        simp [u, hx0]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hx
    have hv_supp : (Function.support v).ncard ≤ k := by
      have hsub : Function.support v ⊆ Function.support x := fun j hj hx0 ↦ by
        apply hj
        simp [v, hx0]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hx
    have hnx : ∑ j : n, ‖x j‖ ^ 2 =
        (∑ j : n, ‖u j‖ ^ 2) + (∑ j : n, ‖v j‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.norm_sq_eq_def]
      simp [u, v, Real.norm_eq_abs, sq]
    have hre_mv (i : m) : RCLike.re (((G.map (algebraMap ℝ 𝕜)) *ᵥ x) i) = (G *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
        RCLike.algebraMap_eq_ofReal, RCLike.re_ofReal_mul, u]
    have him_mv (i : m) : RCLike.im (((G.map (algebraMap ℝ 𝕜)) *ᵥ x) i) = (G *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
        RCLike.algebraMap_eq_ofReal, RCLike.im_ofReal_mul, v]
    have hnGx : ∑ i : m, ‖((G.map (algebraMap ℝ 𝕜)) *ᵥ x) i‖ ^ 2 =
        (∑ i : m, ‖(G *ᵥ u) i‖ ^ 2) + (∑ i : m, ‖(G *ᵥ v) i‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.norm_sq_eq_def, hre_mv i, him_mv i]
      simp [Real.norm_eq_abs, sq]
    obtain ⟨hulo, huhi⟩ := h.2 u hu_supp
    obtain ⟨hvlo, hvhi⟩ := h.2 v hv_supp
    rw [hnx, hnGx]
    exact ⟨by linarith, by linarith⟩

end RIPBridges

/-! ### 3. Spark Lower Bounds and Symmetric Rescaling -/

section SparkLowerBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- If `G` satisfies `HasRIPWith k δ` with `δ < 1`, then `(k : ℕ∞) < G.spark`. -/
theorem lt_spark_of_hasRIPWith {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ}
    (hδ : δ < 1) (h : G.HasRIPWith k δ) : (k : ℕ∞) < G.spark := by
  have hiff : (k : ℕ∞) < G.spark ↔ ((k + 1 : ℕ) : ℕ∞) ≤ G.spark := by
    cases G.spark with
    | top => simp
    | coe r => norm_cast
  rw [hiff, le_spark_iff]
  intro x hx hGx
  by_contra hlt
  have hsupp : (Function.support x).ncard ≤ k := by
    have hlt' : ((Function.support x).ncard : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt')
  obtain ⟨hlo, _⟩ := h.2 x hsupp
  have hGx0 : (∑ i : m, ‖(G *ᵥ x) i‖ ^ 2) = 0 := by simp [hGx]
  rw [hGx0] at hlo
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hnorm_eq : (∑ j : n, ‖x j‖ ^ 2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlo h1δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hnorm_eq
  refine hx (funext fun j ↦ ?_)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm_eq j (Finset.mem_univ j)))

/-- Any matrix `G : Matrix m n 𝕜` satisfying `HasRIPWith k δ` with `δ < 1` obeys the dimension
bound `min k (Fintype.card n) ≤ Fintype.card m`. -/
theorem min_le_card_of_hasRIPWith {G : Matrix m n 𝕜} {k : ℕ} {δ : ℝ}
    (hδ : δ < 1) (h : G.HasRIPWith k δ) : min k (Fintype.card n) ≤ Fintype.card m := by
  by_cases hmn : Fintype.card m < Fintype.card n
  · have hlt : (k : ℕ∞) < (Fintype.card m + 1 : ℕ∞) :=
      (lt_spark_of_hasRIPWith hδ h).trans_le (spark_le_card_add_one G hmn)
    have hlt_nat : k < Fintype.card m + 1 := by
      rw [show (Fintype.card m + 1 : ℕ∞) = ((Fintype.card m + 1 : ℕ) : ℕ∞) by simp] at hlt
      exact_mod_cast hlt
    exact (min_le_left k (Fintype.card n)).trans (Nat.lt_succ_iff.mp hlt_nat)
  · exact (min_le_right k (Fintype.card n)).trans (not_lt.mp hmn)

end SparkLowerBounds

section SparkToRIP

/-- Eldar–Kutyniok symmetric rescaling: every matrix `G : Matrix m n 𝕜` with `(k : ℕ∞) < G.spark`
(`1 ≤ k`, `[Nonempty n]`) admits a positive scalar `c > 0` such that `((c : 𝕜) • G)` satisfies
`IsSymmetricRIP k`. -/
theorem exists_scaled_isSymmetricRIP_of_lt_spark {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [Nonempty n] (G : Matrix m n 𝕜) {k : ℕ} (hk : 1 ≤ k)
    (hspark : (k : ℕ∞) < G.spark) :
    ∃ c : ℝ, 0 < c ∧ ((c : 𝕜) • G).IsSymmetricRIP k := by
  classical
  let E := EuclideanSpace 𝕜 n
  let Fset : Set E := { x : E | (Function.support x.ofLp).ncard ≤ k }
  let Sset : Set E := Fset ∩ Metric.sphere 0 1
  have hS_closed : IsClosed Sset := by
    have h1 : IsClosed Fset := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      change ¬ (Function.support x.ofLp).ncard ≤ k at hx
      rw [not_le] at hx
      let T : Finset n := (Function.support x.ofLp).toFinset
      have hTcard : k + 1 ≤ T.card := by rwa [Set.ncard_eq_toFinset_card'] at hx
      have hpos : ∀ j : T, 0 < ‖x.ofLp j.val‖ := fun j ↦
        norm_pos_iff.mpr ((Set.mem_toFinset).mp j.property)
      obtain ⟨r, hrpos, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ∀ j : T, r ≤ ‖x.ofLp j.val‖ := by
        have hTne : (Finset.univ : Finset T).Nonempty := by
          rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, Fintype.card_coe]
          omega
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : T ↦ ‖x.ofLp j.val‖) hTne
        exact ⟨‖x.ofLp j₀.val‖, hpos j₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
      refine ⟨Metric.ball x r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hrpos⟩
      intro y hy
      change ¬ (Function.support y.ofLp).ncard ≤ k
      rw [not_le]
      have hTsub : (T : Set n) ⊆ Function.support y.ofLp := by
        intro j hjT hyj0
        have hdist : ‖y.ofLp j - x.ofLp j‖ ≤ dist y x := by
          rw [← dist_eq_norm, PiLp.dist_eq_of_L2]
          exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
            (fun i _ ↦ sq_nonneg (dist (y.ofLp i) (x.ofLp i))) (Finset.mem_univ j))
        have hnorm_lt : ‖x.ofLp j‖ < r := by
          simpa [hyj0, norm_neg] using hdist.trans_lt (Metric.mem_ball.mp hy)
        exact absurd (hrle ⟨j, hjT⟩) (not_le.mpr hnorm_lt)
      calc k + 1 ≤ T.card := hTcard
        _ = (T : Set n).ncard := (Set.ncard_coe_finset T).symm
        _ ≤ (Function.support y.ofLp).ncard := Set.ncard_le_ncard hTsub (Set.toFinite _)
    exact h1.inter Metric.isClosed_sphere
  have hS_compact : IsCompact Sset :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset hS_closed Set.inter_subset_right
  have hS_nonempty : Sset.Nonempty := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    let x : E := WithLp.toLp 2 (Pi.single j₀ (1 : 𝕜))
    refine ⟨x, ?_, ?_⟩
    · have hsub : Function.support x.ofLp ⊆ ({j₀} : Set n) := by
        intro j hj
        by_contra hj0
        exact hj (Pi.single_eq_of_ne hj0 1)
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton j₀)).trans (by simpa using hk)
    · rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [x, Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [x]
  let f : E → ℝ := fun x ↦ ∑ i : m, ‖(G *ᵥ x.ofLp) i‖ ^ 2
  have hf_cont : Continuous f := by
    have hfeq : f = fun x : E ↦ ‖G.toEuclideanLin x‖ ^ 2 := by
      ext x
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rfl
    rw [hfeq]
    exact (G.toEuclideanLin.continuous_of_finiteDimensional).norm.pow 2
  obtain ⟨xmin, hxminS, hxmin⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
  obtain ⟨xmax, hxmaxS, hxmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hf_cont.continuousOn
  set A := f xmin
  set B := f xmax
  have hxmin_norm : ‖xmin‖ = 1 := mem_sphere_zero_iff_norm.mp hxminS.2
  have hxmax_norm : ‖xmax‖ = 1 := mem_sphere_zero_iff_norm.mp hxmaxS.2
  have hApos : 0 < A := by
    by_contra! hAle
    have hA0 : A = 0 := le_antisymm hAle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hGx0 : G *ᵥ xmin.ofLp = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hA0 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hne0 : xmin.ofLp ≠ 0 := by
      intro h0
      have hxmin0 : xmin = 0 := by ext j; exact congrFun h0 j
      simp [hxmin0] at hxmin_norm
    have hle_sp : G.spark ≤ ((Function.support xmin.ofLp).ncard : ℕ∞) :=
      spark_le_of_mulVec_eq_zero hne0 hGx0
    have hle_k : ((Function.support xmin.ofLp).ncard : ℕ∞) ≤ (k : ℕ∞) := by
      exact_mod_cast hxminS.1
    exact (hspark.trans_le (hle_sp.trans hle_k)).false
  have hAB : A ≤ B := hxmax hxminS
  let c : ℝ := Real.sqrt (2 / (A + B))
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let G' : Matrix m n 𝕜 := (c : 𝕜) • G
  let δ₀ : ℝ := (B - A) / (A + B)
  have hδ₀_nonneg : 0 ≤ δ₀ := div_nonneg (sub_nonneg.mpr hAB) (by positivity)
  have hδ₀_lt_one : δ₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc2 : c ^ 2 = 2 / (A + B) := Real.sq_sqrt (by positivity)
  have h1sub : 1 - δ₀ = c ^ 2 * A := by
    rw [hc2]; dsimp [δ₀]; field_simp [(by positivity : A + B ≠ 0)]; ring
  have h1add : 1 + δ₀ = c ^ 2 * B := by
    rw [hc2]; dsimp [δ₀]; field_simp [(by positivity : A + B ≠ 0)]; ring
  have hcGx : ∀ x : n → 𝕜, ∑ i : m, ‖(G' *ᵥ x) i‖ ^ 2 = c ^ 2 * ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
    intro x
    rw [Matrix.smul_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hcpos]
    ring
  have hunit_sum : ∀ z : E, ‖z‖ = 1 → ∑ j : n, ‖z.ofLp j‖ ^ 2 = 1 := by
    intro z hz
    have hsq : ∑ j : n, ‖z.ofLp j‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hsq, hz, one_pow]
  have hbase : G'.HasRIPWith k δ₀ := by
    refine ⟨hδ₀_nonneg, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · let u : E := (‖WithLp.toLp 2 x‖⁻¹) • WithLp.toLp 2 x
      have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦ hx0 (by
        ext j; simpa using congrArg (fun z : E ↦ z.ofLp j) h)
      have hu_ofLp : u.ofLp = ((‖WithLp.toLp 2 x‖⁻¹ : ℝ) : 𝕜) • x := by
        ext j; simp [u, RCLike.real_smul_eq_coe_mul]
      have huS : u ∈ Sset := by
        refine ⟨?_, ?_⟩
        · have hsub : Function.support u.ofLp ⊆ Function.support x := by
            intro j hj
            rw [hu_ofLp] at hj
            intro hxj0
            exact hj (by simp [hxj0])
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hx
        · rw [mem_sphere_zero_iff_norm]
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin_u := hxmin huS
      have hmax_u := hxmax huS
      have hnx : ∑ j : n, ‖x j‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hscale : ∑ i : m, ‖(G' *ᵥ x) i‖ ^ 2 = c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * f u := by
        have hfu : f u = (‖WithLp.toLp 2 x‖⁻¹) ^ 2 * ∑ i : m, ‖(G *ᵥ x) i‖ ^ 2 := by
          simp only [f, hu_ofLp]
          rw [Matrix.mulVec_smul G _ x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal]
          rw [mul_pow, sq_abs]
        rw [hcGx x, hfu]
        field_simp [hnorm_pos.ne']
      rw [hnx, hscale, h1sub, h1add]
      have hn2 : 0 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := sq_nonneg _
      exact ⟨by
        calc c ^ 2 * A * ‖WithLp.toLp 2 x‖ ^ 2
            = c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * A := by ring
          _ ≤ c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * f u :=
              mul_le_mul_of_nonneg_left hmin_u (mul_nonneg (sq_nonneg c) hn2),
        by
        calc c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * f u
            ≤ c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * B :=
              mul_le_mul_of_nonneg_left hmax_u (mul_nonneg (sq_nonneg c) hn2)
          _ = c ^ 2 * B * ‖WithLp.toLp 2 x‖ ^ 2 := by ring⟩
  have hrip_const : G'.ripConst k = δ₀ := by
    refine le_antisymm (ripConst_le_of_hasRIPWith hbase) ?_
    have hrip_att := hasRIPWith_ripConst ⟨δ₀, hbase⟩
    have hlo_min := (hrip_att.2 xmin.ofLp hxminS.1).1
    rw [hunit_sum xmin hxmin_norm, mul_one, hcGx xmin.ofLp] at hlo_min
    change 1 - G'.ripConst k ≤ c ^ 2 * A at hlo_min
    linarith [h1sub]
  have hhasRIP : G'.HasRIP k :=
    ⟨(δ₀ + 1) / 2, ⟨by linarith, by linarith⟩, hasRIPWith_mono_const (by linarith) hbase⟩
  refine ⟨c, hcpos, hhasRIP, ?_, ?_⟩
  · intro clo hclo
    have hmin_test := hclo xmin.ofLp hxminS.1
    rw [hunit_sum xmin hxmin_norm, mul_one, hcGx xmin.ofLp] at hmin_test
    rw [hrip_const, h1sub]
    exact hmin_test
  · intro Chi hChi
    have hmax_test := hChi xmax.ofLp hxmaxS.1
    rw [hunit_sum xmax hxmax_norm, mul_one, hcGx xmax.ofLp] at hmax_test
    rw [hrip_const, h1add]
    exact hmax_test

/-- Every matrix `G : Matrix m n 𝕜` with `(k : ℕ∞) < G.spark` (`1 ≤ k`, `[Nonempty n]`) admits a
positive scalar `c > 0` such that `((c : 𝕜) • G).HasRIP k`. -/
theorem exists_scaled_hasRIP_of_lt_spark {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Nonempty n] (G : Matrix m n 𝕜) {k : ℕ} (hk : 1 ≤ k) (hspark : (k : ℕ∞) < G.spark) :
    ∃ c : ℝ, 0 < c ∧ ((c : 𝕜) • G).HasRIP k := by
  obtain ⟨c, hc, hsym⟩ := exists_scaled_isSymmetricRIP_of_lt_spark G hk hspark
  exact ⟨c, hc, hsym.1⟩

end SparkToRIP

/-! ### 4. Concrete Witnesses Separating `HasRIP` and `IsSymmetricRIP` -/

section Witnesses

private noncomputable def unitColBaseMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else (3 : ℝ) / 5)
    else (if j = 0 then 0 else if j = 1 then 1 else (4 : ℝ) / 5)

private lemma norm_sq_unitColBaseMat_mulVec_one_sparse (x : Fin 3 → ℝ)
    (hx : (Function.support x).ncard ≤ 1) :
    (∑ i : Fin 2, ‖(unitColBaseMat *ᵥ x) i‖ ^ 2) = ∑ j : Fin 3, ‖x j‖ ^ 2 := by
  have hsingle : ∃ j₀ : Fin 3, ∀ j : Fin 3, j ≠ j₀ → x j = 0 := by
    by_cases h0 : x = 0
    · exact ⟨0, fun j _ ↦ congrFun h0 j⟩
    · obtain ⟨j₀, hj₀_raw⟩ := Function.ne_iff.mp h0
      have hj₀ : x j₀ ≠ 0 := by simpa using hj₀_raw
      refine ⟨j₀, fun j hj ↦ ?_⟩
      by_contra hxj
      let P : Finset (Fin 3) := {j₀, j}
      have hsub : (P : Set (Fin 3)) ⊆ Function.support x := by
        intro u hu
        have hu' : u = j₀ ∨ u = j := by simpa [P] using hu
        rcases hu' with rfl | rfl
        · exact hj₀
        · exact hxj
      have hcard : P.card ≤ 1 := by
        calc P.card = (P : Set (Fin 3)).ncard := (Set.ncard_coe_finset P).symm
          _ ≤ (Function.support x).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ 1 := hx
      have hp : P.card = 2 := Finset.card_pair hj.symm
      omega
  obtain ⟨j₀, hj₀⟩ := hsingle
  fin_cases j₀
  · simp [unitColBaseMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hj₀ 1 (by decide), hj₀ 2 (by decide)]
  · simp [unitColBaseMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hj₀ 0 (by decide), hj₀ 2 (by decide)]
  · norm_num [unitColBaseMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      hj₀ 0 (by decide), hj₀ 1 (by decide), Real.norm_eq_abs, sq_abs]
    ring

private lemma support_vec3_first_le_one :
    (Function.support (![1, 0, 0] : Fin 3 → ℝ)).ncard ≤ 1 := by
  have hsub : Function.support (![1, 0, 0] : Fin 3 → ℝ) ⊆ ({0} : Set (Fin 3)) := by
    intro j hj
    fin_cases j <;> simp at hj ⊢
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton (0 : Fin 3))).trans (by simp)

/-- Non-vacuity witness: there exists an underdetermined `2 × 3` real matrix satisfying
`IsSymmetricRIP 1` with `ripConst 1 = 0`. -/
theorem exists_isSymmetricRIP_finTwo_finThree :
    ∃ G : Matrix (Fin 2) (Fin 3) ℝ, G.IsSymmetricRIP 1 ∧ G.ripConst 1 = 0 := by
  have hrip0 : unitColBaseMat.HasRIPWith 1 0 := ⟨le_rfl, fun x hx ↦ by
    rw [norm_sq_unitColBaseMat_mulVec_one_sparse x hx]
    simp⟩
  have hrc : unitColBaseMat.ripConst 1 = 0 :=
    le_antisymm (ripConst_le_of_hasRIPWith hrip0) (ripConst_nonneg unitColBaseMat 1)
  have hhas : unitColBaseMat.HasRIP 1 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hasRIPWith_mono_const (by norm_num) hrip0⟩
  have he1_norm : (∑ j : Fin 3, ‖(![1, 0, 0] : Fin 3 → ℝ) j‖ ^ 2) = 1 := by
    simp [Fin.sum_univ_three]
  refine ⟨unitColBaseMat, ⟨hhas, ?_, ?_⟩, hrc⟩
  · intro c hc
    have h1 := hc ![1, 0, 0] support_vec3_first_le_one
    rw [norm_sq_unitColBaseMat_mulVec_one_sparse _ support_vec3_first_le_one,
      he1_norm, mul_one] at h1
    rw [hrc, sub_zero]
    exact h1
  · intro C hC
    have h1 := hC ![1, 0, 0] support_vec3_first_le_one
    rw [norm_sq_unitColBaseMat_mulVec_one_sparse _ support_vec3_first_le_one,
      he1_norm, mul_one] at h1
    rw [hrc, add_zero]
    exact h1

/-- Sharpness witness: there exists a `2 × 3` real matrix satisfying `HasRIP 1` with
`ripConst 1 = 9 / 16` that fails `IsSymmetricRIP 1`. -/
theorem exists_hasRIP_and_not_isSymmetricRIP :
    ∃ G : Matrix (Fin 2) (Fin 3) ℝ,
      G.HasRIP 1 ∧ G.ripConst 1 = 9 / 16 ∧ ¬ G.IsSymmetricRIP 1 := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := ((5 : ℝ) / 4) • unitColBaseMat
  have hG_eq : ∀ x : Fin 3 → ℝ, (Function.support x).ncard ≤ 1 →
      (∑ i : Fin 2, ‖(G *ᵥ x) i‖ ^ 2) = ((25 : ℝ) / 16) * ∑ j : Fin 3, ‖x j‖ ^ 2 := by
    intro x hx
    rw [Matrix.smul_mulVec]
    have hsum : ∑ i : Fin 2, ‖(((5 : ℝ) / 4) • (unitColBaseMat *ᵥ x)) i‖ ^ 2 =
        ((25 : ℝ) / 16) * ∑ i : Fin 2, ‖(unitColBaseMat *ᵥ x) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    rw [hsum, norm_sq_unitColBaseMat_mulVec_one_sparse x hx]
  have hrip_9_16 : G.HasRIPWith 1 (9 / 16) := by
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    rw [hG_eq x hx]
    have hn : 0 ≤ ∑ j : Fin 3, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    constructor <;> nlinarith
  have hhas : G.HasRIP 1 := ⟨9 / 16, ⟨by norm_num, by norm_num⟩, hrip_9_16⟩
  have he1_norm : (∑ j : Fin 3, ‖(![1, 0, 0] : Fin 3 → ℝ) j‖ ^ 2) = 1 := by
    simp [Fin.sum_univ_three]
  have hrc : G.ripConst 1 = 9 / 16 := by
    refine le_antisymm (ripConst_le_of_hasRIPWith hrip_9_16) ?_
    have hhi := ((hasRIPWith_ripConst ⟨9 / 16, hrip_9_16⟩).2
      ![1, 0, 0] support_vec3_first_le_one).2
    rw [hG_eq _ support_vec3_first_le_one, he1_norm, mul_one, mul_one] at hhi
    linarith
  refine ⟨G, hhas, hrc, fun hsym ↦ ?_⟩
  have hbad := hsym.2.1 (25 / 16) fun x hx ↦ (hG_eq x hx).ge
  rw [hrc] at hbad
  norm_num at hbad

end Witnesses

end Matrix
