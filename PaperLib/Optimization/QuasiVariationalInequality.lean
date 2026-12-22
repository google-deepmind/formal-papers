module

public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quasi-Variational Inequalities in Hilbert Spaces

This module develops foundational theory for quasi-variational inequalities (QVIs) in real inner
product and Hilbert spaces on top of `PaperLib.Optimization.GameTheory.VariationalInequality`:

1. **Quasi-variational inequality solutions (`Optimization.IsQuasiVariationalInequalitySol`)**:
   a point `x` solves `QVI(K, F)` when `x ∈ K x` and `0 ≤ inner ℝ (F x) (y - x)` for all
   `y ∈ K x`. When `K` is constant, `QVI(K, F)` reduces to the Stampacchia variational inequality
   `GameTheory.IsVariationalInequalitySol`; for nonempty complete convex values `K x` and any
   step size `0 < α`, solutions are characterized by the implicit projection fixed-point equation
   `GameTheory.hilbertProjection (K x) ... (x - α • F x) = x`.
2. **Moving-set projections**: for a translated nonempty complete convex set `m +ᵥ K`, we prove the
   exact shift identity `hilbertProjection_vadd` (`P_{m +ᵥ K}(z) = m + P_K(z - m)`) together with
   the sharp non-expansiveness bound `‖P_{m₁ +ᵥ K}(z) - P_{m₂ +ᵥ K}(z)‖ ≤ ‖m₁ - m₂‖` (via firm
   non-expansiveness of `GameTheory.hilbertProjection`) and the `2 * ‖m₁ - m₂‖` bound.
3. **Noor–Oettli contraction and unique existence**: under `L`-Lipschitz continuity and
   `ρ`-strong monotonicity of `F`, uniform `l`-Lipschitz projection dependence
   `‖P_{K x}(z) - P_{K y}(z)‖ ≤ l * ‖x - y‖`, and the strict Noor–Oettli threshold
   `0 ≤ l < Optimization.noorOettliThreshold (L / ρ) := 1 / (γ * (γ + √(γ ^ 2 - 1)))`,
   the implicit projected forward-backward operator is a strict contraction at step `ρ / L ^ 2`,
   yielding a unique QVI solution (`Optimization.existsUnique_isQuasiVariationalInequalitySol`).
4. **Nontrivial and sharpness witnesses**: an anisotropic moving-ball witness on
   `EuclideanSpace ℝ (Fin 2)` with `L = 3`, `ρ = 2`, `l = 1 / 10`, and endpoint counterexamples on
   `ℝ` at `γ = 1`, `l = 1 = noorOettliThreshold 1` showing failure of both existence and
   uniqueness when strict inequality is relaxed to `≤`.

## Main declarations

- `Optimization.IsQuasiVariationalInequalitySol`,
  `Optimization.isQuasiVariationalInequalitySol_def`,
  `Optimization.isQuasiVariationalInequalitySol_iff`,
  `Optimization.IsQuasiVariationalInequalitySol.mem`,
  `Optimization.IsQuasiVariationalInequalitySol.inner_nonneg`,
  `Optimization.isQuasiVariationalInequalitySol_iff_isVariationalInequalitySol`,
  `Optimization.isQuasiVariationalInequalitySol_const_iff`,
  `Optimization.isQuasiVariationalInequalitySol_iff_hilbertProjection_eq`.
- `Optimization.isComplete_vadd`, `Optimization.nonempty_vadd`,
  `Optimization.hilbertProjection_vadd`, `Optimization.norm_hilbertProjection_vadd_sub_le`,
  `Optimization.norm_hilbertProjection_vadd_sub_le_two_mul`.
- `Optimization.norm_hilbertProjection_sub_smul_sub_le`, `Optimization.noorOettliThreshold`,
  `Optimization.noorOettliThreshold_def`, `Optimization.noorOettliThreshold_eq_one_sub_sqrt`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol`,
  `Optimization.eq_of_isQuasiVariationalInequalitySol_of_lt_inv_cond`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_of_lt_inv_cond`.
- `Optimization.not_exists_isQuasiVariationalInequalitySol_real_shift_one`,
  `Optimization.isQuasiVariationalInequalitySol_real_singleton_self`.

## References

* Lkhamsuren Altangerel, *Tseng's Type Methods in Continuous and Discrete Time for
  Quasi-Variational Inequalities*, arXiv:2505.04102 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace Optimization

section QVIDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x : E` solves the quasi-variational inequality `QVI(K, F)` for a set-valued
constraint map `K : E → Set E` and an operator `F : E → E` if `x ∈ K x` and
`0 ≤ inner ℝ (F x) (y - x)` for every `y ∈ K x`. -/
@[expose]
def IsQuasiVariationalInequalitySol (K : E → Set E) (F : E → E) (x : E) : Prop :=
  GameTheory.IsVariationalInequalitySol (K x) F x

/-- Definitional equality for `Optimization.IsQuasiVariationalInequalitySol`. -/
theorem isQuasiVariationalInequalitySol_def (K : E → Set E) (F : E → E) (x : E) :
    IsQuasiVariationalInequalitySol K F x =
      (x ∈ K x ∧ ∀ y ∈ K x, 0 ≤ inner ℝ (F x) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsQuasiVariationalInequalitySol`. -/
@[grind =]
theorem isQuasiVariationalInequalitySol_iff {K : E → Set E} {F : E → E} {x : E} :
    IsQuasiVariationalInequalitySol K F x ↔ x ∈ K x ∧ ∀ y ∈ K x, 0 ≤ inner ℝ (F x) (y - x) :=
  Iff.rfl

/-- Any quasi-variational inequality solution `x` of `QVI(K, F)` belongs to `K x`. -/
theorem IsQuasiVariationalInequalitySol.mem {K : E → Set E} {F : E → E} {x : E}
    (h : IsQuasiVariationalInequalitySol K F x) : x ∈ K x :=
  GameTheory.IsVariationalInequalitySol.mem h

/-- Any quasi-variational inequality solution `x` of `QVI(K, F)` satisfies
`0 ≤ inner ℝ (F x) (y - x)` for every `y ∈ K x`. -/
theorem IsQuasiVariationalInequalitySol.inner_nonneg {K : E → Set E} {F : E → E} {x y : E}
    (h : IsQuasiVariationalInequalitySol K F x) (hy : y ∈ K x) : 0 ≤ inner ℝ (F x) (y - x) :=
  GameTheory.IsVariationalInequalitySol.inner_nonneg h hy

/-- A point `x` solves `QVI(K, F)` if and only if it solves the Stampacchia variational
inequality `VI(K x, F)`. -/
@[grind =]
theorem isQuasiVariationalInequalitySol_iff_isVariationalInequalitySol
    {K : E → Set E} {F : E → E} {x : E} :
    IsQuasiVariationalInequalitySol K F x ↔ GameTheory.IsVariationalInequalitySol (K x) F x :=
  Iff.rfl

/-- For a constant constraint set `C`, `QVI(fun _ ↦ C, F)` coincides with `VI(C, F)`. -/
theorem isQuasiVariationalInequalitySol_const_iff {C : Set E} {F : E → E} {x : E} :
    IsQuasiVariationalInequalitySol (fun _ ↦ C) F x ↔
      GameTheory.IsVariationalInequalitySol C F x :=
  Iff.rfl

/-- Implicit projection fixed-point characterization of quasi-variational inequality solutions:
for any `0 < α` and nonempty complete convex `K x`, `x` solves `QVI(K, F)` if and only if
`GameTheory.hilbertProjection (K x) hne hcomp hconv (x - α • F x) = x`. -/
theorem isQuasiVariationalInequalitySol_iff_hilbertProjection_eq {K : E → Set E} {F : E → E}
    {x : E} (hne : (K x).Nonempty) (hcomp : IsComplete (K x)) (hconv : Convex ℝ (K x))
    {α : ℝ} (hα : 0 < α) :
    IsQuasiVariationalInequalitySol K F x ↔
      GameTheory.hilbertProjection (K x) hne hcomp hconv (x - α • F x) = x :=
  GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hα

end QVIDefs

section MovingSetProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Translating a complete subset of a real inner product space preserves completeness. -/
theorem isComplete_vadd {K : Set E} (hcomp : IsComplete K) (m : E) :
    IsComplete (m +ᵥ K) := by
  have himg : m +ᵥ K = (IsometryEquiv.vaddConst m) '' K := by
    ext y
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, IsometryEquiv.vaddConst_apply]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, by rw [← h, add_comm]⟩,
      fun ⟨w, hw, h⟩ ↦ ⟨w, hw, by rw [← h, add_comm]⟩⟩
  rw [himg]
  exact ((IsometryEquiv.vaddConst m).isometry.isUniformInducing.isComplete_iff.mpr hcomp)

omit [InnerProductSpace ℝ E] in
/-- Translating a nonempty subset preserves nonemptiness. -/
theorem nonempty_vadd {K : Set E} (hne : K.Nonempty) (m : E) : (m +ᵥ K).Nonempty :=
  let ⟨w, hw⟩ := hne
  ⟨m +ᵥ w, Set.vadd_mem_vadd_set hw⟩

/-- Translation equivariance of the Hilbert metric projection: projecting `z` onto the translated
set `m +ᵥ K` equals `m + P_K(z - m)`. -/
theorem hilbertProjection_vadd {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (m z : E)
    (hne' : (m +ᵥ K).Nonempty := nonempty_vadd hne m)
    (hcomp' : IsComplete (m +ᵥ K) := isComplete_vadd hcomp m)
    (hconv' : Convex ℝ (m +ᵥ K) := hconv.vadd m) :
    GameTheory.hilbertProjection (m +ᵥ K) hne' hcomp' hconv' z =
      m + GameTheory.hilbertProjection K hne hcomp hconv (z - m) := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff hne' hcomp' hconv']
  set p := GameTheory.hilbertProjection K hne hcomp hconv (z - m)
  refine ⟨⟨p, GameTheory.hilbertProjection_mem K hne hcomp hconv (z - m), rfl⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  have hsub1 : z - (m + p) = (z - m) - p := by abel
  have hsub2 : (m +ᵥ w) - (m + p) = w - p := by simp [vadd_eq_add]
  rw [hsub1, hsub2]
  exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (z - m) hw

/-- Sharp `1`-Lipschitz dependence of `m ↦ P_{m +ᵥ K}(z)` obtained from firm non-expansiveness
of `GameTheory.hilbertProjection`. -/
theorem norm_hilbertProjection_vadd_sub_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (m₁ m₂ z : E)
    (hne₁ : (m₁ +ᵥ K).Nonempty := nonempty_vadd hne m₁)
    (hcomp₁ : IsComplete (m₁ +ᵥ K) := isComplete_vadd hcomp m₁)
    (hconv₁ : Convex ℝ (m₁ +ᵥ K) := hconv.vadd m₁)
    (hne₂ : (m₂ +ᵥ K).Nonempty := nonempty_vadd hne m₂)
    (hcomp₂ : IsComplete (m₂ +ᵥ K) := isComplete_vadd hcomp m₂)
    (hconv₂ : Convex ℝ (m₂ +ᵥ K) := hconv.vadd m₂) :
    ‖GameTheory.hilbertProjection (m₁ +ᵥ K) hne₁ hcomp₁ hconv₁ z -
        GameTheory.hilbertProjection (m₂ +ᵥ K) hne₂ hcomp₂ hconv₂ z‖ ≤
      ‖m₁ - m₂‖ := by
  rw [hilbertProjection_vadd hne hcomp hconv m₁ z hne₁ hcomp₁ hconv₁,
    hilbertProjection_vadd hne hcomp hconv m₂ z hne₂ hcomp₂ hconv₂]
  set p₁ := GameTheory.hilbertProjection K hne hcomp hconv (z - m₁)
  set p₂ := GameTheory.hilbertProjection K hne hcomp hconv (z - m₂)
  have hfirm := GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hcomp hconv (z - m₁) (z - m₂)
  have hz : (z - m₁) - (z - m₂) = -(m₁ - m₂) := by abel
  rw [hz, inner_neg_left] at hfirm
  have hdiff : (m₁ + p₁) - (m₂ + p₂) = (m₁ - m₂) + (p₁ - p₂) := by abel
  have hsq : ‖(m₁ + p₁) - (m₂ + p₂)‖ ^ 2 ≤ ‖m₁ - m₂‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real]
    linarith [sq_nonneg ‖p₁ - p₂‖]
  nlinarith [norm_nonneg ((m₁ + p₁) - (m₂ + p₂)), norm_nonneg (m₁ - m₂)]

/-- Triangle-inequality `2 * ‖m₁ - m₂‖` bound for `m ↦ P_{m +ᵥ K}(z)`. -/
theorem norm_hilbertProjection_vadd_sub_le_two_mul {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (m₁ m₂ z : E)
    (hne₁ : (m₁ +ᵥ K).Nonempty := nonempty_vadd hne m₁)
    (hcomp₁ : IsComplete (m₁ +ᵥ K) := isComplete_vadd hcomp m₁)
    (hconv₁ : Convex ℝ (m₁ +ᵥ K) := hconv.vadd m₁)
    (hne₂ : (m₂ +ᵥ K).Nonempty := nonempty_vadd hne m₂)
    (hcomp₂ : IsComplete (m₂ +ᵥ K) := isComplete_vadd hcomp m₂)
    (hconv₂ : Convex ℝ (m₂ +ᵥ K) := hconv.vadd m₂) :
    ‖GameTheory.hilbertProjection (m₁ +ᵥ K) hne₁ hcomp₁ hconv₁ z -
        GameTheory.hilbertProjection (m₂ +ᵥ K) hne₂ hcomp₂ hconv₂ z‖ ≤
      2 * ‖m₁ - m₂‖ :=
  (norm_hilbertProjection_vadd_sub_le hne hcomp hconv m₁ m₂ z hne₁ hcomp₁ hconv₁
    hne₂ hcomp₂ hconv₂).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

end MovingSetProjection

section NoorOettli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lipschitz estimate for the implicit forward-projection map
`x ↦ P_{K x}(x - lam • F x)` when `F` is `L`-Lipschitz and `rho`-strongly monotone on `Set.univ`,
`lam ≥ 0`, and `x ↦ P_{K x}(z)` is uniformly `l`-Lipschitz. -/
theorem norm_hilbertProjection_sub_smul_sub_le {K : E → Set E}
    (hne : ∀ x, (K x).Nonempty) (hcomp : ∀ x, IsComplete (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : E → E} {L rho l lam : ℝ}
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F)
    (hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hcomp x) (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hcomp y) (hconv y) z‖ ≤
        l * ‖x - y‖)
    (hlam : 0 ≤ lam) (x y : E) :
    ‖GameTheory.hilbertProjection (K x) (hne x) (hcomp x) (hconv x) (x - lam • F x) -
        GameTheory.hilbertProjection (K y) (hne y) (hcomp y) (hconv y) (y - lam • F y)‖ ≤
      (l + Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2)) * ‖x - y‖ := by
  set px := GameTheory.hilbertProjection (K x) (hne x) (hcomp x) (hconv x) (x - lam • F x)
  set pxy := GameTheory.hilbertProjection (K x) (hne x) (hcomp x) (hconv x) (y - lam • F y)
  set py := GameTheory.hilbertProjection (K y) (hne y) (hcomp y) (hconv y) (y - lam • F y)
  have h1 : ‖px - pxy‖ ≤ ‖(x - y) - lam • (F x - F y)‖ := by
    have hnonexp := (GameTheory.lipschitzWith_one_hilbertProjection (K x) (hne x) (hcomp x)
      (hconv x)).dist_le_mul (x - lam • F x) (y - lam • F y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hnonexp
    have heq : (x - lam • F x) - (y - lam • F y) = (x - y) - lam • (F x - F y) := by
      rw [smul_sub]
      abel
    rwa [heq] at hnonexp
  have h2 : ‖pxy - py‖ ≤ l * ‖x - y‖ := hK_lip x y (y - lam • F y)
  have h3 : ‖(x - y) - lam • (F x - F y)‖ ≤
      Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖ := by
    have hF_sq : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      have h0 := norm_nonneg (F x - F y)
      have hL := hF_lip x y
      nlinarith
    have hstrong := hF_strong x (Set.mem_univ x) y (Set.mem_univ y)
    have hsq : ‖(x - y) - lam • (F x - F y)‖ ^ 2 ≤
        (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F x - F y), norm_smul,
        Real.norm_of_nonneg hlam, mul_pow]
      nlinarith [sq_nonneg lam]
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hxy0 | hxy_pos
    · have hxys : ‖(x - y) - lam • (F x - F y)‖ ^ 2 ≤ 0 := by
        simpa [← hxy0] using hsq
      have hzero : ‖(x - y) - lam • (F x - F y)‖ = 0 := by
        nlinarith [norm_nonneg ((x - y) - lam • (F x - F y))]
      rw [hzero, ← hxy0, mul_zero]
    · have hrad_nonneg : 0 ≤ 1 - 2 * lam * rho + lam ^ 2 * L ^ 2 := by
        have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hxy_pos
        nlinarith [sq_nonneg ‖(x - y) - lam • (F x - F y)‖]
      have hrhs_nonneg : 0 ≤ Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hrhs_sq : (Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖) ^ 2 =
          (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad_nonneg]
      nlinarith [norm_nonneg ((x - y) - lam • (F x - F y))]
  calc ‖px - py‖ = ‖(px - pxy) + (pxy - py)‖ := by abel_nf
    _ ≤ ‖px - pxy‖ + ‖pxy - py‖ := norm_add_le _ _
    _ ≤ ‖(x - y) - lam • (F x - F y)‖ + l * ‖x - y‖ := add_le_add h1 h2
    _ ≤ Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2) * ‖x - y‖ + l * ‖x - y‖ :=
        add_le_add h3 le_rfl
    _ = (l + Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2)) * ‖x - y‖ := by ring

/-- Noor–Oettli contraction threshold `1 / (γ * (γ + √(γ ^ 2 - 1)))` for condition number
`γ = L / rho ≥ 1`. -/
@[expose]
noncomputable def noorOettliThreshold (γ : ℝ) : ℝ :=
  1 / (γ * (γ + Real.sqrt (γ ^ 2 - 1)))

/-- Definitional equality for `Optimization.noorOettliThreshold`. -/
theorem noorOettliThreshold_def (γ : ℝ) :
    noorOettliThreshold γ = 1 / (γ * (γ + Real.sqrt (γ ^ 2 - 1))) :=
  rfl

/-- For `1 ≤ γ`, the Noor–Oettli threshold equals `1 - √(1 - 1 / γ ^ 2)`. -/
theorem noorOettliThreshold_eq_one_sub_sqrt {γ : ℝ} (hγ : 1 ≤ γ) :
    noorOettliThreshold γ = 1 - Real.sqrt (1 - 1 / γ ^ 2) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hsub : 0 ≤ γ ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (γ ^ 2 - 1) ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hsub
  have hsum_pos : 0 < γ + Real.sqrt (γ ^ 2 - 1) :=
    add_pos_of_pos_of_nonneg hγ_pos (Real.sqrt_nonneg _)
  have hden_ne : γ * (γ + Real.sqrt (γ ^ 2 - 1)) ≠ 0 := mul_ne_zero hγ_pos.ne' hsum_pos.ne'
  have hsqrt_div : Real.sqrt (1 - 1 / γ ^ 2) = Real.sqrt (γ ^ 2 - 1) / γ := by
    have heq : 1 - 1 / γ ^ 2 = (γ ^ 2 - 1) / γ ^ 2 := by
      field_simp [hγ_pos.ne']
    rw [heq, Real.sqrt_div hsub, Real.sqrt_sq hγ_pos.le]
  rw [noorOettliThreshold_def, hsqrt_div]
  field_simp [hden_ne, hγ_pos.ne']
  nlinarith

/-- **Noor–Oettli theorem**: on a real Hilbert space `H`, if `F` is `L`-Lipschitz and
`rho`-strongly monotone (`0 < rho ≤ L`), `K` has nonempty closed convex values with
`‖P_{K x}(z) - P_{K y}(z)‖ ≤ l * ‖x - y‖`, and `0 ≤ l < noorOettliThreshold (L / rho)`, then
`QVI(K, F)` has a unique solution. -/
theorem existsUnique_isQuasiVariationalInequalitySol {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : H → Set H} (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L rho l : ℝ}
    (hrho : 0 < rho) (hrhoL : rho ≤ L) (hl : 0 ≤ l)
    (hl_lt : l < noorOettliThreshold (L / rho))
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F)
    (hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y) z‖ ≤
        l * ‖x - y‖) :
    ∃! x : H, IsQuasiVariationalInequalitySol K F x := by
  have hL : 0 < L := lt_of_lt_of_le hrho hrhoL
  have hγ : 1 ≤ L / rho := (one_le_div hrho).mpr hrhoL
  set lam := rho / L ^ 2
  have hlam : 0 < lam := div_pos hrho (sq_pos_of_pos hL)
  have hrad : 1 - 2 * lam * rho + lam ^ 2 * L ^ 2 = 1 - 1 / (L / rho) ^ 2 := by
    dsimp only [lam]
    field_simp [hL.ne', hrho.ne']
    ring
  set θ := l + Real.sqrt (1 - 2 * lam * rho + lam ^ 2 * L ^ 2)
  have hθ_nonneg : 0 ≤ θ := add_nonneg hl (Real.sqrt_nonneg _)
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [hrad, ← lt_sub_iff_add_lt, ← noorOettliThreshold_eq_one_sub_sqrt hγ]
    exact hl_lt
  let T : H → H := fun x ↦
    GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) (x - lam • F x)
  let c : NNReal := ⟨θ, hθ_nonneg⟩
  have hcontract : ContractingWith c T := by
    refine ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_hilbertProjection_sub_smul_sub_le hne (fun z ↦ (hclosed z).isComplete) hconv
      hF_lip hF_strong hK_lip hlam.le x y).trans_eq rfl
  let x_star := hcontract.fixedPoint T
  have hx_fix : T x_star = x_star := hcontract.fixedPoint_isFixedPt
  refine ⟨x_star,
    (isQuasiVariationalInequalitySol_iff_hilbertProjection_eq (hne x_star)
      (hclosed x_star).isComplete (hconv x_star) hlam).mpr hx_fix,
    fun y hy ↦ ?_⟩
  have hy_fix : T y = y :=
    (isQuasiVariationalInequalitySol_iff_hilbertProjection_eq (hne y)
      (hclosed y).isComplete (hconv y) hlam).mp hy
  exact hcontract.fixedPoint_unique hy_fix

private noncomputable def viUniqueSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : H → Set H) (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) (F : H → H) {L rho : ℝ} (hrho : 0 < rho) (hrhoL : rho ≤ L)
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F) (x : H) : H :=
  (GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone (hne x)
    (hclosed x).isComplete (hconv x) hrho hrhoL
    (fun u _ v _ ↦ hF_strong u (Set.mem_univ u) v (Set.mem_univ v))
    (fun u _ v _ ↦ hF_lip u v)).choose

private lemma viUniqueSol_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : H → Set H) (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) (F : H → H) {L rho : ℝ} (hrho : 0 < rho) (hrhoL : rho ≤ L)
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F) (x : H) :
    GameTheory.IsVariationalInequalitySol (K x) F
        (viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x) ∧
      ∀ y : H, GameTheory.IsVariationalInequalitySol (K x) F y →
        y = viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x :=
  (GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone (hne x)
    (hclosed x).isComplete (hconv x) hrho hrhoL
    (fun u _ v _ ↦ hF_strong u (Set.mem_univ u) v (Set.mem_univ v))
    (fun u _ v _ ↦ hF_lip u v)).choose_spec

private lemma norm_viUniqueSol_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : H → Set H) (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) (F : H → H) {L rho l : ℝ} (hrho : 0 < rho) (hrhoL : rho ≤ L)
    (hl : 0 ≤ l) (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F)
    (hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y) z‖ ≤
        l * ‖x - y‖)
    (x y : H) :
    ‖viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x -
        viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong y‖ ≤
      (L / rho) * l * ‖x - y‖ := by
  let s := viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong
  have hsx := (viUniqueSol_spec K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x).1
  have hsy := (viUniqueSol_spec K hne hclosed hconv F hrho hrhoL hF_lip hF_strong y).1
  set sx := s x
  set sy := s y
  have hL : 0 < L := lt_of_lt_of_le hrho hrhoL
  have hle_eps : ∀ ε : ℝ, 0 < ε → rho * ‖sx - sy‖ ^ 2 ≤ L * l * ‖x - y‖ * ‖sx - sy‖ + ε := by
    intro ε hε
    let B : ℝ := (l * ‖x - y‖) * (‖sx - sy‖ + l * ‖x - y‖)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (mul_nonneg hl (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (mul_nonneg hl (norm_nonneg _)))
    let t : ℝ := (B + 1) / ε
    have ht : 0 < t := div_pos (by linarith) hε
    set w := GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y)
      (sx - t • F sx)
    have hsx_fix :
        GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x)
          (sx - t • F sx) = sx :=
      (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq (hne x)
        (hclosed x).isComplete (hconv x) ht).mp hsx
    have hw_mem : w ∈ K y :=
      GameTheory.hilbertProjection_mem (K y) (hne y) (hclosed y).isComplete (hconv y) _
    have hsw : ‖sx - w‖ ≤ l * ‖x - y‖ := by
      have hk := hK_lip x y (sx - t • F sx)
      simpa only [hsx_fix, w] using hk
    have hchar : inner ℝ ((sx - t • F sx) - w) (sy - w) ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero (hne y) (hclosed y).isComplete (hconv y) _ hsy.mem
    have hsy_vi : 0 ≤ inner ℝ (F sy) (w - sy) := hsy.inner_nonneg hw_mem
    have hF_inner : t * inner ℝ (F sx) (w - sy) ≤ inner ℝ (sx - w) (w - sy) := by
      have hsub : (sx - t • F sx) - w = (sx - w) - t • F sx := by abel
      have hneg : sy - w = -(w - sy) := by abel
      rw [hsub, hneg, inner_neg_right, inner_sub_left, real_inner_smul_left] at hchar
      linarith
    have hdiff_inner : t * inner ℝ (F sx - F sy) (w - sy) ≤ inner ℝ (sx - w) (w - sy) := by
      rw [inner_sub_left]
      have hts : 0 ≤ t * inner ℝ (F sy) (w - sy) := mul_nonneg ht.le hsy_vi
      linarith
    have hsplit : inner ℝ (F sx - F sy) (sx - sy) =
        inner ℝ (F sx - F sy) (w - sy) + inner ℝ (F sx - F sy) (sx - w) := by
      rw [← inner_add_right]
      congr 1
      abel
    have hstrong := hF_strong sx (Set.mem_univ sx) sy (Set.mem_univ sy)
    have hF_norm : ‖F sx - F sy‖ ≤ L * ‖sx - sy‖ := hF_lip sx sy
    have hcross : inner ℝ (F sx - F sy) (sx - w) ≤ L * l * ‖x - y‖ * ‖sx - sy‖ := by
      calc inner ℝ (F sx - F sy) (sx - w)
          ≤ ‖F sx - F sy‖ * ‖sx - w‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖sx - sy‖) * (l * ‖x - y‖) :=
            mul_le_mul hF_norm hsw (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))
        _ = L * l * ‖x - y‖ * ‖sx - sy‖ := by ring
    have hsw_sy : ‖w - sy‖ ≤ ‖sx - sy‖ + l * ‖x - y‖ := by
      have htri : ‖w - sy‖ ≤ ‖w - sx‖ + ‖sx - sy‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - sx) (sx - sy)
      rw [norm_sub_rev w sx] at htri
      linarith
    have hproj_bound : inner ℝ (sx - w) (w - sy) ≤ B := by
      calc inner ℝ (sx - w) (w - sy)
          ≤ ‖sx - w‖ * ‖w - sy‖ := real_inner_le_norm _ _
        _ ≤ (l * ‖x - y‖) * (‖sx - sy‖ + l * ‖x - y‖) :=
            mul_le_mul hsw hsw_sy (norm_nonneg _) (mul_nonneg hl (norm_nonneg _))
        _ = B := rfl
    have ht_bound : t * (rho * ‖sx - sy‖ ^ 2 - L * l * ‖x - y‖ * ‖sx - sy‖) ≤ B := by
      have h1 : rho * ‖sx - sy‖ ^ 2 - L * l * ‖x - y‖ * ‖sx - sy‖ ≤
          inner ℝ (F sx - F sy) (w - sy) := by linarith
      exact (mul_le_mul_of_nonneg_left h1 ht.le).trans (hdiff_inner.trans hproj_bound)
    have hdiv_bound : rho * ‖sx - sy‖ ^ 2 - L * l * ‖x - y‖ * ‖sx - sy‖ ≤ B / t := by
      rwa [le_div_iff₀' ht]
    have hB_div : B / t ≤ ε := by
      have hBt : B / t = B * ε / (B + 1) := by
        dsimp only [t]
        rw [div_div_eq_mul_div]
      rw [hBt, div_le_iff₀ (by linarith : 0 < B + 1)]
      nlinarith [hε]
    linarith
  have hrho_sq : rho * ‖sx - sy‖ ^ 2 ≤ L * l * ‖x - y‖ * ‖sx - sy‖ := by
    by_contra hlt
    push Not at hlt
    set δ := rho * ‖sx - sy‖ ^ 2 - L * l * ‖x - y‖ * ‖sx - sy‖
    have hδ : 0 < δ := sub_pos.mpr hlt
    linarith [hle_eps (δ / 2) (half_pos hδ)]
  rcases eq_or_lt_of_le (norm_nonneg (sx - sy)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (div_pos hL hrho).le hl) (norm_nonneg _)
  · have hmul : rho * ‖sx - sy‖ ≤ L * l * ‖x - y‖ := by
      have hrew : rho * ‖sx - sy‖ ^ 2 = (rho * ‖sx - sy‖) * ‖sx - sy‖ := by ring
      have hrew2 : L * l * ‖x - y‖ * ‖sx - sy‖ = (L * l * ‖x - y‖) * ‖sx - sy‖ := by ring
      exact le_of_mul_le_mul_right (by linarith) hpos
    change ‖sx - sy‖ ≤ (L / rho) * l * ‖x - y‖
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hrho]
    simpa only [mul_assoc] using hmul

/-- Uniqueness (Nesterov–Scrimali) for `QVI(K, F)` under the inverse condition-number bound
`0 ≤ l < 1 / (L / rho)` (`l * L < rho`): any two solutions of `QVI(K, F)` coincide. -/
theorem eq_of_isQuasiVariationalInequalitySol_of_lt_inv_cond {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : H → Set H} (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L rho l : ℝ}
    (hrho : 0 < rho) (hrhoL : rho ≤ L) (hl : 0 ≤ l) (hl_lt : l < 1 / (L / rho))
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F)
    (hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y) z‖ ≤
        l * ‖x - y‖)
    {x₁ x₂ : H} (hx₁ : IsQuasiVariationalInequalitySol K F x₁)
    (hx₂ : IsQuasiVariationalInequalitySol K F x₂) : x₁ = x₂ := by
  let s := viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong
  have hx₁_eq : x₁ = s x₁ :=
    (viUniqueSol_spec K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x₁).2 x₁ hx₁
  have hx₂_eq : x₂ = s x₂ :=
    (viUniqueSol_spec K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x₂).2 x₂ hx₂
  have hcont := norm_viUniqueSol_sub_le K hne hclosed hconv F hrho hrhoL hl hF_lip hF_strong hK_lip
    x₁ x₂
  have hL : 0 < L := lt_of_lt_of_le hrho hrhoL
  have hfactor_lt : (L / rho) * l < 1 := by
    rw [one_div, inv_div, lt_div_iff₀ hL] at hl_lt
    rw [div_mul_eq_mul_div, div_lt_one hrho]
    linarith
  have hnorm : ‖x₁ - x₂‖ ≤ ((L / rho) * l) * ‖x₁ - x₂‖ := by
    change ‖s x₁ - s x₂‖ ≤ (L / rho) * l * ‖x₁ - x₂‖ at hcont
    rwa [← hx₁_eq, ← hx₂_eq] at hcont
  have h0 : ‖x₁ - x₂‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Unique existence (Nesterov–Scrimali) for `QVI(K, F)` under the inverse condition-number bound
`0 ≤ l < 1 / (L / rho)` (`l * L < rho`): solving `VI(K x, F)` defines an `(L / rho) * l`-contraction
whose unique fixed point is the unique solution of `QVI(K, F)`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_of_lt_inv_cond {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : H → Set H} (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L rho l : ℝ}
    (hrho : 0 < rho) (hrhoL : rho ≤ L) (hl : 0 ≤ l) (hl_lt : l < 1 / (L / rho))
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ rho F)
    (hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y) z‖ ≤
        l * ‖x - y‖) :
    ∃! x : H, IsQuasiVariationalInequalitySol K F x := by
  have hL : 0 < L := lt_of_lt_of_le hrho hrhoL
  have hc_nn : 0 ≤ (L / rho) * l := mul_nonneg (div_pos hL hrho).le hl
  have hc_lt : (L / rho) * l < 1 := by
    rw [one_div, inv_div, lt_div_iff₀ hL] at hl_lt
    rw [div_mul_eq_mul_div, div_lt_one hrho]
    linarith
  let s := viUniqueSol K hne hclosed hconv F hrho hrhoL hF_lip hF_strong
  let c : NNReal := ⟨(L / rho) * l, hc_nn⟩
  have hcontract : ContractingWith c s := by
    refine ⟨hc_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_viUniqueSol_sub_le K hne hclosed hconv F hrho hrhoL hl hF_lip hF_strong hK_lip x y
  let x_star := hcontract.fixedPoint s
  have hx_fix : s x_star = x_star := hcontract.fixedPoint_isFixedPt
  have hx_vi : IsQuasiVariationalInequalitySol K F x_star := by
    have hspec := (viUniqueSol_spec K hne hclosed hconv F hrho hrhoL hF_lip hF_strong x_star).1
    simpa only [isQuasiVariationalInequalitySol_iff_isVariationalInequalitySol, s,
      hx_fix] using hspec
  exact ⟨x_star, hx_vi, fun y hy ↦
    eq_of_isQuasiVariationalInequalitySol_of_lt_inv_cond hne hclosed hconv hrho hrhoL hl hl_lt
      hF_lip hF_strong hK_lip hy hx_vi⟩

end NoorOettli

section Witnesses

/- Active nontrivial witness for `Optimization.existsUnique_isQuasiVariationalInequalitySol` on
`EuclideanSpace ℝ (Fin 2)` with anisotropic `F(x₀, x₁) = (2 x₀, 3 x₁)` (`ρ = 2`, `L = 3`) and
moving unit ball `K(x) = (1 / 10) • x +ᵥ closedBall 0 1`
(`l = 1 / 10 < noorOettliThreshold (3 / 2)`). -/
example :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      IsQuasiVariationalInequalitySol
        (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) x := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let K : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ B
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hne : ∀ x, (K x).Nonempty := fun x ↦ nonempty_vadd hB_ne ((1 / 10 : ℝ) • x)
  have hclosed : ∀ x, IsClosed (K x) := fun x ↦
    (isComplete_vadd hB_closed.isComplete ((1 / 10 : ℝ) • x)).isClosed
  have hconv : ∀ x, Convex ℝ (K x) := fun x ↦ hB_conv.vadd ((1 / 10 : ℝ) • x)
  have hF_lip : ∀ x y, ‖F x - F y‖ ≤ 3 * ‖x - y‖ := by
    intro x y
    have hsq : ‖F x - F y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, F, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      nlinarith
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hF_strong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 F := by
    intro x _ y _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, PiLp.sub_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, F,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hK_lip : ∀ x y z,
      ‖GameTheory.hilbertProjection (K x) (hne x) (hclosed x).isComplete (hconv x) z -
          GameTheory.hilbertProjection (K y) (hne y) (hclosed y).isComplete (hconv y) z‖ ≤
        (1 / 10 : ℝ) * ‖x - y‖ := by
    intro x y z
    have h := norm_hilbertProjection_vadd_sub_le hB_ne hB_closed.isComplete hB_conv
      ((1 / 10 : ℝ) • x) ((1 / 10 : ℝ) • y) z (hne x) (hclosed x).isComplete (hconv x)
      (hne y) (hclosed y).isComplete (hconv y)
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  have hl_lt : (1 / 10 : ℝ) < noorOettliThreshold (3 / 2) := by
    rw [noorOettliThreshold_eq_one_sub_sqrt (by norm_num)]
    have hsq : Real.sqrt (1 - 1 / (3 / 2 : ℝ) ^ 2) < 9 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact existsUnique_isQuasiVariationalInequalitySol hne hclosed hconv (by norm_num) (by norm_num)
    (by norm_num) hl_lt hF_lip hF_strong hK_lip

/-- Endpoint sharpness for `Optimization.existsUnique_isQuasiVariationalInequalitySol`: on `ℝ` with
`F = id` (`L = 1`, `ρ = 1`, `γ = 1`), the singleton shift `K x = {x + 1}` satisfies the closed
Noor–Oettli bound `l = 1 = noorOettliThreshold 1`, yet `QVI(K, F)` has no solution. -/
theorem not_exists_isQuasiVariationalInequalitySol_real_shift_one :
    ¬ ∃ x : ℝ, IsQuasiVariationalInequalitySol (fun z : ℝ ↦ {z + 1}) id x := by
  rintro ⟨x, hx, -⟩
  simp only [Set.mem_singleton_iff] at hx
  linarith

/-- Endpoint non-uniqueness for `Optimization.existsUnique_isQuasiVariationalInequalitySol`: on
`ℝ` with `F = id` (`L = 1`, `ρ = 1`, `γ = 1`), `K x = {x}` satisfies `l = 1 = noorOettliThreshold 1`
and every `x : ℝ` is a solution of `QVI(K, F)`. -/
theorem isQuasiVariationalInequalitySol_real_singleton_self (x : ℝ) :
    IsQuasiVariationalInequalitySol (fun z : ℝ ↦ {z}) id x := by
  refine ⟨rfl, ?_⟩
  rintro y rfl
  simp

end Witnesses

end Optimization

end
