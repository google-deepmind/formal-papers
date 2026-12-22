module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.MixedVolume.OrthogonalDisk
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.SmoothBody

import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace

/-!
# Generalized Minkowski Inequality, Translation Uniqueness, and Quermassintegral Log-Concavity

This module completes the Brunn–Minkowski equality and log-concavity theory on
`ConvexBody (EuclideanSpace ℝ (Fin n))` (`2 ≤ n`) atop the Classical Aleksandrov–Fenchel
Inequality (`PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase`), the basic
quermassintegral and intrinsic-volume properties
(`PaperLib.Geometry.Convex.MixedVolume.Properties`), and spherical-harmonic tangential Hessian
trace calculus (`PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace`):

1. **Translation and Homothety Bridges on `ConvexBody`**:
   set-coercion characterizations `ConvexBody.isTranslateSet_coe_iff` and
   `ConvexBody.isHomotheticSet_coe_iff` reusing `PaperLib.Convex.IsTranslateSet` and
   `PaperLib.Convex.IsHomotheticSet`, origin-symmetric homothety-to-dilation reduction
   `ConvexBody.exists_pos_smul_eq_of_isHomotheticSet_of_neg_eq_self` and
   `ConvexBody.IsOriginSymmetric.exists_pos_smul_eq_of_isHomotheticSet`, and equal-quermassintegral
   homothety-to-translation rigidity
   `ConvexBody.isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq`.
2. **Positive Log-Concave Sequence Inequalities**:
   `ConvexBody.pow_ge_mul_pow_of_log_concave` (`a_r^m ≥ a_0^{m-r} a_m^r`), real-power corollary
   `ConvexBody.rpow_log_concave_seq` (`a_r ≥ a_0^{(m-r)/m} a_m^{r/m}`), and constant-ratio /
   constant-sequence rigidity `ConvexBody.eq_mul_of_pow_eq_of_log_concave` and
   `ConvexBody.eq_const_of_pow_eq_of_log_concave` when equality holds at `r = 1`.
3. **Spherical-Harmonic Translation Uniqueness**:
   `ConvexBody.isTranslateSet_of_forall_mixedVolume_unitBall_eq` proving that if `2 ≤ n` and
   `mixedQuermassintegral (n - 2) K M = mixedQuermassintegral (n - 2) L M` (equivalently
   `V(K, M, B[n - 2]) = V(L, M, B[n - 2])`) for every `M : ConvexBody (EuclideanSpace ℝ (Fin n))`,
   then `K` and `L` are translates.
4. **Generalized Minkowski Inequality with Full Homothety Equality**:
   `ConvexBody.quermassintegralMixed_genMinkowski` unconditionally for all convex bodies
   (`2 ≤ i ≤ n`), and `ConvexBody.quermassintegralMixed_genMinkowski_eq_iff` characterizing
   equality for bodies with nonempty interior by `PaperLib.Convex.IsHomotheticSet`.
5. **Multiplicative Brunn–Minkowski Inequality for Quermassintegrals and Intrinsic Volumes**:
   `ConvexBody.quermassintegralMixed_logConcave`,
   `ConvexBody.quermassintegralMixed_logConcave_eq_iff`,
   `ConvexBody.intrinsicVolume_logConcave`, and `ConvexBody.intrinsicVolume_logConcave_eq_iff`
   for `2 ≤ i ≤ n` and `0 < t < 1`, together with `[Nontrivial]` equality and strict-inequality
   witnesses in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `ConvexBody.isTranslateSet_coe_iff`, `ConvexBody.isHomotheticSet_coe_iff`,
  `ConvexBody.exists_pos_smul_eq_of_isHomotheticSet_of_neg_eq_self`,
  `ConvexBody.IsOriginSymmetric.exists_pos_smul_eq_of_isHomotheticSet`,
  `ConvexBody.isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq`.
- `ConvexBody.pow_ge_mul_pow_of_log_concave`, `ConvexBody.rpow_log_concave_seq`,
  `ConvexBody.eq_mul_of_pow_eq_of_log_concave`, `ConvexBody.eq_const_of_pow_eq_of_log_concave`.
- `ConvexBody.isTranslateSet_of_forall_mixedVolume_unitBall_eq`.
- `ConvexBody.quermassintegralMixed_genMinkowski`,
  `ConvexBody.quermassintegralMixed_genMinkowski_eq_iff`.
- `ConvexBody.quermassintegralMixed_logConcave`,
  `ConvexBody.quermassintegralMixed_logConcave_eq_iff`,
  `ConvexBody.intrinsicVolume_logConcave`,
  `ConvexBody.intrinsicVolume_logConcave_eq_iff`.
- `ConvexBody.quermassintegralMixed_genMinkowski_eq_fin_three`,
  `ConvexBody.quermassintegralMixed_genMinkowski_strict_fin_three`,
  `ConvexBody.quermassintegralMixed_logConcave_eq_fin_three`,
  `ConvexBody.quermassintegralMixed_logConcave_strict_fin_three`: concrete `[Nontrivial]`
  witnesses in `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Translation and homothety bridges on `ConvexBody` -/

section HomothetyBridges

section TVS

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Two convex bodies `K, L : ConvexBody E` have translate underlying sets
`PaperLib.Convex.IsTranslateSet (K : Set E) (L : Set E)` if and only if `K = x +ᵥ L` for some
`x : E`. -/
theorem isTranslateSet_coe_iff [ContinuousVAdd E E] {K L : ConvexBody E} :
    PaperLib.Convex.IsTranslateSet (K : Set E) (L : Set E) ↔ ∃ x : E, K = x +ᵥ L := by
  rw [PaperLib.Convex.isTranslateSet_comm, PaperLib.Convex.isTranslateSet_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, SetLike.coe_injective hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrArg SetLike.coe hx⟩⟩

/-- Two convex bodies `K, L : ConvexBody E` have positively homothetic underlying sets
`PaperLib.Convex.IsHomotheticSet (K : Set E) (L : Set E)` if and only if `K = x +ᵥ (a • L)` for
some `a > 0` and `x : E`. -/
theorem isHomotheticSet_coe_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K L : ConvexBody E} :
    PaperLib.Convex.IsHomotheticSet (K : Set E) (L : Set E) ↔
      ∃ (a : ℝ) (x : E), 0 < a ∧ K = x +ᵥ (a • L) := by
  rw [PaperLib.Convex.isHomotheticSet_comm, PaperLib.Convex.isHomotheticSet_iff]
  exact ⟨fun ⟨x, a, ha, h⟩ ↦ ⟨a, x, ha, SetLike.coe_injective h⟩,
    fun ⟨a, x, ha, h⟩ ↦ ⟨x, a, ha, congrArg SetLike.coe h⟩⟩

/-- If two origin-symmetric convex bodies (`-K = K` and `-L = L`) are positively homothetic,
then they are positive dilates (`K = a • L` with `a > 0`). -/
theorem exists_pos_smul_eq_of_isHomotheticSet_of_neg_eq_self
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    {K L : ConvexBody E} (hK : -K = K) (hL : -L = L)
    (hKL : PaperLib.Convex.IsHomotheticSet (K : Set E) (L : Set E)) :
    ∃ a : ℝ, 0 < a ∧ K = a • L := by
  obtain ⟨a, x, ha, rfl⟩ := isHomotheticSet_coe_iff.mp hKL
  refine ⟨a, ha, ?_⟩
  have hK_sym : (x +ᵥ (a • L)).IsOriginSymmetric :=
    isOriginSymmetric_iff.mpr fun y hy ↦ mem_neg.mp (by rwa [hK])
  have hL_sym : L.IsOriginSymmetric :=
    isOriginSymmetric_iff.mpr fun y hy ↦ mem_neg.mp (by rwa [hL])
  have hsupp_vadd (v : E) (M : ConvexBody E) (f : StrongDual ℝ E) :
      (v +ᵥ M).supportFun f = f v + M.supportFun f := by
    refine le_antisymm ((v +ᵥ M).supportFun_le_iff.mpr fun y hy ↦ ?_) ?_
    · rw [show y = v + (-v + y) by abel, map_add]
      exact add_le_add le_rfl (M.apply_le_supportFun f (mem_vadd.mp hy))
    · obtain ⟨z, hz⟩ := M.exists_mem_supportFace f
      obtain ⟨hzM, hfz⟩ := mem_supportFace.mp hz
      calc f v + M.supportFun f = f (v + z) := by rw [← hfz, map_add]
        _ ≤ (v +ᵥ M).supportFun f :=
          (v +ᵥ M).apply_le_supportFun f (mem_vadd.mpr (by simpa using hzM))
  have heven {M : ConvexBody E} (hM : M.IsOriginSymmetric) (f : StrongDual ℝ E) :
      M.supportFun (-f) = M.supportFun f := by
    rw [supportFun_def, supportFun_def]; congr 1; ext r; simp only [mem_image, neg_apply]
    exact ⟨fun ⟨y, hy, hfy⟩ ↦ ⟨-y, hM.neg_mem hy, by rwa [map_neg]⟩,
      fun ⟨y, hy, hfy⟩ ↦ ⟨-y, hM.neg_mem hy, by rwa [map_neg, neg_neg]⟩⟩
  refine eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)
  have h1 := hsupp_vadd x (a • L) f
  have h2 := hsupp_vadd x (a • L) (-f)
  rw [supportFun_smul_eq_mul_of_nonneg ha.le] at h1 h2 ⊢
  rw [heven hK_sym f, neg_apply, heven hL_sym f] at h2
  linarith

/-- `ConvexBody.IsOriginSymmetric` form of
`exists_pos_smul_eq_of_isHomotheticSet_of_neg_eq_self`. -/
theorem IsOriginSymmetric.exists_pos_smul_eq_of_isHomotheticSet
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    {K L : ConvexBody E} (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric)
    (hKL : PaperLib.Convex.IsHomotheticSet (K : Set E) (L : Set E)) :
    ∃ a : ℝ, 0 < a ∧ K = a • L :=
  exists_pos_smul_eq_of_isHomotheticSet_of_neg_eq_self
    (SetLike.coe_injective hK.neg_coe) (SetLike.coe_injective hL.neg_coe) hKL

end TVS

/-- If `1 ≤ i ≤ n` and two positively homothetic convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)`
with nonempty interiors have equal `(n - i)`-th quermassintegrals, then they are translates. -/
theorem isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hKL : PaperLib.Convex.IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))))
    (hW : quermassintegralMixed (n - i) K = quermassintegralMixed (n - i) L) :
    PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨a, x, ha, rfl⟩ := isHomotheticSet_coe_iff.mp hKL
  rw [quermassintegralMixed_vadd, quermassintegralMixed_smul (Nat.sub_le n i) ha.le,
    Nat.sub_sub_self hin] at hW
  have hWL_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hL_int
  have ha_pow : a ^ i = 1 := mul_right_cancel₀ hWL_pos.ne' (hW.trans (one_mul _).symm)
  have ha1 : a = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ ha.le hlt (by omega)).ne ha_pow
    · exact (one_lt_pow₀ hgt (by omega)).ne' ha_pow
  rw [ha1, one_smul]
  exact isTranslateSet_coe_iff.mpr ⟨x, rfl⟩

end HomothetyBridges

/-! ### Section 2: Positive log-concave sequence inequalities -/

section LogConcaveSeq

private lemma pow_succ_ge_mul_pow_step {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : ∀ k, 0 < a k)
    (hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ m) →
      a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2) :
    ∀ k : ℕ, (hk : k + 1 ≤ m) →
      a ⟨0, by omega⟩ * a ⟨k + 1, by omega⟩ ^ k ≤ a ⟨k, by omega⟩ ^ (k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have hprev := pow_succ_ge_mul_pow_step ha hlc k (by omega)
    have hstep := hlc (k + 1) (by omega) hk
    have hcomb : a ⟨0, by omega⟩ * a ⟨k + 2, by omega⟩ ^ (k + 1) * a ⟨k + 1, by omega⟩ ^ k ≤
        a ⟨k + 1, by omega⟩ ^ (k + 2) * a ⟨k + 1, by omega⟩ ^ k := by
      calc a ⟨0, by omega⟩ * a ⟨k + 2, by omega⟩ ^ (k + 1) * a ⟨k + 1, by omega⟩ ^ k
          = (a ⟨0, by omega⟩ * a ⟨k + 1, by omega⟩ ^ k) * a ⟨k + 2, by omega⟩ ^ (k + 1) := by ring
        _ ≤ a ⟨k, by omega⟩ ^ (k + 1) * a ⟨k + 2, by omega⟩ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hprev (pow_nonneg (ha _).le _)
        _ = (a ⟨k, by omega⟩ * a ⟨k + 2, by omega⟩) ^ (k + 1) := (mul_pow _ _ _).symm
        _ ≤ (a ⟨k + 1, by omega⟩ ^ 2) ^ (k + 1) :=
          pow_le_pow_left₀ (mul_nonneg (ha _).le (ha _).le) hstep (k + 1)
        _ = a ⟨k + 1, by omega⟩ ^ (k + 2) * a ⟨k + 1, by omega⟩ ^ k := by ring
    exact le_of_mul_le_mul_right hcomb (pow_pos (ha _) k)

/-- **Integer-power inequality for positive log-concave sequences**: for `m ≥ 1` and a positive
sequence `a : Fin (m + 1) → ℝ` satisfying `a_{k-1} * a_{k+1} ≤ a_k^2` for `1 ≤ k ≤ m - 1`,
every index `r ≤ m` satisfies `a_0 ^ (m - r) * a_m ^ r ≤ a_r ^ m`. -/
theorem pow_ge_mul_pow_of_log_concave {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : ∀ k, 0 < a k)
    (hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ m) →
      a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2)
    (r : ℕ) (hr : r ≤ m) :
    a 0 ^ (m - r) * a ⟨m, by omega⟩ ^ r ≤ a ⟨r, by omega⟩ ^ m := by
  suffices hback : ∀ d : ℕ, (hd : d ≤ m) →
      a 0 ^ d * a ⟨m, by omega⟩ ^ (m - d) ≤ a ⟨m - d, by omega⟩ ^ m by
    have h := hback (m - r) (Nat.sub_le m r)
    have hmr : m - (m - r) = r := by omega
    rwa [show (⟨m - (m - r), by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ from Fin.ext hmr, hmr] at h
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    set k : ℕ := m - (d + 1)
    have hk_succ : k + 1 = m - d := by omega
    have hstep := pow_succ_ge_mul_pow_step ha hlc k (by omega)
    rw [show (⟨k + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ from Fin.ext hk_succ,
      show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl] at hstep
    have hlhs_eq : a 0 ^ m * (a 0 ^ d * a ⟨m, by omega⟩ ^ (m - d)) ^ k =
        (a 0 ^ (d + 1) * a ⟨m, by omega⟩ ^ (m - (d + 1))) ^ (k + 1) := by
      have hm_eq : m + d * k = (d + 1) * (k + 1) := by
        calc m + d * k = (k + 1 + d) + d * k := by omega
          _ = (d + 1) * (k + 1) := by ring
      rw [show m - (d + 1) = k from rfl, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
        hm_eq, mul_pow, ← pow_mul, ← pow_mul, hk_succ, Nat.mul_comm (m - d) k]
    have ha0k : 0 ≤ a 0 ^ m := pow_nonneg (ha 0).le _
    have hprod_nn : 0 ≤ a 0 ^ d * a ⟨m, by omega⟩ ^ (m - d) :=
      mul_nonneg (pow_nonneg (ha 0).le _) (pow_nonneg (ha _).le _)
    have hpow_le : (a 0 ^ (d + 1) * a ⟨m, by omega⟩ ^ (m - (d + 1))) ^ (k + 1) ≤
        (a ⟨k, by omega⟩ ^ m) ^ (k + 1) := by
      calc (a 0 ^ (d + 1) * a ⟨m, by omega⟩ ^ (m - (d + 1))) ^ (k + 1)
          = a 0 ^ m * (a 0 ^ d * a ⟨m, by omega⟩ ^ (m - d)) ^ k := hlhs_eq.symm
        _ ≤ a 0 ^ m * (a ⟨m - d, by omega⟩ ^ m) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod_nn (ih (by omega)) k) ha0k
        _ = (a 0 * a ⟨m - d, by omega⟩ ^ k) ^ m := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m k]
        _ ≤ (a ⟨k, by omega⟩ ^ (k + 1)) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (ha 0).le (pow_nonneg (ha _).le _)) hstep m
        _ = (a ⟨k, by omega⟩ ^ m) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact le_of_pow_le_pow_left₀ (by omega : k + 1 ≠ 0) (pow_nonneg (ha _).le m) hpow_le

/-- **Real-power inequality for positive log-concave sequences**: for `m ≥ 1` and a positive
log-concave sequence `a : Fin (m + 1) → ℝ`, every `r ≤ m` satisfies
`a 0 ^ ((m - r : ℝ) / m) * a ⟨m, _⟩ ^ ((r : ℝ) / m) ≤ a ⟨r, _⟩`. -/
theorem rpow_log_concave_seq {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : ∀ k, 0 < a k)
    (hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ m) →
      a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2)
    (r : ℕ) (hr : r ≤ m) :
    a 0 ^ (((m - r : ℕ) : ℝ) / (m : ℝ)) * a ⟨m, by omega⟩ ^ ((r : ℝ) / (m : ℝ)) ≤
      a ⟨r, by omega⟩ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (pow_nonneg (ha 0).le _) (pow_nonneg (ha _).le _))
    (pow_ge_mul_pow_of_log_concave hm ha hlc r hr) (one_div_nonneg.mpr hm_pos.le)
  rwa [Real.mul_rpow (pow_nonneg (ha 0).le _) (pow_nonneg (ha _).le _),
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast (a ⟨r, by omega⟩),
    ← Real.rpow_mul (ha 0).le, ← Real.rpow_mul (ha _).le, ← Real.rpow_mul (ha _).le,
    mul_one_div, mul_one_div, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrpow

/-- **Equality rigidity for positive log-concave sequences**: if `m ≥ 1` and equality holds at
`r = 1` (`a 1 ^ m = a 0 ^ (m - 1) * a m`), then consecutive ratios are constant:
`a (k + 1) * a 0 = a k * a 1` for every `k < m`. -/
theorem eq_mul_of_pow_eq_of_log_concave {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : ∀ k, 0 < a k)
    (hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ m) →
      a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2)
    (heq : a ⟨1, by omega⟩ ^ m = a 0 ^ (m - 1) * a ⟨m, by omega⟩) :
    ∀ k : ℕ, (hk : k < m) →
      a ⟨k + 1, by omega⟩ * a 0 = a ⟨k, by omega⟩ * a ⟨1, by omega⟩ := by
  have hstep_le : ∀ j : ℕ, (hj : j + 1 ≤ m) →
      a ⟨j + 1, by omega⟩ * a ⟨0, by omega⟩ ≤ a ⟨j, by omega⟩ * a ⟨1, by omega⟩ := by
    intro j; induction j with
    | zero => intro _; exact (mul_comm _ _).le
    | succ j ih =>
      intro hj
      have hcomb : (a ⟨j + 2, by omega⟩ * a ⟨0, by omega⟩) * a ⟨j, by omega⟩ ≤
          (a ⟨j + 1, by omega⟩ * a ⟨1, by omega⟩) * a ⟨j, by omega⟩ := by
        calc (a ⟨j + 2, by omega⟩ * a ⟨0, by omega⟩) * a ⟨j, by omega⟩
            = (a ⟨j, by omega⟩ * a ⟨j + 2, by omega⟩) * a ⟨0, by omega⟩ := by ring
          _ ≤ a ⟨j + 1, by omega⟩ ^ 2 * a ⟨0, by omega⟩ :=
            mul_le_mul_of_nonneg_right (hlc (j + 1) (by omega) hj) (ha _).le
          _ = a ⟨j + 1, by omega⟩ * (a ⟨j + 1, by omega⟩ * a ⟨0, by omega⟩) := by ring
          _ ≤ a ⟨j + 1, by omega⟩ * (a ⟨j, by omega⟩ * a ⟨1, by omega⟩) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (ha _).le
          _ = (a ⟨j + 1, by omega⟩ * a ⟨1, by omega⟩) * a ⟨j, by omega⟩ := by ring
      exact le_of_mul_le_mul_right hcomb (ha _)
  have hmin (j : ℕ) (hj : j ≤ m) :
      (⟨min j m, by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (Nat.min_eq_left hj)
  have htel : ∀ r : ℕ, (hr : r ≤ m) →
      (∏ j ∈ Finset.range r, a ⟨min (j + 1) m, by omega⟩) * a 0 =
        (∏ j ∈ Finset.range r, a ⟨min j m, by omega⟩) * a ⟨r, by omega⟩ := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.prod_range_succ, Finset.prod_range_succ, hmin (r + 1) hr, hmin r (by omega),
        mul_right_comm _ (a ⟨r + 1, by omega⟩) (a 0), ih (by omega)]
  have hprod_eq :
      (∏ j ∈ Finset.range m, (a ⟨min (j + 1) m, by omega⟩ * a 0)) =
        ∏ j ∈ Finset.range m, (a ⟨min j m, by omega⟩ * a ⟨1, by omega⟩) := by
    have hL : (∏ j ∈ Finset.range m, (a ⟨min (j + 1) m, by omega⟩ * a 0)) =
        (∏ j ∈ Finset.range m, a ⟨min j m, by omega⟩) * (a 0 ^ (m - 1) * a ⟨m, by omega⟩) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← mul_pow_sub_one (by omega : m ≠ 0) (a 0), ← mul_assoc, htel m le_rfl]
      ring
    rw [hL, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, heq]
  intro k hk; by_contra hne
  have hstrict : a ⟨min (k + 1) m, by omega⟩ * a 0 < a ⟨min k m, by omega⟩ * a ⟨1, by omega⟩ := by
    rw [hmin (k + 1) (by omega), hmin k (by omega)]
    exact lt_of_le_of_ne (hstep_le k (by omega)) hne
  have herase_le :
      (∏ j ∈ (Finset.range m).erase k, (a ⟨min (j + 1) m, by omega⟩ * a 0)) ≤
        ∏ j ∈ (Finset.range m).erase k, (a ⟨min j m, by omega⟩ * a ⟨1, by omega⟩) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (ha _).le (ha _).le) fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [hmin (j + 1) (by omega), hmin j (by omega)]
    exact hstep_le j (by omega)
  have hprod_lt :
      (∏ j ∈ Finset.range m, (a ⟨min (j + 1) m, by omega⟩ * a 0)) <
        ∏ j ∈ Finset.range m, (a ⟨min j m, by omega⟩ * a ⟨1, by omega⟩) := by
    rw [← Finset.mul_prod_erase (Finset.range m) _ (Finset.mem_range.mpr hk),
      ← Finset.mul_prod_erase (Finset.range m) _ (Finset.mem_range.mpr hk)]
    exact (mul_lt_mul_of_pos_right hstrict
      (Finset.prod_pos fun j _ ↦ mul_pos (ha _) (ha _))).trans_le
      (mul_le_mul_of_nonneg_left herase_le (mul_nonneg (ha _).le (ha _).le))
  exact hprod_lt.ne hprod_eq

/-- **Constant-sequence corollary**: if `m ≥ 1`, `a` is positive and log-concave, `a 0 = w`,
`a m = w`, and `a 1 ^ m = a 0 ^ (m - 1) * a m`, then `a k = w` for all `k`. -/
theorem eq_const_of_pow_eq_of_log_concave {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ} {w : ℝ}
    (ha : ∀ k, 0 < a k)
    (hlc : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 ≤ m) →
      a ⟨k - 1, by omega⟩ * a ⟨k + 1, by omega⟩ ≤ a ⟨k, by omega⟩ ^ 2)
    (h0 : a 0 = w) (hm_eq : a ⟨m, by omega⟩ = w)
    (heq : a ⟨1, by omega⟩ ^ m = a 0 ^ (m - 1) * a ⟨m, by omega⟩) :
    ∀ k : Fin (m + 1), a k = w := by
  have hw_pos : 0 < w := h0 ▸ ha 0
  have ha1_pow : a ⟨1, by omega⟩ ^ m = w ^ m := by
    rw [heq, h0, hm_eq]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_add, pow_one]
  have ha1 : a ⟨1, by omega⟩ = w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt (ha _).le (by omega)).ne ha1_pow
    · exact (pow_lt_pow_left₀ hgt hw_pos.le (by omega)).ne' ha1_pow
  have hratios := eq_mul_of_pow_eq_of_log_concave hm ha hlc heq
  suffices hall : ∀ r : ℕ, (hr : r ≤ m) → a ⟨r, by omega⟩ = w from fun k ↦ hall k.val (by omega)
  intro r; induction r with
  | zero => intro _; exact h0
  | succ r ih =>
    intro hr
    have hrat := hratios r (by omega)
    rw [ih (by omega), h0, ha1] at hrat
    exact mul_right_cancel₀ hw_pos.ne' hrat

end LogConcaveSeq

/-! ### Section 3: Spherical-harmonic translation uniqueness -/

section TranslationUniqueness

private lemma mixedQuermassintegral_sub_two_eq_integral_of_isC2Plus {n : ℕ} (hn : 2 ≤ n)
    (X : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {M : ConvexBody (EuclideanSpace ℝ (Fin n))} (hM : M.IsC2Plus) :
    mixedQuermassintegral (n - 2) X M =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          X.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.mixedDiscriminant
              (fun j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ) ↦
                if j.val = 0 then
                  tangentialHessian M.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
                else LinearMap.id)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn1 : 1 ≤ n := by omega
  let T : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ if r.val = 0 then X else if r.val = 1 then M else
      closedUnitBall (EuclideanSpace ℝ (Fin n))
  have hperm : mixedQuermassintegral (n - 2) X M = mixedVolume T := by
    rw [mixedQuermassintegral_def]; congr 1; funext r; dsimp only [T]
    split_ifs <;> first | rfl | omega
  rw [hperm, mixedVolume_eq_integral_of_isC2Plus hn1 fun r hr ↦ by
    dsimp only [T]; split_ifs with h0
    · exact (hr h0).elim
    · exact hM
    · exact isC2Plus_closedUnitBall n]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [T]
  simp only [↓reduceIte]; congr 2; funext j
  have hj0 : (tailIdx hn1 u j).val ≠ 0 := by rw [val_tailIdx]; omega
  simp only [hj0, ↓reduceIte]
  by_cases hj : j.val = 0 <;> simp [hj, tangentialHessian_closedUnitBall]

/-- **Spherical-Harmonic Translation Uniqueness** ( (vi)):
if `2 ≤ n` and two convex bodies `K, L: ConvexBody (EuclideanSpace ℝ (Fin n))` satisfy
`mixedQuermassintegral (n - 2) K M = mixedQuermassintegral (n - 2) L M`
(i.e. $V(K, M, B[n - 2]) = V(L, M, B[n - 2])$) for every convex body `M`, then `K` and `L` are
translates of each other. -/
theorem isTranslateSet_of_forall_mixedVolume_unitBall_eq {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hKL : ∀ M : ConvexBody (EuclideanSpace ℝ (Fin n)),
      mixedQuermassintegral (n - 2) K M = mixedQuermassintegral (n - 2) L M) :
    PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont_supp (B : ConvexBody E) : Continuous fun u : S ↦ B.innerSupportFun (u : E) := by
    have hlip : LipschitzWith ⟨_, B.sSup_norm_image_nonneg⟩ B.supportFun :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]; exact B.abs_supportFun_sub_le g₁ g₂
    rw [funext fun u : S ↦ B.innerSupportFun_eq_supportFun_toDual (u : E)]
    exact hlip.continuous.comp
      ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtypeVal)
  let g : C(S, ℝ) := ⟨fun u ↦ K.innerSupportFun (u : E) - L.innerSupportFun (u : E),
    (hcont_supp K).sub (hcont_supp L)⟩
  have horth : ∀ d : ℕ, d ≠ 1 → ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d,
      ∫ u : S, g u * Y u ∂μ = 0 := by
    intro d hd Y hY
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
    obtain ⟨hp_hom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
    let F : E → ℝ := MvPolynomial.homogPolyExt d p
    have hF_diff : ContDiffOn ℝ 2 F ({0}ᶜ : Set E) := MvPolynomial.contDiffOn_homogPolyExt d p
    obtain ⟨M₁, M₂, hM₁, hM₂, hF_eq⟩ := exists_isC2Plus_sub_eq hF_diff
      fun x _ hc ↦ MvPolynomial.homogPolyExt_smul_of_nonneg hp_hom x hc
    let mdFun (H : E → ℝ) (u : S) : ℝ :=
      LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ) ↦
          if j.val = 0 then tangentialHessian H (u : E) else LinearMap.id)
    have hD_cont_of_c2 (M : ConvexBody E) (hM : M.IsC2Plus) :
        Continuous (mdFun M.innerSupportFun) := by
      let G : Fin (n - 1) → E → ℝ :=
        fun r ↦ if r.val = 0 then M.innerSupportFun else (closedUnitBall E).innerSupportFun
      have hG_cont := continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ n) (F := G)
        (fun r ↦ by
          dsimp only [G]; split_ifs
          · exact (isC2Plus_iff.mp hM).1
          · exact (isC2Plus_iff.mp (isC2Plus_closedUnitBall n)).1)
        (fun r x c hc ↦ by
          dsimp only [G]; split_ifs <;> exact innerSupportFun_smul_of_nonneg _ x hc)
      refine hG_cont.congr fun u ↦ ?_
      dsimp only [mdFun]; congr 1; funext j; dsimp only [G]
      have hjval : (finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n) u) j).val = j.val := rfl
      rw [hjval]; split_ifs
      · rfl
      · exact tangentialHessian_closedUnitBall u
    have hM_diff_int (M : ConvexBody E) (hM : M.IsC2Plus) :
        ∫ u : S, g u * mdFun M.innerSupportFun u ∂μ = 0 := by
      have hint (B : ConvexBody E) :
          Integrable (fun u : S ↦ B.innerSupportFun (u : E) * mdFun M.innerSupportFun u) μ :=
        ((hcont_supp B).mul (hD_cont_of_c2 M hM)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have heqM := hKL M
      rw [mixedQuermassintegral_sub_two_eq_integral_of_isC2Plus hn K hM,
        mixedQuermassintegral_sub_two_eq_integral_of_isC2Plus hn L hM] at heqM
      have hint_eq := mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))) heqM
      rw [show (fun u : S ↦ g u * mdFun M.innerSupportFun u) = fun u : S ↦
          K.innerSupportFun (u : E) * mdFun M.innerSupportFun u -
            L.innerSupportFun (u : E) * mdFun M.innerSupportFun u from
          funext fun u ↦ sub_mul _ _ _, integral_sub (hint K) (hint L)]
      dsimp only [mdFun]; rw [hint_eq, sub_self]
    have hF_add : M₁.innerSupportFun = fun x ↦ F x + M₂.innerSupportFun x :=
      funext fun x ↦ by linarith [hF_eq x]
    have hD_sub (u : S) :
        mdFun F u = mdFun M₁.innerSupportFun u - mdFun M₂.innerSupportFun u := by
      have hu_ne : (u : E) ≠ 0 := by
        intro h0; have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
      have hm : 1 ≤ Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by
        rw [finrank_orth_span_sphere (by omega : 1 ≤ n) u]; omega
      let base : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ) → (ℝ ∙ (u : E))ᗮ →ₗ[ℝ] (ℝ ∙ (u : E))ᗮ :=
        fun _ ↦ LinearMap.id
      have hupd (T : (ℝ ∙ (u : E))ᗮ →ₗ[ℝ] (ℝ ∙ (u : E))ᗮ) :
          (fun j : Fin (Module.finrank ℝ (ℝ ∙ (u : E))ᗮ) ↦
              if j.val = 0 then T else LinearMap.id) =
            Function.update base ⟨0, hm⟩ T := by
        funext j; by_cases hj : j = ⟨0, hm⟩
        · subst hj; simp
        · simp [hj, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h), base]
      dsimp only [mdFun]
      rw [hupd (tangentialHessian F (u : E)), hupd (tangentialHessian M₁.innerSupportFun (u : E)),
        hupd (tangentialHessian M₂.innerSupportFun (u : E)), hF_add,
        tangentialHessian_add_of_contDiffOn hF_diff (isC2Plus_iff.mp hM₂).1 hu_ne,
        LinearMap.mixedDiscriminant_update_add]
      ring
    set c : ℝ := 1 - (d : ℝ) * ((d : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1)
    have hc_ne : c ≠ 0 := by
      have hn_ge : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
      intro hc0
      have hmul : 1 * ((n : ℝ) - 1) = (d : ℝ) * ((d : ℝ) + (n : ℝ) - 2) :=
        (eq_div_iff (by linarith)).mp (sub_eq_zero.mp hc0)
      rcases eq_or_ne d 0 with rfl | hd0
      · simp at hmul; linarith
      · have hd_ge : (2 : ℝ) ≤ (d : ℝ) := mod_cast (show 2 ≤ d by omega)
        nlinarith
    have hint_M (M : ConvexBody E) (hM : M.IsC2Plus) :
        Integrable (fun u : S ↦ g u * mdFun M.innerSupportFun u) μ :=
      (g.continuous.mul (hD_cont_of_c2 M hM)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heig_int : ∫ u : S, c * (g u * MvPolynomial.sphereEval p u) ∂μ = 0 := by
      have hfn : (fun u : S ↦ c * (g u * MvPolynomial.sphereEval p u)) =
          fun u : S ↦ g u * mdFun M₁.innerSupportFun u - g u * mdFun M₂.innerSupportFun u := by
        funext u
        have heig : mdFun F u = c * MvPolynomial.sphereEval p u :=
          MvPolynomial.mixedDiscriminant_tangentialHessian_homogPolyExt hn hp u
        rw [hD_sub u] at heig; linarith [congrArg (g u * ·) heig]
      rw [hfn, integral_sub (hint_M M₁ hM₁) (hint_M M₂ hM₂), hM_diff_int M₁ hM₁,
        hM_diff_int M₂ hM₂, sub_self]
    rw [integral_const_mul] at heig_int
    exact (mul_eq_zero.mp heig_int).resolve_left hc_ne
  obtain ⟨x, hx⟩ :=
    MvPolynomial.exists_inner_eq_of_integral_mul_sphericalHarmonic_eq_zero (by omega : 1 ≤ n) horth
  refine isTranslateSet_coe_iff.mpr ⟨x, eq_iff_innerSupportFun_eq.mpr (funext fun v ↦ ?_)⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : S := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
    have hgu : K.innerSupportFun (u : E) - L.innerSupportFun (u : E) = ⟪x, (u : E)⟫ := hx u
    rw [show v = ‖v‖ • (u : E) by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne'],
      K.innerSupportFun_smul_of_nonneg (u : E) hv_pos.le,
      (x +ᵥ L).innerSupportFun_smul_of_nonneg (u : E) hv_pos.le, innerSupportFun_vadd,
      show K.innerSupportFun (u : E) = ⟪x, (u : E)⟫ + L.innerSupportFun (u : E) by linarith]

end TranslationUniqueness

/-! ### Section 4: Generalized Minkowski inequality with full homothety equality -/

section GeneralizedMinkowski

private lemma eq_of_forall_pos_quadratic_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a * t + b * t ^ 2) : 0 ≤ a := by
  by_contra ha_neg; push Not at ha_neg
  by_cases hb : b ≤ 0
  · nlinarith [h 1 zero_lt_one]
  · push Not at hb
    have ht_ineq := h ((-a) / (2 * b)) (div_pos (by linarith) (by positivity))
    have hval : a * ((-a) / (2 * b)) + b * ((-a) / (2 * b)) ^ 2 = -(a ^ 2 / (4 * b)) := by
      field_simp [hb.ne']; ring
    rw [hval] at ht_ineq
    linarith [div_pos (sq_pos_of_ne_zero ha_neg.ne) (show 0 < 4 * b by positivity)]

private lemma mixedVolume_eq_of_forall_card_filter_eq {n : ℕ}
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (F G : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hcard : ∀ X : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (Finset.univ.filter (fun s : Fin n ↦ F s = X)).card =
        (Finset.univ.filter (fun s : Fin n ↦ G s = X)).card) :
    mixedVolume F = mixedVolume G := by
  have he (X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      ∃ e : {s : Fin n // F s = X} ≃ {s : Fin n // G s = X}, True :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcard X]), trivial⟩
  choose e _ using he
  let f : Fin n → Fin n := fun s ↦ (e (F s) ⟨s, rfl⟩).val
  have hGf : ∀ s : Fin n, G (f s) = F s := fun s ↦ (e (F s) ⟨s, rfl⟩).property
  have hinj : Function.Injective f := by
    have hcast : ∀ {X Y : ConvexBody (EuclideanSpace ℝ (Fin n))} (s₂ : Fin n)
        (hXY : X = Y) (hs₂ : F s₂ = Y),
        (e Y ⟨s₂, hs₂⟩).val = (e X ⟨s₂, hs₂.trans hXY.symm⟩).val := by
      rintro X _ s₂ rfl hs₂; rfl
    intro s₁ s₂ hfs
    have hF : F s₁ = F s₂ := by rw [← hGf s₁, ← hGf s₂, hfs]
    exact congrArg Subtype.val ((e (F s₁)).injective
      (Subtype.ext ((hfs : f s₁ = f s₂).trans (hcast s₂ hF rfl))))
  rw [← mixedVolume_comp_perm G (Equiv.ofBijective f hinj.bijective_of_finite)]
  congr 1; funext s; exact (hGf s).symm

private lemma card_filter_fin_lt_sub_eq {n b a : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val ∧ s.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val ∧ s.val < b)).card =
      (Finset.univ : Finset (Fin (b - a))).card :=
    Finset.card_bij
      (fun s hs ↦ ⟨s.val - a, by have := (Finset.mem_filter.mp hs).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j _ ↦ ⟨⟨j.val + a, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_fin_lt_eq_ite {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {α : Type*} [DecidableEq α] (U V : α) :
    (Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val ∧ s.val < b ∧ U = V)).card =
      if U = V then b - a else 0 := by
  by_cases h : U = V
  · simp only [h, and_true, ↓reduceIte]; exact card_filter_fin_lt_sub_eq hab hbn
  · simp [h]

private lemma mixedVolume_afTuple_variational_eq {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))} {w : ℝ} (hw : 0 < w)
    (hKK : mixedVolume (afTuple K K A) = w)
    (hKL : mixedVolume (afTuple K L A) = w)
    (hLL : mixedVolume (afTuple L L A) = w)
    (M : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (afTuple M K A) = mixedVolume (afTuple M L A) := by
  let E := EuclideanSpace ℝ (Fin n)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsym (X Y : ConvexBody E) : mixedVolume (afTuple X Y A) = mixedVolume (afTuple Y X A) := by
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ ⟨1, by omega⟩
    rw [← mixedVolume_comp_perm (afTuple X Y A) σ]
    congr 1; funext r; rw [Function.comp_apply]
    by_cases hr0 : r = i₀
    · subst hr0; rw [Equiv.swap_apply_left]; simp [i₀, afTuple_one hn, afTuple_zero hn]
    · by_cases hr1 : r = ⟨1, by omega⟩
      · subst hr1; rw [Equiv.swap_apply_right]; simp [i₀, afTuple_one hn, afTuple_zero hn]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1]
        simp [afTuple_def, show r.val ≠ 0 from fun h ↦ hr0 (Fin.ext h),
          show r.val ≠ 1 from fun h ↦ hr1 (Fin.ext h)]
  have hupd0 (X Y Z : ConvexBody E) :
      afTuple X Z A = Function.update (afTuple Y Z A) i₀ X := by
    funext r; by_cases hr : r = i₀
    · subst hr; simp [i₀, afTuple_zero hn]
    · rw [Function.update_of_ne hr]
      simp [afTuple_def, show r.val ≠ 0 from fun h ↦ hr (Fin.ext h)]
  have hexp_left (X Y : ConvexBody E) {t : ℝ} (ht : 0 ≤ t) :
      mixedVolume (afTuple (X + t • M) Y A) =
        mixedVolume (afTuple X Y A) + t * mixedVolume (afTuple M Y A) := by
    have h1 : mixedVolume (afTuple (X + t • M) Y A) =
        mixedVolume (Function.update (afTuple X Y A) i₀ X) +
          mixedVolume (Function.update (afTuple X Y A) i₀ (t • M)) := by
      rw [hupd0 (X + t • M) X Y, mixedVolume_update_add]
    rw [h1, ← hupd0 X X Y, mixedVolume_update_smul _ _ ht, ← hupd0 M X Y]
  have hexp_diag (X : ConvexBody E) {t : ℝ} (ht : 0 ≤ t) :
      mixedVolume (afTuple (X + t • M) (X + t • M) A) =
        mixedVolume (afTuple X X A) + 2 * t * mixedVolume (afTuple M X A) +
          t ^ 2 * mixedVolume (afTuple M M A) := by
    rw [hexp_left X (X + t • M) ht, hsym X (X + t • M), hexp_left X X ht,
      hsym M (X + t • M), hexp_left X M ht, hsym X M]; ring
  have hdir {X Y : ConvexBody E}
      (hXX : mixedVolume (afTuple X X A) = w)
      (hXY : mixedVolume (afTuple X Y A) = w)
      (hYY : mixedVolume (afTuple Y Y A) = w) :
      mixedVolume (afTuple M X A) ≤ mixedVolume (afTuple M Y A) := by
    set p : ℝ := mixedVolume (afTuple M Y A)
    set q : ℝ := mixedVolume (afTuple M X A)
    set m : ℝ := mixedVolume (afTuple M M A)
    have hquad : ∀ t : ℝ, 0 < t → 0 ≤ (2 * w * (p - q)) * t + (p ^ 2 - w * m) * t ^ 2 := by
      intro t ht
      have haf := mixedVolume_afTuple_sq_ge_mul hn (X + t • M) Y A
      rw [hexp_left X Y ht.le, hexp_diag X ht.le, hXX, hXY, hYY] at haf
      change (w + 2 * t * q + t ^ 2 * m) * w ≤ (w + t * p) ^ 2 at haf
      linarith
    nlinarith [eq_of_forall_pos_quadratic_nonneg hquad]
  exact le_antisymm (hdir hKK hKL hLL) (hdir hLL (hsym K L ▸ hKL) hKK)

private def qSeqTuple {n : ℕ} (i r : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun s ↦ if s.val < i - r then K else if s.val < i then L else
    closedUnitBall (EuclideanSpace ℝ (Fin n))

private lemma mixedVolume_qSeqTuple_zero {n i : ℕ} (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (qSeqTuple i 0 K L) = quermassintegralMixed (n - i) K := by
  rw [quermassintegralMixed_def]; congr 1; funext s; dsimp only [qSeqTuple]
  split_ifs <;> first | rfl | omega

private lemma mixedVolume_qSeqTuple_one {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (qSeqTuple i 1 K L) = mixedQuermassintegral (n - i) K L := by
  rw [mixedQuermassintegral_def]; congr 1; funext s; dsimp only [qSeqTuple]
  split_ifs <;> first | rfl | omega

private lemma mixedVolume_qSeqTuple_self {n i : ℕ} (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (qSeqTuple i i K L) = quermassintegralMixed (n - i) L := by
  rw [quermassintegralMixed_def]; congr 1; funext s; dsimp only [qSeqTuple]
  split_ifs <;> first | rfl | omega

private def qTail {n : ℕ} (i r : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun j ↦ if j.val < i - 2 - r then K else if j.val < i - 2 then L else
    closedUnitBall (EuclideanSpace ℝ (Fin n))

private def mSeqTuple {n : ℕ} (i r : ℕ)
    (M K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun s ↦ if s.val = 0 then M else if s.val < i - r then K else if s.val < i then L else
    closedUnitBall (EuclideanSpace ℝ (Fin n))

private lemma card_filter_three_zones {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n)
    {α : Type*} [DecidableEq α] (F : Fin n → α) (K L B X : α)
    (hK : ∀ s : Fin n, a ≤ s.val → s.val < b → F s = K)
    (hL : ∀ s : Fin n, b ≤ s.val → s.val < c → F s = L)
    (hB : ∀ s : Fin n, c ≤ s.val → F s = B) :
    ((Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val)).filter (fun s ↦ F s = X)).card =
      (if K = X then b - a else 0) + (if L = X then c - b else 0) +
      (if B = X then n - c else 0) := by
  have hpart : (Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val)).filter (fun s ↦ F s = X) =
      (Finset.univ.filter (fun s : Fin n ↦ a ≤ s.val ∧ s.val < b ∧ K = X)) ∪
      ((Finset.univ.filter (fun s : Fin n ↦ b ≤ s.val ∧ s.val < c ∧ L = X)) ∪
       (Finset.univ.filter (fun s : Fin n ↦ c ≤ s.val ∧ s.val < n ∧ B = X))) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s.isLt]
    by_cases h1 : s.val < b
    · exact ⟨fun ⟨ha, hX⟩ ↦ Or.inl ⟨ha, h1, (hK s ha h1).symm.trans hX⟩, fun h ↦ by
        rcases h with ⟨ha, _, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> first | exact ⟨ha, hK s ha h1⟩ | omega⟩
    · by_cases h2 : s.val < c
      · exact ⟨fun ⟨_, hX⟩ ↦ Or.inr (Or.inl ⟨by omega, h2, (hL s (by omega) h2).symm.trans hX⟩),
          fun h ↦ by
            rcases h with ⟨_, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _⟩ <;>
              first | exact ⟨by omega, hL s (by omega) h2⟩ | omega⟩
      · exact ⟨fun ⟨_, hX⟩ ↦ Or.inr (Or.inr ⟨by omega, (hB s (by omega)).symm.trans hX⟩),
          fun h ↦ by
            rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, rfl⟩ <;>
              first | exact ⟨by omega, hB s (by omega)⟩ | omega⟩
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_union] at hs1 hs2; rcases hs2 with h | h <;> omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      simp only [Finset.mem_filter] at hs1 hs2; omega),
    card_filter_fin_lt_eq_ite hab (hbc.trans hcn),
    card_filter_fin_lt_eq_ite hbc hcn, card_filter_fin_lt_eq_ite hcn le_rfl]
  omega

private lemma card_filter_afTuple_qTail {n i r : ℕ} (hr : r + 2 ≤ i) (hin : i ≤ n)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (Z W K L X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (Finset.univ.filter (fun s : Fin n ↦ afTuple Z W (qTail i r K L) s = X)).card =
      (if Z = X then 1 else 0) + (if W = X then 1 else 0) +
      (if K = X then i - 2 - r else 0) + (if L = X then r else 0) +
      (if closedUnitBall (EuclideanSpace ℝ (Fin n)) = X then n - i else 0) := by
  have hn : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert i₀ (insert i₁ (Finset.univ.filter (fun s : Fin n ↦ 2 ≤ s.val))) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, i₀, i₁]; omega
  rw [hsplit, Finset.filter_insert, Finset.filter_insert]
  have hc_ins : ∀ {a : Fin n} {V : ConvexBody (EuclideanSpace ℝ (Fin n))}
      {S : Finset (Fin n)}, a ∉ S → afTuple Z W (qTail i r K L) a = V →
      (if afTuple Z W (qTail i r K L) a = X then insert a S else S).card =
        (if V = X then 1 else 0) + S.card := by
    intro a V S hS ha; rw [ha]; split_ifs <;> simp [Finset.card_insert_of_notMem hS]; omega
  rw [hc_ins (V := Z) (by split_ifs <;> simp [Fin.ext_iff]) (afTuple_zero hn _ _ _),
    hc_ins (V := W) (by simp) (afTuple_one hn _ _ _),
    card_filter_three_zones (a := 2) (b := i - r) (c := i) (by omega) (by omega) hin _ K L
      (closedUnitBall (EuclideanSpace ℝ (Fin n))) X
      (fun s hs2 hslt ↦ by rw [afTuple_def]; dsimp only [qTail]; split_ifs <;> first | rfl | omega)
      (fun s hsge hslt ↦ by rw [afTuple_def]; dsimp only [qTail]; split_ifs <;> first | rfl | omega)
      (fun s hsge ↦ by rw [afTuple_def]; dsimp only [qTail]; split_ifs <;> first | rfl | omega),
    show i - r - 2 = i - 2 - r by omega, show i - (i - r) = r by omega]
  ring

private lemma card_filter_qSeqTuple {n i q : ℕ} (hq : q ≤ i) (hin : i ≤ n)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (K L X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (Finset.univ.filter (fun s : Fin n ↦ qSeqTuple i q K L s = X)).card =
      (if K = X then i - q else 0) + (if L = X then q else 0) +
      (if closedUnitBall (EuclideanSpace ℝ (Fin n)) = X then n - i else 0) := by
  conv_lhs =>
    rw [show (Finset.univ : Finset (Fin n)) = Finset.univ.filter (fun s : Fin n ↦ 0 ≤ s.val) from
      by ext s; simp]
  rw [card_filter_three_zones (a := 0) (b := i - q) (c := i) (by omega) (by omega) hin _ K L
    (closedUnitBall (EuclideanSpace ℝ (Fin n))) X
    (fun s _ hslt ↦ by dsimp only [qSeqTuple]; rw [ite_eq_left hslt])
    (fun s hsge hslt ↦ by dsimp only [qSeqTuple]; rw [ite_eq_right (by omega), ite_eq_left hslt])
    (fun s hsge ↦ by dsimp only [qSeqTuple]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]),
    Nat.sub_zero, show i - (i - q) = q by omega]

private lemma card_filter_mSeqTuple {n i r : ℕ} (hi1 : 1 ≤ i) (hr : r ≤ i - 1) (hin : i ≤ n)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (M K L X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (Finset.univ.filter (fun s : Fin n ↦ mSeqTuple i r M K L s = X)).card =
      (if M = X then 1 else 0) + (if K = X then i - 1 - r else 0) +
      (if L = X then r else 0) +
      (if closedUnitBall (EuclideanSpace ℝ (Fin n)) = X then n - i else 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert i₀ (Finset.univ.filter (fun s : Fin n ↦ 1 ≤ s.val)) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, i₀]; omega
  rw [hsplit, Finset.filter_insert, show mSeqTuple i r M K L i₀ = M by simp [mSeqTuple, i₀]]
  have hc_ins : ∀ S : Finset (Fin n), i₀ ∉ S →
      (if M = X then insert i₀ S else S).card = (if M = X then 1 else 0) + S.card := by
    intro S hS; split_ifs <;> simp [Finset.card_insert_of_notMem hS]; omega
  rw [hc_ins _ (by simp [i₀]),
    card_filter_three_zones (a := 1) (b := i - r) (c := i) (by omega) (by omega) hin _ K L
      (closedUnitBall (EuclideanSpace ℝ (Fin n))) X
      (fun s hs1 hslt ↦ by dsimp only [mSeqTuple]; split_ifs <;> first | rfl | omega)
      (fun s hsge hslt ↦ by dsimp only [mSeqTuple]; split_ifs <;> first | rfl | omega)
      (fun s hsge ↦ by dsimp only [mSeqTuple]; split_ifs <;> first | rfl | omega),
    show i - r - 1 = i - 1 - r by omega, show i - (i - r) = r by omega]
  ring

private lemma mixedVolume_afTuple_qTail_qSeq {n i r : ℕ} (hr : r + 2 ≤ i) (hin : i ≤ n)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (Z W K L : ConvexBody (EuclideanSpace ℝ (Fin n))) (q : ℕ) (hq : q ≤ i)
    (hcard : ∀ X : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (if Z = X then 1 else 0) + (if W = X then 1 else 0) +
        (if K = X then i - 2 - r else 0) + (if L = X then r else 0) =
      (if K = X then i - q else 0) + (if L = X then q else 0)) :
    mixedVolume (afTuple Z W (qTail i r K L)) = mixedVolume (qSeqTuple i q K L) :=
  mixedVolume_eq_of_forall_card_filter_eq _ _ fun X ↦ by
    rw [card_filter_afTuple_qTail hr hin, card_filter_qSeqTuple hq hin]; linarith [hcard X]

private lemma mixedVolume_afTuple_qTail_mSeq {n i r : ℕ} (hr : r + 2 ≤ i) (hin : i ≤ n)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (Z W M K L : ConvexBody (EuclideanSpace ℝ (Fin n))) (r' : ℕ) (hr' : r' ≤ i - 1)
    (hcard : ∀ X : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (if Z = X then 1 else 0) + (if W = X then 1 else 0) +
        (if K = X then i - 2 - r else 0) + (if L = X then r else 0) =
      (if M = X then 1 else 0) + (if K = X then i - 1 - r' else 0) +
        (if L = X then r' else 0)) :
    mixedVolume (afTuple Z W (qTail i r K L)) = mixedVolume (mSeqTuple i r' M K L) :=
  mixedVolume_eq_of_forall_card_filter_eq _ _ fun X ↦ by
    rw [card_filter_afTuple_qTail hr hin, card_filter_mSeqTuple (by omega) hr' hin]
    linarith [hcard X]

private lemma mixedVolume_qSeqTuple_sq_ge_mul {n i r : ℕ} (hr : r + 2 ≤ i) (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (qSeqTuple i r K L) * mixedVolume (qSeqTuple i (r + 2) K L) ≤
      mixedVolume (qSeqTuple i (r + 1) K L) ^ 2 := by
  classical
  have h0 := mixedVolume_afTuple_qTail_qSeq hr hin K K K L r (by omega)
    fun X ↦ by split_ifs <;> omega
  have h1 := mixedVolume_afTuple_qTail_qSeq hr hin K L K L (r + 1) (by omega)
    fun X ↦ by split_ifs <;> omega
  have h2 := mixedVolume_afTuple_qTail_qSeq hr hin L L K L (r + 2) (by omega)
    fun X ↦ by split_ifs <;> omega
  rw [← h0, ← h1, ← h2]
  exact mixedVolume_afTuple_sq_ge_mul (by omega) K L (qTail i r K L)

/-- **Generalized Minkowski Inequality** ( (ii)):
for `2 ≤ i ≤ n` and all convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)` (with no interior
assumptions),
$$W_{n - i}(K)^{i - 1} W_{n - i}(L) \le W_{n - i}(K, L)^i.$$ -/
theorem quermassintegralMixed_genMinkowski {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - i) K ^ (i - 1) * quermassintegralMixed (n - i) L ≤
      mixedQuermassintegral (n - i) K L ^ i := by
  let E := EuclideanSpace ℝ (Fin n)
  let B := closedUnitBall E
  let Kseq (k : ℕ) : ConvexBody E := K + (((k : ℝ) + 1)⁻¹) • B
  let Lseq (k : ℕ) : ConvexBody E := L + (((k : ℝ) + 1)⁻¹) • B
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hB_lim : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) • B) atTop (𝓝 (0 : ConvexBody E)) := by
    have hsmul_cont : Continuous (fun t : ℝ ↦ t • B) :=
      continuous_smul.comp (continuous_id.prodMk (continuous_const (y := B)))
    have h0B : (0 : ℝ) • B = 0 :=
      SetLike.coe_injective (by rw [coe_smul, Set.zero_smul_set B.nonempty, coe_zero])
    exact h0B ▸ (hsmul_cont.tendsto 0).comp hinv
  have hK_lim : Tendsto Kseq atTop (𝓝 K) := by simpa [Kseq] using tendsto_const_nhds.add hB_lim
  have hL_lim : Tendsto Lseq atTop (𝓝 L) := by simpa [Lseq] using tendsto_const_nhds.add hB_lim
  have hWK_cont : Continuous (quermassintegralMixed (n := n) (n - i)) := by
    rw [funext fun X : ConvexBody E ↦ quermassintegralMixed_def (n - i) X]
    refine continuous_mixedVolume.comp (continuous_pi fun r ↦ ?_)
    split_ifs; exacts [continuous_id, continuous_const]
  have hWKL_cont : Continuous fun p : ConvexBody E × ConvexBody E ↦
      mixedQuermassintegral (n - i) p.1 p.2 := by
    rw [funext fun p : ConvexBody E × ConvexBody E ↦ mixedQuermassintegral_def (n - i) p.1 p.2]
    refine continuous_mixedVolume.comp (continuous_pi fun r ↦ ?_)
    split_ifs; exacts [continuous_fst, continuous_snd, continuous_const]
  refine le_of_tendsto_of_tendsto
    (((hWK_cont.continuousAt.tendsto.comp hK_lim).pow (i - 1)).mul
      (hWK_cont.continuousAt.tendsto.comp hL_lim))
    ((hWKL_cont.continuousAt.tendsto.comp (hK_lim.prodMk_nhds hL_lim)).pow i)
    (Eventually.of_forall fun k ↦ ?_)
  have hint_add (X : ConvexBody E) :
      (interior ((X + (((k : ℝ) + 1)⁻¹) • B : ConvexBody E) : Set E)).Nonempty := by
    obtain ⟨x, hx⟩ := X.nonempty
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    refine ⟨x, interior_maximal (fun z hz ↦ ?_) Metric.isOpen_ball
      (Metric.mem_ball_self (inv_pos.mpr hk_pos))⟩
    rw [coe_add, coe_smul, coe_closedUnitBall]
    refine Set.mem_add.mpr ⟨x, hx, (((k : ℝ) + 1)⁻¹) • (((k : ℝ) + 1) • (z - x)),
      Set.smul_mem_smul_set (mem_closedBall_zero_iff.mpr ?_), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
      exact (mul_le_mul_of_nonneg_left hz.le hk_pos.le).trans_eq (mul_inv_cancel₀ hk_pos.ne')
    · rw [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul, add_sub_cancel]
  let a : Fin (i + 1) → ℝ := fun r ↦ mixedVolume (qSeqTuple i r.val (Kseq k) (Lseq k))
  have ha_pos : ∀ r : Fin (i + 1), 0 < a r := fun r ↦
    mixedVolume_pos_of_nonempty_interior fun s ↦ by
      dsimp only [qSeqTuple]; split_ifs
      exacts [hint_add K, hint_add L, interior_closedUnitBall_nonempty]
  have hlc : ∀ r : ℕ, 1 ≤ r → (hr : r + 1 ≤ i) →
      a ⟨r - 1, by omega⟩ * a ⟨r + 1, by omega⟩ ≤ a ⟨r, by omega⟩ ^ 2 := fun r hr1 hri ↦ by
    have h := mixedVolume_qSeqTuple_sq_ge_mul (r := r - 1) (by omega) hin (Kseq k) (Lseq k)
    rwa [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at h
  have hineq := pow_ge_mul_pow_of_log_concave (by omega : 1 ≤ i) ha_pos hlc 1 (by omega)
  rwa [show a 0 = quermassintegralMixed (n - i) (Kseq k) from
      mixedVolume_qSeqTuple_zero hin (Kseq k) (Lseq k),
    show a ⟨1, by omega⟩ = mixedQuermassintegral (n - i) (Kseq k) (Lseq k) from
      mixedVolume_qSeqTuple_one (by omega) hin (Kseq k) (Lseq k),
    show a ⟨i, by omega⟩ = quermassintegralMixed (n - i) (Lseq k) from
      mixedVolume_qSeqTuple_self hin (Kseq k) (Lseq k), pow_one] at hineq

private lemma isTranslateSet_of_const_qSeqTuple {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    {w : ℝ} (hw : 0 < w)
    (hconst : ∀ r : ℕ, r ≤ i → mixedVolume (qSeqTuple i r K L) = w) :
    PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  induction i generalizing w with
  | zero => omega
  | succ m ih =>
    have hn : 2 ≤ n := by omega
    have hstep_M (M : ConvexBody (EuclideanSpace ℝ (Fin n))) (r : ℕ) (hr : r + 1 ≤ m) :
        mixedVolume (mSeqTuple (m + 1) r M K L) =
          mixedVolume (mSeqTuple (m + 1) (r + 1) M K L) := by
      have hr2 : r + 2 ≤ m + 1 := by omega
      have hvar := mixedVolume_afTuple_variational_eq hn hw
        ((mixedVolume_afTuple_qTail_qSeq hr2 hin K K K L r (by omega)
          fun _ ↦ by split_ifs <;> omega).trans (hconst r (by omega)))
        ((mixedVolume_afTuple_qTail_qSeq hr2 hin K L K L (r + 1) (by omega)
          fun _ ↦ by split_ifs <;> omega).trans (hconst (r + 1) (by omega)))
        ((mixedVolume_afTuple_qTail_qSeq hr2 hin L L K L (r + 2) (by omega)
          fun _ ↦ by split_ifs <;> omega).trans (hconst (r + 2) (by omega))) M
      rwa [mixedVolume_afTuple_qTail_mSeq hr2 hin M K M K L r (by omega)
          fun _ ↦ by split_ifs <;> omega,
        mixedVolume_afTuple_qTail_mSeq hr2 hin M L M K L (r + 1) (by omega)
          fun _ ↦ by split_ifs <;> omega] at hvar
    have hchain_M (M : ConvexBody (EuclideanSpace ℝ (Fin n))) (r : ℕ) : r ≤ m →
        mixedVolume (mSeqTuple (m + 1) r M K L) = mixedVolume (mSeqTuple (m + 1) 0 M K L) := by
      induction r with
      | zero => intro _; rfl
      | succ r ihr => intro hrm; rw [← hstep_M M r hrm, ihr (by omega)]
    by_cases hm1 : m = 1
    · subst hm1
      refine isTranslateSet_of_forall_mixedVolume_unitBall_eq hn fun M ↦ ?_
      have hc := (hchain_M M 1 le_rfl).symm
      have h0 : mixedVolume (mSeqTuple 2 0 M K L) = mixedQuermassintegral (n - 2) K M :=
        (mixedVolume_eq_of_forall_card_filter_eq _ _ fun X ↦ by
          rw [card_filter_mSeqTuple (by omega) (by omega) hn, card_filter_qSeqTuple (by omega) hn]
          split_ifs <;> omega).trans (mixedVolume_qSeqTuple_one (by omega) hn K M)
      have h1 : mixedVolume (mSeqTuple 2 1 M K L) = mixedQuermassintegral (n - 2) L M :=
        (mixedVolume_eq_of_forall_card_filter_eq _ _ fun X ↦ by
          rw [card_filter_mSeqTuple (by omega) (by omega) hn, card_filter_qSeqTuple (by omega) hn]
          split_ifs <;> omega).trans (mixedVolume_qSeqTuple_one (by omega) hn L M)
      rwa [h0, h1] at hc
    · have hm2 : 2 ≤ m := by omega
      have hw' : 0 < mixedVolume (qSeqTuple m 0 K L) :=
        mixedVolume_pos_of_nonempty_interior fun s ↦ by
          dsimp only [qSeqTuple]; split_ifs
          exacts [hK, hL, interior_closedUnitBall_nonempty]
      refine ih hm2 (by omega) hw' fun r hrm ↦ ?_
      have hB {q : ℕ} (hq : q ≤ m) :
          mixedVolume (mSeqTuple (m + 1) q (closedUnitBall (EuclideanSpace ℝ (Fin n))) K L) =
            mixedVolume (qSeqTuple m q K L) :=
        mixedVolume_eq_of_forall_card_filter_eq _ _ fun X ↦ by
          rw [card_filter_mSeqTuple (by omega) (by omega) hin, card_filter_qSeqTuple hq (by omega)]
          split_ifs <;> omega
      rw [← hB hrm, ← hB (Nat.zero_le m)]
      exact hchain_M (closedUnitBall (EuclideanSpace ℝ (Fin n))) r hrm

/-- **Equality Characterization in the Generalized Minkowski Inequality**
( (ii)):
for `2 ≤ i ≤ n` and convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)` with nonempty interiors,
$$W_{n - i}(K, L)^i = W_{n - i}(K)^{i - 1} W_{n - i}(L)$$
holds if and only if `K` and `L` are positively homothetic. -/
theorem quermassintegralMixed_genMinkowski_eq_iff {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    mixedQuermassintegral (n - i) K L ^ i =
        quermassintegralMixed (n - i) K ^ (i - 1) * quermassintegralMixed (n - i) L ↔
      PaperLib.Convex.IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin n)))
        (L : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  constructor
  · intro heq
    have hWK_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hK
    have hWL_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hL
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    set c : ℝ := (quermassintegralMixed (n - i) K / quermassintegralMixed (n - i) L) ^
      ((1 : ℝ) / (i : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hWK_pos hWL_pos) _
    have hc_pow : c ^ i = quermassintegralMixed (n - i) K / quermassintegralMixed (n - i) L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hWK_pos hWL_pos).le,
        one_div_mul_cancel hi_pos.ne', Real.rpow_one]
    let L' : ConvexBody E := c • L
    have hhom_LL' : PaperLib.Convex.IsHomotheticSet (L : Set E) (L' : Set E) := by
      rw [coe_smul]; exact PaperLib.Convex.isHomotheticSet_smul_of_pos (L : Set E) hc_pos
    have hL'_int : (interior (L' : Set E)).Nonempty := hhom_LL'.nonempty_interior hL
    have hWL' : quermassintegralMixed (n - i) L' = quermassintegralMixed (n - i) K := by
      rw [quermassintegralMixed_smul (Nat.sub_le n i) hc_pos.le, Nat.sub_sub_self hin, hc_pow,
        div_mul_cancel₀ _ hWL_pos.ne']
    have hWKL' : mixedQuermassintegral (n - i) K L' ^ i =
        quermassintegralMixed (n - i) K ^ (i - 1) * quermassintegralMixed (n - i) L' := by
      rw [mixedQuermassintegral_smul_right (by omega : n - i < n) hc_pos.le, mul_pow, heq,
        quermassintegralMixed_smul (Nat.sub_le n i) hc_pos.le, Nat.sub_sub_self hin]; ring
    let a : Fin (i + 1) → ℝ := fun r ↦ mixedVolume (qSeqTuple i r.val K L')
    have ha_pos : ∀ r : Fin (i + 1), 0 < a r := fun r ↦
      mixedVolume_pos_of_nonempty_interior fun s ↦ by
        dsimp only [qSeqTuple]; split_ifs
        exacts [hK, hL'_int, interior_closedUnitBall_nonempty]
    have hlc : ∀ r : ℕ, 1 ≤ r → (hr : r + 1 ≤ i) →
        a ⟨r - 1, by omega⟩ * a ⟨r + 1, by omega⟩ ≤ a ⟨r, by omega⟩ ^ 2 := by
      intro r hr1 hri; dsimp only [a]
      have h := mixedVolume_qSeqTuple_sq_ge_mul (r := r - 1) (by omega) hin K L'
      rwa [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at h
    have ha0 : a 0 = quermassintegralMixed (n - i) K := mixedVolume_qSeqTuple_zero hin K L'
    have ha1 : a ⟨1, by omega⟩ = mixedQuermassintegral (n - i) K L' :=
      mixedVolume_qSeqTuple_one (by omega) hin K L'
    have hai : a ⟨i, by omega⟩ = quermassintegralMixed (n - i) K := by
      change mixedVolume (qSeqTuple i i K L') = quermassintegralMixed (n - i) K
      rw [mixedVolume_qSeqTuple_self hin K L', hWL']
    have ha_eq : a ⟨1, by omega⟩ ^ i = a 0 ^ (i - 1) * a ⟨i, by omega⟩ := by
      rw [ha0, ha1, hai, hWKL', hWL']
    have hconst_fin := eq_const_of_pow_eq_of_log_concave (by omega : 1 ≤ i) ha_pos hlc ha0 hai ha_eq
    exact (isTranslateSet_of_const_qSeqTuple hi2 hin hK hL'_int hWK_pos
      fun r hri ↦ hconst_fin ⟨r, by omega⟩).isHomotheticSet.trans hhom_LL'.symm
  · intro hhom
    obtain ⟨a, x, ha, rfl⟩ := isHomotheticSet_coe_iff.mp hhom.symm
    have hv : mixedQuermassintegral (n - i) K (x +ᵥ a • K) =
        mixedQuermassintegral (n - i) K (a • K) := by
      simpa [zero_vadd] using mixedQuermassintegral_vadd (n - i) (0 : E) x K (a • K)
    rw [hv, mixedQuermassintegral_smul_right (by omega : n - i < n) ha.le,
      mixedQuermassintegral_self, quermassintegralMixed_vadd,
      quermassintegralMixed_smul (Nat.sub_le n i) ha.le, Nat.sub_sub_self hin, mul_pow]
    let WK : ℝ := quermassintegralMixed (n - i) K
    have hi_split : WK ^ i = WK ^ (i - 1) * WK := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_add, pow_one]
    change a ^ i * WK ^ i = WK ^ (i - 1) * (a ^ i * WK)
    rw [hi_split]; ring

end GeneralizedMinkowski

/-! ### Section 5: Multiplicative Brunn–Minkowski inequality for quermassintegrals and intrinsic
volumes -/

section QuermassintegralLogConcave

private lemma vadd_smul_le_convex_comb {n : ℕ} (t : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ L) :
    ((1 - t) • y) +ᵥ (t • K) ≤ t • K + (1 - t) • L := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hw
  exact Set.mem_add.mpr ⟨t • x, Set.smul_mem_smul_set hx,
    (1 - t) • y, Set.smul_mem_smul_set hy, by rw [vadd_eq_add, add_comm]⟩

private lemma convex_comb_vadd_eq {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    t • (x +ᵥ L) + (1 - t) • L = (t • x) +ᵥ L := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
  rw [innerSupportFun_add, innerSupportFun_smul ht0, innerSupportFun_smul (sub_nonneg.mpr ht1),
    innerSupportFun_vadd, innerSupportFun_vadd, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma genMinkowski_rpow_le {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    (X Y : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - i) X ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) *
        quermassintegralMixed (n - i) Y ^ ((1 : ℝ) / (i : ℝ)) ≤
      mixedQuermassintegral (n - i) X Y := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWX := quermassintegralMixed_nonneg (n - i) X
  have hWY := quermassintegralMixed_nonneg (n - i) Y
  have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hWX _) hWY)
    (quermassintegralMixed_genMinkowski hi2 hin X Y) (one_div_nonneg.mpr hi_pos.le)
  rwa [Real.mul_rpow (pow_nonneg hWX _) hWY, ← Real.rpow_natCast,
    ← Real.rpow_natCast (mixedQuermassintegral (n - i) X Y),
    ← Real.rpow_mul hWX, ← Real.rpow_mul (mixedQuermassintegral_nonneg (n - i) X Y),
    mul_one_div, mul_one_div_cancel hi_pos.ne', Real.rpow_one] at hrpow

private lemma quermassintegralMixed_convexComb_split {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - i) (t • K + (1 - t) • L) =
      t * mixedQuermassintegral (n - i) (t • K + (1 - t) • L) K +
        (1 - t) * mixedQuermassintegral (n - i) (t • K + (1 - t) • L) L := by
  rw [← mixedQuermassintegral_self (n - i) (t • K + (1 - t) • L),
    mixedQuermassintegral_add_right (by omega : n - i < n),
    mixedQuermassintegral_smul_right (by omega : n - i < n) ht0,
    mixedQuermassintegral_smul_right (by omega : n - i < n) (sub_nonneg.mpr ht1)]

private lemma sub_one_div_add_one_div {i : ℕ} (hi : 1 ≤ i) :
    ((i - 1 : ℕ) : ℝ) / (i : ℝ) + (1 : ℝ) / (i : ℝ) = 1 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← add_div, div_eq_iff hi_pos.ne']
  have hi1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast (show i - 1 + 1 = i by omega)
  linarith

private lemma quermassintegralMixed_convexComb_rpow_le {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - i) (t • K + (1 - t) • L) ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) *
        (t * quermassintegralMixed (n - i) K ^ ((1 : ℝ) / (i : ℝ)) +
          (1 - t) * quermassintegralMixed (n - i) L ^ ((1 : ℝ) / (i : ℝ))) ≤
      quermassintegralMixed (n - i) (t • K + (1 - t) • L) := by
  let M := t • K + (1 - t) • L
  calc quermassintegralMixed (n - i) M ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) *
        (t * quermassintegralMixed (n - i) K ^ ((1 : ℝ) / (i : ℝ)) +
          (1 - t) * quermassintegralMixed (n - i) L ^ ((1 : ℝ) / (i : ℝ)))
      = t * (quermassintegralMixed (n - i) M ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) *
            quermassintegralMixed (n - i) K ^ ((1 : ℝ) / (i : ℝ))) +
          (1 - t) * (quermassintegralMixed (n - i) M ^ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) *
            quermassintegralMixed (n - i) L ^ ((1 : ℝ) / (i : ℝ))) := by ring
    _ ≤ t * mixedQuermassintegral (n - i) M K + (1 - t) * mixedQuermassintegral (n - i) M L :=
        add_le_add (mul_le_mul_of_nonneg_left (genMinkowski_rpow_le hi2 hin M K) ht0)
          (mul_le_mul_of_nonneg_left (genMinkowski_rpow_le hi2 hin M L) (sub_nonneg.mpr ht1))
    _ = quermassintegralMixed (n - i) M :=
        (quermassintegralMixed_convexComb_split hi2 hin ht0 ht1 K L).symm

/-- **Multiplicative Brunn–Minkowski Inequality (Log-Concavity) for Quermassintegrals**
( (iii)):
for `2 ≤ i ≤ n`, `0 < t < 1`, and all convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)`,
$$W_{n - i}(t K + (1 - t) L) \ge W_{n - i}(K)^t\, W_{n - i}(L)^{1 - t}.$$ -/
theorem quermassintegralMixed_logConcave {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - i) K ^ t * quermassintegralMixed (n - i) L ^ (1 - t) ≤
      quermassintegralMixed (n - i) (t • K + (1 - t) • L) := by
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  let M := t • K + (1 - t) • L
  have hWK := quermassintegralMixed_nonneg (n - i) K
  have hWL := quermassintegralMixed_nonneg (n - i) L
  have hWM := quermassintegralMixed_nonneg (n - i) M
  by_cases hWM0 : quermassintegralMixed (n - i) M = 0
  · obtain ⟨y, hy⟩ := L.nonempty
    have hm := quermassintegralMixed_mono (n - i) (vadd_smul_le_convex_comb t K hy)
    rw [quermassintegralMixed_vadd, quermassintegralMixed_smul (Nat.sub_le n i) ht0.le,
      Nat.sub_sub_self hin, hWM0] at hm
    have hWK0 : quermassintegralMixed (n - i) K = 0 := by nlinarith [pow_pos ht0 i]
    rw [hWM0, hWK0, Real.zero_rpow ht0.ne', zero_mul]
  · have hWM_pos : 0 < quermassintegralMixed (n - i) M := lt_of_le_of_ne hWM (Ne.symm hWM0)
    set α : ℝ := ((i - 1 : ℕ) : ℝ) / (i : ℝ)
    set β : ℝ := (1 : ℝ) / (i : ℝ)
    have hcomb := quermassintegralMixed_convexComb_rpow_le hi2 hin ht0.le ht1.le K L
    conv_rhs at hcomb =>
      rw [← Real.rpow_one (quermassintegralMixed (n - i) M),
        ← sub_one_div_add_one_div (i := i) (by omega), Real.rpow_add hWM_pos]
    have hconc := le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos hWM_pos α)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted ht0.le ht1_pos.le
      (Real.rpow_nonneg hWK β) (Real.rpow_nonneg hWL β) (by ring)
    have hpow := Real.rpow_le_rpow (by positivity) (hamgm.trans hconc) hi_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hWK, ← Real.rpow_mul hWL, ← Real.rpow_mul hWK, ← Real.rpow_mul hWL,
      ← Real.rpow_mul hWM] at hpow
    rwa [show β * t * (i : ℝ) = t by dsimp [β]; field_simp [hi_pos.ne'],
      show β * (1 - t) * (i : ℝ) = 1 - t by dsimp [β]; field_simp [hi_pos.ne'],
      one_div_mul_cancel hi_pos.ne', Real.rpow_one] at hpow

/-- **Equality Characterization in the Multiplicative Brunn–Minkowski Inequality for
Quermassintegrals** ( (iii)):
for `2 ≤ i ≤ n`, `0 < t < 1`, and convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)` with nonempty
interiors,
$$W_{n - i}(t K + (1 - t) L) = W_{n - i}(K)^t\, W_{n - i}(L)^{1 - t}$$
holds if and only if `K` and `L` are translates of each other. -/
theorem quermassintegralMixed_logConcave_eq_iff {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    quermassintegralMixed (n - i) (t • K + (1 - t) • L) =
        quermassintegralMixed (n - i) K ^ t * quermassintegralMixed (n - i) L ^ (1 - t) ↔
      PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
        (L : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro heq
    let M : ConvexBody E := t • K + (1 - t) • L
    obtain ⟨y₀, hy₀⟩ := L.nonempty
    have hM_int : (interior (M : Set E)).Nonempty := by
      have hhom : PaperLib.Convex.IsHomotheticSet (K : Set E)
          (((1 - t) • y₀ +ᵥ (t • K) : ConvexBody E) : Set E) :=
        (isHomotheticSet_coe_iff.mpr ⟨t, (1 - t) • y₀, ht0, rfl⟩).symm
      exact ⟨_, interior_mono (SetLike.coe_subset_coe.mpr (vadd_smul_le_convex_comb t K hy₀))
        (hhom.nonempty_interior hK).some_mem⟩
    have hWK_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hK
    have hWL_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hL
    have hWM_pos := quermassintegralMixed_pos_of_nonempty_interior (n - i) hM_int
    set α : ℝ := ((i - 1 : ℕ) : ℝ) / (i : ℝ)
    set β : ℝ := (1 : ℝ) / (i : ℝ)
    have hWM_prod : quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) M ^ β =
        quermassintegralMixed (n - i) M := by
      rw [← Real.rpow_add hWM_pos, sub_one_div_add_one_div (by omega), Real.rpow_one]
    have hsplit := quermassintegralMixed_convexComb_split hi2 hin ht0.le ht1.le K L
    have hMK_le := genMinkowski_rpow_le hi2 hin M K
    have hML_le := genMinkowski_rpow_le hi2 hin M L
    have hamgm_le := Real.geom_mean_le_arith_mean2_weighted ht0.le ht1_pos.le
      (Real.rpow_nonneg hWK_pos.le β) (Real.rpow_nonneg hWL_pos.le β) (by ring)
    have hWM_β_eq : quermassintegralMixed (n - i) M ^ β =
        (quermassintegralMixed (n - i) K ^ β) ^ t *
          (quermassintegralMixed (n - i) L ^ β) ^ (1 - t) := by
      change quermassintegralMixed (n - i) M = _ at heq
      rw [heq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hWK_pos.le,
        ← Real.rpow_mul hWL_pos.le, ← Real.rpow_mul hWK_pos.le, ← Real.rpow_mul hWL_pos.le,
        mul_comm t β, mul_comm (1 - t) β]
    have hchain_le := mul_le_mul_of_nonneg_left hamgm_le (Real.rpow_pos_of_pos hWM_pos α).le
    have hmid_le := quermassintegralMixed_convexComb_rpow_le hi2 hin ht0.le ht1.le K L
    have htot_eq : quermassintegralMixed (n - i) M ^ α *
          ((quermassintegralMixed (n - i) K ^ β) ^ t *
            (quermassintegralMixed (n - i) L ^ β) ^ (1 - t)) =
        quermassintegralMixed (n - i) M := by rw [← hWM_β_eq, hWM_prod]
    have hamgm_eq := mul_left_cancel₀ (Real.rpow_pos_of_pos hWM_pos α).ne'
      (le_antisymm hchain_le (hmid_le.trans_eq htot_eq.symm))
    have hWK_β_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ht0 ht1_pos
      (Real.rpow_nonneg hWK_pos.le β) (Real.rpow_nonneg hWL_pos.le β) (by ring)).mp hamgm_eq
    have hW_eq : quermassintegralMixed (n - i) K = quermassintegralMixed (n - i) L := by
      have hp := congrArg (fun z : ℝ ↦ z ^ (i : ℝ)) hWK_β_eq
      rwa [← Real.rpow_mul hWK_pos.le, ← Real.rpow_mul hWL_pos.le,
        one_div_mul_cancel hi_pos.ne', Real.rpow_one, Real.rpow_one] at hp
    have hmid_eq : t * (quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) K ^ β) +
          (1 - t) * (quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) L ^ β) =
        t * mixedQuermassintegral (n - i) M K + (1 - t) * mixedQuermassintegral (n - i) M L := by
      have h1 := le_antisymm hmid_le (htot_eq.symm.trans_le hchain_le)
      linarith [hsplit]
    have hMK_mul := mul_le_mul_of_nonneg_left hMK_le ht0.le
    have hML_mul := mul_le_mul_of_nonneg_left hML_le ht1_pos.le
    have hMK_eq : quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) K ^ β =
        mixedQuermassintegral (n - i) M K := mul_left_cancel₀ ht0.ne' (by linarith)
    have hML_eq : quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) L ^ β =
        mixedQuermassintegral (n - i) M L := mul_left_cancel₀ ht1_pos.ne' (by linarith)
    have hpow_eq {Y : ConvexBody E} (hWY_pos : 0 < quermassintegralMixed (n - i) Y)
        (hMY : quermassintegralMixed (n - i) M ^ α * quermassintegralMixed (n - i) Y ^ β =
          mixedQuermassintegral (n - i) M Y) :
        mixedQuermassintegral (n - i) M Y ^ i =
          quermassintegralMixed (n - i) M ^ (i - 1) * quermassintegralMixed (n - i) Y := by
      have hp := congrArg (fun z : ℝ ↦ z ^ i) hMY.symm
      rwa [mul_pow, ← Real.rpow_natCast (quermassintegralMixed (n - i) M ^ α),
        ← Real.rpow_natCast (quermassintegralMixed (n - i) Y ^ β), ← Real.rpow_mul hWM_pos.le,
        ← Real.rpow_mul hWY_pos.le, div_mul_cancel₀ _ hi_pos.ne', one_div_mul_cancel hi_pos.ne',
        Real.rpow_natCast, Real.rpow_one] at hp
    exact isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq (by omega) hin hL
      (((quermassintegralMixed_genMinkowski_eq_iff hi2 hin hM_int hK).mp
          (hpow_eq hWK_pos hMK_eq)).symm.trans
        ((quermassintegralMixed_genMinkowski_eq_iff hi2 hin hM_int hL).mp
          (hpow_eq hWL_pos hML_eq))) hW_eq
  · intro htr
    obtain ⟨x, rfl⟩ := isTranslateSet_coe_iff.mp htr
    rw [convex_comb_vadd_eq ht0.le ht1.le x L, quermassintegralMixed_vadd,
      quermassintegralMixed_vadd, ← Real.rpow_add_of_nonneg (quermassintegralMixed_nonneg _ L)
        ht0.le ht1_pos.le, add_sub_cancel, Real.rpow_one]

private lemma intrinsicVolume_rpow_mul_rpow {n i : ℕ} (hin : i ≤ n) {t : ℝ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i K ^ t * intrinsicVolume i L ^ (1 - t) =
      ((Nat.choose n i : ℝ) / unitBallVol (n - i)) *
        (quermassintegralMixed (n - i) K ^ t * quermassintegralMixed (n - i) L ^ (1 - t)) := by
  set c : ℝ := (Nat.choose n i : ℝ) / unitBallVol (n - i)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.choose_pos hin)) (unitBallVol_pos _)
  rw [intrinsicVolume_def, intrinsicVolume_def,
    Real.mul_rpow hc_pos.le (quermassintegralMixed_nonneg _ K),
    Real.mul_rpow hc_pos.le (quermassintegralMixed_nonneg _ L)]
  have hc_rpow : c ^ t * c ^ (1 - t) = c := by
    rw [← Real.rpow_add hc_pos, add_sub_cancel, Real.rpow_one]
  calc (c ^ t * quermassintegralMixed (n - i) K ^ t) *
        (c ^ (1 - t) * quermassintegralMixed (n - i) L ^ (1 - t))
      = c * (quermassintegralMixed (n - i) K ^ t * quermassintegralMixed (n - i) L ^ (1 - t)) := by
        conv_rhs => rw [← hc_rpow]
        ring

/-- **Multiplicative Brunn–Minkowski Inequality (Log-Concavity) for Intrinsic Volumes**
( (iii)):
for `2 ≤ i ≤ n`, `0 < t < 1`, and all convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)`,
$$V_i(t K + (1 - t) L) \ge V_i(K)^t\, V_i(L)^{1 - t}.$$ -/
theorem intrinsicVolume_logConcave {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i K ^ t * intrinsicVolume i L ^ (1 - t) ≤
      intrinsicVolume i (t • K + (1 - t) • L) := by
  have hc_pos : 0 < (Nat.choose n i : ℝ) / unitBallVol (n - i) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hin)) (unitBallVol_pos _)
  rw [intrinsicVolume_rpow_mul_rpow hin K L, intrinsicVolume_def]
  exact mul_le_mul_of_nonneg_left (quermassintegralMixed_logConcave hi2 hin ht0 ht1 K L) hc_pos.le

/-- **Equality Characterization in the Multiplicative Brunn–Minkowski Inequality for Intrinsic
Volumes** ( (iii)):
for `2 ≤ i ≤ n`, `0 < t < 1`, and convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)` with nonempty
interiors,
$$V_i(t K + (1 - t) L) = V_i(K)^t\, V_i(L)^{1 - t}$$
holds if and only if `K` and `L` are translates of each other. -/
theorem intrinsicVolume_logConcave_eq_iff {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    intrinsicVolume i (t • K + (1 - t) • L) =
        intrinsicVolume i K ^ t * intrinsicVolume i L ^ (1 - t) ↔
      PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
        (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hc_pos : 0 < (Nat.choose n i : ℝ) / unitBallVol (n - i) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hin)) (unitBallVol_pos _)
  rw [intrinsicVolume_rpow_mul_rpow hin K L, intrinsicVolume_def, mul_right_inj' hc_pos.ne']
  exact quermassintegralMixed_logConcave_eq_iff hi2 hin ht0 ht1 hK hL

end QuermassintegralLogConcave

/-! ### Section 6: Concrete `[Nontrivial]` witnesses in `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Concrete 3-dimensional witness for equality in `quermassintegralMixed_genMinkowski` on
non-translate positively homothetic bodies `closedUnitBall (EuclideanSpace ℝ (Fin 3))` and
`(2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3))`. -/
theorem quermassintegralMixed_genMinkowski_eq_fin_three :
    ¬ PaperLib.Convex.IsTranslateSet
        (closedUnitBall (EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)))
        (((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3)) :
          ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set _) ∧
      mixedQuermassintegral 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3)))
          ((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^ 3 =
        quermassintegralMixed 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^ 2 *
          quermassintegralMixed 0 ((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3))) := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 3))
  let L : ConvexBody (EuclideanSpace ℝ (Fin 3)) := (2 : ℝ) • B
  refine ⟨fun htr ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := isTranslateSet_coe_iff.mp htr
    have hW := congrArg (quermassintegralMixed 0) hx
    rw [quermassintegralMixed_vadd, quermassintegralMixed_smul (Nat.zero_le 3) (by norm_num),
      Nat.sub_zero, quermassintegralMixed_unitBall] at hW
    linarith [unitBallVol_pos 3]
  · have hhom : PaperLib.Convex.IsHomotheticSet (B : Set (EuclideanSpace ℝ (Fin 3)))
        (L : Set (EuclideanSpace ℝ (Fin 3))) := by
      dsimp only [L]; rw [coe_smul]
      exact PaperLib.Convex.isHomotheticSet_smul_of_pos _ (by norm_num)
    exact (quermassintegralMixed_genMinkowski_eq_iff (n := 3) (i := 3) (by omega) le_rfl
      interior_closedUnitBall_nonempty
      (hhom.nonempty_interior interior_closedUnitBall_nonempty)).mpr hhom

/-- Concrete 3-dimensional witness for **strict** inequality in
`quermassintegralMixed_genMinkowski` (`i = 3`, `n = 3`) between the Euclidean unit ball
`closedUnitBall (EuclideanSpace ℝ (Fin 3))` and the Minkowski sum
`closedUnitBall (EuclideanSpace ℝ (Fin 3)) + orthDisk (single 0 1)`. -/
theorem quermassintegralMixed_genMinkowski_strict_fin_three :
    quermassintegralMixed 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^ 2 *
        quermassintegralMixed 0
          (closedUnitBall (EuclideanSpace ℝ (Fin 3)) +
            orthDisk (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) <
      mixedQuermassintegral 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 3)) +
          orthDisk (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ^ 3 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B : ConvexBody E3 := closedUnitBall E3
  let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let L : ConvexBody E3 := B + orthDisk e₀
  refine lt_of_le_of_ne
    (quermassintegralMixed_genMinkowski (n := 3) (i := 3) (by omega) le_rfl B L)
    fun heq ↦ ?_
  have hsubL : B ≤ L := fun z hz ↦
    Set.mem_add.mpr ⟨z, hz, 0, zero_mem_orthDisk e₀, add_zero z⟩
  have hL_int : (interior (L : Set E3)).Nonempty :=
    ⟨_, interior_mono (SetLike.coe_subset_coe.mpr hsubL)
      (interior_closedUnitBall_nonempty (E := E3)).some_mem⟩
  have hhom : PaperLib.Convex.IsHomotheticSet (B : Set E3) (L : Set E3) :=
    (quermassintegralMixed_genMinkowski_eq_iff (n := 3) (i := 3) (by omega) le_rfl
      interior_closedUnitBall_nonempty hL_int).mp heq.symm
  have hsymB : B.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun x hx ↦ by
    change -x ∈ (B : Set E3); change x ∈ (B : Set E3) at hx
    rw [coe_closedUnitBall, mem_closedBall_zero_iff] at hx ⊢; rwa [norm_neg]
  have hsymL : L.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun x hx ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_add.mpr ⟨-y, hsymB.neg_mem hy, -z, mem_orthDisk.mpr
      ⟨by rw [norm_neg]; exact (mem_orthDisk.mp hz).1,
        by rw [inner_neg_right, (mem_orthDisk.mp hz).2, neg_zero]⟩, (neg_add y z).symm⟩
  obtain ⟨a, ha_pos, ha_eq⟩ := hsymB.exists_pos_smul_eq_of_isHomotheticSet hsymL hhom
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hdisk_e₀ : (orthDisk e₀).innerSupportFun e₀ = 0 :=
    le_antisymm (innerSupportFun_le_iff.mpr fun z hz ↦ by
      rw [real_inner_comm, (mem_orthDisk.mp hz).2])
      (by simpa using (orthDisk e₀).inner_le_innerSupportFun e₀ (zero_mem_orthDisk e₀))
  have he₁_mem : e₁ ∈ orthDisk e₀ :=
    mem_orthDisk.mpr ⟨he₁_norm.le, by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, e₁]⟩
  have hdisk_e₁ : 1 ≤ (orthDisk e₀).innerSupportFun e₁ := by
    have h := (orthDisk e₀).inner_le_innerSupportFun e₁ he₁_mem
    rwa [real_inner_self_eq_norm_sq, he₁_norm, one_pow] at h
  have hv0 := congrArg (fun X : ConvexBody E3 ↦ X.innerSupportFun e₀) ha_eq
  rw [innerSupportFun_closedUnitBall, he₀_norm, innerSupportFun_smul ha_pos.le,
    innerSupportFun_add, innerSupportFun_closedUnitBall, he₀_norm, hdisk_e₀,
    add_zero, mul_one] at hv0
  have hv1 := congrArg (fun X : ConvexBody E3 ↦ X.innerSupportFun e₁) ha_eq
  rw [innerSupportFun_closedUnitBall, he₁_norm, innerSupportFun_smul ha_pos.le,
    innerSupportFun_add, innerSupportFun_closedUnitBall, he₁_norm, ← hv0, one_mul] at hv1
  linarith

/-- Concrete 3-dimensional witness for equality in `quermassintegralMixed_logConcave` on distinct
translates `closedUnitBall (EuclideanSpace ℝ (Fin 3))` and
`single 0 1 +ᵥ closedUnitBall (EuclideanSpace ℝ (Fin 3))` at `t = 1 / 2`. -/
theorem quermassintegralMixed_logConcave_eq_fin_three :
    closedUnitBall (EuclideanSpace ℝ (Fin 3)) ≠
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +ᵥ
          closedUnitBall (EuclideanSpace ℝ (Fin 3)) ∧
      quermassintegralMixed 0
          ((1 / 2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3)) +
            (1 - (1 / 2 : ℝ)) •
              (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +ᵥ
                closedUnitBall (EuclideanSpace ℝ (Fin 3)))) =
        quermassintegralMixed 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^ (1 / 2 : ℝ) *
          quermassintegralMixed 0
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +ᵥ
              closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^
            (1 - (1 / 2 : ℝ)) := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 3))
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let L : ConvexBody (EuclideanSpace ℝ (Fin 3)) := e₀ +ᵥ B
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hs := congrArg
      (fun X : ConvexBody (EuclideanSpace ℝ (Fin 3)) ↦ X.innerSupportFun e₀) heq
    rw [innerSupportFun_vadd, innerSupportFun_closedUnitBall,
      real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one] at hs
    linarith
  · have htr : PaperLib.Convex.IsTranslateSet (B : Set (EuclideanSpace ℝ (Fin 3)))
        (L : Set (EuclideanSpace ℝ (Fin 3))) :=
      isTranslateSet_coe_iff.mpr ⟨-e₀, by simp [L]⟩
    exact (quermassintegralMixed_logConcave_eq_iff (n := 3) (i := 3) (by omega) le_rfl
      (by norm_num) (by norm_num) interior_closedUnitBall_nonempty
      (htr.isHomotheticSet.nonempty_interior interior_closedUnitBall_nonempty)).mpr htr

/-- Concrete 3-dimensional witness for **strict** inequality in
`quermassintegralMixed_logConcave` (`i = 3`, `n = 3`, `t = 1 / 2`) between
`closedUnitBall (EuclideanSpace ℝ (Fin 3))` and its nontrivial dilate
`(2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3))`. -/
theorem quermassintegralMixed_logConcave_strict_fin_three :
    quermassintegralMixed 0 (closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^ (1 / 2 : ℝ) *
        quermassintegralMixed 0 ((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3))) ^
          (1 - (1 / 2 : ℝ)) <
      quermassintegralMixed 0
        ((1 / 2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3)) +
          (1 - (1 / 2 : ℝ)) • ((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 3)))) := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 3))
  let L : ConvexBody (EuclideanSpace ℝ (Fin 3)) := (2 : ℝ) • B
  have hle := quermassintegralMixed_logConcave (n := 3) (i := 3) (by omega) le_rfl
    (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) B L
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hhom : PaperLib.Convex.IsHomotheticSet (B : Set (EuclideanSpace ℝ (Fin 3)))
      (L : Set (EuclideanSpace ℝ (Fin 3))) := by
    dsimp only [L]; rw [coe_smul]
    exact PaperLib.Convex.isHomotheticSet_smul_of_pos _ (by norm_num)
  exact quermassintegralMixed_genMinkowski_eq_fin_three.1
    ((quermassintegralMixed_logConcave_eq_iff (n := 3) (i := 3) (by omega) le_rfl
      (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) interior_closedUnitBall_nonempty
      (hhom.nonempty_interior interior_closedUnitBall_nonempty)).mp heq.symm)

end Witnesses

end ConvexBody
