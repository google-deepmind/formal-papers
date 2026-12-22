module

public import PaperLib.Dynamics.LinearDynamics.Expansivity.UniformPositive
public import Mathlib.Data.List.TFAE

/-!
# Linear Dynamics: Permanence Properties of Linear Expansivity

This module establishes permanence properties of expansivity, average expansivity, uniform
expansivity, and their forward positive counterparts for continuous linear automorphisms and
endomorphisms on topological modules and polynormable (locally convex) spaces:

1. **Inversion symmetry** (`T ↔ T.symm`) for `IsExpansiveCLM`, `IsAverageExpansiveCLM`, and
   `IsUniformlyExpansiveCLM` (and seminorm-family variants).
2. **Unimodular scalar multiplication** (`smulUnitCLE lam hlam T` and `lam • S` with `‖lam‖ = 1`)
   with direct equivalences and three-way `List.TFAE` characterizations for all six properties.
3. **Nonzero integer and positive natural powers** (`T ^ k` for `k ≠ 0 : ℤ` and `S ^ k` for
   `0 < k : ℕ`) with direct equivalences and three-way `List.TFAE` characterizations for all six
   properties.
4. **Invariant submodule restriction** (`invariantSubmoduleCLE`, `invariantSubmoduleCLEOfImageEq`,
   and `ContinuousLinearMap.restrict`) for all six properties (requiring `PolynormableSpace 𝕜 X`
   over an `RCLike` field for the two uniform notions).
5. **Topological linear conjugacy** (`φ (T x) = S (φ x)`) for all six properties.

## Main declarations

- **Inversion symmetry**: `Dynamics.isExpansiveWithSeminorms_symm_iff`,
  `Dynamics.IsExpansiveCLM.symm`, `Dynamics.isExpansiveCLM_symm_iff`,
  `Dynamics.IsAverageExpansiveCLM.symm`, `Dynamics.isUniformlyExpansiveWithSeminorms_symm_iff`,
  `Dynamics.IsUniformlyExpansiveCLM.symm`, `Dynamics.isUniformlyExpansiveCLM_symm_iff`.
- **Unimodular scaling**: `Dynamics.smulUnitCLE`, `Dynamics.smulUnitCLE_def`, and `_iff` / `_tfae`
  equivalences for all six notions (`IsExpansiveCLM`, `IsAverageExpansiveCLM`,
  `IsUniformlyExpansiveCLM`, `IsPositivelyExpansiveCLM`, `IsAveragePositivelyExpansiveCLM`,
  `IsUniformlyPositivelyExpansiveCLM`).
- **Nonzero integer & positive natural powers**: `is*ExpansiveCLM_zpow_iff` / `_tfae` (two-sided)
  and `is*PositivelyExpansiveCLM_pow_iff` / `_tfae` (forward) for all six notions.
- **Invariant submodules**: `Dynamics.invariantSubmoduleCLE`,
  `Dynamics.invariantSubmoduleCLEOfImageEq`, `Dynamics.image_coe_eq_iff_mem_and_symm_mem`,
  `WithSeminorms.isUniformlyExpansiveCLM_invariantSubmoduleCLE`, and restriction theorems for all
  six notions.
- **Topological linear conjugacy**: `is*ExpansiveCLM_iff_of_conjugate` for all six notions.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics

section Helpers

private lemma tfae_of_forall_iff {α : Type*} {P : Prop} {Q : α → Prop} {R : (a : α) → Q a → Prop}
    (a₀ : α) (ha₀ : Q a₀) (h : ∀ a (ha : Q a), R a ha ↔ P) :
    List.TFAE [P, ∀ a (ha : Q a), R a ha, ∃ (a : α) (ha : Q a), R a ha] := by
  tfae_have 1 → 2 := fun hP a ha ↦ (h a ha).mpr hP
  tfae_have 2 → 3 := fun h2 ↦ ⟨a₀, ha₀, h2 a₀ ha₀⟩
  tfae_have 3 → 1 := fun ⟨a, ha, hR⟩ ↦ (h a ha).mp hR
  tfae_finish

private lemma tfae_of_imp_iff {α : Type*} {P : Prop} {Q R : α → Prop}
    (a₀ : α) (ha₀ : Q a₀) (h : ∀ a, Q a → (R a ↔ P)) :
    List.TFAE [P, ∀ a, Q a → R a, ∃ a, Q a ∧ R a] := by
  simpa only [exists_prop] using tfae_of_forall_iff (R := fun a _ ↦ R a) a₀ ha₀ h

private lemma not_bddAbove_of_le_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ} {φ : α → β} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ n, f n ≤ C * g (φ n)) (hunb : ¬ BddAbove (Set.range f)) :
    ¬ BddAbove (Set.range g) := fun ⟨M, hM⟩ ↦ hunb ⟨C * max M 0, by
  rintro _ ⟨n, rfl⟩
  exact le_trans (hle n)
    (mul_le_mul_of_nonneg_left (le_trans (hM ⟨φ n, rfl⟩) (le_max_left _ _)) hC)⟩

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X ≃L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X →L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma exists_seminorm_of_pullback {𝕜 X Y γ : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (g : Y →L[𝕜] X) {fX : γ → X} {fY : γ → Y} (hfg : ∀ k, g (fY k) = fX k)
    (P : (γ → ℝ) → Prop) (h : ∃ q : Seminorm 𝕜 X, Continuous q ∧ P fun k ↦ q (fX k)) :
    ∃ q : Seminorm 𝕜 Y, Continuous q ∧ P fun k ↦ q (fY k) := by
  obtain ⟨q, hq, hP⟩ := h
  refine ⟨q.comp g.toLinearMap, hq.comp g.continuous, ?_⟩
  have heq : ∀ k, (q.comp g.toLinearMap) (fY k) = q (fX k) := fun k ↦ by
    change q (g (fY k)) = q (fX k); rw [hfg]
  simpa only [heq] using hP

private lemma inter_pow_apply {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {g : X → Y} {U : X ≃L[𝕜] X} {V : Y ≃L[𝕜] Y} (h : ∀ x, g (U x) = V (g x)) (n : ℕ) (x : X) :
    g ((U ^ n) x) = (V ^ n) (g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, cle_mul_apply, ih, h, ← cle_mul_apply, ← pow_succ]

private lemma inter_zpow_apply {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {g : X → Y} {U : X ≃L[𝕜] X} {V : Y ≃L[𝕜] Y} (h : ∀ x, g (U x) = V (g x))
    (hinv : ∀ x, g (U.symm x) = V.symm (g x)) (k : ℤ) (x : X) :
    g ((U ^ k) x) = (V ^ k) (g x) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using inter_pow_apply h n x
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact inter_pow_apply hinv (n + 1) x

private lemma inter_clm_pow_apply {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {g : X → Y} {U : X →L[𝕜] X} {V : Y →L[𝕜] Y} (h : ∀ x, g (U x) = V (g x)) (n : ℕ) (x : X) :
    g ((U ^ n) x) = (V ^ n) (g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, clm_mul_apply, ih, h, ← clm_mul_apply, ← pow_succ]
end Helpers

section InversionSymmetry
variable {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma range_seminorm_symm_zpow (q : Seminorm 𝕜 X) (T : X ≃L[𝕜] X) (x : X) :
    (Set.range fun n : ℤ ↦ q ((T.symm ^ n) x)) = Set.range fun n : ℤ ↦ q ((T ^ n) x) := by
  ext r; simp only [Set.mem_range]
  have hsymm : ∀ n : ℤ, T.symm ^ n = T ^ (-n) := fun n ↦ by
    change T⁻¹ ^ n = T ^ (-n); rw [inv_zpow, zpow_neg]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, hsymm n ▸ hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨-n, by rw [hsymm, neg_neg]; exact hn⟩⟩

/-- Two-sided expansivity with respect to `p` is invariant under inversion. -/
theorem isExpansiveWithSeminorms_symm_iff {p : SeminormFamily 𝕜 X ι} (T : X ≃L[𝕜] X) :
    IsExpansiveWithSeminorms p T ↔ IsExpansiveWithSeminorms p T.symm := by
  simp only [isExpansiveWithSeminorms_iff, range_seminorm_symm_zpow]

/-- If `T` is expansive with respect to `p`, then so is `T.symm`. -/
theorem IsExpansiveWithSeminorms.symm {p : SeminormFamily 𝕜 X ι} {T : X ≃L[𝕜] X}
    (h : IsExpansiveWithSeminorms p T) : IsExpansiveWithSeminorms p T.symm :=
  (isExpansiveWithSeminorms_symm_iff T).mp h

/-- Intrinsic two-sided expansivity is invariant under inversion. -/
theorem isExpansiveCLM_symm_iff (T : X ≃L[𝕜] X) : IsExpansiveCLM T ↔ IsExpansiveCLM T.symm := by
  simp only [isExpansiveCLM_iff, range_seminorm_symm_zpow]

/-- If `T` is intrinsically expansive, then so is `T.symm`. -/
theorem IsExpansiveCLM.symm {T : X ≃L[𝕜] X} (h : IsExpansiveCLM T) : IsExpansiveCLM T.symm :=
  (isExpansiveCLM_symm_iff T).mp h

/-- If `T` is average expansive with respect to `p`, then so is `T.symm`. -/
theorem IsAverageExpansiveWithSeminorms.symm {p : SeminormFamily 𝕜 X ι} {T : X ≃L[𝕜] X}
    (h : IsAverageExpansiveWithSeminorms p T) : IsAverageExpansiveWithSeminorms p T.symm :=
  (isAverageExpansiveWithSeminorms_symm_iff T).mp h

/-- If `T` is intrinsically average expansive, then so is `T.symm`. -/
theorem IsAverageExpansiveCLM.symm {T : X ≃L[𝕜] X} (h : IsAverageExpansiveCLM T) :
    IsAverageExpansiveCLM T.symm := (isAverageExpansiveCLM_symm_iff T).mp h

/-- If `T` is uniformly expansive with respect to `p`, then so is `T.symm`. -/
theorem IsUniformlyExpansiveWithSeminorms.symm {p : SeminormFamily 𝕜 X ι} {T : X ≃L[𝕜] X}
    (h : IsUniformlyExpansiveWithSeminorms p T) : IsUniformlyExpansiveWithSeminorms p T.symm := by
  intro α; obtain ⟨β, Spos, Sneg, hcov, hpos, hneg⟩ := h α
  exact ⟨β, Sneg, Spos, by rw [hcov, Set.union_comm], hneg,
    by simpa only [ContinuousLinearEquiv.symm_symm] using hpos⟩

/-- Uniform expansivity with respect to `p` is invariant under inversion. -/
theorem isUniformlyExpansiveWithSeminorms_symm_iff {p : SeminormFamily 𝕜 X ι} (T : X ≃L[𝕜] X) :
    IsUniformlyExpansiveWithSeminorms p T ↔ IsUniformlyExpansiveWithSeminorms p T.symm :=
  ⟨IsUniformlyExpansiveWithSeminorms.symm, fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm] using h.symm⟩

/-- If `T` is intrinsically uniformly expansive, then so is `T.symm`. -/
theorem IsUniformlyExpansiveCLM.symm {T : X ≃L[𝕜] X} (h : IsUniformlyExpansiveCLM T) :
    IsUniformlyExpansiveCLM T.symm := by
  intro q hq; obtain ⟨r, hr, Spos, Sneg, hcov, hpos, hneg⟩ := h q hq
  exact ⟨r, hr, Sneg, Spos, by rw [hcov, Set.union_comm], hneg,
    by simpa only [ContinuousLinearEquiv.symm_symm] using hpos⟩

/-- Intrinsic uniform expansivity is invariant under inversion. -/
theorem isUniformlyExpansiveCLM_symm_iff (T : X ≃L[𝕜] X) :
    IsUniformlyExpansiveCLM T ↔ IsUniformlyExpansiveCLM T.symm :=
  ⟨IsUniformlyExpansiveCLM.symm, fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm] using h.symm⟩
end InversionSymmetry

section UnimodularScaling

section Defs
variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousConstSMul 𝕜 X]

private lemma ne_zero_of_norm_eq_one {lam : 𝕜} (hlam : ‖lam‖ = 1) : lam ≠ 0 := fun h0 ↦ by
  rw [h0, norm_zero] at hlam; exact zero_ne_one hlam

/-- Multiply `T : X ≃L[𝕜] X` by a unimodular scalar `lam : 𝕜` with `‖lam‖ = 1`. -/
def smulUnitCLE (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) : X ≃L[𝕜] X where
  toFun x := lam • T x
  invFun x := T.symm (lam⁻¹ • x)
  left_inv x := by simp [inv_smul_smul₀ (ne_zero_of_norm_eq_one hlam)]
  right_inv x := by simp [smul_inv_smul₀ (ne_zero_of_norm_eq_one hlam)]
  map_add' x y := by simp [smul_add]
  map_smul' a x := by simp [smul_comm a lam]
  continuous_toFun := T.continuous.const_smul lam
  continuous_invFun := T.symm.continuous.comp (continuous_const_smul lam⁻¹)

/-- Definitional coercion of `Dynamics.smulUnitCLE` to a continuous linear map. -/
lemma smulUnitCLE_def (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) :
    ((smulUnitCLE lam hlam T : X ≃L[𝕜] X) : X →L[𝕜] X) = lam • (T : X →L[𝕜] X) := by ext x; rfl

@[simp, grind =] lemma smulUnitCLE_apply (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) (x : X) :
    smulUnitCLE lam hlam T x = lam • T x := rfl

@[simp, grind =] lemma smulUnitCLE_symm_apply (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X)
    (x : X) : (smulUnitCLE lam hlam T).symm x = T.symm (lam⁻¹ • x) := rfl

@[simp] lemma smulUnitCLE_one (T : X ≃L[𝕜] X) : smulUnitCLE (1 : 𝕜) norm_one T = T := by ext x; simp

omit [ContinuousConstSMul 𝕜 X] in
private lemma smul_cle_pow_apply {U V : X ≃L[𝕜] X} {c : 𝕜} (h : ∀ x, U x = c • V x) (n : ℕ)
    (x : X) : (U ^ n) x = c ^ n • (V ^ n) x := by
  induction n generalizing x with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    rw [pow_succ, cle_mul_apply, ih, h, map_smul, smul_smul, ← pow_succ, ← cle_mul_apply,
      ← pow_succ]

lemma smulUnitCLE_pow_apply (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    ((smulUnitCLE lam hlam T) ^ n) x = lam ^ n • (T ^ n) x :=
  smul_cle_pow_apply (fun _ ↦ rfl) n x

lemma smulUnitCLE_symm_pow_apply (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    ((smulUnitCLE lam hlam T).symm ^ n) x = (lam⁻¹) ^ n • (T.symm ^ n) x :=
  smul_cle_pow_apply (fun y ↦ map_smul T.symm lam⁻¹ y) n x

lemma smulUnitCLE_zpow_apply (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) (k : ℤ) (x : X) :
    ((smulUnitCLE lam hlam T) ^ k) x = lam ^ k • (T ^ k) x := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using smulUnitCLE_pow_apply _ hlam T n x
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← inv_pow]
    exact smulUnitCLE_symm_pow_apply lam hlam T (n + 1) x
end Defs

section Properties
variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousConstSMul 𝕜 X]

private lemma seminorm_smulUnitCLE_zpow (q : Seminorm 𝕜 X) (lam : 𝕜) (hlam : ‖lam‖ = 1)
    (T : X ≃L[𝕜] X) (k : ℤ) (x : X) : q (((smulUnitCLE lam hlam T) ^ k) x) = q ((T ^ k) x) := by
  rw [smulUnitCLE_zpow_apply, map_smul_eq_mul, norm_zpow, hlam, one_zpow, one_mul]

private lemma seminorm_smul_clm_pow (q : Seminorm 𝕜 X) (lam : 𝕜) (hlam : ‖lam‖ = 1)
    (S : X →L[𝕜] X) (n : ℕ) (x : X) : q (((lam • S) ^ n) x) = q ((S ^ n) x) := by
  have hpow : ((lam • S) ^ n) x = lam ^ n • (S ^ n) x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, clm_mul_apply, ih, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul,
        ← pow_succ, ← clm_mul_apply, ← pow_succ]
  rw [hpow, map_smul_eq_mul, norm_pow, hlam, one_pow, one_mul]

/-- Unimodular scalar invariance of intrinsic expansivity. -/
theorem isExpansiveCLM_smulUnitCLE_iff (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) :
    IsExpansiveCLM (smulUnitCLE lam hlam T) ↔ IsExpansiveCLM T := by
  simp only [isExpansiveCLM_iff, seminorm_smulUnitCLE_zpow]

/-- Three-way equivalence for unimodular scaling and intrinsic expansivity. -/
theorem isExpansiveCLM_smulUnitCLE_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsExpansiveCLM T, ∀ (lam : 𝕜) (h : ‖lam‖ = 1), IsExpansiveCLM (smulUnitCLE lam h T),
      ∃ (lam : 𝕜) (h : ‖lam‖ = 1), IsExpansiveCLM (smulUnitCLE lam h T)] :=
  tfae_of_forall_iff (1 : 𝕜) norm_one fun lam hlam ↦ isExpansiveCLM_smulUnitCLE_iff lam hlam T

/-- Unimodular scalar invariance of intrinsic average expansivity. -/
theorem isAverageExpansiveCLM_smulUnitCLE_iff (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) :
    IsAverageExpansiveCLM (smulUnitCLE lam hlam T) ↔ IsAverageExpansiveCLM T := by
  simp only [isAverageExpansiveCLM_iff, seminorm_smulUnitCLE_zpow]

/-- Three-way equivalence for unimodular scaling and intrinsic average expansivity. -/
theorem isAverageExpansiveCLM_smulUnitCLE_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsAverageExpansiveCLM T,
      ∀ (lam : 𝕜) (h : ‖lam‖ = 1), IsAverageExpansiveCLM (smulUnitCLE lam h T),
      ∃ (lam : 𝕜) (h : ‖lam‖ = 1), IsAverageExpansiveCLM (smulUnitCLE lam h T)] :=
  tfae_of_forall_iff (1 : 𝕜) norm_one fun lam h ↦ isAverageExpansiveCLM_smulUnitCLE_iff lam h T

/-- Unimodular scalar invariance of intrinsic uniform expansivity. -/
theorem isUniformlyExpansiveCLM_smulUnitCLE_iff (lam : 𝕜) (hlam : ‖lam‖ = 1) (T : X ≃L[𝕜] X) :
    IsUniformlyExpansiveCLM (smulUnitCLE lam hlam T) ↔ IsUniformlyExpansiveCLM T := by
  have hp : ∀ (q : Seminorm 𝕜 X) (n : ℕ) (x : X),
      q (((smulUnitCLE lam hlam T) ^ n) x) = q ((T ^ n) x) :=
    fun q n x ↦ by simpa only [zpow_natCast] using seminorm_smulUnitCLE_zpow q lam hlam T n x
  have hsp : ∀ (q : Seminorm 𝕜 X) (n : ℕ) (x : X),
      q (((smulUnitCLE lam hlam T).symm ^ n) x) = q ((T.symm ^ n) x) := fun q n x ↦ by
    rw [smulUnitCLE_symm_pow_apply, map_smul_eq_mul, norm_pow, norm_inv, hlam, inv_one, one_pow,
      one_mul]
  simp only [isUniformlyExpansiveCLM_iff, hp, hsp]

/-- Three-way equivalence for unimodular scaling and intrinsic uniform expansivity. -/
theorem isUniformlyExpansiveCLM_smulUnitCLE_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsUniformlyExpansiveCLM T,
      ∀ (lam : 𝕜) (h : ‖lam‖ = 1), IsUniformlyExpansiveCLM (smulUnitCLE lam h T),
      ∃ (lam : 𝕜) (h : ‖lam‖ = 1), IsUniformlyExpansiveCLM (smulUnitCLE lam h T)] :=
  tfae_of_forall_iff (1 : 𝕜) norm_one fun lam h ↦ isUniformlyExpansiveCLM_smulUnitCLE_iff lam h T

/-- Unimodular scalar invariance of intrinsic positive expansivity. -/
theorem isPositivelyExpansiveCLM_smul_iff {lam : 𝕜} (hlam : ‖lam‖ = 1) (S : X →L[𝕜] X) :
    IsPositivelyExpansiveCLM (lam • S) ↔ IsPositivelyExpansiveCLM S := by
  simp only [isPositivelyExpansiveCLM_iff, seminorm_smul_clm_pow _ lam hlam]

/-- Three-way equivalence for unimodular scaling and intrinsic positive expansivity. -/
theorem isPositivelyExpansiveCLM_smul_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsPositivelyExpansiveCLM S,
      ∀ lam : 𝕜, ‖lam‖ = 1 → IsPositivelyExpansiveCLM (lam • S),
      ∃ lam : 𝕜, ‖lam‖ = 1 ∧ IsPositivelyExpansiveCLM (lam • S)] :=
  tfae_of_imp_iff (1 : 𝕜) norm_one fun _ hlam ↦ isPositivelyExpansiveCLM_smul_iff hlam S

/-- Unimodular scalar invariance of intrinsic average positive expansivity. -/
theorem isAveragePositivelyExpansiveCLM_smul_iff {lam : 𝕜} (hlam : ‖lam‖ = 1) (S : X →L[𝕜] X) :
    IsAveragePositivelyExpansiveCLM (lam • S) ↔ IsAveragePositivelyExpansiveCLM S := by
  simp only [isAveragePositivelyExpansiveCLM_iff, seminorm_smul_clm_pow _ lam hlam]

/-- Three-way equivalence for unimodular scaling and intrinsic average positive expansivity. -/
theorem isAveragePositivelyExpansiveCLM_smul_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsAveragePositivelyExpansiveCLM S,
      ∀ lam : 𝕜, ‖lam‖ = 1 → IsAveragePositivelyExpansiveCLM (lam • S),
      ∃ lam : 𝕜, ‖lam‖ = 1 ∧ IsAveragePositivelyExpansiveCLM (lam • S)] :=
  tfae_of_imp_iff (1 : 𝕜) norm_one fun _ hlam ↦ isAveragePositivelyExpansiveCLM_smul_iff hlam S

/-- Unimodular scalar invariance of intrinsic uniform positive expansivity. -/
theorem isUniformlyPositivelyExpansiveCLM_smul_iff {lam : 𝕜} (hlam : ‖lam‖ = 1) (S : X →L[𝕜] X) :
    IsUniformlyPositivelyExpansiveCLM (lam • S) ↔ IsUniformlyPositivelyExpansiveCLM S := by
  simp only [isUniformlyPositivelyExpansiveCLM_iff, seminorm_smul_clm_pow _ lam hlam]

/-- Three-way equivalence for unimodular scaling and intrinsic uniform positive expansivity. -/
theorem isUniformlyPositivelyExpansiveCLM_smul_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsUniformlyPositivelyExpansiveCLM S,
      ∀ lam : 𝕜, ‖lam‖ = 1 → IsUniformlyPositivelyExpansiveCLM (lam • S),
      ∃ lam : 𝕜, ‖lam‖ = 1 ∧ IsUniformlyPositivelyExpansiveCLM (lam • S)] :=
  tfae_of_imp_iff (1 : 𝕜) norm_one fun _ hlam ↦ isUniformlyPositivelyExpansiveCLM_smul_iff hlam S
end Properties
end UnimodularScaling

section NonzeroPowers
variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma continuous_finset_sup_seminorm {ι : Type*} (p : ι → Seminorm 𝕜 X)
    (hp : ∀ i, Continuous (p i)) (s : Finset ι) : Continuous ⇑(s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]; exact continuous_zero
  | insert a t _ ih => rw [Finset.sup_insert]; exact (hp a).max ih

private lemma zpow_iff_of_pow_and_symm {P : (X ≃L[𝕜] X) → Prop} (T : X ≃L[𝕜] X) {k : ℤ}
    (hk : k ≠ 0) (hpow : ∀ m : ℕ, 0 < m → (P (T ^ m) ↔ P T))
    (hsymm : ∀ U : X ≃L[𝕜] X, P U ↔ P U.symm) : P (T ^ k) ↔ P T := by
  have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n (by simpa using hk_pos)
  | negSucc n =>
    rw [show T ^ Int.negSucc n = (T ^ (n + 1)).symm from zpow_negSucc T n, ← hsymm]
    exact hpow (n + 1) (Nat.succ_pos n)

private def supCompCLE (q : Seminorm 𝕜 X) (T : X ≃L[𝕜] X) (k : ℕ) : Seminorm 𝕜 X :=
  (Finset.range k).sup fun t : ℕ ↦ q.comp (T ^ t).toLinearMap

private lemma continuous_supCompCLE {q : Seminorm 𝕜 X} (hq : Continuous q) (T : X ≃L[𝕜] X)
    (k : ℕ) : Continuous ⇑(supCompCLE q T k) :=
  continuous_finset_sup_seminorm (fun t : ℕ ↦ q.comp (T ^ t).toLinearMap)
    (fun t ↦ hq.comp (T ^ t).continuous) (Finset.range k)

private def supCompCLM (q : Seminorm 𝕜 X) (S : X →L[𝕜] X) (k : ℕ) : Seminorm 𝕜 X :=
  (Finset.range k).sup fun t : ℕ ↦ q.comp (S ^ t).toLinearMap

private lemma continuous_supCompCLM {q : Seminorm 𝕜 X} (hq : Continuous q) (S : X →L[𝕜] X)
    (k : ℕ) : Continuous ⇑(supCompCLM q S k) :=
  continuous_finset_sup_seminorm (fun t : ℕ ↦ q.comp (S ^ t).toLinearMap)
    (fun t ↦ hq.comp (S ^ t).continuous) (Finset.range k)

private lemma seminorm_zpow_le_sup_range (q : Seminorm 𝕜 X) (T : X ≃L[𝕜] X) {k : ℕ} (hk : 0 < k)
    (n : ℤ) (x : X) :
    q ((T ^ n) x) ≤ supCompCLE q T k (((T ^ k) ^ (n / (k : ℤ))) x) := by
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have := Int.emod_nonneg n hk_pos.ne'; have := Int.emod_lt_of_pos n hk_pos
  have := Int.mul_ediv_add_emod n (k : ℤ)
  have hval : (T ^ n) x = (T ^ (n % (k : ℤ)).toNat) (((T ^ k) ^ (n / (k : ℤ))) x) := by
    conv_lhs => rw [show n = ((n % (k : ℤ)).toNat : ℤ) + (k : ℤ) * (n / (k : ℤ)) by omega]
    rw [zpow_add, cle_mul_apply, zpow_natCast, ← zpow_natCast T k, ← zpow_mul]
  calc q ((T ^ n) x)
      = (q.comp (T ^ (n % (k : ℤ)).toNat).toLinearMap) (((T ^ k) ^ (n / (k : ℤ))) x) := by
        rw [Seminorm.comp_apply, hval]; rfl
    _ ≤ _ := Finset.le_sup (f := fun t : ℕ ↦ q.comp (T ^ t).toLinearMap)
        (Finset.mem_range.mpr (by omega)) _

private lemma seminorm_clm_pow_le_sup_range (q : Seminorm 𝕜 X) (S : X →L[𝕜] X) {k : ℕ}
    (hk : 0 < k) (n : ℕ) (x : X) :
    q ((S ^ n) x) ≤ supCompCLM q S k (((S ^ k) ^ (n / k)) x) := by
  have hval : (S ^ n) x = (S ^ (n % k)) (((S ^ k) ^ (n / k)) x) := by
    conv_lhs => rw [show n = n % k + k * (n / k) by rw [add_comm, Nat.div_add_mod]]
    rw [pow_add, clm_mul_apply, ← pow_mul]
  calc q ((S ^ n) x)
      = (q.comp (S ^ (n % k)).toLinearMap) (((S ^ k) ^ (n / k)) x) := by
        rw [Seminorm.comp_apply, hval]; rfl
    _ ≤ _ := Finset.le_sup (f := fun t : ℕ ↦ q.comp (S ^ t).toLinearMap)
        (Finset.mem_range.mpr (Nat.mod_lt n hk)) _

private lemma cesaro_le_of_inj {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {k : ℕ} {f : α → β × ℕ} {g : α → ℝ} {h : β → ℝ} {c d C : ℝ}
    (hc : 0 ≤ c) (h_nn : ∀ b, 0 ≤ h b) (hle : ∀ a ∈ A, g a ≤ h (f a).1)
    (hinj : Set.InjOn f A) (hmaps : A.image f ⊆ B ×ˢ Finset.range k) (hcd : c * (k : ℝ) ≤ C * d) :
    c * ∑ a ∈ A, g a ≤ C * (d * ∑ b ∈ B, h b) := by
  have hsum : ∑ a ∈ A, g a ≤ (k : ℝ) * ∑ b ∈ B, h b :=
    calc ∑ a ∈ A, g a ≤ ∑ a ∈ A, h (f a).1 := Finset.sum_le_sum hle
      _ = ∑ p ∈ A.image f, h p.1 := by rw [Finset.sum_image hinj]
      _ ≤ ∑ p ∈ B ×ˢ Finset.range k, h p.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun p _ _ ↦ h_nn p.1
      _ = (k : ℝ) * ∑ b ∈ B, h b := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc c * ∑ a ∈ A, g a ≤ c * ((k : ℝ) * ∑ b ∈ B, h b) := mul_le_mul_of_nonneg_left hsum hc
    _ = (c * (k : ℝ)) * ∑ b ∈ B, h b := (mul_assoc _ _ _).symm
    _ ≤ (C * d) * ∑ b ∈ B, h b :=
        mul_le_mul_of_nonneg_right hcd (Finset.sum_nonneg fun b _ ↦ h_nn b)
    _ = C * (d * ∑ b ∈ B, h b) := mul_assoc _ _ _

/-- For any positive integer `k`, `T ^ k` is intrinsically expansive if and only if `T` is. -/
theorem isExpansiveCLM_pow_iff (T : X ≃L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsExpansiveCLM (T ^ k) ↔ IsExpansiveCLM T := by
  constructor
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨q, hq, fun ⟨M, hM⟩ ↦ hunb ⟨M, ?_⟩⟩
    rintro _ ⟨j, rfl⟩; dsimp only; rw [← zpow_natCast T k, ← zpow_mul]; exact hM ⟨(k : ℤ) * j, rfl⟩
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨supCompCLE q T k, continuous_supCompCLE hq T k, fun ⟨M, hM⟩ ↦ hunb ⟨M, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact le_trans (seminorm_zpow_le_sup_range q T hk n x) (hM ⟨n / (k : ℤ), rfl⟩)

/-- For any nonzero integer `k`, `T ^ k` is intrinsically expansive if and only if `T` is. -/
theorem isExpansiveCLM_zpow_iff (T : X ≃L[𝕜] X) {k : ℤ} (hk : k ≠ 0) :
    IsExpansiveCLM (T ^ k) ↔ IsExpansiveCLM T :=
  zpow_iff_of_pow_and_symm T hk (fun _ hm ↦ isExpansiveCLM_pow_iff T hm) isExpansiveCLM_symm_iff

/-- Three-way equivalence for nonzero integer powers and intrinsic expansivity. -/
theorem isExpansiveCLM_zpow_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsExpansiveCLM T,
      ∀ k : ℤ, k ≠ 0 → IsExpansiveCLM (T ^ k),
      ∃ k : ℤ, k ≠ 0 ∧ IsExpansiveCLM (T ^ k)] :=
  tfae_of_imp_iff (1 : ℤ) one_ne_zero fun _ hk ↦ isExpansiveCLM_zpow_iff T hk

/-- For any positive integer `k`, `S ^ k` is intrinsically positively expansive if and only if
`S` is. -/
theorem isPositivelyExpansiveCLM_pow_iff (S : X →L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsPositivelyExpansiveCLM (S ^ k) ↔ IsPositivelyExpansiveCLM S := by
  constructor
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨q, hq, fun ⟨M, hM⟩ ↦ hunb ⟨M, ?_⟩⟩
    rintro _ ⟨j, rfl⟩; dsimp only; rw [← pow_mul]; exact hM ⟨k * j, rfl⟩
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨supCompCLM q S k, continuous_supCompCLM hq S k, fun ⟨M, hM⟩ ↦ hunb ⟨M, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact le_trans (seminorm_clm_pow_le_sup_range q S hk n x) (hM ⟨n / k, rfl⟩)

/-- Three-way equivalence for positive natural powers and intrinsic positive expansivity. -/
theorem isPositivelyExpansiveCLM_pow_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsPositivelyExpansiveCLM S,
      ∀ k : ℕ, 0 < k → IsPositivelyExpansiveCLM (S ^ k),
      ∃ k : ℕ, 0 < k ∧ IsPositivelyExpansiveCLM (S ^ k)] :=
  tfae_of_imp_iff (1 : ℕ) Nat.one_pos fun _ hk ↦ isPositivelyExpansiveCLM_pow_iff S hk

private lemma int_ediv_mem_Icc_of_mem_Icc {j : ℤ} {k n : ℕ} (hk : 0 < k)
    (hj : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    j / (k : ℤ) ∈ Finset.Icc (-((n / k + 1 : ℕ) : ℤ)) ((n / k + 1 : ℕ) : ℤ) := by
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hlt : n < k * (n / k + 1) := by
    have := Nat.div_add_mod n k; have := Nat.mod_lt n hk; rw [mul_add, mul_one]; omega
  rw [Finset.mem_Icc] at hj ⊢
  have h1 := Int.ediv_le_ediv hk_pos hj.1; have h2 := Int.ediv_le_ediv hk_pos hj.2
  have hlo : -((n / k + 1 : ℕ) : ℤ) ≤ -(n : ℤ) / (k : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hk_pos]; push_cast; nlinarith
  have hhi : (n : ℤ) / (k : ℤ) ≤ ((n / k + 1 : ℕ) : ℤ) := by
    have : (n : ℤ) / (k : ℤ) = (n / k : ℕ) := by exact_mod_cast rfl
    omega
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

/-- For any positive integer `k`, `T ^ k` is intrinsically average expansive if and only if
`T` is. -/
theorem isAverageExpansiveCLM_pow_iff (T : X ≃L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsAverageExpansiveCLM (T ^ k) ↔ IsAverageExpansiveCLM T := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [isAverageExpansiveCLM_iff, isAverageExpansiveCLM_iff]
  constructor
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨q, hq, not_bddAbove_of_le_mul (φ := fun n : ℕ ↦ k * n) (C := (k : ℝ))
      (by positivity) (fun n ↦ ?_) hunb⟩
    refine cesaro_le_of_inj (k := 1) (f := fun i : ℤ ↦ ((k : ℤ) * i, 0)) (by positivity)
      (fun j ↦ apply_nonneg q ((T ^ j) x))
      (fun i _ ↦ by dsimp only; rw [← zpow_natCast T k, ← zpow_mul])
      (fun _ _ _ _ heq ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') (congrArg Prod.fst heq))
      (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨by push_cast; constructor <;> nlinarith, Nat.zero_lt_one⟩
    · rw [Nat.cast_one, mul_one, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
    refine ⟨supCompCLE q T k, continuous_supCompCLE hq T k,
      not_bddAbove_of_le_mul (φ := fun n : ℕ ↦ n / k + 1) (C := 3 * (k : ℝ))
        (by positivity) (fun n ↦ ?_) hunb⟩
    refine cesaro_le_of_inj (k := k) (f := fun j : ℤ ↦ (j / (k : ℤ), (j % (k : ℤ)).toNat))
      (by positivity) (fun i ↦ apply_nonneg (supCompCLE q T k) (((T ^ k) ^ i) x))
      (fun j _ ↦ seminorm_zpow_le_sup_range q T hk j x) (fun j₁ _ j₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_) ?_
    · have hmod : (j₁ % (k : ℤ)).toNat = (j₂ % (k : ℤ)).toNat := congrArg Prod.snd heq
      have := Int.emod_nonneg j₁ hk_pos.ne'; have := Int.emod_nonneg j₂ hk_pos.ne'
      exact Int.ext_ediv_emod (congrArg Prod.fst heq) (by omega)
    · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have := Int.emod_nonneg j hk_pos.ne'; have := Int.emod_lt_of_pos j hk_pos
      exact Finset.mem_product.mpr ⟨int_ediv_mem_Icc_of_mem_Icc hk hj,
        Finset.mem_range.mpr (by omega)⟩
    · rw [one_div_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hkm : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
      push_cast; nlinarith

/-- For any nonzero integer `k`, `T ^ k` is intrinsically average expansive if and only if
`T` is. -/
theorem isAverageExpansiveCLM_zpow_iff (T : X ≃L[𝕜] X) {k : ℤ} (hk : k ≠ 0) :
    IsAverageExpansiveCLM (T ^ k) ↔ IsAverageExpansiveCLM T :=
  zpow_iff_of_pow_and_symm T hk (fun _ hm ↦ isAverageExpansiveCLM_pow_iff T hm)
    isAverageExpansiveCLM_symm_iff

/-- Three-way equivalence for nonzero integer powers and intrinsic average expansivity. -/
theorem isAverageExpansiveCLM_zpow_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsAverageExpansiveCLM T,
      ∀ k : ℤ, k ≠ 0 → IsAverageExpansiveCLM (T ^ k),
      ∃ k : ℤ, k ≠ 0 ∧ IsAverageExpansiveCLM (T ^ k)] :=
  tfae_of_imp_iff (1 : ℤ) one_ne_zero fun _ hk ↦ isAverageExpansiveCLM_zpow_iff T hk

/-- For any positive integer `k`, `S ^ k` is intrinsically average positively expansive if and only
if `S` is. -/
theorem isAveragePositivelyExpansiveCLM_pow_iff (S : X →L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsAveragePositivelyExpansiveCLM (S ^ k) ↔ IsAveragePositivelyExpansiveCLM S := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [isAveragePositivelyExpansiveCLM_iff, isAveragePositivelyExpansiveCLM_iff]
  constructor
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨q, hq, not_bddAbove_of_le_mul (φ := fun n : ℕ ↦ k * n) (C := (k : ℝ))
      (by positivity) (fun n ↦ ?_) hunb⟩
    refine cesaro_le_of_inj (k := 1) (f := fun i : ℕ ↦ (k * i, 0)) (by positivity)
      (fun j ↦ apply_nonneg q ((S ^ j) x)) (fun i _ ↦ by dsimp only; rw [← pow_mul])
      (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hk (congrArg Prod.fst heq)) (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hi); exact ⟨by omega, Nat.zero_lt_one⟩
    · rw [Nat.cast_one, mul_one, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
  · intro h x hx; obtain ⟨q, hq, hunb⟩ := h x hx
    refine ⟨supCompCLM q S k, continuous_supCompCLM hq S k,
      not_bddAbove_of_le_mul (φ := fun n : ℕ ↦ n / k) (C := (k : ℝ))
        (by positivity) (fun n ↦ ?_) hunb⟩
    refine cesaro_le_of_inj (k := k) (f := fun j : ℕ ↦ (j / k, j % k)) (by positivity)
      (fun i ↦ apply_nonneg (supCompCLM q S k) (((S ^ k) ^ i) x))
      (fun j _ ↦ seminorm_clm_pow_le_sup_range q S hk j x)
      (fun j₁ _ j₂ _ heq ↦ by
        have hdiv : j₁ / k = j₂ / k := congrArg Prod.fst heq
        have hmod : j₁ % k = j₂ % k := congrArg Prod.snd heq
        rw [← Nat.div_add_mod j₁ k, ← Nat.div_add_mod j₂ k, hdiv, hmod])
      (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hj)), Nat.mod_lt j hk⟩
    · rw [one_div_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hkm : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
      nlinarith

/-- Three-way equivalence for positive natural powers and intrinsic average positive expansivity. -/
theorem isAveragePositivelyExpansiveCLM_pow_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsAveragePositivelyExpansiveCLM S,
      ∀ k : ℕ, 0 < k → IsAveragePositivelyExpansiveCLM (S ^ k),
      ∃ k : ℕ, 0 < k ∧ IsAveragePositivelyExpansiveCLM (S ^ k)] :=
  tfae_of_imp_iff (1 : ℕ) Nat.one_pos fun _ hk ↦ isAveragePositivelyExpansiveCLM_pow_iff S hk

private lemma eventually_pow_mul {U : X ≃L[𝕜] X} {r : Seminorm 𝕜 X} {S : Set X} {k : ℕ} (hk : 0 < k)
    (h : ∀ M : ℝ, ∀ᶠ n in Filter.atTop, ∀ x ∈ S, M ≤ r ((U ^ n) x)) (M : ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ x ∈ S, M ≤ r (((U ^ k) ^ n) x) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h M)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  rw [← pow_mul]; exact hN (k * n) (le_trans hn (Nat.le_mul_of_pos_left n hk)) x hx

/-- For any positive integer `k`, `T ^ k` is intrinsically uniformly expansive if and only if
`T` is. -/
theorem isUniformlyExpansiveCLM_pow_iff (T : X ≃L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsUniformlyExpansiveCLM (T ^ k) ↔ IsUniformlyExpansiveCLM T := by
  have hsymm_pow : (T ^ k).symm = T.symm ^ k := by change (T ^ k)⁻¹ = T⁻¹ ^ k; rw [inv_pow]
  constructor
  · intro h q hq; obtain ⟨r, hr, Spos, Sneg, hcov, hpos, hneg⟩ := h q hq
    let f : ℕ → Seminorm 𝕜 X := fun t ↦
      (r.comp (T.symm ^ t).toLinearMap) ⊔ (r.comp (T ^ t).toLinearMap)
    let r' : Seminorm 𝕜 X := (Finset.range k).sup f
    have hstep : ∀ {U : X ≃L[𝕜] X} {S : Set X},
        (∀ t, (r.comp (U.symm ^ t).toLinearMap) ≤ f t) →
        (∀ M : ℝ, ∀ᶠ n in Filter.atTop, ∀ x ∈ S, M ≤ r (((U ^ k) ^ n) x)) →
        ∀ M : ℝ, ∀ᶠ n in Filter.atTop, ∀ x ∈ S, M ≤ r' ((U ^ n) x) := fun {U _} hle hev M ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev M)
      refine Filter.eventually_atTop.mpr ⟨k * N, fun n hn x hx ↦ ?_⟩
      have hm_ge : N ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hn)
      have hdiv : (U ^ k) ^ (n / k) = U.symm ^ (n % k) * U ^ n := by
        have hUn : U ^ n = U ^ (n % k) * U ^ (k * (n / k)) := by
          conv_lhs => rw [show n = n % k + k * (n / k) by rw [add_comm, Nat.div_add_mod]]
          rw [pow_add]
        change (U ^ k) ^ (n / k) = U⁻¹ ^ (n % k) * U ^ n
        rw [hUn, ← pow_mul, inv_pow, inv_mul_cancel_left]
      calc M ≤ r (((U ^ k) ^ (n / k)) x) := hN (n / k) hm_ge x hx
        _ = (r.comp (U.symm ^ (n % k)).toLinearMap) ((U ^ n) x) := by
            rw [Seminorm.comp_apply, hdiv, cle_mul_apply]; rfl
        _ ≤ f (n % k) ((U ^ n) x) := hle (n % k) _
        _ ≤ r' ((U ^ n) x) := Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt n hk)) _
    exact ⟨r', continuous_finset_sup_seminorm f
        (fun t ↦ (hr.comp (T.symm ^ t).continuous).max (hr.comp (T ^ t).continuous))
        (Finset.range k), Spos, Sneg, hcov, hstep (fun _ ↦ le_sup_left) hpos,
      hstep (fun t ↦ by simpa only [ContinuousLinearEquiv.symm_symm] using
        (le_sup_right : r.comp (T ^ t).toLinearMap ≤ f t)) (hsymm_pow ▸ hneg)⟩
  · intro h q hq; obtain ⟨r, hr, Spos, Sneg, hcov, hpos, hneg⟩ := h q hq
    exact ⟨r, hr, Spos, Sneg, hcov, eventually_pow_mul hk hpos,
      hsymm_pow.symm ▸ eventually_pow_mul hk hneg⟩

/-- For any nonzero integer `k`, `T ^ k` is intrinsically uniformly expansive if and only if
`T` is. -/
theorem isUniformlyExpansiveCLM_zpow_iff (T : X ≃L[𝕜] X) {k : ℤ} (hk : k ≠ 0) :
    IsUniformlyExpansiveCLM (T ^ k) ↔ IsUniformlyExpansiveCLM T :=
  zpow_iff_of_pow_and_symm T hk (fun _ hm ↦ isUniformlyExpansiveCLM_pow_iff T hm)
    isUniformlyExpansiveCLM_symm_iff

/-- Three-way equivalence for nonzero integer powers and intrinsic uniform expansivity. -/
theorem isUniformlyExpansiveCLM_zpow_tfae (T : X ≃L[𝕜] X) :
    List.TFAE [IsUniformlyExpansiveCLM T,
      ∀ k : ℤ, k ≠ 0 → IsUniformlyExpansiveCLM (T ^ k),
      ∃ k : ℤ, k ≠ 0 ∧ IsUniformlyExpansiveCLM (T ^ k)] :=
  tfae_of_imp_iff (1 : ℤ) one_ne_zero fun _ hk ↦ isUniformlyExpansiveCLM_zpow_iff T hk

/-- For any positive integer `k`, `S ^ k` is intrinsically uniformly positively expansive if and
only if `S` is. -/
theorem isUniformlyPositivelyExpansiveCLM_pow_iff (S : X →L[𝕜] X) {k : ℕ} (hk : 0 < k) :
    IsUniformlyPositivelyExpansiveCLM (S ^ k) ↔ IsUniformlyPositivelyExpansiveCLM S := by
  constructor
  · intro h q hq; obtain ⟨r, hr, hpos⟩ := h q hq
    refine ⟨supCompCLM r S (k + 1), continuous_supCompCLM hr S (k + 1), fun M ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpos M)
    refine Filter.eventually_atTop.mpr ⟨k * N, fun n hn x hx ↦ ?_⟩
    have hm_ge : N ≤ n / k + 1 :=
      le_trans ((Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hn)) (Nat.le_succ _)
    have hrem : (S ^ k) ^ (n / k + 1) = S ^ (k - n % k) * S ^ n := by
      have := (Nat.mod_lt n hk).le; have := Nat.div_add_mod n k
      rw [← pow_mul, show k * (n / k + 1) = (k - n % k) + n by rw [mul_add, mul_one]; omega,
        pow_add]
    calc M ≤ r (((S ^ k) ^ (n / k + 1)) x) := hN (n / k + 1) hm_ge x hx
      _ = (r.comp (S ^ (k - n % k)).toLinearMap) ((S ^ n) x) := by
          rw [Seminorm.comp_apply, hrem, clm_mul_apply]; rfl
      _ ≤ supCompCLM r S (k + 1) ((S ^ n) x) :=
          Finset.le_sup (f := fun t : ℕ ↦ r.comp (S ^ t).toLinearMap)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k (n % k)))) _
  · intro h q hq; obtain ⟨r, hr, hpos⟩ := h q hq
    refine ⟨r, hr, fun M ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpos M)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
    rw [← pow_mul]; exact hN (k * n) (le_trans hn (Nat.le_mul_of_pos_left n hk)) x hx

/-- Three-way equivalence for positive natural powers and intrinsic uniform positive expansivity. -/
theorem isUniformlyPositivelyExpansiveCLM_pow_tfae (S : X →L[𝕜] X) :
    List.TFAE [IsUniformlyPositivelyExpansiveCLM S,
      ∀ k : ℕ, 0 < k → IsUniformlyPositivelyExpansiveCLM (S ^ k),
      ∃ k : ℕ, 0 < k ∧ IsUniformlyPositivelyExpansiveCLM (S ^ k)] :=
  tfae_of_imp_iff (1 : ℕ) Nat.one_pos fun _ hk ↦ isUniformlyPositivelyExpansiveCLM_pow_iff S hk
end NonzeroPowers

section InvariantSubmodule
section Defs
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Restrict `T : X ≃L[𝕜] X` to a submodule `Y` invariant under both `T` and `T.symm`. -/
def invariantSubmoduleCLE (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) : Y ≃L[𝕜] Y where
  toFun y := ⟨T y, hY y.val y.property⟩
  invFun y := ⟨T.symm y, hYinv y.val y.property⟩
  left_inv y := Subtype.ext (T.symm_apply_apply y.val)
  right_inv y := Subtype.ext (T.apply_symm_apply y.val)
  map_add' y₁ y₂ := Subtype.ext (T.map_add y₁.val y₂.val)
  map_smul' c y := Subtype.ext (T.map_smul c y.val)
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =] lemma coe_invariantSubmoduleCLE_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) (y : Y) :
    ((invariantSubmoduleCLE T Y hY hYinv y : Y) : X) = T y := rfl

@[simp, grind =] lemma coe_invariantSubmoduleCLE_symm_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) (y : Y) :
    (((invariantSubmoduleCLE T Y hY hYinv).symm y : Y) : X) = T.symm y := rfl

/-- Bijective set invariance `T '' (Y : Set X) = Y` is equivalent to invariance under `T` and
`T.symm`. -/
lemma image_coe_eq_iff_mem_and_symm_mem (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) :
    T '' (Y : Set X) = (Y : Set X) ↔ (∀ y ∈ Y, T y ∈ Y) ∧ (∀ y ∈ Y, T.symm y ∈ Y) := by
  constructor
  · intro h
    refine ⟨fun y hy ↦ SetLike.mem_coe.mp (h ▸ ⟨y, hy, rfl⟩), fun y hy ↦ ?_⟩
    rcases (h.symm ▸ SetLike.mem_coe.mpr hy : y ∈ T '' (Y : Set X)) with ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using SetLike.mem_coe.mp hz
  · rintro ⟨hY, hYinv⟩; ext x
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ hY y hy, fun hx ↦ ⟨T.symm x, hYinv x hx, T.apply_symm_apply x⟩⟩

/-- Restrict `T : X ≃L[𝕜] X` to a submodule `Y` satisfying `T '' (Y : Set X) = Y`. -/
def invariantSubmoduleCLEOfImageEq (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : T '' (Y : Set X) = (Y : Set X)) : Y ≃L[𝕜] Y :=
  invariantSubmoduleCLE T Y ((image_coe_eq_iff_mem_and_symm_mem T Y).mp hY).1
    ((image_coe_eq_iff_mem_and_symm_mem T Y).mp hY).2

@[simp, grind =] lemma coe_invariantSubmoduleCLEOfImageEq_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : T '' (Y : Set X) = (Y : Set X)) (y : Y) :
    ((invariantSubmoduleCLEOfImageEq T Y hY y : Y) : X) = T y := rfl

lemma coe_invariantSubmoduleCLE_pow_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) (n : ℕ) (y : Y) :
    ((((invariantSubmoduleCLE T Y hY hYinv) ^ n) y : Y) : X) = (T ^ n) y :=
  inter_pow_apply (g := Subtype.val) (fun _ ↦ rfl) n y

lemma coe_invariantSubmoduleCLE_symm_pow_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) (n : ℕ) (y : Y) :
    ((((invariantSubmoduleCLE T Y hY hYinv).symm ^ n) y : Y) : X) = (T.symm ^ n) y :=
  inter_pow_apply (g := Subtype.val) (fun _ ↦ rfl) n y

lemma coe_invariantSubmoduleCLE_zpow_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) (k : ℤ) (y : Y) :
    ((((invariantSubmoduleCLE T Y hY hYinv) ^ k) y : Y) : X) = (T ^ k) y :=
  inter_zpow_apply (g := Subtype.val) (fun _ ↦ rfl) (fun _ ↦ rfl) k y
end Defs

section GeneralProperties
variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
private def unbddRange {γ : Type*} (g : γ → ℝ) : Prop := ¬ BddAbove (Set.range g)

private def unbddTwoSidedAvg (g : ℤ → ℝ) : Prop := ¬ BddAbove (Set.range fun n : ℕ ↦
  (1 / (2 * (n : ℝ) + 1)) * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g j)

private def unbddPosAvg (g : ℕ → ℝ) : Prop := ¬ BddAbove (Set.range fun n : ℕ ↦
  (1 / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), g j)

private lemma transfer_invariant_cle {T : X ≃L[𝕜] X} {Y : Submodule 𝕜 X}
    {hY : ∀ y ∈ Y, T y ∈ Y} {hYinv : ∀ y ∈ Y, T.symm y ∈ Y} {P : (ℤ → ℝ) → Prop}
    (hT : ∀ x ≠ 0, ∃ q : Seminorm 𝕜 X, Continuous q ∧ P fun k ↦ q ((T ^ k) x)) :
    ∀ y : Y, y ≠ 0 → ∃ q : Seminorm 𝕜 Y, Continuous q ∧
      P fun k ↦ q (((Dynamics.invariantSubmoduleCLE T Y hY hYinv) ^ k) y) := fun y hy ↦
  exists_seminorm_of_pullback Y.subtypeL
    (fun k ↦ coe_invariantSubmoduleCLE_zpow_apply T Y hY hYinv k y) P
    (hT y (by simpa only [ne_eq, Submodule.coe_eq_zero] using hy))

private lemma transfer_restrict_clm {S : X →L[𝕜] X} {Y : Submodule 𝕜 X} {hY : ∀ y ∈ Y, S y ∈ Y}
    {P : (ℕ → ℝ) → Prop}
    (hS : ∀ x ≠ 0, ∃ q : Seminorm 𝕜 X, Continuous q ∧ P fun k ↦ q ((S ^ k) x)) :
    ∀ y : Y, y ≠ 0 → ∃ q : Seminorm 𝕜 Y, Continuous q ∧ P fun k ↦ q (((S.restrict hY) ^ k) y) :=
  fun y hy ↦ exists_seminorm_of_pullback Y.subtypeL
    (fun k ↦ inter_clm_pow_apply (g := Subtype.val) (fun _ ↦ rfl) k y) P
    (hS y (by simpa only [ne_eq, Submodule.coe_eq_zero] using hy))

/-- Intrinsic expansivity passes to any invariant submodule `Y`. -/
theorem IsExpansiveCLM.invariantSubmoduleCLE {T : X ≃L[𝕜] X} (hT : IsExpansiveCLM T)
    (Y : Submodule 𝕜 X) (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) :
    IsExpansiveCLM (Dynamics.invariantSubmoduleCLE T Y hY hYinv) :=
  transfer_invariant_cle (P := unbddRange) hT

/-- Intrinsic average expansivity passes to any invariant submodule `Y`. -/
theorem IsAverageExpansiveCLM.invariantSubmoduleCLE {T : X ≃L[𝕜] X} (hT : IsAverageExpansiveCLM T)
    (Y : Submodule 𝕜 X) (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) :
    IsAverageExpansiveCLM (Dynamics.invariantSubmoduleCLE T Y hY hYinv) :=
  isAverageExpansiveCLM_iff.mpr
    (transfer_invariant_cle (P := unbddTwoSidedAvg) (isAverageExpansiveCLM_iff.mp hT))

/-- Intrinsic positive expansivity passes to any forward-invariant submodule `Y`. -/
theorem IsPositivelyExpansiveCLM.restrict {S : X →L[𝕜] X} (hS : IsPositivelyExpansiveCLM S)
    (Y : Submodule 𝕜 X) (hY : ∀ y ∈ Y, S y ∈ Y) : IsPositivelyExpansiveCLM (S.restrict hY) :=
  transfer_restrict_clm (P := unbddRange) hS

/-- Intrinsic average positive expansivity passes to any forward-invariant submodule `Y`. -/
theorem IsAveragePositivelyExpansiveCLM.restrict {S : X →L[𝕜] X}
    (hS : IsAveragePositivelyExpansiveCLM S) (Y : Submodule 𝕜 X) (hY : ∀ y ∈ Y, S y ∈ Y) :
    IsAveragePositivelyExpansiveCLM (S.restrict hY) :=
  isAveragePositivelyExpansiveCLM_iff.mpr
    (transfer_restrict_clm (P := unbddPosAvg) (isAveragePositivelyExpansiveCLM_iff.mp hS))
end GeneralProperties

private lemma le_seminorm_of_le_inv_cast_smul {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (r : Seminorm 𝕜 X) {w : X} {c M : ℝ}
    (hc : 1 ≤ c) (h : max M 0 ≤ r (((c : 𝕜))⁻¹ • w)) : M ≤ r w := by
  have hc_pos : 0 < c := by linarith
  rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos] at h
  have hmul : max M 0 * c ≤ r w :=
    calc max M 0 * c ≤ (c⁻¹ * r w) * c := mul_le_mul_of_nonneg_right h hc_pos.le
      _ = r w := by field_simp [hc_pos.ne']
  calc M ≤ max M 0 := le_max_left _ _
    _ = max M 0 * 1 := (mul_one _).symm
    _ ≤ max M 0 * c := mul_le_mul_of_nonneg_left hc (le_max_right _ _)
    _ ≤ r w := hmul

section UniformProperties
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- On a polynormable space `X` over an `RCLike` field `𝕜`, intrinsic uniform expansivity passes
to any invariant submodule `Y`. -/
theorem IsUniformlyExpansiveCLM.invariantSubmoduleCLE [PolynormableSpace 𝕜 X] {T : X ≃L[𝕜] X}
    (hT : IsUniformlyExpansiveCLM T) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) :
    IsUniformlyExpansiveCLM (Dynamics.invariantSubmoduleCLE T Y hY hYinv) := by
  intro q hq
  obtain ⟨q₀, hq₀, hle⟩ := Seminorm.exists_le_comp_of_isInducing hq
    (f := Y.subtype) Topology.IsInducing.subtypeVal
  obtain ⟨r₀, hr₀, Spos₀, Sneg₀, hcov₀, hpos₀, hneg₀⟩ := hT q₀ hq₀
  refine ⟨r₀.comp Y.subtype, hr₀.comp continuous_subtypeVal,
    {y : Y | y ∈ q.unitSphere ∧ ((q₀ y : 𝕜))⁻¹ • (y : X) ∈ Spos₀},
    {y : Y | y ∈ q.unitSphere ∧ ((q₀ y : 𝕜))⁻¹ • (y : X) ∈ Sneg₀}, ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy.elim And.left And.left⟩
    have hq₀_ge : 1 ≤ q₀ y := (Seminorm.mem_unitSphere_iff.mp hy) ▸ hle y
    have hnorm : ((q₀ y : 𝕜))⁻¹ • (y : X) ∈ q₀.unitSphere :=
      Seminorm.inv_cast_smul_mem_unitSphere (by linarith)
    rw [hcov₀] at hnorm; exact hnorm.elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)
  · filter_upwards [hpos₀ (max M 0)] with n hn y ⟨hy, hy_pos⟩
    have h1 := hn _ hy_pos; rw [map_smul] at h1
    rw [Seminorm.comp_apply, Submodule.coe_subtype, coe_invariantSubmoduleCLE_pow_apply]
    exact le_seminorm_of_le_inv_cast_smul r₀ ((Seminorm.mem_unitSphere_iff.mp hy) ▸ hle y) h1
  · filter_upwards [hneg₀ (max M 0)] with n hn y ⟨hy, hy_neg⟩
    have h1 := hn _ hy_neg; rw [map_smul] at h1
    rw [Seminorm.comp_apply, Submodule.coe_subtype, coe_invariantSubmoduleCLE_symm_pow_apply]
    exact le_seminorm_of_le_inv_cast_smul r₀ ((Seminorm.mem_unitSphere_iff.mp hy) ▸ hle y) h1

/-- Seminorm-family wrapper for `Dynamics.IsUniformlyExpansiveCLM.invariantSubmoduleCLE`. -/
theorem _root_.WithSeminorms.isUniformlyExpansiveCLM_invariantSubmoduleCLE {ι : Type*}
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {T : X ≃L[𝕜] X}
    (hT : IsUniformlyExpansiveCLM T) (Y : Submodule 𝕜 X)
    (hY : ∀ y ∈ Y, T y ∈ Y) (hYinv : ∀ y ∈ Y, T.symm y ∈ Y) :
    IsUniformlyExpansiveCLM (Dynamics.invariantSubmoduleCLE T Y hY hYinv) :=
  @IsUniformlyExpansiveCLM.invariantSubmoduleCLE 𝕜 X _ _ _ _ hp.toPolynormableSpace T hT Y hY hYinv

/-- On a polynormable space `X` over an `RCLike` field `𝕜`, intrinsic uniform positive expansivity
passes to any forward-invariant submodule `Y`. -/
theorem IsUniformlyPositivelyExpansiveCLM.restrict [PolynormableSpace 𝕜 X] {S : X →L[𝕜] X}
    (hS : IsUniformlyPositivelyExpansiveCLM S) (Y : Submodule 𝕜 X) (hY : ∀ y ∈ Y, S y ∈ Y) :
    IsUniformlyPositivelyExpansiveCLM (S.restrict hY) := by
  intro q hq
  obtain ⟨q₀, hq₀, hle⟩ := Seminorm.exists_le_comp_of_isInducing hq
    (f := Y.subtype) Topology.IsInducing.subtypeVal
  obtain ⟨r₀, hr₀, hpos₀⟩ := hS q₀ hq₀
  refine ⟨r₀.comp Y.subtype, hr₀.comp continuous_subtypeVal, fun M ↦ ?_⟩
  filter_upwards [hpos₀ (max M 0)] with n hn y hy
  have hq₀_ge : 1 ≤ q₀ y := (Seminorm.mem_unitSphere_iff.mp hy) ▸ hle y
  have h1 := hn _ (Seminorm.inv_cast_smul_mem_unitSphere (by linarith : q₀ y ≠ 0))
  rw [map_smul] at h1
  rw [Seminorm.comp_apply, Submodule.coe_subtype,
    inter_clm_pow_apply (g := Subtype.val) fun _ ↦ rfl]
  exact le_seminorm_of_le_inv_cast_smul r₀ hq₀_ge h1
end UniformProperties
end InvariantSubmodule

section TopologicalLinearConjugacy
variable {𝕜 X Y : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

private lemma conjugate_symm {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (y : Y) : φ.symm (S y) = T (φ.symm y) :=
  φ.injective (by simp [hconj])

private lemma conjugate_inv {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (x : X) : φ (T.symm x) = S.symm (φ x) :=
  S.injective (by simp [← hconj])

private lemma conjugate_clm_symm {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (y : Y) : φ.symm (S y) = T (φ.symm y) :=
  φ.injective (by simp [hconj])

private lemma transfer_conjugate_cle {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (P : (ℤ → ℝ) → Prop)
    (hT : ∀ x ≠ 0, ∃ q : Seminorm 𝕜 X, Continuous q ∧ P fun k ↦ q ((T ^ k) x)) :
    ∀ y ≠ 0, ∃ q : Seminorm 𝕜 Y, Continuous q ∧ P fun k ↦ q ((S ^ k) y) := fun y hy ↦
  exists_seminorm_of_pullback (φ.symm : Y →L[𝕜] X)
    (fun k ↦ inter_zpow_apply (conjugate_symm hconj) (conjugate_inv (conjugate_symm hconj)) k y) P
    (hT (φ.symm y) fun h0 ↦ hy (by simpa [h0] using (φ.apply_symm_apply y).symm))

private lemma transfer_conjugate_clm {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (P : (ℕ → ℝ) → Prop)
    (hT : ∀ x ≠ 0, ∃ q : Seminorm 𝕜 X, Continuous q ∧ P fun k ↦ q ((T ^ k) x)) :
    ∀ y ≠ 0, ∃ q : Seminorm 𝕜 Y, Continuous q ∧ P fun k ↦ q ((S ^ k) y) := fun y hy ↦
  exists_seminorm_of_pullback (φ.symm : Y →L[𝕜] X)
    (fun k ↦ inter_clm_pow_apply (conjugate_clm_symm hconj) k y) P
    (hT (φ.symm y) fun h0 ↦ hy (by simpa [h0] using (φ.apply_symm_apply y).symm))

private lemma isUniformlyExpansiveCLM_of_conjugate {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) (hT : IsUniformlyExpansiveCLM T) :
    IsUniformlyExpansiveCLM S := by
  intro q hq
  obtain ⟨r₀, hr₀, Spos₀, Sneg₀, hcov₀, hpos₀, hneg₀⟩ :=
    hT (q.comp φ.toLinearMap) (hq.comp φ.continuous)
  refine ⟨r₀.comp φ.symm.toLinearMap, hr₀.comp φ.symm.continuous, φ.symm ⁻¹' Spos₀,
    φ.symm ⁻¹' Sneg₀, ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · ext y; rw [show y ∈ q.unitSphere ↔ φ.symm y ∈ (q.comp φ.toLinearMap).unitSphere by
      simp [Seminorm.mem_unitSphere_iff], hcov₀]; rfl
  · filter_upwards [hpos₀ M] with n hn y hy
    change M ≤ r₀ (φ.symm ((S ^ n) y))
    rw [inter_pow_apply (conjugate_symm hconj)]; exact hn (φ.symm y) hy
  · filter_upwards [hneg₀ M] with n hn y hy
    change M ≤ r₀ (φ.symm ((S.symm ^ n) y))
    rw [inter_pow_apply (conjugate_inv (conjugate_symm hconj))]; exact hn (φ.symm y) hy

private lemma isUniformlyPositivelyExpansiveCLM_of_conjugate {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, φ (T x) = S (φ x))
    (hT : IsUniformlyPositivelyExpansiveCLM T) : IsUniformlyPositivelyExpansiveCLM S := by
  intro q hq
  obtain ⟨r₀, hr₀, hpos₀⟩ := hT (q.comp φ.toLinearMap) (hq.comp φ.continuous)
  refine ⟨r₀.comp φ.symm.toLinearMap, hr₀.comp φ.symm.continuous, fun M ↦ ?_⟩
  filter_upwards [hpos₀ M] with n hn y hy
  change M ≤ r₀ (φ.symm ((S ^ n) y))
  rw [inter_clm_pow_apply (conjugate_clm_symm hconj)]
  exact hn (φ.symm y) (by simpa [Seminorm.mem_unitSphere_iff] using hy)

/-- Intrinsic expansivity is preserved under topological linear conjugacy. -/
theorem isExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) : IsExpansiveCLM T ↔ IsExpansiveCLM S :=
  ⟨transfer_conjugate_cle hconj unbddRange,
    transfer_conjugate_cle (conjugate_symm hconj) unbddRange⟩

/-- Intrinsic average expansivity is preserved under topological linear conjugacy. -/
theorem isAverageExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) : IsAverageExpansiveCLM T ↔ IsAverageExpansiveCLM S := by
  rw [isAverageExpansiveCLM_iff, isAverageExpansiveCLM_iff]
  exact ⟨transfer_conjugate_cle hconj unbddTwoSidedAvg,
    transfer_conjugate_cle (conjugate_symm hconj) unbddTwoSidedAvg⟩

/-- Intrinsic uniform expansivity is preserved under topological linear conjugacy. -/
theorem isUniformlyExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X ≃L[𝕜] X} {S : Y ≃L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) : IsUniformlyExpansiveCLM T ↔ IsUniformlyExpansiveCLM S :=
  ⟨isUniformlyExpansiveCLM_of_conjugate hconj,
    isUniformlyExpansiveCLM_of_conjugate (conjugate_symm hconj)⟩

/-- Intrinsic positive expansivity is preserved under topological linear conjugacy. -/
theorem isPositivelyExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, φ (T x) = S (φ x)) : IsPositivelyExpansiveCLM T ↔ IsPositivelyExpansiveCLM S :=
  ⟨transfer_conjugate_clm hconj unbddRange,
    transfer_conjugate_clm (conjugate_clm_symm hconj) unbddRange⟩

/-- Intrinsic average positive expansivity is preserved under topological linear conjugacy. -/
theorem isAveragePositivelyExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, φ (T x) = S (φ x)) :
    IsAveragePositivelyExpansiveCLM T ↔ IsAveragePositivelyExpansiveCLM S := by
  rw [isAveragePositivelyExpansiveCLM_iff, isAveragePositivelyExpansiveCLM_iff]
  exact ⟨transfer_conjugate_clm hconj unbddPosAvg,
    transfer_conjugate_clm (conjugate_clm_symm hconj) unbddPosAvg⟩

/-- Intrinsic uniform positive expansivity is preserved under topological linear conjugacy. -/
theorem isUniformlyPositivelyExpansiveCLM_iff_of_conjugate {φ : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, φ (T x) = S (φ x)) :
    IsUniformlyPositivelyExpansiveCLM T ↔ IsUniformlyPositivelyExpansiveCLM S :=
  ⟨isUniformlyPositivelyExpansiveCLM_of_conjugate hconj,
    isUniformlyPositivelyExpansiveCLM_of_conjugate (conjugate_clm_symm hconj)⟩
end TopologicalLinearConjugacy

section PermanenceWitnesses
/-- Nontrivial witness for unimodular scaling and integer-power permanence on `ℝ × ℝ`. -/
theorem exists_nontrivial_smulUnitCLE_and_zpow_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X ≃L[ℝ] X), IsUniformlyExpansiveCLM (smulUnitCLE (-1 : ℝ) (by norm_num) T) ∧
        IsUniformlyExpansiveCLM (T ^ (-2 : ℤ)) :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, hyperbolicDiagEquiv,
    (isUniformlyExpansiveCLM_smulUnitCLE_iff (-1 : ℝ) (by norm_num) hyperbolicDiagEquiv).mpr
      isUniformlyExpansiveCLM_hyperbolicDiagEquiv,
    (isUniformlyExpansiveCLM_zpow_iff hyperbolicDiagEquiv (by norm_num : (-2 : ℤ) ≠ 0)).mpr
      isUniformlyExpansiveCLM_hyperbolicDiagEquiv⟩

/-- Nontrivial witness for invariant submodule restriction on the first axis of `ℝ × ℝ`. -/
theorem exists_nontrivial_invariantSubmoduleCLE_witness :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (T : X ≃L[ℝ] X)
      (Y : Submodule ℝ X) (_ : Nontrivial Y) (hY : ∀ y ∈ Y, T y ∈ Y)
      (hYinv : ∀ y ∈ Y, T.symm y ∈ Y),
      IsUniformlyExpansiveCLM (invariantSubmoduleCLE T Y hY hYinv) := by
  let Y : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have hnt : Nontrivial Y := ⟨⟨⟨(1, 0), rfl⟩, ⟨(0, 0), rfl⟩, fun h ↦ by
    have := congrArg (fun z : Y ↦ z.val.1) h; norm_num at this⟩⟩
  have hY : ∀ y ∈ Y, hyperbolicDiagEquiv y ∈ Y := fun y (hy : y.2 = 0) ↦ by
    change (2⁻¹ : ℝ) * y.2 = 0; rw [hy, mul_zero]
  have hYinv : ∀ y ∈ Y, hyperbolicDiagEquiv.symm y ∈ Y := fun y (hy : y.2 = 0) ↦ by
    change (2 : ℝ) * y.2 = 0; rw [hy, mul_zero]
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, hyperbolicDiagEquiv, Y, hnt, hY, hYinv,
    isUniformlyExpansiveCLM_hyperbolicDiagEquiv.invariantSubmoduleCLE Y hY hYinv⟩

/-- Nontrivial negative witness showing `0`-th powers (`T ^ (0 : ℤ) = 1`) are not expansive. -/
theorem exists_nontrivial_not_isExpansiveCLM_zpow_zero :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X ≃L[ℝ] X), IsUniformlyExpansiveCLM T ∧ ¬ IsExpansiveCLM (T ^ (0 : ℤ)) := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, hyperbolicDiagEquiv,
    isUniformlyExpansiveCLM_hyperbolicDiagEquiv, fun h ↦ ?_⟩
  rw [zpow_zero] at h; obtain ⟨q, _, hunb⟩ := h (1, 0) (by simp)
  exact hunb ⟨q (1, 0), by rintro _ ⟨n, rfl⟩; dsimp only; rw [one_zpow, cle_one_apply]⟩
end PermanenceWitnesses
end Dynamics
