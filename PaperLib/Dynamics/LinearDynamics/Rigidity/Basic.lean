module

public import PaperLib.Dynamics.LinearDynamics.Rigidity.Defs
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Linear Dynamics: Permanence Properties of Recurrence and Rigidity

This module establishes permanence and invariance properties for recurrence, super-recurrence,
rigidity, and uniform rigidity of continuous linear operators $T : X \to_L[\mathbb{K}] X$:

1. **Topological linear conjugacy** (`e : X ≃L[𝕜] Y` with `S (e x) = e (T x)`): invariance of
   `IsRecurrentCLM`, `IsSuperRecurrentVector`, `IsSuperRecurrent`, `IsRigidCLM`, and
   `IsUniformlyRigidCLM`.
2. **Nonzero scalar scaling invariance** (`c • T` for `c ≠ 0`): invariance of `IsSuperRecurrent`.
3. **Complexification transfer** (`T.complexify`): forward preservation of `IsRigidCLM` and
   `IsUniformlyRigidCLM` from real normed spaces to their Taylor-normed complexifications.
4. **Power equivalences** (`T ^ p` for `p : ℕ` forward, `1 ≤ p` downward, and `∀ p ≥ 2`):
   forward preservation of uniform rigidity and rigidity for all `p : ℕ` (via bounded witnesses or
   `banach_steinhaus`), downward transfer `T ^ p → T` for `1 ≤ p` without completeness, and full
   positive-power equivalences.
5. **Concrete `[Nontrivial]` witnesses**: realizations for `2 • id`, shear conjugacy on
   $\mathbb{R} \times \mathbb{R}$, nonzero scalar multiples, complexification, and powers.

## Main declarations

- **Topological linear conjugacy**: `Dynamics.clm_conjugate_comp_iff`,
  `Dynamics.clm_conjugate_eq_iff`, `Dynamics.isRecurrentCLM_iff_of_conjugate`,
  `Dynamics.isRecurrentCLM_iff_of_conjugate_comp`,
  `Dynamics.isSuperRecurrentVector_iff_of_conjugate`,
  `Dynamics.isSuperRecurrent_iff_of_conjugate`,
  `Dynamics.isSuperRecurrent_iff_of_conjugate_comp`,
  `Dynamics.isRigidCLM_iff_of_conjugate`, `Dynamics.isRigidCLM_iff_of_conjugate_comp`,
  `Dynamics.isUniformlyRigidCLM_iff_of_conjugate`,
  `Dynamics.isUniformlyRigidCLM_iff_of_conjugate_comp`.
- **Nonzero scalar scaling**: `Dynamics.isSuperRecurrent_smul_iff`.
- **Complexification transfer**: `Dynamics.IsRigidCLM.complexify`,
  `Dynamics.IsUniformlyRigidCLM.complexify`.
- **Power equivalences**: `Dynamics.isRigidCLM_of_pow`, `Dynamics.IsRigidCLM.pow_of_bdd`,
  `Dynamics.IsRigidCLM.pow`, `Dynamics.isRigidCLM_pow_iff`,
  `Dynamics.isRigidCLM_iff_forall_pow`, `Dynamics.IsUniformlyRigidCLM.pow`,
  `Dynamics.isUniformlyRigidCLM_of_pow`, `Dynamics.isUniformlyRigidCLM_pow_iff`,
  `Dynamics.isUniformlyRigidCLM_iff_forall_pow`.
- **Concrete witnesses**: `Dynamics.exists_nontrivial_rigidity_conjugate_witness`,
  `Dynamics.exists_nontrivial_rigidity_smul_witness`,
  `Dynamics.exists_nontrivial_rigidity_complexify_witness`,
  `Dynamics.exists_nontrivial_rigidity_pow_witness`.

## References

* Otmane Benchiheb, Fatimaezzahra Sadek, Mohamed Amouch, *On super-rigid and uniformly
  super-rigid operators*, arXiv:2108.01424 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section TopologicalLinearConjugacy

variable {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]

private lemma conjugate_symm {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (y : Y) :
    T (e.symm y) = e.symm (S y) := by
  apply e.injective
  rw [← hconj, e.apply_symm_apply, e.apply_symm_apply]

private lemma conjugate_pow_apply {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (n : ℕ) (x : X) :
    (S ^ n) (e x) = e ((T ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hconj]

private lemma conjugate_symm_pow_apply {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (n : ℕ) (y : Y) :
    (S ^ n) y = e ((T ^ n) (e.symm y)) := by
  simpa only [e.apply_symm_apply] using conjugate_pow_apply hconj n (e.symm y)

/-- Operator composition characterization of topological linear conjugacy
`S ∘L e = e ∘L T`. -/
theorem clm_conjugate_comp_iff {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} :
    S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T ↔ ∀ x : X, S (e x) = e (T x) :=
  ⟨fun h x ↦ DFunLike.congr_fun h x,
    fun h ↦ ContinuousLinearMap.ext fun x ↦ h x⟩

/-- Explicit similarity formula `S = e ∘L T ∘L e.symm` equivalent to `S ∘L e = e ∘L T`. -/
theorem clm_conjugate_eq_iff {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} :
    S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T ↔
      S = (e : X →L[𝕜] Y) ∘L T ∘L (e.symm : Y →L[𝕜] X) := by
  rw [clm_conjugate_comp_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun y ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply] using h (e.symm y)
  · have hx := DFunLike.congr_fun h (e x)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply] using hx

private lemma isRecurrentCLM_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsRecurrentCLM T) :
    IsRecurrentCLM S := by
  rw [isRecurrentCLM_iff_exists] at hT ⊢
  intro V hV ⟨y₀, hy₀⟩
  have hUne : (e ⁻¹' V).Nonempty := ⟨e.symm y₀, by simpa using hy₀⟩
  obtain ⟨n, hn, x, hx, hTx⟩ := hT (e ⁻¹' V) (hV.preimage e.continuous) hUne
  refine ⟨n, hn, e x, hx, ?_⟩
  rw [conjugate_pow_apply hconj]
  exact hTx

/-- Topological linear conjugacy invariance of `Dynamics.IsRecurrentCLM`. -/
theorem isRecurrentCLM_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) :
    IsRecurrentCLM T ↔ IsRecurrentCLM S :=
  ⟨isRecurrentCLM_of_conjugate hconj, isRecurrentCLM_of_conjugate (conjugate_symm hconj)⟩

/-- Topological linear conjugacy invariance of `Dynamics.IsRecurrentCLM` in composition form. -/
theorem isRecurrentCLM_iff_of_conjugate_comp {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsRecurrentCLM T ↔ IsRecurrentCLM S :=
  isRecurrentCLM_iff_of_conjugate (clm_conjugate_comp_iff.mp hconj)

private lemma isSuperRecurrent_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsSuperRecurrent T) :
    IsSuperRecurrent S := by
  rw [isSuperRecurrent_iff_exists] at hT ⊢
  intro V hV ⟨y₀, hy₀⟩
  have hUne : (e ⁻¹' V).Nonempty := ⟨e.symm y₀, by simpa using hy₀⟩
  obtain ⟨c, n, hn, x, hx, hTx⟩ := hT (e ⁻¹' V) (hV.preimage e.continuous) hUne
  refine ⟨c, n, hn, e x, hx, ?_⟩
  rw [conjugate_pow_apply hconj, ← e.map_smul]
  exact hTx

/-- Topological linear conjugacy invariance of `Dynamics.IsSuperRecurrent`. -/
theorem isSuperRecurrent_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) :
    IsSuperRecurrent T ↔ IsSuperRecurrent S :=
  ⟨isSuperRecurrent_of_conjugate hconj, isSuperRecurrent_of_conjugate (conjugate_symm hconj)⟩

/-- Topological linear conjugacy invariance of `Dynamics.IsSuperRecurrent` in composition form. -/
theorem isSuperRecurrent_iff_of_conjugate_comp {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsSuperRecurrent T ↔ IsSuperRecurrent S :=
  isSuperRecurrent_iff_of_conjugate (clm_conjugate_comp_iff.mp hconj)

/-- Topological linear conjugacy transfer of `Dynamics.IsSuperRecurrentVector`. -/
theorem isSuperRecurrentVector_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (x : X) :
    IsSuperRecurrentVector T x ↔ IsSuperRecurrentVector S (e x) := by
  simp only [isSuperRecurrentVector_iff]
  constructor
  · rintro ⟨n, c, hn, hlim⟩
    refine ⟨n, c, hn, ?_⟩
    have hcont : Filter.Tendsto (fun k ↦ e (c k • (T ^ n k) x)) Filter.atTop (nhds (e x)) :=
      e.continuous.continuousAt.tendsto.comp hlim
    refine hcont.congr fun k ↦ ?_
    rw [e.map_smul, conjugate_pow_apply hconj]
  · rintro ⟨n, c, hn, hlim⟩
    refine ⟨n, c, hn, ?_⟩
    have hcont : Filter.Tendsto
        (fun k ↦ e.symm (c k • (S ^ n k) (e x))) Filter.atTop (nhds (e.symm (e x))) :=
      e.symm.continuous.continuousAt.tendsto.comp hlim
    rw [e.symm_apply_apply] at hcont
    refine hcont.congr fun k ↦ ?_
    rw [e.symm.map_smul, conjugate_pow_apply hconj, e.symm_apply_apply]

private lemma isRigidCLM_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsRigidCLM T) :
    IsRigidCLM S := by
  obtain ⟨n, hn, hlim⟩ := isRigidCLM_iff.mp hT
  refine isRigidCLM_iff.mpr ⟨n, hn, fun y ↦ ?_⟩
  have hcont : Filter.Tendsto (fun k ↦ e ((T ^ n k) (e.symm y))) Filter.atTop
      (nhds (e (e.symm y))) :=
    e.continuous.continuousAt.tendsto.comp (hlim (e.symm y))
  rw [e.apply_symm_apply] at hcont
  exact hcont.congr fun k ↦ (conjugate_symm_pow_apply hconj (n k) y).symm

/-- Topological linear conjugacy invariance of `Dynamics.IsRigidCLM`. -/
theorem isRigidCLM_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) :
    IsRigidCLM T ↔ IsRigidCLM S :=
  ⟨isRigidCLM_of_conjugate hconj, isRigidCLM_of_conjugate (conjugate_symm hconj)⟩

/-- Topological linear conjugacy invariance of `Dynamics.IsRigidCLM` in composition form. -/
theorem isRigidCLM_iff_of_conjugate_comp {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsRigidCLM T ↔ IsRigidCLM S :=
  isRigidCLM_iff_of_conjugate (clm_conjugate_comp_iff.mp hconj)

end TopologicalLinearConjugacy

section UniformConjugacy

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma tendsto_opNorm_conj_sub_id_zero {e : X ≃L[𝕜] Y}
    {A : ℕ → X →L[𝕜] X} {B : ℕ → Y →L[𝕜] Y}
    (hAB : ∀ k : ℕ, ∀ y : Y, B k y = e (A k (e.symm y)))
    (hlim : Filter.Tendsto (fun k ↦ ‖A k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ‖B k - ContinuousLinearMap.id 𝕜 Y‖) Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun k ↦
      ‖(e : X →L[𝕜] Y)‖ * ‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using
      ((hlim.const_mul ‖(e : X →L[𝕜] Y)‖).mul_const ‖(e.symm : Y →L[𝕜] X)‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
  have heq : B k - ContinuousLinearMap.id 𝕜 Y =
      (e : X →L[𝕜] Y) ∘L (A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X) := by
    ext y
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hAB k y, e.apply_symm_apply, map_sub]
  rw [heq]
  calc
    ‖(e : X →L[𝕜] Y) ∘L (A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X)‖
      ≤ ‖(e : X →L[𝕜] Y)‖ *
          ‖(A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e : X →L[𝕜] Y)‖ *
          (‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖(e : X →L[𝕜] Y)‖ * ‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖ :=
        (mul_assoc _ _ _).symm

private lemma isUniformlyRigidCLM_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsUniformlyRigidCLM T) :
    IsUniformlyRigidCLM S := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  exact isUniformlyRigidCLM_iff.mpr ⟨n, hn, tendsto_opNorm_conj_sub_id_zero
    (fun k y ↦ conjugate_symm_pow_apply hconj (n k) y) hlim⟩

/-- Topological linear conjugacy invariance of `Dynamics.IsUniformlyRigidCLM`. -/
theorem isUniformlyRigidCLM_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) :
    IsUniformlyRigidCLM T ↔ IsUniformlyRigidCLM S :=
  ⟨isUniformlyRigidCLM_of_conjugate hconj,
    isUniformlyRigidCLM_of_conjugate (conjugate_symm hconj)⟩

/-- Topological linear conjugacy invariance of `Dynamics.IsUniformlyRigidCLM` in composition
form. -/
theorem isUniformlyRigidCLM_iff_of_conjugate_comp {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsUniformlyRigidCLM T ↔ IsUniformlyRigidCLM S :=
  isUniformlyRigidCLM_iff_of_conjugate (clm_conjugate_comp_iff.mp hconj)

end UniformConjugacy

section NonzeroScalarScaling

variable {𝕜 X : Type*} [Field 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousConstSMul 𝕜 X]

private lemma smul_clm_pow_apply (c : 𝕜) (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    ((c • T) ^ n) x = c ^ n • (T ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    conv_rhs => rw [pow_succ', pow_succ', mul_apply_eq_comp]
    rw [ih, smul_apply, map_smul, smul_smul]

private lemma inv_smul_cancel_clm {c : 𝕜} (hc : c ≠ 0) (T : X →L[𝕜] X) :
    c⁻¹ • (c • T) = T := by
  ext x
  simp [inv_smul_smul₀ hc]

private lemma isSuperRecurrent_of_smul {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0)
    (hT : IsSuperRecurrent T) : IsSuperRecurrent (c • T) := by
  rw [isSuperRecurrent_iff_exists] at hT ⊢
  intro U hU hUne
  obtain ⟨a, n, hn, x, hxU, hmem⟩ := hT U hU hUne
  refine ⟨a * (c ^ n)⁻¹, n, hn, x, hxU, ?_⟩
  rw [smul_clm_pow_apply, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc), mul_one]
  exact hmem

/-- Nonzero scalar scaling invariance of `Dynamics.IsSuperRecurrent`. -/
theorem isSuperRecurrent_smul_iff {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) :
    IsSuperRecurrent (c • T) ↔ IsSuperRecurrent T :=
  ⟨fun h ↦ inv_smul_cancel_clm hc T ▸ isSuperRecurrent_of_smul (inv_ne_zero hc) h,
    isSuperRecurrent_of_smul hc⟩

end NonzeroScalarScaling

section ComplexificationTransfer

open TauCeti TauCeti.Complexification

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma complexify_sub_real (R S : X →L[ℝ] X) :
    (R - S).complexify = R.complexify - S.complexify := by
  ext z <;> simp

/-- Rigidity transfers from a real seminormed operator $T$ to its complexification
`T.complexify`. -/
theorem IsRigidCLM.complexify {T : X →L[ℝ] X} (hT : IsRigidCLM T) :
    IsRigidCLM T.complexify := by
  obtain ⟨n, hn, hlim⟩ := isRigidCLM_iff.mp hT
  refine isRigidCLM_iff.mpr ⟨n, hn, fun z ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hre : Filter.Tendsto (fun k ↦ ‖(T ^ n k) z.re - z.re‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim z.re)
  have him : Filter.Tendsto (fun k ↦ ‖(T ^ n k) z.im - z.im‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim z.im)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hre.add him)
  refine (norm_le_norm_re_add_norm_im _).trans_eq ?_
  simp [← ContinuousLinearMap.complexify_pow]

/-- Uniform rigidity transfers from a real seminormed operator $T$ to its complexification
`T.complexify`. -/
theorem IsUniformlyRigidCLM.complexify {T : X →L[ℝ] X} (hT : IsUniformlyRigidCLM T) :
    IsUniformlyRigidCLM T.complexify := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  refine isUniformlyRigidCLM_iff.mpr ⟨n, hn, hlim.congr fun k ↦ ?_⟩
  rw [← ContinuousLinearMap.norm_complexify (T ^ n k - ContinuousLinearMap.id ℝ X),
    complexify_sub_real, ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_id]

end ComplexificationTransfer

section PowerEquivalences

section DownwardGeneral

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

private lemma strictMono_mul_left {m : ℕ → ℕ} (hm : StrictMono m) {p : ℕ} (hp : 1 ≤ p) :
    StrictMono (fun k ↦ p * m k) :=
  fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (hm h) hp

/-- If $T^p$ is rigid for some $p \ge 1$, then $T$ is rigid. -/
theorem isRigidCLM_of_pow {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p) (hTp : IsRigidCLM (T ^ p)) :
    IsRigidCLM T := by
  obtain ⟨m, hm, hlim⟩ := isRigidCLM_iff.mp hTp
  refine isRigidCLM_iff.mpr ⟨fun k ↦ p * m k, strictMono_mul_left hm hp, fun x ↦ ?_⟩
  simpa only [← pow_mul] using hlim x

end DownwardGeneral

section NormedPowers

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma clm_pow_sub_one_apply (A : X →L[𝕜] X) (p : ℕ) (x : X) :
    (A ^ p) x - x = ∑ i ∈ Finset.range p, (A ^ i) (A x - x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [pow_succ, mul_apply_eq_comp, map_sub]
    abel

private lemma clm_pow_sub_one (A : X →L[𝕜] X) (p : ℕ) :
    A ^ p - ContinuousLinearMap.id 𝕜 X =
      (∑ i ∈ Finset.range p, A ^ i) * (A - ContinuousLinearMap.id 𝕜 X) := by
  ext x
  simp only [sub_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp, FunLike.coe_sum,
    Finset.sum_apply]
  exact clm_pow_sub_one_apply A p x

private lemma opNorm_pow_le_of_le {A : X →L[𝕜] X} {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M)
    (i : ℕ) : ‖A ^ i‖ ≤ M ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ i ih =>
    rw [pow_succ, pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ih hA (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) i)

private lemma tendsto_pow_apply_of_bdd {A : ℕ → X →L[𝕜] X}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ A k x) Filter.atTop (nhds x))
    (hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖A k‖ ≤ C) (p : ℕ) (x : X) :
    Filter.Tendsto (fun k ↦ ((A k) ^ p) x) Filter.atTop (nhds x) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hMA : ∀ k : ℕ, ‖A k‖ ≤ M := fun k ↦ (hC k).trans (le_max_left C 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx : Filter.Tendsto (fun k ↦ ‖A k x - x‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim x)
  have hbound : Filter.Tendsto (fun k ↦ ((p : ℝ) * M ^ p) * ‖A k x - x‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hx.const_mul ((p : ℝ) * M ^ p)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
  rw [clm_pow_sub_one_apply]
  calc
    ‖∑ i ∈ Finset.range p, ((A k) ^ i) (A k x - x)‖
      ≤ ∑ i ∈ Finset.range p, ‖((A k) ^ i) (A k x - x)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range p, M ^ p * ‖A k x - x‖ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < p := Finset.mem_range.mp hi
        refine ((A k ^ i).le_opNorm _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (opNorm_pow_le_of_le hM1 (hMA k) i).trans (pow_le_pow_right₀ hM1 hi_lt.le)
    _ = ((p : ℝ) * M ^ p) * ‖A k x - x‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma tendsto_opNorm_pow_sub_id_zero {A : ℕ → X →L[𝕜] X}
    (hlim : Filter.Tendsto (fun k ↦ ‖A k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0))
    (p : ℕ) :
    Filter.Tendsto (fun k ↦ ‖A k ^ p - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0) := by
  have hsub_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖A k - ContinuousLinearMap.id 𝕜 X‖ ≤ C := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k ↦ max ‖A k - ContinuousLinearMap.id 𝕜 X‖ 1), fun k ↦ ?_⟩
    rcases le_or_gt N k with hk | hk
    · have hk1 : ‖A k - ContinuousLinearMap.id 𝕜 X‖ ≤ 1 := by
        have hdist := (hN k hk).le
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hdist
      exact hk1.trans ((le_max_right _ 1).trans (Finset.le_sup' (fun j ↦
        max ‖A j - ContinuousLinearMap.id 𝕜 X‖ 1) (Finset.mem_range.mpr (Nat.succ_pos N))))
    · exact (le_max_left _ 1).trans (Finset.le_sup' (fun j ↦
        max ‖A j - ContinuousLinearMap.id 𝕜 X‖ 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
  obtain ⟨C, hC⟩ := hsub_bdd
  let M : ℝ := max (C + ‖ContinuousLinearMap.id 𝕜 X‖) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hMA : ∀ k : ℕ, ‖A k‖ ≤ M := fun k ↦ by
    have htri : ‖A k‖ ≤ ‖A k - ContinuousLinearMap.id 𝕜 X‖ + ‖ContinuousLinearMap.id 𝕜 X‖ :=
      (norm_le_norm_sub_add (A k) (ContinuousLinearMap.id 𝕜 X))
    exact htri.trans ((add_le_add_left (hC k) _).trans (le_max_left _ 1))
  have hbound : Filter.Tendsto
      (fun k ↦ ((p : ℝ) * M ^ p) * ‖A k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hlim.const_mul ((p : ℝ) * M ^ p)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
  rw [clm_pow_sub_one]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖∑ i ∈ Finset.range p, A k ^ i‖ ≤ ∑ i ∈ Finset.range p, ‖A k ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range p, M ^ p := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact (opNorm_pow_le_of_le hM1 (hMA k) i).trans
          (pow_le_pow_right₀ hM1 (Finset.mem_range.mp hi).le)
    _ = (p : ℝ) * M ^ p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If $T$ has a rigid sequence $(n_k)$ whose operator powers `T ^ n k` are uniformly bounded in
operator norm, then $T^p$ is rigid for every $p \in \mathbb{N}$ (without requiring completeness of
$X$). -/
theorem IsRigidCLM.pow_of_bdd {T : X →L[𝕜] X} {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ (T ^ n k) x) Filter.atTop (nhds x))
    (hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖T ^ n k‖ ≤ C) (p : ℕ) :
    IsRigidCLM (T ^ p) := by
  refine isRigidCLM_iff.mpr ⟨n, hn, fun x ↦ ?_⟩
  have hp_lim := tendsto_pow_apply_of_bdd hlim hbdd p x
  exact hp_lim.congr fun k ↦ by rw [← pow_mul, mul_comm, pow_mul]

/-- Every power $T^p$ ($p \in \mathbb{N}$) of a uniformly rigid operator $T$ is uniformly rigid. -/
theorem IsUniformlyRigidCLM.pow {T : X →L[𝕜] X} (hT : IsUniformlyRigidCLM T) (p : ℕ) :
    IsUniformlyRigidCLM (T ^ p) := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  refine isUniformlyRigidCLM_iff.mpr ⟨n, hn, ?_⟩
  refine (tendsto_opNorm_pow_sub_id_zero hlim p).congr fun k ↦ ?_
  rw [← pow_mul, mul_comm (n k) p, pow_mul]

/-- If $T^p$ is uniformly rigid for some $p \ge 1$, then $T$ is uniformly rigid. -/
theorem isUniformlyRigidCLM_of_pow {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p)
    (hTp : IsUniformlyRigidCLM (T ^ p)) : IsUniformlyRigidCLM T := by
  obtain ⟨m, hm, hlim⟩ := isUniformlyRigidCLM_iff.mp hTp
  refine isUniformlyRigidCLM_iff.mpr ⟨fun k ↦ p * m k, strictMono_mul_left hm hp, ?_⟩
  exact hlim.congr fun k ↦ by rw [← pow_mul]

/-- For every $p \ge 1$, $T^p$ is uniformly rigid if and only if $T$ is uniformly rigid. -/
theorem isUniformlyRigidCLM_pow_iff {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p) :
    IsUniformlyRigidCLM (T ^ p) ↔ IsUniformlyRigidCLM T :=
  ⟨isUniformlyRigidCLM_of_pow hp, fun hT ↦ hT.pow p⟩

/-- An operator $T$ is uniformly rigid if and only if $T^p$ is uniformly rigid for all
$p \ge 2$. -/
theorem isUniformlyRigidCLM_iff_forall_pow (T : X →L[𝕜] X) :
    IsUniformlyRigidCLM T ↔ ∀ p : ℕ, 2 ≤ p → IsUniformlyRigidCLM (T ^ p) :=
  ⟨fun hT p _ ↦ hT.pow p,
    fun h ↦ isUniformlyRigidCLM_of_pow (by decide : 1 ≤ 2) (h 2 le_rfl)⟩

end NormedPowers

section BanachPowers

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma exists_opNorm_le_of_tendsto {A : ℕ → X →L[𝕜] X}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ A k x) Filter.atTop (nhds x)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖A k‖ ≤ C := by
  refine banach_steinhaus fun x ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hlim x).norm) 1 zero_lt_one
  refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ max ‖A k x‖ (‖x‖ + 1)), fun k ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · have hle : ‖A k x‖ ≤ ‖x‖ + 1 := by
      have hdist := (hN k hk).le
      rw [Real.dist_eq] at hdist
      linarith [(abs_le.mp hdist).2]
    exact hle.trans ((le_max_right _ _).trans (Finset.le_sup' (fun j ↦ max ‖A j x‖ (‖x‖ + 1))
      (Finset.mem_range.mpr (Nat.succ_pos N))))
  · exact (le_max_left _ _).trans (Finset.le_sup' (fun j ↦ max ‖A j x‖ (‖x‖ + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))

/-- On a Banach space $X$, every power $T^p$ ($p \in \mathbb{N}$) of a rigid continuous linear
operator $T$ is rigid (via Banach--Steinhaus uniform boundedness). -/
theorem IsRigidCLM.pow {T : X →L[𝕜] X} (hT : IsRigidCLM T) (p : ℕ) :
    IsRigidCLM (T ^ p) := by
  obtain ⟨n, hn, hlim⟩ := isRigidCLM_iff.mp hT
  exact IsRigidCLM.pow_of_bdd hn hlim (exists_opNorm_le_of_tendsto hlim) p

/-- On a Banach space $X$, $T^p$ is rigid if and only if $T$ is rigid for every $p \ge 1$. -/
theorem isRigidCLM_pow_iff {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p) :
    IsRigidCLM (T ^ p) ↔ IsRigidCLM T :=
  ⟨isRigidCLM_of_pow hp, fun hT ↦ hT.pow p⟩

/-- On a Banach space $X$, an operator $T$ is rigid if and only if $T^p$ is rigid for all
$p \ge 2$. -/
theorem isRigidCLM_iff_forall_pow (T : X →L[𝕜] X) :
    IsRigidCLM T ↔ ∀ p : ℕ, 2 ≤ p → IsRigidCLM (T ^ p) :=
  ⟨fun hT p _ ↦ hT.pow p, fun h ↦ isRigidCLM_of_pow (by decide : 1 ≤ 2) (h 2 le_rfl)⟩

end BanachPowers

end PowerEquivalences

section Witnesses

private noncomputable def twoSmulIdWitness : ℝ →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma isSuperRecurrent_twoSmulIdWitness :
    IsSuperRecurrent twoSmulIdWitness := by
  rw [isSuperRecurrent_iff_exists]
  intro U _ ⟨u, huU⟩
  refine ⟨(2 : ℝ)⁻¹, 1, le_rfl, u, huU, ?_⟩
  simpa [twoSmulIdWitness] using huU

private noncomputable def shearProdEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv p := Prod.ext (by dsimp; ring) rfl
  map_add' p q := Prod.ext (by dsimp; ring) rfl
  map_smul' r p := Prod.ext (by simp; ring) rfl
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

private noncomputable def negIdProd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  -ContinuousLinearMap.id ℝ (ℝ × ℝ)

private noncomputable def shearConjNegIdProd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (shearProdEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L negIdProd ∘L
    (shearProdEquiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))

private lemma isUniformlyRigidCLM_negIdProd : IsUniformlyRigidCLM negIdProd := by
  rw [isUniformlyRigidCLM_iff]
  refine ⟨fun k ↦ 2 * k, fun _ _ (h : _ < _) ↦ by dsimp only; omega, ?_⟩
  have hpow : ∀ k : ℕ, negIdProd ^ (2 * k) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun k ↦ by
    have hsq : negIdProd ^ 2 = (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [negIdProd, sq]
    rw [pow_mul, hsq, one_pow]
    rfl
  exact tendsto_const_nhds.congr fun k ↦ by simp only [hpow k, sub_self, norm_zero]

/-- Nontrivial witness for topological linear conjugacy invariance on $\mathbb{R} \times
\mathbb{R}$: conjugating `-id` by the shear `(x, y) ↦ (x + y, y)` preserves uniform rigidity,
rigidity, recurrence, and super-recurrence. -/
theorem exists_nontrivial_rigidity_conjugate_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (e : X ≃L[ℝ] X) (T S : X →L[ℝ] X),
      (∀ x : X, S (e x) = e (T x)) ∧
        IsUniformlyRigidCLM S ∧ IsRigidCLM S ∧ IsRecurrentCLM S ∧
        IsSuperRecurrent S := by
  have hconj : ∀ x : ℝ × ℝ, shearConjNegIdProd (shearProdEquiv x) = shearProdEquiv (negIdProd x) :=
    fun x ↦ by simp [shearConjNegIdProd]
  have hS_ur : IsUniformlyRigidCLM shearConjNegIdProd :=
    (isUniformlyRigidCLM_iff_of_conjugate hconj).mp isUniformlyRigidCLM_negIdProd
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, shearProdEquiv, negIdProd,
    shearConjNegIdProd, hconj, hS_ur, hS_ur.isRigidCLM, hS_ur.isRigidCLM.isRecurrentCLM,
    hS_ur.isRigidCLM.isRecurrentCLM.isSuperRecurrent⟩

/-- Nontrivial witness for nonzero scalar scaling invariance: `(-3) • (2 • id)` on $\mathbb{R}$
is super-recurrent, whereas `0 • (2 • id) = 0` is not super-recurrent. -/
theorem exists_nontrivial_rigidity_smul_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X),
      IsSuperRecurrent ((-3 : ℝ) • T) ∧ ¬ IsSuperRecurrent ((0 : ℝ) • T) := by
  have hsrec : IsSuperRecurrent ((-3 : ℝ) • twoSmulIdWitness) :=
    (isSuperRecurrent_smul_iff (by norm_num : (-3 : ℝ) ≠ 0)).mpr
      isSuperRecurrent_twoSmulIdWitness
  have hnot : ¬ IsSuperRecurrent ((0 : ℝ) • twoSmulIdWitness) := by
    rw [zero_smul, isSuperRecurrent_iff_exists]
    push Not
    refine ⟨Set.Ioo (1 : ℝ) 2, isOpen_Ioo, ⟨3 / 2, by norm_num⟩, fun c n hn x _ ↦ ?_⟩
    have hpow : ((0 : ℝ →L[ℝ] ℝ) ^ n) x = 0 := by
      rw [zero_pow (by omega : n ≠ 0), zero_apply]
    simp only [hpow, smul_zero, Set.mem_Ioo]
    norm_num
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, twoSmulIdWitness, hsrec, hnot⟩

/-- Nontrivial witness for complexification transfer: `negIdProd.complexify` on
`Complexification (ℝ × ℝ)` is uniformly rigid and rigid. -/
theorem exists_nontrivial_rigidity_complexify_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X),
      T ≠ ContinuousLinearMap.id ℝ X ∧
        IsUniformlyRigidCLM T.complexify ∧ IsRigidCLM T.complexify :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, negIdProd,
    fun hid ↦ by
      have h1 := DFunLike.congr_fun hid (1, 0)
      simp [negIdProd] at h1
      norm_num at h1,
    isUniformlyRigidCLM_negIdProd.complexify,
    isUniformlyRigidCLM_negIdProd.isRigidCLM.complexify⟩

/-- Nontrivial witness for power equivalences: `negIdProd` on $\mathbb{R} \times \mathbb{R}$ is
distinct from `0` and `id`, while `negIdProd ^ p` retains rigidity and uniform rigidity for all
`p : ℕ`. -/
theorem exists_nontrivial_rigidity_pow_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (U : X →L[ℝ] X),
      U ≠ 0 ∧ U ≠ ContinuousLinearMap.id ℝ X ∧
        ∀ p : ℕ, IsRigidCLM (U ^ p) ∧ IsUniformlyRigidCLM (U ^ p) :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, negIdProd,
    fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 (1, 0)
      simp [negIdProd] at h1,
    fun hid ↦ by
      have h1 := DFunLike.congr_fun hid (1, 0)
      simp [negIdProd] at h1
      norm_num at h1,
    fun p ↦ ⟨isUniformlyRigidCLM_negIdProd.isRigidCLM.pow p,
      isUniformlyRigidCLM_negIdProd.pow p⟩⟩

end Witnesses

end Dynamics
