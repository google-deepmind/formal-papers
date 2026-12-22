module

public import PaperLib.Analysis.InnerProductSpace.OperatorMean.VigierParallelSum
public import TauCeti.Analysis.Normed.Lp.ProdLp

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Axiomatic Kubo–Ando Operator Connections and Means, Canonical Means, and Indefinite Bounds

Axiomatic Kubo–Ando operator connections and means over `RCLike 𝕜` (`ℝ` or `ℂ`) under standard Lean
axioms: universe-polymorphic `KuboAndoConnection` and `KuboAndoMean` with congruence invariance,
positive homogeneity, isometric covariance, idempotence, direct-sum compatibility, superadditivity,
and concavity; canonical arithmetic, parallel-sum, and harmonic operator means; the universal
harmonic–arithmetic sandwich `A ! B ≤ A σ B ≤ A ∇_{1/2} B` for symmetric means; and a `2 × 2`
indefinite counterexample showing `± X ≤ A, B` does not imply `X ≤ harmonicMean A B`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

universe v u

namespace ContinuousLinearMap

/-! ### Part A: Axiomatic Kubo–Ando Operator Connections and Operator Means -/

/-- **Kubo–Ando operator connection** over `𝕜` (`[RCLike 𝕜]`) on complete Hilbert spaces in
`Type w`: positivity-preserving, jointly monotone, satisfying the rectangular transformer inequality
and downward SOT continuity. -/
structure KuboAndoConnection.{w, w'} (𝕜 : Type w') [RCLike 𝕜] : Type (max w' (w + 1)) where
  /-- Binary operation on bounded linear operators on any complete Hilbert space in `Type w`. -/
  op : ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E],
    (E →L[𝕜] E) → (E →L[𝕜] E) → (E →L[𝕜] E)
  /-- Positivity preservation on the positive operator cone. -/
  op_nonneg : ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A B : E →L[𝕜] E}, 0 ≤ A → 0 ≤ B → 0 ≤ op A B
  /-- Joint Loewner monotonicity on the positive operator cone. -/
  mono : ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A₁ A₂ B₁ B₂ : E →L[𝕜] E}, 0 ≤ A₁ → 0 ≤ B₁ → A₁ ≤ A₂ → B₁ ≤ B₂ → op A₁ B₁ ≤ op A₂ B₂
  /-- Rectangular transformer inequality across complete Hilbert spaces in `Type w`. -/
  transformer_le : ∀ {E₁ E₂ : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (C : E₁ →L[𝕜] E₂) {A B : E₂ →L[𝕜] E₂},
    0 ≤ A → 0 ≤ B → C† ∘L op A B ∘L C ≤ op (C† ∘L A ∘L C) (C† ∘L B ∘L C)
  /-- Downward strong-operator continuity along decreasing sequences in the positive cone. -/
  tendsto_of_antitone : ∀ {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A B : ℕ → E →L[𝕜] E} {A₀ B₀ : E →L[𝕜] E},
    Antitone A → Antitone B → 0 ≤ A₀ → 0 ≤ B₀ → (∀ n, A₀ ≤ A n) → (∀ n, B₀ ≤ B n) →
    (∀ x : E, Filter.Tendsto (fun n ↦ A n x) Filter.atTop (nhds (A₀ x))) →
    (∀ x : E, Filter.Tendsto (fun n ↦ B n x) Filter.atTop (nhds (B₀ x))) →
    ∀ x : E, Filter.Tendsto (fun n ↦ op (A n) (B n) x) Filter.atTop (nhds (op A₀ B₀ x))

/-- **Kubo–Ando operator mean** over `𝕜`: a connection normalized by `op 1 1 = 1`. -/
structure KuboAndoMean.{w, w'} (𝕜 : Type w') [RCLike 𝕜] : Type (max w' (w + 1)) extends
    KuboAndoConnection.{w, w'} 𝕜 where
  /-- Identity normalization on every complete Hilbert space in `Type w`. -/
  op_one : ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E],
    op (1 : E →L[𝕜] E) 1 = 1

attribute [simp] KuboAndoMean.op_one

section BasicAPI
variable {𝕜 : Type u} [RCLike 𝕜]

/-- Two Kubo–Ando operator connections are equal if their underlying binary operations agree. -/
@[ext] theorem KuboAndoConnection.ext {σ₁ σ₂ : KuboAndoConnection.{v, u} 𝕜}
    (h : ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      (A B : E →L[𝕜] E), σ₁.op A B = σ₂.op A B) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr; funext E _ _ _ A B; exact h A B

/-- Two Kubo–Ando operator means are equal if their underlying binary operations agree. -/
@[ext] theorem KuboAndoMean.ext {σ₁ σ₂ : KuboAndoMean.{v, u} 𝕜}
    (h : ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      (A B : E →L[𝕜] E), σ₁.op A B = σ₂.op A B) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr; exact KuboAndoConnection.ext h

/-- A Kubo–Ando operator connection `σ` is **symmetric** if `σ.op A B = σ.op B A` for `0 ≤ A, B`. -/
def KuboAndoConnection.IsSymmetric (σ : KuboAndoConnection.{v, u} 𝕜) : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A B : E →L[𝕜] E}, 0 ≤ A → 0 ≤ B → σ.op A B = σ.op B A

/-- Definitional characterization of `KuboAndoConnection.IsSymmetric`. -/
theorem KuboAndoConnection.isSymmetric_def (σ : KuboAndoConnection.{v, u} 𝕜) :
    σ.IsSymmetric ↔ ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      {A B : E →L[𝕜] E}, 0 ≤ A → 0 ≤ B → σ.op A B = σ.op B A := by rfl

/-- Symmetry swaps positive arguments of a Kubo–Ando operator connection. -/
theorem KuboAndoConnection.IsSymmetric.op_comm {σ : KuboAndoConnection.{v, u} 𝕜}
    (hσ : σ.IsSymmetric) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : σ.op A B = σ.op B A := hσ hA hB

/-- A Kubo–Ando operator mean is **symmetric** if its underlying connection is symmetric. -/
def KuboAndoMean.IsSymmetric (σ : KuboAndoMean.{v, u} 𝕜) : Prop :=
  σ.toKuboAndoConnection.IsSymmetric

/-- `KuboAndoMean.IsSymmetric` unfolds to symmetry of the underlying connection. -/
@[simp] theorem KuboAndoMean.isSymmetric_iff (σ : KuboAndoMean.{v, u} 𝕜) :
    σ.IsSymmetric ↔ σ.toKuboAndoConnection.IsSymmetric := by rfl

/-- Explicit quantifier characterization of `KuboAndoMean.IsSymmetric`. -/
theorem KuboAndoMean.isSymmetric_def (σ : KuboAndoMean.{v, u} 𝕜) :
    σ.IsSymmetric ↔ ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      {A B : E →L[𝕜] E}, 0 ≤ A → 0 ≤ B → σ.op A B = σ.op B A := by rfl

/-- Symmetry swaps positive arguments of a Kubo–Ando operator mean. -/
theorem KuboAndoMean.IsSymmetric.op_comm {σ : KuboAndoMean.{v, u} 𝕜}
    (hσ : σ.IsSymmetric) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : σ.op A B = σ.op B A := hσ hA hB

/-- For `0 ≤ A` and `0 ≤ B`, `σ.op A B` is self-adjoint. -/
theorem KuboAndoConnection.isSelfAdjoint_op (σ : KuboAndoConnection.{v, u} 𝕜)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : IsSelfAdjoint (σ.op A B) :=
  (nonneg_iff_isPositive.mp (σ.op_nonneg hA hB)).isSelfAdjoint
end BasicAPI

section Helpers
variable {𝕜 : Type u} [RCLike 𝕜]

private lemma one_nonneg_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    (0 : E →L[𝕜] E) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one

private lemma adjoint_one_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] : (1 : E →L[𝕜] E)† = 1 :=
  (isPositive_one (𝕜 := 𝕜) (E := E)).isSelfAdjoint.adjoint_eq

private lemma conj_nonneg {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (C : E₁ →L[𝕜] E₂) {A : E₂ →L[𝕜] E₂} (hA : 0 ≤ A) : 0 ≤ C† ∘L A ∘L C := by
  simpa only [comp_zero, zero_comp] using conj_le_conj_of_le hA C

private lemma ofReal_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {c : ℝ} (hc : 0 ≤ c) {A : E →L[𝕜] E} (hA : 0 ≤ A) : 0 ≤ (c : 𝕜) • A :=
  nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))

private lemma ofReal_smul_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {c : ℝ} (hc : 0 ≤ c) {S T : E →L[𝕜] E} (hST : S ≤ T) : (c : 𝕜) • S ≤ (c : 𝕜) • T := by
  rw [le_def, ← smul_sub]; exact (le_def.mp hST).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc)

private lemma ofReal_eq_of_smul_one_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Nontrivial E] {a b : ℝ} (h : (a : 𝕜) • (1 : E →L[𝕜] E) = (b : 𝕜) • 1) : a = b := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_eq := DFunLike.congr_fun h x; simp only [smul_apply, one_apply_eq_self] at hx_eq
  have hsub : ((a - b : ℝ) : 𝕜) • x = 0 := by rw [RCLike.ofReal_sub, sub_smul, sub_eq_zero, hx_eq]
  exact sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx))

private lemma isStrictlyPositive_ofReal_smul_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive ((ε : 𝕜) • (1 : E →L[𝕜] E)) := by
  have hpos := isPositive_one (𝕜 := 𝕜) (E := E) |>.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.le)
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hpos.isSelfAdjoint, ε, hε, fun x ↦ ?_⟩
  rw [smul_apply, one_apply_eq_self, inner_smul_right, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma isStrictlyPositive_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {c : ℝ} (hc : 0 < c) {A : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) : IsStrictlyPositive ((c : 𝕜) • A) := by
  obtain ⟨_, δ, hδ, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  have hsa := (nonneg_iff_isPositive.mp (ofReal_smul_nonneg hc.le hA.nonneg)).isSelfAdjoint
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hsa, c * δ, mul_pos hc hδ, fun x ↦ ?_⟩
  rw [smul_apply, inner_smul_right, RCLike.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcoer x) hc.le

private lemma ringInverse_ringInverse_of_isUnit {R : Type*} [Ring R] {a : R} (ha : IsUnit a) :
    Ring.inverse (Ring.inverse a) = a := by
  have hainv : IsUnit (Ring.inverse a) := by
    obtain ⟨u, rfl⟩ := ha; rw [Ring.inverse_unit]; exact Units.isUnit u⁻¹
  calc Ring.inverse (Ring.inverse a)
      = (Ring.inverse (Ring.inverse a) * Ring.inverse a) * a := by
          rw [mul_assoc, Ring.inverse_mul_cancel a ha, mul_one]
    _ = a := by rw [Ring.inverse_mul_cancel _ hainv, one_mul]

private lemma ringInverse_ofReal_smul_of_isUnit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {c : ℝ} (hc : c ≠ 0) {A : E →L[𝕜] E} (hA : IsUnit A) :
    Ring.inverse ((c : 𝕜) • A) = ((c⁻¹ : ℝ) : 𝕜) • Ring.inverse A := by
  set Q : E →L[𝕜] E := ((c⁻¹ : ℝ) : 𝕜) • Ring.inverse A
  have hmul : ((c : 𝕜) • A) * Q = 1 := by
    simp only [Q, smul_mul_smul_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc,
      RCLike.ofReal_one, one_smul, Ring.mul_inverse_cancel A hA]
  have hmul' : Q * ((c : 𝕜) • A) = 1 := by
    simp only [Q, smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc,
      RCLike.ofReal_one, one_smul, Ring.inverse_mul_cancel A hA]
  have hunit : IsUnit ((c : 𝕜) • A) := ⟨⟨(c : 𝕜) • A, Q, hmul, hmul'⟩, rfl⟩
  calc Ring.inverse ((c : 𝕜) • A)
      = (Ring.inverse ((c : 𝕜) • A) * ((c : 𝕜) • A)) * Q := by rw [mul_assoc, hmul, mul_one]
    _ = Q := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]

private lemma perturbation_seq_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    let seq : ℕ → E →L[𝕜] E := fun n ↦ A + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1
    Antitone seq ∧ (∀ n, A ≤ seq n) ∧ (∀ n, IsStrictlyPositive (seq n)) ∧
      (∀ x : E, Filter.Tendsto (fun n ↦ seq n x) Filter.atTop (nhds (A x))) := by
  intro seq
  refine ⟨fun m n hmn ↦ ?_, fun _ ↦ le_add_of_nonneg_right
    (ofReal_smul_nonneg (by positivity) one_nonneg_clm), fun _ ↦ isStrictlyPositive_nonneg_add hA
    (isStrictlyPositive_ofReal_smul_one (by positivity)), fun x ↦ ?_⟩
  · have hle : (n + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rw [le_def, show seq m - seq n = (((m + 1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1 by
      simp only [seq, RCLike.ofReal_sub, sub_smul]; abel]
    exact isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hle))
  · have hc : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜))
        Filter.atTop (nhds (0 : 𝕜)) := by
      have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ))
          Filter.atTop (nhds (0 : ℝ)) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [Function.comp_def, RCLike.ofReal_zero] using
        RCLike.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [seq, add_apply, smul_apply, one_apply_eq_self, zero_smul, add_zero] using
      tendsto_const_nhds.add (hc.smul_const x)

private lemma comp_eq_zero_of_nonneg_of_adjoint_comp_eq_zero
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {W : E₂ →L[𝕜] E₂} (hW : 0 ≤ W) {Q : E₁ →L[𝕜] E₂} (hQ : Q† ∘L W ∘L Q = 0) : W ∘L Q = 0 := by
  have hW_bound : ∀ y : E₂, RCLike.re ⟪W y, y⟫_𝕜 ≤ ‖W‖ * ‖y‖ ^ 2 := fun y ↦
    (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (W.le_opNorm y) (norm_nonneg y)).trans_eq (by ring)
  ext x; simp only [comp_apply, zero_apply]
  have hsq := norm_apply_sq_le_mul_re_inner_of_le_smul_one hW hW_bound (Q x)
  have hx : (Q†) (W (Q x)) = 0 := by
    simpa only [comp_apply, zero_apply] using DFunLike.congr_fun hQ x
  have hre0 : RCLike.re ⟪W (Q x), Q x⟫_𝕜 = 0 := by
    rw [← adjoint_inner_left Q x (W (Q x)), hx, inner_zero_left, map_zero]
  rw [hre0, mul_zero] at hsq
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (W (Q x))])

private lemma blockOp_diag_nonneg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A₁ : E₁ →L[𝕜] E₁} {A₂ : E₂ →L[𝕜] E₂} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    0 ≤ blockOp A₁ (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) A₂ := by
  rw [show (0 : E₂ →L[𝕜] E₁) = (0 : E₁ →L[𝕜] E₂)† by rw [map_zero]]
  refine (blockOp_nonneg_iff_norm_inner_sq_le hA₁ hA₂ 0).mpr fun x y ↦ ?_
  simp only [zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact mul_nonneg ((nonneg_iff_isPositive.mp hA₁).re_inner_nonneg_left x)
    ((nonneg_iff_isPositive.mp hA₂).re_inner_nonneg_left y)

private lemma eq_zero_of_neg_eq_self {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {T : F₁ →L[𝕜] F₂} (hT : -T = T) : T = 0 :=
  (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr hT)).resolve_left
    (two_ne_zero' 𝕜)
end Helpers

section StructuralProperties
variable {𝕜 : Type u} [RCLike 𝕜] {E E₁ E₂ : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

private lemma comp_op_comp_eq_of_left_right_inv (σ : KuboAndoConnection.{v, u} 𝕜)
    (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₁) (hDC : D ∘L C = .id 𝕜 E₁) (hCD : C ∘L D = .id 𝕜 E₂)
    {X Y : E₂ →L[𝕜] E₂} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C† ∘L σ.op X Y ∘L C = σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) := by
  refine le_antisymm (σ.transformer_le C hX hY) ?_
  have hD := σ.transformer_le D (conj_nonneg C hX) (conj_nonneg C hY)
  have hcancel (T : E₂ →L[𝕜] E₂) : D† ∘L (C† ∘L T ∘L C) ∘L D = T := by
    calc D† ∘L (C† ∘L T ∘L C) ∘L D
        = (C ∘L D)† ∘L T ∘L (C ∘L D) := by rw [adjoint_comp]; simp only [comp_assoc]
      _ = T := by rw [hCD, ← one_def, adjoint_one_clm, one_def, id_comp, comp_id]
  rw [hcancel X, hcancel Y] at hD; have hconj := conj_le_conj_of_le hD C
  have hlhs : C† ∘L (D† ∘L σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) ∘L D) ∘L C =
      σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) := by
    calc C† ∘L (D† ∘L σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) ∘L D) ∘L C
        = (D ∘L C)† ∘L σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) ∘L (D ∘L C) := by
            rw [adjoint_comp]; simp only [comp_assoc]
      _ = σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) := by
            rw [hDC, ← one_def, adjoint_one_clm, one_def, id_comp, comp_id]
  rwa [hlhs] at hconj

/-- **Rectangular congruence invariance** for a continuous linear equivalence `e : E₁ ≃L[𝕜] E₂`. -/
theorem KuboAndoConnection.comp_op_comp_eq_of_continuousLinearEquiv
    (σ : KuboAndoConnection.{v, u} 𝕜) (e : E₁ ≃L[𝕜] E₂) {X Y : E₂ →L[𝕜] E₂} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) : (e : E₁ →L[𝕜] E₂)† ∘L σ.op X Y ∘L (e : E₁ →L[𝕜] E₂) =
      σ.op ((e : E₁ →L[𝕜] E₂)† ∘L X ∘L (e : E₁ →L[𝕜] E₂))
        ((e : E₁ →L[𝕜] E₂)† ∘L Y ∘L (e : E₁ →L[𝕜] E₂)) :=
  comp_op_comp_eq_of_left_right_inv σ (e : E₁ →L[𝕜] E₂) (e.symm : E₂ →L[𝕜] E₁)
    (by ext x; exact e.symm_apply_apply x) (by ext y; exact e.apply_symm_apply y) hX hY

/-- **Unitary / isometric equivalence congruence invariance** for `e : E₁ ≃ₗᵢ[𝕜] E₂`. -/
theorem KuboAndoConnection.comp_op_comp_eq_of_linearIsometryEquiv
    (σ : KuboAndoConnection.{v, u} 𝕜) (e : E₁ ≃ₗᵢ[𝕜] E₂) {X Y : E₂ →L[𝕜] E₂} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) : (e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂)† ∘L σ.op X Y ∘L
        (e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂) =
      σ.op ((e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂)† ∘L X ∘L
          (e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂))
        ((e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂)† ∘L Y ∘L
          (e.toContinuousLinearEquiv : E₁ →L[𝕜] E₂)) :=
  σ.comp_op_comp_eq_of_continuousLinearEquiv e.toContinuousLinearEquiv hX hY

/-- **Endomorphism congruence invariance** for an invertible operator `C : E →L[𝕜] E`. -/
theorem KuboAndoConnection.comp_op_comp_eq_of_isUnit (σ : KuboAndoConnection.{v, u} 𝕜)
    {C X Y : E →L[𝕜] E} (hC : IsUnit C) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C† ∘L σ.op X Y ∘L C = σ.op (C† ∘L X ∘L C) (C† ∘L Y ∘L C) :=
  comp_op_comp_eq_of_left_right_inv σ C (↑hC.unit⁻¹)
    (Units.inv_mul hC.unit) (Units.mul_inv hC.unit) hX hY

private lemma op_smul_ofReal_pos (σ : KuboAndoConnection.{v, u} 𝕜) {c : ℝ} (hc : 0 < c)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    σ.op ((c : 𝕜) • A) ((c : 𝕜) • B) = (c : 𝕜) • σ.op A B := by
  set r : ℝ := Real.sqrt c; have hr : 0 < r := Real.sqrt_pos.mpr hc
  let C : E →L[𝕜] E := (r : 𝕜) • 1; let D : E →L[𝕜] E := ((r⁻¹ : ℝ) : 𝕜) • 1
  have hCD : C * D = 1 := by
    simp only [C, D, smul_mul_smul_comm, mul_one, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr.ne',
      RCLike.ofReal_one, one_smul]
  have hDC : D * C = 1 := by
    simp only [C, D, smul_mul_smul_comm, mul_one, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne',
      RCLike.ofReal_one, one_smul]
  have hCad : C† = C := by
    change star ((r : 𝕜) • (1 : E →L[𝕜] E)) = (r : 𝕜) • 1
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
  have hconj (T : E →L[𝕜] E) : C† ∘L T ∘L C = (c : 𝕜) • T := by
    rw [hCad]; change ((r : 𝕜) • (1 : E →L[𝕜] E)) * (T * ((r : 𝕜) • 1)) = (c : 𝕜) • T
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt hc.le]
  have heq := σ.comp_op_comp_eq_of_isUnit ⟨⟨C, D, hCD, hDC⟩, rfl⟩ hA hB
  rwa [hconj, hconj, hconj, eq_comm] at heq

/-- **Zero preservation:** every Kubo–Ando operator connection satisfies `σ.op 0 0 = 0`. -/
@[simp] theorem KuboAndoConnection.op_zero_zero (σ : KuboAndoConnection.{v, u} 𝕜) :
    σ.op (0 : E →L[𝕜] E) 0 = 0 := by
  have h2 := op_smul_ofReal_pos σ (by norm_num : (0 : ℝ) < 2)
    (le_rfl : (0 : E →L[𝕜] E) ≤ 0) (le_rfl : (0 : E →L[𝕜] E) ≤ 0)
  rw [smul_zero, RCLike.ofReal_ofNat, two_smul] at h2
  calc σ.op (0 : E →L[𝕜] E) 0
      = (σ.op 0 0 + σ.op 0 0) - σ.op 0 0 := (add_sub_cancel_right _ _).symm
    _ = 0 := by rw [← h2, sub_self]

/-- **Positive `RCLike`-cast homogeneity** of a Kubo–Ando operator connection. -/
theorem KuboAndoConnection.op_smul_ofReal (σ : KuboAndoConnection.{v, u} 𝕜) {c : ℝ} (hc : 0 ≤ c)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    σ.op ((c : 𝕜) • A) ((c : 𝕜) • B) = (c : 𝕜) • σ.op A B := by
  rcases hc.eq_or_lt with rfl | hcpos; · simp
  exact op_smul_ofReal_pos σ hcpos hA hB

/-- **Positive real homogeneity** of a Kubo–Ando operator connection over an `ℝ`-algebra. -/
theorem KuboAndoConnection.op_smul (σ : KuboAndoConnection.{v, u} 𝕜)
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {c : ℝ} (hc : 0 ≤ c)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : σ.op (c • A) (c • B) = c • σ.op A B := by
  have hsmul (T : E →L[𝕜] E) : c • T = (c : 𝕜) • T := by
    rw [← IsScalarTower.algebraMap_smul 𝕜 c T, RCLike.algebraMap_eq_ofReal]
  rw [hsmul A, hsmul B, hsmul (σ.op A B)]; exact σ.op_smul_ofReal hc hA hB

/-- **Isometric embedding covariance** for any isometry `V : E₁ →L[𝕜] E₂` (`V† ∘L V = 1`). -/
theorem KuboAndoConnection.op_conj_of_adjoint_comp_eq_one (σ : KuboAndoConnection.{v, u} 𝕜)
    {V : E₁ →L[𝕜] E₂} (hV : V† ∘L V = 1) {A B : E₁ →L[𝕜] E₁} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    σ.op (V ∘L A ∘L V†) (V ∘L B ∘L V†) = V ∘L σ.op A B ∘L V† := by
  have hVAV : 0 ≤ V ∘L A ∘L V† := by simpa only [adjoint_adjoint] using conj_nonneg (V†) hA
  have hVBV : 0 ≤ V ∘L B ∘L V† := by simpa only [adjoint_adjoint] using conj_nonneg (V†) hB
  set W : E₂ →L[𝕜] E₂ := σ.op (V ∘L A ∘L V†) (V ∘L B ∘L V†)
  have hW : 0 ≤ W := σ.op_nonneg hVAV hVBV
  have hWsa : IsSelfAdjoint W := (nonneg_iff_isPositive.mp hW).isSelfAdjoint
  refine le_antisymm ?_ (by simpa only [adjoint_adjoint, W] using σ.transformer_le (V†) hA hB)
  have hcomp_le : V† ∘L W ∘L V ≤ σ.op A B := by
    have h1 := σ.transformer_le V hVAV hVBV
    have hV_cancel (T : E₁ →L[𝕜] E₁) : V† ∘L (V ∘L T ∘L V†) ∘L V = T := by
      calc V† ∘L (V ∘L T ∘L V†) ∘L V = (V† ∘L V) ∘L T ∘L (V† ∘L V) := by simp only [comp_assoc]
        _ = T := by rw [hV, one_def, id_comp, comp_id]
    rwa [hV_cancel A, hV_cancel B] at h1
  set P : E₂ →L[𝕜] E₂ := V ∘L V† with hP_def; set Q : E₂ →L[𝕜] E₂ := 1 - P with hQ_def
  have hQsa : Q† = Q := by
    rw [hQ_def, map_sub, adjoint_one_clm, hP_def, adjoint_comp, adjoint_adjoint]
  have hQV : Q ∘L V = 0 := by
    rw [hQ_def, sub_comp, one_def, id_comp, hP_def, comp_assoc, hV, one_def, comp_id, sub_self]
  have hQWQ_le : Q† ∘L W ∘L Q ≤ 0 := by
    have htr := σ.transformer_le Q hVAV hVBV
    have hzero (T : E₁ →L[𝕜] E₁) : Q† ∘L (V ∘L T ∘L V†) ∘L Q = 0 := by
      calc Q† ∘L (V ∘L T ∘L V†) ∘L Q
          = (Q ∘L V) ∘L T ∘L (Q ∘L V)† := by rw [adjoint_comp, hQsa]; simp only [comp_assoc]
        _ = 0 := by rw [hQV, zero_comp]
    rwa [hzero A, hzero B, σ.op_zero_zero] at htr
  have hWQ : W ∘L Q = 0 :=
    comp_eq_zero_of_nonneg_of_adjoint_comp_eq_zero hW (le_antisymm hQWQ_le (conj_nonneg Q hW))
  have hQW : Q ∘L W = 0 := by
    calc Q ∘L W = (W ∘L Q)† := by rw [adjoint_comp, hQsa, hWsa.adjoint_eq]
      _ = 0 := by rw [hWQ, map_zero]
  have hWP : W = P ∘L W ∘L P := by
    calc W = (P + Q) ∘L (W ∘L (P + Q)) := by rw [add_sub_cancel P 1, one_def, id_comp, comp_id]
      _ = P ∘L W ∘L P := by
          rw [comp_add, hWQ, add_zero, add_comp, ← comp_assoc Q W P, hQW, zero_comp, add_zero,
            comp_assoc]
  rw [hWP]
  calc P ∘L W ∘L P
      = (V†)† ∘L (V† ∘L W ∘L V) ∘L V† := by rw [adjoint_adjoint, hP_def]; simp only [comp_assoc]
    _ ≤ V ∘L σ.op A B ∘L V† := by
        simpa only [adjoint_adjoint] using conj_le_conj_of_le hcomp_le (V†)

/-- **Idempotence of a Kubo–Ando operator mean:** `0 ≤ A → σ.op A A = A`. -/
theorem KuboAndoMean.op_self (σ : KuboAndoMean.{v, u} 𝕜) {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    σ.op A A = A := by
  let _ : Algebra ℝ (E →L[𝕜] E) := ContinuousLinearMap.realAlgebra
  have _ : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) := ContinuousLinearMap.realIsScalarTower
  set seq : ℕ → E →L[𝕜] E := fun n ↦ A + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1
  obtain ⟨hanti, hle, hsp, hlim⟩ := perturbation_seq_props hA
  have hstep : ∀ n : ℕ, σ.op (seq n) (seq n) = seq n := fun n ↦ by
    set R : E →L[𝕜] E := CFC.sqrt (seq n) with hR_def
    have hRR : R† ∘L (1 : E →L[𝕜] E) ∘L R = seq n := by
      rw [hR_def, adjoint_cfcSqrt, one_def, id_comp, cfcSqrt_comp_cfcSqrt (hsp n).nonneg]
    have hcong := σ.comp_op_comp_eq_of_isUnit (isUnit_cfcSqrt (hsp n))
      one_nonneg_clm one_nonneg_clm
    rwa [σ.op_one, hRR, eq_comm] at hcong
  have htend := σ.tendsto_of_antitone hanti hanti hA hA hle hle hlim hlim; ext x
  have hlim' : Filter.Tendsto (fun n ↦ σ.op (seq n) (seq n) x) Filter.atTop (nhds (A x)) := by
    simpa only [hstep] using hlim x
  exact tendsto_nhds_unique (htend x) hlim'

/-- **Positive common lower bound:** if `0 ≤ X`, `X ≤ A`, and `X ≤ B`, then `X ≤ σ.op A B`. -/
theorem KuboAndoMean.le_op_of_le (σ : KuboAndoMean.{v, u} 𝕜)
    {X A B : E →L[𝕜] E} (hX : 0 ≤ X) (hXA : X ≤ A) (hXB : X ≤ B) : X ≤ σ.op A B :=
  (σ.op_self hX).symm.trans_le (σ.mono hX hX hXA hXB)

/-- **Common upper bound:** if `0 ≤ A`, `0 ≤ B`, `A ≤ Y`, and `B ≤ Y`, then `σ.op A B ≤ Y`. -/
theorem KuboAndoMean.op_le_of_le (σ : KuboAndoMean.{v, u} 𝕜)
    {A B Y : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAY : A ≤ Y) (hBY : B ≤ Y) : σ.op A B ≤ Y :=
  (σ.mono hA hB hAY hBY).trans_eq (σ.op_self (hA.trans hAY))

/-- Every Kubo–Ando operator mean preserves strict positivity. -/
theorem KuboAndoMean.isStrictlyPositive_op (σ : KuboAndoMean.{v, u} 𝕜)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (σ.op A B) := by
  obtain ⟨hAsa, cA, hcA, hcoerA⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  obtain ⟨hBsa, cB, hcB, hcoerB⟩ := isStrictlyPositive_iff_exists_coercive.mp hB
  set δ : ℝ := min cA cB
  have hXsp : IsStrictlyPositive ((δ : 𝕜) • (1 : E →L[𝕜] E)) :=
    isStrictlyPositive_ofReal_smul_one (lt_min hcA hcB)
  have hXsa := (nonneg_iff_isPositive.mp hXsp.nonneg).isSelfAdjoint
  have hbound {T : E →L[𝕜] E} (hTsa : IsSelfAdjoint T) {c : ℝ} (hδc : δ ≤ c)
      (hcoer : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) : (δ : 𝕜) • 1 ≤ T := by
    refine le_of_isSelfAdjoint_of_re_inner_le hXsa hTsa fun x ↦ ?_
    rw [smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq, inner_re_symm]
    exact (mul_le_mul_of_nonneg_right hδc (sq_nonneg ‖x‖)).trans (hcoer x)
  exact isStrictlyPositive_of_le hXsp (σ.le_op_of_le hXsp.nonneg
    (hbound hAsa (min_le_left cA cB) hcoerA) (hbound hBsa (min_le_right cA cB) hcoerB))

/-- **Orthogonal direct-sum compatibility (`blockOp` form).** -/
theorem KuboAndoConnection.op_blockOp_diag (σ : KuboAndoConnection.{v, u} 𝕜)
    {A₁ B₁ : E₁ →L[𝕜] E₁} {A₂ B₂ : E₂ →L[𝕜] E₂}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    σ.op (blockOp A₁ 0 0 A₂) (blockOp B₁ 0 0 B₂) = blockOp (σ.op A₁ B₁) 0 0 (σ.op A₂ B₂) := by
  set A_blk := blockOp A₁ (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) A₂ with hA_blk_def
  set B_blk := blockOp B₁ (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) B₂ with hB_blk_def
  have hA_blk : 0 ≤ A_blk := blockOp_diag_nonneg hA₁ hA₂
  have hB_blk : 0 ≤ B_blk := blockOp_diag_nonneg hB₁ hB₂
  set M := σ.op A_blk B_blk with hM_def
  let U : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) := blockOp 1 0 0 (-1)
  let ι₁ := WithLp.inlL 2 𝕜 E₁ E₂; let ι₂ := WithLp.inrL 2 𝕜 E₁ E₂
  have hUU : U * U = 1 := by
    ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [U]) (by simp [U])
  have hU_adj : U† = U := by simp only [U, adjoint_blockOp, adjoint_one_clm, map_zero, map_neg]
  have hU_diag (T₁ : E₁ →L[𝕜] E₁) (T₂ : E₂ →L[𝕜] E₂) :
      U† ∘L blockOp T₁ 0 0 T₂ ∘L U = blockOp T₁ 0 0 T₂ := by
    rw [hU_adj]; ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [U]) (by simp [U])
  have hUMU : U† ∘L M ∘L U = M := by
    have hcong := σ.comp_op_comp_eq_of_isUnit ⟨⟨U, U, hUU, hUU⟩, rfl⟩ hA_blk hB_blk
    rwa [hA_blk_def, hB_blk_def, hU_diag A₁ A₂, hU_diag B₁ B₂, ← hA_blk_def, ← hB_blk_def]
      at hcong
  have hU1 : U ∘L ι₁ = ι₁ := by
    ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [U, ι₁]) (by simp [U, ι₁])
  have hU2 : U ∘L ι₂ = -ι₂ := by
    ext y; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [U, ι₂]) (by simp [U, ι₂])
  have h12 : M.blockEntry12 = 0 := eq_zero_of_neg_eq_self <| by
    calc -M.blockEntry12 = (U ∘L ι₁)† ∘L M ∘L (U ∘L ι₂) := by
            rw [hU1, hU2, comp_neg, comp_neg, WithLp.adjoint_inlL, ← blockEntry12_def]
      _ = ι₁† ∘L (U† ∘L M ∘L U) ∘L ι₂ := by rw [adjoint_comp]; simp only [comp_assoc]
      _ = M.blockEntry12 := by rw [hUMU, WithLp.adjoint_inlL, ← blockEntry12_def]
  have h21 : M.blockEntry21 = 0 := eq_zero_of_neg_eq_self <| by
    calc -M.blockEntry21 = (U ∘L ι₂)† ∘L M ∘L (U ∘L ι₁) := by
            rw [hU1, hU2, map_neg, neg_comp, WithLp.adjoint_inrL, ← blockEntry21_def]
      _ = ι₂† ∘L (U† ∘L M ∘L U) ∘L ι₁ := by rw [adjoint_comp]; simp only [comp_assoc]
      _ = M.blockEntry21 := by rw [hUMU, WithLp.adjoint_inrL, ← blockEntry21_def]
  have hD₁_le : M.blockEntry11 ≤ σ.op A₁ B₁ := by
    simpa only [ι₁, WithLp.adjoint_inlL, ← blockEntry11_def, ← hM_def, hA_blk_def, hB_blk_def,
      blockEntry11_blockOp] using σ.transformer_le ι₁ hA_blk hB_blk
  have hD₁_ge : σ.op A₁ B₁ ≤ M.blockEntry11 := by
    have hι₁ : ι₁† ∘L ι₁ = 1 := by ext x; simp [ι₁, WithLp.adjoint_inlL]
    have hproj (T₁ : E₁ →L[𝕜] E₁) : ι₁ ∘L T₁ ∘L ι₁† = blockOp T₁ 0 0 0 := by
      rw [WithLp.adjoint_inlL]; ext x; exact WithLp.ofLp_injective 2 <|
        Prod.ext (by simp [ι₁]) (by simp [ι₁])
    have hle_blk (T₁ : E₁ →L[𝕜] E₁) {T₂ : E₂ →L[𝕜] E₂} (hT₂ : 0 ≤ T₂) :
        blockOp T₁ 0 0 0 ≤ blockOp T₁ 0 0 T₂ := by
      rw [le_def, ← nonneg_iff_isPositive,
        show blockOp T₁ 0 0 T₂ - blockOp T₁ 0 0 0 = blockOp 0 0 0 T₂ by simp [← blockOp_sub]]
      exact blockOp_diag_nonneg le_rfl hT₂
    have hblk_le : blockOp (σ.op A₁ B₁) 0 0 0 ≤ M := by
      rw [← hproj, ← σ.op_conj_of_adjoint_comp_eq_one hι₁ hA₁ hB₁, hproj, hproj]
      exact σ.mono (blockOp_diag_nonneg hA₁ le_rfl) (blockOp_diag_nonneg hB₁ le_rfl)
        (hle_blk A₁ hA₂) (hle_blk B₁ hB₂)
    simpa only [ι₁, WithLp.adjoint_inlL, ← blockEntry11_def, ← hM_def, blockEntry11_blockOp] using
      conj_le_conj_of_le hblk_le ι₁
  have hD₂_le : M.blockEntry22 ≤ σ.op A₂ B₂ := by
    simpa only [ι₂, WithLp.adjoint_inrL, ← blockEntry22_def, ← hM_def, hA_blk_def, hB_blk_def,
      blockEntry22_blockOp] using σ.transformer_le ι₂ hA_blk hB_blk
  have hD₂_ge : σ.op A₂ B₂ ≤ M.blockEntry22 := by
    have hι₂ : ι₂† ∘L ι₂ = 1 := by ext y; simp [ι₂, WithLp.adjoint_inrL]
    have hproj (T₂ : E₂ →L[𝕜] E₂) : ι₂ ∘L T₂ ∘L ι₂† = blockOp (0 : E₁ →L[𝕜] E₁) 0 0 T₂ := by
      rw [WithLp.adjoint_inrL]; ext x; exact WithLp.ofLp_injective 2 <|
        Prod.ext (by simp [ι₂]) (by simp [ι₂])
    have hle_blk {T₁ : E₁ →L[𝕜] E₁} (hT₁ : 0 ≤ T₁) (T₂ : E₂ →L[𝕜] E₂) :
        blockOp 0 0 0 T₂ ≤ blockOp T₁ 0 0 T₂ := by
      rw [le_def, ← nonneg_iff_isPositive,
        show blockOp T₁ 0 0 T₂ - blockOp 0 0 0 T₂ = blockOp T₁ 0 0 0 by simp [← blockOp_sub]]
      exact blockOp_diag_nonneg hT₁ le_rfl
    have hblk_le : blockOp (0 : E₁ →L[𝕜] E₁) 0 0 (σ.op A₂ B₂) ≤ M := by
      rw [← hproj, ← σ.op_conj_of_adjoint_comp_eq_one hι₂ hA₂ hB₂, hproj, hproj]
      exact σ.mono (blockOp_diag_nonneg le_rfl hA₂) (blockOp_diag_nonneg le_rfl hB₂)
        (hle_blk hA₁ A₂) (hle_blk hB₁ B₂)
    simpa only [ι₂, WithLp.adjoint_inrL, ← blockEntry22_def, ← hM_def, blockEntry22_blockOp] using
      conj_le_conj_of_le hblk_le ι₂
  rw [← blockOp_blockEntries M, le_antisymm hD₁_le hD₁_ge, h12, h21, le_antisymm hD₂_le hD₂_ge]

/-- **Orthogonal direct-sum compatibility (`withLpProdMap` form).** -/
theorem KuboAndoConnection.op_withLpProdMap (σ : KuboAndoConnection.{v, u} 𝕜)
    {A₁ B₁ : E₁ →L[𝕜] E₁} {A₂ B₂ : E₂ →L[𝕜] E₂}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    σ.op (A₁.withLpProdMap 2 A₂) (B₁.withLpProdMap 2 B₂) =
      (σ.op A₁ B₁).withLpProdMap 2 (σ.op A₂ B₂) := by
  have heq (T₁ : E₁ →L[𝕜] E₁) (T₂ : E₂ →L[𝕜] E₂) :
      T₁.withLpProdMap 2 T₂ = blockOp T₁ 0 0 T₂ := by
    ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  rw [heq, heq, heq]; exact σ.op_blockOp_diag hA₁ hB₁ hA₂ hB₂

/-- **Joint superadditivity** of every Kubo–Ando operator connection. -/
theorem KuboAndoConnection.op_add_op_le (σ : KuboAndoConnection.{v, u} 𝕜)
    {A₁ B₁ A₂ B₂ : E →L[𝕜] E} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    σ.op A₁ B₁ + σ.op A₂ B₂ ≤ σ.op (A₁ + A₂) (B₁ + B₂) := by
  let C : E →L[𝕜] WithLp 2 (E × E) := WithLp.inlL 2 𝕜 E E + WithLp.inrL 2 𝕜 E E
  have hCsum (T₁ T₂ : E →L[𝕜] E) : C† ∘L blockOp T₁ 0 0 T₂ ∘L C = T₁ + T₂ := by
    have hCadj : C† = WithLp.fstL 2 𝕜 E E + WithLp.sndL 2 𝕜 E E := by
      simp only [C, map_add, WithLp.adjoint_inlL, WithLp.adjoint_inrL]
    rw [hCadj]; ext x; simp [C]
  calc σ.op A₁ B₁ + σ.op A₂ B₂
      = C† ∘L blockOp (σ.op A₁ B₁) 0 0 (σ.op A₂ B₂) ∘L C := (hCsum _ _).symm
    _ = C† ∘L σ.op (blockOp A₁ 0 0 A₂) (blockOp B₁ 0 0 B₂) ∘L C := by
        rw [σ.op_blockOp_diag hA₁ hB₁ hA₂ hB₂]
    _ ≤ σ.op (C† ∘L blockOp A₁ 0 0 A₂ ∘L C) (C† ∘L blockOp B₁ 0 0 B₂ ∘L C) :=
        σ.transformer_le C (blockOp_diag_nonneg hA₁ hA₂) (blockOp_diag_nonneg hB₁ hB₂)
    _ = σ.op (A₁ + A₂) (B₁ + B₂) := by rw [hCsum, hCsum]

/-- **Joint operator concavity** of every Kubo–Ando operator connection on the positive cone. -/
theorem KuboAndoConnection.concave_op (σ : KuboAndoConnection.{v, u} 𝕜)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {A₁ B₁ A₂ B₂ : E →L[𝕜] E}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    ((1 - w : ℝ) : 𝕜) • σ.op A₁ B₁ + (w : 𝕜) • σ.op A₂ B₂ ≤
      σ.op (((1 - w : ℝ) : 𝕜) • A₁ + (w : 𝕜) • A₂) (((1 - w : ℝ) : 𝕜) • B₁ + (w : 𝕜) • B₂) := by
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  rw [← σ.op_smul_ofReal hw1 hA₁ hB₁, ← σ.op_smul_ofReal hw.1 hA₂ hB₂]
  exact σ.op_add_op_le (ofReal_smul_nonneg hw1 hA₁) (ofReal_smul_nonneg hw1 hB₁)
    (ofReal_smul_nonneg hw.1 hA₂) (ofReal_smul_nonneg hw.1 hB₂)
end StructuralProperties

/-! ### Part B: Canonical Arithmetic, Parallel-Sum, and Harmonic Operator Means -/

section CanonicalMeans
variable {𝕜 : Type u} [RCLike 𝕜]

section WeightedArithmeticMean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Weighted operator arithmetic mean** `A ∇_t B := (1 - t) A + t B` over `RCLike 𝕜`. -/
def weightedArithmeticMean (t : ℝ) (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  ((1 - t : ℝ) : 𝕜) • A + (t : 𝕜) • B

/-- Definitional equation for `weightedArithmeticMean`. -/
theorem weightedArithmeticMean_def (t : ℝ) (A B : E →L[𝕜] E) :
    weightedArithmeticMean t A B = ((1 - t : ℝ) : 𝕜) • A + (t : 𝕜) • B := by rfl

/-- At weight `t = 0`, `weightedArithmeticMean 0 A B = A`. -/
@[simp] theorem weightedArithmeticMean_zero_weight (A B : E →L[𝕜] E) :
    weightedArithmeticMean 0 A B = A := by simp [weightedArithmeticMean]

/-- At weight `t = 1`, `weightedArithmeticMean 1 A B = B`. -/
@[simp] theorem weightedArithmeticMean_one_weight (A B : E →L[𝕜] E) :
    weightedArithmeticMean 1 A B = B := by simp [weightedArithmeticMean]

/-- Idempotence of the weighted arithmetic mean: `weightedArithmeticMean t A A = A`. -/
@[simp] theorem weightedArithmeticMean_self (t : ℝ) (A : E →L[𝕜] E) :
    weightedArithmeticMean t A A = A := by
  rw [weightedArithmeticMean_def, ← add_smul, ← RCLike.ofReal_add, sub_add_cancel,
    RCLike.ofReal_one, one_smul]

/-- Weight-reflection symmetry `A ∇_{1 - t} B = B ∇_t A`. -/
theorem weightedArithmeticMean_comm (t : ℝ) (A B : E →L[𝕜] E) :
    weightedArithmeticMean (1 - t) A B = weightedArithmeticMean t B A := by
  rw [weightedArithmeticMean_def, weightedArithmeticMean_def, sub_sub_cancel, add_comm]

/-- Unweighted symmetry at `t = 2⁻¹`: `A ∇_{1/2} B = B ∇_{1/2} A`. -/
theorem weightedArithmeticMean_half_comm (A B : E →L[𝕜] E) :
    weightedArithmeticMean (2⁻¹ : ℝ) A B = weightedArithmeticMean (2⁻¹ : ℝ) B A := by
  simpa [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num] using weightedArithmeticMean_comm (2⁻¹ : ℝ) A B

/-- For `t ∈ [0, 1]` and `0 ≤ A, B`, `0 ≤ weightedArithmeticMean t A B`. -/
theorem weightedArithmeticMean_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ weightedArithmeticMean t A B :=
  add_nonneg (ofReal_smul_nonneg (sub_nonneg.mpr ht.2) hA) (ofReal_smul_nonneg ht.1 hB)

/-- For `t ∈ [0, 1]` and `0 ≤ A, B`, `weightedArithmeticMean t A B` is self-adjoint. -/
theorem isSelfAdjoint_weightedArithmeticMean [CompleteSpace E] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) : IsSelfAdjoint (weightedArithmeticMean t A B) :=
  (nonneg_iff_isPositive.mp (weightedArithmeticMean_nonneg ht hA hB)).isSelfAdjoint

/-- On a nontrivial inner product space, `weightedArithmeticMean t` is symmetric iff `t = 2⁻¹`. -/
theorem weightedArithmeticMean_comm_on_nonneg_iff [Nontrivial E] {t : ℝ} :
    (∀ A B : E →L[𝕜] E, 0 ≤ A → 0 ≤ B →
      weightedArithmeticMean t A B = weightedArithmeticMean t B A) ↔ t = 2⁻¹ := by
  refine ⟨fun hsym ↦ ?_, fun ht A B _ _ ↦ ht ▸ weightedArithmeticMean_half_comm A B⟩
  have h10 := hsym 1 0 one_nonneg_clm le_rfl
  simp only [weightedArithmeticMean_def, smul_zero, add_zero, zero_add] at h10
  linarith [ofReal_eq_of_smul_one_eq h10]
end WeightedArithmeticMean

section HarmonicAlgebraic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Weighted operator harmonic mean** `A !_t B` over `RCLike 𝕜`: `A` at `t = 0`, `B` at `t = 1`,
`sotParallelSum (((1 - t)⁻¹ : 𝕜) • A) ((t⁻¹ : 𝕜) • B)` for `t ∈ (0, 1)` on `0 ≤ A, B`, else `0`. -/
def weightedHarmonicMean (t : ℝ) (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  @ite _ (0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (if t = 0 then A else if t = 1 then B else
      sotParallelSum ((((1 - t)⁻¹ : ℝ) : 𝕜) • A) (((t⁻¹ : ℝ) : 𝕜) • B)) 0

/-- Definitional equation for `weightedHarmonicMean`. -/
theorem weightedHarmonicMean_def (t : ℝ) (A B : E →L[𝕜] E) :
    weightedHarmonicMean t A B =
      @ite _ (0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (if t = 0 then A else if t = 1 then B else
          sotParallelSum ((((1 - t)⁻¹ : ℝ) : 𝕜) • A) (((t⁻¹ : ℝ) : 𝕜) • B)) 0 := by
  rw [weightedHarmonicMean]

/-- Outside the left positive cone, `weightedHarmonicMean` vanishes. -/
theorem weightedHarmonicMean_of_not_nonneg_left (t : ℝ) {A : E →L[𝕜] E} (hA : ¬ 0 ≤ A)
    (B : E →L[𝕜] E) : weightedHarmonicMean t A B = 0 := by
  rw [weightedHarmonicMean_def]; split_ifs with h <;> first | exact (hA h.1).elim | rfl

/-- Outside the right positive cone, `weightedHarmonicMean` vanishes. -/
theorem weightedHarmonicMean_of_not_nonneg_right (t : ℝ) (A : E →L[𝕜] E) {B : E →L[𝕜] E}
    (hB : ¬ 0 ≤ B) : weightedHarmonicMean t A B = 0 := by
  rw [weightedHarmonicMean_def]; split_ifs with h <;> first | exact (hB h.2.1).elim | rfl

/-- Outside `t ∈ [0, 1]`, `weightedHarmonicMean` vanishes. -/
theorem weightedHarmonicMean_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1)
    (A B : E →L[𝕜] E) : weightedHarmonicMean t A B = 0 := by
  rw [weightedHarmonicMean_def]; split_ifs with h <;> first | exact (ht h.2.2).elim | rfl

/-- At `t = 0`, `weightedHarmonicMean 0 A B = A` for `0 ≤ A, B`. -/
theorem weightedHarmonicMean_zero_weight {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedHarmonicMean 0 A B = A := by
  rw [weightedHarmonicMean_def]
  split_ifs with h ht0 <;>
    first | rfl | exact (ht0 rfl).elim | exact (h ⟨hA, hB, ⟨le_rfl, zero_le_one⟩⟩).elim

/-- At `t = 1`, `weightedHarmonicMean 1 A B = B` for `0 ≤ A, B`. -/
theorem weightedHarmonicMean_one_weight {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedHarmonicMean 1 A B = B := by
  rw [weightedHarmonicMean_def]; split_ifs with h ht0 ht1
  · exact (one_ne_zero ht0).elim
  · rfl
  · exact (ht1 rfl).elim
  · exact (h ⟨hA, hB, ⟨zero_le_one, le_rfl⟩⟩).elim

/-- For `t ∈ (0, 1)` and `0 ≤ A, B`, `weightedHarmonicMean t A B` is the rescaled parallel sum. -/
theorem weightedHarmonicMean_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedHarmonicMean t A B =
      sotParallelSum ((((1 - t)⁻¹ : ℝ) : 𝕜) • A) (((t⁻¹ : ℝ) : 𝕜) • B) := by
  rw [weightedHarmonicMean_def]; split_ifs with h ht0 ht1
  · exact (ht.1.ne' ht0).elim
  · exact (ht.2.ne ht1).elim
  · rfl
  · exact (h ⟨hA, hB, Set.Ioo_subset_Icc_self ht⟩).elim

/-- **Operator harmonic mean** `A ! B := 2 (A : B)` over `RCLike 𝕜`. -/
def harmonicMean (A B : E →L[𝕜] E) : E →L[𝕜] E := (2 : 𝕜) • sotParallelSum A B

/-- Definitional equation for `harmonicMean`. -/
theorem harmonicMean_def (A B : E →L[𝕜] E) :
    harmonicMean A B = (2 : 𝕜) • sotParallelSum A B := by rfl

/-- Outside the left positive cone, `harmonicMean` vanishes. -/
theorem harmonicMean_of_not_nonneg_left {A : E →L[𝕜] E} (hA : ¬ 0 ≤ A) (B : E →L[𝕜] E) :
    harmonicMean A B = 0 := by
  rw [harmonicMean_def, sotParallelSum_of_not_nonneg_left hA, smul_zero]

/-- Outside the right positive cone, `harmonicMean` vanishes. -/
theorem harmonicMean_of_not_nonneg_right (A : E →L[𝕜] E) {B : E →L[𝕜] E} (hB : ¬ 0 ≤ B) :
    harmonicMean A B = 0 := by
  rw [harmonicMean_def, sotParallelSum_of_not_nonneg_right A hB, smul_zero]
end HarmonicAlgebraic

section HarmonicComplete
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Identity value of the Anderson–Duffin parallel sum: `sotParallelSum 1 1 = (2⁻¹ : ℝ) • 1`. -/
theorem sotParallelSum_one_one : sotParallelSum (1 : E →L[𝕜] E) 1 = ((2⁻¹ : ℝ) : 𝕜) • 1 := by
  have hmul := congr_arg (fun T : E →L[𝕜] E ↦ ((2⁻¹ : ℝ) : 𝕜) • T)
    (sotParallelSum_self_ofReal (one_nonneg_clm : (0 : E →L[𝕜] E) ≤ 1))
  simpa only [smul_smul, ← RCLike.ofReal_ofNat (K := 𝕜) 2, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ (two_ne_zero' ℝ), RCLike.ofReal_one, one_smul] using hmul

/-- `weightedHarmonicMean` is unconditionally nonnegative on complete Hilbert spaces. -/
@[simp] theorem weightedHarmonicMean_nonneg (t : ℝ) (A B : E →L[𝕜] E) :
    0 ≤ weightedHarmonicMean t A B := by
  rw [weightedHarmonicMean_def]
  split_ifs with h <;>
    first | exact h.1 | exact h.2.1 | exact sotParallelSum_nonneg _ _ | exact le_rfl

/-- `weightedHarmonicMean` is unconditionally self-adjoint on complete Hilbert spaces. -/
theorem isSelfAdjoint_weightedHarmonicMean (t : ℝ) (A B : E →L[𝕜] E) :
    IsSelfAdjoint (weightedHarmonicMean t A B) :=
  (nonneg_iff_isPositive.mp (weightedHarmonicMean_nonneg t A B)).isSelfAdjoint

/-- Weight-reflection symmetry `A !_{1 - t} B = B !_t A`. -/
theorem weightedHarmonicMean_comm (t : ℝ) (A B : E →L[𝕜] E) :
    weightedHarmonicMean (1 - t) A B = weightedHarmonicMean t B A := by
  have hIcc : 1 - t ∈ Set.Icc (0 : ℝ) 1 ↔ t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases hAB : 0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1
  · rcases hAB with ⟨hA, hB, ht⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [sub_zero, weightedHarmonicMean_one_weight hA hB, weightedHarmonicMean_zero_weight hB hA]
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [sub_self, weightedHarmonicMean_zero_weight hA hB,
          weightedHarmonicMean_one_weight hB hA]
      · rw [weightedHarmonicMean_of_mem_Ioo ⟨by linarith, by linarith⟩ hA hB,
          weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hB hA, sub_sub_cancel,
          sotParallelSum_comm]
  · have hl : weightedHarmonicMean (1 - t) A B = 0 := by
      rw [weightedHarmonicMean_def]
      split_ifs with h <;> first | exact (hAB ⟨h.1, h.2.1, hIcc.mp h.2.2⟩).elim | rfl
    have hr : weightedHarmonicMean t B A = 0 := by
      rw [weightedHarmonicMean_def]
      split_ifs with h <;> first | exact (hAB ⟨h.2.1, h.1, h.2.2⟩).elim | rfl
    rw [hl, hr]

/-- Closed formula `weightedHarmonicMean t A B = ((1 - t) A⁻¹ + t B⁻¹)⁻¹` on strictly positive
operators. -/
theorem weightedHarmonicMean_eq_ringInverse_of_isStrictlyPositive
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    weightedHarmonicMean t A B =
      Ring.inverse (weightedArithmeticMean t (Ring.inverse A) (Ring.inverse B)) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [weightedHarmonicMean_zero_weight hA.nonneg hB.nonneg, weightedArithmeticMean_zero_weight,
      ringInverse_ringInverse_of_isUnit hA.isUnit]
  · rcases ht.2.eq_or_lt with rfl | ht_lt
    · rw [weightedHarmonicMean_one_weight hA.nonneg hB.nonneg, weightedArithmeticMean_one_weight,
        ringInverse_ringInverse_of_isUnit hB.isUnit]
    · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
      rw [weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA.nonneg hB.nonneg,
        sotParallelSum_eq_ringInverse_add_of_isStrictlyPositive
          (isStrictlyPositive_ofReal_smul (inv_pos.mpr h1t) hA)
          (isStrictlyPositive_ofReal_smul (inv_pos.mpr ht_pos) hB),
        ringInverse_ofReal_smul_of_isUnit (inv_ne_zero h1t.ne') hA.isUnit,
        ringInverse_ofReal_smul_of_isUnit (inv_ne_zero ht_pos.ne') hB.isUnit,
        inv_inv, inv_inv, weightedArithmeticMean_def]

/-- `harmonicMean` is unconditionally nonnegative on complete Hilbert spaces. -/
@[simp] theorem harmonicMean_nonneg (A B : E →L[𝕜] E) : 0 ≤ harmonicMean A B := by
  rw [harmonicMean_def, ← RCLike.ofReal_ofNat (K := 𝕜) 2]
  exact ofReal_smul_nonneg (by norm_num) (sotParallelSum_nonneg A B)

/-- `harmonicMean` is unconditionally self-adjoint on complete Hilbert spaces. -/
theorem isSelfAdjoint_harmonicMean (A B : E →L[𝕜] E) : IsSelfAdjoint (harmonicMean A B) :=
  (nonneg_iff_isPositive.mp (harmonicMean_nonneg A B)).isSelfAdjoint

/-- Symmetry of the operator harmonic mean (`A ! B = B ! A`). -/
theorem harmonicMean_comm (A B : E →L[𝕜] E) : harmonicMean A B = harmonicMean B A := by
  rw [harmonicMean_def, harmonicMean_def, sotParallelSum_comm]

/-- Idempotence of the operator harmonic mean: `0 ≤ A → harmonicMean A A = A`. -/
theorem harmonicMean_self {A : E →L[𝕜] E} (hA : 0 ≤ A) : harmonicMean A A = A :=
  sotParallelSum_self_ofReal hA

/-- For `0 ≤ A` and `0 ≤ B`, `harmonicMean A B = weightedHarmonicMean (2⁻¹ : ℝ) A B`. -/
theorem harmonicMean_eq_weightedHarmonicMean_half {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    harmonicMean A B = weightedHarmonicMean (2⁻¹ : ℝ) A B := by
  rw [weightedHarmonicMean_of_mem_Ioo (by norm_num) hA hB]; norm_num [harmonicMean_def]
  simpa only [RCLike.ofReal_ofNat] using
    (sotParallelSum_smul_ofReal (by norm_num : (0 : ℝ) ≤ 2) hA hB).symm

/-- Closed formula `harmonicMean A B = ((A⁻¹ + B⁻¹) / 2)⁻¹` on strictly positive operators. -/
theorem harmonicMean_eq_ringInverse_of_isStrictlyPositive {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B =
      Ring.inverse (weightedArithmeticMean (2⁻¹ : ℝ) (Ring.inverse A) (Ring.inverse B)) := by
  rw [harmonicMean_eq_weightedHarmonicMean_half hA.nonneg hB.nonneg,
    weightedHarmonicMean_eq_ringInverse_of_isStrictlyPositive (by norm_num) hA hB]

/-- On a nontrivial complete Hilbert space, `weightedHarmonicMean t` (`t ∈ [0, 1]`) is symmetric
on the positive cone if and only if `t = 2⁻¹`. -/
theorem weightedHarmonicMean_comm_on_nonneg_iff [Nontrivial E]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ A B : E →L[𝕜] E, 0 ≤ A → 0 ≤ B →
      weightedHarmonicMean t A B = weightedHarmonicMean t B A) ↔ t = 2⁻¹ := by
  refine ⟨fun hsym ↦ ?_, fun h A B hA hB ↦ by
    subst h; rw [← harmonicMean_eq_weightedHarmonicMean_half hA hB,
      ← harmonicMean_eq_weightedHarmonicMean_half hB hA, harmonicMean_comm]⟩
  have h1 : IsStrictlyPositive (1 : E →L[𝕜] E) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨one_nonneg_clm, isUnit_one⟩
  have h2 : IsStrictlyPositive (((2 : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) :=
    isStrictlyPositive_ofReal_smul_one (by norm_num)
  have heq := hsym 1 (((2 : ℝ) : 𝕜) • 1) h1.nonneg h2.nonneg
  rw [weightedHarmonicMean_eq_ringInverse_of_isStrictlyPositive ht h1 h2,
    weightedHarmonicMean_eq_ringInverse_of_isStrictlyPositive ht h2 h1,
    Ring.inverse_one, ringInverse_ofReal_smul_of_isUnit (by norm_num) isUnit_one,
    Ring.inverse_one] at heq
  have hlhs : weightedArithmeticMean t (1 : E →L[𝕜] E) (((2⁻¹ : ℝ) : 𝕜) • 1) =
      ((1 - t + t * 2⁻¹ : ℝ) : 𝕜) • 1 := by
    rw [weightedArithmeticMean_def, smul_smul, ← RCLike.ofReal_mul, ← add_smul, ← RCLike.ofReal_add]
  have hrhs : weightedArithmeticMean t (((2⁻¹ : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) 1 =
      (((1 - t) * 2⁻¹ + t : ℝ) : 𝕜) • 1 := by
    rw [weightedArithmeticMean_def, smul_smul, ← RCLike.ofReal_mul, ← add_smul, ← RCLike.ofReal_add]
  have ha_pos : 0 < 1 - t + t * 2⁻¹ := by linarith [ht.1, ht.2]
  have hb_pos : 0 < (1 - t) * 2⁻¹ + t := by linarith [ht.1, ht.2]
  rw [hlhs, hrhs, ringInverse_ofReal_smul_of_isUnit ha_pos.ne' isUnit_one,
    ringInverse_ofReal_smul_of_isUnit hb_pos.ne' isUnit_one, Ring.inverse_one] at heq
  linarith [inv_inj.mp (ofReal_eq_of_smul_one_eq heq)]

/-- **Weighted operator harmonic–arithmetic mean inequality** `A !_t B ≤ A ∇_t B` on `t ∈ [0, 1]`.
-/
theorem weightedHarmonicMean_le_weightedArithmeticMean
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedHarmonicMean t A B ≤ weightedArithmeticMean t A B := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [weightedHarmonicMean_zero_weight hA hB, weightedArithmeticMean_zero_weight]
  · rcases ht.2.eq_or_lt with rfl | ht_lt
    · rw [weightedHarmonicMean_one_weight hA hB, weightedArithmeticMean_one_weight]
    · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
      refine le_of_isSelfAdjoint_of_re_inner_le
        (isSelfAdjoint_weightedHarmonicMean t A B)
        (isSelfAdjoint_weightedArithmeticMean ht hA hB) fun x ↦ ?_
      rw [weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA hB]
      have hyz : ((1 - t : ℝ) : 𝕜) • x + (t : 𝕜) • x = x := by
        rw [← add_smul, ← RCLike.ofReal_add, sub_add_cancel, RCLike.ofReal_one, one_smul]
      have hvar := re_inner_sotParallelSum_le_add
        (ofReal_smul_nonneg (inv_nonneg.mpr h1t.le) hA)
        (ofReal_smul_nonneg (inv_nonneg.mpr ht_pos.le) hB) x (((1 - t : ℝ) : 𝕜) • x)
        ((t : 𝕜) • x) hyz
      have hsc {c : ℝ} (hc : c ≠ 0) (T : E →L[𝕜] E) :
          RCLike.re ⟪(((c⁻¹ : ℝ) : 𝕜) • T) ((c : 𝕜) • x), (c : 𝕜) • x⟫_𝕜 =
            RCLike.re ⟪((c : 𝕜) • T) x, x⟫_𝕜 := by
        simp only [smul_apply, map_smul, smul_smul, ← RCLike.ofReal_mul, inner_smul_left,
          inner_smul_right, RCLike.conj_ofReal, mul_inv_cancel₀ hc, map_one, one_mul]
      rw [hsc h1t.ne' A, hsc ht_pos.ne' B] at hvar
      simpa only [weightedArithmeticMean_def, add_apply, inner_add_left, map_add] using hvar

/-- Unweighted operator harmonic–arithmetic mean inequality `A ! B ≤ A ∇_{1/2} B`. -/
theorem harmonicMean_le_weightedArithmeticMean_half {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    harmonicMean A B ≤ weightedArithmeticMean (2⁻¹ : ℝ) A B := by
  rw [harmonicMean_eq_weightedHarmonicMean_half hA hB]
  exact weightedHarmonicMean_le_weightedArithmeticMean (by norm_num) hA hB
end HarmonicComplete

section BundledInstances
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The Anderson–Duffin parallel sum bundled as a symmetric Kubo–Ando operator connection. -/
def parallelSumConnection : KuboAndoConnection.{v, u} 𝕜 where
  op A B := sotParallelSum A B
  op_nonneg _ _ := sotParallelSum_nonneg _ _
  mono hA₁ hB₁ hA hB := sotParallelSum_mono hA₁ hB₁ hA hB
  transformer_le {_ _} _ _ _ _ _ _ C {_ _} hA hB := comp_sotParallelSum_comp_le hA hB C
  tendsto_of_antitone hAa hBa hA₀ hB₀ hAA₀ hBB₀ hAlim hBlim x :=
    sotParallelSum_tendsto_pointwise_of_antitone hAa hBa hA₀ hB₀ hAA₀ hBB₀ hAlim hBlim x

/-- Definitional equation for `parallelSumConnection`. -/
theorem parallelSumConnection_def :
    (parallelSumConnection.{v, u} (𝕜 := 𝕜)).op (E := E) = sotParallelSum := by rfl

/-- Evaluation of `parallelSumConnection.op` is `sotParallelSum`. -/
@[simp] theorem parallelSumConnection_op (A B : E →L[𝕜] E) :
    (parallelSumConnection.{v, u} (𝕜 := 𝕜)).op A B = sotParallelSum A B := by rfl

/-- `parallelSumConnection` is a symmetric Kubo–Ando operator connection. -/
theorem isSymmetric_parallelSumConnection :
    (parallelSumConnection.{v, u} (𝕜 := 𝕜)).IsSymmetric := fun _ _ ↦ by
  simp only [parallelSumConnection_op, sotParallelSum_comm]

/-- For each `t ∈ [0, 1]`, the weighted arithmetic mean bundled as a Kubo–Ando operator mean. -/
def weightedArithmeticMeanOfIcc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    KuboAndoMean.{v, u} 𝕜 where
  op A B := weightedArithmeticMean t A B
  op_nonneg hA hB := weightedArithmeticMean_nonneg ht hA hB
  mono _ _ hA hB :=
    add_le_add (ofReal_smul_mono (sub_nonneg.mpr ht.2) hA) (ofReal_smul_mono ht.1 hB)
  transformer_le {_ _} _ _ _ _ _ _ C {_ _} _ _ := by
    simp only [weightedArithmeticMean_def, add_comp, comp_add, smul_comp, comp_smul]; exact le_rfl
  tendsto_of_antitone _ _ _ _ _ _ hAlim hBlim x := by
    simp only [weightedArithmeticMean_def, add_apply, smul_apply]
    exact ((hAlim x).const_smul _).add ((hBlim x).const_smul _)
  op_one := weightedArithmeticMean_self t 1

/-- Definitional equation for `weightedArithmeticMeanOfIcc`. -/
theorem weightedArithmeticMeanOfIcc_def (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (weightedArithmeticMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op (E := E) =
      weightedArithmeticMean t := by rfl

/-- Evaluation of `weightedArithmeticMeanOfIcc.op` is `weightedArithmeticMean`. -/
@[simp] theorem weightedArithmeticMeanOfIcc_op (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (A B : E →L[𝕜] E) :
    (weightedArithmeticMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op A B =
      weightedArithmeticMean t A B := by rfl

/-- At `t = 2⁻¹`, `weightedArithmeticMeanOfIcc` is a symmetric Kubo–Ando operator mean. -/
theorem isSymmetric_weightedArithmeticMeanOfIcc_half :
    (weightedArithmeticMeanOfIcc.{v, u} (𝕜 := 𝕜) (2⁻¹ : ℝ) (by norm_num)).IsSymmetric :=
  fun _ _ ↦ by simp only [weightedArithmeticMeanOfIcc_op, weightedArithmeticMean_half_comm]

/-- On a nontrivial `E`, `weightedArithmeticMeanOfIcc t ht` is symmetric iff `t = 2⁻¹`. -/
theorem isSymmetric_weightedArithmeticMeanOfIcc_iff [Nontrivial E]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (weightedArithmeticMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).IsSymmetric ↔ t = 2⁻¹ :=
  ⟨fun hsym ↦ (weightedArithmeticMean_comm_on_nonneg_iff (E := E)).mp fun _ _ hA hB ↦ hsym hA hB,
    fun h ↦ h ▸ isSymmetric_weightedArithmeticMeanOfIcc_half⟩

/-- For each `t ∈ [0, 1]`, the weighted harmonic mean bundled as a Kubo–Ando operator mean. -/
def weightedHarmonicMeanOfIcc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    KuboAndoMean.{v, u} 𝕜 where
  op A B := weightedHarmonicMean t A B
  op_nonneg _ _ := weightedHarmonicMean_nonneg t _ _
  mono {_} _ _ _ {_ A₂ _ B₂} hA₁ hB₁ hA hB := by
    have hA₂ := hA₁.trans hA; have hB₂ := hB₁.trans hB
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rwa [weightedHarmonicMean_zero_weight hA₁ hB₁, weightedHarmonicMean_zero_weight hA₂ hB₂]
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · rwa [weightedHarmonicMean_one_weight hA₁ hB₁, weightedHarmonicMean_one_weight hA₂ hB₂]
      · have hc₁ : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht.2)
        have hc₂ : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1
        rw [weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA₁ hB₁,
          weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA₂ hB₂]
        exact sotParallelSum_mono (ofReal_smul_nonneg hc₁ hA₁) (ofReal_smul_nonneg hc₂ hB₁)
          (ofReal_smul_mono hc₁ hA) (ofReal_smul_mono hc₂ hB)
  transformer_le {_ _} _ _ _ _ _ _ C {A B} hA hB := by
    have hCAC := conj_nonneg C hA; have hCBC := conj_nonneg C hB
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [weightedHarmonicMean_zero_weight hA hB, weightedHarmonicMean_zero_weight hCAC hCBC]
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [weightedHarmonicMean_one_weight hA hB, weightedHarmonicMean_one_weight hCAC hCBC]
      · have hc₁ : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht.2)
        have hc₂ : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1
        rw [weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA hB,
          weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hCAC hCBC]
        simpa only [smul_comp, comp_smul] using
          comp_sotParallelSum_comp_le (ofReal_smul_nonneg hc₁ hA) (ofReal_smul_nonneg hc₂ hB) C
  tendsto_of_antitone {_} _ _ _ {A B A₀ B₀} hAa hBa hA₀ hB₀ hAA₀ hBB₀ hAlim hBlim x := by
    have hAn : ∀ n, 0 ≤ A n := fun n ↦ hA₀.trans (hAA₀ n)
    have hBn : ∀ n, 0 ≤ B n := fun n ↦ hB₀.trans (hBB₀ n)
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa only [weightedHarmonicMean_zero_weight (hAn _) (hBn _),
        weightedHarmonicMean_zero_weight hA₀ hB₀] using hAlim x
    · rcases ht.2.eq_or_lt with rfl | ht_lt
      · simpa only [weightedHarmonicMean_one_weight (hAn _) (hBn _),
          weightedHarmonicMean_one_weight hA₀ hB₀] using hBlim x
      · have hc₁ : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht.2)
        have hc₂ : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1
        simpa only [weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ (hAn _) (hBn _),
          weightedHarmonicMean_of_mem_Ioo ⟨ht_pos, ht_lt⟩ hA₀ hB₀] using
          sotParallelSum_tendsto_pointwise_of_antitone
            (fun _ _ hij ↦ ofReal_smul_mono hc₁ (hAa hij))
            (fun _ _ hij ↦ ofReal_smul_mono hc₂ (hBa hij))
            (ofReal_smul_nonneg hc₁ hA₀) (ofReal_smul_nonneg hc₂ hB₀)
            (fun n ↦ ofReal_smul_mono hc₁ (hAA₀ n)) (fun n ↦ ofReal_smul_mono hc₂ (hBB₀ n))
            (fun y ↦ (hAlim y).const_smul _) (fun y ↦ (hBlim y).const_smul _) x
  op_one {F} _ _ _ := by
    have h1 : IsStrictlyPositive (1 : F →L[𝕜] F) :=
      IsStrictlyPositive.iff_of_unital.mpr ⟨one_nonneg_clm, isUnit_one⟩
    rw [weightedHarmonicMean_eq_ringInverse_of_isStrictlyPositive ht h1 h1, Ring.inverse_one,
      weightedArithmeticMean_self, Ring.inverse_one]

/-- Definitional equation for `weightedHarmonicMeanOfIcc`. -/
theorem weightedHarmonicMeanOfIcc_def (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (weightedHarmonicMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op (E := E) = weightedHarmonicMean t := by rfl

/-- Evaluation of `weightedHarmonicMeanOfIcc.op` is `weightedHarmonicMean`. -/
@[simp] theorem weightedHarmonicMeanOfIcc_op (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (A B : E →L[𝕜] E) :
    (weightedHarmonicMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op A B = weightedHarmonicMean t A B := by rfl

/-- Idempotence of the weighted harmonic mean: `weightedHarmonicMean t A A = A`. -/
theorem weightedHarmonicMean_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A : E →L[𝕜] E} (hA : 0 ≤ A) : weightedHarmonicMean t A A = A :=
  (weightedHarmonicMeanOfIcc.{v, u} t ht).op_self hA

/-- On a nontrivial `E`, `weightedHarmonicMeanOfIcc t ht` is symmetric iff `t = 2⁻¹`. -/
theorem isSymmetric_weightedHarmonicMeanOfIcc_iff [Nontrivial E]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (weightedHarmonicMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).IsSymmetric ↔ t = 2⁻¹ := by
  refine ⟨fun hsym ↦ (weightedHarmonicMean_comm_on_nonneg_iff (E := E) ht).mp
      fun A B hA hB ↦ hsym hA hB, fun h ↦ ?_⟩
  subst h; intro F _ _ _ A B hA hB
  rw [weightedHarmonicMeanOfIcc_op, weightedHarmonicMeanOfIcc_op,
    ← harmonicMean_eq_weightedHarmonicMean_half hA hB,
    ← harmonicMean_eq_weightedHarmonicMean_half hB hA, harmonicMean_comm]

/-- The operator harmonic mean `harmonicMean` bundled as a symmetric Kubo–Ando operator mean. -/
def harmonicMeanOfRCLike : KuboAndoMean.{v, u} 𝕜 where
  op A B := harmonicMean A B
  op_nonneg _ _ := harmonicMean_nonneg _ _
  mono hA₁ hB₁ hA hB := by
    rw [harmonicMean_def, harmonicMean_def, ← RCLike.ofReal_ofNat (K := 𝕜) 2]
    exact ofReal_smul_mono (by norm_num) (sotParallelSum_mono hA₁ hB₁ hA hB)
  transformer_le {_ _} _ _ _ _ _ _ C {_ _} hA hB := by
    rw [harmonicMean_def, harmonicMean_def, smul_comp, comp_smul, ← RCLike.ofReal_ofNat (K := 𝕜) 2]
    exact ofReal_smul_mono (by norm_num) (comp_sotParallelSum_comp_le hA hB C)
  tendsto_of_antitone hAa hBa hA₀ hB₀ hAA₀ hBB₀ hAlim hBlim x :=
    (sotParallelSum_tendsto_pointwise_of_antitone hAa hBa hA₀ hB₀ hAA₀ hBB₀
      hAlim hBlim x).const_smul (2 : 𝕜)
  op_one := harmonicMean_self one_nonneg_clm

/-- Definitional equation for `harmonicMeanOfRCLike`. -/
theorem harmonicMeanOfRCLike_def :
    (harmonicMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op (E := E) = harmonicMean := by rfl

/-- Evaluation of `harmonicMeanOfRCLike.op` is `harmonicMean`. -/
@[simp] theorem harmonicMeanOfRCLike_op (A B : E →L[𝕜] E) :
    (harmonicMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op A B = harmonicMean A B := by rfl

/-- `harmonicMeanOfRCLike` is a symmetric Kubo–Ando operator mean. -/
theorem isSymmetric_harmonicMeanOfRCLike :
    (harmonicMeanOfRCLike.{v, u} (𝕜 := 𝕜)).IsSymmetric := fun _ _ ↦ by
  simp only [harmonicMeanOfRCLike_op, harmonicMean_comm]
end BundledInstances
end CanonicalMeans

/-! ### Part C: Harmonic–Arithmetic Sandwich for Symmetric Kubo–Ando Operator Means -/

section SymmetricSandwich
variable {𝕜 : Type u} [RCLike 𝕜]
private lemma isStrictlyPositive_comp_isometry {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {V : E₁ →L[𝕜] E₂} (hV : V† ∘L V = 1) {X : E₂ →L[𝕜] E₂} (hX : IsStrictlyPositive X) :
    IsStrictlyPositive (V† ∘L X ∘L V) := by
  obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hX
  have hsa := (nonneg_iff_isPositive.mp (conj_nonneg V hX.nonneg)).isSelfAdjoint
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hsa, c, hc, fun x ↦ ?_⟩
  have hnorm : ‖V x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := congr_arg (fun T : E₁ →L[𝕜] E₁ ↦ RCLike.re ⟪x, T x⟫_𝕜) hV
    simpa only [comp_apply, adjoint_inner_right, one_apply_eq_self,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] using h
  calc c * ‖x‖ ^ 2 = c * ‖V x‖ ^ 2 := by rw [hnorm]
    _ ≤ RCLike.re ⟪V x, X (V x)⟫_𝕜 := hcoer (V x)
    _ = RCLike.re ⟪x, (V† ∘L X ∘L V) x⟫_𝕜 := by rw [comp_apply, comp_apply, adjoint_inner_right]

private lemma isometry_comp_ringInverse_comp_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {V : E₁ →L[𝕜] E₂} (hV : V† ∘L V = 1) {X : E₂ →L[𝕜] E₂} (hX : IsStrictlyPositive X) :
    V ∘L Ring.inverse (V† ∘L X ∘L V) ∘L V† ≤ Ring.inverse X := by
  have hVXV := isStrictlyPositive_comp_isometry hV hX
  have hblk : 0 ≤ blockOp (Ring.inverse X) V (V†) (V† ∘L X ∘L V) := by
    rw [blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_left
      (IsStrictlyPositive.ringInverse hX)]
    exact ⟨(nonneg_iff_isPositive.mp hVXV.nonneg).isSelfAdjoint,
      by rw [ringInverse_ringInverse_of_isUnit hX.isUnit]⟩
  exact ((blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    (Ring.inverse X) hVXV V).mp hblk).2

private lemma comp_ringInverse_comp_le_ringInverse {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (V : E₁ →L[𝕜] E₂) {M : E₂ →L[𝕜] E₂} {K : E₁ →L[𝕜] E₁}
    (hM : IsStrictlyPositive M) (hK : IsStrictlyPositive K) (hle : V ∘L K ∘L V† ≤ M) :
    V† ∘L Ring.inverse M ∘L V ≤ Ring.inverse K := by
  have hblk : 0 ≤ blockOp M V (V†) (Ring.inverse K) := by
    rw [blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right M
      (IsStrictlyPositive.ringInverse hK) V]
    exact ⟨(nonneg_iff_isPositive.mp hM.nonneg).isSelfAdjoint,
      by rwa [ringInverse_ringInverse_of_isUnit hK.isUnit]⟩
  exact ((blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_left hM
    (Ring.inverse K) V).mp hblk).2

private lemma isStrictlyPositive_blockOp_diag {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {P : E₁ →L[𝕜] E₁} {Q : E₂ →L[𝕜] E₂} (hP : IsStrictlyPositive P) (hQ : IsStrictlyPositive Q) :
    IsStrictlyPositive (blockOp P 0 0 Q) ∧
      Ring.inverse (blockOp P 0 0 Q) = blockOp (Ring.inverse P) 0 0 (Ring.inverse Q) := by
  set W := blockOp (Ring.inverse P) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (Ring.inverse Q)
  have hmul : blockOp P 0 0 Q * W = 1 := by
    simp [W, show P ∘L Ring.inverse P = 1 from Ring.mul_inverse_cancel P hP.isUnit,
      show Q ∘L Ring.inverse Q = 1 from Ring.mul_inverse_cancel Q hQ.isUnit]
  have hmul' : W * blockOp P 0 0 Q = 1 := by
    simp [W, show Ring.inverse P ∘L P = 1 from Ring.inverse_mul_cancel P hP.isUnit,
      show Ring.inverse Q ∘L Q = 1 from Ring.inverse_mul_cancel Q hQ.isUnit]
  have hunit : IsUnit (blockOp P 0 0 Q) := ⟨⟨blockOp P 0 0 Q, W, hmul, hmul'⟩, rfl⟩
  refine ⟨IsStrictlyPositive.iff_of_unital.mpr ⟨blockOp_diag_nonneg hP.nonneg hQ.nonneg, hunit⟩, ?_⟩
  calc Ring.inverse (blockOp P 0 0 Q)
      = (Ring.inverse (blockOp P 0 0 Q) * blockOp P 0 0 Q) * W := by rw [mul_assoc, hmul, mul_one]
    _ = W := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
section SandwichTheorems
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
/-- **Arithmetic upper bound for symmetric Kubo–Ando operator means:** `σ.op A B ≤ (A + B) / 2`. -/
theorem KuboAndoMean.op_le_weightedArithmeticMean_half_of_isSymmetric
    (σ : KuboAndoMean.{v, u} 𝕜) (hσ : σ.IsSymmetric) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    σ.op A B ≤ weightedArithmeticMean (2⁻¹ : ℝ) A B := by
  calc σ.op A B
      = ((1 - 2⁻¹ : ℝ) : 𝕜) • σ.op A B + ((2⁻¹ : ℝ) : 𝕜) • σ.op B A := by
          rw [hσ.op_comm hB hA, ← add_smul, ← RCLike.ofReal_add]; norm_num
    _ ≤ σ.op (((1 - 2⁻¹ : ℝ) : 𝕜) • A + ((2⁻¹ : ℝ) : 𝕜) • B)
          (((1 - 2⁻¹ : ℝ) : 𝕜) • B + ((2⁻¹ : ℝ) : 𝕜) • A) :=
        σ.concave_op (by norm_num) hA hB hB hA
    _ = weightedArithmeticMean (2⁻¹ : ℝ) A B := by
        rw [← weightedArithmeticMean_def, ← weightedArithmeticMean_def,
          weightedArithmeticMean_half_comm B A,
          σ.op_self (weightedArithmeticMean_nonneg (by norm_num) hA hB)]

private lemma harmonicMean_le_op_of_isStrictlyPositive
    (σ : KuboAndoMean.{v, u} 𝕜) (hσ : σ.IsSymmetric)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B ≤ σ.op A B := by
  set P : E →L[𝕜] E := Ring.inverse A; set Q : E →L[𝕜] E := Ring.inverse B
  have hP := IsStrictlyPositive.ringInverse hA; have hQ := IsStrictlyPositive.ringInverse hB
  set c : 𝕜 := (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) with hc_def
  have hc2 : c * c = ((2⁻¹ : ℝ) : 𝕜) := by
    rw [hc_def, ← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let V : E →L[𝕜] WithLp 2 (E × E) := c • (WithLp.inlL 2 𝕜 E E + WithLp.inrL 2 𝕜 E E)
  have hV_adj : V† = c • (WithLp.fstL 2 𝕜 E E + WithLp.sndL 2 𝕜 E E) := by
    dsimp only [V]
    rw [map_smulₛₗ, hc_def, RCLike.conj_ofReal, ← hc_def, map_add, WithLp.adjoint_inlL,
      WithLp.adjoint_inrL]
  have hVV : V† ∘L V = 1 := by
    rw [hV_adj]; ext x; dsimp only [V]
    simp only [comp_apply, smul_apply, add_apply, map_smul, map_add, WithLp.inlL_apply,
      WithLp.inrL_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      add_zero, zero_add, one_apply_eq_self]
    rw [← smul_add, ← two_smul 𝕜 x, smul_smul, smul_smul, hc2, ← RCLike.ofReal_ofNat (K := 𝕜) 2,
      ← RCLike.ofReal_mul]; norm_num
  have hV_diag (T₁ T₂ : E →L[𝕜] E) :
      V† ∘L blockOp T₁ 0 0 T₂ ∘L V = weightedArithmeticMean (2⁻¹ : ℝ) T₁ T₂ := by
    rw [hV_adj]; ext x; dsimp only [V]
    simp only [weightedArithmeticMean_def, comp_apply, smul_apply, add_apply, map_smul, map_add,
      blockOp_apply, WithLp.inlL_apply, WithLp.inrL_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, add_zero, zero_add, map_zero, smul_add, smul_smul, hc2]
    norm_num
  obtain ⟨hX, hXinv⟩ := isStrictlyPositive_blockOp_diag hP hQ
  obtain ⟨hY, hYinv⟩ := isStrictlyPositive_blockOp_diag hQ hP
  set X := blockOp P 0 0 Q; set Y := blockOp Q 0 0 P
  set M := σ.op (Ring.inverse X) (Ring.inverse Y) with hM_def
  have hM : IsStrictlyPositive M :=
    σ.isStrictlyPositive_op (IsStrictlyPositive.ringInverse hX) (IsStrictlyPositive.ringInverse hY)
  have hM_eq : M = blockOp (σ.op A B) 0 0 (σ.op A B) := by
    rw [hM_def, hXinv, hYinv, ringInverse_ringInverse_of_isUnit hA.isUnit,
      ringInverse_ringInverse_of_isUnit hB.isUnit,
      σ.op_blockOp_diag hA.nonneg hB.nonneg hB.nonneg hA.nonneg, hσ.op_comm hB.nonneg hA.nonneg]
  have hS : IsStrictlyPositive (σ.op A B) := σ.isStrictlyPositive_op hA hB
  have hMinv : Ring.inverse M = blockOp (Ring.inverse (σ.op A B)) 0 0 (Ring.inverse (σ.op A B)) :=
    hM_eq ▸ (isStrictlyPositive_blockOp_diag hS hS).2
  set Z := weightedArithmeticMean (2⁻¹ : ℝ) P Q with hZ_def
  have hZ : IsStrictlyPositive Z := by
    have hZ_eq : Z = ((2⁻¹ : ℝ) : 𝕜) • (P + Q) := by
      rw [hZ_def, weightedArithmeticMean_def, smul_add]; norm_num
    exact hZ_eq ▸ isStrictlyPositive_ofReal_smul (by norm_num) (isStrictlyPositive_add hP hQ)
  set K := Ring.inverse Z; have hK := IsStrictlyPositive.ringInverse hZ
  have hVKV_le : V ∘L K ∘L V† ≤ M := by
    have h1 := isometry_comp_ringInverse_comp_le hVV hX
    have h2 := isometry_comp_ringInverse_comp_le hVV hY
    rw [show V† ∘L X ∘L V = Z from hV_diag P Q] at h1
    rw [show V† ∘L Y ∘L V = Z from (hV_diag Q P).trans (weightedArithmeticMean_half_comm Q P)]
      at h2
    have hVKV_nn : 0 ≤ V ∘L K ∘L V† := by
      simpa only [adjoint_adjoint] using conj_nonneg (V†) hK.nonneg
    exact (σ.op_self hVKV_nn).symm.trans_le (σ.mono hVKV_nn hVKV_nn h1 h2)
  have hinv_le := comp_ringInverse_comp_le_ringInverse V hM hK hVKV_le
  rw [hMinv, hV_diag, weightedArithmeticMean_self,
    show Ring.inverse K = Z from ringInverse_ringInverse_of_isUnit hZ.isUnit] at hinv_le
  have hfin := ringInverse_le_ringInverse (IsStrictlyPositive.ringInverse hS) hinv_le
  rwa [ringInverse_ringInverse_of_isUnit hS.isUnit,
    ← harmonicMean_eq_ringInverse_of_isStrictlyPositive hA hB] at hfin

/-- **Harmonic lower bound for symmetric Kubo–Ando means:** `harmonicMean A B ≤ σ.op A B`. -/
theorem KuboAndoMean.harmonicMean_le_op_of_isSymmetric
    (σ : KuboAndoMean.{v, u} 𝕜) (hσ : σ.IsSymmetric) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    harmonicMean A B ≤ σ.op A B := by
  obtain ⟨hAa, hAle, hAsp, hAlim⟩ := perturbation_seq_props hA
  obtain ⟨hBa, hBle, hBsp, hBlim⟩ := perturbation_seq_props hB
  have hHlim := (harmonicMeanOfRCLike.{v, u} (𝕜 := 𝕜)).tendsto_of_antitone
    hAa hBa hA hB hAle hBle hAlim hBlim
  have hσlim := σ.tendsto_of_antitone hAa hBa hA hB hAle hBle hAlim hBlim
  refine le_of_isSelfAdjoint_of_re_inner_le
    (isSelfAdjoint_harmonicMean A B) (σ.isSelfAdjoint_op hA hB) fun x ↦ ?_
  have hlhs : Filter.Tendsto
      (fun n : ℕ ↦ RCLike.re ⟪(harmonicMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op
        (A + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1) (B + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1) x, x⟫_𝕜)
      Filter.atTop (nhds (RCLike.re ⟪harmonicMean A B x, x⟫_𝕜)) := by
    simpa only [Function.comp_def, harmonicMeanOfRCLike_op] using
      RCLike.continuous_re.continuousAt.tendsto.comp ((hHlim x).inner tendsto_const_nhds)
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ RCLike.re ⟪σ.op (A + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1)
        (B + (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) • 1) x, x⟫_𝕜)
      Filter.atTop (nhds (RCLike.re ⟪σ.op A B x, x⟫_𝕜)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp ((hσlim x).inner tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n : ℕ ↦ by
    simpa only [harmonicMeanOfRCLike_op] using
      re_inner_le_of_le (harmonicMean_le_op_of_isStrictlyPositive σ hσ (hAsp n) (hBsp n)) x)
end SandwichTheorems
end SymmetricSandwich

/-! ### Part D: Two-by-Two Indefinite Counterexample for the Operator Harmonic Mean -/

section IndefiniteCounterexample
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Concrete `2 × 2` indefinite counterexample** on `EuclideanSpace 𝕜 (Fin 2)`: `A = diag(1, 4)`,
`B = diag(4, 1)`, and `X = [[0, 2], [2, 0]]` satisfy `± X ≤ A, B` and `harmonicMean A B = (8/5) • 1`
while `⟪(harmonicMean A B - X) (e₀ + e₁), e₀ + e₁⟫_𝕜 = -4 / 5` and `¬ (X ≤ harmonicMean A B)`. -/
theorem indefinite_harmonicMean_counterexample_finTwo :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    let A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      InnerProductSpace.rankOne 𝕜 e₀ e₀ + (4 : 𝕜) • InnerProductSpace.rankOne 𝕜 e₁ e₁
    let B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      (4 : 𝕜) • InnerProductSpace.rankOne 𝕜 e₀ e₀ + InnerProductSpace.rankOne 𝕜 e₁ e₁
    let X : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      (2 : 𝕜) • (InnerProductSpace.rankOne 𝕜 e₀ e₁ + InnerProductSpace.rankOne 𝕜 e₁ e₀)
    let v : EuclideanSpace 𝕜 (Fin 2) := e₀ + e₁
    IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ IsSelfAdjoint X ∧ ¬ (0 ≤ X) ∧
      (-A ≤ X ∧ X ≤ A) ∧ (-B ≤ X ∧ X ≤ B) ∧ harmonicMean A B = ((8 / 5 : ℝ) : 𝕜) • 1 ∧
      ⟪(harmonicMean A B - X) v, v⟫_𝕜 = ((-4 / 5 : ℝ) : 𝕜) ∧ ¬ (X ≤ harmonicMean A B) := by
  intro e₀ e₁ A B X v
  let P₀ := InnerProductSpace.rankOne 𝕜 e₀ e₀; let P₁ := InnerProductSpace.rankOne 𝕜 e₁ e₁
  have hP₀ : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP₁ : 0 ≤ P₁ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have hsum : P₀ + P₁ = 1 := by
    ext x i
    simp only [P₀, P₁, add_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, EuclideanSpace.inner_single_left,
      map_one, one_mul, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp
  have h1 : IsStrictlyPositive (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨one_nonneg_clm, isUnit_one⟩
  have h3 (Q : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) (hQ : 0 ≤ Q) :
      0 ≤ (3 : 𝕜) • Q := by
    rw [← RCLike.ofReal_ofNat (K := 𝕜) 3]; exact ofReal_smul_nonneg (by norm_num) hQ
  have hA : IsStrictlyPositive A := by
    have hA_eq : A = 1 + (3 : 𝕜) • P₁ := by
      rw [← hsum]; ext x i
      simp only [A, P₀, P₁, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact hA_eq ▸ isStrictlyPositive_add_nonneg h1 (h3 P₁ hP₁)
  have hB : IsStrictlyPositive B := by
    have hB_eq : B = 1 + (3 : 𝕜) • P₀ := by
      rw [← hsum]; ext x i
      simp only [B, P₀, P₁, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact hB_eq ▸ isStrictlyPositive_add_nonneg h1 (h3 P₀ hP₀)
  have hXsa : IsSelfAdjoint X := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [coe_coe, X, smul_apply, add_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, inner_conj_symm, map_ofNat]; ring
  have hX_not_nn : ¬ (0 ≤ X) := fun hXnn ↦ by
    have hw_nn := (nonneg_iff_isPositive.mp hXnn).re_inner_nonneg_right (e₀ - e₁)
    have hXw : ⟪e₀ - e₁, X (e₀ - e₁)⟫_𝕜 = (-4 : 𝕜) := by
      simp only [X, e₀, e₁, smul_apply, add_apply, InnerProductSpace.rankOne_apply,
        inner_sub_left, inner_sub_right, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]; norm_num
    rw [hXw] at hw_nn; norm_num at hw_nn
  have hrank (a b : ℝ) (M : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (hM : ∀ (x : EuclideanSpace 𝕜 (Fin 2)) (i : Fin 2), (M x) i =
        ((a : 𝕜) * x.ofLp 0 + (b : 𝕜) * x.ofLp 1) * (if i = 0 then (a : 𝕜) else (b : 𝕜))) :
      IsPositive M := by
    suffices M = InnerProductSpace.rankOne 𝕜 ((a : 𝕜) • e₀ + (b : 𝕜) • e₁)
        ((a : 𝕜) • e₀ + (b : 𝕜) • e₁) from this ▸ InnerProductSpace.isPositive_rankOne_self _
    ext x i; rw [hM x i]
    simp only [e₀, e₁, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, RCLike.conj_ofReal, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp
  have hXA : X ≤ A := le_def.mpr <| hrank 1 (-2) (A - X) fun x i ↦ by
    simp only [A, X, e₀, e₁, sub_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      EuclideanSpace.inner_single_left, map_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp only [Fin.isValue] <;> push_cast <;> ring
  have hnegXA : -A ≤ X := by
    rw [le_def, sub_neg_eq_add]; exact hrank 1 2 (X + A) fun x i ↦ by
      simp only [A, X, e₀, e₁, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
        EuclideanSpace.inner_single_left, map_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply]
      fin_cases i <;> simp only [Fin.isValue] <;> push_cast <;> ring
  have hXB : X ≤ B := le_def.mpr <| hrank 2 (-1) (B - X) fun x i ↦ by
    simp only [B, X, e₀, e₁, sub_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      EuclideanSpace.inner_single_left, map_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp only [Fin.isValue] <;> push_cast <;> ring
  have hnegXB : -B ≤ X := by
    rw [le_def, sub_neg_eq_add]; exact hrank 2 1 (X + B) fun x i ↦ by
      simp only [B, X, e₀, e₁, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
        EuclideanSpace.inner_single_left, map_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply]
      fin_cases i <;> simp only [Fin.isValue] <;> push_cast <;> ring
  have hAB_mul : A * B = (4 : 𝕜) • 1 := by
    ext x i; simp only [mul_apply_eq_comp, A, B, add_apply, smul_apply, e₀, e₁,
      InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, one_apply_eq_self, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp
  have hAB_add : A + B = ((5 : ℝ) : 𝕜) • 1 := by
    have h5 : A + B = (5 : 𝕜) • 1 := by
      rw [← hsum, smul_add]; ext x i
      simp only [A, B, P₀, P₁, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simpa only [RCLike.ofReal_ofNat] using h5
  have hharm : harmonicMean A B = ((8 / 5 : ℝ) : 𝕜) • 1 := by
    rw [harmonicMean_def, sotParallelSum_eq_comp_ringInverse_add_of_isStrictlyPositive hA hB,
      hAB_add, ringInverse_ofReal_smul_of_isUnit (by norm_num) isUnit_one, Ring.inverse_one,
      ← mul_def, ← mul_def, smul_mul_assoc, one_mul, mul_smul_comm, hAB_mul,
      ← RCLike.ofReal_ofNat (K := 𝕜) 4, ← RCLike.ofReal_ofNat (K := 𝕜) 2, smul_smul, smul_smul,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]; norm_num
  have hv_eval : ⟪(harmonicMean A B - X) v, v⟫_𝕜 = ((-4 / 5 : ℝ) : 𝕜) := by
    rw [hharm]; simp only [v, X, e₀, e₁, sub_apply, smul_apply, one_apply_eq_self, add_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, inner_add_left, inner_add_right,
      inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_ofReal, map_ofNat,
      EuclideanSpace.single, PiLp.single_apply]; norm_num; push_cast; ring
  have hnot_le : ¬ (X ≤ harmonicMean A B) := fun hle ↦ by
    have hnn := (le_def.mp hle).re_inner_nonneg_left v
    rw [hv_eval, RCLike.ofReal_re] at hnn; linarith
  exact ⟨hA, hB, hXsa, hX_not_nn, ⟨hnegXA, hXA⟩, ⟨hnegXB, hXB⟩, hharm, hv_eval, hnot_le⟩

/-- Existential `2 × 2` indefinite counterexample on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem exists_indefinite_two_sided_le_not_le_harmonicMean_finTwo :
    ∃ A B X : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ IsSelfAdjoint X ∧ ¬ (0 ≤ X) ∧
        (-A ≤ X ∧ X ≤ A) ∧ (-B ≤ X ∧ X ≤ B) ∧
        harmonicMean A B = ((8 / 5 : ℝ) : 𝕜) • 1 ∧ ¬ (X ≤ harmonicMean A B) := by
  obtain ⟨hA, hB, hXsa, hXnn, hAX, hBX, hharm, _, hnot_le⟩ :=
    indefinite_harmonicMean_counterexample_finTwo (𝕜 := 𝕜)
  exact ⟨_, _, _, hA, hB, hXsa, hXnn, hAX, hBX, hharm, hnot_le⟩
end IndefiniteCounterexample
end ContinuousLinearMap
