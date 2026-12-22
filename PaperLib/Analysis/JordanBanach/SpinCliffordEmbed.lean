/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import PaperLib.Analysis.JordanBanach.OrderStateCone

/-!
# Hilbert Spin Factors, Clifford $C^*$-Embeddings, and the Separating JC-Speciality Envelope

This module formalizes the Hanche-Olsen and Størmer Chapter 6 and §7.1 spin-factor and
speciality-envelope prerequisites for the Shirshov–Cohn theorem on unital JB-algebras:

1. **Hilbert-space spin factor JB-algebras (`SpinFactor (innerBilin V)`)**: for any real
   Hilbert space `V`, `SpinFactor (innerBilin V)` with `‖(α, u)‖ = |α| + ‖u‖` is a
   unital `JBAlgebra`, functorial under `ℝ`-linear isometries `V →ₗᵢ[ℝ] W`.
2. **Spin–Clifford maps (`IsSpinCliffordMap`) and isometric $C^*$-realization**: self-adjoint
   Clifford maps `s : V →ₗ[ℝ] B` induce isometric Jordan embeddings `spinCliffordHom`.
3. **Pauli realizations and general Hilbert spin-factor Shirshov–Cohn
   (`shirshovCohn_spinFactor_innerBilin`)**: closed `0`-binder Clifford maps on `ℝ²` and `ℝ³`, plus
   isometric $C^*$-embedding of `adjoinTwo ℝ a b` for arbitrary Hilbert spaces `V : Type u`.
4. **Dependent $\ell^\infty$-direct sums (`BoundedCStarPi`) and separating JC-speciality
   (`exists_isometry_cstarSelfAdjoint_iff_separating`, `shirshovCohn_iff_adjoinTwo_separating`)**:
   isometric $C^*$-embeddability in `Type u` is equivalent to nonzero $C^*$-separation.

## Main declarations

* `JBAlgebra.SpinCliffordEmbed.innerBilin`,
  `JBAlgebra.SpinCliffordEmbed.instJBAlgebraSpinFactorInnerBilin`,
  `JBAlgebra.SpinCliffordEmbed.IsSpinCliffordMap`,
  `JBAlgebra.SpinCliffordEmbed.spinCliffordHom`,
  `JBAlgebra.SpinCliffordEmbed.isometry_spinCliffordHom`,
  `JBAlgebra.SpinCliffordEmbed.shirshovCohn_spinFactor_innerBilin`,
  `JBAlgebra.SpinCliffordEmbed.BoundedCStarPi`,
  `JBAlgebra.SpinCliffordEmbed.directSumJordanHom`,
  `JBAlgebra.SpinCliffordEmbed.exists_isometry_cstarSelfAdjoint_iff_separating`,
  `JBAlgebra.SpinCliffordEmbed.shirshovCohn_iff_adjoinTwo_separating`,
  `JBAlgebra.SpinCliffordEmbed.not_isSpinCliffordMap_scalarOne`
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib (NormSymAlg)
open scoped JordanAlgHom

namespace JBAlgebra.SpinCliffordEmbed

open scoped JBAlgebra.OrderStateCone

/-! ### 1. Hilbert-Space Spin Factor JB-Algebras -/

section InnerSpinFactorJB

/-- Canonical symmetric `ℝ`-bilinear form `(u, v) ↦ ⟪u, v⟫_ℝ` on a real inner product space `V`. -/
def innerBilin (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ u v)
    (fun u₁ u₂ v ↦ inner_add_left u₁ u₂ v)
    (fun c u v ↦ real_inner_smul_left u v c)
    (fun u v₁ v₂ ↦ inner_add_right u v₁ v₂)
    (fun c u v ↦ real_inner_smul_right u v c)

/-- Pointwise evaluation of `innerBilin V`. -/
@[scoped simp]
theorem innerBilin_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    innerBilin V u v = inner ℝ u v := rfl

/-- Symmetry `Fact` instance equipping `SpinFactor (innerBilin V)` with its canonical
commutative Jordan `ℝ`-algebra structure. -/
scoped instance instFactIsSymmInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Fact (innerBilin V).IsSymm :=
  ⟨⟨fun u v ↦ real_inner_comm v u⟩⟩

/-- Spectral spin-factor norm `‖x‖ = |x.scalar| + ‖x.vec‖` on
`SpinFactor (innerBilin V)`. -/
scoped instance instNormSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Norm (SpinFactor (innerBilin V)) :=
  ⟨fun x ↦ |x.scalar| + ‖x.vec‖⟩

/-- Distance `dist x y = |x.scalar - y.scalar| + ‖x.vec - y.vec‖` on
`SpinFactor (innerBilin V)`. -/
scoped instance instDistSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Dist (SpinFactor (innerBilin V)) :=
  ⟨fun x y ↦ |x.scalar - y.scalar| + ‖x.vec - y.vec‖⟩

/-- Extended distance on `SpinFactor (innerBilin V)`. -/
scoped instance instEDistSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : EDist (SpinFactor (innerBilin V)) :=
  ⟨fun x y ↦ ENNReal.ofReal (|x.scalar - y.scalar| + ‖x.vec - y.vec‖)⟩

/-- Defining formula `‖x‖ = |x.scalar| + ‖x.vec‖` for the Hilbert spin-factor JB norm. -/
@[scoped simp]
theorem norm_spinFactor_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpinFactor (innerBilin V)) :
    ‖x‖ = |x.scalar| + ‖x.vec‖ := rfl

/-- Spectral eigenvalue formula `‖x‖ = max |x.scalar + ‖x.vec‖| |x.scalar - ‖x.vec‖|` for the
spin-factor norm (Hanche-Olsen and Størmer, equation (6.3)). -/
theorem norm_spinFactor_eq_max_abs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpinFactor (innerBilin V)) :
    ‖x‖ = max |x.scalar + ‖x.vec‖| |x.scalar - ‖x.vec‖| := by
  rw [norm_spinFactor_def]
  have hv : 0 ≤ ‖x.vec‖ := norm_nonneg x.vec
  by_cases hs : 0 ≤ x.scalar
  · have h1 : |x.scalar + ‖x.vec‖| = x.scalar + ‖x.vec‖ := abs_of_nonneg (add_nonneg hs hv)
    have h2 : |x.scalar - ‖x.vec‖| ≤ x.scalar + ‖x.vec‖ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hs, h1, max_eq_left h2]
  · have hs_neg : x.scalar < 0 := lt_of_not_ge hs
    have h1 : |x.scalar - ‖x.vec‖| = -x.scalar + ‖x.vec‖ := by
      rw [← abs_neg, show -(x.scalar - ‖x.vec‖) = -x.scalar + ‖x.vec‖ by ring,
        abs_of_nonneg (by linarith)]
    have h2 : |x.scalar + ‖x.vec‖| ≤ -x.scalar + ‖x.vec‖ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_neg hs_neg, h1, max_eq_right h2]

/-- `NormedAddCommGroup` structure on `SpinFactor (innerBilin V)`. -/
scoped instance instNormedAddCommGroupSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : NormedAddCommGroup (SpinFactor (innerBilin V)) :=
  { (inferInstance : AddCommGroup (SpinFactor (innerBilin V))) with
    dist_self := fun x ↦ by
      change |x.scalar - x.scalar| + ‖x.vec - x.vec‖ = 0
      simp
    dist_comm := fun x y ↦ by
      change |x.scalar - y.scalar| + ‖x.vec - y.vec‖ = |y.scalar - x.scalar| + ‖y.vec - x.vec‖
      rw [abs_sub_comm, norm_sub_rev]
    dist_triangle := fun x y z ↦ by
      change |x.scalar - z.scalar| + ‖x.vec - z.vec‖ ≤
        (|x.scalar - y.scalar| + ‖x.vec - y.vec‖) + (|y.scalar - z.scalar| + ‖y.vec - z.vec‖)
      have hs : |x.scalar - z.scalar| ≤ |x.scalar - y.scalar| + |y.scalar - z.scalar| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (x.scalar - y.scalar) (y.scalar - z.scalar)
      have hv := norm_sub_le_norm_sub_add_norm_sub x.vec y.vec z.vec
      linarith
    edist_dist := fun _ _ ↦ rfl
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      change |x.scalar - y.scalar| + ‖x.vec - y.vec‖ = 0 at h
      have hs_nn : 0 ≤ |x.scalar - y.scalar| := abs_nonneg _
      have hv_nn : 0 ≤ ‖x.vec - y.vec‖ := norm_nonneg _
      exact SpinFactor.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
        (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
    dist_eq := fun x y ↦ by
      change |x.scalar - y.scalar| + ‖x.vec - y.vec‖ = |-x.scalar + y.scalar| + ‖-x.vec + y.vec‖
      rw [neg_add_eq_sub, neg_add_eq_sub, abs_sub_comm, norm_sub_rev] }

/-- `NormedSpace ℝ` structure on `SpinFactor (innerBilin V)`. -/
scoped instance instNormedSpaceSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : NormedSpace ℝ (SpinFactor (innerBilin V)) :=
  { (inferInstance : Module ℝ (SpinFactor (innerBilin V))) with
    norm_smul_le := fun r x ↦ by
      change |r * x.scalar| + ‖r • x.vec‖ ≤ ‖r‖ * (|x.scalar| + ‖x.vec‖)
      rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_add] }

/-- Completeness of `SpinFactor (innerBilin V)` when `V` is complete. -/
scoped instance instCompleteSpaceSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] :
    CompleteSpace (SpinFactor (innerBilin V)) := by
  let e : SpinFactor (innerBilin V) ≃L[ℝ] ℝ × V :=
    LinearEquiv.toContinuousLinearEquivOfBounds
      { toFun := fun x ↦ (x.scalar, x.vec)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } 1 2
      (fun x ↦ by
        rw [one_mul, Prod.norm_def, max_le_iff]
        refine ⟨?_, ?_⟩
        · change |x.scalar| ≤ |x.scalar| + ‖x.vec‖
          linarith [norm_nonneg x.vec]
        · change ‖x.vec‖ ≤ |x.scalar| + ‖x.vec‖
          linarith [abs_nonneg x.scalar])
      (fun p ↦ by
        change |p.1| + ‖p.2‖ ≤ 2 * ‖p‖
        have h1 : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
        have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        linarith)
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).2 inferInstance

/-- Submultiplicativity `‖x * y‖ ≤ ‖x‖ * ‖y‖` on `SpinFactor (innerBilin V)`. -/
theorem norm_mul_le_spinFactor_innerBilin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : SpinFactor (innerBilin V)) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_spinFactor_def, norm_spinFactor_def, norm_spinFactor_def,
    SpinFactor.mul_scalar, SpinFactor.mul_vec, innerBilin_apply]
  calc
    |x.scalar * y.scalar + inner ℝ x.vec y.vec| + ‖x.scalar • y.vec + y.scalar • x.vec‖
        ≤ (|x.scalar * y.scalar| + |inner ℝ x.vec y.vec|) +
            (‖x.scalar • y.vec‖ + ‖y.scalar • x.vec‖) :=
          add_le_add (abs_add_le _ _) (norm_add_le _ _)
    _ ≤ (|x.scalar| * |y.scalar| + ‖x.vec‖ * ‖y.vec‖) +
          (|x.scalar| * ‖y.vec‖ + |y.scalar| * ‖x.vec‖) := by
          rw [abs_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
          exact abs_real_inner_le_norm x.vec y.vec
    _ = (|x.scalar| + ‖x.vec‖) * (|y.scalar| + ‖y.vec‖) := by ring

/-- Exact JB square-norm identity `‖x * x‖ = ‖x‖ ^ 2` on `SpinFactor (innerBilin V)`. -/
theorem norm_mul_self_spinFactor_innerBilin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : SpinFactor (innerBilin V)) :
    ‖x * x‖ = ‖x‖ ^ 2 := by
  rw [norm_spinFactor_def, norm_spinFactor_def, SpinFactor.mul_scalar,
    SpinFactor.mul_vec, innerBilin_apply, real_inner_self_eq_norm_sq, ← sq]
  have hvec : x.scalar • x.vec + x.scalar • x.vec = (2 * x.scalar) • x.vec := by module
  rw [abs_of_nonneg (add_nonneg (sq_nonneg x.scalar) (sq_nonneg ‖x.vec‖)), hvec, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [sq_abs x.scalar, add_sq |x.scalar| ‖x.vec‖]

/-- Exact JB positivity-norm inequality `‖x * x‖ ≤ ‖x * x + y * y‖` on
`SpinFactor (innerBilin V)`. -/
theorem norm_mul_self_le_add_spinFactor_innerBilin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : SpinFactor (innerBilin V)) :
    ‖x * x‖ ≤ ‖x * x + y * y‖ := by
  rw [norm_mul_self_spinFactor_innerBilin, norm_spinFactor_def (x * x + y * y),
    norm_spinFactor_def x, SpinFactor.add_scalar, SpinFactor.add_vec,
    SpinFactor.mul_scalar, SpinFactor.mul_scalar,
    SpinFactor.mul_vec, SpinFactor.mul_vec, innerBilin_apply,
    innerBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq x.scalar,
    ← sq y.scalar]
  have hnn : 0 ≤ (x.scalar ^ 2 + ‖x.vec‖ ^ 2) + (y.scalar ^ 2 + ‖y.vec‖ ^ 2) := by positivity
  have hvec : (x.scalar • x.vec + x.scalar • x.vec) + (y.scalar • y.vec + y.scalar • y.vec) =
      (2 : ℝ) • (x.scalar • x.vec + y.scalar • y.vec) := by module
  rw [abs_of_nonneg hnn, hvec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htri : |x.scalar| * ‖x.vec‖ ≤
      ‖x.scalar • x.vec + y.scalar • y.vec‖ + |y.scalar| * ‖y.vec‖ := by
    have h1 : ‖x.scalar • x.vec‖ ≤
        ‖x.scalar • x.vec + y.scalar • y.vec‖ + ‖-(y.scalar • y.vec)‖ := by
      simpa only [add_neg_cancel_right] using
        norm_add_le (x.scalar • x.vec + y.scalar • y.vec) (-(y.scalar • y.vec))
    simpa only [norm_neg, norm_smul, Real.norm_eq_abs] using h1
  nlinarith [sq_abs x.scalar, sq_abs y.scalar, sq_nonneg (|y.scalar| - ‖y.vec‖)]

/-- `JordanBanachAlgebra ℝ` structure on `SpinFactor (innerBilin V)` for any real
Hilbert space `V`. -/
scoped instance instJordanBanachAlgebraSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] :
    JordanBanachAlgebra ℝ (SpinFactor (innerBilin V)) where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le := norm_mul_le_spinFactor_innerBilin

/-- **Type $I_2$ spin-factor JB-algebra theorem (Hanche-Olsen and Størmer, Proposition 6.1.3):**
for any real Hilbert space `V`, `SpinFactor (innerBilin V)` is a unital `JBAlgebra`. -/
scoped instance instJBAlgebraSpinFactorInnerBilin (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] :
    JBAlgebra (SpinFactor (innerBilin V)) where
  norm_mul_self := norm_mul_self_spinFactor_innerBilin
  norm_mul_self_le_add := norm_mul_self_le_add_spinFactor_innerBilin

/-- Any `ℝ`-linear isometry `L : V →ₗᵢ[ℝ] W` between real inner product spaces induces a unital
Jordan algebra homomorphism `SpinFactor (innerBilin V) →ⱼ[ℝ]
SpinFactor (innerBilin W)`. -/
def mapLinearIsometry {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →ₗᵢ[ℝ] W) :
    SpinFactor (innerBilin V) →ⱼ[ℝ] SpinFactor (innerBilin W) where
  toFun x := ⟨x.scalar, L x.vec⟩
  map_one' := SpinFactor.ext rfl (map_zero L)
  map_mul' x y := SpinFactor.ext
    (by simp [L.inner_map_map]) (by simp [map_add, map_smul])
  map_zero' := SpinFactor.ext rfl (map_zero L)
  map_add' x y := SpinFactor.ext rfl (map_add L x.vec y.vec)
  map_smul' r x := SpinFactor.ext rfl (map_smul L r x.vec)

/-- Pointwise scalar part of `mapLinearIsometry L`. -/
@[scoped simp]
theorem mapLinearIsometry_scalar {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →ₗᵢ[ℝ] W)
    (x : SpinFactor (innerBilin V)) :
    (mapLinearIsometry L x).scalar = x.scalar := rfl

/-- Pointwise vector part of `mapLinearIsometry L`. -/
@[scoped simp]
theorem mapLinearIsometry_vec {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →ₗᵢ[ℝ] W)
    (x : SpinFactor (innerBilin V)) :
    (mapLinearIsometry L x).vec = L x.vec := rfl

/-- `mapLinearIsometry L` is an isometry. -/
theorem isometry_mapLinearIsometry {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →ₗᵢ[ℝ] W) :
    Isometry (mapLinearIsometry L) :=
  AddMonoidHomClass.isometry_of_norm (mapLinearIsometry L) fun x ↦ by simp [L.norm_map]

end InnerSpinFactorJB

/-! ### 2. Self-Adjoint Clifford Spin Maps and Isometric $C^*$-Embedding -/

section SpinCliffordMaps

/-- An `ℝ`-linear map `s : V →ₗ[ℝ] B` from a real inner product space `V` into a unital complex
$C^*$-algebra `B` is a *spin–Clifford map* (`IsSpinCliffordMap s`) if every `s u` is self-adjoint,
`s u * s u = (‖u‖ ^ 2 : ℝ) • 1`, and `s u ≠ ± ‖u‖ • 1` for every nonzero `u : V`. -/
def IsSpinCliffordMap {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] (s : V →ₗ[ℝ] B) : Prop :=
  (∀ u : V, IsSelfAdjoint (s u)) ∧
    (∀ u : V, s u * s u = (‖u‖ ^ 2 : ℝ) • (1 : B)) ∧
    (∀ u : V, u ≠ 0 → s u ≠ ‖u‖ • (1 : B) ∧ s u ≠ -(‖u‖ • (1 : B)))

/-- Definitional unfolding of `IsSpinCliffordMap`. -/
@[scoped simp]
theorem isSpinCliffordMap_iff {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] {s : V →ₗ[ℝ] B} :
    IsSpinCliffordMap s ↔
      (∀ u : V, IsSelfAdjoint (s u)) ∧
        (∀ u : V, s u * s u = (‖u‖ ^ 2 : ℝ) • (1 : B)) ∧
        (∀ u : V, u ≠ 0 → s u ≠ ‖u‖ • (1 : B) ∧ s u ≠ -(‖u‖ • (1 : B))) :=
  Iff.rfl

private lemma anticomm_of_mul_self_eq {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] {s : V →ₗ[ℝ] B} (hsq : ∀ u : V, s u * s u = (‖u‖ ^ 2 : ℝ) • (1 : B))
    (u v : V) :
    s u * s v + s v * s u = (2 * inner ℝ u v) • (1 : B) := by
  have h1 : s (u + v) * s (u + v) = s u * s u + (s u * s v + s v * s u) + s v * s v := by
    rw [map_add, mul_add, add_mul, add_mul]
    abel
  rw [hsq (u + v), hsq u, hsq v, norm_add_sq_real u v] at h1
  have hrhs : (‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 : ℝ) • (1 : B) =
      (‖u‖ ^ 2 : ℝ) • (1 : B) + (2 * inner ℝ u v) • (1 : B) + (‖v‖ ^ 2 : ℝ) • (1 : B) := by
    rw [add_smul, add_smul]
  rw [hrhs] at h1
  have hsub := congrArg (fun z : B ↦ z - (‖u‖ ^ 2 : ℝ) • (1 : B) - (‖v‖ ^ 2 : ℝ) • (1 : B)) h1
  have hl : (‖u‖ ^ 2 : ℝ) • (1 : B) + (2 * inner ℝ u v) • (1 : B) + (‖v‖ ^ 2 : ℝ) • (1 : B) -
      (‖u‖ ^ 2 : ℝ) • (1 : B) - (‖v‖ ^ 2 : ℝ) • (1 : B) =
      (2 * inner ℝ u v) • (1 : B) := by abel
  have hr : (‖u‖ ^ 2 : ℝ) • (1 : B) + (s u * s v + s v * s u) + (‖v‖ ^ 2 : ℝ) • (1 : B) -
      (‖u‖ ^ 2 : ℝ) • (1 : B) - (‖v‖ ^ 2 : ℝ) • (1 : B) =
      s u * s v + s v * s u := by abel
  rw [hl, hr] at hsub
  exact hsub.symm

/-- Polarized Clifford anticommutation law `s u * s v + s v * s u = (2 * ⟪u, v⟫_ℝ) • 1`. -/
theorem IsSpinCliffordMap.anticomm {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] {s : V →ₗ[ℝ] B} (hs : IsSpinCliffordMap s) (u v : V) :
    s u * s v + s v * s u = (2 * inner ℝ u v) • (1 : B) :=
  anticomm_of_mul_self_eq hs.2.1 u v

/-- **Automatic non-scalarity in dimension $\ge 2$:** if every nonzero `u : V` admits a nonzero
orthogonal vector `v` (`⟪u, v⟫_ℝ = 0`) and `[Nontrivial B]`, then any self-adjoint `ℝ`-linear map
`s : V →ₗ[ℝ] B` satisfying `s u * s u = (‖u‖ ^ 2 : ℝ) • 1` is automatically a spin–Clifford map. -/
theorem isSpinCliffordMap_of_exists_orthogonal {V B : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CStarAlgebra B] [Nontrivial B] {s : V →ₗ[ℝ] B}
    (hsa : ∀ u : V, IsSelfAdjoint (s u))
    (hsq : ∀ u : V, s u * s u = (‖u‖ ^ 2 : ℝ) • (1 : B))
    (horth : ∀ u : V, u ≠ 0 → ∃ v : V, v ≠ 0 ∧ inner ℝ u v = 0) :
    IsSpinCliffordMap s := by
  refine ⟨hsa, hsq, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_ne, huv0⟩ := horth u hu
  have hanti := anticomm_of_mul_self_eq hsq u v
  rw [huv0, mul_zero, zero_smul] at hanti
  have hnot_scalar : ∀ c : ℝ, c ≠ 0 → s u ≠ c • (1 : B) := by
    intro c hc hsu
    rw [hsu, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← two_smul ℝ (c • s v),
      smul_smul] at hanti
    have h2c : (2 * c : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hc
    have hsv0 : s v = 0 := by
      have h := congrArg ((2 * c : ℝ)⁻¹ • ·) hanti
      simpa only [smul_smul, inv_mul_cancel₀ h2c, one_smul, smul_zero] using h
    have hv_sq := hsq v
    rw [hsv0, zero_mul] at hv_sq
    have hv_norm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    have h10 : (1 : B) = 0 := by
      have h := congrArg ((‖v‖ ^ 2 : ℝ)⁻¹ • ·) hv_sq.symm
      simpa only [smul_smul, inv_mul_cancel₀ hv_norm, one_smul, smul_zero] using h
    exact one_ne_zero h10
  have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  refine ⟨hnot_scalar ‖u‖ hunorm, ?_⟩
  rw [← neg_smul]
  exact hnot_scalar (-‖u‖) (neg_ne_zero.mpr hunorm)

/-- Unital Jordan homomorphism `SpinFactor (innerBilin V) →ⱼ[ℝ]
CStarAlgebra.selfAdjointSubalgebra B` sending `(α, u) ↦ α • 1 + s u` for a spin–Clifford map `s`. -/
def spinCliffordHom {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] {s : V →ₗ[ℝ] B} (hs : IsSpinCliffordMap s) :
    SpinFactor (innerBilin V) →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B where
  toFun x :=
    ⟨NormSymAlg.toNormSym ℝ (x.scalar • (1 : B) + s x.vec),
      CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
        simpa only [NormSymAlg.ofNormSym_toNormSym] using
          ((IsSelfAdjoint.all x.scalar).smul (IsSelfAdjoint.one B)).add (hs.1 x.vec))⟩
  map_one' := by
    ext1
    apply NormSymAlg.ext
    change (1 : ℝ) • (1 : B) + s 0 = 1
    rw [one_smul, map_zero, add_zero]
  map_mul' x y := by
    ext1
    apply NormSymAlg.ext
    change (x.scalar * y.scalar + inner ℝ x.vec y.vec) • (1 : B) +
        s (x.scalar • y.vec + y.scalar • x.vec) =
      ⅟(2 : ℝ) •
        ((x.scalar • (1 : B) + s x.vec) * (y.scalar • (1 : B) + s y.vec) +
          (y.scalar • (1 : B) + s y.vec) * (x.scalar • (1 : B) + s x.vec))
    have hexp :
        (x.scalar • (1 : B) + s x.vec) * (y.scalar • (1 : B) + s y.vec) +
          (y.scalar • (1 : B) + s y.vec) * (x.scalar • (1 : B) + s x.vec) =
        (2 * (x.scalar * y.scalar)) • (1 : B) +
          (2 : ℝ) • (x.scalar • s y.vec + y.scalar • s x.vec) +
          (s x.vec * s y.vec + s y.vec * s x.vec) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hexp, hs.anticomm x.vec y.vec, map_add, map_smul, map_smul]
    have hcomb :
        (2 * (x.scalar * y.scalar)) • (1 : B) +
          (2 : ℝ) • (x.scalar • s y.vec + y.scalar • s x.vec) +
          (2 * inner ℝ x.vec y.vec) • (1 : B) =
        (2 : ℝ) • ((x.scalar * y.scalar + inner ℝ x.vec y.vec) • (1 : B) +
          (x.scalar • s y.vec + y.scalar • s x.vec)) := by module
    rw [hcomb, invOf_smul_smul]
  map_zero' := by
    ext1
    apply NormSymAlg.ext
    change (0 : ℝ) • (1 : B) + s 0 = 0
    rw [zero_smul, map_zero, add_zero]
  map_add' x y := by
    ext1
    apply NormSymAlg.ext
    change (x.scalar + y.scalar) • (1 : B) + s (x.vec + y.vec) =
      (x.scalar • (1 : B) + s x.vec) + (y.scalar • (1 : B) + s y.vec)
    rw [add_smul, map_add]
    abel
  map_smul' r x := by
    ext1
    apply NormSymAlg.ext
    change (r * x.scalar) • (1 : B) + s (r • x.vec) = r • (x.scalar • (1 : B) + s x.vec)
    rw [map_smul, smul_add, smul_smul]

/-- Underlying $C^*$-algebra value of `spinCliffordHom hs x`. -/
@[scoped simp]
theorem ofNormSym_spinCliffordHom {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] {s : V →ₗ[ℝ] B} (hs : IsSpinCliffordMap s)
    (x : SpinFactor (innerBilin V)) :
    NormSymAlg.ofNormSym ((spinCliffordHom hs x : CStarAlgebra.selfAdjointSubalgebra B) :
      NormSymAlg ℝ B) = x.scalar • (1 : B) + s x.vec := rfl

/-- `spinCliffordHom hs` is injective whenever `B` is nontrivial. -/
theorem injective_spinCliffordHom {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CStarAlgebra B] [Nontrivial B] {s : V →ₗ[ℝ] B} (hs : IsSpinCliffordMap s) :
    Function.Injective (spinCliffordHom hs) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hval : x.scalar • (1 : B) + s x.vec = 0 := by
    have h0 := congrArg (fun z : CStarAlgebra.selfAdjointSubalgebra B ↦
      NormSymAlg.ofNormSym (z : NormSymAlg ℝ B)) hx
    simpa only [ofNormSym_spinCliffordHom, ClosedJordanSubalgebra.coe_zero,
      NormSymAlg.ofNormSym_zero] using h0
  have hsu : s x.vec = (-x.scalar) • (1 : B) := by
    rw [← neg_eq_iff_add_eq_zero, ← neg_smul] at hval
    exact hval.symm
  have hsmul0 : ∀ {r : ℝ}, r • (1 : B) = 0 → r = 0 := fun {r} hr ↦ by
    by_contra hne
    have h10 : (1 : B) = 0 := by
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] using
        congrArg (r⁻¹ • ·) hr
    exact one_ne_zero h10
  by_cases hu : x.vec = 0
  · rw [hu, map_zero] at hsu
    exact SpinFactor.ext (neg_eq_zero.mp (hsmul0 hsu.symm)) hu
  · have hsq_eq : (‖x.vec‖ ^ 2 : ℝ) • (1 : B) = (x.scalar ^ 2 : ℝ) • (1 : B) := by
      calc
        (‖x.vec‖ ^ 2 : ℝ) • (1 : B) = s x.vec * s x.vec := (hs.2.1 x.vec).symm
        _ = ((-x.scalar) • (1 : B)) * ((-x.scalar) • (1 : B)) := by rw [hsu]
        _ = (x.scalar ^ 2 : ℝ) • (1 : B) := by
          rw [smul_mul_assoc, one_mul, smul_smul]
          congr 1
          ring
    have hdiff : (‖x.vec‖ ^ 2 - x.scalar ^ 2 : ℝ) • (1 : B) = 0 := by
      rw [sub_smul, hsq_eq, sub_self]
    have hsq_num : ‖x.vec‖ ^ 2 = x.scalar ^ 2 := sub_eq_zero.mp (hsmul0 hdiff)
    have habs : |-x.scalar| = ‖x.vec‖ := by
      rw [abs_neg, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hsq_num]
    rcases abs_eq (norm_nonneg x.vec) |>.mp habs with hpos | hneg
    · rw [hpos] at hsu
      exact False.elim ((hs.2.2 x.vec hu).1 hsu)
    · rw [hneg, neg_smul] at hsu
      exact False.elim ((hs.2.2 x.vec hu).2 hsu)

/-- **Spin–Clifford isometric $C^*$-embedding theorem (Hanche-Olsen and Størmer, Theorem 6.1.8
core):** for any real Hilbert space `V` and spin–Clifford map `s : V →ₗ[ℝ] B` into a nontrivial
unital complex $C^*$-algebra `B`, `spinCliffordHom hs` is an isometry. -/
theorem isometry_spinCliffordHom {V B : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [CStarAlgebra B] [Nontrivial B] {s : V →ₗ[ℝ] B} (hs : IsSpinCliffordMap s) :
    Isometry (spinCliffordHom hs) :=
  (OrderStateCone.isometry_cstarSelfAdjoint_iff_injective (spinCliffordHom hs)).mpr
    (injective_spinCliffordHom hs)

end SpinCliffordMaps

/-! ### 3. Concrete Pauli Realizations and Two-Generator Spin-Factor Shirshov–Cohn -/

section PauliRealizationsAndShirshovCohn

/-- Closed `0`-binder basis element `(0, e₀)` of the Euclidean-plane Hilbert spin factor. -/
noncomputable def planeSpinE0 : SpinFactor (innerBilin (EuclideanSpace ℝ (Fin 2))) :=
  ⟨0, WithLp.toLp 2 ![1, 0]⟩

/-- Closed `0`-binder basis element `(0, e₁)` of the Euclidean-plane Hilbert spin factor. -/
noncomputable def planeSpinE1 : SpinFactor (innerBilin (EuclideanSpace ℝ (Fin 2))) :=
  ⟨0, WithLp.toLp 2 ![0, 1]⟩

/-- Distinctness witness `planeSpinE0 ≠ planeSpinE1`. -/
theorem planeSpinE0_ne_planeSpinE1 : planeSpinE0 ≠ planeSpinE1 := by
  intro h
  have hv := congrArg (fun x : SpinFactor (innerBilin (EuclideanSpace ℝ (Fin 2))) ↦
    x.vec 0) h
  simp [planeSpinE0, planeSpinE1] at hv

/-- The Pauli-$Y$ operator `v ↦ (-I * v 1, I * v 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliY : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
       if i = 0 then -Complex.I * v 1 else Complex.I * v 0)
     map_add' := fun u v ↦ by
       ext i
       fin_cases i
       · simp [mul_add]
       · simp [mul_add]
     map_smul' := fun c v ↦ by
       ext i
       fin_cases i
       · simp [mul_left_comm]
       · simp [mul_left_comm] } :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).mkContinuous 1 fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

/-- Pointwise evaluation of `pauliY`. -/
@[scoped simp]
theorem pauliY_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    pauliY v i = if i = 0 then -Complex.I * v 1 else Complex.I * v 0 := rfl

/-- `pauliY` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_pauliY : IsSelfAdjoint pauliY := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two, pauliY_apply,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, RCLike.inner_apply,
    map_mul, map_neg, Complex.conj_I]
  ring

/-- Closed `0`-binder spin–Clifford map `v ↦ v 0 • pauliX + v 1 • pauliZ` on the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
def planeCliffordMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun u := u 0 • CStarAlgebra.pauliX + u 1 • CStarAlgebra.pauliZ
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- Closed `0`-binder spin–Clifford map `v ↦ v 0 • pauliX + v 1 • pauliY + v 2 • pauliZ` on
Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)`. -/
def spaceCliffordMap :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun u := u 0 • CStarAlgebra.pauliX + u 1 • pauliY + u 2 • CStarAlgebra.pauliZ
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- `spaceCliffordMap` satisfies `IsSpinCliffordMap`. -/
theorem isSpinCliffordMap_spaceCliffordMap : IsSpinCliffordMap spaceCliffordMap := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (WithLp.toLp 2 ![1, 0]) 0) h10
    simp at hv
  refine isSpinCliffordMap_of_exists_orthogonal
    (fun u ↦ ?_) (fun u ↦ ?_) (fun u hu ↦ ?_)
  · change IsSelfAdjoint (u 0 • CStarAlgebra.pauliX + u 1 • pauliY + u 2 • CStarAlgebra.pauliZ)
    exact (((IsSelfAdjoint.all (u 0)).smul CStarAlgebra.isSelfAdjoint_pauliX).add
      ((IsSelfAdjoint.all (u 1)).smul isSelfAdjoint_pauliY)).add
      ((IsSelfAdjoint.all (u 2)).smul CStarAlgebra.isSelfAdjoint_pauliZ)
  · have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq]
    ext v i
    change ((u 0 • CStarAlgebra.pauliX + u 1 • pauliY + u 2 • CStarAlgebra.pauliZ)
      ((u 0 • CStarAlgebra.pauliX + u 1 • pauliY + u 2 • CStarAlgebra.pauliZ) v)) i =
      ((‖u‖ ^ 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) v i
    rw [hnorm_sq]
    fin_cases i
    · simp only [add_apply, smul_apply,
        CStarAlgebra.pauliX_apply, pauliY_apply, CStarAlgebra.pauliZ_apply, PiLp.add_apply,
        PiLp.smul_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Complex.real_smul, one_apply_eq_self]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [add_apply, smul_apply,
        CStarAlgebra.pauliX_apply, pauliY_apply, CStarAlgebra.pauliZ_apply, PiLp.add_apply,
        PiLp.smul_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Complex.real_smul, one_apply_eq_self]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  · by_cases h01 : u 0 = 0 ∧ u 1 = 0
    · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
        simp at hc
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [h01.1]
    · refine ⟨WithLp.toLp 2 ![-u 1, u 0, 0], ?_, ?_⟩
      · intro h0
        have hc0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
        have hc1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h0
        simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_eq_zero] at hc0 hc1
        exact h01 ⟨hc1, hc0⟩
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        have h2 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
        rw [h2]
        ring

/-- `planeCliffordMap` satisfies `IsSpinCliffordMap`. -/
theorem isSpinCliffordMap_planeCliffordMap : IsSpinCliffordMap planeCliffordMap := by
  let incl : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 0, u 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · simp
      map_smul' := fun r u ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · simp
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        simp }
  have heq : planeCliffordMap = spaceCliffordMap.comp incl.toLinearMap := by
    ext u v i
    have h0 : (incl u) 0 = u 0 := rfl
    have h1 : (incl u) 1 = 0 := rfl
    have h2 : (incl u) 2 = u 1 := rfl
    change (u 0 • CStarAlgebra.pauliX + u 1 • CStarAlgebra.pauliZ) v i =
      ((incl u) 0 • CStarAlgebra.pauliX + (incl u) 1 • pauliY + (incl u) 2 • CStarAlgebra.pauliZ)
        v i
    rw [h0, h1, h2, zero_smul, add_zero]
  rw [heq]
  have hs := isSpinCliffordMap_spaceCliffordMap
  refine ⟨fun u ↦ hs.1 (incl u), fun u ↦ ?_, fun u hu ↦ ?_⟩
  · simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, incl.norm_map] using
      hs.2.1 (incl u)
  · have hincl_ne : incl u ≠ 0 := fun h0 ↦ hu (incl.injective (h0.trans (map_zero incl).symm))
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, incl.norm_map] using
      hs.2.2 (incl u) hincl_ne

/-- Isometric $C^*$-embedding of the $4$-dimensional Lorentzian spin factor
`SpinFactor (innerBilin (EuclideanSpace ℝ (Fin 3)))` (contrasting with the $\ell^\infty$
counterexample `SpinFactor threeInvDotBilin` in `ShirshovCohn.lean`). -/
theorem isometry_spinCliffordHom_spaceCliffordMap :
    Isometry (spinCliffordHom isSpinCliffordMap_spaceCliffordMap) := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (WithLp.toLp 2 ![1, 0]) 0) h10
    simp at hv
  exact isometry_spinCliffordHom isSpinCliffordMap_spaceCliffordMap

private def uliftPauliX.{u} :
    EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2)) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦
       if i.down = 0 then v (ULift.up 1) else v (ULift.up 0))
     map_add' := fun u v ↦ by
       ext ⟨j⟩
       fin_cases j
       · simp
       · simp
     map_smul' := fun c v ↦ by
       ext ⟨j⟩
       fin_cases j
       · simp
       · simp } :
    EuclideanSpace ℂ (ULift.{u} (Fin 2)) →ₗ[ℂ]
      EuclideanSpace ℂ (ULift.{u} (Fin 2))).mkContinuous 1 fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.ulift.symm.sum_comp, ← Equiv.ulift.symm.sum_comp,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Equiv.ulift, add_comm]

private def uliftPauliZ.{u} :
    EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2)) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦
       if i.down = 0 then v (ULift.up 0) else -v (ULift.up 1))
     map_add' := fun u v ↦ by
       ext ⟨j⟩
       fin_cases j
       · simp
       · simp [add_comm]
     map_smul' := fun c v ↦ by
       ext ⟨j⟩
       fin_cases j
       · simp
       · simp } :
    EuclideanSpace ℂ (ULift.{u} (Fin 2)) →ₗ[ℂ]
      EuclideanSpace ℂ (ULift.{u} (Fin 2))).mkContinuous 1 fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.ulift.symm.sum_comp, ← Equiv.ulift.symm.sum_comp,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Equiv.ulift]

private def uliftPlaneCliffordMap.{u} :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      (EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2))) where
  toFun u := u 0 • uliftPauliX.{u} + u 1 • uliftPauliZ.{u}
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private lemma isSpinCliffordMap_uliftPlaneCliffordMap.{u} :
    IsSpinCliffordMap uliftPlaneCliffordMap.{u} := by
  have hnt : Nontrivial
      (EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2))) := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hv := congrArg (fun T :
        EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2)) ↦
      T (WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦ if i.down = 0 then 1 else 0)) (ULift.up 0)) h10
    simp at hv
  have hsaX : IsSelfAdjoint uliftPauliX.{u} := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp,
      ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [uliftPauliX, Equiv.ulift, add_comm]
  have hsaZ : IsSelfAdjoint uliftPauliZ.{u} := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp,
      ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [uliftPauliZ, Equiv.ulift]
  refine isSpinCliffordMap_of_exists_orthogonal
    (fun u ↦ ((IsSelfAdjoint.all (u 0)).smul hsaX).add ((IsSelfAdjoint.all (u 1)).smul hsaZ))
    (fun u ↦ ?_) (fun u hu ↦ ?_)
  · have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq]
    ext v ⟨j⟩
    change ((u 0 • uliftPauliX.{u} + u 1 • uliftPauliZ.{u})
      ((u 0 • uliftPauliX.{u} + u 1 • uliftPauliZ.{u}) v)) (ULift.up j) =
      ((‖u‖ ^ 2 : ℝ) •
        (1 : EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2))))
        v (ULift.up j)
    rw [hnorm_sq]
    fin_cases j
    · simp only [uliftPauliX, uliftPauliZ, add_apply, smul_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.add_apply, PiLp.smul_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, Complex.real_smul, one_apply_eq_self]
      push_cast
      ring
    · simp only [uliftPauliX, uliftPauliZ, add_apply, smul_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.add_apply, PiLp.smul_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, Complex.real_smul, one_apply_eq_self]
      push_cast
      ring
  · refine ⟨WithLp.toLp 2 ![-u 1, u 0], ?_, ?_⟩
    · intro h0
      apply hu
      ext i
      have hc0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      have hc1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_eq_zero] at hc0 hc1
      fin_cases i
      · exact hc1
      · exact hc0
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      ring

private lemma unitNormalize_props {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {z : V} (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z‖ = 1 ∧ inner ℝ (‖z‖⁻¹ • z) z • (‖z‖⁻¹ • z) = z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hn]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
    have h1 : ‖z‖⁻¹ * ‖z‖ ^ 2 * ‖z‖⁻¹ = 1 := by field_simp [hn]
    rw [h1, one_smul]

private lemma orthonormal_pair_of_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    ∃ e₁ e₂ : V,
      inner ℝ e₁ e₂ = 0 ∧ (e₁ = 0 ∨ ‖e₁‖ = 1) ∧ (e₂ = 0 ∨ ‖e₂‖ = 1) ∧
      u = inner ℝ e₁ u • e₁ + inner ℝ e₂ u • e₂ ∧
      v = inner ℝ e₁ v • e₁ + inner ℝ e₂ v • e₂ := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact ⟨0, 0, by simp, Or.inl rfl, Or.inl rfl, by simp [hu], by simp [hv]⟩
    · obtain ⟨hn1, hv1⟩ := unitNormalize_props hv
      refine ⟨‖v‖⁻¹ • v, 0, by simp, Or.inr hn1, Or.inl rfl, by simp [hu], ?_⟩
      rw [hv1, inner_zero_left, zero_smul, add_zero]
  · obtain ⟨he₁_norm, he₁_u⟩ := unitNormalize_props hu
    let e₁ : V := ‖u‖⁻¹ • u
    have he₁_self : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    let w : V := v - inner ℝ e₁ v • e₁
    have he₁_w : inner ℝ e₁ w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, real_inner_smul_right, he₁_self, mul_one, sub_self]
    by_cases hw : w = 0
    · refine ⟨e₁, 0, by simp, Or.inr he₁_norm, Or.inl rfl, ?_, ?_⟩
      · rw [he₁_u, inner_zero_left, zero_smul, add_zero]
      · rw [inner_zero_left, zero_smul, add_zero]
        exact sub_eq_zero.mp hw
    · obtain ⟨he₂_norm, he₂_w⟩ := unitNormalize_props hw
      let e₂ : V := ‖w‖⁻¹ • w
      have he₁_e₂ : inner ℝ e₁ e₂ = 0 := by
        dsimp only [e₂]
        rw [real_inner_smul_right, he₁_w, mul_zero]
      have he₂_u : inner ℝ e₂ u = 0 := by
        rw [← he₁_u, real_inner_smul_right, real_inner_comm e₁ e₂, he₁_e₂, mul_zero]
      have hv_split : v = inner ℝ e₁ v • e₁ + w := by
        dsimp only [w]
        abel
      have he₂_v : inner ℝ e₂ v • e₂ = w := by
        rw [hv_split, inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₂, he₁_e₂,
          mul_zero, zero_add, he₂_w]
      refine ⟨e₁, e₂, he₁_e₂, Or.inr he₁_norm, Or.inr he₂_norm, ?_, ?_⟩
      · rw [he₁_u, he₂_u, zero_smul, add_zero]
      · rw [he₂_v]
        exact hv_split

/-- **Two-generator Shirshov–Cohn theorem for arbitrary Hilbert spin factors (Hanche-Olsen and
Størmer, Chapter 6 & Theorem 7.2.5 Type $I_2$ case):** for any universe `u`, any real Hilbert space
`V : Type u` (of arbitrary finite or infinite dimension), and any
`a, b : SpinFactor (innerBilin V)`, the closed two-generated Jordan subalgebra
`ClosedJordanSubalgebra.adjoinTwo ℝ a b` embeds isometrically into
`CStarAlgebra.selfAdjointSubalgebra B` for a unital complex $C^*$-algebra `B : Type u`. -/
theorem shirshovCohn_spinFactor_innerBilin.{u} {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (a b : SpinFactor (innerBilin V)) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
        CStarAlgebra.selfAdjointSubalgebra B),
      Isometry Φ := by
  obtain ⟨e₁, e₂, he₁₂, he₁_case, he₂_case, ha_eq, hb_eq⟩ := orthonormal_pair_of_two a.vec b.vec
  let projMap : V →L[ℝ] V :=
    ContinuousLinearMap.id ℝ V -
      ((innerSL ℝ e₁).smulRight e₁ + (innerSL ℝ e₂).smulRight e₂)
  let M : Submodule ℝ V := LinearMap.ker projMap.toLinearMap
  have hM_closed : IsClosed (M : Set V) := isClosed_eq projMap.continuous continuous_const
  have hmem_M : ∀ z : V, z ∈ M ↔ z = inner ℝ e₁ z • e₁ + inner ℝ e₂ z • e₂ := fun z ↦ by
    change projMap z = 0 ↔ _
    simp only [projMap, sub_apply, ContinuousLinearMap.id_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sub_eq_zero]
  let coord : V →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((innerSL ℝ e₁).smulRight (WithLp.toLp 2 ![1, 0])) +
      ((innerSL ℝ e₂).smulRight (WithLp.toLp 2 ![0, 1]))
  have hcoord_apply : ∀ z : V, coord z = WithLp.toLp 2 ![inner ℝ e₁ z, inner ℝ e₂ z] := fun z ↦ by
    ext i
    fin_cases i
    · simp [coord]
    · simp [coord]
  have hinner_M : ∀ {z₁ z₂ : V}, z₁ ∈ M → z₂ ∈ M →
      inner ℝ (coord z₁) (coord z₂) = inner ℝ z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := (hmem_M z₁).mp hz₁
    have h2 := (hmem_M z₂).mp hz₂
    have hterm1 : inner ℝ e₁ z₁ * inner ℝ e₁ z₂ * inner ℝ e₁ e₁ =
        inner ℝ e₁ z₁ * inner ℝ e₁ z₂ := by
      rcases he₁_case with rfl | hnorm1
      · simp
      · rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
    have hterm2 : inner ℝ e₂ z₁ * inner ℝ e₂ z₂ * inner ℝ e₂ e₂ =
        inner ℝ e₂ z₁ * inner ℝ e₂ z₂ := by
      rcases he₂_case with rfl | hnorm1
      · simp
      · rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
    rw [hcoord_apply, hcoord_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    conv_rhs => rw [h1, h2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₁₂, real_inner_comm e₁ e₂, mul_zero, add_zero, zero_add]
    linarith [hterm1, hterm2]
  have hnorm_M : ∀ {z : V}, z ∈ M → ‖coord z‖ = ‖z‖ := fun {z} hz ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner_M hz hz]
  let vecLM : SpinFactor (innerBilin V) →ₗ[ℝ] V :=
    { toFun := SpinFactor.vec
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S : ClosedJordanSubalgebra ℝ (SpinFactor (innerBilin V)) :=
    ⟨M.comap vecLM, M.zero_mem,
      fun x hx y hy ↦ M.add_mem (M.smul_mem x.scalar hy) (M.smul_mem y.scalar hx),
      by
        have hvec_cont :
            Continuous (SpinFactor.vec : SpinFactor (innerBilin V) → V) :=
          continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun {y} hy ↦ by
              have hle : ‖y.vec - x.vec‖ ≤ |y.scalar - x.scalar| + ‖y.vec - x.vec‖ := by
                linarith [abs_nonneg (y.scalar - x.scalar)]
              exact (dist_eq_norm y.vec x.vec).trans_lt (hle.trans_lt hy)⟩
        exact hM_closed.preimage hvec_cont⟩
  have hle_S : ClosedJordanSubalgebra.adjoinTwo ℝ a b ≤ S := by
    refine ClosedJordanSubalgebra.adjoin_le ℝ ?_
    rintro x (hxa | hxb)
    · rw [hxa]
      exact (hmem_M a.vec).mpr ha_eq
    · rw [hxb]
      exact (hmem_M b.vec).mpr hb_eq
  let toPlane : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
      SpinFactor (innerBilin (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun x ↦ ⟨x.val.scalar, coord x.val.vec⟩
      map_one' := SpinFactor.ext rfl (map_zero coord)
      map_mul' := fun x y ↦ SpinFactor.ext
        (by
          have hxM : x.val.vec ∈ M := hle_S x.property
          have hyM : y.val.vec ∈ M := hle_S y.property
          change x.val.scalar * y.val.scalar + inner ℝ x.val.vec y.val.vec =
            x.val.scalar * y.val.scalar + inner ℝ (coord x.val.vec) (coord y.val.vec)
          rw [hinner_M hxM hyM])
        (by
          change coord (x.val.scalar • y.val.vec + y.val.scalar • x.val.vec) =
            x.val.scalar • coord y.val.vec + y.val.scalar • coord x.val.vec
          rw [map_add, map_smul, map_smul])
      map_zero' := SpinFactor.ext rfl (map_zero coord)
      map_add' := fun x y ↦ SpinFactor.ext rfl (map_add coord x.val.vec y.val.vec)
      map_smul' := fun r x ↦ SpinFactor.ext rfl (map_smul coord r x.val.vec) }
  have hiso_plane : Isometry toPlane :=
    AddMonoidHomClass.isometry_of_norm toPlane fun x ↦ by
      have hxM : x.val.vec ∈ M := hle_S x.property
      change |x.val.scalar| + ‖coord x.val.vec‖ = |x.val.scalar| + ‖x.val.vec‖
      rw [hnorm_M hxM]
  let B : Type u :=
    EuclideanSpace ℂ (ULift.{u} (Fin 2)) →L[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin 2))
  have hntB : Nontrivial B := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hv := congrArg (fun T : B ↦
      T (WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦ if i.down = 0 then 1 else 0)) (ULift.up 0)) h10
    simp at hv
  let ψ := spinCliffordHom isSpinCliffordMap_uliftPlaneCliffordMap.{u}
  exact ⟨B, inferInstance, ψ.comp toPlane,
    (isometry_spinCliffordHom isSpinCliffordMap_uliftPlaneCliffordMap.{u}).comp hiso_plane⟩

end PauliRealizationsAndShirshovCohn

/-! ### 4. $\ell^\infty$-Direct Sums of $C^*$-Algebras and Separating JC-Speciality Envelope -/

section BoundedCStarDirectSum

/-- The dependent $\ell^\infty$-product $\prod^{\ell^\infty}_{i : \iota} B_i$ of a family of
unital complex $C^*$-algebras `B : ι → Type*`, consisting of uniformly norm-bounded sections. -/
def BoundedCStarPi (ι : Type*) (B : ι → Type*) [∀ i, CStarAlgebra (B i)] : Type _ :=
  {f : ∀ i : ι, B i // ∃ C : ℝ, ∀ i : ι, ‖f i‖ ≤ C}

namespace BoundedCStarPi

open scoped BoundedCStarPi

variable {ι : Type*} {B : ι → Type*} [∀ i, CStarAlgebra (B i)]

/-- Constructor packaging a uniformly bounded family `f : ∀ i, B i` as `BoundedCStarPi ι B`. -/
def mk (f : ∀ i : ι, B i) (C : ℝ) (hC : ∀ i : ι, ‖f i‖ ≤ C) : BoundedCStarPi ι B :=
  ⟨f, C, hC⟩

/-- Extensionality for `BoundedCStarPi ι B`. -/
@[scoped ext]
theorem ext {f g : BoundedCStarPi ι B} (h : ∀ i : ι, f.val i = g.val i) : f = g :=
  Subtype.ext (funext h)

/-- In every unital complex $C^*$-algebra `C`, `‖(1 : C)‖ ≤ 1`. -/
theorem cstar_norm_one_le {C : Type*} [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  have h : ‖(1 : C)‖ = ‖(1 : C)‖ * ‖(1 : C)‖ := by
    simpa only [star_one, one_mul] using CStarRing.norm_star_mul_self (x := (1 : C))
  rcases eq_or_lt_of_le (norm_nonneg (1 : C)) with h0 | hpos
  · linarith
  · nlinarith

/-- In every unital complex $C^*$-algebra `C`, `‖(n : C)‖ ≤ n`. -/
theorem cstar_norm_natCast_le {C : Type*} [CStarAlgebra C] (n : ℕ) : ‖(n : C)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih cstar_norm_one_le)

/-- In every unital complex $C^*$-algebra `C`, `‖(z : C)‖ ≤ ‖z‖`. -/
theorem cstar_norm_intCast_le {C : Type*} [CStarAlgebra C] (z : ℤ) : ‖(z : C)‖ ≤ ‖z‖ := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.norm_natCast] using
      cstar_norm_natCast_le n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg, Int.norm_eq_abs]
    have habs : (|(Int.negSucc n : ℝ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    exact cstar_norm_natCast_le (n + 1)

/-- Zero section in `BoundedCStarPi ι B`. -/
scoped instance instZero : Zero (BoundedCStarPi ι B) := ⟨⟨fun _ ↦ 0, 0, fun _ ↦ by simp⟩⟩

/-- Identity section in `BoundedCStarPi ι B`. -/
scoped instance instOne : One (BoundedCStarPi ι B) :=
  ⟨⟨fun _ ↦ 1, 1, fun _ ↦ cstar_norm_one_le⟩⟩

/-- Pointwise addition in `BoundedCStarPi ι B`. -/
scoped instance instAdd : Add (BoundedCStarPi ι B) :=
  ⟨fun f g ↦ ⟨fun i ↦ f.val i + g.val i,
    let ⟨Cf, hCf⟩ := f.property
    let ⟨Cg, hCg⟩ := g.property
    ⟨Cf + Cg, fun i ↦ (norm_add_le _ _).trans (add_le_add (hCf i) (hCg i))⟩⟩⟩

/-- Pointwise negation in `BoundedCStarPi ι B`. -/
scoped instance instNeg : Neg (BoundedCStarPi ι B) :=
  ⟨fun f ↦ ⟨fun i ↦ -f.val i,
    let ⟨Cf, hCf⟩ := f.property
    ⟨Cf, fun i ↦ (norm_neg (f.val i)).trans_le (hCf i)⟩⟩⟩

/-- Pointwise subtraction in `BoundedCStarPi ι B`. -/
scoped instance instSub : Sub (BoundedCStarPi ι B) :=
  ⟨fun f g ↦ ⟨fun i ↦ f.val i - g.val i,
    let ⟨Cf, hCf⟩ := f.property
    let ⟨Cg, hCg⟩ := g.property
    ⟨Cf + Cg, fun i ↦ (norm_sub_le _ _).trans (add_le_add (hCf i) (hCg i))⟩⟩⟩

/-- Pointwise multiplication in `BoundedCStarPi ι B`. -/
scoped instance instMul : Mul (BoundedCStarPi ι B) :=
  ⟨fun f g ↦ ⟨fun i ↦ f.val i * g.val i,
    let ⟨Cf, hCf⟩ := f.property
    let ⟨Cg, hCg⟩ := g.property
    ⟨max 0 Cf * max 0 Cg, fun i ↦
      (norm_mul_le _ _).trans (mul_le_mul ((hCf i).trans (le_max_right 0 Cf))
        ((hCg i).trans (le_max_right 0 Cg)) (norm_nonneg _) (le_max_left 0 Cf))⟩⟩⟩

/-- Pointwise involution `star` in `BoundedCStarPi ι B`. -/
scoped instance instStar : Star (BoundedCStarPi ι B) :=
  ⟨fun f ↦ ⟨fun i ↦ star (f.val i),
    let ⟨Cf, hCf⟩ := f.property
    ⟨Cf, fun i ↦ (norm_star (f.val i)).trans_le (hCf i)⟩⟩⟩

/-- Action of `ℕ` on `BoundedCStarPi ι B`. -/
scoped instance instSMulNat : SMul ℕ (BoundedCStarPi ι B) :=
  ⟨fun n f ↦ ⟨fun i ↦ n • f.val i,
    let ⟨Cf, hCf⟩ := f.property
    ⟨n * max 0 Cf, fun i ↦ by
      change ‖n • f.val i‖ ≤ n * max 0 Cf
      rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((hCf i).trans (le_max_right 0 Cf)) (Nat.cast_nonneg n)⟩⟩⟩

/-- Action of `ℤ` on `BoundedCStarPi ι B`. -/
scoped instance instSMulInt : SMul ℤ (BoundedCStarPi ι B) :=
  ⟨fun z f ↦ ⟨fun i ↦ z • f.val i,
    let ⟨Cf, hCf⟩ := f.property
    ⟨‖(z : ℂ)‖ * max 0 Cf, fun i ↦ by
      change ‖z • f.val i‖ ≤ ‖(z : ℂ)‖ * max 0 Cf
      rw [← Int.cast_smul_eq_zsmul ℂ, norm_smul]
      exact mul_le_mul_of_nonneg_left ((hCf i).trans (le_max_right 0 Cf)) (norm_nonneg (z : ℂ))⟩⟩⟩

/-- Scalar multiplication by `ℂ` on `BoundedCStarPi ι B`. -/
scoped instance instSMulComplex : SMul ℂ (BoundedCStarPi ι B) :=
  ⟨fun c f ↦ ⟨fun i ↦ c • f.val i,
    let ⟨Cf, hCf⟩ := f.property
    ⟨‖c‖ * max 0 Cf, fun i ↦ (norm_smul c (f.val i)).trans_le
      (mul_le_mul_of_nonneg_left ((hCf i).trans (le_max_right 0 Cf)) (norm_nonneg c))⟩⟩⟩

/-- Natural-number cast in `BoundedCStarPi ι B`. -/
scoped instance instNatCast : NatCast (BoundedCStarPi ι B) :=
  ⟨fun n ↦ ⟨fun _ ↦ n, n, fun _ ↦ cstar_norm_natCast_le n⟩⟩

/-- Integer cast in `BoundedCStarPi ι B`. -/
scoped instance instIntCast : IntCast (BoundedCStarPi ι B) :=
  ⟨fun z ↦ ⟨fun _ ↦ z, ‖z‖, fun _ ↦ cstar_norm_intCast_le z⟩⟩

/-- Supremum norm `‖f‖ = sSup (insert 0 (range fun i ↦ ‖f.1 i‖))` on `BoundedCStarPi ι B`
(totalized by `insert 0` so empty index types safely evaluate to `0`). -/
scoped instance instNorm : Norm (BoundedCStarPi ι B) :=
  ⟨fun f ↦ sSup (Set.insert (0 : ℝ) (Set.range fun i : ι ↦ ‖f.val i‖))⟩

/-- Distance `dist f g = ‖f - g‖` on `BoundedCStarPi ι B`. -/
scoped instance instDist : Dist (BoundedCStarPi ι B) := ⟨fun f g ↦ ‖f - g‖⟩

private lemma bddAbove_normSet (f : BoundedCStarPi ι B) :
    BddAbove (Set.insert (0 : ℝ) (Set.range fun i : ι ↦ ‖f.val i‖)) := by
  obtain ⟨C, hC⟩ := f.property
  refine ⟨max 0 C, ?_⟩
  rintro x (rfl | ⟨i, rfl⟩)
  · exact le_max_left 0 C
  · exact (hC i).trans (le_max_right 0 C)

/-- Coordinate norm bound `‖f.1 i‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : BoundedCStarPi ι B) (i : ι) : ‖f.val i‖ ≤ ‖f‖ :=
  le_csSup (bddAbove_normSet f) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

/-- Least-upper-bound characterization `‖f‖ ≤ r ↔ ∀ i, ‖f.1 i‖ ≤ r` for `0 ≤ r`. -/
theorem norm_le_iff {f : BoundedCStarPi ι B} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ i : ι, ‖f.val i‖ ≤ r := by
  refine ⟨fun h i ↦ (norm_apply_le f i).trans h, fun h ↦ csSup_le (Set.insert_nonempty 0 _) ?_⟩
  rintro x (rfl | ⟨i, rfl⟩)
  · exact hr
  · exact h i

/-- Nonnegativity `0 ≤ ‖f‖` on `BoundedCStarPi ι B`. -/
theorem norm_nonneg' (f : BoundedCStarPi ι B) : 0 ≤ ‖f‖ :=
  le_csSup (bddAbove_normSet f) (Set.mem_insert 0 _)

/-- `Ring` structure on `BoundedCStarPi ι B`. -/
scoped instance instRing : Ring (BoundedCStarPi ι B) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ n _ := ext fun _ ↦ succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  left_distrib _ _ _ := ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ ↦ right_distrib _ _ _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ n := ext fun _ ↦ Nat.cast_succ n
  intCast_ofNat n := ext fun _ ↦ Int.cast_natCast n
  intCast_negSucc n := ext fun _ ↦ Int.cast_negSucc n

/-- `StarRing` structure on `BoundedCStarPi ι B`. -/
scoped instance instStarRing : StarRing (BoundedCStarPi ι B) where
  star_involutive _ := ext fun _ ↦ star_involutive _
  star_mul _ _ := ext fun _ ↦ star_mul _ _
  star_add _ _ := ext fun _ ↦ star_add _ _

/-- Negation invariance `‖-f‖ = ‖f‖` on `BoundedCStarPi ι B`. -/
theorem norm_neg' (f : BoundedCStarPi ι B) : ‖-f‖ = ‖f‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg' f)).mpr fun i ↦
    (norm_neg (f.val i)).trans_le (norm_apply_le f i))
    ((norm_le_iff (norm_nonneg' (-f))).mpr fun i ↦ by
      rw [← norm_neg]
      exact norm_apply_le (-f) i)

/-- `NormedRing` structure on `BoundedCStarPi ι B`. -/
scoped instance instNormedRing : NormedRing (BoundedCStarPi ι B) where
  dist_self f := by
    change ‖f - f‖ = 0
    rw [sub_self]
    refine le_antisymm ((norm_le_iff le_rfl).mpr fun i ↦ ?_) (norm_nonneg' 0)
    change ‖(0 : B i)‖ ≤ 0
    simp
  dist_comm f g := by
    change ‖f - g‖ = ‖g - f‖
    rw [← neg_sub g f, norm_neg']
  dist_triangle f g h := by
    change ‖f - h‖ ≤ ‖f - g‖ + ‖g - h‖
    exact (norm_le_iff (add_nonneg (norm_nonneg' _) (norm_nonneg' _))).mpr fun i ↦
      (norm_sub_le_norm_sub_add_norm_sub (f.val i) (g.val i) (h.val i)).trans
        (add_le_add (norm_apply_le (f - g) i) (norm_apply_le (g - h) i))
  eq_of_dist_eq_zero {f g} h0 :=
    ext fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_apply_le (f - g) i).trans_eq h0))
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [neg_add_eq_sub, ← neg_sub g f, norm_neg']
  norm_mul_le f g :=
    (norm_le_iff (mul_nonneg (norm_nonneg' f) (norm_nonneg' g))).mpr fun i ↦
      (norm_mul_le (f.val i) (g.val i)).trans
        (mul_le_mul (norm_apply_le f i) (norm_apply_le g i) (norm_nonneg _) (norm_nonneg' f))

/-- `Algebra ℂ` structure on `BoundedCStarPi ι B`. -/
scoped instance instAlgebraComplex : Algebra ℂ (BoundedCStarPi ι B) where
  algebraMap :=
    { toFun := fun c ↦ c • 1
      map_one' := ext fun _ ↦ one_smul ℂ 1
      map_mul' := fun c d ↦ ext fun i ↦ by
        change (c * d) • (1 : B i) = (c • (1 : B i)) * (d • (1 : B i))
        rw [Algebra.mul_smul_comm, mul_one, smul_smul, mul_comm d c]
      map_zero' := ext fun _ ↦ zero_smul ℂ 1
      map_add' := fun c d ↦ ext fun _ ↦ add_smul c d 1 }
  commutes' c f := ext fun i ↦ by
    change (c • (1 : B i)) * f.val i = f.val i * (c • (1 : B i))
    rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
  smul_def' c f := ext fun i ↦ by
    change c • f.val i = (c • (1 : B i)) * f.val i
    rw [Algebra.smul_mul_assoc, one_mul]

/-- `NormedAlgebra ℂ` structure on `BoundedCStarPi ι B`. -/
scoped instance instNormedAlgebraComplex : NormedAlgebra ℂ (BoundedCStarPi ι B) where
  norm_smul_le c f :=
    (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg' f))).mpr fun i ↦
      (norm_smul c (f.val i)).trans_le
        (mul_le_mul_of_nonneg_left (norm_apply_le f i) (norm_nonneg c))

/-- `StarModule ℂ` structure on `BoundedCStarPi ι B`. -/
scoped instance instStarModuleComplex : StarModule ℂ (BoundedCStarPi ι B) where
  star_smul c f := ext fun i ↦ star_smul c (f.val i)

/-- Completeness of `BoundedCStarPi ι B`. -/
scoped instance instCompleteSpace : CompleteSpace (BoundedCStarPi ι B) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hc_coord : ∀ i : ι, CauchySeq (fun n ↦ (u n).val i) := fun i ↦ by
      rw [Metric.cauchySeq_iff] at hu ⊢
      refine fun ε hε ↦ (hu ε hε).imp fun N hN m hm n hn ↦ ?_
      rw [dist_eq_norm]
      exact (norm_apply_le (u m - u n) i).trans_lt
        ((dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn))
    choose lim hlim using fun i ↦ cauchySeq_tendsto_of_complete (hc_coord i)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    obtain ⟨C₀, hC₀⟩ := (u N₀).property
    have hlim_bdd : ∀ i : ι, ‖lim i‖ ≤ max 0 C₀ + 1 := fun i ↦ by
      have ht_norm : Tendsto (fun n ↦ ‖(u n).val i - (u N₀).val i‖) atTop (𝓝 ‖lim i -
          (u N₀).val i‖) :=
        ((hlim i).sub tendsto_const_nhds).norm
      have hle1 : ‖lim i - (u N₀).val i‖ ≤ 1 :=
        le_of_tendsto ht_norm (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦
          (norm_apply_le (u n - u N₀) i).trans
            ((dist_eq_norm (u n) (u N₀)).symm.trans_le (hN₀ n hn N₀ le_rfl).le)⟩)
      have htri : ‖lim i‖ ≤ ‖(u N₀).val i‖ + ‖lim i - (u N₀).val i‖ := by
        simpa only [add_sub_cancel] using norm_add_le ((u N₀).val i) (lim i - (u N₀).val i)
      linarith [(hC₀ i).trans (le_max_right 0 C₀)]
    let L : BoundedCStarPi ι B := ⟨lim, max 0 C₀ + 1, hlim_bdd⟩
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle_half : ‖u n - L‖ ≤ ε / 2 :=
      (norm_le_iff (half_pos hε).le).mpr fun i ↦
        le_of_tendsto ((tendsto_const_nhds.sub (hlim i)).norm)
          (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
            (norm_apply_le (u n - u m) i).trans
              ((dist_eq_norm (u n) (u m)).symm.trans_le (hN n hn m hm).le)⟩)
    linarith

/-- `CStarRing` structure (`‖star f * f‖ = ‖f‖ * ‖f‖`) on `BoundedCStarPi ι B`. -/
scoped instance instCStarRing : CStarRing (BoundedCStarPi ι B) where
  norm_mul_self_le f := by
    have hle_sqrt : ‖f‖ ≤ Real.sqrt ‖star f * f‖ :=
      (norm_le_iff (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]
        exact norm_apply_le (star f * f) i
    have hsq := mul_self_le_mul_self (norm_nonneg' f) hle_sqrt
    rwa [Real.mul_self_sqrt (norm_nonneg _)] at hsq

end BoundedCStarPi

open scoped BoundedCStarPi

/-- Unital complex `CStarAlgebra` instance on `BoundedCStarPi ι B`. -/
scoped instance instCStarAlgebraBoundedCStarPi (ι : Type*) (B : ι → Type*)
    [∀ i, CStarAlgebra (B i)] : CStarAlgebra (BoundedCStarPi ι B) where

/-- Closed `0`-binder alternating bounded section `false ↦ 1, true ↦ -1` in
`BoundedCStarPi Bool (fun _ ↦ ℂ)`. -/
def boolBoundedAlt : BoundedCStarPi Bool (fun _ ↦ ℂ) :=
  ⟨fun b ↦ if b then (-1 : ℂ) else 1, 1, fun b ↦ by
    cases b
    · simp
    · simp⟩

/-- Closed `0`-binder scaled bounded section `false ↦ 2, true ↦ I` in
`BoundedCStarPi Bool (fun _ ↦ ℂ)`. -/
def boolBoundedSkew : BoundedCStarPi Bool (fun _ ↦ ℂ) :=
  ⟨fun b ↦ if b then Complex.I else (2 : ℂ), 2, fun b ↦ by
    cases b
    · norm_num
    · simp⟩

/-- Non-degeneracy witness `boolBoundedAlt ≠ boolBoundedSkew`. -/
theorem boolBoundedAlt_ne_boolBoundedSkew : boolBoundedAlt ≠ boolBoundedSkew := by
  intro h
  have hf := congrArg (fun x : BoundedCStarPi Bool (fun _ ↦ ℂ) ↦ x.val false) h
  norm_num [boolBoundedAlt, boolBoundedSkew] at hf

/-- Assemble any indexed family of unital Jordan homomorphisms
`π : ∀ i : ι, A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra (B i)` (automatically uniformly bounded
by `OrderStateCone.norm_map_le`) into a single unital Jordan homomorphism into
`CStarAlgebra.selfAdjointSubalgebra (BoundedCStarPi ι B)`. -/
def directSumJordanHom {A ι : Type*} [JBAlgebra A] {B : ι → Type*} [∀ i, CStarAlgebra (B i)]
    (π : ∀ i : ι, A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra (B i)) :
    A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra (BoundedCStarPi ι B) where
  toFun a :=
    ⟨NormSymAlg.toNormSym ℝ (BoundedCStarPi.mk
       (fun i ↦ NormSymAlg.ofNormSym ((π i a : CStarAlgebra.selfAdjointSubalgebra (B i)) :
         NormSymAlg ℝ (B i)))
       ‖a‖
       (fun i ↦ (NormSymAlg.norm_ofNormSym _).trans_le
         ((ClosedJordanSubalgebra.norm_coe _ _).trans_le
           (OrderStateCone.norm_map_le (π i) a)))),
     CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
       rw [NormSymAlg.ofNormSym_toNormSym, isSelfAdjoint_iff]
       exact BoundedCStarPi.ext fun i ↦
         isSelfAdjoint_iff.mp (CStarAlgebra.mem_selfAdjointSubalgebra.mp (π i a).property))⟩
  map_one' := Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ by
    change NormSymAlg.ofNormSym ((π i 1 : CStarAlgebra.selfAdjointSubalgebra (B i)) :
      NormSymAlg ℝ (B i)) = 1
    rw [map_one]
    rfl
  map_mul' a b := Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ by
    change NormSymAlg.ofNormSym ((π i (a * b) : CStarAlgebra.selfAdjointSubalgebra (B i)) :
      NormSymAlg ℝ (B i)) = _
    rw [map_mul]
    rfl
  map_zero' := Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ by
    change NormSymAlg.ofNormSym ((π i 0 : CStarAlgebra.selfAdjointSubalgebra (B i)) :
      NormSymAlg ℝ (B i)) = 0
    rw [map_zero]
    rfl
  map_add' a b := Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ by
    change NormSymAlg.ofNormSym ((π i (a + b) : CStarAlgebra.selfAdjointSubalgebra (B i)) :
      NormSymAlg ℝ (B i)) = _
    rw [map_add]
    rfl
  map_smul' r a := Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ by
    change NormSymAlg.ofNormSym ((π i (r • a) : CStarAlgebra.selfAdjointSubalgebra (B i)) :
      NormSymAlg ℝ (B i)) = _
    rw [map_smul]
    rfl

/-- Coordinate projection of `directSumJordanHom π a`. -/
@[scoped simp]
theorem directSumJordanHom_coord {A ι : Type*} [JBAlgebra A] {B : ι → Type*}
    [∀ i, CStarAlgebra (B i)] (π : ∀ i : ι, A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra (B i))
    (a : A) (i : ι) :
    (NormSymAlg.ofNormSym ((directSumJordanHom π a :
        CStarAlgebra.selfAdjointSubalgebra (BoundedCStarPi ι B)) :
      NormSymAlg ℝ (BoundedCStarPi ι B))).val i =
      NormSymAlg.ofNormSym ((π i a : CStarAlgebra.selfAdjointSubalgebra (B i)) :
        NormSymAlg ℝ (B i)) := rfl

/-- `directSumJordanHom π` is an isometry if and only if the family `π` separates nonzero
elements of `A` (`∀ a : A, a ≠ 0 → ∃ i : ι, π i a ≠ 0`). -/
theorem isometry_directSumJordanHom_iff_separating {A ι : Type*} [JBAlgebra A] {B : ι → Type*}
    [∀ i, CStarAlgebra (B i)]
    (π : ∀ i : ι, A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra (B i)) :
    Isometry (directSumJordanHom π) ↔ ∀ a : A, a ≠ 0 → ∃ i : ι, π i a ≠ 0 := by
  rw [OrderStateCone.isometry_cstarSelfAdjoint_iff_injective, injective_iff_map_eq_zero]
  refine ⟨fun hinj a ha ↦ ?_, fun hsep a ha0 ↦ ?_⟩
  · by_contra! hall
    refine ha (hinj a ?_)
    refine Subtype.ext <| NormSymAlg.ext <| BoundedCStarPi.ext fun i ↦ ?_
    rw [directSumJordanHom_coord, hall i, ClosedJordanSubalgebra.coe_zero,
      ClosedJordanSubalgebra.coe_zero, NormSymAlg.ofNormSym_zero,
      NormSymAlg.ofNormSym_zero]
    rfl
  · by_contra ha_ne
    obtain ⟨i, hi_ne⟩ := hsep a ha_ne
    apply hi_ne
    ext1
    apply NormSymAlg.ext
    have hcoord := congrArg (fun z : CStarAlgebra.selfAdjointSubalgebra (BoundedCStarPi ι B) ↦
      (NormSymAlg.ofNormSym (z : NormSymAlg ℝ (BoundedCStarPi ι B))).val i) ha0
    rw [directSumJordanHom_coord, ClosedJordanSubalgebra.coe_zero,
      NormSymAlg.ofNormSym_zero] at hcoord
    exact hcoord

/-- **Universal JC-speciality separating representation theorem (Hanche-Olsen and Størmer,
Theorem 7.1.9):** a unital JB-algebra `A : Type u` admits an isometric unital Jordan homomorphism
into `CStarAlgebra.selfAdjointSubalgebra B` for some unital complex $C^*$-algebra `B : Type u` if
and only if for every nonzero `a : A` there exist a unital complex $C^*$-algebra `C : Type u` and
a unital Jordan homomorphism `π : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C` with `π a ≠ 0`. -/
theorem exists_isometry_cstarSelfAdjoint_iff_separating.{u} (A : Type u) [JBAlgebra A] :
    (∃ (B : Type u) (_ : CStarAlgebra B)
        (Φ : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B), Isometry Φ) ↔
      (∀ a : A, a ≠ 0 →
        ∃ (C : Type u) (_ : CStarAlgebra C)
          (π : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra C), π a ≠ 0) := by
  refine ⟨?_, fun hsep ↦ ?_⟩
  · rintro ⟨B, instB, Φ, hΦ⟩ a ha
    exact ⟨B, instB, Φ, fun h0 ↦ ha (hΦ.injective (h0.trans (map_zero Φ).symm))⟩
  · let ι : Type u := {a : A // a ≠ 0}
    choose C instC π hπ using fun i : ι ↦ hsep i.val i.property
    refine ⟨BoundedCStarPi ι C, inferInstance, directSumJordanHom π, ?_⟩
    rw [isometry_directSumJordanHom_iff_separating]
    exact fun a ha ↦ ⟨⟨a, ha⟩, hπ ⟨a, ha⟩⟩

/-- **Qualitative two-generator reduction for Shirshov–Cohn:** for any unital JB-algebra
`A : Type u` and `a, b : A`, `ClosedJordanSubalgebra.adjoinTwo ℝ a b` embeds isometrically into
`CStarAlgebra.selfAdjointSubalgebra B` for some `B : Type u` if and only if every nonzero element
of `adjoinTwo ℝ a b` is non-vanishing in some $C^*$-representation in `Type u`. -/
theorem shirshovCohn_iff_adjoinTwo_separating.{u} {A : Type u} [JBAlgebra A] (a b : A) :
    (∃ (B : Type u) (_ : CStarAlgebra B)
        (Φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
          CStarAlgebra.selfAdjointSubalgebra B), Isometry Φ) ↔
      (∀ x : ClosedJordanSubalgebra.adjoinTwo ℝ a b, x ≠ 0 →
        ∃ (C : Type u) (_ : CStarAlgebra C)
          (π : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
            CStarAlgebra.selfAdjointSubalgebra C), π x ≠ 0) :=
  exists_isometry_cstarSelfAdjoint_iff_separating
    (ClosedJordanSubalgebra.adjoinTwo ℝ a b)

/-- **Hypothesis-sharpness counterexample for `IsSpinCliffordMap` non-scalarity:** the scalar map
`t ↦ (t : ℂ)` from `V = ℝ` into `B = ℂ` satisfies self-adjointness and `s t * s t = (‖t‖ ^ 2) • 1`
yet fails `IsSpinCliffordMap` and induces a non-isometric homomorphism on the real-line spin factor
(mapping `(-1, 1)` of norm `2` to `0`). -/
theorem not_isSpinCliffordMap_scalarOne :
    ∃ s : ℝ →ₗ[ℝ] ℂ,
      (∀ t : ℝ, IsSelfAdjoint (s t)) ∧
      (∀ t : ℝ, s t * s t = (‖t‖ ^ 2 : ℝ) • (1 : ℂ)) ∧
      ¬ IsSpinCliffordMap s := by
  let s : ℝ →ₗ[ℝ] ℂ := Algebra.linearMap ℝ ℂ
  refine ⟨s, fun t ↦ ?_, fun t ↦ ?_, fun hs ↦ ?_⟩
  · change IsSelfAdjoint (t : ℂ)
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  · change (t : ℂ) * (t : ℂ) = (‖t‖ ^ 2 : ℝ) • (1 : ℂ)
    rw [Real.norm_eq_abs, sq_abs, Algebra.smul_def, mul_one]
    change ((t : ℂ) * (t : ℂ)) = ((t ^ 2 : ℝ) : ℂ)
    push_cast
    ring
  · apply (hs.2.2 1 one_ne_zero).1
    change (1 : ℂ) = ‖(1 : ℝ)‖ • (1 : ℂ)
    simp

end BoundedCStarDirectSum

end JBAlgebra.SpinCliffordEmbed

end
