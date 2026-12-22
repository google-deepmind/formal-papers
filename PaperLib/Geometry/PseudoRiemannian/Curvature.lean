module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Indefinite Metric Traces, Curvature Symmetries, Divergences, and Left-Invariant Bridges

Domain-agnostic pseudo-Riemannian curvature, trace, divergence, Lie-derivative, sectional
curvature, and left-invariant Lie-group curvature infrastructure without `[RiemannianBundle]`.

## Main declarations

- `LinearMap.BilinForm.metricSharp`, `metricOp`, `metricTrace`, `metricContract`: basis-free
  musical sharp, index-raising operator, metric trace, and vector-valued contraction over any field.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.sharp_eq_metricSharp`,
  `IsMetricCompatible.apply_curvatureTensor_eq_neg`, `apply_curvatureTensor_swap_pairs`,
  `ricciTensor_comm`, `ricciTensor_eq_metricTrace`, `ricciTensor_eq_sum_pseudoOrthonormal`,
  `ricciOp`, `scalarCurvature`, `IsScalarFlat`.
- `TauCeti.Manifold.divVec`, `ContMDiffNondegenerateMetric.divBilin`, `divEndo`,
  `IsMetricCompatible.derivBilinearTensor_eq_apply_hom`, `apply_divEndo_eq_divBilin`,
  `divBilin_eq_trace_hom`.
- `ContMDiffNondegenerateMetric.lieDerivMetric`, `metricTrace_lieDerivMetric`,
  `IsLeviCivitaConnection.lieDerivMetric_eq_mvfderiv`, `IsKillingField`, `IsParallelBilin`.
- `ContMDiffNondegenerateMetric.planeDisc`, `IsNonDegeneratePlane`, `sectionalCurvature`,
  `sectionalCurvature_eq_of_curvatureTensor`.
- `TauCeti.Manifold.algCurvEndo`, `curvatureTensor_mulInvariantVectorField`,
  `ricciTensor_mulInvariantVectorField`, `scalarCurvature_mulInvariantVectorField`,
  `lieDerivMetric_mulInvariantVectorField`, `derivBilinearTensor_mulInvariantVectorField`,
  `hom_mulInvariantVectorField`.
- `TauCeti.Manifold.minkowskiBilin3`, `minkowskiMetric3`, and Minkowski separation witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Basis-Free Indefinite Metric Operator, Trace, and Contraction -/

namespace LinearMap.BilinForm

section Algebraic

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (g : LinearMap.BilinForm K V) (hnd : g.Nondegenerate)

/-- The **sharp musical isomorphism** `g♯ : V* ≃ₗ[K] V` of a nondegenerate bilinear form `g` on a
finite-dimensional space `V`, inverse to `LinearMap.BilinForm.toDual`. -/
def metricSharp : Module.Dual K V ≃ₗ[K] V := (g.toDual hnd).symm

theorem metricSharp_def : g.metricSharp hnd = (g.toDual hnd).symm := by rfl
@[simp, grind =] theorem apply_metricSharp_apply (f : Module.Dual K V) (v : V) :
    g (g.metricSharp hnd f) v = f v := by
  rw [metricSharp_def]; exact apply_toDual_symm_apply f v
theorem apply_apply_metricSharp {g : LinearMap.BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (f : Module.Dual K V) (v : V) :
    g v (g.metricSharp hnd f) = f v := by rw [hg.eq, apply_metricSharp_apply]
@[simp] theorem metricSharp_toDual_apply (v : V) :
    g.metricSharp hnd (g.toDual hnd v) = v := by
  rw [metricSharp_def]; exact (g.toDual hnd).symm_apply_apply v
@[simp] theorem toDual_metricSharp_apply (f : Module.Dual K V) :
    g.toDual hnd (g.metricSharp hnd f) = f := by
  rw [metricSharp_def]; exact (g.toDual hnd).apply_symm_apply f

/-- Characterization of `metricSharp` by pairing against all vectors. -/
theorem eq_metricSharp_iff {g : LinearMap.BilinForm K V} (hnd : g.Nondegenerate)
    (v : V) (f : Module.Dual K V) : v = g.metricSharp hnd f ↔ ∀ w, g v w = f w := by
  refine ⟨fun h w ↦ h ▸ apply_metricSharp_apply g hnd f w, fun h ↦ ?_⟩
  apply (g.toDual hnd).injective; ext w; rw [toDual_def, toDual_metricSharp_apply, h]

/-- The **metric operator** `B♯_g : V →ₗ[K] V` raising the right index of `B` via nondegenerate
`g`, uniquely characterized by `g (metricOp g hnd B u) v = B u v`. -/
def metricOp (B : LinearMap.BilinForm K V) : V →ₗ[K] V := (g.metricSharp hnd).toLinearMap.comp B

theorem metricOp_def (B : LinearMap.BilinForm K V) :
    g.metricOp hnd B = (g.metricSharp hnd).toLinearMap.comp B := by rfl
theorem metricOp_eq_symmCompOfNondegenerate (B : LinearMap.BilinForm K V) :
    g.metricOp hnd B = B.symmCompOfNondegenerate g hnd := by rfl
@[simp, grind =] theorem apply_metricOp_apply (B : LinearMap.BilinForm K V) (u v : V) :
    g (g.metricOp hnd B u) v = B u v := by
  rw [metricOp_def]; exact apply_metricSharp_apply g hnd (B u) v
theorem eq_metricOp_iff {g : LinearMap.BilinForm K V} (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) (L : V →ₗ[K] V) :
    L = g.metricOp hnd B ↔ ∀ u v, g (L u) v = B u v := by
  refine ⟨fun h u v ↦ h ▸ apply_metricOp_apply g hnd B u v, fun h ↦ ?_⟩
  ext u; rw [metricOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact (eq_metricSharp_iff hnd (L u) (B u)).2 (h u)
@[simp] theorem metricOp_self : g.metricOp hnd g = LinearMap.id :=
  ((eq_metricOp_iff hnd g LinearMap.id).2 fun _ _ ↦ rfl).symm
@[simp] theorem metricOp_zero : g.metricOp hnd 0 = 0 := by rw [metricOp_def, LinearMap.comp_zero]
@[simp] theorem metricOp_add (B₁ B₂ : LinearMap.BilinForm K V) :
    g.metricOp hnd (B₁ + B₂) = g.metricOp hnd B₁ + g.metricOp hnd B₂ := by
  ext u; simp [metricOp_def]
@[simp] theorem metricOp_smul (c : K) (B : LinearMap.BilinForm K V) :
    g.metricOp hnd (c • B) = c • g.metricOp hnd B := by ext u; simp [metricOp_def]
@[simp] theorem metricOp_neg (B : LinearMap.BilinForm K V) :
    g.metricOp hnd (-B) = -g.metricOp hnd B := by ext u; simp [metricOp_def]
@[simp] theorem metricOp_sub (B₁ B₂ : LinearMap.BilinForm K V) :
    g.metricOp hnd (B₁ - B₂) = g.metricOp hnd B₁ - g.metricOp hnd B₂ := by
  ext u; simp [metricOp_def]
@[simp] theorem metricOp_compLeft (L : V →ₗ[K] V) : g.metricOp hnd (g.compLeft L) = L :=
  ((eq_metricOp_iff hnd (g.compLeft L) L).2 fun _ _ ↦ rfl).symm
theorem metricOp_smulRight (α β : Module.Dual K V) :
    g.metricOp hnd (α.smulRight β) = α.smulRight (g.metricSharp hnd β) := by
  ext u; simp [metricOp_def]

/-- For symmetric `g` and symmetric `B`, `g.metricOp hnd B` is `g`-self-adjoint. -/
theorem apply_metricOp_comm {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {B : LinearMap.BilinForm K V} (hB : B.IsSymm) (u v : V) :
    g (g.metricOp hnd B u) v = g u (g.metricOp hnd B v) := by
  rw [apply_metricOp_apply, hg.eq u, apply_metricOp_apply, hB.eq]

theorem metricOp_congr {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (e : V ≃ₗ[K] W) :
    (g.congr e).metricOp (hnd.congr e) (B.congr e) = e.conj (g.metricOp hnd B) := by
  refine ((eq_metricOp_iff (hnd.congr e) (B.congr e) (e.conj (g.metricOp hnd B))).2
    fun u v ↦ ?_).symm
  simp only [congr_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, apply_metricOp_apply]

/-- The **basis-free metric trace** `tr_g(B) = tr(metricOp g hnd B)` of a bilinear form `B` with
respect to a nondegenerate bilinear form `g` on a finite-dimensional space `V`. -/
def metricTrace (B : LinearMap.BilinForm K V) : K := LinearMap.trace K V (g.metricOp hnd B)

theorem metricTrace_def (B : LinearMap.BilinForm K V) :
    g.metricTrace hnd B = LinearMap.trace K V (g.metricOp hnd B) := by rfl
@[simp] theorem metricTrace_zero : g.metricTrace hnd 0 = 0 := by simp [metricTrace_def]
@[simp] theorem metricTrace_add (B₁ B₂ : LinearMap.BilinForm K V) :
    g.metricTrace hnd (B₁ + B₂) = g.metricTrace hnd B₁ + g.metricTrace hnd B₂ := by
  simp [metricTrace_def]
@[simp] theorem metricTrace_smul (c : K) (B : LinearMap.BilinForm K V) :
    g.metricTrace hnd (c • B) = c * g.metricTrace hnd B := by simp [metricTrace_def]
@[simp] theorem metricTrace_neg (B : LinearMap.BilinForm K V) :
    g.metricTrace hnd (-B) = -g.metricTrace hnd B := by simp [metricTrace_def]
@[simp] theorem metricTrace_sub (B₁ B₂ : LinearMap.BilinForm K V) :
    g.metricTrace hnd (B₁ - B₂) = g.metricTrace hnd B₁ - g.metricTrace hnd B₂ := by
  simp [metricTrace_def]
/-- The metric trace of `g` against itself equals `finrank K V`. -/
@[simp] theorem metricTrace_self : g.metricTrace hnd g = (Module.finrank K V : K) := by
  rw [metricTrace_def, metricOp_self, LinearMap.trace_id]
@[simp] theorem metricTrace_compLeft (L : V →ₗ[K] V) :
    g.metricTrace hnd (g.compLeft L) = LinearMap.trace K V L := by
  rw [metricTrace_def, metricOp_compLeft]
/-- Rank-1 formula for `metricTrace`: `tr_g(α ⊗ β) = α(β♯)`. -/
theorem metricTrace_smulRight (α β : Module.Dual K V) :
    g.metricTrace hnd (α.smulRight β) = α (g.metricSharp hnd β) := by
  rw [metricTrace_def, metricOp_smulRight, LinearMap.trace_smulRight]
/-- For symmetric `g`, the rank-1 trace is symmetric: `tr_g(α ⊗ β) = β(α♯)`. -/
theorem metricTrace_smulRight_symm {g : LinearMap.BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (α β : Module.Dual K V) :
    g.metricTrace hnd (α.smulRight β) = β (g.metricSharp hnd α) := by
  rw [metricTrace_smulRight, ← apply_metricSharp_apply g hnd α (g.metricSharp hnd β),
    hg.eq, apply_metricSharp_apply]

/-- Dual-basis formula for `metricTrace` in any finite basis `b` (no symmetry of `g` needed). -/
theorem metricTrace_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (b : Module.Basis ι K V) :
    g.metricTrace hnd B = ∑ i, B (g.dualBasis hnd b i) (b i) := by
  rw [metricTrace_def, LinearMap.trace_eq_matrix_trace K (g.dualBasis hnd b)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    dualBasis_repr_apply, apply_metricOp_apply]
/-- Dual-basis formula for symmetric `g`: `tr_g(B) = ∑ i, B (b i) (g.dualBasis hnd b i)`. -/
theorem metricTrace_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) (b : Module.Basis ι K V) :
    g.metricTrace hnd B = ∑ i, B (b i) (g.dualBasis hnd b i) := by
  simpa only [dualBasis_dualBasis hnd hg b] using
    metricTrace_eq_sum_dualBasis g hnd B (g.dualBasis hnd b)
/-- For symmetric `g`, transposing `B` leaves `metricTrace` unchanged. -/
theorem metricTrace_flip {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) : g.metricTrace hnd B.flip = g.metricTrace hnd B := by
  let b := Module.finBasis K V
  rw [metricTrace_eq_sum_dualBasis g hnd B.flip b, metricTrace_eq_sum_dualBasis_symm hg hnd B b]
  rfl
@[simp] theorem metricTrace_compRight {g : LinearMap.BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (L : V →ₗ[K] V) :
    g.metricTrace hnd (g.compRight L) = LinearMap.trace K V L := by
  have hflip : (g.compRight L).flip = g.compLeft L := by ext u v; exact hg.eq v (L u)
  rw [← metricTrace_flip hg hnd (g.compRight L), hflip, metricTrace_compLeft]
/-- General dual-family formula: if `g` is symmetric and `g (b i) (d j) = δ_{ij}`, then
`tr_g(B) = ∑ i, B (b i) (d i)`. -/
theorem metricTrace_eq_sum_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : LinearMap.BilinForm K V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm K V) (b : Module.Basis ι K V) (d : ι → V)
    (hd : ∀ i j, g (b i) (d j) = if i = j then 1 else 0) :
    g.metricTrace hnd B = ∑ i, B (b i) (d i) := by
  have hd_eq : (g.dualBasis hnd b : ι → V) = d :=
    (dualBasis_eq_iff hnd b d).2 fun i j ↦ by rw [hg.eq, hd j i]
  rw [metricTrace_eq_sum_dualBasis_symm hg hnd B b, hd_eq]

omit [FiniteDimensional K V] in
private theorem dualBasis_eq_pseudoOrthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
  refine (dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
  split_ifs with h1 h2 h2
  · subst h1; simpa only [sq] using hε i
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · simp

/-- **Pseudo-orthonormal basis formula**: if `g (b i) (b j) = if i = j then ε i else 0` with
`ε i ^ 2 = 1`, then `tr_g(B) = ∑ i, ε i * B (b i) (b i)`. -/
theorem metricTrace_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (b : Module.Basis ι K V) (ε : ι → K)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.metricTrace hnd B = ∑ i, ε i * B (b i) (b i) := by
  have hd := dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb
  rw [metricTrace_eq_sum_dualBasis g hnd B b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun hd i, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Congruence invariance of `metricTrace` under a linear equivalence `e : V ≃ₗ[K] W`. -/
theorem metricTrace_congr {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (e : V ≃ₗ[K] W) :
    (g.congr e).metricTrace (hnd.congr e) (B.congr e) = g.metricTrace hnd B := by
  rw [metricTrace_def, metricOp_congr, LinearMap.trace_conj', ← metricTrace_def]

/-- Isometry invariance of `metricTrace`: if `g' (e u) (e v) = g u v`, then
`tr_{g'}(B') = tr_g(B' ∘ (e, e))`. -/
theorem metricTrace_isometry {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {g : LinearMap.BilinForm K V} (hnd : g.Nondegenerate)
    {g' : LinearMap.BilinForm K W} (hnd' : g'.Nondegenerate)
    (B' : LinearMap.BilinForm K W) (e : V ≃ₗ[K] W) (he : ∀ u v, g' (e u) (e v) = g u v) :
    g'.metricTrace hnd' B' = g.metricTrace hnd (B'.comp e.toLinearMap e.toLinearMap) := by
  have hg' : g' = g.congr e := by
    ext u v; rw [congr_apply, ← he (e.symm u) (e.symm v), e.apply_symm_apply, e.apply_symm_apply]
  have hB' : B' = (B'.comp e.toLinearMap e.toLinearMap).congr e := by
    ext u v; simp only [congr_apply, comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
  subst hg'; conv_lhs => rw [hB']
  exact metricTrace_congr g hnd (B'.comp e.toLinearMap e.toLinearMap) e

/-- **Basis-free metric contraction** of a vector-valued bilinear map `T : V →ₗ[K] V →ₗ[K] W`
against a nondegenerate bilinear form `g`, equal to `∑ i, T (g.dualBasis hnd b i) (b i)` in any
finite basis `b`. -/
def metricContract {W : Type*} [AddCommGroup W] [Module K W] (T : V →ₗ[K] V →ₗ[K] W) : W :=
  let b := Module.finBasis K V
  ∑ i, T (g.dualBasis hnd b i) (b i)

omit [FiniteDimensional K V] in
private theorem sum_dualBasis_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {W : Type*} [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] V →ₗ[K] W) (b₁ : Module.Basis ι₁ K V) (b₂ : Module.Basis ι₂ K V) :
    ∑ i, T (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, T (g.dualBasis hnd b₂ j) (b₂ j) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have hd_repr (i : ι₁) : d₁ i = ∑ j, g (d₁ i) (b₂ j) • d₂ j := by
    conv_lhs => rw [← d₂.sum_repr (d₁ i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dualBasis_repr_apply]
  have hb_repr (j : ι₂) : ∑ i, g (d₁ i) (b₂ j) • b₁ i = b₂ j := by
    have hcoeff (i : ι₁) : g (d₁ i) (b₂ j) = b₁.repr (b₂ j) i := by
      conv_lhs => rw [← b₁.sum_repr (b₂ j)]
      simp only [map_sum, map_smul, smul_eq_mul, d₁, apply_dualBasis_left, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hcoeff]; exact b₁.sum_repr (b₂ j)
  calc ∑ i, T (d₁ i) (b₁ i)
      = ∑ i, T (∑ j, g (d₁ i) (b₂ j) • d₂ j) (b₁ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hd_repr i]
    _ = ∑ i, ∑ j, g (d₁ i) (b₂ j) • T (d₂ j) (b₁ i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, g (d₁ i) (b₂ j) • T (d₂ j) (b₁ i) := Finset.sum_comm
    _ = ∑ j, T (d₂ j) (∑ i, g (d₁ i) (b₂ j) • b₁ i) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [map_sum, map_smul]
    _ = ∑ j, T (d₂ j) (b₂ j) := Finset.sum_congr rfl fun j _ ↦ by rw [hb_repr j]

theorem metricContract_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] V →ₗ[K] W) (b : Module.Basis ι K V) :
    g.metricContract hnd T = ∑ i, T (g.dualBasis hnd b i) (b i) :=
  sum_dualBasis_eq g hnd T (Module.finBasis K V) b
theorem metricContract_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module K W] {g : LinearMap.BilinForm K V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (T : V →ₗ[K] V →ₗ[K] W) (b : Module.Basis ι K V) :
    g.metricContract hnd T = ∑ i, T (b i) (g.dualBasis hnd b i) := by
  simpa only [dualBasis_dualBasis hnd hg b] using
    metricContract_eq_sum_dualBasis g hnd T (g.dualBasis hnd b)
theorem metricContract_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module K W] (T : V →ₗ[K] V →ₗ[K] W)
    (b : Module.Basis ι K V) (ε : ι → K) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.metricContract hnd T = ∑ i, ε i • T (b i) (b i) := by
  have hd := dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb
  rw [metricContract_eq_sum_dualBasis g hnd T b]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hd i, map_smul, LinearMap.smul_apply]
theorem map_metricContract {W U : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (T : V →ₗ[K] V →ₗ[K] W) (L : W →ₗ[K] U) :
    L (g.metricContract hnd T) = g.metricContract hnd (T.compr₂ L) := by
  simp only [metricContract, map_sum, LinearMap.compr₂_apply]
theorem metricContract_eq_metricTrace (B : LinearMap.BilinForm K V) :
    g.metricContract hnd B = g.metricTrace hnd B := by
  rw [metricContract_eq_sum_dualBasis g hnd B (Module.finBasis K V),
    metricTrace_eq_sum_dualBasis g hnd B (Module.finBasis K V)]

end Algebraic
end LinearMap.BilinForm

/-! ### 2. Indefinite Curvature Symmetries, Ricci Operator, and Scalar Curvature -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section CurvatureSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The fibrewise sharp musical isomorphism of `ContMDiffNondegenerateMetric` coincides with
`LinearMap.BilinForm.metricSharp`. -/
theorem sharp_eq_metricSharp (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.sharp x = (g x).toBilinForm.metricSharp (g.nondegenerate x) :=
  LinearEquiv.ext fun f ↦
    (LinearMap.BilinForm.eq_metricSharp_iff (g.nondegenerate x) (g.sharp x f) f).2
      (g.apply_sharp_apply x f)

section MetricCompat
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
/-- The twice-differentiated metric product rule for a smooth connection compatible with `g`. -/
theorem IsMetricCompatible.mvfderiv_mvfderiv_eq [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {X Y σ τ : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) x (X x) =
      g x (cov (fun y ↦ cov σ y (Y y)) x (X x)) (τ x) +
      g x (cov σ x (Y x)) (cov τ x (X x)) +
      (g x (cov σ x (X x)) (cov τ x (Y x)) +
      g x (σ x) (cov (fun y ↦ cov τ y (Y y)) x (X x))) := by
  have hYσ := (cov.contMDiff_apply hY hσ).mdifferentiable (by simp) x
  have hYτ := (cov.contMDiff_apply hY hτ).mdifferentiable (by simp) x
  have hmetric : (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) =
      fun y ↦ g y (cov σ y (Y y)) (τ y) + g y (σ y) (cov τ y (Y y)) :=
    funext fun y ↦ hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) y)
      (hτ.mdifferentiable (by simp) y) (Y y)
  rw [hmetric, mvfderiv_fun_add
    (g.mdifferentiableAt_apply (by simp) hYσ (hτ.mdifferentiable (by simp) x))
    (g.mdifferentiableAt_apply (by simp) (hσ.mdifferentiable (by simp) x) hYτ), add_apply,
    hcov.mvfderiv_eq hYσ (hτ.mdifferentiable (by simp) x) (X x),
    hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) x) hYτ (X x)]

/-- Curvature operators of a smooth connection compatible with `g` are `g`-skew-adjoint. -/
theorem IsMetricCompatible.apply_curvatureOperator_eq_neg [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) {X Y σ τ : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    g x (cov.curvatureOperator X Y σ x) (τ x) = -g x (σ x) (cov.curvatureOperator X Y τ x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hgdiff : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (σ y) (τ y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hσ x) (hτ x))).2
  have hcomm := mvfderiv_mlieBracket hgdiff (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [hcov.mvfderiv_eq (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x)
      (mlieBracket I X Y x),
    hcov.mvfderiv_mvfderiv_eq hY hσ hτ x, hcov.mvfderiv_mvfderiv_eq hX hσ hτ x] at hcomm
  simp only [curvatureOperator_apply, map_sub, sub_apply]; linarith

section T2Compat
variable [T2Space M] [ContMDiffCovariantDerivative cov ∞]

/-- **Last-pair antisymmetry** of the lowered curvature tensor for any smooth connection
compatible with a nondegenerate metric `g` (no positivity or torsion-free assumption). -/
theorem IsMetricCompatible.apply_curvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = -g x w (cov.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [cov.curvatureTensor_apply x hX hY hσ, cov.curvatureTensor_apply x hX hY hτ]
  exact hcov.apply_curvatureOperator_eq_neg hX hY hσ hτ x

/-- **Pair-interchange symmetry** of the lowered curvature tensor for a smooth torsion-free
connection compatible with a nondegenerate metric `g`. -/
theorem IsMetricCompatible.apply_curvatureTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = g x (cov.curvatureTensor x w z u) v := by
  let R (a b c d : TangentSpace I x) : ℝ := g x (cov.curvatureTensor x a b c) d
  have hfirst (a b c d : TangentSpace I x) : R a b c d = -R b a c d := by
    simp only [R, cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, map_neg, neg_apply]
  have hlast (a b c d : TangentSpace I x) : R a b c d = -R a b d c := by
    simpa only [R, g.apply_comm x] using hcov.apply_curvatureTensor_eq_neg x a b c d
  have hbianchi (a b c d : TangentSpace I x) : R a b c d + R b c a d + R c a b d = 0 := by
    simpa only [R, map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun q ↦ g x q d) (cov.curvatureTensor_cyclic_eq_zero ht x a b c)
  have h₁ := hbianchi u v w z; have h₂ := hbianchi v u z w
  have h₃ := hbianchi w z u v; have h₄ := hbianchi v w z u
  rw [hfirst v u z w, hlast u v z w] at h₂
  rw [hlast z u w v, hfirst z u v w, hlast u w z v, hfirst u w v z] at h₃
  rw [hlast v w z u, hlast w z v u, hlast z v w u] at h₄
  dsimp only [R] at h₁ h₂ h₃ h₄ ⊢; linarith

theorem IsLeviCivitaConnection.apply_curvatureTensor_eq_neg (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = -g x w (cov.curvatureTensor x u v z) :=
  hcov.isMetricCompatible.apply_curvatureTensor_eq_neg x u v w z
theorem IsLeviCivitaConnection.apply_curvatureTensor_swap_pairs
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = g x (cov.curvatureTensor x w z u) v :=
  hcov.isMetricCompatible.apply_curvatureTensor_swap_pairs hcov.torsion x u v w z

end T2Compat
end MetricCompat

section ExplicitCurvature
variable [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Basis-free Ricci contraction via `metricTrace`**: for any smooth connection `cov` and any
nondegenerate metric `g`, `Ric(u, v) = tr_g((w, z) ↦ g(R(w, u)v, z))`. -/
theorem ricciTensor_eq_metricTrace (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((g x).toBilinForm.compLeft (((cov.curvatureTensor x).flip u).flip v)) := by
  rw [LinearMap.BilinForm.metricTrace_compLeft, cov.ricciTensor_apply]

/-- **Pseudo-orthonormal Ricci contraction**: `Ric(u, v) = ∑ i, ε i * g(R(b i, u)v, b i)`. -/
theorem ricciTensor_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0)
    (u v : TangentSpace I x) :
    cov.ricciTensor x u v = ∑ i, ε i * g x (cov.curvatureTensor x (b i) u v) (b i) := by
  rw [ricciTensor_eq_metricTrace g cov x u v,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  rfl

/-- The **Ricci operator** `Q : T_x M →ₗ[ℝ] T_x M` raising an index of `Ric` via `g`. -/
def ricciOp (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x) (cov.ricciTensor x)
theorem ricciOp_def (x : M) :
    g.ricciOp cov x = (g x).toBilinForm.metricOp (g.nondegenerate x) (cov.ricciTensor x) := by rfl
@[simp, grind =] theorem apply_ricciOp_apply (x : M) (u v : TangentSpace I x) :
    g x (g.ricciOp cov x u) v = cov.ricciTensor x u v := by
  rw [ricciOp_def]
  exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
    (cov.ricciTensor x) u v

/-- The **scalar curvature** of a smooth connection `cov` with respect to a nondegenerate metric
`g`, defined basis-freely as `tr_g(Ric) = tr(ricciOp)`. -/
def scalarCurvature (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (cov.ricciTensor x)
theorem scalarCurvature_def (x : M) :
    g.scalarCurvature cov x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (cov.ricciTensor x) := by rfl
theorem scalarCurvature_eq_trace_ricciOp (x : M) :
    g.scalarCurvature cov x = LinearMap.trace ℝ (TangentSpace I x) (g.ricciOp cov x) := by rfl
theorem scalarCurvature_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.scalarCurvature cov x = ∑ i, ε i * cov.ricciTensor x (b i) (b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)
@[simp] theorem scalarCurvature_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.scalarCurvature cov x = 0 := by
  rw [scalarCurvature_def, cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h,
    LinearMap.BilinForm.metricTrace_zero]

/-- A manifold with nondegenerate metric `g` and smooth connection `cov` is **scalar-flat** if its
scalar curvature vanishes identically. -/
def IsScalarFlat : Prop := ∀ x : M, g.scalarCurvature cov x = 0
theorem isScalarFlat_def : g.IsScalarFlat cov ↔ ∀ x : M, g.scalarCurvature cov x = 0 := Iff.rfl
@[simp, grind =] theorem isScalarFlat_iff :
    g.IsScalarFlat cov ↔ ∀ x : M, g.scalarCurvature cov x = 0 := Iff.rfl

end ExplicitCurvature

section RicciSymm
variable [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Symmetry of the Ricci tensor for a torsion-free connection compatible with `g`. -/
theorem IsMetricCompatible.ricciTensor_comm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = cov.ricciTensor x v u := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [ricciTensor_eq_metricTrace g cov x u v,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    ricciTensor_eq_metricTrace g cov x v u,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change g x (cov.curvatureTensor x (d i) u v) (b i) =
    g x (cov.curvatureTensor x (b i) v u) (d i)
  calc g x (cov.curvatureTensor x (d i) u v) (b i)
      = g x (cov.curvatureTensor x v (b i) (d i)) u :=
        hcov.apply_curvatureTensor_swap_pairs ht x (d i) u v (b i)
    _ = -g x (cov.curvatureTensor x (b i) v (d i)) u := by
        rw [cov.curvatureTensor_antisymm x v (b i), LinearMap.neg_apply, map_neg, neg_apply]
    _ = g x (d i) (cov.curvatureTensor x (b i) v u) := by
        rw [hcov.apply_curvatureTensor_eq_neg x (b i) v (d i) u]; ring
    _ = g x (cov.curvatureTensor x (b i) v u) (d i) := g.apply_comm x _ _

theorem IsMetricCompatible.ricciTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) : (cov.ricciTensor x).IsSymm := ⟨hcov.ricciTensor_comm ht x⟩
theorem IsLeviCivitaConnection.ricciTensor_comm (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (u v : TangentSpace I x) : cov.ricciTensor x u v = cov.ricciTensor x v u :=
  hcov.isMetricCompatible.ricciTensor_comm hcov.torsion x u v
theorem IsLeviCivitaConnection.ricciTensor_isSymm (hcov : g.IsLeviCivitaConnection cov)
    (x : M) : (cov.ricciTensor x).IsSymm :=
  hcov.isMetricCompatible.ricciTensor_isSymm hcov.torsion x

/-- For a Levi-Civita connection of `g`, the Ricci operator is `g`-self-adjoint. -/
theorem IsLeviCivitaConnection.apply_ricciOp_comm (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (u v : TangentSpace I x) :
    g x (g.ricciOp cov x u) v = g x u (g.ricciOp cov x v) :=
  LinearMap.BilinForm.apply_metricOp_comm (g.symm x) (g.nondegenerate x)
    ⟨hcov.ricciTensor_comm x⟩ u v

end RicciSymm
end CurvatureSymmetries

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 3. Basis-Free Divergence Operators -/

namespace TauCeti.Manifold

section DivVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **divergence of a vector field** `V` with respect to `cov`: `tr(u ↦ ∇_u V)`. -/
def divVec (V : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (cov V x).toLinearMap
theorem divVec_def (V : Π x : M, TangentSpace I x) (x : M) :
    divVec cov V x = LinearMap.trace ℝ (TangentSpace I x) (cov V x).toLinearMap := by rfl
@[simp] theorem divVec_zero (x : M) :
    divVec cov (0 : Π y : M, TangentSpace I y) x = 0 := by rw [divVec_def, cov.zero]; simp

/-- Pseudo-orthonormal basis formula for `divVec`: `div V = ∑ i, ε i * g(∇_{b i} V, b i)`. -/
theorem divVec_eq_sum_pseudoOrthonormal [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : Π x : M, TangentSpace I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    divVec cov V x = ∑ i, ε i * g x (cov V x (b i)) (b i) := by
  rw [divVec_def, ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x)]
  exact LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

end DivVec

namespace ContMDiffNondegenerateMetric

section Divergences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (h : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
  (Q : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)

private def derivBilinSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x v z u)
    (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The **metric divergence of a bilinear form field** `B` against a smooth nondegenerate metric
`h` and connection `cov`: the covector `z ↦ tr_h((u, v) ↦ (∇_u B)(v, z))`.
Taking `h = g` gives `div B`; taking an associated metric `h = g̃` gives `div* B`. -/
def divBilin (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (h x).toBilinForm.metricTrace (h.nondegenerate x) (derivBilinSlice cov B x z)
  map_add' z₁ z₂ := by
    have hadd : derivBilinSlice cov B x (z₁ + z₂) =
        derivBilinSlice cov B x z₁ + derivBilinSlice cov B x z₂ := by
      ext u v; simp [derivBilinSlice]
    rw [hadd, LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by
    have hsmul : derivBilinSlice cov B x (c • z) = c • derivBilinSlice cov B x z := by
      ext u v; simp [derivBilinSlice]
    rw [hsmul, LinearMap.BilinForm.metricTrace_smul]; rfl

theorem divBilin_def (x : M) (z : TangentSpace I x) :
    h.divBilin cov B x z =
      (h x).toBilinForm.metricTrace (h.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x v z u)
          (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl
theorem divBilin_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    h.divBilin cov B x z =
      ∑ i, cov.derivBilinearTensor B x (b i) z
        ((h x).toBilinForm.dualBasis (h.nondegenerate x) b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (h.nondegenerate x) _ b
theorem divBilin_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, h x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    h.divBilin cov B x z = ∑ i, ε i * cov.derivBilinearTensor B x (b i) z (b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (h.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

/-- The **metric divergence of an endomorphism field** `Q` against a smooth nondegenerate metric
`h` and connection `cov`: the tangent vector contracting `(u, v) ↦ (∇_u Q) v` against `h`. -/
def divEndo (x : M) : TangentSpace I x :=
  (h x).toBilinForm.metricContract (h.nondegenerate x) (cov.hom cov Q x).toLinearMap₁₂
theorem divEndo_def (x : M) :
    h.divEndo cov Q x =
      (h x).toBilinForm.metricContract (h.nondegenerate x)
        (cov.hom cov Q x).toLinearMap₁₂ := by rfl
theorem divEndo_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    h.divEndo cov Q x =
      ∑ i, cov.hom cov Q x ((h x).toBilinForm.dualBasis (h.nondegenerate x) b i) (b i) :=
  LinearMap.BilinForm.metricContract_eq_sum_dualBasis (h x).toBilinForm (h.nondegenerate x)
    (cov.hom cov Q x).toLinearMap₁₂ b
theorem divEndo_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, h x (b i) (b j) = if i = j then ε i else 0) :
    h.divEndo cov Q x = ∑ i, ε i • cov.hom cov Q x (b i) (b i) :=
  LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal (h x).toBilinForm
    (h.nondegenerate x) (cov.hom cov Q x).toLinearMap₁₂ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

variable {cov B Q}

/-- **Covariant-derivative lowering bridge**: if `cov` is compatible with `g`, `Q` is
differentiable at `x`, and `B y u v = g y (Q y u) v`, then `(∇_u B)(v, z) = g((∇_u Q) v, z)`. -/
theorem IsMetricCompatible.derivBilinearTensor_eq_apply_hom
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hcov : g.IsMetricCompatible cov) {x : M}
    (hQ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x)
    (hBQ : ∀ y u v, B y u v = g y (Q y u) v) (u v z : TangentSpace I x) :
    cov.derivBilinearTensor B x v z u = g x (cov.hom cov Q x u v) z := by
  have hBdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hfun : (fun y ↦ B y (σ y) (τ y)) = fun y ↦ g y (Q y (σ y)) (τ y) :=
      funext fun y ↦ hBQ y (σ y) (τ y)
    rw [hfun]; exact g.mdifferentiableAt_apply (by simp) (hQ.clm_bundle_apply hσ) hτ
  have hpair : (fun y ↦ B y (extend E v y) (extend E z y)) =
      fun y ↦ g y (Q y (extend E v y)) (extend E z y) := funext fun y ↦ hBQ y _ _
  rw [cov.derivBilinearTensor_apply_eq_extend hBdiff, hpair,
    hcov.mvfderiv_eq (hQ.clm_bundle_apply (mdifferentiableAt_extend I E v))
      (mdifferentiableAt_extend I E z) u,
    hBQ, hBQ, cov.hom_apply_eq_extend cov hQ u v]
  simp only [extend_apply_self, map_sub, sub_apply]; ring

/-- **Arbitrary-metric divergence bridge**: for any two smooth nondegenerate metrics `g`, `h`,
`g(div_h Q, z) = (div_h B)(z)` whenever `B y u v = g y (Q y u) v`. -/
theorem IsMetricCompatible.apply_divEndo_eq_divBilin
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hcov : g.IsMetricCompatible cov) {x : M}
    (hQ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x)
    (hBQ : ∀ y u v, B y u v = g y (Q y u) v) (z : TangentSpace I x) :
    g x (h.divEndo cov Q x) z = h.divBilin cov B x z := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [h.divEndo_eq_sum_dualBasis cov Q x b, h.divBilin_eq_sum_dualBasis cov B x b z,
    map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (hcov.derivBilinearTensor_eq_apply_hom hQ hBQ _ _ _).symm

/-- **Self-adjoint trace formula for divergence**: when `Q` is `g`-self-adjoint and `cov` is
`g`-compatible, `(div_g B)(z) = tr(u ↦ (∇_u Q) z)`. -/
theorem IsMetricCompatible.divBilin_eq_trace_hom
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hcov : g.IsMetricCompatible cov) {x : M}
    (hQ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x)
    (hBQ : ∀ y u v, B y u v = g y (Q y u) v)
    (hsym : ∀ y u v, g y (Q y u) v = g y u (Q y v)) (z : TangentSpace I x) :
    g.divBilin cov B x z =
      LinearMap.trace ℝ (TangentSpace I x) ((cov.hom cov Q x).toLinearMap₁₂.flip z) := by
  have hBsym : ∀ y u v, B y u v = B y v u := fun y u v ↦ by
    rw [hBQ, hBQ, hsym y u v, g.apply_comm]
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    g.divBilin_eq_sum_dualBasis cov B x b z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval := congrArg (fun L ↦ L ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i))
    (cov.derivBilinearTensor_apply_comm hBsym (b i) z)
  rw [hval, hcov.derivBilinearTensor_eq_apply_hom hQ hBQ]; rfl

end Divergences

/-! ### 4. Metric Lie Derivative, Killing Fields, and Parallel Bilinear Forms -/

section LieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **Lie derivative of a nondegenerate metric `g`** along `V`, expressed covariantly via
`cov` as `(𝓛_V g)(u, v) = g(∇_u V, v) + g(u, ∇_v V)`. -/
def lieDerivMetric (V : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compLeft (cov V x).toLinearMap +
    (g x).toBilinForm.compRight (cov V x).toLinearMap
theorem lieDerivMetric_def (V : Π x : M, TangentSpace I x) (x : M) :
    g.lieDerivMetric cov V x =
      (g x).toBilinForm.compLeft (cov V x).toLinearMap +
        (g x).toBilinForm.compRight (cov V x).toLinearMap := by rfl
@[simp, grind =] theorem lieDerivMetric_apply (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    g.lieDerivMetric cov V x u v = g x (cov V x u) v + g x u (cov V x v) := by rfl
theorem lieDerivMetric_comm (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric cov V x u v = g.lieDerivMetric cov V x v u := by
  simp only [lieDerivMetric_apply, g.apply_comm x v, g.apply_comm x u]; ring
theorem lieDerivMetric_isSymm (V : Π x : M, TangentSpace I x) (x : M) :
    (g.lieDerivMetric cov V x).IsSymm := ⟨g.lieDerivMetric_comm cov V x⟩
@[simp] theorem lieDerivMetric_zero (x : M) :
    g.lieDerivMetric cov (0 : Π y : M, TangentSpace I y) x = 0 := by ext u v; simp [cov.zero]

/-- **Trace of the metric Lie derivative equals twice the divergence**:
`tr_g(𝓛_V g) = 2 * div V`. -/
theorem metricTrace_lieDerivMetric [FiniteDimensional ℝ E] (V : Π x : M, TangentSpace I x)
    (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.lieDerivMetric cov V x) =
      2 * divVec cov V x := by
  rw [lieDerivMetric_def, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_compLeft,
    LinearMap.BilinForm.metricTrace_compRight (g.symm x), divVec_def]; ring

/-- **Intrinsic Lie-bracket formula for `lieDerivMetric`**: for a Levi-Civita connection of `g`,
`(𝓛_V g)(X, Y) = V(g(X, Y)) - g([V, X], Y) - g(X, [V, Y])`. -/
theorem IsLeviCivitaConnection.lieDerivMetric_eq_mvfderiv [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) {V X Y : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g.lieDerivMetric cov V x (X x) (Y x) =
      mvfderiv I (fun y ↦ g y (X y) (Y y)) x (V x) -
        g x (mlieBracket I V X x) (Y x) - g x (X x) (mlieBracket I V Y x) := by
  have hm := hcov.isMetricCompatible.mvfderiv_eq hX hY (V x)
  have ht1 := (torsion_eq_zero_iff cov).1 hcov.torsion hV hX
  have ht2 := (torsion_eq_zero_iff cov).1 hcov.torsion hV hY
  rw [lieDerivMetric_apply, hm, ← ht1, ← ht2]; simp only [map_sub, sub_apply]; ring

/-- A vector field `V` is a **Killing field** of `(g, cov)` if `𝓛_V g = 0` everywhere. -/
def IsKillingField (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, g.lieDerivMetric cov V x = 0
theorem isKillingField_def (V : Π x : M, TangentSpace I x) :
    g.IsKillingField cov V ↔ ∀ x : M, g.lieDerivMetric cov V x = 0 := Iff.rfl
@[simp, grind =] theorem isKillingField_iff (V : Π x : M, TangentSpace I x) :
    g.IsKillingField cov V ↔ ∀ x : M, g.lieDerivMetric cov V x = 0 := Iff.rfl
theorem isKillingField_iff_apply (V : Π x : M, TangentSpace I x) :
    g.IsKillingField cov V ↔ ∀ (x : M) (u v : TangentSpace I x),
      g x (cov V x u) v + g x u (cov V x v) = 0 :=
  ⟨fun h x u v ↦ by simpa only [lieDerivMetric_apply, LinearMap.zero_apply] using congr($(h x) u v),
   fun h x ↦ by ext u v; simpa only [lieDerivMetric_apply, LinearMap.zero_apply] using h x u v⟩
theorem isKillingField_zero : g.IsKillingField cov (0 : Π y : M, TangentSpace I y) :=
  fun x ↦ g.lieDerivMetric_zero cov x

/-- Every Killing vector field is divergence-free: `div V = 0`. -/
theorem IsKillingField.divVec_eq_zero [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {V : Π x : M, TangentSpace I x} (hV : g.IsKillingField cov V) (x : M) :
    divVec cov V x = 0 := by
  have ht := g.metricTrace_lieDerivMetric cov V x
  rw [hV x, LinearMap.BilinForm.metricTrace_zero] at ht; linarith

end LieDeriv

/-! ### 5. Non-Degenerate Planes and Sectional Curvature -/

section Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **Gram discriminant** `g(u, u) g(v, v) - g(u, v)²` of `(u, v)` at `x`. -/
def planeDisc (x : M) (u v : TangentSpace I x) : ℝ := g x u u * g x v v - (g x u v) ^ 2

theorem planeDisc_def (x : M) (u v : TangentSpace I x) :
    g.planeDisc x u v = g x u u * g x v v - (g x u v) ^ 2 := by rfl
theorem planeDisc_comm (x : M) (u v : TangentSpace I x) :
    g.planeDisc x u v = g.planeDisc x v u := by
  rw [planeDisc_def, planeDisc_def, g.apply_comm x v u]; ring
@[simp] theorem planeDisc_self (x : M) (u : TangentSpace I x) : g.planeDisc x u u = 0 := by
  rw [planeDisc_def]; ring
@[simp] theorem planeDisc_zero_left (x : M) (v : TangentSpace I x) : g.planeDisc x 0 v = 0 := by
  simp [planeDisc_def]
@[simp] theorem planeDisc_zero_right (x : M) (u : TangentSpace I x) : g.planeDisc x u 0 = 0 := by
  simp [planeDisc_def]

/-- Under a `2 × 2` linear change of basis of a tangent plane, `planeDisc` scales by
`(a d - b c)²`. -/
theorem planeDisc_linear_comb (x : M) (u v : TangentSpace I x) (a b c d : ℝ) :
    g.planeDisc x (a • u + b • v) (c • u + d • v) = (a * d - b * c) ^ 2 * g.planeDisc x u v := by
  simp only [planeDisc_def, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    g.apply_comm x v u]; ring

theorem planeDisc_smul_left (x : M) (c : ℝ) (u v : TangentSpace I x) :
    g.planeDisc x (c • u) v = c ^ 2 * g.planeDisc x u v := by
  simpa using g.planeDisc_linear_comb x u v c 0 0 1

theorem planeDisc_add_smul_left (x : M) (c : ℝ) (u v : TangentSpace I x) :
    g.planeDisc x (u + c • v) v = g.planeDisc x u v := by
  simpa using g.planeDisc_linear_comb x u v 1 c 0 1

/-- A tangent pair `(u, v)` spans a **non-degenerate 2-plane** if `planeDisc ≠ 0`. -/
def IsNonDegeneratePlane (x : M) (u v : TangentSpace I x) : Prop := g.planeDisc x u v ≠ 0

theorem isNonDegeneratePlane_def (x : M) (u v : TangentSpace I x) :
    g.IsNonDegeneratePlane x u v ↔ g.planeDisc x u v ≠ 0 := Iff.rfl
@[simp, grind =] theorem isNonDegeneratePlane_iff (x : M) (u v : TangentSpace I x) :
    g.IsNonDegeneratePlane x u v ↔ g.planeDisc x u v ≠ 0 := Iff.rfl
theorem isNonDegeneratePlane_comm (x : M) (u v : TangentSpace I x) :
    g.IsNonDegeneratePlane x u v ↔ g.IsNonDegeneratePlane x v u := by
  rw [isNonDegeneratePlane_iff, isNonDegeneratePlane_iff, planeDisc_comm]
theorem not_isNonDegeneratePlane_self (x : M) (u : TangentSpace I x) :
    ¬ g.IsNonDegeneratePlane x u u := by simp
theorem isNonDegeneratePlane_smul_left (x : M) {c : ℝ} (hc : c ≠ 0) (u v : TangentSpace I x) :
    g.IsNonDegeneratePlane x (c • u) v ↔ g.IsNonDegeneratePlane x u v := by
  simp only [isNonDegeneratePlane_iff, planeDisc_smul_left, ne_eq, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), hc, false_or]
theorem isNonDegeneratePlane_add_smul_left (x : M) (c : ℝ) (u v : TangentSpace I x) :
    g.IsNonDegeneratePlane x (u + c • v) v ↔ g.IsNonDegeneratePlane x u v := by
  simp only [isNonDegeneratePlane_iff, planeDisc_add_smul_left]

variable [FiniteDimensional ℝ E] [T2Space M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **indefinite sectional curvature** `K(u, v) = g(R(u, v)v, u) / planeDisc(u, v)`.
Geometrically meaningful when `g.IsNonDegeneratePlane x u v`. -/
def sectionalCurvature (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (cov.curvatureTensor x u v v) u / g.planeDisc x u v

theorem sectionalCurvature_def (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v =
      g x (cov.curvatureTensor x u v v) u / g.planeDisc x u v := by rfl

theorem sectionalCurvature_smul_left (x : M) {c : ℝ} (hc : c ≠ 0) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x (c • u) v = g.sectionalCurvature cov x u v := by
  rw [sectionalCurvature_def, sectionalCurvature_def, g.planeDisc_smul_left x c u v]
  have hnum : g x (cov.curvatureTensor x (c • u) v v) (c • u) =
      c ^ 2 * g x (cov.curvatureTensor x u v v) u := by
    simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]; ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- If `R(w, a)b = κ (g(a, b) w - g(w, b) a)` at `x`, then every non-degenerate plane `(u, v)` at
`x` has sectional curvature `κ`. -/
theorem sectionalCurvature_eq_of_curvatureTensor (x : M) (κ : ℝ)
    (hR : ∀ w a b : TangentSpace I x,
      cov.curvatureTensor x w a b = κ • (g x a b • w - g x w b • a))
    {u v : TangentSpace I x} (hnd : g.IsNonDegeneratePlane x u v) :
    g.sectionalCurvature cov x u v = κ := by
  rw [sectionalCurvature_def, hR u v v]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, g.apply_comm x v u]
  have hd : g x v v * g x u u - g x u v * g x u v = g.planeDisc x u v := by
    rw [planeDisc_def]; ring
  rw [hd]; exact mul_div_cancel_right₀ κ hnd

end Sectional

section SectionalCompat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

theorem IsMetricCompatible.sectionalCurvature_comm (hcov : g.IsMetricCompatible cov)
    (x : M) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u v = g.sectionalCurvature cov x v u := by
  rw [sectionalCurvature_def, sectionalCurvature_def, g.planeDisc_comm x u v]
  congr 1
  rw [cov.curvatureTensor_antisymm x v u, LinearMap.neg_apply, map_neg, neg_apply,
    hcov.apply_curvatureTensor_eq_neg x u v u v, neg_neg, g.apply_comm x u]

theorem IsMetricCompatible.sectionalCurvature_add_smul_left (hcov : g.IsMetricCompatible cov)
    (x : M) (c : ℝ) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x (u + c • v) v = g.sectionalCurvature cov x u v := by
  rw [sectionalCurvature_def, sectionalCurvature_def, g.planeDisc_add_smul_left x c u v]
  congr 1
  have hzero : g x (cov.curvatureTensor x u v v) v = 0 := by
    have hskew := hcov.apply_curvatureTensor_eq_neg x u v v v
    rw [g.apply_comm x v] at hskew; linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cov.curvatureTensor_self, smul_zero, add_zero, smul_eq_mul, hzero, mul_zero]

theorem IsMetricCompatible.sectionalCurvature_smul_right (hcov : g.IsMetricCompatible cov)
    (x : M) {c : ℝ} (hc : c ≠ 0) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u (c • v) = g.sectionalCurvature cov x u v := by
  rw [hcov.sectionalCurvature_comm, g.sectionalCurvature_smul_left cov x hc,
    hcov.sectionalCurvature_comm]

theorem IsMetricCompatible.sectionalCurvature_add_smul_right (hcov : g.IsMetricCompatible cov)
    (x : M) (c : ℝ) (u v : TangentSpace I x) :
    g.sectionalCurvature cov x u (v + c • u) = g.sectionalCurvature cov x u v := by
  rw [hcov.sectionalCurvature_comm, hcov.sectionalCurvature_add_smul_left,
    hcov.sectionalCurvature_comm]

end SectionalCompat

end ContMDiffNondegenerateMetric

section ParallelBilin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- A field of continuous bilinear forms `B` is **parallel** for `cov` if `(∇_u B)(v, w) = 0`. -/
def IsParallelBilin : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), cov.derivBilinearTensor B x v w u = 0
theorem isParallelBilin_def :
    IsParallelBilin cov B ↔
      ∀ (x : M) (u v w : TangentSpace I x), cov.derivBilinearTensor B x v w u = 0 := Iff.rfl
@[simp, grind =] theorem isParallelBilin_iff :
    IsParallelBilin cov B ↔
      ∀ (x : M) (u v w : TangentSpace I x), cov.derivBilinearTensor B x v w u = 0 := Iff.rfl
theorem isParallelBilin_iff_derivBilinearTensor_eq_zero :
    IsParallelBilin cov B ↔ ∀ x : M, cov.derivBilinearTensor B x = 0 :=
  ⟨fun h x ↦ by ext v w u; exact h x u v w, fun h x u v w ↦ by simp [h x]⟩
/-- Any nondegenerate metric `g` is parallel with respect to any `g`-compatible connection. -/
theorem ContMDiffNondegenerateMetric.IsMetricCompatible.isParallelBilin
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) : IsParallelBilin cov g :=
  (isParallelBilin_iff_derivBilinearTensor_eq_zero cov g).2
    (ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.1 hcov)

end ParallelBilin

/-! ### 6. Left-Invariant Curvature Bridge on Lie Groups -/

section LeftInvariantBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x
    invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

private theorem mulInvariantVectorField_sub_apply (a b : GroupLieAlgebra I G) (x : G) :
    mulInvariantVectorField (a - b) x =
      mulInvariantVectorField a x - mulInvariantVectorField b x :=
  (leftTransEquiv x).map_sub a b

/-- The algebraic curvature endomorphism `c ↦ ∇_c(∇_a b) - ∇_a(∇_c b) - ∇_{[c, a]} b` on
`GroupLieAlgebra I G` determined by an algebraic connection map `nablaAlg`. -/
def algCurvEndo [CompleteSpace E]
    (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
    (a b : GroupLieAlgebra I G) : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G where
  toFun c := nablaAlg c (nablaAlg a b) - nablaAlg a (nablaAlg c b) - nablaAlg ⁅c, a⁆ b
  map_add' c₁ c₂ := by
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    have hbr : ⁅c₁ + c₂, a⁆ = ⁅c₁, a⁆ + ⁅c₂, a⁆ := by
      simp only [GroupLieAlgebra.bracket_def, mulInvariantVectorField_add]
      exact mlieBracket_add_left (mdifferentiableAt_mulInvariantVectorField c₁)
        (mdifferentiableAt_mulInvariantVectorField c₂)
    rw [hbr]; simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r c := by
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    have hbr : ⁅r • c, a⁆ = r • ⁅c, a⁆ := by
      simp only [GroupLieAlgebra.bracket_def, mulInvariantVectorField_smul]
      exact mlieBracket_const_smul_left (mdifferentiableAt_mulInvariantVectorField c)
    rw [hbr]; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub]

@[simp, grind =] theorem algCurvEndo_apply [CompleteSpace E]
    (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
    (a b c : GroupLieAlgebra I G) :
    algCurvEndo nablaAlg a b c =
      nablaAlg c (nablaAlg a b) - nablaAlg a (nablaAlg c b) - nablaAlg ⁅c, a⁆ b := by rfl

section SmoothLeftInvariant

variable [FiniteDimensional ℝ E] [T2Space G]
  {cov : CovariantDerivative I E (fun x : G ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]
  (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)

/-- **Left-invariant curvature tensor formula**:
`R(X_a, X_b) X_c = X_{∇_a(∇_b c) - ∇_b(∇_a c) - ∇_{[a,b]} c}`. -/
theorem curvatureTensor_mulInvariantVectorField
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (x : G),
      cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
        mulInvariantVectorField (nablaAlg a b) x)
    (a b c : GroupLieAlgebra I G) (x : G) :
    cov.curvatureTensor x (mulInvariantVectorField a x) (mulInvariantVectorField b x)
        (mulInvariantVectorField c x) =
      mulInvariantVectorField
        (nablaAlg a (nablaAlg b c) - nablaAlg b (nablaAlg a c) - nablaAlg ⁅a, b⁆ c) x := by
  have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hbc : (fun y ↦ cov (mulInvariantVectorField c) y (mulInvariantVectorField b y)) =
      mulInvariantVectorField (nablaAlg b c) := funext (hnabla b c)
  have hac : (fun y ↦ cov (mulInvariantVectorField c) y (mulInvariantVectorField a y)) =
      mulInvariantVectorField (nablaAlg a c) := funext (hnabla a c)
  have hbr : mlieBracket I (mulInvariantVectorField a) (mulInvariantVectorField b) =
      mulInvariantVectorField ⁅a, b⁆ := by
    rw [GroupLieAlgebra.bracket_def]; exact (mulInvariantVectorField_mlieBracket a b).symm
  rw [cov.curvatureTensor_apply x (contMDiff_mulInvariantVectorField_infty a)
      (contMDiff_mulInvariantVectorField_infty b) (contMDiff_mulInvariantVectorField_infty c),
    curvatureOperator_apply, hbc, hac, hbr, hnabla a (nablaAlg b c) x, hnabla b (nablaAlg a c) x,
    hnabla ⁅a, b⁆ c x, mulInvariantVectorField_sub_apply, mulInvariantVectorField_sub_apply]

/-- **Left-invariant Ricci trace formula**:
`Ric_x(X_a, X_b) = tr(algCurvEndo nablaAlg a b)`. -/
theorem ricciTensor_mulInvariantVectorField_eq_trace
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (x : G),
      cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
        mulInvariantVectorField (nablaAlg a b) x)
    (a b : GroupLieAlgebra I G) (x : G) :
    cov.ricciTensor x (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
      LinearMap.trace ℝ (GroupLieAlgebra I G) (algCurvEndo nablaAlg a b) := by
  let e : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x := leftTransEquiv x
  have hconj : (((cov.curvatureTensor x).flip (mulInvariantVectorField a x)).flip
      (mulInvariantVectorField b x)) = e.conj (algCurvEndo nablaAlg a b) := by
    ext v
    obtain ⟨c, rfl⟩ : ∃ c : GroupLieAlgebra I G, e c = v := ⟨e.symm v, e.apply_symm_apply v⟩
    simp only [LinearMap.flip_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    exact curvatureTensor_mulInvariantVectorField nablaAlg hnabla c a b x
  rw [cov.ricciTensor_apply, hconj, LinearMap.trace_conj']

/-- **Left-invariance of the Ricci tensor**: `Ric_x(X_a, X_b) = Ric_1(a, b)` for all `x ∈ G`. -/
theorem ricciTensor_mulInvariantVectorField
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (x : G),
      cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
        mulInvariantVectorField (nablaAlg a b) x)
    (a b : GroupLieAlgebra I G) (x : G) :
    cov.ricciTensor x (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
      cov.ricciTensor 1 a b := by
  have h1 := ricciTensor_mulInvariantVectorField_eq_trace nablaAlg hnabla a b (1 : G)
  simp only [mulInvariantVectorField_one] at h1
  rw [ricciTensor_mulInvariantVectorField_eq_trace nablaAlg hnabla a b x, h1]

/-- **Constancy of scalar curvature** for a left-invariant metric and connection on a Lie group. -/
theorem ContMDiffNondegenerateMetric.scalarCurvature_mulInvariantVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hL : ∀ (x : G) (a c : GroupLieAlgebra I G),
      g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g 1 a c)
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (x : G),
      cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
        mulInvariantVectorField (nablaAlg a b) x)
    (x : G) : g.scalarCurvature cov x = g.scalarCurvature cov 1 := by
  let e : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x := leftTransEquiv x
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate 1) (g.nondegenerate x)
      (cov.ricciTensor x) e (fun a c ↦ hL x a c)]
  congr 1; ext a c
  exact ricciTensor_mulInvariantVectorField nablaAlg hnabla a c x

end SmoothLeftInvariant

section FirstOrderLeftInvariant

variable {cov : CovariantDerivative I E (fun x : G ↦ TangentSpace I x)}
  (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)

/-- **Left-invariant metric Lie derivative formula**:
`(𝓛_{X_a} g)(X_b, X_c) = g₁(∇_b a, c) + g₁(b, ∇_c a)`. -/
theorem ContMDiffNondegenerateMetric.lieDerivMetric_mulInvariantVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hL : ∀ (x : G) (a c : GroupLieAlgebra I G),
      g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g 1 a c)
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (x : G),
      cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
        mulInvariantVectorField (nablaAlg a b) x)
    (a b c : GroupLieAlgebra I G) (x : G) :
    g.lieDerivMetric cov (mulInvariantVectorField a) x
        (mulInvariantVectorField b x) (mulInvariantVectorField c x) =
      g 1 (nablaAlg b a) c + g 1 b (nablaAlg c a) := by
  rw [lieDerivMetric_apply, hnabla b a x, hnabla c a x, hL x (nablaAlg b a) c,
    hL x b (nablaAlg c a)]

/-- **Left-invariant covariant derivative of a bilinear form**:
`(∇_{X_a} B)(X_b, X_c) = -B₁(∇_a b, c) - B₁(b, ∇_a c)`. -/
theorem derivBilinearTensor_mulInvariantVectorField [FiniteDimensional ℝ E]
    (B : (x : G) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : G)
    (hBdiff : ∀ ⦃σ τ : Π y : G, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hBL : ∀ (y : G) (u v : GroupLieAlgebra I G),
      B y (mulInvariantVectorField u y) (mulInvariantVectorField v y) = B 1 u v)
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (y : G),
      cov (mulInvariantVectorField b) y (mulInvariantVectorField a y) =
        mulInvariantVectorField (nablaAlg a b) y)
    (a b c : GroupLieAlgebra I G) :
    cov.derivBilinearTensor B x (mulInvariantVectorField b x)
        (mulInvariantVectorField c x) (mulInvariantVectorField a x) =
      -B 1 (nablaAlg a b) c - B 1 b (nablaAlg a c) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have hconst : (fun y ↦ B y (mulInvariantVectorField b y) (mulInvariantVectorField c y)) =
      fun _ ↦ B 1 b c := funext fun y ↦ hBL y b c
  rw [cov.derivBilinearTensor_apply hBdiff (mdifferentiableAt_mulInvariantVectorField b)
      (mdifferentiableAt_mulInvariantVectorField c),
    hconst, mvfderiv_const, zero_apply,
    hnabla a b x, hnabla a c x, hBL x (nablaAlg a b) c, hBL x b (nablaAlg a c)]
  ring

/-- **Left-invariant covariant derivative of an endomorphism**:
`(∇_{X_a} φ)(X_b) = X_{∇_a (φ₀ b) - φ₀ (∇_a b)}`. -/
theorem hom_mulInvariantVectorField [FiniteDimensional ℝ E]
    (φ : (x : G) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (φ₀ : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G) (x : G)
    (hφ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (φ y)) x)
    (hφL : ∀ (y : G) (b : GroupLieAlgebra I G),
      φ y (mulInvariantVectorField b y) = mulInvariantVectorField (φ₀ b) y)
    (hnabla : ∀ (a b : GroupLieAlgebra I G) (y : G),
      cov (mulInvariantVectorField b) y (mulInvariantVectorField a y) =
        mulInvariantVectorField (nablaAlg a b) y)
    (a b : GroupLieAlgebra I G) :
    cov.hom cov φ x (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
      mulInvariantVectorField (nablaAlg a (φ₀ b) - φ₀ (nablaAlg a b)) x := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have hfun : (fun y ↦ φ y (mulInvariantVectorField b y)) = mulInvariantVectorField (φ₀ b) :=
    funext fun y ↦ hφL y b
  rw [cov.hom_apply cov hφ (mdifferentiableAt_mulInvariantVectorField b),
    hfun, hnabla a (φ₀ b) x, hnabla a b x, hφL x (nablaAlg a b),
    mulInvariantVectorField_sub_apply]

end FirstOrderLeftInvariant
end LeftInvariantBridge

/-! ### 7. Nontrivial Minkowski Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section MinkowskiWitnesses

private def projE3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The continuous Minkowski bilinear form `g(u, v) = u₀ v₀ + u₁ v₁ - u₂ v₂` on
`EuclideanSpace ℝ (Fin 3)` (signature `(2, 1)`). -/
def minkowskiBilin3CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (projE3 0).smulRight (projE3 0) + (projE3 1).smulRight (projE3 1) -
    (projE3 2).smulRight (projE3 2)
@[simp, grind =] theorem minkowskiBilin3CLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiBilin3CLM u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  simp only [minkowskiBilin3CLM, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, projE3, EuclideanSpace.proj]; rfl

/-- The algebraic Minkowski bilinear form `u₀ v₀ + u₁ v₁ - u₂ v₂` on `EuclideanSpace ℝ (Fin 3)`. -/
def minkowskiBilin3 : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
  minkowskiBilin3CLM.toBilinForm
@[simp, grind =] theorem minkowskiBilin3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiBilin3 u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 :=
  minkowskiBilin3CLM_apply u v
theorem minkowskiBilin3_isSymm : minkowskiBilin3.IsSymm :=
  ⟨fun u v ↦ by simp only [minkowskiBilin3_apply]; ring⟩

theorem minkowskiBilin3_nondegenerate : minkowskiBilin3.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 3), (∀ v, minkowskiBilin3 u v = 0) → u = 0 := by
    intro u hu; ext i; have hi := hu (b i)
    fin_cases i
    · simpa [b, minkowskiBilin3_apply] using hi
    · simpa [b, minkowskiBilin3_apply] using hi
    · have h2 : -(u 2) = 0 := by simpa [b, minkowskiBilin3_apply] using hi
      have : u 2 = 0 := by linarith
      simpa using this
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [minkowskiBilin3_isSymm.eq]; exact hv u⟩

/-- `metricTrace` of the Minkowski form against itself equals `dim ℝ³ = 3`. -/
theorem metricTrace_minkowskiBilin3_self :
    minkowskiBilin3.metricTrace minkowskiBilin3_nondegenerate minkowskiBilin3 = 3 := by
  rw [LinearMap.BilinForm.metricTrace_self]; norm_num [finrank_euclideanSpace]

/-- **Indefinite vs Euclidean trace separation**: the Minkowski trace of `innerₗ` on `ℝ³` is `1`,
whereas its Euclidean trace is `3`. -/
theorem metricTrace_minkowskiBilin3_inner_ne_euclidean :
    minkowskiBilin3.metricTrace minkowskiBilin3_nondegenerate
        (innerₗ (EuclideanSpace ℝ (Fin 3))) = 1 ∧
      LinearMap.BilinForm.metricTrace (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (fun u hu ↦ by
          by_contra h0; have := hu u
          simp only [innerₗ_apply_apply, inner_self_eq_zero] at this; exact h0 this))
        (innerₗ (EuclideanSpace ℝ (Fin 3))) = 3 ∧
      (1 : ℝ) ≠ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let ε : Fin 3 → ℝ := ![1, 1, -1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hb : ∀ i j, minkowskiBilin3 (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, ε, minkowskiBilin3_apply]
  refine ⟨?_, ?_, by norm_num⟩
  · rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b ε hε hb]
    simp [Fin.sum_univ_three, b, ε]
  · rw [LinearMap.BilinForm.metricTrace_self]; norm_num [finrank_euclideanSpace]

/-- Constant smooth Minkowski metric on `EuclideanSpace ℝ (Fin 3)` (signature `(2, 1)`). -/
def minkowskiMetric3 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowskiBilin3CLM, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F₂ := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowskiBilin3CLM) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ := minkowskiBilin3CLM u
      change ((trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := minkowskiBilin3_isSymm
  nondegenerate _ := minkowskiBilin3_nondegenerate

@[simp, grind =] theorem minkowskiMetric3_apply (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3 x u v = minkowskiBilin3CLM u v := by rfl

/-- **Non-degenerate vs degenerate plane witnesses** in Minkowski 3-space: `(e₀, e₁)` has
`planeDisc = 1 ≠ 0` (spacelike), `(e₀, e₂)` has `planeDisc = -1 ≠ 0` (Lorentzian), and the
linearly independent pair `(e₀, e₁ + e₂)` has `planeDisc = 0` (degenerate null plane). -/
theorem minkowskiMetric3_plane_witnesses (x : EuclideanSpace ℝ (Fin 3)) :
    let v (i : Fin 3) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
      EuclideanSpace.basisFun (Fin 3) ℝ i
    minkowskiMetric3.IsNonDegeneratePlane x (v 0) (v 1) ∧
      minkowskiMetric3.planeDisc x (v 0) (v 2) = -1 ∧
      minkowskiMetric3.IsNonDegeneratePlane x (v 0) (v 2) ∧
      ¬ minkowskiMetric3.IsNonDegeneratePlane x (v 0) (v 1 + v 2) ∧
      LinearIndependent ℝ ![v 0, v 1 + v 2] := by
  intro v; let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  have h01 : minkowskiMetric3.planeDisc x (v 0) (v 1) = 1 := by
    change minkowskiBilin3CLM (e 0) (e 0) * minkowskiBilin3CLM (e 1) (e 1) -
      minkowskiBilin3CLM (e 0) (e 1) ^ 2 = 1; simp [e]
  have h02 : minkowskiMetric3.planeDisc x (v 0) (v 2) = -1 := by
    change minkowskiBilin3CLM (e 0) (e 0) * minkowskiBilin3CLM (e 2) (e 2) -
      minkowskiBilin3CLM (e 0) (e 2) ^ 2 = -1; simp [e]
  have hnull : minkowskiMetric3.planeDisc x (v 0) (v 1 + v 2) = 0 := by
    change minkowskiBilin3CLM (e 0) (e 0) * minkowskiBilin3CLM (e 1 + e 2) (e 1 + e 2) -
      minkowskiBilin3CLM (e 0) (e 1 + e 2) ^ 2 = 0; simp [e]
  have hli : LinearIndependent ℝ ![v 0, v 1 + v 2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    change ∑ j : Fin 2, c j • ![e 0, e 1 + e 2] j = 0 at hc
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hc
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, EuclideanSpace.basisFun_apply] at h0 h1
    fin_cases i <;> simp at h0 h1 <;> assumption
  exact ⟨by rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, h01]; norm_num, h02,
    by rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, h02]; norm_num,
    by rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, hnull]; norm_num, hli⟩

/-- Positive witness for `IsScalarFlat` on Minkowski 3-space with the flat connection. -/
theorem isScalarFlat_minkowskiMetric3_flat :
    minkowskiMetric3.IsScalarFlat
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := fun x ↦
  minkowskiMetric3.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_leviCivitaConnection_model_space x)

private def scalarPertForm3 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (projE3 0).smulRight ((projE3 0).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
    (projE3 1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 1))
private lemma scalarPertForm3_apply (z u : EuclideanSpace ℝ (Fin 3)) :
    scalarPertForm3 z u = (z 0 * u 0) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      (z 0 * u 1) • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  simp only [scalarPertForm3, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    projE3, EuclideanSpace.proj, smul_add, smul_smul]; rfl

/-- Negative witness for `IsScalarFlat` on Minkowski 3-space: perturbing the flat connection by the
constant endomorphism-valued 1-form `A(z, u) = (z₀ u₀) e₀ + (z₀ u₁) e₁` gives scalar curvature
`1 ≠ 0` everywhere. -/
theorem not_isScalarFlat_minkowskiMetric3_pert :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)),
      ∃ (_ : ContMDiffCovariantDerivative cov ∞), ¬ minkowskiMetric3.IsScalarFlat cov := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  let A : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := fun _ ↦ scalarPertForm3
  let cov := cov0.addOneForm A
  have hA : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))
        (E := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) x (A x)) := by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (F₂ := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
      (c := fun _ ↦ scalarPertForm3) fun a x _ hx₂ ↦ ?_
    ext z u i
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := scalarPertForm3 z
    change (((trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) a).continuousLinearMapAt ℝ x L) u) i = _
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
    dsimp only; rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
      TangentBundle.continuousLinearMapAt_model_space]; rfl
  have hcov : ContMDiffCovariantDerivative cov ∞ :=
    ⟨{ contMDiff := fun {σ} hσ ↦
        ((ContMDiffCovariantDerivative.contMDiff (cov := cov0) (k := ∞)).contMDiff hσ).add_section
          (hA.contMDiffOn.clm_bundle_apply (hσ.of_le (by simp))) }⟩
  refine ⟨cov, hcov, fun hflat ↦ ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 3) := 0; let ε : Fin 3 → ℝ := ![1, 1, -1]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hb : ∀ i j, minkowskiMetric3 x0 (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    change minkowskiBilin3CLM (e i) (e j) = if i = j then ε i else 0
    fin_cases i <;> fin_cases j <;> simp [e, ε]
  have hR (i j k : Fin 3) : cov.curvatureTensor x0 (b i) (b j) (b k) =
      (scalarPertForm3 (scalarPertForm3 (e k) (e j)) (e i) -
        scalarPertForm3 (scalarPertForm3 (e k) (e i)) (e j) : EuclideanSpace ℝ (Fin 3)) := by
    let X (l : Fin 3) : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := fun _ ↦ e l
    have hX (l : Fin 3) : CMDiff ∞ (T% (X l)) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
    have hpar (l : Fin 3) (y) : cov0 (X l) y = 0 := leviCivitaConnection_const_model_space (e l) y
    have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i) (X j) x0 = 0 := by
      have ht := (cov0.torsion_eq_zero_iff.1 (torsion_leviCivitaConnection_eq_zero _))
        ((hX i).mdifferentiable (by simp) x0) ((hX j).mdifferentiable (by simp) x0)
      simpa [hpar] using ht.symm
    have hzero_mdiff (l : Fin 3) : MDiffAt (T% (fun y ↦ cov0 (X k) y (X l y))) x0 :=
      (cov0.contMDiff_apply (hX l) (hX k)).mdifferentiable (by simp) x0
    have hAX (l : Fin 3) : MDiffAt (T% (fun y ↦ A y (X k y) (X l y))) x0 :=
      ((hA.clm_bundle_apply (hX k)).clm_bundle_apply (hX l)).mdifferentiable (by simp) x0
    change cov.curvatureTensor x0 (X i x0) (X j x0) (X k x0) = _
    rw [cov.curvatureTensor_apply x0 (hX i) (hX j) (hX k),
      CovariantDerivative.curvatureOperator_addOneForm cov0 A (hzero_mdiff i) (hzero_mdiff j)
        (hAX i) (hAX j), ← cov0.curvatureTensor_apply x0 (hX i) (hX j) (hX k),
      curvatureTensor_leviCivitaConnection_model_space x0]
    have hconst (l : Fin 3) : cov0 (fun y ↦ A y (X k y) (X l y)) x0 = 0 :=
      leviCivitaConnection_const_model_space (scalarPertForm3 (e k) (e l)) x0
    simp only [hpar, hbr, hconst, A, X, map_zero, sub_zero]
    change 0 + (0 - 0) + (scalarPertForm3 0 (e i) - scalarPertForm3 0 (e j)) +
      (scalarPertForm3 (scalarPertForm3 (e k) (e j)) (e i) -
        scalarPertForm3 (scalarPertForm3 (e k) (e i)) (e j)) = _; simp
  have hterm (i j : Fin 3) : minkowskiMetric3 x0 (cov.curvatureTensor x0 (b i) (b j) (b j)) (b i) =
      minkowskiBilin3CLM (scalarPertForm3 (scalarPertForm3 (e j) (e j)) (e i) -
        scalarPertForm3 (scalarPertForm3 (e j) (e i)) (e j)) (e i) := by rw [hR i j j]; rfl
  have hsc : minkowskiMetric3.scalarCurvature cov x0 = 1 := by
    rw [minkowskiMetric3.scalarCurvature_eq_sum_pseudoOrthonormal cov x0 b ε hε hb]
    simp only [Fin.sum_univ_three,
      ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal minkowskiMetric3 cov x0
        b ε hε hb, hterm, scalarPertForm3_apply, e, ε]
    simp [minkowskiBilin3CLM_apply]
  have hzero := hflat x0; linarith

/-- Positive and negative witnesses for `IsKillingField` on Minkowski 3-space: a constant vector
field is Killing, while the radial dilation field `x ↦ x` is not Killing. -/
theorem minkowskiMetric3_killing_witnesses :
    let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    let V0 : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 0
    let Vid : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ y
    minkowskiMetric3.IsKillingField cov0 V0 ∧ ¬ minkowskiMetric3.IsKillingField cov0 Vid := by
  intro cov0 V0 Vid; constructor
  · rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]; intro x u v
    have hconst : cov0 V0 x = 0 := leviCivitaConnection_const_model_space _ x
    rw [hconst, zero_apply, zero_apply, map_zero, zero_apply, map_zero, add_zero]
  · intro hK
    let x0 : EuclideanSpace ℝ (Fin 3) := 0; let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 := e0
    have h0 := (ContMDiffNondegenerateMetric.isKillingField_iff_apply _ _ _).1 hK x0 v0 v0
    have hid : cov0 Vid x0 v0 = v0 := by
      have heq := leviCivitaConnection_eq_fderiv_model_space (x := x0) (V := Vid)
        differentiableAt_id e0
      exact heq.trans (by simp : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x0 e0 = e0)
    rw [hid] at h0; change minkowskiBilin3CLM e0 e0 + minkowskiBilin3CLM e0 e0 = 0 at h0
    simp [e0] at h0

/-- Positive and negative witnesses for `IsParallelBilin` on Minkowski 3-space: `minkowskiMetric3`
is parallel for the flat connection, whereas `x ↦ x₀ • minkowskiMetric3 x` is not. -/
theorem minkowskiMetric3_parallelBilin_witnesses :
    let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    IsParallelBilin cov0 minkowskiMetric3 ∧
      ¬ IsParallelBilin cov0 (fun x ↦ x 0 • minkowskiMetric3 x) := by
  intro cov0; constructor
  · have hcompat : minkowskiMetric3.IsMetricCompatible cov0 := by
      rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ v
      have hfY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
      have hfZ : DifferentiableAt ℝ Z x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
      have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
        (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
      have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
      have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
      have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) := rfl
      rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      change minkowskiBilin3CLM (Y x) (fderiv ℝ Z x v) +
          minkowskiBilin3CLM (fderiv ℝ Y x v) (Z x) =
        minkowskiBilin3CLM (cov0 Y x v) (Z x) + minkowskiBilin3CLM (Y x) (cov0 Z x v)
      change cov0 Y x v = fderiv ℝ Y x v at hY'; change cov0 Z x v = fderiv ℝ Z x v at hZ'
      rw [hY', hZ', add_comm]
    exact hcompat.isParallelBilin
  · intro hpar
    let x0 : EuclideanSpace ℝ (Fin 3) := 0; let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let s0 : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun _ ↦ e0
    have h0 := hpar x0 e0 e0 e0
    have hBdiff : ∀ ⦃σ τ : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y⦄, MDiffAt (T% σ) x0 → MDiffAt (T% τ) x0 →
        MDiffAt (fun y ↦ (y 0 • minkowskiMetric3 y) (σ y) (τ y)) x0 := fun σ τ hσ hτ ↦ by
      have hf : (fun y ↦ (y 0 • minkowskiMetric3 y) (σ y) (τ y)) =
          fun y ↦ y 0 * minkowskiMetric3 y (σ y) (τ y) := funext fun y ↦ by simp
      rw [hf]
      have hp : MDiffAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ projE3 0 y) x0 :=
        ((projE3 0).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
      exact hp.mul (minkowskiMetric3.mdifferentiableAt_apply (by simp) hσ hτ)
    have hs0 : MDiffAt (T% s0) x0 :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    have hval := cov0.derivBilinearTensor_apply hBdiff hs0 hs0 e0; rw [h0] at hval
    have hconst : (fun y ↦ (y 0 • minkowskiMetric3 y) (s0 y) (s0 y)) = fun y ↦ projE3 0 y :=
      funext fun y ↦ by change y 0 * minkowskiBilin3CLM e0 e0 = projE3 0 y; simp [e0, projE3]
    rw [hconst, leviCivitaConnection_const_model_space e0 x0] at hval
    have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ projE3 0 y) x0 e0 = 1 := by
      rw [mvfderiv_eq_fderiv, (projE3 0).fderiv]; change projE3 0 e0 = 1; simp [projE3, e0]
    rw [hmv] at hval; simp [x0] at hval

end MinkowskiWitnesses
end TauCeti.Manifold
