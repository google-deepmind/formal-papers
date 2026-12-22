module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Closed
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Nonautonomous Evolution Families, Graph Spaces, and Kato Stability

Functional-analytic framework for constant-domain nonautonomous linear evolution equations
`u'(t) = A(t) u(t) + f(t)` on a real Hilbert space `H` over `[0, T]`, built on `LinearPMap` and
`TauCeti.Semigroups.StronglyContinuousSemigroup`: graph Hilbert spaces `GraphSpace A` and
Closed Graph Theorem operators `operatorOnGraphL`; Kato stability `IsKatoStableFamily` and the
variable-norm stability criterion; strong `L¹`-Lipschitz generator variation
`HasLipschitzGeneratorDeriv`; Kato evolution families `IsKatoEvolutionFamily`, classical solutions
`IsNonautClassicalSolutionOn`, and Duhamel's formula `duhamelEvolution`, with autonomous existence,
uniqueness, mild/classical Duhamel regularity, and growth-exponent sharpness.

## Main declarations

* `LinearEvolution.GraphSpace`, `LinearEvolution.graphInclL`, `LinearEvolution.graphMapL`,
  `LinearEvolution.operatorOnGraphL`: graph Hilbert space and Closed Graph Theorem operators.
* `LinearEvolution.IsKatoStableFamily`, `LinearEvolution.isKatoStableFamily_of_variable_norm`:
  multi-time product stability and Kato's variable-norm stability criterion.
* `LinearEvolution.HasLipschitzGeneratorDeriv`,
  `LinearEvolution.HasLipschitzGeneratorDeriv.exists_opNorm_sub_le`: `W^{1,∞}`-type generator
  variation and Lipschitz operator-norm bound.
* `LinearEvolution.evolutionSimplex`, `LinearEvolution.IsKatoEvolutionFamily`,
  `LinearEvolution.IsNonautClassicalSolutionOn`, `LinearEvolution.duhamelEvolution`: evolution
  families, classical solutions, and variation of constants.
* `LinearEvolution.isKatoEvolutionFamily_const`,
  `LinearEvolution.IsNonautClassicalSolutionOn.eqOn_duhamelEvolution`,
  `LinearEvolution.IsKatoEvolutionFamily.unique`,
  `LinearEvolution.continuousOn_duhamelEvolution`, `LinearEvolution.norm_duhamelEvolution_le`,
  `LinearEvolution.isNonautClassicalSolutionOn_duhamelEvolution`,
  `LinearEvolution.not_exists_isKatoEvolutionFamily_of_lt_growth`: autonomous base case,
  uniqueness, Duhamel regularity, and growth-exponent sharpness.
-/

@[expose] public section
noncomputable section
open TauCeti.Semigroups MeasureTheory Filter Set TopologicalSpace
open scoped Topology InnerProductSpace
namespace LinearEvolution
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### 1. Graph Hilbert Space and Closed Graph Theorem -/
/-- The domain of a linear partial map `A : H →ₗ.[ℝ] H`, equipped with the Hilbert graph norm
`‖u‖_A = √(‖u‖² + ‖A u‖²)` and graph inner product `⟪u, v⟫_H + ⟪A u, A v⟫_H`. -/
@[ext]
structure GraphSpace (A : H →ₗ.[ℝ] H) : Type u where
  /-- The underlying domain element of `A`. -/
  val : A.domain

namespace GraphSpace
variable {A : H →ₗ.[ℝ] H}
/-- Canonical map embedding `GraphSpace A` into `WithLp 2 (H × H)` via `u ↦ (u, A u)`. -/
def toGraphLp (A : H →ₗ.[ℝ] H) (u : GraphSpace A) : WithLp 2 (H × H) :=
  WithLp.toLp 2 ((u.val : H), A u.val)

/-- The graph embedding `toGraphLp A` is injective. -/
theorem toGraphLp_injective (A : H →ₗ.[ℝ] H) : Function.Injective (toGraphLp A) := fun _ _ h ↦
  GraphSpace.ext <| Subtype.ext <| by
    simpa [toGraphLp] using congrArg (fun p : WithLp 2 (H × H) ↦ p.fst) h

instance instZero : Zero (GraphSpace A) := ⟨⟨0⟩⟩

instance instAdd : Add (GraphSpace A) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance instNeg : Neg (GraphSpace A) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance instSub : Sub (GraphSpace A) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance instSMulNat : SMul ℕ (GraphSpace A) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance instSMulInt : SMul ℤ (GraphSpace A) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance instSMulReal : SMul ℝ (GraphSpace A) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp] theorem val_zero : (0 : GraphSpace A).val = 0 := rfl

@[simp] theorem val_add (u v : GraphSpace A) : (u + v).val = u.val + v.val := rfl

@[simp] theorem val_neg (u : GraphSpace A) : (-u).val = -u.val := rfl

@[simp] theorem val_sub (u v : GraphSpace A) : (u - v).val = u.val - v.val := rfl

@[simp] theorem val_smul (c : ℝ) (u : GraphSpace A) : (c • u).val = c • u.val := rfl

instance instAddCommGroup : AddCommGroup (GraphSpace A) where
  add_assoc a b c := GraphSpace.ext (add_assoc a.val b.val c.val)
  zero_add a := GraphSpace.ext (zero_add a.val)
  add_zero a := GraphSpace.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := GraphSpace.ext (zero_smul ℕ a.val)
  nsmul_succ n a := GraphSpace.ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := GraphSpace.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := GraphSpace.ext (by
    change ((n.succ : ℤ) • a.val : A.domain) = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n a := GraphSpace.ext (by
    change (Int.negSucc n • a.val : A.domain) = -((↑(n + 1) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := GraphSpace.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := GraphSpace.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := GraphSpace.ext (add_comm a.val b.val)

instance instModule : Module ℝ (GraphSpace A) where
  one_smul a := GraphSpace.ext (one_smul ℝ a.val)
  mul_smul r s a := GraphSpace.ext (mul_smul r s a.val)
  smul_zero r := GraphSpace.ext (smul_zero r)
  smul_add r a b := GraphSpace.ext (smul_add r a.val b.val)
  add_smul r s a := GraphSpace.ext (add_smul r s a.val)
  zero_smul a := GraphSpace.ext (zero_smul ℝ a.val)

/-- Linear map embedding `GraphSpace A` into `WithLp 2 (H × H)`. -/
def toGraphLpLinear (A : H →ₗ.[ℝ] H) : GraphSpace A →ₗ[ℝ] WithLp 2 (H × H) where
  toFun := toGraphLp A
  map_add' u v := (WithLp.equiv 2 (H × H)).injective (Prod.ext rfl (A.map_add u.val v.val))
  map_smul' c u := (WithLp.equiv 2 (H × H)).injective (Prod.ext rfl (A.map_smul c u.val))

instance instNormedAddCommGroup : NormedAddCommGroup (GraphSpace A) :=
  NormedAddCommGroup.induced (GraphSpace A) (WithLp 2 (H × H)) (toGraphLpLinear A)
    (toGraphLp_injective A)

instance instInner : Inner ℝ (GraphSpace A) :=
  ⟨fun u v ↦ ⟪(u.val : H), (v.val : H)⟫_ℝ + ⟪A u.val, A v.val⟫_ℝ⟩

/-- The graph norm satisfies `‖u‖² = ‖(u.val : H)‖² + ‖A u.val‖²`. -/
theorem norm_sq_eq (u : GraphSpace A) : ‖u‖ ^ 2 = ‖(u.val : H)‖ ^ 2 + ‖A u.val‖ ^ 2 := by
  change ‖toGraphLp A u‖ ^ 2 = _
  simp [toGraphLp, WithLp.prod_norm_sq_eq_of_L2]

/-- The graph inner product is `⟪(u.val : H), (v.val : H)⟫_ℝ + ⟪A u.val, A v.val⟫_ℝ`. -/
@[simp]
theorem inner_eq (u v : GraphSpace A) :
    ⟪u, v⟫_ℝ = ⟪(u.val : H), (v.val : H)⟫_ℝ + ⟪A u.val, A v.val⟫_ℝ :=
  rfl

instance instNormedSpace : NormedSpace ℝ (GraphSpace A) where
  norm_smul_le c u := by
    change ‖toGraphLpLinear A (c • u)‖ ≤ ‖c‖ * ‖toGraphLpLinear A u‖
    rw [map_smul, norm_smul]

instance instInnerProductSpace : InnerProductSpace ℝ (GraphSpace A) where
  norm_sq_eq_re_inner u := by rw [norm_sq_eq, inner_eq]; simp
  conj_inner_symm u v := by simp [inner_eq, real_inner_comm]
  add_left u v w := by
    simp only [inner_eq, val_add, Submodule.coe_add, A.map_add, inner_add_left]; ring
  smul_left u v c := by
    simp only [inner_eq, val_smul, Submodule.coe_smul, A.map_smul, inner_smul_left]; ring

/-- The map `toGraphLp A : GraphSpace A → WithLp 2 (H × H)` is an isometry. -/
theorem isometry_toGraphLp (A : H →ₗ.[ℝ] H) : Isometry (toGraphLp A) :=
  AddMonoidHomClass.isometry_of_norm (toGraphLpLinear A) fun _ ↦ rfl

/-- When `A` is closed and `H` is complete, `GraphSpace A` is a complete Hilbert space. -/
theorem completeSpace_of_isClosed [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : A.IsClosed) :
    CompleteSpace (GraphSpace A) := by
  have hrange : Set.range (toGraphLp A) = (WithLp.equiv 2 (H × H)) ⁻¹' (A.graph : Set (H × H)) := by
    ext p
    refine ⟨by rintro ⟨u, rfl⟩; exact A.mem_graph u.val, fun hp ↦ ?_⟩
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
    exact ⟨⟨z⟩, (WithLp.equiv 2 (H × H)).injective (Prod.ext hz1 hz2)⟩
  have hclosed : IsClosed (Set.range (toGraphLp A)) := by
    rw [hrange]
    exact hA.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous
  exact (completeSpace_iff_isComplete_range (isometry_toGraphLp A).isUniformInducing).mpr
    hclosed.isComplete
end GraphSpace

/-- Canonical bounded inclusion `GraphSpace A →L[ℝ] H`, sending `u` to `(u.val : H)`. -/
def graphInclL (A : H →ₗ.[ℝ] H) : GraphSpace A →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun u ↦ by
      rw [one_mul]; change ‖(u.val : H)‖ ≤ ‖u‖
      have hsq : ‖(u.val : H)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [GraphSpace.norm_sq_eq]; linarith [sq_nonneg ‖A u.val‖]
      nlinarith [norm_nonneg (u.val : H), norm_nonneg u]

/-- Evaluation of `graphInclL A` recovers the underlying vector in `H`. -/
@[simp]
theorem graphInclL_apply (A : H →ₗ.[ℝ] H) (u : GraphSpace A) : graphInclL A u = (u.val : H) := rfl

/-- The inclusion `graphInclL A` is contractive: `‖graphInclL A u‖ ≤ ‖u‖`. -/
theorem norm_graphInclL_le (A : H →ₗ.[ℝ] H) (u : GraphSpace A) : ‖graphInclL A u‖ ≤ ‖u‖ := by
  rw [graphInclL_apply]
  have hsq : ‖(u.val : H)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [GraphSpace.norm_sq_eq]; linarith [sq_nonneg ‖A u.val‖]
  nlinarith [norm_nonneg (u.val : H), norm_nonneg u]

/-- The inclusion `graphInclL A` is injective. -/
theorem graphInclL_injective (A : H →ₗ.[ℝ] H) : Function.Injective (graphInclL A) :=
  fun _ _ h ↦ GraphSpace.ext (Subtype.ext h)

/-- Canonical bounded operator `GraphSpace A →L[ℝ] H`, sending `u` to `A u.val`. -/
def graphMapL (A : H →ₗ.[ℝ] H) : GraphSpace A →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ A u.val
      map_add' := fun u v ↦ A.map_add u.val v.val
      map_smul' := fun c u ↦ A.map_smul c u.val } 1
    fun u ↦ by
      rw [one_mul]; change ‖A u.val‖ ≤ ‖u‖
      have hsq : ‖A u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [GraphSpace.norm_sq_eq]; linarith [sq_nonneg ‖(u.val : H)‖]
      nlinarith [norm_nonneg (A u.val), norm_nonneg u]

/-- Evaluation of `graphMapL A` equals `A u.val`. -/
@[simp]
theorem graphMapL_apply (A : H →ₗ.[ℝ] H) (u : GraphSpace A) : graphMapL A u = A u.val := rfl

/-- The action `graphMapL A` is contractive: `‖graphMapL A u‖ ≤ ‖u‖`. -/
theorem norm_graphMapL_le (A : H →ₗ.[ℝ] H) (u : GraphSpace A) : ‖graphMapL A u‖ ≤ ‖u‖ := by
  rw [graphMapL_apply]
  have hsq : ‖A u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [GraphSpace.norm_sq_eq]; linarith [sq_nonneg ‖(u.val : H)‖]
  nlinarith [norm_nonneg (A u.val), norm_nonneg u]

/-- If `A₀` and `A` are closed operators on a Hilbert space `H` with `A.domain = A₀.domain`,
then `A` defines a bounded linear operator `GraphSpace A₀ →L[ℝ] H` by the Closed Graph Theorem. -/
def operatorOnGraphL [CompleteSpace H] {A₀ A : H →ₗ.[ℝ] H}
    (hA₀ : A₀.IsClosed) (hA : A.IsClosed) (hdom : A.domain = A₀.domain) :
    GraphSpace A₀ →L[ℝ] H :=
  let _inst : CompleteSpace (GraphSpace A₀) := GraphSpace.completeSpace_of_isClosed hA₀
  let L : GraphSpace A₀ →ₗ[ℝ] H :=
    { toFun := fun z ↦ A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩
      map_add' := fun u v ↦ by
        have h : (⟨((u + v).val : H), hdom.symm ▸ (u + v).val.property⟩ : A.domain) =
            ⟨(u.val : H), hdom.symm ▸ u.val.property⟩ + ⟨(v.val : H), hdom.symm ▸ v.val.property⟩ :=
          Subtype.ext rfl
        rw [h, A.map_add]
      map_smul' := fun c u ↦ by
        have h : (⟨((c • u).val : H), hdom.symm ▸ (c • u).val.property⟩ : A.domain) =
            c • ⟨(u.val : H), hdom.symm ▸ u.val.property⟩ := Subtype.ext rfl
        rw [h, A.map_smul, RingHom.id_apply] }
  have hclosed : IsClosed (L.graph : Set (GraphSpace A₀ × H)) := by
    have hpre : (L.graph : Set (GraphSpace A₀ × H)) =
        (fun p : GraphSpace A₀ × H ↦ (graphInclL A₀ p.1, p.2)) ⁻¹' (A.graph : Set (H × H)) := by
      ext ⟨z, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      refine ⟨fun hy ↦ ⟨⟨(z.val : H), hdom.symm ▸ z.val.property⟩, rfl, hy.symm⟩, ?_⟩
      rintro ⟨w, hw1, hw2⟩
      have hw : w = ⟨(z.val : H), hdom.symm ▸ z.val.property⟩ := Subtype.ext hw1
      exact (hw ▸ hw2).symm
    rw [hpre]
    exact hA.preimage ((graphInclL A₀).continuous.prodMap continuous_id)
  ContinuousLinearMap.ofIsClosedGraph hclosed

/-- Pointwise evaluation of `operatorOnGraphL hA₀ hA hdom`. -/
@[simp]
theorem operatorOnGraphL_apply [CompleteSpace H] {A₀ A : H →ₗ.[ℝ] H}
    (hA₀ : A₀.IsClosed) (hA : A.IsClosed) (hdom : A.domain = A₀.domain) (z : GraphSpace A₀) :
    operatorOnGraphL hA₀ hA hdom z = A ⟨graphInclL A₀ z, hdom.symm ▸ z.val.property⟩ := rfl

/-- `operatorOnGraphL` on `A₀` itself agrees with `graphMapL A₀`. -/
@[simp]
theorem operatorOnGraphL_self [CompleteSpace H] {A₀ : H →ₗ.[ℝ] H} (hA₀ : A₀.IsClosed) :
    operatorOnGraphL hA₀ hA₀ rfl = graphMapL A₀ := by ext z; rfl

/-! ### 2. Kato Stability and Variable-Norm Stability Criterion -/

/-- A family `S` of `C₀`-semigroups indexed by `t ∈ [0, T]` is **Kato stable** with stability
constants `(C, m)` if `1 ≤ C` and every ordered product of semigroup operators along a
nondecreasing chain `t₁ ≤ t₂ ≤ ⋯ ≤ tₖ` in `[0, T]` with nonnegative durations `r₁, …, rₖ ≥ 0`
satisfies `‖S(tₖ)(rₖ) ⋯ S(t₁)(r₁) x‖ ≤ C exp(m (r₁ + ⋯ + rₖ)) ‖x‖`. -/
def IsKatoStableFamily (T : ℝ) (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H)
    (C m : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (steps : List (Subtype (· ∈ Icc (0 : ℝ) T) × ℝ)),
    (steps.map (fun p ↦ (p.1 : ℝ))).IsChain (· ≤ ·) → (∀ p ∈ steps, 0 ≤ p.2) → ∀ x : H,
      ‖steps.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x‖ ≤
        C * Real.exp (m * (steps.map Prod.snd).sum) * ‖x‖

/-- Unfolding equality for `IsKatoStableFamily`. -/
theorem isKatoStableFamily_def (T : ℝ) (S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H)
    (C m : ℝ) :
    IsKatoStableFamily T S C m =
      (1 ≤ C ∧ ∀ (steps : List (Subtype (· ∈ Icc (0 : ℝ) T) × ℝ)),
        (steps.map (fun p ↦ (p.1 : ℝ))).IsChain (· ≤ ·) → (∀ p ∈ steps, 0 ≤ p.2) → ∀ x : H,
          ‖steps.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x‖ ≤
            C * Real.exp (m * (steps.map Prod.snd).sum) * ‖x‖) := rfl

/-- Characterization of `IsKatoStableFamily`. -/
@[simp]
theorem isKatoStableFamily_iff {T : ℝ} {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    {C m : ℝ} :
    IsKatoStableFamily T S C m ↔
      1 ≤ C ∧ ∀ (steps : List (Subtype (· ∈ Icc (0 : ℝ) T) × ℝ)),
        (steps.map (fun p ↦ (p.1 : ℝ))).IsChain (· ≤ ·) → (∀ p ∈ steps, 0 ≤ p.2) → ∀ x : H,
          ‖steps.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x‖ ≤
            C * Real.exp (m * (steps.map Prod.snd).sum) * ‖x‖ := Iff.rfl

private lemma foldl_variable_norm_bound {T L m : ℝ}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H} {pNorm : ℝ → H → ℝ}
    (hp_lip : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → ∀ x : H,
      pNorm t x ≤ Real.exp (L * (t - s)) * pNorm s x)
    (hp_semi : ∀ t (ht : t ∈ Icc (0 : ℝ) T) (r : ℝ), 0 ≤ r → ∀ x : H,
      pNorm t ((S t ht).realOperator r x) ≤ Real.exp (m * r) * pNorm t x) :
    ∀ (steps : List (Subtype (· ∈ Icc (0 : ℝ) T) × ℝ)) (s₀ : ℝ), s₀ ∈ Icc (0 : ℝ) T → ∀ x : H,
      (steps.map (fun p ↦ (p.1 : ℝ))).IsChain (· ≤ ·) →
      (∀ p ∈ steps.head?, s₀ ≤ (p.1 : ℝ)) → (∀ p ∈ steps, 0 ≤ p.2) →
      pNorm (steps.getLast?.elim s₀ (fun p ↦ (p.1 : ℝ)))
        (steps.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x) ≤
        Real.exp (L * (steps.getLast?.elim s₀ (fun p ↦ (p.1 : ℝ)) - s₀)) *
          Real.exp (m * (steps.map Prod.snd).sum) * pNorm s₀ x := by
  intro steps
  induction steps with
  | nil => intro s₀ _ x _ _ _; simp
  | cons hd tl ih =>
    intro s₀ hs₀ x hchain hhead hnonneg
    have hhd_ge : s₀ ≤ (hd.1 : ℝ) := hhead hd (by simp)
    have htl_chain : (tl.map (fun p ↦ (p.1 : ℝ))).IsChain (· ≤ ·) := by
      simp only [List.map_cons] at hchain; exact hchain.tail
    have htl_head : ∀ p ∈ tl.head?, (hd.1 : ℝ) ≤ (p.1 : ℝ) := by
      intro p hp
      simp only [List.map_cons] at hchain
      cases tl with
      | nil => simp at hp
      | cons q qs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp; exact (List.isChain_cons_cons.mp hchain).1
    have hcombined : pNorm (hd.1 : ℝ) ((S hd.1.val hd.1.property).realOperator hd.2 x) ≤
        Real.exp (L * ((hd.1 : ℝ) - s₀)) * Real.exp (m * hd.2) * pNorm s₀ x := by
      calc pNorm (hd.1 : ℝ) ((S hd.1.val hd.1.property).realOperator hd.2 x)
          ≤ Real.exp (m * hd.2) * pNorm (hd.1 : ℝ) x :=
            hp_semi hd.1.val hd.1.property hd.2 (hnonneg hd List.mem_cons_self) x
        _ ≤ Real.exp (m * hd.2) * (Real.exp (L * ((hd.1 : ℝ) - s₀)) * pNorm s₀ x) :=
            mul_le_mul_of_nonneg_left (hp_lip s₀ hs₀ hd.1.val hd.1.property hhd_ge x)
              (Real.exp_nonneg _)
        _ = Real.exp (L * ((hd.1 : ℝ) - s₀)) * Real.exp (m * hd.2) * pNorm s₀ x := by ring
    have hih := ih (hd.1 : ℝ) hd.1.property ((S hd.1.val hd.1.property).realOperator hd.2 x)
      htl_chain htl_head (fun p hp ↦ hnonneg p (List.mem_cons_of_mem hd hp))
    have hlast : (hd :: tl).getLast?.elim s₀ (fun p ↦ (p.1 : ℝ)) =
        tl.getLast?.elim (hd.1 : ℝ) (fun p ↦ (p.1 : ℝ)) := by
      cases tl with
      | nil => simp
      | cons q qs =>
        simp [List.getLast?_eq_some_getLast (List.cons_ne_nil q qs)]
    rw [hlast, List.foldl_cons, List.map_cons, List.sum_cons]
    set tEnd := tl.getLast?.elim (hd.1 : ℝ) (fun p ↦ (p.1 : ℝ))
    have hexp_nn : 0 ≤ Real.exp (L * (tEnd - (hd.1 : ℝ))) * Real.exp (m * (tl.map Prod.snd).sum) :=
      by positivity
    calc pNorm tEnd (tl.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u)
            ((S hd.1.val hd.1.property).realOperator hd.2 x))
        ≤ Real.exp (L * (tEnd - (hd.1 : ℝ))) * Real.exp (m * (tl.map Prod.snd).sum) *
            pNorm (hd.1 : ℝ) ((S hd.1.val hd.1.property).realOperator hd.2 x) := hih
      _ ≤ Real.exp (L * (tEnd - (hd.1 : ℝ))) * Real.exp (m * (tl.map Prod.snd).sum) *
            (Real.exp (L * ((hd.1 : ℝ) - s₀)) * Real.exp (m * hd.2) * pNorm s₀ x) :=
          mul_le_mul_of_nonneg_left hcombined hexp_nn
      _ = (Real.exp (L * (tEnd - (hd.1 : ℝ))) * Real.exp (L * ((hd.1 : ℝ) - s₀))) *
            (Real.exp (m * hd.2) * Real.exp (m * (tl.map Prod.snd).sum)) * pNorm s₀ x := by ring
      _ = Real.exp (L * (tEnd - s₀)) * Real.exp (m * (hd.2 + (tl.map Prod.snd).sum)) *
            pNorm s₀ x := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h1 : L * (tEnd - (hd.1 : ℝ)) + L * ((hd.1 : ℝ) - s₀) = L * (tEnd - s₀) := by ring
          have h2 : m * hd.2 + m * (tl.map Prod.snd).sum = m * (hd.2 + (tl.map Prod.snd).sum) := by
            ring
          rw [h1, h2]

/-- **Kato's variable-norm stability criterion** (Kato 1970, Prop. 3.4; Pazy, Thm. 5.2.3):
if a family of uniformly equivalent seminorms `pNorm t` varies with exponential rate `L ≥ 0` in `t`
and each `S t` satisfies `pNorm t (S t (r) x) ≤ exp (m r) pNorm t x`, then `S` is Kato stable
with constants `((c₂ / c₁) * exp (L * T), m)`. -/
theorem isKatoStableFamily_of_variable_norm {T c₁ c₂ L m : ℝ}
    (hT : 0 ≤ T) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hL : 0 ≤ L)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (pNorm : ℝ → H → ℝ)
    (hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : H, c₁ * ‖x‖ ≤ pNorm t x ∧ pNorm t x ≤ c₂ * ‖x‖)
    (hlip : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → ∀ x : H,
      pNorm t x ≤ Real.exp (L * (t - s)) * pNorm s x)
    (hsemi : ∀ t (ht : t ∈ Icc (0 : ℝ) T) (r : ℝ), 0 ≤ r → ∀ x : H,
      pNorm t ((S t ht).realOperator r x) ≤ Real.exp (m * r) * pNorm t x) :
    IsKatoStableFamily T S ((c₂ / c₁) * Real.exp (L * T)) m := by
  have hc_div : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc
  have hexp_ge : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL hT)
  refine ⟨by nlinarith, fun steps hchain hnonneg x ↦ ?_⟩
  have hp_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : H, 0 ≤ pNorm t y := fun t ht y ↦
    (mul_nonneg hc₁.le (norm_nonneg y)).trans (hequiv t ht y).1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hfold := foldl_variable_norm_bound hlip hsemi steps 0 h0 x hchain
      (fun p _ ↦ p.1.property.1) hnonneg
  set tLast : ℝ := steps.getLast?.elim 0 (fun p ↦ (p.1 : ℝ))
  have htLast_mem : tLast ∈ Icc (0 : ℝ) T := by
    cases h : steps.getLast? with
    | none => simpa [tLast, h] using h0
    | some p => simp [tLast, h]
  set y : H := steps.foldl (fun u p ↦ (S p.1.val p.1.property).realOperator p.2 u) x
  have hexp_le : Real.exp (L * (tLast - 0)) ≤ Real.exp (L * T) := by
    rw [sub_zero]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htLast_mem.2 hL)
  have hbound : c₁ * ‖y‖ ≤
      Real.exp (L * T) * Real.exp (m * (steps.map Prod.snd).sum) * (c₂ * ‖x‖) := by
    calc c₁ * ‖y‖ ≤ pNorm tLast y := (hequiv tLast htLast_mem y).1
      _ ≤ Real.exp (L * (tLast - 0)) * Real.exp (m * (steps.map Prod.snd).sum) * pNorm 0 x := hfold
      _ ≤ Real.exp (L * T) * Real.exp (m * (steps.map Prod.snd).sum) * (c₂ * ‖x‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _))
            (hequiv 0 h0 x).2 (hp_nn 0 h0 x) (by positivity)
  calc ‖y‖ = c₁⁻¹ * (c₁ * ‖y‖) := by field_simp
    _ ≤ c₁⁻¹ * (Real.exp (L * T) * Real.exp (m * (steps.map Prod.snd).sum) * (c₂ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc₁.le)
    _ = c₂ / c₁ * Real.exp (L * T) * Real.exp (m * (steps.map Prod.snd).sum) * ‖x‖ := by ring

/-! ### 3. Strong `L¹`-Lipschitz Generator Variation -/

/-- A constant-domain family `A : ℝ → H →ₗ.[ℝ] H` of closed operators on `[0, T]` has
**Lipschitz generator derivative** (`A ∈ W^{1,∞}([0, T], 𝓛(Z, H))` strongly) if there exist a
uniformly bounded family `B : ℝ → GraphSpace (A 0) →L[ℝ] H` and `L ≥ 0` such that `B(·) z` is
Bochner integrable on `[0, T]` and `A(t) z - A(s) z = ∫ r in Ioc s t, B r z` for `0 ≤ s ≤ t ≤ T`. -/
def HasLipschitzGeneratorDeriv [CompleteSpace H] (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain) : Prop :=
  ∃ (B : ℝ → GraphSpace (A 0) →L[ℝ] H) (L : ℝ),
    0 ≤ L ∧ (∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L) ∧
    (∀ z : GraphSpace (A 0), IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume) ∧
    ∀ (z : GraphSpace (A 0)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), s ≤ t →
      operatorOnGraphL hA₀ (hA t ht) (hdom t ht) z -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs) z = ∫ r in Ioc s t, B r z

/-- Unfolding equality for `HasLipschitzGeneratorDeriv`. -/
theorem hasLipschitzGeneratorDeriv_def [CompleteSpace H] (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain) :
    HasLipschitzGeneratorDeriv T A hA₀ hA hdom =
      ∃ (B : ℝ → GraphSpace (A 0) →L[ℝ] H) (L : ℝ),
        0 ≤ L ∧ (∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L) ∧
        (∀ z : GraphSpace (A 0), IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume) ∧
        ∀ (z : GraphSpace (A 0)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
          (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), s ≤ t →
          operatorOnGraphL hA₀ (hA t ht) (hdom t ht) z -
            operatorOnGraphL hA₀ (hA s hs) (hdom s hs) z = ∫ r in Ioc s t, B r z := rfl

/-- Constant closed generator families satisfy `HasLipschitzGeneratorDeriv` with `B = 0`, `L = 0`.
-/
theorem hasLipschitzGeneratorDeriv_const [CompleteSpace H] (T : ℝ) {A₀ : H →ₗ.[ℝ] H}
    (hA₀ : A₀.IsClosed) :
    HasLipschitzGeneratorDeriv T (fun _ ↦ A₀) hA₀ (fun _ _ ↦ hA₀) (fun _ _ ↦ rfl) :=
  ⟨fun _ ↦ 0, 0, le_rfl, fun _ _ ↦ by simp, fun _ ↦ integrableOn_zero, fun _ _ _ _ _ _ ↦ by simp⟩

/-- From `HasLipschitzGeneratorDeriv`, the operators `t ↦ operatorOnGraphL ... t` are Lipschitz
continuous in operator norm `GraphSpace (A 0) →L[ℝ] H`. -/
theorem HasLipschitzGeneratorDeriv.exists_opNorm_sub_le [CompleteSpace H] {T : ℝ}
    {A : ℝ → H →ₗ.[ℝ] H} {hA₀ : (A 0).IsClosed}
    {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom) :
    ∃ L ≥ 0, ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA t ht) (hdom t ht) -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs)‖ ≤ L * |t - s| := by
  obtain ⟨B, L, hL, hBnorm, _, hftc⟩ := hderiv
  refine ⟨L, hL, fun s hs t ht ↦ ?_⟩
  have hsub : ∀ {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T), a ≤ b →
      ‖operatorOnGraphL hA₀ (hA b hb) (hdom b hb) -
        operatorOnGraphL hA₀ (hA a ha) (hdom a ha)‖ ≤ L * (b - a) := by
    intro a b ha hb hab
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (sub_nonneg.mpr hab)) fun z ↦ ?_
    rw [sub_apply, hftc z a ha b hb hab]
    have hbd : ∀ r ∈ Ioc a b, ‖B r z‖ ≤ L * ‖z‖ := fun r hr ↦
      ((B r).le_opNorm z).trans <|
        mul_le_mul_of_nonneg_right (hBnorm r ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩) (norm_nonneg z)
    have hvol : (volume (Ioc a b)).toReal = b - a := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    calc ‖∫ r in Ioc a b, B r z‖
        ≤ (L * ‖z‖) * (volume (Ioc a b)).toReal := norm_setIntegral_le_of_norm_le_const
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hbd
      _ = L * (b - a) * ‖z‖ := by rw [hvol]; ring
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hsub hs ht hst
  · rw [← norm_neg, neg_sub, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]; exact hsub ht hs hts

/-! ### 4. Kato Evolution Families, Classical Solutions, and Duhamel Formula -/

/-- The evolution time simplex `{(t, s) ∈ ℝ × ℝ | 0 ≤ s ≤ t ≤ T}`. -/
def evolutionSimplex (T : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

/-- Membership characterization for `evolutionSimplex T`. -/
@[simp]
theorem mem_evolutionSimplex_iff {T : ℝ} {p : ℝ × ℝ} :
    p ∈ evolutionSimplex T ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T := Iff.rfl

private lemma isCompact_evolutionSimplex (T : ℝ) : IsCompact (evolutionSimplex T) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)))
    fun _ hp ↦ ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- Duhamel variation-of-constants formula for a nonautonomous evolution family `W`:
`duhamelEvolution W u₀ f t = W t 0 u₀ + ∫ s in Ioc 0 t, W t s (f s)`. -/
def duhamelEvolution (W : ℝ → ℝ → (H →L[ℝ] H)) (u₀ : H) (f : ℝ → H) (t : ℝ) : H :=
  W t 0 u₀ + ∫ s in Ioc (0 : ℝ) t, W t s (f s)

/-- Unfolding equality for `duhamelEvolution`. -/
theorem duhamelEvolution_def (W : ℝ → ℝ → (H →L[ℝ] H)) (u₀ : H) (f : ℝ → H) (t : ℝ) :
    duhamelEvolution W u₀ f t = W t 0 u₀ + ∫ s in Ioc (0 : ℝ) t, W t s (f s) := rfl

/-- At `t = 0`, `duhamelEvolution W u₀ f 0 = W 0 0 u₀`. -/
@[simp]
theorem duhamelEvolution_zero (W : ℝ → ℝ → (H →L[ℝ] H)) (u₀ : H) (f : ℝ → H) :
    duhamelEvolution W u₀ f 0 = W 0 0 u₀ := by simp [duhamelEvolution]

/-- For zero forcing, `duhamelEvolution W u₀ 0 t = W t 0 u₀`. -/
@[simp]
theorem duhamelEvolution_zero_forcing (W : ℝ → ℝ → (H →L[ℝ] H)) (u₀ : H) (t : ℝ) :
    duhamelEvolution W u₀ (fun _ ↦ 0) t = W t 0 u₀ := by simp [duhamelEvolution]

section CompleteEvolution

variable [CompleteSpace H]

/-- An operator family `W : ℝ → ℝ → (H →L[ℝ] H)` is a **Kato evolution family** for the
constant-domain family `A` on `[0, T]` with stability constants `(C, m)` if `1 ≤ C` and `W`
satisfies diagonal identity, evolution cocycle, exponential growth bound, joint strong continuity
on `evolutionSimplex T`, strongly continuous restriction `WZ` to `GraphSpace (A 0)`, and forward
and backward differentiability on `GraphSpace (A 0)`. -/
def IsKatoEvolutionFamily (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (C m : ℝ) (W : ℝ → ℝ → (H →L[ℝ] H)) : Prop :=
  1 ≤ C ∧
  (∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H) ∧
  (∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r) ∧
  (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s))) ∧
  (∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T)) ∧
  (∃ WZ : ℝ → ℝ → (GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)),
    (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : GraphSpace (A 0),
      graphInclL (A 0) (WZ t s z) = W t s (graphInclL (A 0) z)) ∧
    (∀ z : GraphSpace (A 0), ContinuousOn (fun p : ℝ × ℝ ↦ WZ p.1 p.2 z) (evolutionSimplex T)) ∧
    (∀ (z : GraphSpace (A 0)) (s : ℝ) (hs0 : 0 ≤ s), s ≤ T →
      ∀ (t : ℝ) (ht : t ∈ Icc s T),
        HasDerivWithinAt (fun r ↦ W r s (graphInclL (A 0) z))
          (operatorOnGraphL hA₀ (hA t ⟨hs0.trans ht.1, ht.2⟩)
            (hdom t ⟨hs0.trans ht.1, ht.2⟩) (WZ t s z)) (Icc s T) t) ∧
    (∀ (z : GraphSpace (A 0)) (t : ℝ), 0 ≤ t → ∀ (htT : t ≤ T),
      ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t),
        HasDerivWithinAt (fun r ↦ W t r (graphInclL (A 0) z))
          (-(W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
            (hdom s ⟨hs.1, hs.2.trans htT⟩) z))) (Icc (0 : ℝ) t) s))

/-- Unfolding equality for `IsKatoEvolutionFamily`. -/
theorem isKatoEvolutionFamily_def (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (C m : ℝ) (W : ℝ → ℝ → (H →L[ℝ] H)) :
    IsKatoEvolutionFamily T A hA₀ hA hdom C m W =
      (1 ≤ C ∧
      (∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H) ∧
      (∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r) ∧
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s))) ∧
      (∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T)) ∧
      (∃ WZ : ℝ → ℝ → (GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)),
        (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : GraphSpace (A 0),
          graphInclL (A 0) (WZ t s z) = W t s (graphInclL (A 0) z)) ∧
        (∀ z : GraphSpace (A 0),
          ContinuousOn (fun p : ℝ × ℝ ↦ WZ p.1 p.2 z) (evolutionSimplex T)) ∧
        (∀ (z : GraphSpace (A 0)) (s : ℝ) (hs0 : 0 ≤ s), s ≤ T →
          ∀ (t : ℝ) (ht : t ∈ Icc s T),
            HasDerivWithinAt (fun r ↦ W r s (graphInclL (A 0) z))
              (operatorOnGraphL hA₀ (hA t ⟨hs0.trans ht.1, ht.2⟩)
                (hdom t ⟨hs0.trans ht.1, ht.2⟩) (WZ t s z)) (Icc s T) t) ∧
        (∀ (z : GraphSpace (A 0)) (t : ℝ), 0 ≤ t → ∀ (htT : t ≤ T),
          ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t),
            HasDerivWithinAt (fun r ↦ W t r (graphInclL (A 0) z))
              (-(W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
                (hdom s ⟨hs.1, hs.2.trans htT⟩) z))) (Icc (0 : ℝ) t) s))) := rfl

namespace IsKatoEvolutionFamily
variable {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
  {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
  {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
  {W : ℝ → ℝ → (H →L[ℝ] H)}
/-- The stability constant satisfies `1 ≤ C`. -/
theorem one_le_const (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W) : 1 ≤ C := hW.1

/-- On the diagonal `s = t ∈ [0, T]`, `W t t = id`. -/
theorem id_on_diag (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : W t t = ContinuousLinearMap.id ℝ H := hW.2.1 t ht

/-- Pointwise form of `id_on_diag`. -/
theorem id_on_diag_apply (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : H) : W t t x = x := by
  rw [hW.id_on_diag ht, ContinuousLinearMap.id_apply]

/-- Evolution cocycle identity `W t s ∘ W s r = W t r` for `0 ≤ r ≤ s ≤ t ≤ T`. -/
theorem comp_cocycle (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (W t s).comp (W s r) = W t r := hW.2.2.1 t s r hr hrs hst ht

/-- Pointwise cocycle identity `W t s (W s r x) = W t r x`. -/
theorem comp_cocycle_apply (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : H) :
    W t s (W s r x) = W t r x := DFunLike.congr_fun (hW.comp_cocycle hr hrs hst ht) x

/-- Exponential operator-norm bound `‖W t s‖ ≤ C exp(m (t - s))`. -/
theorem norm_le (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖W t s‖ ≤ C * Real.exp (m * (t - s)) := hW.2.2.2.1 t s hs hst ht

/-- Uniform operator-norm bound on `evolutionSimplex T`: `‖W t s‖ ≤ C exp(|m| T)`. -/
theorem norm_le_exp_abs (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖W t s‖ ≤ C * Real.exp (|m| * T) := by
  have hC : 0 ≤ C := zero_le_one.trans hW.one_le_const
  calc ‖W t s‖ ≤ C * Real.exp (m * (t - s)) := hW.norm_le hs hst ht
    _ ≤ C * Real.exp (|m| * (t - s)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr hst))) hC
    _ ≤ C * Real.exp (|m| * T) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m))) hC

/-- Joint strong continuity of `(t, s) ↦ W t s x` on `evolutionSimplex T`. -/
theorem strong_continuousOn (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W) (x : H) :
    ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T) := hW.2.2.2.2.1 x

/-- Joint convergence `W (f i) (g i) (v i) → W t s x` along any filter in `evolutionSimplex T`. -/
theorem tendsto_apply_of_mem_simplex (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {v : ι → H} {t s : ℝ} {x : H}
    (hp : (t, s) ∈ evolutionSimplex T)
    (hmem : ∀ᶠ i in l, (f i, g i) ∈ evolutionSimplex T)
    (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 s)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i ↦ W (f i) (g i) (v i)) l (𝓝 (W t s x)) :=
  ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (hmem.mono fun _ hi ↦ hW.norm_le_exp_abs hi.1 hi.2.1 hi.2.2)
    ((hW.strong_continuousOn x (t, s) hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf.prodMk_nhds hg, hmem⟩)) hv

/-- Selected `GraphSpace (A 0)`-valued restriction operator family `WZ` for `W`. -/
def graphOp (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W) :
    ℝ → ℝ → (GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)) := hW.2.2.2.2.2.choose

/-- `graphOp` intertwines `graphInclL (A 0)` with `W`. -/
theorem graphInclL_graphOp (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (z : GraphSpace (A 0)) :
    graphInclL (A 0) (hW.graphOp t s z) = W t s (graphInclL (A 0) z) :=
  hW.2.2.2.2.2.choose_spec.1 t s hs hst ht z

/-- Joint strong continuity of `graphOp` on `evolutionSimplex T`. -/
theorem graphOp_continuousOn (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (z : GraphSpace (A 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ hW.graphOp p.1 p.2 z) (evolutionSimplex T) :=
  hW.2.2.2.2.2.choose_spec.2.1 z

/-- Forward differentiability of `r ↦ W r s (graphInclL (A 0) z)` on `Icc s T`. -/
theorem hasDerivWithinAt_right (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (z : GraphSpace (A 0)) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T)
    {t : ℝ} (ht : t ∈ Icc s T) :
    HasDerivWithinAt (fun r ↦ W r s (graphInclL (A 0) z))
      (operatorOnGraphL hA₀ (hA t ⟨hs0.trans ht.1, ht.2⟩)
        (hdom t ⟨hs0.trans ht.1, ht.2⟩) (hW.graphOp t s z)) (Icc s T) t :=
  hW.2.2.2.2.2.choose_spec.2.2.1 z s hs0 hsT t ht

/-- Backward differentiability of `r ↦ W t r (graphInclL (A 0) z)` on `Icc 0 t`. -/
theorem hasDerivWithinAt_left (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (z : GraphSpace (A 0)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r ↦ W t r (graphInclL (A 0) z))
      (-(W t s (operatorOnGraphL hA₀ (hA s ⟨hs.1, hs.2.trans htT⟩)
        (hdom s ⟨hs.1, hs.2.trans htT⟩) z))) (Icc (0 : ℝ) t) s :=
  hW.2.2.2.2.2.choose_spec.2.2.2 z t ht0 htT s hs

/-- `graphOp` itself satisfies the diagonal identity on `[0, T]`. -/
theorem graphOp_id_on_diag (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : GraphSpace (A 0)) : hW.graphOp t t z = z :=
  graphInclL_injective (A 0) <| by
    rw [hW.graphInclL_graphOp ht.1 le_rfl ht.2 z, hW.id_on_diag_apply ht]

/-- `graphOp` satisfies the evolution cocycle identity on `evolutionSimplex T`. -/
theorem graphOp_comp_cocycle (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {t s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T) (z : GraphSpace (A 0)) :
    hW.graphOp t s (hW.graphOp s r z) = hW.graphOp t r z :=
  graphInclL_injective (A 0) <| by
    rw [hW.graphInclL_graphOp (hr.trans hrs) hst ht,
      hW.graphInclL_graphOp hr hrs (hst.trans ht), hW.comp_cocycle_apply hr hrs hst ht,
      ← hW.graphInclL_graphOp hr (hrs.trans hst) ht]

/-- Uniform operator-norm bound for `graphOp` on `evolutionSimplex T` via Banach--Steinhaus. -/
theorem exists_graphOp_norm_bound (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t s : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ‖hW.graphOp t s‖ ≤ M := by
  let _inst : CompleteSpace (GraphSpace (A 0)) := GraphSpace.completeSpace_of_isClosed hA₀
  have hpt : ∀ z : GraphSpace (A 0), ∃ Mz : ℝ,
      ∀ p : evolutionSimplex T, ‖hW.graphOp p.val.1 p.val.2 z‖ ≤ Mz := fun z ↦ by
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_evolutionSimplex T).exists_isMaxOn
      ⟨(0, 0), le_rfl, le_rfl, hT⟩ (hW.graphOp_continuousOn z).norm
    exact ⟨‖hW.graphOp p₀.1 p₀.2 z‖, fun p ↦ hp₀ p.property⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (g :=
    fun p : evolutionSimplex T ↦ hW.graphOp p.val.1 p.val.2) hpt
  exact ⟨max M 0, le_max_right _ _, fun t s hs hst ht ↦
    (hM ⟨(t, s), hs, hst, ht⟩).trans (le_max_left _ _)⟩
end IsKatoEvolutionFamily

/-- A curve `u : ℝ → H` is a **nonautonomous classical solution** on `[0, T]` of
`u'(t) = A(t) u(t) + f(t)`, `u(0) = u₀` (in the Kato sense `C([0, T], Z) ∩ C¹([0, T], H)`)
if there is a continuous `GraphSpace (A 0)`-lift `uz` of `u` on `[0, T]`, `u 0 = u₀`, and
`u` has a continuous derivative within `[0, T]` equal to `A(t) u(t) + f(t)`. -/
def IsNonautClassicalSolutionOn (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (u₀ : H) (f u : ℝ → H) : Prop :=
  u 0 = u₀ ∧
  (∃ uz : ℝ → GraphSpace (A 0),
    ContinuousOn uz (Icc (0 : ℝ) T) ∧
    (∀ t ∈ Icc (0 : ℝ) T, graphInclL (A 0) (uz t) = u t) ∧
    ∃ u' : ℝ → H, ContinuousOn u' (Icc (0 : ℝ) T) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
        HasDerivWithinAt u (u' t) (Icc (0 : ℝ) T) t ∧
        u' t = operatorOnGraphL hA₀ (hA t ht) (hdom t ht) (uz t) + f t)

/-- Unfolding equality for `IsNonautClassicalSolutionOn`. -/
theorem isNonautClassicalSolutionOn_def (T : ℝ) (A : ℝ → H →ₗ.[ℝ] H)
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (u₀ : H) (f u : ℝ → H) :
    IsNonautClassicalSolutionOn T A hA₀ hA hdom u₀ f u =
      (u 0 = u₀ ∧
      (∃ uz : ℝ → GraphSpace (A 0),
        ContinuousOn uz (Icc (0 : ℝ) T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, graphInclL (A 0) (uz t) = u t) ∧
        ∃ u' : ℝ → H, ContinuousOn u' (Icc (0 : ℝ) T) ∧
          ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
            HasDerivWithinAt u (u' t) (Icc (0 : ℝ) T) t ∧
            u' t = operatorOnGraphL hA₀ (hA t ht) (hdom t ht) (uz t) + f t)) := rfl

/-! ### 5. Autonomous Base Case -/

/-- For a `C₀`-semigroup `S₀`, its restriction to `GraphSpace S₀.generator` is bounded with
operator norm at most `‖S₀.realOperator r‖`. -/
private def semigroupGraphOp (S₀ : StronglyContinuousSemigroup H) (r : ℝ) :
    GraphSpace S₀.generator →L[ℝ] GraphSpace S₀.generator :=
  let memDom : ∀ z : GraphSpace S₀.generator,
      S₀.realOperator r (z.val : H) ∈ S₀.generator.domain := fun z ↦ by
    have hz : (z.val : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact z.val.property
    have hmem := S₀.realOperator_mem_domain (s := r) hz
    exact (congrArg ((S₀.realOperator r (z.val : H)) ∈ ·) S₀.generator_domain).mpr hmem
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨⟨S₀.realOperator r (z.val : H), memDom z⟩⟩
      map_add' := fun u v ↦ GraphSpace.ext (Subtype.ext (map_add (S₀.realOperator r) _ _))
      map_smul' := fun c u ↦ GraphSpace.ext (Subtype.ext (map_smul (S₀.realOperator r) c _)) }
    ‖S₀.realOperator r‖
    fun z ↦ by
      have hz : (z.val : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact z.val.property
      have hcomm : S₀.generator ⟨S₀.realOperator r (z.val : H), memDom z⟩ =
          S₀.realOperator r (S₀.generator z.val) :=
        S₀.realOperator_generator_map ⟨(z.val : H), hz⟩
      set w : GraphSpace S₀.generator := ⟨⟨S₀.realOperator r (z.val : H), memDom z⟩⟩
      change ‖w‖ ≤ ‖S₀.realOperator r‖ * ‖z‖
      have h1' : ‖S₀.realOperator r (z.val : H)‖ ^ 2 ≤
          ‖S₀.realOperator r‖ ^ 2 * ‖(z.val : H)‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((S₀.realOperator r).le_opNorm _) 2
      have h2' : ‖S₀.realOperator r (S₀.generator z.val)‖ ^ 2 ≤
          ‖S₀.realOperator r‖ ^ 2 * ‖S₀.generator z.val‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((S₀.realOperator r).le_opNorm _) 2
      have hsq : ‖w‖ ^ 2 ≤ (‖S₀.realOperator r‖ * ‖z‖) ^ 2 := by
        rw [GraphSpace.norm_sq_eq, mul_pow, GraphSpace.norm_sq_eq]
        change ‖S₀.realOperator r (z.val : H)‖ ^ 2 + ‖S₀.generator w.val‖ ^ 2 ≤ _
        rw [hcomm]; linarith
      nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg (S₀.realOperator r)) (norm_nonneg z)]

/-- **Autonomous base case**: every strongly continuous semigroup `S₀` with growth bound
`S₀.HasGrowthBound m C` induces a Kato evolution family `W t s := S₀.realOperator (t - s)` for the
constant generator family `A _ := S₀.generator` on `[0, T]`. -/
theorem isKatoEvolutionFamily_const (T : ℝ) (S₀ : StronglyContinuousSemigroup H)
    {C m : ℝ} (hb : S₀.HasGrowthBound m C) :
    IsKatoEvolutionFamily T (fun _ ↦ S₀.generator) S₀.isClosed_generator
      (fun _ _ ↦ S₀.isClosed_generator) (fun _ _ ↦ rfl) C m
      (fun t s ↦ S₀.realOperator (t - s)) := by
  refine ⟨hb.one_le, fun t _ ↦ by dsimp only; rw [sub_self, S₀.realOperator_zero],
    fun t s r _ hrs hst _ ↦ by
      dsimp only
      rw [← S₀.realOperator_add (t - s) (s - r) (sub_nonneg.mpr hst) (sub_nonneg.mpr hrs),
        sub_add_sub_cancel],
    fun t s _ hst _ ↦ hb.bound (t - s) (sub_nonneg.mpr hst),
    fun x ↦ ((S₀.continuous_realOperator_apply x).comp
      (continuous_fst.sub continuous_snd)).continuousOn,
    ⟨fun t s ↦ semigroupGraphOp S₀ (t - s), fun _ _ _ _ _ _ ↦ rfl, ?_, ?_, ?_⟩⟩
  · intro z
    have hz : (z.val : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact z.val.property
    have hsub : Continuous (fun p : ℝ × ℝ ↦
        GraphSpace.toGraphLp S₀.generator (semigroupGraphOp S₀ (p.1 - p.2) z)) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ S₀.realOperator (p.1 - p.2) (z.val : H)) :=
        (S₀.continuous_realOperator_apply _).comp (continuous_fst.sub continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ S₀.realOperator (p.1 - p.2) (S₀.generator z.val)) :=
        (S₀.continuous_realOperator_apply _).comp (continuous_fst.sub continuous_snd)
      have heq : (fun p : ℝ × ℝ ↦
          GraphSpace.toGraphLp S₀.generator (semigroupGraphOp S₀ (p.1 - p.2) z)) =
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 (S₀.realOperator (p.1 - p.2) (z.val : H),
            S₀.realOperator (p.1 - p.2) (S₀.generator z.val))) := by
        funext p
        exact (WithLp.equiv 2 (H × H)).injective <|
          Prod.ext rfl (S₀.realOperator_generator_map ⟨(z.val : H), hz⟩)
      rw [heq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp (h1.prodMk h2)
    have hind := (GraphSpace.isometry_toGraphLp S₀.generator).isUniformInducing.isInducing
    exact (hind.continuous_iff.mpr hsub).continuousOn
  · intro z s _ _ t ht
    have hz : (z.val : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact z.val.property
    have hderiv := S₀.realOperator_hasDerivWithinAt_Ici ⟨(z.val : H), hz⟩ (sub_nonneg.mpr ht.1)
    have hshift : HasDerivWithinAt (fun r ↦ r - s) 1 (Icc s T) t :=
      ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
    have hmaps : MapsTo (fun r ↦ r - s) (Icc s T) (Ici (0 : ℝ)) := fun _ hr ↦ sub_nonneg.mpr hr.1
    have hcomp := hderiv.scomp t hshift hmaps
    simpa only [Function.comp_def, one_smul, operatorOnGraphL_apply, graphInclL_apply] using
      hcomp.congr_deriv (show (1 : ℝ) • S₀.generator ⟨S₀.realOperator (t - s) (z.val : H), _⟩ =
        (1 : ℝ) • S₀.generator ⟨((semigroupGraphOp S₀ (t - s) z).val : H), _⟩ from rfl)
  · intro z t _ _ s hs
    have hz : (z.val : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact z.val.property
    have hderiv := S₀.realOperator_hasDerivWithinAt_Ici ⟨(z.val : H), hz⟩ (sub_nonneg.mpr hs.2)
    rw [S₀.realOperator_generator_map ⟨(z.val : H), hz⟩] at hderiv
    have hshift : HasDerivWithinAt (fun r ↦ t - r) (-1) (Icc (0 : ℝ) t) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
    have hmaps : MapsTo (fun r ↦ t - r) (Icc (0 : ℝ) t) (Ici (0 : ℝ)) :=
      fun _ hr ↦ sub_nonneg.mpr hr.2
    have hcomp := hderiv.scomp s hshift hmaps
    simpa only [Function.comp_def, neg_smul, one_smul, operatorOnGraphL_apply,
      graphInclL_apply] using hcomp

/-- Unconditional existence of an autonomous Kato evolution family for any `C₀`-semigroup `S₀`. -/
theorem exists_isKatoEvolutionFamily_const (T : ℝ) (S₀ : StronglyContinuousSemigroup H) :
    ∃ (C m : ℝ), IsKatoEvolutionFamily T (fun _ ↦ S₀.generator) S₀.isClosed_generator
      (fun _ _ ↦ S₀.isClosed_generator) (fun _ _ ↦ rfl) C m
      (fun t s ↦ S₀.realOperator (t - s)) := by
  obtain ⟨m, C, hb⟩ := S₀.existsGrowthBound
  exact ⟨C, m, isKatoEvolutionFamily_const T S₀ hb⟩

/-! ### 6. Duhamel Uniqueness and Evolution Family Uniqueness -/

/-- Restricts a derivative on `Icc a b` at `s ∈ Ico a b` to a right derivative on `Ioi s`. -/
private lemma hasDerivWithinAt_Ioi_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {a b s : ℝ} {d : E} (hs : s ∈ Ico a b) (hd : HasDerivWithinAt φ d (Icc a b) s) :
    HasDerivWithinAt φ d (Ioi s) s :=
  (hd.mono (s := Ioo s b) fun _ hr ↦ ⟨hs.1.trans hr.1.le, hr.2.le⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs.2, fun _ hr ↦ ⟨hr.2, hr.1⟩⟩

/-- Restricts a derivative on `Icc a b` at `s ∈ Ico a b` to a right derivative on `Ici s`. -/
private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {a b s : ℝ} {d : E} (hs : s ∈ Ico a b) (hd : HasDerivWithinAt φ d (Icc a b) s) :
    HasDerivWithinAt φ d (Ici s) s :=
  (hd.mono (s := Ico s b) fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs.2, fun _ hr ↦ ⟨hr.2, hr.1⟩⟩

/-- Product-rule differentiation of `r ↦ W t r (u r)` along a classical solution `u`. -/
private lemma hasDerivWithinAt_evolution_apply_solution {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {u₀ : H} {f u : ℝ → H} (hu : IsNonautClassicalSolutionOn T A hA₀ hA hdom u₀ f u)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r ↦ W t r (u r)) (W t s (f s)) (Icc (0 : ℝ) t) s := by
  obtain ⟨_, uz, _, huz_eq, u', _, hu_deriv⟩ := hu
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
  have hback : HasDerivWithinAt (fun r ↦ W t r (u s))
      (-(W t s (operatorOnGraphL hA₀ (hA s hsT) (hdom s hsT) (uz s)))) (Icc (0 : ℝ) t) s := by
    rw [← huz_eq s hsT]; exact hW.hasDerivWithinAt_left (uz s) ht0 htT hs
  obtain ⟨hu_d, hu_eq⟩ := hu_deriv s hsT
  have hu_d' := hu_d.mono (Icc_subset_Icc_right htT)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hback hu_d' ⊢
  have hmem : ∀ᶠ r in 𝓝[Icc (0 : ℝ) t \ {s}] s, (t, r) ∈ evolutionSimplex T :=
    eventually_nhdsWithin_of_forall fun _ hr ↦ ⟨hr.1.1, hr.1.2, htT⟩
  have hsum := (hW.tendsto_apply_of_mem_simplex ⟨hs.1, hs.2, htT⟩ hmem tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hu_d').add hback
  have hval : W t s (u' s) + -(W t s (operatorOnGraphL hA₀ (hA s hsT) (hdom s hsT) (uz s))) =
      W t s (f s) := by rw [hu_eq, map_add]; abel
  rw [hval] at hsum
  refine hsum.congr fun r ↦ ?_
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- **Duhamel uniqueness**: if `W` is a Kato evolution family for `A` on `[0, T]` and `u` is a
nonautonomous classical solution on `[0, T]` with continuous forcing `f`, then `u` agrees with
`duhamelEvolution W u₀ f` on `[0, T]`. -/
theorem IsNonautClassicalSolutionOn.eqOn_duhamelEvolution {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {u₀ : H} {f u : ℝ → H} (hf : ContinuousOn f (Icc (0 : ℝ) T))
    (hu : IsNonautClassicalSolutionOn T A hA₀ hA hdom u₀ f u) :
    EqOn u (duhamelEvolution W u₀ f) (Icc (0 : ℝ) T) := by
  intro t ht
  have hcont_g : ContinuousOn (fun s ↦ W t s (f s)) (Icc (0 : ℝ) t) := fun s hs ↦
    hW.tendsto_apply_of_mem_simplex ⟨hs.1, hs.2, ht.2⟩
      (eventually_nhdsWithin_of_forall fun _ hr ↦ ⟨hr.1, hr.2, ht.2⟩) tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ((hf.mono (Icc_subset_Icc_right ht.2)) s hs)
  have hftc : ∫ s in (0 : ℝ)..t, W t s (f s) = W t t (u t) - W t 0 (u 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (fun s hs ↦ (hasDerivWithinAt_evolution_apply_solution hW hu ht.1 ht.2 hs).continuousWithinAt)
      (fun s hs ↦ hasDerivWithinAt_Ioi_of_Icc ⟨hs.1.le, hs.2⟩
        (hasDerivWithinAt_evolution_apply_solution hW hu ht.1 ht.2 ⟨hs.1.le, hs.2.le⟩))
      (hcont_g.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  rw [intervalIntegral.integral_of_le ht.1, hW.id_on_diag_apply ht, hu.1] at hftc
  rw [duhamelEvolution_def, hftc]; abel

/-- **Uniqueness of Kato evolution families**: if `(A 0).domain` is dense in `H`, then any two
Kato evolution families `W₁, W₂` for `A` on `[0, T]` coincide on `evolutionSimplex T`. -/
theorem IsKatoEvolutionFamily.unique {T C₁ m₁ C₂ m₂ : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W₁ W₂ : ℝ → ℝ → (H →L[ℝ] H)}
    (hdense : Dense ((A 0).domain : Set H))
    (hW₁ : IsKatoEvolutionFamily T A hA₀ hA hdom C₁ m₁ W₁)
    (hW₂ : IsKatoEvolutionFamily T A hA₀ hA hdom C₂ m₂ W₂)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    W₁ t s = W₂ t s := by
  refine ContinuousLinearMap.ext_on (R₁ := ℝ) (s := ((A 0).domain : Set H))
    (by rw [Submodule.span_eq]; exact hdense) fun x hx ↦ ?_
  let z : GraphSpace (A 0) := ⟨⟨x, hx⟩⟩
  have hderiv : ∀ r ∈ Icc s t, HasDerivWithinAt (fun τ ↦ W₁ t τ (W₂ τ s x)) 0 (Icc s t) r := by
    intro r hr
    have hr0 : 0 ≤ r := hs.trans hr.1
    have hrT : r ≤ T := hr.2.trans ht
    have hback : HasDerivWithinAt (fun τ ↦ W₁ t τ (W₂ r s x))
        (-(W₁ t r (operatorOnGraphL hA₀ (hA r ⟨hr0, hrT⟩) (hdom r ⟨hr0, hrT⟩)
          (hW₂.graphOp r s z)))) (Icc s t) r := by
      have hsub := (hW₁.hasDerivWithinAt_left (hW₂.graphOp r s z) (hs.trans hst) ht
        ⟨hr0, hr.2⟩).mono (Icc_subset_Icc_left hs)
      rwa [hW₂.graphInclL_graphOp hs hr.1 hrT z] at hsub
    have hfwd := (hW₂.hasDerivWithinAt_right z hs (hst.trans ht) ⟨hr.1, hrT⟩).mono
      (Icc_subset_Icc_right ht)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hback hfwd ⊢
    have hmem : ∀ᶠ τ in 𝓝[Icc s t \ {r}] r, (t, τ) ∈ evolutionSimplex T :=
      eventually_nhdsWithin_of_forall fun _ hτ ↦ ⟨hs.trans hτ.1.1, hτ.1.2, ht⟩
    have hsum := (hW₁.tendsto_apply_of_mem_simplex ⟨hr0, hr.2, ht⟩ hmem tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hfwd).add hback
    rw [add_neg_cancel] at hsum
    refine hsum.congr fun τ ↦ ?_
    simp only [slope_def_module, map_smul, map_sub, smul_sub, z, graphInclL_apply]; abel
  have hconst := constant_of_has_deriv_right_zero
    (fun r hr ↦ (hderiv r hr).continuousWithinAt)
    (fun r hr ↦ hasDerivWithinAt_Ici_of_Icc hr (hderiv r ⟨hr.1, hr.2.le⟩)) t (right_mem_Icc.mpr hst)
  rw [hW₁.id_on_diag_apply ⟨hs.trans hst, ht⟩, hW₂.id_on_diag_apply ⟨hs, hst.trans ht⟩] at hconst
  exact hconst.symm

/-! ### 7. Duhamel Mild Regularity, Exponential Bound, and Classical `Z`-Regularity -/

private lemma ae_ne_singleton_restrict {s : Set ℝ} (t : ℝ) :
    ∀ᵐ r ∂(volume.restrict s), r ≠ t := by
  rw [ae_iff]
  have hsub : {r : ℝ | ¬r ≠ t} ⊆ {t} := fun r hr ↦ by simpa using hr
  exact measure_mono_null hsub <|
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le s {t}).trans_eq (measure_singleton t))

private lemma aestronglyMeasurable_evolution_apply {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {f : ℝ → H} (hf : IntegrableOn f (Icc (0 : ℝ) T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEStronglyMeasurable (fun s ↦ W t s (f s)) (volume.restrict (Ioc (0 : ℝ) t)) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc (0 : ℝ) t)) :=
    (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
  let g := hf_meas.mk f
  obtain ⟨fs, hfs_tend⟩ := hf_meas.stronglyMeasurable_mk
  have hfs_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun s ↦ W t s (fs n s)) (volume.restrict (Ioc (0 : ℝ) t)) := by
    intro n
    have hcont_range : ∀ y : H,
        AEStronglyMeasurable (fun s ↦ W t s y) (volume.restrict (Ioc (0 : ℝ) t)) := fun y ↦
      have hc : ContinuousOn (fun s ↦ W t s y) (Icc (0 : ℝ) t) :=
        (hW.strong_continuousOn y).comp (continuous_const.prodMk continuous_id).continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ) t) ↦ ⟨hs.1, hs.2, ht.2⟩
      hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self
    classical
    have hsum : (fun s ↦ W t s (fs n s)) =
        ∑ y ∈ (fs n).range, (fs n ⁻¹' {y}).indicator (fun r ↦ W t r y) := by
      ext s
      rw [Finset.sum_apply, Finset.sum_eq_single (fs n s)]
      · simp
      · intro y _ hy; simp [Set.indicator, hy.symm]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (fs n) s) hnot
    rw [hsum]
    exact Finset.aestronglyMeasurable_sum _ fun y _ ↦
      (hcont_range y).indicator ((fs n).measurableSet_preimage {y})
  exact (aestronglyMeasurable_of_tendsto_ae atTop hfs_meas (ae_of_all _ fun s ↦
    ((W t s).continuous.tendsto (g s)).comp (hfs_tend s))).congr
    (hf_meas.ae_eq_mk.mono fun s hs ↦ congrArg (W t s) hs.symm)

private lemma integrableOn_evolution_apply {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {f : ℝ → H} (hf : IntegrableOn f (Icc (0 : ℝ) T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ W t s (f s)) (Ioc (0 : ℝ) t) volume := by
  refine (((hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm).const_mul
    (C * Real.exp (|m| * T))).mono' (aestronglyMeasurable_evolution_apply hW hf ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ((W t s).le_opNorm (f s)).trans <|
    mul_le_mul_of_nonneg_right (hW.norm_le_exp_abs hs.1.le hs.2 ht.2) (norm_nonneg (f s))

/-- **Exponential Duhamel norm bound**: for `IntegrableOn f (Icc 0 T) volume` and `t ∈ [0, T]`,
`‖duhamelEvolution W u₀ f t‖ ≤ C exp(|m| T) (‖u₀‖ + ∫ s in Ioc 0 t, ‖f s‖)`. -/
theorem norm_duhamelEvolution_le {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (u₀ : H) {f : ℝ → H} (hf : IntegrableOn f (Icc (0 : ℝ) T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖duhamelEvolution W u₀ f t‖ ≤
      C * Real.exp (|m| * T) * (‖u₀‖ + ∫ s in Ioc (0 : ℝ) t, ‖f s‖) := by
  have h1 : ‖W t 0 u₀‖ ≤ C * Real.exp (|m| * T) * ‖u₀‖ :=
    ((W t 0).le_opNorm u₀).trans <|
      mul_le_mul_of_nonneg_right (hW.norm_le_exp_abs le_rfl ht.1 ht.2) (norm_nonneg u₀)
  have h2 : ‖∫ s in Ioc (0 : ℝ) t, W t s (f s)‖ ≤
      C * Real.exp (|m| * T) * ∫ s in Ioc (0 : ℝ) t, ‖f s‖ := by
    calc ‖∫ s in Ioc (0 : ℝ) t, W t s (f s)‖
        ≤ ∫ s in Ioc (0 : ℝ) t, ‖W t s (f s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc (0 : ℝ) t, (C * Real.exp (|m| * T)) * ‖f s‖ :=
          setIntegral_mono_on (integrableOn_evolution_apply hW hf ht).norm
            (((hf.mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_right ht.2))).norm).const_mul _)
            measurableSet_Ioc fun s hs ↦ ((W t s).le_opNorm (f s)).trans <|
              mul_le_mul_of_nonneg_right (hW.norm_le_exp_abs hs.1.le hs.2 ht.2) (norm_nonneg (f s))
      _ = C * Real.exp (|m| * T) * ∫ s in Ioc (0 : ℝ) t, ‖f s‖ := integral_const_mul _ _
  calc ‖duhamelEvolution W u₀ f t‖
      ≤ ‖W t 0 u₀‖ + ‖∫ s in Ioc (0 : ℝ) t, W t s (f s)‖ := norm_add_le _ _
    _ ≤ C * Real.exp (|m| * T) * ‖u₀‖ +
          C * Real.exp (|m| * T) * ∫ s in Ioc (0 : ℝ) t, ‖f s‖ := add_le_add h1 h2
    _ = C * Real.exp (|m| * T) * (‖u₀‖ + ∫ s in Ioc (0 : ℝ) t, ‖f s‖) := by ring

/-- Shared dominated-convergence continuity lemma for Duhamel-type integrals on `[0, T]`. -/
private lemma continuousOn_duhamel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T M : ℝ} (hM : 0 ≤ M) {U : ℝ → ℝ → E →L[ℝ] E} {φ : ℝ → E}
    (hφ : IntegrableOn φ (Icc (0 : ℝ) T) volume)
    (hU_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖U t s‖ ≤ M)
    (hU_meas : ∀ t ∈ Icc (0 : ℝ) T,
      AEStronglyMeasurable (fun s ↦ U t s (φ s)) (volume.restrict (Ioc (0 : ℝ) t)))
    (hU_cont : ∀ (s t : ℝ), 0 < s → s < t → t ≤ T →
      Tendsto (fun r ↦ U r s (φ s)) (𝓝[Icc (0 : ℝ) T] t) (𝓝 (U t s (φ s)))) :
    ContinuousOn (fun t ↦ ∫ s in Ioc (0 : ℝ) t, U t s (φ s)) (Icc (0 : ℝ) T) := by
  intro t ht
  rw [ContinuousWithinAt]
  let F : ℝ → ℝ → E := fun r s ↦ (Ioc (0 : ℝ) r).indicator (fun τ ↦ U r τ (φ τ)) s
  have hF_eq : ∀ r ∈ Icc (0 : ℝ) T,
      ∫ s in Icc (0 : ℝ) T, F r s = ∫ s in Ioc (0 : ℝ) r, U r s (φ s) := fun r hr ↦ by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))]
  have hmeas : ∀ᶠ r in 𝓝[Icc (0 : ℝ) T] t,
      AEStronglyMeasurable (F r) (volume.restrict (Icc (0 : ℝ) T)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))]
    exact hU_meas r hr
  have hbound : ∀ᶠ r in 𝓝[Icc (0 : ℝ) T] t,
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ‖F r s‖ ≤ M * ‖φ s‖ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    by_cases hs : s ∈ Ioc (0 : ℝ) r
    · simp only [F, Set.indicator_of_mem hs]
      exact ((U r s).le_opNorm (φ s)).trans <|
        mul_le_mul_of_nonneg_right (hU_bd r s hs.1.le hs.2 hr.2) (norm_nonneg (φ s))
    · simp only [F, Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg hM (norm_nonneg (φ s))
  have hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      Tendsto (fun r ↦ F r s) (𝓝[Icc (0 : ℝ) T] t) (𝓝 (F t s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_singleton_restrict t] with s _ hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · by_cases hs0 : 0 < s
      · rw [show F t s = U t s (φ s) by simp [F, Set.mem_Ioc, hs0, hlt.le]]
        refine (hU_cont s t hs0 hlt ht.2).congr'
          ((eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hlt)).mono fun r hsr ↦ ?_)
        simp [F, Set.mem_Ioc, hs0, hsr.le]
      · have hnot : ∀ r : ℝ, s ∉ Ioc (0 : ℝ) r := fun _ h ↦ hs0 h.1
        simp only [F, Set.indicator_of_notMem (hnot _)]
        exact tendsto_const_nhds
    · rw [show F t s = 0 by simp [F, show s ∉ Ioc (0 : ℝ) t from fun h ↦ not_lt.mpr h.2 hgt]]
      refine tendsto_const_nhds.congr' <|
        (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hgt)).mono fun r hr ↦ ?_
      simp [F, show s ∉ Ioc (0 : ℝ) r from fun h ↦ not_lt.mpr h.2 hr]
  have hdom_int := tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * ‖φ s‖)
    hmeas hbound (hφ.norm.const_mul M) hlim
  rw [hF_eq t ht] at hdom_int
  exact hdom_int.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ hF_eq r hr)

/-- **Duhamel mild continuity**: for any `u₀ : H` and `IntegrableOn f (Icc 0 T) volume`, the
Duhamel curve `duhamelEvolution W u₀ f` is continuous on `[0, T]`. -/
theorem continuousOn_duhamelEvolution {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (u₀ : H) {f : ℝ → H} (hf : IntegrableOn f (Icc (0 : ℝ) T) volume) :
    ContinuousOn (duhamelEvolution W u₀ f) (Icc (0 : ℝ) T) :=
  ((hW.strong_continuousOn u₀).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t (ht : t ∈ Icc (0 : ℝ) T) ↦ ⟨le_rfl, ht.1, ht.2⟩)).add <|
  continuousOn_duhamel_integral (U := W)
    (mul_nonneg (zero_le_one.trans hW.one_le_const) (Real.exp_nonneg _)) hf
    (fun _ _ hs hst ht ↦ hW.norm_le_exp_abs hs hst ht)
    (fun _ ht ↦ aestronglyMeasurable_evolution_apply hW hf ht)
    (fun s t hs0 hst htT ↦
      hW.tendsto_apply_of_mem_simplex ⟨hs0.le, hst.le, htT⟩
        (by filter_upwards [self_mem_nhdsWithin,
              eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hst)] with r hr hsr
            exact ⟨hs0.le, hsr.le, hr.2⟩)
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds tendsto_const_nhds)

/-- Joint convergence of `hW.graphOp` along filters in `evolutionSimplex T`. -/
private lemma tendsto_graphOp_of_mem_simplex {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {MZ : ℝ} (hMZ : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖hW.graphOp t s‖ ≤ MZ)
    {ι : Type*} {l : Filter ι} {p₁ p₂ : ι → ℝ} {v : ι → GraphSpace (A 0)}
    {t s : ℝ} {z : GraphSpace (A 0)}
    (hp : (t, s) ∈ evolutionSimplex T)
    (hmem : ∀ᶠ i in l, (p₁ i, p₂ i) ∈ evolutionSimplex T)
    (hp₁ : Tendsto p₁ l (𝓝 t)) (hp₂ : Tendsto p₂ l (𝓝 s)) (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun i ↦ hW.graphOp (p₁ i) (p₂ i) (v i)) l (𝓝 (hW.graphOp t s z)) :=
  ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (hmem.mono fun _ hi ↦ hMZ _ _ hi.1 hi.2.1 hi.2.2)
    ((hW.graphOp_continuousOn z (t, s) hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp₁.prodMk_nhds hp₂, hmem⟩)) hv

/-- Fubini swap identity for the Duhamel integral with `GraphSpace (A 0)`-valued forcing. -/
private lemma duhamel_integral_eq_iterated_Aop {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    {g : ℝ → GraphSpace (A 0)} (hg : ContinuousOn g (Icc (0 : ℝ) T))
    (Aop : ℝ → GraphSpace (A 0) →L[ℝ] H)
    (hAop_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      Aop t = operatorOnGraphL hA₀ (hA t ht) (hdom t ht))
    (hAop_WZ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Aop p.1 (hW.graphOp p.1 p.2 (g p.2)))
      (evolutionSimplex T))
    (hWZ_g_slice : ∀ t ∈ Icc (0 : ℝ) T,
      ContinuousOn (fun s ↦ hW.graphOp t s (g s)) (Icc (0 : ℝ) t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ s in Ioc (0 : ℝ) t, W t s (graphInclL (A 0) (g s)) =
      ∫ τ in Ioc (0 : ℝ) t,
        (Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) + graphInclL (A 0) (g τ)) := by
  let _inst : CompleteSpace (GraphSpace (A 0)) := GraphSpace.completeSpace_of_isClosed hA₀
  let f : ℝ → H := fun s ↦ graphInclL (A 0) (g s)
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
      W t s (f s) = f s + ∫ τ in Ioc s t, Aop τ (hW.graphOp τ s (g s)) := by
    intro s hs
    have hcont_τ : ContinuousOn (fun τ ↦ Aop τ (hW.graphOp τ s (g s))) (Icc s t) :=
      hAop_WZ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hτ ↦ ⟨hs.1.le, hτ.1, hτ.2.trans ht.2⟩
    have hcont_w : ContinuousOn (fun r ↦ W r s (f s)) (Icc s t) :=
      (hW.strong_continuousOn _).comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hs.1.le, hr.1, hr.2.trans ht.2⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.2 hcont_w
      (fun τ hτ ↦ by
        have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hs.1.le.trans hτ.1.le, hτ.2.le.trans ht.2⟩
        rw [hAop_eq τ hτT]
        exact hasDerivWithinAt_Ioi_of_Icc ⟨hτ.1.le, hτ.2.trans_le ht.2⟩
          (hW.hasDerivWithinAt_right (g s) hs.1.le (hs.2.trans ht.2) ⟨hτ.1.le, hτT.2⟩))
      (hcont_τ.mono (by rw [uIcc_of_le hs.2])).intervalIntegrable
    rw [intervalIntegral.integral_of_le hs.2, hW.id_on_diag_apply ⟨hs.1.le, hs.2.trans ht.2⟩] at h
    rw [h]; abel
  let K : ℝ → ℝ → H := fun τ s ↦
    (evolutionSimplex t).indicator (fun p ↦ Aop p.1 (hW.graphOp p.1 p.2 (g p.2))) (τ, s)
  have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioc (0 : ℝ) t)).prod
      (volume.restrict (Ioc (0 : ℝ) t))) := by
    have hmeas_S : MeasurableSet (evolutionSimplex t) :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
    have hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ Aop p.1 (hW.graphOp p.1 p.2 (g p.2)))
        (evolutionSimplex t) :=
      hAop_WZ_cont.mono fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans ht.2⟩
    have hK_sm : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
      change AEStronglyMeasurable
        ((evolutionSimplex t).indicator fun p ↦ Aop p.1 (hW.graphOp p.1 p.2 (g p.2))) _
      rw [aestronglyMeasurable_indicator_iff hmeas_S]
      exact hcont_t.aestronglyMeasurable_of_isCompact (isCompact_evolutionSimplex t) hmeas_S
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_evolutionSimplex t).exists_isMaxOn
      ⟨(0, 0), le_rfl, le_rfl, ht.1⟩ hcont_t.norm
    have _hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const ‖Aop p₀.1 (hW.graphOp p₀.1 p₀.2 (g p₀.2))‖).mono' hK_sm
      (ae_of_all _ fun p ↦ ?_)
    change ‖(evolutionSimplex t).indicator (fun q ↦ Aop q.1 (hW.graphOp q.1 q.2 (g q.2))) p‖ ≤ _
    by_cases hp : p ∈ evolutionSimplex t
    · simp only [Set.indicator_of_mem hp]; exact hp₀ hp
    · simp only [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  have hLHS : ∀ τ ∈ Ioc (0 : ℝ) t,
      ∫ s in Ioc (0 : ℝ) t, K τ s = Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) := by
    intro τ hτ
    have hint_s : IntegrableOn (fun s ↦ hW.graphOp τ s (g s)) (Ioc (0 : ℝ) τ) volume :=
      ((hWZ_g_slice τ ⟨hτ.1.le, hτ.2.trans ht.2⟩).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← (Aop τ).integral_comp_comm hint_s]
    have hset : EqOn (fun s ↦ K τ s)
        ((Ioc (0 : ℝ) τ).indicator (fun s ↦ Aop τ (hW.graphOp τ s (g s)))) (Ioc (0 : ℝ) t) := by
      intro s hs
      by_cases hst : s ≤ τ
      · simp [K, show (τ, s) ∈ evolutionSimplex t from ⟨hs.1.le, hst, hτ.2⟩,
          show s ∈ Ioc (0 : ℝ) τ from ⟨hs.1, hst⟩]
      · simp [K, show (τ, s) ∉ evolutionSimplex t from fun h ↦ hst h.2.1,
          show s ∉ Ioc (0 : ℝ) τ from fun h ↦ hst h.2]
    rw [setIntegral_congr_fun measurableSet_Ioc hset, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right hτ.2)]
  have hRHS : ∀ s ∈ Ioc (0 : ℝ) t,
      ∫ τ in Ioc (0 : ℝ) t, K τ s = ∫ τ in Ioc s t, Aop τ (hW.graphOp τ s (g s)) := by
    intro s hs
    have hset : (fun τ ↦ K τ s) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
        ((Ioc s t).indicator (fun τ ↦ Aop τ (hW.graphOp τ s (g s)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_singleton_restrict s] with τ hτ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [K, show (τ, s) ∉ evolutionSimplex t from fun h ↦ not_le.mpr hlt h.2.1,
          show τ ∉ Ioc s t from fun h ↦ not_le.mpr hlt h.1.le]
      · simp [K, show (τ, s) ∈ evolutionSimplex t from ⟨hs.1.le, hgt.le, hτ.2⟩,
          show τ ∈ Ioc s t from ⟨hgt, hτ.2⟩]
    rw [integral_congr_ae hset, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hs.1.le)]
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) t) volume :=
    (((graphInclL (A 0)).continuous.comp_continuousOn hg).integrableOn_compact
      isCompact_Icc).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hiter_int : IntegrableOn (fun s ↦ ∫ τ in Ioc s t, Aop τ (hW.graphOp τ s (g s)))
      (Ioc (0 : ℝ) t) volume :=
    (hK_int.swap.integral_prod_left).congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hRHS s hs
  have hiter_int_L : IntegrableOn
      (fun τ ↦ Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s))) (Ioc (0 : ℝ) t) volume :=
    (hK_int.integral_prod_left).congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ hLHS τ hτ
  calc ∫ s in Ioc (0 : ℝ) t, W t s (graphInclL (A 0) (g s))
      = ∫ s in Ioc (0 : ℝ) t, (f s + ∫ τ in Ioc s t, Aop τ (hW.graphOp τ s (g s))) :=
        setIntegral_congr_fun measurableSet_Ioc hpt
    _ = (∫ s in Ioc (0 : ℝ) t, f s) +
          ∫ s in Ioc (0 : ℝ) t, ∫ τ in Ioc s t, Aop τ (hW.graphOp τ s (g s)) :=
        integral_add hf_int hiter_int
    _ = (∫ τ in Ioc (0 : ℝ) t, f τ) +
          ∫ τ in Ioc (0 : ℝ) t, Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) := by
        congr 1
        rw [← setIntegral_congr_fun measurableSet_Ioc hRHS,
          ← MeasureTheory.integral_integral_swap hK_int,
          setIntegral_congr_fun measurableSet_Ioc hLHS]
    _ = ∫ τ in Ioc (0 : ℝ) t,
          (Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) + f τ) := by
        rw [add_comm, integral_add hiter_int_L hf_int]

/-- **Classical Duhamel regularity for `GraphSpace (A 0)`-valued data**: if `A` has Lipschitz
generator derivative on `[0, T]`, `z₀ : GraphSpace (A 0)`, and `g : ℝ → GraphSpace (A 0)` is
continuous on `[0, T]`, then the Duhamel curve for `u₀ = graphInclL (A 0) z₀` and
`f = graphInclL (A 0) ∘ g` is a classical solution (`IsNonautClassicalSolutionOn`). -/
theorem isNonautClassicalSolutionOn_duhamelEvolution {T C m : ℝ} {A : ℝ → H →ₗ.[ℝ] H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    {W : ℝ → ℝ → (H →L[ℝ] H)} (hW : IsKatoEvolutionFamily T A hA₀ hA hdom C m W)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom)
    (hT : 0 ≤ T) (z₀ : GraphSpace (A 0)) {g : ℝ → GraphSpace (A 0)}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    IsNonautClassicalSolutionOn T A hA₀ hA hdom (graphInclL (A 0) z₀)
      (fun t ↦ graphInclL (A 0) (g t))
      (duhamelEvolution W (graphInclL (A 0) z₀) (fun t ↦ graphInclL (A 0) (g t))) := by
  let _inst : CompleteSpace (GraphSpace (A 0)) := GraphSpace.completeSpace_of_isClosed hA₀
  let f : ℝ → H := fun t ↦ graphInclL (A 0) (g t)
  let u : ℝ → H := duhamelEvolution W (graphInclL (A 0) z₀) f
  let uz : ℝ → GraphSpace (A 0) :=
    fun t ↦ hW.graphOp t 0 z₀ + ∫ s in Ioc (0 : ℝ) t, hW.graphOp t s (g s)
  obtain ⟨MZ, hMZ_nn, hMZ⟩ := hW.exists_graphOp_norm_bound hT
  obtain ⟨L, hL_nn, hLip⟩ := hderiv.exists_opNorm_sub_le
  have hWZ_g_cont : ContinuousOn (fun p : ℝ × ℝ ↦ hW.graphOp p.1 p.2 (g p.2))
      (evolutionSimplex T) := fun p hp ↦
    tendsto_graphOp_of_mem_simplex hW hMZ hp self_mem_nhdsWithin
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) <|
      (hg p.2 ⟨hp.1, hp.2.1.trans hp.2.2⟩).tendsto.comp <|
        tendsto_nhdsWithin_iff.mpr
          ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hq ↦ ⟨hq.1, hq.2.1.trans hq.2.2⟩⟩
  have hWZ_g_slice : ∀ t ∈ Icc (0 : ℝ) T,
      ContinuousOn (fun s ↦ hW.graphOp t s (g s)) (Icc (0 : ℝ) t) := fun _ ht ↦
    hWZ_g_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨hs.1, hs.2, ht.2⟩
  have huz_cont : ContinuousOn uz (Icc (0 : ℝ) T) :=
    ContinuousOn.add
      ((hW.graphOp_continuousOn z₀).comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ ht ↦ ⟨le_rfl, ht.1, ht.2⟩)
      (continuousOn_duhamel_integral (U := hW.graphOp) hMZ_nn
        (hg.integrableOn_compact isCompact_Icc) hMZ
        (fun t ht ↦ (hWZ_g_slice t ht).aestronglyMeasurable_of_subset_isCompact isCompact_Icc
          measurableSet_Ioc Ioc_subset_Icc_self)
        (fun s t hs0 hst htT ↦
          tendsto_graphOp_of_mem_simplex hW hMZ ⟨hs0.le, hst.le, htT⟩
            (by filter_upwards [self_mem_nhdsWithin,
                  eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hst)] with r hr hsr
                exact ⟨hs0.le, hsr.le, hr.2⟩)
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds tendsto_const_nhds))
  have huz_eq : ∀ t ∈ Icc (0 : ℝ) T, graphInclL (A 0) (uz t) = u t := by
    intro t ht
    have hint_z : IntegrableOn (fun s ↦ hW.graphOp t s (g s)) (Ioc (0 : ℝ) t) volume :=
      ((hWZ_g_slice t ht).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [uz, u, duhamelEvolution, map_add, hW.graphInclL_graphOp le_rfl ht.1 ht.2 z₀]
    congr 1
    rw [← (graphInclL (A 0)).integral_comp_comm hint_z]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      hW.graphInclL_graphOp hs.1.le hs.2 ht.2 (g s)
  let Aop : ℝ → GraphSpace (A 0) →L[ℝ] H := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) T then operatorOnGraphL hA₀ (hA t ht) (hdom t ht) else 0
  have hAop_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      Aop t = operatorOnGraphL hA₀ (hA t ht) (hdom t ht) :=
    fun t ht ↦ by simp only [Aop, ht, ↓reduceDIte]
  have hAop_cont : ContinuousOn Aop (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun r hr hdist ↦ ?_⟩
    rw [dist_eq_norm, hAop_eq r hr, hAop_eq t ht]
    calc ‖operatorOnGraphL hA₀ (hA r hr) (hdom r hr) -
            operatorOnGraphL hA₀ (hA t ht) (hdom t ht)‖
        ≤ L * |r - t| := hLip t ht r hr
      _ ≤ L * (ε / (L + 1)) := by
          rw [← Real.dist_eq]; exact mul_le_mul_of_nonneg_left hdist.le hL_nn
      _ < (L + 1) * (ε / (L + 1)) := by
          nlinarith [div_pos hε (show (0 : ℝ) < L + 1 by linarith)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcont_u' : ContinuousOn (fun t ↦ Aop t (uz t) + f t) (Icc (0 : ℝ) T) :=
    (hAop_cont.clm_apply huz_cont).add ((graphInclL (A 0)).continuous.comp_continuousOn hg)
  have hAop_WZ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Aop p.1 (hW.graphOp p.1 p.2 (g p.2)))
      (evolutionSimplex T) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Aop p.1) (evolutionSimplex T) :=
      hAop_cont.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ evolutionSimplex T) ↦ ⟨hp.1.trans hp.2.1, hp.2.2⟩)
    exact h1.clm_apply hWZ_g_cont
  have hu_int : ∀ t ∈ Icc (0 : ℝ) T,
      u t = graphInclL (A 0) z₀ + ∫ τ in (0 : ℝ)..t, (Aop τ (uz τ) + f τ) := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1]
    have hcont_τ : ContinuousOn (fun τ ↦ Aop τ (hW.graphOp τ 0 z₀)) (Icc (0 : ℝ) t) :=
      (hAop_cont.mono (Icc_subset_Icc_right ht.2)).clm_apply
        ((hW.graphOp_continuousOn z₀).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hτ ↦ ⟨le_rfl, hτ.1, hτ.2.trans ht.2⟩)
    have hftc_hom : W t 0 (graphInclL (A 0) z₀) - graphInclL (A 0) z₀ =
        ∫ τ in Ioc (0 : ℝ) t, Aop τ (hW.graphOp τ 0 z₀) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        ((hW.strong_continuousOn _).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hr ↦ ⟨le_rfl, hr.1, hr.2.trans ht.2⟩)
        (fun τ hτ ↦ by
          have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
          rw [hAop_eq τ hτT]
          exact hasDerivWithinAt_Ioi_of_Icc ⟨hτ.1.le, hτ.2.trans_le ht.2⟩
            (hW.hasDerivWithinAt_right z₀ le_rfl hT hτT))
        (hcont_τ.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      dsimp only [Function.comp_def, id_eq] at h
      rw [intervalIntegral.integral_of_le ht.1, hW.id_on_diag_apply ⟨le_rfl, hT⟩] at h
      exact h.symm
    have hint1 : IntegrableOn (fun τ ↦ Aop τ (hW.graphOp τ 0 z₀)) (Ioc (0 : ℝ) t) volume :=
      (hcont_τ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn
        (fun τ ↦ Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) + f τ)
        (Ioc (0 : ℝ) t) volume :=
      ((((hcont_u'.mono (Icc_subset_Icc_right ht.2)).sub hcont_τ).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun τ _ ↦ by simp only [Pi.sub_apply, uz, map_add]; abel) measurableSet_Ioc
    have hsum : (∫ τ in Ioc (0 : ℝ) t, Aop τ (hW.graphOp τ 0 z₀)) +
        (∫ τ in Ioc (0 : ℝ) t,
          (Aop τ (∫ s in Ioc (0 : ℝ) τ, hW.graphOp τ s (g s)) + f τ)) =
        ∫ τ in Ioc (0 : ℝ) t, (Aop τ (uz τ) + f τ) := by
      rw [← integral_add hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by simp only [uz, map_add]; abel
    change W t 0 (graphInclL (A 0) z₀) + ∫ s in Ioc (0 : ℝ) t, W t s (f s) = _
    rw [duhamel_integral_eq_iterated_Aop hW hg Aop hAop_eq hAop_WZ_cont hWZ_g_slice ht,
      ← hsum, ← hftc_hom]
    abel
  let u'Ext : ℝ → H := fun r ↦ let p : ℝ := (Set.projIcc (0 : ℝ) T hT r : ℝ); Aop p (uz p) + f p
  have hu'Ext_cont : Continuous u'Ext :=
    hcont_u'.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun r ↦
      (Set.projIcc (0 : ℝ) T hT r).property
  refine ⟨?_, uz, huz_cont, huz_eq, fun t ↦ Aop t (uz t) + f t, hcont_u', fun t ht ↦ ?_⟩
  · simp [duhamelEvolution_zero, hW.id_on_diag_apply ⟨le_rfl, hT⟩]
  · refine ⟨?_, by dsimp only; rw [hAop_eq t ht]⟩
    have hprim : HasDerivAt (fun r ↦ graphInclL (A 0) z₀ + ∫ τ in (0 : ℝ)..r, u'Ext τ)
        (u'Ext t) t :=
      ((hasDerivAt_const t (graphInclL (A 0) z₀)).add
        (intervalIntegral.integral_hasDerivAt_right (hu'Ext_cont.intervalIntegrable 0 t)
          (hu'Ext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
          hu'Ext_cont.continuousAt)).congr_deriv (zero_add _)
    have hval_t : u'Ext t = Aop t (uz t) + f t := by
      simp only [u'Ext, Set.projIcc_of_mem hT ht]
    rw [hval_t] at hprim
    have heq_Icc : EqOn u (fun r ↦ graphInclL (A 0) z₀ + ∫ τ in (0 : ℝ)..r, u'Ext τ)
        (Icc (0 : ℝ) T) := by
      intro r hr
      rw [hu_int r hr]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hr.1] at hτ
      have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans hr.2⟩
      simp only [u'Ext, Set.projIcc_of_mem hT hτT]
    exact hprim.hasDerivWithinAt.congr heq_Icc (heq_Icc ht)

/-! ### 8. Hypothesis Sharpness for the Growth Exponent -/

/-- **Sharpness of the stability growth exponent `m`**: on any nontrivial Hilbert space `H`, for
the constant bounded generator `A(t) = m₀ • id_H`, if `m < m₀`, then for any `C ≥ 1` there exists
`T > 0` such that no operator family `W` satisfies `IsKatoEvolutionFamily T A ... C m W`. -/
theorem not_exists_isKatoEvolutionFamily_of_lt_growth [Nontrivial H]
    {m₀ m C : ℝ} (hm : m < m₀) (hC : 1 ≤ C) :
    ∃ T > 0, ¬ ∃ W : ℝ → ℝ → (H →L[ℝ] H),
      IsKatoEvolutionFamily T
        (fun _ ↦ ((m₀ • ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤)
        (by
          rw [← StronglyContinuousSemigroup.ofBounded_generator]
          exact (StronglyContinuousSemigroup.ofBounded
            (m₀ • ContinuousLinearMap.id ℝ H)).isClosed_generator)
        (fun _ _ ↦ by
          rw [← StronglyContinuousSemigroup.ofBounded_generator]
          exact (StronglyContinuousSemigroup.ofBounded
            (m₀ • ContinuousLinearMap.id ℝ H)).isClosed_generator)
        (fun _ _ ↦ rfl) C m W := by
  let S₀ : StronglyContinuousSemigroup H :=
    StronglyContinuousSemigroup.ofBounded (m₀ • ContinuousLinearMap.id ℝ H)
  have hgen : S₀.generator =
      ((m₀ • ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ :=
    StronglyContinuousSemigroup.ofBounded_generator _
  have hdiff : 0 < m₀ - m := sub_pos.mpr hm
  let T : ℝ := (Real.log C + 1) / (m₀ - m)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlog_nn : 0 ≤ Real.log C := Real.log_nonneg hC
  have hT_pos : 0 < T := div_pos (by linarith) hdiff
  refine ⟨T, hT_pos, ?_⟩
  rintro ⟨W, hW⟩
  obtain ⟨C₀, m₁, hW₀⟩ := exists_isKatoEvolutionFamily_const T S₀
  have hW' : IsKatoEvolutionFamily T (fun _ ↦ S₀.generator) S₀.isClosed_generator
      (fun _ _ ↦ S₀.isClosed_generator) (fun _ _ ↦ rfl) C m W := by
    simpa only [hgen] using hW
  have huniq : W T 0 = S₀.realOperator (T - 0) :=
    hW'.unique (by rw [S₀.generator_domain]; exact S₀.dense_domain) hW₀ le_rfl hT_pos.le le_rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hS_val : S₀.realOperator T x = Real.exp (m₀ * T) • x := by
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ hT_pos.le]
    have hsmul : T • (m₀ • ContinuousLinearMap.id ℝ H) = algebraMap ℝ (H →L[ℝ] H) (m₀ * T) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm, ContinuousLinearMap.one_def]
    rw [hsmul, ← NormedSpace.algebraMap_exp_comm (𝔸 := H →L[ℝ] H),
      Algebra.algebraMap_eq_smul_one, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Real.exp_eq_exp_ℝ]
  have hnorm_eq : ‖W T 0 x‖ = Real.exp (m₀ * T) * ‖x‖ := by
    rw [huniq, sub_zero, hS_val, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm_le : ‖W T 0 x‖ ≤ C * Real.exp (m * T) * ‖x‖ := by
    have := hW'.norm_le le_rfl hT_pos.le le_rfl
    rw [sub_zero] at this
    exact ((W T 0).le_opNorm x).trans (mul_le_mul_of_nonneg_right this (norm_nonneg x))
  rw [hnorm_eq] at hnorm_le
  have hexp_le : Real.exp (m₀ * T) ≤ C * Real.exp (m * T) :=
    le_of_mul_le_mul_right hnorm_le (norm_pos_iff.mpr hx)
  have hexp_gt : C * Real.exp (m * T) < Real.exp (m₀ * T) := by
    rw [← Real.exp_log hC_pos, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr <| by linarith [mul_div_cancel₀ (Real.log C + 1) hdiff.ne']
  exact not_lt_of_ge hexp_le hexp_gt

end CompleteEvolution

end LinearEvolution

end
