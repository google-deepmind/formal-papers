module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.FockSpace.Toeplitz

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted Composition Operators and Complex Symmetry on the Bargmann–Fock Space

This module develops bounded weighted composition operators $W_{\psi, \varphi} h = \psi \cdot
(h \circ \varphi)$ and affine-exponential conjugations on the planar Bargmann–Fock Hilbert space
`Complex.BargmannFockSpace α` for arbitrary `α > 0`, culminating in the Hai–Khoi characterization
of $C$-symmetric weighted composition operators and their affine-exponential eigenfunctions:

1. **Weighted composition symbols and closed-graph boundedness**: the symbol predicate
   `Complex.IsFockWeightedCompSymbol`, operator construction `Complex.fockWeightedComp` via
   `ContinuousLinearMap.ofSeqClosedGraph`, operator predicate `Complex.IsFockWeightedCompOp`,
   reproducing-kernel adjoints, composition laws, pointwise growth bounds on symbols, and the
   exact characterization of bounded affine-exponential symbols
   (`Complex.isFockWeightedCompSymbol_affine_exp_iff`).
2. **Affine-exponential conjugations on `BargmannFockSpace α`**: admissible parameters
   `Complex.IsFockConjParams`, the antiunitary involution `Complex.fockConj` constructed via
   Lebesgue area preservation, its `IsConjugation` verification, and its explicit action on
   reproducing kernels `Complex.fockKernel`.
3. **Hai–Khoi characterization and eigenfunctions**: the exact characterization
   `Complex.isCSymmetric_fockConj_fockWeightedComp_iff` of when `fockWeightedComp α ψ φ hψφ` is
   `fockConj α hp`-symmetric, polynomial-exponential eigenvectors `Complex.fockAffineEigenvec`
   with explicit eigenvalues, and nontrivial concrete positive and negative witnesses.

## Main declarations

- `Complex.IsFockWeightedCompSymbol`, `Complex.isFockWeightedCompSymbol_def`,
  `Complex.isFockWeightedCompSymbol_iff`, `Complex.fockWeightedComp`,
  `Complex.fockWeightedComp_apply`, `Complex.fockWeightedComp_congr`,
  `Complex.fockWeightedComp_id`, `Complex.fockWeightedComp_const_zero`,
  `Complex.IsFockWeightedCompOp`, `Complex.isFockWeightedCompOp_def`,
  `Complex.isFockWeightedCompOp_iff`, `Complex.isFockWeightedCompOp_fockWeightedComp`,
  `Complex.eq_fockWeightedComp_of_isFockWeightedCompOp`,
  `Complex.isFockWeightedCompSymbol_of_isFockWeightedCompOp`,
  `Complex.adjoint_fockWeightedComp_fockKernel`,
  `Complex.adjoint_fockWeightedComp_fockKernel_apply`,
  `Complex.isFockWeightedCompSymbol_comp`, `Complex.fockWeightedComp_comp`,
  `Complex.norm_mul_exp_le_of_isFockWeightedCompSymbol`,
  `Complex.isFockWeightedCompSymbol_affine_exp`,
  `Complex.isFockWeightedCompSymbol_affine_exp_iff`.
- `Complex.IsFockConjParams`, `Complex.isFockConjParams_def`,
  `Complex.isFockConjParams_iff`, `Complex.fockConj`, `Complex.fockConj_apply`,
  `Complex.isConjugation_fockConj`, `Complex.fockConj_fockKernel`.
- `PaperLib.InnerProductSpace.IsConjugation.isCSymmetric_fock_iff_intertwine_fockKernel`,
  `Complex.isCSymmetric_fockConj_fockWeightedComp_iff`, `Complex.fockAffineEigenvec`,
  `Complex.fockAffineEigenvec_apply`, `Complex.fockAffineEigenvec_ne_zero`,
  `Complex.fockWeightedComp_fockAffineEigenvec`,
  `Complex.exists_nontrivial_fockConj_and_isCSymmetric_weightedComp`.

## References

* Aakriti Sharma, *Commutants of complex symmetric weighted composition operators on Fock
  space*, arXiv:2606.25544 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate

namespace Complex

/-! ### 1. Weighted Composition Operators on `BargmannFockSpace α` -/

section WeightedCompositionOperators

/-- Admissibility predicate for a weighted composition symbol pair `(ψ, φ)` on
`BargmannFockSpace α`: `ψ` and `φ` are entire, and `z ↦ ψ z * h (φ z)` lies in
`L²(ℂ, gaussianPlanarMeasure α)` for every `h : BargmannFockSpace α`. -/
def IsFockWeightedCompSymbol (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
    ∀ h : BargmannFockSpace α, MemLp (fun z : ℂ ↦ ψ z * h (φ z)) 2 (gaussianPlanarMeasure α)

/-- Definitional unfolding of `Complex.IsFockWeightedCompSymbol`. -/
theorem isFockWeightedCompSymbol_def (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ) :
    IsFockWeightedCompSymbol α ψ φ ↔
      Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
        ∀ h : BargmannFockSpace α,
          MemLp (fun z : ℂ ↦ ψ z * h (φ z)) 2 (gaussianPlanarMeasure α) := Iff.rfl

/-- Membership characterization for `Complex.IsFockWeightedCompSymbol`. -/
@[simp, grind =]
theorem isFockWeightedCompSymbol_iff (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ) :
    IsFockWeightedCompSymbol α ψ φ ↔
      Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
        ∀ h : BargmannFockSpace α,
          MemLp (fun z : ℂ ↦ ψ z * h (φ z)) 2 (gaussianPlanarMeasure α) := Iff.rfl

/-- Pointwise congruence transfers `Complex.IsFockWeightedCompSymbol`. -/
theorem isFockWeightedCompSymbol_congr {α : ℝ} [Fact (0 < α)] {ψ₁ φ₁ ψ₂ φ₂ : ℂ → ℂ}
    (hψ : ∀ z, ψ₁ z = ψ₂ z) (hφ : ∀ z, φ₁ z = φ₂ z)
    (h₁ : IsFockWeightedCompSymbol α ψ₁ φ₁) :
    IsFockWeightedCompSymbol α ψ₂ φ₂ := by
  have heqψ : ψ₁ = ψ₂ := funext hψ
  have heqφ : φ₁ = φ₂ := funext hφ
  subst heqψ heqφ
  exact h₁

/-- The identity pair `(1, id)` is a Fock weighted composition symbol. -/
theorem isFockWeightedCompSymbol_id (α : ℝ) [Fact (0 < α)] :
    IsFockWeightedCompSymbol α (fun _ ↦ 1) id := by
  refine ⟨differentiable_const 1, differentiable_id, fun h ↦ ?_⟩
  simpa only [one_mul, id_eq] using h.memLp

/-- The zero weight `(0, φ)` is a Fock weighted composition symbol for every entire `φ`. -/
theorem isFockWeightedCompSymbol_zero_left {α : ℝ} [Fact (0 < α)] {φ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) :
    IsFockWeightedCompSymbol α (fun _ ↦ 0) φ := by
  refine ⟨differentiable_const 0, hφ, fun _ ↦ ?_⟩
  simp [zero_mul]

/-- The bounded weighted composition operator $W_{\psi, \varphi} h(z) = \psi(z) h(\varphi(z))$
on `BargmannFockSpace α`, constructed via the closed graph theorem. -/
def fockWeightedComp (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ)
    (hψφ : IsFockWeightedCompSymbol α ψ φ) :
    BargmannFockSpace α →L[ℂ] BargmannFockSpace α :=
  let g : BargmannFockSpace α →ₗ[ℂ] BargmannFockSpace α :=
    { toFun := fun h ↦
        BargmannFockSpace.ofEntire (hψφ.1.mul (h.differentiable.comp hψφ.2.1)) (hψφ.2.2 h)
      map_add' := fun h₁ h₂ ↦ by
        ext z
        simp [mul_add]
      map_smul' := fun c h ↦ by
        ext z
        simp [mul_left_comm] }
  ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hx hy ↦ by
    ext z
    have hyz : Tendsto (fun n ↦ g (u n) z) atTop (𝓝 (y z)) :=
      ((RKHS.continuous_eval_const z).tendsto y).comp hy
    have hxz : Tendsto (fun n ↦ ψ z * u n (φ z)) atTop (𝓝 (ψ z * x (φ z))) :=
      tendsto_const_nhds.mul (((RKHS.continuous_eval_const (φ z)).tendsto x).comp hx)
    have heq : (fun n ↦ g (u n) z) = fun n ↦ ψ z * u n (φ z) := by
      ext n
      simp [g]
    rw [heq] at hyz
    have hgx : g x z = ψ z * x (φ z) := by simp [g]
    rw [hgx]
    exact tendsto_nhds_unique hyz hxz

/-- Pointwise evaluation of `Complex.fockWeightedComp`. -/
@[simp, grind =]
theorem fockWeightedComp_apply {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) (h : BargmannFockSpace α) (z : ℂ) :
    fockWeightedComp α ψ φ hψφ h z = ψ z * h (φ z) := by
  simp [fockWeightedComp]

/-- Extensionality of `Complex.fockWeightedComp` under pointwise equality of symbols. -/
theorem fockWeightedComp_congr {α : ℝ} [Fact (0 < α)] {ψ₁ φ₁ ψ₂ φ₂ : ℂ → ℂ}
    (hψ : ∀ z, ψ₁ z = ψ₂ z) (hφ : ∀ z, φ₁ z = φ₂ z)
    (h₁ : IsFockWeightedCompSymbol α ψ₁ φ₁) (h₂ : IsFockWeightedCompSymbol α ψ₂ φ₂) :
    fockWeightedComp α ψ₁ φ₁ h₁ = fockWeightedComp α ψ₂ φ₂ h₂ := by
  ext h z
  simp [hψ z, hφ z]

/-- The weighted composition operator with weight `1` and symbol `id` is the identity operator. -/
@[simp]
theorem fockWeightedComp_id {α : ℝ} [Fact (0 < α)]
    (h1id : IsFockWeightedCompSymbol α (fun _ ↦ 1) id := isFockWeightedCompSymbol_id α) :
    fockWeightedComp α (fun _ ↦ 1) id h1id = ContinuousLinearMap.id ℂ (BargmannFockSpace α) := by
  ext h z
  simp

/-- Any weighted composition operator with zero weight vanishes. -/
@[simp]
theorem fockWeightedComp_const_zero {α : ℝ} [Fact (0 < α)] {φ : ℂ → ℂ}
    (h0φ : IsFockWeightedCompSymbol α (fun _ ↦ 0) φ) :
    fockWeightedComp α (fun _ ↦ 0) φ h0φ = 0 := by
  ext h z
  simp

/-- Predicate characterizing when a bounded linear operator `T` on `BargmannFockSpace α` is the
weighted composition operator with entire weight `ψ` and entire composition symbol `φ`. -/
def IsFockWeightedCompOp (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ)
    (T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α) : Prop :=
  Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
    ∀ (h : BargmannFockSpace α) (z : ℂ), T h z = ψ z * h (φ z)

/-- Definitional unfolding of `Complex.IsFockWeightedCompOp`. -/
theorem isFockWeightedCompOp_def (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ)
    (T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α) :
    IsFockWeightedCompOp α ψ φ T ↔
      Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
        ∀ (h : BargmannFockSpace α) (z : ℂ), T h z = ψ z * h (φ z) := Iff.rfl

/-- Characterization of `Complex.IsFockWeightedCompOp`. -/
@[simp, grind =]
theorem isFockWeightedCompOp_iff (α : ℝ) [Fact (0 < α)] (ψ φ : ℂ → ℂ)
    (T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α) :
    IsFockWeightedCompOp α ψ φ T ↔
      Differentiable ℂ ψ ∧ Differentiable ℂ φ ∧
        ∀ (h : BargmannFockSpace α) (z : ℂ), T h z = ψ z * h (φ z) := Iff.rfl

/-- `fockWeightedComp α ψ φ hψφ` satisfies `IsFockWeightedCompOp α ψ φ`. -/
theorem isFockWeightedCompOp_fockWeightedComp {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) :
    IsFockWeightedCompOp α ψ φ (fockWeightedComp α ψ φ hψφ) :=
  ⟨hψφ.1, hψφ.2.1, fun h z ↦ fockWeightedComp_apply hψφ h z⟩

/-- Any operator satisfying `IsFockWeightedCompOp α ψ φ T` has admissible symbols
`IsFockWeightedCompSymbol α ψ φ`. -/
theorem isFockWeightedCompSymbol_of_isFockWeightedCompOp {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    {T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α} (hT : IsFockWeightedCompOp α ψ φ T) :
    IsFockWeightedCompSymbol α ψ φ := by
  refine ⟨hT.1, hT.2.1, fun h ↦ ?_⟩
  have heq : (fun z : ℂ ↦ ψ z * h (φ z)) = (T h : ℂ → ℂ) := by
    ext z
    exact (hT.2.2 h z).symm
  rw [heq]
  exact (T h).memLp

/-- Uniqueness: any operator satisfying `IsFockWeightedCompOp α ψ φ T` equals
`fockWeightedComp α ψ φ`. -/
theorem eq_fockWeightedComp_of_isFockWeightedCompOp {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    {T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α} (hT : IsFockWeightedCompOp α ψ φ T) :
    T = fockWeightedComp α ψ φ (isFockWeightedCompSymbol_of_isFockWeightedCompOp hT) := by
  ext h z
  rw [hT.2.2 h z, fockWeightedComp_apply]

/-- Adjoint action of a Fock weighted composition operator on reproducing kernels:
`W_{ψ, φ}^* K_w = conj (ψ w) • K_{φ w}`. -/
@[simp]
theorem adjoint_fockWeightedComp_fockKernel {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) (w : ℂ) :
    (fockWeightedComp α ψ φ hψφ).adjoint (fockKernel α w) = conj (ψ w) • fockKernel α (φ w) := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fockKernel_left, fockWeightedComp_apply,
    inner_smul_left, inner_fockKernel_left, RCLike.conj_conj]

/-- Pointwise evaluation of `(fockWeightedComp α ψ φ hψφ).adjoint (fockKernel α w)`. -/
@[grind =]
theorem adjoint_fockWeightedComp_fockKernel_apply {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) (w z : ℂ) :
    (fockWeightedComp α ψ φ hψφ).adjoint (fockKernel α w) z =
      conj (ψ w) * Complex.exp ((α : ℂ) * conj (φ w) * z) := by
  rw [adjoint_fockWeightedComp_fockKernel, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    fockKernel_apply]

/-- Composition of two admissible Fock weighted composition symbol pairs is again admissible. -/
theorem isFockWeightedCompSymbol_comp {α : ℝ} [Fact (0 < α)] {f g ψ φ : ℂ → ℂ}
    (hfg : IsFockWeightedCompSymbol α f g) (hψφ : IsFockWeightedCompSymbol α ψ φ) :
    IsFockWeightedCompSymbol α (fun z ↦ f z * ψ (g z)) (φ ∘ g) := by
  refine ⟨hfg.1.mul (hψφ.1.comp hfg.2.1), hψφ.2.1.comp hfg.2.1, fun h ↦ ?_⟩
  let u : BargmannFockSpace α := fockWeightedComp α f g hfg (fockWeightedComp α ψ φ hψφ h)
  have heq : (fun z : ℂ ↦ (f z * ψ (g z)) * h ((φ ∘ g) z)) = (u : ℂ → ℂ) := by
    ext z
    simp [u, mul_assoc]
  rw [heq]
  exact u.memLp

/-- Composition law for Fock weighted composition operators:
$W_{f, g} \circ W_{\psi, \varphi} = W_{f \cdot (\psi \circ g),\, \varphi \circ g}$. -/
theorem fockWeightedComp_comp {α : ℝ} [Fact (0 < α)] {f g ψ φ : ℂ → ℂ}
    (hfg : IsFockWeightedCompSymbol α f g) (hψφ : IsFockWeightedCompSymbol α ψ φ) :
    (fockWeightedComp α f g hfg).comp (fockWeightedComp α ψ φ hψφ) =
      fockWeightedComp α (fun z ↦ f z * ψ (g z)) (φ ∘ g)
        (isFockWeightedCompSymbol_comp hfg hψφ) := by
  ext h z
  simp [mul_assoc]

/-- Fundamental reproducing-kernel norm inequality for a bounded weighted composition operator:
`‖ψ w‖ * exp (α / 2 * ‖φ w‖ ^ 2) ≤ ‖W_{ψ, φ}‖ * exp (α / 2 * ‖w‖ ^ 2)`. -/
theorem norm_mul_exp_le_of_isFockWeightedCompSymbol {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) (w : ℂ) :
    ‖ψ w‖ * Real.exp (α / 2 * ‖φ w‖ ^ 2) ≤
      ‖fockWeightedComp α ψ φ hψφ‖ * Real.exp (α / 2 * ‖w‖ ^ 2) := by
  have hle : ‖(fockWeightedComp α ψ φ hψφ).adjoint (fockKernel α w)‖ ≤
      ‖(fockWeightedComp α ψ φ hψφ).adjoint‖ * ‖fockKernel α w‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [adjoint_fockWeightedComp_fockKernel, norm_smul, RingHomIsometric.norm_map,
    norm_fockKernel, norm_fockKernel, ContinuousLinearMap.adjoint.norm_map] at hle
  exact hle

/-! ### 2. Boundedness of Affine-Exponential Symbols -/

private def mulLinearIsometryEquiv (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := a * z
  invFun z := conj a * z
  map_add' z w := mul_add a z w
  map_smul' r z := by
    change a * ((r : ℂ) * z) = (r : ℂ) * (a * z)
    ring
  left_inv z := by
    have hca : conj a * a = 1 := by
      rw [Complex.conj_mul', ha]
      simp
    calc conj a * (a * z) = (conj a * a) * z := by ring
      _ = z := by rw [hca, one_mul]
  right_inv z := by
    have hac : a * conj a = 1 := by
      rw [Complex.mul_conj', ha]
      simp
    calc a * (conj a * z) = (a * conj a) * z := by ring
      _ = z := by rw [hac, one_mul]
  norm_map' z := by change ‖a * z‖ = ‖z‖; rw [norm_mul, ha, one_mul]

private lemma measurePreserving_affine_unit (A B : ℂ) (hA : ‖A‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ A * z + B) volume volume :=
  (measurePreserving_add_right volume B).comp (mulLinearIsometryEquiv A hA).measurePreserving

private lemma integrable_exp_neg_mul_norm_sq {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℂ ↦ Real.exp (-δ * ‖z‖ ^ 2)) volume := by
  have hbase : Integrable (fun z : ℂ ↦ (δ / π) * Real.exp (-δ * ‖z‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hδ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hδ 0)
  refine (hbase.const_mul (π / δ)).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  field_simp [hδ.ne', Real.pi_pos.ne']

private lemma isFockWeightedCompSymbol_affine_exp_of_norm_lt_one {α : ℝ} [hα : Fact (0 < α)]
    {A B C D : ℂ} (hA : ‖A‖ < 1) :
    IsFockWeightedCompSymbol α (fun z ↦ C * Complex.exp (D * z)) (fun z ↦ A * z + B) := by
  have hpos : 0 < α := hα.out
  refine ⟨by fun_prop, by fun_prop, fun h ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ C * Complex.exp (D * z) * h (A * z + B))
      (gaussianPlanarMeasure α) := by
    have hc : Continuous (fun z : ℂ ↦ C * Complex.exp (D * z) * h (A * z + B)) := by
      have hh : Continuous (h : ℂ → ℂ) := h.continuous
      fun_prop
    exact hc.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_gaussianPlanarMeasure_iff hpos.le]
  have hA2 : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
  let δ : ℝ := α * (1 - ‖A‖ ^ 2)
  have hδ : 0 < δ := mul_pos hpos (sub_pos.mpr hA2)
  have hc : 0 < δ / 2 := half_pos hδ
  let R : ℝ := 2 * ‖D‖ + 2 * α * ‖A‖ * ‖B‖
  let K : ℝ := (α / π) * ‖C‖ ^ 2 * ‖h‖ ^ 2 * Real.exp (α * ‖B‖ ^ 2) *
    Real.exp (R ^ 2 / (4 * (δ / 2)))
  have hint : Integrable (fun z : ℂ ↦ K * Real.exp (-(δ / 2) * ‖z‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq hc).const_mul K
  have hcont_lhs : Continuous (fun z : ℂ ↦
      ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) •
        ‖C * Complex.exp (D * z) * h (A * z + B)‖ ^ 2) := by
    have hh : Continuous (h : ℂ → ℂ) := h.continuous
    fun_prop
  refine hint.mono' hcont_lhs.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hh_norm : ‖h (A * z + B)‖ ^ 2 ≤ ‖h‖ ^ 2 * Real.exp (α * ‖A * z + B‖ ^ 2) := by
    have hle := h.norm_apply_le (A * z + B)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsq
    calc ‖h (A * z + B)‖ ^ 2
        ≤ Real.exp (2 * (α / 2 * ‖A * z + B‖ ^ 2)) * ‖h‖ ^ 2 := hsq
      _ = ‖h‖ ^ 2 * Real.exp (α * ‖A * z + B‖ ^ 2) := by ring_nf
  have hAzB_sq : ‖A * z + B‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖z‖ ^ 2 + 2 * ‖A‖ * ‖B‖ * ‖z‖ + ‖B‖ ^ 2 := by
    have htr : ‖A * z + B‖ ≤ ‖A‖ * ‖z‖ + ‖B‖ :=
      (norm_add_le (A * z) B).trans (by rw [norm_mul])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith
  have hexp_D : ‖Complex.exp (D * z)‖ ^ 2 ≤ Real.exp (2 * ‖D‖ * ‖z‖) := by
    rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, Real.exp_le_exp]
    have hre : (D * z).re ≤ ‖D‖ * ‖z‖ := (Complex.re_le_norm (D * z)).trans (by rw [norm_mul])
    linarith
  have hR_young : Real.exp (R * ‖z‖) ≤
      Real.exp (R ^ 2 / (4 * (δ / 2))) * Real.exp ((δ / 2) * ‖z‖ ^ 2) :=
    exp_mul_norm_le_exp_sq hc R z
  have hexp_prod : Real.exp (-α * ‖z‖ ^ 2) * Real.exp (2 * ‖D‖ * ‖z‖) *
      Real.exp (α * (‖A‖ ^ 2 * ‖z‖ ^ 2 + 2 * ‖A‖ * ‖B‖ * ‖z‖ + ‖B‖ ^ 2)) =
      Real.exp (α * ‖B‖ ^ 2) * Real.exp (-δ * ‖z‖ ^ 2) * Real.exp (R * ‖z‖) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [δ, R]
    ring
  have hcomb : Real.exp (-δ * ‖z‖ ^ 2) *
      (Real.exp (R ^ 2 / (4 * (δ / 2))) * Real.exp ((δ / 2) * ‖z‖ ^ 2)) =
      Real.exp (R ^ 2 / (4 * (δ / 2))) * Real.exp (-(δ / 2) * ‖z‖ ^ 2) := by
    rw [← mul_assoc, mul_comm (Real.exp (-δ * ‖z‖ ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc (α / π) * Real.exp (-α * ‖z‖ ^ 2) * ‖C * Complex.exp (D * z) * h (A * z + B)‖ ^ 2
      = (α / π) * Real.exp (-α * ‖z‖ ^ 2) *
          (‖C‖ ^ 2 * ‖Complex.exp (D * z)‖ ^ 2 * ‖h (A * z + B)‖ ^ 2) := by
        rw [norm_mul, norm_mul, mul_pow, mul_pow]
    _ ≤ (α / π) * Real.exp (-α * ‖z‖ ^ 2) *
          (‖C‖ ^ 2 * Real.exp (2 * ‖D‖ * ‖z‖) *
            (‖h‖ ^ 2 *
              Real.exp (α * (‖A‖ ^ 2 * ‖z‖ ^ 2 + 2 * ‖A‖ * ‖B‖ * ‖z‖ + ‖B‖ ^ 2)))) := by
        gcongr
        exact hh_norm.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAzB_sq hpos.le)) (sq_nonneg _))
    _ = (α / π) * ‖C‖ ^ 2 * ‖h‖ ^ 2 *
          (Real.exp (-α * ‖z‖ ^ 2) * Real.exp (2 * ‖D‖ * ‖z‖) *
            Real.exp (α * (‖A‖ ^ 2 * ‖z‖ ^ 2 + 2 * ‖A‖ * ‖B‖ * ‖z‖ + ‖B‖ ^ 2))) := by ring
    _ = (α / π) * ‖C‖ ^ 2 * ‖h‖ ^ 2 * Real.exp (α * ‖B‖ ^ 2) *
          (Real.exp (-δ * ‖z‖ ^ 2) * Real.exp (R * ‖z‖)) := by rw [hexp_prod]; ring
    _ ≤ (α / π) * ‖C‖ ^ 2 * ‖h‖ ^ 2 * Real.exp (α * ‖B‖ ^ 2) *
          (Real.exp (-δ * ‖z‖ ^ 2) *
            (Real.exp (R ^ 2 / (4 * (δ / 2))) * Real.exp ((δ / 2) * ‖z‖ ^ 2))) := by gcongr
    _ = K * Real.exp (-(δ / 2) * ‖z‖ ^ 2) := by rw [hcomb]; dsimp only [K]; ring

private lemma norm_exp_mul_eq_of_norm_eq_one {α : ℝ} {A B D z : ℂ} (hA : ‖A‖ = 1)
    (hD : D + (α : ℂ) * A * conj B = 0) :
    ‖Complex.exp (D * z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) =
      Real.exp (α * ‖B‖ ^ 2) * Real.exp (-α * ‖A * z + B‖ ^ 2) := by
  have hD' : D = -((α : ℂ) * A * conj B) := eq_neg_of_add_eq_zero_left hD
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hAz : ‖A * z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_mul, hA, one_mul]
  have hre_AzB : ‖A * z + B‖ ^ 2 = ‖z‖ ^ 2 + ‖B‖ ^ 2 + 2 * (A * z * conj B).re := by
    have hsq : ‖A * z + B‖ ^ 2 = ‖A * z‖ ^ 2 + ‖B‖ ^ 2 + 2 * (A * z * conj B).re := by
      simp only [Complex.sq_norm, normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hDre : (D * z).re = -α * (A * z * conj B).re := by
    rw [hD']
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre_AzB, hDre]
  ring

private lemma isFockWeightedCompSymbol_affine_exp_of_norm_eq_one {α : ℝ} [hα : Fact (0 < α)]
    {A B C D : ℂ} (hA : ‖A‖ = 1) (hD : D + (α : ℂ) * A * conj B = 0) :
    IsFockWeightedCompSymbol α (fun z ↦ C * Complex.exp (D * z)) (fun z ↦ A * z + B) := by
  have hpos : 0 < α := hα.out
  refine ⟨by fun_prop, by fun_prop, fun h ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ C * Complex.exp (D * z) * h (A * z + B))
      (gaussianPlanarMeasure α) := by
    have hh : Continuous (h : ℂ → ℂ) := h.continuous
    exact (by fun_prop :
      Continuous fun z ↦ C * Complex.exp (D * z) * h (A * z + B)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_gaussianPlanarMeasure_iff hpos.le]
  have hint_h : Integrable (fun w : ℂ ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) * ‖h w‖ ^ 2)
      volume := by
    simpa only [smul_eq_mul] using
      (integrable_gaussianPlanarMeasure_iff hpos.le).mp h.integrable_norm_sq
  have hint_comp : Integrable
      (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖A * z + B‖ ^ 2)) * ‖h (A * z + B)‖ ^ 2) volume :=
    (measurePreserving_affine_unit A B hA).integrable_comp_of_integrable hint_h
  refine (hint_comp.const_mul (‖C‖ ^ 2 * Real.exp (α * ‖B‖ ^ 2))).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, norm_mul, norm_mul, mul_pow, mul_pow]
  have hsq := norm_exp_mul_eq_of_norm_eq_one (α := α) (z := z) hA hD
  calc (‖C‖ ^ 2 * Real.exp (α * ‖B‖ ^ 2)) *
        (((α / π) * Real.exp (-α * ‖A * z + B‖ ^ 2)) * ‖h (A * z + B)‖ ^ 2)
      = (α / π) * ‖C‖ ^ 2 * (Real.exp (α * ‖B‖ ^ 2) * Real.exp (-α * ‖A * z + B‖ ^ 2)) *
          ‖h (A * z + B)‖ ^ 2 := by ring
    _ = (α / π) * ‖C‖ ^ 2 * (‖Complex.exp (D * z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) *
          ‖h (A * z + B)‖ ^ 2 := by rw [← hsq]
    _ = ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) *
          (‖C‖ ^ 2 * ‖Complex.exp (D * z)‖ ^ 2 * ‖h (A * z + B)‖ ^ 2) := by ring

/-- Sufficiency for boundedness of affine-exponential weighted composition operators on
`BargmannFockSpace α`: if `‖A‖ < 1` or (`‖A‖ = 1` and `D + α * A * conj B = 0`), then
`(C * exp (D * ·), A * · + B)` is an admissible Fock weighted composition symbol. -/
theorem isFockWeightedCompSymbol_affine_exp (α : ℝ) [Fact (0 < α)] (A B C D : ℂ)
    (h : ‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + (α : ℂ) * A * conj B = 0)) :
    IsFockWeightedCompSymbol α (fun z ↦ C * Complex.exp (D * z)) (fun z ↦ A * z + B) := by
  rcases h with hA | ⟨hA, hD⟩
  · exact isFockWeightedCompSymbol_affine_exp_of_norm_lt_one hA
  · exact isFockWeightedCompSymbol_affine_exp_of_norm_eq_one hA hD

/-- Carswell–Hammond / Hai–Khoi boundedness characterization for affine-exponential weighted
composition symbols on `BargmannFockSpace α`: for `C ≠ 0`,
`(C * exp (D * ·), A * · + B)` defines a bounded operator on `BargmannFockSpace α` if and only if
`‖A‖ < 1` or (`‖A‖ = 1` and `D + α * A * conj B = 0`). -/
theorem isFockWeightedCompSymbol_affine_exp_iff {α : ℝ} [hα : Fact (0 < α)] {A B C D : ℂ}
    (hC : C ≠ 0) :
    IsFockWeightedCompSymbol α (fun z ↦ C * Complex.exp (D * z)) (fun z ↦ A * z + B) ↔
      ‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + (α : ℂ) * A * conj B = 0) := by
  refine ⟨fun hψφ ↦ ?_, isFockWeightedCompSymbol_affine_exp α A B C D⟩
  have hpos : 0 < α := hα.out
  let M : ℝ := ‖fockWeightedComp α (fun z ↦ C * Complex.exp (D * z)) (fun z ↦ A * z + B) hψφ‖
  have hCpos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  let M' : ℝ := M / ‖C‖
  have hM' : 0 ≤ M' := div_nonneg (norm_nonneg _) hCpos.le
  let K : ℝ := Real.log (M' + 1)
  have hbound : ∀ w : ℂ, (D * w).re + α / 2 * ‖A * w + B‖ ^ 2 - α / 2 * ‖w‖ ^ 2 ≤ K := by
    intro w
    have hle := norm_mul_exp_le_of_isFockWeightedCompSymbol hψφ w
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add] at hle
    have hdiv : Real.exp ((D * w).re + α / 2 * ‖A * w + B‖ ^ 2) ≤
        M' * Real.exp (α / 2 * ‖w‖ ^ 2) := by
      rw [mul_comm ‖C‖] at hle
      exact (le_div_iff₀ hCpos).mpr hle |>.trans_eq (by dsimp [M, M']; ring)
    have hlt : Real.exp ((D * w).re + α / 2 * ‖A * w + B‖ ^ 2) ≤
        Real.exp (K + α / 2 * ‖w‖ ^ 2) := by
      calc Real.exp ((D * w).re + α / 2 * ‖A * w + B‖ ^ 2)
          ≤ M' * Real.exp (α / 2 * ‖w‖ ^ 2) := hdiv
        _ ≤ (M' + 1) * Real.exp (α / 2 * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (K + α / 2 * ‖w‖ ^ 2) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]
    linarith [Real.exp_le_exp.mp hlt]
  have hquad : ∀ (u : ℂ) (t : ℝ),
      α / 2 * (‖A‖ ^ 2 - 1) * ‖u‖ ^ 2 * t ^ 2 +
        ((D + (α : ℂ) * A * conj B) * u).re * t + α / 2 * ‖B‖ ^ 2 ≤ K := by
    intro u t
    have h1 := hbound ((t : ℂ) * u)
    have hnorm_tu : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_A : ‖A * ((t : ℂ) * u) + B‖ ^ 2 =
        ‖A‖ ^ 2 * ‖u‖ ^ 2 * t ^ 2 + 2 * (A * u * conj B).re * t + ‖B‖ ^ 2 := by
      have hsq : ‖A * ((t : ℂ) * u) + B‖ ^ 2 =
          ‖A * ((t : ℂ) * u)‖ ^ 2 + ‖B‖ ^ 2 + 2 * ((A * ((t : ℂ) * u)) * conj B).re := by
        simp only [Complex.sq_norm, normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hnorm_Atu : ‖A * ((t : ℂ) * u)‖ ^ 2 = ‖A‖ ^ 2 * ‖u‖ ^ 2 * t ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        ring
      have hre_AtuB : (A * ((t : ℂ) * u) * conj B).re = t * (A * u * conj B).re := by
        rw [show A * ((t : ℂ) * u) * conj B = (t : ℂ) * (A * u * conj B) by ring]
        simp [Complex.mul_re]
      rw [hnorm_Atu, hre_AtuB] at hsq
      linarith
    have hre_D : (D * ((t : ℂ) * u)).re = t * (D * u).re := by
      rw [show D * ((t : ℂ) * u) = (t : ℂ) * (D * u) by ring]
      simp [Complex.mul_re]
    have hre_lin : ((D + (α : ℂ) * A * conj B) * u).re = (D * u).re + α * (A * u * conj B).re := by
      rw [add_mul, Complex.add_re,
        show (α : ℂ) * A * conj B * u = (α : ℂ) * (A * u * conj B) by ring]
      simp [Complex.mul_re]
    rw [hre_D, hnorm_A, hnorm_tu] at h1
    calc α / 2 * (‖A‖ ^ 2 - 1) * ‖u‖ ^ 2 * t ^ 2 +
          ((D + (α : ℂ) * A * conj B) * u).re * t + α / 2 * ‖B‖ ^ 2
        = t * (D * u).re +
            α / 2 * (‖A‖ ^ 2 * ‖u‖ ^ 2 * t ^ 2 + 2 * (A * u * conj B).re * t + ‖B‖ ^ 2) -
            α / 2 * (t ^ 2 * ‖u‖ ^ 2) := by rw [hre_lin]; ring
      _ ≤ K := h1
  have hAle : ‖A‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hcoef : 0 < α / 2 * (‖A‖ ^ 2 - 1) := by
      have hsq : 1 < ‖A‖ ^ 2 := by nlinarith [norm_nonneg A]
      positivity
    let q1 : ℝ := ((D + (α : ℂ) * A * conj B) * 1).re
    let q0 : ℝ := α / 2 * ‖B‖ ^ 2
    let t : ℝ := max 1 ((|q1| + |q0| + |K| + 1) / (α / 2 * (‖A‖ ^ 2 - 1)))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : (|q1| + |q0| + |K| + 1) / (α / 2 * (‖A‖ ^ 2 - 1)) ≤ t := le_max_right _ _
    have hbig : |q1| + |q0| + |K| + 1 ≤ α / 2 * (‖A‖ ^ 2 - 1) * t := by
      rw [mul_comm]
      exact (div_le_iff₀ hcoef).mp ht2
    have hq := hquad 1 t
    rw [norm_one, one_pow, mul_one] at hq
    change α / 2 * (‖A‖ ^ 2 - 1) * t ^ 2 + q1 * t + q0 ≤ K at hq
    have h1 : (|q1| + |q0| + |K| + 1) * t ≤ α / 2 * (‖A‖ ^ 2 - 1) * t ^ 2 := by
      calc (|q1| + |q0| + |K| + 1) * t
          ≤ (α / 2 * (‖A‖ ^ 2 - 1) * t) * t := mul_le_mul_of_nonneg_right hbig (by linarith)
        _ = α / 2 * (‖A‖ ^ 2 - 1) * t ^ 2 := by ring
    have h2 : |q1| * t + |q0| + |K| + 1 ≤ (|q1| + |q0| + |K| + 1) * t := by
      have h0K : 0 ≤ |q0| + |K| + 1 := by positivity
      calc |q1| * t + |q0| + |K| + 1
          = |q1| * t + (|q0| + |K| + 1) * 1 := by ring
        _ ≤ |q1| * t + (|q0| + |K| + 1) * t := by gcongr
        _ = (|q1| + |q0| + |K| + 1) * t := by ring
    have hq1_le : -(q1 * t) ≤ |q1| * t := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs q1) (by linarith)
    have hq0_le : -q0 ≤ |q0| := neg_le_abs q0
    have hK_le : K ≤ |K| := le_abs_self K
    linarith
  rcases hAle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    by_contra hE
    let E : ℂ := D + (α : ℂ) * A * conj B
    have hEnorm : 0 < ‖E‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hE)
    let t : ℝ := (|α / 2 * ‖B‖ ^ 2| + |K| + 1) / ‖E‖ ^ 2
    have hq := hquad (conj E) t
    rw [heq, one_pow, sub_self, mul_zero, zero_mul, zero_mul, zero_add] at hq
    have hEE : (E * conj E).re = ‖E‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    change (E * conj E).re * t + α / 2 * ‖B‖ ^ 2 ≤ K at hq
    rw [hEE] at hq
    have hcancel : ‖E‖ ^ 2 * t = |α / 2 * ‖B‖ ^ 2| + |K| + 1 := by
      dsimp only [t]
      exact mul_div_cancel₀ _ hEnorm.ne'
    have hB_le : -(α / 2 * ‖B‖ ^ 2) ≤ |α / 2 * ‖B‖ ^ 2| := neg_le_abs _
    have hK_le : K ≤ |K| := le_abs_self K
    linarith

end WeightedCompositionOperators

/-! ### 3. Affine-Exponential Conjugations on `BargmannFockSpace α` -/

section AffineExponentialConjugations

/-- Admissibility condition for the parameters `(a, b, c)` defining an affine-exponential
antiunitary conjugation `fockConj α hp` on `BargmannFockSpace α`:
`‖a‖ = 1`, `conj a * b + conj b = 0`, and `‖c‖ ^ 2 * exp (α * ‖b‖ ^ 2) = 1`. -/
def IsFockConjParams (α : ℝ) (a b c : ℂ) : Prop :=
  ‖a‖ = 1 ∧ conj a * b + conj b = 0 ∧ ‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2) = 1

/-- Definitional unfolding of `Complex.IsFockConjParams`. -/
theorem isFockConjParams_def (α : ℝ) (a b c : ℂ) :
    IsFockConjParams α a b c ↔
      ‖a‖ = 1 ∧ conj a * b + conj b = 0 ∧ ‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2) = 1 := Iff.rfl

/-- Membership characterization for `Complex.IsFockConjParams`. -/
@[simp, grind =]
theorem isFockConjParams_iff (α : ℝ) (a b c : ℂ) :
    IsFockConjParams α a b c ↔
      ‖a‖ = 1 ∧ conj a * b + conj b = 0 ∧ ‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2) = 1 := Iff.rfl

private lemma IsFockConjParams.conj_mul_fst {α : ℝ} {a b c : ℂ} (hp : IsFockConjParams α a b c) :
    conj a * a = 1 := by
  rw [Complex.conj_mul', hp.1]
  simp

private lemma IsFockConjParams.fst_mul_conj_snd {α : ℝ} {a b c : ℂ}
    (hp : IsFockConjParams α a b c) :
    a * conj b + b = 0 := by
  have h := congrArg (starRingEnd ℂ) hp.2.1
  simpa only [map_add, map_mul, RCLike.conj_conj, map_zero] using h

private lemma IsFockConjParams.trd_ne_zero {α : ℝ} {a b c : ℂ} (hp : IsFockConjParams α a b c) :
    c ≠ 0 := by
  intro hc
  have h0 := hp.2.2
  rw [hc, norm_zero, zero_pow two_ne_zero, zero_mul] at h0
  exact zero_ne_one h0

/-- If `h : BargmannFockSpace α`, then `z ↦ conj (h (conj (a * z + b)))` is entire. -/
theorem differentiable_conj_affine_comp {α : ℝ} [Fact (0 < α)] {a b : ℂ}
    (h : BargmannFockSpace α) :
    Differentiable ℂ (fun z : ℂ ↦ conj (h (conj (a * z + b)))) := by
  let g : ℂ → ℂ := fun w ↦ h (conj a * w + conj b)
  have hg : Differentiable ℂ g := by
    have hh : Differentiable ℂ (h : ℂ → ℂ) := h.differentiable
    exact hh.comp (((differentiable_const (conj a)).mul differentiable_id).add
      (differentiable_const _))
  intro z
  have heq : (fun w : ℂ ↦ conj (h (conj (a * w + b)))) = conj ∘ g ∘ conj := by
    ext w
    simp [g, Function.comp_def, map_add, map_mul]
  rw [heq]
  simpa only [RCLike.conj_conj] using (hg (conj z)).conj_conj

private def affineConjMeasurableEquiv (a b : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ᵐ ℂ :=
  (mulLinearIsometryEquiv a ha).toMeasurableEquiv.trans
    ((Homeomorph.addRight b).toMeasurableEquiv.trans Complex.conjLIE.toMeasurableEquiv)

private lemma affineConjMeasurableEquiv_apply (a b : ℂ) (ha : ‖a‖ = 1) (z : ℂ) :
    affineConjMeasurableEquiv a b ha z = conj (a * z + b) := rfl

private lemma measurePreserving_affineConj (a b : ℂ) (ha : ‖a‖ = 1) :
    MeasurePreserving (affineConjMeasurableEquiv a b ha) volume volume :=
  Complex.conjLIE.measurePreserving.comp
    ((measurePreserving_add_right volume b).comp (mulLinearIsometryEquiv a ha).measurePreserving)

private lemma fockConj_integrand_eq {α : ℝ} [Fact (0 < α)] {a b c : ℂ}
    (hp : IsFockConjParams α a b c) (h : BargmannFockSpace α) (z : ℂ) :
    ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) *
        ‖c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b)))‖ ^ 2 =
      ((α / π) * Real.exp (-α * ‖conj (a * z + b)‖ ^ 2)) *
        ‖h (conj (a * z + b))‖ ^ 2 := by
  have hAzB : ‖a * z + b‖ ^ 2 = ‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re := by
    have hsq : ‖a * z + b‖ ^ 2 = ‖a * z‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * z * conj b).re := by
      simp only [Complex.sq_norm, normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hnorm_az : ‖a * z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_mul, hp.1, one_mul]
    have hre : a * z * conj b = -b * z := by
      have hab : a * conj b = -b := eq_neg_of_add_eq_zero_left hp.fst_mul_conj_snd
      calc a * z * conj b = (a * conj b) * z := by ring
        _ = -b * z := by rw [hab]
    rw [hnorm_az, hre, neg_mul, Complex.neg_re] at hsq
    linarith
  have hnorm_conj : ‖conj (a * z + b)‖ ^ 2 = ‖a * z + b‖ ^ 2 := by rw [Complex.norm_conj]
  have hre_bz : ((α : ℂ) * b * z).re = α * (b * z).re := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_exp, RingHomIsometric.norm_map, mul_pow, mul_pow,
    ← Real.exp_natCast_mul, Nat.cast_ofNat, hre_bz, hnorm_conj, hAzB]
  have hexp_eq :
      Real.exp (-α * ‖z‖ ^ 2) * (‖c‖ ^ 2 * Real.exp (2 * (α * (b * z).re))) =
        (‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2)) *
          Real.exp (-α * (‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re)) := by
    calc Real.exp (-α * ‖z‖ ^ 2) * (‖c‖ ^ 2 * Real.exp (2 * (α * (b * z).re)))
        = ‖c‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * Real.exp (2 * (α * (b * z).re))) := by ring
      _ = ‖c‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2 + 2 * (α * (b * z).re)) := by rw [← Real.exp_add]
      _ = ‖c‖ ^ 2 * (Real.exp (α * ‖b‖ ^ 2) *
            Real.exp (-α * (‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2)) *
            Real.exp (-α * (‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re)) := by ring
  calc (α / π) * Real.exp (-α * ‖z‖ ^ 2) *
        (‖c‖ ^ 2 * Real.exp (2 * (α * (b * z).re)) * ‖h (conj (a * z + b))‖ ^ 2)
      = (α / π) * (Real.exp (-α * ‖z‖ ^ 2) * (‖c‖ ^ 2 * Real.exp (2 * (α * (b * z).re)))) *
          ‖h (conj (a * z + b))‖ ^ 2 := by ring
    _ = (α / π) * ((‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2)) *
          Real.exp (-α * (‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re))) *
          ‖h (conj (a * z + b))‖ ^ 2 := by rw [hexp_eq]
    _ = (α / π) * Real.exp (-α * (‖z‖ ^ 2 + ‖b‖ ^ 2 - 2 * (b * z).re)) *
          ‖h (conj (a * z + b))‖ ^ 2 := by rw [hp.2.2, one_mul]

/-- Square-integrability of `z ↦ c * exp (α * b * z) * conj (h (conj (a * z + b)))` against
`gaussianPlanarMeasure α` under `IsFockConjParams α a b c`. -/
theorem memLp_fockConj_fun {α : ℝ} [hα : Fact (0 < α)] {a b c : ℂ}
    (hp : IsFockConjParams α a b c) (h : BargmannFockSpace α) :
    MemLp (fun z : ℂ ↦ c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b)))) 2
      (gaussianPlanarMeasure α) := by
  have hpos : 0 < α := hα.out
  have hcont : Continuous
      (fun z : ℂ ↦ c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b)))) := by
    have hh : Continuous (h : ℂ → ℂ) := h.continuous
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff hpos.le]
  have hint_h : Integrable (fun w : ℂ ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) * ‖h w‖ ^ 2)
      volume := by
    simpa only [smul_eq_mul] using
      (integrable_gaussianPlanarMeasure_iff hpos.le).mp h.integrable_norm_sq
  have hint_comp :=
    (measurePreserving_affineConj a b hp.1).integrable_comp_of_integrable hint_h
  refine hint_comp.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Function.comp_apply, affineConjMeasurableEquiv_apply, smul_eq_mul,
    ← fockConj_integrand_eq hp h z]

private lemma differentiable_fockConj_fun {α : ℝ} [Fact (0 < α)] {a b c : ℂ}
    (h : BargmannFockSpace α) :
    Differentiable ℂ
      (fun z : ℂ ↦ c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b)))) := by
  have hd := differentiable_conj_affine_comp (a := a) (b := b) h
  fun_prop

private lemma fockConj_involutive_aux {α : ℝ} [Fact (0 < α)] {a b c : ℂ}
    (hp : IsFockConjParams α a b c) (h : BargmannFockSpace α) :
    BargmannFockSpace.ofEntire (differentiable_fockConj_fun (a := a) (b := b) (c := c)
      (BargmannFockSpace.ofEntire (differentiable_fockConj_fun h) (memLp_fockConj_fun hp h)))
      (memLp_fockConj_fun hp _) = h := by
  ext z
  simp only [BargmannFockSpace.ofEntire_apply]
  have harg : conj (a * conj (a * z + b) + b) = z := by
    simp only [map_add, map_mul, RCLike.conj_conj]
    calc conj a * (a * z + b) + conj b
        = (conj a * a) * z + (conj a * b + conj b) := by ring
      _ = z := by rw [hp.conj_mul_fst, hp.2.1, one_mul, add_zero]
  have hpref : c * Complex.exp ((α : ℂ) * b * z) *
      conj (c * Complex.exp ((α : ℂ) * b * conj (a * z + b))) = 1 := by
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, RCLike.conj_conj]
    have hcoeff : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    have hexp_arg : (α : ℂ) * b * z + (α : ℂ) * conj b * (a * z + b) =
        ((α * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      have hlin : b + conj b * a = 0 := by
        simpa only [mul_comm (conj b) a, add_comm] using hp.fst_mul_conj_snd
      have hbb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      calc (α : ℂ) * b * z + (α : ℂ) * conj b * (a * z + b)
          = (α : ℂ) * (b + conj b * a) * z + (α : ℂ) * (conj b * b) := by ring
        _ = ((α * ‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [hlin, mul_zero, zero_mul, zero_add, hbb]
          push_cast
          ring
    calc c * Complex.exp ((α : ℂ) * b * z) *
          (conj c * Complex.exp ((α : ℂ) * conj b * (a * z + b)))
        = (c * conj c) * (Complex.exp ((α : ℂ) * b * z) *
            Complex.exp ((α : ℂ) * conj b * (a * z + b))) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((α * ‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [hcoeff, ← Complex.exp_add, hexp_arg]
      _ = ((‖c‖ ^ 2 * Real.exp (α * ‖b‖ ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
      _ = 1 := by rw [hp.2.2, Complex.ofReal_one]
  rw [map_mul, harg, RCLike.conj_conj, ← mul_assoc, hpref, one_mul]

private lemma norm_fockConj_aux {α : ℝ} [hα : Fact (0 < α)] {a b c : ℂ}
    (hp : IsFockConjParams α a b c) (h : BargmannFockSpace α) :
    ‖BargmannFockSpace.ofEntire (differentiable_fockConj_fun (a := a) (b := b) (c := c) h)
      (memLp_fockConj_fun hp h)‖ = ‖h‖ := by
  have hpos : 0 < α := hα.out
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [BargmannFockSpace.norm_sq_eq_integral, BargmannFockSpace.norm_sq_eq_integral,
    integral_gaussianPlanarMeasure hpos.le, integral_gaussianPlanarMeasure hpos.le]
  simp_rw [smul_eq_mul, BargmannFockSpace.ofEntire_apply]
  have heq : (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) *
        ‖c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b)))‖ ^ 2) =
      (fun w : ℂ ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) * ‖h w‖ ^ 2) ∘
        affineConjMeasurableEquiv a b hp.1 := by
    ext z
    rw [Function.comp_apply, affineConjMeasurableEquiv_apply, fockConj_integrand_eq hp h z]
  rw [heq]
  exact (measurePreserving_affineConj a b hp.1).integral_comp'
    (fun w : ℂ ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) * ‖h w‖ ^ 2)

/-- The affine-exponential antiunitary conjugation `fockConj α hp` on `BargmannFockSpace α`:
$(J h)(z) = c e^{\alpha b z} \overline{h(\overline{a z + b})}$. -/
@[no_expose]
def fockConj (α : ℝ) [Fact (0 < α)] {a b c : ℂ} (hp : IsFockConjParams α a b c) :
    BargmannFockSpace α ≃ₗᵢ⋆[ℂ] BargmannFockSpace α :=
  let J : BargmannFockSpace α →ₗ⋆[ℂ] BargmannFockSpace α :=
    { toFun := fun h ↦ BargmannFockSpace.ofEntire
        (differentiable_fockConj_fun (a := a) (b := b) (c := c) h)
        (memLp_fockConj_fun hp h)
      map_add' := fun h₁ h₂ ↦ by
        ext z
        simp only [BargmannFockSpace.ofEntire_apply, RKHS.coe_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun d h ↦ by
        ext z
        simp only [BargmannFockSpace.ofEntire_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          map_mul]
        ring }
  PaperLib.InnerProductSpace.conjugationOfInvolutiveIsometry J
    (fun h ↦ fockConj_involutive_aux hp h)
    (fun h ↦ norm_fockConj_aux hp h)

/-- Pointwise evaluation of `Complex.fockConj`. -/
@[simp, grind =]
theorem fockConj_apply {α : ℝ} [Fact (0 < α)] {a b c : ℂ} (hp : IsFockConjParams α a b c)
    (h : BargmannFockSpace α) (z : ℂ) :
    fockConj α hp h z = c * Complex.exp ((α : ℂ) * b * z) * conj (h (conj (a * z + b))) := by
  change (BargmannFockSpace.ofEntire
    (differentiable_fockConj_fun (a := a) (b := b) (c := c) h)
    (memLp_fockConj_fun hp h)) z = _
  exact BargmannFockSpace.ofEntire_apply _ _ z

/-- `fockConj α hp` is an antiunitary involution (`PaperLib.InnerProductSpace.IsConjugation`). -/
theorem isConjugation_fockConj {α : ℝ} [Fact (0 < α)] {a b c : ℂ}
    (hp : IsFockConjParams α a b c) :
    PaperLib.InnerProductSpace.IsConjugation (fockConj α hp) :=
  fun h ↦ fockConj_involutive_aux hp h

/-- `fockConj α hp` equals its own inverse. -/
@[simp]
theorem fockConj_symm {α : ℝ} [Fact (0 < α)] {a b c : ℂ} (hp : IsFockConjParams α a b c) :
    (fockConj α hp).symm = fockConj α hp :=
  (isConjugation_fockConj hp).symm_eq

/-- Explicit action of `fockConj α hp` on Bargmann–Fock reproducing kernels:
$J K_w = c e^{\alpha w b} K_{\overline{a w + b}}$. -/
theorem fockConj_fockKernel {α : ℝ} [Fact (0 < α)] {a b c : ℂ} (hp : IsFockConjParams α a b c)
    (w : ℂ) :
    fockConj α hp (fockKernel α w) =
      (c * Complex.exp ((α : ℂ) * w * b)) • fockKernel α (conj (a * w + b)) := by
  ext z
  rw [fockConj_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockKernel_apply,
    fockKernel_apply, RCLike.conj_conj, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, RCLike.conj_conj]
  rw [mul_assoc c, mul_assoc c, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

end AffineExponentialConjugations

/-! ### 4. Hai–Khoi Characterization and Affine-Exponential Eigenfunctions -/

section HaiKhoiComplexSymmetry

/-- Reproducing-kernel intertwining criterion for $C$-symmetry on `BargmannFockSpace α`:
for any conjugation `C`, a bounded linear operator `T` is $C$-symmetric if and only if
`T (C (fockKernel α w)) = C (T.adjoint (fockKernel α w))` for all `w : ℂ`. -/
theorem _root_.PaperLib.InnerProductSpace.IsConjugation.isCSymmetric_fock_iff_intertwine_fockKernel
    {α : ℝ} [Fact (0 < α)] {C : BargmannFockSpace α ≃ₗᵢ⋆[ℂ] BargmannFockSpace α}
    (hC : PaperLib.InnerProductSpace.IsConjugation C)
    (T : BargmannFockSpace α →L[ℂ] BargmannFockSpace α) :
    PaperLib.ContinuousLinearMap.IsCSymmetric C T ↔
      ∀ w : ℂ, T (C (fockKernel α w)) = C (T.adjoint (fockKernel α w)) := by
  rw [hC.isCSymmetric_iff_intertwine]
  refine ⟨fun h w ↦ h (fockKernel α w), fun h x ↦ ?_⟩
  have hinner_conj : ∀ u v : BargmannFockSpace α, ⟪u, C v⟫_ℂ = ⟪v, C u⟫_ℂ := fun u v ↦ by
    conv_lhs => rw [← hC u, PaperLib.InnerProductSpace.inner_conjLinearIsometryEquiv]
  ext w
  have hlhs : T (C x) w = ⟪x, C (T.adjoint (fockKernel α w))⟫_ℂ := by
    rw [← inner_fockKernel_left w (T (C x)), ← ContinuousLinearMap.adjoint_inner_left,
      hinner_conj]
  have hrhs : C (T.adjoint x) w = ⟪x, T (C (fockKernel α w))⟫_ℂ := by
    rw [← inner_fockKernel_left w (C (T.adjoint x)), hinner_conj,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hlhs, hrhs, h w]

private lemma exp_add_mul_exp_eq_exp_add {α : ℝ} {ψ φ : ℂ → ℂ} (hψ : Differentiable ℂ ψ)
    (hφ : Differentiable ℂ φ) {a b : ℂ}
    (hid : ∀ w z : ℂ,
      ψ z * Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ z) =
        ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * z))
    (w z : ℂ) :
    deriv ψ z + ψ z * ((α : ℂ) * (a * w + b) * deriv φ z) =
      ψ z * ((α : ℂ) * (a * φ w + b)) := by
  have hderiv := congrArg (fun f : ℂ → ℂ ↦ deriv f z) (funext (hid w))
  have hargL : DifferentiableAt ℂ
      (fun ζ ↦ (α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ ζ) z := by
    have hφz := hφ z
    fun_prop
  have hexpL : DifferentiableAt ℂ
      (fun ζ ↦ Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ ζ)) z :=
    hargL.cexp
  have hargR : DifferentiableAt ℂ
      (fun ζ ↦ (α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * ζ) z := by fun_prop
  have hexpR : DifferentiableAt ℂ
      (fun ζ ↦ Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * ζ)) z :=
    hargR.cexp
  have hL : deriv (fun ζ ↦ ψ ζ * Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ ζ)) z =
      (deriv ψ z + ψ z * ((α : ℂ) * (a * w + b) * deriv φ z)) *
        Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ z) := by
    rw [deriv_fun_mul (hψ z) hexpL, deriv_cexp hargL,
      deriv_const_add, deriv_const_mul _ (hφ z)]
    ring
  have hR : deriv (fun ζ ↦ ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * ζ)) z =
      (ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * z)) *
        ((α : ℂ) * (a * φ w + b)) := by
    rw [deriv_const_mul _ hexpR, deriv_cexp hargR,
      deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']
    ring
  rw [hL, hR, ← hid w z, mul_right_comm (ψ z)] at hderiv
  have hcancel := mul_right_cancel₀ (Complex.exp_ne_zero _) hderiv
  simpa only [mul_assoc] using hcancel

private lemma deriv_eq_const_implies_affine {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (A : ℂ)
    (hderiv : ∀ z, deriv φ z = A) (z : ℂ) : φ z = A * z + φ 0 := by
  let g : ℂ → ℂ := fun ζ ↦ φ ζ - (A * ζ + φ 0)
  have hg_diff : Differentiable ℂ g := by fun_prop
  have hg_deriv : ∀ ζ, deriv g ζ = 0 := fun ζ ↦ by
    change deriv (fun x ↦ φ x - (A * x + φ 0)) ζ = 0
    rw [deriv_fun_sub (hφ ζ) (by fun_prop), deriv_add_const,
      deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, hderiv ζ, sub_self]
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hconst
  exact sub_eq_zero.mp hconst

private lemma deriv_eq_mul_implies_exp {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) (D : ℂ)
    (hderiv : ∀ z, deriv ψ z = D * ψ z) (z : ℂ) : ψ z = ψ 0 * Complex.exp (D * z) := by
  let g : ℂ → ℂ := fun ζ ↦ ψ ζ * Complex.exp (-D * ζ)
  have hg_diff : Differentiable ℂ g := hψ.mul (by fun_prop)
  have hg_deriv : ∀ ζ, deriv g ζ = 0 := fun ζ ↦ by
    change deriv (fun x ↦ ψ x * Complex.exp (-D * x)) ζ = 0
    have harg : DifferentiableAt ℂ (fun x ↦ -D * x) ζ := by fun_prop
    rw [deriv_fun_mul (hψ ζ) harg.cexp, deriv_cexp harg,
      deriv_const_mul _ differentiableAt_id, deriv_id'', hderiv ζ]
    ring
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
  have hg0 : g 0 = ψ 0 := by simp [g]
  rw [hg0] at hconst
  calc ψ z = (ψ z * Complex.exp (-D * z)) * Complex.exp (D * z) := by
        rw [mul_assoc, ← Complex.exp_add, show -D * z + D * z = 0 by ring, Complex.exp_zero,
          mul_one]
    _ = ψ 0 * Complex.exp (D * z) := by rw [← hconst]

/-- **Hai–Khoi complex-symmetry characterization**: for a Fock weighted composition operator
`W_{ψ, φ}` with `ψ ≢ 0` and an affine-exponential conjugation `J = fockConj α hp`,
`W_{ψ, φ}` is `J`-symmetric if and only if `φ(z) = A z + B` and `ψ(z) = C e^{D z}` with
`C ≠ 0`, `D = α (a B - b A + b)`, and `‖A‖ < 1` or (`‖A‖ = 1` and `D + α A conj B = 0`). -/
theorem isCSymmetric_fockConj_fockWeightedComp_iff {α : ℝ} [hα : Fact (0 < α)]
    {ψ φ : ℂ → ℂ} (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0) (hψφ : IsFockWeightedCompSymbol α ψ φ)
    {a b c : ℂ} (hp : IsFockConjParams α a b c) :
    PaperLib.ContinuousLinearMap.IsCSymmetric
        (fockConj α hp : BargmannFockSpace α ≃ₗᵢ⋆[ℂ] BargmannFockSpace α)
        (fockWeightedComp α ψ φ hψφ) ↔
      ∃ A B C D : ℂ, C ≠ 0 ∧ (∀ z, φ z = A * z + B) ∧
        (∀ z, ψ z = C * Complex.exp (D * z)) ∧
        D = (α : ℂ) * (a * B - b * A + b) ∧
        (‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + (α : ℂ) * A * conj B = 0)) := by
  have hJ := isConjugation_fockConj (α := α) hp
  rw [hJ.isCSymmetric_fock_iff_intertwine_fockKernel]
  have hc0 : c ≠ 0 := hp.trd_ne_zero
  have hkern_eq : ∀ w z : ℂ,
      (fockWeightedComp α ψ φ hψφ (fockConj α hp (fockKernel α w)) z =
        fockConj α hp ((fockWeightedComp α ψ φ hψφ).adjoint (fockKernel α w)) z) ↔
      (ψ z * Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ z) =
        ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * z)) := by
    intro w z
    rw [fockWeightedComp_apply, fockConj_fockKernel, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      fockKernel_apply, RCLike.conj_conj, adjoint_fockWeightedComp_fockKernel, map_smulₛₗ,
      RCLike.conj_conj, fockConj_fockKernel, RKHS.coe_smul, RKHS.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, fockKernel_apply, RCLike.conj_conj]
    have hL : ψ z * (c * Complex.exp ((α : ℂ) * w * b) *
          Complex.exp ((α : ℂ) * (a * w + b) * φ z)) =
        c * (ψ z * Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ z)) := by
      rw [Complex.exp_add]; ring
    have hR : ψ w * (c * Complex.exp ((α : ℂ) * φ w * b) *
          Complex.exp ((α : ℂ) * (a * φ w + b) * z)) =
        c * (ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * z)) := by
      rw [Complex.exp_add]; ring
    rw [hL, hR]
    exact ⟨mul_left_cancel₀ hc0, fun h ↦ congrArg (c * ·) h⟩
  constructor
  · intro hint
    have hid : ∀ w z : ℂ,
        ψ z * Complex.exp ((α : ℂ) * w * b + (α : ℂ) * (a * w + b) * φ z) =
          ψ w * Complex.exp ((α : ℂ) * φ w * b + (α : ℂ) * (a * φ w + b) * z) :=
      fun w z ↦ (hkern_eq w z).mp (congrArg (fun f : BargmannFockSpace α ↦ f z) (hint w))
    obtain ⟨z₀, hz₀⟩ := hψne
    have hψ_ne : ∀ z : ℂ, ψ z ≠ 0 := fun z ↦ by
      have h0 := hid z₀ z
      intro hz
      rw [hz, zero_mul] at h0
      exact mul_ne_zero hz₀ (Complex.exp_ne_zero _) h0.symm
    have hdiff_id := exp_add_mul_exp_eq_exp_add hψφ.1 hψφ.2.1 hid
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.out.ne'
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by rw [hp.1]; exact zero_lt_one)
    have hφ_deriv : ∀ z : ℂ, deriv φ z = φ 1 - φ 0 := fun z ↦ by
      have h1 := hdiff_id 1 z
      have h0 := hdiff_id 0 z
      have hsub : (ψ z * ((α : ℂ) * a)) * deriv φ z =
          (ψ z * ((α : ℂ) * a)) * (φ 1 - φ 0) := by
        linear_combination h1 - h0
      exact mul_left_cancel₀ (mul_ne_zero (hψ_ne z) (mul_ne_zero hα0 ha0)) hsub
    let A : ℂ := φ 1 - φ 0
    let B : ℂ := φ 0
    have hφ_eq : ∀ z : ℂ, φ z = A * z + B :=
      deriv_eq_const_implies_affine hψφ.2.1 A hφ_deriv
    let D : ℂ := (α : ℂ) * (a * B - b * A + b)
    have hψ_deriv : ∀ z : ℂ, deriv ψ z = D * ψ z := fun z ↦ by
      have h0 := hdiff_id 0 z
      rw [hφ_deriv z, hφ_eq 0, mul_zero, zero_add, mul_zero, zero_add] at h0
      dsimp only [D]
      linear_combination h0
    let C : ℂ := ψ 0
    have hC : C ≠ 0 := hψ_ne 0
    have hψ_eq : ∀ z : ℂ, ψ z = C * Complex.exp (D * z) :=
      deriv_eq_mul_implies_exp hψφ.1 D hψ_deriv
    have hsym_aff : IsFockWeightedCompSymbol α (fun z ↦ C * Complex.exp (D * z))
        (fun z ↦ A * z + B) :=
      isFockWeightedCompSymbol_congr hψ_eq hφ_eq hψφ
    have hcond := (isFockWeightedCompSymbol_affine_exp_iff (α := α) hC).mp hsym_aff
    exact ⟨A, B, C, D, hC, hφ_eq, hψ_eq, rfl, hcond⟩
  · rintro ⟨A, B, C, D, _, hφ, hψ, hD, _⟩ w
    ext z
    rw [hkern_eq w z, hψ z, hψ w, hφ z, hφ w, hD]
    rw [mul_assoc C, ← Complex.exp_add, mul_assoc C, ← Complex.exp_add]
    congr 2
    ring

/-- Every polynomial-exponential function `z ↦ (z - d) ^ k * exp (α * α₀ * z)` is an entire
function of exponential type. -/
theorem isExponentialType1_sub_pow_mul_exp (α : ℝ) (d α₀ : ℂ) (k : ℕ) :
    IsExponentialType1 (fun z : ℂ ↦ (z - d) ^ k * Complex.exp ((α : ℂ) * α₀ * z)) := by
  refine (isExponentialType1_def _).mpr ⟨by fun_prop,
    (k.factorial : ℝ) * Real.exp ‖d‖ + 1, by positivity,
    1 + ‖(α : ℂ) * α₀‖, by positivity, fun z ↦ ?_⟩
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hpow : ‖z - d‖ ^ k ≤ (k.factorial : ℝ) * Real.exp (‖z‖ + ‖d‖) := by
    have h1 : ‖z - d‖ ^ k ≤ (‖z‖ + ‖d‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z d) k
    have h2 : (‖z‖ + ‖d‖) ^ k / (k.factorial : ℝ) ≤ Real.exp (‖z‖ + ‖d‖) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have h3 : (‖z‖ + ‖d‖) ^ k ≤ (k.factorial : ℝ) * Real.exp (‖z‖ + ‖d‖) := by
      have := (div_le_iff₀ hfac).mp h2
      linarith
    exact h1.trans h3
  have hexp : ‖Complex.exp ((α : ℂ) * α₀ * z)‖ ≤ Real.exp (‖(α : ℂ) * α₀‖ * ‖z‖) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans (by rw [norm_mul])
  calc ‖(z - d) ^ k * Complex.exp ((α : ℂ) * α₀ * z)‖
      = ‖z - d‖ ^ k * ‖Complex.exp ((α : ℂ) * α₀ * z)‖ := by rw [norm_mul, norm_pow]
    _ ≤ ((k.factorial : ℝ) * Real.exp (‖z‖ + ‖d‖)) * Real.exp (‖(α : ℂ) * α₀‖ * ‖z‖) :=
        mul_le_mul hpow hexp (norm_nonneg _) (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp ‖d‖) * Real.exp ((1 + ‖(α : ℂ) * α₀‖) * ‖z‖) := by
        rw [Real.exp_add, add_mul, one_mul, Real.exp_add]; ring
    _ ≤ ((k.factorial : ℝ) * Real.exp ‖d‖ + 1) * Real.exp ((1 + ‖(α : ℂ) * α₀‖) * ‖z‖) := by
        gcongr; linarith

/-- The affine-exponential eigenfunction $f_{d, \alpha_0, k}(z) = (z - d)^k e^{\alpha \alpha_0 z}$
as an element of `BargmannFockSpace α`. -/
def fockAffineEigenvec (α : ℝ) [hα : Fact (0 < α)] (d α₀ : ℂ) (k : ℕ) :
    BargmannFockSpace α :=
  BargmannFockSpace.ofEntire
    (isExponentialType1_sub_pow_mul_exp α d α₀ k).differentiable
    ((isExponentialType1_sub_pow_mul_exp α d α₀ k).memLp_gaussianPlanarMeasure hα.out)

/-- Pointwise evaluation of `Complex.fockAffineEigenvec`. -/
@[simp, grind =]
theorem fockAffineEigenvec_apply {α : ℝ} [Fact (0 < α)] (d α₀ : ℂ) (k : ℕ) (z : ℂ) :
    fockAffineEigenvec α d α₀ k z = (z - d) ^ k * Complex.exp ((α : ℂ) * α₀ * z) :=
  BargmannFockSpace.ofEntire_apply _ _ z

/-- Every affine-exponential eigenfunction `fockAffineEigenvec α d α₀ k` is nonzero. -/
theorem fockAffineEigenvec_ne_zero (α : ℝ) [Fact (0 < α)] (d α₀ : ℂ) (k : ℕ) :
    fockAffineEigenvec α d α₀ k ≠ 0 := by
  intro h0
  have hval := congrArg (fun f : BargmannFockSpace α ↦ f (d + 1)) h0
  rw [fockAffineEigenvec_apply, RKHS.coe_zero, Pi.zero_apply] at hval
  have h1 : d + 1 - d = 1 := by ring
  rw [h1, one_pow, one_mul] at hval
  exact Complex.exp_ne_zero _ hval

/-- Eigenvalue equation for affine-exponential weighted composition operators:
if `φ(z) = A z + B`, `ψ(z) = C e^{D z}`, `A d + B = d`, and `D + α α₀ A = α α₀`, then
$W_{\psi, \varphi} f_{d, \alpha_0, k} = (A^k \psi(d))\, f_{d, \alpha_0, k}$. -/
theorem fockWeightedComp_fockAffineEigenvec {α : ℝ} [Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) {A B C D d α₀ : ℂ}
    (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) (hφ : ∀ z, φ z = A * z + B)
    (hfix : A * d + B = d) (hD : D + (α : ℂ) * α₀ * A = (α : ℂ) * α₀) (k : ℕ) :
    fockWeightedComp α ψ φ hψφ (fockAffineEigenvec α d α₀ k) =
      (A ^ k * ψ d) • fockAffineEigenvec α d α₀ k := by
  ext z
  rw [fockWeightedComp_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, fockAffineEigenvec_apply,
    fockAffineEigenvec_apply, hψ z, hψ d, hφ z]
  have hB : B = d - A * d := eq_sub_of_add_eq' hfix
  have hlin : A * z + B - d = A * (z - d) := by rw [hB]; ring
  have hexp_arg : D * z + (α : ℂ) * α₀ * (A * z + B) = D * d + (α : ℂ) * α₀ * z := by
    have hD' : D = (α : ℂ) * α₀ * (1 - A) := by linear_combination hD
    rw [hB, hD']
    ring
  rw [hlin, mul_pow]
  calc C * Complex.exp (D * z) * (A ^ k * (z - d) ^ k * Complex.exp ((α : ℂ) * α₀ * (A * z + B)))
      = C * A ^ k * (z - d) ^ k *
          (Complex.exp (D * z) * Complex.exp ((α : ℂ) * α₀ * (A * z + B))) := by ring
    _ = C * A ^ k * (z - d) ^ k * Complex.exp (D * d + (α : ℂ) * α₀ * z) := by
        rw [← Complex.exp_add, hexp_arg]
    _ = A ^ k * (C * Complex.exp (D * d)) * ((z - d) ^ k * Complex.exp ((α : ℂ) * α₀ * z)) := by
        rw [Complex.exp_add]; ring

/-- Non-unit fixed-point specialization of `fockWeightedComp_fockAffineEigenvec`:
when `A ≠ 1`, taking `d = B / (1 - A)` and `α₀ = D / (α * (1 - A))` gives
$W_{\psi, \varphi} f_{d, \alpha_0, k} = (A^k \psi(d))\, f_{d, \alpha_0, k}$. -/
theorem fockWeightedComp_fockAffineEigenvec_of_ne_one {α : ℝ} [hα : Fact (0 < α)] {ψ φ : ℂ → ℂ}
    (hψφ : IsFockWeightedCompSymbol α ψ φ) {A B C D : ℂ}
    (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) (hφ : ∀ z, φ z = A * z + B) (hA1 : A ≠ 1)
    (k : ℕ) :
    let d : ℂ := B / (1 - A)
    let α₀ : ℂ := D / ((α : ℂ) * (1 - A))
    fockWeightedComp α ψ φ hψφ (fockAffineEigenvec α d α₀ k) =
      (A ^ k * ψ d) • fockAffineEigenvec α d α₀ k := by
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.out.ne'
  refine fockWeightedComp_fockAffineEigenvec hψφ hψ hφ ?_ ?_ k
  · field_simp [h1A]; ring
  · field_simp [h1A, hα0]; ring

private local instance instFactZeroLtOneLocal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Concrete nontrivial witness theorem on `BargmannFockSpace 1`:
exhibits nontrivial parameters `a = -1`, `b = 1`, `c = exp (-1 / 2)` for `fockConj 1`, a
`fockConj 1`-symmetric weighted composition operator with `A = 1 / 2`, `B = 1`, `C = 1`,
`D = -1 / 2` together with its sequence of nonzero polynomial-exponential eigenvectors, and
negative witnesses showing both failure of $C$-symmetry for mismatched exponent and failure of
symbol boundedness on `BargmannFockSpace 1`. -/
theorem exists_nontrivial_fockConj_and_isCSymmetric_weightedComp :
    ∃ (a b c : ℂ) (hp : IsFockConjParams 1 a b c) (ψ φ : ℂ → ℂ)
      (hψφ : IsFockWeightedCompSymbol 1 ψ φ),
      a ≠ 1 ∧ b ≠ 0 ∧ c ≠ 1 ∧
        PaperLib.InnerProductSpace.IsConjugation (fockConj 1 hp) ∧
        PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp) (fockWeightedComp 1 ψ φ hψφ) ∧
        (∀ k : ℕ, fockAffineEigenvec 1 2 (-1) k ≠ 0 ∧
          fockWeightedComp 1 ψ φ hψφ (fockAffineEigenvec 1 2 (-1) k) =
            ((1 / 2 : ℂ) ^ k * Complex.exp (-1)) • fockAffineEigenvec 1 2 (-1) k) ∧
        (∃ (ψ' : ℂ → ℂ) (hψ'φ : IsFockWeightedCompSymbol 1 ψ' φ),
          ¬ PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp)
            (fockWeightedComp 1 ψ' φ hψ'φ)) ∧
        ¬ IsFockWeightedCompSymbol 1 (fun z ↦ Complex.exp z) id := by
  let a : ℂ := -1
  let b : ℂ := 1
  let c : ℂ := ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hp : IsFockConjParams 1 a b c := by
    refine ⟨by simp [a], by simp [a, b], ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_pow, mul_one,
      ← Real.exp_natCast_mul, Nat.cast_ofNat, ← Real.exp_add]
    norm_num
  let ψ : ℂ → ℂ := fun z ↦ 1 * Complex.exp (-(1 / 2 : ℂ) * z)
  let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
  have hA : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hψφ : IsFockWeightedCompSymbol 1 ψ φ :=
    isFockWeightedCompSymbol_affine_exp 1 (1 / 2) 1 1 (-(1 / 2)) (Or.inl hA)
  have ha1 : a ≠ 1 := by norm_num [a]
  have hb0 : b ≠ 0 := by norm_num [b]
  have hc1 : c ≠ 1 := by
    intro hc
    have hre := congrArg Complex.re hc
    simp only [c, Complex.ofReal_re, Complex.one_re, Real.exp_eq_one_iff] at hre
    norm_num at hre
  have hsymm :
      PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp)
        (fockWeightedComp 1 ψ φ hψφ) := by
    rw [isCSymmetric_fockConj_fockWeightedComp_iff ⟨0, by simp [ψ]⟩ hψφ hp]
    refine ⟨1 / 2, 1, 1, -(1 / 2), one_ne_zero, fun _ ↦ rfl, fun _ ↦ rfl, ?_, Or.inl hA⟩
    dsimp only [a, b]
    norm_num
  have heig : ∀ k : ℕ, fockAffineEigenvec 1 2 (-1) k ≠ 0 ∧
      fockWeightedComp 1 ψ φ hψφ (fockAffineEigenvec 1 2 (-1) k) =
        ((1 / 2 : ℂ) ^ k * Complex.exp (-1)) • fockAffineEigenvec 1 2 (-1) k := by
    intro k
    refine ⟨fockAffineEigenvec_ne_zero 1 2 (-1) k, ?_⟩
    have h := fockWeightedComp_fockAffineEigenvec (α := 1) hψφ (A := 1 / 2) (B := 1) (C := 1)
      (D := -(1 / 2)) (d := 2) (α₀ := -1) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by norm_num) (by norm_num) k
    simpa [ψ] using h
  let ψ' : ℂ → ℂ := fun z ↦ 1 * Complex.exp (0 * z)
  have hψ'φ : IsFockWeightedCompSymbol 1 ψ' φ :=
    isFockWeightedCompSymbol_affine_exp 1 (1 / 2) 1 1 0 (Or.inl hA)
  have hnot_symm :
      ¬ PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp)
        (fockWeightedComp 1 ψ' φ hψ'φ) := by
    rw [isCSymmetric_fockConj_fockWeightedComp_iff ⟨0, by simp [ψ']⟩ hψ'φ hp]
    rintro ⟨A, B, C, D, _, hφ', hψ', hD, _⟩
    have hB_eq : B = 1 := by simpa [φ] using (hφ' 0).symm
    have hA_eq : A = 1 / 2 := by
      have h1 := hφ' 1
      dsimp only [φ] at h1
      rw [hB_eq] at h1
      linear_combination -h1
    have hC_eq : C = 1 := by simpa [ψ'] using (hψ' 0).symm
    have hD_eq : D = 0 := by
      have hd_deriv := congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext hψ')
      have hdL : deriv ψ' 0 = 0 := by
        have : ψ' = fun _ ↦ (1 : ℂ) := by ext z; simp [ψ']
        rw [this]
        simp
      have hdR : deriv (fun z ↦ C * Complex.exp (D * z)) 0 = D := by
        have harg : DifferentiableAt ℂ (fun z ↦ D * z) 0 := by fun_prop
        rw [deriv_const_mul _ harg.cexp, deriv_cexp harg,
          deriv_const_mul _ differentiableAt_id, deriv_id'', hC_eq]
        simp
      rw [hdL, hdR] at hd_deriv
      exact hd_deriv.symm
    rw [hA_eq, hB_eq, hD_eq] at hD
    dsimp only [a, b] at hD
    norm_num at hD
  have hnot_sym : ¬ IsFockWeightedCompSymbol 1 (fun z ↦ Complex.exp z) id := by
    intro hbad
    have hbad' : IsFockWeightedCompSymbol 1 (fun z ↦ 1 * Complex.exp (1 * z))
        (fun z ↦ 1 * z + 0) :=
      isFockWeightedCompSymbol_congr (fun z ↦ by simp) (fun z ↦ by simp) hbad
    have hc := (isFockWeightedCompSymbol_affine_exp_iff (α := 1) one_ne_zero).mp hbad'
    norm_num at hc
  exact ⟨a, b, c, hp, ψ, φ, hψφ, ha1, hb0, hc1, isConjugation_fockConj hp, hsymm, heig,
    ⟨ψ', hψ'φ, hnot_symm⟩, hnot_sym⟩

/-- Concrete nontrivial unit-slope (`‖A‖ = 1`) witness on `BargmannFockSpace 1`:
for `a = 1, b = 0, c = 1`, the translation-weighted composition operator with `A = 1`, `B = I`,
`C = 1`, `D = I` is bounded and `fockConj 1`-symmetric, whereas perturbing `D` to `2 * I` breaks
boundedness on `BargmannFockSpace 1`. -/
theorem exists_nontrivial_unit_slope_isCSymmetric_weightedComp :
    ∃ (hp : IsFockConjParams 1 1 0 1) (ψ φ : ℂ → ℂ) (hψφ : IsFockWeightedCompSymbol 1 ψ φ),
      PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp) (fockWeightedComp 1 ψ φ hψφ) ∧
        ¬ IsFockWeightedCompSymbol 1 (fun z ↦ 1 * Complex.exp ((2 * I) * z)) φ := by
  have hp : IsFockConjParams 1 1 0 1 := ⟨by simp, by simp, by simp⟩
  let ψ : ℂ → ℂ := fun z ↦ 1 * Complex.exp (I * z)
  let φ : ℂ → ℂ := fun z ↦ 1 * z + I
  have hcond : ‖(1 : ℂ)‖ = 1 ∧ I + (1 : ℂ) * 1 * conj I = 0 := by
    refine ⟨norm_one, ?_⟩
    simp
  have hψφ : IsFockWeightedCompSymbol 1 ψ φ :=
    isFockWeightedCompSymbol_affine_exp 1 1 I 1 I (Or.inr hcond)
  have hsymm :
      PaperLib.ContinuousLinearMap.IsCSymmetric (fockConj 1 hp)
        (fockWeightedComp 1 ψ φ hψφ) := by
    rw [isCSymmetric_fockConj_fockWeightedComp_iff ⟨0, by simp [ψ]⟩ hψφ hp]
    exact ⟨1, I, 1, I, one_ne_zero, fun _ ↦ rfl, fun _ ↦ rfl, by simp, Or.inr hcond⟩
  have hnot : ¬ IsFockWeightedCompSymbol 1 (fun z ↦ 1 * Complex.exp ((2 * I) * z)) φ := by
    intro hbad
    have hc := (isFockWeightedCompSymbol_affine_exp_iff (α := 1) one_ne_zero).mp hbad
    rcases hc with hlt | ⟨_, hE⟩
    · norm_num at hlt
    · simp only [Complex.ofReal_one, one_mul, Complex.conj_I] at hE
      have him := congrArg Complex.im hE
      norm_num at him
  exact ⟨hp, ψ, φ, hψφ, hsymm, hnot⟩

end HaiKhoiComplexSymmetry

end Complex
