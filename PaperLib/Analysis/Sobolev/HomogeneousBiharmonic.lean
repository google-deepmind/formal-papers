module

public import PaperLib.Analysis.Sobolev.Rellich
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Distribution.TestFunction.Dilation
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.MeasureTheory.Function.Lp.Dilation

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Second-Order Sobolev Space `DotH2`

This module constructs and develops the real homogeneous second-order Sobolev space
`BiharmonicSchrodinger.DotH2 E` on any finite-dimensional real inner product space `E` equipped
with canonical Lebesgue volume `volume`:

1. **Test-function Laplacian and Hilbert space `DotH2 E`**:
   the `L²(E)` Laplacian `laplacianTestFunctionLp φ`, the closed subspace `dotH2Submodule E`
   spanned by `{Δφ : φ ∈ C_c^∞(E)}` in `Lp ℝ 2 (volume : Measure E)`, the complete real
   Hilbert space `DotH2 E`, the isometric embedding `DotH2.laplacian : DotH2 E →L[ℝ] L²(E)`,
   and the dense test-function inclusion `DotH2.ofTestFunctionₗ`.
2. **Injectivity, critical Sobolev embedding, weak-Laplacian duality, and Rellich inequality
   (`5 ≤ finrank ℝ E`)**:
   injectivity of `φ ↦ Δφ` on test functions, continuous linear extension
   `DotH2.toCriticalLp` into `L^{2n/(n-4)}(E)` with weak-Laplacian duality
   `∫ (toCriticalLp hn u) Δφ = ∫ (laplacian u) φ` and injectivity `DotH2.toCriticalLp_injective`,
   and the sharp Davies–Hinz Rellich embedding `DotH2.toRellichLp` showing
   `∫ x, (toCriticalLp hn u x)² / ‖x‖⁴ ≤ (16 / (n² (n - 4)²)) * ‖u‖²`.
3. **Inhomogeneous `W^{2,2}` bridge, scaling dilations, radiality, and non-vacuity witness**:
   continuous embedding `DotH2.ofWkp : Wkp volume ⊤ 2 2 →L[ℝ] DotH2 E` (injective for
   `0 < finrank ℝ E` and preserving the `L^{2n/(n-4)}` representative for `5 ≤ finrank ℝ E`),
   isometric scaling equivalences `DotH2.dilate r hr` intertwining `r^{(n-4)/2} u(r ·)`,
   orthogonal invariance predicate `DotH2.IsRadial`, and the concrete 5D Gaussian witness
   `exists_nonzero_dotH2_witness`.

## Main declarations

* `BiharmonicSchrodinger.laplacianTestFunctionLp`, `BiharmonicSchrodinger.laplacianTestFunctionLpₗ`
* `BiharmonicSchrodinger.dotH2Submodule`, `BiharmonicSchrodinger.DotH2`
* `BiharmonicSchrodinger.DotH2.laplacian`, `BiharmonicSchrodinger.DotH2.inner_eq`,
  `BiharmonicSchrodinger.DotH2.ext_laplacian`
* `BiharmonicSchrodinger.DotH2.ofTestFunctionₗ`,
  `BiharmonicSchrodinger.DotH2.denseRange_ofTestFunctionₗ`
* `BiharmonicSchrodinger.eq_of_laplacian_ae_eq`,
  `BiharmonicSchrodinger.laplacianTestFunctionLp_injective`,
  `BiharmonicSchrodinger.DotH2.ofTestFunctionₗ_injective`
* `BiharmonicSchrodinger.one_le_criticalSobolevExponent`,
  `BiharmonicSchrodinger.DotH2.toCriticalLp`,
  `BiharmonicSchrodinger.DotH2.exists_const_norm_toCriticalLp_le`,
  `BiharmonicSchrodinger.DotH2.integral_toCriticalLp_mul_laplacian`,
  `BiharmonicSchrodinger.DotH2.toCriticalLp_injective`
* `BiharmonicSchrodinger.DotH2.toRellichLp`,
  `BiharmonicSchrodinger.DotH2.toRellichLp_ae`,
  `BiharmonicSchrodinger.DotH2.integrable_value_sq_div_norm_pow_four`,
  `BiharmonicSchrodinger.DotH2.integral_value_sq_div_norm_pow_four_le`
* `BiharmonicSchrodinger.DotH2.ofWkp`, `BiharmonicSchrodinger.DotH2.laplacian_ofWkp`,
  `BiharmonicSchrodinger.DotH2.toCriticalLp_ofWkp_ae`,
  `BiharmonicSchrodinger.DotH2.ofWkp_injective`
* `BiharmonicSchrodinger.DotH2.dilate`, `BiharmonicSchrodinger.DotH2.laplacian_dilate`,
  `BiharmonicSchrodinger.DotH2.toCriticalLp_dilate`, `BiharmonicSchrodinger.DotH2.IsRadial`
* `BiharmonicSchrodinger.exists_nonzero_dotH2_witness`

## References

* Maicon Hespanha, Renzo Scarpelli, *Blow-up results for Inhomogeneous fourth-order nonlinear
  Schrödinger Equation*, arXiv:2507.05518 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Laplacian NNReal Real
  RealInnerProductSpace Topology

section DotH2Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `L²(E)` representative of the classical Laplacian `Δφ` of a whole-space test function
`φ : 𝓓((⊤ : Opens E), ℝ)`. -/
def laplacianTestFunctionLp (φ : 𝓓((⊤ : Opens E), ℝ)) : Lp ℝ 2 (volume : Measure E) :=
  TestFunction.ambientToLp ℝ 2 (volume : Measure E)
    (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) φ)

/-- Definitional unfolding of `BiharmonicSchrodinger.laplacianTestFunctionLp`. -/
theorem laplacianTestFunctionLp_def :
    (laplacianTestFunctionLp (E := E)) = fun φ ↦
      TestFunction.ambientToLp ℝ 2 (volume : Measure E)
        (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) φ) := by
  funext φ; rw [laplacianTestFunctionLp]

/-- `BiharmonicSchrodinger.laplacianTestFunctionLp` maps `0` to `0`. -/
@[simp, grind =]
theorem laplacianTestFunctionLp_zero :
    laplacianTestFunctionLp (0 : 𝓓((⊤ : Opens E), ℝ)) = 0 := by
  rw [laplacianTestFunctionLp, map_zero, map_zero]

/-- `BiharmonicSchrodinger.laplacianTestFunctionLp` preserves addition. -/
@[simp, grind =]
theorem laplacianTestFunctionLp_add (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    laplacianTestFunctionLp (φ + ψ) = laplacianTestFunctionLp φ + laplacianTestFunctionLp ψ := by
  simp only [laplacianTestFunctionLp, map_add]

/-- `BiharmonicSchrodinger.laplacianTestFunctionLp` preserves negation. -/
@[simp, grind =]
theorem laplacianTestFunctionLp_neg (φ : 𝓓((⊤ : Opens E), ℝ)) :
    laplacianTestFunctionLp (-φ) = -laplacianTestFunctionLp φ := by
  simp only [laplacianTestFunctionLp, map_neg]

/-- `BiharmonicSchrodinger.laplacianTestFunctionLp` preserves subtraction. -/
@[simp, grind =]
theorem laplacianTestFunctionLp_sub (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    laplacianTestFunctionLp (φ - ψ) = laplacianTestFunctionLp φ - laplacianTestFunctionLp ψ := by
  simp only [laplacianTestFunctionLp, map_sub]

/-- `BiharmonicSchrodinger.laplacianTestFunctionLp` preserves real scalar multiplication. -/
@[simp, grind =]
theorem laplacianTestFunctionLp_smul (c : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    laplacianTestFunctionLp (c • φ) = c • laplacianTestFunctionLp φ := by
  simp only [laplacianTestFunctionLp, map_smul]

/-- Pointwise almost-everywhere identification of `laplacianTestFunctionLp φ` with `Δφ`. -/
theorem laplacianTestFunctionLp_apply_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (laplacianTestFunctionLp φ : E → ℝ) =ᵐ[volume] Δ (φ : E → ℝ) := by
  rw [laplacianTestFunctionLp]
  refine (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) _).trans ?_
  exact .of_forall fun x ↦ TestFunction.laplacianCLM_apply φ x

variable (E) in
/-- Linear map assigning to each whole-space test function `φ` the `L²(E)` class of `Δφ`. -/
def laplacianTestFunctionLpₗ :
    𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun := laplacianTestFunctionLp
  map_add' := laplacianTestFunctionLp_add
  map_smul' := laplacianTestFunctionLp_smul

/-- Definitional unfolding of `BiharmonicSchrodinger.laplacianTestFunctionLpₗ`. -/
theorem laplacianTestFunctionLpₗ_def :
    (laplacianTestFunctionLpₗ E : 𝓓((⊤ : Opens E), ℝ) → Lp ℝ 2 (volume : Measure E)) =
      laplacianTestFunctionLp := by
  funext φ; simp only [laplacianTestFunctionLpₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- Evaluation of `BiharmonicSchrodinger.laplacianTestFunctionLpₗ`. -/
@[simp, grind =]
theorem laplacianTestFunctionLpₗ_apply (φ : 𝓓((⊤ : Opens E), ℝ)) :
    laplacianTestFunctionLpₗ E φ = laplacianTestFunctionLp φ := by
  simp only [laplacianTestFunctionLpₗ, LinearMap.coe_mk, AddHom.coe_mk]

variable (E) in
/-- The closed subspace of `Lp ℝ 2 (volume : Measure E)` formed by the closure of Laplacians
`Δφ` of smooth compactly supported test functions `φ ∈ C_c^∞(E)`. -/
def dotH2Submodule : ClosedSubmodule ℝ (Lp ℝ 2 (volume : Measure E)) :=
  (LinearMap.range (laplacianTestFunctionLpₗ E)).closure

/-- Definitional unfolding of `BiharmonicSchrodinger.dotH2Submodule`. -/
theorem dotH2Submodule_def :
    dotH2Submodule E = (LinearMap.range (laplacianTestFunctionLpₗ E)).closure := by
  rw [dotH2Submodule]

/-- The underlying set of `dotH2Submodule E` is the `L²(E)` closure of
`Set.range laplacianTestFunctionLp`. -/
theorem coe_dotH2Submodule :
    (dotH2Submodule E : Set (Lp ℝ 2 (volume : Measure E))) =
      closure (Set.range (laplacianTestFunctionLp (E := E))) := by
  rw [dotH2Submodule, Submodule.coe_closure, LinearMap.coe_range,
    laplacianTestFunctionLpₗ_def]

end DotH2Space

/-- The real homogeneous second-order Sobolev space `\dot{H}^2(E)`, realized as a Hilbert space
isometrically isomorphic to the closed subspace `dotH2Submodule E ⊆ L²(E)` of Laplacians
`{Δφ : φ ∈ C_c^∞(E)}` with norm `‖u‖ = ‖u.toLp‖ = ‖Δu‖_{L²}`. -/
@[ext]
structure DotH2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- The `L²(E)` weak Laplacian representative of `u`. -/
  toLp : Lp ℝ 2 (volume : Measure E)
  /-- Membership of `toLp` in the closed closure of test-function Laplacians. -/
  mem_dotH2Submodule : toLp ∈ dotH2Submodule E

namespace DotH2

section DotH2API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

instance : Zero (DotH2 E) := ⟨⟨0, (dotH2Submodule E).zero_mem⟩⟩

instance : Add (DotH2 E) :=
  ⟨fun u v ↦ ⟨u.toLp +
      v.toLp, (dotH2Submodule E).add_mem u.mem_dotH2Submodule v.mem_dotH2Submodule⟩⟩

instance : Neg (DotH2 E) := ⟨fun u ↦ ⟨-u.toLp, (dotH2Submodule E).neg_mem u.mem_dotH2Submodule⟩⟩

instance : Sub (DotH2 E) :=
  ⟨fun u v ↦ ⟨u.toLp -
      v.toLp, (dotH2Submodule E).sub_mem u.mem_dotH2Submodule v.mem_dotH2Submodule⟩⟩

instance : SMul ℕ (DotH2 E) :=
  ⟨fun n u ↦ ⟨n • u.toLp, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n u.toLp]
    exact (dotH2Submodule E).smul_mem (n : ℝ) u.mem_dotH2Submodule⟩⟩

instance : SMul ℤ (DotH2 E) :=
  ⟨fun n u ↦ ⟨n • u.toLp, by
    rw [← Int.cast_smul_eq_zsmul ℝ n u.toLp]
    exact (dotH2Submodule E).smul_mem (n : ℝ) u.mem_dotH2Submodule⟩⟩

instance : SMul ℝ (DotH2 E) :=
  ⟨fun r u ↦ ⟨r • u.toLp, (dotH2Submodule E).smul_mem r u.mem_dotH2Submodule⟩⟩

/-- The `L²` Laplacian of `0 : DotH2 E` is `0`. -/
@[simp] theorem toLp_zero : (0 : DotH2 E).toLp = 0 := rfl

/-- `toLp` preserves addition. -/
@[simp] theorem toLp_add (u v : DotH2 E) : (u + v).toLp = u.toLp + v.toLp := rfl

/-- `toLp` preserves negation. -/
@[simp] theorem toLp_neg (u : DotH2 E) : (-u).toLp = -u.toLp := rfl

/-- `toLp` preserves subtraction. -/
@[simp] theorem toLp_sub (u v : DotH2 E) : (u - v).toLp = u.toLp - v.toLp := rfl

/-- `toLp` preserves real scalar multiplication. -/
@[simp] theorem toLp_smul (r : ℝ) (u : DotH2 E) : (r • u).toLp = r • u.toLp := rfl

instance : NormedAddCommGroup (DotH2 E) :=
  let : AddCommGroup (DotH2 E) :=
    Function.Injective.addCommGroup DotH2.toLp (fun _ _ h ↦ DotH2.ext h)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  NormedAddCommGroup.induced (DotH2 E) (Lp ℝ 2 (volume : Measure E))
    ({ toFun := DotH2.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      DotH2 E →+ Lp ℝ 2 (volume : Measure E))
    (fun _ _ h ↦ DotH2.ext h)

instance : Inner ℝ (DotH2 E) := ⟨fun u v ↦ ⟪u.toLp, v.toLp⟫_ℝ⟩

instance : InnerProductSpace ℝ (DotH2 E) where
  one_smul u := DotH2.ext (one_smul ℝ u.toLp)
  mul_smul r s u := DotH2.ext (mul_smul r s u.toLp)
  smul_zero r := DotH2.ext (smul_zero r)
  smul_add r u v := DotH2.ext (smul_add r u.toLp v.toLp)
  add_smul r s u := DotH2.ext (add_smul r s u.toLp)
  zero_smul u := DotH2.ext (zero_smul ℝ u.toLp)
  norm_smul_le r u := norm_smul_le r u.toLp
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.toLp
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.toLp v.toLp
  add_left u v w := inner_add_left u.toLp v.toLp w.toLp
  smul_left u v r := inner_smul_left u.toLp v.toLp r

instance : CompleteSpace (DotH2 E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hisom : Isometry (DotH2.toLp (E := E)) := Isometry.of_dist_eq fun _ _ ↦ rfl
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hisom.uniformContinuous.comp_cauchySeq hu)
    have hl_mem : l ∈ dotH2Submodule E :=
      (dotH2Submodule E).isClosed.mem_of_tendsto hl
        (Filter.Eventually.of_forall fun n ↦ (u n).mem_dotH2Submodule)
    refine ⟨⟨l, hl_mem⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hl ε hε] with n hn
    exact hn

/-- The isometric inclusion recording the `L²(E)` Laplacian `Δu` of `u : DotH2 E`. -/
def laplacian : DotH2 E →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  ({ toFun := DotH2.toLp
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
      DotH2 E →ₗ[ℝ] Lp ℝ 2 (volume : Measure E)).mkContinuous 1 fun u ↦ by
    rw [one_mul]; rfl

/-- Definitional unfolding of `BiharmonicSchrodinger.DotH2.laplacian`. -/
theorem laplacian_def :
    (DotH2.laplacian (E := E) : DotH2 E → Lp ℝ 2 (volume : Measure E)) = DotH2.toLp := by
  funext u
  rw [DotH2.laplacian, LinearMap.mkContinuous_apply]
  rfl

/-- Evaluation of `BiharmonicSchrodinger.DotH2.laplacian`. -/
theorem laplacian_apply (u : DotH2 E) :
    DotH2.laplacian u = u.toLp := by
  rw [DotH2.laplacian_def]

/-- `BiharmonicSchrodinger.DotH2.laplacian` is an isometry: `‖DotH2.laplacian u‖ = ‖u‖`. -/
@[simp, grind =]
theorem norm_laplacian (u : DotH2 E) : ‖DotH2.laplacian u‖ = ‖u‖ := by
  rw [DotH2.laplacian_apply]; rfl

/-- Inner product identity on `DotH2 E`:
`⟪u, v⟫_ℝ = ∫ x, DotH2.laplacian u x * DotH2.laplacian v x`. -/
theorem inner_eq (u v : DotH2 E) :
    ⟪u, v⟫_ℝ = ∫ x, DotH2.laplacian u x * DotH2.laplacian v x := by
  change ⟪u.toLp, v.toLp⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  rw [DotH2.laplacian_apply, DotH2.laplacian_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Extensionality for `DotH2 E` via `DotH2.laplacian`. -/
theorem ext_laplacian {u v : DotH2 E} (h : DotH2.laplacian u = DotH2.laplacian v) : u = v := by
  rw [DotH2.laplacian_apply, DotH2.laplacian_apply] at h
  exact DotH2.ext h

/-- The canonical linear map sending a whole-space test function `φ` into `DotH2 E`. -/
def ofTestFunctionₗ : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] DotH2 E where
  toFun φ := ⟨laplacianTestFunctionLp φ,
    Submodule.mem_closure_iff.2
      (Submodule.le_topologicalClosure _ ⟨φ, laplacianTestFunctionLpₗ_apply φ⟩)⟩
  map_add' _ _ := DotH2.ext (laplacianTestFunctionLp_add _ _)
  map_smul' _ _ := DotH2.ext (laplacianTestFunctionLp_smul _ _)

/-- Definitional unfolding of `BiharmonicSchrodinger.DotH2.ofTestFunctionₗ`. -/
theorem ofTestFunctionₗ_def (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (DotH2.ofTestFunctionₗ φ).toLp = laplacianTestFunctionLp φ := by
  rw [DotH2.ofTestFunctionₗ]
  rfl

/-- `DotH2.laplacian` applied to an embedded test function equals `laplacianTestFunctionLp φ`.
-/
@[simp, grind =]
theorem laplacian_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    DotH2.laplacian (DotH2.ofTestFunctionₗ φ) = laplacianTestFunctionLp φ := by
  rw [DotH2.laplacian_apply, DotH2.ofTestFunctionₗ_def]

/-- Almost everywhere, `DotH2.laplacian (DotH2.ofTestFunctionₗ φ)` equals `Δφ`. -/
theorem laplacian_ofTestFunctionₗ_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (DotH2.laplacian (DotH2.ofTestFunctionₗ φ) : E → ℝ) =ᵐ[volume] Δ (φ : E → ℝ) := by
  rw [DotH2.laplacian_ofTestFunctionₗ]
  exact laplacianTestFunctionLp_apply_ae φ

/-- The `DotH2` norm of an embedded test function equals `‖laplacianTestFunctionLp φ‖`. -/
theorem norm_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖DotH2.ofTestFunctionₗ φ‖ = ‖laplacianTestFunctionLp φ‖ := by
  rw [← DotH2.norm_laplacian, DotH2.laplacian_ofTestFunctionₗ]

/-- Test functions have dense range in `DotH2 E`. -/
theorem denseRange_ofTestFunctionₗ : DenseRange (DotH2.ofTestFunctionₗ (E := E)) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hu : u.toLp ∈ closure (Set.range (laplacianTestFunctionLp (E := E))) := by
    rw [← coe_dotH2Submodule]
    exact u.mem_dotH2Submodule
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hu ε hε
  refine ⟨φ, ?_⟩
  rw [dist_eq_norm, ← DotH2.norm_laplacian, map_sub, DotH2.laplacian_ofTestFunctionₗ,
    DotH2.laplacian_apply, ← dist_eq_norm]
  exact hdist

end DotH2API
end DotH2

section JointSubsequence

private lemma exists_joint_seq_tendsto_ae {α G₁ G₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₁ p₂ : ℝ≥0∞} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {u₁ : ℕ → Lp G₁ p₁ μ} {u₂ : ℕ → Lp G₂ p₂ μ}
    {l₁ : Lp G₁ p₁ μ} {l₂ : Lp G₂ p₂ μ}
    (h₁ : Tendsto u₁ atTop (𝓝 l₁)) (h₂ : Tendsto u₂ atTop (𝓝 l₂)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ x ∂μ, Tendsto (fun j ↦ u₁ (ns j) x) atTop (𝓝 (l₁ x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j ↦ u₂ (ns j) x) atTop (𝓝 (l₂ x))) := by
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_, hae₂⟩
  filter_upwards [hae₁] with x hx
  exact hx.comp hns₂.tendsto_atTop

end JointSubsequence

section SobolevAndRellichEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On `E` with `5 ≤ finrank ℝ E`, two compactly supported smooth test functions whose classical
Laplacians agree almost everywhere are equal. -/
theorem eq_of_laplacian_ae_eq (hn : 5 ≤ Module.finrank ℝ E) {φ₁ φ₂ : 𝓓((⊤ : Opens E), ℝ)}
    (h : Δ (φ₁ : E → ℝ) =ᵐ[volume] Δ (φ₂ : E → ℝ)) : φ₁ = φ₂ := by
  have hnpos : 0 < Module.finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hnull : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  let ψ : 𝓓((⊤ : Opens E), ℝ) := φ₁ - φ₂
  have hΔψ : Δ (ψ : E → ℝ) =ᵐ[volume] 0 := by
    have hlin : Δ (ψ : E → ℝ) = Δ (φ₁ : E → ℝ) - Δ (φ₂ : E → ℝ) := by
      ext x
      simp only [Pi.sub_apply, ← TestFunction.laplacianCLM_apply]
      simp [ψ]
    rw [hlin]
    filter_upwards [h] with x hx
    simp [hx]
  have hrell := integral_testFunction_sq_div_norm_pow_four_le hn ψ
  have hJ : ∫ x, (Δ (ψ : E → ℝ) x) ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hΔψ] with x hx
    simp [hx]
  have hI0 : ∫ x, (ψ : E → ℝ) x ^ 2 / ‖x‖ ^ 4 = 0 := by
    have hnonneg : 0 ≤ ∫ x, (ψ : E → ℝ) x ^ 2 / ‖x‖ ^ 4 :=
      integral_nonneg fun x ↦ by positivity
    rw [hJ, mul_zero] at hrell
    exact le_antisymm hrell.2 hnonneg
  have hae_div : (fun x ↦ (ψ : E → ℝ) x ^ 2 / ‖x‖ ^ 4) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hrell.1).1 hI0
  have hae_ψ : (ψ : E → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hae_div, hnull] with x hx hne
    have hx4 : ‖x‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.2 hne)
    exact sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hx).resolve_right hx4)
  have hψ0 : (ψ : E → ℝ) = 0 := Measure.eq_of_ae_eq hae_ψ ψ.continuous continuous_zero
  have hsub : φ₁ - φ₂ = 0 := DFunLike.coe_injective hψ0
  exact sub_eq_zero.1 hsub

/-- For `5 ≤ finrank ℝ E`, `laplacianTestFunctionLp` is injective on whole-space test functions.
-/
theorem laplacianTestFunctionLp_injective (hn : 5 ≤ Module.finrank ℝ E) :
    Function.Injective (laplacianTestFunctionLp (E := E)) := by
  intro φ₁ φ₂ h
  refine eq_of_laplacian_ae_eq hn ?_
  have hcoe : (laplacianTestFunctionLp φ₁ : E → ℝ) =ᵐ[volume]
      (laplacianTestFunctionLp φ₂ : E → ℝ) := by rw [h]
  exact (laplacianTestFunctionLp_apply_ae φ₁).symm.trans
    (hcoe.trans (laplacianTestFunctionLp_apply_ae φ₂))

/-- For `5 ≤ finrank ℝ E`, `DotH2.ofTestFunctionₗ` is injective on whole-space test functions. -/
theorem DotH2.ofTestFunctionₗ_injective (hn : 5 ≤ Module.finrank ℝ E) :
    Function.Injective (DotH2.ofTestFunctionₗ (E := E)) := fun _ _ h ↦
  laplacianTestFunctionLp_injective hn
    (by simpa only [DotH2.laplacian_ofTestFunctionₗ] using congrArg DotH2.laplacian h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `5 ≤ finrank ℝ E`, the second-order critical Sobolev exponent `2n / (n - 4)` satisfies
`1 ≤ 2n / (n - 4)`. -/
theorem one_le_criticalSobolevExponent (hn : 5 ≤ Module.finrank ℝ E) :
    1 ≤ ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)) := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4 := by linarith
  exact ENNReal.one_le_ofReal.2 ((one_le_div hn4).2 (by linarith))

private lemma exists_const_norm_ambientToLp_le (hn : 5 ≤ Module.finrank ℝ E) :
    let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖TestFunction.ambientToLp ℝ
          (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
          (volume : Measure E) φ‖ ≤
        C * ‖DotH2.ofTestFunctionₗ φ‖ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  obtain ⟨C, hCpos, hC⟩ :=
    Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM (E := E) hn
  refine ⟨C, hCpos, fun φ ↦ ?_⟩
  let q : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))
  let w : Wkp (volume : Measure E) ⊤ 2 2 :=
    Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 φ
  have h1 : ‖TestFunction.ambientToLp ℝ q (volume : Measure E) φ‖ₑ =
      eLpNorm (Wkp.value 2 w) q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    let f : E → ℝ := Wkp.value 2 w
    change ‖TestFunction.ambientToLp ℝ q (volume : Measure E) φ‖ₑ = eLpNorm f q _
    rw [Lp.eNorm_def, Opens.coe_top, Measure.restrict_univ]
    refine eLpNorm_congr_ae ?_
    have hv := Wkp.value_ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 φ
    have htae := testFunctionLp_apply_ae (mu := (volume : Measure E))
      (Omega := (⊤ : Opens E)) 2 φ
    have hheq : ae (volume : Measure E) =
        ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [← hheq] at htae
    filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := (volume : Measure E)) φ,
      htae] with x hx1 hx2
    dsimp only [f]
    rw [hx1, hv, hx2]
  have h2 : ‖Wkp.weakLaplacianCLM w‖ₑ = ‖DotH2.ofTestFunctionₗ φ‖ₑ := by
    have heq : ‖Wkp.weakLaplacianCLM w‖ = ‖DotH2.ofTestFunctionₗ φ‖ := by
      have hcast : ‖Wkp.weakLaplacianCLM w‖ =
          ‖castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (by rw [Opens.coe_top, Measure.restrict_univ])
            (Wkp.weakLaplacianCLM w)‖ :=
        ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          (by rw [Opens.coe_top, Measure.restrict_univ])).norm_map _).symm
      rw [hcast, DotH2.norm_ofTestFunctionₗ]
      congr 1
      refine Lp.ext ?_
      have hwae := Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq (mu := (volume : Measure E))
        (Omega := ⊤) (p := 2) φ
      have hheq : ae (volume : Measure E) =
          ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
        rw [Opens.coe_top, Measure.restrict_univ]
      rw [Filter.EventuallyEq, ← hheq] at hwae
      filter_upwards [hwae, laplacianTestFunctionLp_apply_ae φ] with x hx1 hx2
      rw [coeFn_castLpₗᵢ, hx1, hx2]
    simp only [← ofReal_norm, heq]
  have hbound : ‖TestFunction.ambientToLp ℝ q (volume : Measure E) φ‖ₑ ≤
      ENNReal.ofReal C * ‖DotH2.ofTestFunctionₗ φ‖ₑ := by
    rw [h1, ← h2]
    exact hC w
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hbound
  simpa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le] using htoReal

namespace DotH2

/-- **Second-order critical Sobolev embedding on `DotH2 E` (`5 ≤ finrank ℝ E`)**:
the continuous linear extension `DotH2 E →L[ℝ] L^{2n/(n-4)}(E)` of the test-function inclusion
`φ ↦ φ`. -/
def toCriticalLp (hn : 5 ≤ Module.finrank ℝ E) :
    let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
    DotH2 E →L[ℝ]
      Lp ℝ (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
        (volume : Measure E) :=
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  (TestFunction.ambientToLp ℝ
    (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
    (volume : Measure E)).toLinearMap.extendOfNorm (DotH2.ofTestFunctionₗ (E := E))

/-- On embedded test functions, `DotH2.toCriticalLp` recovers the `L^{2n/(n-4)}` class of `φ`.
-/
@[simp]
theorem toCriticalLp_ofTestFunctionₗ (hn : 5 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
    DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ φ) =
      TestFunction.ambientToLp ℝ
        (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
        (volume : Measure E) φ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  obtain ⟨C, _, hC⟩ := exists_const_norm_ambientToLp_le (E := E) hn
  exact LinearMap.extendOfNorm_eq (DotH2.denseRange_ofTestFunctionₗ (E := E)) ⟨C, hC⟩ φ

/-- Almost everywhere, `DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ φ)` equals `φ`. -/
theorem toCriticalLp_ofTestFunctionₗ_ae (hn : 5 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ φ) : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  rw [DotH2.toCriticalLp_ofTestFunctionₗ hn φ]
  exact TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (ν := (volume : Measure E)) φ

/-- **Homogeneous second-order Sobolev inequality on `DotH2 E`**: there exists `C > 0`
depending only on `E` such that `‖DotH2.toCriticalLp hn u‖ ≤ C * ‖u‖` for all `u : DotH2 E`. -/
theorem exists_const_norm_toCriticalLp_le (hn : 5 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DotH2 E, ‖DotH2.toCriticalLp hn u‖ ≤ C * ‖u‖ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  obtain ⟨C, hCpos, hC⟩ := exists_const_norm_ambientToLp_le (E := E) hn
  exact ⟨C, hCpos, LinearMap.norm_extendOfNorm_apply_le
    (DotH2.denseRange_ofTestFunctionₗ (E := E)) C hC⟩

/-- **Weak-Laplacian duality on `DotH2 E`**: for `5 ≤ finrank ℝ E`, every `u : DotH2 E`, and
every test function `φ : 𝓓((⊤ : Opens E), ℝ)`,
`∫ x, DotH2.toCriticalLp hn u x * Δ (φ : E → ℝ) x = ∫ x, DotH2.laplacian u x * (φ : E → ℝ) x`.
-/
theorem integral_toCriticalLp_mul_laplacian (hn : 5 ≤ Module.finrank ℝ E)
    (u : DotH2 E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, DotH2.toCriticalLp hn u x * Δ (φ : E → ℝ) x =
      ∫ x, DotH2.laplacian u x * (φ : E → ℝ) x := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let q : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  have hq'q : q'.HolderConjugate q := hqq'.symm
  let _ : q'.HolderConjugate q := hq'q
  let _ : Fact (1 ≤ q') := ⟨hq'q.one_le _ _⟩
  let lapφ : 𝓓((⊤ : Opens E), ℝ) := LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) φ
  let L₁ : DotH2 E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E) q' q
      (TestFunction.ambientToLp ℝ q' (volume : Measure E) lapφ)).comp (DotH2.toCriticalLp hn)
  let L₂ : DotH2 E →L[ℝ] ℝ :=
    (innerSL ℝ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) φ)).comp DotH2.laplacian
  have hL₁_eq (v : DotH2 E) :
      L₁ v = ∫ x, DotH2.toCriticalLp hn v x * Δ (φ : E → ℝ) x := by
    simp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards
      [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q') (ν := (volume : Measure E)) lapφ]
      with x hx
    rw [ContinuousLinearMap.mul_apply', hx, TestFunction.laplacianCLM_apply, mul_comm]
  have hL₂_eq (v : DotH2 E) :
      L₂ v = ∫ x, DotH2.laplacian v x * (φ : E → ℝ) x := by
    simp only [L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, TestFunction.inner_ambientToLp]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have heq : L₁ u = L₂ u := by
    refine (DotH2.denseRange_ofTestFunctionₗ (E := E)).induction_on u
      (isClosed_eq L₁.continuous L₂.continuous) fun ψ ↦ ?_
    rw [hL₁_eq, hL₂_eq]
    have h1 : ∫ x, DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ ψ) x * Δ (φ : E → ℝ) x =
        ∫ x, (ψ : E → ℝ) x * Δ (φ : E → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [DotH2.toCriticalLp_ofTestFunctionₗ_ae hn ψ] with x hx
      rw [hx]
    have h2 : ∫ x, DotH2.laplacian (DotH2.ofTestFunctionₗ ψ) x * (φ : E → ℝ) x =
        ∫ x, Δ (ψ : E → ℝ) x * (φ : E → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [DotH2.laplacian_ofTestFunctionₗ_ae ψ] with x hx
      rw [hx]
    rw [h1, h2]
    have hgreen :=
      (ψ.contDiff.of_le (by simp)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := (volume : Measure E)) φ
    simpa only [smul_eq_mul, mul_comm] using hgreen
  rw [← hL₁_eq u, ← hL₂_eq u, heq]

/-- **Injectivity of the critical Sobolev embedding on `DotH2 E`**: every `u : DotH2 E` is
uniquely determined by its `L^{2n/(n-4)}` representative `DotH2.toCriticalLp hn u`. -/
theorem toCriticalLp_injective (hn : 5 ≤ Module.finrank ℝ E) :
    Function.Injective (DotH2.toCriticalLp (E := E) hn) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have hae_u : (DotH2.toCriticalLp hn u : E → ℝ) =ᵐ[volume] 0 := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  have hloc : LocallyIntegrable (DotH2.laplacian u : E → ℝ) (volume : Measure E) :=
    (Lp.memLp (DotH2.laplacian u)).locallyIntegrable one_le_two
  have hae_lap : (DotH2.laplacian u : E → ℝ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc ↦ ?_
    let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨g, hg, hgc, fun _ _ ↦ trivial⟩
    have hdual := DotH2.integral_toCriticalLp_mul_laplacian hn u φ
    have hzero : ∫ x, DotH2.toCriticalLp hn u x * Δ (φ : E → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_u] with x hx
      simp [hx]
    rw [hzero] at hdual
    refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) hdual.symm
    change g x • DotH2.laplacian u x = DotH2.laplacian u x * (φ : E → ℝ) x
    rw [smul_eq_mul, mul_comm]; rfl
  refine DotH2.ext_laplacian (Lp.ext ?_)
  exact hae_lap.trans (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm

/-- Equivalence `DotH2.toCriticalLp hn u = 0 ↔ u = 0`. -/
@[simp]
theorem toCriticalLp_eq_zero_iff (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    DotH2.toCriticalLp hn u = 0 ↔ u = 0 :=
  (DotH2.toCriticalLp_injective hn).eq_iff' (map_zero _)

end DotH2

private lemma memLp_testFunction_div_norm_sq (hn : 5 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    MemLp (fun x : E ↦ (φ : E → ℝ) x / ‖x‖ ^ 2) 2 (volume : Measure E) := by
  have hint := (integral_testFunction_sq_div_norm_pow_four_le hn φ).1
  refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
  · exact (φ.continuous.aestronglyMeasurable.mul
      ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  · refine hint.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]

private noncomputable def rellichTestFunctionLpₗ (hn : 5 ≤ Module.finrank ℝ E) :
    𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun φ := (memLp_testFunction_div_norm_sq hn φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp [add_div])
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp [smul_eq_mul, mul_div_assoc])

private lemma norm_rellichTestFunctionLpₗ_le (hn : 5 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖rellichTestFunctionLpₗ hn φ‖ ≤
      (4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 4))) *
        ‖DotH2.ofTestFunctionₗ φ‖ := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  have hn4 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4 := by linarith
  let C : ℝ := 4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 4))
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).1 ?_
  have hLHS : ‖rellichTestFunctionLpₗ hn φ‖ ^ 2 = ∫ x, (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4 := by
    change ‖(memLp_testFunction_div_norm_sq hn φ).toLp _‖ ^ 2 = _
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_testFunction_div_norm_sq hn φ).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]
  have hRHS : ‖DotH2.ofTestFunctionₗ φ‖ ^ 2 = ∫ x, (Δ (φ : E → ℝ) x) ^ 2 := by
    rw [DotH2.norm_ofTestFunctionₗ, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [laplacianTestFunctionLp_apply_ae φ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hCsq : C ^ 2 =
      16 / ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2) := by
    dsimp [C]; field_simp; ring
  rw [hLHS, mul_pow, hCsq, hRHS]
  exact (integral_testFunction_sq_div_norm_pow_four_le hn φ).2

namespace DotH2

/-- **Davies–Hinz Rellich embedding on `DotH2 E` (`5 ≤ finrank ℝ E`)**:
the continuous linear extension `DotH2 E →L[ℝ] L²(E)` of `φ ↦ (x ↦ φ x / ‖x‖²)`. -/
def toRellichLp (hn : 5 ≤ Module.finrank ℝ E) :
    DotH2 E →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (rellichTestFunctionLpₗ hn).extendOfNorm (DotH2.ofTestFunctionₗ (E := E))

/-- Almost everywhere, `DotH2.toRellichLp hn (DotH2.ofTestFunctionₗ φ)` equals `φ x / ‖x‖²`. -/
theorem toRellichLp_ofTestFunctionₗ_ae (hn : 5 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (DotH2.toRellichLp hn (DotH2.ofTestFunctionₗ φ) : E → ℝ) =ᵐ[volume]
      fun x ↦ (φ : E → ℝ) x / ‖x‖ ^ 2 := by
  have heq : DotH2.toRellichLp hn (DotH2.ofTestFunctionₗ φ) = rellichTestFunctionLpₗ hn φ :=
    LinearMap.extendOfNorm_eq (DotH2.denseRange_ofTestFunctionₗ (E := E))
      ⟨_, norm_rellichTestFunctionLpₗ_le hn⟩ φ
  rw [heq]
  exact (memLp_testFunction_div_norm_sq hn φ).coeFn_toLp

/-- Sharp `L²` operator bound for `DotH2.toRellichLp`:
`‖DotH2.toRellichLp hn u‖ ≤ (4 / (n (n - 4))) * ‖u‖`. -/
theorem norm_toRellichLp_le (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    ‖DotH2.toRellichLp hn u‖ ≤
      (4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 4))) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (DotH2.denseRange_ofTestFunctionₗ (E := E)) _
    (norm_rellichTestFunctionLpₗ_le hn) u

/-- Almost everywhere, `DotH2.toRellichLp hn u` equals `x ↦ DotH2.toCriticalLp hn u x / ‖x‖²`. -/
theorem toRellichLp_ae (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    (DotH2.toRellichLp hn u : E → ℝ) =ᵐ[volume]
      fun x ↦ DotH2.toCriticalLp hn u x / ‖x‖ ^ 2 := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  obtain ⟨useq, hmem, hlim⟩ :=
    mem_closure_iff_seq_limit.1 ((DotH2.denseRange_ofTestFunctionₗ (E := E)) u)
  choose φ hφ using hmem
  have hφ_lim : Tendsto (fun k ↦ DotH2.ofTestFunctionₗ (φ k)) atTop (𝓝 u) :=
    hlim.congr fun k ↦ (hφ k).symm
  have h1 : Tendsto (fun k ↦ DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ (φ k)))
      atTop (𝓝 (DotH2.toCriticalLp hn u)) :=
    ((DotH2.toCriticalLp hn).continuous.tendsto u).comp hφ_lim
  have h2 : Tendsto (fun k ↦ DotH2.toRellichLp hn (DotH2.ofTestFunctionₗ (φ k)))
      atTop (𝓝 (DotH2.toRellichLp hn u)) :=
    ((DotH2.toRellichLp hn).continuous.tendsto u).comp hφ_lim
  obtain ⟨ns, _, hae1, hae2⟩ := exists_joint_seq_tendsto_ae h1 h2
  have htest1 (j : ℕ) :
      (DotH2.toCriticalLp hn (DotH2.ofTestFunctionₗ (φ (ns j))) : E → ℝ) =ᵐ[volume]
        (φ (ns j) : E → ℝ) :=
    DotH2.toCriticalLp_ofTestFunctionₗ_ae hn (φ (ns j))
  have htest2 (j : ℕ) :
      (DotH2.toRellichLp hn (DotH2.ofTestFunctionₗ (φ (ns j))) : E → ℝ) =ᵐ[volume]
        fun x ↦ (φ (ns j) : E → ℝ) x / ‖x‖ ^ 2 :=
    DotH2.toRellichLp_ofTestFunctionₗ_ae hn (φ (ns j))
  filter_upwards [hae1, hae2, ae_all_iff.2 htest1, ae_all_iff.2 htest2] with x hx1 hx2 ht1 ht2
  have h1' : Tendsto (fun j ↦ (φ (ns j) : E → ℝ) x) atTop
      (𝓝 (DotH2.toCriticalLp hn u x)) := hx1.congr fun j ↦ ht1 j
  have h2' : Tendsto (fun j ↦ (φ (ns j) : E → ℝ) x / ‖x‖ ^ 2) atTop
      (𝓝 (DotH2.toRellichLp hn u x)) := hx2.congr fun j ↦ ht2 j
  exact tendsto_nhds_unique h2' (h1'.div_const (‖x‖ ^ 2))

/-- **Integrability of the Rellich weighted square on `DotH2 E` (`5 ≤ finrank ℝ E`)**:
for every `u : DotH2 E`, `x ↦ (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4` is integrable on `E`.
-/
theorem integrable_value_sq_div_norm_pow_four (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    Integrable (fun x ↦ (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4) (volume : Measure E) := by
  have hint : Integrable (fun x ↦ ‖(DotH2.toRellichLp hn u : E → ℝ) x‖ ^ 2)
      (volume : Measure E) :=
    (Lp.memLp (DotH2.toRellichLp hn u)).integrable_norm_pow two_ne_zero
  refine hint.congr ?_
  filter_upwards [DotH2.toRellichLp_ae hn u] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]

/-- **Davies–Hinz multidimensional second-order Rellich inequality on `DotH2 E`**:
for `5 ≤ finrank ℝ E` and every `u : DotH2 E`,
`∫ x, (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4 ≤ (16 / (n² (n - 4)²)) * ‖u‖ ^ 2`. -/
theorem integral_value_sq_div_norm_pow_four_le (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    ∫ x, (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4 ≤
      (16 / ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2)) * ‖u‖ ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  have hn4 : (Module.finrank ℝ E : ℝ) - 4 ≠ 0 := by linarith
  have heq : ∫ x, (DotH2.toCriticalLp hn u x) ^ 2 / ‖x‖ ^ 4 =
      ‖DotH2.toRellichLp hn u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [DotH2.toRellichLp_ae hn u] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs, div_pow, ← pow_mul]
  rw [heq]
  have hbound : ‖DotH2.toRellichLp hn u‖ ^ 2 ≤
      ((4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 4))) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (DotH2.norm_toRellichLp_le hn u) 2
  refine hbound.trans_eq ?_
  field_simp; ring

end DotH2

end SobolevAndRellichEmbeddings

section WkpBridgeAndDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_restrict_top_eq :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_volume_of_restrict_top {F : Type*} {f g : E → F}
    (h : f =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] g) :
    f =ᵐ[volume] g := by
  have heq : ae (volume : Measure E) =
      ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rwa [Filter.EventuallyEq, heq]

variable (E) in
private noncomputable def weakLaplacianToLp :
    Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (volume_restrict_top_eq (E := E))).toLinearIsometry.toContinuousLinearMap.comp
    (Wkp.weakLaplacianCLM (mu := (volume : Measure E)) (Omega := ⊤) (p := 2))

private lemma weakLaplacianToLp_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    weakLaplacianToLp E (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2
      φ) = laplacianTestFunctionLp φ := by
  refine Lp.ext ?_
  have hwae := ae_eq_volume_of_restrict_top (Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq
    (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) φ)
  filter_upwards [hwae, laplacianTestFunctionLp_apply_ae φ] with x hx1 hx2
  change castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (E := E))
    (Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ 2 φ)) x = _
  rw [coeFn_castLpₗᵢ, hx1, hx2]

private lemma weakLaplacianToLp_mem_dotH2Submodule (w : Wkp (volume : Measure E) ⊤ 2 2) :
    weakLaplacianToLp E w ∈ dotH2Submodule E := by
  have hclosed : IsClosed {v : Wkp (volume : Measure E) ⊤ 2 2 |
      weakLaplacianToLp E v ∈ dotH2Submodule E} :=
    (dotH2Submodule E).isClosed.preimage (weakLaplacianToLp E).continuous
  refine (Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
    ENNReal.ofNat_ne_top 2).induction_on w hclosed fun φ ↦ ?_
  rw [weakLaplacianToLp_ofTestFunctionₗ]
  exact Submodule.mem_closure_iff.2
    (Submodule.le_topologicalClosure _ ⟨φ, laplacianTestFunctionLpₗ_apply φ⟩)

private def dotH2SubmoduleToDotH2 : dotH2Submodule E →L[ℝ] DotH2 E :=
  ({ toFun := fun u ↦ ⟨u.val, u.property⟩
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
      dotH2Submodule E →ₗ[ℝ] DotH2 E).mkContinuous 1 fun u ↦ by
    rw [one_mul]; rfl

namespace DotH2

/-- **Continuous embedding of `W^{2,2}(E)` into `DotH2 E`**: maps `w : Wkp volume ⊤ 2 2` to the
homogeneous element with `DotH2.laplacian (DotH2.ofWkp w) = cast (Wkp.weakLaplacianCLM w)`. -/
def ofWkp : Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] DotH2 E :=
  dotH2SubmoduleToDotH2.comp
    ((weakLaplacianToLp E).codRestrict (dotH2Submodule E) weakLaplacianToLp_mem_dotH2Submodule)

/-- `DotH2.laplacian (DotH2.ofWkp w)` is the cast of `Wkp.weakLaplacianCLM w` to `Lp ℝ 2 volume`.
-/
theorem laplacian_ofWkp (w : Wkp (volume : Measure E) ⊤ 2 2) :
    DotH2.laplacian (DotH2.ofWkp w) =
      castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (by rw [Opens.coe_top, Measure.restrict_univ]) (Wkp.weakLaplacianCLM w) := by
  rw [DotH2.laplacian_apply]
  rfl

/-- Almost everywhere, `DotH2.laplacian (DotH2.ofWkp w)` equals `Wkp.weakLaplacianCLM w`. -/
theorem laplacian_ofWkp_ae (w : Wkp (volume : Measure E) ⊤ 2 2) :
    (DotH2.laplacian (DotH2.ofWkp w) : E → ℝ) =ᵐ[volume] (Wkp.weakLaplacianCLM w : E → ℝ) := by
  rw [DotH2.laplacian_ofWkp]
  exact .of_forall fun x ↦ coeFn_castLpₗᵢ _ _ x

/-- On embedded test functions, `DotH2.ofWkp` agrees with `DotH2.ofTestFunctionₗ`. -/
theorem ofWkp_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    DotH2.ofWkp (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 φ) =
      DotH2.ofTestFunctionₗ φ :=
  DotH2.ext_laplacian <| by
    rw [DotH2.laplacian_ofWkp, DotH2.laplacian_ofTestFunctionₗ]
    exact weakLaplacianToLp_ofTestFunctionₗ φ

/-- For `5 ≤ finrank ℝ E`, `DotH2.toCriticalLp hn (DotH2.ofWkp w)` agrees almost everywhere
with `Wkp.value 2 w`. -/
theorem toCriticalLp_ofWkp_ae (hn : 5 ≤ Module.finrank ℝ E)
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    (DotH2.toCriticalLp hn (DotH2.ofWkp w) : E → ℝ) =ᵐ[volume] (Wkp.value 2 w : E → ℝ) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  obtain ⟨useq, hmem, hlim⟩ := mem_closure_iff_seq_limit.1
    ((Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top 2) w)
  choose φ hφ using hmem
  have hφ_lim : Tendsto (fun k ↦
      Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 (φ k))
      atTop (𝓝 w) :=
    hlim.congr fun k ↦ (hφ k).symm
  have h1 : Tendsto (fun k ↦ DotH2.toCriticalLp hn (DotH2.ofWkp (Wkp.ofTestFunctionₗ
      (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 (φ k))))
      atTop (𝓝 (DotH2.toCriticalLp hn (DotH2.ofWkp w))) :=
    (((DotH2.toCriticalLp hn).continuous.comp DotH2.ofWkp.continuous).tendsto w).comp hφ_lim
  have h2 : Tendsto (fun k ↦ castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (E := E))
      (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2
        (φ k))))
      atTop (𝓝 (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (E := E))
        (Wkp.value 2 w))) := by
    have ht := (((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (volume_restrict_top_eq (E := E))).continuous.comp (Wkp.valueL 2).continuous).tendsto
        w).comp hφ_lim
    rw [Function.comp_apply, Wkp.valueL_apply] at ht
    exact ht.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [Wkp.valueL_apply]
  obtain ⟨ns, _, hae1, hae2⟩ := exists_joint_seq_tendsto_ae h1 h2
  have htest1 (j : ℕ) :
      (DotH2.toCriticalLp hn (DotH2.ofWkp (Wkp.ofTestFunctionₗ
        (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2 (φ (ns j)))) : E → ℝ) =ᵐ[volume]
          (φ (ns j) : E → ℝ) := by
    rw [DotH2.ofWkp_ofTestFunctionₗ]
    exact DotH2.toCriticalLp_ofTestFunctionₗ_ae hn (φ (ns j))
  have htest2 (j : ℕ) :
      (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (E := E))
        (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2
          (φ (ns j)))) : E → ℝ) =ᵐ[volume] (φ (ns j) : E → ℝ) := by
    have hv := Wkp.value_ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2
      (φ (ns j))
    filter_upwards [ae_eq_volume_of_restrict_top (testFunctionLp_apply_ae
      (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 (φ (ns j)))] with x hx
    rw [coeFn_castLpₗᵢ, hv, hx]
  filter_upwards [hae1, hae2, ae_all_iff.2 htest1, ae_all_iff.2 htest2] with x hx1 hx2 ht1 ht2
  have h1' : Tendsto (fun j ↦ (φ (ns j) : E → ℝ) x) atTop
      (𝓝 (DotH2.toCriticalLp hn (DotH2.ofWkp w) x)) := hx1.congr fun j ↦ ht1 j
  have h2' : Tendsto (fun j ↦ (φ (ns j) : E → ℝ) x) atTop (𝓝 (Wkp.value 2 w x)) := by
    rw [coeFn_castLpₗᵢ] at hx2
    exact hx2.congr fun j ↦ ht2 j
  exact tendsto_nhds_unique h1' h2'

/-- For `0 < finrank ℝ E`, the embedding `DotH2.ofWkp` from `Wkp volume ⊤ 2 2` into `DotH2 E`
is injective. -/
theorem ofWkp_injective (hn : 0 < Module.finrank ℝ E) :
    Function.Injective (DotH2.ofWkp (E := E)) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have hlap0 : Wkp.weakLaplacianCLM w = 0 := by
    have h0 : DotH2.laplacian (DotH2.ofWkp w) = 0 := by rw [hw, map_zero]
    rw [DotH2.laplacian_ofWkp] at h0
    exact (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (volume_restrict_top_eq (E := E))).injective (h0.trans (map_zero _).symm)
  have hf_zero : (𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) = 0 := by
    refine Lp.ext ?_
    have hfour0 : (𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)) : Lp ℂ 2 volume) = 0 := by
      rw [hlap0, toComplexLp_zero, FourierTransform.fourier_zero]
    have hae_four := Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq w
    rw [hfour0] at hae_four
    filter_upwards [hae_four, Lp.coeFn_zero ℂ 2 (volume : Measure E), hnull] with ξ h1 h2 hne
    rw [h2, Pi.zero_apply] at h1
    have hcoeff : (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) ≠ 0 := by
      have hre : -(4 * π ^ 2 * ‖ξ‖ ^ 2) ≠ 0 := by
        have hxi : 0 < ‖ξ‖ := norm_pos_iff.2 hne
        have hpi : 0 < π := Real.pi_pos
        nlinarith [sq_pos_of_pos hxi, sq_pos_of_pos hpi]
      exact_mod_cast hre
    have hsmul : (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) *
        ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ = 0 := by
      simpa only [smul_eq_mul] using h1.symm
    exact ((mul_eq_zero.1 hsmul).resolve_left hcoeff).trans h2.symm
  have hval0 : Wkp.value 2 w = 0 := by
    rw [← norm_eq_zero, ← norm_toComplexLp, ← Lp.norm_fourier_eq, hf_zero, norm_zero]
  exact Wkp.ext 2 (hval0.trans (by rw [← Wkp.valueL_apply, map_zero]))

end DotH2

private lemma dilateLp_laplacianTestFunctionLp {r : ℝ} (hr : 0 < r) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr) (laplacianTestFunctionLp φ) =
      laplacianTestFunctionLp (r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) •
        TauCeti.dilateTestFunction (inv_pos.2 hr).ne'
          (show Set.MapsTo (fun x : E ↦ r⁻¹ • x) (⊤ : Opens E) (⊤ : Opens E)
            from fun _ _ ↦ Opens.mem_top _) φ) := by
  let hVO : Set.MapsTo (fun x : E ↦ r⁻¹ • x) (⊤ : Opens E) (⊤ : Opens E) :=
    fun _ _ ↦ Opens.mem_top _
  let φd : 𝓓((⊤ : Opens E), ℝ) := TauCeti.dilateTestFunction (inv_pos.2 hr).ne' hVO φ
  have hφd_coe : (φd : E → ℝ) = fun y ↦ (φ : E → ℝ) (r • y) := by
    ext y
    rw [TauCeti.dilateTestFunction_apply, inv_inv]
  have hΔφd : Δ (φd : E → ℝ) = fun x ↦ r ^ 2 * Δ (φ : E → ℝ) (r • x) := by
    rw [hφd_coe, TauCeti.laplacian_comp_smul_right r (φ : E → ℝ)]
    ext x; rw [smul_eq_mul]
  rw [laplacianTestFunctionLp_smul]
  refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ r • x) (volume : Measure E) volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure E) hr.ne'
  filter_upwards
    [Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℝ) (p := 2) (inv_pos.2 hr)
      (laplacianTestFunctionLp φ),
    Lp.coeFn_smul (r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2)) (laplacianTestFunctionLp φd),
    laplacianTestFunctionLp_apply_ae φd,
    hqmp.ae_eq_comp (laplacianTestFunctionLp_apply_ae φ)] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx4 ⊢
  rw [hx1, hx2, hx3, hΔφd, inv_inv]
  have hx4' : (laplacianTestFunctionLp φ : E → ℝ) (r • x) = Δ (φ : E → ℝ) (r • x) := hx4
  rw [hx4']
  have hpow1 : (r⁻¹) ^ (-((Module.finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal)) =
      r ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [ENNReal.toReal_ofNat, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
  have hpow2 : r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) * r ^ 2 =
      r ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  rw [hpow1, ← hpow2]
  ring

private lemma dilateLp_mem_dotH2Submodule {r : ℝ} (hr : 0 < r)
    {f : Lp ℝ 2 (volume : Measure E)} (hf : f ∈ (dotH2Submodule E : Set _)) :
    (volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr) f ∈ (dotH2Submodule E : Set _) := by
  rw [coe_dotH2Submodule] at hf ⊢
  refine MapsTo.closure (fun _ hmem ↦ ?_)
    ((volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr)).continuous hf
  rcases hmem with ⟨φ, rfl⟩
  rw [dilateLp_laplacianTestFunctionLp hr φ]
  exact Set.mem_range_self _

private lemma dilateLp_congr_r {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r = s)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (volume : Measure E).dilateLp ℝ 2 r hr f = (volume : Measure E).dilateLp ℝ 2 s hs f := by
  subst h; rfl

namespace DotH2

/-- **Isometric scaling dilation on `DotH2 E`**: for `r > 0`, `DotH2.dilate r hr` acts on
functions by `u ↦ r^{(n-4)/2} u(r ·)` and on `L²` Laplacians by
`Δu ↦ r^{n/2} (Δu)(r ·) = dilateLp ℝ 2 r⁻¹ (Δu)`. -/
def dilate (r : ℝ) (hr : 0 < r) : DotH2 E ≃ₗᵢ[ℝ] DotH2 E where
  toFun u := ⟨(volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr) u.toLp,
    dilateLp_mem_dotH2Submodule hr u.mem_dotH2Submodule⟩
  invFun u := ⟨(volume : Measure E).dilateLp ℝ 2 r hr u.toLp, by
    rw [← dilateLp_congr_r (inv_pos.2 (inv_pos.2 hr)) hr (inv_inv r)]
    exact dilateLp_mem_dotH2Submodule (inv_pos.2 hr) u.mem_dotH2Submodule⟩
  left_inv u := DotH2.ext <| by
    change (volume : Measure E).dilateLp ℝ 2 r hr
      ((volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr) u.toLp) = u.toLp
    rw [← LinearIsometryEquiv.trans_apply, ← Measure.dilateLp_mul hr (inv_pos.2 hr),
      dilateLp_congr_r (mul_pos hr (inv_pos.2 hr)) one_pos (mul_inv_cancel₀ hr.ne'),
      Measure.dilateLp_one]
  right_inv u := DotH2.ext <| by
    change (volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr)
      ((volume : Measure E).dilateLp ℝ 2 r hr u.toLp) = u.toLp
    rw [← LinearIsometryEquiv.trans_apply, ← Measure.dilateLp_mul (inv_pos.2 hr) hr,
      dilateLp_congr_r (mul_pos (inv_pos.2 hr) hr) one_pos (inv_mul_cancel₀ hr.ne'),
      Measure.dilateLp_one]
  map_add' _ _ := DotH2.ext (map_add _ _ _)
  map_smul' _ _ := DotH2.ext (map_smul _ _ _)
  norm_map' u := ((volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr)).norm_map u.toLp

/-- `DotH2.laplacian` intertwines `DotH2.dilate r hr` with `(volume : Measure E).dilateLp ℝ 2 r⁻¹`.
-/
@[simp]
theorem laplacian_dilate {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    DotH2.laplacian (DotH2.dilate r hr u) =
      (volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.2 hr) (DotH2.laplacian u) := by
  rw [DotH2.laplacian_apply, DotH2.laplacian_apply]
  dsimp only [DotH2.dilate]
  rfl

/-- Almost everywhere, `DotH2.laplacian (DotH2.dilate r hr u)` equals
`x ↦ r ^ (finrank ℝ E / 2) * DotH2.laplacian u (r • x)`. -/
theorem laplacian_dilate_ae {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    (DotH2.laplacian (DotH2.dilate r hr u) : E → ℝ) =ᵐ[volume]
      fun x ↦ r ^ ((Module.finrank ℝ E : ℝ) / 2) * DotH2.laplacian u (r • x) := by
  rw [DotH2.laplacian_dilate hr u]
  filter_upwards
    [Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℝ) (p := 2) (inv_pos.2 hr)
      (DotH2.laplacian u)] with x hx
  rw [hx, inv_inv, ENNReal.toReal_ofNat, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv,
    smul_eq_mul]

/-- `DotH2.dilate r hr` preserves the `DotH2` norm. -/
theorem norm_dilate {r : ℝ} (hr : 0 < r) (u : DotH2 E) :
    ‖DotH2.dilate r hr u‖ = ‖u‖ :=
  (DotH2.dilate r hr).norm_map u

/-- Dilation by `1` is the identity on `DotH2 E`. -/
@[simp, grind =]
theorem dilate_one (u : DotH2 E) : DotH2.dilate 1 one_pos u = u :=
  DotH2.ext_laplacian <| by
    rw [DotH2.laplacian_dilate,
      dilateLp_congr_r (inv_pos.2 one_pos) one_pos inv_one, Measure.dilateLp_one]

/-- Dilation composition law: `dilate (r * s) u = dilate s (dilate r u)`. -/
theorem dilate_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u : DotH2 E) :
    DotH2.dilate (r * s) (mul_pos hr hs) u = DotH2.dilate s hs (DotH2.dilate r hr u) := by
  refine DotH2.ext_laplacian ?_
  rw [DotH2.laplacian_dilate, DotH2.laplacian_dilate, DotH2.laplacian_dilate,
    dilateLp_congr_r (inv_pos.2 (mul_pos hr hs)) (mul_pos (inv_pos.2 hs) (inv_pos.2 hr))
      ((mul_inv r s).trans (mul_comm _ _)),
    Measure.dilateLp_mul (inv_pos.2 hs) (inv_pos.2 hr),
    LinearIsometryEquiv.trans_apply]

/-- The inverse of `DotH2.dilate r hr` is `DotH2.dilate r⁻¹ (inv_pos.2 hr)`. -/
@[simp, grind =]
theorem dilate_symm {r : ℝ} (hr : 0 < r) :
    (DotH2.dilate (E := E) r hr).symm = DotH2.dilate r⁻¹ (inv_pos.2 hr) := by
  refine LinearIsometryEquiv.ext fun u ↦ (DotH2.dilate r hr).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← DotH2.dilate_mul (inv_pos.2 hr) hr]
  have hcongr : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b), a = b →
      DotH2.dilate (E := E) a ha u = DotH2.dilate b hb u := by
    intro a b ha hb hab; subst hab; rfl
  rw [hcongr (mul_pos (inv_pos.2 hr) hr) one_pos (inv_mul_cancel₀ hr.ne'), DotH2.dilate_one]

/-- Action of `DotH2.dilate r hr` on embedded test functions. -/
@[simp]
theorem dilate_ofTestFunctionₗ {r : ℝ} (hr : 0 < r) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    DotH2.dilate r hr (DotH2.ofTestFunctionₗ φ) =
      DotH2.ofTestFunctionₗ (r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) •
        TauCeti.dilateTestFunction (inv_pos.2 hr).ne'
          (show Set.MapsTo (fun x : E ↦ r⁻¹ • x) (⊤ : Opens E) (⊤ : Opens E)
            from fun _ _ ↦ Opens.mem_top _) φ) :=
  DotH2.ext_laplacian <| by
    rw [DotH2.laplacian_dilate, DotH2.laplacian_ofTestFunctionₗ, DotH2.laplacian_ofTestFunctionₗ]
    exact dilateLp_laplacianTestFunctionLp hr φ

/-- `DotH2.toCriticalLp` intertwines `DotH2.dilate r hr` with the critical `L^{2n/(n-4)}`
normalized dilation `(volume : Measure E).dilateLp ℝ q r⁻¹ (inv_pos.2 hr)`. -/
@[simp]
theorem toCriticalLp_dilate (hn : 5 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (u : DotH2 E) :
    let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
    DotH2.toCriticalLp hn (DotH2.dilate r hr u) =
      (volume : Measure E).dilateLp ℝ
        (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4)))
        r⁻¹ (inv_pos.2 hr) (DotH2.toCriticalLp hn u) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let q : ℝ≥0∞ :=
    ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4 := by linarith
  have hq_nonneg : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) := by
    positivity
  have hq_toReal : q.toReal = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) :=
    ENNReal.toReal_ofReal hq_nonneg
  have hexp : ((Module.finrank ℝ E : ℝ) - 4) / 2 =
      (Module.finrank ℝ E : ℝ) / q.toReal := by
    rw [hq_toReal]
    have hnpos : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
    field_simp [hnpos, hn4.ne']
  refine (DotH2.denseRange_ofTestFunctionₗ (E := E)).induction_on u
    (isClosed_eq ((DotH2.toCriticalLp hn).continuous.comp (DotH2.dilate r hr).continuous)
      (((volume : Measure E).dilateLp ℝ q r⁻¹ (inv_pos.2 hr)).continuous.comp
        (DotH2.toCriticalLp hn).continuous)) fun φ ↦ ?_
  rw [DotH2.dilate_ofTestFunctionₗ hr, DotH2.toCriticalLp_ofTestFunctionₗ hn,
    DotH2.toCriticalLp_ofTestFunctionₗ hn]
  refine Lp.ext ?_
  let hVO : Set.MapsTo (fun x : E ↦ r⁻¹ • x) (⊤ : Opens E) (⊤ : Opens E) :=
    fun _ _ ↦ Opens.mem_top _
  let φd : 𝓓((⊤ : Opens E), ℝ) := TauCeti.dilateTestFunction (inv_pos.2 hr).ne' hVO φ
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ r • x) (volume : Measure E) volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure E) hr.ne'
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := (volume : Measure E))
      (r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) • φd),
    Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℝ) (p := q) (inv_pos.2 hr)
      (TestFunction.ambientToLp ℝ q (volume : Measure E) φ),
    hqmp.ae_eq_comp
      (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := (volume : Measure E)) φ)]
    with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx3
  rw [hx1, hx2, inv_inv, hx3]
  change r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) * (φd : E → ℝ) x =
    (r⁻¹) ^ (-((Module.finrank ℝ E : ℝ) / q.toReal)) * (φ : E → ℝ) (r • x)
  rw [← hexp, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv,
    TauCeti.dilateTestFunction_apply, inv_inv]

/-- Almost everywhere, `DotH2.toCriticalLp hn (DotH2.dilate r hr u)` equals
`x ↦ r ^ ((finrank ℝ E - 4) / 2) * DotH2.toCriticalLp hn u (r • x)`. -/
theorem toCriticalLp_dilate_ae (hn : 5 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (u : DotH2 E) :
    (DotH2.toCriticalLp hn (DotH2.dilate r hr u) : E → ℝ) =ᵐ[volume]
      fun x ↦ r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) * DotH2.toCriticalLp hn u (r • x) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  rw [DotH2.toCriticalLp_dilate hn hr u]
  have hn5 : (5 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 4 := by linarith
  have hq_nonneg : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) := by
    positivity
  have hq_toReal :
      (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))).toReal =
        2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4) :=
    ENNReal.toReal_ofReal hq_nonneg
  have hexp : ((Module.finrank ℝ E : ℝ) - 4) / 2 =
      (Module.finrank ℝ E : ℝ) / (ENNReal.ofReal
        (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))).toReal := by
    rw [hq_toReal]
    have hnpos : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
    field_simp [hnpos, hn4.ne']
  filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℝ) (inv_pos.2 hr)
    (DotH2.toCriticalLp hn u)] with x hx
  rw [hx, inv_inv, ← hexp, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv, smul_eq_mul]

/-- Orthogonal-invariance predicate on `DotH2 E` (`5 ≤ finrank ℝ E`): `u` is radial when its
critical `L^{2n/(n-4)}` representative is almost-everywhere invariant under every linear isometry
equivalence `Q : E ≃ₗᵢ[ℝ] E`. -/
def IsRadial (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) : Prop :=
  ∀ Q : E ≃ₗᵢ[ℝ] E,
    (fun x ↦ DotH2.toCriticalLp hn u (Q x)) =ᵐ[volume] DotH2.toCriticalLp hn u

/-- Definitional unfolding of `BiharmonicSchrodinger.DotH2.IsRadial`. -/
theorem isRadial_def (hn : 5 ≤ Module.finrank ℝ E) (u : DotH2 E) :
    DotH2.IsRadial hn u ↔ ∀ Q : E ≃ₗᵢ[ℝ] E,
      (fun x ↦ DotH2.toCriticalLp hn u (Q x)) =ᵐ[volume] DotH2.toCriticalLp hn u := by
  rw [DotH2.IsRadial]

/-- `0 : DotH2 E` is radial. -/
@[simp]
theorem isRadial_zero (hn : 5 ≤ Module.finrank ℝ E) : DotH2.IsRadial hn (0 : DotH2 E) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  intro Q
  have h0 : (DotH2.toCriticalLp hn (0 : DotH2 E) : E → ℝ) =ᵐ[volume] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  exact (Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp h0).trans h0.symm

/-- Radiality in `DotH2 E` is closed under addition. -/
theorem IsRadial.add {hn : 5 ≤ Module.finrank ℝ E} {u v : DotH2 E}
    (hu : DotH2.IsRadial hn u) (hv : DotH2.IsRadial hn v) : DotH2.IsRadial hn (u + v) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  intro Q
  have hadd : (DotH2.toCriticalLp hn (u + v) : E → ℝ) =ᵐ[volume]
      fun x ↦ DotH2.toCriticalLp hn u x + DotH2.toCriticalLp hn v x := by
    rw [map_add]; exact Lp.coeFn_add _ _
  have haddQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hadd
  filter_upwards [hadd, haddQ, hu Q, hv Q] with x hx hxQ hux hvx
  simp only [Function.comp_apply] at hxQ
  rw [hxQ, hx, hux, hvx]

/-- Radiality in `DotH2 E` is closed under negation. -/
theorem IsRadial.neg {hn : 5 ≤ Module.finrank ℝ E} {u : DotH2 E}
    (hu : DotH2.IsRadial hn u) : DotH2.IsRadial hn (-u) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  intro Q
  have hneg : (DotH2.toCriticalLp hn (-u) : E → ℝ) =ᵐ[volume]
      fun x ↦ -DotH2.toCriticalLp hn u x := by
    rw [map_neg]; exact Lp.coeFn_neg _
  have hnegQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hneg
  filter_upwards [hneg, hnegQ, hu Q] with x hx hxQ hux
  simp only [Function.comp_apply] at hxQ
  rw [hxQ, hx, hux]

/-- Radiality in `DotH2 E` is closed under real scalar multiplication. -/
theorem IsRadial.smul {hn : 5 ≤ Module.finrank ℝ E} (c : ℝ) {u : DotH2 E}
    (hu : DotH2.IsRadial hn u) : DotH2.IsRadial hn (c • u) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  intro Q
  have hsmul : (DotH2.toCriticalLp hn (c • u) : E → ℝ) =ᵐ[volume]
      fun x ↦ c * DotH2.toCriticalLp hn u x := by
    rw [map_smul]; exact Lp.coeFn_smul _ _
  have hsmulQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hsmul
  filter_upwards [hsmul, hsmulQ, hu Q] with x hx hxQ hux
  simp only [Function.comp_apply] at hxQ
  rw [hxQ, hx, hux]

/-- Radiality in `DotH2 E` is preserved by scaling dilations `DotH2.dilate`. -/
theorem IsRadial.dilate {hn : 5 ≤ Module.finrank ℝ E} {r : ℝ} (hr : 0 < r) {u : DotH2 E}
    (hu : DotH2.IsRadial hn u) : DotH2.IsRadial hn (DotH2.dilate r hr u) := by
  intro Q
  have hdil := DotH2.toCriticalLp_dilate_ae hn hr u
  have hdilQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hdil
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ r • x) (volume : Measure E) volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure E) hr.ne'
  have huQ := hqmp.ae_eq_comp (hu Q)
  filter_upwards [hdil, hdilQ, huQ] with x hx hxQ hux
  simp only [Function.comp_apply] at hxQ hux
  rw [hxQ, hx, ← map_smul Q r x, hux]

end DotH2

end WkpBridgeAndDilation

section Witness

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 5)`**:
the 5D Gaussian profile `x ↦ exp (-‖x‖²)` produces a concrete nonzero, radial element
`u : DotH2 (EuclideanSpace ℝ (Fin 5))` with strictly positive `DotH2` norm and strictly
positive Rellich inverse-quartic integral. -/
theorem exists_nonzero_dotH2_witness :
    ∃ u : DotH2 (EuclideanSpace ℝ (Fin 5)),
      0 < ‖u‖ ∧
      DotH2.IsRadial (by simp) u ∧
      ((DotH2.toCriticalLp (by simp) u : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (-‖x‖ ^ 2)) ∧
      0 < ∫ x, (DotH2.toCriticalLp (by simp) u x) ^ 2 / ‖x‖ ^ 4 := by
  obtain ⟨w, hwae, hpos_rellich, hpos_lap, _, _⟩ := exists_wkp_fin_five_gaussian_witness
  let hn5 : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by simp
  let u : DotH2 (EuclideanSpace ℝ (Fin 5)) := DotH2.ofWkp w
  have hu_ae : (DotH2.toCriticalLp hn5 u : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (-‖x‖ ^ 2) :=
    (DotH2.toCriticalLp_ofWkp_ae hn5 w).trans hwae
  have hnorm_sq : ‖u‖ ^ 2 = ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
    rw [← DotH2.norm_laplacian, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [DotH2.laplacian_ofWkp_ae w] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    push Not at hle
    have hsq0 : ‖u‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg u]
    linarith [hnorm_sq, hpos_lap]
  have hrad : DotH2.IsRadial hn5 u := by
    intro Q
    have huQ := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu_ae
    filter_upwards [hu_ae, huQ] with x hx hxQ
    simp only [Function.comp_apply] at hxQ
    rw [hxQ, hx, Q.norm_map]
  have hint_pos : 0 < ∫ x, (DotH2.toCriticalLp hn5 u x) ^ 2 / ‖x‖ ^ 4 := by
    have heq : ∫ x, (DotH2.toCriticalLp hn5 u x) ^ 2 / ‖x‖ ^ 4 =
        ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 := by
      refine integral_congr_ae ?_
      filter_upwards [DotH2.toCriticalLp_ofWkp_ae hn5 w] with x hx
      rw [hx]
    rw [heq]
    exact hpos_rellich
  exact ⟨u, hu_pos, hrad, hu_ae, hint_pos⟩

end Witness

end BiharmonicSchrodinger
