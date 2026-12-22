module

public import PaperLib.Geometry.PseudoRiemannian.Brinkmann
public import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
public import PaperLib.Geometry.PseudoRiemannian.SurfaceFlattening

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Coordinate and Chart Ricci Identities for 4D Brinkmann and pp-Wave Metrics

Coordinate bilinear forms, coordinate Ricci identities, and smooth-chart Ricci tensor bridges for
four-dimensional Brinkmann and pp-wave spacetimes, under standard Lean axioms:

1. **Canonical pp-wave bilinear form (`PpWaveForm`)**: `PseudoRiemannian.euclideanBilin2D` and
   `PseudoRiemannian.ppWaveBilinForm`, with symmetry, nondegeneracy, `C^∞` dependence on `H`,
   and Lorentzian signature `(3, 1)`.
2. **Coordinate Ricci identities (`CoordRicci`)**:
   - Transverse Ricci identity `coordRicci_brinkmann_transverse`: the transverse block of the 4D
     Brinkmann coordinate Ricci tensor coincides identically with the 2D coordinate Ricci tensor
     of `h(u, ·)`.
   - Flat-transverse mixed Ricci identities `coordRicci_brinkmann_flat_mixed`: when `h = δ`,
     `Ric_{u0} = (1/2) ∂_1 ω` and `Ric_{u1} = -(1/2) ∂_0 ω` where `ω = brinkmannCurl W`.
   - Pure pp-wave Ricci identity `coordRicci_ppWave`:
     `Ric(ξ, η) = -(1/2) (∂_0² H + ∂_1² H) ξ_u η_u`, so Ricci-flatness is equivalent to
     transverse harmonicity of `H`.
3. **Chart Ricci bridge (`ChartRicci`)**: for any smooth chart `c : M ⇀ F` in which the Levi-Civita
   metric reads as `G : F → F →L[ℝ] F →L[ℝ] ℝ`, the manifold curvature and Ricci tensors coincide
   with `coordCurvature G` and `coordRicci G`.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Euclidean Transverse Form and Canonical pp-Wave Bilinear Form -/

section PpWaveForm

/-- Standard Euclidean inner product `a₀ b₀ + a₁ b₁` on `Fin 2 → ℝ`. -/
def euclideanBilin2D : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0;
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1;
  p0.smulRight p0 + p1.smulRight p1

/-- Evaluation identity for `euclideanBilin2D`. -/
@[simp, grind =]
theorem euclideanBilin2D_apply (a b : Fin 2 → ℝ) :
    euclideanBilin2D a b = a 0 * b 0 + a 1 * b 1 := by
  simp [euclideanBilin2D]

/-- Unapplied function-valued definitional equation for `euclideanBilin2D`. -/
theorem euclideanBilin2D_def :
    (fun a b : Fin 2 → ℝ ↦ euclideanBilin2D a b) = fun a b ↦ a 0 * b 0 + a 1 * b 1 :=
  funext fun a ↦ funext fun b ↦ euclideanBilin2D_apply a b

/-- `euclideanBilin2D` is symmetric. -/
theorem euclideanBilin2D_isSymm : euclideanBilin2D.toBilinForm.IsSymm :=
  ⟨fun a b ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, euclideanBilin2D_apply]
    ring⟩

/-- `euclideanBilin2D` is nondegenerate. -/
theorem euclideanBilin2D_nondegenerate : euclideanBilin2D.toBilinForm.Nondegenerate := by
  have hsep : ∀ x : Fin 2 → ℝ, (∀ y, euclideanBilin2D x y = 0) → x = 0 := fun x hx ↦ by
    have h0 : x 0 = 0 := by simpa using hx ![1, 0]
    have h1 : x 1 = 0 := by simpa using hx ![0, 1]
    ext i; fin_cases i <;> assumption
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    simpa [euclideanBilin2D_apply, mul_comm, add_comm] using hy x⟩

/-- The canonical 4D pp-wave bilinear form
`-(du ⊗ dv + dv ⊗ du) + H (du ⊗ du) + (dx₀ ⊗ dx₀ + dx₁ ⊗ dx₁)` on `ℝ × ℝ × (Fin 2 → ℝ)`. -/
def ppWaveBilinForm (H : ℝ) :
    (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  brinkmannBilinForm H 0 euclideanBilin2D

/-- Evaluation identity for `ppWaveBilinForm`. -/
@[simp, grind =]
theorem ppWaveBilinForm_apply (H : ℝ) (ξ η : ℝ × ℝ × (Fin 2 → ℝ)) :
    ppWaveBilinForm H ξ η =
      -(ξ.1 * η.2.1 + η.1 * ξ.2.1) + H * (ξ.1 * η.1) +
        (ξ.2.2 0 * η.2.2 0 + ξ.2.2 1 * η.2.2 1) := by
  simp [ppWaveBilinForm]

/-- Unapplied function-valued definitional equation for `ppWaveBilinForm`. -/
theorem ppWaveBilinForm_def (H : ℝ) :
    (fun ξ η : ℝ × ℝ × (Fin 2 → ℝ) ↦ ppWaveBilinForm H ξ η) =
      fun ξ η ↦ -(ξ.1 * η.2.1 + η.1 * ξ.2.1) + H * (ξ.1 * η.1) +
        (ξ.2.2 0 * η.2.2 0 + ξ.2.2 1 * η.2.2 1) :=
  funext fun ξ ↦ funext fun η ↦ ppWaveBilinForm_apply H ξ η

/-- `ppWaveBilinForm H` is symmetric for every `H : ℝ`. -/
theorem ppWaveBilinForm_isSymm (H : ℝ) : (ppWaveBilinForm H).toBilinForm.IsSymm :=
  brinkmannBilinForm_isSymm H 0 euclideanBilin2D_isSymm

/-- `ppWaveBilinForm H` is nondegenerate for every `H : ℝ`. -/
theorem ppWaveBilinForm_nondegenerate (H : ℝ) :
    (ppWaveBilinForm H).toBilinForm.Nondegenerate :=
  (brinkmannBilinForm_nondegenerate_iff H 0 euclideanBilin2D).mpr euclideanBilin2D_nondegenerate

/-- `ppWaveBilinForm` depends `C^∞`-smoothly on `H : ℝ`. -/
theorem contDiff_ppWaveBilinForm : ContDiff ℝ ∞ ppWaveBilinForm :=
  contDiff_brinkmannBilinForm.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

/-- For every `H : ℝ`, `ppWaveBilinForm H` has Lorentzian signature `(3, 1)`. -/
theorem sigPos_sigNeg_ppWaveBilinForm (H : ℝ) :
    sigPos (ppWaveBilinForm H).toBilinForm.toQuadraticMap = 3 ∧
      sigNeg (ppWaveBilinForm H).toBilinForm.toQuadraticMap = 1 := by
  let w : Fin 4 → ℝ := ![1, 1, 2, -2]
  let e : (ℝ × ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p ↦
        ![p.2.2 0, p.2.2 1, (p.1 - (p.2.1 - H / 2 * p.1)) / 2,
          (p.1 + (p.2.1 - H / 2 * p.1)) / 2]
      invFun := fun c ↦ (c 2 + c 3, (c 3 - c 2) + H / 2 * (c 2 + c 3), ![c 0, c 1])
      left_inv := fun p ↦ Prod.ext (by simp; ring) (Prod.ext (by simp; ring)
        (by ext i; fin_cases i <;> rfl))
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp <;> ring }
  let equiv : QuadraticMap.IsometryEquiv
      (ppWaveBilinForm H).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := e
      map_app' := fun x ↦ by
        let x' : ℝ × ℝ × (Fin 2 → ℝ) := x
        change (QuadraticMap.weightedSumSquares ℝ w) (e x') = ppWaveBilinForm H x' x'
        rw [ppWaveBilinForm_apply]
        simp [e, w, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
        ring }
  have hpos : {i : Fin 4 | 0 < w i} = ({0, 1, 2} : Set (Fin 4)) := by
    ext i; fin_cases i <;> simp [w]
  have hneg : {i : Fin 4 | w i < 0} = ({3} : Set (Fin 4)) := by
    ext i; fin_cases i <;> simp [w]
  exact ⟨by rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨equiv⟩, hpos]; simp,
    by rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨equiv⟩, hneg]; simp⟩

/-- Any smooth nondegenerate metric on `ℝ × ℝ × (Fin 2 → ℝ)` that agrees with
`ppWaveBilinForm H` at a point `p₀` is Lorentzian of signature `(3, 1)`. -/
theorem isLorentzianMetric_of_ppWaveBilinForm
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))) (M := ℝ × ℝ × (Fin 2 → ℝ)))
    {p₀ : ℝ × ℝ × (Fin 2 → ℝ)} {H : ℝ}
    (hg : ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ), g p₀ ξ η = ppWaveBilinForm H ξ η) :
    IsLorentzianMetric 3 g := by
  refine isLorentzianMetric_of_signature_eq (x₀ := p₀) ?_
  let qEquiv : QuadraticMap.Equivalent
      (g p₀).toBilinForm.toQuadraticMap
      (ppWaveBilinForm H).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀).toLinearEquiv
       map_app' := fun ξ ↦ by
         let ξ' : ℝ × ℝ × (Fin 2 → ℝ) := ξ
         change ppWaveBilinForm H ξ' ξ' = g p₀ ξ' ξ'
         exact (hg ξ' ξ').symm }⟩
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_ppWaveBilinForm H
  exact Prod.ext
    (by rw [g.signature_fst p₀, qEquiv.sigPos_eq, hpos])
    (by rw [g.signature_snd p₀, qEquiv.sigNeg_eq, hneg])

end PpWaveForm

/-! ### 2. Coordinate Christoffel Symbols and Ricci Tensor for 4D Brinkmann and pp-Wave Metrics -/

section CoordRicci

private abbrev F4 := ℝ × ℝ × (Fin 2 → ℝ)

private def basis4 : Module.Basis (Fin 4) ℝ F4 :=
  Module.Basis.ofEquivFun
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2 0, p.2.2 1]
      invFun := fun c ↦ (c 0, c 1, ![c 2, c 3])
      left_inv := fun p ↦ Prod.ext rfl (Prod.ext rfl (by ext i; fin_cases i <;> rfl))
      right_inv := fun c ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> rfl }

private theorem basis4_zero : basis4 0 = (1, 0, 0) :=
  Prod.ext (by simp [basis4]) (Prod.ext (by simp [basis4])
    (by ext i; fin_cases i <;> simp [basis4]))

private theorem basis4_one : basis4 1 = (0, 1, 0) :=
  Prod.ext (by simp [basis4]) (Prod.ext (by simp [basis4])
    (by ext i; fin_cases i <;> simp [basis4]))

private theorem basis4_two : basis4 2 = (0, 0, Pi.single 0 1) :=
  Prod.ext (by simp [basis4]) (Prod.ext (by simp [basis4])
    (by ext i; fin_cases i <;> simp [basis4]))

private theorem basis4_three : basis4 3 = (0, 0, Pi.single 1 1) :=
  Prod.ext (by simp [basis4]) (Prod.ext (by simp [basis4])
    (by ext i; fin_cases i <;> simp [basis4]))

private theorem basis4_repr_zero (p : F4) : basis4.repr p 0 = p.1 := rfl

private theorem basis4_repr_one (p : F4) : basis4.repr p 1 = p.2.1 := rfl

private theorem basis4_repr_two (p : F4) : basis4.repr p 2 = p.2.2 0 := rfl

private theorem basis4_repr_three (p : F4) : basis4.repr p 3 = p.2.2 1 := rfl

private theorem coordRicci_eq_sum_basis4 (G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ) (z a b : F4) :
    coordRicci G z a b =
      (coordCurvature G z (1, 0, 0) a b).1 +
        (coordCurvature G z (0, 1, 0) a b).2.1 +
        (coordCurvature G z (0, 0, Pi.single 0 1) a b).2.2 0 +
        (coordCurvature G z (0, 0, Pi.single 1 1) a b).2.2 1 := by
  rw [coordRicci_def, LinearMap.trace_eq_matrix_trace ℝ basis4]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, coordCurvatureEndo_apply,
    Fin.sum_univ_four, basis4_zero, basis4_one, basis4_two, basis4_three,
    basis4_repr_zero, basis4_repr_one, basis4_repr_two, basis4_repr_three]

private def projU : F4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))

private def projX : F4 →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 2 → ℝ)))

private def embX : (Fin 2 → ℝ) →L[ℝ] F4 :=
  (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod
    ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))

private theorem sliceX_continuous (u v : ℝ) : Continuous (fun x' : Fin 2 → ℝ ↦ ((u, v, x') : F4)) :=
  continuous_const.prodMk (continuous_const.prodMk continuous_id)

private theorem sliceX_hasFDerivAt (u v : ℝ) (x' : Fin 2 → ℝ) :
    HasFDerivAt (fun t : Fin 2 → ℝ ↦ ((u, v, t) : F4)) embX x' :=
  ((hasFDerivAt_const u x').prodMk ((hasFDerivAt_const v x').prodMk (hasFDerivAt_id x'))
    ).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private theorem brinkmann_fderiv_v_zero
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ} {z : F4}
    (hG_diff : DifferentiableAt ℝ G z)
    (hG_v : ∀ s : ℝ, G (z.1, s, z.2.2) = G z) :
    fderiv ℝ G z (0, 1, 0) = 0 := by
  let γ : ℝ → F4 := fun s ↦ (z.1, s, z.2.2)
  have hγ : HasDerivAt γ (0, 1, 0) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  have hcomp : HasDerivAt (G ∘ γ) (fderiv ℝ G z (0, 1, 0)) z.2.1 := by
    have := hG_diff.hasFDerivAt.comp_hasDerivAt z.2.1 hγ
    simpa [γ] using this
  have hconst : HasDerivAt (G ∘ γ) 0 z.2.1 := by
    have heq : G ∘ γ = fun _ ↦ G z := funext hG_v
    rw [heq]; exact hasDerivAt_const z.2.1 (G z)
  exact hcomp.unique hconst

private theorem brinkmann_fderiv_apply_v_zero
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ} {z : F4}
    (hG_diff : DifferentiableAt ℝ G z)
    (hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1)
    (a b : F4) :
    fderiv ℝ G z a (0, 1, 0) b = 0 ∧ fderiv ℝ G z a b (0, 1, 0) = 0 := by
  have h1 : fderiv ℝ (fun y : F4 ↦ G y (0, 1, 0) b) z a = fderiv ℝ G z a (0, 1, 0) b := by
    rw [TauCeti.fderiv_clm_apply_const_apply (hG_diff.clm_apply (differentiableAt_const (0, 1, 0))),
      TauCeti.fderiv_clm_apply_const_apply hG_diff]
  have h2 : fderiv ℝ (fun y : F4 ↦ G y b (0, 1, 0)) z a = fderiv ℝ G z a b (0, 1, 0) := by
    rw [TauCeti.fderiv_clm_apply_const_apply (hG_diff.clm_apply (differentiableAt_const b)),
      TauCeti.fderiv_clm_apply_const_apply hG_diff]
  have hc1 : (fun y : F4 ↦ G y (0, 1, 0) b) = fun _ ↦ -b.1 :=
    funext fun y ↦ (hG_010 y b).1
  have hc2 : (fun y : F4 ↦ G y b (0, 1, 0)) = fun _ ↦ -b.1 :=
    funext fun y ↦ (hG_010 y b).2
  rw [← h1, ← h2, hc1, hc2]; simp

private theorem brinkmann_christoffel_u_and_v_eq_zero
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ} {z : F4}
    (hG_diff : DifferentiableAt ℝ G z)
    (hG_v : ∀ s : ℝ, G (z.1, s, z.2.2) = G z)
    (hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1)
    (hG_nd : (G z).toBilinForm.Nondegenerate) :
    (∀ a b : F4, (christoffelSecondKind G z a b).1 = 0) ∧
    (∀ a : F4, christoffelSecondKind G z (0, 1, 0) a = 0) ∧
    (∀ a : F4, christoffelSecondKind G z a (0, 1, 0) = 0) := by
  have hv0 := brinkmann_fderiv_v_zero hG_diff hG_v
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hlow := apply_christoffelSecondKind hG_nd a b (0, 1, 0)
    rw [christoffelFirstKind_apply, (brinkmann_fderiv_apply_v_zero hG_diff hG_010 a b).2,
      (brinkmann_fderiv_apply_v_zero hG_diff hG_010 b a).2, hv0, (hG_010 z _).2] at hlow
    simp only [zero_apply, add_zero, sub_zero, zero_div] at hlow
    linarith
  · refine hG_nd.1 _ fun w ↦ ?_
    change G z (christoffelSecondKind G z (0, 1, 0) a) w = 0
    rw [apply_christoffelSecondKind hG_nd, christoffelFirstKind_apply, hv0,
      (brinkmann_fderiv_apply_v_zero hG_diff hG_010 a w).1,
      (brinkmann_fderiv_apply_v_zero hG_diff hG_010 w a).1]
    simp
  · refine hG_nd.1 _ fun w ↦ ?_
    change G z (christoffelSecondKind G z a (0, 1, 0)) w = 0
    rw [apply_christoffelSecondKind hG_nd, christoffelFirstKind_apply, hv0,
      (brinkmann_fderiv_apply_v_zero hG_diff hG_010 a w).1,
      (brinkmann_fderiv_apply_v_zero hG_diff hG_010 w a).2]
    simp

private theorem brinkmann_christoffel_v_independent
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ}
    (hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x'))
    (u v₁ v₂ : ℝ) (x : Fin 2 → ℝ) :
    christoffelSecondKind G (u, v₁, x) = christoffelSecondKind G (u, v₂, x) := by
  have hshift : G = fun y : F4 ↦ G (y + (0, v₂ - v₁, 0)) := funext fun y ↦ by
    have hadd : y + (0, v₂ - v₁, 0) = (y.1, y.2.1 + (v₂ - v₁), y.2.2) :=
      Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))
    rw [hadd, hG_v y.1 (y.2.1 + (v₂ - v₁)) y.2.1 y.2.2]
  have hfd : fderiv ℝ G (u, v₁, x) = fderiv ℝ G (u, v₂, x) := by
    conv_lhs => rw [hshift]
    rw [fderiv_comp_add_right]
    congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hGeq : G (u, v₁, x) = G (u, v₂, x) := hG_v u v₁ v₂ x
  rw [christoffelSecondKind_def, christoffelSecondKind_def, hfd, hGeq]

private theorem brinkmann_coordRicci_eq_sum_transverse
    {G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ} {z : F4}
    (hG : ContDiffAt ℝ 2 G z)
    (hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x'))
    (hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1)
    (hG_nd : (G z).toBilinForm.Nondegenerate) (a b : F4) :
    coordRicci G z a b =
      (coordCurvature G z (0, 0, Pi.single 0 1) a b).2.2 0 +
      (coordCurvature G z (0, 0, Pi.single 1 1) a b).2.2 1 := by
  let Γ := christoffelSecondKind G
  have hG_diff_nhds : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hnd_nhds : ∀ᶠ y in 𝓝 z, (G y).toBilinForm.Nondegenerate :=
    hG.continuousAt.eventually_toBilinForm_nondegenerate hG_nd
  have hΓ_diff : DifferentiableAt ℝ Γ z :=
    (contDiffAt_christoffelSecondKind hG (n := 1) (by norm_num) hG_nd).differentiableAt
      one_ne_zero
  have hΓu_ev : ∀ u v : F4, (fun y ↦ (Γ y u v).1) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun u v ↦ by
    filter_upwards [hG_diff_nhds, hnd_nhds] with y hy_d hy_nd
    exact (brinkmann_christoffel_u_and_v_eq_zero hy_d
      (fun s ↦ hG_v y.1 s y.2.1 y.2.2) hG_010 hy_nd).1 u v
  have hdΓu : ∀ c u v : F4, (fderiv ℝ Γ z c u v).1 = 0 := fun c u v ↦ by
    have h1 : fderiv ℝ (fun y ↦ (Γ y u v).1) z c = (fderiv ℝ Γ z c u v).1 := by
      have hΓuv : DifferentiableAt ℝ (fun y ↦ Γ y u v) z :=
        (hΓ_diff.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
      have hp := (projU.hasFDerivAt.comp z hΓuv.hasFDerivAt).fderiv
      have := congrArg (fun L : F4 →L[ℝ] ℝ ↦ L c) hp
      simp only [ContinuousLinearMap.comp_apply, projU, ContinuousLinearMap.coe_fst'] at this
      rw [TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const u)),
        TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at this
      exact this
    rw [← h1, (hΓu_ev u v).fderiv_eq, fderiv_const_apply]; rfl
  have hΓv_ev : ∀ u : F4, (fun y ↦ Γ y u (0, 1, 0)) =ᶠ[𝓝 z] fun _ ↦ (0 : F4) := fun u ↦ by
    filter_upwards [hG_diff_nhds, hnd_nhds] with y hy_d hy_nd
    exact (brinkmann_christoffel_u_and_v_eq_zero hy_d
      (fun s ↦ hG_v y.1 s y.2.1 y.2.2) hG_010 hy_nd).2.2 u
  have hdΓ_v_right : ∀ c u : F4, fderiv ℝ Γ z c u (0, 1, 0) = 0 := fun c u ↦ by
    have h1 : fderiv ℝ (fun y ↦ Γ y u (0, 1, 0)) z c = fderiv ℝ Γ z c u (0, 1, 0) := by
      rw [TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const u)),
        TauCeti.fderiv_clm_apply_const_apply hΓ_diff]
    rw [← h1, (hΓv_ev u).fderiv_eq, fderiv_const_apply]; rfl
  have hdΓ_v_dir : fderiv ℝ Γ z (0, 1, 0) = 0 := by
    let γ : ℝ → F4 := fun s ↦ (z.1, s, z.2.2)
    have hγ : HasDerivAt γ (0, 1, 0) z.2.1 :=
      (hasDerivAt_const z.2.1 z.1).prodMk
        ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
    have hcomp : HasDerivAt (Γ ∘ γ) (fderiv ℝ Γ z (0, 1, 0)) z.2.1 := by
      simpa [γ] using hΓ_diff.hasFDerivAt.comp_hasDerivAt z.2.1 hγ
    have hconst : HasDerivAt (Γ ∘ γ) 0 z.2.1 := by
      have heq : Γ ∘ γ = fun _ ↦ Γ z :=
        funext fun s ↦ brinkmann_christoffel_v_independent hG_v z.1 s z.2.1 z.2.2
      rw [heq]; exact hasDerivAt_const z.2.1 (Γ z)
    exact hcomp.unique hconst
  have hcurv_u : (coordCurvature G z (1, 0, 0) a b).1 = 0 := by
    have h0 := (brinkmann_christoffel_u_and_v_eq_zero (hG.differentiableAt (by simp))
      (fun s ↦ hG_v z.1 s z.2.1 z.2.2) hG_010 hG_nd).1
    dsimp only [Γ] at hdΓu
    rw [coordCurvature_def]
    simp only [Prod.fst_sub, Prod.fst_add, hdΓu, h0]
    ring
  have hcurv_v : coordCurvature G z (0, 1, 0) a b = 0 := by
    have h0 := (brinkmann_christoffel_u_and_v_eq_zero (hG.differentiableAt (by simp))
      (fun s ↦ hG_v z.1 s z.2.1 z.2.2) hG_010 hG_nd).2.2
    rw [coordCurvature_def, hdΓ_v_dir, hdΓ_v_right a b, h0, h0]
    simp
  rw [coordRicci_eq_sum_basis4, hcurv_u, hcurv_v]
  simp

/-- **Transverse Ricci Identity for 4D Brinkmann Metrics.**
For any `C²` 4D Brinkmann metric
`G(u, v, x) = brinkmannBilinForm (H(u, x)) (W(u, x)) (h(u, x))` with nondegenerate transverse
metric `h(u, x)`, the transverse block of the 4D coordinate Ricci tensor equals the 2D coordinate
Ricci tensor of `x' ↦ h(u, x')` identically. -/
theorem coordRicci_brinkmann_transverse
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {h : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    {u v : ℝ} {x : Fin 2 → ℝ}
    (hG : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦
      brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) (h (y.1, y.2.2))) (u, v, x))
    (hh_nd : (h (u, x)).toBilinForm.Nondegenerate) (ξ η : Fin 2 → ℝ) :
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦
      brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) (h (y.1, y.2.2)))
        (u, v, x) (0, 0, ξ) (0, 0, η) =
      coordRicci (fun x' ↦ h (u, x')) x ξ η := by
  let G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ :=
    fun y ↦ brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) (h (y.1, y.2.2))
  have hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x') := fun _ _ _ _ ↦ rfl
  have hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1 :=
    fun y b ↦ ⟨by simp [G], by simp [G]⟩
  let hu : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ := fun x' ↦ h (u, x')
  let Γ := christoffelSecondKind G
  let Γh := christoffelSecondKind hu
  have hG_nd : (G (u, v, x)).toBilinForm.Nondegenerate :=
    (brinkmannBilinForm_nondegenerate_iff _ _ _).mpr hh_nd
  have hG_diff_nhds : ∀ᶠ y in 𝓝 (u, v, x), DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hnd_nhds : ∀ᶠ y in 𝓝 (u, v, x), (h (y.1, y.2.2)).toBilinForm.Nondegenerate :=
    (hG.continuousAt.eventually_toBilinForm_nondegenerate hG_nd).mono fun _ hy ↦
      (brinkmannBilinForm_nondegenerate_iff _ _ _).mp hy
  have hι_cont := sliceX_continuous u v
  have hι_fd := sliceX_hasFDerivAt u v
  have hΓ_diff : DifferentiableAt ℝ Γ (u, v, x) :=
    (contDiffAt_christoffelSecondKind hG (n := 1) (by norm_num) hG_nd).differentiableAt
      one_ne_zero
  have hΓx_eq_nhds : ∀ᶠ x' in 𝓝 x, ∀ a b : Fin 2 → ℝ,
      (Γ (u, v, x') (0, 0, a) (0, 0, b)).2.2 = Γh x' a b := by
    filter_upwards [hι_cont.continuousAt.preimage_mem_nhds hG_diff_nhds,
      hι_cont.continuousAt.preimage_mem_nhds hnd_nhds] with x' hx'_d hx'_nd a b
    have hG_nd' : (G (u, v, x')).toBilinForm.Nondegenerate :=
      (brinkmannBilinForm_nondegenerate_iff _ _ _).mpr hx'_nd
    have hΓu0 : (Γ (u, v, x') (0, 0, a) (0, 0, b)).1 = 0 :=
      (brinkmann_christoffel_u_and_v_eq_zero hx'_d
        (fun s ↦ hG_v u s v x') hG_010 hG_nd').1 _ _
    rw [← sub_eq_zero]
    refine hx'_nd.1 _ fun w ↦ ?_
    change hu x' ((Γ (u, v, x') (0, 0, a) (0, 0, b)).2.2 - Γh x' a b) w = 0
    rw [map_sub, sub_apply, sub_eq_zero,
      apply_christoffelSecondKind (g := hu) (x := x') (hx'_nd : (hu x').toBilinForm.Nondegenerate)]
    have hlow := apply_christoffelSecondKind hG_nd' (0, 0, a) (0, 0, b) (0, 0, w)
    have hlhs : G (u, v, x') (Γ (u, v, x') (0, 0, a) (0, 0, b)) (0, 0, w) =
        hu x' (Γ (u, v, x') (0, 0, a) (0, 0, b)).2.2 w := by
      simp [G, hu, hΓu0]
    rw [hlhs] at hlow; rw [hlow, christoffelFirstKind_apply, christoffelFirstKind_apply]
    have hdf (p q r : Fin 2 → ℝ) :
        fderiv ℝ G (u, v, x') (0, 0, p) (0, 0, q) (0, 0, r) = fderiv ℝ hu x' p q r := by
      have hhu_at : HasFDerivAt (fun t ↦ hu t q r)
          (fderiv ℝ (fun y ↦ G y (0, 0, q) (0, 0, r)) (u, v, x') ∘L embX) x' := by
        have h1 := ((hx'_d.clm_apply (differentiableAt_const (0, 0, q))).clm_apply
          (differentiableAt_const (0, 0, r))).hasFDerivAt.comp x' (hι_fd x')
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [G, hu])
      have hhu_d : DifferentiableAt ℝ hu x' := by
        refine TauCeti.differentiableAt_clm_apply.mpr fun q' ↦
          TauCeti.differentiableAt_clm_apply.mpr fun r' ↦ ?_
        exact (((hx'_d.clm_apply (differentiableAt_const (0, 0, q'))).clm_apply
          (differentiableAt_const (0, 0, r'))).hasFDerivAt.comp x' (hι_fd x')
            ).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t ↦ by simp [G, hu]) |>.differentiableAt
      have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L p) hhu_at.fderiv
      rw [TauCeti.fderiv_clm_apply_const_apply (hhu_d.clm_apply (differentiableAt_const q)),
        TauCeti.fderiv_clm_apply_const_apply hhu_d,
        ContinuousLinearMap.comp_apply,
        TauCeti.fderiv_clm_apply_const_apply (hx'_d.clm_apply (differentiableAt_const (0, 0, q))),
        TauCeti.fderiv_clm_apply_const_apply hx'_d] at heq
      exact heq.symm
    rw [hdf a b w, hdf b a w, hdf w a b]
  have hΓx_at : ∀ a b : Fin 2 → ℝ, (Γ (u, v, x) (0, 0, a) (0, 0, b)).2.2 = Γh x a b :=
    hΓx_eq_nhds.self_of_nhds
  have hquad (a b c : Fin 2 → ℝ) :
      (Γ (u, v, x) (Γ (u, v, x) (0, 0, a) (0, 0, b)) (0, 0, c)).2.2 = Γh x (Γh x a b) c := by
    have h0 := brinkmann_christoffel_u_and_v_eq_zero (hG.differentiableAt (by simp))
      (fun s ↦ hG_v u s v x) hG_010 hG_nd
    let p := Γ (u, v, x) (0, 0, a) (0, 0, b)
    have hp1 : p.1 = 0 := h0.1 _ _
    have hp : p = p.2.1 • (0, 1, 0) + (0, 0, p.2.2) :=
      Prod.ext (by simp [hp1]) (Prod.ext (by simp) (by simp))
    change (Γ (u, v, x) p (0, 0, c)).2.2 = _
    conv_lhs => rw [hp]
    rw [map_add, map_smul, add_apply, smul_apply, h0.2.1, smul_zero, zero_add, hΓx_at, hΓx_at]
  have hdΓx (a b c : Fin 2 → ℝ) :
      (fderiv ℝ Γ (u, v, x) (0, 0, a) (0, 0, b) (0, 0, c)).2.2 = fderiv ℝ Γh x a b c := by
    have hG_at : HasFDerivAt (fun t ↦ (Γ (u, v, t) (0, 0, b) (0, 0, c)).2.2)
        ((projX.comp (fderiv ℝ (fun y ↦ Γ y (0, 0, b) (0, 0, c)) (u, v, x))).comp embX) x :=
      ((projX.hasFDerivAt.comp (u, v, x)
        (((hΓ_diff.clm_apply (differentiableAt_const (0, 0, b))).clm_apply
          (differentiableAt_const (0, 0, c))).hasFDerivAt)).comp x (hι_fd x)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hΓh_at : HasFDerivAt (fun t ↦ Γh t b c)
        ((projX.comp (fderiv ℝ (fun y ↦ Γ y (0, 0, b) (0, 0, c)) (u, v, x))).comp embX) x :=
      hG_at.congr_of_eventuallyEq (hΓx_eq_nhds.mono fun t ht ↦ (ht b c).symm)
    have hhu_c2 : ContDiffAt ℝ 2 hu x := by
      have hcomp : ContDiffAt ℝ 2 (fun t ↦ G (u, v, t)) x :=
        hG.comp x (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      rw [← contDiffWithinAt_univ]
      refine contDiffWithinAt_clm_apply.2 fun a' ↦ ?_
      refine contDiffWithinAt_clm_apply.2 fun b' ↦ ?_
      exact (((hcomp.clm_apply (contDiffAt_const (c := (0, 0, a')))).clm_apply
        (contDiffAt_const (c := (0, 0, b')))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [G, hu])).contDiffWithinAt
    have hΓh_diff : DifferentiableAt ℝ Γh x :=
      (contDiffAt_christoffelSecondKind hhu_c2 (n := 1) (by norm_num) hh_nd).differentiableAt
        one_ne_zero
    have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L a) hΓh_at.fderiv
    rw [TauCeti.fderiv_clm_apply_const_apply (hΓh_diff.clm_apply (differentiableAt_const b)),
      TauCeti.fderiv_clm_apply_const_apply hΓh_diff,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const (0, 0, b))),
      TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at heq
    exact heq.symm
  have hcurv_x (a : Fin 2 → ℝ) :
      (coordCurvature G (u, v, x) (0, 0, a) (0, 0, ξ) (0, 0, η)).2.2 =
        coordCurvature hu x a ξ η := by
    dsimp only [Γ, Γh] at hdΓx hquad
    rw [coordCurvature_def, coordCurvature_def]
    simp only [Prod.snd_sub, Prod.snd_add, hdΓx, hquad]
  rw [brinkmann_coordRicci_eq_sum_transverse hG hG_v hG_010 hG_nd, hcurv_x, hcurv_x]
  rw [coordRicci_def, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))]
  dsimp only [hu]
  simp [Matrix.trace, Fin.sum_univ_two, coordCurvatureEndo_apply]

/-- The 2D transverse curl `ω(u, x) = ∂_0 W_1(u, x) - ∂_1 W_0(u, x)` of a Brinkmann cross-term
`W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ`. -/
def brinkmannCurl (W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ) (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 1 1)) p.2 (Pi.single 0 1) -
    fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 0 1)) p.2 (Pi.single 1 1)

/-- Evaluation identity for `brinkmannCurl`. -/
@[simp, grind =]
theorem brinkmannCurl_apply (W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (p : ℝ × (Fin 2 → ℝ)) :
    brinkmannCurl W p =
      fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 1 1)) p.2 (Pi.single 0 1) -
        fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 0 1)) p.2 (Pi.single 1 1) := by
  simp [brinkmannCurl]

/-- Definitional equation for `brinkmannCurl`. -/
theorem brinkmannCurl_def (W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ) :
    brinkmannCurl W = fun p ↦
      fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 1 1)) p.2 (Pi.single 0 1) -
        fderiv ℝ (fun x ↦ W (p.1, x) (Pi.single 0 1)) p.2 (Pi.single 1 1) :=
  funext fun p ↦ brinkmannCurl_apply W p

/-- **Flat-Transverse Mixed Ricci Identities for 4D Brinkmann Metrics.**
When `h = euclideanBilin2D`, the mixed `(u, x_a)` components of the 4D coordinate Ricci tensor
are given by `Ric_{u0} = (1/2) ∂_1 ω` and `Ric_{u1} = -(1/2) ∂_0 ω`, where
`ω = brinkmannCurl W`. -/
theorem coordRicci_brinkmann_flat_mixed
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {W : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ}
    {u v : ℝ} {x : Fin 2 → ℝ}
    (hG : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦
      brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) euclideanBilin2D) (u, v, x)) :
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦
      brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) euclideanBilin2D)
        (u, v, x) (1, 0, 0) (0, 0, Pi.single 0 1) =
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ brinkmannCurl W (u, y)) x (Pi.single 1 1) ∧
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦
      brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) euclideanBilin2D)
        (u, v, x) (1, 0, 0) (0, 0, Pi.single 1 1) =
      -(1 / 2 : ℝ) * fderiv ℝ (fun y ↦ brinkmannCurl W (u, y)) x (Pi.single 0 1) := by
  let G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ :=
    fun y ↦ brinkmannBilinForm (H (y.1, y.2.2)) (W (y.1, y.2.2)) euclideanBilin2D
  have hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x') := fun _ _ _ _ ↦ rfl
  have hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1 :=
    fun y b ↦ ⟨by simp [G], by simp [G]⟩
  let Γ := christoffelSecondKind G
  have hG_nd : ∀ y : F4, (G y).toBilinForm.Nondegenerate :=
    fun y ↦ (brinkmannBilinForm_nondegenerate_iff _ _ _).mpr euclideanBilin2D_nondegenerate
  have hG_diff_nhds : ∀ᶠ y in 𝓝 (u, v, x), DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hΓ_diff : DifferentiableAt ℝ Γ (u, v, x) :=
    (contDiffAt_christoffelSecondKind hG (n := 1) (by norm_num) (hG_nd _)).differentiableAt
      one_ne_zero
  have hι_cont := sliceX_continuous u v
  have hι_fd := sliceX_hasFDerivAt u v
  -- For any point `y` where `G` is differentiable, `Γ(y)(0,0,a)(0,0,b)` has zero `u`-, `x`-parts.
  have hΓxx_zero : ∀ᶠ y in 𝓝 (u, v, x), ∀ a b : Fin 2 → ℝ,
      (Γ y (0, 0, a) (0, 0, b)).2.2 = 0 := by
    filter_upwards [hG_diff_nhds] with y hy_d a b
    have hΓu0 : (Γ y (0, 0, a) (0, 0, b)).1 = 0 :=
      (brinkmann_christoffel_u_and_v_eq_zero hy_d
        (fun s ↦ hG_v y.1 s y.2.1 y.2.2) hG_010 (hG_nd y)).1 _ _
    refine euclideanBilin2D_nondegenerate.1 _ fun w ↦ ?_
    change euclideanBilin2D (Γ y (0, 0, a) (0, 0, b)).2.2 w = 0
    have hlow := apply_christoffelSecondKind (hG_nd y) (0, 0, a) (0, 0, b) (0, 0, w)
    have hlhs : G y (Γ y (0, 0, a) (0, 0, b)) (0, 0, w) =
        euclideanBilin2D (Γ y (0, 0, a) (0, 0, b)).2.2 w := by
      simp [G, hΓu0]
    rw [hlhs] at hlow; rw [hlow, christoffelFirstKind_apply]
    have hconst (p q r : Fin 2 → ℝ) :
        fderiv ℝ G y (0, 0, p) (0, 0, q) (0, 0, r) = 0 := by
      have h1 : fderiv ℝ (fun y' ↦ G y' (0, 0, q) (0, 0, r)) y (0, 0, p) =
          fderiv ℝ G y (0, 0, p) (0, 0, q) (0, 0, r) := by
        rw [TauCeti.fderiv_clm_apply_const_apply (hy_d.clm_apply (differentiableAt_const _)),
          TauCeti.fderiv_clm_apply_const_apply hy_d]
      rw [← h1, show (fun y' ↦ G y' (0, 0, q) (0, 0, r)) = fun _ ↦ euclideanBilin2D q r from
        funext fun y' ↦ by simp [G]]; simp
    rw [hconst a b w, hconst b a w, hconst w a b]; ring
  -- Compute `Γ(u, v, x')((0, 0, e_k), (1, 0, 0))` in the `x`-components near `x`.
  have hΓxu : ∀ᶠ x' in 𝓝 x,
      (Γ (u, v, x') (0, 0, Pi.single 0 1) (1, 0, 0)).2.2 0 = 0 ∧
      (Γ (u, v, x') (0, 0, Pi.single 0 1) (1, 0, 0)).2.2 1 =
        (1 / 2 : ℝ) * brinkmannCurl W (u, x') ∧
      (Γ (u, v, x') (0, 0, Pi.single 1 1) (1, 0, 0)).2.2 0 =
        -(1 / 2 : ℝ) * brinkmannCurl W (u, x') ∧
      (Γ (u, v, x') (0, 0, Pi.single 1 1) (1, 0, 0)).2.2 1 = 0 := by
    filter_upwards [hι_cont.continuousAt.preimage_mem_nhds hG_diff_nhds] with x' hx'_d
    have hΓu0 (k : Fin 2) : (Γ (u, v, x') (0, 0, Pi.single k 1) (1, 0, 0)).1 = 0 :=
      (brinkmann_christoffel_u_and_v_eq_zero hx'_d
        (fun s ↦ hG_v u s v x') hG_010 (hG_nd _)).1 _ _
    have hcomp (k j : Fin 2) :
        (Γ (u, v, x') (0, 0, Pi.single k 1) (1, 0, 0)).2.2 j =
          (fderiv ℝ (fun t ↦ W (u, t) (Pi.single j 1)) x' (Pi.single k 1) -
            fderiv ℝ (fun t ↦ W (u, t) (Pi.single k 1)) x' (Pi.single j 1)) / 2 := by
      have hlow := apply_christoffelSecondKind (hG_nd (u, v, x'))
        (0, 0, Pi.single k 1) (1, 0, 0) (0, 0, Pi.single j 1)
      have hlhs :
          G (u, v, x') (Γ (u, v, x') (0, 0, Pi.single k 1) (1, 0, 0)) (0, 0, Pi.single j 1) =
          (Γ (u, v, x') (0, 0, Pi.single k 1) (1, 0, 0)).2.2 j := by
        fin_cases j <;> simp [G, hΓu0]
      rw [hlhs] at hlow; rw [hlow, christoffelFirstKind_apply]
      have hcu :
          fderiv ℝ G (u, v, x') (1, 0, 0) (0, 0, Pi.single k 1) (0, 0, Pi.single j 1) = 0 := by
        have h1 : fderiv ℝ (fun y' ↦ G y' (0, 0, Pi.single k 1) (0, 0, Pi.single j 1))
            (u, v, x') (1, 0, 0) =
            fderiv ℝ G (u, v, x') (1, 0, 0) (0, 0, Pi.single k 1) (0, 0, Pi.single j 1) := by
          rw [TauCeti.fderiv_clm_apply_const_apply (hx'_d.clm_apply (differentiableAt_const _)),
            TauCeti.fderiv_clm_apply_const_apply hx'_d]
        rw [← h1, show (fun y' ↦ G y' (0, 0, Pi.single k 1) (0, 0, Pi.single j 1)) =
            fun _ ↦ euclideanBilin2D (Pi.single k 1) (Pi.single j 1) from
          funext fun y' ↦ by simp [G]]; simp
      have hW_deriv (a b : Fin 2) :
          fderiv ℝ G (u, v, x') (0, 0, Pi.single a 1) (1, 0, 0) (0, 0, Pi.single b 1) =
            fderiv ℝ (fun t ↦ W (u, t) (Pi.single b 1)) x' (Pi.single a 1) := by
        have h1 : HasFDerivAt (fun t ↦ W (u, t) (Pi.single b 1))
            (fderiv ℝ (fun y' ↦ G y' (1, 0, 0) (0, 0, Pi.single b 1)) (u, v, x') ∘L embX)
            x' := by
          have hcomp' := ((hx'_d.clm_apply (differentiableAt_const (1, 0, 0))).clm_apply
            (differentiableAt_const (0, 0, Pi.single b 1))).hasFDerivAt.comp x' (hι_fd x')
          exact hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [G])
        have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single a 1)) h1.fderiv
        rw [ContinuousLinearMap.comp_apply,
          TauCeti.fderiv_clm_apply_const_apply (hx'_d.clm_apply (differentiableAt_const _)),
          TauCeti.fderiv_clm_apply_const_apply hx'_d] at heq
        exact heq.symm
      have hW_deriv' (a b : Fin 2) :
          fderiv ℝ G (u, v, x') (0, 0, Pi.single a 1) (0, 0, Pi.single b 1) (1, 0, 0) =
            fderiv ℝ (fun t ↦ W (u, t) (Pi.single b 1)) x' (Pi.single a 1) := by
        have h1 : HasFDerivAt (fun t ↦ W (u, t) (Pi.single b 1))
            (fderiv ℝ (fun y' ↦ G y' (0, 0, Pi.single b 1) (1, 0, 0)) (u, v, x') ∘L embX)
            x' := by
          have hcomp' :=
            ((hx'_d.clm_apply (differentiableAt_const (0, 0, Pi.single b 1))).clm_apply
              (differentiableAt_const (1, 0, 0))).hasFDerivAt.comp x' (hι_fd x')
          exact hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [G])
        have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single a 1)) h1.fderiv
        rw [ContinuousLinearMap.comp_apply,
          TauCeti.fderiv_clm_apply_const_apply (hx'_d.clm_apply (differentiableAt_const _)),
          TauCeti.fderiv_clm_apply_const_apply hx'_d] at heq
        exact heq.symm
      rw [hcu, hW_deriv, hW_deriv']; ring
    refine ⟨by simpa using hcomp 0 0, ?_, ?_, by simpa using hcomp 1 1⟩
    · rw [hcomp 0 1, brinkmannCurl_apply]; ring
    · rw [hcomp 1 0, brinkmannCurl_apply]; ring
  -- Terms 2, 3, 4 in `(coordCurvature G (u, v, x) (0, 0, e_i) (1, 0, 0) (0, 0, e_k)).2.2` vanish.
  have hcurv_simp (i k : Fin 2) :
      (coordCurvature G (u, v, x) (0, 0, Pi.single i 1) (1, 0, 0) (0, 0, Pi.single k 1)).2.2 i =
        (fderiv ℝ Γ (u, v, x) (0, 0, Pi.single i 1) (0, 0, Pi.single k 1) (1, 0, 0)).2.2 i := by
    have h0 := brinkmann_christoffel_u_and_v_eq_zero (hG.differentiableAt (by simp))
      (fun s ↦ hG_v u s v x) hG_010 (hG_nd _)
    have hd2 :
        (fderiv ℝ Γ (u, v, x) (1, 0, 0) (0, 0, Pi.single k 1) (0, 0, Pi.single i 1)).2.2 = 0 := by
      have h1 : fderiv ℝ (fun y ↦ (Γ y (0, 0, Pi.single k 1) (0, 0, Pi.single i 1)).2.2)
          (u, v, x) (1, 0, 0) =
          (fderiv ℝ Γ (u, v, x) (1, 0, 0) (0, 0, Pi.single k 1) (0, 0, Pi.single i 1)).2.2 := by
        have hd := (hΓ_diff.clm_apply (differentiableAt_const (0, 0, Pi.single k 1))).clm_apply
          (differentiableAt_const (0, 0, Pi.single i 1))
        have hp := congrArg (fun L : F4 →L[ℝ] (Fin 2 → ℝ) ↦ L (1, 0, 0))
          (projX.hasFDerivAt.comp (u, v, x) hd.hasFDerivAt).fderiv
        rw [ContinuousLinearMap.comp_apply,
          TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const _)),
          TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at hp
        exact hp
      rw [← h1, Filter.EventuallyEq.fderiv_eq (hΓxx_zero.mono fun y hy ↦ hy _ _)]; simp
    have hq1 :
        (Γ (u, v, x) (Γ (u, v, x) (0, 0, Pi.single k 1) (1, 0, 0))
          (0, 0, Pi.single i 1)).2.2 = 0 := by
      let p := Γ (u, v, x) (0, 0, Pi.single k 1) (1, 0, 0)
      have hp1 : p.1 = 0 := h0.1 _ _
      have hp : p = p.2.1 • (0, 1, 0) + (0, 0, p.2.2) :=
        Prod.ext (by simp [hp1]) (Prod.ext (by simp) (by simp))
      change (Γ (u, v, x) p (0, 0, Pi.single i 1)).2.2 = 0
      conv_lhs => rw [hp]
      rw [map_add, map_smul, add_apply, smul_apply, h0.2.1, smul_zero, zero_add]
      exact hΓxx_zero.self_of_nhds p.2.2 (Pi.single i 1)
    have hq2 :
        Γ (u, v, x) (Γ (u, v, x) (0, 0, Pi.single k 1) (0, 0, Pi.single i 1)) (1, 0, 0) = 0 := by
      let p := Γ (u, v, x) (0, 0, Pi.single k 1) (0, 0, Pi.single i 1)
      have hp1 : p.1 = 0 := h0.1 _ _
      have hp22 : p.2.2 = 0 := hΓxx_zero.self_of_nhds _ _
      have hp : p = p.2.1 • (0, 1, 0) :=
        Prod.ext (by simp [hp1]) (Prod.ext (by simp) (by simp [hp22]))
      change Γ (u, v, x) p (1, 0, 0) = 0
      rw [hp, map_smul, smul_apply, h0.2.1, smul_zero]
    rw [coordCurvature_def]
    dsimp only [Γ] at hd2 hq1 hq2 ⊢
    simp only [Prod.snd_sub, Prod.snd_add, Pi.add_apply, hd2, hq1, hq2,
      Pi.zero_apply, sub_zero, add_zero]
  -- Evaluate each derivative term using `hΓxu`.
  have hd_term (k i : Fin 2) :
      (fderiv ℝ Γ (u, v, x) (0, 0, Pi.single i 1) (0, 0, Pi.single k 1) (1, 0, 0)).2.2 i =
        fderiv ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single k 1) (1, 0, 0)).2.2 i) x
          (Pi.single i 1) := by
    let pi_i : F4 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp projX
    have hd := (hΓ_diff.clm_apply (differentiableAt_const (0, 0, Pi.single k 1))).clm_apply
      (differentiableAt_const (1, 0, 0))
    have h1 := ((pi_i.hasFDerivAt.comp (u, v, x) hd.hasFDerivAt).comp x (hι_fd x)).fderiv
    have heq := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const _)),
      TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at heq
    exact heq.symm
  rw [brinkmann_coordRicci_eq_sum_transverse hG hG_v hG_010 (hG_nd _),
    brinkmann_coordRicci_eq_sum_transverse hG hG_v hG_010 (hG_nd _),
    hcurv_simp 0 0, hcurv_simp 1 0, hcurv_simp 0 1, hcurv_simp 1 1,
    hd_term 0 0, hd_term 0 1, hd_term 1 0, hd_term 1 1]
  have h00 : fderiv ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 0 1) (1, 0, 0)).2.2 0) x
      (Pi.single 0 1) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (hΓxu.mono fun t ht ↦ ht.1)]; simp
  have h11 : fderiv ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 1 1) (1, 0, 0)).2.2 1) x
      (Pi.single 1 1) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (hΓxu.mono fun t ht ↦ ht.2.2.2)]; simp
  have h01 : fderiv ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 0 1) (1, 0, 0)).2.2 1) x
      (Pi.single 1 1) =
      (1 / 2 : ℝ) * fderiv ℝ (fun t ↦ brinkmannCurl W (u, t)) x (Pi.single 1 1) := by
    rw [Filter.EventuallyEq.fderiv_eq (hΓxu.mono fun t ht ↦ ht.2.1)]
    have hcd : DifferentiableAt ℝ (fun t ↦ brinkmannCurl W (u, t)) x := by
      have hΓd :
          DifferentiableAt ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 0 1) (1, 0, 0)).2.2 1) x := by
        let pi₁ : F4 →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp projX
        exact (pi₁.differentiableAt.comp (u, v, x)
          ((hΓ_diff.clm_apply (differentiableAt_const (0, 0, Pi.single 0 1))).clm_apply
            (differentiableAt_const (1, 0, 0)))).comp x (hι_fd x).differentiableAt
      exact (hΓd.const_mul 2).congr_of_eventuallyEq
        (hΓxu.mono fun t ht ↦ by dsimp only; rw [ht.2.1]; ring)
    rw [fderiv_const_mul hcd]; rfl
  have h10 : fderiv ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 1 1) (1, 0, 0)).2.2 0) x
      (Pi.single 0 1) =
      -(1 / 2 : ℝ) * fderiv ℝ (fun t ↦ brinkmannCurl W (u, t)) x (Pi.single 0 1) := by
    rw [Filter.EventuallyEq.fderiv_eq (hΓxu.mono fun t ht ↦ ht.2.2.1)]
    have hcd : DifferentiableAt ℝ (fun t ↦ brinkmannCurl W (u, t)) x := by
      have hΓd :
          DifferentiableAt ℝ (fun t ↦ (Γ (u, v, t) (0, 0, Pi.single 1 1) (1, 0, 0)).2.2 0) x := by
        let pi₀ : F4 →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp projX
        exact (pi₀.differentiableAt.comp (u, v, x)
          ((hΓ_diff.clm_apply (differentiableAt_const (0, 0, Pi.single 1 1))).clm_apply
            (differentiableAt_const (1, 0, 0)))).comp x (hι_fd x).differentiableAt
      exact (hΓd.const_mul (-2)).congr_of_eventuallyEq
        (hΓxu.mono fun t ht ↦ by dsimp only; rw [ht.2.2.1]; ring)
    rw [fderiv_const_mul hcd]; rfl
  exact ⟨by rw [h00, h01, zero_add], by rw [h10, h11, add_zero]⟩

/-- Transverse `x`-component of the coordinate Riemann curvature of a pure 4D pp-wave metric
`G(u, v, x) = ppWaveBilinForm (H(u, x))` on `e_i, ξ, η`. -/
theorem coordCurvature_ppWave_transverse_x
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {u v : ℝ} {x : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ H (y.1, y.2.2)) (u, v, x))
    (i : Fin 2) (ξ η : ℝ × ℝ × (Fin 2 → ℝ)) :
    (coordCurvature (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ ppWaveBilinForm (H (y.1, y.2.2))) (u, v, x)
        (0, 0, Pi.single i 1) ξ η).2.2 i =
      -(1 / 2 : ℝ) *
        iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single i 1, Pi.single i 1] * (ξ.1 * η.1) := by
  let G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ := fun y ↦ ppWaveBilinForm (H (y.1, y.2.2))
  have hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x') := fun _ _ _ _ ↦ rfl
  have hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1 :=
    fun y b ↦ ⟨by simp [G], by simp [G]⟩
  let Γ := christoffelSecondKind G
  have hG : ContDiffAt ℝ 2 G (u, v, x) :=
    (contDiff_ppWaveBilinForm.contDiffAt.of_le (by simp)).comp (u, v, x) hH
  have hG_nd : ∀ y : F4, (G y).toBilinForm.Nondegenerate :=
    fun y ↦ ppWaveBilinForm_nondegenerate _
  have hG_diff_nhds : ∀ᶠ y in 𝓝 (u, v, x), DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hH_diff_nhds :
      ∀ᶠ y in 𝓝 (u, v, x), DifferentiableAt ℝ (fun y' : F4 ↦ H (y'.1, y'.2.2)) y :=
    (hH.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hΓ_diff : DifferentiableAt ℝ Γ (u, v, x) :=
    (contDiffAt_christoffelSecondKind hG (n := 1) (by norm_num) (hG_nd _)).differentiableAt
      one_ne_zero
  have hι_cont := sliceX_continuous u v
  have hι_fd := sliceX_hasFDerivAt u v
  -- Closed-form `x`-component of `Γ y a b` for pure pp-waves on a neighborhood of `(u, v, x)`.
  have hΓx_nhds : ∀ᶠ y in 𝓝 (u, v, x), ∀ a b : F4, ∀ j : Fin 2,
      (Γ y a b).2.2 j =
        -(1 / 2 : ℝ) * fderiv ℝ (fun y' : F4 ↦ H (y'.1, y'.2.2)) y (0, 0, Pi.single j 1) *
          (a.1 * b.1) := by
    filter_upwards [hG_diff_nhds, hH_diff_nhds] with y hy_d hy_Hd a b j
    have hΓu0 : (Γ y a b).1 = 0 :=
      (brinkmann_christoffel_u_and_v_eq_zero hy_d
        (fun s ↦ hG_v y.1 s y.2.1 y.2.2) hG_010 (hG_nd y)).1 a b
    have hlow := apply_christoffelSecondKind (hG_nd y) a b (0, 0, Pi.single j 1)
    have hlhs : G y (Γ y a b) (0, 0, Pi.single j 1) = (Γ y a b).2.2 j := by
      fin_cases j <;> simp [G, hΓu0]
    rw [hlhs] at hlow; rw [hlow, christoffelFirstKind_apply]
    have hfd_G (p q r : F4) :
        fderiv ℝ G y p q r = fderiv ℝ (fun y' : F4 ↦ H (y'.1, y'.2.2)) y p * (q.1 * r.1) := by
      have h1 : fderiv ℝ (fun y' ↦ G y' q r) y p = fderiv ℝ G y p q r := by
        rw [TauCeti.fderiv_clm_apply_const_apply (hy_d.clm_apply (differentiableAt_const q)),
          TauCeti.fderiv_clm_apply_const_apply hy_d]
      rw [← h1]
      have hfun : (fun y' : F4 ↦ G y' q r) = fun y' ↦
          H (y'.1, y'.2.2) * (q.1 * r.1) +
            (-(q.1 * r.2.1 + r.1 * q.2.1) + (q.2.2 0 * r.2.2 0 + q.2.2 1 * r.2.2 1)) :=
        funext fun y' ↦ by simp only [G, ppWaveBilinForm_apply]; ring
      rw [hfun]
      have hf := ((hy_Hd.hasFDerivAt.mul_const (q.1 * r.1)).add_const
        (-(q.1 * r.2.1 + r.1 * q.2.1) + (q.2.2 0 * r.2.2 0 + q.2.2 1 * r.2.2 1))).fderiv
      have := congrArg (fun L : F4 →L[ℝ] ℝ ↦ L p) hf
      simpa [mul_comm] using this
    rw [hfd_G a b (0, 0, Pi.single j 1), hfd_G b a (0, 0, Pi.single j 1),
      hfd_G (0, 0, Pi.single j 1) a b]
    simp only [mul_zero, add_zero, zero_sub]
    ring
  have hΓx_at := hΓx_nhds.self_of_nhds
  have hΓu_at : ∀ a b : F4, (Γ (u, v, x) a b).1 = 0 :=
    (brinkmann_christoffel_u_and_v_eq_zero (hG.differentiableAt (by simp))
      (fun s ↦ hG_v u s v x) hG_010 (hG_nd _)).1
  -- Both quadratic terms and the second derivative term vanish in the `x`-component.
  have hd2 : (fderiv ℝ Γ (u, v, x) ξ η (0, 0, Pi.single i 1)).2.2 i = 0 := by
    let pi_i : F4 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp projX
    have hd := (hΓ_diff.clm_apply (differentiableAt_const η)).clm_apply
      (differentiableAt_const (0, 0, Pi.single i 1))
    have h1 := congrArg (fun L : F4 →L[ℝ] ℝ ↦ L ξ)
      (pi_i.hasFDerivAt.comp (u, v, x) hd.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.comp_apply,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const η)),
      TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at h1
    dsimp only [pi_i, ContinuousLinearMap.comp_apply, projX, ContinuousLinearMap.proj_apply] at h1
    simp only [ContinuousLinearMap.coe_snd'] at h1
    rw [← h1, Filter.EventuallyEq.fderiv_eq
      (hΓx_nhds.mono fun y hy ↦ by simpa using hy η (0, 0, Pi.single i 1) i)]
    simp
  have hq1 : (Γ (u, v, x) (Γ (u, v, x) η ξ) (0, 0, Pi.single i 1)).2.2 i = 0 := by
    rw [hΓx_at, hΓu_at]; simp
  have hq2 : (Γ (u, v, x) (Γ (u, v, x) η (0, 0, Pi.single i 1)) ξ).2.2 i = 0 := by
    rw [hΓx_at, hΓu_at]; simp
  -- Evaluate the first derivative term via `iteratedFDeriv ℝ 2`.
  have hι_c : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ ↦ ((u, v, t) : F4)) x :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hH_slice : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ ↦ H (u, t)) x :=
    show ContDiffAt ℝ 2
        ((fun y : F4 ↦ H (y.1, y.2.2)) ∘ fun t : Fin 2 → ℝ ↦ ((u, v, t) : F4)) x from
      hH.comp x hι_c
  have hfd_slice_nhds : ∀ᶠ t in 𝓝 x,
      fderiv ℝ (fun y' : F4 ↦ H (y'.1, y'.2.2)) (u, v, t) (0, 0, Pi.single i 1) =
        fderiv ℝ (fun s : Fin 2 → ℝ ↦ H (u, s)) t (Pi.single i 1) := by
    filter_upwards [hι_cont.continuousAt.preimage_mem_nhds hH_diff_nhds] with t ht
    have h1 := (ht.hasFDerivAt.comp t (hι_fd t)).fderiv
    exact (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h1).symm
  have hd1 : (fderiv ℝ Γ (u, v, x) (0, 0, Pi.single i 1) η ξ).2.2 i =
      -(1 / 2 : ℝ) *
        iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single i 1, Pi.single i 1] *
          (ξ.1 * η.1) := by
    let pi_i : F4 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp projX
    have hd := (hΓ_diff.clm_apply (differentiableAt_const η)).clm_apply (differentiableAt_const ξ)
    have h1 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
      ((pi_i.hasFDerivAt.comp (u, v, x) hd.hasFDerivAt).comp x (hι_fd x)).fderiv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.fderiv_clm_apply_const_apply (hΓ_diff.clm_apply (differentiableAt_const η)),
      TauCeti.fderiv_clm_apply_const_apply hΓ_diff] at h1
    change fderiv ℝ (fun t ↦ (Γ (u, v, t) η ξ).2.2 i) x (Pi.single i 1) =
      (fderiv ℝ Γ (u, v, x) (0, 0, Pi.single i 1) η ξ).2.2 i at h1
    rw [← h1]
    have hev : (fun t ↦ (Γ (u, v, t) η ξ).2.2 i) =ᶠ[𝓝 x]
        fun t ↦ (-(1 / 2 : ℝ) * (ξ.1 * η.1)) *
          fderiv ℝ (fun s : Fin 2 → ℝ ↦ H (u, s)) t (Pi.single i 1) := by
      filter_upwards [hι_cont.continuousAt.preimage_mem_nhds hΓx_nhds,
        hfd_slice_nhds] with t ht1 ht2
      rw [ht1 η ξ i, ht2]; ring
    rw [hev.fderiv_eq]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun s : Fin 2 → ℝ ↦ H (u, s))) x :=
      (hH_slice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_const_mul (hfd_diff.clm_apply (differentiableAt_const _)),
      smul_apply, smul_eq_mul,
      TauCeti.fderiv_clm_apply_const_apply hfd_diff, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  dsimp only [Γ, G] at hd1 hd2 hq1 hq2
  rw [coordCurvature_def]
  simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, hd1, hd2, hq1, hq2,
    sub_zero, add_zero]

/-- **Pure pp-Wave Coordinate Ricci Formula.**
For any `C²` 4D pp-wave metric `G(u, v, x) = ppWaveBilinForm (H(u, x))`,
`coordRicci G (u, v, x) ξ η = -(1/2) (∂_0² H + ∂_1² H) ξ_u η_u`. -/
theorem coordRicci_ppWave
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {u v : ℝ} {x : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ H (y.1, y.2.2)) (u, v, x))
    (ξ η : ℝ × ℝ × (Fin 2 → ℝ)) :
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ ppWaveBilinForm (H (y.1, y.2.2))) (u, v, x) ξ η =
      -(1 / 2 : ℝ) *
        (iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single 0 1, Pi.single 0 1] +
          iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single 1 1, Pi.single 1 1]) *
        (ξ.1 * η.1) := by
  let G : F4 → F4 →L[ℝ] F4 →L[ℝ] ℝ := fun y ↦ ppWaveBilinForm (H (y.1, y.2.2))
  have hG_v : ∀ u' v₁' v₂' x', G (u', v₁', x') = G (u', v₂', x') := fun _ _ _ _ ↦ rfl
  have hG_010 : ∀ y b, G y (0, 1, 0) b = -b.1 ∧ G y b (0, 1, 0) = -b.1 :=
    fun y b ↦ ⟨by simp [G], by simp [G]⟩
  have hG : ContDiffAt ℝ 2 G (u, v, x) :=
    (contDiff_ppWaveBilinForm.contDiffAt.of_le (by simp)).comp (u, v, x) hH
  rw [brinkmann_coordRicci_eq_sum_transverse hG hG_v hG_010 (ppWaveBilinForm_nondegenerate _),
    coordCurvature_ppWave_transverse_x hH 0 ξ η,
    coordCurvature_ppWave_transverse_x hH 1 ξ η]
  ring

/-- Identification of the second iterated derivative `iteratedFDeriv ℝ 2 f x ![v, w]` with the
directional derivative `fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v` when `fderiv ℝ f` is
differentiable at `x`. -/
theorem iteratedFDeriv_two_eq_fderiv_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    iteratedFDeriv ℝ 2 f x ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  rw [iteratedFDeriv_two_apply, TauCeti.fderiv_clm_apply_const_apply hf]
  simp

/-- A `C²` 4D pp-wave metric is Ricci-flat at `(u, v, x)` if and only if `H(u, ·)` is harmonic
at `x` in the `iteratedFDeriv` formulation. -/
theorem coordRicci_ppWave_eq_zero_iff
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {u v : ℝ} {x : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ H (y.1, y.2.2)) (u, v, x)) :
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ ppWaveBilinForm (H (y.1, y.2.2))) (u, v, x) = 0 ↔
      iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single 0 1, Pi.single 0 1] +
        iteratedFDeriv ℝ 2 (fun t ↦ H (u, t)) x ![Pi.single 1 1, Pi.single 1 1] = 0 := by
  rw [coordRicci_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ξ η ↦ by rw [coordRicci_ppWave hH, h]; ring⟩
  have h1 := h (1, 0, 0) (1, 0, 0)
  rw [coordRicci_ppWave hH] at h1
  linarith

/-- A `C²` 4D pp-wave metric is Ricci-flat at `(u, v, x)` if and only if `H(u, ·)` is harmonic
at `x` in the iterated `fderiv` formulation. -/
theorem coordRicci_ppWave_eq_zero_iff_fderiv
    {H : ℝ × (Fin 2 → ℝ) → ℝ} {u v : ℝ} {x : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ H (y.1, y.2.2)) (u, v, x)) :
    coordRicci (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ ppWaveBilinForm (H (y.1, y.2.2))) (u, v, x) = 0 ↔
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 1 1)) x (Pi.single 1 1) =
        0 := by
  have hι_c : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ ↦ ((u, v, t) : F4)) x :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hH_slice : ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ ↦ H (u, t)) x :=
    show ContDiffAt ℝ 2
        ((fun y : F4 ↦ H (y.1, y.2.2)) ∘ fun t : Fin 2 → ℝ ↦ ((u, v, t) : F4)) x from
      hH.comp x hι_c
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun t : Fin 2 → ℝ ↦ H (u, t))) x :=
    (hH_slice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [coordRicci_ppWave_eq_zero_iff hH, iteratedFDeriv_two_eq_fderiv_fderiv hfd,
    iteratedFDeriv_two_eq_fderiv_fderiv hfd]

end CoordRicci

/-! ### 3. Manifold Curvature and Ricci Tensor in an Arbitrary Smooth Chart -/

private theorem congr_three {α₁ α₂ α₃ β : Type*} (f : α₁ → α₂ → α₃ → β)
    {a₁ a₂ : α₁} {b₁ b₂ : α₂} {c₁ c₂ : α₃} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha hb hc; rfl

section ChartRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F] in
private theorem isInvertible_mfderiv_chart
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target) {y : M} (hy : y ∈ c.source) :
    (mfderiv I 𝓘(ℝ, F) c y).IsInvertible ∧
      (mfderiv 𝓘(ℝ, F) I c.symm (c y)).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, F) c y).inverse = mfderiv 𝓘(ℝ, F) I c.symm (c y) := by
  have hc_d := (hc_src.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcs_d := (hc_tgt.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt
    (by simp)
  have hleft : (mfderiv 𝓘(ℝ, F) I c.symm (c y)).comp (mfderiv I 𝓘(ℝ, F) c y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (((hcs_d.hasMFDerivAt.comp y hc_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun y' hy' ↦
        (c.left_inv hy').symm)).mfderiv).symm.trans (hasMFDerivAt_id y).mfderiv
  have hc_ds : HasMFDerivAt I 𝓘(ℝ, F) c (c.symm (c y)) (mfderiv I 𝓘(ℝ, F) c y) := by
    rw [c.left_inv hy]; exact hc_d.hasMFDerivAt
  have hright : (mfderiv I 𝓘(ℝ, F) c y).comp (mfderiv 𝓘(ℝ, F) I c.symm (c y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (c y)) :=
    (((hc_ds.comp (c y) hcs_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (c.open_target.mem_nhds (c.map_source hy)) fun z hz ↦
        (c.right_inv hz).symm)).mfderiv).symm.trans (hasMFDerivAt_id (c y)).mfderiv
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hright hleft,
    ContinuousLinearMap.IsInvertible.of_inverse hleft hright,
    ContinuousLinearMap.inverse_eq hright hleft⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem chartMetric_props
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = G z u v) :
    ContDiffOn ℝ ∞ G c.target ∧
      (∀ z ∈ c.target, (G z).toBilinForm.IsSymm ∧ (G z).toBilinForm.Nondegenerate) := by
  let dcs (z : F) : F →L[ℝ] TangentSpace I (c.symm z) :=
    (mfderiv 𝓘(ℝ, F) I c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  let G_coord : F → F →L[ℝ] F →L[ℝ] ℝ := fun z ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ (g (c.symm z) (dcs z ξ)).comp (dcs z)
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
  have hG_eq : ∀ z ∈ c.target, G z = G_coord z := fun z hz ↦ by
    ext u v; exact (hg_coord z hz u v).symm
  have hGc_sm : ContDiffOn ℝ ∞ G_coord c.target := by
    rw [← contMDiffOn_iff_contDiffOn]; intro z hz
    refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun ξ ↦
      TauCeti.contMDiffWithinAt_clm_apply.mpr fun η ↦ ?_
    have hg_at : ContMDiffWithinAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun w ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (c.symm w) (g (c.symm w))) c.target z :=
      (g.contMDiff (c.symm z)).comp_contMDiffWithinAt z (hc_tgt z hz)
    exact (contMDiffWithinAt_totalSpace_iff.mp (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (b := c.symm) hg_at
      ((hc_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl c.open_target ξ) z hz)
      ((hc_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl c.open_target η) z hz))).2
  refine ⟨hGc_sm.congr hG_eq, fun z hz ↦ ?_⟩
  have hsymm : (G z).toBilinForm.IsSymm := ⟨fun u v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ← hg_coord z hz u v, ← hg_coord z hz v u]
    exact g.apply_comm _ _ _⟩
  have hinv := (isInvertible_mfderiv_chart hc_src hc_tgt (c.map_target hz)).2.1
  rw [c.right_inv hz] at hinv
  obtain ⟨L, hL⟩ := hinv
  let e : F ≃L[ℝ] TangentSpace I (c.symm z) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans L
  have he_app (ξ : F) : e ξ = mfderiv 𝓘(ℝ, F) I c.symm z ξ := DFunLike.congr_fun hL ξ
  have hcongr : (G z).toBilinForm = (g (c.symm z)).toBilinForm.congr e.symm.toLinearEquiv :=
    LinearMap.BilinForm.ext fun u v ↦ by
      change G z u v = g (c.symm z) (e u) (e v); rw [he_app u, he_app v, hg_coord z hz u v]
  exact ⟨hsymm, by rw [hcongr]; exact (g.nondegenerate _).congr e.symm.toLinearEquiv⟩

/-- **Chart Curvature Identity.** Let `c : M ⇀ F` be any smooth chart into a finite-dimensional
normed space `F` in which a smooth nondegenerate metric `g` has coordinate expression
`G : F → F →L[ℝ] F →L[ℝ] ℝ`. Then for any Levi-Civita connection `cov` of `g` and any
`y ∈ c.source`, the Riemann curvature tensor of `cov` evaluated on coordinate vector fields equals
the pushforward of `coordCurvature G (c y)`. -/
theorem curvatureTensor_eq_coordCurvature_of_chart
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = G z u v)
    {y : M} (hy : y ∈ c.source) (a d b : F) :
    cov.curvatureTensor y
      (mfderiv 𝓘(ℝ, F) I c.symm (c y) a)
      (mfderiv 𝓘(ℝ, F) I c.symm (c y) d)
      (mfderiv 𝓘(ℝ, F) I c.symm (c y) b) =
      mfderiv 𝓘(ℝ, F) I c.symm (c y) (coordCurvature G (c y) a d b : F) := by
  let X : F → Π z : M, TangentSpace I z :=
    fun u ↦ VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ u)
  let dcs (y' : M) : F →L[ℝ] TangentSpace I y' :=
    (mfderiv I 𝓘(ℝ, F) c y').inverse.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c y')).symm.toContinuousLinearMap
  have hX_dcs : ∀ y' : M, ∀ u : F, X u y' = dcs y' u := fun _ _ ↦ rfl
  have hdcs_mf (y' : M) (hy' : y' ∈ c.source) (u : F) :
      dcs y' u = mfderiv 𝓘(ℝ, F) I c.symm (c y') u :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, F) (c y') →L[ℝ] TangentSpace I y' ↦ L u)
      (isInvertible_mfderiv_chart hc_src hc_tgt hy').2.2
  have hV_const (w : F) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun z ↦ (⟨z, w⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : F ↦ w)).2 contDiff_const
  have hX_smooth : ∀ u : F,
      ContMDiffOn I I.tangent ∞ (fun y' ↦ (X u y' : TangentBundle I M)) c.source :=
    fun u y' hy' ↦ ((hV_const u (c y')).mpullback_vectorField_preimage
      (hc_src.contMDiffAt (c.open_source.mem_nhds hy'))
      (isInvertible_mfderiv_chart hc_src hc_tgt hy').1 (by simp)).contMDiffWithinAt
  have hX_bracket : ∀ y' ∈ c.source, ∀ u v : F, mlieBracket I (X u) (X v) y' = 0 :=
      fun y' hy' u v ↦ by
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold 𝓘(ℝ, F) (minSmoothness ℝ 2) F := IsManifold.of_le (n := ∞) (by simp)
    have hmp := VectorField.mpullback_mlieBracket
      (hV := (hV_const u (c y')).mdifferentiableAt (by simp))
      (hW := (hV_const v (c y')).mdifferentiableAt (by simp))
      (hf := hc_src.contMDiffAt (c.open_source.mem_nhds hy')) (by simp)
    have hzero : mlieBracket 𝓘(ℝ, F) (fun _ : F ↦ u) (fun _ : F ↦ v) = 0 := by
      ext z; exact mlieBracket_const_model_space u v z
    change mlieBracket I (VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ u))
      (VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ v)) y' = 0
    rw [← hmp, hzero, VectorField.mpullback_zero]; rfl
  obtain ⟨hG_sm, hG_props⟩ := chartMetric_props g hc_src hc_tgt hg_coord
  let Γ := christoffelSecondKind G
  have hΓ_sm : ContDiffOn ℝ ∞ Γ c.target := by
    intro z hz
    exact (contDiffAt_christoffelSecondKind (hG_sm.contDiffAt (c.open_target.mem_nhds hz))
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) (hG_props z hz).2).contDiffWithinAt
  have hG_apply_X : ∀ y' ∈ c.source, ∀ u v : F, g y' (X u y') (X v y') = G (c y') u v :=
    fun y' hy' u v ↦ by
      rw [hX_dcs, hX_dcs, hdcs_mf y' hy' u, hdcs_mf y' hy' v]
      have h := hg_coord (c y') (c.map_source hy') u v
      let v₁ := mfderiv 𝓘(ℝ, F) I c.symm (c y') u
      let v₂ := mfderiv 𝓘(ℝ, F) I c.symm (c y') v
      change g (c.symm (c y')) v₁ v₂ = G (c y') u v at h
      change g y' v₁ v₂ = G (c y') u v
      rwa [c.left_inv hy'] at h
  have hderiv_G (y' : M) (hy' : y' ∈ c.source) (u v w : F) :
      mvfderiv I (fun z ↦ g z (X u z) (X v z)) y' (X w y') = fderiv ℝ G (c y') w u v := by
    have hev : (fun z ↦ g z (X u z) (X v z)) =ᶠ[𝓝 y'] fun z ↦ G (c z) u v :=
      Filter.eventually_of_mem (c.open_source.mem_nhds hy') fun z hz ↦ hG_apply_X z hz u v
    have hc_d := (hc_src.contMDiffAt (c.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
    have hG_d := ((hG_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy'))).differentiableAt
      (by simp)).clm_apply (differentiableAt_const u) |>.clm_apply (differentiableAt_const v)
    have hcomp :=
      (hG_d.hasFDerivAt.hasMFDerivAt.comp y' hc_d.hasMFDerivAt).congr_of_eventuallyEq hev
    have hmf_X : mfderiv I 𝓘(ℝ, F) c y' (X w y') = w := by
      rw [hX_dcs, hdcs_mf y' hy' w]
      have hself := (isInvertible_mfderiv_chart hc_src hc_tgt hy').1.self_comp_inverse
      rw [(isInvertible_mfderiv_chart hc_src hc_tgt hy').2.2] at hself
      exact DFunLike.congr_fun hself w
    have h1 := DFunLike.congr_fun hcomp.mfderiv (X w y')
    change mvfderiv I (fun z ↦ g z (X u z) (X v z)) y' (X w y') =
      fderiv ℝ (fun z ↦ G z u v) (c y') (mfderiv I 𝓘(ℝ, F) c y' (X w y')) at h1
    rw [hmf_X] at h1
    have hG_d0 := (hG_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy'))).differentiableAt
      (by simp)
    rw [TauCeti.fderiv_clm_apply_const_apply (hG_d0.clm_apply (differentiableAt_const u)),
      TauCeti.fderiv_clm_apply_const_apply hG_d0] at h1
    exact h1
  -- Identify `cov (X v) y' (X u y') = X (Γ (c y') u v) y'` on `c.source`.
  have hcov_X : ∀ y' ∈ c.source, ∀ u v : F, cov (X v) y' (X u y') = X (Γ (c y') u v) y' := by
    intro y' hy' u v
    rw [← sub_eq_zero]
    refine (g.nondegenerate y').1 _ fun ξ ↦ ?_
    obtain ⟨w₀, rfl⟩ := (isInvertible_mfderiv_chart hc_src hc_tgt hy').2.1.surjective ξ
    let w : F := w₀
    have hXw : X w y' = mfderiv 𝓘(ℝ, F) I c.symm (c y') w₀ :=
      (hX_dcs y' w).trans (hdcs_mf y' hy' w₀)
    rw [← hXw]
    have hXu_d :=
      ((hX_smooth u).contMDiffAt (c.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
    have hXv_d :=
      ((hX_smooth v).contMDiffAt (c.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
    have hXw_d :=
      ((hX_smooth w).contMDiffAt (c.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
    have hkos := hcov.two_apply_eq_koszul hXu_d hXv_d hXw_d
    rw [g.koszul_apply, hderiv_G y' hy' v w u, hderiv_G y' hy' w u v, hderiv_G y' hy' u v w,
      hX_bracket y' hy' u v, hX_bracket y' hy' u w, hX_bracket y' hy' v w] at hkos
    simp only [map_zero, zero_apply, sub_zero, add_zero] at hkos
    have hlow := apply_christoffelSecondKind (hG_props (c y') (c.map_source hy')).2 u v w
    rw [christoffelFirstKind_apply] at hlow
    have hlin : g y' (cov (X v) y' (X u y') - X (Γ (c y') u v) y') (X w y') =
        g y' (cov (X v) y' (X u y')) (X w y') - g y' (X (Γ (c y') u v) y') (X w y') := by
      simp [map_sub]
    change g y' (cov (X v) y' (X u y') - X (Γ (c y') u v) y') (X w y') = 0
    rw [hlin, hG_apply_X y' hy' (Γ (c y') u v) w, hlow]
    have hsymm_dG : fderiv ℝ G (c y') v w u = fderiv ℝ G (c y') v u w :=
      TauCeti.fderiv_apply_apply_comm
        (Filter.eventually_of_mem (c.open_target.mem_nhds (c.map_source hy'))
          fun z hz ↦ (hG_props z hz).1.eq w u) v
    rw [hsymm_dG] at hkos
    linarith
  -- Compute iterated covariant derivative `cov (fun y' ↦ cov (X v) y' (X u y')) y (X w y)`.
  let e := Module.finBasis ℝ F
  have hcov_cov (w u v : F) :
      cov (fun y' ↦ cov (X v) y' (X u y')) y (X w y) =
        X (fderiv ℝ Γ (c y) w u v + Γ (c y) w (Γ (c y) u v)) y := by
    let f : Fin (Module.finrank ℝ F) → M → ℝ := fun i y' ↦ e.coord i (Γ (c y') u v)
    let σ : Π y' : M, TangentSpace I y' := ∑ i, f i • X (e i)
    have hΓ_c_sm : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun y' ↦ Γ (c y') u v) c.source :=
      ((hΓ_sm.clm_apply contDiffOn_const).clm_apply contDiffOn_const).contMDiffOn.comp
        hc_src (fun _ hy' ↦ c.map_source hy')
    have hf_sm (i : Fin (Module.finrank ℝ F)) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) c.source :=
      (e.coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn hΓ_c_sm
    have hf_d (i : Fin (Module.finrank ℝ F)) : MDiffAt (f i) y :=
      ((hf_sm i).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hXe_d (i : Fin (Module.finrank ℝ F)) : MDiffAt (T% (X (e i))) y :=
      ((hX_smooth (e i)).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hdecomp_fn (ξ : F) : ξ = ∑ i, e.coord i ξ • e i := by
      simp_rw [e.coord_apply]; exact (e.sum_repr ξ).symm
    have hσ_eq (y' : M) (hy' : y' ∈ c.source) : σ y' = X (Γ (c y') u v) y' := by
      simp only [σ, Finset.sum_apply, Pi.smul_apply', f]
      rw [hX_dcs y' (Γ (c y') u v)]
      conv_rhs => rw [hdecomp_fn (Γ (c y') u v)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hX_dcs y' (e i)]
    have hev : (fun y' ↦ cov (X v) y' (X u y')) =ᶠ[𝓝 y] σ :=
      Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun y' hy' ↦
        (hcov_X y' hy' u v).trans (hσ_eq y' hy').symm
    have hσ_d : MDiffAt (T% σ) y := by
      simpa [σ, Finset.sum_fn] using MDifferentiableAt.sum_section
        (t := fun i y' ↦ f i y' • X (e i) y') (s := Finset.univ) fun i _ ↦
          (hf_d i).smul_section (hXe_d i)
    have hτ_d : MDiffAt (T% (fun y' ↦ cov (X v) y' (X u y'))) y :=
      hσ_d.congr_of_eventuallyEq (hev.mono fun z hz ↦ by simp [hz])
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hτ_d hσ_d Filter.univ_mem hev]
    change cov (∑ i, f i • X (e i)) y (X w y) = _
    rw [cov.isCovariantDerivativeOnUniv.sum
      (fun i _ ↦ (hf_d i).smul_section (hXe_d i)) (Set.mem_univ y), sum_apply]
    have hterm (i : Fin (Module.finrank ℝ F)) :
        cov (f i • X (e i)) y (X w y) =
          f i y • X (Γ (c y) w (e i)) y +
            e.coord i (fderiv ℝ Γ (c y) w u v) • X (e i) y := by
      rw [cov.isCovariantDerivativeOnUniv.leibniz_apply (hXe_d i) (hf_d i) (X w y),
        hcov_X y hy w (e i)]
      congr 2
      have hfd_f : mvfderiv I (f i) y (X w y) = e.coord i (fderiv ℝ Γ (c y) w u v) := by
        let L : F →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
        have hΓ_d := ((hΓ_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).differentiableAt
          (by simp)).clm_apply (differentiableAt_const u) |>.clm_apply (differentiableAt_const v)
        have hc_d := (hc_src.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
        have hcomp := (L.hasFDerivAt.comp (c y) hΓ_d.hasFDerivAt).hasMFDerivAt.comp y
          hc_d.hasMFDerivAt
        have hmf_X : mfderiv I 𝓘(ℝ, F) c y (X w y) = w := by
          rw [hX_dcs y w, hdcs_mf y hy w]
          have hself := (isInvertible_mfderiv_chart hc_src hc_tgt hy).1.self_comp_inverse
          rw [(isInvertible_mfderiv_chart hc_src hc_tgt hy).2.2] at hself
          exact DFunLike.congr_fun hself w
        have h1 := DFunLike.congr_fun hcomp.mfderiv (X w y)
        change mvfderiv I (f i) y (X w y) =
          L (fderiv ℝ (fun z ↦ Γ z u v) (c y) (mfderiv I 𝓘(ℝ, F) c y (X w y))) at h1
        rw [hmf_X] at h1
        have hΓ_d0 := (hΓ_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).differentiableAt
          (by simp)
        rw [TauCeti.fderiv_clm_apply_const_apply (hΓ_d0.clm_apply (differentiableAt_const u)),
          TauCeti.fderiv_clm_apply_const_apply hΓ_d0] at h1
        exact h1
      exact hfd_f
    simp_rw [hterm, Finset.sum_add_distrib]
    have hX_lin (ξ η : F) : X (ξ + η) y = X ξ y + X η y := by
      rw [hX_dcs y (ξ + η), hX_dcs y ξ, hX_dcs y η, map_add]
    have h1 : (∑ i, f i y • X (Γ (c y) w (e i)) y) = X (Γ (c y) w (Γ (c y) u v)) y := by
      rw [hX_dcs y (Γ (c y) w (Γ (c y) u v))]
      conv_rhs => rw [hdecomp_fn (Γ (c y) u v)]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hX_dcs y (Γ (c y) w (e i))]
    have h2 : (∑ i, e.coord i (fderiv ℝ Γ (c y) w u v) • X (e i) y) =
        X (fderiv ℝ Γ (c y) w u v) y := by
      rw [hX_dcs y (fderiv ℝ Γ (c y) w u v)]
      conv_rhs => rw [hdecomp_fn (fderiv ℝ Γ (c y) w u v)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hX_dcs y (e i)]
    rw [h1, h2, ← hX_lin, add_comm]
  -- Assemble the curvature tensor identity.
  have hmain : cov.curvatureTensor y (X a y) (X d y) (X b y) =
      X (coordCurvature G (c y) a d b) y := by
    rw [cov.curvatureTensor_apply_of_contMDiffOn y c.open_source hy
      (hX_smooth a) (hX_smooth d) (hX_smooth b), cov.curvatureOperator_apply,
      hcov_cov a d b, hcov_cov d a b, hX_bracket y hy a d, map_zero]
    have hΓ_symm : ∀ p q : F, Γ (c y) p q = Γ (c y) q p := fun p q ↦
      christoffelSecondKind_comm (Filter.eventually_of_mem
        (c.open_target.mem_nhds (c.map_source hy)) fun z hz ↦ (hG_props z hz).1) p q
    have hdΓ_symm (w p q : F) : fderiv ℝ Γ (c y) w p q = fderiv ℝ Γ (c y) w q p := by
      have hΓ_d := (hΓ_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).differentiableAt
        (by simp)
      have h1 : fderiv ℝ (fun z ↦ Γ z p q) (c y) w = fderiv ℝ Γ (c y) w p q := by
        rw [TauCeti.fderiv_clm_apply_const_apply (hΓ_d.clm_apply (differentiableAt_const p)),
          TauCeti.fderiv_clm_apply_const_apply hΓ_d]
      have h2 : fderiv ℝ (fun z ↦ Γ z q p) (c y) w = fderiv ℝ Γ (c y) w q p := by
        rw [TauCeti.fderiv_clm_apply_const_apply (hΓ_d.clm_apply (differentiableAt_const q)),
          TauCeti.fderiv_clm_apply_const_apply hΓ_d]
      have hev : (fun z ↦ Γ z p q) =ᶠ[𝓝 (c y)] fun z ↦ Γ z q p :=
        Filter.eventually_of_mem (c.open_target.mem_nhds (c.map_source hy)) fun z hz ↦
          christoffelSecondKind_comm (Filter.eventually_of_mem
            (c.open_target.mem_nhds hz) fun z' hz' ↦ (hG_props z' hz').1) p q
      rw [← h1, ← h2, hev.fderiv_eq]
    dsimp only [Γ] at hΓ_symm hdΓ_symm ⊢
    rw [coordCurvature_def, hdΓ_symm a d b, hdΓ_symm d a b, hΓ_symm d b, hΓ_symm a b,
      hΓ_symm a (christoffelSecondKind G (c y) b d),
      hΓ_symm d (christoffelSecondKind G (c y) b a)]
    simp only [hX_dcs y, sub_zero, map_sub, map_add]
    abel_nf
  have hmf (u : F) : mfderiv 𝓘(ℝ, F) I c.symm (c y) u = X u y :=
    ((hX_dcs y u).trans (hdcs_mf y hy u)).symm
  exact (congr_three (fun p q r ↦ cov.curvatureTensor y p q r)
    (hmf a) (hmf d) (hmf b)).trans (hmain.trans (hmf _).symm)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F] in
private theorem chartEquiv_mfderiv
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) :
    ∃ L : F ≃L[ℝ] TangentSpace I y,
      ∀ ξ : F, (L ξ : TangentSpace I y) = mfderiv 𝓘(ℝ, F) I c.symm (c y) ξ := by
  obtain ⟨L₁, hL₁⟩ := (isInvertible_mfderiv_chart hc_src hc_tgt hy).1
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (c y)).symm.trans L₁.symm, fun ξ ↦ ?_⟩
  have h1 : (mfderiv I 𝓘(ℝ, F) c y).comp (L₁.symm : _ →L[ℝ] _) = .id _ _ := by
    ext v; simp [← hL₁]
  have h2 : (L₁.symm : _ →L[ℝ] _).comp (mfderiv I 𝓘(ℝ, F) c y) = .id _ _ := by
    ext v; simp [← hL₁]
  let L_mf : TangentSpace 𝓘(ℝ, F) (c y) →L[ℝ] TangentSpace I y :=
    mfderiv 𝓘(ℝ, F) I c.symm (c y)
  have hinv : (L₁.symm : _ →L[ℝ] _) = L_mf := by
    rw [show L_mf = (mfderiv I 𝓘(ℝ, F) c y).inverse from
      (isInvertible_mfderiv_chart hc_src hc_tgt hy).2.2.symm]
    exact (ContinuousLinearMap.inverse_eq h1 h2).symm
  exact congrArg (fun M' : TangentSpace 𝓘(ℝ, F) (c y) →L[ℝ] TangentSpace I y ↦ M' ξ) hinv

/-- **Chart Curvature Vanishing Equivalence.** In a smooth chart `c : M ⇀ F` with coordinate metric
`G`, `cov.curvatureTensor y = 0` holds if and only if `coordCurvature G (c y) = 0`. -/
theorem curvatureTensor_eq_zero_iff_coordCurvature_eq_zero_of_chart
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = G z u v)
    {y : M} (hy : y ∈ c.source) :
    cov.curvatureTensor y = 0 ↔ coordCurvature G (c y) = 0 := by
  obtain ⟨L, hL⟩ := chartEquiv_mfderiv hc_src hc_tgt hy
  have hR (a d b : F) :
      cov.curvatureTensor y (L a) (L d) (L b) = L (coordCurvature G (c y) a d b) := by
    have h0 := curvatureTensor_eq_coordCurvature_of_chart g hcov hc_src hc_tgt hg_coord hy a d b
    exact (congr_three (fun p q r ↦ cov.curvatureTensor y p q r)
      (hL a) (hL d) (hL b)).trans (h0.trans (hL _).symm)
  constructor
  · intro h
    rw [coordCurvature_eq_zero_iff]
    intro a d b
    have hc0 := hR a d b
    rw [h] at hc0
    simp only [LinearMap.zero_apply] at hc0
    exact L.injective (hc0.symm.trans (map_zero L).symm)
  · intro h
    ext ξ₁ ξ₂ ξ₃
    obtain ⟨a, rfl⟩ := L.surjective ξ₁
    obtain ⟨d, rfl⟩ := L.surjective ξ₂
    obtain ⟨b, rfl⟩ := L.surjective ξ₃
    rw [hR a d b, h]
    simp

/-- **Chart Ricci Identity.** In any smooth chart `c : M ⇀ F` in which `g` reads as `G`,
evaluating `cov.ricciTensor y` on coordinate pushforward vectors equals `coordRicci G (c y)`. -/
theorem ricciTensor_eq_coordRicci_of_chart
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = G z u v)
    {y : M} (hy : y ∈ c.source) (u v : F) :
    cov.ricciTensor y
      (mfderiv 𝓘(ℝ, F) I c.symm (c y) u)
      (mfderiv 𝓘(ℝ, F) I c.symm (c y) v) = coordRicci G (c y) u v := by
  obtain ⟨L, hL⟩ := chartEquiv_mfderiv hc_src hc_tgt hy
  have hgoal : cov.ricciTensor y (L u) (L v) = coordRicci G (c y) u v := by
    let e := Module.finBasis ℝ F
    let bM := e.map L.toLinearEquiv
    rw [cov.ricciTensor_eq_sum y bM, coordRicci_def, LinearMap.trace_eq_matrix_trace ℝ e]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, coordCurvatureEndo_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hR :
        cov.curvatureTensor y (bM i) (L u) (L v) = L (coordCurvature G (c y) (e i) u v) := by
      have hbi : bM i = L (e i) := rfl
      rw [hbi]
      have h0 := curvatureTensor_eq_coordCurvature_of_chart g hcov hc_src hc_tgt hg_coord hy
        (e i) u v
      exact (congr_three (fun p q r ↦ cov.curvatureTensor y p q r)
        (hL (e i)) (hL u) (hL v)).trans (h0.trans (hL _).symm)
    rw [hR]
    simp [bM]
  exact (congrArg₂ (fun p q ↦ cov.ricciTensor y p q) (hL u).symm (hL v).symm).trans hgoal

/-- **Chart Ricci-Flatness Equivalence.** In a smooth chart `c : M ⇀ F` with coordinate metric
`G`, `cov.ricciTensor y = 0` holds if and only if `coordRicci G (c y) = 0`. -/
theorem ricciTensor_eq_zero_iff_coordRicci_eq_zero_of_chart
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg_coord : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = G z u v)
    {y : M} (hy : y ∈ c.source) :
    cov.ricciTensor y = 0 ↔ coordRicci G (c y) = 0 := by
  obtain ⟨L, hL⟩ := chartEquiv_mfderiv hc_src hc_tgt hy
  have hR (u v : F) : cov.ricciTensor y (L u) (L v) = coordRicci G (c y) u v :=
    (congrArg₂ (fun p q ↦ cov.ricciTensor y p q) (hL u).symm (hL v).symm).symm.trans
      (ricciTensor_eq_coordRicci_of_chart g hcov hc_src hc_tgt hg_coord hy u v)
  rw [coordRicci_eq_zero_iff]
  constructor
  · intro h u v
    rw [← hR u v, h]
    simp
  · intro h
    ext ξ₁ ξ₂
    obtain ⟨u, rfl⟩ := L.surjective ξ₁
    obtain ⟨v, rfl⟩ := L.surjective ξ₂
    rw [hR u v, h u v]
    simp

end ChartRicci

end PseudoRiemannian

end
