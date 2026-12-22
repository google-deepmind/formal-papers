module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Normed.Module.Complemented

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Surjective Implicit Function Theorem and Second-Order KKT Necessity

Banach-space surjective implicit function theorem (with automatic complemented-kernel
specializations for Hilbert spaces, finite-dimensional domains, and finite-dimensional targets),
$C^n$ equality-feasible curves tangent to the active kernel under LICQ, second-order
Karush–Kuhn–Tucker necessary optimality conditions for $C^2$ equality-constrained nonlinear
programs under LICQ, coordinate Hessian matrix corollaries on `EuclideanSpace`, and concrete
`EuclideanSpace ℝ (Fin 2)` unit-circle witnesses:

1. **Surjective Implicit Function Theorem**:
   `Optimization.exists_implicit_contDiffAt_of_surjective`,
   `Optimization.exists_implicit_contDiffAt_of_surjective_hilbert`,
   `Optimization.exists_implicit_contDiffAt_of_surjective_finiteDimensional`,
   `Optimization.exists_implicit_contDiffAt_of_surjective_finiteDimensional_target`, and
   `Optimization.NonlinearProgram.exists_eqFeasible_contDiffAt_curve_of_hasLICQ`.
2. **Second-Order KKT Necessity under LICQ**:
   `Optimization.NonlinearProgram.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ`,
   `Optimization.NonlinearProgram.exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ`,
   `Optimization.NonlinearProgram.existsUnique_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ`, and
   `Optimization.NonlinearProgram.exists_isKKTPoint_secondOrder_matrix_of_isLocalMinOn_hasLICQ`.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
   `Optimization.exists_unitCircle_isLocalMinOn_secondOrder_fin2` and
   `Optimization.exists_unitCircle_kkt_licq_not_secondOrder_fin2`.

## Main declarations

- `Optimization.exists_implicit_contDiffAt_of_surjective`,
  `Optimization.exists_implicit_contDiffAt_of_surjective_hilbert`,
  `Optimization.exists_implicit_contDiffAt_of_surjective_finiteDimensional`,
  `Optimization.exists_implicit_contDiffAt_of_surjective_finiteDimensional_target`.
- `Optimization.NonlinearProgram.exists_eqFeasible_contDiffAt_curve_of_hasLICQ`,
  `Optimization.NonlinearProgram.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ`,
  `Optimization.NonlinearProgram.exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ`,
  `Optimization.NonlinearProgram.existsUnique_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ`,
  `Optimization.NonlinearProgram.exists_isKKTPoint_secondOrder_matrix_of_isLocalMinOn_hasLICQ`.
- `Optimization.exists_unitCircle_isLocalMinOn_secondOrder_fin2`,
  `Optimization.exists_unitCircle_kkt_licq_not_secondOrder_fin2`.

## References

* Yu-Hong Dai, Liwei Zhang, *Stability for Constrained Minimax Optimization*, arXiv:2111.05680
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators ContDiff

namespace Optimization

/-! ### 1. Surjective Implicit Function Theorem and $C^n$ Tangent Curves -/

section SurjectiveIFT

/-- **Surjective Implicit Function Theorem in real Banach spaces**:
if `F : E × G → H` is $C^n$ ($n \neq 0$) at `(x₀, y₀)`, its partial Fréchet derivative
`D_y F(x₀, y₀)` is surjective, and `ker (D_y F(x₀, y₀))` is closed complemented in `G`, then
there exists a $C^n$ map `y : E → G` near `x₀` with `y x₀ = y₀`, `F (x, y x) = F (x₀, y₀)` near
`x₀`, `D F(x₀, y₀) (dx, D y(x₀) dx) = 0`, and `D y(x₀) dx = 0` whenever
`D F(x₀, y₀) (dx, 0) = 0`. -/
theorem exists_implicit_contDiffAt_of_surjective
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {F : E × G → H} {x₀ : E} {y₀ : G} {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (x₀, y₀))
    (hsurj : Function.Surjective (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G))
    (hker : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G).ker.ClosedComplemented) :
    ∃ y : E → G, ContDiffAt ℝ n y x₀ ∧ y x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x, y x) = F (x₀, y₀)) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, fderiv ℝ y x₀ dx) = 0) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, 0) = 0 → fderiv ℝ y x₀ dx = 0) := by
  classical
  let A : E × G →L[ℝ] H := fderiv ℝ F (x₀, y₀)
  let A₂ : G →L[ℝ] H := A ∘L .inr ℝ E G
  let P : G →L[ℝ] A₂.ker := Classical.choose hker
  have hP : ∀ k : A₂.ker, P k = k := Classical.choose_spec hker
  have : CompleteSpace A₂.ker := hker.isClosed.completeSpace_coe
  let DΦ : E × G →L[ℝ] E × H := (ContinuousLinearMap.fst ℝ E G).prod A
  have hDΦ_range : DΦ.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨u, w⟩
    obtain ⟨dy, hdy⟩ := hsurj (w - A (u, 0))
    refine ⟨(u, dy), Prod.ext rfl ?_⟩
    have hsplit : (u, dy) = (u, 0) + (0, dy) := by ext <;> simp
    change A (u, dy) = w
    rw [hsplit, map_add]
    have hdy' : A (0, dy) = w - A (u, 0) := hdy
    rw [hdy']
    abel
  have hP_range : (P ∘L ContinuousLinearMap.snd ℝ E G).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro k
    exact ⟨(0, k), by simp [hP k]⟩
  have hcompl : IsCompl DΦ.ker (P ∘L ContinuousLinearMap.snd ℝ E G).ker := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro ⟨dx, dy⟩ h1 h2
      rw [LinearMap.mem_ker] at h1 h2
      have hdx : dx = 0 := congr_arg Prod.fst h1
      have hAdy : A (dx, dy) = 0 := congr_arg Prod.snd h1
      have hdy_ker : dy ∈ A₂.ker := by
        rw [LinearMap.mem_ker]
        change A (0, dy) = 0
        rwa [← hdx]
      have h1' : (P dy : G) = dy := congr_arg Subtype.val (hP ⟨dy, hdy_ker⟩)
      have h2' : (P dy : G) = 0 := congr_arg Subtype.val h2
      exact Prod.ext hdx (h1'.symm.trans h2')
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      rintro ⟨dx, dy⟩
      have ha : (0, (P dy : G)) ∈ DΦ.ker := by
        rw [LinearMap.mem_ker]
        change (0, A (0, (P dy : G))) = 0
        exact Prod.ext rfl (LinearMap.mem_ker.1 (P dy).property)
      have hb : (dx, dy - (P dy : G)) ∈ (P ∘L ContinuousLinearMap.snd ℝ E G).ker := by
        rw [LinearMap.mem_ker]
        change P (dy - (P dy : G)) = 0
        rw [map_sub, hP (P dy), sub_self]
      have hadd : (0, (P dy : G)) + (dx, dy - (P dy : G)) = (dx, dy) := by ext <;> simp
      rw [← hadd]
      exact Submodule.add_mem_sup ha hb
  let φ : ImplicitFunctionData ℝ (E × G) (E × H) A₂.ker :=
    { leftFun := fun p ↦ (p.1, F p)
      leftDeriv := DΦ
      rightFun := fun p ↦ P (p.2 - y₀)
      rightDeriv := P ∘L ContinuousLinearMap.snd ℝ E G
      pt := (x₀, y₀)
      hasStrictFDerivAt_leftFun :=
        hasStrictFDerivAt_fst.prodMk (hF.hasStrictFDerivAt_fderiv hn)
      hasStrictFDerivAt_rightFun :=
        P.hasStrictFDerivAt.comp (x₀, y₀) (hasStrictFDerivAt_snd.sub_const y₀)
      range_leftDeriv := hDΦ_range
      range_rightDeriv := hP_range
      isCompl_ker := hcompl }
  let g : E → E × G := fun x ↦ φ.implicitFunction (x, F (x₀, y₀)) 0
  let y : E → G := fun x ↦ (g x).2
  have hslice_cd : ContDiffAt ℝ n (fun x : E ↦ ((x, F (x₀, y₀)), (0 : A₂.ker))) x₀ :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  have hφ_cd : ContDiffAt ℝ n φ.implicitFunction.uncurry (φ.prodFun φ.pt) :=
    φ.contDiffAt_implicitFunction (contDiffAt_fst.prodMk hF)
      ((P.contDiff.comp (contDiff_snd.sub contDiff_const)).contDiffAt) hn
  have hφ_eq : ((x₀, F (x₀, y₀)), (0 : A₂.ker)) = φ.prodFun φ.pt := by simp [φ]
  have hg_cd : ContDiffAt ℝ n g x₀ := by
    change ContDiffAt ℝ n (φ.implicitFunction.uncurry ∘ fun x ↦ ((x, F (x₀, y₀)), 0)) x₀
    exact (hφ_eq ▸ hφ_cd).comp x₀ hslice_cd
  have hy_cd : ContDiffAt ℝ n y x₀ := hg_cd.snd
  have hg0 : g x₀ = (x₀, y₀) := by
    have hpt : φ.leftFun φ.pt = (x₀, F (x₀, y₀)) := rfl
    have hpt2 : φ.rightFun φ.pt = 0 := by simp [φ]
    have himg := φ.implicitFunction_apply_image.self_of_nhds
    dsimp only [g]
    rwa [← hpt, ← hpt2]
  have hy0 : y x₀ = y₀ := congr_arg Prod.snd hg0
  have hslice_tend : Tendsto (fun x : E ↦ ((x, F (x₀, y₀)), (0 : A₂.ker)))
      (𝓝 x₀) (𝓝 (φ.prodFun φ.pt)) := by
    have hcont := hslice_cd.continuousAt.tendsto
    rwa [hφ_eq] at hcont
  have hleft_ev : ∀ᶠ x in 𝓝 x₀, (g x).1 = x ∧ F (g x) = F (x₀, y₀) := by
    filter_upwards [hslice_tend.eventually φ.leftFun_implicitFunction] with x hx
    exact ⟨congr_arg Prod.fst hx, congr_arg Prod.snd hx⟩
  have hF_ev : ∀ᶠ x in 𝓝 x₀, F (x, y x) = F (x₀, y₀) := by
    filter_upwards [hleft_ev] with x ⟨hx1, hxF⟩
    have hgx : g x = (x, y x) := Prod.ext hx1 rfl
    rwa [← hgx]
  have hright_ev : ∀ᶠ x in 𝓝 x₀, P (y x - y₀) = 0 := by
    filter_upwards [hslice_tend.eventually φ.rightFun_implicitFunction] with x hx
    exact hx
  have hy_diff : DifferentiableAt ℝ y x₀ := hy_cd.differentiableAt hn
  have hF_diff : DifferentiableAt ℝ F (x₀, y₀) := hF.differentiableAt hn
  have hcomp_deriv : ∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, fderiv ℝ y x₀ dx) = 0 := by
    have hcomp_fderiv : fderiv ℝ (fun x ↦ F (x, y x)) x₀ =
        A.comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ y x₀)) := by
      have hpair : HasFDerivAt (fun x ↦ (x, y x))
          ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ y x₀)) x₀ :=
        (hasFDerivAt_id x₀).prodMk hy_diff.hasFDerivAt
      have hF' : HasFDerivAt F A (x₀, y x₀) := by rw [hy0]; exact hF_diff.hasFDerivAt
      exact (hF'.comp x₀ hpair).fderiv
    have hF_eq : (fun x ↦ F (x, y x)) =ᶠ[𝓝 x₀] fun _ ↦ F (x₀, y₀) := hF_ev
    have hconst : fderiv ℝ (fun x ↦ F (x, y x)) x₀ = 0 := by
      rw [hF_eq.fderiv_eq, fderiv_const_apply]
    intro dx
    have h0 := congr_arg (fun L : E →L[ℝ] H ↦ L dx) (hcomp_fderiv.symm.trans hconst)
    simpa [A] using h0
  have hP_deriv : ∀ dx : E, P (fderiv ℝ y x₀ dx) = 0 := by
    have hcomp_P : fderiv ℝ (fun x ↦ P (y x - y₀)) x₀ = P.comp (fderiv ℝ y x₀) :=
      (P.hasFDerivAt.comp x₀ (hy_diff.hasFDerivAt.sub_const y₀)).fderiv
    have hright_eq : (fun x ↦ P (y x - y₀)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : A₂.ker) := hright_ev
    have hconstP : fderiv ℝ (fun x ↦ P (y x - y₀)) x₀ = 0 := by
      rw [hright_eq.fderiv_eq, fderiv_const_apply]
    intro dx
    have h0 := congr_arg (fun L : E →L[ℝ] A₂.ker ↦ L dx) (hcomp_P.symm.trans hconstP)
    simpa using h0
  refine ⟨y, hy_cd, hy0, hF_ev, hcomp_deriv, fun dx hdx0 ↦ ?_⟩
  have hdy_ker : fderiv ℝ y x₀ dx ∈ A₂.ker := by
    rw [LinearMap.mem_ker]
    have hsplit : (dx, fderiv ℝ y x₀ dx) = (dx, 0) + (0, fderiv ℝ y x₀ dx) := by ext <;> simp
    have hsum := hcomp_deriv dx
    change A (dx, fderiv ℝ y x₀ dx) = 0 at hsum
    rw [hsplit, map_add, show A (dx, 0) = 0 from hdx0, zero_add] at hsum
    exact hsum
  have h1 : (P (fderiv ℝ y x₀ dx) : G) = fderiv ℝ y x₀ dx :=
    congr_arg Subtype.val (hP ⟨fderiv ℝ y x₀ dx, hdy_ker⟩)
  have h2 : (P (fderiv ℝ y x₀ dx) : G) = 0 := congr_arg Subtype.val (hP_deriv dx)
  exact h1.symm.trans h2

/-- **Surjective Implicit Function Theorem with Hilbert-space domain `G`**:
orthogonal complementation automatically provides a closed complement for `ker (D_y F(x₀, y₀))`. -/
theorem exists_implicit_contDiffAt_of_surjective_hilbert
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {F : E × G → H} {x₀ : E} {y₀ : G} {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (x₀, y₀))
    (hsurj : Function.Surjective (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G)) :
    ∃ y : E → G, ContDiffAt ℝ n y x₀ ∧ y x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x, y x) = F (x₀, y₀)) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, fderiv ℝ y x₀ dx) = 0) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, 0) = 0 → fderiv ℝ y x₀ dx = 0) := by
  let K : Submodule ℝ G := (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G).ker
  have hK_closed : IsClosed (K : Set G) := (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G).isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hker : K.ClosedComplemented :=
    Submodule.ClosedComplemented.of_isCompl_isClosed K.isCompl_orthogonal hK_closed
      K.isClosed_orthogonal
  exact exists_implicit_contDiffAt_of_surjective hn hF hsurj hker

/-- **Surjective Implicit Function Theorem with finite-dimensional `G`**:
every subspace of `G` is automatically closed complemented. -/
theorem exists_implicit_contDiffAt_of_surjective_finiteDimensional
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {F : E × G → H} {x₀ : E} {y₀ : G} {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (x₀, y₀))
    (hsurj : Function.Surjective (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G)) :
    ∃ y : E → G, ContDiffAt ℝ n y x₀ ∧ y x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x, y x) = F (x₀, y₀)) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, fderiv ℝ y x₀ dx) = 0) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, 0) = 0 → fderiv ℝ y x₀ dx = 0) := by
  have hker : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G).ker.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient
      (Submodule.isClosed_of_finiteDimensional _)
  exact exists_implicit_contDiffAt_of_surjective hn hF hsurj hker

/-- **Surjective Implicit Function Theorem with finite-dimensional target `H`**:
the kernel of any continuous linear map into a finite-dimensional space `H` is closed
complemented in any Banach space `G`. -/
theorem exists_implicit_contDiffAt_of_surjective_finiteDimensional_target
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {F : E × G → H} {x₀ : E} {y₀ : G} {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (x₀, y₀))
    (hsurj : Function.Surjective (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G)) :
    ∃ y : E → G, ContDiffAt ℝ n y x₀ ∧ y x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, F (x, y x) = F (x₀, y₀)) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, fderiv ℝ y x₀ dx) = 0) ∧
      (∀ dx : E, fderiv ℝ F (x₀, y₀) (dx, 0) = 0 → fderiv ℝ y x₀ dx = 0) :=
  exists_implicit_contDiffAt_of_surjective hn hF hsurj
    (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ E G).ker_closedComplemented_of_finiteDimensional_range

end SurjectiveIFT

namespace NonlinearProgram

section FeasibleCurve

/-- **Smooth equality-feasible curve tangent to the active kernel under LICQ**:
in any real Banach space `E`, for an equality-constrained program `P` with finitely many $C^n$
($n \neq 0$) constraints, LICQ at a feasible point `x`, and `d ∈ P.activeKernel x`, there exists
a $C^n$ curve `γ : ℝ → E` at `0` with `γ 0 = x`, `HasDerivAt γ d 0`, and `P.IsFeasible (γ t)` near
`0`. -/
theorem exists_eqFeasible_contDiffAt_curve_of_hasLICQ
    {E ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite ιEq]
    (P : NonlinearProgram E ιEq Empty) {x d : E} {n : ℕ∞ω} (hn : n ≠ 0)
    (hx : P.IsFeasible x) (hEq : ∀ i, ContDiffAt ℝ n (P.eqCon i) x)
    (hlicq : P.HasLICQ x) (hd : d ∈ P.activeKernel x) :
    ∃ γ : ℝ → E, ContDiffAt ℝ n γ 0 ∧ γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), P.IsFeasible (γ t) := by
  classical
  cases nonempty_fintype ιEq
  let Φ : ℝ × E → (ιEq → ℝ) := fun p i ↦ P.eqCon i (x + p.1 • d + p.2)
  let aff : ℝ × E → E := fun p ↦ x + p.1 • d + p.2
  have haff_cd : ContDiffAt ℝ n aff (0, 0) :=
    ((contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add contDiffAt_snd)
  have haff0 : aff (0, 0) = x := by simp [aff]
  have hΦ_cd : ContDiffAt ℝ n Φ (0, 0) :=
    contDiffAt_pi.2 fun i ↦ (haff0 ▸ hEq i).comp (0, 0) haff_cd
  let Daff : ℝ × E →L[ℝ] E :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ E) d) +
      ContinuousLinearMap.snd ℝ ℝ E
  have hDaff : HasFDerivAt aff Daff (0, 0) := by
    simpa only [zero_add] using
      ((hasFDerivAt_const x (0, 0)).fun_add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E)))).smul_const d)).fun_add
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E))))
  let DF : ℝ × E →L[ℝ] (ιEq → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ (fderiv ℝ (P.eqCon i) x).comp Daff
  have hDF : HasFDerivAt Φ DF (0, 0) := hasFDerivAt_pi.2 fun i ↦ by
    have hEi : HasFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) (aff (0, 0)) := by
      rw [haff0]; exact ((hEq i).differentiableAt hn).hasFDerivAt
    exact hEi.comp (0, 0) hDaff
  have hDF_eq : fderiv ℝ Φ (0, 0) = DF := hDF.fderiv
  have hsurj_pi :
      Function.Surjective (ContinuousLinearMap.pi fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x) := by
    have hrange := (P.hasLICQ_iff_range_eq_top x).1 hlicq
    rw [LinearMap.range_eq_top] at hrange
    intro v
    let vSum : ιEq ⊕ {j : Empty // P.ineqCon j x = 0} → ℝ := Sum.elim v isEmptyElim
    obtain ⟨u, hu⟩ := hrange vSum
    refine ⟨u, funext fun i ↦ ?_⟩
    simpa [vSum] using congr_fun hu (Sum.inl i)
  have hDF_inr : DF ∘L .inr ℝ ℝ E = ContinuousLinearMap.pi fun i ↦ fderiv ℝ (P.eqCon i) x := by
    ext dx i
    simp [DF, Daff]
  have hsurj : Function.Surjective (fderiv ℝ Φ (0, 0) ∘L .inr ℝ ℝ E) := by
    rw [hDF_eq, hDF_inr]
    exact hsurj_pi
  obtain ⟨z, hz_cd, hz0, hΦ_ev, _, hz_zero⟩ :=
    exists_implicit_contDiffAt_of_surjective_finiteDimensional_target hn hΦ_cd hsurj
  have hD10 : fderiv ℝ Φ (0, 0) (1, 0) = 0 := by
    rw [hDF_eq]
    ext i
    have hdi : fderiv ℝ (P.eqCon i) x d = 0 := ((P.mem_activeKernel_iff).1 hd).1 i
    simpa [DF, Daff] using hdi
  have hdz0 : fderiv ℝ z 0 1 = 0 := hz_zero 1 hD10
  have hz_deriv : HasDerivAt z 0 0 := by
    rw [← hdz0]
    exact (hz_cd.differentiableAt hn).hasFDerivAt.hasDerivAt
  let γ : ℝ → E := fun t ↦ x + t • d + z t
  have hγ_cd : ContDiffAt ℝ n γ 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add hz_cd
  have hγ0 : γ 0 = x := by simp [γ, hz0]
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    simpa only [add_zero] using hline.fun_add hz_deriv
  refine ⟨γ, hγ_cd, hγ0, hγ_deriv, ?_⟩
  filter_upwards [hΦ_ev] with t ht
  refine ⟨fun i ↦ ?_, isEmptyElim⟩
  have hti : P.eqCon i (γ t) = P.eqCon i (x + (0 : ℝ) • d + (0 : E)) := congr_fun ht i
  rw [hti]
  simpa using hx.1 i

end FeasibleCurve

/-! ### 2. Second-Order KKT Necessity under LICQ -/

section SecondOrderNecessity

private lemma isLocalMin_second_deriv_nonneg {φ : ℝ → ℝ} {t₀ φ'' : ℝ}
    (hmin : IsLocalMin φ t₀) (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ t₀ = 0) (hd2 : HasDerivAt (deriv φ) φ'' t₀) : 0 ≤ φ'' := by
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (slope (deriv φ) t₀) (𝓝[>] t₀) (𝓝 φ'') :=
    (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  have hderiv_neg : ∀ᶠ t in 𝓝[>] t₀, deriv φ t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht_gt
    have hpos : 0 < t - t₀ := sub_pos.2 ht_gt
    rw [slope_def_field, hd0, sub_zero, div_lt_iff₀ hpos] at ht
    linarith [ht, mul_neg_of_neg_of_pos hneg hpos]
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₃, hr₃, hb₃⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hderiv_neg
  have hr₃_pos : 0 < r₃ - t₀ := sub_pos.2 hr₃
  let δ : ℝ := min (min r₁ r₂) (r₃ - t₀)
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) hr₃_pos
  let b : ℝ := t₀ + δ / 2
  have htb : t₀ < b := by dsimp only [b]; linarith
  have hb_in : ∀ t ∈ Icc t₀ b, t ∈ Metric.ball t₀ (min r₁ r₂) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    have hle : t - t₀ ≤ δ / 2 := by dsimp only [b] at ht; linarith [ht.2]
    have hδ_le : δ ≤ min r₁ r₂ := min_le_left _ _
    linarith
  have hcont : ContinuousOn φ (Icc t₀ b) := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t ht) (min_le_right _ _))).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo t₀ b, HasDerivAt φ (deriv φ t) t := fun t ht ↦
    (hb₂ (lt_of_lt_of_le (hb_in t (Ioo_subset_Icc_self ht)) (min_le_right _ _))).hasDerivAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) htb hcont hderiv_Ioo
  have hcr₃ : c < r₃ := by
    have hδ_le : δ ≤ r₃ - t₀ := min_le_right _ _
    have hcb : c < b := hc.2
    dsimp only [b] at hcb
    linarith
  have hc_neg : deriv φ c < 0 := hb₃ ⟨hc.1, hcr₃⟩
  have hmin_b : φ t₀ ≤ φ b := hb₁ (lt_of_lt_of_le (hb_in b ⟨htb.le, le_rfl⟩) (min_le_left _ _))
  have hslope_nn : 0 ≤ (φ b - φ t₀) / (b - t₀) :=
    div_nonneg (sub_nonneg.2 hmin_b) (sub_pos.2 htb).le
  linarith

/-- **Second-order KKT necessity for a given multiplier `μ` under LICQ**:
for an equality-constrained $C^2$ program `P` in a real Banach space `E`, if `x` is a local
minimizer on `P.feasibleSet`, LICQ holds at `x`, and `μ` is a KKT multiplier at `x`, then
`0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d` for every `d ∈ P.activeKernel x`. -/
theorem lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ
    {E ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ιEq]
    (P : NonlinearProgram E ιEq Empty) {x : E} {μ : ιEq → ℝ}
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ isEmptyElim) {d : E} (hd : d ∈ P.activeKernel x) :
    0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d := by
  have hx : P.IsFeasible x := ((P.isKKTPoint_iff x μ isEmptyElim).1 hkkt).1
  obtain ⟨γ, hγ_cd, hγ0, hγ_deriv, hγ_feas⟩ :=
    P.exists_eqFeasible_contDiffAt_curve_of_hasLICQ (by norm_num) hx hEq hlicq hd
  let L : E → ℝ := fun y ↦ P.lagrangian y μ isEmptyElim
  have hL_cd : ContDiffAt ℝ 2 L x := P.contDiffAt_lagrangian μ isEmptyElim hf hEq isEmptyElim
  have hL_cd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 L y := hL_cd.eventually (by norm_num)
  let φ : ℝ → ℝ := L ∘ γ
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := (hγ0 ▸ hL_cd).comp 0 hγ_cd
  have hφ_min : IsLocalMin φ 0 := by
    have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa [hγ0] using hγ_cd.continuousAt.tendsto
    have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[P.feasibleSet] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont, hγ_feas⟩
    filter_upwards [htend.eventually hmin, hγ_feas] with t ht ht_feas
    have heq_t : φ t = P.obj (γ t) := by
      change P.lagrangian (γ t) μ isEmptyElim = P.obj (γ t)
      rw [P.lagrangian_apply]
      have h1 : ∑ i, μ i * P.eqCon i (γ t) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [((P.isFeasible_iff _).1 ht_feas).1 i, mul_zero]
      simp [h1]
    have heq_0 : φ 0 = P.obj x := by
      change P.lagrangian (γ 0) μ isEmptyElim = P.obj x
      rw [hγ0, P.lagrangian_apply]
      have h1 : ∑ i, μ i * P.eqCon i x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [((P.isFeasible_iff x).1 hx).1 i, mul_zero]
      simp [h1]
    rw [heq_0, heq_t]
    exact ht
  have hL_d0 : fderiv ℝ L x = 0 := ((P.isKKTPoint_iff_fderiv_lagrangian μ isEmptyElim
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).differentiableAt (by norm_num))
    isEmptyElim).1 hkkt).2.2.2
  have hφ_d0 : deriv φ 0 = 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L x) (γ 0) := by
      rw [hγ0]; exact (hL_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hd_φ : HasDerivAt φ (fderiv ℝ L x d) 0 := hL'.comp_hasDerivAt 0 hγ_deriv
    rw [hd_φ.deriv, hL_d0, zero_apply]
  have hγ_cd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t := hγ_cd.eventually (by norm_num)
  have hcont_γ : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [hγ0] using hγ_cd.continuousAt.tendsto
  have hderiv_φ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv φ t = fderiv ℝ L (γ t) (deriv γ t) := by
    filter_upwards [hγ_cd_ev, hcont_γ.eventually hL_cd_ev] with t hγt hLt
    have hLt_d : HasFDerivAt L (fderiv ℝ L (γ t)) (γ t) :=
      (hLt.differentiableAt (by norm_num)).hasFDerivAt
    have hγt_d : HasDerivAt γ (deriv γ t) t :=
      (hγt.differentiableAt (by norm_num)).hasDerivAt
    exact (hLt_d.comp_hasDerivAt t hγt_d).deriv
  have hd_fderiv_L : HasDerivAt (fun t ↦ fderiv ℝ L (γ t))
      (P.lagrangianSecondDeriv x μ isEmptyElim d) 0 := by
    have hL2 : HasFDerivAt (fderiv ℝ L) (P.lagrangianSecondDeriv x μ isEmptyElim) (γ 0) := by
      rw [hγ0]
      exact ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact hL2.comp_hasDerivAt 0 hγ_deriv
  have hd_deriv_γ : DifferentiableAt ℝ (deriv γ) 0 := by
    have hγ_fd : DifferentiableAt ℝ (fderiv ℝ γ) 0 :=
      ((hγ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    exact hγ_fd.clm_apply (differentiableAt_const (1 : ℝ))
  have hd_pair : HasDerivAt (fun t ↦ fderiv ℝ L (γ t) (deriv γ t))
      (P.lagrangianSecondDeriv x μ isEmptyElim d (deriv γ 0) +
        fderiv ℝ L (γ 0) (deriv (deriv γ) 0)) 0 :=
    hd_fderiv_L.clm_apply hd_deriv_γ.hasDerivAt
  have hφ_d2 : HasDerivAt (deriv φ) (P.lagrangianSecondDeriv x μ isEmptyElim d d) 0 := by
    refine hd_pair.congr_of_eventuallyEq hderiv_φ_ev |>.congr_deriv ?_
    rw [hγ_deriv.deriv, hγ0, hL_d0, zero_apply, add_zero]
  have hφ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
    (hφ_cd.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  exact isLocalMin_second_deriv_nonneg hφ_min hφ_diff_ev hφ_d0 hφ_d2

/-- **Second-order KKT necessity under LICQ for $C^2$ equality-constrained programs**:
if `x` is a local minimizer of `P.obj` on `P.feasibleSet`, `P.obj` and all equality constraints
`P.eqCon i` are $C^2$ at `x`, and `P.HasLICQ x`, then there exists `μ : ιEq → ℝ` such that
`P.IsKKTPoint x μ isEmptyElim` and `0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d` for every
`d ∈ P.activeKernel x`. -/
theorem exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ
    {E ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ιEq]
    (P : NonlinearProgram E ιEq Empty) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hlicq : P.HasLICQ x) :
    ∃ μ : ιEq → ℝ, P.IsKKTPoint x μ isEmptyElim ∧
      ∀ d ∈ P.activeKernel x, 0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d := by
  obtain ⟨μ, _, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hx hmin
    (hf.differentiableAt (by norm_num)) (fun i ↦ (hEq i).of_le one_le_two) isEmptyElim hlicq
  have hkkt' : P.IsKKTPoint x μ isEmptyElim := by
    convert hkkt using 1
  exact ⟨μ, hkkt', fun d hd ↦
    P.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hmin hf hEq hlicq hkkt' hd⟩

/-- **Unique second-order KKT multiplier under LICQ for $C^2$ equality-constrained programs**:
combines multiplier uniqueness under LICQ with second-order necessity. -/
theorem existsUnique_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ
    {E ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ιEq]
    (P : NonlinearProgram E ιEq Empty) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hlicq : P.HasLICQ x) :
    ∃! μ : ιEq → ℝ, P.IsKKTPoint x μ isEmptyElim ∧
      ∀ d ∈ P.activeKernel x, 0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d := by
  obtain ⟨μ, hkkt, hsec⟩ :=
    P.exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ hx hmin hf hEq hlicq
  exact ⟨μ, ⟨hkkt, hsec⟩, fun μ' ⟨hkkt', _⟩ ↦
    (hkkt'.unique_multipliers_of_hasLICQ hlicq hkkt).1⟩

/-- **Matrix-form second-order KKT necessity under LICQ on `EuclideanSpace ℝ ι`**:
at a $C^2$ local minimizer satisfying LICQ, the unique KKT multiplier `μ` makes
`P.lagrangianHessianMatrix x μ isEmptyElim` positive semidefinite on `P.activeKernel x`. -/
theorem exists_isKKTPoint_secondOrder_matrix_of_isLocalMinOn_hasLICQ
    {ι ιEq : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιEq]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq Empty) {x : EuclideanSpace ℝ ι}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hlicq : P.HasLICQ x) :
    ∃ μ : ιEq → ℝ, P.IsKKTPoint x μ isEmptyElim ∧
      ∀ d : ι → ℝ, WithLp.toLp 2 d ∈ P.activeKernel x →
        0 ≤ d ⬝ᵥ (P.lagrangianHessianMatrix x μ isEmptyElim *ᵥ d) := by
  obtain ⟨μ, hkkt, hsec⟩ :=
    P.exists_isKKTPoint_secondOrder_of_isLocalMinOn_hasLICQ hx hmin hf hEq hlicq
  refine ⟨μ, hkkt, fun d hd ↦ ?_⟩
  simpa [P.lagrangianSecondDeriv_eq_dotProduct_mulVec] using hsec (WithLp.toLp 2 d) hd

end SecondOrderNecessity

end NonlinearProgram

/-! ### 3. Concrete Unit-Circle Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma hasFDerivAt_unitCircle (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2 + (y 1) ^ 2 - 1)
      ((2 * x 0) • proj2 0 + (2 * x 1) • proj2 1) x := by
  have h0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
    simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) ((2 * x 1) • proj2 1) x := by
    simpa [pow_one, mul_comm] using (proj2 1).hasFDerivAt.pow 2
  exact (h0.fun_add h1).sub_const 1

private noncomputable def unitCircleNLP : NonlinearProgram R2 (Fin 1) Empty :=
  ⟨fun y ↦ y 1, fun _ y ↦ (y 0) ^ 2 + (y 1) ^ 2 - 1, isEmptyElim⟩

private lemma fderiv_unitCircle_obj (x : R2) : fderiv ℝ unitCircleNLP.obj x = proj2 1 :=
  (proj2 1).hasFDerivAt.fderiv

private lemma fderiv_unitCircle_eq (x : R2) :
    fderiv ℝ (unitCircleNLP.eqCon 0) x = (2 * x 0) • proj2 0 + (2 * x 1) • proj2 1 :=
  (hasFDerivAt_unitCircle x).fderiv

private lemma unitCircleNLP_contDiff :
    ContDiff ℝ 2 unitCircleNLP.obj ∧ ∀ i, ContDiff ℝ 2 (unitCircleNLP.eqCon i) :=
  ⟨(proj2 1).contDiff, fun _ ↦
    (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).sub contDiff_const⟩

private lemma unitCircleNLP_hasLICQ_vertical {s : ℝ} (hs : s ≠ 0) :
    unitCircleNLP.HasLICQ (WithLp.toLp 2 ![0, s]) := by
  let x : R2 := WithLp.toLp 2 ![0, s]
  rw [unitCircleNLP.hasLICQ_iff_forall_sum_eq_zero x]
  intro μ _ _ hsum
  have h0 : x 0 = 0 := rfl
  have h1 : x 1 = s := rfl
  have hderiv : fderiv ℝ (unitCircleNLP.eqCon 0) x = (2 * s) • proj2 1 := by
    rw [fderiv_unitCircle_eq, h0, h1]
    simp
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, hderiv] at hsum
  have heval : μ 0 * (2 * s) = 0 := by
    simpa [proj2_apply] using
      congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hsum
  have hμ0 : μ 0 = 0 := (mul_eq_zero.1 heval).resolve_right (mul_ne_zero two_ne_zero hs)
  exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext isEmptyElim⟩

private lemma unitCircleNLP_secondDeriv {x : R2} (μ : Fin 1 → ℝ) :
    unitCircleNLP.lagrangianSecondDeriv x μ isEmptyElim =
      -((2 * μ 0) • (proj2 0).smulRight (proj2 0) +
        (2 * μ 0) • (proj2 1).smulRight (proj2 1)) := by
  have hL_d : (fun y : R2 ↦ fderiv ℝ (fun z ↦ unitCircleNLP.lagrangian z μ isEmptyElim) y) =
      fun y : R2 ↦ proj2 1 - (2 * μ 0 * y 0) • proj2 0 - (2 * μ 0 * y 1) • proj2 1 := by
    ext y v
    rw [unitCircleNLP.fderiv_lagrangian μ isEmptyElim
      (unitCircleNLP_contDiff.1.differentiable (by norm_num) y)
      (fun i ↦ (unitCircleNLP_contDiff.2 i).differentiable (by norm_num) y) isEmptyElim]
    rw [fderiv_unitCircle_obj, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fderiv_unitCircle_eq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, proj2_apply]
    ring
  rw [unitCircleNLP.lagrangianSecondDeriv_def, hL_d]
  have hd0 : HasFDerivAt (fun y : R2 ↦ (2 * μ 0 * y 0) • proj2 0)
      ((2 * μ 0) • (proj2 0).smulRight (proj2 0)) x := by
    have hlin : HasFDerivAt (fun y : R2 ↦ 2 * μ 0 * y 0) ((2 * μ 0) • proj2 0) x :=
      (proj2 0).hasFDerivAt.const_mul (2 * μ 0)
    convert hlin.smul_const (proj2 0) using 1
    ext v w
    simp
    ring
  have hd1 : HasFDerivAt (fun y : R2 ↦ (2 * μ 0 * y 1) • proj2 1)
      ((2 * μ 0) • (proj2 1).smulRight (proj2 1)) x := by
    have hlin : HasFDerivAt (fun y : R2 ↦ 2 * μ 0 * y 1) ((2 * μ 0) • proj2 1) x :=
      (proj2 1).hasFDerivAt.const_mul (2 * μ 0)
    convert hlin.smul_const (proj2 1) using 1
    ext v w
    simp
    ring
  have htot := ((hasFDerivAt_const (proj2 1) x).fun_sub hd0).fun_sub hd1
  convert htot.fderiv using 1
  ext v w
  simp [sub_eq_add_neg]
  ring

/-- **Positive unit-circle witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ x_1 \mid x_0^2 + x_1^2 - 1 = 0 \}$ at $x = (0, -1)$ with multiplier $\mu_0 = -1/2$,
LICQ, KKT stationarity, local (in fact global) optimality, and second-order KKT necessity hold,
with strict curvature `0 < lagrangianSecondDeriv` on nonzero active-kernel directions. -/
theorem exists_unitCircle_isLocalMinOn_secondOrder_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      (x : EuclideanSpace ℝ (Fin 2)) (μ : Fin 1 → ℝ),
      ContDiff ℝ 2 P.obj ∧ (∀ i, ContDiff ℝ 2 (P.eqCon i)) ∧
      P.IsFeasible x ∧ P.HasLICQ x ∧ IsLocalMinOn P.obj P.feasibleSet x ∧
      P.IsKKTPoint x μ isEmptyElim ∧
      (∀ d ∈ P.activeKernel x, 0 ≤ P.lagrangianSecondDeriv x μ isEmptyElim d d) ∧
      (∀ d ∈ P.activeKernel x, d ≠ 0 → 0 < P.lagrangianSecondDeriv x μ isEmptyElim d d) := by
  let x : R2 := WithLp.toLp 2 ![0, -1]
  let μ : Fin 1 → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = -1 := rfl
  have hfeas : unitCircleNLP.IsFeasible x :=
    ⟨fun _ ↦ by change (x 0) ^ 2 + (x 1) ^ 2 - 1 = 0; rw [hx0, hx1]; norm_num, isEmptyElim⟩
  have hlicq : unitCircleNLP.HasLICQ x := by
    have hlicq' := unitCircleNLP_hasLICQ_vertical (s := -1) (by norm_num)
    simpa [x] using hlicq'
  have hmin : IsLocalMinOn unitCircleNLP.obj unitCircleNLP.feasibleSet x := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun y hy ↦ ?_
    have hy_eq : (y 0) ^ 2 + (y 1) ^ 2 - 1 = 0 := ((unitCircleNLP.isFeasible_iff y).1 hy).1 0
    have hsq : (y 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0)]
    have hle : -1 ≤ y 1 := by nlinarith
    change x 1 ≤ y 1
    rwa [hx1]
  have hkkt : unitCircleNLP.IsKKTPoint x μ isEmptyElim := by
    refine ⟨hfeas, isEmptyElim, isEmptyElim, ?_⟩
    rw [fderiv_unitCircle_obj, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fderiv_unitCircle_eq, hx0, hx1, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    ext v
    simp [μ]
  have hL2 : ∀ d : R2, unitCircleNLP.lagrangianSecondDeriv x μ isEmptyElim d d =
      (d 0) ^ 2 + (d 1) ^ 2 := fun d ↦ by
    rw [unitCircleNLP_secondDeriv μ]
    simp [μ]
    ring
  refine ⟨unitCircleNLP, x, μ, unitCircleNLP_contDiff.1, unitCircleNLP_contDiff.2, hfeas, hlicq,
    hmin, hkkt, fun d _ ↦ ?_, fun d _ hne ↦ ?_⟩
  · rw [hL2 d]; positivity
  · rw [hL2 d]
    by_contra hle
    push Not at hle
    have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have hd1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    exact hne (by ext i; fin_cases i <;> [exact hd0; exact hd1])

/-- **Negative unit-circle witness on `EuclideanSpace ℝ (Fin 2)`**:
for $\min \{ x_1 \mid x_0^2 + x_1^2 - 1 = 0 \}$ at $x = (0, 1)$ with multiplier $\mu_0 = 1/2$,
LICQ and KKT hold, yet $d = (1, 0)$ lies in `P.activeKernel x` with negative Lagrangian second
derivative $-1 < 0$; consequently $x$ is not a local minimizer on `P.feasibleSet`. -/
theorem exists_unitCircle_kkt_licq_not_secondOrder_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      (x : EuclideanSpace ℝ (Fin 2)) (μ : Fin 1 → ℝ) (d : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 P.obj ∧ (∀ i, ContDiff ℝ 2 (P.eqCon i)) ∧
      P.IsFeasible x ∧ P.HasLICQ x ∧ P.IsKKTPoint x μ isEmptyElim ∧
      d ∈ P.activeKernel x ∧ P.lagrangianSecondDeriv x μ isEmptyElim d d < 0 ∧
      ¬ IsLocalMinOn P.obj P.feasibleSet x := by
  let x : R2 := WithLp.toLp 2 ![0, 1]
  let μ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let d : R2 := WithLp.toLp 2 ![1, 0]
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 := rfl
  have hd0 : d 0 = 1 := rfl
  have hd1 : d 1 = 0 := rfl
  have hfeas : unitCircleNLP.IsFeasible x :=
    ⟨fun _ ↦ by change (x 0) ^ 2 + (x 1) ^ 2 - 1 = 0; rw [hx0, hx1]; norm_num, isEmptyElim⟩
  have hlicq : unitCircleNLP.HasLICQ x := by
    have hlicq' := unitCircleNLP_hasLICQ_vertical (s := 1) (by norm_num)
    simpa [x] using hlicq'
  have hkkt : unitCircleNLP.IsKKTPoint x μ isEmptyElim := by
    refine ⟨hfeas, isEmptyElim, isEmptyElim, ?_⟩
    rw [fderiv_unitCircle_obj, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fderiv_unitCircle_eq, hx0, hx1, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    ext v
    simp [μ]
  have hd_ker : d ∈ unitCircleNLP.activeKernel x := by
    rw [unitCircleNLP.mem_activeKernel_iff]
    refine ⟨fun i ↦ ?_, isEmptyElim⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [fderiv_unitCircle_eq, hx0, hx1]
    simp [hd1]
  have hneg : unitCircleNLP.lagrangianSecondDeriv x μ isEmptyElim d d < 0 := by
    rw [unitCircleNLP_secondDeriv μ]
    simp [μ, hd0, hd1]
  have hnot_min : ¬ IsLocalMinOn unitCircleNLP.obj unitCircleNLP.feasibleSet x := fun hmin ↦ by
    have hnn := unitCircleNLP.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hmin
      unitCircleNLP_contDiff.1.contDiffAt (fun i ↦ (unitCircleNLP_contDiff.2 i).contDiffAt)
      hlicq hkkt hd_ker
    linarith
  exact ⟨unitCircleNLP, x, μ, d, unitCircleNLP_contDiff.1, unitCircleNLP_contDiff.2,
    hfeas, hlicq, hkkt, hd_ker, hneg, hnot_min⟩

end Witnesses

end Optimization
