module

public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Parametric Lyapunov–Schmidt Reduction and Reduced Jet Formulas

For $C^n$ ($n \ne 0$) $F : \Lambda \times E \to Y$ on open $\Omega \ni (\mu_0, x_0)$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with $L_0 = D_x F(\mu_0, x_0)$, a splitting
$E = \ker L_0 \oplus E_1$, $Y = Y_0 \oplus \mathrm{ran}\, L_0$ reduces $F(\mu, x) = 0$ locally to
$w = \psi(\mu, u)$ and $\Phi(\mu, u) = 0$.

## Main declarations
- `Bifurcation.LyapunovSchmidtSplitting`: `projKer`, `projDomCompl`, `projCoker`, `projRange`,
  `domEquiv`, `codomEquiv`, `ofClosedIsCompl`, `exists_of_isFredholm`, `nonempty_of_isFredholm`,
  `ofRankOne`.
- `complementMap`, `reducedMap`, `exists_isOpen_contDiffOn_complementMap_reducedMap`,
  `exists_zeroSetHomeomorph_complementMap_reducedMap`, `eventually_eq_zero_iff_reducedMap`,
  `mem_closure_nontrivial_iff_reducedMap`, `isBifurcationPoint_iff_reducedMap`.
- `fderiv_complementMap_zero`, `fderiv_reducedMap_zero`, `fderiv_fderiv_complementMap_inl_inl`,
  `fderiv_fderiv_reducedMap_inl_inl`, `fderiv_fderiv_reducedMap_inl_inr`,
  `fderiv_fderiv_reducedMap_inr_inr`, `fderiv_fderiv_complementMap_inr_inr`,
  `coupledQuadraticMap`, `coupledQuadraticSplitting`, `trivialKernelSplitting`.

## References

* Shaoyun Bai, Mohan Swaminathan, *Bifurcations of embedded curves and towards an extension of
  Taubes' Gromov invariant to Calabi-Yau 3-folds*, arXiv:2106.01206 (2021) (source licensed
  under CC BY 4.0).
-/

public section
open Filter Set Topology
open scoped ContDiff

namespace Bifurcation
/-! ### 1. Topological Lyapunov–Schmidt Splitting -/

/-- Topological Lyapunov–Schmidt splitting of $L_0 : E \to Y$: topological complements $E_1$ of
$\ker L_0$ and $Y_0$ of $\mathrm{ran}\, L_0$ with $E_1 \simeq \mathrm{ran}\, L_0$ via $L_0$. -/
structure LyapunovSchmidtSplitting {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (L₀ : E →L[𝕜] Y) where
  /-- Chosen topological complement $E_1$ of $\ker L_0$ in $E$. -/
  domCompl : Submodule 𝕜 E
  /-- Chosen topological complement $Y_0$ of $\mathrm{ran}\, L_0$ in $Y$. -/
  codomCompl : Submodule 𝕜 Y
  /-- Topological-complement witness for $\ker L_0$ and `domCompl`. -/
  isTopCompl_dom : Submodule.IsTopCompl L₀.ker domCompl
  /-- Topological-complement witness for `codomCompl` and $\mathrm{ran}\, L_0$. -/
  isTopCompl_codom : Submodule.IsTopCompl codomCompl L₀.range
  /-- Continuous linear isomorphism `domCompl ≃L[𝕜] L₀.range` induced by $L_0$. -/
  equivRange : domCompl ≃L[𝕜] L₀.range
  /-- Pointwise agreement `(equivRange w : Y) = L₀ w` on `domCompl`. -/
  coe_equivRange : ∀ w : domCompl, (equivRange w : Y) = L₀ w
namespace LyapunovSchmidtSplitting
section Basic
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {L₀ : E →L[𝕜] Y}
/-- Continuous linear projection from $E$ onto $\ker L_0$ along `S.domCompl`. -/
@[expose] noncomputable def projKer (S : LyapunovSchmidtSplitting L₀) : E →L[𝕜] L₀.ker :=
  L₀.ker.projectionOntoL S.domCompl S.isTopCompl_dom

/-- Definitional unfolding of `LyapunovSchmidtSplitting.projKer`. -/
theorem projKer_def (S : LyapunovSchmidtSplitting L₀) :
    S.projKer = L₀.ker.projectionOntoL S.domCompl S.isTopCompl_dom := rfl

/-- Continuous linear projection from $E$ onto `S.domCompl` along $\ker L_0$. -/
@[expose] noncomputable def projDomCompl (S : LyapunovSchmidtSplitting L₀) : E →L[𝕜] S.domCompl :=
  S.domCompl.projectionOntoL L₀.ker S.isTopCompl_dom.symm

/-- Definitional unfolding of `LyapunovSchmidtSplitting.projDomCompl`. -/
theorem projDomCompl_def (S : LyapunovSchmidtSplitting L₀) :
    S.projDomCompl = S.domCompl.projectionOntoL L₀.ker S.isTopCompl_dom.symm := rfl

/-- Continuous linear projection from $Y$ onto `S.codomCompl` along $\mathrm{ran}\, L_0$. -/
@[expose] noncomputable def projCoker (S : LyapunovSchmidtSplitting L₀) : Y →L[𝕜] S.codomCompl :=
  S.codomCompl.projectionOntoL L₀.range S.isTopCompl_codom

/-- Definitional unfolding of `LyapunovSchmidtSplitting.projCoker`. -/
theorem projCoker_def (S : LyapunovSchmidtSplitting L₀) :
    S.projCoker = S.codomCompl.projectionOntoL L₀.range S.isTopCompl_codom := rfl

/-- Continuous linear projection from $Y$ onto $\mathrm{ran}\, L_0$ along `S.codomCompl`. -/
@[expose] noncomputable def projRange (S : LyapunovSchmidtSplitting L₀) : Y →L[𝕜] L₀.range :=
  L₀.range.projectionOntoL S.codomCompl S.isTopCompl_codom.symm

/-- Definitional unfolding of `LyapunovSchmidtSplitting.projRange`. -/
theorem projRange_def (S : LyapunovSchmidtSplitting L₀) :
    S.projRange = L₀.range.projectionOntoL S.codomCompl S.isTopCompl_codom.symm := rfl

/-- Continuous linear equivalence $\ker L_0 \times E_1 \simeq E$ sending $(u, w) \mapsto u + w$. -/
@[expose] noncomputable def domEquiv (S : LyapunovSchmidtSplitting L₀) :
    (L₀.ker × S.domCompl) ≃L[𝕜] E := L₀.ker.prodEquivOfIsTopCompl S.domCompl S.isTopCompl_dom

/-- Definitional unfolding of `LyapunovSchmidtSplitting.domEquiv`. -/
theorem domEquiv_def (S : LyapunovSchmidtSplitting L₀) :
    S.domEquiv = Submodule.prodEquivOfIsTopCompl L₀.ker S.domCompl S.isTopCompl_dom := rfl

/-- Continuous linear equivalence $Y_0 \times \mathrm{ran}\, L_0 \simeq Y$ via addition. -/
@[expose] noncomputable def codomEquiv (S : LyapunovSchmidtSplitting L₀) :
    (S.codomCompl × L₀.range) ≃L[𝕜] Y :=
  S.codomCompl.prodEquivOfIsTopCompl L₀.range S.isTopCompl_codom

/-- Definitional unfolding of `LyapunovSchmidtSplitting.codomEquiv`. -/
theorem codomEquiv_def (S : LyapunovSchmidtSplitting L₀) :
    S.codomEquiv = Submodule.prodEquivOfIsTopCompl S.codomCompl L₀.range S.isTopCompl_codom := rfl

/-- Pointwise evaluation of `S.domEquiv`: $(u, w) \mapsto u + w$. -/
@[simp, grind =] theorem domEquiv_apply (S : LyapunovSchmidtSplitting L₀)
    (p : L₀.ker × S.domCompl) : S.domEquiv p = (p.1 : E) + (p.2 : E) := rfl

/-- Inverse evaluation of `S.domEquiv`: $x \mapsto (P_{\ker} x, P_{E_1} x)$. -/
@[simp, grind =] theorem domEquiv_symm_apply (S : LyapunovSchmidtSplitting L₀) (x : E) :
    S.domEquiv.symm x = (S.projKer x, S.projDomCompl x) :=
  Submodule.prodEquivOfIsTopCompl_symm_apply S.isTopCompl_dom x

/-- Pointwise evaluation of `S.codomEquiv`: $(z, y) \mapsto z + y$. -/
@[simp, grind =] theorem codomEquiv_apply (S : LyapunovSchmidtSplitting L₀)
    (p : S.codomCompl × L₀.range) : S.codomEquiv p = (p.1 : Y) + (p.2 : Y) := rfl

/-- Inverse evaluation of `S.codomEquiv`: $y \mapsto (P_{Y_0} y, P_{\mathrm{ran}} y)$. -/
@[simp, grind =] theorem codomEquiv_symm_apply (S : LyapunovSchmidtSplitting L₀) (y : Y) :
    S.codomEquiv.symm y = (S.projCoker y, S.projRange y) :=
  Submodule.prodEquivOfIsTopCompl_symm_apply S.isTopCompl_codom y

/-- `S.projKer` fixes elements of $\ker L_0$. -/
@[simp, grind =] theorem projKer_apply_ker (S : LyapunovSchmidtSplitting L₀) (u : L₀.ker) :
    S.projKer u = u := Submodule.projectionOntoL_apply_left S.isTopCompl_dom u

/-- `S.projKer` annihilates `S.domCompl`. -/
@[simp, grind =] theorem projKer_apply_domCompl (S : LyapunovSchmidtSplitting L₀)
    (w : S.domCompl) : S.projKer w = 0 := Submodule.projectionOntoL_apply_right S.isTopCompl_dom w

/-- `S.projDomCompl` fixes elements of `S.domCompl`. -/
@[simp, grind =] theorem projDomCompl_apply_domCompl (S : LyapunovSchmidtSplitting L₀)
    (w : S.domCompl) : S.projDomCompl w = w :=
  Submodule.projectionOntoL_apply_left S.isTopCompl_dom.symm w

/-- `S.projDomCompl` annihilates $\ker L_0$. -/
@[simp, grind =] theorem projDomCompl_apply_ker (S : LyapunovSchmidtSplitting L₀) (u : L₀.ker) :
    S.projDomCompl u = 0 := Submodule.projectionOntoL_apply_right S.isTopCompl_dom.symm u

/-- `S.projCoker` fixes elements of `S.codomCompl`. -/
@[simp, grind =] theorem projCoker_apply_codomCompl (S : LyapunovSchmidtSplitting L₀)
    (z : S.codomCompl) : S.projCoker z = z :=
  Submodule.projectionOntoL_apply_left S.isTopCompl_codom z

/-- `S.projCoker y = 0` iff $y \in \mathrm{ran}\, L_0$. -/
@[simp, grind =] theorem projCoker_apply_eq_zero_iff (S : LyapunovSchmidtSplitting L₀) {y : Y} :
    S.projCoker y = 0 ↔ y ∈ L₀.range :=
  Submodule.projectionOntoL_apply_eq_zero_iff S.isTopCompl_codom

/-- `S.projRange y = 0` iff `y ∈ S.codomCompl`. -/
@[simp, grind =] theorem projRange_apply_eq_zero_iff (S : LyapunovSchmidtSplitting L₀) {y : Y} :
    S.projRange y = 0 ↔ y ∈ S.codomCompl :=
  Submodule.projectionOntoL_apply_eq_zero_iff S.isTopCompl_codom.symm

/-- `S.projCoker` annihilates every vector $L_0 x$ in the range of $L_0$. -/
@[simp, grind =] theorem projCoker_comp_apply (S : LyapunovSchmidtSplitting L₀) (x : E) :
    S.projCoker (L₀ x) = 0 := S.projCoker_apply_eq_zero_iff.mpr ⟨x, rfl⟩

/-- Operator composition `S.projCoker.comp L₀` vanishes identically. -/
@[simp, grind =] theorem projCoker_comp (S : LyapunovSchmidtSplitting L₀) :
    S.projCoker.comp L₀ = 0 := ContinuousLinearMap.ext S.projCoker_comp_apply

/-- On `S.domCompl`, `S.projRange (L₀ w)` equals `S.equivRange w`. -/
@[simp, grind =] theorem projRange_apply_domCompl (S : LyapunovSchmidtSplitting L₀)
    (w : S.domCompl) : S.projRange (L₀ w) = S.equivRange w := Subtype.ext <|
  (congrArg Subtype.val (Submodule.projectionOntoL_apply_left
    S.isTopCompl_codom.symm ⟨L₀ w, w, rfl⟩)).trans
    (S.coe_equivRange w).symm

/-- Direct-sum decomposition `S.projKer x + S.projDomCompl x = x` in $E$. -/
@[simp, grind =] theorem projKer_add_projDomCompl (S : LyapunovSchmidtSplitting L₀) (x : E) :
    (S.projKer x : E) + (S.projDomCompl x : E) = x :=
  Submodule.projectionL_add_projectionL_eq_self S.isTopCompl_dom x

/-- Direct-sum decomposition `S.projCoker y + S.projRange y = y` in $Y$. -/
@[simp, grind =] theorem projCoker_add_projRange (S : LyapunovSchmidtSplitting L₀) (y : Y) :
    (S.projCoker y : Y) + (S.projRange y : Y) = y :=
  Submodule.projectionL_add_projectionL_eq_self S.isTopCompl_codom y

/-- For any Lyapunov–Schmidt splitting of $L_0$, `y = 0 ↔ S.projCoker y = 0 ∧ S.projRange y = 0`. -/
theorem eq_zero_iff (S : LyapunovSchmidtSplitting L₀) {y : Y} :
    y = 0 ↔ S.projCoker y = 0 ∧ S.projRange y = 0 :=
  ⟨fun hy ↦ hy ▸ ⟨map_zero _, map_zero _⟩,
    fun ⟨hc, hr⟩ ↦ by rw [← S.projCoker_add_projRange y, hc, hr]; simp⟩
end Basic
section CompleteDom
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {L₀ : E →L[𝕜] Y}
/-- When $E$ is a Banach space, the closed subspace `S.domCompl` is complete. -/
instance instCompleteSpaceDomCompl (S : LyapunovSchmidtSplitting L₀) : CompleteSpace S.domCompl :=
  S.isTopCompl_dom.isClosed'.completeSpace_coe
end CompleteDom
section CompleteCodom
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {L₀ : E →L[𝕜] Y}
/-- When $Y$ is a Banach space, the closed subspace `S.codomCompl` is complete. -/
instance instCompleteSpaceCodomCompl (S : LyapunovSchmidtSplitting L₀) :
    CompleteSpace S.codomCompl := S.isTopCompl_codom.isClosed.completeSpace_coe
end CompleteCodom
section ClosedCompl
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  (L₀ : E →L[𝕜] Y) (X₁ : Submodule 𝕜 E) (Y₀ : Submodule 𝕜 Y) (hX₁ : IsClosed (X₁ : Set E))
  (hY₀ : IsClosed (Y₀ : Set Y)) (hrange : IsClosed (L₀.range : Set Y)) (hdom : IsCompl L₀.ker X₁)
  (hcodom : IsCompl Y₀ L₀.range)
/-- Splitting of $L_0 : E \to Y$ on Banach spaces from closed complements $X_1, Y_0$. -/
noncomputable def ofClosedIsCompl : LyapunovSchmidtSplitting L₀ :=
  have htop_dom : Submodule.IsTopCompl L₀.ker X₁ :=
    Submodule.IsCompl.isTopCompl_of_isClosed hdom (ContinuousLinearMap.isClosed_ker L₀) hX₁
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  have : CompleteSpace L₀.range := hrange.completeSpace_coe
  ⟨X₁, Y₀, htop_dom, Submodule.IsCompl.isTopCompl_of_isClosed hcodom hY₀ hrange,
    ContinuousLinearEquiv.ofBijective ((L₀.domRestrict X₁).codRestrict L₀.range (fun w ↦ ⟨w, rfl⟩))
      (by ext w; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
          exact ⟨fun hw ↦ Submodule.coe_eq_zero.mp (Submodule.disjoint_def.mp hdom.disjoint
            (w : E) (congrArg Subtype.val hw) w.property), fun hw ↦ by simp [hw]⟩)
      (by rw [LinearMap.range_eq_top]; rintro ⟨_, ⟨x, rfl⟩⟩
          exact ⟨X₁.projectionOntoL L₀.ker htop_dom.symm x,
            Subtype.ext (ContinuousLinearMap.apply_projectionL_ker L₀ htop_dom.symm x)⟩),
    fun _ ↦ rfl⟩

/-- The domain complement of `ofClosedIsCompl` is $X_1$. -/
@[simp, grind =] theorem domCompl_ofClosedIsCompl :
    (ofClosedIsCompl L₀ X₁ Y₀ hX₁ hY₀ hrange hdom hcodom).domCompl = X₁ := by simp [ofClosedIsCompl]

/-- The codomain complement of `ofClosedIsCompl` is $Y_0$. -/
@[simp, grind =] theorem codomCompl_ofClosedIsCompl :
    (ofClosedIsCompl L₀ X₁ Y₀ hX₁ hY₀ hrange hdom hcodom).codomCompl = Y₀ := by
  simp [ofClosedIsCompl]
end ClosedCompl
section Fredholm
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
/-- Every Fredholm operator over a complete nontrivially normed field admits a splitting with
finite-dimensional kernel and cokernel complement and `L₀.index = finrank ker - finrank Y₀`. -/
theorem exists_of_isFredholm {L₀ : E →L[𝕜] Y} (hF : L₀.IsFredholm) :
    ∃ S : LyapunovSchmidtSplitting L₀, FiniteDimensional 𝕜 L₀.ker ∧
      FiniteDimensional 𝕜 S.codomCompl ∧
      Module.finrank 𝕜 S.codomCompl = Module.finrank 𝕜 (Y ⧸ L₀.range) ∧
      L₀.index = (Module.finrank 𝕜 L₀.ker : ℤ) - Module.finrank 𝕜 S.codomCompl := by
  obtain ⟨codom₀, h_codom⟩ := hF.closedComplemented_range.exists_isTopCompl
  obtain ⟨dom₁, h_dom⟩ := hF.closedComplemented_ker.exists_isTopCompl
  let pkg := hF.fredholmPackage h_dom h_codom
  let S : LyapunovSchmidtSplitting L₀ := ⟨dom₁, codom₀, h_dom, h_codom.symm, pkg.equiv, fun w ↦
    (congrArg (fun u ↦ (pkg.equiv u : Y)) (Submodule.projectionOntoL_apply_left h_dom.symm w).symm
      ).trans (congrArg (fun T : E →L[𝕜] Y ↦ T w) pkg.eq_equiv).symm⟩
  have := hF.finite_coker
  let e := L₀.range.quotientEquivOfIsTopCompl S.codomCompl S.isTopCompl_codom.symm
  have hrank := e.symm.toLinearEquiv.finrank_eq
  exact ⟨S, hF.finite_ker, Module.Finite.equiv e.toLinearEquiv, hrank,
    by rw [L₀.index_eq_finrank_sub, hrank]⟩

/-- Every Fredholm operator over a complete nontrivially normed field admits a splitting. -/
theorem nonempty_of_isFredholm {L₀ : E →L[𝕜] Y} (hF : L₀.IsFredholm) :
    Nonempty (LyapunovSchmidtSplitting L₀) := ⟨(exists_of_isFredholm hF).choose⟩
end Fredholm
section RankOne
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  (L₀ : E →L[𝕜] Y) (v₀ : E) (φ₀ : E →L[𝕜] 𝕜) (hφ₀ : φ₀ v₀ = 1)
  (hker : L₀.ker = Submodule.span 𝕜 {v₀}) (y₀ : Y) (ℓ₀ : Y →L[𝕜] 𝕜) (hℓ₀ : ℓ₀ y₀ = 1)
  (hrange : L₀.range = ℓ₀.ker)
/-- Rank-one splitting of $L_0$ from $\varphi_0(v_0) = 1$ ($\ker L_0 = \mathbb{K} v_0$) and
$\ell_0(y_0) = 1$ ($\mathrm{ran}\, L_0 = \ker \ell_0$) with `ker φ₀` and `span 𝕜 {y₀}`. -/
noncomputable def ofRankOne : LyapunovSchmidtSplitting L₀ :=
  have hdom : Submodule.IsTopCompl L₀.ker φ₀.ker := by
    let ψE := ContinuousLinearMap.toSpanSingleton 𝕜 v₀
    have hE : ψE.range = L₀.ker := by rw [hker]; ext x; simp [ψE, Submodule.mem_span_singleton]
    exact hE ▸ ψE.isTopCompl_range_ker_of_leftInverse φ₀ (fun c ↦ by simp [ψE, hφ₀])
  have hcodom : Submodule.IsTopCompl (Submodule.span 𝕜 {y₀}) L₀.range := by
    let ψY := ContinuousLinearMap.toSpanSingleton 𝕜 y₀
    have hY : ψY.range = Submodule.span 𝕜 {y₀} := by ext y; simp [ψY, Submodule.mem_span_singleton]
    rw [hrange]; exact hY ▸ ψY.isTopCompl_range_ker_of_leftInverse ℓ₀ (fun c ↦ by simp [ψY, hℓ₀])
  ofClosedIsCompl L₀ φ₀.ker (Submodule.span 𝕜 {y₀}) (ContinuousLinearMap.isClosed_ker φ₀)
    hcodom.isClosed (hrange ▸ ContinuousLinearMap.isClosed_ker ℓ₀) hdom.isCompl hcodom.isCompl

/-- The domain complement of `ofRankOne` is $\ker \varphi_0$. -/
@[simp, grind =] theorem domCompl_ofRankOne :
    (ofRankOne L₀ v₀ φ₀ hφ₀ hker y₀ ℓ₀ hℓ₀ hrange).domCompl = φ₀.ker := by simp [ofRankOne]

/-- The codomain complement of `ofRankOne` is $\mathrm{span}_{\mathbb{K}}\{y_0\}$. -/
@[simp, grind =] theorem codomCompl_ofRankOne :
    (ofRankOne L₀ v₀ φ₀ hφ₀ hker y₀ ℓ₀ hℓ₀ hrange).codomCompl = Submodule.span 𝕜 {y₀} := by
  simp [ofRankOne]

/-- The cokernel projection of `ofRankOne` sends $y \in Y$ to $\ell_0(y) \cdot y_0$. -/
@[simp, grind =] theorem coe_projCoker_ofRankOne (y : Y) :
    ((ofRankOne L₀ v₀ φ₀ hφ₀ hker y₀ ℓ₀ hℓ₀ hrange).projCoker y : Y) = ℓ₀ y • y₀ := by
  let S := ofRankOne L₀ v₀ φ₀ hφ₀ hker y₀ ℓ₀ hℓ₀ hrange
  have hy_sub : y - ℓ₀ y • y₀ ∈ L₀.range := by rw [hrange]; simp [hℓ₀]
  have hy_span : ℓ₀ y • y₀ ∈ S.codomCompl := by
    rw [codomCompl_ofRankOne]; exact Submodule.mem_span_singleton.mpr ⟨ℓ₀ y, rfl⟩
  have h1 : (S.projCoker (⟨ℓ₀ y • y₀, hy_span⟩ : S.codomCompl) : Y) = ℓ₀ y • y₀ :=
    congrArg Subtype.val (S.projCoker_apply_codomCompl ⟨ℓ₀ y • y₀, hy_span⟩)
  conv_lhs => rw [← add_sub_cancel (ℓ₀ y • y₀) y]
  rw [map_add, Submodule.coe_add, h1, S.projCoker_apply_eq_zero_iff.mpr hy_sub,
    Submodule.coe_zero, add_zero]

/-- The cokernel projection of `ofRankOne` vanishes at $y$ iff $\ell_0(y) = 0$. -/
@[simp high, grind =] theorem projCoker_ofRankOne_eq_zero_iff (y : Y) :
    (ofRankOne L₀ v₀ φ₀ hφ₀ hker y₀ ℓ₀ hℓ₀ hrange).projCoker y = 0 ↔ ℓ₀ y = 0 := by
  rw [projCoker_apply_eq_zero_iff, hrange]; rfl
end RankOne
/-! ### 2. Nonlinear Complementary Equation and Reduced Bifurcation Map -/

section CoordHelpers
variable {𝕜 Λ E Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
section CoordDefs
variable {F : Λ × E → Y} {μ₀ : Λ} {x₀ : E}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
private noncomputable def lsCoordLin :
    ((Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl) →L[𝕜] Λ × E :=
  ((ContinuousLinearMap.fst 𝕜 Λ _).comp (ContinuousLinearMap.fst 𝕜 _ _)).prod
    (((spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker.subtypeL.comp
        ((ContinuousLinearMap.snd 𝕜 Λ _).comp (ContinuousLinearMap.fst 𝕜 _ _))) +
      S.domCompl.subtypeL.comp (ContinuousLinearMap.snd 𝕜 _ _))

private def lsCoord (q : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl) : Λ × E :=
  (q.1.1, x₀ + (q.1.2 : E) + (q.2 : E))

private lemma lsCoord_eq : lsCoord S = fun q ↦ ((0 : Λ), x₀) + lsCoordLin S q := by
  ext q <;> simp [lsCoord, lsCoordLin, add_assoc]

private lemma contDiff_lsCoord (n : WithTop ℕ∞) : ContDiff 𝕜 n (lsCoord S) :=
  lsCoord_eq S ▸ contDiff_const.add (lsCoordLin S).contDiff

private lemma continuous_lsCoord : Continuous (lsCoord S) := (contDiff_lsCoord S 0).continuous

private lemma hasFDerivAt_lsCoord (q : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl) :
    HasFDerivAt (lsCoord S) (lsCoordLin S) q :=
  lsCoord_eq S ▸ (lsCoordLin S).hasFDerivAt.const_add ((0 : Λ), x₀)

/-- Auxiliary range-projected map inverted by `complementMap`. -/
@[expose] noncomputable def rangeEquationMap
    (q : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl) : S.domCompl :=
  S.equivRange.symm (S.projRange (F (q.1.1, x₀ + (q.1.2 : E) + (q.2 : E))))

/-- Definitional unfolding of `LyapunovSchmidtSplitting.rangeEquationMap`. -/
theorem rangeEquationMap_def (q : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl) :
    S.rangeEquationMap q =
      S.equivRange.symm (S.projRange (F (q.1.1, x₀ + (q.1.2 : E) + (q.2 : E)))) := rfl
end CoordDefs
section RangeEqBase
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
private lemma hasFDerivAt_rangeEquationMap_base
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0) :
    HasFDerivAt (rangeEquationMap S)
      ((S.equivRange.symm : _ →L[𝕜] S.domCompl).comp
        (S.projRange.comp ((fderiv 𝕜 F (μ₀, x₀)).comp (lsCoordLin S)))) ((μ₀, 0), 0) := by
  have hfAt : HasFDerivAt F (fderiv 𝕜 F (μ₀, x₀)) (lsCoord S ((μ₀, 0), 0)) := by
    rw [show lsCoord S ((μ₀, 0), 0) = (μ₀, x₀) by simp [lsCoord]]
    exact ((hf.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn).hasFDerivAt
  exact S.equivRange.symm.hasFDerivAt.comp _
    (S.projRange.hasFDerivAt.comp _ (hfAt.comp _ (hasFDerivAt_lsCoord S ((μ₀, 0), 0))))

private lemma fderiv_rangeEquationMap_comp_inr
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0) :
    fderiv 𝕜 (rangeEquationMap S) ((μ₀, 0), 0) ∘L ContinuousLinearMap.inr 𝕜 _ S.domCompl =
      ContinuousLinearMap.id 𝕜 S.domCompl := by
  rw [(hasFDerivAt_rangeEquationMap_base S hΩ hmem hf hn).fderiv]; ext w
  have hpr : S.projRange (fderiv 𝕜 F (μ₀, x₀) (0, (w : E))) = S.equivRange w := by
    rw [← spatialFDeriv_apply (𝕜 := 𝕜) F x₀ μ₀ w]; exact S.projRange_apply_domCompl w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.id_apply, show lsCoordLin S (0, w) = (0, (w : E)) by simp [lsCoordLin]]
  exact congrArg Subtype.val
    ((congrArg S.equivRange.symm hpr).trans (S.equivRange.symm_apply_apply w))

/-- Partial-derivative invertibility of `rangeEquationMap` at `((\mu_0, 0), 0)`. -/
theorem isInvertible_fderiv_rangeEquationMap_comp_inr
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0) :
    (fderiv 𝕜 (rangeEquationMap S) ((μ₀, 0), 0) ∘L
      ContinuousLinearMap.inr 𝕜 _ S.domCompl).IsInvertible :=
  fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn ▸ ⟨.refl 𝕜 S.domCompl, rfl⟩

private lemma contDiffOn_rangeEquationMap (hf : ContDiffOn 𝕜 n F Ω) :
    ContDiffOn 𝕜 n (rangeEquationMap S) (lsCoord S ⁻¹' Ω) :=
  S.equivRange.symm.contDiff.comp_contDiffOn (S.projRange.contDiff.comp_contDiffOn
    (hf.comp (contDiff_lsCoord S n).contDiffOn fun _ hq ↦ hq))

/-- $C^n$ regularity of `rangeEquationMap` at `((\mu_0, 0), 0)`. -/
theorem contDiffAt_rangeEquationMap_base
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) :
    ContDiffAt 𝕜 n (rangeEquationMap S) ((μ₀, 0), 0) :=
  (contDiffOn_rangeEquationMap S hf).contDiffAt
    ((hΩ.preimage (continuous_lsCoord S)).mem_nhds (by simpa [lsCoord] using hmem))
end RangeEqBase
private lemma fderiv_apply_inl_eq_zero_of_trivial {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ}
    {n : WithTop ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
    (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (δμ : Λ) : fderiv 𝕜 F (μ₀, 0) (δμ, 0) = 0 := by
  have hd1 : HasFDerivAt (fun μ : Λ ↦ F (μ, 0))
      ((fderiv 𝕜 F (μ₀, 0)).comp (ContinuousLinearMap.inl 𝕜 Λ E)) μ₀ :=
    ((hf.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn).hasFDerivAt.comp μ₀
      (hasFDerivAt_prodMk_left μ₀ 0)
  have hd0 : HasFDerivAt (fun μ : Λ ↦ F (μ, 0)) (0 : Λ →L[𝕜] Y) μ₀ :=
    (hasFDerivAt_const (0 : Y) μ₀).congr_of_eventuallyEq htriv
  simpa using DFunLike.congr_fun (hd1.unique hd0) δμ

private lemma fderiv_projCoker_comp_eq_zero_of_trivial {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ}
    {n : WithTop ℕ∞} (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
    (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) : fderiv 𝕜 (S.projCoker ∘ F) (μ₀, 0) = 0 := by
  have hfAt := (hf.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn
  rw [(S.projCoker.hasFDerivAt.comp (μ₀, 0) hfAt.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, show q = (q.1, 0) + (0, q.2) by ext <;> simp,
    (fderiv 𝕜 F (μ₀, 0)).map_add, fderiv_apply_inl_eq_zero_of_trivial hΩ hmem hf hn htriv q.1,
    zero_add, ← spatialFDeriv_apply (𝕜 := 𝕜) F 0 μ₀ q.2]
  exact S.projCoker_comp_apply q.2
end CoordHelpers
section LinearSecondDeriv
variable {𝕜 U G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
private lemma fderiv_fderiv_linear_comp_apply (L : G →L[𝕜] H) {g : U → G} {b : U}
    (hg : ContDiffAt 𝕜 2 g b) (v w : U) :
    fderiv 𝕜 (fderiv 𝕜 (L ∘ g)) b v w = L (fderiv 𝕜 (fderiv 𝕜 g) b v w) := by
  rw [TauCeti.fderiv_fderiv_comp_apply L.contDiff.contDiffAt hg v w]
  have hL2 : fderiv 𝕜 (fderiv 𝕜 L) (g b) = 0 := by
    rw [show fderiv 𝕜 L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply]
  simp [hL2, L.fderiv]

private lemma fderiv_fderiv_eq_zero_of_eventuallyEq_zero {g : U → G} {b : U} (hev : g =ᶠ[𝓝 b] 0)
    (v w : U) : fderiv 𝕜 (fderiv 𝕜 g) b v w = 0 := by
  have hd1 : fderiv 𝕜 g =ᶠ[𝓝 b] fun _ ↦ (0 : U →L[𝕜] G) := by
    obtain ⟨W, hW_sub, hW_open, hbW⟩ := mem_nhds_iff.mp hev
    filter_upwards [hW_open.mem_nhds hbW] with x hx
    have hx_ev : g =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hx) hW_sub
    exact hx_ev.fderiv_eq.trans (fderiv_const_apply 0)
  rw [hd1.fderiv_eq, fderiv_const_apply]; simp

private lemma fderiv_fderiv_inl_inl_eq_zero_of_eventually_zero
    {g : U × G → H} {b : U} (hg : ContDiffAt 𝕜 2 g (b, 0)) (hev : ∀ᶠ u in 𝓝 b, g (u, 0) = 0)
    (v w : U) : fderiv 𝕜 (fderiv 𝕜 g) (b, 0) (v, 0) (w, 0) = 0 := by
  let L := ContinuousLinearMap.inl 𝕜 U G
  have hd0 := fderiv_fderiv_eq_zero_of_eventuallyEq_zero (𝕜 := 𝕜) (g := g ∘ L) hev v w
  have hchain := TauCeti.fderiv_fderiv_comp_apply (b := b)
    (by simpa [L] using hg) L.contDiff.contDiffAt v w
  have hL2 : fderiv 𝕜 (fderiv 𝕜 L) b = 0 := by
    rw [show fderiv 𝕜 L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply]
  rw [hd0, hL2] at hchain; simpa [L, L.fderiv] using hchain.symm
end LinearSecondDeriv
section ReductionAndJets
variable {𝕜 Λ E Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
section BasePoint
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
  (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
/-- Complementary map $\psi : \Lambda \times \ker L_0 \to E_1$ solving the range equation. -/
@[expose] noncomputable def complementMap : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker → S.domCompl :=
  (S.contDiffAt_rangeEquationMap_base hΩ hmem hf).implicitFunction hn
    (S.isInvertible_fderiv_rangeEquationMap_comp_inr hΩ hmem hf hn)

/-- Definitional unfolding of `LyapunovSchmidtSplitting.complementMap`. -/
theorem complementMap_def : S.complementMap hΩ hmem hf hn =
    (S.contDiffAt_rangeEquationMap_base hΩ hmem hf).implicitFunction hn
      (S.isInvertible_fderiv_rangeEquationMap_comp_inr hΩ hmem hf hn) := rfl

/-- Reduced bifurcation map $\Phi(\mu, u) = P_{Y_0} F(\mu, x_0 + u + \psi(\mu, u))$. -/
@[expose] noncomputable def reducedMap
    (p : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) : S.codomCompl :=
  S.projCoker (F (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E)))

/-- Definitional unfolding of `LyapunovSchmidtSplitting.reducedMap`. -/
theorem reducedMap_def (p : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) :
    S.reducedMap hΩ hmem hf hn p =
      S.projCoker (F (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E))) := rfl

/-- At the base point $(\mu_0, 0)$, the complementary map evaluates to $0$. -/
@[simp, grind =] theorem complementMap_base : S.complementMap hΩ hmem hf hn (μ₀, 0) = 0 :=
  (contDiffAt_rangeEquationMap_base S hΩ hmem hf).implicitFunction_apply_self hn
    (isInvertible_fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn)

/-- At $(\mu_0, x_0)$ with $F(\mu_0, x_0) = 0$, the reduced map evaluates to $0$ at $(\mu_0, 0)$. -/
@[simp, grind =] theorem reducedMap_base (hF₀ : F (μ₀, x₀) = 0) :
    S.reducedMap hΩ hmem hf hn (μ₀, 0) = 0 := by simp [reducedMap, hF₀]

/-- Pointwise $C^n$ regularity of `complementMap` at $(\mu_0, 0)$. -/
theorem contDiffAt_complementMap_base :
    ContDiffAt 𝕜 n (S.complementMap hΩ hmem hf hn) (μ₀, 0) :=
  (contDiffAt_rangeEquationMap_base S hΩ hmem hf).contDiffAt_implicitFunction hn
    (isInvertible_fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn)

/-- Pointwise $C^n$ regularity of `reducedMap` at $(\mu_0, 0)$. -/
theorem contDiffAt_reducedMap_base : ContDiffAt 𝕜 n (S.reducedMap hΩ hmem hf hn) (μ₀, 0) := by
  have hg := (contDiff_lsCoord S n).contDiffAt.comp (μ₀, 0)
    (contDiffAt_id.prodMk (S.contDiffAt_complementMap_base hΩ hmem hf hn))
  have hfAt : ContDiffAt 𝕜 n F (lsCoord S ((μ₀, 0), S.complementMap hΩ hmem hf hn (μ₀, 0))) := by
    simpa [lsCoord] using hf.contDiffAt (hΩ.mem_nhds hmem)
  exact S.projCoker.contDiff.contDiffAt.comp (μ₀, 0) (hfAt.comp (μ₀, 0) hg)

/-- **Lyapunov–Schmidt reduction on open neighborhoods**: open $U \ni (\mu_0, 0)$ and $V \ni 0$ on
which $\psi, \Phi$ are $C^n$ and $F(\mu, x_0 + u + w) = 0 \iff w = \psi(\mu, u) \land \Phi = 0$. -/
theorem exists_isOpen_contDiffOn_complementMap_reducedMap (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V : Set S.domCompl),
      IsOpen U ∧ (μ₀, 0) ∈ U ∧ IsOpen V ∧ (0 : S.domCompl) ∈ V ∧
      ContDiffOn 𝕜 n (S.complementMap hΩ hmem hf hn) U ∧
      ContDiffOn 𝕜 n (S.reducedMap hΩ hmem hf hn) U ∧
      (∀ p ∈ U, (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E)) ∈ Ω ∧
        S.complementMap hΩ hmem hf hn p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        (S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p) ∧
        (F (p.1, x₀ + (p.2 : E) + (w : E)) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p ∧ S.reducedMap hΩ hmem hf hn p = 0) := by
  let u₀ : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl := ((μ₀, 0), 0)
  have hi := isInvertible_fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn
  obtain ⟨U₀, hU₀_open, hu₀U₀, hψ_cd⟩ :=
    (contDiffOn_rangeEquationMap S hf).exists_isOpen_contDiffOn_implicitFunction
      (hΩ.preimage (continuous_lsCoord S)) (by simpa [u₀, lsCoord] using hmem) hn hi
  obtain ⟨U₁, hU₁_nhds, V, hV_nhds, hUV_iff⟩ := mem_nhds_prod_iff.mp
    ((contDiffAt_rangeEquationMap_base S hΩ hmem hf).eventually_apply_eq_iff_implicitFunction hn hi)
  obtain ⟨U₁', hU₁'_sub, hU₁'_open, hμU₁'⟩ := mem_nhds_iff.mp hU₁_nhds
  obtain ⟨V', hV'_sub, hV'_open, h0V'⟩ := mem_nhds_iff.mp hV_nhds
  let ψ := S.complementMap hΩ hmem hf hn
  let g : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker → Λ × E :=
    fun p ↦ (p.1, x₀ + (p.2 : E) + (ψ p : E))
  have hg_cd : ContDiffOn 𝕜 n g U₀ :=
    (contDiff_lsCoord S n).comp_contDiffOn (contDiffOn_id.prodMk hψ_cd)
  let U := U₀ ∩ U₁' ∩ (U₀ ∩ ψ ⁻¹' V') ∩ (U₀ ∩ g ⁻¹' Ω)
  have hU_open : IsOpen U := ((hU₀_open.inter hU₁'_open).inter
    (hψ_cd.continuousOn.isOpen_inter_preimage hU₀_open hV'_open)).inter
    (hg_cd.continuousOn.isOpen_inter_preimage hU₀_open hΩ)
  refine ⟨U, V', hU_open, ⟨⟨⟨hu₀U₀, hμU₁'⟩, hu₀U₀, by simp [ψ, h0V']⟩,
    hu₀U₀, by simpa [g, ψ, complementMap_base] using hmem⟩, hV'_open, h0V',
    hψ_cd.mono (fun _ hp ↦ hp.1.1.1), S.projCoker.contDiff.comp_contDiffOn
      (hf.comp (hg_cd.mono fun _ hp ↦ hp.1.1.1) fun _ hp ↦ hp.2.2),
    fun p hp ↦ ⟨hp.2.2, hp.1.2.2⟩, fun p hp w hw ↦ ?_⟩
  have hiff1 : S.rangeEquationMap (p, w) = S.rangeEquationMap u₀ ↔ ψ p = w :=
    hUV_iff ⟨hU₁'_sub hp.1.1.2, hV'_sub hw⟩
  rw [show S.rangeEquationMap u₀ = 0 by simp [rangeEquationMap, u₀, hF₀], S.rangeEquationMap_def,
    ContinuousLinearEquiv.map_eq_zero_iff S.equivRange.symm] at hiff1
  have hiff_range : S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔ w = ψ p :=
    hiff1.trans eq_comm
  refine ⟨hiff_range, ?_⟩; rw [S.eq_zero_iff, and_comm, hiff_range]
  exact ⟨fun ⟨hw_eq, hc⟩ ↦ ⟨hw_eq, by subst hw_eq; exact hc⟩,
    fun ⟨hw_eq, hΦ⟩ ↦ ⟨hw_eq, by subst hw_eq; exact hΦ⟩⟩

/-- **Local zero-set homeomorphism**: open $U' \ni (\mu_0, 0)$, $V' \ni 0$, and $W \subseteq \Omega$
with $\{p \in U' \mid \Phi(p) = 0\} \simeq_t \{q \in W \mid F(q) = 0\}$ via $x_0 + u + \psi(p)$. -/
theorem exists_zeroSetHomeomorph_complementMap_reducedMap (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U' : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V' : Set S.domCompl),
      IsOpen U' ∧ (μ₀, 0) ∈ U' ∧ IsOpen V' ∧ (0 : S.domCompl) ∈ V' ∧
      let W : Set (Λ × E) :=
        {q : Λ × E | (q.1, S.projKer (q.2 - x₀)) ∈ U' ∧ S.projDomCompl (q.2 - x₀) ∈ V'}
      IsOpen W ∧ (μ₀, x₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ e : {p : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker |
          p ∈ U' ∧ S.reducedMap hΩ hmem hf hn p = 0} ≃ₜ {q : Λ × E | q ∈ W ∧ F q = 0},
        (∀ p, (e p : Λ × E) =
          (p.val.1, x₀ + (p.val.2 : E) + (S.complementMap hΩ hmem hf hn p.val : E))) ∧
        ∀ q, (e.symm q : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) =
          (q.val.1, S.projKer (q.val.2 - x₀)) := by
  obtain ⟨U, V, hU_open, hμU, hV_open, h0V, hψ_cd, _, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf hn hF₀
  obtain ⟨U₀, V', hU₀_open, hV'_open, hμU₀, h0V', hprod_sub⟩ :=
    isOpen_prod_iff.mp ((hU_open.prod hV_open).inter (hΩ.preimage (continuous_lsCoord S)))
      (μ₀, 0) 0 ⟨⟨hμU, h0V⟩, by simpa [lsCoord] using hmem⟩
  let ψ := S.complementMap hΩ hmem hf hn
  let U' := U₀ ∩ (U ∩ ψ ⁻¹' V')
  have hU'_open : IsOpen U' :=
    hU₀_open.inter (hψ_cd.continuousOn.isOpen_inter_preimage hU_open hV'_open)
  have hμU' : (μ₀, 0) ∈ U' := ⟨hμU₀, hμU, by simpa [ψ] using h0V'⟩
  let W : Set (Λ × E) := {q | (q.1, S.projKer (q.2 - x₀)) ∈ U' ∧ S.projDomCompl (q.2 - x₀) ∈ V'}
  have hc1 : Continuous (fun q : Λ × E ↦ (q.1, S.projKer (q.2 - x₀))) :=
    continuous_fst.prodMk (S.projKer.continuous.comp (continuous_snd.sub continuous_const))
  have hc2 : Continuous (fun q : Λ × E ↦ S.projDomCompl (q.2 - x₀)) :=
    S.projDomCompl.continuous.comp (continuous_snd.sub continuous_const)
  have hdecomp : ∀ x : E, x₀ + (S.projKer (x - x₀) : E) + (S.projDomCompl (x - x₀) : E) = x :=
    fun x ↦ by rw [add_assoc, S.projKer_add_projDomCompl (x - x₀), add_sub_cancel]
  have hW_sub : W ⊆ Ω := fun ⟨μ, x⟩ ⟨hpU', hwV'⟩ ↦ by
    have hm : ((μ, S.projKer (x - x₀)), S.projDomCompl (x - x₀)) ∈ U₀ ×ˢ V' := ⟨hpU'.1, hwV'⟩
    simpa only [mem_preimage, lsCoord, hdecomp x] using (hprod_sub hm).2
  let g : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker → Λ × E :=
    fun p ↦ (p.1, x₀ + (p.2 : E) + (ψ p : E))
  have hg_cont : ContinuousOn g U' := by
    rw [show g = fun p ↦ lsCoord S (p, ψ p) by ext p <;> simp [g, lsCoord]]
    exact (continuous_lsCoord S).comp_continuousOn
      (continuousOn_id.prodMk (hψ_cd.mono fun _ (hp : _ ∈ U') ↦ hp.2.1).continuousOn)
  have hpk_g : ∀ p, S.projKer ((g p).2 - x₀) = p.2 := fun p ↦ by
    rw [show (g p).2 - x₀ = (p.2 : E) + (ψ p : E) by simp [g, add_assoc],
      map_add, S.projKer_apply_ker, S.projKer_apply_domCompl, add_zero]
  have hfwd : ∀ p : {p | p ∈ U' ∧ S.reducedMap hΩ hmem hf hn p = 0}, g p.val ∈ W ∧
      F (g p.val) = 0 := by
    rintro ⟨p, hpU', hΦ⟩
    have hpd : S.projDomCompl ((g p).2 - x₀) = ψ p := by
      rw [show (g p).2 - x₀ = (p.2 : E) + (ψ p : E) by simp [g, add_assoc],
        map_add, S.projDomCompl_apply_ker, S.projDomCompl_apply_domCompl, zero_add]
    exact ⟨⟨by simpa [g, hpk_g p] using hpU', by simpa [hpd] using hpU'.2.2⟩,
      ((hUV p hpU'.2.1 (ψ p) (hmemUV p hpU'.2.1).2).2).mpr ⟨rfl, hΦ⟩⟩
  have hbwd : ∀ q : {q | q ∈ W ∧ F q = 0}, (q.val.1, S.projKer (q.val.2 - x₀)) ∈ U' ∧
      S.reducedMap hΩ hmem hf hn (q.val.1, S.projKer (q.val.2 - x₀)) = 0 ∧
      g (q.val.1, S.projKer (q.val.2 - x₀)) = q.val := by
    rintro ⟨⟨μ, x⟩, ⟨hpU', hwV'⟩, hFq⟩
    have hm : ((μ, S.projKer (x - x₀)), S.projDomCompl (x - x₀)) ∈ U₀ ×ˢ V' := ⟨hpU'.1, hwV'⟩
    have hiff := (hUV (μ, S.projKer (x - x₀)) hpU'.2.1 (S.projDomCompl (x - x₀))
      (hprod_sub hm).1.2).2
    rw [hdecomp x] at hiff; obtain ⟨hw_eq, hΦ⟩ := hiff.mp hFq
    exact ⟨hpU', hΦ, Prod.ext rfl (by simpa only [g, ψ, ← hw_eq] using hdecomp x)⟩
  refine ⟨U', V', hU'_open, hμU', hV'_open, h0V',
    (hU'_open.preimage hc1).inter (hV'_open.preimage hc2), by simp [hμU', h0V'], hW_sub,
    { toFun := fun p ↦ ⟨g p.val, hfwd p⟩
      invFun := fun q ↦ ⟨(q.val.1, S.projKer (q.val.2 - x₀)), (hbwd q).1, (hbwd q).2.1⟩
      left_inv := fun ⟨p, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (hpk_g p))
      right_inv := fun q ↦ Subtype.ext (hbwd q).2.2
      continuous_toFun := Continuous.subtype_mk
        (hg_cont.comp_continuous continuous_subtypeVal fun p ↦ p.property.1) _
      continuous_invFun := (hc1.comp continuous_subtypeVal).subtype_mk _ },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Near $(\mu_0, x_0)$, $F(q) = 0 \iff Q_{X_1}(q_2 - x_0) = \psi \land \Phi = 0$. -/
theorem eventually_eq_zero_iff_reducedMap (hF₀ : F (μ₀, x₀) = 0) :
    ∀ᶠ q : Λ × E in 𝓝 (μ₀, x₀), F q = 0 ↔
      S.projDomCompl (q.2 - x₀) = S.complementMap hΩ hmem hf hn (q.1, S.projKer (q.2 - x₀)) ∧
        S.reducedMap hΩ hmem hf hn (q.1, S.projKer (q.2 - x₀)) = 0 := by
  obtain ⟨U, V, hU_open, hμU, hV_open, h0V, _, _, _, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf hn hF₀
  have hc1 : Continuous (fun q : Λ × E ↦ (q.1, S.projKer (q.2 - x₀))) :=
    continuous_fst.prodMk (S.projKer.continuous.comp (continuous_snd.sub continuous_const))
  have hc2 : Continuous (fun q : Λ × E ↦ S.projDomCompl (q.2 - x₀)) :=
    S.projDomCompl.continuous.comp (continuous_snd.sub continuous_const)
  filter_upwards [hc1.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hμU),
    hc2.continuousAt.preimage_mem_nhds (by simpa using hV_open.mem_nhds h0V)] with ⟨μ, x⟩ hpU hwV
  have hx_eq : x₀ + (S.projKer (x - x₀) : E) + (S.projDomCompl (x - x₀) : E) = x := by
    rw [add_assoc, S.projKer_add_projDomCompl (x - x₀), add_sub_cancel]
  simpa only [hx_eq] using (hUV (μ, S.projKer (x - x₀)) hpU (S.projDomCompl (x - x₀)) hwV).2

/-! ### 3. First- and Second-Order Jets of the Reduced Map -/

private lemma fderiv_complementMap_base_apply (dp : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) :
    fderiv 𝕜 (S.complementMap hΩ hmem hf hn) (μ₀, 0) dp =
      -S.equivRange.symm (S.projRange (fderiv 𝕜 F (μ₀, x₀) (dp.1, (dp.2 : E)))) := by
  have hstrict : HasStrictFDerivAt (S.complementMap hΩ hmem hf hn)
      (-(fderiv 𝕜 (rangeEquationMap S) ((μ₀, 0), 0) ∘L .inr 𝕜 _ S.domCompl).inverse ∘L
        (fderiv 𝕜 (rangeEquationMap S) ((μ₀, 0), 0) ∘L .inl 𝕜 _ S.domCompl)) (μ₀, 0) :=
    (contDiffAt_rangeEquationMap_base S hΩ hmem hf).hasStrictFDerivAt_implicitFunction hn
      (isInvertible_fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn)
  rw [hstrict.hasFDerivAt.fderiv, fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn,
    (hasFDerivAt_rangeEquationMap_base S hΩ hmem hf hn).fderiv]
  have hid : (ContinuousLinearMap.id 𝕜 S.domCompl).inverse = .id 𝕜 S.domCompl := by
    change ((ContinuousLinearEquiv.refl 𝕜 S.domCompl : S.domCompl →L[𝕜] S.domCompl)).inverse = _
    rw [ContinuousLinearMap.inverse_equiv]; rfl
  simp [hid, show lsCoordLin S (dp, 0) = (dp.1, (dp.2 : E)) by simp [lsCoordLin]]

private noncomputable def lsLift (p : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) : Λ × E :=
  lsCoord S (p, S.complementMap hΩ hmem hf hn p)

private lemma contDiffAt_lsLift_base : ContDiffAt 𝕜 n (lsLift S hΩ hmem hf hn) (μ₀, 0) :=
  (contDiff_lsCoord S n).contDiffAt.comp (μ₀, 0)
    (contDiffAt_id.prodMk (S.contDiffAt_complementMap_base hΩ hmem hf hn))

private lemma hasFDerivAt_lsLift_base : HasFDerivAt (lsLift S hΩ hmem hf hn)
    ((lsCoordLin S).comp ((ContinuousLinearMap.id 𝕜 _).prod
      (fderiv 𝕜 (S.complementMap hΩ hmem hf hn) (μ₀, 0)))) (μ₀, 0) :=
  (hasFDerivAt_lsCoord S _).comp (μ₀, 0) ((hasFDerivAt_id (μ₀, 0)).prodMk
    ((S.contDiffAt_complementMap_base hΩ hmem hf hn).differentiableAt hn).hasFDerivAt)

private lemma fderiv_reducedMap_base_apply (dp : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) :
    fderiv 𝕜 (S.reducedMap hΩ hmem hf hn) (μ₀, 0) dp =
      S.projCoker (fderiv 𝕜 F (μ₀, x₀) (dp.1, 0)) := by
  have hlift0 : lsLift S hΩ hmem hf hn (μ₀, 0) = (μ₀, x₀) := by simp [lsLift, lsCoord]
  have hfAt : HasFDerivAt F (fderiv 𝕜 F (μ₀, x₀)) (lsLift S hΩ hmem hf hn (μ₀, 0)) :=
    hlift0 ▸ ((hf.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn).hasFDerivAt
  have hΦAt : HasFDerivAt (S.reducedMap hΩ hmem hf hn)
      (S.projCoker.comp ((fderiv 𝕜 F (μ₀, x₀)).comp ((lsCoordLin S).comp
        ((ContinuousLinearMap.id 𝕜 _).prod (fderiv 𝕜 (S.complementMap hΩ hmem hf hn) (μ₀, 0))))))
      (μ₀, 0) := S.projCoker.hasFDerivAt.comp (μ₀, 0)
        (hfAt.comp (μ₀, 0) (hasFDerivAt_lsLift_base S hΩ hmem hf hn))
  rw [hΦAt.fderiv]
  let w := fderiv 𝕜 (S.complementMap hΩ hmem hf hn) (μ₀, 0) dp
  have hker : fderiv 𝕜 F (μ₀, x₀) (0, (dp.2 : E)) = 0 := by
    rw [← spatialFDeriv_apply (𝕜 := 𝕜) F x₀ μ₀ (dp.2 : E)]; exact LinearMap.mem_ker.mp dp.2.property
  have hw_coker : S.projCoker (fderiv 𝕜 F (μ₀, x₀) (0, (w : E))) = 0 := by
    rw [← spatialFDeriv_apply (𝕜 := 𝕜) F x₀ μ₀ (w : E)]; exact S.projCoker_comp_apply (w : E)
  change S.projCoker (fderiv 𝕜 F (μ₀, x₀) (lsCoordLin S (dp, w))) = _
  rw [show lsCoordLin S (dp, w) = (dp.1, 0) + (0, (dp.2 : E)) + (0, (w : E)) by
      ext <;> simp [lsCoordLin],
    (fderiv 𝕜 F (μ₀, x₀)).map_add, (fderiv 𝕜 F (μ₀, x₀)).map_add, hker, add_zero,
    S.projCoker.map_add, hw_coker, add_zero]
end BasePoint
section ZeroBaseReduction
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
  (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
/-- If $F(\mu, 0) = 0$ near $\mu_0$, then $\psi(\mu, 0) = 0$ eventually near $\mu_0$. -/
theorem eventually_complementMap_zero_of_trivial (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    ∀ᶠ μ in 𝓝 μ₀, S.complementMap hΩ hmem hf hn (μ, 0) = 0 := by
  obtain ⟨U, _, hU_open, hμU, _, h0V, _, _, _, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf hn htriv.self_of_nhds
  filter_upwards [htriv, (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (hU_open.mem_nhds hμU)] with μ hFμ hμ_in
    using ((hUV (μ, 0) hμ_in 0 h0V).1.mp (by simp [hFμ])).symm

/-- If $F(\mu, 0) = 0$ near $\mu_0$, then $\Phi(\mu, 0) = 0$ eventually near $\mu_0$. -/
theorem eventually_reducedMap_zero_of_trivial (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    ∀ᶠ μ in 𝓝 μ₀, S.reducedMap hΩ hmem hf hn (μ, 0) = 0 := by
  filter_upwards [htriv, S.eventually_complementMap_zero_of_trivial hΩ hmem hf hn htriv]
    with μ hFμ hψ using by simp [reducedMap, hψ, hFμ]

/-- **Bifurcation closure equivalence**: when $F(\mu, 0) = 0$ near $\mu_0$, $(\mu_0, 0)$ lies in
the closure of nontrivial zeros of $F$ iff $(\mu_0, 0)$ lies in that of $\Phi$. -/
theorem mem_closure_nontrivial_iff_reducedMap (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    (μ₀, (0 : E)) ∈ closure {q : Λ × E | F q = 0 ∧ q.2 ≠ 0} ↔
      (μ₀, (0 : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker)) ∈
        closure {p : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker |
          S.reducedMap hΩ hmem hf hn p = 0 ∧ p.2 ≠ 0} := by
  obtain ⟨U', V', hU'_open, hμU', _, _, hW_open, hmemW, _, e, he, he_symm⟩ :=
    S.exists_zeroSetHomeomorph_complementMap_reducedMap hΩ hmem hf hn htriv.self_of_nhds
  constructor
  · intro hcl; rw [mem_closure_iff_nhds] at hcl ⊢; intro O hO
    have ht : ContinuousAt (fun q : Λ × E ↦ (q.1, S.projKer (q.2 - 0))) (μ₀, 0) :=
      continuousAt_fst.prodMk (S.projKer.continuous.continuousAt.comp
        (continuousAt_snd.sub continuousAt_const))
    obtain ⟨q, ⟨hqW, hqO, hψ0⟩, hFq, hq2⟩ := hcl _ (inter_mem (hW_open.mem_nhds hmemW)
      (inter_mem (ht.preimage_mem_nhds (by simpa using hO)) (continuousAt_fst.preimage_mem_nhds
        (S.eventually_complementMap_zero_of_trivial hΩ hmem hf hn htriv))))
    let p := e.symm ⟨q, hqW, hFq⟩
    have hp_val : p.val = (q.1, S.projKer (q.2 - 0)) := he_symm ⟨q, hqW, hFq⟩
    refine ⟨p.val, hp_val ▸ hqO, p.property.2, fun hp2 ↦ hq2 ?_⟩
    have hp0 : p.val = (q.1, (0 : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker)) := by
      rw [hp_val]; exact Prod.ext rfl (hp_val ▸ hp2)
    have hq_eq := congrArg Prod.snd
      ((congrArg Subtype.val (e.apply_symm_apply ⟨q, hqW, hFq⟩)).symm.trans (he p))
    rw [hq_eq, hp0, hψ0]; simp
  · intro hcl; rw [mem_closure_iff_nhds] at hcl ⊢; intro Q hQ
    let g : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker → Λ × E :=
      fun p ↦ (p.1, (0 : E) + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E))
    have hg_at : ContinuousAt g (μ₀, 0) := continuousAt_fst.prodMk
      ((continuousAt_const.add (continuous_subtypeVal.continuousAt.comp continuousAt_snd)).add
        (continuous_subtypeVal.continuousAt.comp
          (S.contDiffAt_complementMap_base hΩ hmem hf hn).continuousAt))
    obtain ⟨p, ⟨hpU', hgpQ⟩, hΦ, hp2⟩ := hcl _ (inter_mem (hU'_open.mem_nhds hμU')
      (hg_at.preimage_mem_nhds (by simpa [g] using hQ)))
    let q := e ⟨p, hpU', hΦ⟩
    refine ⟨q.val, (he ⟨p, hpU', hΦ⟩) ▸ hgpQ, q.property.2, fun hq2 ↦ hp2 ?_⟩
    simpa [hq2] using congrArg Prod.snd
      ((congrArg Subtype.val (e.symm_apply_apply ⟨p, hpU', hΦ⟩)).symm.trans (he_symm q))

/-- **Bifurcation equivalence**: when $F(\mu, 0) = 0$ near $\mu_0$, $\mu_0$ is a bifurcation point
of $F$ from the trivial branch iff $\mu_0$ is a bifurcation point of $\Phi$. -/
theorem isBifurcationPoint_iff_reducedMap (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    IsBifurcationPoint F μ₀ ↔ IsBifurcationPoint (S.reducedMap hΩ hmem hf hn) μ₀ := by
  have hF₀ : F (μ₀, 0) = 0 := htriv.self_of_nhds
  rw [isBifurcationPoint_iff, isBifurcationPoint_iff, nontrivialSolutionSet_def,
    nontrivialSolutionSet_def, S.mem_closure_nontrivial_iff_reducedMap hΩ hmem hf hn htriv]
  exact ⟨fun ⟨_, hcl⟩ ↦ ⟨S.reducedMap_base hΩ hmem hf hn hF₀, hcl⟩, fun ⟨_, hcl⟩ ↦ ⟨hF₀, hcl⟩⟩
end ZeroBaseReduction
section FirstJet
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
  (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : 1 ≤ n)
/-- The partial Fréchet derivative of $\psi$ at $(\mu_0, 0)$ in any kernel direction vanishes. -/
@[simp] theorem fderiv_complementMap_apply_inr (u : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (S.complementMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) (0, u) = 0 := by
  rw [fderiv_complementMap_base_apply S hΩ hmem hf (one_pos.trans_le hn).ne' (0, u)]
  have hu : fderiv 𝕜 F (μ₀, 0) (0, (u : E)) = 0 := by
    rw [← spatialFDeriv_apply (𝕜 := 𝕜) F 0 μ₀ (u : E)]; exact LinearMap.mem_ker.mp u.property
  simp [hu]

/-- The partial Fréchet derivative of $\Phi$ at $(\mu_0, 0)$ in any kernel direction vanishes. -/
@[simp] theorem fderiv_reducedMap_apply_inr (u : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (S.reducedMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) (0, u) = 0 := by
  rw [fderiv_reducedMap_base_apply S hΩ hmem hf (one_pos.trans_le hn).ne' (0, u),
    show ((0 : Λ), (0 : E)) = 0 from rfl, map_zero, map_zero]

/-- Partial derivative of $\psi$ at $(\mu_0, 0)$ in parameter direction $(\delta\mu, 0)$. -/
theorem fderiv_complementMap_apply_inl (δμ : Λ) :
    fderiv 𝕜 (S.complementMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) (δμ, 0) =
      -S.equivRange.symm (S.projRange (fderiv 𝕜 F (μ₀, 0) (δμ, 0))) := by
  simpa using fderiv_complementMap_base_apply S hΩ hmem hf (one_pos.trans_le hn).ne' (δμ, 0)

/-- Partial derivative of $\Phi$ at $(\mu_0, 0)$ in parameter direction $(\delta\mu, 0)$. -/
theorem fderiv_reducedMap_apply_inl (δμ : Λ) :
    fderiv 𝕜 (S.reducedMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) (δμ, 0) =
      S.projCoker (fderiv 𝕜 F (μ₀, 0) (δμ, 0)) :=
  fderiv_reducedMap_base_apply S hΩ hmem hf (one_pos.trans_le hn).ne' (δμ, 0)

/-- Along a trivial branch $F(\mu, 0) = 0$ near $\mu_0$, `fderiv 𝕜 ψ (μ₀, 0) = 0`. -/
theorem fderiv_complementMap_zero (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    fderiv 𝕜 (S.complementMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) = 0 :=
  ContinuousLinearMap.ext fun p ↦ by
    rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp, map_add,
      S.fderiv_complementMap_apply_inl hΩ hmem hf hn p.1,
      S.fderiv_complementMap_apply_inr hΩ hmem hf hn p.2,
      fderiv_apply_inl_eq_zero_of_trivial hΩ hmem hf (one_pos.trans_le hn).ne' htriv p.1]; simp

/-- Along a trivial branch $F(\mu, 0) = 0$ near $\mu_0$, `fderiv 𝕜 Φ (μ₀, 0) = 0`. -/
theorem fderiv_reducedMap_zero (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) :
    fderiv 𝕜 (S.reducedMap hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) = 0 :=
  ContinuousLinearMap.ext fun p ↦ by
    rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp, map_add,
      S.fderiv_reducedMap_apply_inl hΩ hmem hf hn p.1,
      S.fderiv_reducedMap_apply_inr hΩ hmem hf hn p.2,
      fderiv_apply_inl_eq_zero_of_trivial hΩ hmem hf (one_pos.trans_le hn).ne' htriv p.1]; simp

private lemma fderiv_lsLift_base_apply_of_trivial (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (dp : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (lsLift S hΩ hmem hf (one_pos.trans_le hn).ne') (μ₀, 0) dp = (dp.1, (dp.2 : E)) := by
  rw [(hasFDerivAt_lsLift_base S hΩ hmem hf (one_pos.trans_le hn).ne').fderiv,
    S.fderiv_complementMap_zero hΩ hmem hf hn htriv]; simp [lsCoordLin]
end FirstJet
section SecondJet
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀))
  (hΩ : IsOpen Ω) (hmem : (μ₀, 0) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : 2 ≤ n)
private lemma fderiv_fderiv_lsLift_base_apply
    (dp₁ dp₂ : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (lsLift S hΩ hmem hf (two_pos.trans_le hn).ne')) (μ₀, 0) dp₁ dp₂ =
      (0, (fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) dp₁ dp₂ : E)) := by
  have hn0 : n ≠ 0 := (two_pos.trans_le hn).ne'
  let L₁ := (lsCoordLin S).comp (ContinuousLinearMap.inl 𝕜 _ S.domCompl)
  let L₂ := (ContinuousLinearMap.inr 𝕜 Λ E).comp S.domCompl.subtypeL
  have hsub : (fun p ↦ lsLift S hΩ hmem hf hn0 p - L₁ p) = L₂ ∘ S.complementMap hΩ hmem hf hn0 := by
    ext p <;> simp [lsLift, lsCoord, lsCoordLin, L₁, L₂]
  have hdiff : ∀ᶠ p in 𝓝 (μ₀, 0), DifferentiableAt 𝕜 (lsLift S hΩ hmem hf hn0) p := by
    filter_upwards [((contDiffAt_lsLift_base S hΩ hmem hf hn0).of_le
      (one_le_two.trans hn)).eventually (by simp)] with p hp using hp.differentiableAt one_ne_zero
  rw [← TauCeti.fderiv_fderiv_sub_clm hdiff L₁, hsub, fderiv_fderiv_linear_comp_apply L₂
    ((S.contDiffAt_complementMap_base hΩ hmem hf hn0).of_le hn) dp₁ dp₂]; simp [L₂]

/-- **Pure parameter second derivative of the complementary map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_complementMap_inl_inl (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (δμ₁ δμ₂ : Λ) :
    fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) (δμ₁, 0) (δμ₂, 0) = 0 :=
  fderiv_fderiv_inl_inl_eq_zero_of_eventually_zero
    ((S.contDiffAt_complementMap_base hΩ hmem hf (two_pos.trans_le hn).ne').of_le hn)
    (S.eventually_complementMap_zero_of_trivial hΩ hmem hf (two_pos.trans_le hn).ne' htriv) δμ₁ δμ₂

/-- **Pure parameter second derivative of the reduced map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_reducedMap_inl_inl (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (δμ₁ δμ₂ : Λ) :
    fderiv 𝕜 (fderiv 𝕜 (S.reducedMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) (δμ₁, 0) (δμ₂, 0) = 0 :=
  fderiv_fderiv_inl_inl_eq_zero_of_eventually_zero
    ((S.contDiffAt_reducedMap_base hΩ hmem hf (two_pos.trans_le hn).ne').of_le hn)
    (S.eventually_reducedMap_zero_of_trivial hΩ hmem hf (two_pos.trans_le hn).ne' htriv) δμ₁ δμ₂

/-- **Full second-order jet of the reduced map** along $F(\mu, 0) = 0$ ($2 \le n$). -/
theorem fderiv_fderiv_reducedMap_apply_of_trivial (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (dp₁ dp₂ : Λ × (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.reducedMap hΩ hmem hf (two_pos.trans_le hn).ne')) (μ₀, 0) dp₁ dp₂ =
      S.projCoker (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (dp₁.1, (dp₁.2 : E)) (dp₂.1, (dp₂.2 : E))) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := one_le_two.trans hn
  have hn0 : n ≠ 0 := (two_pos.trans_le hn).ne'
  have hlift0 : lsLift S hΩ hmem hf hn0 (μ₀, 0) = (μ₀, 0) := by simp [lsLift, lsCoord]
  have hf2 : ContDiffAt 𝕜 2 F (μ₀, 0) := (hf.contDiffAt (hΩ.mem_nhds hmem)).of_le hn
  have hPF2 : ContDiffAt 𝕜 2 (S.projCoker ∘ F) (lsLift S hΩ hmem hf hn0 (μ₀, 0)) :=
    hlift0 ▸ S.projCoker.contDiff.contDiffAt.comp (μ₀, 0) hf2
  have hcrit : fderiv 𝕜 (S.projCoker ∘ F) (lsLift S hΩ hmem hf hn0 (μ₀, 0)) = 0 :=
    hlift0 ▸ fderiv_projCoker_comp_eq_zero_of_trivial S hΩ hmem hf hn0 htriv
  change fderiv 𝕜 (fderiv 𝕜 ((S.projCoker ∘ F) ∘ lsLift S hΩ hmem hf hn0)) (μ₀, 0) dp₁ dp₂ = _
  rw [TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero hPF2
    ((contDiffAt_lsLift_base S hΩ hmem hf hn0).of_le hn) hcrit dp₁ dp₂, hlift0,
    fderiv_lsLift_base_apply_of_trivial S hΩ hmem hf hn1 htriv dp₁,
    fderiv_lsLift_base_apply_of_trivial S hΩ hmem hf hn1 htriv dp₂,
    fderiv_fderiv_linear_comp_apply S.projCoker hf2]

/-- **Mixed parameter–kernel second derivative of the reduced map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_reducedMap_inl_inr (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (δμ : Λ) (u : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.reducedMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) (δμ, 0) (0, u) =
      S.projCoker (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (δμ, 0) (0, (u : E))) := by
  simpa using S.fderiv_fderiv_reducedMap_apply_of_trivial hΩ hmem hf hn htriv (δμ, 0) (0, u)

/-- **Pure quadratic kernel derivative of the reduced map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_reducedMap_inr_inr (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (u₁ u₂ : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.reducedMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) (0, u₁) (0, u₂) =
      S.projCoker (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (0, (u₁ : E)) (0, (u₂ : E))) :=
  S.fderiv_fderiv_reducedMap_apply_of_trivial hΩ hmem hf hn htriv (0, u₁) (0, u₂)

/-- **Pure quadratic kernel derivative of the complementary map** along $F(\mu, 0) = 0$. -/
theorem fderiv_fderiv_complementMap_inr_inr (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (u₁ u₂ : (spatialFDeriv (𝕜 := 𝕜) F 0 μ₀).ker) :
    fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf (two_pos.trans_le hn).ne'))
        (μ₀, 0) (0, u₁) (0, u₂) =
      -S.equivRange.symm
        (S.projRange (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (0, (u₁ : E)) (0, (u₂ : E)))) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := one_le_two.trans hn
  have hn0 : n ≠ 0 := (two_pos.trans_le hn).ne'
  let T : Y →L[𝕜] S.domCompl := (S.equivRange.symm : _ →L[𝕜] S.domCompl).comp S.projRange
  have hev : (T ∘ F) ∘ lsLift S hΩ hmem hf hn0 =ᶠ[𝓝 (μ₀, 0)] 0 := by
    have hev0 := (contDiffAt_rangeEquationMap_base S hΩ hmem hf).eventually_apply_implicitFunction
      hn0 (isInvertible_fderiv_rangeEquationMap_comp_inr S hΩ hmem hf hn0)
    filter_upwards [hev0] with p hp
      using hp.trans (by simp [rangeEquationMap, htriv.self_of_nhds])
  have hd2_zero := fderiv_fderiv_eq_zero_of_eventuallyEq_zero (𝕜 := 𝕜) hev (0, u₁) (0, u₂)
  have hlift0 : lsLift S hΩ hmem hf hn0 (μ₀, 0) = (μ₀, 0) := by simp [lsLift, lsCoord]
  have hf2 : ContDiffAt 𝕜 2 F (μ₀, 0) := (hf.contDiffAt (hΩ.mem_nhds hmem)).of_le hn
  have hTF2 : ContDiffAt 𝕜 2 (T ∘ F) (lsLift S hΩ hmem hf hn0 (μ₀, 0)) :=
    hlift0 ▸ T.contDiff.contDiffAt.comp (μ₀, 0) hf2
  have hchain := TauCeti.fderiv_fderiv_comp_apply hTF2
    ((contDiffAt_lsLift_base S hΩ hmem hf hn0).of_le hn) (0, u₁) (0, u₂)
  rw [hd2_zero, hlift0, fderiv_lsLift_base_apply_of_trivial S hΩ hmem hf hn1 htriv (0, u₁),
    fderiv_lsLift_base_apply_of_trivial S hΩ hmem hf hn1 htriv (0, u₂),
    fderiv_fderiv_linear_comp_apply T hf2,
    fderiv_fderiv_lsLift_base_apply S hΩ hmem hf hn (0, u₁) (0, u₂),
    (T.hasFDerivAt.comp (μ₀, 0) (hf2.differentiableAt (by norm_num)).hasFDerivAt).fderiv] at hchain
  let w := fderiv 𝕜 (fderiv 𝕜 (S.complementMap hΩ hmem hf hn0)) (μ₀, 0) (0, u₁) (0, u₂)
  have hTw : (T.comp (fderiv 𝕜 F (μ₀, 0))) (0, (w : E)) = w := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← spatialFDeriv_apply (𝕜 := 𝕜) F 0 μ₀ (w : E), S.projRange_apply_domCompl w,
      S.equivRange.symm_apply_apply]
  change 0 = T (fderiv 𝕜 (fderiv 𝕜 F) (μ₀, 0) (0, (u₁ : E)) (0, (u₂ : E))) +
    (T.comp (fderiv 𝕜 F (μ₀, 0))) (0, (w : E)) at hchain
  rw [hTw] at hchain; exact eq_neg_of_add_eq_zero_right hchain.symm
end SecondJet
end ReductionAndJets
end LyapunovSchmidtSplitting
/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses on $\mathbb{R} \times \mathbb{R}^2$ -/

section Witnesses
private lemma spatialFDeriv_fin2_eq_of_curves
    {F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ (⊤ : ℕ∞ω) F)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (EuclideanSpace.proj (0 : Fin 2) ∘ F ∘ fun t : ℝ ↦ ((0 : ℝ), t • x)) (L x 0) 0)
    (h1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (EuclideanSpace.proj (1 : Fin 2) ∘ F ∘ fun t : ℝ ↦ ((0 : ℝ), t • x)) (L x 1) 0) :
    spatialFDeriv (𝕜 := ℝ) F 0 0 = L := by
  ext x i
  have hf : DifferentiableAt ℝ F (0, (0 : ℝ) • x) := by
    simpa using hF.contDiffAt.differentiableAt (by simp)
  have hd : HasDerivAt (F ∘ fun t : ℝ ↦ ((0 : ℝ), t • x))
      (spatialFDeriv (𝕜 := ℝ) F 0 0 x) 0 :=
    ((hf.hasFDerivAt.comp (0 : ℝ) ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt)).hasDerivAt).congr_deriv
      (by simp [spatialFDeriv_apply])
  fin_cases i
  · exact ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd).unique (h0 x)
  · exact ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd).unique (h1 x)

/-- Coupled smooth operator $(\mu, x) \mapsto (\mu x_0 + x_0 x_1) e_0 + (x_1 - x_0^2) e_1$. -/
@[expose] noncomputable def coupledQuadraticMap
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (q.1 * EuclideanSpace.proj (0 : Fin 2) q.2 +
      EuclideanSpace.proj (0 : Fin 2) q.2 * EuclideanSpace.proj (1 : Fin 2) q.2) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  (EuclideanSpace.proj (1 : Fin 2) q.2 - (EuclideanSpace.proj (0 : Fin 2) q.2) ^ 2) •
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `Bifurcation.coupledQuadraticMap`. -/
theorem coupledQuadraticMap_def (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticMap q =
      (q.1 * EuclideanSpace.proj (0 : Fin 2) q.2 +
          EuclideanSpace.proj (0 : Fin 2) q.2 * EuclideanSpace.proj (1 : Fin 2) q.2) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (EuclideanSpace.proj (1 : Fin 2) q.2 - (EuclideanSpace.proj (0 : Fin 2) q.2) ^ 2) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- `coupledQuadraticMap` vanishes along the trivial branch $x = 0$. -/
@[simp, grind =] theorem coupledQuadraticMap_zero (μ : ℝ) : coupledQuadraticMap (μ, 0) = 0 := by
  simp [coupledQuadraticMap]

/-- Smoothness (`C^∞`) of `coupledQuadraticMap`. -/
theorem contDiff_coupledQuadraticMap : ContDiff ℝ (⊤ : ℕ∞ω) coupledQuadraticMap := by
  rw [funext coupledQuadraticMap_def]; fun_prop

/-- At $(0, 0)$, $D_x F(0, 0)(x) = x_1 e_1$ for `coupledQuadraticMap`. -/
theorem spatialFDeriv_coupledQuadraticMap :
    spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0 =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine spatialFDeriv_fin2_eq_of_curves contDiff_coupledQuadraticMap (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [show (EuclideanSpace.proj (0 : Fin 2) ∘ coupledQuadraticMap ∘ fun t : ℝ ↦ ((0 : ℝ), t • x))
        = fun t : ℝ ↦ t ^ 2 * (x 0 * x 1) by ext t; simp [coupledQuadraticMap]; ring]
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (x 0 * x 1)
  · rw [show (EuclideanSpace.proj (1 : Fin 2) ∘ coupledQuadraticMap ∘ fun t : ℝ ↦ ((0 : ℝ), t • x))
        = fun t : ℝ ↦ t * x 1 - t ^ 2 * (x 0) ^ 2 by ext t; simp [coupledQuadraticMap]; ring]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x 1)).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((x 0) ^ 2))

/-- Rank-one Lyapunov–Schmidt splitting of `coupledQuadraticMap` at $(0, 0)$ via `ofRankOne`. -/
noncomputable def coupledQuadraticSplitting :
    LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0) :=
  LyapunovSchmidtSplitting.ofRankOne (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.proj (0 : Fin 2)) (by simp)
    (by rw [spatialFDeriv_coupledQuadraticMap]; ext x
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.smulRight_apply, Submodule.mem_span_singleton]
        refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
        have hx1 : x 1 = 0 := by simpa using congrArg (EuclideanSpace.proj (1 : Fin 2)) hx
        ext i; fin_cases i <;> simp [hx1])
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.proj (0 : Fin 2)) (by simp)
    (by rw [spatialFDeriv_coupledQuadraticMap]; ext y
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.smulRight_apply, LinearMap.mem_ker]
        refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp, fun (hy0 : y 0 = 0) ↦ ⟨y, ?_⟩⟩
        ext i; fin_cases i <;> simp [hy0])

private lemma fderiv_fderiv_coupledQuadraticMap_e0 :
    fderiv ℝ (fderiv ℝ coupledQuadraticMap) (0, 0)
        (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      (-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let v : ℝ × EuclideanSpace ℝ (Fin 2) := (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hcurve := TauCeti.iteratedDeriv_two_comp (f := coupledQuadraticMap) (γ := fun t : ℝ ↦ t • v)
    (t := 0) (by simpa using contDiff_coupledQuadraticMap.contDiffAt.of_le le_top)
    (contDiff_id.smul contDiff_const).contDiffAt
  have hγ1 : deriv (fun t : ℝ ↦ t • v) 0 = v := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.deriv
  have hγ2 : iteratedDeriv 2 (fun t : ℝ ↦ t • v) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ ↦ t • v) = fun _ ↦ v from
      funext fun t ↦ by simpa using (hasDerivAt_id t).smul_const v |>.deriv, deriv_const]
  rw [show coupledQuadraticMap ∘ (fun t : ℝ ↦ t • v) =
      fun t : ℝ ↦ (-(t ^ 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
        ext t i; fin_cases i <;> simp [coupledQuadraticMap, v],
      hγ1, hγ2, zero_smul ℝ v, map_zero, add_zero] at hcurve
  change fderiv ℝ (fderiv ℝ coupledQuadraticMap) 0 v v = _
  rw [← hcurve, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ (-(t ^ 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun t : ℝ ↦ (-2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun t ↦ by
        have hdt : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-2 * t) t := by
          convert (hasDerivAt_pow 2 t).neg using 1; ring
        exact (hdt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).deriv]
  exact (((hasDerivAt_id 0).const_mul (-2 : ℝ)).congr_deriv (by ring) |>.smul_const _).deriv

/-- **Non-vacuity witness**: nonzero curvature $D^2\psi(0, 0)((0, e_0), (0, e_0)) = 2 e_1$. -/
theorem fderiv_fderiv_complementMap_coupledQuadratic_ne_zero :
    ∃ u : (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0).ker,
      (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      ((fderiv ℝ (fderiv ℝ (coupledQuadraticSplitting.complementMap isOpen_univ
          (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero))
          (0, 0) (0, u) (0, u) : coupledQuadraticSplitting.domCompl) :
        EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      fderiv ℝ (fderiv ℝ (coupledQuadraticSplitting.complementMap isOpen_univ
          (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero))
          (0, 0) (0, u) (0, u) ≠ 0 := by
  let u : (spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0).ker :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by
      rw [LinearMap.mem_ker, spatialFDeriv_coupledQuadraticMap]; simp⟩
  have hu_ne : (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (EuclideanSpace.proj (0 : Fin 2)) h; norm_num [u] at h0
  have hjet := coupledQuadraticSplitting.fderiv_fderiv_complementMap_inr_inr isOpen_univ
    (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn le_top
    (Filter.Eventually.of_forall coupledQuadraticMap_zero) u u
  let w₁ : coupledQuadraticSplitting.domCompl :=
    ⟨(-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), by simp [coupledQuadraticSplitting]⟩
  have hLw₁ : spatialFDeriv (𝕜 := ℝ) coupledQuadraticMap 0 0 (w₁ : EuclideanSpace ℝ (Fin 2)) =
      (-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    (congrArg (fun L : _ →L[ℝ] _ ↦ L (w₁ : EuclideanSpace ℝ (Fin 2)))
      spatialFDeriv_coupledQuadraticMap).trans (by ext i; fin_cases i <;> simp [w₁])
  have hval : fderiv ℝ (fderiv ℝ (coupledQuadraticSplitting.complementMap isOpen_univ
      (Set.mem_univ (0, 0)) contDiff_coupledQuadraticMap.contDiffOn WithTop.top_ne_zero))
      (0, 0) (0, u) (0, u) = -w₁ := by
    rw [hjet, fderiv_fderiv_coupledQuadraticMap_e0, ← hLw₁,
      coupledQuadraticSplitting.projRange_apply_domCompl w₁,
      coupledQuadraticSplitting.equivRange.symm_apply_apply]
  have hcoe : ((-w₁ : coupledQuadraticSplitting.domCompl) : EuclideanSpace ℝ (Fin 2)) =
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp [w₁]
  refine ⟨u, hu_ne, by rw [hval, hcoe], fun h0 ↦ ?_⟩
  rw [hval] at h0
  have h1 := congrArg (EuclideanSpace.proj (1 : Fin 2)) ((congrArg Subtype.val h0).symm.trans hcoe)
  norm_num at h1

/-- Smooth operator $(\mu, x) \mapsto x$ on $\mathbb{R} \times \mathbb{R}^2$ with $D_x F = I$. -/
@[expose] def trivialKernelMap (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := q.2

/-- Definitional unfolding of `Bifurcation.trivialKernelMap`. -/
theorem trivialKernelMap_def (q : ℝ × EuclideanSpace ℝ (Fin 2)) : trivialKernelMap q = q.2 := rfl

/-- Smoothness (`C^∞`) of `trivialKernelMap`. -/
theorem contDiff_trivialKernelMap : ContDiff ℝ (⊤ : ℕ∞ω) trivialKernelMap := contDiff_snd

/-- At $(0, 0)$, the spatial Fréchet derivative of `trivialKernelMap` is the identity. -/
theorem spatialFDeriv_trivialKernelMap :
    spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  spatialFDeriv_fin2_eq_of_curves contDiff_trivialKernelMap
    (fun x ↦ by simpa [Function.comp_def, trivialKernelMap] using (hasDerivAt_id 0).mul_const (x 0))
    (fun x ↦ by simpa [Function.comp_def, trivialKernelMap] using (hasDerivAt_id 0).mul_const (x 1))

/-- Trivial-kernel Lyapunov–Schmidt splitting (`domCompl = ⊤`, `codomCompl = ⊥`). -/
noncomputable def trivialKernelSplitting :
    LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0) :=
  have hker : (spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0).ker = ⊥ := by
    rw [spatialFDeriv_trivialKernelMap]; exact LinearMap.ker_id
  have hrange : (spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0).range = ⊤ := by
    rw [spatialFDeriv_trivialKernelMap]; exact LinearMap.range_id
  LyapunovSchmidtSplitting.ofClosedIsCompl (spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0) ⊤ ⊥
    isClosed_univ (Submodule.isClosed_of_finiteDimensional _) (hrange ▸ isClosed_univ)
    (hker ▸ isCompl_bot_top) (hrange ▸ isCompl_bot_top)

/-- **Contrast witness**: `trivialKernelSplitting` has `⊥` kernel/cokernel and zero reduced map. -/
theorem ker_eq_bot_and_reducedMap_eq_zero_of_trivialKernel :
    (spatialFDeriv (𝕜 := ℝ) trivialKernelMap 0 0).ker = ⊥ ∧
      trivialKernelSplitting.codomCompl = ⊥ ∧
      ∀ p, trivialKernelSplitting.reducedMap isOpen_univ (Set.mem_univ (0, 0))
        contDiff_trivialKernelMap.contDiffOn WithTop.top_ne_zero p = 0 := by
  have hcoker : trivialKernelSplitting.codomCompl = ⊥ := by simp [trivialKernelSplitting]
  refine ⟨by rw [spatialFDeriv_trivialKernelMap]; exact LinearMap.ker_id, hcoker,
    fun p ↦ Subtype.ext ?_⟩
  have hmem : ((trivialKernelSplitting.reducedMap isOpen_univ (Set.mem_univ (0, 0))
      contDiff_trivialKernelMap.contDiffOn WithTop.top_ne_zero p : _) : EuclideanSpace ℝ (Fin 2)) ∈
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := hcoker ▸ Subtype.prop _
  simpa using hmem
end Witnesses
end Bifurcation
end
