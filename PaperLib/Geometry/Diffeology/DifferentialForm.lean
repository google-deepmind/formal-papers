module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Diffeology.Prod

import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Differential Forms on Diffeological Spaces

This module develops differential $k$-forms on diffeological spaces with values in a real normed
vector space $V$, their $\mathbb{R}$-vector space structure, local determination on open
neighborhoods of plot domains, vanishing on constant plots in positive degree, contravariant
pullback along smooth maps, the canonical $\mathbb{R}$-linear equivalence between differential
$k$-forms on $\mathbb{R}^n$ and classical smooth $k$-forms on $\mathbb{R}^n$, and the fundamental
descent criterion for differential forms along subductions.

## Main declarations

- `Diffeology.DifferentialForm`: $V$-valued differential $k$-forms on a diffeological space $X$.
- `Diffeology.RealDifferentialForm`: real-valued differential $k$-forms $\Omega^k(X)$ on $X$.
- `Diffeology.DifferentialForm.evalPlot_eq_of_eqOn`,
  `Diffeology.DifferentialForm.evalPlot_eq_of_eventuallyEq`: local determination of plot values.
- `Diffeology.DifferentialForm.evalPlot_const_of_pos`,
  `Diffeology.DifferentialForm.evalPlot_const_succ`: vanishing on constant plots in positive degree.
- `Diffeology.DifferentialForm.pullback`: contravariant $\mathbb{R}$-linear pullback $f^*$ along a
  smooth map $f : X \to Y$.
- `Diffeology.DifferentialForm.cartesianLinearEquiv`,
  `Diffeology.DifferentialForm.ofCartesianContDiff`: canonical $\mathbb{R}$-linear equivalence
  between $\Omega^k(\mathbb{R}^n; V)$ and $C^\infty(\mathbb{R}^n, \Lambda^k(\mathbb{R}^n, V))$.
- `Diffeology.DifferentialForm.pullback_injective_of_isSubduction`,
  `Diffeology.DifferentialForm.mem_range_pullback_iff_of_isSubduction`,
  `Diffeology.DifferentialForm.existsUnique_pullback_eq_of_isSubduction`: subduction descent
  theorem for differential forms.
- `Diffeology.DifferentialForm.dx`: canonical nonzero $1$-form $dx \in \Omega^1(\mathbb{R})$.
-/

@[expose] public section

noncomputable section

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

open Function Set ContDiff
open scoped Manifold Topology

/-! ### 1. Differential `k`-forms on a diffeological space -/

/-- A `V`-valued differential `k`-form on a diffeological space `X` assigns to every `n`-dimensional
plot `p : 𝔼ⁿ → X` a smooth `k`-form on `𝔼ⁿ` compatibly with smooth reparametrizations. -/
@[ext]
structure DifferentialForm (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Smooth `k`-form assigned to each `n`-dimensional plot `p` of `X`. -/
  evalPlot {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V
  /-- Smoothness of `evalPlot p hp` on `𝔼ⁿ`. -/
  contDiff_evalPlot {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    ContDiff ℝ ∞ (evalPlot p hp)
  /-- Smooth reparametrization compatibility `ω(p ∘ f) = f*(ω(p))`. -/
  evalPlot_reparam {m n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) (f : 𝔼ᵐ → 𝔼ⁿ)
    (hf : ContDiff ℝ ∞ f) (z : 𝔼ᵐ) :
    evalPlot (p ∘ f) (isPlot_reparam hp hf) z =
      (evalPlot p hp (f z)).compContinuousLinearMap (fderiv ℝ f z)

/-- Real-valued differential `k`-forms $\Omega^k(X) = \Omega^k(X; \mathbb{R})$ on a diffeological
space `X`. -/
abbrev RealDifferentialForm (k : ℕ) (X : Type*) [DiffeologicalSpace X] : Type _ :=
  DifferentialForm k X ℝ

section Defs

variable {k : ℕ} {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace DifferentialForm

/-- Two differential `k`-forms are equal if and only if their plot evaluations agree at every
point `z : 𝔼ⁿ` and tuple of tangent vectors `v : Fin k → 𝔼ⁿ`. -/
theorem ext_apply {α₁ α₂ : DifferentialForm k X V}
    (h : ∀ {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) (z : 𝔼ⁿ) (v : Fin k → 𝔼ⁿ),
      α₁.evalPlot p hp z v = α₂.evalPlot p hp z v) :
    α₁ = α₂ := by
  ext n p hp z v
  exact h p hp z v

/-- Congruence of `evalPlot` under equality of plots. -/
theorem evalPlot_congr (α : DifferentialForm k X V) {n : ℕ} {p₁ p₂ : 𝔼ⁿ → X}
    {hp₁ : IsPlot p₁} {hp₂ : IsPlot p₂} (h : p₁ = p₂) :
    α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂ := by
  subst h
  rfl

/-- Pointwise evaluation of `evalPlot_reparam` on a tuple of vectors `v : Fin k → 𝔼ᵐ`. -/
theorem evalPlot_reparam_apply (α : DifferentialForm k X V) {m n : ℕ}
    (p : 𝔼ⁿ → X) (hp : IsPlot p) (f : 𝔼ᵐ → 𝔼ⁿ) (hf : ContDiff ℝ ∞ f)
    (z : 𝔼ᵐ) (v : Fin k → 𝔼ᵐ) :
    α.evalPlot (p ∘ f) (isPlot_reparam hp hf) z v =
      α.evalPlot p hp (f z) (fderiv ℝ f z ∘ v) := by
  rw [α.evalPlot_reparam p hp f hf z, ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-! ### 2. Vector space structure, local determination, constant plots, and pullback -/

/-- The zero differential `k`-form on `X`. -/
instance instZero : Zero (DifferentialForm k X V) where
  zero :=
    { evalPlot := fun _ _ ↦ 0
      contDiff_evalPlot := fun _ _ ↦ contDiff_const
      evalPlot_reparam := fun _ _ _ _ _ ↦ by ext; simp }

/-- Plotwise evaluation of the zero differential `k`-form vanishes. -/
@[simp, grind =]
theorem zero_evalPlot {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (0 : DifferentialForm k X V).evalPlot p hp = 0 :=
  rfl

/-- Plotwise addition of differential `k`-forms on `X`. -/
instance instAdd : Add (DifferentialForm k X V) where
  add α₁ α₂ :=
    { evalPlot := fun p hp ↦ α₁.evalPlot p hp + α₂.evalPlot p hp
      contDiff_evalPlot := fun p hp ↦ (α₁.contDiff_evalPlot p hp).add (α₂.contDiff_evalPlot p hp)
      evalPlot_reparam := fun p hp f hf z ↦ by
        ext v
        simp [α₁.evalPlot_reparam p hp f hf z, α₂.evalPlot_reparam p hp f hf z] }

/-- Plotwise evaluation of the sum of two differential `k`-forms. -/
@[simp, grind =]
theorem add_evalPlot (α₁ α₂ : DifferentialForm k X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (α₁ + α₂).evalPlot p hp = α₁.evalPlot p hp + α₂.evalPlot p hp :=
  rfl

/-- Plotwise negation of differential `k`-forms on `X`. -/
instance instNeg : Neg (DifferentialForm k X V) where
  neg α :=
    { evalPlot := fun p hp ↦ -α.evalPlot p hp
      contDiff_evalPlot := fun p hp ↦ (α.contDiff_evalPlot p hp).neg
      evalPlot_reparam := fun p hp f hf z ↦ by
        ext v
        simp [α.evalPlot_reparam p hp f hf z] }

/-- Plotwise evaluation of the negation of a differential `k`-form. -/
@[simp, grind =]
theorem neg_evalPlot (α : DifferentialForm k X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (-α).evalPlot p hp = -α.evalPlot p hp :=
  rfl

/-- Plotwise subtraction of differential `k`-forms on `X`. -/
instance instSub : Sub (DifferentialForm k X V) where
  sub α₁ α₂ :=
    { evalPlot := fun p hp ↦ α₁.evalPlot p hp - α₂.evalPlot p hp
      contDiff_evalPlot := fun p hp ↦ (α₁.contDiff_evalPlot p hp).sub (α₂.contDiff_evalPlot p hp)
      evalPlot_reparam := fun p hp f hf z ↦ by
        ext v
        simp [α₁.evalPlot_reparam p hp f hf z, α₂.evalPlot_reparam p hp f hf z] }

/-- Plotwise evaluation of the difference of two differential `k`-forms. -/
@[simp, grind =]
theorem sub_evalPlot (α₁ α₂ : DifferentialForm k X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (α₁ - α₂).evalPlot p hp = α₁.evalPlot p hp - α₂.evalPlot p hp :=
  rfl

/-- Plotwise scalar multiplication of differential `k`-forms by a scalar `c : R`. -/
instance instSMul {R : Type*} [Monoid R] [DistribMulAction R V] [ContinuousConstSMul R V]
    [SMulCommClass ℝ R V] : SMul R (DifferentialForm k X V) where
  smul c α :=
    { evalPlot := fun p hp ↦ c • α.evalPlot p hp
      contDiff_evalPlot := fun p hp ↦ (α.contDiff_evalPlot p hp).const_smul c
      evalPlot_reparam := fun p hp f hf z ↦ by
        ext v
        simp [α.evalPlot_reparam p hp f hf z] }

/-- Plotwise evaluation of a scalar multiple of a differential `k`-form. -/
@[simp, grind =]
theorem smul_evalPlot {R : Type*} [Monoid R] [DistribMulAction R V] [ContinuousConstSMul R V]
    [SMulCommClass ℝ R V] (c : R) (α : DifferentialForm k X V)
    {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (c • α).evalPlot p hp = c • α.evalPlot p hp :=
  rfl

/-- Differential `k`-forms on `X` with values in `V` form an additive commutative group. -/
instance instAddCommGroup : AddCommGroup (DifferentialForm k X V) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Differential `k`-forms on `X` with values in `V` form a real vector space. -/
instance instModule : Module ℝ (DifferentialForm k X V) where
  one_smul _ := by ext; exact one_smul ℝ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℝ _

@[simp]
private lemma compContinuousLinearMap_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E [⋀^Fin k]→L[ℝ] V) :
    η.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = η :=
  rfl

private lemma fderiv_univBall_comp_symm {n : ℕ} (z : 𝔼ⁿ) {r : ℝ} (hr : 0 < r)
    {w : 𝔼ⁿ} (hw : w ∈ Metric.ball z r) :
    (fderiv ℝ (OpenPartialHomeomorph.univBall z r)
      ((OpenPartialHomeomorph.univBall z r).symm w)).comp
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm w) =
      ContinuousLinearMap.id ℝ 𝔼ⁿ := by
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hwt : w ∈ φ.target := htarget ▸ hw
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm w) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ φ).differentiable
      (by simp) (φ.symm w)
  have hsymm_diff : DifferentiableAt ℝ φ.symm w :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ.symm (Metric.ball z r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [φ.open_target.mem_nhds hwt] with y hy
    exact φ.right_inv hy
  rw [← fderiv_comp w hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]

private lemma evalPlot_comp_univBall_symm (α : DifferentialForm k X V) {n : ℕ}
    (p : 𝔼ⁿ → X) (hp : IsPlot p) (z : 𝔼ⁿ) {r : ℝ} (hr : 0 < r)
    {w : 𝔼ⁿ} (hw : w ∈ Metric.ball z r) :
    (α.evalPlot (p ∘ OpenPartialHomeomorph.univBall z r)
      (isPlot_reparam hp OpenPartialHomeomorph.contDiff_univBall)
      ((OpenPartialHomeomorph.univBall z r).symm w)).compContinuousLinearMap
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm w) =
      α.evalPlot p hp w := by
  have hwt : w ∈ (OpenPartialHomeomorph.univBall z r).target :=
    (OpenPartialHomeomorph.univBall_target z hr).symm ▸ hw
  rw [α.evalPlot_reparam p hp (OpenPartialHomeomorph.univBall z r)
      OpenPartialHomeomorph.contDiff_univBall ((OpenPartialHomeomorph.univBall z r).symm w),
    ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    (OpenPartialHomeomorph.univBall z r).right_inv hwt,
    fderiv_univBall_comp_symm z hr hw, compContinuousLinearMap_id]

/-- **Local determination of plot values**: if two plots `p, q : 𝔼ⁿ → X` agree on an open
neighborhood `u` of `z : 𝔼ⁿ`, then `α.evalPlot p hp z = α.evalPlot q hq z`. -/
theorem evalPlot_eq_of_eqOn (α : DifferentialForm k X V) {n : ℕ} {p q : 𝔼ⁿ → X}
    (hp : IsPlot p) (hq : IsPlot q) {u : Set 𝔼ⁿ} (hu : IsOpen u) {z : 𝔼ⁿ} (hz : z ∈ u)
    (hpq : EqOn p q u) :
    α.evalPlot p hp z = α.evalPlot q hq z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu z hz
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hpq_φ : p ∘ φ = q ∘ φ := by
    ext y
    exact hpq (hball (htarget ▸ φ.map_source (by simp [φ])))
  have hz_ball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  rw [← α.evalPlot_comp_univBall_symm p hp z hr hz_ball,
    ← α.evalPlot_comp_univBall_symm q hq z hr hz_ball,
    α.evalPlot_congr hpq_φ]

/-- Filter-eventual variant of local determination: if two plots `p, q : 𝔼ⁿ → X` satisfy
`p =ᶠ[𝓝 z] q`, then `α.evalPlot p hp z = α.evalPlot q hq z`. -/
theorem evalPlot_eq_of_eventuallyEq (α : DifferentialForm k X V) {n : ℕ} {p q : 𝔼ⁿ → X}
    (hp : IsPlot p) (hq : IsPlot q) {z : 𝔼ⁿ} (hpq : p =ᶠ[𝓝 z] q) :
    α.evalPlot p hp z = α.evalPlot q hq z := by
  obtain ⟨u, hu_sub, hu_open, hz⟩ := mem_nhds_iff.mp hpq
  exact α.evalPlot_eq_of_eqOn hp hq hu_open hz hu_sub

/-- **Vanishing on constant plots in positive degree**: if `0 < k`, then every differential `k`-form
vanishes on every constant plot `fun _ ↦ x`. -/
theorem evalPlot_const_of_pos (α : DifferentialForm k X V) (hk : 0 < k) {n : ℕ} (x : X) (z : 𝔼ⁿ) :
    α.evalPlot (fun _ ↦ x) isPlot_const z = 0 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hconst : ((fun _ : 𝔼ⁿ ↦ x) ∘ fun _ : 𝔼ⁿ ↦ (0 : 𝔼ⁿ)) = fun _ : 𝔼ⁿ ↦ x := rfl
  have hrep := α.evalPlot_reparam (fun _ : 𝔼ⁿ ↦ x) isPlot_const (fun _ : 𝔼ⁿ ↦ (0 : 𝔼ⁿ))
    contDiff_const z
  rw [α.evalPlot_congr (hp₂ := isPlot_const) hconst] at hrep
  ext v
  rw [hrep, ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_const_apply (0 : 𝔼ⁿ)]
  have hzero : ((0 : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) ∘ v) = 0 := rfl
  rw [hzero, ContinuousAlternatingMap.map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- Every differential `(k + 1)`-form vanishes on constant plots. -/
@[simp]
theorem evalPlot_const_succ (α : DifferentialForm (k + 1) X V) {n : ℕ} (x : X) (z : 𝔼ⁿ) :
    α.evalPlot (fun _ ↦ x) isPlot_const z = 0 :=
  α.evalPlot_const_of_pos (Nat.succ_pos k) x z

end DifferentialForm

end Defs

/-! ### Contravariant pullback along smooth maps -/

section Pullback

variable {k : ℕ} {X Y Z V : Type*}
  [DiffeologicalSpace X] [DiffeologicalSpace Y] [DiffeologicalSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace DifferentialForm

/-- Contravariant $\mathbb{R}$-linear pullback $f^* : \Omega^k(Y; V) \to \Omega^k(X; V)$ of
differential $k$-forms along a smooth map $f : X \to Y$. -/
def pullback {f : X → Y} (hf : DSmooth f) :
    DifferentialForm k Y V →ₗ[ℝ] DifferentialForm k X V where
  toFun α :=
    { evalPlot := fun p hp ↦ α.evalPlot (f ∘ p) (hp.dSmooth_comp hf)
      contDiff_evalPlot := fun p hp ↦ α.contDiff_evalPlot (f ∘ p) (hp.dSmooth_comp hf)
      evalPlot_reparam := fun p hp g hg z ↦
        α.evalPlot_reparam (f ∘ p) (hp.dSmooth_comp hf) g hg z }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Plotwise evaluation of the pullback `pullback hf α` along a smooth map `f`. -/
@[simp, grind =]
theorem pullback_evalPlot {f : X → Y} (hf : DSmooth f) (α : DifferentialForm k Y V)
    {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (pullback hf α).evalPlot p hp = α.evalPlot (f ∘ p) (hp.dSmooth_comp hf) :=
  rfl

/-- Pullback along the identity smooth map is the identity linear map. -/
@[simp]
theorem pullback_id :
    pullback (k := k) (V := V) (dSmooth_id (X := X)) = LinearMap.id := by
  ext α n p hp z v
  rfl

/-- Pointwise form of `pullback_id`. -/
theorem pullback_id_apply (α : DifferentialForm k X V) :
    pullback dSmooth_id α = α := by
  rfl

/-- Contravariant functoriality of pullback: $(g \circ f)^* = f^* \circ g^*$. -/
theorem pullback_comp {f : X → Y} {g : Y → Z} (hf : DSmooth f) (hg : DSmooth g) :
    pullback (k := k) (V := V) (hg.comp hf) = (pullback hf).comp (pullback hg) := by
  ext α n p hp z v
  rfl

/-- Pointwise form of `pullback_comp`. -/
theorem pullback_comp_apply {f : X → Y} {g : Y → Z} (hf : DSmooth f) (hg : DSmooth g)
    (α : DifferentialForm k Z V) :
    pullback (hg.comp hf) α = pullback hf (pullback hg α) :=
  rfl

end DifferentialForm

end Pullback

/-! ### 3. Cartesian `k`-forms on `𝔼ⁿ` -/

section Cartesian

namespace DifferentialForm

section OfCartesian

variable {n k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Construct a differential `k`-form on `𝔼ⁿ` from a classical smooth `k`-form
`α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V` by pulling back `α` along each plot `p : 𝔼ᵐ → 𝔼ⁿ`. -/
def ofCartesianContDiff {α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V} (hα : ContDiff ℝ ∞ α) :
    DifferentialForm k 𝔼ⁿ V where
  evalPlot p _ z := (α (p z)).compContinuousLinearMap (fderiv ℝ p z)
  contDiff_evalPlot p hp := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact ((hp.contDiff.of_le
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt).differentialForm_pullback
      (hα.contDiffAt (x := p z))
  evalPlot_reparam p hp f hf z := by
    have hp_diff : DifferentiableAt ℝ p (f z) :=
      hp.contDiff.differentiable (by simp) (f z)
    have hf_diff : DifferentiableAt ℝ f z :=
      hf.differentiable (by simp) z
    rw [Function.comp_apply, fderiv_comp z hp_diff hf_diff,
      ← ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap]

/-- Definitional formula for `(ofCartesianContDiff hα).evalPlot p hp`. -/
theorem ofCartesianContDiff_def {α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V} (hα : ContDiff ℝ ∞ α)
    {m : ℕ} (p : 𝔼ᵐ → 𝔼ⁿ) (hp : IsPlot p) :
    (ofCartesianContDiff hα).evalPlot p hp =
      fun z ↦ (α (p z)).compContinuousLinearMap (fderiv ℝ p z) := rfl

/-- Pointwise plot evaluation of `ofCartesianContDiff hα` pulls back `α` by `fderiv ℝ p z`. -/
@[simp, grind =]
theorem ofCartesianContDiff_evalPlot {α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V} (hα : ContDiff ℝ ∞ α)
    {m : ℕ} (p : 𝔼ᵐ → 𝔼ⁿ) (hp : IsPlot p) (z : 𝔼ᵐ) :
    (ofCartesianContDiff hα).evalPlot p hp z =
      (α (p z)).compContinuousLinearMap (fderiv ℝ p z) :=
  rfl

/-- Evaluating `ofCartesianContDiff hα` on the identity plot recovers `α`. -/
@[simp]
theorem ofCartesianContDiff_evalPlot_id {α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V} (hα : ContDiff ℝ ∞ α) :
    (ofCartesianContDiff hα).evalPlot id isPlot_id = α := by
  ext z v
  simp [ofCartesianContDiff_evalPlot, fderiv_id]

end OfCartesian

/-- **Identification of Cartesian `k`-forms**: evaluation at the universal identity plot
`id : 𝔼ⁿ → 𝔼ⁿ` defines a canonical `ℝ`-linear equivalence between diffeological `k`-forms on `𝔼ⁿ`
and classical smooth `k`-forms `C^∞(𝔼ⁿ, Λ^k(𝔼ⁿ, V))`. -/
def cartesianLinearEquiv (n k : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    DifferentialForm k 𝔼ⁿ V ≃ₗ[ℝ]
      C^∞⟮𝓘(ℝ, 𝔼ⁿ), 𝔼ⁿ; 𝓘(ℝ, 𝔼ⁿ [⋀^Fin k]→L[ℝ] V), 𝔼ⁿ [⋀^Fin k]→L[ℝ] V⟯ where
  toFun α :=
    ⟨α.evalPlot id isPlot_id, contMDiff_iff_contDiff.mpr (α.contDiff_evalPlot id isPlot_id)⟩
  invFun η := ofCartesianContDiff (contMDiff_iff_contDiff.mp η.contMDiff)
  left_inv α := by
    ext m p hp z v
    have hid : id ∘ p = p := rfl
    have hrep := α.evalPlot_reparam id isPlot_id p hp.contDiff z
    rw [α.evalPlot_congr (hp₂ := hp) hid] at hrep
    exact hrep.symm ▸ rfl
  right_inv η := by
    ext z v
    simp [ofCartesianContDiff_evalPlot_id]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section CartesianSimp

variable {n k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Underlying function of `cartesianLinearEquiv n k V α`. -/
theorem cartesianLinearEquiv_def (α : DifferentialForm k 𝔼ⁿ V) :
    ⇑(cartesianLinearEquiv n k V α) = α.evalPlot id isPlot_id :=
  rfl

/-- Applying `cartesianLinearEquiv n k V α` at `z` evaluates `α` on the identity plot at `z`. -/
@[simp, grind =]
theorem cartesianLinearEquiv_apply (α : DifferentialForm k 𝔼ⁿ V) (z : 𝔼ⁿ) :
    cartesianLinearEquiv n k V α z = α.evalPlot id isPlot_id z :=
  rfl

/-- Plotwise evaluation of `(cartesianLinearEquiv n k V).symm η`. -/
@[simp, grind =]
theorem cartesianLinearEquiv_symm_evalPlot
    (η : C^∞⟮𝓘(ℝ, 𝔼ⁿ), 𝔼ⁿ; 𝓘(ℝ, 𝔼ⁿ [⋀^Fin k]→L[ℝ] V), 𝔼ⁿ [⋀^Fin k]→L[ℝ] V⟯)
    {m : ℕ} (p : 𝔼ᵐ → 𝔼ⁿ) (hp : IsPlot p) (z : 𝔼ᵐ) :
    ((cartesianLinearEquiv n k V).symm η).evalPlot p hp z =
      (η (p z)).compContinuousLinearMap (fderiv ℝ p z) :=
  rfl

/-- Evaluating `cartesianLinearEquiv` on `ofCartesianContDiff hα` recovers `α`. -/
theorem cartesianLinearEquiv_ofCartesianContDiff
    {α : 𝔼ⁿ → 𝔼ⁿ [⋀^Fin k]→L[ℝ] V} (hα : ContDiff ℝ ∞ α) (z : 𝔼ⁿ) :
    cartesianLinearEquiv n k V (ofCartesianContDiff hα) z = α z := by
  simp [cartesianLinearEquiv_apply]

end CartesianSimp

end DifferentialForm

end Cartesian

/-! ### 4. Subduction descent theorem for differential forms -/

section SubductionDescent

variable {k : ℕ} {X Q V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace DifferentialForm

private lemma evalPlot_reparam_univBall_symm_comp {m n : ℕ}
    (α : DifferentialForm k X V) {pHat : 𝔼ⁿ → X} (hpHat : IsPlot pHat)
    {z₀ : 𝔼ⁿ} {r₀ : ℝ} {w : 𝔼ᵐ} {r : ℝ} (hr : 0 < r)
    {h : 𝔼ᵐ → 𝔼ⁿ} (hh : ContDiff ℝ ∞ h) (hhw : h w ∈ Metric.ball z₀ r₀)
    (hmaps : ∀ y, h (OpenPartialHomeomorph.univBall w r y) ∈ Metric.ball z₀ r₀) :
    (α.evalPlot
      (pHat ∘ ((OpenPartialHomeomorph.univBall z₀ r₀).symm ∘
        (h ∘ OpenPartialHomeomorph.univBall w r)))
      (isPlot_reparam hpHat
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
          (hh.comp OpenPartialHomeomorph.contDiff_univBall) hmaps))
      ((OpenPartialHomeomorph.univBall w r).symm w)).compContinuousLinearMap
      (fderiv ℝ (OpenPartialHomeomorph.univBall w r).symm w) =
    (α.evalPlot pHat hpHat
      ((OpenPartialHomeomorph.univBall z₀ r₀).symm (h w))).compContinuousLinearMap
      ((fderiv ℝ (OpenPartialHomeomorph.univBall z₀ r₀).symm (h w)).comp (fderiv ℝ h w)) := by
  let φw := OpenPartialHomeomorph.univBall w r
  let φ₀ := OpenPartialHomeomorph.univBall z₀ r₀
  have hw_ball : w ∈ Metric.ball w r := Metric.mem_ball_self hr
  have hwt : w ∈ φw.target := (OpenPartialHomeomorph.univBall_target w hr).symm ▸ hw_ball
  have hright : φw (φw.symm w) = w := φw.right_inv hwt
  have hg : ContDiff ℝ ∞ (φ₀.symm ∘ (h ∘ φw)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
      (hh.comp OpenPartialHomeomorph.contDiff_univBall) hmaps
  have hφw_diff : DifferentiableAt ℝ φw (φw.symm w) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ φw).differentiable
      (by simp) (φw.symm w)
  have hh_diff : DifferentiableAt ℝ h (φw (φw.symm w)) :=
    hh.differentiable (by simp) (φw (φw.symm w))
  have hsymm₀_diff : DifferentiableAt ℝ φ₀.symm (h (φw (φw.symm w))) := by
    rw [hright]
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ₀.symm (Metric.ball z₀ r₀)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hhw)).differentiableAt (by simp)
  rw [α.evalPlot_reparam pHat hpHat (φ₀.symm ∘ (h ∘ φw)) hg (φw.symm w),
    fderiv_comp (φw.symm w) hsymm₀_diff (hh_diff.comp (φw.symm w) hφw_diff),
    fderiv_comp (φw.symm w) hh_diff hφw_diff]
  simp only [Function.comp_apply, hright]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc _ (fderiv ℝ φw (φw.symm w)) (fderiv ℝ φw.symm w),
    fderiv_univBall_comp_symm w hr hw_ball, ContinuousLinearMap.comp_id]

/-- Agreement of two local ball lifts on the intersection of their balls. -/
private lemma descLocalForm_eq_on_inter {q : X → Q} {α : DifferentialForm k X V}
    (hα : ∀ {m : ℕ} (p₁ p₂ : 𝔼ᵐ → X) (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂),
      q ∘ p₁ = q ∘ p₂ → α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂)
    {n : ℕ} {p : 𝔼ⁿ → Q} {z₁ z₂ : 𝔼ⁿ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {pHat₁ pHat₂ : 𝔼ⁿ → X} (hpHat₁ : IsPlot pHat₁) (hpHat₂ : IsPlot pHat₂)
    (hqp₁ : q ∘ pHat₁ = p ∘ OpenPartialHomeomorph.univBall z₁ r₁)
    (hqp₂ : q ∘ pHat₂ = p ∘ OpenPartialHomeomorph.univBall z₂ r₂)
    {w : 𝔼ⁿ} (hw₁ : w ∈ Metric.ball z₁ r₁) (hw₂ : w ∈ Metric.ball z₂ r₂) :
    (α.evalPlot pHat₁ hpHat₁
        ((OpenPartialHomeomorph.univBall z₁ r₁).symm w)).compContinuousLinearMap
        (fderiv ℝ (OpenPartialHomeomorph.univBall z₁ r₁).symm w) =
      (α.evalPlot pHat₂ hpHat₂
        ((OpenPartialHomeomorph.univBall z₂ r₂).symm w)).compContinuousLinearMap
        (fderiv ℝ (OpenPartialHomeomorph.univBall z₂ r₂).symm w) := by
  have hinter : IsOpen (Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hinter w ⟨hw₁, hw₂⟩
  let φw := OpenPartialHomeomorph.univBall w r
  let φ₁ := OpenPartialHomeomorph.univBall z₁ r₁
  let φ₂ := OpenPartialHomeomorph.univBall z₂ r₂
  have htarget_w : φw.target = Metric.ball w r := OpenPartialHomeomorph.univBall_target w hr
  have hφw₁ : ∀ y, φw y ∈ Metric.ball z₁ r₁ := fun y ↦
    (hball (htarget_w ▸ φw.map_source (by simp [φw]))).1
  have hφw₂ : ∀ y, φw y ∈ Metric.ball z₂ r₂ := fun y ↦
    (hball (htarget_w ▸ φw.map_source (by simp [φw]))).2
  have hg₁ : ContDiff ℝ ∞ (φ₁.symm ∘ (id ∘ φw)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
      (contDiff_id.comp OpenPartialHomeomorph.contDiff_univBall) hφw₁
  have hg₂ : ContDiff ℝ ∞ (φ₂.symm ∘ (id ∘ φw)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
      (contDiff_id.comp OpenPartialHomeomorph.contDiff_univBall) hφw₂
  have hq₁₂ : q ∘ (pHat₁ ∘ (φ₁.symm ∘ (id ∘ φw))) = q ∘ (pHat₂ ∘ (φ₂.symm ∘ (id ∘ φw))) := by
    ext y
    have hy₁ : φw y ∈ φ₁.target := (OpenPartialHomeomorph.univBall_target z₁ hr₁).symm ▸ hφw₁ y
    have hy₂ : φw y ∈ φ₂.target := (OpenPartialHomeomorph.univBall_target z₂ hr₂).symm ▸ hφw₂ y
    have h₁ := congr_fun hqp₁ (φ₁.symm (φw y))
    have h₂ := congr_fun hqp₂ (φ₂.symm (φw y))
    simp only [Function.comp_apply] at h₁ h₂
    change q (pHat₁ (φ₁.symm (φw y))) = q (pHat₂ (φ₂.symm (φw y)))
    rw [h₁, h₂]
    exact congr_arg p ((φ₁.right_inv hy₁).trans (φ₂.right_inv hy₂).symm)
  have hα_eq := congr_fun (hα _ _ (isPlot_reparam hpHat₁ hg₁) (isPlot_reparam hpHat₂ hg₂) hq₁₂)
    (φw.symm w)
  have hlhs := evalPlot_reparam_univBall_symm_comp α hpHat₁ hr contDiff_id hw₁ hφw₁
  have hrhs := evalPlot_reparam_univBall_symm_comp α hpHat₂ hr contDiff_id hw₂ hφw₂
  simp only [id_eq, fderiv_id, ContinuousLinearMap.comp_id] at hlhs hrhs
  rw [← hlhs, ← hrhs, hα_eq]

variable [DiffeologicalSpace Q]

/-- Given a subduction `q : X → Q`, a plot `p : 𝔼ⁿ → Q`, and a point `z : 𝔼ⁿ`, there exist a
positive radius `r > 0` and a global plot `p̂ : 𝔼ⁿ → X` such that
`q ∘ p̂ = p ∘ OpenPartialHomeomorph.univBall z r` on `𝔼ⁿ`. -/
private lemma exists_univBall_lift_of_isSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) {n : ℕ} {p : 𝔼ⁿ → Q} (hp : IsPlot p) (z : 𝔼ⁿ) :
    ∃ (r : ℝ) (_ : 0 < r) (pHat : 𝔼ⁿ → X) (_ : IsPlot pHat),
      q ∘ pHat = p ∘ OpenPartialHomeomorph.univBall z r := by
  obtain ⟨v, hv, hzv, -, lift, hlift, hqlift⟩ :=
    TauCeti.Diffeology.locallyLifts_iff.mp (hq.locallyLifts hp) z (mem_univ z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hv z hzv
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hφv : MapsTo φ univ v := fun y _ ↦
    hball (htarget ▸ φ.map_source (by simp [φ]))
  refine ⟨r, hr, lift ∘ φ, hlift.isPlot_comp hφv OpenPartialHomeomorph.contDiff_univBall, ?_⟩
  ext y
  exact hqlift (hφv (mem_univ y))

/-- **Subduction descent (part (a), injectivity)**: pullback
$q^* : \Omega^k(Q; V) \to \Omega^k(X; V)$ along any subduction $q : X \to Q$ is injective. -/
theorem pullback_injective_of_isSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) :
    Function.Injective (pullback (k := k) (V := V) hq.dSmooth) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro β hβ
  rw [LinearMap.mem_ker] at hβ
  ext n p hp z v
  obtain ⟨r, hr, pHat, hpHat, hqp⟩ := exists_univBall_lift_of_isSubduction hq hp z
  have hz_ball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hpull : (pullback hq.dSmooth β).evalPlot pHat hpHat = 0 := by
    rw [hβ, zero_evalPlot]
  rw [← β.evalPlot_comp_univBall_symm p hp z hr hz_ball,
    ← β.evalPlot_congr (hp₁ := hpHat.dSmooth_comp hq.dSmooth) hqp,
    ← pullback_evalPlot hq.dSmooth β pHat hpHat, hpull]
  simp

/-- Descended differential `k`-form on `Q` constructed from a subduction-invariant `k`-form `α`
on `X`. -/
private def descendOfIsSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) (α : DifferentialForm k X V)
    (hα : ∀ {m : ℕ} (p₁ p₂ : 𝔼ᵐ → X) (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂),
      q ∘ p₁ = q ∘ p₂ → α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂) :
    DifferentialForm k Q V where
  evalPlot {n} p hp z :=
    let h := exists_univBall_lift_of_isSubduction hq hp z
    let r := h.choose
    let pHat := h.choose_spec.2.choose
    let hpHat := h.choose_spec.2.choose_spec.1
    (α.evalPlot pHat hpHat ((OpenPartialHomeomorph.univBall z r).symm z)).compContinuousLinearMap
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm z)
  contDiff_evalPlot {n} p hp := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    obtain ⟨r₀, hr₀, pHat₀, hpHat₀, hqp₀⟩ := exists_univBall_lift_of_isSubduction hq hp z₀
    let φ₀ := OpenPartialHomeomorph.univBall z₀ r₀
    have hlocal_smooth : ContDiffAt ℝ ∞
        (fun w ↦ (α.evalPlot pHat₀ hpHat₀ (φ₀.symm w)).compContinuousLinearMap
          (fderiv ℝ φ₀.symm w)) z₀ := by
      have hsymm_smooth : ContDiffAt ℝ ((∞ : WithTop ℕ∞) + 1) φ₀.symm z₀ :=
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
          ContDiffOn ℝ ∞ φ₀.symm (Metric.ball z₀ r₀)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).of_le
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
      exact hsymm_smooth.differentialForm_pullback
        ((α.contDiff_evalPlot pHat₀ hpHat₀).contDiffAt (x := φ₀.symm z₀))
    refine hlocal_smooth.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with w hw
    let hw_lift := exists_univBall_lift_of_isSubduction hq hp w
    exact descLocalForm_eq_on_inter hα hw_lift.choose_spec.1 hr₀
      hw_lift.choose_spec.2.choose_spec.1 hpHat₀
      hw_lift.choose_spec.2.choose_spec.2 hqp₀
      (Metric.mem_ball_self hw_lift.choose_spec.1) hw
  evalPlot_reparam {m n} p hp f hf z := by
    let hz_lift := exists_univBall_lift_of_isSubduction hq (isPlot_reparam hp hf) z
    let r₁ := hz_lift.choose
    have hr₁ : 0 < r₁ := hz_lift.choose_spec.1
    let pHat₁ := hz_lift.choose_spec.2.choose
    have hpHat₁ : IsPlot pHat₁ := hz_lift.choose_spec.2.choose_spec.1
    have hqp₁ : q ∘ pHat₁ = (p ∘ f) ∘ OpenPartialHomeomorph.univBall z r₁ :=
      hz_lift.choose_spec.2.choose_spec.2
    let hfz_lift := exists_univBall_lift_of_isSubduction hq hp (f z)
    let r₂ := hfz_lift.choose
    have hr₂ : 0 < r₂ := hfz_lift.choose_spec.1
    let pHat₂ := hfz_lift.choose_spec.2.choose
    have hpHat₂ : IsPlot pHat₂ := hfz_lift.choose_spec.2.choose_spec.1
    have hqp₂ : q ∘ pHat₂ = p ∘ OpenPartialHomeomorph.univBall (f z) r₂ :=
      hfz_lift.choose_spec.2.choose_spec.2
    let φ₁ := OpenPartialHomeomorph.univBall z r₁
    let φ₂ := OpenPartialHomeomorph.univBall (f z) r₂
    have hpre : IsOpen ((f ∘ φ₁) ⁻¹' Metric.ball (f z) r₂) :=
      Metric.isOpen_ball.preimage
        (hf.continuous.comp (OpenPartialHomeomorph.continuous_univBall z r₁))
    have hzero_mem : (0 : 𝔼ᵐ) ∈ (f ∘ φ₁) ⁻¹' Metric.ball (f z) r₂ := by
      simp [φ₁, Metric.mem_ball_self hr₂]
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre 0 hzero_mem
    let ψ := OpenPartialHomeomorph.univBall (0 : 𝔼ᵐ) δ
    have hψ_target : ψ.target = Metric.ball (0 : 𝔼ᵐ) δ :=
      OpenPartialHomeomorph.univBall_target 0 hδ
    have hψ_maps : ∀ y, (f ∘ φ₁) (ψ y) ∈ Metric.ball (f z) r₂ := fun y ↦
      hδ_sub (hψ_target ▸ ψ.map_source (by simp [ψ]))
    have hfφ₁ : ContDiff ℝ ∞ (f ∘ φ₁) :=
      hf.comp OpenPartialHomeomorph.contDiff_univBall
    have hg : ContDiff ℝ ∞ (φ₂.symm ∘ ((f ∘ φ₁) ∘ ψ)) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
        (hfφ₁.comp OpenPartialHomeomorph.contDiff_univBall) hψ_maps
    have hq_eq : q ∘ (pHat₁ ∘ ψ) = q ∘ (pHat₂ ∘ (φ₂.symm ∘ ((f ∘ φ₁) ∘ ψ))) := by
      ext y
      have hy₂ : (f ∘ φ₁) (ψ y) ∈ φ₂.target :=
        (OpenPartialHomeomorph.univBall_target (f z) hr₂).symm ▸ hψ_maps y
      have h₁ := congr_fun hqp₁ (ψ y)
      have h₂ := congr_fun hqp₂ (φ₂.symm ((f ∘ φ₁) (ψ y)))
      simp only [Function.comp_apply] at h₁ h₂
      change q (pHat₁ (ψ y)) = q (pHat₂ (φ₂.symm (f (φ₁ (ψ y)))))
      rw [h₁, h₂]
      exact congr_arg p (φ₂.right_inv hy₂).symm
    have hzero_ball : (0 : 𝔼ᵐ) ∈ Metric.ball (0 : 𝔼ᵐ) δ := Metric.mem_ball_self hδ
    have hφ₁_symm_z : φ₁.symm z = 0 := OpenPartialHomeomorph.univBall_symm_apply_center z r₁
    have hφ₁_zero : φ₁ 0 = z := OpenPartialHomeomorph.univBall_apply_zero z r₁
    have hφ₁_diff : DifferentiableAt ℝ φ₁ 0 :=
      (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ φ₁).differentiable (by simp) 0
    have hf_diff : DifferentiableAt ℝ f (φ₁ 0) :=
      hf.differentiable (by simp) (φ₁ 0)
    have hα_zero : α.evalPlot pHat₁ hpHat₁ 0 =
        (α.evalPlot pHat₂ hpHat₂ (φ₂.symm (f z))).compContinuousLinearMap
          ((fderiv ℝ φ₂.symm (f z)).comp ((fderiv ℝ f z).comp (fderiv ℝ φ₁ 0))) := by
      have hstep := α.evalPlot_comp_univBall_symm pHat₁ hpHat₁ 0 hδ hzero_ball
      have hrhs := evalPlot_reparam_univBall_symm_comp
        (z₀ := f z) (r₀ := r₂) α hpHat₂ hδ hfφ₁ hzero_mem hψ_maps
      rw [← hstep, hα (pHat₁ ∘ ψ) (pHat₂ ∘ (φ₂.symm ∘ ((f ∘ φ₁) ∘ ψ))) _
        (isPlot_reparam hpHat₂ hg) hq_eq, hrhs]
      rw [fderiv_comp (0 : 𝔼ᵐ) hf_diff hφ₁_diff]
      simp only [Function.comp_apply, hφ₁_zero]
      rfl
    change (α.evalPlot pHat₁ hpHat₁ (φ₁.symm z)).compContinuousLinearMap (fderiv ℝ φ₁.symm z) =
      ((α.evalPlot pHat₂ hpHat₂ (φ₂.symm (f z))).compContinuousLinearMap
        (fderiv ℝ φ₂.symm (f z))).compContinuousLinearMap (fderiv ℝ f z)
    rw [hφ₁_symm_z, hα_zero,
      ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    have hφ₁_inv : (fderiv ℝ φ₁ 0).comp (fderiv ℝ φ₁.symm z) = ContinuousLinearMap.id ℝ 𝔼ᵐ := by
      simpa [φ₁, hφ₁_symm_z] using fderiv_univBall_comp_symm z hr₁ (Metric.mem_ball_self hr₁)
    rw [hφ₁_inv, ContinuousLinearMap.comp_id]

private lemma pullback_descendOfIsSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) (α : DifferentialForm k X V)
    (hα : ∀ {m : ℕ} (p₁ p₂ : 𝔼ᵐ → X) (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂),
      q ∘ p₁ = q ∘ p₂ → α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂) :
    pullback hq.dSmooth (descendOfIsSubduction hq α hα) = α := by
  ext n p hp z v
  rw [pullback_evalPlot]
  let hz_lift := exists_univBall_lift_of_isSubduction hq (hp.dSmooth_comp hq.dSmooth) z
  let r := hz_lift.choose
  have hr : 0 < r := hz_lift.choose_spec.1
  let pHat := hz_lift.choose_spec.2.choose
  have hpHat : IsPlot pHat := hz_lift.choose_spec.2.choose_spec.1
  have hqp : q ∘ pHat = (q ∘ p) ∘ OpenPartialHomeomorph.univBall z r :=
    hz_lift.choose_spec.2.choose_spec.2
  let φ := OpenPartialHomeomorph.univBall z r
  have hz_ball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hdesc_eq : (descendOfIsSubduction hq α hα).evalPlot (q ∘ p) (hp.dSmooth_comp hq.dSmooth) z =
      (α.evalPlot pHat hpHat (φ.symm z)).compContinuousLinearMap (fderiv ℝ φ.symm z) :=
    rfl
  rw [hdesc_eq,
    hα pHat (p ∘ φ) hpHat (isPlot_reparam hp OpenPartialHomeomorph.contDiff_univBall) hqp,
    α.evalPlot_comp_univBall_symm p hp z hr hz_ball]

/-- **Subduction descent (part (b), exact descent criterion)**: a differential `k`-form
`α : DifferentialForm k X V` lies in the image of `pullback hq.dSmooth` along a subduction
`q : X → Q` if and only if `α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂` for all plots `p₁, p₂ : 𝔼ⁿ → X`
satisfying `q ∘ p₁ = q ∘ p₂`. -/
theorem mem_range_pullback_iff_of_isSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) (α : DifferentialForm k X V) :
    (∃ β : DifferentialForm k Q V, pullback hq.dSmooth β = α) ↔
      ∀ {n : ℕ} (p₁ p₂ : 𝔼ⁿ → X) (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂),
        q ∘ p₁ = q ∘ p₂ → α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂ := by
  refine ⟨?_, fun hα ↦ ⟨descendOfIsSubduction hq α hα, pullback_descendOfIsSubduction hq α hα⟩⟩
  rintro ⟨β, rfl⟩ n p₁ p₂ hp₁ hp₂ hpq
  rw [pullback_evalPlot, pullback_evalPlot]
  exact β.evalPlot_congr hpq

/-- **Subduction descent with uniqueness**: a differential `k`-form `α : DifferentialForm k X V`
descends to a *unique* differential `k`-form `β : DifferentialForm k Q V` along a subduction
`q : X → Q` if and only if `α` agrees on all plots having equal projection in `Q`. -/
theorem existsUnique_pullback_eq_of_isSubduction {q : X → Q}
    (hq : TauCeti.Diffeology.IsSubduction q) (α : DifferentialForm k X V) :
    (∃! β : DifferentialForm k Q V, pullback hq.dSmooth β = α) ↔
      ∀ {n : ℕ} (p₁ p₂ : 𝔼ⁿ → X) (hp₁ : IsPlot p₁) (hp₂ : IsPlot p₂),
        q ∘ p₁ = q ∘ p₂ → α.evalPlot p₁ hp₁ = α.evalPlot p₂ hp₂ := by
  rw [← mem_range_pullback_iff_of_isSubduction hq α]
  exact ⟨fun ⟨β, hβ, _⟩ ↦ ⟨β, hβ⟩, fun ⟨β, hβ⟩ ↦
    ⟨β, hβ, fun β' hβ' ↦ pullback_injective_of_isSubduction hq (hβ'.trans hβ.symm)⟩⟩

end DifferentialForm

end SubductionDescent

/-! ### 5. Canonical `1`-form `dx` on `ℝ` and non-vacuity witnesses -/

section NonVacuity

namespace DifferentialForm

/-- The canonical coordinate differential `1`-form `dx` on `ℝ`, assigning to every plot
`p : 𝔼ⁿ → ℝ` the `1`-form `z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼ⁿ ℝ 0 (fderiv ℝ p z)`. -/
def dx : DifferentialForm 1 ℝ ℝ where
  evalPlot p _ z := ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (fderiv ℝ p z)
  contDiff_evalPlot p hp := by
    change ContDiff ℝ ∞
      (⇑(ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := _) (F := ℝ) (0 : Fin 1)) ∘
        fderiv ℝ p)
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).contDiff.comp
      (hp.contDiff.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
  evalPlot_reparam p hp f hf z := by
    have hp_diff : DifferentiableAt ℝ p (f z) := hp.contDiff.differentiable (by simp) (f z)
    have hf_diff : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
    ext v
    simp [fderiv_comp z hp_diff hf_diff]

/-- Definitional formula for `dx.evalPlot p hp`. -/
theorem dx_def {n : ℕ} (p : 𝔼ⁿ → ℝ) (hp : IsPlot p) :
    dx.evalPlot p hp =
      fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼ⁿ ℝ 0 (fderiv ℝ p z) := rfl

/-- Pointwise plot evaluation of the canonical `1`-form `dx` on `ℝ`. -/
@[simp, grind =]
theorem dx_evalPlot {n : ℕ} (p : 𝔼ⁿ → ℝ) (hp : IsPlot p) (z : 𝔼ⁿ) :
    dx.evalPlot p hp z = ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼ⁿ ℝ 0 (fderiv ℝ p z) :=
  rfl

/-- Pointwise evaluation of `dx` on a `1`-tuple of tangent vectors. -/
theorem dx_evalPlot_apply {n : ℕ} (p : 𝔼ⁿ → ℝ) (hp : IsPlot p) (z : 𝔼ⁿ) (v : Fin 1 → 𝔼ⁿ) :
    dx.evalPlot p hp z v = fderiv ℝ p z (v 0) :=
  rfl

/-- The canonical `1`-form `dx` on `ℝ` is nonzero. -/
theorem dx_ne_zero : (dx : DifferentialForm 1 ℝ ℝ) ≠ 0 := by
  intro h
  let proj₀ : 𝔼¹ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : 𝔼¹ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hp : IsPlot (⇑proj₀) := proj₀.contDiff.isPlot
  have hval := DFunLike.congr_fun
    (congr_fun (congr_arg (fun α : DifferentialForm 1 ℝ ℝ ↦ α.evalPlot (⇑proj₀) hp) h) 0)
    (fun _ ↦ e₀)
  rw [dx_evalPlot_apply, proj₀.fderiv, zero_evalPlot] at hval
  simp [proj₀, e₀] at hval

/-- The space of real-valued differential `1`-forms on `ℝ` is nontrivial. -/
scoped instance instNontrivialDifferentialFormOneReal : Nontrivial (DifferentialForm 1 ℝ ℝ) :=
  ⟨⟨dx, 0, dx_ne_zero⟩⟩

private lemma isSubduction_fst {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    [Nonempty Y] :
    TauCeti.Diffeology.IsSubduction (Prod.fst : X × Y → X) where
  surjective x := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨(x, y₀), rfl⟩
  dSmooth := TauCeti.Diffeology.dSmooth_fst
  locallyLifts {_ p} hp := TauCeti.Diffeology.locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨univ, isOpen_univ, mem_univ z, Subset.rfl, fun w ↦ (p w, y₀),
      (hp.dSmooth.prodMk dSmooth_const).isPlot.isPlotOn univ,
      eqOn_refl _ _⟩

/-- Positive subduction descent witness: `pullback dSmooth_fst dx` on `ℝ × ℝ` descends along the
subduction `Prod.fst : ℝ × ℝ → ℝ`. -/
theorem exists_pullback_fst_eq_pullback_fst_dx :
    ∃ β : DifferentialForm 1 ℝ ℝ,
      pullback TauCeti.Diffeology.dSmooth_fst β =
        pullback (X := ℝ × ℝ) TauCeti.Diffeology.dSmooth_fst dx :=
  ⟨dx, rfl⟩

/-- Negative subduction descent witness: `pullback dSmooth_snd dx` (`dy`) on `ℝ × ℝ` does *not*
descend along the subduction `Prod.fst : ℝ × ℝ → ℝ`. -/
theorem not_exists_pullback_fst_eq_pullback_snd_dx :
    ¬ ∃ β : DifferentialForm 1 ℝ ℝ,
      pullback TauCeti.Diffeology.dSmooth_fst β =
        pullback (X := ℝ × ℝ) TauCeti.Diffeology.dSmooth_snd dx := by
  rw [mem_range_pullback_iff_of_isSubduction isSubduction_fst]
  intro h
  let proj₀ : 𝔼¹ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : 𝔼¹ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p₁ : 𝔼¹ → ℝ × ℝ := fun _ ↦ (0, 0)
  let p₂ : 𝔼¹ → ℝ × ℝ := fun z ↦ (0, proj₀ z)
  have hp₁ : IsPlot p₁ := isPlot_const
  have hp₂ : IsPlot p₂ := (dSmooth_const.prodMk proj₀.contDiff.dSmooth).isPlot
  have hfst : Prod.fst ∘ p₁ = Prod.fst ∘ p₂ := rfl
  have heq := DFunLike.congr_fun (congr_fun (h p₁ p₂ hp₁ hp₂ hfst) 0) (fun _ ↦ e₀)
  have hsnd₁ : Prod.snd ∘ p₁ = (fun _ : 𝔼¹ ↦ (0 : ℝ)) := rfl
  have hsnd₂ : Prod.snd ∘ p₂ = ⇑proj₀ := rfl
  have h1 : (pullback TauCeti.Diffeology.dSmooth_snd dx).evalPlot p₁ hp₁ 0
      (fun _ ↦ e₀) = 0 := by
    rw [pullback_evalPlot, dx.evalPlot_congr (hp₂ := isPlot_const) hsnd₁, dx.evalPlot_const_succ]
    rfl
  have h2 : (pullback TauCeti.Diffeology.dSmooth_snd dx).evalPlot p₂ hp₂ 0
      (fun _ ↦ e₀) = 1 := by
    rw [pullback_evalPlot, dx_evalPlot_apply, hsnd₂, proj₀.fderiv]
    simp [proj₀, e₀]
  rw [h1, h2] at heq
  exact zero_ne_one heq

end DifferentialForm

end NonVacuity

end Diffeology
