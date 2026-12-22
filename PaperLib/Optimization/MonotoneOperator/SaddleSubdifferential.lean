module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.MonotoneOperator.SmoothMonotone
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Saddle-Point Subdifferentials and Constrained Cocoercive Monotone Sums

This module develops two Hilbert-space maximal monotonicity pillars extending
`PaperLib.Optimization.MonotoneOperator.MaximalMonotone`, `ResolventCalculus`, and
`SmoothMonotone`:

1. **Constrained cocoercive + normal cone sums**: for a nonempty closed convex subset
   $C \subseteq H$ of a real Hilbert space and an operator $F : H \to H$ that is $\alpha$-cocoercive
   on $C$ with $\alpha > 0$, the set-valued sum $S_F := F + N_C$
   (`opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C)`) is maximally monotone on $H$, proved
   directly via Banach contraction on $C$ without requiring global cocoercivity or continuity of
   $F$ off $C$.
2. **Rockafellar's (1970) saddle-subdifferential maximal monotonicity theorem**: for any
   extended-real bifunction $L : \mathcal{X} \to \mathcal{Y} \to \overline{\mathbb{R}}$ on real
   Hilbert spaces, the saddle subdifferential operator
   $T_L(x, y) := \partial_1 L(x, y) \times \partial_2(-L)(x, y)$ on `WithLp 2 (𝒳 × 𝒴)` is
   monotone with closed convex values, its zero set coincides with the saddle points of $L$
   (`MonotoneOperator.IsSaddlePoint`, specializing `Mathlib.Order.SaddlePoint.IsSaddlePointOn`)
   under properness or finite value, and whenever $L$ is closed and proper (including all
   convex-concave continuous or separately semicontinuous real saddle functions), $T_L$ is
   maximally monotone via Rockafellar's parent convex conjugate
   $F(x, w) = \sup_y (\langle y, w \rangle + \mathrm{cl}_1 L(x, y))$.
3. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` positive witnesses alongside
   disproofs showing that swapped convex-concavity fails maximal monotonicity and that
   closedness of $L$ is not necessary for maximal monotonicity of $T_L$.

## Main declarations

- `MonotoneOperator.isMaximalMonotone_opAdd_ofFun_convexNormalCone`
- `MonotoneOperator.IsSaddlePoint`, `MonotoneOperator.isSaddlePoint_def`,
  `MonotoneOperator.isSaddlePoint_iff`
- `MonotoneOperator.saddleSubdiff`, `MonotoneOperator.saddleSubdiff_def`,
  `MonotoneOperator.mem_saddleSubdiff_iff`
- `MonotoneOperator.saddleClosureFst`, `MonotoneOperator.saddleClosureFst_def`,
  `MonotoneOperator.saddleClosureSnd`, `MonotoneOperator.saddleClosureSnd_def`
- `MonotoneOperator.IsConvexConcave`, `MonotoneOperator.isConvexConcave_def`,
  `MonotoneOperator.isConvexConcave_iff`, `MonotoneOperator.IsProperSaddle`,
  `MonotoneOperator.isProperSaddle_def`, `MonotoneOperator.isProperSaddle_iff`,
  `MonotoneOperator.IsClosedSaddle`, `MonotoneOperator.isClosedSaddle_def`,
  `MonotoneOperator.isClosedSaddle_iff`, `MonotoneOperator.saddleParent`,
  `MonotoneOperator.saddleParent_def`
- `MonotoneOperator.isSetMonotone_saddleSubdiff`, `MonotoneOperator.convex_saddleSubdiff`,
  `MonotoneOperator.isClosed_saddleSubdiff`, `MonotoneOperator.mem_zeroSet_saddleSubdiff_iff`,
  `MonotoneOperator.IsProperSaddle.mem_zeroSet_saddleSubdiff_iff`,
  `MonotoneOperator.isMaximalMonotone_saddleSubdiff`,
  `MonotoneOperator.isMaximalMonotone_saddleSubdiff_of_real`
- `MonotoneOperator.not_isMaximalMonotone_swapped_saddle`

## References

* Zheng Zhou, Bing Tan, Songxiao Li, *Several self-adaptive inertial projection algorithms for
  solving split variational inclusion problems*, arXiv:2011.07937 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Constrained Cocoercive + Normal Cone Maximal Monotonicity -/

section ConstrainedCocoerciveNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hilbertProjection_eq_nearestPointProj {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (z : H) :
    GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv z =
      Metric.nearestPointProj C z := by
  symm
  refine (GameTheory.eq_hilbertProjection_iff hC_ne hC_closed.isComplete hC_conv).mpr ?_
  exact VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv z

/-- **Constrained cocoercive sum maximal monotonicity**: if $C \subseteq H$ is a nonempty closed
convex subset of a real Hilbert space and $F : H \to H$ is $\alpha$-cocoercive on $C$ with
$\alpha > 0$, then $F + N_C$ (`opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C)`) is
maximally monotone on $H$. -/
theorem isMaximalMonotone_opAdd_ofFun_convexNormalCone {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {α : ℝ} (hα : 0 < α) {F : H → H}
    (hF : ∀ x ∈ C, ∀ y ∈ C, α * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ) :
    IsMaximalMonotone (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone C)) := by
  have hmono : GameTheory.IsMonotoneOperatorOn C F := fun x hx y hy ↦
    (mul_nonneg hα.le (sq_nonneg _)).trans (hF x hx y hy)
  refine (isSetMonotone_opAdd_convexNormalCone hmono).isMaximalMonotone_of_surjective_id_add
    fun y ↦ ?_
  set γ : ℝ := min (1 / 2) α
  have hγ_pos : 0 < γ := lt_min (by norm_num) hα
  have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_le_α : γ ≤ α := min_le_right _ _
  have h1m_nonneg : 0 ≤ 1 - γ := by linarith
  have h1m_lt : 1 - γ < 1 := by linarith
  let c : ℝ≥0 := ⟨1 - γ, h1m_nonneg⟩
  have hc_lt : c < 1 := by exact_mod_cast h1m_lt
  let T : H → H := fun x ↦ Metric.nearestPointProj C ((1 - γ) • x - γ • F x + γ • y)
  have hT_mem : ∀ x : H, T x ∈ C := fun x ↦ by
    dsimp only [T]
    rw [← hilbertProjection_eq_nearestPointProj hC_ne hC_closed hC_conv]
    exact GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv _
  have hT_map : Set.MapsTo T C C := fun x _ ↦ hT_mem x
  have hT_lip : LipschitzWith c (hT_map.restrict T C C) := by
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply]
    change ‖T x₁ - T x₂‖ ≤ (1 - γ) * ‖x₁ - x₂‖
    have hproj_lip : ‖T x₁ - T x₂‖ ≤
        ‖((1 - γ) • x₁ - γ • F x₁ + γ • y) - ((1 - γ) • x₂ - γ • F x₂ + γ • y)‖ := by
      dsimp only [T]
      rw [← hilbertProjection_eq_nearestPointProj hC_ne hC_closed hC_conv,
        ← hilbertProjection_eq_nearestPointProj hC_ne hC_closed hC_conv]
      have hd := (GameTheory.lipschitzWith_one_hilbertProjection
        C hC_ne hC_closed.isComplete hC_conv).dist_le_mul
        ((1 - γ) • x₁ - γ • F x₁ + γ • y) ((1 - γ) • x₂ - γ • F x₂ + γ • y)
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hd
    have hdiff : ((1 - γ) • x₁ - γ • F x₁ + γ • y) - ((1 - γ) • x₂ - γ • F x₂ + γ • y) =
        (1 - γ) • (x₁ - x₂) - γ • (F x₁ - F x₂) := by
      rw [smul_sub, smul_sub]
      abel
    have hsq : ‖(1 - γ) • (x₁ - x₂) - γ • (F x₁ - F x₂)‖ ^ 2 ≤
        ((1 - γ) * ‖x₁ - x₂‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1m_nonneg,
        Real.norm_of_nonneg hγ_pos.le, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (F x₁ - F x₂) (x₁ - x₂)]
      have hcoc := hF x₁ hx₁ x₂ hx₂
      have hcross : 2 * ((1 - γ) * (γ * α)) * ‖F x₁ - F x₂‖ ^ 2 ≤
          2 * ((1 - γ) * (γ * ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ)) := by
        have hfac : 0 ≤ 2 * (1 - γ) * γ := by positivity
        nlinarith
      have hcoef : γ ^ 2 - 2 * ((1 - γ) * (γ * α)) ≤ 0 := by
        have h1 : γ ≤ 2 * (1 - γ) * α := by nlinarith
        nlinarith
      have hterm : (γ ^ 2 - 2 * ((1 - γ) * (γ * α))) * ‖F x₁ - F x₂‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)
      nlinarith
    have hstep : ‖T x₁ - T x₂‖ ^ 2 ≤ ((1 - γ) * ‖x₁ - x₂‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hproj_lip 2).trans (by rwa [hdiff])
    nlinarith [norm_nonneg (T x₁ - T x₂), mul_nonneg h1m_nonneg (norm_nonneg (x₁ - x₂))]
  have hcontr : ContractingWith c (hT_map.restrict T C C) := ⟨hc_lt, hT_lip⟩
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨x, hxC, hx_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hC_closed.isComplete hT_map hx₀ (edist_ne_top x₀ (T x₀))
  have hx_eq : Metric.nearestPointProj C (x + γ • (y - x - F x)) = x := by
    have hrew : x + γ • (y - x - F x) = (1 - γ) • x - γ • F x + γ • y := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [hrew]
    exact hx_fix
  have hnc_scaled : γ • (y - x - F x) ∈ VariationalAnalysis.convexNormalCone C x :=
    (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq ⟨x₀, hx₀⟩ hC_closed hC_conv hxC).mpr hx_eq
  have hnc : y - x - F x ∈ VariationalAnalysis.convexNormalCone C x := by
    have hsmul :=
      VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hγ_pos.le) hnc_scaled
    rwa [inv_smul_smul₀ hγ_pos.ne'] at hsmul
  exact ⟨x, F x, rfl, y - x - F x, hnc, by abel⟩

end ConstrainedCocoerciveNormalCone

/-! ### Saddle-Point Subdifferential Definitions and Closures -/

section SaddleDefs

variable {𝒳 𝒴 : Type*}

/-- A pair $(x^*, y^*) \in \mathcal{X} \times \mathcal{Y}$ is a *saddle point* of
$L : \mathcal{X} \to \mathcal{Y} \to \overline{\mathbb{R}}$ on $\mathcal{X} \times \mathcal{Y}$,
defined via `Mathlib.Order.SaddlePoint.IsSaddlePointOn` on `Set.univ × Set.univ`:
$L(x^*, y) \le L(x^*, y^*) \le L(x, y^*)$ for all $x \in \mathcal{X}$ and $y \in \mathcal{Y}$. -/
@[expose] def IsSaddlePoint (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) : Prop :=
  IsSaddlePointOn Set.univ Set.univ L x y

/-- Definitional unfolding of `MonotoneOperator.IsSaddlePoint`. -/
theorem isSaddlePoint_def (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) :
    IsSaddlePoint L x y = ((∀ y' : 𝒴, L x y' ≤ L x y) ∧ ∀ x' : 𝒳, L x y ≤ L x' y) :=
  propext ⟨fun h ↦ ⟨fun y' ↦ h x (Set.mem_univ x) y' (Set.mem_univ y'),
      fun x' ↦ h x' (Set.mem_univ x') y (Set.mem_univ y)⟩,
    fun ⟨hy, hx⟩ x' _ y' _ ↦ (hy y').trans (hx x')⟩

/-- Characterization of `MonotoneOperator.IsSaddlePoint`. -/
@[grind =]
theorem isSaddlePoint_iff {L : 𝒳 → 𝒴 → EReal} {x : 𝒳} {y : 𝒴} :
    IsSaddlePoint L x y ↔ (∀ y' : 𝒴, L x y' ≤ L x y) ∧ ∀ x' : 𝒳, L x y ≤ L x' y :=
  ⟨fun h ↦ ⟨fun y' ↦ h x (Set.mem_univ x) y' (Set.mem_univ y'),
      fun x' ↦ h x' (Set.mem_univ x') y (Set.mem_univ y)⟩,
    fun ⟨hy, hx⟩ x' _ y' _ ↦ (hy y').trans (hx x')⟩

/-- Properness of an extended-real saddle bifunction $L$: there exist $x_0 \in \mathcal{X}$ with
$L(x_0, y) < +\infty$ for all $y$ and $y_0 \in \mathcal{Y}$ with $L(x, y_0) > -\infty$ for all $x$.
-/
@[expose] def IsProperSaddle (L : 𝒳 → 𝒴 → EReal) : Prop :=
  (∃ x₀ : 𝒳, ∀ y : 𝒴, L x₀ y ≠ ⊤) ∧ ∃ y₀ : 𝒴, ∀ x : 𝒳, L x y₀ ≠ ⊥

/-- Definitional unfolding of `MonotoneOperator.IsProperSaddle`. -/
theorem isProperSaddle_def (L : 𝒳 → 𝒴 → EReal) :
    IsProperSaddle L =
      ((∃ x₀ : 𝒳, ∀ y : 𝒴, L x₀ y ≠ ⊤) ∧ ∃ y₀ : 𝒴, ∀ x : 𝒳, L x y₀ ≠ ⊥) := rfl

/-- Characterization of `MonotoneOperator.IsProperSaddle`. -/
@[grind =]
theorem isProperSaddle_iff {L : 𝒳 → 𝒴 → EReal} :
    IsProperSaddle L ↔
      (∃ x₀ : 𝒳, ∀ y : 𝒴, L x₀ y ≠ ⊤) ∧ ∃ y₀ : 𝒴, ∀ x : 𝒳, L x y₀ ≠ ⊥ := Iff.rfl

section AlgebraicSaddleDefs

variable [AddCommGroup 𝒳] [Module ℝ 𝒳] [AddCommGroup 𝒴] [Module ℝ 𝒴]

/-- A bifunction $L : \mathcal{X} \to \mathcal{Y} \to \overline{\mathbb{R}}$ is *convex-concave*
if $x \mapsto L(x, y)$ has convex real epigraph for every $y \in \mathcal{Y}$ and
$y \mapsto -L(x, y)$ has convex real epigraph for every $x \in \mathcal{X}$. -/
@[expose] def IsConvexConcave (L : 𝒳 → 𝒴 → EReal) : Prop :=
  (∀ y : 𝒴, Convex ℝ {p : 𝒳 × ℝ | L p.1 y ≤ (p.2 : EReal)}) ∧
    ∀ x : 𝒳, Convex ℝ {p : 𝒴 × ℝ | -L x p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `MonotoneOperator.IsConvexConcave`. -/
theorem isConvexConcave_def (L : 𝒳 → 𝒴 → EReal) :
    IsConvexConcave L =
      ((∀ y : 𝒴, Convex ℝ {p : 𝒳 × ℝ | L p.1 y ≤ (p.2 : EReal)}) ∧
        ∀ x : 𝒳, Convex ℝ {p : 𝒴 × ℝ | -L x p.1 ≤ (p.2 : EReal)}) := rfl

/-- Characterization of `MonotoneOperator.IsConvexConcave`. -/
@[grind =]
theorem isConvexConcave_iff {L : 𝒳 → 𝒴 → EReal} :
    IsConvexConcave L ↔
      (∀ y : 𝒴, Convex ℝ {p : 𝒳 × ℝ | L p.1 y ≤ (p.2 : EReal)}) ∧
        ∀ x : 𝒳, Convex ℝ {p : 𝒴 × ℝ | -L x p.1 ≤ (p.2 : EReal)} := Iff.rfl

end AlgebraicSaddleDefs

section FstClosureDef

variable [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]

/-- Lower closure $\mathrm{cl}_1 L$ of $L$ in its first argument via Fenchel biconjugation. -/
@[expose] noncomputable def saddleClosureFst (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) : EReal :=
  TauCeti.fenchelConjugate (innerₗ 𝒳)
    (TauCeti.fenchelConjugate (innerₗ 𝒳) (fun x' ↦ L x' y)) x

/-- Definitional unfolding of `MonotoneOperator.saddleClosureFst`. -/
theorem saddleClosureFst_def (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) :
    saddleClosureFst L x y =
      TauCeti.fenchelConjugate (innerₗ 𝒳)
        (TauCeti.fenchelConjugate (innerₗ 𝒳) (fun x' ↦ L x' y)) x := rfl

end FstClosureDef

section SndClosureDef

variable [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

/-- Upper closure $\mathrm{cl}_2 L$ of $L$ in its second argument via Fenchel biconjugation of
$-L(x, \cdot)$. -/
@[expose] noncomputable def saddleClosureSnd (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ 𝒴)
    (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -L x y')) y

/-- Definitional unfolding of `MonotoneOperator.saddleClosureSnd`. -/
theorem saddleClosureSnd_def (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) :
    saddleClosureSnd L x y =
      -TauCeti.fenchelConjugate (innerₗ 𝒴)
        (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -L x y')) y := rfl

end SndClosureDef

section InnerProductSaddleDefs

variable [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]
  [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

/-- The Rockafellar saddle-point monotone operator
$T_L(x, y) := \partial_1 L(x, y) \times \partial_2(-L)(x, y)$ on `WithLp 2 (𝒳 × 𝒴)`. -/
@[expose] def saddleSubdiff (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    Set (WithLp 2 (𝒳 × 𝒴)) :=
  {q | q.ofLp.1 ∈ TauCeti.subdifferential (innerₗ 𝒳) (fun x ↦ L x p.ofLp.2) p.ofLp.1 ∧
    q.ofLp.2 ∈ TauCeti.subdifferential (innerₗ 𝒴) (fun y ↦ -L p.ofLp.1 y) p.ofLp.2}

/-- Definitional unfolding of `MonotoneOperator.saddleSubdiff`. -/
theorem saddleSubdiff_def (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    saddleSubdiff L p =
      {q | q.ofLp.1 ∈ TauCeti.subdifferential (innerₗ 𝒳) (fun x ↦ L x p.ofLp.2) p.ofLp.1 ∧
        q.ofLp.2 ∈ TauCeti.subdifferential (innerₗ 𝒴) (fun y ↦ -L p.ofLp.1 y) p.ofLp.2} := rfl

/-- Membership characterization for `MonotoneOperator.saddleSubdiff`. -/
@[simp, grind =]
theorem mem_saddleSubdiff_iff {L : 𝒳 → 𝒴 → EReal} {p q : WithLp 2 (𝒳 × 𝒴)} :
    q ∈ saddleSubdiff L p ↔
      q.ofLp.1 ∈ TauCeti.subdifferential (innerₗ 𝒳) (fun x ↦ L x p.ofLp.2) p.ofLp.1 ∧
        q.ofLp.2 ∈ TauCeti.subdifferential (innerₗ 𝒴) (fun y ↦ -L p.ofLp.1 y) p.ofLp.2 := Iff.rfl

/-- A bifunction $L$ is *closed* in Rockafellar's saddle sense when
$\mathrm{cl}_2(\mathrm{cl}_1 L) = \mathrm{cl}_2 L$ and
$\mathrm{cl}_1(\mathrm{cl}_2 L) = \mathrm{cl}_1 L$. -/
@[expose] def IsClosedSaddle (L : 𝒳 → 𝒴 → EReal) : Prop :=
  saddleClosureSnd (saddleClosureFst L) = saddleClosureSnd L ∧
    saddleClosureFst (saddleClosureSnd L) = saddleClosureFst L

/-- Definitional unfolding of `MonotoneOperator.IsClosedSaddle`. -/
theorem isClosedSaddle_def (L : 𝒳 → 𝒴 → EReal) :
    IsClosedSaddle L =
      (saddleClosureSnd (saddleClosureFst L) = saddleClosureSnd L ∧
        saddleClosureFst (saddleClosureSnd L) = saddleClosureFst L) := rfl

/-- Characterization of `MonotoneOperator.IsClosedSaddle`. -/
@[grind =]
theorem isClosedSaddle_iff {L : 𝒳 → 𝒴 → EReal} :
    IsClosedSaddle L ↔
      saddleClosureSnd (saddleClosureFst L) = saddleClosureSnd L ∧
        saddleClosureFst (saddleClosureSnd L) = saddleClosureFst L := Iff.rfl

/-- Rockafellar's parent convex function $F(x, w) := (-\mathrm{cl}_1 L(x, \cdot))^\star(w)$
associated with a saddle bifunction $L$ on `WithLp 2 (𝒳 × 𝒴)`. -/
@[expose] noncomputable def saddleParent (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y ↦ -saddleClosureFst L p.ofLp.1 y) p.ofLp.2

/-- Definitional unfolding of `MonotoneOperator.saddleParent`. -/
theorem saddleParent_def (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    saddleParent L p =
      TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y ↦ -saddleClosureFst L p.ofLp.1 y) p.ofLp.2 := rfl

end InnerProductSaddleDefs

end SaddleDefs

/-! ### Rockafellar's Saddle-Subdifferential Maximal Monotonicity Theorem -/

section RockafellarSaddleCore

variable {𝒳 𝒴 : Type*}
  [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]
  [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

/-- For every bifunction $L$, `saddleSubdiff L` is a set-valued monotone operator on
`WithLp 2 (𝒳 × 𝒴)`. -/
theorem isSetMonotone_saddleSubdiff (L : 𝒳 → 𝒴 → EReal) :
    IsSetMonotone (saddleSubdiff L) := by
  intro p₁ p₂ q₁ q₂ h₁ h₂
  rw [mem_saddleSubdiff_iff] at h₁ h₂
  have hnb21 : L p₂.ofLp.1 p₁.ofLp.2 ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ 𝒳) h₁.1 p₂.ofLp.1
  have hnt21 : L p₂.ofLp.1 p₁.ofLp.2 ≠ ⊤ := by
    have hnb : -L p₂.ofLp.1 p₁.ofLp.2 ≠ ⊥ :=
      TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ 𝒴) h₂.2 p₁.ofLp.2
    exact fun ht ↦ hnb (by rw [ht]; rfl)
  have hnb12 : L p₁.ofLp.1 p₂.ofLp.2 ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ 𝒳) h₂.1 p₁.ofLp.1
  have hnt12 : L p₁.ofLp.1 p₂.ofLp.2 ≠ ⊤ := by
    have hnb : -L p₁.ofLp.1 p₂.ofLp.2 ≠ ⊥ :=
      TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ 𝒴) h₁.2 p₂.ofLp.2
    exact fun ht ↦ hnb (by rw [ht]; rfl)
  have e1a := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ 𝒳) h₁.1 hnt21
  have e2a := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ 𝒳) h₂.1 hnt12
  have hnt_neg12 : -L p₁.ofLp.1 p₂.ofLp.2 ≠ ⊤ :=
    fun ht ↦ hnb12 (by simpa using ht)
  have hnt_neg21 : -L p₂.ofLp.1 p₁.ofLp.2 ≠ ⊤ :=
    fun ht ↦ hnb21 (by simpa using ht)
  have e1b := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ 𝒴) h₁.2 hnt_neg12
  have e2b := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ 𝒴) h₂.2 hnt_neg21
  have hr : ∀ z : EReal, (-z).toReal = -z.toReal := fun z ↦ by induction z <;> simp
  simp only [innerₗ_apply_apply, hr] at e1a e2a e1b e2b
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  have hx1 : ⟪p₂.ofLp.1 - p₁.ofLp.1, q₁.ofLp.1⟫_ℝ = -⟪p₁.ofLp.1 - p₂.ofLp.1, q₁.ofLp.1⟫_ℝ := by
    rw [show p₂.ofLp.1 - p₁.ofLp.1 = -(p₁.ofLp.1 - p₂.ofLp.1) by abel, inner_neg_left]
  have hy1 : ⟪p₂.ofLp.2 - p₁.ofLp.2, q₁.ofLp.2⟫_ℝ = -⟪p₁.ofLp.2 - p₂.ofLp.2, q₁.ofLp.2⟫_ℝ := by
    rw [show p₂.ofLp.2 - p₁.ofLp.2 = -(p₁.ofLp.2 - p₂.ofLp.2) by abel, inner_neg_left]
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- At every point `p`, `saddleSubdiff L p` is a convex subset of `WithLp 2 (𝒳 × 𝒴)`. -/
theorem convex_saddleSubdiff (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    Convex ℝ (saddleSubdiff L p) :=
  ((TauCeti.convex_subdifferential (innerₗ 𝒳) (fun x ↦ L x p.ofLp.2) p.ofLp.1).linear_preimage
    (WithLp.fstₗ 2 ℝ 𝒳 𝒴)).inter
    ((TauCeti.convex_subdifferential (innerₗ 𝒴) (fun y ↦ -L p.ofLp.1 y) p.ofLp.2).linear_preimage
      (WithLp.sndₗ 2 ℝ 𝒳 𝒴))

/-- At every point `p`, `saddleSubdiff L p` is norm-closed in `WithLp 2 (𝒳 × 𝒴)`. -/
theorem isClosed_saddleSubdiff (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    IsClosed (saddleSubdiff L p) :=
  ((TauCeti.isClosed_subdifferential (B := innerₗ 𝒳)
      (fun _ ↦ continuous_const.inner continuous_id)
      (fun x ↦ L x p.ofLp.2) p.ofLp.1).preimage (WithLp.continuous_fst 2 𝒳 𝒴)).inter
    ((TauCeti.isClosed_subdifferential (B := innerₗ 𝒴)
      (fun _ ↦ continuous_const.inner continuous_id)
      (fun y ↦ -L p.ofLp.1 y) p.ofLp.2).preimage (WithLp.continuous_snd 2 𝒳 𝒴))

/-- A point $(x, y)$ is a zero of `saddleSubdiff L` if and only if $L(x, y)$ is finite and
$(x, y)$ is a saddle point of $L$. -/
theorem mem_zeroSet_saddleSubdiff_iff (L : 𝒳 → 𝒴 → EReal) (p : WithLp 2 (𝒳 × 𝒴)) :
    p ∈ zeroSet (saddleSubdiff L) ↔
      L p.ofLp.1 p.ofLp.2 ≠ ⊥ ∧ L p.ofLp.1 p.ofLp.2 ≠ ⊤ ∧ IsSaddlePoint L p.ofLp.1 p.ofLp.2 := by
  rw [mem_zeroSet_iff, mem_saddleSubdiff_iff, TauCeti.mem_subdifferential_iff,
    TauCeti.mem_subdifferential_iff]
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, innerₗ_apply_apply, inner_zero_right,
    EReal.coe_zero, add_zero, isSaddlePoint_iff]
  constructor
  · rintro ⟨⟨hb, ht, hx⟩, ⟨-, -, hy⟩⟩
    exact ⟨hb, ht, fun y' ↦ EReal.neg_le_neg_iff.mp (hy y'), hx⟩
  · rintro ⟨hb, ht, hy, hx⟩
    exact ⟨⟨hb, ht, hx⟩, ⟨by simpa using ht, by simpa using hb, fun y' ↦
      EReal.neg_le_neg_iff.mpr (hy y')⟩⟩

/-- For a proper saddle bifunction $L$, the zeros of `saddleSubdiff L` coincide with the saddle
points of $L$. -/
theorem IsProperSaddle.mem_zeroSet_saddleSubdiff_iff {L : 𝒳 → 𝒴 → EReal}
    (hprop : IsProperSaddle L) (p : WithLp 2 (𝒳 × 𝒴)) :
    p ∈ zeroSet (saddleSubdiff L) ↔ IsSaddlePoint L p.ofLp.1 p.ofLp.2 := by
  rw [MonotoneOperator.mem_zeroSet_saddleSubdiff_iff]
  refine ⟨fun h ↦ h.2.2, fun hsp ↦ ?_⟩
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hprop
  refine ⟨fun hbot ↦ hy₀ p.ofLp.1 ?_, fun htop ↦ hx₀ p.ofLp.2 ?_, hsp⟩
  · have hle := hsp p.ofLp.1 (Set.mem_univ _) y₀ (Set.mem_univ _)
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · have hle := hsp x₀ (Set.mem_univ _) p.ofLp.2 (Set.mem_univ _)
    rw [htop] at hle
    exact top_le_iff.mp hle

end RockafellarSaddleCore

private lemma flip_innerₗ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E :=
  LinearMap.ext₂ fun _ _ ↦ real_inner_comm _ _

section FstClosureHelpers

variable {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]

private lemma saddleClosureFst_le (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) :
    saddleClosureFst L x y ≤ L x y := by
  rw [saddleClosureFst_def]
  simpa only [flip_innerₗ] using
    TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ 𝒳) (fun x' ↦ L x' y) x

private lemma saddleClosureFst_bot_of_exists (L : 𝒳 → 𝒴 → EReal) {x₀ x : 𝒳} {y : 𝒴}
    (h : saddleClosureFst L x₀ y = ⊥) : saddleClosureFst L x y = ⊥ := by
  rw [saddleClosureFst_def] at h ⊢
  rw [TauCeti.fenchelConjugate_eq_bot_iff] at h ⊢
  exact h

end FstClosureHelpers

section SndClosureHelpers

variable {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

private lemma le_saddleClosureSnd (L : 𝒳 → 𝒴 → EReal) (x : 𝒳) (y : 𝒴) :
    L x y ≤ saddleClosureSnd L x y := by
  rw [saddleClosureSnd_def]
  have hle : TauCeti.fenchelConjugate (innerₗ 𝒴)
      (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -L x y')) y ≤ -L x y := by
    simpa only [flip_innerₗ] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ 𝒴) (fun y' ↦ -L x y') y
  exact EReal.le_neg_of_le_neg hle

private lemma saddleClosureSnd_top_of_exists (L : 𝒳 → 𝒴 → EReal) {x : 𝒳} {y₀ y : 𝒴}
    (h : saddleClosureSnd L x y₀ = ⊤) : saddleClosureSnd L x y = ⊤ := by
  rw [saddleClosureSnd_def, EReal.neg_eq_top_iff] at h ⊢
  rw [TauCeti.fenchelConjugate_eq_bot_iff] at h ⊢
  exact h

end SndClosureHelpers

section RockafellarSaddle

variable {𝒳 𝒴 : Type*}
  [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳]
  [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

private lemma saddleParent_proper {L : 𝒳 → 𝒴 → EReal}
    (hprop : IsProperSaddle L) (hclosed : IsClosedSaddle L) :
    VariationalAnalysis.IsProperPotential (saddleParent L) := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hprop
  have hne_bot : ∃ y₁ : 𝒴, ∀ x : 𝒳, saddleClosureFst L x y₁ ≠ ⊥ := by
    by_contra hno
    push Not at hno
    have hbot_all : saddleClosureFst L = fun _ _ ↦ ⊥ := by
      funext x y
      obtain ⟨x', hx'⟩ := hno y
      exact saddleClosureFst_bot_of_exists L hx'
    have hsnd_bot : saddleClosureSnd L = fun _ _ ↦ ⊥ := by
      rw [← hclosed.1, hbot_all]
      funext x y
      rw [saddleClosureSnd_def]
      have h1 : (fun y' : 𝒴 ↦ -(⊥ : EReal)) = (⊤ : 𝒴 → EReal) := rfl
      have h2 : TauCeti.fenchelConjugate (innerₗ 𝒴) (⊤ : 𝒴 → EReal) = (⊥ : 𝒴 → EReal) :=
        funext fun v ↦ TauCeti.fenchelConjugate_top (innerₗ 𝒴) v
      rw [h1, h2, TauCeti.fenchelConjugate_bot]
      rfl
    have hle : L x₀ y₀ ≤ saddleClosureSnd L x₀ y₀ := le_saddleClosureSnd L x₀ y₀
    rw [hsnd_bot] at hle
    exact hy₀ x₀ (le_bot_iff.mp hle)
  have hne_top_snd : ∃ x₁ : 𝒳, ∀ y : 𝒴, saddleClosureSnd L x₁ y ≠ ⊤ := by
    by_contra hno
    push Not at hno
    have htop_all : saddleClosureSnd L = fun _ _ ↦ ⊤ := by
      funext x y
      obtain ⟨y', hy'⟩ := hno x
      exact saddleClosureSnd_top_of_exists L hy'
    have hfst_top : saddleClosureFst L = fun _ _ ↦ ⊤ := by
      rw [← hclosed.2, htop_all]
      funext x y
      rw [saddleClosureFst_def]
      have h1 : (fun x' : 𝒳 ↦ (⊤ : EReal)) = (⊤ : 𝒳 → EReal) := rfl
      have h2 : TauCeti.fenchelConjugate (innerₗ 𝒳) (⊤ : 𝒳 → EReal) = (⊥ : 𝒳 → EReal) :=
        funext fun v ↦ TauCeti.fenchelConjugate_top (innerₗ 𝒳) v
      rw [h1, h2, TauCeti.fenchelConjugate_bot]
    have hle : saddleClosureFst L x₀ y₀ ≤ L x₀ y₀ := saddleClosureFst_le L x₀ y₀
    rw [hfst_top] at hle
    exact hx₀ y₀ (top_le_iff.mp hle)
  obtain ⟨y₁, hy₁⟩ := hne_bot
  obtain ⟨x₁, hx₁⟩ := hne_top_snd
  refine ⟨fun p ↦ ?_, ?_⟩
  · rw [saddleParent_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ 𝒴)
      (fun htop ↦ hy₁ p.ofLp.1 (by simpa [EReal.neg_eq_top_iff] using htop)) p.ofLp.2
  · by_contra hno
    push Not at hno
    have hall_top : ∀ v : 𝒴,
        TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y ↦ -saddleClosureFst L x₁ y) v = ⊤ :=
      fun v ↦ hno (WithLp.toLp 2 (x₁, v))
    have hbot_snd : saddleClosureSnd L x₁ y₀ = ⊤ := by
      rw [← hclosed.1, saddleClosureSnd_def, EReal.neg_eq_top_iff]
      simp [hall_top]
    exact hx₁ y₀ hbot_snd

private lemma coe_sub_neg_le_coe_iff (a : EReal) (b r : ℝ) :
    (b : EReal) - (-a) ≤ (r : EReal) ↔ a ≤ ((r - b : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => exact iff_of_false (not_le_of_gt (by simp)) (not_le_of_gt (EReal.coe_lt_top _))
  | coe s =>
    rw [← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma convex_epigraph_saddleParent (L : 𝒳 → 𝒴 → EReal) :
    Convex ℝ {q : WithLp 2 (𝒳 × 𝒴) × ℝ | saddleParent L q.1 ≤ (q.2 : EReal)} := by
  have heq : {q : WithLp 2 (𝒳 × 𝒴) × ℝ | saddleParent L q.1 ≤ (q.2 : EReal)} =
      ⋂ y : 𝒴, {q : WithLp 2 (𝒳 × 𝒴) × ℝ |
        saddleClosureFst L q.1.ofLp.1 y ≤ ((q.2 - ⟪y, q.1.ofLp.2⟫_ℝ : ℝ) : EReal)} := by
    ext ⟨p, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, saddleParent_def,
      TauCeti.fenchelConjugate_le_iff, innerₗ_apply_apply]
    exact forall_congr' fun y ↦ coe_sub_neg_le_coe_iff (saddleClosureFst L p.ofLp.1 y) _ r
  rw [heq]
  refine convex_iInter fun y ↦ ?_
  let φ : WithLp 2 (𝒳 × 𝒴) × ℝ →ₗ[ℝ] 𝒳 × ℝ :=
    { toFun := fun q ↦ (q.1.ofLp.1, q.2 - ⟪y, q.1.ofLp.2⟫_ℝ)
      map_add' := fun a b ↦ Prod.ext rfl (by
        dsimp only
        simp only [Prod.snd_add, Prod.fst_add, WithLp.ofLp_add, inner_add_right]
        ring)
      map_smul' := fun c ⟨p, r⟩ ↦ Prod.ext rfl (by
        change c * r - ⟪y, (c • p).ofLp.2⟫_ℝ = c * (r - ⟪y, p.ofLp.2⟫_ℝ)
        rw [WithLp.ofLp_smul]
        change c * r - ⟪y, c • p.ofLp.2⟫_ℝ = c * (r - ⟪y, p.ofLp.2⟫_ℝ)
        rw [real_inner_smul_right]
        ring) }
  have hconv_slice : Convex ℝ {p : 𝒳 × ℝ | saddleClosureFst L p.1 y ≤ (p.2 : EReal)} := by
    simpa only [saddleClosureFst_def] using
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ 𝒳)
        (TauCeti.fenchelConjugate (innerₗ 𝒳) (fun x' ↦ L x' y))
  exact hconv_slice.linear_preimage φ

private lemma lowerSemicontinuous_coe_real_add {P : Type*} [TopologicalSpace P]
    {g : P → ℝ} {f : P → EReal} (hg : Continuous g) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun p ↦ (g p : EReal) + f p) := by
  intro p t ht
  dsimp only at ht
  have hfp_nb : f p ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.add_bot] at ht
    exact not_lt_bot ht
  have ht_nt : t ≠ ⊤ := fun htop ↦ by
    rw [htop] at ht
    exact not_top_lt ht
  have hsplit : ∃ (δ s : ℝ), 0 < δ ∧ (s : EReal) < f p ∧ t < ((g p - δ + s : ℝ) : EReal) := by
    induction t with
    | top => exact absurd rfl ht_nt
    | bot =>
      generalize hfp : f p = z at ht hfp_nb
      induction z with
      | bot => exact absurd rfl hfp_nb
      | top => exact ⟨1, 0, zero_lt_one, EReal.coe_lt_top _, EReal.bot_lt_coe _⟩
      | coe r => exact ⟨1, r - 1, zero_lt_one, EReal.coe_lt_coe_iff.mpr (by linarith),
          EReal.bot_lt_coe _⟩
    | coe t₀ =>
      generalize hfp : f p = z at ht hfp_nb
      induction z with
      | bot => exact absurd rfl hfp_nb
      | top =>
        refine ⟨1, t₀ - g p + 2, zero_lt_one, EReal.coe_lt_top _, EReal.coe_lt_coe_iff.mpr ?_⟩
        linarith
      | coe r =>
        have hlt : t₀ < g p + r := EReal.coe_lt_coe_iff.mp (by rw [EReal.coe_add]; exact ht)
        let ε : ℝ := (g p + r - t₀) / 3
        have hε : 0 < ε := by dsimp only [ε]; linarith
        refine ⟨ε, r - ε, hε, EReal.coe_lt_coe_iff.mpr (by linarith),
          EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith)⟩
  obtain ⟨δ, s, hδ, hs_lt, hsum_lt⟩ := hsplit
  have h1 : ∀ᶠ q in 𝓝 p, g p - δ < g q :=
    (hg.tendsto p).eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ q in 𝓝 p, (s : EReal) < f q := hf p s hs_lt
  filter_upwards [h1, h2] with q hq1 hq2
  refine lt_of_lt_of_le hsum_lt ?_
  generalize hfq : f q = w at hq2 ⊢
  induction w with
  | bot => exact absurd hq2 (not_lt_bot)
  | top => rw [EReal.coe_add_top]; exact le_top
  | coe r' =>
    rw [EReal.coe_lt_coe_iff] at hq2
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private lemma lsc_saddleParent (L : 𝒳 → 𝒴 → EReal) :
    LowerSemicontinuous (saddleParent L) := by
  have heq : saddleParent L =
      fun p : WithLp 2 (𝒳 × 𝒴) ↦
        ⨆ y : 𝒴, ((innerₗ 𝒴 y p.ofLp.2 : ℝ) : EReal) + saddleClosureFst L p.ofLp.1 y := by
    funext p
    rw [saddleParent_def, TauCeti.fenchelConjugate_apply]
    refine iSup_congr fun y ↦ ?_
    rw [sub_eq_add_neg, neg_neg]
  rw [heq]
  refine lowerSemicontinuous_iSup fun y ↦ ?_
  have h1 : Continuous (fun p : WithLp 2 (𝒳 × 𝒴) ↦ innerₗ 𝒴 y p.ofLp.2) :=
    (continuous_const.inner continuous_id).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 𝒳 𝒴))
  have h2 : LowerSemicontinuous (fun p : WithLp 2 (𝒳 × 𝒴) ↦ saddleClosureFst L p.ofLp.1 y) := by
    change LowerSemicontinuous ((fun x ↦ saddleClosureFst L x y) ∘
      (fun p : WithLp 2 (𝒳 × 𝒴) ↦ p.ofLp.1))
    exact (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _).comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 𝒳 𝒴))
  exact lowerSemicontinuous_coe_real_add h1 h2

private lemma mem_saddleSubdiff_of_mem_subdifferential_saddleParent {L : 𝒳 → 𝒴 → EReal}
    (hclosed : IsClosedSaddle L) {x u : 𝒳} {y w : 𝒴}
    (hmem : WithLp.toLp 2 (u, y) ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) (saddleParent L) (WithLp.toLp 2 (x, w))) :
    WithLp.toLp 2 (u, w) ∈ saddleSubdiff L (WithLp.toLp 2 (x, y)) := by
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ 𝒴)
      (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -saddleClosureFst L x y')) w := by
    rw [TauCeti.mem_subdifferential_iff] at hmem ⊢
    refine ⟨by simpa [saddleParent_def] using hmem.1, by simpa [saddleParent_def] using hmem.2.1,
      fun w' ↦ ?_⟩
    have hsp := hmem.2.2 (WithLp.toLp 2 (x, w'))
    simp only [innerₗ_apply_apply, WithLp.prod_inner_apply] at hsp
    simpa [saddleParent_def, innerₗ_apply_apply, inner_sub_left, EReal.coe_sub] using hsp
  have hw_snd : w ∈ TauCeti.subdifferential (innerₗ 𝒴) (fun y' ↦ -saddleClosureSnd L x y') y := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ 𝒴) hy_sub
    have heq : TauCeti.fenchelConjugate (innerₗ 𝒴).flip
        (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -saddleClosureFst L x y')) =
        fun y' ↦ -saddleClosureSnd L x y' := by
      funext y'
      rw [← hclosed.1, saddleClosureSnd_def, flip_innerₗ, neg_neg]
    rw [flip_innerₗ] at heq hrec
    rwa [heq] at hrec
  have hxy_fin_bot : saddleClosureSnd L x y ≠ ⊥ := by
    have hb := TauCeti.ne_top_of_mem_subdifferential (innerₗ 𝒴) hw_snd
    simpa using hb
  have hxy_fin_top : saddleClosureSnd L x y ≠ ⊤ := by
    have ht := TauCeti.ne_bot_of_mem_subdifferential (innerₗ 𝒴) hw_snd
    simpa using ht
  have hfy : saddleParent L (WithLp.toLp 2 (x, w)) + (-saddleClosureSnd L x y) =
      ((innerₗ 𝒴 w y : ℝ) : EReal) := by
    have hrec_eq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ 𝒴)).mp hy_sub
    have hconj_eq : TauCeti.fenchelConjugate (innerₗ 𝒴)
        (TauCeti.fenchelConjugate (innerₗ 𝒴) (fun y' ↦ -saddleClosureFst L x y')) y =
        -saddleClosureSnd L x y := by
      rw [← hclosed.1, saddleClosureSnd_def, neg_neg]
    rw [hconj_eq] at hrec_eq
    simpa [saddleParent_def, innerₗ_apply_apply, real_inner_comm] using hrec_eq
  have hsnd_real : (saddleClosureSnd L x y).toReal =
      (saddleParent L (WithLp.toLp 2 (x, w))).toReal - ⟪y, w⟫_ℝ := by
    have hp_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) hmem
    have hp_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) hmem
    have hsnd_eq : saddleClosureSnd L x y = ((saddleClosureSnd L x y).toReal : EReal) :=
      (EReal.coe_toReal hxy_fin_top hxy_fin_bot).symm
    have hsnd_neg : -saddleClosureSnd L x y =
        ((-(saddleClosureSnd L x y).toReal : ℝ) : EReal) := by
      conv_lhs => rw [hsnd_eq]
      rw [← EReal.coe_neg]
    have hp_eq : saddleParent L (WithLp.toLp 2 (x, w)) =
        ((saddleParent L (WithLp.toLp 2 (x, w))).toReal : EReal) :=
      (EReal.coe_toReal hp_top hp_bot).symm
    have hcoe : ((saddleParent L (WithLp.toLp 2 (x, w))).toReal : EReal) +
        ((-(saddleClosureSnd L x y).toReal : ℝ) : EReal) = ((innerₗ 𝒴 w y : ℝ) : EReal) := by
      rw [← hp_eq, ← hsnd_neg]
      exact hfy
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, innerₗ_apply_apply, real_inner_comm] at hcoe
    linarith
  have hu_snd : u ∈ TauCeti.subdifferential (innerₗ 𝒳) (fun x' ↦ saddleClosureSnd L x' y) x := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hxy_fin_bot, hxy_fin_top, fun x' ↦ ?_⟩
    have hp_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) hmem
    have hp_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) hmem
    have hconj_bound : TauCeti.fenchelConjugate (innerₗ 𝒴)
        (fun w' ↦ saddleParent L (WithLp.toLp 2 (x', w'))) y ≤
        ((⟪y, w⟫_ℝ - (saddleParent L (WithLp.toLp 2 (x, w))).toReal - ⟪x' - x, u⟫_ℝ : ℝ) :
          EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ 𝒴) fun w' ↦ ?_
      have hsp := TauCeti.add_le_of_mem_subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) hmem
        (WithLp.toLp 2 (x', w'))
      simp only [innerₗ_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub] at hsp
      have hsub_le : (saddleParent L (WithLp.toLp 2 (x, w))) +
          ((⟪x' - x, u⟫_ℝ + ⟪w' - w, y⟫_ℝ : ℝ) : EReal) ≤ saddleParent L (WithLp.toLp 2 (x', w')) :=
        hsp
      generalize hz : saddleParent L (WithLp.toLp 2 (x', w')) = z at hsub_le ⊢
      induction z with
      | bot =>
        rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_add] at hsub_le
        exact absurd hsub_le (not_le_of_gt (EReal.bot_lt_coe _))
      | top => simp
      | coe r' =>
        rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_le
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm]
        have hin : ⟪w' - w, y⟫_ℝ = ⟪y, w'⟫_ℝ - ⟪y, w⟫_ℝ := by
          rw [inner_sub_left, real_inner_comm (x := w'), real_inner_comm (x := w)]
        linarith
    have hneg_snd : -saddleClosureSnd L x' y =
        TauCeti.fenchelConjugate (innerₗ 𝒴)
          (fun w' ↦ saddleParent L (WithLp.toLp 2 (x', w'))) y := by
      rw [← hclosed.1, saddleClosureSnd_def, neg_neg]
      rfl
    rw [← hneg_snd] at hconj_bound
    have hneg_flip := EReal.neg_le_neg_iff.mpr hconj_bound
    rw [neg_neg, ← EReal.coe_neg] at hneg_flip
    rw [← EReal.coe_toReal hxy_fin_top hxy_fin_bot, hsnd_real, ← EReal.coe_add, innerₗ_apply_apply]
    refine le_trans (le_of_eq ?_) hneg_flip
    rw [EReal.coe_eq_coe_iff]
    ring
  have h_cl_eq : saddleClosureFst L x y = saddleClosureSnd L x y := by
    have hbic := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential
      (innerₗ 𝒳) hu_snd
    rw [flip_innerₗ] at hbic
    have hleft : saddleClosureFst (saddleClosureSnd L) x y = saddleClosureSnd L x y := hbic
    rwa [hclosed.2] at hleft
  have h_L_eq : L x y = saddleClosureSnd L x y := by
    have h1 : saddleClosureSnd L x y ≤ L x y := h_cl_eq ▸ saddleClosureFst_le L x y
    exact le_antisymm (le_saddleClosureSnd L x y) h1
  rw [mem_saddleSubdiff_iff, TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  refine ⟨⟨h_L_eq ▸ hxy_fin_bot, h_L_eq ▸ hxy_fin_top, fun x' ↦ ?_⟩,
    ⟨by simpa [h_L_eq] using hxy_fin_top,
     by simpa [h_L_eq] using hxy_fin_bot, fun y' ↦ ?_⟩⟩
  · have hsnd_real' := EReal.coe_toReal hxy_fin_top hxy_fin_bot
    let c : ℝ := (saddleClosureSnd L x y).toReal - ⟪x, u⟫_ℝ
    have hmin : ∀ z : 𝒳, ((innerₗ 𝒳 z u + c : ℝ) : EReal) ≤ saddleClosureSnd L z y := fun z ↦ by
      have hz := TauCeti.add_le_of_mem_subdifferential (innerₗ 𝒳) hu_snd z
      rw [← hsnd_real', ← EReal.coe_add] at hz
      refine le_trans (le_of_eq ?_) hz
      rw [EReal.coe_eq_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, inner_sub_left]
      dsimp only [c]; ring
    have hcl_min := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ 𝒳) hmin x'
    rw [flip_innerₗ] at hcl_min
    have hfst_snd : saddleClosureFst (saddleClosureSnd L) x' y = saddleClosureFst L x' y :=
      congrFun (congrFun hclosed.2 x') y
    change _ ≤ saddleClosureFst (saddleClosureSnd L) x' y at hcl_min
    rw [hfst_snd] at hcl_min
    refine le_trans ?_ ((le_trans hcl_min (saddleClosureFst_le L x' y)))
    rw [h_L_eq, ← hsnd_real', ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
      inner_sub_left, innerₗ_apply_apply]
    dsimp only [c]; ring_nf; exact le_rfl
  · have hw_ineq := TauCeti.add_le_of_mem_subdifferential (innerₗ 𝒴) hw_snd y'
    rw [h_L_eq]
    exact hw_ineq.trans (EReal.neg_le_neg_iff.mpr (le_saddleClosureSnd L x y'))

/-- **Rockafellar's (1970) theorem**: for any closed proper extended-real saddle bifunction
$L : \mathcal{X} \to \mathcal{Y} \to \overline{\mathbb{R}}$ on real Hilbert spaces $\mathcal{X},
\mathcal{Y}$, the saddle-subdifferential operator `saddleSubdiff L` is maximally monotone on
`WithLp 2 (𝒳 × 𝒴)`. -/
theorem isMaximalMonotone_saddleSubdiff [CompleteSpace 𝒳] [CompleteSpace 𝒴]
    {L : 𝒳 → 𝒴 → EReal} (hprop : IsProperSaddle L) (hclosed : IsClosedSaddle L) :
    IsMaximalMonotone (saddleSubdiff L) := by
  refine (isSetMonotone_saddleSubdiff L).isMaximalMonotone_of_surjective_id_add fun q ↦ ?_
  have hmaxF : IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) (saddleParent L)) :=
    isMaximalMonotone_subdifferential (saddleParent_proper hprop hclosed)
      (convex_epigraph_saddleParent L) (lsc_saddleParent L)
  obtain ⟨p, hp⟩ := hmaxF.surjective_id_add q
  let x : 𝒳 := p.ofLp.1
  let w : 𝒴 := p.ofLp.2
  let u : 𝒳 := q.ofLp.1 - x
  let y : 𝒴 := q.ofLp.2 - w
  have hmem : WithLp.toLp 2 (u, y) ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (𝒳 × 𝒴))) (saddleParent L)
        (WithLp.toLp 2 (x, w)) := by
    have hq_eq : q - p = WithLp.toLp 2 (u, y) := rfl
    have hp_eq : p = WithLp.toLp 2 (x, w) := rfl
    rwa [← hq_eq, ← hp_eq]
  have hsad := mem_saddleSubdiff_of_mem_subdifferential_saddleParent hclosed hmem
  refine ⟨WithLp.toLp 2 (x, y), ?_⟩
  have hq_eq2 : q - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (u, w) := by
    apply (WithLp.equiv 2 (𝒳 × 𝒴)).injective
    ext <;> simp [u, y, w, x]
  rwa [hq_eq2]

/-- Specialization of Rockafellar's theorem to convex-concave real-valued bifunctions
$L : \mathcal{X} \to \mathcal{Y} \to \mathbb{R}$ that are separately lower semicontinuous in $x$
and upper semicontinuous in $y$. -/
theorem isMaximalMonotone_saddleSubdiff_of_real [CompleteSpace 𝒳] [CompleteSpace 𝒴]
    {L : 𝒳 → 𝒴 → ℝ}
    (hconv : ∀ y : 𝒴, ConvexOn ℝ Set.univ (fun x ↦ L x y))
    (hconc : ∀ x : 𝒳, ConcaveOn ℝ Set.univ (fun y ↦ L x y))
    (hlsc : ∀ y : 𝒴, LowerSemicontinuous (fun x ↦ L x y))
    (husc : ∀ x : 𝒳, UpperSemicontinuous (fun y ↦ L x y)) :
    IsMaximalMonotone (saddleSubdiff (fun x y ↦ (L x y : EReal))) := by
  let L_er : 𝒳 → 𝒴 → EReal := fun x y ↦ (L x y : EReal)
  have hfst : saddleClosureFst L_er = L_er := by
    funext x y
    refine congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ ?_ ?_ ?_) x
    · convert (hconv y).convex_epigraph using 1; ext ⟨z, r⟩; simp [L_er]
    · exact continuous_coe_real_ereal.comp_lowerSemicontinuous
        (hlsc y) EReal.coe_strictMono.monotone
    · intro z; exact EReal.coe_ne_bot _
  have hsnd : saddleClosureSnd L_er = L_er := by
    funext x y
    rw [saddleClosureSnd_def]
    have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (f := fun y' : 𝒴 ↦ (-L x y' : EReal)) ?_ ?_ (fun _ ↦ EReal.coe_ne_bot _)
    · simpa [L_er] using congrArg (fun g : 𝒴 → EReal ↦ -g y) hbi
    · convert (hconc x).neg.convex_epigraph using 1
      ext ⟨z, r⟩; simp [← EReal.coe_neg]
    · exact continuous_coe_real_ereal.comp_lowerSemicontinuous (husc x).neg
        EReal.coe_strictMono.monotone
  have hclosed : IsClosedSaddle L_er := by
    rw [isClosedSaddle_iff, hfst, hsnd, hfst]
    exact ⟨rfl, rfl⟩
  have hprop : IsProperSaddle L_er :=
    ⟨⟨0, fun _ ↦ EReal.coe_ne_top _⟩, ⟨0, fun _ ↦ EReal.coe_ne_bot _⟩⟩
  exact isMaximalMonotone_saddleSubdiff hprop hclosed

end RockafellarSaddle

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for Rockafellar's theorem: on any nontrivial real Hilbert space $H$, the
separable quadratic saddle $L(x, y) = \frac{1}{2}\|x\|^2 - \frac{1}{2}\|y\|^2$ is closed, proper,
convex-concave, and `saddleSubdiff L` is maximally monotone with unique zero $(0, 0)$. -/
private theorem saddleSubdiff_bilinear_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let L : H → H → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2
    IsProperSaddle (fun x y ↦ (L x y : EReal)) ∧
      IsConvexConcave (fun x y ↦ (L x y : EReal)) ∧
      IsMaximalMonotone (saddleSubdiff (fun x y ↦ (L x y : EReal))) ∧
      IsSaddlePoint (fun x y ↦ (L x y : EReal)) 0 0 ∧
      ∃ v : H, v ≠ 0 ∧ L v 0 ≠ L 0 0 := by
  intro L
  have hconv_half : ConvexOn ℝ Set.univ (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    linarith
  have hconv : ∀ y : H, ConvexOn ℝ Set.univ (fun x ↦ L x y) := fun y ↦ by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [L]
    have h1 := hconv_half.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith
  have hconc : ∀ x : H, ConcaveOn ℝ Set.univ (fun y ↦ L x y) := fun x ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [L]
    have h1 := hconv_half.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith
  have hlsc : ∀ y : H, LowerSemicontinuous (fun x ↦ L x y) := fun _ ↦
    (((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).sub continuous_const).lowerSemicontinuous
  have husc : ∀ x : H, UpperSemicontinuous (fun y ↦ L x y) := fun _ ↦
    (continuous_const.sub ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ))).upperSemicontinuous
  have hsp : IsSaddlePoint (fun x y ↦ (L x y : EReal)) 0 0 := by
    refine isSaddlePoint_iff.mpr
      ⟨fun y' ↦ EReal.coe_le_coe_iff.mpr ?_, fun x' ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    · dsimp only [L]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_self, zero_sub, Left.neg_nonpos_iff]; positivity
    · dsimp only [L]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_self, sub_zero]; positivity
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hne_val : L v 0 ≠ L 0 0 := by
    dsimp only [L]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, sub_self]
    exact ne_of_gt (by have := norm_pos_iff.mpr hv; positivity)
  refine ⟨⟨⟨0, fun _ ↦ EReal.coe_ne_top _⟩, ⟨0, fun _ ↦ EReal.coe_ne_bot _⟩⟩,
    ⟨fun y ↦ by convert (hconv y).convex_epigraph using 1; ext ⟨z, r⟩; simp,
     fun x ↦ by convert (hconc x).neg.convex_epigraph using 1; ext ⟨z, r⟩; simp [← EReal.coe_neg]⟩,
    isMaximalMonotone_saddleSubdiff_of_real hconv hconc hlsc husc, hsp, v, hv, hne_val⟩

/-- Sharpness witness for convex-concavity order: the swapped function $L(x, y) = -x^2 + y^2$ on
$\mathbb{R} \times \mathbb{R}$ is convex in $y$ and concave in $x$, yet `saddleSubdiff L` has
empty graph and is not maximally monotone. -/
theorem not_isMaximalMonotone_swapped_saddle :
    let L : ℝ → ℝ → EReal := fun x y ↦ ((-x ^ 2 + y ^ 2 : ℝ) : EReal)
    (∀ x : ℝ, ConvexOn ℝ Set.univ (fun y ↦ -x ^ 2 + y ^ 2)) ∧
      (∀ y : ℝ, ConcaveOn ℝ Set.univ (fun x ↦ -x ^ 2 + y ^ 2)) ∧
      (∀ p q : WithLp 2 (ℝ × ℝ), q ∉ saddleSubdiff L p) ∧
      ¬ IsMaximalMonotone (saddleSubdiff L) := by
  intro L
  have hconv_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hno : ∀ p q : WithLp 2 (ℝ × ℝ), q ∉ saddleSubdiff L p := by
    intro p q hmem
    rw [mem_saddleSubdiff_iff, TauCeti.mem_subdifferential_coe_iff] at hmem
    set x : ℝ := p.ofLp.1
    set u : ℝ := q.ofLp.1
    set t : ℝ := |2 * x + u| + 1
    have ht_pos : 0 < t := by positivity
    have hineq := hmem.1 (x + t)
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hineq
    have hquad : t ^ 2 + (2 * x + u) * t ≤ 0 := by nlinarith
    have hneg : -t < 2 * x + u := by linarith [neg_abs_le (2 * x + u)]
    have hmul : -t * t < (2 * x + u) * t := mul_lt_mul_of_pos_right hneg ht_pos
    nlinarith
  refine ⟨fun x ↦ (convexOn_const _ convex_univ).add hconv_sq,
    fun y ↦ hconv_sq.neg.add (concaveOn_const _ convex_univ), hno, fun hmax ↦ ?_⟩
  obtain ⟨⟨p, q⟩, hmem⟩ := hmax.graph_nonempty
  exact hno p q hmem

private noncomputable def nonClosedSqrtFun (x : ℝ) : EReal :=
  if x < 0 then ⊤ else if x = 0 then (1 : EReal) else ((-Real.sqrt x : ℝ) : EReal)

private lemma convex_epigraph_nonClosedSqrtFun :
    Convex ℝ {p : ℝ × ℝ | nonClosedSqrtFun p.1 ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, nonClosedSqrtFun] at hx₁ hx₂ ⊢
  by_cases h1 : x₁ < 0
  · simp [h1] at hx₁
  · by_cases h2 : x₂ < 0
    · simp [h2] at hx₂
    · have hx1_nn : 0 ≤ x₁ := not_lt.mp h1
      have hx2_nn : 0 ≤ x₂ := not_lt.mp h2
      have hcomb_nn : 0 ≤ a * x₁ + b * x₂ :=
        add_nonneg (mul_nonneg ha hx1_nn) (mul_nonneg hb hx2_nn)
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, not_lt.mpr hcomb_nn,
        ↓reduceIte]
      have hsqrt_conc : a * Real.sqrt x₁ + b * Real.sqrt x₂ ≤
          Real.sqrt (a * x₁ + b * x₂) := by
        have hsq : (a * Real.sqrt x₁ + b * Real.sqrt x₂) ^ 2 ≤ a * x₁ + b * x₂ := by
          have h2ab : 2 * (Real.sqrt x₁ * Real.sqrt x₂) ≤ x₁ + x₂ := by
            nlinarith [sq_nonneg (Real.sqrt x₁ - Real.sqrt x₂), Real.sq_sqrt hx1_nn,
              Real.sq_sqrt hx2_nn]
          calc (a * Real.sqrt x₁ + b * Real.sqrt x₂) ^ 2
              = a ^ 2 * Real.sqrt x₁ ^ 2 + b ^ 2 * Real.sqrt x₂ ^ 2 +
                  a * b * (2 * (Real.sqrt x₁ * Real.sqrt x₂)) := by ring
            _ ≤ a ^ 2 * x₁ + b ^ 2 * x₂ + a * b * (x₁ + x₂) := by
                rw [Real.sq_sqrt hx1_nn, Real.sq_sqrt hx2_nn]
                nlinarith [mul_nonneg ha hb]
            _ = (a + b) * (a * x₁ + b * x₂) := by ring
            _ = a * x₁ + b * x₂ := by rw [hab, one_mul]
        exact Real.le_sqrt_of_sq_le hsq
      have hval1 : -Real.sqrt x₁ ≤ r₁ := by
        by_cases hz1 : x₁ = 0
        · simp only [hz1, lt_irrefl, ↓reduceIte, ← EReal.coe_one] at hx₁
          rw [hz1, Real.sqrt_zero, neg_zero]; linarith [EReal.coe_le_coe_iff.mp hx₁]
        · simp only [h1, ↓reduceIte, hz1] at hx₁
          exact EReal.coe_le_coe_iff.mp hx₁
      have hval2 : -Real.sqrt x₂ ≤ r₂ := by
        by_cases hz2 : x₂ = 0
        · simp only [hz2, lt_irrefl, ↓reduceIte, ← EReal.coe_one] at hx₂
          rw [hz2, Real.sqrt_zero, neg_zero]; linarith [EReal.coe_le_coe_iff.mp hx₂]
        · simp only [h2, ↓reduceIte, hz2] at hx₂
          exact EReal.coe_le_coe_iff.mp hx₂
      split_ifs with h0
      · have hx1_0 : x₁ = 0 ∨ a = 0 := by
          by_contra h
          push Not at h
          have hpos : 0 < a * x₁ := mul_pos (lt_of_le_of_ne ha (Ne.symm h.2))
            (lt_of_le_of_ne hx1_nn (Ne.symm h.1))
          linarith [mul_nonneg hb hx2_nn]
        have hx2_0 : x₂ = 0 ∨ b = 0 := by
          by_contra h
          push Not at h
          have hpos : 0 < b * x₂ := mul_pos (lt_of_le_of_ne hb (Ne.symm h.2))
            (lt_of_le_of_ne hx2_nn (Ne.symm h.1))
          linarith [mul_nonneg ha hx1_nn]
        have hr1_ge : a = 0 ∨ 1 ≤ r₁ := by
          rcases hx1_0 with rfl | rfl
          · right; simp only [lt_irrefl, ↓reduceIte, ← EReal.coe_one] at hx₁
            exact EReal.coe_le_coe_iff.mp hx₁
          · exact Or.inl rfl
        have hr2_ge : b = 0 ∨ 1 ≤ r₂ := by
          rcases hx2_0 with rfl | rfl
          · right; simp only [lt_irrefl, ↓reduceIte, ← EReal.coe_one] at hx₂
            exact EReal.coe_le_coe_iff.mp hx₂
          · exact Or.inl rfl
        rw [← EReal.coe_one, EReal.coe_le_coe_iff]
        rcases hr1_ge with rfl | h1' <;> rcases hr2_ge with rfl | h2'
        · linarith
        · rw [zero_mul, zero_add]; rw [zero_add] at hab; rw [hab, one_mul]; exact h2'
        · rw [zero_mul, add_zero]; rw [add_zero] at hab; rw [hab, one_mul]; exact h1'
        · nlinarith
      · rw [EReal.coe_le_coe_iff]
        nlinarith [mul_le_mul_of_nonneg_left hval1 ha, mul_le_mul_of_nonneg_left hval2 hb]

/-- Sharpness witness for the "only if" converse of Rockafellar's theorem: taking
$L(x, y) := f(x)$ where $f(x) = -\sqrt{x}$ for $x > 0$, $1$ for $x = 0$, and $+\infty$ for
$x < 0$ yields a proper convex-concave bifunction that is neither closed nor lower semicontinuous in
$x$, yet `saddleSubdiff L` is still maximally monotone on `WithLp 2 (ℝ × ℝ)`. -/
private theorem nonClosed_isMaximalMonotone_saddle_witness :
    ∃ L : ℝ → ℝ → EReal,
      IsProperSaddle L ∧ IsConvexConcave L ∧ ¬ IsClosedSaddle L ∧
        IsMaximalMonotone (saddleSubdiff L) := by
  let L : ℝ → ℝ → EReal := fun x _ ↦ nonClosedSqrtFun x
  have hprop : IsProperSaddle L :=
    ⟨⟨1, fun _ ↦ by
      dsimp only [L, nonClosedSqrtFun]
      split_ifs with h1 h2
      · norm_num at h1
      · norm_num at h2
      · exact EReal.coe_ne_top _⟩,
     ⟨0, fun x ↦ by
       dsimp only [L, nonClosedSqrtFun]
       split_ifs
       · simp
       · rw [← EReal.coe_one]; exact EReal.coe_ne_bot _
       · exact EReal.coe_ne_bot _⟩⟩
  have hcc : IsConvexConcave L := by
    refine ⟨fun _ ↦ by simpa only [L] using convex_epigraph_nonClosedSqrtFun, fun x ↦ ?_⟩
    dsimp [L]
    generalize -nonClosedSqrtFun x = c
    induction c with
    | bot => simpa only [bot_le, Set.ofPred_true] using (convex_univ : Convex ℝ Set.univ)
    | top => simp [convex_empty]
    | coe s =>
      intro ⟨_, r₁⟩ hr₁ ⟨_, r₂⟩ hr₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.snd_add, smul_eq_mul,
        EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
      linarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb,
        show a * s + b * s = s by rw [← add_mul, hab, one_mul]]
  have hsub_pos : ∀ x : ℝ, 0 < x →
      (-(1 / (2 * Real.sqrt x)) : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) nonClosedSqrtFun x := by
    intro x hx
    rw [TauCeti.mem_subdifferential_iff]
    have hx_nlt : ¬ x < 0 := not_lt.mpr hx.le
    refine ⟨by simp [nonClosedSqrtFun, hx_nlt, hx.ne'],
      by simp [nonClosedSqrtFun, hx_nlt, hx.ne'], fun x' ↦ ?_⟩
    simp only [nonClosedSqrtFun, hx_nlt, ↓reduceIte, hx.ne', innerₗ_apply_apply, RCLike.inner_apply,
      conj_trivial]
    split_ifs with hx'lt hx'eq
    · exact le_top
    · rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff, hx'eq]
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have heq : -Real.sqrt x + -(1 / (2 * Real.sqrt x)) * (0 - x) = -Real.sqrt x / 2 := by
        field_simp [hsq.ne']
        nlinarith [hxx]
      linarith [hsq]
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hx'pos : 0 < x' := lt_of_le_of_ne (not_lt.mp hx'lt) (Ne.symm hx'eq)
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have ham : 2 * Real.sqrt x * Real.sqrt x' ≤ x + x' := by
        nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt x'), Real.sq_sqrt hx.le,
          Real.sq_sqrt hx'pos.le]
      have hterm : -(1 / (2 * Real.sqrt x)) * (x' - x) = (x - x') / (2 * Real.sqrt x) := by
        ring
      rw [hterm]
      have hdiv : -Real.sqrt x + (x - x') / (2 * Real.sqrt x) =
          -(x + x') / (2 * Real.sqrt x) := by
        have h2 : Real.sqrt x * (2 * Real.sqrt x) = 2 * x := by
          nlinarith [Real.sq_sqrt hx.le]
        field_simp [hsq.ne']
        nlinarith [Real.sq_sqrt hx.le]
      rw [hdiv, div_le_iff₀ (by positivity)]
      nlinarith
  have hnot_closed : ¬ IsClosedSaddle L := by
    intro hcl
    have hconj_nonneg : ∀ u : ℝ,
        (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun u := by
      intro u
      let x₀ : ℝ := min 1 (1 / (4 * (|u| + 1) ^ 2))
      have hx₀_pos : 0 < x₀ := by positivity
      have hx₀_nlt : ¬ x₀ < 0 := not_lt.mpr hx₀_pos.le
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun x₀ u
      have hval : nonClosedSqrtFun x₀ = ((-Real.sqrt x₀ : ℝ) : EReal) := by
        simp [nonClosedSqrtFun, hx₀_nlt, hx₀_pos.ne']
      rw [hval, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hsub
      have hux : 0 ≤ u * x₀ - (-Real.sqrt x₀) := by
        have hx₀_le : x₀ ≤ 1 / (4 * (|u| + 1) ^ 2) := min_le_right _ _
        have hsq_le : Real.sqrt x₀ ≤ 1 / (2 * (|u| + 1)) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          calc x₀ ≤ 1 / (4 * (|u| + 1) ^ 2) := hx₀_le
            _ = (1 / (2 * (|u| + 1))) ^ 2 := by field_simp; ring
        have hsqrt_pos : 0 ≤ Real.sqrt x₀ := Real.sqrt_nonneg x₀
        have habs : |u| * Real.sqrt x₀ ≤ 1 / 2 := by
          calc |u| * Real.sqrt x₀ ≤ |u| * (1 / (2 * (|u| + 1))) :=
                mul_le_mul_of_nonneg_left hsq_le (abs_nonneg u)
            _ ≤ 1 / 2 := by
                rw [mul_one_div, div_le_iff₀ (by positivity)]
                linarith [abs_nonneg u]
        have hx₀_sq : x₀ = Real.sqrt x₀ * Real.sqrt x₀ := (Real.mul_self_sqrt hx₀_pos.le).symm
        have hmul_sq : |u| * x₀ = Real.sqrt x₀ * (|u| * Real.sqrt x₀) := by
          conv_lhs => rw [hx₀_sq]
          ring
        have hbound : -(u * x₀) ≤ Real.sqrt x₀ := by
          calc -(u * x₀) ≤ |u * x₀| := neg_le_abs _
            _ = |u| * x₀ := by rw [abs_mul, abs_of_pos hx₀_pos]
            _ = Real.sqrt x₀ * (|u| * Real.sqrt x₀) := hmul_sq
            _ ≤ Real.sqrt x₀ * (1 / 2) := mul_le_mul_of_nonneg_left habs hsqrt_pos
            _ ≤ Real.sqrt x₀ := by linarith
        linarith
      exact le_trans (EReal.coe_le_coe_iff.mpr hux) hsub
    have hle : saddleClosureFst L 0 0 ≤ 0 := by
      rw [saddleClosureFst_def]
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, L]
      exact EReal.sub_nonpos.mpr (hconj_nonneg u)
    have hge : (0 : EReal) ≤ saddleClosureFst L 0 0 := by
      have h_inv_n : ∀ n : ℕ, 0 < n →
          ((-1 / (4 * (n : ℝ)) : ℝ) : EReal) ≤ saddleClosureFst L 0 0 := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hconj_bound : TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun (-(n : ℝ)) ≤
            ((1 / (4 * (n : ℝ)) : ℝ) : EReal) := by
          refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, nonClosedSqrtFun]
          split_ifs with hlt heq
          · exact bot_le
          · rw [heq, mul_zero, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            have h1 : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
            linarith
          · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
            have hx_nn : 0 ≤ x := not_lt.mp hlt
            have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_nn
            have hsq : 0 ≤ ((n : ℝ) * Real.sqrt x - 1 / 2) ^ 2 := sq_nonneg _
            have hmul_nn : 0 ≤ (n : ℝ) * (1 / (4 * (n : ℝ)) -
                (-(n : ℝ) * x - (-Real.sqrt x))) := by
              have hlhs : (n : ℝ) * (1 / (4 * (n : ℝ)) - (-(n : ℝ) * x - (-Real.sqrt x))) =
                  ((n : ℝ) * Real.sqrt x - 1 / 2) ^ 2 := by
                have hn_cancel : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by
                  field_simp [hn_pos.ne']
                calc (n : ℝ) * (1 / (4 * (n : ℝ)) - (-(n : ℝ) * x - (-Real.sqrt x)))
                    = (n : ℝ) * (1 / (4 * (n : ℝ))) +
                        (n : ℝ) ^ 2 * x - (n : ℝ) * Real.sqrt x := by ring
                  _ = 1 / 4 + (n : ℝ) ^ 2 * (Real.sqrt x * Real.sqrt x) -
                        (n : ℝ) * Real.sqrt x := by rw [hn_cancel, hxx]
                  _ = ((n : ℝ) * Real.sqrt x - 1 / 2) ^ 2 := by ring
              linarith
            have hsub_nn := nonneg_of_mul_nonneg_right hmul_nn hn_pos
            linarith
        have hsub_pt : ((0 : ℝ) : EReal) -
              TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun (-(n : ℝ)) ≤
            saddleClosureFst L 0 0 := by
          have hraw := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
            (TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun) (-(n : ℝ)) 0
          simp only [innerₗ_apply_apply, inner_zero_right] at hraw
          exact hraw
        have h0_sub : ((-1 / (4 * (n : ℝ)) : ℝ) : EReal) ≤
            ((0 : ℝ) : EReal) -
              TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun (-(n : ℝ)) := by
          generalize hz : TauCeti.fenchelConjugate (innerₗ ℝ) nonClosedSqrtFun (-(n : ℝ)) = c
            at hconj_bound ⊢
          induction c with
          | bot => simp
          | top => exact absurd hconj_bound (not_le_of_gt (EReal.coe_lt_top _))
          | coe r =>
            rw [EReal.coe_le_coe_iff] at hconj_bound
            rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
            have hneg_div : (-1 / (4 * (n : ℝ)) : ℝ) = -(1 / (4 * (n : ℝ))) := by ring
            linarith [hneg_div]
        exact h0_sub.trans hsub_pt
      refine EReal.ge_of_forall_gt_iff_ge.mp fun t ht ↦ ?_
      have ht_neg : t < 0 := EReal.coe_lt_coe_iff.mp ht
      have hpos_den : 0 < 4 * (-t) := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (4 * (-t)))
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.cast_zero] at hn
        exact absurd hn (not_lt_of_gt (div_pos one_pos hpos_den))
      have htn : t ≤ -1 / (4 * (n : ℝ)) := by
        have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have h1 : 1 < (n : ℝ) * (4 * (-t)) := (div_lt_iff₀ hpos_den).mp hn
        have h2 : 1 / (4 * (n : ℝ)) < -t := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hneg_div : (-1 / (4 * (n : ℝ)) : ℝ) = -(1 / (4 * (n : ℝ))) := by ring
        linarith
      exact (EReal.coe_le_coe_iff.mpr htn).trans (h_inv_n n hn_pos)
    have hfst0 : saddleClosureFst L 0 0 = 0 := le_antisymm hle hge
    have hconv_const_epi : ∀ c : ℝ,
        Convex ℝ {p : ℝ × ℝ | ((c : EReal)) ≤ (p.2 : EReal)} :=
      fun c ⟨_, r₁⟩ hr₁ ⟨_, r₂⟩ hr₂ a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.snd_add, smul_eq_mul,
          EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
        linarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb,
          show a * c + b * c = c by rw [← add_mul, hab, one_mul]]
    have hsnd_lhs : saddleClosureSnd (saddleClosureFst L) 0 0 = 0 := by
      have hconst : (fun y' : ℝ ↦ -saddleClosureFst L 0 y') = fun _ ↦ ((0 : ℝ) : EReal) := by
        funext y'
        change -saddleClosureFst L 0 0 = _
        rw [hfst0, neg_zero]
        rfl
      have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        (f := fun _ : ℝ ↦ ((0 : ℝ) : EReal))
        (hconv_const_epi 0) continuous_const.lowerSemicontinuous (fun _ ↦ EReal.coe_ne_bot _)
      rw [saddleClosureSnd_def, hconst]
      simpa using congrArg (fun g : ℝ → EReal ↦ -g 0) hbi
    have hsnd_rhs : saddleClosureSnd L 0 0 = 1 := by
      have hconst : (fun y' : ℝ ↦ -L 0 y') = fun _ ↦ ((-1 : ℝ) : EReal) := by
        funext y'
        dsimp only [L]
        simp [nonClosedSqrtFun]
      have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        (f := fun _ : ℝ ↦ ((-1 : ℝ) : EReal))
        (hconv_const_epi (-1)) continuous_const.lowerSemicontinuous (fun _ ↦ EReal.coe_ne_bot _)
      rw [saddleClosureSnd_def, hconst]
      have h0 := congrArg (fun g : ℝ → EReal ↦ -g 0) hbi
      simpa using h0
    have hcontra : saddleClosureSnd (saddleClosureFst L) 0 0 = saddleClosureSnd L 0 0 :=
      congrFun (congrFun hcl.1 0) 0
    rw [hsnd_lhs, hsnd_rhs] at hcontra
    norm_num at hcontra
  refine ⟨L, hprop, hcc, hnot_closed, ?_⟩
  refine (isSetMonotone_saddleSubdiff L).isMaximalMonotone_of_surjective_id_add fun q ↦ ?_
  let z : ℝ := q.ofLp.1
  let t₁ : ℝ := min (1 / 2) (1 / (4 * (|z| + 1)))
  let t₂ : ℝ := |z| + 2
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (by positivity)
  have ht₁_le_t₂ : t₁ ≤ t₂ := by
    linarith [min_le_left (1 / 2 : ℝ) (1 / (4 * (|z| + 1))), abs_nonneg z]
  let g : ℝ → ℝ := fun t ↦ t ^ 2 - 1 / (2 * t) - z
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) := by
    refine ContinuousOn.sub (ContinuousOn.sub (continuousOn_pow 2) ?_) continuousOn_const
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun t ht ↦ by linarith [ht.1]
  have hg1 : g t₁ ≤ 0 := by
    have h1 : t₁ ^ 2 ≤ 1 / 4 := by
      have hle : t₁ ≤ 1 / 2 := min_le_left _ _
      nlinarith
    have h2 : 2 * (|z| + 1) ≤ 1 / (2 * t₁) := by
      have hle : t₁ ≤ 1 / (4 * (|z| + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)]
      have : 2 * (|z| + 1) * (2 * t₁) = 4 * (|z| + 1) * t₁ := by ring
      rw [this, ← le_div_iff₀' (by positivity)]
      exact hle
    dsimp only [g]
    linarith [h1, h2, neg_abs_le z, abs_nonneg z]
  have hg2 : 0 ≤ g t₂ := by
    have h1 : |z| + 4 ≤ t₂ ^ 2 := by
      dsimp only [t₂]; nlinarith [abs_nonneg z]
    have h2 : 1 / (2 * t₂) ≤ 1 / 4 := by
      dsimp only [t₂]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg z]
    dsimp only [g]
    linarith [h1, h2, le_abs_self z, abs_nonneg z]
  obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc ht₁_le_t₂ hg_cont ⟨hg1, hg2⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht_mem.1
  let x : ℝ := t ^ 2
  have hx_pos : 0 < x := sq_pos_of_pos ht_pos
  have hsqrt_x : Real.sqrt x = t := Real.sqrt_sq ht_pos.le
  have hz_eq : z - x = -(1 / (2 * Real.sqrt x)) := by
    dsimp only [g] at hgt
    rw [hsqrt_x]
    linarith
  refine ⟨WithLp.toLp 2 (x, q.ofLp.2), ?_⟩
  rw [mem_saddleSubdiff_iff]
  refine ⟨?_, ?_⟩
  · have hsub1 : (q - WithLp.toLp 2 (x, q.ofLp.2)).ofLp.1 = -(1 / (2 * Real.sqrt x)) := by
      simpa only [WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_toLp] using hz_eq
    simpa only [WithLp.ofLp_toLp, L, hsub1] using hsub_pos x hx_pos
  · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_self, L]
    have hnx : ¬ x < 0 := not_lt.mpr hx_pos.le
    have hval : -nonClosedSqrtFun x = ((Real.sqrt x : ℝ) : EReal) := by
      simp [nonClosedSqrtFun, hnx, hx_pos.ne', ← EReal.coe_neg]
    simp_rw [hval]
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y'
    simp [innerₗ_apply_apply]

end Witnesses

end MonotoneOperator
