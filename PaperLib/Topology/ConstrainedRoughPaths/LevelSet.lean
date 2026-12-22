module

public import PaperLib.Topology.ConstrainedRoughPaths.ChenGroup
public import PaperLib.Topology.ConstrainedRoughPaths.Skorokhod
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quadratic Level-Set Tangential Constraints and Skorokhod Rough Lifts

This module develops step-two rough path constraints in both smooth quadric level-set geometry and
unilateral boundary reflection on $[0, \infty)$. Given a bilinear map $B: V \to_R V \to_R W$, a
transpose-compatible linear endomorphism $\sigma: W \to_R W$, and a $\sigma$-invariant linear
functional $\widehat{Q}: W \to_R F$, we construct the induced symmetric bilinear form
$Q(u, v) = \widehat{Q}(B(u, v))$, establish the universal rough Taylor–Itô level-set identity for
Chen-multiplicative two-parameter maps, prove the equivalence between quadric level-set invariance
$Q(x(t), x(t)) = c$ and the balanced step-two rough tangential constraint
$Q(x(s), (Z(s, t))_1) + \widehat{Q}((Z(s, t))_2) = 0$ on $\mathcal{G}_{B,\sigma}$,
separate geometric Stratonovich and non-geometric Itô-compensated circle rough paths on
$S^1 \subseteq \mathbb{R}^2$, and construct the canonical scalar geometric rough path lift of the
one-dimensional Skorokhod reflection map together with its $(\alpha, 2\alpha)$-Hölder and
subcritical $(\beta, 2\beta)$-Hölder interpolation estimates.

## Main declarations

- `RoughPath.anchoredTrace`: anchored first-level trajectory $x(t) = x_0 + (Z(t_0, t))_1$ of a
  two-parameter map $Z: T \times T \to V \times W$, with basepoint evaluation
  (`RoughPath.IsChenMultiplicativeOn.anchoredTrace_basepoint`) and Chasles increment identity
  (`RoughPath.IsChenMultiplicativeOn.anchoredTrace_add_fst`).
- `RoughPath.quadricForm`, `RoughPath.quadricForm_symm`: the bilinear form
  $Q(u, v) = \widehat{Q}(B(u, v))$ induced by $B$ and $\widehat{Q}$, and its symmetry when
  $\sigma(B(u, v)) = B(v, u)$ and $\widehat{Q} \circ \sigma = \widehat{Q}$.
- `RoughPath.IsRoughTangentialOn`, `RoughPath.IsRoughTangential`: the step-two rough tangential
  constraint $Q(x(s), (Z(s, t))_1) + \widehat{Q}((Z(s, t))_2) = 0$ on $S \subseteq T$ or globally
  on $T$.
- `RoughPath.quadricForm_anchoredTrace_sub`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn_real`: the universal rough
  Taylor–Itô level-set identity and the equivalence between level-set membership and the rough
  tangential constraint for geometric Chen-multiplicative rough paths.
- `RoughPath.unitCirclePath`, `RoughPath.circleStratonovichStepTwo`, `RoughPath.circleItoStepTwo`:
  explicit Stratonovich and Itô-compensated step-two lifts over the unit circle
  $S^1 \subseteq \mathbb{R}^2$, showing that the Stratonovich lift is geometric and rough
  tangential whereas the Itô-compensated lift retains the same $S^1$-valued trace while leaving the
  geometric locus and incurring normal curvature residual $-(t - s)$.
- `RoughPath.skorokhodStepTwoLift`, `RoughPath.isChenMultiplicative_skorokhodStepTwoLift`,
  `RoughPath.isGeometricStepTwo_skorokhodStepTwoLift`, `RoughPath.abs_fst_skorokhodStepTwoLift_le`,
  `RoughPath.abs_snd_skorokhodStepTwoLift_le`, `RoughPath.abs_fst_skorokhodStepTwoLift_sub_le`,
  `RoughPath.abs_snd_skorokhodStepTwoLift_sub_le`: the canonical scalar geometric rough path lift
  of `RoughPath.skorokhodReflect` and its Hölder and subcritical Hölder stability bounds.

## Source correspondence

-
  `RoughPath.anchoredTrace`, `RoughPath.quadricForm`, `RoughPath.IsRoughTangentialOn`,
  `RoughPath.IsRoughTangential`, `RoughPath.quadricForm_anchoredTrace_sub`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn`,
  `RoughPath.circleStratonovichStepTwo`, `RoughPath.circleItoStepTwo`,
  `RoughPath.skorokhodStepTwoLift`
-
  `RoughPath.anchoredTrace`, `RoughPath.anchoredTrace_def`, `RoughPath.anchoredTrace_apply`,
  `RoughPath.quadricForm`, `RoughPath.quadricForm_def`, `RoughPath.quadricForm_apply`,
  `RoughPath.IsRoughTangentialOn`, `RoughPath.isRoughTangentialOn_def`,
  `RoughPath.isRoughTangentialOn_iff`, `RoughPath.IsRoughTangential`,
  `RoughPath.isRoughTangential_def`, `RoughPath.isRoughTangential_iff`,
  `RoughPath.isRoughTangentialOn_univ`, `RoughPath.IsRoughTangential.isRoughTangentialOn`,
  `RoughPath.IsRoughTangentialOn.mono`, `RoughPath.skorokhodStepTwoLift`,
  `RoughPath.skorokhodStepTwoLift_def`, `RoughPath.fst_skorokhodStepTwoLift`,
  `RoughPath.snd_skorokhodStepTwoLift`
-
  `RoughPath.IsChenMultiplicativeOn.anchoredTrace_basepoint`,
  `RoughPath.IsChenMultiplicative.anchoredTrace_basepoint`,
  `RoughPath.IsChenMultiplicativeOn.anchoredTrace_add_fst`,
  `RoughPath.IsChenMultiplicative.anchoredTrace_add_fst`, `RoughPath.quadricForm_symm`,
  `RoughPath.quadricForm_anchoredTrace_sub`,
  `RoughPath.quadricForm_anchoredTrace_sub_of_isGeometricStepTwo`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn_real`,
  `RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential_real`,
  `RoughPath.traceLinearMap_finTwoTranspose`,
  `RoughPath.quadricForm_finTwoOuterProd_traceLinearMap`, `RoughPath.unitCirclePath`,
  `RoughPath.unitCirclePath_def`, `RoughPath.unitCirclePath_apply_zero`,
  `RoughPath.unitCirclePath_apply_one`, `RoughPath.unitCirclePath_zero`,
  `RoughPath.quadricForm_unitCirclePath`, `RoughPath.circleStratonovichStepTwo`,
  `RoughPath.circleStratonovichStepTwo_def`, `RoughPath.fst_circleStratonovichStepTwo`,
  `RoughPath.snd_circleStratonovichStepTwo`,
  `RoughPath.isChenMultiplicative_circleStratonovichStepTwo`,
  `RoughPath.isGeometricStepTwo_circleStratonovichStepTwo`,
  `RoughPath.anchoredTrace_circleStratonovichStepTwo`,
  `RoughPath.fst_circleStratonovichStepTwo_zero_pi`,
  `RoughPath.fst_circleStratonovichStepTwo_zero_pi_ne_zero`,
  `RoughPath.quadricForm_anchoredTrace_circleStratonovichStepTwo`,
  `RoughPath.isRoughTangential_circleStratonovichStepTwo`, `RoughPath.circleItoStepTwo`,
  `RoughPath.circleItoStepTwo_def`, `RoughPath.fst_circleItoStepTwo`,
  `RoughPath.snd_circleItoStepTwo`, `RoughPath.circleItoStepTwo_eq_chenMul`,
  `RoughPath.isChenMultiplicative_circleItoStepTwo`, `RoughPath.anchoredTrace_circleItoStepTwo`,
  `RoughPath.quadricForm_anchoredTrace_circleItoStepTwo`,
  `RoughPath.isGeometricStepTwo_circleItoStepTwo_iff`,
  `RoughPath.not_isGeometricStepTwo_circleItoStepTwo`,
  `RoughPath.quadricForm_anchoredTrace_circleItoStepTwo_add_trace`,
  `RoughPath.not_isRoughTangential_circleItoStepTwo`
-
  `RoughPath.skorokhodStepTwoLift_diag`, `RoughPath.isChenMultiplicative_skorokhodStepTwoLift`,
  `RoughPath.isGeometricStepTwo_skorokhodStepTwoLift`,
  `RoughPath.anchoredTrace_skorokhodStepTwoLift`,
  `RoughPath.anchoredTrace_skorokhodStepTwoLift_nonneg`,
  `RoughPath.abs_fst_skorokhodStepTwoLift_le`, `RoughPath.abs_snd_skorokhodStepTwoLift_le`,
  `RoughPath.abs_fst_skorokhodStepTwoLift_sub_le`, `RoughPath.abs_snd_skorokhodStepTwoLift_sub_le`,
  `RoughPath.exists_skorokhodStepTwoLift_ne_zero`
-/

@[expose] public section

open scoped NNReal

namespace RoughPath

/-! ### Anchored first-level trajectories -/

section AnchoredTrace

/-- The anchored first-level trajectory $t \mapsto x_0 + (Z(t_0, t))_1$ associated with $x_0 \in V$,
basepoint $t_0 \in T$, and $Z : T \times T \to V \times W$. -/
def anchoredTrace {T V W : Type*} [Add V] (x₀ : V) (t₀ : T) (Z : T × T → V × W) (t : T) : V :=
  x₀ + (Z (t₀, t)).1

/-- Definitional expansion of `RoughPath.anchoredTrace` as a single-parameter map $T \to V$. -/
theorem anchoredTrace_def {T V W : Type*} [Add V] (x₀ : V) (t₀ : T) (Z : T × T → V × W) :
    anchoredTrace x₀ t₀ Z = fun t ↦ x₀ + (Z (t₀, t)).1 := rfl

/-- Pointwise evaluation of `RoughPath.anchoredTrace` at $t \in T$. -/
@[simp, grind =]
theorem anchoredTrace_apply {T V W : Type*} [Add V] (x₀ : V) (t₀ : T) (Z : T × T → V × W) (t : T) :
    anchoredTrace x₀ t₀ Z t = x₀ + (Z (t₀, t)).1 := rfl

section MultiplicativeTrace

variable {R V W T : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W]

/-- For a two-parameter map $Z$ that is Chen-multiplicative on $S \subseteq T$ with $t_0 \in S$,
the anchored trajectory at $t_0$ evaluates to $x_0$. -/
theorem IsChenMultiplicativeOn.anchoredTrace_basepoint {B : V →ₗ[R] V →ₗ[R] W}
    {Z : T × T → V × W} {S : Set T} (hZ : IsChenMultiplicativeOn B Z S)
    (x₀ : V) {t₀ : T} (ht₀ : t₀ ∈ S) :
    anchoredTrace x₀ t₀ Z t₀ = x₀ := by
  rw [anchoredTrace_apply, hZ.diag_eq_zero ht₀, Prod.fst_zero, add_zero]

/-- For a globally Chen-multiplicative two-parameter map $Z$, the anchored trajectory at $t_0$
evaluates to $x_0$. -/
theorem IsChenMultiplicative.anchoredTrace_basepoint {B : V →ₗ[R] V →ₗ[R] W}
    {Z : T × T → V × W} (hZ : IsChenMultiplicative B Z) (x₀ : V) (t₀ : T) :
    anchoredTrace x₀ t₀ Z t₀ = x₀ :=
  (hZ.isChenMultiplicativeOn Set.univ).anchoredTrace_basepoint x₀ (Set.mem_univ t₀)

/-- First-level increment law for `RoughPath.anchoredTrace` on $S \subseteq T$: if $Z$ is
Chen-multiplicative on $S$ and $t_0, s, t \in S$, then $x(t) = x(s) + (Z(s, t))_1$. -/
theorem IsChenMultiplicativeOn.anchoredTrace_add_fst {B : V →ₗ[R] V →ₗ[R] W}
    {Z : T × T → V × W} {S : Set T} (hZ : IsChenMultiplicativeOn B Z S)
    (x₀ : V) {t₀ s t : T} (ht₀ : t₀ ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    anchoredTrace x₀ t₀ Z t = anchoredTrace x₀ t₀ Z s + (Z (s, t)).1 := by
  rw [anchoredTrace_apply, anchoredTrace_apply, hZ.fst_add ht₀ hs ht, add_assoc]

/-- Global first-level increment law for `RoughPath.anchoredTrace`: if $Z$ is Chen-multiplicative,
then $x(t) = x(s) + (Z(s, t))_1$ for all $t_0, s, t \in T$. -/
theorem IsChenMultiplicative.anchoredTrace_add_fst {B : V →ₗ[R] V →ₗ[R] W}
    {Z : T × T → V × W} (hZ : IsChenMultiplicative B Z) (x₀ : V) (t₀ s t : T) :
    anchoredTrace x₀ t₀ Z t = anchoredTrace x₀ t₀ Z s + (Z (s, t)).1 :=
  (hZ.isChenMultiplicativeOn Set.univ).anchoredTrace_add_fst x₀
    (Set.mem_univ t₀) (Set.mem_univ s) (Set.mem_univ t)

end MultiplicativeTrace

end AnchoredTrace

/-! ### Quadric bilinear forms and the rough tangential constraint -/

section QuadricFormAndTangential

variable {R V W F T : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [AddCommMonoid F] [Module R F]

/-- The $R$-bilinear form $Q : V \to_R V \to_R F$ induced by an $R$-bilinear map
$B : V \to_R V \to_R W$ and an $R$-linear map $\widehat{Q} : W \to_R F$ via
$Q(u, v) = \widehat{Q}(B(u, v))$. -/
def quadricForm (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F) : V →ₗ[R] V →ₗ[R] F :=
  LinearMap.compr₂ B Qhat

/-- Definitional expansion of `RoughPath.quadricForm` via `LinearMap.compr₂`. -/
theorem quadricForm_def (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F) :
    quadricForm B Qhat = LinearMap.compr₂ B Qhat := rfl

/-- Pointwise evaluation of `RoughPath.quadricForm` on $(u, v) \in V \times V$. -/
@[simp, grind =]
theorem quadricForm_apply (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F) (u v : V) :
    quadricForm B Qhat u v = Qhat (B u v) := rfl

/-- Symmetry of `RoughPath.quadricForm`: if $\sigma : W \to_R W$ satisfies
$\sigma(B(u, v)) = B(v, u)$ for all $u, v \in V$ and $\widehat{Q}(\sigma(w)) = \widehat{Q}(w)$ for
all $w \in W$, then $Q(u, v) = Q(v, u)$ for all $u, v \in V$. -/
theorem quadricForm_symm {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W} {Qhat : W →ₗ[R] F}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w) (u v : V) :
    quadricForm B Qhat u v = quadricForm B Qhat v u := by
  rw [quadricForm_apply, quadricForm_apply, ← hQσ (B u v), hσB u v]

/-- A two-parameter map $Z : T \times T \to V \times W$ anchored at $(x_0, t_0)$ satisfies the
step-two rough tangential constraint for $(B, \widehat{Q})$ on $S \subseteq T$ if
$Q(x(s), (Z(s, t))_1) + \widehat{Q}((Z(s, t))_2) = 0$ for all $s, t \in S$, where
$x(s) = x_0 + (Z(t_0, s))_1$. -/
def IsRoughTangentialOn (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F)
    (x₀ : V) (t₀ : T) (Z : T × T → V × W) (S : Set T) : Prop :=
  ∀ ⦃s t : T⦄, s ∈ S → t ∈ S →
    quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 + Qhat (Z (s, t)).2 = 0

/-- Global step-two rough tangential constraint on all of $T$, defined as
`RoughPath.IsRoughTangentialOn` on `Set.univ`. -/
def IsRoughTangential (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F)
    (x₀ : V) (t₀ : T) (Z : T × T → V × W) : Prop :=
  IsRoughTangentialOn B Qhat x₀ t₀ Z Set.univ

/-- Definitional expansion of `RoughPath.IsRoughTangentialOn`. -/
theorem isRoughTangentialOn_def (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F)
    (x₀ : V) (t₀ : T) (Z : T × T → V × W) (S : Set T) :
    IsRoughTangentialOn B Qhat x₀ t₀ Z S =
      (∀ ⦃s t : T⦄, s ∈ S → t ∈ S →
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 + Qhat (Z (s, t)).2 = 0) := rfl

/-- Pointwise characterization of `RoughPath.IsRoughTangentialOn` on $S \subseteq T$. -/
@[simp, grind =]
theorem isRoughTangentialOn_iff {B : V →ₗ[R] V →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {x₀ : V} {t₀ : T} {Z : T × T → V × W} {S : Set T} :
    IsRoughTangentialOn B Qhat x₀ t₀ Z S ↔
      ∀ ⦃s t : T⦄, s ∈ S → t ∈ S →
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 + Qhat (Z (s, t)).2 = 0 :=
  Iff.rfl

/-- Definitional expansion of `RoughPath.IsRoughTangential`. -/
theorem isRoughTangential_def (B : V →ₗ[R] V →ₗ[R] W) (Qhat : W →ₗ[R] F)
    (x₀ : V) (t₀ : T) (Z : T × T → V × W) :
    IsRoughTangential B Qhat x₀ t₀ Z = IsRoughTangentialOn B Qhat x₀ t₀ Z Set.univ := rfl

/-- Pointwise characterization of `RoughPath.IsRoughTangential` over all $s, t \in T$. -/
@[simp, grind =]
theorem isRoughTangential_iff {B : V →ₗ[R] V →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {x₀ : V} {t₀ : T} {Z : T × T → V × W} :
    IsRoughTangential B Qhat x₀ t₀ Z ↔
      ∀ s t : T,
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 + Qhat (Z (s, t)).2 = 0 := by
  simp [IsRoughTangential, IsRoughTangentialOn]

/-- `RoughPath.IsRoughTangentialOn` on `Set.univ` is `RoughPath.IsRoughTangential`. -/
@[simp high]
theorem isRoughTangentialOn_univ {B : V →ₗ[R] V →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {x₀ : V} {t₀ : T} {Z : T × T → V × W} :
    IsRoughTangentialOn B Qhat x₀ t₀ Z Set.univ ↔ IsRoughTangential B Qhat x₀ t₀ Z :=
  Iff.rfl

/-- Global rough tangentiality implies rough tangentiality on any subset $S \subseteq T$. -/
theorem IsRoughTangential.isRoughTangentialOn {B : V →ₗ[R] V →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {x₀ : V} {t₀ : T} {Z : T × T → V × W}
    (h : IsRoughTangential B Qhat x₀ t₀ Z) (S : Set T) :
    IsRoughTangentialOn B Qhat x₀ t₀ Z S :=
  fun s t _ _ ↦ isRoughTangential_iff.mp h s t

/-- Monotonicity of `RoughPath.IsRoughTangentialOn` under subset inclusion. -/
theorem IsRoughTangentialOn.mono {B : V →ₗ[R] V →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {x₀ : V} {t₀ : T} {Z : T × T → V × W} {S S' : Set T}
    (h : IsRoughTangentialOn B Qhat x₀ t₀ Z S) (hsub : S' ⊆ S) :
    IsRoughTangentialOn B Qhat x₀ t₀ Z S' :=
  fun _ _ hs ht ↦ h (hsub hs) (hsub ht)

end QuadricFormAndTangential

/-! ### Universal rough Taylor–Itô level-set identity and tangential equivalence -/

section RoughTaylorIto

variable {R V W F T : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup F] [Module R F]

/-- Universal rough Taylor–Itô level-set identity: if $\sigma(B(u, v)) = B(v, u)$,
$\widehat{Q} \circ \sigma = \widehat{Q}$, and $Z$ is Chen-multiplicative on $S \subseteq T$ with
$t_0, s, t \in S$, then the increment of $Q(x(\cdot), x(\cdot))$ decomposes into twice the step-two
tangential expression plus $\widehat{Q}$ applied to the geometric shuffle defect
$B((Z(s, t))_1, (Z(s, t))_1) - ((Z(s, t))_2 + \sigma((Z(s, t))_2))$. -/
theorem quadricForm_anchoredTrace_sub {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    {Qhat : W →ₗ[R] F} {Z : T × T → V × W} {S : Set T} (x₀ : V) {t₀ s t : T}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicativeOn B Z S) (ht₀ : t₀ ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) -
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (anchoredTrace x₀ t₀ Z s) =
      (2 : R) • quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 +
        (2 : R) • Qhat (Z (s, t)).2 +
        Qhat (B (Z (s, t)).1 (Z (s, t)).1 - ((Z (s, t)).2 + σ (Z (s, t)).2)) := by
  set xs : V := anchoredTrace x₀ t₀ Z s
  set Δ₁ : V := (Z (s, t)).1
  set Δ₂ : W := (Z (s, t)).2
  have hxt : anchoredTrace x₀ t₀ Z t = xs + Δ₁ := hZ.anchoredTrace_add_fst x₀ ht₀ hs ht
  have hsym : quadricForm B Qhat Δ₁ xs = quadricForm B Qhat xs Δ₁ :=
    quadricForm_symm hσB hQσ Δ₁ xs
  have hexp :
      quadricForm B Qhat (xs + Δ₁) (xs + Δ₁) - quadricForm B Qhat xs xs =
        (2 : R) • quadricForm B Qhat xs Δ₁ + Qhat (B Δ₁ Δ₁) := by
    simp only [map_add, LinearMap.add_apply, hsym, two_smul]
    rw [quadricForm_apply]
    abel
  have hdef :
      Qhat (B Δ₁ Δ₁) = (2 : R) • Qhat Δ₂ + Qhat (B Δ₁ Δ₁ - (Δ₂ + σ Δ₂)) := by
    have h2Δ : (2 : R) • Qhat Δ₂ = Qhat (Δ₂ + σ Δ₂) := by
      rw [map_add, hQσ Δ₂, two_smul]
    rw [h2Δ, ← map_add, add_sub_cancel]
  rw [hxt, hexp, hdef, add_assoc]

/-- Simplified rough Taylor–Itô level-set identity for geometric increments: when
$Z(s, t) \in \mathcal{G}_{B,\sigma}$, the quadratic level-set increment equals twice the rough
tangential expression. -/
theorem quadricForm_anchoredTrace_sub_of_isGeometricStepTwo
    {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {Z : T × T → V × W} {S : Set T} (x₀ : V) {t₀ s t : T}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicativeOn B Z S)
    (hgeom : IsGeometricStepTwo B σ (Z (s, t)))
    (ht₀ : t₀ ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) -
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (anchoredTrace x₀ t₀ Z s) =
      (2 : R) •
        (quadricForm B Qhat (anchoredTrace x₀ t₀ Z s) (Z (s, t)).1 + Qhat (Z (s, t)).2) := by
  rw [quadricForm_anchoredTrace_sub x₀ hσB hQσ hZ ht₀ hs ht]
  rw [isGeometricStepTwo_iff] at hgeom
  rw [← hgeom, sub_self, map_zero, add_zero, smul_add]

/-- Tangential characterization of quadric-constrained geometric rough paths on $S \subseteq T$:
when scalar multiplication by $2$ is injective on $F$, $Z$ is Chen-multiplicative on $S$ with
$t_0 \in S$, every increment $Z(s, t)$ ($s, t \in S$) lies in $\mathcal{G}_{B,\sigma}$, and
$Q(x_0, x_0) = c$, the anchored trajectory stays in $\{v \in V \mid Q(v, v) = c\}$ throughout $S$
if and only if $Z$ satisfies `RoughPath.IsRoughTangentialOn` on $S$. -/
theorem forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn
    {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {Z : T × T → V × W} {S : Set T} {x₀ : V} {t₀ : T} {c : F}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicativeOn B Z S)
    (hgeom : ∀ ⦃s t : T⦄, s ∈ S → t ∈ S → IsGeometricStepTwo B σ (Z (s, t)))
    (ht₀ : t₀ ∈ S) (hx₀ : quadricForm B Qhat x₀ x₀ = c)
    (h2 : Function.Injective fun y : F ↦ (2 : R) • y) :
    (∀ t ∈ S,
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) = c) ↔
      IsRoughTangentialOn B Qhat x₀ t₀ Z S := by
  rw [isRoughTangentialOn_iff]
  constructor
  · intro hconst s t hs ht
    apply h2
    dsimp only
    rw [smul_zero,
      ← quadricForm_anchoredTrace_sub_of_isGeometricStepTwo x₀ hσB hQσ hZ (hgeom hs ht) ht₀ hs ht,
      hconst t ht, hconst s hs, sub_self]
  · intro htan t ht
    have hsub :=
      quadricForm_anchoredTrace_sub_of_isGeometricStepTwo x₀ hσB hQσ hZ (hgeom ht₀ ht) ht₀ ht₀ ht
    rw [htan ht₀ ht, smul_zero, hZ.anchoredTrace_basepoint x₀ ht₀, hx₀] at hsub
    exact sub_eq_zero.mp hsub

/-- Global tangential characterization of quadric-constrained geometric rough paths on $T$. -/
theorem forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential
    {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W} {Qhat : W →ₗ[R] F}
    {Z : T × T → V × W} {x₀ : V} {t₀ : T} {c : F}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicative B Z)
    (hgeom : ∀ s t : T, IsGeometricStepTwo B σ (Z (s, t)))
    (hx₀ : quadricForm B Qhat x₀ x₀ = c)
    (h2 : Function.Injective fun y : F ↦ (2 : R) • y) :
    (∀ t : T,
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) = c) ↔
      IsRoughTangential B Qhat x₀ t₀ Z := by
  rw [← isRoughTangentialOn_univ, ← forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn
    hσB hQσ (hZ.isChenMultiplicativeOn Set.univ) (fun s t _ _ ↦ hgeom s t)
    (Set.mem_univ t₀) hx₀ h2]
  simp

end RoughTaylorIto

section RoughTaylorItoReal

variable {V W F T : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup F] [Module ℝ F]

/-- Real vector space specialization of
`RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn`, automatically discharging
injectivity of multiplication by $2$ on $F$. -/
theorem forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn_real
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} {σ : W →ₗ[ℝ] W} {Qhat : W →ₗ[ℝ] F}
    {Z : T × T → V × W} {S : Set T} {x₀ : V} {t₀ : T} {c : F}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicativeOn B Z S)
    (hgeom : ∀ ⦃s t : T⦄, s ∈ S → t ∈ S → IsGeometricStepTwo B σ (Z (s, t)))
    (ht₀ : t₀ ∈ S) (hx₀ : quadricForm B Qhat x₀ x₀ = c) :
    (∀ t ∈ S,
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) = c) ↔
      IsRoughTangentialOn B Qhat x₀ t₀ Z S :=
  forall_quadricForm_anchoredTrace_eq_iff_isRoughTangentialOn hσB hQσ hZ hgeom ht₀ hx₀
    (smul_right_injective F (two_ne_zero : (2 : ℝ) ≠ 0))

/-- Global real vector space specialization of
`RoughPath.forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential`. -/
theorem forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential_real
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} {σ : W →ₗ[ℝ] W} {Qhat : W →ₗ[ℝ] F}
    {Z : T × T → V × W} {x₀ : V} {t₀ : T} {c : F}
    (hσB : ∀ u v : V, σ (B u v) = B v u) (hQσ : ∀ w : W, Qhat (σ w) = Qhat w)
    (hZ : IsChenMultiplicative B Z)
    (hgeom : ∀ s t : T, IsGeometricStepTwo B σ (Z (s, t)))
    (hx₀ : quadricForm B Qhat x₀ x₀ = c) :
    (∀ t : T,
        quadricForm B Qhat (anchoredTrace x₀ t₀ Z t) (anchoredTrace x₀ t₀ Z t) = c) ↔
      IsRoughTangential B Qhat x₀ t₀ Z :=
  forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential hσB hQσ hZ hgeom hx₀
    (smul_right_injective F (two_ne_zero : (2 : ℝ) ≠ 0))

end RoughTaylorItoReal

/-! ### Unit-circle Stratonovich vs. Itô-compensated rough paths on $S^1 \subseteq \mathbb{R}^2$ -/

section UnitCircleWitnesses

/-- Matrix trace on $M_2(R)$ is invariant under `RoughPath.finTwoTranspose`. -/
theorem traceLinearMap_finTwoTranspose {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.traceLinearMap (Fin 2) R R (finTwoTranspose R M) =
      Matrix.traceLinearMap (Fin 2) R R M := by
  simp only [Matrix.traceLinearMap_apply, Matrix.trace_fin_two, finTwoTranspose_apply]

/-- Composing `RoughPath.finTwoOuterProd` with `Matrix.traceLinearMap` yields the standard dot
product $(u, v) \mapsto u_0 v_0 + u_1 v_1$ on $R^2$. -/
theorem quadricForm_finTwoOuterProd_traceLinearMap {R : Type*} [CommRing R]
    (u v : Fin 2 → R) :
    quadricForm (finTwoOuterProd R) (Matrix.traceLinearMap (Fin 2) R R) u v =
      u 0 * v 0 + u 1 * v 1 := by
  simp only [quadricForm_apply, Matrix.traceLinearMap_apply, Matrix.trace_fin_two,
    finTwoOuterProd_apply]

/-- Standard unit-speed parametrization $\gamma(t) = (\cos t, \sin t)$ of the unit circle
$S^1 \subseteq \mathbb{R}^2$. -/
noncomputable def unitCirclePath (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos t, Real.sin t]

/-- Definitional expansion of `RoughPath.unitCirclePath`. -/
theorem unitCirclePath_def (t : ℝ) :
    unitCirclePath t = ![Real.cos t, Real.sin t] := rfl

/-- First coordinate $\cos t$ of `RoughPath.unitCirclePath`. -/
@[simp, grind =]
theorem unitCirclePath_apply_zero (t : ℝ) :
    unitCirclePath t 0 = Real.cos t := rfl

/-- Second coordinate $\sin t$ of `RoughPath.unitCirclePath`. -/
@[simp, grind =]
theorem unitCirclePath_apply_one (t : ℝ) :
    unitCirclePath t 1 = Real.sin t := rfl

/-- At $t = 0$, `RoughPath.unitCirclePath` evaluates to $(1, 0)$. -/
@[simp, grind =]
theorem unitCirclePath_zero :
    unitCirclePath 0 = ![1, 0] := by
  ext i
  fin_cases i <;> simp

/-- Every point of `RoughPath.unitCirclePath` lies on the Euclidean unit circle
$\{v \in \mathbb{R}^2 \mid Q(v, v) = 1\}$. -/
theorem quadricForm_unitCirclePath (t : ℝ) :
    quadricForm (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
        (unitCirclePath t) (unitCirclePath t) = 1 := by
  rw [quadricForm_finTwoOuterProd_traceLinearMap, unitCirclePath_apply_zero,
    unitCirclePath_apply_one, ← sq, ← sq]
  exact Real.cos_sq_add_sin_sq t

/-- Smooth Stratonovich step-two rough path lift $Z^{\mathrm{Str}}$ of `RoughPath.unitCirclePath`
on $\mathbb{R}^2 \times M_2(\mathbb{R})$, whose second-level increment combines the symmetric chord
outer product $\frac{1}{2}(\gamma(t) - \gamma(s))(\gamma(t) - \gamma(s))^{\mathsf{T}}$ with the
signed circular-segment area $\frac{1}{2}((t - s) - \sin(t - s)) J$. -/
noncomputable def circleStratonovichStepTwo (st : ℝ × ℝ) :
    (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ :=
  (unitCirclePath st.2 - unitCirclePath st.1,
    (1 / 2 : ℝ) •
        finTwoOuterProd ℝ (unitCirclePath st.2 - unitCirclePath st.1)
          (unitCirclePath st.2 - unitCirclePath st.1) +
      ((1 / 2 : ℝ) * ((st.2 - st.1) - Real.sin (st.2 - st.1))) • finTwoSkewMatrix ℝ)

/-- Definitional expansion of `RoughPath.circleStratonovichStepTwo`. -/
theorem circleStratonovichStepTwo_def (st : ℝ × ℝ) :
    circleStratonovichStepTwo st =
      (unitCirclePath st.2 - unitCirclePath st.1,
        (1 / 2 : ℝ) •
            finTwoOuterProd ℝ (unitCirclePath st.2 - unitCirclePath st.1)
              (unitCirclePath st.2 - unitCirclePath st.1) +
          ((1 / 2 : ℝ) * ((st.2 - st.1) - Real.sin (st.2 - st.1))) • finTwoSkewMatrix ℝ) := rfl

/-- First-level chord increment of `RoughPath.circleStratonovichStepTwo`. -/
@[simp, grind =]
theorem fst_circleStratonovichStepTwo (s t : ℝ) :
    (circleStratonovichStepTwo (s, t)).1 = unitCirclePath t - unitCirclePath s := rfl

/-- Second-level matrix increment of `RoughPath.circleStratonovichStepTwo`. -/
@[simp, grind =]
theorem snd_circleStratonovichStepTwo (s t : ℝ) :
    (circleStratonovichStepTwo (s, t)).2 =
      (1 / 2 : ℝ) •
          finTwoOuterProd ℝ (unitCirclePath t - unitCirclePath s)
            (unitCirclePath t - unitCirclePath s) +
        ((1 / 2 : ℝ) * ((t - s) - Real.sin (t - s))) • finTwoSkewMatrix ℝ := rfl

/-- The Stratonovich step-two circle lift `RoughPath.circleStratonovichStepTwo` is globally
Chen-multiplicative on $\mathbb{R}$ with respect to `RoughPath.finTwoOuterProd`. -/
theorem isChenMultiplicative_circleStratonovichStepTwo :
    IsChenMultiplicative (finTwoOuterProd ℝ) circleStratonovichStepTwo := by
  rw [isChenMultiplicative_iff]
  intro s u t
  ext1
  · rw [fst_chenMul, fst_circleStratonovichStepTwo, fst_circleStratonovichStepTwo,
      fst_circleStratonovichStepTwo]
    abel
  · rw [snd_chenMul, fst_circleStratonovichStepTwo, fst_circleStratonovichStepTwo,
      snd_circleStratonovichStepTwo, snd_circleStratonovichStepTwo, snd_circleStratonovichStepTwo]
    have hsin_tu : Real.sin (t - u) = Real.sin t * Real.cos u - Real.cos t * Real.sin u :=
      Real.sin_sub t u
    have hsin_ts : Real.sin (t - s) = Real.sin t * Real.cos s - Real.cos t * Real.sin s :=
      Real.sin_sub t s
    have hsin_us : Real.sin (u - s) = Real.sin u * Real.cos s - Real.cos u * Real.sin s :=
      Real.sin_sub u s
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
        finTwoOuterProd_apply, finTwoSkewMatrix_apply, unitCirclePath_apply_zero, Fin.zero_eta,
        zero_ne_one, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
        finTwoOuterProd_apply, finTwoSkewMatrix_apply, unitCirclePath_apply_zero,
        unitCirclePath_apply_one, Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte, mul_one,
        hsin_tu, hsin_ts, hsin_us]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
        finTwoOuterProd_apply, finTwoSkewMatrix_apply, unitCirclePath_apply_zero,
        unitCirclePath_apply_one, Fin.zero_eta, Fin.mk_one, one_ne_zero, false_and, and_self,
        ↓reduceIte, mul_neg, mul_one, hsin_tu, hsin_ts, hsin_us]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
        finTwoOuterProd_apply, finTwoSkewMatrix_apply, unitCirclePath_apply_one, Fin.mk_one,
        one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
      ring

/-- Every increment of `RoughPath.circleStratonovichStepTwo` belongs to the geometric step-two
shuffle locus of `RoughPath.finTwoOuterProd` and `RoughPath.finTwoTranspose`. -/
theorem isGeometricStepTwo_circleStratonovichStepTwo (s t : ℝ) :
    IsGeometricStepTwo (finTwoOuterProd ℝ) (finTwoTranspose ℝ)
      (circleStratonovichStepTwo (s, t)) := by
  rw [isGeometricStepTwo_iff, fst_circleStratonovichStepTwo, snd_circleStratonovichStepTwo]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
      finTwoTranspose_apply, finTwoOuterProd_apply, finTwoSkewMatrix_apply, Fin.zero_eta,
      Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, mul_zero,
      mul_one, mul_neg, add_zero] <;>
    ring

/-- Anchored at $t_0 = 0$ with $x_0 = \gamma(0) = (1, 0)$, the first-level trace of
`RoughPath.circleStratonovichStepTwo` equals `RoughPath.unitCirclePath`. -/
theorem anchoredTrace_circleStratonovichStepTwo (t : ℝ) :
    anchoredTrace (unitCirclePath 0) 0 circleStratonovichStepTwo t = unitCirclePath t := by
  rw [anchoredTrace_apply, fst_circleStratonovichStepTwo, add_sub_cancel]

/-- Over a half-turn $[0, \pi]$, the first-level chord increment of
`RoughPath.circleStratonovichStepTwo` equals $(-2, 0)$. -/
theorem fst_circleStratonovichStepTwo_zero_pi :
    (circleStratonovichStepTwo (0, Real.pi)).1 = ![-2, 0] := by
  rw [fst_circleStratonovichStepTwo]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.sub_apply, unitCirclePath_apply_zero, Matrix.cons_val_zero,
      Real.cos_pi, Real.cos_zero]
    norm_num
  · simp

/-- Non-constancy witness: the first-level increment of `RoughPath.circleStratonovichStepTwo` on
$[0, \pi]$ is nonzero. -/
theorem fst_circleStratonovichStepTwo_zero_pi_ne_zero :
    (circleStratonovichStepTwo (0, Real.pi)).1 ≠ 0 := by
  intro h
  have h0 : (circleStratonovichStepTwo (0, Real.pi)).1 0 = 0 := congrFun h 0
  rw [fst_circleStratonovichStepTwo_zero_pi] at h0
  norm_num at h0

/-- The anchored trace of `RoughPath.circleStratonovichStepTwo` stays on the unit circle $Q = 1$
for all $t \in \mathbb{R}$. -/
theorem quadricForm_anchoredTrace_circleStratonovichStepTwo (t : ℝ) :
    quadricForm (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
        (anchoredTrace (unitCirclePath 0) 0 circleStratonovichStepTwo t)
        (anchoredTrace (unitCirclePath 0) 0 circleStratonovichStepTwo t) = 1 := by
  rw [anchoredTrace_circleStratonovichStepTwo]
  exact quadricForm_unitCirclePath t

/-- The Stratonovich step-two circle lift satisfies the global rough tangential constraint for the
unit circle $S^1 \subseteq \mathbb{R}^2$. -/
theorem isRoughTangential_circleStratonovichStepTwo :
    IsRoughTangential (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
      (unitCirclePath 0) 0 circleStratonovichStepTwo :=
  (forall_quadricForm_anchoredTrace_eq_iff_isRoughTangential_real
    finTwoTranspose_finTwoOuterProd traceLinearMap_finTwoTranspose
    isChenMultiplicative_circleStratonovichStepTwo isGeometricStepTwo_circleStratonovichStepTwo
    (quadricForm_unitCirclePath 0)).mp quadricForm_anchoredTrace_circleStratonovichStepTwo

/-- Itô-compensated step-two circle increment $\mathbf{W}^{\mathrm{It\hat{o}}}(s, t) =
(\gamma(t) - \gamma(s), \mathbb{X}^{\mathrm{Str}}(s, t) - \frac{1}{2}(t - s) I_2)$. -/
noncomputable def circleItoStepTwo (st : ℝ × ℝ) :
    (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ :=
  (unitCirclePath st.2 - unitCirclePath st.1,
    (circleStratonovichStepTwo st).2 -
      ((1 / 2 : ℝ) * (st.2 - st.1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional expansion of `RoughPath.circleItoStepTwo`. -/
theorem circleItoStepTwo_def (st : ℝ × ℝ) :
    circleItoStepTwo st =
      (unitCirclePath st.2 - unitCirclePath st.1,
        (circleStratonovichStepTwo st).2 -
          ((1 / 2 : ℝ) * (st.2 - st.1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

/-- First-level chord increment of `RoughPath.circleItoStepTwo`. -/
@[simp, grind =]
theorem fst_circleItoStepTwo (s t : ℝ) :
    (circleItoStepTwo (s, t)).1 = unitCirclePath t - unitCirclePath s := rfl

/-- Second-level matrix increment of `RoughPath.circleItoStepTwo`. -/
@[simp, grind =]
theorem snd_circleItoStepTwo (s t : ℝ) :
    (circleItoStepTwo (s, t)).2 =
      (circleStratonovichStepTwo (s, t)).2 -
        ((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Factorization of `RoughPath.circleItoStepTwo` in the step-two Chen group as
`RoughPath.circleStratonovichStepTwo` multiplied by the central Itô quadratic-variation drift
$(0, -\frac{1}{2}(t - s) I_2)$. -/
theorem circleItoStepTwo_eq_chenMul (s t : ℝ) :
    circleItoStepTwo (s, t) =
      chenMul (finTwoOuterProd ℝ) (circleStratonovichStepTwo (s, t))
        (0, -(((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [chenMul_zero_fst_right]
  ext1
  · rw [fst_circleItoStepTwo, fst_circleStratonovichStepTwo]
  · rw [snd_circleItoStepTwo, sub_eq_add_neg]

/-- Despite being non-geometric, `RoughPath.circleItoStepTwo` is globally Chen-multiplicative on
$\mathbb{R}$. -/
theorem isChenMultiplicative_circleItoStepTwo :
    IsChenMultiplicative (finTwoOuterProd ℝ) circleItoStepTwo := by
  rw [isChenMultiplicative_iff]
  intro s u t
  let a : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p q ↦
    -(((1 / 2 : ℝ) * (q - p)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have ha : a s u + a u t = a s t := by
    dsimp [a]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [circleItoStepTwo_eq_chenMul s u, circleItoStepTwo_eq_chenMul u t,
    circleItoStepTwo_eq_chenMul s t]
  calc
    chenMul (finTwoOuterProd ℝ)
        (circleStratonovichStepTwo (s, t)) (0, a s t)
      = chenMul (finTwoOuterProd ℝ)
          (chenMul (finTwoOuterProd ℝ)
            (circleStratonovichStepTwo (s, u)) (circleStratonovichStepTwo (u, t)))
          (0, a s u + a u t) := by
        rw [← isChenMultiplicative_circleStratonovichStepTwo s u t, ha]
    _ = chenMul (finTwoOuterProd ℝ)
          (chenMul (finTwoOuterProd ℝ)
            (circleStratonovichStepTwo (s, u)) (circleStratonovichStepTwo (u, t)))
          (chenMul (finTwoOuterProd ℝ) (0, a s u) (0, a u t)) := by
        rw [chenMul_zero_fst_left]
    _ = chenMul (finTwoOuterProd ℝ)
          (chenMul (finTwoOuterProd ℝ) (circleStratonovichStepTwo (s, u)) (0, a s u))
          (chenMul (finTwoOuterProd ℝ) (circleStratonovichStepTwo (u, t)) (0, a u t)) := by
        rw [← chenMul_assoc,
          chenMul_assoc (finTwoOuterProd ℝ) (circleStratonovichStepTwo (s, u))
            (circleStratonovichStepTwo (u, t)) (0, a s u),
          ← chenMul_zero_fst_comm (finTwoOuterProd ℝ) (a s u) (circleStratonovichStepTwo (u, t)),
          ← chenMul_assoc, chenMul_assoc]

/-- Anchored at $t_0 = 0$ with $x_0 = \gamma(0)$, the first-level trace of
`RoughPath.circleItoStepTwo` coincides with `RoughPath.unitCirclePath`. -/
theorem anchoredTrace_circleItoStepTwo (t : ℝ) :
    anchoredTrace (unitCirclePath 0) 0 circleItoStepTwo t = unitCirclePath t := by
  rw [anchoredTrace_apply, fst_circleItoStepTwo, add_sub_cancel]

/-- The anchored trace of `RoughPath.circleItoStepTwo` lies on the unit circle $Q = 1$ for every
$t \in \mathbb{R}$. -/
theorem quadricForm_anchoredTrace_circleItoStepTwo (t : ℝ) :
    quadricForm (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
        (anchoredTrace (unitCirclePath 0) 0 circleItoStepTwo t)
        (anchoredTrace (unitCirclePath 0) 0 circleItoStepTwo t) = 1 := by
  rw [anchoredTrace_circleItoStepTwo]
  exact quadricForm_unitCirclePath t

/-- An increment `circleItoStepTwo (s, t)` lies in the geometric step-two locus if and only if
$s = t$. -/
theorem isGeometricStepTwo_circleItoStepTwo_iff {s t : ℝ} :
    IsGeometricStepTwo (finTwoOuterProd ℝ) (finTwoTranspose ℝ) (circleItoStepTwo (s, t)) ↔
      s = t := by
  rw [circleItoStepTwo_eq_chenMul,
    isGeometricStepTwo_chenMul_zero_fst_iff (isGeometricStepTwo_circleStratonovichStepTwo s t),
    isAntisymmetricStepTwo_iff]
  constructor
  · intro h
    have h00 :
        (-(((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
          finTwoTranspose ℝ (-(((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) 0 0 =
          0 := by
      rw [h]
      rfl
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, finTwoTranspose_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · rintro rfl
    simp

/-- For every $s \neq t$, the Itô-compensated circle increment `circleItoStepTwo (s, t)` lies
outside the geometric step-two locus $\mathcal{G}_{B,\sigma}$. -/
theorem not_isGeometricStepTwo_circleItoStepTwo {s t : ℝ} (hst : s ≠ t) :
    ¬ IsGeometricStepTwo (finTwoOuterProd ℝ) (finTwoTranspose ℝ) (circleItoStepTwo (s, t)) :=
  mt isGeometricStepTwo_circleItoStepTwo_iff.mp hst

/-- Normal curvature residual of `RoughPath.circleItoStepTwo`: although its trace stays on $S^1$,
the step-two rough tangential expression equals $-(t - s)$ for all $s, t \in \mathbb{R}$. -/
theorem quadricForm_anchoredTrace_circleItoStepTwo_add_trace (s t : ℝ) :
    quadricForm (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
        (anchoredTrace (unitCirclePath 0) 0 circleItoStepTwo s) (circleItoStepTwo (s, t)).1 +
      Matrix.traceLinearMap (Fin 2) ℝ ℝ (circleItoStepTwo (s, t)).2 = -(t - s) := by
  have hstr :
      quadricForm (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
          (anchoredTrace (unitCirclePath 0) 0 circleStratonovichStepTwo s)
          (circleStratonovichStepTwo (s, t)).1 +
        Matrix.traceLinearMap (Fin 2) ℝ ℝ (circleStratonovichStepTwo (s, t)).2 = 0 :=
    isRoughTangential_iff.mp isRoughTangential_circleStratonovichStepTwo s t
  rw [anchoredTrace_circleItoStepTwo, ← anchoredTrace_circleStratonovichStepTwo s,
    fst_circleItoStepTwo, ← fst_circleStratonovichStepTwo s t, snd_circleItoStepTwo, map_sub]
  have htr_id :
      Matrix.traceLinearMap (Fin 2) ℝ ℝ
          (((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = t - s := by
    simp only [map_smul, Matrix.traceLinearMap_apply, Matrix.trace_fin_two, Matrix.one_apply_eq,
      smul_eq_mul]
    ring
  linarith

/-- Negative witness: `RoughPath.circleItoStepTwo` fails the rough tangential constraint on $S^1$
despite being Chen-multiplicative and having unit-circle anchored trace. -/
theorem not_isRoughTangential_circleItoStepTwo :
    ¬ IsRoughTangential (finTwoOuterProd ℝ) (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
      (unitCirclePath 0) 0 circleItoStepTwo := by
  rw [isRoughTangential_iff]
  intro h
  have h01 := h 0 1
  rw [quadricForm_anchoredTrace_circleItoStepTwo_add_trace] at h01
  norm_num at h01

end UnitCircleWitnesses

/-! ### Canonical Skorokhod step-two rough path lift and subcritical Hölder stability -/

section SkorokhodStepTwoLift

/-- Canonical scalar geometric step-two rough path lift $\mathbf{Z}^{\mathrm{Sk}}_a(x)$ of the
one-dimensional Skorokhod reflected path $z = \mathcal{R}_a(x)$, defined by
$\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t) = (z(t) - z(s), \frac{1}{2}(z(t) - z(s))^2)$. -/
noncomputable def skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (skorokhodReflect a x st.2 - skorokhodReflect a x st.1,
    (1 / 2 : ℝ) * (skorokhodReflect a x st.2 - skorokhodReflect a x st.1) ^ 2)

/-- Definitional expansion of `RoughPath.skorokhodStepTwoLift`. -/
theorem skorokhodStepTwoLift_def (a : ℝ) (x : ℝ → ℝ) (st : ℝ × ℝ) :
    skorokhodStepTwoLift a x st =
      (skorokhodReflect a x st.2 - skorokhodReflect a x st.1,
        (1 / 2 : ℝ) * (skorokhodReflect a x st.2 - skorokhodReflect a x st.1) ^ 2) := rfl

/-- First-level increment of `RoughPath.skorokhodStepTwoLift`. -/
@[simp, grind =]
theorem fst_skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) (s t : ℝ) :
    (skorokhodStepTwoLift a x (s, t)).1 = skorokhodReflect a x t - skorokhodReflect a x s := rfl

/-- Second-level scalar increment of `RoughPath.skorokhodStepTwoLift`. -/
@[simp, grind =]
theorem snd_skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) (s t : ℝ) :
    (skorokhodStepTwoLift a x (s, t)).2 =
      (1 / 2 : ℝ) * (skorokhodReflect a x t - skorokhodReflect a x s) ^ 2 := rfl

/-- Diagonal increments of `RoughPath.skorokhodStepTwoLift` vanish. -/
@[simp high]
theorem skorokhodStepTwoLift_diag (a : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    skorokhodStepTwoLift a x (t, t) = 0 := by
  ext <;> simp

/-- For every $a \in \mathbb{R}$ and scalar path $x : \mathbb{R} \to \mathbb{R}$,
`RoughPath.skorokhodStepTwoLift` is globally Chen-multiplicative with respect to scalar
multiplication `LinearMap.mul ℝ ℝ`. -/
theorem isChenMultiplicative_skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) :
    IsChenMultiplicative (LinearMap.mul ℝ ℝ) (skorokhodStepTwoLift a x) := by
  rw [isChenMultiplicative_iff]
  intro s u t
  ext
  · rw [fst_chenMul, fst_skorokhodStepTwoLift, fst_skorokhodStepTwoLift, fst_skorokhodStepTwoLift]
    ring
  · rw [snd_chenMul, fst_skorokhodStepTwoLift, fst_skorokhodStepTwoLift, snd_skorokhodStepTwoLift,
      snd_skorokhodStepTwoLift, snd_skorokhodStepTwoLift, LinearMap.mul_apply']
    ring

/-- Every increment of `RoughPath.skorokhodStepTwoLift` satisfies the scalar geometric shuffle
relation `IsGeometricStepTwo (LinearMap.mul ℝ ℝ) LinearMap.id`. -/
theorem isGeometricStepTwo_skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) (s t : ℝ) :
    IsGeometricStepTwo (LinearMap.mul ℝ ℝ) LinearMap.id (skorokhodStepTwoLift a x (s, t)) := by
  rw [isGeometricStepTwo_iff, fst_skorokhodStepTwoLift, snd_skorokhodStepTwoLift,
    LinearMap.id_apply, LinearMap.mul_apply']
  ring

/-- Anchored at $t_0 = a$ with initial value $\mathcal{R}_a(x)(a)$, the first-level trace of
`RoughPath.skorokhodStepTwoLift` recovers `RoughPath.skorokhodReflect`. -/
theorem anchoredTrace_skorokhodStepTwoLift (a : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    anchoredTrace (skorokhodReflect a x a) a (skorokhodStepTwoLift a x) t =
      skorokhodReflect a x t := by
  rw [anchoredTrace_apply, fst_skorokhodStepTwoLift, add_sub_cancel]

/-- When $x$ is bounded below on $[a, b]$, the anchored trace of `RoughPath.skorokhodStepTwoLift`
takes values in $[0, \infty)$ at every $t \in [a, b]$. -/
theorem anchoredTrace_skorokhodStepTwoLift_nonneg {a b t : ℝ} {x : ℝ → ℝ}
    (hbdd : BddBelow (x '' Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    0 ≤ anchoredTrace (skorokhodReflect a x a) a (skorokhodStepTwoLift a x) t := by
  rw [anchoredTrace_skorokhodStepTwoLift]
  exact skorokhodReflect_nonneg hbdd ht

/-- First-level $\alpha$-Hölder bound for `RoughPath.skorokhodStepTwoLift`: if $x$ is
$(C, \alpha)$-Hölder on $[a, b]$, then $|(\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_1| \le
2 C |t - s|^\alpha$ for all $s, t \in [a, b]$. -/
theorem abs_fst_skorokhodStepTwoLift_le {C α : ℝ≥0} {a b s t : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |(skorokhodStepTwoLift a x (s, t)).1| ≤ 2 * (C : ℝ) * |t - s| ^ (α : ℝ) := by
  have h := (HolderOnWith.skorokhodReflect hx).dist_le ht hs
  rw [Real.dist_eq, Real.dist_eq] at h
  rw [fst_skorokhodStepTwoLift]
  exact h.trans_eq (by push_cast; rfl)

/-- Second-level $2\alpha$-Hölder bound for `RoughPath.skorokhodStepTwoLift`: if $x$ is
$(C, \alpha)$-Hölder on $[a, b]$, then $|(\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_2| \le
2 C^2 |t - s|^{2\alpha}$ for all $s, t \in [a, b]$. -/
theorem abs_snd_skorokhodStepTwoLift_le {C α : ℝ≥0} {a b s t : ℝ} {x : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |(skorokhodStepTwoLift a x (s, t)).2| ≤ 2 * (C : ℝ) ^ 2 * |t - s| ^ (2 * (α : ℝ)) := by
  have h1 := abs_fst_skorokhodStepTwoLift_le hx hs ht
  rw [snd_skorokhodStepTwoLift, ← fst_skorokhodStepTwoLift]
  set Δ : ℝ := (skorokhodStepTwoLift a x (s, t)).1
  have hsq : |Δ| ^ 2 ≤ (2 * (C : ℝ) * |t - s| ^ (α : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg Δ) h1 2
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * Δ ^ 2 := by positivity
  rw [abs_of_nonneg hnonneg, ← sq_abs]
  calc
    (1 / 2 : ℝ) * |Δ| ^ 2
      ≤ (1 / 2 : ℝ) * (2 * (C : ℝ) * |t - s| ^ (α : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 2 * (C : ℝ) ^ 2 * (|t - s| ^ (α : ℝ)) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
    _ = 2 * (C : ℝ) ^ 2 * |t - s| ^ (2 * (α : ℝ)) := by
        rw [← Real.rpow_mul (abs_nonneg (t - s)), mul_comm (α : ℝ) 2]

/-- Subcritical $\beta$-Hölder interpolation bound for the first-level difference of Skorokhod
rough path lifts: if $x$ and $y$ are $(C, \alpha)$-Hölder on $[a, b]$ with $\alpha > 0$ and
$|x(u) - y(u)| \le D$ on $[a, b]$, then for every $\beta \le \alpha$ and $s, t \in [a, b]$,
$|(\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_1 - (\mathbf{Z}^{\mathrm{Sk}}_a(y)(s, t))_1| \le
(4 D)^{1 - \beta/\alpha} (4 C)^{\beta/\alpha} |t - s|^\beta$. -/
theorem abs_fst_skorokhodStepTwoLift_sub_le {C D α β : ℝ≥0} {a b s t : ℝ} {x y : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hy : HolderOnWith C α y (Set.Icc a b))
    (hxy : ∀ u ∈ Set.Icc a b, |x u - y u| ≤ D)
    (hα : 0 < α) (hβα : β ≤ α) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |(skorokhodStepTwoLift a x (s, t)).1 - (skorokhodStepTwoLift a y (s, t)).1| ≤
      (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)) *
        |t - s| ^ (β : ℝ) := by
  have hsub := (holderOnWith_skorokhodReflect_sub_of_abs_sub_le hx hy hxy hα hβα).dist_le ht hs
  rw [Real.dist_eq, Real.dist_eq] at hsub
  have heq :
      (skorokhodStepTwoLift a x (s, t)).1 - (skorokhodStepTwoLift a y (s, t)).1 =
        (skorokhodReflect a x t - skorokhodReflect a y t) -
          (skorokhodReflect a x s - skorokhodReflect a y s) := by
    rw [fst_skorokhodStepTwoLift, fst_skorokhodStepTwoLift]
    ring
  rw [heq]
  refine hsub.trans_eq ?_
  have h2C : (2 * (C + C) : ℝ≥0) = 4 * C := by ring
  rw [h2C]; push_cast; rfl

/-- Subcritical $2\beta$-Hölder interpolation bound for the second-level difference of Skorokhod
rough path lifts: if $x$ and $y$ are $(C, \alpha)$-Hölder on $[a, b]$ with $\alpha > 0$ and
$|x(u) - y(u)| \le D$ on $[a, b]$, then for every $\beta \le \alpha$ and $s, t \in [a, b]$,
$|(\mathbf{Z}^{\mathrm{Sk}}_a(x)(s, t))_2 - (\mathbf{Z}^{\mathrm{Sk}}_a(y)(s, t))_2| \le
\frac{1}{2} (4 D)^{1 - \beta/\alpha} (4 C)^{1 + \beta/\alpha} (b - a)^{\alpha - \beta}
|t - s|^{2\beta}$. -/
theorem abs_snd_skorokhodStepTwoLift_sub_le {C D α β : ℝ≥0} {a b s t : ℝ} {x y : ℝ → ℝ}
    (hx : HolderOnWith C α x (Set.Icc a b)) (hy : HolderOnWith C α y (Set.Icc a b))
    (hxy : ∀ u ∈ Set.Icc a b, |x u - y u| ≤ D)
    (hα : 0 < α) (hβα : β ≤ α) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |(skorokhodStepTwoLift a x (s, t)).2 - (skorokhodStepTwoLift a y (s, t)).2| ≤
      (1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
        (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) * (b - a) ^ ((α : ℝ) - (β : ℝ)) *
        |t - s| ^ (2 * (β : ℝ)) := by
  set Δx : ℝ := (skorokhodStepTwoLift a x (s, t)).1
  set Δy : ℝ := (skorokhodStepTwoLift a y (s, t)).1
  have hfactor :
      |(skorokhodStepTwoLift a x (s, t)).2 - (skorokhodStepTwoLift a y (s, t)).2| =
        (1 / 2 : ℝ) * (|Δx + Δy| * |Δx - Δy|) := by
    have hdiff :
        (skorokhodStepTwoLift a x (s, t)).2 - (skorokhodStepTwoLift a y (s, t)).2 =
          (1 / 2 : ℝ) * ((Δx + Δy) * (Δx - Δy)) := by
      rw [snd_skorokhodStepTwoLift, snd_skorokhodStepTwoLift, ← fst_skorokhodStepTwoLift,
        ← fst_skorokhodStepTwoLift]
      ring
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum_α : |Δx + Δy| ≤ 4 * (C : ℝ) * |t - s| ^ (α : ℝ) := by
    have hx1 := abs_fst_skorokhodStepTwoLift_le hx hs ht
    have hy1 := abs_fst_skorokhodStepTwoLift_le hy hs ht
    exact (abs_add_le Δx Δy).trans (by linarith)
  have hts_le : |t - s| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hba : 0 ≤ b - a := by linarith [hs.1, hs.2]
  have hαβ_nonneg : 0 ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.mpr (by exact_mod_cast hβα)
  have hrpow_split :
      |t - s| ^ (α : ℝ) ≤ (b - a) ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ) := by
    rcases eq_or_lt_of_le (abs_nonneg (t - s)) with h0 | hpos
    · have hα_pos : (0 : ℝ) < α := hα
      rw [← h0, Real.zero_rpow hα_pos.ne']
      positivity
    · calc
        |t - s| ^ (α : ℝ)
          = |t - s| ^ (((α : ℝ) - (β : ℝ)) + (β : ℝ)) := by rw [sub_add_cancel]
        _ = |t - s| ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ) :=
            Real.rpow_add hpos _ _
        _ ≤ (b - a) ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) hts_le hαβ_nonneg) (by positivity)
  have hsum_β :
      |Δx + Δy| ≤ 4 * (C : ℝ) * ((b - a) ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ)) :=
    hsum_α.trans (mul_le_mul_of_nonneg_left hrpow_split (by positivity))
  have hdiff_β := abs_fst_skorokhodStepTwoLift_sub_le hx hy hxy hα hβα hs ht
  have h4C :
      (4 * (C : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)) =
        (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) := by
    have h4C_nonneg : 0 ≤ 4 * (C : ℝ) := by positivity
    rcases eq_or_lt_of_le h4C_nonneg with hC0 | hCpos
    · have hexp_pos : 0 < 1 + (β : ℝ) / (α : ℝ) := by positivity
      rw [← hC0, zero_mul, Real.zero_rpow hexp_pos.ne']
    · rw [Real.rpow_add hCpos, Real.rpow_one]
  have hts_2β : |t - s| ^ (β : ℝ) * |t - s| ^ (β : ℝ) = |t - s| ^ (2 * (β : ℝ)) := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (t - s)), mul_comm (β : ℝ) 2]
  rw [hfactor]
  have hprod :
      |Δx + Δy| * |Δx - Δy| ≤
        (4 * (C : ℝ) * ((b - a) ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ))) *
          ((4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)) *
            |t - s| ^ (β : ℝ)) :=
    mul_le_mul hsum_β hdiff_β (abs_nonneg _) (by positivity)
  calc
    (1 / 2 : ℝ) * (|Δx + Δy| * |Δx - Δy|)
      ≤ (1 / 2 : ℝ) *
          ((4 * (C : ℝ) * ((b - a) ^ ((α : ℝ) - (β : ℝ)) * |t - s| ^ (β : ℝ))) *
            ((4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ)) *
              |t - s| ^ (β : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
          ((4 * (C : ℝ)) * (4 * (C : ℝ)) ^ ((β : ℝ) / (α : ℝ))) *
          (b - a) ^ ((α : ℝ) - (β : ℝ)) * (|t - s| ^ (β : ℝ) * |t - s| ^ (β : ℝ)) := by
        ring
    _ = (1 / 2 : ℝ) * (4 * (D : ℝ)) ^ (1 - (β : ℝ) / (α : ℝ)) *
          (4 * (C : ℝ)) ^ (1 + (β : ℝ) / (α : ℝ)) * (b - a) ^ ((α : ℝ) - (β : ℝ)) *
          |t - s| ^ (2 * (β : ℝ)) := by
        rw [h4C, hts_2β]

/-- Non-vacuity witness for `RoughPath.skorokhodStepTwoLift`: there exists a continuous path on
$[0, 1]$ whose Skorokhod step-two rough path increment over $[0, 1]$ is nonzero. -/
theorem exists_skorokhodStepTwoLift_ne_zero :
    ∃ x : ℝ → ℝ, ContinuousOn x (Set.Icc 0 1) ∧ skorokhodStepTwoLift 0 x (0, 1) ≠ 0 := by
  refine ⟨fun t ↦ t, continuousOn_id, fun h ↦ ?_⟩
  have h1 : (skorokhodStepTwoLift 0 (fun t ↦ t) (0, 1)).1 = 0 := congrArg Prod.fst h
  rw [fst_skorokhodStepTwoLift, skorokhodReflect_self] at h1
  have hreg : skorokhodRegulator 0 (fun t ↦ t) 1 = 0 := by
    apply le_antisymm
    · exact skorokhodRegulator_le_of_nonneg_monotoneOn (ℓ := fun _ ↦ 0) le_rfl
        (monotoneOn_const) (fun s hs ↦ by linarith [hs.1]) ⟨zero_le_one, le_rfl⟩
    · exact skorokhodRegulator_nonneg (ContinuousOn.bddBelow_image_Icc continuousOn_id)
        ⟨zero_le_one, le_rfl⟩
  rw [skorokhodReflect_def, hreg] at h1
  norm_num at h1

end SkorokhodStepTwoLift

end RoughPath
