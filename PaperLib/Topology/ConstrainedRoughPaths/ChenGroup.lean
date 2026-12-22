module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The Step-Two Chen Group, Multiplicative Increments, and the Geometric Locus

This module develops the step-two Chen group law on a direct-sum product $V \times W$ associated
with a bilinear map $B: V \to_R V \to_R W$, Chen-multiplicative two-parameter maps and their
basepoint-pinned single-parameter characterizations, the geometric step-two shuffle locus
$\{p \in V \times W \mid p_2 + \sigma(p_2) = B(p_1, p_1)\}$, and the central fiber action of
$\sigma$-antisymmetric area elements $\{a \in W \mid a + \sigma(a) = 0\}$.

## Main declarations

- `RoughPath.chenMul`, `RoughPath.chenInv`: the step-two Chen multiplication
  $(x, \mathbb{X}) \star_B (y, \mathbb{Y}) = (x + y, \mathbb{X} + \mathbb{Y} + B(x, y))$ and
  step-two Chen inversion $(x, \mathbb{X})^{-1_B} = (-x, -\mathbb{X} + B(x, x))$ on $V \times W$,
  together with associativity, identity, inverse, cancellation, and continuity laws
  (`RoughPath.continuous_chenMul`, `RoughPath.continuous_chenInv`,
  `RoughPath.continuous_chenMul_clm`, `RoughPath.continuous_chenInv_clm`).
- `RoughPath.IsChenMultiplicativeOn`, `RoughPath.IsChenMultiplicative`: Chen-multiplicativity of a
  two-parameter map $Z: T \times T \to V \times W$ on $S \subseteq T$ or globally on $T$, with
  automatic diagonal vanishing (`RoughPath.IsChenMultiplicativeOn.diag_eq_zero`), time-reversal
  inversion (`RoughPath.IsChenMultiplicativeOn.swap_eq_chenInv`), and first-level Chasles
  additivity (`RoughPath.IsChenMultiplicativeOn.fst_add`).
- `RoughPath.chenIncrement`, `RoughPath.isChenMultiplicativeOn_iff_eq_chenIncrement`,
  `RoughPath.isChenMultiplicative_iff_eq_chenIncrement`: the pinned increment
  $(\delta_B \gamma)(s, t) = \gamma(s)^{-1_B} \star_B \gamma(t)$ of a single-parameter curve
  $\gamma: T \to V \times W$ and the equivalence between Chen-multiplicativity and representation
  as $\delta_B(Z(t_0, \cdot))$.
- `RoughPath.IsGeometricStepTwo`, `RoughPath.IsAntisymmetricStepTwo`: the step-two shuffle relation
  $p_2 + \sigma(p_2) = B(p_1, p_1)$ and the $\sigma$-antisymmetric area relation
  $a + \sigma(a) = 0$,
  together with subgroup closure (`RoughPath.IsGeometricStepTwo.chenMul`,
  `RoughPath.isGeometricStepTwo_chenInv_iff`), central antisymmetric fiber action
  (`RoughPath.chenMul_zero_fst_comm`, `RoughPath.isGeometricStepTwo_chenMul_zero_fst_iff`,
  `RoughPath.IsGeometricStepTwo.sub_snd_isAntisymmetricStepTwo`), and topological closedness
  (`RoughPath.isClosed_setOf_isGeometricStepTwo`).
- `RoughPath.finTwoOuterProd`, `RoughPath.finTwoTranspose`, `RoughPath.finTwoSkewMatrix`,
  `RoughPath.exists_chenMul_ne_comm`, `RoughPath.exists_isChenMultiplicative_ne_zero`,
  `RoughPath.exists_not_isChenMultiplicative`, `RoughPath.exists_isGeometricStepTwo_ne_zero`,
  `RoughPath.exists_not_isGeometricStepTwo`, `RoughPath.exists_isAntisymmetricStepTwo_ne_zero`,
  `RoughPath.exists_not_isAntisymmetricStepTwo`: domain-authentic nontrivial witnesses over any
  nontrivial commutative ring $R$ on $R^2 \times M_2(R)$.

## Source correspondence

-
  `RoughPath.chenMul`,
  `RoughPath.chenInv`,
  `RoughPath.IsChenMultiplicativeOn`,
  `RoughPath.IsChenMultiplicative`,
  `RoughPath.chenIncrement`,
  `RoughPath.IsGeometricStepTwo`,
  `RoughPath.IsAntisymmetricStepTwo`
-
  `RoughPath.chenMul`,
  `RoughPath.chenMul_def`,
  `RoughPath.fst_chenMul`,
  `RoughPath.snd_chenMul`,
  `RoughPath.chenInv`,
  `RoughPath.chenInv_def`,
  `RoughPath.fst_chenInv`,
  `RoughPath.snd_chenInv`,
  `RoughPath.IsChenMultiplicativeOn`,
  `RoughPath.isChenMultiplicativeOn_def`,
  `RoughPath.isChenMultiplicativeOn_iff`,
  `RoughPath.IsChenMultiplicative`,
  `RoughPath.isChenMultiplicative_def`,
  `RoughPath.isChenMultiplicative_iff`,
  `RoughPath.isChenMultiplicativeOn_univ`,
  `RoughPath.IsChenMultiplicative.isChenMultiplicativeOn`,
  `RoughPath.IsChenMultiplicativeOn.mono`,
  `RoughPath.chenIncrement`,
  `RoughPath.chenIncrement_def`,
  `RoughPath.chenIncrement_apply`
-
  `RoughPath.chenMul_assoc`,
  `RoughPath.zero_chenMul`,
  `RoughPath.chenMul_zero`,
  `RoughPath.chenInv_zero`,
  `RoughPath.chenInv_chenMul_cancel`,
  `RoughPath.chenMul_chenInv_cancel`,
  `RoughPath.chenInv_chenInv`,
  `RoughPath.chenInv_chenMul`,
  `RoughPath.chenMul_left_cancel`,
  `RoughPath.chenMul_right_cancel`,
  `RoughPath.eq_chenMul_chenInv_iff`,
  `RoughPath.eq_chenInv_chenMul_iff`,
  `RoughPath.chenMul_ne_comm_of_apply_ne`,
  `RoughPath.continuous_chenMul`,
  `RoughPath.continuous_chenInv`,
  `RoughPath.continuous_chenMul_clm`,
  `RoughPath.continuous_chenInv_clm`,
  `RoughPath.IsChenMultiplicativeOn.diag_eq_zero`,
  `RoughPath.IsChenMultiplicative.diag_eq_zero`,
  `RoughPath.IsChenMultiplicativeOn.swap_eq_chenInv`,
  `RoughPath.IsChenMultiplicative.swap_eq_chenInv`,
  `RoughPath.IsChenMultiplicativeOn.fst_add`,
  `RoughPath.IsChenMultiplicative.fst_add`,
  `RoughPath.IsChenMultiplicativeOn.fst_swap_eq_neg`,
  `RoughPath.IsChenMultiplicative.fst_swap_eq_neg`,
  `RoughPath.IsChenMultiplicativeOn.snd_eq`,
  `RoughPath.IsChenMultiplicative.snd_eq`,
  `RoughPath.chenIncrement_diag`,
  `RoughPath.isChenMultiplicative_chenIncrement`,
  `RoughPath.isChenMultiplicativeOn_chenIncrement`,
  `RoughPath.isChenMultiplicativeOn_iff_eq_chenIncrement`,
  `RoughPath.isChenMultiplicative_iff_eq_chenIncrement`
-
  `RoughPath.IsGeometricStepTwo`,
  `RoughPath.isGeometricStepTwo_def`,
  `RoughPath.isGeometricStepTwo_iff`,
  `RoughPath.IsAntisymmetricStepTwo`,
  `RoughPath.isAntisymmetricStepTwo_def`,
  `RoughPath.isAntisymmetricStepTwo_iff`,
  `RoughPath.isGeometricStepTwo_zero`,
  `RoughPath.isAntisymmetricStepTwo_zero`,
  `RoughPath.IsAntisymmetricStepTwo.neg`,
  `RoughPath.IsAntisymmetricStepTwo.add`,
  `RoughPath.IsAntisymmetricStepTwo.sub`
-
  `RoughPath.IsGeometricStepTwo.chenMul`,
  `RoughPath.IsGeometricStepTwo.chenInv`,
  `RoughPath.isGeometricStepTwo_chenInv_iff`,
  `RoughPath.IsGeometricStepTwo.chenIncrement`,
  `RoughPath.chenMul_zero_fst_left`,
  `RoughPath.chenMul_zero_fst_right`,
  `RoughPath.chenMul_zero_fst_comm`,
  `RoughPath.isGeometricStepTwo_chenMul_zero_fst_iff`,
  `RoughPath.IsGeometricStepTwo.sub_snd_isAntisymmetricStepTwo`,
  `RoughPath.isClosed_setOf_isGeometricStepTwo`,
  `RoughPath.finTwoOuterProd`,
  `RoughPath.finTwoOuterProd_def`,
  `RoughPath.finTwoOuterProd_apply`,
  `RoughPath.finTwoTranspose`,
  `RoughPath.finTwoTranspose_def`,
  `RoughPath.finTwoTranspose_apply`,
  `RoughPath.finTwoTranspose_finTwoOuterProd`,
  `RoughPath.finTwoSkewMatrix`,
  `RoughPath.finTwoSkewMatrix_def`,
  `RoughPath.finTwoSkewMatrix_apply`,
  `RoughPath.finTwoSkewMatrix_ne_zero`,
  `RoughPath.isAntisymmetricStepTwo_finTwoSkewMatrix`,
  `RoughPath.isGeometricStepTwo_zero_finTwoSkewMatrix`,
  `RoughPath.exists_chenMul_ne_comm`,
  `RoughPath.exists_isChenMultiplicative_ne_zero`,
  `RoughPath.exists_not_isChenMultiplicative`,
  `RoughPath.exists_isGeometricStepTwo_ne_zero`,
  `RoughPath.exists_not_isGeometricStepTwo`,
  `RoughPath.exists_isAntisymmetricStepTwo_ne_zero`,
  `RoughPath.exists_not_isAntisymmetricStepTwo`
-/

@[expose] public section

namespace RoughPath

/-! ### Step-two Chen group operations -/

section ChenGroup

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W]

/-- The step-two Chen product on $V \times W$ associated with an $R$-bilinear map
$B : V \to_R V \to_R W$, sending $p = (p_1, p_2)$ and $q = (q_1, q_2)$ to
$(p_1 + q_1, p_2 + q_2 + B(p_1, q_1))$. -/
def chenMul (B : V →ₗ[R] V →ₗ[R] W) (p q : V × W) : V × W :=
  (p.1 + q.1, p.2 + q.2 + B p.1 q.1)

/-- Definitional expansion of `RoughPath.chenMul`. -/
theorem chenMul_def (B : V →ₗ[R] V →ₗ[R] W) (p q : V × W) :
    chenMul B p q = (p.1 + q.1, p.2 + q.2 + B p.1 q.1) :=
  rfl

@[simp, grind =]
theorem fst_chenMul (B : V →ₗ[R] V →ₗ[R] W) (p q : V × W) :
    (chenMul B p q).1 = p.1 + q.1 :=
  rfl

@[simp, grind =]
theorem snd_chenMul (B : V →ₗ[R] V →ₗ[R] W) (p q : V × W) :
    (chenMul B p q).2 = p.2 + q.2 + B p.1 q.1 :=
  rfl

/-- Associativity of the step-two Chen product `RoughPath.chenMul`. -/
theorem chenMul_assoc (B : V →ₗ[R] V →ₗ[R] W) (p q r : V × W) :
    chenMul B (chenMul B p q) r = chenMul B p (chenMul B q r) := by
  ext
  · exact add_assoc p.1 q.1 r.1
  · simp only [snd_chenMul, fst_chenMul, map_add, LinearMap.add_apply]
    abel

@[simp, grind =]
theorem zero_chenMul (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenMul B 0 p = p := by
  ext <;> simp

@[simp, grind =]
theorem chenMul_zero (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenMul B p 0 = p := by
  ext <;> simp

/-- The step-two Chen inverse on $V \times W$ associated with an $R$-bilinear map
$B : V \to_R V \to_R W$, sending $p = (p_1, p_2)$ to $(-p_1, -p_2 + B(p_1, p_1))$. -/
def chenInv (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) : V × W :=
  (-p.1, -p.2 + B p.1 p.1)

/-- Definitional expansion of `RoughPath.chenInv`. -/
theorem chenInv_def (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenInv B p = (-p.1, -p.2 + B p.1 p.1) :=
  rfl

@[simp, grind =]
theorem fst_chenInv (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    (chenInv B p).1 = -p.1 :=
  rfl

@[simp, grind =]
theorem snd_chenInv (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    (chenInv B p).2 = -p.2 + B p.1 p.1 :=
  rfl

@[simp, grind =]
theorem chenInv_zero (B : V →ₗ[R] V →ₗ[R] W) :
    chenInv B 0 = 0 := by
  ext <;> simp

@[simp, grind =]
theorem chenInv_chenMul_cancel (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenMul B (chenInv B p) p = 0 := by
  ext
  · simp
  · simp only [snd_chenMul, snd_chenInv, fst_chenInv, Prod.snd_zero, LinearMap.map_neg₂]
    abel

@[simp, grind =]
theorem chenMul_chenInv_cancel (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenMul B p (chenInv B p) = 0 := by
  ext
  · simp
  · simp only [snd_chenMul, snd_chenInv, fst_chenInv, Prod.snd_zero, map_neg]
    abel

/-- Left cancellation for `RoughPath.chenMul`. -/
theorem chenMul_left_cancel (B : V →ₗ[R] V →ₗ[R] W) {p q r : V × W}
    (h : chenMul B p q = chenMul B p r) : q = r := by
  have h' := congrArg (chenMul B (chenInv B p)) h
  simpa only [← chenMul_assoc, chenInv_chenMul_cancel, zero_chenMul] using h'

/-- Right cancellation for `RoughPath.chenMul`. -/
theorem chenMul_right_cancel (B : V →ₗ[R] V →ₗ[R] W) {p q r : V × W}
    (h : chenMul B p r = chenMul B q r) : p = q := by
  have h' := congrArg (fun z ↦ chenMul B z (chenInv B r)) h
  simpa only [chenMul_assoc, chenMul_chenInv_cancel, chenMul_zero] using h'

/-- Characterizes $p = q \star_B r^{-1_B}$ via right multiplication by $r$. -/
theorem eq_chenMul_chenInv_iff (B : V →ₗ[R] V →ₗ[R] W) (p q r : V × W) :
    p = chenMul B q (chenInv B r) ↔ chenMul B p r = q := by
  constructor
  · rintro rfl
    rw [chenMul_assoc, chenInv_chenMul_cancel, chenMul_zero]
  · rintro rfl
    rw [chenMul_assoc, chenMul_chenInv_cancel, chenMul_zero]

/-- Characterizes $p = q^{-1_B} \star_B r$ via left multiplication by $q$. -/
theorem eq_chenInv_chenMul_iff (B : V →ₗ[R] V →ₗ[R] W) (p q r : V × W) :
    p = chenMul B (chenInv B q) r ↔ chenMul B q p = r := by
  constructor
  · rintro rfl
    rw [← chenMul_assoc, chenMul_chenInv_cancel, zero_chenMul]
  · rintro rfl
    rw [← chenMul_assoc, chenInv_chenMul_cancel, zero_chenMul]

@[simp, grind =]
theorem chenInv_chenInv (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) :
    chenInv B (chenInv B p) = p := by
  apply chenMul_left_cancel B (p := chenInv B p)
  rw [chenMul_chenInv_cancel, chenInv_chenMul_cancel]

/-- Reverse-order inversion $(p \star_B q)^{-1_B} = q^{-1_B} \star_B p^{-1_B}$ for the step-two Chen
product. -/
theorem chenInv_chenMul (B : V →ₗ[R] V →ₗ[R] W) (p q : V × W) :
    chenInv B (chenMul B p q) = chenMul B (chenInv B q) (chenInv B p) := by
  apply chenMul_left_cancel B (p := chenMul B p q)
  rw [chenMul_chenInv_cancel, chenMul_assoc, ← chenMul_assoc B q (chenInv B q) (chenInv B p),
    chenMul_chenInv_cancel, zero_chenMul, chenMul_chenInv_cancel]

/-- Whenever $B(x, y) \neq B(y, x)$, the pure first-level elements $(x, 0)$ and $(y, 0)$ fail to
commute under `RoughPath.chenMul`. -/
theorem chenMul_ne_comm_of_apply_ne {B : V →ₗ[R] V →ₗ[R] W} {x y : V}
    (hxy : B x y ≠ B y x) :
    chenMul B (x, 0) (y, 0) ≠ chenMul B (y, 0) (x, 0) := by
  intro h
  apply hxy
  have hsnd := congrArg Prod.snd h
  simpa using hsnd

end ChenGroup

/-! ### Continuity of step-two Chen operations -/

section ChenTopology

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [TopologicalSpace W] [IsTopologicalAddGroup W]

/-- Continuity of `RoughPath.chenMul` on $(V \times W) \times (V \times W)$ when $V$ and $W$ are
topological additive groups and $(u, v) \mapsto B(u, v)$ is continuous. -/
theorem continuous_chenMul {B : V →ₗ[R] V →ₗ[R] W}
    (hB : Continuous fun uv : V × V ↦ B uv.1 uv.2) :
    Continuous fun pq : (V × W) × (V × W) ↦ chenMul B pq.1 pq.2 := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
  · exact ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)).add
      (hB.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))

/-- Continuity of `RoughPath.chenInv` on $V \times W$ when $V$ and $W$ are topological additive
groups and $(u, v) \mapsto B(u, v)$ is continuous. -/
theorem continuous_chenInv {B : V →ₗ[R] V →ₗ[R] W}
    (hB : Continuous fun uv : V × V ↦ B uv.1 uv.2) :
    Continuous (chenInv B) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.neg
  · exact continuous_snd.neg.add (hB.comp (continuous_fst.prodMk continuous_fst))

end ChenTopology

section ChenNormedCLM

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Continuity of `RoughPath.chenMul` for a continuous $\mathbb{R}$-bilinear map
$B : V \toL[\mathbb{R}] V \toL[\mathbb{R}] W$ between real seminormed spaces, applied via
`ContinuousLinearMap.toLinearMap₁₂`. -/
theorem continuous_chenMul_clm (B : V →L[ℝ] V →L[ℝ] W) :
    Continuous fun pq : (V × W) × (V × W) ↦ chenMul B.toLinearMap₁₂ pq.1 pq.2 :=
  continuous_chenMul B.isBoundedBilinearMap.continuous

/-- Continuity of `RoughPath.chenInv` for a continuous $\mathbb{R}$-bilinear map
$B : V \toL[\mathbb{R}] V \toL[\mathbb{R}] W$ between real seminormed spaces, applied via
`ContinuousLinearMap.toLinearMap₁₂`. -/
theorem continuous_chenInv_clm (B : V →L[ℝ] V →L[ℝ] W) :
    Continuous (chenInv B.toLinearMap₁₂) :=
  continuous_chenInv B.isBoundedBilinearMap.continuous

end ChenNormedCLM

/-! ### Multiplicative two-parameter maps and basepoint-pinned increments -/

section Multiplicative

variable {R V W T : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W]

/-- A two-parameter map $Z : T \times T \to V \times W$ is Chen-multiplicative on $S \subseteq T$
with respect to $B$ if $Z(s, t) = Z(s, u) \star_B Z(u, t)$ for all $s, u, t \in S$. -/
def IsChenMultiplicativeOn (B : V →ₗ[R] V →ₗ[R] W) (Z : T × T → V × W) (S : Set T) : Prop :=
  ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → Z (s, t) = chenMul B (Z (s, u)) (Z (u, t))

/-- A two-parameter map $Z : T \times T \to V \times W$ is globally Chen-multiplicative on $T$
with respect to $B$ if $Z(s, t) = Z(s, u) \star_B Z(u, t)$ for all $s, u, t \in T$. -/
def IsChenMultiplicative (B : V →ₗ[R] V →ₗ[R] W) (Z : T × T → V × W) : Prop :=
  ∀ s u t : T, Z (s, t) = chenMul B (Z (s, u)) (Z (u, t))

/-- Definitional expansion of `RoughPath.IsChenMultiplicativeOn`. -/
theorem isChenMultiplicativeOn_def (B : V →ₗ[R] V →ₗ[R] W) (Z : T × T → V × W) (S : Set T) :
    IsChenMultiplicativeOn B Z S =
      (∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → Z (s, t) = chenMul B (Z (s, u)) (Z (u, t))) :=
  rfl

@[simp, grind =]
theorem isChenMultiplicativeOn_iff {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W} {S : Set T} :
    IsChenMultiplicativeOn B Z S ↔
      ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → Z (s, t) = chenMul B (Z (s, u)) (Z (u, t)) :=
  Iff.rfl

/-- Definitional expansion of `RoughPath.IsChenMultiplicative`. -/
theorem isChenMultiplicative_def (B : V →ₗ[R] V →ₗ[R] W) (Z : T × T → V × W) :
    IsChenMultiplicative B Z = (∀ s u t : T, Z (s, t) = chenMul B (Z (s, u)) (Z (u, t))) :=
  rfl

@[simp, grind =]
theorem isChenMultiplicative_iff {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W} :
    IsChenMultiplicative B Z ↔ ∀ s u t : T, Z (s, t) = chenMul B (Z (s, u)) (Z (u, t)) :=
  Iff.rfl

@[simp high]
theorem isChenMultiplicativeOn_univ {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W} :
    IsChenMultiplicativeOn B Z Set.univ ↔ IsChenMultiplicative B Z := by
  simp [IsChenMultiplicativeOn, IsChenMultiplicative]

/-- Global Chen-multiplicativity implies Chen-multiplicativity on any subset $S \subseteq T$. -/
theorem IsChenMultiplicative.isChenMultiplicativeOn {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (S : Set T) :
    IsChenMultiplicativeOn B Z S :=
  fun s u t _ _ _ ↦ hZ s u t

/-- Monotonicity of `RoughPath.IsChenMultiplicativeOn` with respect to subset inclusion. -/
theorem IsChenMultiplicativeOn.mono {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S S' : Set T} (hZ : IsChenMultiplicativeOn B Z S) (hsub : S' ⊆ S) :
    IsChenMultiplicativeOn B Z S' :=
  fun _ _ _ hs hu ht ↦ hZ (hsub hs) (hsub hu) (hsub ht)

/-- Every map $Z$ that is Chen-multiplicative on $S$ automatically vanishes on the diagonal of $S$:
$Z(t, t) = 0$ for all $t \in S$. -/
theorem IsChenMultiplicativeOn.diag_eq_zero {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S : Set T} (hZ : IsChenMultiplicativeOn B Z S) {t : T} (ht : t ∈ S) :
    Z (t, t) = 0 := by
  apply chenMul_left_cancel B (p := Z (t, t))
  rw [chenMul_zero, ← hZ ht ht ht]

/-- Every globally Chen-multiplicative map $Z$ vanishes on the diagonal: $Z(t, t) = 0$ for all
$t \in T$. -/
theorem IsChenMultiplicative.diag_eq_zero {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (t : T) :
    Z (t, t) = 0 :=
  (hZ.isChenMultiplicativeOn Set.univ).diag_eq_zero (Set.mem_univ t)

/-- Time-reversal identity on $S$: if $Z$ is Chen-multiplicative on $S$, then
$Z(t, s) = Z(s, t)^{-1_B}$ for all $s, t \in S$. -/
theorem IsChenMultiplicativeOn.swap_eq_chenInv {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S : Set T} (hZ : IsChenMultiplicativeOn B Z S) {s t : T} (hs : s ∈ S) (ht : t ∈ S) :
    Z (t, s) = chenInv B (Z (s, t)) := by
  rw [← chenMul_zero B (chenInv B (Z (s, t))), eq_chenInv_chenMul_iff, ← hZ hs ht hs,
    hZ.diag_eq_zero hs]

/-- Global time-reversal identity: if $Z$ is Chen-multiplicative, then $Z(t, s) = Z(s, t)^{-1_B}$
for all $s, t \in T$. -/
theorem IsChenMultiplicative.swap_eq_chenInv {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (s t : T) :
    Z (t, s) = chenInv B (Z (s, t)) :=
  (hZ.isChenMultiplicativeOn Set.univ).swap_eq_chenInv (Set.mem_univ s) (Set.mem_univ t)

/-- First-level Chasles additivity on $S$: $(Z(s, t))_1 = (Z(s, u))_1 + (Z(u, t))_1$ for
$s, u, t \in S$. -/
theorem IsChenMultiplicativeOn.fst_add {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S : Set T} (hZ : IsChenMultiplicativeOn B Z S) {s u t : T}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) :
    (Z (s, t)).1 = (Z (s, u)).1 + (Z (u, t)).1 :=
  congrArg Prod.fst (hZ hs hu ht)

/-- Global first-level Chasles additivity: $(Z(s, t))_1 = (Z(s, u))_1 + (Z(u, t))_1$ for all
$s, u, t \in T$. -/
theorem IsChenMultiplicative.fst_add {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (s u t : T) :
    (Z (s, t)).1 = (Z (s, u)).1 + (Z (u, t)).1 :=
  congrArg Prod.fst (hZ s u t)

/-- First-level antisymmetry under time reversal on $S$: $(Z(t, s))_1 = -(Z(s, t))_1$. -/
theorem IsChenMultiplicativeOn.fst_swap_eq_neg {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S : Set T} (hZ : IsChenMultiplicativeOn B Z S) {s t : T} (hs : s ∈ S) (ht : t ∈ S) :
    (Z (t, s)).1 = -(Z (s, t)).1 := by
  rw [hZ.swap_eq_chenInv hs ht, fst_chenInv]

/-- Global first-level antisymmetry under time reversal: $(Z(t, s))_1 = -(Z(s, t))_1$. -/
theorem IsChenMultiplicative.fst_swap_eq_neg {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (s t : T) :
    (Z (t, s)).1 = -(Z (s, t)).1 := by
  rw [hZ.swap_eq_chenInv s t, fst_chenInv]

/-- Second-level Chen identity on $S$:
$(Z(s, t))_2 = (Z(s, u))_2 + (Z(u, t))_2 + B((Z(s, u))_1, (Z(u, t))_1)$. -/
theorem IsChenMultiplicativeOn.snd_eq {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    {S : Set T} (hZ : IsChenMultiplicativeOn B Z S) {s u t : T}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) :
    (Z (s, t)).2 = (Z (s, u)).2 + (Z (u, t)).2 + B (Z (s, u)).1 (Z (u, t)).1 :=
  congrArg Prod.snd (hZ hs hu ht)

/-- Global second-level Chen identity:
$(Z(s, t))_2 = (Z(s, u))_2 + (Z(u, t))_2 + B((Z(s, u))_1, (Z(u, t))_1)$. -/
theorem IsChenMultiplicative.snd_eq {B : V →ₗ[R] V →ₗ[R] W} {Z : T × T → V × W}
    (hZ : IsChenMultiplicative B Z) (s u t : T) :
    (Z (s, t)).2 = (Z (s, u)).2 + (Z (u, t)).2 + B (Z (s, u)).1 (Z (u, t)).1 :=
  congrArg Prod.snd (hZ s u t)

/-- The pinned step-two Chen increment $\delta_B \gamma : T \times T \to V \times W$ of a
single-parameter curve $\gamma : T \to V \times W$, defined by
$(\delta_B \gamma)(s, t) = \gamma(s)^{-1_B} \star_B \gamma(t)$. -/
def chenIncrement (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) (st : T × T) : V × W :=
  chenMul B (chenInv B (γ st.1)) (γ st.2)

/-- Definitional expansion of `RoughPath.chenIncrement`. -/
theorem chenIncrement_def (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) (st : T × T) :
    chenIncrement B γ st = chenMul B (chenInv B (γ st.1)) (γ st.2) :=
  rfl

@[simp, grind =]
theorem chenIncrement_apply (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) (s t : T) :
    chenIncrement B γ (s, t) = chenMul B (chenInv B (γ s)) (γ t) :=
  rfl

@[simp high]
theorem chenIncrement_diag (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) (t : T) :
    chenIncrement B γ (t, t) = 0 :=
  chenInv_chenMul_cancel B (γ t)

/-- For every single-parameter map $\gamma : T \to V \times W$, its pinned increment
`RoughPath.chenIncrement` is globally Chen-multiplicative on $T$. -/
theorem isChenMultiplicative_chenIncrement (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) :
    IsChenMultiplicative B (chenIncrement B γ) := by
  intro s u t
  simp only [chenIncrement_apply]
  rw [chenMul_assoc, ← chenMul_assoc B (γ u) (chenInv B (γ u)) (γ t), chenMul_chenInv_cancel,
    zero_chenMul]

/-- For every single-parameter map $\gamma : T \to V \times W$ and subset $S \subseteq T$,
`RoughPath.chenIncrement` is Chen-multiplicative on $S$. -/
theorem isChenMultiplicativeOn_chenIncrement (B : V →ₗ[R] V →ₗ[R] W) (γ : T → V × W) (S : Set T) :
    IsChenMultiplicativeOn B (chenIncrement B γ) S :=
  (isChenMultiplicative_chenIncrement B γ).isChenMultiplicativeOn S

/-- Basepoint-pinned characterization on $S$: given $t_0 \in S$, a two-parameter map $Z$ is
Chen-multiplicative on $S$ if and only if $Z(s, t) = \delta_B(Z(t_0, \cdot))(s, t)$ for all
$s, t \in S$. -/
theorem isChenMultiplicativeOn_iff_eq_chenIncrement {B : V →ₗ[R] V →ₗ[R] W}
    {Z : T × T → V × W} {S : Set T} {t₀ : T} (ht₀ : t₀ ∈ S) :
    IsChenMultiplicativeOn B Z S ↔
      ∀ ⦃s t : T⦄, s ∈ S → t ∈ S → Z (s, t) = chenIncrement B (fun u ↦ Z (t₀, u)) (s, t) := by
  constructor
  · intro hZ s t hs ht
    rw [chenIncrement_apply, eq_chenInv_chenMul_iff]
    exact (hZ ht₀ hs ht).symm
  · intro hinc s u t hs hu ht
    rw [hinc hs ht, hinc hs hu, hinc hu ht]
    exact isChenMultiplicative_chenIncrement B (fun r ↦ Z (t₀, r)) s u t

/-- Global basepoint-pinned characterization: for any basepoint $t_0 \in T$, a two-parameter map
$Z : T \times T \to V \times W$ is Chen-multiplicative if and only if
$Z(s, t) = \delta_B(Z(t_0, \cdot))(s, t)$ for all $s, t \in T$. -/
theorem isChenMultiplicative_iff_eq_chenIncrement (B : V →ₗ[R] V →ₗ[R] W)
    (Z : T × T → V × W) (t₀ : T) :
    IsChenMultiplicative B Z ↔
      ∀ s t : T, Z (s, t) = chenIncrement B (fun u ↦ Z (t₀, u)) (s, t) := by
  rw [← isChenMultiplicativeOn_univ,
    isChenMultiplicativeOn_iff_eq_chenIncrement (Set.mem_univ t₀)]
  simp

end Multiplicative

/-! ### Geometric step-two shuffle locus and antisymmetric area fibers -/

section AntisymmetricStepTwo

variable {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]

/-- A second-level element $a \in W$ is $\sigma$-antisymmetric if $a + \sigma(a) = 0$. -/
def IsAntisymmetricStepTwo (σ : W →ₗ[R] W) (a : W) : Prop :=
  a + σ a = 0

/-- Definitional expansion of `RoughPath.IsAntisymmetricStepTwo`. -/
theorem isAntisymmetricStepTwo_def (σ : W →ₗ[R] W) (a : W) :
    IsAntisymmetricStepTwo σ a = (a + σ a = 0) :=
  rfl

@[simp, grind =]
theorem isAntisymmetricStepTwo_iff {σ : W →ₗ[R] W} {a : W} :
    IsAntisymmetricStepTwo σ a ↔ a + σ a = 0 :=
  Iff.rfl

@[simp high]
theorem isAntisymmetricStepTwo_zero (σ : W →ₗ[R] W) :
    IsAntisymmetricStepTwo σ 0 := by
  simp [IsAntisymmetricStepTwo]

/-- Negation preserves `RoughPath.IsAntisymmetricStepTwo`. -/
theorem IsAntisymmetricStepTwo.neg {σ : W →ₗ[R] W} {a : W} (ha : IsAntisymmetricStepTwo σ a) :
    IsAntisymmetricStepTwo σ (-a) := by
  rw [isAntisymmetricStepTwo_iff] at ha ⊢
  rw [map_neg, ← neg_add, ha, neg_zero]

/-- Addition preserves `RoughPath.IsAntisymmetricStepTwo`. -/
theorem IsAntisymmetricStepTwo.add {σ : W →ₗ[R] W} {a b : W}
    (ha : IsAntisymmetricStepTwo σ a) (hb : IsAntisymmetricStepTwo σ b) :
    IsAntisymmetricStepTwo σ (a + b) := by
  rw [isAntisymmetricStepTwo_iff] at ha hb ⊢
  rw [map_add]
  calc
    a + b + (σ a + σ b) = (a + σ a) + (b + σ b) := by abel
    _ = 0 + 0 := by rw [ha, hb]
    _ = 0 := add_zero 0

/-- Subtraction preserves `RoughPath.IsAntisymmetricStepTwo`. -/
theorem IsAntisymmetricStepTwo.sub {σ : W →ₗ[R] W} {a b : W}
    (ha : IsAntisymmetricStepTwo σ a) (hb : IsAntisymmetricStepTwo σ b) :
    IsAntisymmetricStepTwo σ (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

end AntisymmetricStepTwo

section GeometricLocus

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W]

/-- An element $p = (p_1, p_2) \in V \times W$ satisfies the geometric step-two shuffle relation
with respect to $B : V \to_R V \to_R W$ and $\sigma : W \to_R W$ if
$p_2 + \sigma(p_2) = B(p_1, p_1)$. -/
def IsGeometricStepTwo (B : V →ₗ[R] V →ₗ[R] W) (σ : W →ₗ[R] W) (p : V × W) : Prop :=
  p.2 + σ p.2 = B p.1 p.1

/-- Definitional expansion of `RoughPath.IsGeometricStepTwo`. -/
theorem isGeometricStepTwo_def (B : V →ₗ[R] V →ₗ[R] W) (σ : W →ₗ[R] W) (p : V × W) :
    IsGeometricStepTwo B σ p = (p.2 + σ p.2 = B p.1 p.1) :=
  rfl

@[simp, grind =]
theorem isGeometricStepTwo_iff {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W} {p : V × W} :
    IsGeometricStepTwo B σ p ↔ p.2 + σ p.2 = B p.1 p.1 :=
  Iff.rfl

@[simp high]
theorem isGeometricStepTwo_zero (B : V →ₗ[R] V →ₗ[R] W) (σ : W →ₗ[R] W) :
    IsGeometricStepTwo B σ 0 := by
  simp [IsGeometricStepTwo]

/-- Under transpose compatibility $\sigma(B(x, y)) = B(y, x)$, the geometric step-two locus is
closed under `RoughPath.chenMul`. -/
theorem IsGeometricStepTwo.chenMul {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    (hσB : ∀ x y : V, σ (B x y) = B y x) {p q : V × W}
    (hp : IsGeometricStepTwo B σ p) (hq : IsGeometricStepTwo B σ q) :
    IsGeometricStepTwo B σ (RoughPath.chenMul B p q) := by
  rw [isGeometricStepTwo_iff] at hp hq ⊢
  simp only [snd_chenMul, fst_chenMul, map_add, LinearMap.add_apply, hσB]
  calc
    p.2 + q.2 + B p.1 q.1 + (σ p.2 + σ q.2 + B q.1 p.1)
      = (p.2 + σ p.2) + (q.2 + σ q.2) + B p.1 q.1 + B q.1 p.1 := by abel
    _ = B p.1 p.1 + B q.1 q.1 + B p.1 q.1 + B q.1 p.1 := by rw [hp, hq]
    _ = B p.1 p.1 + B q.1 p.1 + (B p.1 q.1 + B q.1 q.1) := by abel

/-- Under transpose compatibility $\sigma(B(x, y)) = B(y, x)$, the geometric step-two locus is
closed under `RoughPath.chenInv`. -/
theorem IsGeometricStepTwo.chenInv {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    (hσB : ∀ x y : V, σ (B x y) = B y x) {p : V × W}
    (hp : IsGeometricStepTwo B σ p) :
    IsGeometricStepTwo B σ (RoughPath.chenInv B p) := by
  rw [isGeometricStepTwo_iff] at hp ⊢
  simp only [snd_chenInv, fst_chenInv, map_add, map_neg, LinearMap.neg_apply, neg_neg, hσB p.1 p.1]
  calc
    -p.2 + B p.1 p.1 + (-σ p.2 + B p.1 p.1)
      = -(p.2 + σ p.2) + B p.1 p.1 + B p.1 p.1 := by abel
    _ = -B p.1 p.1 + B p.1 p.1 + B p.1 p.1 := by rw [hp]
    _ = B p.1 p.1 := by abel

/-- Under transpose compatibility $\sigma(B(x, y)) = B(y, x)$, `RoughPath.chenInv` preserves and
reflects `RoughPath.IsGeometricStepTwo`. -/
theorem isGeometricStepTwo_chenInv_iff {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    (hσB : ∀ x y : V, σ (B x y) = B y x) {p : V × W} :
    IsGeometricStepTwo B σ (chenInv B p) ↔ IsGeometricStepTwo B σ p :=
  ⟨fun h ↦ chenInv_chenInv B p ▸ h.chenInv hσB, fun h ↦ h.chenInv hσB⟩

/-- Under transpose compatibility $\sigma(B(x, y)) = B(y, x)$, the pinned increment
`RoughPath.chenIncrement` of a geometric curve takes values in the geometric locus. -/
theorem IsGeometricStepTwo.chenIncrement {T : Type*} {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    (hσB : ∀ x y : V, σ (B x y) = B y x) {γ : T → V × W} {s t : T}
    (hs : IsGeometricStepTwo B σ (γ s)) (ht : IsGeometricStepTwo B σ (γ t)) :
    IsGeometricStepTwo B σ (RoughPath.chenIncrement B γ (s, t)) :=
  (hs.chenInv hσB).chenMul hσB ht

@[simp, grind =]
theorem chenMul_zero_fst_left (B : V →ₗ[R] V →ₗ[R] W) (a : W) (p : V × W) :
    chenMul B (0, a) p = (p.1, a + p.2) := by
  ext <;> simp

@[simp, grind =]
theorem chenMul_zero_fst_right (B : V →ₗ[R] V →ₗ[R] W) (p : V × W) (a : W) :
    chenMul B p (0, a) = (p.1, p.2 + a) := by
  ext <;> simp

/-- Pure second-level elements $(0, a)$ lie in the center of the step-two Chen group. -/
theorem chenMul_zero_fst_comm (B : V →ₗ[R] V →ₗ[R] W) (a : W) (p : V × W) :
    chenMul B (0, a) p = chenMul B p (0, a) := by
  rw [chenMul_zero_fst_left, chenMul_zero_fst_right, add_comm]

/-- Central fiber characterization: for any geometric element $p$ and any $a \in W$,
$p \star_B (0, a)$ is geometric if and only if $a$ is $\sigma$-antisymmetric. -/
theorem isGeometricStepTwo_chenMul_zero_fst_iff {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    {p : V × W} (hp : IsGeometricStepTwo B σ p) (a : W) :
    IsGeometricStepTwo B σ (chenMul B p (0, a)) ↔ IsAntisymmetricStepTwo σ a := by
  rw [chenMul_zero_fst_right, isGeometricStepTwo_iff, isAntisymmetricStepTwo_iff, map_add]
  have hsum_eq : p.2 + a + (σ p.2 + σ a) = (p.2 + σ p.2) + (a + σ a) := by abel
  rw [hsum_eq, hp]
  exact ⟨fun hsum ↦ add_left_cancel (hsum.trans (add_zero (B p.1 p.1)).symm),
    fun ha ↦ by rw [ha, add_zero]⟩

/-- Any two geometric step-two elements $p, q$ sharing the same first-level component $p_1 = q_1$
differ in their second coordinate by a $\sigma$-antisymmetric area element $q_2 - p_2$, and satisfy
$q = p \star_B (0, q_2 - p_2)$. -/
theorem IsGeometricStepTwo.sub_snd_isAntisymmetricStepTwo {B : V →ₗ[R] V →ₗ[R] W}
    {σ : W →ₗ[R] W} {p q : V × W}
    (hp : IsGeometricStepTwo B σ p) (hq : IsGeometricStepTwo B σ q) (hfst : p.1 = q.1) :
    IsAntisymmetricStepTwo σ (q.2 - p.2) ∧ q = RoughPath.chenMul B p (0, q.2 - p.2) := by
  have hq_eq : q = RoughPath.chenMul B p (0, q.2 - p.2) := by
    rw [chenMul_zero_fst_right]
    ext
    · exact hfst.symm
    · exact (add_sub_cancel p.2 q.2).symm
  refine ⟨?_, hq_eq⟩
  rw [← isGeometricStepTwo_chenMul_zero_fst_iff hp (q.2 - p.2), ← hq_eq]
  exact hq

end GeometricLocus

section GeometricTopology

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [SMulCommClass R R W] [TopologicalSpace V] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [T2Space W]

/-- When $W$ is a Hausdorff topological additive group and both $v \mapsto B(v, v)$ and $\sigma$
are continuous, the geometric step-two locus
$\{p \in V \times W \mid p_2 + \sigma(p_2) = B(p_1, p_1)\}$ is closed in $V \times W$. -/
theorem isClosed_setOf_isGeometricStepTwo {B : V →ₗ[R] V →ₗ[R] W} {σ : W →ₗ[R] W}
    (hB : Continuous fun v : V ↦ B v v) (hσ : Continuous σ) :
    IsClosed {p : V × W | IsGeometricStepTwo B σ p} :=
  isClosed_eq (continuous_snd.add (hσ.comp continuous_snd)) (hB.comp continuous_fst)

end GeometricTopology

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

variable (R) in
/-- Canonical outer-product $R$-bilinear map $(u, v) \mapsto u v^{\mathsf{T}}$ from
$R^2 \times R^2$ into $M_2(R)$. -/
def finTwoOuterProd : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  LinearMap.mk₂ R (fun u v ↦ Matrix.of fun i j ↦ u i * v j)
    (fun u₁ u₂ v ↦ by ext i j; simp [add_mul])
    (fun c u v ↦ by ext i j; simp [mul_assoc])
    (fun u v₁ v₂ ↦ by ext i j; simp [mul_add])
    (fun c u v ↦ by ext i j; simp [mul_left_comm])

/-- Definitional expansion of `RoughPath.finTwoOuterProd`. -/
theorem finTwoOuterProd_def (u v : Fin 2 → R) :
    finTwoOuterProd R u v = Matrix.of fun i j ↦ u i * v j :=
  rfl

@[simp, grind =]
theorem finTwoOuterProd_apply (u v : Fin 2 → R) (i j : Fin 2) :
    finTwoOuterProd R u v i j = u i * v j :=
  rfl

variable (R) in
/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ as an $R$-linear endomorphism of $M_2(R)$. -/
def finTwoTranspose : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) R R).toLinearMap

/-- Definitional expansion of `RoughPath.finTwoTranspose`. -/
theorem finTwoTranspose_def :
    finTwoTranspose R = (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) R R).toLinearMap :=
  rfl

@[simp, grind =]
theorem finTwoTranspose_apply (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    finTwoTranspose R M i j = M j i :=
  rfl

/-- Transpose compatibility $\sigma(B(u, v)) = B(v, u)$ for `RoughPath.finTwoOuterProd` and
`RoughPath.finTwoTranspose`. -/
theorem finTwoTranspose_finTwoOuterProd (u v : Fin 2 → R) :
    finTwoTranspose R (finTwoOuterProd R u v) = finTwoOuterProd R v u := by
  ext i j
  simp [mul_comm]

variable (R) in
/-- Standard $2 \times 2$ skew-symmetric area generator
$J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ over $R$. -/
def finTwoSkewMatrix : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional expansion of `RoughPath.finTwoSkewMatrix`. -/
theorem finTwoSkewMatrix_def :
    finTwoSkewMatrix R = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 : R) else if i = 1 ∧ j = 0 then -1 else 0 :=
  rfl

@[simp, grind =]
theorem finTwoSkewMatrix_apply (i j : Fin 2) :
    finTwoSkewMatrix R i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 :=
  rfl

/-- The standard skew-symmetric generator `RoughPath.finTwoSkewMatrix` satisfies
`RoughPath.IsAntisymmetricStepTwo` with respect to `RoughPath.finTwoTranspose`. -/
theorem isAntisymmetricStepTwo_finTwoSkewMatrix :
    IsAntisymmetricStepTwo (finTwoTranspose R) (finTwoSkewMatrix R) := by
  rw [isAntisymmetricStepTwo_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The pure second-level element $(0, J)$ lies in the geometric step-two locus of
`RoughPath.finTwoOuterProd` and `RoughPath.finTwoTranspose`. -/
theorem isGeometricStepTwo_zero_finTwoSkewMatrix :
    IsGeometricStepTwo (finTwoOuterProd R) (finTwoTranspose R) (0, finTwoSkewMatrix R) := by
  simpa using
    (isGeometricStepTwo_chenMul_zero_fst_iff
      (isGeometricStepTwo_zero (finTwoOuterProd R) (finTwoTranspose R))
      (finTwoSkewMatrix R)).mpr isAntisymmetricStepTwo_finTwoSkewMatrix

section Nontrivial

variable [Nontrivial R]

/-- Over any nontrivial commutative ring $R$, the skew-symmetric generator
`RoughPath.finTwoSkewMatrix` is nonzero. -/
theorem finTwoSkewMatrix_ne_zero : finTwoSkewMatrix R ≠ 0 := by
  intro h
  have h01 : finTwoSkewMatrix R 0 1 = 0 := by rw [h]; rfl
  simp at h01

/-- Non-commutativity witness: over any nontrivial commutative ring $R$, the step-two Chen product
associated with `RoughPath.finTwoOuterProd` on $R^2 \times M_2(R)$ is non-abelian. -/
theorem exists_chenMul_ne_comm :
    ∃ p q : (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R,
      chenMul (finTwoOuterProd R) p q ≠ chenMul (finTwoOuterProd R) q p := by
  refine ⟨(![1, 0], 0), (![0, 1], 0), chenMul_ne_comm_of_apply_ne fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- Positive witness for `RoughPath.IsChenMultiplicative`: over any nontrivial commutative ring $R$,
there exists a nonzero Chen-multiplicative two-parameter map $R \times R \to R^2 \times M_2(R)$. -/
theorem exists_isChenMultiplicative_ne_zero :
    ∃ Z : R × R → (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R,
      Z ≠ 0 ∧ IsChenMultiplicative (finTwoOuterProd R) Z := by
  let γ : R → (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R := fun t ↦ (![t, 0], 0)
  refine ⟨chenIncrement (finTwoOuterProd R) γ, ?_,
    isChenMultiplicative_chenIncrement (finTwoOuterProd R) γ⟩
  intro hZ
  have h01 := congrArg (fun p ↦ p.1 0) (congrFun hZ (0, 1))
  simp [γ] at h01

/-- Negative witness for `RoughPath.IsChenMultiplicative`: over any nontrivial commutative ring $R$,
there exists a two-parameter map $R \times R \to R^2 \times M_2(R)$ that is not
Chen-multiplicative. -/
theorem exists_not_isChenMultiplicative :
    ∃ Z : R × R → (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R,
      ¬ IsChenMultiplicative (finTwoOuterProd R) Z := by
  refine ⟨fun _ ↦ (![1, 0], 0), fun hZ ↦ ?_⟩
  have h0 := congrArg (fun p ↦ p.1 0) (hZ.diag_eq_zero 0)
  simp at h0

/-- Positive witness for `RoughPath.IsGeometricStepTwo`: over any nontrivial commutative ring $R$,
there exists a nonzero element in the geometric step-two locus on $R^2 \times M_2(R)$. -/
theorem exists_isGeometricStepTwo_ne_zero :
    ∃ p : (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R,
      p ≠ 0 ∧ IsGeometricStepTwo (finTwoOuterProd R) (finTwoTranspose R) p := by
  refine ⟨(0, finTwoSkewMatrix R), ?_, isGeometricStepTwo_zero_finTwoSkewMatrix⟩
  intro hp
  exact finTwoSkewMatrix_ne_zero (congrArg Prod.snd hp)

/-- Negative witness for `RoughPath.IsGeometricStepTwo`: over any nontrivial commutative ring $R$,
there exists an element of $R^2 \times M_2(R)$ outside the geometric step-two locus. -/
theorem exists_not_isGeometricStepTwo :
    ∃ p : (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R,
      ¬ IsGeometricStepTwo (finTwoOuterProd R) (finTwoTranspose R) p := by
  refine ⟨(![1, 0], 0), fun hp ↦ ?_⟩
  rw [isGeometricStepTwo_iff] at hp
  have h00 := congrFun (congrFun hp 0) 0
  simp at h00

/-- Positive witness for `RoughPath.IsAntisymmetricStepTwo`: over any nontrivial commutative ring
$R$, there exists a nonzero $\sigma$-antisymmetric matrix in $M_2(R)$. -/
theorem exists_isAntisymmetricStepTwo_ne_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) R,
      A ≠ 0 ∧ IsAntisymmetricStepTwo (finTwoTranspose R) A :=
  ⟨finTwoSkewMatrix R, finTwoSkewMatrix_ne_zero, isAntisymmetricStepTwo_finTwoSkewMatrix⟩

/-- Negative witness for `RoughPath.IsAntisymmetricStepTwo`: over any nontrivial commutative ring
$R$, there exists a matrix in $M_2(R)$ that is not $\sigma$-antisymmetric. -/
theorem exists_not_isAntisymmetricStepTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) R,
      ¬ IsAntisymmetricStepTwo (finTwoTranspose R) A := by
  refine ⟨Matrix.of (fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0), fun hA ↦ ?_⟩
  rw [isAntisymmetricStepTwo_iff] at hA
  have h01 := congrFun (congrFun hA 0) 1
  simp at h01

end Nontrivial

end Witnesses

end RoughPath
