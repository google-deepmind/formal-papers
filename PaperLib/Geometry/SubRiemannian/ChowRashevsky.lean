module

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Chow–Rashevsky Controllability and Flow-Orbit Accessibility

This module develops flow-orbit accessibility and Chow–Rashevsky horizontal controllability under
standard Lean axioms (`namespace Manifold`) on smooth boundaryless Hausdorff manifolds modeled on
finite-dimensional real normed spaces, covering both constant-rank distributions and general
(possibly rank-varying / singular) smooth vector-field families:

- **Lie bracket closure and bracket-generating families**: `Manifold.InBracketClosure`,
  `Manifold.IsBracketGeneratingFamily`, smoothness inheritance along iterated Lie brackets, and
  monotonicity across vector-field families.
- **Flow reachability and Sussmann / Agrachev–Sachkov flow-orbit accessibility**:
  `Manifold.FlowStep`, `Manifold.FlowReachable`, `Manifold.flowOrbit`, symmetry and transitivity
  of flow reachability, openness and closedness (`Manifold.isClopen_flowOrbit`) of flow orbits
  for any bracket-generating family of smooth vector fields, and global accessibility
  (`Manifold.flowOrbit_eq_univ`, `Manifold.flowReachable_of_isBracketGeneratingFamily`) on connected
  manifolds.
- **Alternating pair-flow normal form**: `Manifold.AlternatingFlowValid`,
  `Manifold.evalAlternatingFlow`, and `Manifold.exists_alternatingFlowValid_evalAlternatingFlow_eq`
  expressing every point in the flow orbit of `{X, Y}` via a valid alternating composition of
  `X`-flows and `Y`-flows.
- **Horizontal curves and the Chow–Rashevsky theorem**: `Manifold.IsAbsContHorizontalCurve`,
  `Manifold.horizontalOrbit`, `Manifold.smoothHorizontalOrbit`, `Manifold.smoothSections`,
  `Manifold.IsBracketGenerating`, endpoint-flattened flow-segment smoothing and gluing
  (`Manifold.flowOrbit_subset_smoothHorizontalOrbit`), global Chow–Rashevsky controllability
  (`Manifold.chow_rashevsky_smoothHorizontalOrbit`, `Manifold.chow_rashevsky`), and equality of
  horizontal and spanning-family flow orbits (`Manifold.horizontalOrbit_eq_flowOrbit_of_span`).
- **Non-vacuity and sharpness witnesses**: bracket-generating planar pair `∂_x, x ∂_y` on
  `ℝ × ℝ` achieving `flowOrbit = univ` and `horizontalOrbit = univ`, contrasted with the involutive
  rank-one horizontal line distribution `ℝ · ∂_x` where `flowOrbit ≠ univ` and
  `horizontalOrbit ≠ univ`.

## Main declarations

- `Manifold.InBracketClosure`, `Manifold.IsBracketGeneratingFamily`,
  `Manifold.isBracketGeneratingFamily_iff_univ`.
- `Manifold.FlowStep`, `Manifold.FlowReachable`, `Manifold.flowOrbit`,
  `Manifold.FlowReachable.symm`, `Manifold.isClopen_flowOrbit`, `Manifold.flowOrbit_eq_univ`,
  `Manifold.flowReachable_of_isBracketGeneratingFamily`.
- `Manifold.AlternatingFlowValid`, `Manifold.evalAlternatingFlow`,
  `Manifold.exists_alternatingFlowValid_evalAlternatingFlow_eq`.
- `Manifold.smoothSections`, `Manifold.IsBracketGenerating`, `Manifold.IsAbsContHorizontalCurve`,
  `Manifold.horizontalOrbit`, `Manifold.smoothHorizontalOrbit`,
  `Manifold.flowOrbit_subset_smoothHorizontalOrbit`,
  `Manifold.chow_rashevsky_smoothHorizontalOrbit`, `Manifold.chow_rashevsky`,
  `Manifold.horizontalOrbit_eq_flowOrbit_of_span`.
- `Manifold.chowRashevskyPlaneWitnessX`, `Manifold.chowRashevskyPlaneWitnessY`,
  `Manifold.flowOrbit_chowRashevskyPlaneWitness_eq_univ`,
  `Manifold.horizontalOrbit_chowRashevskyPlaneWitness_eq_univ`,
  `Manifold.not_mem_horizontalOrbit_lineDist`.
-/

@[expose] public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Inductive closure of a family `ℱ` of vector fields on `M` under zero, pointwise addition,
real scalar multiplication, and the manifold Lie bracket `VectorField.mlieBracket I`. -/
inductive InBracketClosure (ℱ : Set (Π x : M, TangentSpace I x)) :
    (Π x : M, TangentSpace I x) → Prop where
  | of_mem {X : Π x : M, TangentSpace I x} (hX : X ∈ ℱ) : InBracketClosure ℱ X
  | zero : InBracketClosure ℱ 0
  | add {V W : Π x : M, TangentSpace I x} :
      InBracketClosure ℱ V → InBracketClosure ℱ W → InBracketClosure ℱ (V + W)
  | smul (c : ℝ) {V : Π x : M, TangentSpace I x} :
      InBracketClosure ℱ V → InBracketClosure ℱ (c • V)
  | bracket {V W : Π x : M, TangentSpace I x} :
      InBracketClosure ℱ V → InBracketClosure ℱ W →
        InBracketClosure ℱ (VectorField.mlieBracket I V W)

/-- Monotonicity of `Manifold.InBracketClosure` with respect to the generating family. -/
lemma InBracketClosure.mono {ℱ₁ ℱ₂ : Set (Π x : M, TangentSpace I x)} (h : ℱ₁ ⊆ ℱ₂)
    {W : Π x : M, TangentSpace I x} (hW : InBracketClosure I ℱ₁ W) :
    InBracketClosure I ℱ₂ W := by
  induction hW with
  | of_mem hX => exact .of_mem (h hX)
  | zero => exact .zero
  | add _ _ ihV ihW => exact .add ihV ihW
  | smul c _ ihV => exact .smul c ihV
  | bracket _ _ ihV ihW => exact .bracket ihV ihW

/-- Difference closure of `Manifold.InBracketClosure`. -/
lemma InBracketClosure.sub {ℱ : Set (Π x : M, TangentSpace I x)}
    {V W : Π x : M, TangentSpace I x}
    (hV : InBracketClosure I ℱ V) (hW : InBracketClosure I ℱ W) :
    InBracketClosure I ℱ (V - W) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ W]
  exact hV.add (hW.smul (-1))

variable (I) in
/-- A family `ℱ` of vector fields on `M` is *bracket-generating* (satisfies Hörmander's rank
condition) if at every point `q : M`, the values of vector fields in `InBracketClosure I ℱ` span
`TangentSpace I q`. -/
def IsBracketGeneratingFamily (ℱ : Set (Π x : M, TangentSpace I x)) : Prop :=
  ∀ q : M, Submodule.span ℝ {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v} = ⊤

variable (I) in
/-- Definitional unfolding of `Manifold.IsBracketGeneratingFamily`. -/
lemma isBracketGeneratingFamily_def (ℱ : Set (Π x : M, TangentSpace I x)) :
    IsBracketGeneratingFamily I ℱ =
      ∀ q : M, Submodule.span ℝ {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v} = ⊤ :=
  rfl

/-- Since `InBracketClosure I ℱ` is closed under linear combinations, bracket-generation at `q`
is equivalent to `{v | ∃ W, InBracketClosure I ℱ W ∧ W q = v} = Set.univ`. -/
lemma isBracketGeneratingFamily_iff_univ {ℱ : Set (Π x : M, TangentSpace I x)} :
    IsBracketGeneratingFamily I ℱ ↔
      ∀ q : M, {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v} = Set.univ := by
  refine forall_congr' fun q ↦ ?_
  let S : Submodule ℝ (TangentSpace I q) :=
    { carrier := {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v}
      zero_mem' := ⟨0, .zero, rfl⟩
      add_mem' := by
        rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
        exact ⟨V + W, hV.add hW, rfl⟩
      smul_mem' := by
        rintro c _ ⟨V, hV, rfl⟩
        exact ⟨c • V, hV.smul c, rfl⟩ }
  have hsub : Submodule.span ℝ {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v} = S :=
    Submodule.span_eq S
  rw [hsub]
  constructor
  · intro h
    ext v
    simp only [mem_univ, iff_true]
    exact Submodule.eq_top_iff'.mp h v
  · intro h
    ext v
    simp only [Submodule.mem_top, iff_true]
    change v ∈ {v | ∃ W, InBracketClosure I ℱ W ∧ W q = v}
    rw [h]
    exact mem_univ v

/-- Monotonicity of `Manifold.IsBracketGeneratingFamily` under enlarging the family. -/
lemma IsBracketGeneratingFamily.mono {ℱ₁ ℱ₂ : Set (Π x : M, TangentSpace I x)} (h : ℱ₁ ⊆ ℱ₂)
    (hgen : IsBracketGeneratingFamily I ℱ₁) : IsBracketGeneratingFamily I ℱ₂ := fun q ↦ by
  apply top_unique
  rw [← hgen q]
  exact Submodule.span_mono fun _ ⟨W, hW, hWq⟩ ↦ ⟨W, hW.mono h, hWq⟩

variable (I) in
/-- One-step reachability along the maximal flow of a vector field in `ℱ`. -/
def FlowStep (ℱ : Set (Π x : M, TangentSpace I x)) (x y : M) : Prop :=
  ∃ X ∈ ℱ, ∃ t : ℝ, (t, x) ∈ TauCeti.flowDomain X ∧ TauCeti.flowOf X t x = y

variable (I) in
/-- Definitional unfolding of `Manifold.FlowStep`. -/
lemma flowStep_def (ℱ : Set (Π x : M, TangentSpace I x)) (x y : M) :
    FlowStep I ℱ x y =
      ∃ X ∈ ℱ, ∃ t : ℝ, (t, x) ∈ TauCeti.flowDomain X ∧ TauCeti.flowOf X t x = y :=
  rfl

variable (I) in
/-- Reachability by a finite sequence of maximal-flow steps along vector fields in `ℱ`. -/
def FlowReachable (ℱ : Set (Π x : M, TangentSpace I x)) : M → M → Prop :=
  Relation.ReflTransGen (FlowStep I ℱ)

variable (I) in
/-- Definitional unfolding of `Manifold.FlowReachable`. -/
lemma flowReachable_def (ℱ : Set (Π x : M, TangentSpace I x)) :
    FlowReachable I ℱ = Relation.ReflTransGen (FlowStep I ℱ) :=
  rfl

/-- Reflexivity of `Manifold.FlowReachable`. -/
lemma FlowReachable.refl {ℱ : Set (Π x : M, TangentSpace I x)} (x : M) :
    FlowReachable I ℱ x x :=
  Relation.ReflTransGen.refl

/-- Single flow-step constructor for `Manifold.FlowReachable`. -/
lemma FlowReachable.single {ℱ : Set (Π x : M, TangentSpace I x)} {X : Π x : M, TangentSpace I x}
    (hX : X ∈ ℱ) {t : ℝ} {x : M} (ht : (t, x) ∈ TauCeti.flowDomain X) :
    FlowReachable I ℱ x (TauCeti.flowOf X t x) :=
  Relation.ReflTransGen.single ⟨X, hX, t, ht, rfl⟩

/-- Transitivity of `Manifold.FlowReachable`. -/
lemma FlowReachable.trans {ℱ : Set (Π x : M, TangentSpace I x)} {x y z : M}
    (hxy : FlowReachable I ℱ x y) (hyz : FlowReachable I ℱ y z) :
    FlowReachable I ℱ x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Monotonicity of `Manifold.FlowReachable` under enlarging `ℱ`. -/
lemma FlowReachable.mono {ℱ₁ ℱ₂ : Set (Π x : M, TangentSpace I x)} (h : ℱ₁ ⊆ ℱ₂) {x y : M}
    (hxy : FlowReachable I ℱ₁ x y) : FlowReachable I ℱ₂ x y :=
  hxy.lift id fun _ _ ⟨X, hX, t, ht, heq⟩ ↦ ⟨X, h hX, t, ht, heq⟩

variable (I) in
/-- The flow orbit `flowOrbit I ℱ q` of points reachable from `q` by finite concatenations of
maximal flows of vector fields in `ℱ`. -/
def flowOrbit (ℱ : Set (Π x : M, TangentSpace I x)) (q : M) : Set M :=
  {p | FlowReachable I ℱ q p}

variable (I) in
/-- Definitional unfolding of `Manifold.flowOrbit`. -/
lemma flowOrbit_def (ℱ : Set (Π x : M, TangentSpace I x)) (q : M) :
    flowOrbit I ℱ q = {p | FlowReachable I ℱ q p} :=
  rfl

/-- Membership characterization for `Manifold.flowOrbit`. -/
@[simp, grind =]
lemma mem_flowOrbit {ℱ : Set (Π x : M, TangentSpace I x)} {q p : M} :
    p ∈ flowOrbit I ℱ q ↔ FlowReachable I ℱ q p :=
  Iff.rfl

/-- Every point belongs to its own flow orbit. -/
lemma self_mem_flowOrbit (ℱ : Set (Π x : M, TangentSpace I x)) (q : M) :
    q ∈ flowOrbit I ℱ q :=
  FlowReachable.refl q

/-- Monotonicity of `Manifold.flowOrbit` under enlarging `ℱ`. -/
lemma flowOrbit_mono {ℱ₁ ℱ₂ : Set (Π x : M, TangentSpace I x)} (h : ℱ₁ ⊆ ℱ₂) (q : M) :
    flowOrbit I ℱ₁ q ⊆ flowOrbit I ℱ₂ q :=
  fun _ hp ↦ hp.mono h

variable (I) in
/-- Domain-validity predicate asserting that all `2 * l` intermediate steps of the alternating
flow `e^{s_{l-1} X} ∘ e^{t_{l-1} Y} ∘ ⋯ ∘ e^{s_0 X} ∘ e^{t_0 Y}` starting at `x` lie inside the
respective maximal flow domains. -/
def AlternatingFlowValid (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ}, (Fin l → ℝ) → (Fin l → ℝ) → M → Prop
  | 0, _, _, _ => True
  | _ + 1, s, t, x =>
      (t 0, x) ∈ TauCeti.flowDomain Y ∧
      (s 0, TauCeti.flowOf Y (t 0) x) ∈ TauCeti.flowDomain X ∧
      AlternatingFlowValid X Y (Fin.tail s) (Fin.tail t)
        (TauCeti.flowOf X (s 0) (TauCeti.flowOf Y (t 0) x))

variable (I) in
/-- Evaluation of the alternating flow `e^{s_{l-1} X} ∘ e^{t_{l-1} Y} ∘ ⋯ ∘ e^{s_0 X} ∘ e^{t_0 Y}`
on `x : M`. -/
def evalAlternatingFlow (X Y : Π x : M, TangentSpace I x) :
    ∀ {l : ℕ}, (Fin l → ℝ) → (Fin l → ℝ) → M → M
  | 0, _, _, x => x
  | _ + 1, s, t, x =>
      evalAlternatingFlow X Y (Fin.tail s) (Fin.tail t)
        (TauCeti.flowOf X (s 0) (TauCeti.flowOf Y (t 0) x))

@[simp]
lemma alternatingFlowValid_zero (X Y : Π x : M, TangentSpace I x)
    (s t : Fin 0 → ℝ) (x : M) :
    AlternatingFlowValid I X Y s t x ↔ True :=
  Iff.rfl

@[simp]
lemma evalAlternatingFlow_zero (X Y : Π x : M, TangentSpace I x)
    (s t : Fin 0 → ℝ) (x : M) :
    evalAlternatingFlow I X Y s t x = x :=
  rfl

@[simp]
lemma alternatingFlowValid_succ (X Y : Π x : M, TangentSpace I x) {l : ℕ}
    (s t : Fin (l + 1) → ℝ) (x : M) :
    AlternatingFlowValid I X Y s t x ↔
      (t 0, x) ∈ TauCeti.flowDomain Y ∧
      (s 0, TauCeti.flowOf Y (t 0) x) ∈ TauCeti.flowDomain X ∧
      AlternatingFlowValid I X Y (Fin.tail s) (Fin.tail t)
        (TauCeti.flowOf X (s 0) (TauCeti.flowOf Y (t 0) x)) :=
  Iff.rfl

@[simp]
lemma evalAlternatingFlow_succ (X Y : Π x : M, TangentSpace I x) {l : ℕ}
    (s t : Fin (l + 1) → ℝ) (x : M) :
    evalAlternatingFlow I X Y s t x =
      evalAlternatingFlow I X Y (Fin.tail s) (Fin.tail t)
        (TauCeti.flowOf X (s 0) (TauCeti.flowOf Y (t 0) x)) :=
  rfl

end Definitions

section OrbitTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Symmetry of `Manifold.FlowReachable` for `C^1` vector fields via time-reversed flows. -/
theorem FlowReachable.symm [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff 1 (T% X))
    {x y : M} (hxy : FlowReachable I ℱ x y) : FlowReachable I ℱ y x := by
  induction hxy with
  | refl => exact .refl _
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨X, hX, t, ht, rfl⟩
    have hneg : (-t, TauCeti.flowOf X t b) ∈ TauCeti.flowDomain X :=
      TauCeti.neg_mem_flowDomain_flowOf (hℱ X hX) ht
    have hback : TauCeti.flowOf X (-t) (TauCeti.flowOf X t b) = b :=
      TauCeti.flowOf_neg_flowOf (hℱ X hX) ht
    exact (hback ▸ FlowReachable.single hX hneg).trans ih

/-- Along a flow-reachable pair, the flow orbits coincide. -/
lemma flowOrbit_eq_of_flowReachable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff 1 (T% X))
    {q p : M} (hqp : FlowReachable I ℱ q p) :
    flowOrbit I ℱ p = flowOrbit I ℱ q := by
  ext z
  simp only [mem_flowOrbit]
  exact ⟨fun hpz ↦ hqp.trans hpz, fun hqz ↦ (hqp.symm hℱ).trans hqz⟩

/-- Every point reachable by finitely many flow steps along `{X, Y}` is reached by a valid
nonempty alternating sequence of `X`-flows and `Y`-flows. -/
theorem exists_alternatingFlowValid_evalAlternatingFlow_eq [CompleteSpace E]
    [BoundarylessManifold I M] [IsManifold I 1 M]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
    {q p : M} (hqp : FlowReachable I {X, Y} q p) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ,
      AlternatingFlowValid I X Y s t q ∧ evalAlternatingFlow I X Y s t q = p := by
  induction hqp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩
    · simp only [alternatingFlowValid_succ, TauCeti.flowOf_zero, alternatingFlowValid_zero,
        and_true]
      exact ⟨TauCeti.mem_flowDomain_zero hY.contMDiffAt, TauCeti.mem_flowDomain_zero hX.contMDiffAt⟩
    · simp only [evalAlternatingFlow_succ, TauCeti.flowOf_zero,
        evalAlternatingFlow_zero]
  | @head a b hstep _ ih =>
    obtain ⟨l, hl, s, t, hval, hev⟩ := ih
    rcases hstep with ⟨Z, hZ, u, hu, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    · refine ⟨l + 1, Nat.le_add_right_of_le hl, Fin.cons u s, Fin.cons 0 t, ?_, ?_⟩
      · simp only [alternatingFlowValid_succ, Fin.cons_zero, TauCeti.flowOf_zero, Fin.tail_cons]
        exact ⟨TauCeti.mem_flowDomain_zero hY.contMDiffAt, hu, hval⟩
      · simp only [evalAlternatingFlow_succ, Fin.cons_zero, TauCeti.flowOf_zero, Fin.tail_cons, hev]
    · refine ⟨l + 1, Nat.le_add_right_of_le hl, Fin.cons 0 s, Fin.cons u t, ?_, ?_⟩
      · simp only [alternatingFlowValid_succ, Fin.cons_zero, TauCeti.flowOf_zero, Fin.tail_cons]
        exact ⟨hu, TauCeti.mem_flowDomain_zero hX.contMDiffAt, hval⟩
      · simp only [evalAlternatingFlow_succ, Fin.cons_zero, TauCeti.flowOf_zero, Fin.tail_cons, hev]

/-- Smoothness of every vector field in `InBracketClosure I ℱ`. -/
lemma InBracketClosure.contMDiff [CompleteSpace E] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    {W : Π x : M, TangentSpace I x} (hW : InBracketClosure I ℱ W) :
    CMDiff ∞ (T% W) := by
  induction hW with
  | of_mem hX => exact hℱ _ hX
  | zero => exact contMDiff_tangentBundle_mk_zero (contMDiff_id (I := I))
  | add _ _ ihV ihW => exact ContMDiff.add_section ihV ihW
  | smul _ _ ihV => exact ContMDiff.const_smul_section ihV
  | bracket _ _ ihV ihW => exact VectorField.contMDiff_mlieBracket ihV ihW

/-- Recursive `r`-step iterated flow map starting from `q₀`. -/
private def iterFlow (I : ModelWithCorners ℝ E H) (q₀ : M) :
    ∀ r : ℕ, (Fin r → Π x : M, TangentSpace I x) → (Fin r → ℝ) → M
  | 0, _, _ => q₀
  | r + 1, X, t => TauCeti.flowOf (X 0) (t 0) (iterFlow I q₀ r (Fin.tail X) (Fin.tail t))

/-- Recursive `r`-step domain-validity condition for `iterFlow`. -/
private def IterFlowValid (I : ModelWithCorners ℝ E H) (q₀ : M) :
    ∀ r : ℕ, (Fin r → Π x : M, TangentSpace I x) → (Fin r → ℝ) → Prop
  | 0, _, _ => True
  | r + 1, X, t =>
      IterFlowValid I q₀ r (Fin.tail X) (Fin.tail t) ∧
      (t 0, iterFlow I q₀ r (Fin.tail X) (Fin.tail t)) ∈ TauCeti.flowDomain (X 0)

/-- Recursive `r`-step flow map on a varying initial point `q : M` with fixed fields `X` and
times `t`. -/
private def fwdFlow (I : ModelWithCorners ℝ E H) :
    ∀ r : ℕ, (Fin r → Π x : M, TangentSpace I x) → (Fin r → ℝ) → M → M
  | 0, _, _, q => q
  | r + 1, X, t, q => TauCeti.flowOf (X 0) (t 0) (fwdFlow I r (Fin.tail X) (Fin.tail t) q)

/-- Recursive `r`-step domain-validity condition on a varying initial point `q : M`. -/
private def FwdFlowValid (I : ModelWithCorners ℝ E H) :
    ∀ r : ℕ, (Fin r → Π x : M, TangentSpace I x) → (Fin r → ℝ) → M → Prop
  | 0, _, _, _ => True
  | r + 1, X, t, q =>
      FwdFlowValid I r (Fin.tail X) (Fin.tail t) q ∧
      (t 0, fwdFlow I r (Fin.tail X) (Fin.tail t) q) ∈ TauCeti.flowDomain (X 0)

private lemma fwdFlow_eq_iterFlow (r : ℕ) (X : Fin r → Π x : M, TangentSpace I x)
    (t : Fin r → ℝ) (q₀ : M) :
    fwdFlow I r X t q₀ = iterFlow I q₀ r X t := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fwdFlow, iterFlow, ih]

private lemma fwdFlowValid_iff_iterFlowValid (r : ℕ) (X : Fin r → Π x : M, TangentSpace I x)
    (t : Fin r → ℝ) (q₀ : M) :
    FwdFlowValid I r X t q₀ ↔ IterFlowValid I q₀ r X t := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [FwdFlowValid, IterFlowValid, ih, fwdFlow_eq_iterFlow]

private lemma iterFlow_flowReachable {ℱ : Set (Π x : M, TangentSpace I x)} (q₀ : M) (r : ℕ)
    {X : Fin r → Π x : M, TangentSpace I x} (hX : ∀ i, X i ∈ ℱ) {t : Fin r → ℝ}
    (ht : IterFlowValid I q₀ r X t) :
    FlowReachable I ℱ q₀ (iterFlow I q₀ r X t) := by
  induction r with
  | zero => exact FlowReachable.refl q₀
  | succ r ih =>
    exact (ih (fun i ↦ hX (Fin.succ i)) ht.1).trans (FlowReachable.single (hX 0) ht.2)

private lemma fwdFlow_flowReachable {ℱ : Set (Π x : M, TangentSpace I x)} (r : ℕ)
    {X : Fin r → Π x : M, TangentSpace I x} (hX : ∀ i, X i ∈ ℱ) (t : Fin r → ℝ) {q : M}
    (hq : FwdFlowValid I r X t q) :
    FlowReachable I ℱ q (fwdFlow I r X t q) := by
  induction r with
  | zero => exact FlowReachable.refl q
  | succ r ih =>
    exact (ih (fun i ↦ hX (Fin.succ i)) (Fin.tail t) hq.1).trans
      (FlowReachable.single (hX 0) hq.2)

private lemma isOpen_and_contMDiffOn_iterFlow [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] (q₀ : M) (r : ℕ)
    {X : Fin r → Π x : M, TangentSpace I x} (hX : ∀ i, CMDiff ∞ (T% (X i))) :
    IsOpen {t : Fin r → ℝ | IterFlowValid I q₀ r X t} ∧
      ContMDiffOn 𝓘(ℝ, Fin r → ℝ) I ∞ (iterFlow I q₀ r X)
        {t : Fin r → ℝ | IterFlowValid I q₀ r X t} := by
  induction r with
  | zero =>
    exact ⟨isOpen_univ, contMDiffOn_const⟩
  | succ r ih =>
    obtain ⟨hopen, hsmooth⟩ := ih (fun i ↦ hX (Fin.succ i))
    have htail : ContMDiff 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞
        (Fin.tail : (Fin (r + 1) → ℝ) → (Fin r → ℝ)) :=
      (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.succ i)).contMDiff
    have hev0 : ContMDiff 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : Fin (r + 1) → ℝ ↦ t 0) :=
      (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin (r + 1))).contMDiff
    let U₀ : Set (Fin (r + 1) → ℝ) := Fin.tail ⁻¹' {s | IterFlowValid I q₀ r (Fin.tail X) s}
    have hU₀ : IsOpen U₀ := hopen.preimage htail.continuous
    have hcomp : ContMDiffOn 𝓘(ℝ, Fin (r + 1) → ℝ) I ∞
        (fun t : Fin (r + 1) → ℝ ↦ iterFlow I q₀ r (Fin.tail X) (Fin.tail t)) U₀ :=
      hsmooth.comp htail.contMDiffOn (fun _ ht ↦ ht)
    have hpair : ContinuousOn
        (fun t : Fin (r + 1) → ℝ ↦ (t 0, iterFlow I q₀ r (Fin.tail X) (Fin.tail t))) U₀ :=
      hev0.continuous.continuousOn.prodMk hcomp.continuousOn
    have hdom_open : IsOpen (TauCeti.flowDomain (X 0)) :=
      TauCeti.isOpen_flowDomain ((hX 0).of_le (by simp))
    have hvalid_open : IsOpen {t : Fin (r + 1) → ℝ | IterFlowValid I q₀ (r + 1) X t} :=
      hpair.isOpen_inter_preimage hU₀ hdom_open
    refine ⟨hvalid_open, fun t ht ↦ ?_⟩
    exact (TauCeti.contMDiffAt_flowOf_comp le_top (hX 0) hev0.contMDiffAt
      (hcomp.contMDiffAt (hU₀.mem_nhds ht.1)) ht.2).contMDiffWithinAt

private lemma isOpen_and_continuousOn_fwdFlow [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] (r : ℕ)
    {X : Fin r → Π x : M, TangentSpace I x} (hX : ∀ i, CMDiff ∞ (T% (X i))) (t : Fin r → ℝ) :
    IsOpen {q : M | FwdFlowValid I r X t q} ∧
      ContinuousOn (fwdFlow I r X t) {q : M | FwdFlowValid I r X t q} := by
  induction r with
  | zero =>
    exact ⟨isOpen_univ, continuousOn_id⟩
  | succ r ih =>
    obtain ⟨hopen, hcont⟩ := ih (fun i ↦ hX (Fin.succ i)) (Fin.tail t)
    let V₀ : Set M := {q : M | FwdFlowValid I r (Fin.tail X) (Fin.tail t) q}
    have hpair : ContinuousOn (fun q : M ↦ (t 0, fwdFlow I r (Fin.tail X) (Fin.tail t) q)) V₀ :=
      continuousOn_const.prodMk hcont
    have hdom_open : IsOpen (TauCeti.flowDomain (X 0)) :=
      TauCeti.isOpen_flowDomain ((hX 0).of_le (by simp))
    have hvalid_open : IsOpen {q : M | FwdFlowValid I (r + 1) X t q} :=
      hpair.isOpen_inter_preimage hopen hdom_open
    have hflow_cont : ContinuousOn (fun p : ℝ × M ↦ TauCeti.flowOf (X 0) p.1 p.2)
        (TauCeti.flowDomain (X 0)) :=
      (TauCeti.contMDiffOn_flowOf le_rfl ((hX 0).of_le (by simp))).continuousOn
    have hsub : {q : M | FwdFlowValid I (r + 1) X t q} ⊆ V₀ := fun _ hq ↦ hq.1
    refine ⟨hvalid_open, hflow_cont.comp (hpair.mono hsub)
      (fun _ (hq : FwdFlowValid I (r + 1) X t _) ↦ hq.2)⟩

private lemma mfderiv_iterFlow_cons_zero [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] (q₀ : M) (r : ℕ)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    {X : Fin r → Π x : M, TangentSpace I x} (hX : ∀ i, CMDiff ∞ (T% (X i)))
    {t₁ : Fin r → ℝ} (ht₁ : IterFlowValid I q₀ r X t₁)
    (v : Fin (r + 1) → ℝ) :
    mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) I (iterFlow I q₀ (r + 1) (Fin.cons Y X)) (Fin.cons 0 t₁) v =
      v 0 • Y (iterFlow I q₀ r X t₁) +
        mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₁ (Fin.tail v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g : ℝ × (Fin r → ℝ) → M := fun p ↦ TauCeti.flowOf Y p.1 (iterFlow I q₀ r X p.2)
  obtain ⟨hopen, hsmooth⟩ := isOpen_and_contMDiffOn_iterFlow q₀ r hX
  have hf_at : ContMDiffAt 𝓘(ℝ, Fin r → ℝ) I 1 (iterFlow I q₀ r X) t₁ :=
    (hsmooth.contMDiffAt (hopen.mem_nhds ht₁)).of_le (by simp)
  have h0_mem : ((0 : ℝ), iterFlow I q₀ r X t₁) ∈ TauCeti.flowDomain Y :=
    TauCeti.mem_flowDomain_zero (hY.contMDiffAt.of_le (by simp))
  let pt : Fin (r + 1) → ℝ := Fin.cons (0 : ℝ) t₁
  let e0 : (Fin (r + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 1))
  let eTail : (Fin (r + 1) → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ({ toFun := Fin.tail
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ)).toContinuousLinearMap
  have h0_at : MDifferentiableAt 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, ℝ) (fun w : Fin (r + 1) → ℝ ↦ w 0) pt :=
    e0.mdifferentiableAt
  have htail_at : MDifferentiableAt 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, Fin r → ℝ)
      (fun w : Fin (r + 1) → ℝ ↦ Fin.tail w) pt :=
    eTail.mdifferentiableAt
  have hpair_at : MDifferentiableAt 𝓘(ℝ, Fin (r + 1) → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ))
      (fun w ↦ (w 0, Fin.tail w)) pt :=
    h0_at.prodMk htail_at
  have hpt0 : (pt 0, Fin.tail pt) = ((0 : ℝ), t₁) := by
    simp [pt]
  have hg_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ)) I g (pt 0, Fin.tail pt) := by
    rw [hpt0]
    exact (TauCeti.contMDiffAt_flowOf_comp le_rfl (hY.of_le (by simp))
      contMDiffAt_fst (hf_at.comp (0, t₁) contMDiffAt_snd) h0_mem).mdifferentiableAt one_ne_zero
  have hcomp_eq : iterFlow I q₀ (r + 1) (Fin.cons Y X) = g ∘ (fun w ↦ (w 0, Fin.tail w)) := by
    funext w
    rfl
  let v_pt : TangentSpace 𝓘(ℝ, Fin (r + 1) → ℝ) pt := v
  have hcomp_deriv : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) I (g ∘ fun w ↦ (w 0, Fin.tail w)) pt v_pt =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ)) I g (pt 0, Fin.tail pt)
        (mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ))
          (fun w ↦ (w 0, Fin.tail w)) pt v_pt) :=
    DFunLike.congr_fun (mfderiv_comp pt hg_at hpair_at) v_pt
  have hpair_deriv : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ))
      (fun w ↦ (w 0, Fin.tail w)) pt v_pt =
      (mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, ℝ) (fun w ↦ w 0) pt v_pt,
       mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, Fin r → ℝ) (fun w ↦ Fin.tail w) pt v_pt) := by
    have hprod_d := HasMFDerivAt.prodMk h0_at.hasMFDerivAt htail_at.hasMFDerivAt
    rw [hprod_d.mfderiv]
    rfl
  have h0_deriv : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, ℝ) (fun w ↦ w 0) pt v_pt = v 0 := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 1))).hasFDerivAt (x := pt)
      |>.hasMFDerivAt.mfderiv
    exact DFunLike.congr_fun h1 v_pt
  have htail_deriv : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, Fin r → ℝ) (fun w ↦ Fin.tail w) pt v_pt =
      Fin.tail v := by
    have h1 : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) 𝓘(ℝ, Fin r → ℝ) eTail pt = eTail :=
      (eTail.hasFDerivAt (x := pt)).hasMFDerivAt.mfderiv
    exact DFunLike.congr_fun h1 v_pt
  change mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) I (iterFlow I q₀ (r + 1) (Fin.cons Y X)) pt v_pt = _
  rw [hcomp_eq, hcomp_deriv]
  have hp0 : pt 0 = 0 := Fin.cons_zero _ _; have hptail : Fin.tail pt = t₁ := Fin.tail_cons _ _
  have hflow_deriv := TauCeti.mfderiv_flowOf_comp_apply (hY.of_le (by simp))
    (p := (pt 0, Fin.tail pt)) (hptail.symm ▸ hf_at.mdifferentiableAt one_ne_zero)
    (hp0.symm ▸ hptail.symm ▸ h0_mem)
    (mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin r → ℝ))
      (fun w ↦ (w 0, Fin.tail w)) pt v_pt)
  rw [hflow_deriv, hpair_deriv, h0_deriv, htail_deriv]
  have hid : (TauCeti.flowOf Y 0 : M → M) = id := funext (TauCeti.flowOf_zero Y)
  have hgoal_rw : ∀ (s0 : ℝ) (ht0 : Fin r → ℝ) (hs0 : s0 = 0) (hht : ht0 = t₁),
      v 0 • Y (TauCeti.flowOf Y s0 (iterFlow I q₀ r X ht0)) +
          mfderiv I I (TauCeti.flowOf Y s0) (iterFlow I q₀ r X ht0)
            (mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) ht0 (Fin.tail v)) =
        v 0 • Y (iterFlow I q₀ r X t₁) +
          mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₁ (Fin.tail v) := by
    rintro _ _ rfl rfl
    rw [TauCeti.flowOf_zero Y, hid, mfderiv_id]
    rfl
  exact hgoal_rw (pt 0) (Fin.tail pt) hp0 hptail

private lemma inBracketClosure_tangent_of_immersion [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [IsManifold I ∞ M] {r : ℕ} {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    {t₀ : Fin r → ℝ} (ht₀ : t₀ ∈ U) {F : (Fin r → ℝ) → M}
    (hF : ContMDiffOn 𝓘(ℝ, Fin r → ℝ) I ∞ F U)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t₀)) :
    ∃ U' : Set (Fin r → ℝ), IsOpen U' ∧ t₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ t ∈ U', Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t)) ∧
      ∀ {ℱ : Set (Π x : M, TangentSpace I x)}, (∀ X ∈ ℱ, CMDiff ∞ (T% X)) →
        (∀ X ∈ ℱ, ∀ t ∈ U', X (F t) ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t).toLinearMap) →
        ∀ {W : Π x : M, TangentSpace I x}, InBracketClosure I ℱ W →
          ∀ t ∈ U', W (F t) ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t).toLinearMap := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := TauCeti.extChartPartialDiffeomorph I ∞ (F t₀)
  have ht₀c : F t₀ ∈ c.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source (I := I) (n := ∞) (F t₀)).mpr
      BoundarylessManifold.isInteriorPoint
  let U₀ : Set (Fin r → ℝ) := U ∩ F ⁻¹' c.source
  have hU₀_open : IsOpen U₀ := hF.continuousOn.isOpen_inter_preimage hU c.open_source
  have ht₀U₀ : t₀ ∈ U₀ := ⟨ht₀, ht₀c⟩
  let g : (Fin r → ℝ) → E := c ∘ F
  have hg_smooth : ContMDiffOn 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, E) ∞ g U₀ :=
    c.contMDiffOn.comp (hF.mono inter_subset_left) inter_subset_right
  have hc_loc : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ c (F t₀) :=
    c.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ ht₀c
  have hc_inj : Function.Injective (mfderiv I 𝓘(ℝ, E) c (F t₀)) := by
    rw [← hc_loc.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hc_loc.mfderivToContinuousLinearEquiv (by simp)).injective
  have hg_inj : Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, E) g t₀) := by
    have hcomp := mfderiv_comp t₀ (hc_loc.mdifferentiableAt (by simp))
      ((hF.contMDiffAt (hU.mem_nhds ht₀)).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, E) (c ∘ F) t₀)
    rw [hcomp]
    exact hc_inj.comp hinj
  let dg : (Fin r → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, E) g t₀
  have hdg_inj : Function.Injective dg := hg_inj
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hdg_inj
  let h : (Fin r → ℝ) → (Fin r → ℝ) := L ∘ g
  have hh_smooth : ContMDiffOn 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ h U₀ :=
    L.contDiff.contMDiff.comp_contMDiffOn hg_smooth
  let e_id : TangentSpace 𝓘(ℝ, Fin r → ℝ) t₀ ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin r → ℝ) (h t₀) :=
    tangentSpaceCast 𝓘(ℝ, Fin r → ℝ) t₀ (h t₀)
  have hh_deriv :
      (e_id : TangentSpace 𝓘(ℝ, Fin r → ℝ) t₀ →L[ℝ] TangentSpace 𝓘(ℝ, Fin r → ℝ) (h t₀)) =
        mfderiv 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) h t₀ := by
    have hL_deriv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℝ) L (g t₀) = L :=
      (L.hasFDerivAt (x := g t₀)).hasMFDerivAt.mfderiv
    have hcomp := mfderiv_comp t₀ L.mdifferentiableAt
      ((hg_smooth.contMDiffAt (hU₀_open.mem_nhds ht₀U₀)).mdifferentiableAt (by simp))
    ext v
    change v = mfderiv 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) (L ∘ g) t₀ v
    rw [hcomp, ContinuousLinearMap.comp_apply, hL_deriv]
    exact (hL v).symm
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ h t₀ :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hh_smooth hU₀_open ht₀U₀
      BoundarylessManifold.isInteriorPoint (by simp) hh_deriv
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) (Fin r → ℝ) (Fin r → ℝ) ∞ :=
    hloc.localInverse
  let U' : Set (Fin r → ℝ) := U₀ ∩ h ⁻¹' Φ.source ∩ Φ.target
  have hU'_open : IsOpen U' :=
    (hh_smooth.continuousOn.isOpen_inter_preimage hU₀_open Φ.open_source).inter Φ.open_target
  have ht₀U' : t₀ ∈ U' := ⟨⟨ht₀U₀, hloc.localInverse_mem_source⟩, hloc.localInverse_mem_target⟩
  have hU'_sub : U' ⊆ U := fun _ ht ↦ ht.1.1.1
  let projChart : M → (Fin r → ℝ) := Φ ∘ L ∘ c
  have hπF : ∀ t ∈ U', projChart (F t) = t := fun t ht ↦
    hloc.localInverse_left_inv ht.2
  have hπ_at : ∀ t ∈ U', ContMDiffAt I 𝓘(ℝ, Fin r → ℝ) ∞ projChart (F t) := by
    intro t ht
    have hc_at : ContMDiffAt I 𝓘(ℝ, E) ∞ c (F t) :=
      c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds ht.1.1.2)
    have hL_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℝ) ∞ L (c (F t)) :=
      L.contDiff.contMDiff.contMDiffAt
    have hΦ_at : ContMDiffAt 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ Φ (L (c (F t))) :=
      Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds ht.1.2)
    exact hΦ_at.comp (F t) (hL_at.comp (F t) hc_at)
  have hleft_inv : ∀ t ∈ U', ∀ v : Fin r → ℝ,
      mfderiv I 𝓘(ℝ, Fin r → ℝ) projChart (F t) (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t v) = v := by
    intro t ht v
    have hπF_ev : projChart ∘ F =ᶠ[𝓝 t] id := by
      filter_upwards [hU'_open.mem_nhds ht] with s hs
      exact hπF s hs
    have hcomp := mfderiv_comp t ((hπ_at t ht).mdifferentiableAt (by simp))
      ((hF.contMDiffAt (hU.mem_nhds ht.1.1.1)).mdifferentiableAt (by simp))
    rw [hπF_ev.mfderiv_eq, mfderiv_id] at hcomp
    exact DFunLike.congr_fun hcomp.symm v
  have hinj_on : ∀ t ∈ U', Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) I F t) :=
    fun t ht ↦ Function.LeftInverse.injective (g := mfderiv I 𝓘(ℝ, Fin r → ℝ) projChart (F t))
      fun v ↦ hleft_inv t ht v
  refine ⟨U', hU'_open, ht₀U', hU'_sub, hinj_on, ?_⟩
  intro ℱ hℱ htan W hW
  induction hW with
  | of_mem hX => exact htan _ hX
  | zero =>
    intro t _
    exact ⟨0, map_zero _⟩
  | add _ _ ihV ihW =>
    intro t ht
    obtain ⟨v₁, hv₁⟩ := ihV t ht
    obtain ⟨v₂, hv₂⟩ := ihW t ht
    exact ⟨v₁ + v₂, (map_add _ v₁ v₂).trans (congrArg₂ (· + ·) hv₁ hv₂)⟩
  | smul c _ ihV =>
    intro t ht
    obtain ⟨v, hv⟩ := ihV t ht
    exact ⟨c • v, (map_smul _ c v).trans (congrArg (c • ·) hv)⟩
  | @bracket V₁ V₂ hV₁ hV₂ ihV₁ ihV₂ =>
    intro t ht
    have hV₁_smooth : CMDiff ∞ (T% V₁) := hV₁.contMDiff hℱ
    have hV₂_smooth : CMDiff ∞ (T% V₂) := hV₂.contMDiff hℱ
    let pullV (V : Π x : M, TangentSpace I x) :
        Π s : Fin r → ℝ, TangentSpace 𝓘(ℝ, Fin r → ℝ) s :=
      fun s ↦ mvfderiv I projChart (F s) (V (F s))
    have hpull_mdiff {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
        MDifferentiableAt 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ).tangent (T% (pullV V)) t := by
      rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt,
        ← mdifferentiableAt_iff_differentiableAt]
      have hcomp_V : MDifferentiableAt 𝓘(ℝ, Fin r → ℝ) I.tangent
          (fun s ↦ (V (F s) : TangentBundle I M)) t :=
        ((hV.mdifferentiable (by simp)) (F t)).comp t
          ((hF.contMDiffAt (hU.mem_nhds ht.1.1.1)).mdifferentiableAt (by simp))
      have htan_map : MDifferentiableAt 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ).tangent
          (fun s ↦ tangentMap I 𝓘(ℝ, Fin r → ℝ) projChart (V (F s) : TangentBundle I M)) t :=
        (((hπ_at t ht).contMDiffAt_tangentMap (m := 1) (by simp)).mdifferentiableAt
          (by simp)).comp t hcomp_V
      have hsnd : MDifferentiableAt 𝓘(ℝ, Fin r → ℝ).tangent 𝓘(ℝ, Fin r → ℝ)
          (fun p : TangentBundle 𝓘(ℝ, Fin r → ℝ) (Fin r → ℝ) ↦ @id (Fin r → ℝ) p.snd)
          (tangentMap I 𝓘(ℝ, Fin r → ℝ) projChart (V (F t) : TangentBundle I M)) :=
        (contMDiff_snd_tangentBundle_modelSpace (Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ)
          (n := 1)).mdifferentiable (by simp) |>.mdifferentiableAt
      exact (hsnd.comp t htan_map).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hrel {V : Π x : M, TangentSpace I x}
        (hVtan : ∀ s ∈ U', V (F s) ∈ LinearMap.range (mfderiv 𝓘(ℝ, Fin r → ℝ) I F s).toLinearMap) :
        ∀ᶠ s in 𝓝 t, mfderiv 𝓘(ℝ, Fin r → ℝ) I F s (pullV V s) = V (F s) := by
      filter_upwards [hU'_open.mem_nhds ht] with s hs
      obtain ⟨v, hv⟩ := hVtan s hs
      have hpv : pullV V s = v := by
        change mfderiv I 𝓘(ℝ, Fin r → ℝ) projChart (F s) (V (F s)) = v
        rw [← hv]
        exact hleft_inv s hs v
      rw [hpv]
      exact hv
    have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      simp
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2le
    have : IsManifold 𝓘(ℝ, Fin r → ℝ) (minSmoothness ℝ 2) (Fin r → ℝ) :=
      IsManifold.of_le (n := ∞) h2le
    have hbr := TauCeti.mfderiv_mlieBracket_of_eventually_related
      (hF.contMDiffAt (hU.mem_nhds ht.1.1.1)) h2le
      (hpull_mdiff hV₁_smooth) (hpull_mdiff hV₂_smooth)
      ((hV₁_smooth.mdifferentiable (by simp)).mdifferentiableAt)
      ((hV₂_smooth.mdifferentiable (by simp)).mdifferentiableAt)
      (hrel ihV₁) (hrel ihV₂)
    exact ⟨VectorField.mlieBracket 𝓘(ℝ, Fin r → ℝ) (pullV V₁) (pullV V₂) t, hbr⟩

private lemma exists_injective_mfderiv_iterFlow [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q₀ : M) :
    ∀ r : ℕ, r ≤ Module.finrank ℝ E →
      ∃ (X : Fin r → Π x : M, TangentSpace I x) (t₀ : Fin r → ℝ),
        (∀ i, X i ∈ ℱ) ∧ IterFlowValid I q₀ r X t₀ ∧
          Function.Injective (mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₀) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro r hr
  induction r with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i ↦ Fin.elim0 i, trivial, fun u v _ ↦ ?_⟩
    exact funext fun i ↦ Fin.elim0 i
  | succ r ih =>
    obtain ⟨X, t₀, hX, ht₀, hinj⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨hopen, hsmooth⟩ := isOpen_and_contMDiffOn_iterFlow q₀ r (fun i ↦ hℱ _ (hX i))
    obtain ⟨U', hU'_open, ht₀U', hU'_sub, hinj_on, hbr_tan⟩ :=
      inBracketClosure_tangent_of_immersion hopen ht₀ hsmooth hinj
    have hex : ∃ Y ∈ ℱ, ∃ t₁ ∈ U',
        Y (iterFlow I q₀ r X t₁) ∉
          LinearMap.range (mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₁).toLinearMap := by
      by_contra! hall
      have htop : LinearMap.range
          (mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₀).toLinearMap = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv : v ∈ {w | ∃ W, InBracketClosure I ℱ W ∧ W (iterFlow I q₀ r X t₀) = w} := by
          rw [(isBracketGeneratingFamily_iff_univ (I := I)).mp hgen]
          exact mem_univ v
        obtain ⟨W, hW, rfl⟩ := hv
        exact hbr_tan hℱ hall hW t₀ ht₀U'
      have hdim_range : Module.finrank ℝ
          (LinearMap.range (mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₀).toLinearMap) =
          Module.finrank ℝ (TangentSpace I (iterFlow I q₀ r X t₀)) := by
        rw [htop, finrank_top]
      rw [LinearMap.finrank_range_of_inj hinj] at hdim_range
      change Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ E at hdim_range
      rw [Module.finrank_fin_fun] at hdim_range
      omega
    obtain ⟨Y, hY, t₁, ht₁U', hnot_mem⟩ := hex
    refine ⟨Fin.cons Y X, Fin.cons 0 t₁, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hY
      · intro j
        exact hX j
    · simp only [IterFlowValid, Fin.cons_zero, Fin.tail_cons]
      exact ⟨hU'_sub ht₁U', TauCeti.mem_flowDomain_zero ((hℱ Y hY).contMDiffAt.of_le (by simp))⟩
    · intro u w huw
      let d_uw : Fin (r + 1) → ℝ := (u : Fin (r + 1) → ℝ) - (w : Fin (r + 1) → ℝ)
      have hsub : mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) I
          (iterFlow I q₀ (r + 1) (Fin.cons Y X)) (Fin.cons 0 t₁) d_uw = 0 := by
        change (mfderiv 𝓘(ℝ, Fin (r + 1) → ℝ) I
          (iterFlow I q₀ (r + 1) (Fin.cons Y X)) (Fin.cons 0 t₁)) (u - w) = 0
        rw [map_sub, huw, sub_self]
      rw [mfderiv_iterFlow_cons_zero q₀ r (hℱ Y hY) (fun i ↦ hℱ _ (hX i))
        (hU'_sub ht₁U')] at hsub
      have hv0 : d_uw 0 = 0 := by
        by_contra h0
        apply hnot_mem
        let v_tail : TangentSpace 𝓘(ℝ, Fin r → ℝ) t₁ := Fin.tail d_uw
        refine ⟨(-(d_uw 0)⁻¹) • v_tail, ?_⟩
        rw [ContinuousLinearMap.coe_coe, map_smul, neg_smul]
        have heq : mfderiv 𝓘(ℝ, Fin r → ℝ) I (iterFlow I q₀ r X) t₁ v_tail =
            -(d_uw 0 • Y (iterFlow I q₀ r X t₁)) :=
          eq_neg_of_add_eq_zero_right hsub
        rw [heq, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [hv0, zero_smul, zero_add] at hsub
      have htail : Fin.tail d_uw = 0 :=
        (hinj_on t₁ ht₁U') (hsub.trans (map_zero _).symm)
      have hdiff_zero : d_uw = 0 := by
        rw [← Fin.cons_self_tail d_uw, hv0, htail]
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      exact sub_eq_zero.mp hdiff_zero

private lemma flowOrbit_mem_nhds [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q₀ : M) :
    flowOrbit I ℱ q₀ ∈ 𝓝 q₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let d := Module.finrank ℝ E
  obtain ⟨X, t₀, hX, ht₀, hinj⟩ :=
    exists_injective_mfderiv_iterFlow hℱ hgen q₀ d le_rfl
  obtain ⟨hUopen, hUsmooth⟩ := isOpen_and_contMDiffOn_iterFlow q₀ d (fun i ↦ hℱ _ (hX i))
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) I ∞ (iterFlow I q₀ d X) t₀ :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hUsmooth hUopen ht₀
      BoundarylessManifold.isInteriorPoint (by simp) hinj (Module.finrank_fin_fun ℝ)
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin d → ℝ) I (Fin d → ℝ) M ∞ := hloc.localInverse.symm
  have ht₀Φ : t₀ ∈ Φ.source := hloc.localInverse_mem_target
  have hFΦ : EqOn (iterFlow I q₀ d X) Φ Φ.source := fun t ht ↦ by
    have hmem : Φ t ∈ hloc.localInverse.source := Φ.map_source ht
    have hinv : hloc.localInverse (Φ t) = t := Φ.left_inv ht
    have hright : iterFlow I q₀ d X (hloc.localInverse (Φ t)) = Φ t :=
      hloc.localInverse_right_inv hmem
    rwa [hinv] at hright
  let U : Set (Fin d → ℝ) := {t | IterFlowValid I q₀ d X t}
  let W : Set M := Φ.toOpenPartialHomeomorph '' (U ∩ Φ.source)
  have hWopen : IsOpen W :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUopen.inter Φ.open_source)
      inter_subset_right
  have hp₀W : iterFlow I q₀ d X t₀ ∈ W := by
    rw [hFΦ ht₀Φ]
    exact mem_image_of_mem _ ⟨ht₀, ht₀Φ⟩
  have hWsub : W ⊆ flowOrbit I ℱ q₀ := by
    rintro _ ⟨t, ⟨htU, htΦ⟩, rfl⟩
    change FlowReachable I ℱ q₀ (Φ t)
    rw [← hFΦ htΦ]
    exact iterFlow_flowReachable q₀ d hX htU
  obtain ⟨hVopen, hVcont⟩ := isOpen_and_continuousOn_fwdFlow d (fun i ↦ hℱ _ (hX i)) t₀
  let V₀ : Set M := {q | FwdFlowValid I d X t₀ q}
  let V : Set M := V₀ ∩ fwdFlow I d X t₀ ⁻¹' W
  have hV_open : IsOpen V := hVcont.isOpen_inter_preimage hVopen hWopen
  have hq₀V : q₀ ∈ V := by
    refine ⟨(fwdFlowValid_iff_iterFlowValid d X t₀ q₀).mpr ht₀, ?_⟩
    simpa only [mem_preimage, fwdFlow_eq_iterFlow] using hp₀W
  refine Filter.mem_of_superset (hV_open.mem_nhds hq₀V) fun q hq ↦ ?_
  have h1 : FlowReachable I ℱ q (fwdFlow I d X t₀ q) := fwdFlow_flowReachable d hX t₀ hq.1
  have h2 : FlowReachable I ℱ q₀ (fwdFlow I d X t₀ q) := hWsub hq.2
  exact h2.trans (h1.symm fun Z hZ ↦ (hℱ Z hZ).of_le (by simp))

/-- **Sussmann / Agrachev–Sachkov Flow-Orbit Accessibility Theorem**: For any bracket-generating
family `ℱ` of smooth (`C^∞`) vector fields on a boundaryless Hausdorff manifold modeled on a
finite-dimensional real normed space, every flow orbit `flowOrbit I ℱ q` is both open and closed
(`IsClopen`). -/
theorem isClopen_flowOrbit [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q : M) :
    IsClopen (flowOrbit I ℱ q) := by
  have hopen : IsOpen (flowOrbit I ℱ q) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rw [← flowOrbit_eq_of_flowReachable (fun Z hZ ↦ (hℱ Z hZ).of_le (by simp)) hp]
    exact flowOrbit_mem_nhds hℱ hgen p
  have hclosed : IsClosed (flowOrbit I ℱ q) := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun p hp ↦ ?_) subset_closure
    obtain ⟨y, hy_nhds, hy_orb⟩ :=
      mem_closure_iff_nhds.mp hp (flowOrbit I ℱ p) (flowOrbit_mem_nhds hℱ hgen p)
    exact hy_orb.trans ((hy_nhds : FlowReachable I ℱ p y).symm fun Z hZ ↦ (hℱ Z hZ).of_le (by simp))
  exact ⟨hclosed, hopen⟩

/-- **Global Flow-Orbit Accessibility**: On a connected boundaryless Hausdorff smooth manifold
modeled on a finite-dimensional real normed space, the flow orbit of any bracket-generating
family of smooth (`C^∞`) vector fields is the whole manifold `Set.univ`. -/
theorem flowOrbit_eq_univ [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q : M) :
    flowOrbit I ℱ q = univ :=
  (isClopen_flowOrbit hℱ hgen q).eq_univ ⟨q, self_mem_flowOrbit ℱ q⟩

/-- Any two points on a connected boundaryless Hausdorff smooth manifold modeled on a
finite-dimensional real normed space are connected by finitely many maximal-flow steps of a
bracket-generating family of smooth (`C^∞`) vector fields. -/
theorem flowReachable_of_isBracketGeneratingFamily [FiniteDimensional ℝ E] [T2Space M]
    [ConnectedSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q p : M) :
    FlowReachable I ℱ q p := by
  rw [← mem_flowOrbit, flowOrbit_eq_univ hℱ hgen q]
  exact mem_univ p

/-- On a connected boundaryless Hausdorff smooth manifold modeled on a finite-dimensional real
normed space, any pair `{X, Y}` of smooth (`C^∞`) vector fields whose Lie brackets span every
tangent space steers any initial point `q : M` to any target point `p : M` via a valid alternating
composition of maximal flows. -/
theorem exists_alternatingFlowValid_of_isBracketGeneratingFamily [FiniteDimensional ℝ E]
    [T2Space M] [ConnectedSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hgen : IsBracketGeneratingFamily I {X, Y}) (q p : M) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ,
      AlternatingFlowValid I X Y s t q ∧ evalAlternatingFlow I X Y s t q = p := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine exists_alternatingFlowValid_evalAlternatingFlow_eq
    (hX.of_le (by simp)) (hY.of_le (by simp))
    (flowReachable_of_isBracketGeneratingFamily (fun Z hZ ↦ ?_) hgen q p)
  rcases hZ with rfl | rfl
  · exact hX
  · exact hY

end OrbitTheorem

section ChowRashevsky

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The set `Γ_∞(D)` of globally smooth (`C^∞`) vector fields on `M` taking values in a
distribution `D : Π x : M, Submodule ℝ (TangentSpace I x)`. -/
def smoothSections [IsManifold I ∞ M] (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    Set (Π x : M, TangentSpace I x) :=
  {X : Π x : M, TangentSpace I x | CMDiff ∞ (T% X) ∧ ∀ x : M, X x ∈ D x}

variable (I) in
/-- Definitional unfolding of `Manifold.smoothSections`. -/
lemma smoothSections_def [IsManifold I ∞ M] (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    smoothSections I D = {X : Π x : M, TangentSpace I x | CMDiff ∞ (T% X) ∧ ∀ x : M, X x ∈ D x} :=
  rfl

/-- Membership characterization for `Manifold.smoothSections`. -/
@[simp, grind =]
lemma mem_smoothSections [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {X : Π x : M, TangentSpace I x} :
    X ∈ smoothSections I D ↔ CMDiff ∞ (T% X) ∧ ∀ x : M, X x ∈ D x :=
  Iff.rfl

variable (I) in
/-- A tangent distribution `D : Π x : M, Submodule ℝ (TangentSpace I x)` is *bracket-generating*
if the family `smoothSections I D` of its smooth global sections is bracket-generating, i.e.,
iterated Lie brackets of smooth sections of `D` span `TangentSpace I q` at every `q : M`. -/
def IsBracketGenerating [IsManifold I ∞ M] (D : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  IsBracketGeneratingFamily I (smoothSections I D)

variable (I) in
/-- Definitional unfolding of `Manifold.IsBracketGenerating`. -/
lemma isBracketGenerating_def [IsManifold I ∞ M] (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    IsBracketGenerating I D = IsBracketGeneratingFamily I (smoothSections I D) :=
  rfl

/-- Any distribution containing a bracket-generating family of smooth sections is itself
bracket-generating. -/
lemma isBracketGenerating_of_subset [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {ℱ : Set (Π x : M, TangentSpace I x)} (hsub : ℱ ⊆ smoothSections I D)
    (hgen : IsBracketGeneratingFamily I ℱ) :
    IsBracketGenerating I D :=
  hgen.mono hsub

variable (I) in
/-- An absolutely continuous horizontal curve on `[0, 1]` for a distribution `D`:
`γ : ℝ → M` is continuous on `Icc 0 1`, in every smooth chart `e ∈ atlas H M` the local
coordinate representation `(e.extend I) ∘ γ` is `AbsolutelyContinuousOnInterval` on every compact
subinterval `[a, b] ⊆ Icc 0 1` mapped into `e.source`, and for `volume`-almost every `t ∈ Icc 0 1`,
`γ` is differentiable at `t` with velocity `mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)`. -/
structure IsAbsContHorizontalCurve (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (γ : ℝ → M) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  chart_absCont : ∀ e ∈ atlas H M, ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc 0 1 →
    MapsTo γ (Icc a b) e.source →
    AbsolutelyContinuousOnInterval ((e.extend I) ∘ γ) a b
  ae_horizontal : ∀ᵐ t : ℝ, t ∈ Icc 0 1 →
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)

variable (I) in
/-- The horizontal orbit `horizontalOrbit I D q` of points `p : M` reachable from `q` by an
absolutely continuous horizontal curve on `[0, 1]`. -/
def horizontalOrbit (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) : Set M :=
  {p | ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ IsAbsContHorizontalCurve I D γ}

variable (I) in
/-- Definitional unfolding of `Manifold.horizontalOrbit`. -/
lemma horizontalOrbit_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) :
    horizontalOrbit I D q = {p | ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ IsAbsContHorizontalCurve I D γ} :=
  rfl

/-- Membership characterization for `Manifold.horizontalOrbit`. -/
@[simp, grind =]
lemma mem_horizontalOrbit {D : Π x : M, Submodule ℝ (TangentSpace I x)} {q p : M} :
    p ∈ horizontalOrbit I D q ↔ ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ IsAbsContHorizontalCurve I D γ :=
  Iff.rfl

variable (I) in
/-- The smooth horizontal orbit `smoothHorizontalOrbit I D q` of points `p : M` reachable from `q`
by a globally smooth (`C^∞`), globally horizontal curve on `ℝ`. -/
def smoothHorizontalOrbit (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) : Set M :=
  {p | ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ CMDiff ∞ γ ∧ IsHorizontalCurve I D γ}

variable (I) in
/-- Definitional unfolding of `Manifold.smoothHorizontalOrbit`. -/
lemma smoothHorizontalOrbit_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) :
    smoothHorizontalOrbit I D q =
      {p | ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ CMDiff ∞ γ ∧ IsHorizontalCurve I D γ} :=
  rfl

/-- Membership characterization for `Manifold.smoothHorizontalOrbit`. -/
@[simp, grind =]
lemma mem_smoothHorizontalOrbit {D : Π x : M, Submodule ℝ (TangentSpace I x)} {q p : M} :
    p ∈ smoothHorizontalOrbit I D q ↔
      ∃ γ : ℝ → M, γ 0 = q ∧ γ 1 = p ∧ CMDiff ∞ γ ∧ IsHorizontalCurve I D γ :=
  Iff.rfl

/-- Every globally `C^1` globally horizontal curve is an absolutely continuous horizontal curve
on `[0, 1]`. -/
lemma IsHorizontalCurve.isAbsContHorizontalCurve [IsManifold I 1 M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {γ : ℝ → M}
    (hγ : CMDiff 1 γ) (hhor : IsHorizontalCurve I D γ) :
    IsAbsContHorizontalCurve I D γ where
  continuousOn := hγ.continuous.continuousOn
  chart_absCont e he a b hab _ hmaps := by
    have he_smooth : ContMDiffOn I 𝓘(ℝ, E) 1 (e.extend I) e.source :=
      e.contMDiffOn_extend (IsManifold.subset_maximalAtlas he)
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 ((e.extend I) ∘ γ) (Icc a b) :=
      he_smooth.comp hγ.contMDiffOn hmaps
    rw [contMDiffOn_iff_contDiffOn] at hcomp
    exact (uIcc_of_le hab ▸ hcomp).absolutelyContinuousOnInterval
  ae_horizontal := Eventually.of_forall fun t _ ↦
    ⟨(hγ.mdifferentiable one_ne_zero) t, isHorizontalCurve_iff.mp hhor t⟩

/-- Every point in `smoothHorizontalOrbit I D q` belongs to `horizontalOrbit I D q`. -/
lemma smoothHorizontalOrbit_subset_horizontalOrbit [IsManifold I 1 M]
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) :
    smoothHorizontalOrbit I D q ⊆ horizontalOrbit I D q := by
  rintro p ⟨γ, h0, h1, hγ, hhor⟩
  exact ⟨γ, h0, h1, hhor.isAbsContHorizontalCurve (hγ.of_le (by simp))⟩

/-- Endpoint-flattened smooth horizontal interpolation along a single maximal-flow step. -/
private lemma exists_flat_smooth_horizontal_flowStep [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hXD : ∀ x, X x ∈ D x)
    {t_step : ℝ} {x : M} (ht : (t_step, x) ∈ TauCeti.flowDomain X) :
    ∃ η : ℝ → M, η 0 = x ∧ η 1 = TauCeti.flowOf X t_step x ∧
      CMDiff ∞ η ∧ IsHorizontalCurve I D η ∧
      η =ᶠ[𝓝 0] (fun _ ↦ x) ∧ η =ᶠ[𝓝 1] (fun _ ↦ TauCeti.flowOf X t_step x) := by
  let f : ℝ → ℝ := fun s ↦ Real.smoothTransition (3 * s - 1) * t_step
  have hf_smooth : ContDiff ℝ ∞ f :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const
  have hf_mem_uIcc (s : ℝ) : f s ∈ uIcc 0 t_step := by
    have h0 : 0 ≤ Real.smoothTransition (3 * s - 1) := Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition (3 * s - 1) ≤ 1 := Real.smoothTransition.le_one _
    rcases le_total 0 t_step with ht0 | ht0
    · rw [uIcc_of_le ht0]
      exact ⟨mul_nonneg h0 ht0, mul_le_of_le_one_left ht0 h1⟩
    · rw [uIcc_of_ge ht0]
      exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 ht0⟩
  have hf_dom (s : ℝ) : (f s, x) ∈ TauCeti.flowDomain X := by
    have h0 : 0 ∈ maximalIntegralCurveInterval X x :=
      TauCeti.mem_flowDomain.mp (TauCeti.mem_flowDomain_zero (hX.contMDiffAt.of_le (by simp)))
    have ht' : t_step ∈ maximalIntegralCurveInterval X x := TauCeti.mem_flowDomain.mp ht
    exact TauCeti.mem_flowDomain.mpr
      (ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht' (hf_mem_uIcc s))
  let η : ℝ → M := fun s ↦ TauCeti.flowOf X (f s) x
  have hη_smooth : CMDiff ∞ η := fun s ↦
    (TauCeti.contMDiffAt_flowOf_comp le_top hX hf_smooth.contMDiff.contMDiffAt
      contMDiffAt_const (hf_dom s)).contMDiffWithinAt
  have hη_hor : IsHorizontalCurve I D η := by
    rw [isHorizontalCurve_iff]
    intro s
    have htraj : MDifferentiableAt 𝓘(ℝ) I (fun τ ↦ TauCeti.flowOf X τ x) (f s) :=
      TauCeti.mdifferentiableAt_flowOf (hX.of_le (by simp)) (hf_dom s)
    have hf_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) f s :=
      (hf_smooth.of_le (by simp)).contMDiff.mdifferentiable one_ne_zero s
    let c : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s 1
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I η s 1 = c • X (η s) := by
      change mfderiv 𝓘(ℝ, ℝ) I ((fun τ ↦ TauCeti.flowOf X τ x) ∘ f) s 1 = _
      rw [mfderiv_comp s htraj hf_mdiff, ContinuousLinearMap.comp_apply]
      exact TauCeti.mfderiv_flowOf_trajectory_apply (hX.of_le (by simp)) (hf_dom s) c
    rw [hcomp]
    exact (D (η s)).smul_mem c (hXD (η s))
  have hη0_ev : η =ᶠ[𝓝 0] (fun _ ↦ x) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)] with s (hs : s < 1 / 3)
    have htr : Real.smoothTransition (3 * s - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [η, f, htr]
  have hη1_ev : η =ᶠ[𝓝 1] (fun _ ↦ TauCeti.flowOf X t_step x) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)] with s (hs : 2 / 3 < s)
    have htr : Real.smoothTransition (3 * s - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [η, f, htr]
  exact ⟨η, hη0_ev.eq_of_nhds, hη1_ev.eq_of_nhds, hη_smooth, hη_hor, hη0_ev, hη1_ev⟩

/-- Concatenation of two endpoint-flattened smooth horizontal curves. -/
private lemma concat_flat_smooth_horizontal
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {q m p : M} {α β : ℝ → M}
    (hα : CMDiff ∞ α) (hαhor : IsHorizontalCurve I D α)
    (hα0_ev : α =ᶠ[𝓝 0] (fun _ ↦ q)) (hα1_ev : α =ᶠ[𝓝 1] (fun _ ↦ m))
    (hβ : CMDiff ∞ β) (hβhor : IsHorizontalCurve I D β)
    (hβ0_ev : β =ᶠ[𝓝 0] (fun _ ↦ m)) (hβ1_ev : β =ᶠ[𝓝 1] (fun _ ↦ p)) :
    ∃ η : ℝ → M, η 0 = q ∧ η 1 = p ∧ CMDiff ∞ η ∧ IsHorizontalCurve I D η ∧
      η =ᶠ[𝓝 0] (fun _ ↦ q) ∧ η =ᶠ[𝓝 1] (fun _ ↦ p) := by
  let f : ℝ → M := fun t ↦ α (2 * t)
  let g : ℝ → M := fun t ↦ β (2 * t - 1)
  let η : ℝ → M := piecewise (Iic (1 / 2 : ℝ)) f g
  have ht1 : Continuous fun t : ℝ ↦ 2 * t := by fun_prop
  have ht2 : Continuous fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have hc : f =ᶠ[𝓝 (1 / 2 : ℝ)] g :=
    (hα1_ev.comp_tendsto (ht1.tendsto' _ _ (by norm_num))).trans
      (hβ0_ev.comp_tendsto (ht2.tendsto' _ _ (by norm_num))).symm
  have hη_smooth : CMDiff ∞ η :=
    (hα.comp (contMDiff_iff_contDiff.mpr (by fun_prop))).piecewise_Iic
      (hβ.comp (contMDiff_iff_contDiff.mpr (by fun_prop))) hc
  have hαd : MDifferentiable 𝓘(ℝ, ℝ) I α := hα.mdifferentiable (by simp)
  have hβd : MDifferentiable 𝓘(ℝ, ℝ) I β := hβ.mdifferentiable (by simp)
  have hη_hor : IsHorizontalCurve I D η := by
    rw [isHorizontalCurve_iff]
    intro t
    rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
    · have hev : η =ᶠ[𝓝 t] α ∘ (fun u : ℝ ↦ 2 * u) := by
        filter_upwards [Iio_mem_nhds hlt] with u (hu : u < 1 / 2)
        exact (Iic (1 / 2 : ℝ)).piecewise_eq_of_mem f g hu.le
      have hηt : η t = α (2 * t) := hev.eq_of_nhds
      have hsc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * u) t 1 =
          (2 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (2 * t)) := by
        have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * u) t
            (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)) := by
          have hd0 : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 : ℝ) t := by
            simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          exact hd0.hasFDerivAt.hasMFDerivAt
        have h2 := DFunLike.congr_fun h1.mfderiv 1
        refine h2.trans ?_
        change (1 : ℝ) • (2 : ℝ) = (2 : ℝ) • (1 : ℝ)
        simp
      have hd : mfderiv 𝓘(ℝ, ℝ) I (α ∘ (fun u : ℝ ↦ 2 * u)) t 1 =
          (2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I α (2 * t) 1 := by
        rw [mfderiv_comp t (hαd (2 * t))
          ((by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ 2 * u).contMDiff.mdifferentiable one_ne_zero t),
          ContinuousLinearMap.comp_apply, hsc, ContinuousLinearMap.map_smul]
      rw [hev.mfderiv_eq, ContinuousLinearMap.comp_apply]
      have hcast : ∀ (y : M) (hy : η t = y) (v : TangentSpace I y),
          ((tangentSpaceCast I y (η t) : TangentSpace I y →L[ℝ] TangentSpace I (η t)) v) ∈ D (η t) ↔
            v ∈ D y := by
        rintro _ rfl _
        rfl
      rw [hcast ((α ∘ fun u : ℝ ↦ 2 * u) t) hηt _, hd]
      exact (D (α (2 * t))).smul_mem _ (isHorizontalCurve_iff.mp hαhor (2 * t))
    · have hev : η =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ m) := by
        filter_upwards [hα1_ev.comp_tendsto (ht1.tendsto' _ _ (by norm_num)),
          hβ0_ev.comp_tendsto (ht2.tendsto' _ _ (by norm_num))] with u huα huβ
        by_cases hu : u ≤ (1 / 2 : ℝ)
        · dsimp only [η]
          rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_mem f g hu]
        · dsimp only [η]
          rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g hu]
      rw [hev.mfderiv_eq, hev.eq_of_nhds, mfderiv_const]
      exact (D m).zero_mem
    · have hev : η =ᶠ[𝓝 t] β ∘ (fun u : ℝ ↦ 2 * u - 1) := by
        filter_upwards [Ioi_mem_nhds hgt] with u (hu : 1 / 2 < u)
        exact (Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g (not_le_of_gt hu)
      have hηt : η t = β (2 * t - 1) := hev.eq_of_nhds
      have hsc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * u - 1) t 1 =
          (2 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (2 * t - 1)) := by
        have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ 2 * u - 1) t
            (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)) := by
          have hd0 : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) (2 : ℝ) t := by
            simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
          exact hd0.hasFDerivAt.hasMFDerivAt
        have h2 := DFunLike.congr_fun h1.mfderiv 1
        refine h2.trans ?_
        change (1 : ℝ) • (2 : ℝ) = (2 : ℝ) • (1 : ℝ)
        simp
      have hd : mfderiv 𝓘(ℝ, ℝ) I (β ∘ (fun u : ℝ ↦ 2 * u - 1)) t 1 =
          (2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I β (2 * t - 1) 1 := by
        rw [mfderiv_comp t (hβd (2 * t - 1))
          ((by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ 2 * u - 1).contMDiff.mdifferentiable
            one_ne_zero t),
          ContinuousLinearMap.comp_apply, hsc, ContinuousLinearMap.map_smul]
      rw [hev.mfderiv_eq, ContinuousLinearMap.comp_apply]
      have hcast : ∀ (y : M) (hy : η t = y) (v : TangentSpace I y),
          ((tangentSpaceCast I y (η t) : TangentSpace I y →L[ℝ] TangentSpace I (η t)) v) ∈ D (η t) ↔
            v ∈ D y := by
        rintro _ rfl _
        rfl
      rw [hcast ((β ∘ fun u : ℝ ↦ 2 * u - 1) t) hηt _, hd]
      exact (D (β (2 * t - 1))).smul_mem _ (isHorizontalCurve_iff.mp hβhor (2 * t - 1))
  have hη0_ev : η =ᶠ[𝓝 0] (fun _ ↦ q) := by
    filter_upwards [hα0_ev.comp_tendsto (ht1.tendsto' _ _ (by norm_num)),
      Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t htα (ht : t < 1 / 2)
    dsimp only [η]
    rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_mem f g ht.le]
  have hη1_ev : η =ᶠ[𝓝 1] (fun _ ↦ p) := by
    filter_upwards [hβ1_ev.comp_tendsto (ht2.tendsto' _ _ (by norm_num)),
      Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with t htβ (ht : 1 / 2 < t)
    dsimp only [η]
    rwa [(Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem f g (not_le_of_gt ht)]
  exact ⟨η, hη0_ev.eq_of_nhds, hη1_ev.eq_of_nhds, hη_smooth, hη_hor, hη0_ev, hη1_ev⟩

/-- Every point reachable by finitely many maximal flows of smooth sections of `D` is joined to
the basepoint by a globally smooth (`C^∞`), globally horizontal curve. -/
theorem flowOrbit_subset_smoothHorizontalOrbit [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {ℱ : Set (Π x : M, TangentSpace I x)} (hsub : ℱ ⊆ smoothSections I D) (q : M) :
    flowOrbit I ℱ q ⊆ smoothHorizontalOrbit I D q := by
  suffices H : ∀ p, FlowReachable I ℱ q p →
      ∃ η : ℝ → M, η 0 = q ∧ η 1 = p ∧ CMDiff ∞ η ∧ IsHorizontalCurve I D η ∧
        η =ᶠ[𝓝 0] (fun _ ↦ q) ∧ η =ᶠ[𝓝 1] (fun _ ↦ p) by
    intro p hp
    obtain ⟨η, h0, h1, hη, hhor, -⟩ := H p hp
    exact ⟨η, h0, h1, hη, hhor⟩
  intro p hp
  induction hp with
  | refl =>
    exact ⟨fun _ ↦ q, rfl, rfl, contMDiff_const,
      isHorizontalCurve_iff.mpr fun _ ↦ by
        rw [mfderiv_const]
        exact (D q).zero_mem,
      Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl⟩
  | @tail m r _ hstep ih =>
    obtain ⟨α, _, _, hα, hαhor, hα0_ev, hα1_ev⟩ := ih
    rcases hstep with ⟨X, hXℱ, t_step, ht_dom, rfl⟩
    obtain ⟨hX_smooth, hXD⟩ := hsub hXℱ
    obtain ⟨β, _, _, hβ, hβhor, hβ0_ev, hβ1_ev⟩ :=
      exists_flat_smooth_horizontal_flowStep hX_smooth hXD ht_dom
    exact concat_flat_smooth_horizontal hα hαhor hα0_ev hα1_ev hβ hβhor hβ0_ev hβ1_ev

/-- Every point in `horizontalOrbit I D q` lies in the connected component of `q`. -/
lemma horizontalOrbit_subset_connectedComponent
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (q : M) :
    horizontalOrbit I D q ⊆ connectedComponent q := by
  rintro p ⟨γ, h0, h1, hγ⟩
  have hconn : IsConnected (γ '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image γ hγ.continuousOn
  exact hconn.isPreconnected.subset_connectedComponent
    ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩

/-- **Connected-Component Flow-Orbit Identity**: On a (possibly disconnected) boundaryless
Hausdorff smooth manifold modeled on a finite-dimensional real normed space, the flow orbit of
any bracket-generating family of smooth (`C^∞`) vector fields equals the connected component of
the basepoint. -/
theorem flowOrbit_eq_connectedComponent [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hgen : IsBracketGeneratingFamily I ℱ) (q : M) :
    flowOrbit I ℱ q = connectedComponent q := by
  have hcomplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subset.antisymm ?_ ((isClopen_flowOrbit hℱ hgen q).connectedComponent_subset
    (self_mem_flowOrbit ℱ q))
  exact (flowOrbit_subset_smoothHorizontalOrbit (D := fun _ ↦ ⊤)
    (fun X hX ↦ ⟨hℱ X hX, fun _ ↦ trivial⟩) q).trans
    ((smoothHorizontalOrbit_subset_horizontalOrbit _ q).trans
      (horizontalOrbit_subset_connectedComponent _ q))

/-- **Connected-Component Chow–Rashevsky Theorem (Smooth Horizontal Curves)**: On a (possibly
disconnected) boundaryless Hausdorff smooth manifold modeled on a finite-dimensional real normed
space, if `D` is bracket-generating, then `smoothHorizontalOrbit I D q = connectedComponent q`. -/
theorem smoothHorizontalOrbit_eq_connectedComponent [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) (q : M) :
    smoothHorizontalOrbit I D q = connectedComponent q := by
  have hcomplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subset.antisymm
    ((smoothHorizontalOrbit_subset_horizontalOrbit D q).trans
      (horizontalOrbit_subset_connectedComponent D q)) ?_
  rw [← flowOrbit_eq_connectedComponent (fun X hX ↦ (mem_smoothSections.mp hX).1) hD q]
  exact flowOrbit_subset_smoothHorizontalOrbit Subset.rfl q

/-- **Connected-Component Chow–Rashevsky Theorem**: On a (possibly disconnected) boundaryless
Hausdorff smooth manifold modeled on a finite-dimensional real normed space, if `D` is
bracket-generating, then `horizontalOrbit I D q = connectedComponent q`. -/
theorem horizontalOrbit_eq_connectedComponent [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) (q : M) :
    horizontalOrbit I D q = connectedComponent q := by
  refine Subset.antisymm (horizontalOrbit_subset_connectedComponent D q) ?_
  rw [← smoothHorizontalOrbit_eq_connectedComponent hD q]
  exact smoothHorizontalOrbit_subset_horizontalOrbit D q

/-- **Chow–Rashevsky Theorem (Smooth Horizontal Curves)**: On a connected boundaryless Hausdorff
smooth manifold modeled on a finite-dimensional real normed space, if a tangent distribution `D` is
bracket-generating, then every point `p : M` is reachable from any `q : M` by a globally smooth
(`C^∞`), globally horizontal curve. -/
theorem chow_rashevsky_smoothHorizontalOrbit [FiniteDimensional ℝ E] [T2Space M]
    [ConnectedSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) (q : M) :
    smoothHorizontalOrbit I D q = univ :=
  (smoothHorizontalOrbit_eq_connectedComponent hD q).trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Chow–Rashevsky Theorem**: On a connected boundaryless Hausdorff smooth manifold modeled on a
finite-dimensional real normed space, if a tangent distribution `D` is bracket-generating, then
the horizontal orbit `O_q = horizontalOrbit I D q` of absolutely continuous horizontal curves
equals the entire manifold `M`. -/
theorem chow_rashevsky [FiniteDimensional ℝ E] [T2Space M]
    [ConnectedSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) (q : M) :
    horizontalOrbit I D q = univ :=
  (horizontalOrbit_eq_connectedComponent hD q).trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Spanning-Family Flow-Orbit Identity**: If `ℱ` is a bracket-generating family of smooth
(`C^∞`) vector fields spanning a distribution `D` at every point of a boundaryless Hausdorff
smooth manifold modeled on a finite-dimensional real normed space, then the horizontal orbit
`O_q` coincides with the flow orbit of `ℱ` (and both equal `connectedComponent q`). -/
theorem horizontalOrbit_eq_flowOrbit_of_span [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {ℱ : Set (Π x : M, TangentSpace I x)} (hℱ : ∀ X ∈ ℱ, CMDiff ∞ (T% X))
    (hspan : ∀ x : M, Submodule.span ℝ {v | ∃ X ∈ ℱ, X x = v} = D x)
    (hgen : IsBracketGeneratingFamily I ℱ) (q : M) :
    horizontalOrbit I D q = flowOrbit I ℱ q := by
  have hsub : ℱ ⊆ smoothSections I D := fun X hX ↦
    ⟨hℱ X hX, fun x ↦ by rw [← hspan x]; exact Submodule.subset_span ⟨X, hX, rfl⟩⟩
  rw [flowOrbit_eq_connectedComponent hℱ hgen q,
    horizontalOrbit_eq_connectedComponent (isBracketGenerating_of_subset hsub hgen) q]

end ChowRashevsky

section Witnesses

/-- Constant horizontal vector field `∂_x` on `ℝ × ℝ`. -/
def chowRashevskyPlaneWitnessX : Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x :=
  fun _ ↦ (1, 0)

/-- Linearly varying horizontal vector field `x ∂_y` on `ℝ × ℝ` (Martinet / Heisenberg-type
bracket-generating generator together with `∂_x`). -/
def chowRashevskyPlaneWitnessY : Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x :=
  fun x ↦ (0, x.1)

/-- The pair `{∂_x, x ∂_y}` on `ℝ × ℝ` is bracket-generating. -/
theorem isBracketGeneratingFamily_chowRashevskyPlaneWitness :
    IsBracketGeneratingFamily 𝓘(ℝ, ℝ × ℝ)
      {chowRashevskyPlaneWitnessX, chowRashevskyPlaneWitnessY} := by
  let ℱ : Set (Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    {chowRashevskyPlaneWitnessX, chowRashevskyPlaneWitnessY}
  let Z : Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x := fun _ ↦ (0, 1)
  have hX_mem : InBracketClosure 𝓘(ℝ, ℝ × ℝ) ℱ chowRashevskyPlaneWitnessX :=
    .of_mem (mem_insert _ _)
  have hY_mem : InBracketClosure 𝓘(ℝ, ℝ × ℝ) ℱ chowRashevskyPlaneWitnessY :=
    .of_mem (mem_insert_of_mem _ (mem_singleton _))
  have hbr_eq : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
      chowRashevskyPlaneWitnessX chowRashevskyPlaneWitnessY = Z := by
    funext x
    change VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ × ℝ ↦ (1, 0))
      chowRashevskyPlaneWitnessY x = (0, 1)
    rw [VectorField.mlieBracket_const_left_model_space]
    have hL : chowRashevskyPlaneWitnessY =
        ⇑((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
      funext y
      rfl
    rw [hL, ContinuousLinearMap.fderiv]
    change (0, 1) = (0, 1)
    rfl
  have hZ_mem : InBracketClosure 𝓘(ℝ, ℝ × ℝ) ℱ Z := by
    rw [← hbr_eq]
    exact .bracket hX_mem hY_mem
  rw [isBracketGeneratingFamily_iff_univ]
  intro q
  apply Set.ext
  rintro ⟨x, y⟩
  change (∃ W, InBracketClosure 𝓘(ℝ, ℝ × ℝ) ℱ W ∧ W q = (x, y)) ↔ True
  simp only [iff_true]
  refine ⟨x • chowRashevskyPlaneWitnessX + y • Z,
    (hX_mem.smul x).add (hZ_mem.smul y), ?_⟩
  change ((x * 1 + y * 0, x * 0 + y * 1) : ℝ × ℝ) = (x, y)
  simp

/-- Positive non-vacuity witness: the flow orbit of `{∂_x, x ∂_y}` on `ℝ × ℝ` is all of `ℝ × ℝ`. -/
theorem flowOrbit_chowRashevskyPlaneWitness_eq_univ (q : ℝ × ℝ) :
    flowOrbit 𝓘(ℝ, ℝ × ℝ) {chowRashevskyPlaneWitnessX, chowRashevskyPlaneWitnessY} q = univ := by
  refine flowOrbit_eq_univ (fun W hW ↦ ?_) isBracketGeneratingFamily_chowRashevskyPlaneWitness q
  rcases hW with rfl | rfl
  · exact (contMDiff_vectorSpace_iff_contDiff (V := chowRashevskyPlaneWitnessX)).2 contDiff_const
  · exact (contMDiff_vectorSpace_iff_contDiff (V := chowRashevskyPlaneWitnessY)).2
      (contDiff_const.prodMk contDiff_fst)

/-- Positive Chow–Rashevsky witness: the horizontal orbit of `span {∂_x, x ∂_y}` on `ℝ × ℝ` is
all of `ℝ × ℝ`. -/
theorem horizontalOrbit_chowRashevskyPlaneWitness_eq_univ (q : ℝ × ℝ) :
    horizontalOrbit 𝓘(ℝ, ℝ × ℝ)
      (fun x ↦ Submodule.span ℝ {chowRashevskyPlaneWitnessX x, chowRashevskyPlaneWitnessY x})
      q = univ := by
  let D : Π x : ℝ × ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    fun x ↦ Submodule.span ℝ {chowRashevskyPlaneWitnessX x, chowRashevskyPlaneWitnessY x}
  let ℱ : Set (Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    {chowRashevskyPlaneWitnessX, chowRashevskyPlaneWitnessY}
  have hsub : ℱ ⊆ smoothSections 𝓘(ℝ, ℝ × ℝ) D := by
    intro W hW
    refine ⟨?_, fun x ↦ Submodule.subset_span ?_⟩
    · rcases hW with rfl | rfl
      · exact (contMDiff_vectorSpace_iff_contDiff (V := chowRashevskyPlaneWitnessX)).2
          contDiff_const
      · exact (contMDiff_vectorSpace_iff_contDiff (V := chowRashevskyPlaneWitnessY)).2
          (contDiff_const.prodMk contDiff_fst)
    · rcases hW with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
  exact chow_rashevsky
    (isBracketGenerating_of_subset hsub isBracketGeneratingFamily_chowRashevskyPlaneWitness) q

/-- Negative sharpness witness: for the involutive rank-one horizontal distribution `ℝ · ∂_x` on
`ℝ × ℝ`, no point `p` with `p.2 ≠ q.2` belongs to `horizontalOrbit`. -/
theorem not_mem_horizontalOrbit_lineDist {q p : ℝ × ℝ} (hpq : p.2 ≠ q.2) :
    p ∉ horizontalOrbit 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ ↦ Submodule.span ℝ ({(1, 0)} : Set (TangentSpace 𝓘(ℝ, ℝ × ℝ) x))) q := by
  rintro ⟨γ, hγ0, hγ1, hγ⟩
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 := by
    simpa using hγ.chart_absCont (chartAt (ℝ × ℝ) 0) (chart_mem_atlas (ℝ × ℝ) 0)
      0 1 zero_le_one Subset.rfl (mapsTo_univ _ _)
  let f : ℝ → ℝ := fun t ↦ (γ t).2
  have hf_ac : AbsolutelyContinuousOnInterval f 0 1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hγ_ac
  have hf_deriv : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt f 0 t := by
    filter_upwards [hγ.ae_horizontal] with t ht ht_mem
    rw [uIcc_of_le zero_le_one] at ht_mem
    obtain ⟨hmdiff, htan⟩ := ht ht_mem
    let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (γ t) := (1, 0)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t 1 ∈ Submodule.span ℝ {e₁} at htan
    rw [Submodule.mem_span_singleton] at htan
    obtain ⟨c, hc⟩ := htan
    have hdiff : DifferentiableAt ℝ γ t := by
      rwa [← mdifferentiableAt_iff_differentiableAt]
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t 1 = fderiv ℝ γ t 1 :=
      DFunLike.congr_fun hdiff.hasFDerivAt.hasMFDerivAt.mfderiv 1
    have hce : (c • e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (γ t)) = ((c, 0) : ℝ × ℝ) := by
      change (c * 1, c * 0) = (c, 0)
      simp
    have hderiv_eq : fderiv ℝ γ t 1 = (c, 0) := hmf.symm.trans (hc.symm.trans hce)
    have hhas : HasDerivAt γ (c, 0) t := by
      rw [← hderiv_eq]
      exact hdiff.hasDerivAt
    exact (hasDerivAt_iff_hasFDerivAt.mpr
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp t hhas.hasFDerivAt)).congr_deriv (by simp)
  obtain ⟨C, hC⟩ := hf_ac.const_of_ae_hasDerivAt_zero hf_deriv
  have h0 : f 0 = C := hC 0 (by simp)
  have h1 : f 1 = C := hC 1 (by simp)
  apply hpq
  calc p.2 = f 1 := by simp [f, hγ1]
    _ = C := h1
    _ = f 0 := h0.symm
    _ = q.2 := by simp [f, hγ0]

end Witnesses

end Manifold
