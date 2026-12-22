module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumGromovHausdorff

/-!
# Metric Equivalence and Rieffel's Quantum Metric Space Equivalence

This module develops topological and bi-Lipschitz metric equivalence of pseudometric structures
(`PaperLib.Metric.TopologicalEquivalent`, `PaperLib.Metric.MetricEquivalent`) and connects them
with the canonical Monge–Kantorovich metric
(`CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`,
`CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace`) and Lip-norm predicate
(`CStarAlgebra.ExtendedLipSeminorm.IsLipNorm`, `isLipNorm_of_finiteDimensional`) from
`PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm` and
`PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumGromovHausdorff`, preserving the
compatibility aliases `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`,
`mongeKantorovichDist`, `stateSpaceMetricSpace`, and `isLSeminorm_of_finiteDimensional`. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Metric.TopologicalEquivalent`, `PaperLib.Metric.MetricEquivalent`: topological and
  bi-Lipschitz metric equivalence on pseudometric spaces.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace`: compatibility aliases for the
  real-valued Monge–Kantorovich distance and `MetricSpace` realization on `TauCeti.stateSpace A`.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm.metricSpace`: Rieffel's $L$-seminorm
  predicate on unital $C^*$-algebras (equivalent to `IsLipNorm`) and its induced `MetricSpace` on
  `TauCeti.stateSpace A`.

## Main results

* `PaperLib.Metric.MetricEquivalent.topologicalEquivalent`,
  `PaperLib.Metric.metricEquivalent_iff_div`: bi-Lipschitz equivalence implies topological
  equivalence and admits a ratio characterization on metric spaces.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_iff_isLipNorm`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_of_finiteDimensional`: equivalence with
  `IsLipNorm` and Rieffel's finite-dimensional compact quantum metric criterion.

## References

* M. A. Rieffel, *Metrics on states from actions of compact groups*, Doc. Math. 3 (1998),
  215–230, doi:10.4171/dm/41.
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, doi:10.4171/dm/68.
* Y. A. Abramovich and C. D. Aliprantis, *An Invitation to Operator Theory*, Graduate Studies in
  Mathematics 50, Amer. Math. Soc., 2002, doi:10.1090/gsm/050.
* Konrad Aguilar, Karina Behera, Tron Omland, Nicole Wu, *On the Bures metric, C*-norm, and the
  quantum metric*, arXiv:2406.07219 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Topology ComplexOrder
open CStarAlgebra Filter WeakDual

namespace PaperLib

namespace Metric

section Equivalence

variable {X : Type*}

/-- Two pseudometric structures on `X` are **topologically equivalent** if they induce the same
topology on `X`. -/
@[expose]
def TopologicalEquivalent (m₁ m₂ : PseudoMetricSpace X) : Prop :=
  m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace

/-- Definitional unfolding of `PaperLib.Metric.TopologicalEquivalent`. -/
lemma topologicalEquivalent_def (m₁ m₂ : PseudoMetricSpace X) :
    TopologicalEquivalent m₁ m₂ =
      (m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace) :=
  rfl

/-- Characterization of `PaperLib.Metric.TopologicalEquivalent`. -/
@[simp, grind =]
lemma topologicalEquivalent_iff {m₁ m₂ : PseudoMetricSpace X} :
    TopologicalEquivalent m₁ m₂ ↔
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
  Iff.rfl

/-- Reflexivity of topological equivalence on pseudometric spaces. -/
@[refl]
lemma TopologicalEquivalent.refl (m : PseudoMetricSpace X) : TopologicalEquivalent m m :=
  rfl

/-- Symmetry of topological equivalence on pseudometric spaces. -/
lemma TopologicalEquivalent.symm {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) : TopologicalEquivalent m₂ m₁ :=
  Eq.symm h

/-- Transitivity of topological equivalence on pseudometric spaces. -/
lemma TopologicalEquivalent.trans {m₁ m₂ m₃ : PseudoMetricSpace X}
    (h₁₂ : TopologicalEquivalent m₁ m₂) (h₂₃ : TopologicalEquivalent m₂ m₃) :
    TopologicalEquivalent m₁ m₃ :=
  Eq.trans h₁₂ h₂₃

/-- Topological equivalence gives continuity of `id : (X, m₁) → (X, m₂)`. -/
theorem TopologicalEquivalent.continuous_id {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) :
    @Continuous X X
      m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace id := by
  rw [h]
  exact @_root_.continuous_id X m₂.toUniformSpace.toTopologicalSpace

/-- Topological equivalence gives continuity of `id : (X, m₂) → (X, m₁)`. -/
theorem TopologicalEquivalent.continuous_id_symm {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) :
    @Continuous X X
      m₂.toUniformSpace.toTopologicalSpace m₁.toUniformSpace.toTopologicalSpace id :=
  h.symm.continuous_id

/-- Topological equivalence holds if and only if the identity map is continuous in both
directions. -/
theorem topologicalEquivalent_iff_continuous_id {m₁ m₂ : PseudoMetricSpace X} :
    TopologicalEquivalent m₁ m₂ ↔
      @Continuous X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace id ∧
      @Continuous X X m₂.toUniformSpace.toTopologicalSpace
        m₁.toUniformSpace.toTopologicalSpace id := by
  constructor
  · intro h
    exact ⟨h.continuous_id, h.continuous_id_symm⟩
  · rintro ⟨h₁₂, h₂₁⟩
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · exact @IsOpen.preimage X X m₂.toUniformSpace.toTopologicalSpace
        m₁.toUniformSpace.toTopologicalSpace id h₂₁ s hs
    · exact @IsOpen.preimage X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace id h₁₂ s hs

/-- Two pseudometric structures `m₁, m₂` on `X` are **metric equivalent** if there exist
`α, β > 0` such that `α * d₁ x y ≤ d₂ x y ≤ β * d₁ x y` for all `x, y : X`. -/
@[expose]
def MetricEquivalent (m₁ m₂ : PseudoMetricSpace X) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
    α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
      @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y

/-- Definitional unfolding of `PaperLib.Metric.MetricEquivalent`. -/
lemma metricEquivalent_def (m₁ m₂ : PseudoMetricSpace X) :
    MetricEquivalent m₁ m₂ =
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
        α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
          @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y) :=
  rfl

/-- Defining equivalence for `PaperLib.Metric.MetricEquivalent`. -/
@[grind =]
lemma metricEquivalent_iff {m₁ m₂ : PseudoMetricSpace X} :
    MetricEquivalent m₁ m₂ ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
        α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
          @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y :=
  Iff.rfl

/-- Reflexivity of metric equivalence on pseudometric spaces. -/
@[refl]
theorem MetricEquivalent.refl (m : PseudoMetricSpace X) : MetricEquivalent m m :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ ↦ by rw [one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Symmetry of metric equivalence on pseudometric spaces. -/
theorem MetricEquivalent.symm {m₁ m₂ : PseudoMetricSpace X} (h : MetricEquivalent m₁ m₂) :
    MetricEquivalent m₂ m₁ := by
  obtain ⟨α, β, hα, hβ, hbd⟩ := h
  refine ⟨β⁻¹, α⁻¹, inv_pos.mpr hβ, inv_pos.mpr hα, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hβ]
    exact (hbd x y).2
  · rw [le_inv_mul_iff₀ hα]
    exact (hbd x y).1

/-- Transitivity of metric equivalence on pseudometric spaces. -/
theorem MetricEquivalent.trans {m₁ m₂ m₃ : PseudoMetricSpace X}
    (h₁₂ : MetricEquivalent m₁ m₂) (h₂₃ : MetricEquivalent m₂ m₃) :
    MetricEquivalent m₁ m₃ := by
  obtain ⟨α₁, β₁, hα₁, hβ₁, h12⟩ := h₁₂
  obtain ⟨α₂, β₂, hα₂, hβ₂, h23⟩ := h₂₃
  refine ⟨α₂ * α₁, β₂ * β₁, mul_pos hα₂ hα₁, mul_pos hβ₂ hβ₁, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc α₂ * α₁ * @dist X m₁.toDist x y
      _ = α₂ * (α₁ * @dist X m₁.toDist x y) := mul_assoc _ _ _
      _ ≤ α₂ * @dist X m₂.toDist x y := by gcongr; exact (h12 x y).1
      _ ≤ @dist X m₃.toDist x y := (h23 x y).1
  · calc @dist X m₃.toDist x y
      _ ≤ β₂ * @dist X m₂.toDist x y := (h23 x y).2
      _ ≤ β₂ * (β₁ * @dist X m₁.toDist x y) := by gcongr; exact (h12 x y).2
      _ = β₂ * β₁ * @dist X m₁.toDist x y := (mul_assoc _ _ _).symm

/-- Metric equivalence implies topological equivalence. -/
theorem MetricEquivalent.topologicalEquivalent {m₁ m₂ : PseudoMetricSpace X}
    (h : MetricEquivalent m₁ m₂) : TopologicalEquivalent m₁ m₂ := by
  obtain ⟨α, β, hα, hβ, hbd⟩ := h
  refine topologicalEquivalent_iff_continuous_id.mpr ⟨?_, ?_⟩
  · refine @_root_.Metric.continuous_iff X X m₁ m₂ id |>.mpr
      fun x ε hε ↦ ⟨ε / β, div_pos hε hβ, ?_⟩
    intro y hy
    calc @dist X m₂.toDist y x ≤ β * @dist X m₁.toDist y x := (hbd y x).2
      _ < β * (ε / β) := by gcongr
      _ = ε := mul_div_cancel₀ ε hβ.ne'
  · refine @_root_.Metric.continuous_iff X X m₂ m₁ id |>.mpr
      fun x ε hε ↦ ⟨α * ε, mul_pos hα hε, ?_⟩
    intro y hy
    have hlt : α * @dist X m₁.toDist y x < α * ε := (hbd y x).1.trans_lt hy
    exact (mul_lt_mul_iff_right₀ hα).mp hlt

/-- Ratio characterization of metric equivalence for genuine metrics on `X`:
`α ≤ d₂ x y / d₁ x y ≤ β` for all `x ≠ y`. -/
theorem metricEquivalent_iff_div (m₁ m₂ : MetricSpace X) :
    MetricEquivalent m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X, x ≠ y →
        α ≤ @dist X m₂.toDist x y / @dist X m₁.toDist x y ∧
          @dist X m₂.toDist x y / @dist X m₁.toDist x y ≤ β := by
  constructor
  · rintro ⟨α, β, hα, hβ, hbd⟩
    refine ⟨α, β, hα, hβ, fun x y hxy ↦ ?_⟩
    have hd : 0 < @dist X m₁.toDist x y := @dist_pos X m₁ x y |>.mpr hxy
    exact ⟨(le_div_iff₀ hd).mpr (hbd x y).1, (div_le_iff₀ hd).mpr (hbd x y).2⟩
  · rintro ⟨α, β, hα, hβ, hdiv⟩
    refine ⟨α, β, hα, hβ, fun x y ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simp only [@dist_self X m₁.toPseudoMetricSpace, @dist_self X m₂.toPseudoMetricSpace,
        mul_zero, le_rfl, and_self]
    · have hd : 0 < @dist X m₁.toDist x y := @dist_pos X m₁ x y |>.mpr hxy
      exact ⟨(le_div_iff₀ hd).mp (hdiv x y hxy).1, (div_le_iff₀ hd).mp (hdiv x y hxy).2⟩

end Equivalence

end Metric

namespace CStarAlgebra

namespace ExtendedLipSeminorm

section MongeKantorovichReal

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- The real-valued Monge--Kantorovich distance `(L.mongeKantorovichEDist φ.1 ψ.1).toReal` on
`TauCeti.stateSpace A` (compatibility alias for
`CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`). -/
@[expose]
noncomputable def mongeKantorovichDist (L : ExtendedLipSeminorm A)
    (φ ψ : TauCeti.stateSpace A) : ℝ :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist L φ ψ

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`. -/
lemma mongeKantorovichDist_def (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ ψ = (L.mongeKantorovichEDist φ.val ψ.val).toReal :=
  rfl

/-- Reflexivity of the real-valued Monge--Kantorovich distance on states. -/
@[simp]
lemma mongeKantorovichDist_self (L : ExtendedLipSeminorm A) (φ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ φ = 0 :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_self L φ

/-- Symmetry of the real-valued Monge--Kantorovich distance on states. -/
lemma mongeKantorovichDist_comm (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ ψ = mongeKantorovichDist L ψ φ :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_comm L φ ψ

/-- Nonnegativity of the real-valued Monge--Kantorovich distance on states. -/
theorem mongeKantorovichDist_nonneg (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    0 ≤ mongeKantorovichDist L φ ψ :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_nonneg L φ ψ

/-- Real-valued supremum formula for `mongeKantorovichDist L φ ψ` when `L.mongeKantorovichEDist`
is finite at `(φ, ψ)`. -/
theorem mongeKantorovichDist_eq_sSup (L : ExtendedLipSeminorm A) {φ ψ : TauCeti.stateSpace A}
    (hlt : L.mongeKantorovichEDist φ.val ψ.val < ⊤) :
    BddAbove {r : ℝ | ∃ a : A, L a ≤ 1 ∧
        r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖} ∧
      mongeKantorovichDist L φ ψ =
        sSup {r : ℝ | ∃ a : A, L a ≤ 1 ∧
          r = ‖(φ.val : WeakDual ℂ A) a - (ψ.val : WeakDual ℂ A) a‖} :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_eq_sSup L hlt

/-- Whenever the Monge--Kantorovich topology on `TauCeti.stateSpace A` equals the weak-$*$
topology, `L.mongeKantorovichEDist` is automatically finite on all pairs of states (since
`TauCeti.stateSpace A` is convex, hence connected). -/
theorem mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology [StarOrderedRing A]
    (L : ExtendedLipSeminorm A)
    (htop :
      L.stateSpaceMetricTopology = (inferInstance : TopologicalSpace (TauCeti.stateSpace A)))
    (φ ψ : TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ.val ψ.val < ⊤ :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology
    L htop φ ψ

/-- The genuine `MetricSpace` on `TauCeti.stateSpace A` induced by `mongeKantorovichDist L` when
`L.IsCompactQuantumMetric` holds and `L.lipschitzSubmodule` is norm-dense in `A` (compatibility
alias for `CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace`). -/
@[expose, instance_reducible]
noncomputable def stateSpaceMetricSpace (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    MetricSpace (TauCeti.stateSpace A) :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace L hcqms hdense

/-- Distance formula for `stateSpaceMetricSpace`. -/
lemma stateSpaceMetricSpace_dist (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A))
    (φ ψ : TauCeti.stateSpace A) :
    @dist _ (stateSpaceMetricSpace L hcqms hdense).toDist φ ψ = mongeKantorovichDist L φ ψ :=
  rfl

/-- The `MetricSpace` `stateSpaceMetricSpace L` induces the weak-$*$ subspace topology on
`TauCeti.stateSpace A`. -/
theorem stateSpaceMetricSpace_topologicalSpace_eq (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    (stateSpaceMetricSpace L hcqms hdense).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace_topologicalSpace_eq L hcqms hdense

end MongeKantorovichReal

section LSeminorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- An extended Lip-seminorm `L : ExtendedLipSeminorm A` on a unital $C^*$-algebra `A` is an
**$L$-seminorm** (making `(A, L)` a compact quantum metric space in Rieffel's sense) if:
1. `dom(L) = {a ∈ A | L a < ⊤}` is dense in `A`,
2. `L a = 0` if and only if `a ∈ ℂ • 1`, and
3. `(A, L)` is a compact quantum metric space (`L.IsCompactQuantumMetric`, i.e., `mk_L` is finite on
   states and metrizes the weak-$*$ topology on `TauCeti.stateSpace A`). -/
@[expose]
def IsLSeminorm (L : ExtendedLipSeminorm A) : Prop :=
  Dense (L.lipschitzSubmodule : Set A) ∧
    (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
    L.IsCompactQuantumMetric

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`. -/
lemma isLSeminorm_def (L : ExtendedLipSeminorm A) :
    IsLSeminorm L =
      (Dense (L.lipschitzSubmodule : Set A) ∧
        (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
        L.IsCompactQuantumMetric) :=
  rfl

/-- Characterization of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`. -/
@[grind =]
lemma isLSeminorm_iff {L : ExtendedLipSeminorm A} :
    IsLSeminorm L ↔
      Dense (L.lipschitzSubmodule : Set A) ∧
        (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
        L.IsCompactQuantumMetric :=
  Iff.rfl

/-- An $L$-seminorm has norm-dense Lipschitz domain. -/
lemma IsLSeminorm.dense_lipschitzSubmodule {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    Dense (L.lipschitzSubmodule : Set A) :=
  hL.1

/-- An $L$-seminorm vanishes exactly on scalar multiples of the unit. -/
lemma IsLSeminorm.eq_zero_iff {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) (a : A) :
    L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A) :=
  hL.2.1 a

/-- An $L$-seminorm induces a compact quantum metric space structure. -/
lemma IsLSeminorm.isCompactQuantumMetric {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    L.IsCompactQuantumMetric :=
  hL.2.2

/-- Every $L$-seminorm is a canonical `CStarAlgebra.ExtendedLipSeminorm.IsLipNorm`. -/
lemma IsLSeminorm.isLipNorm {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) : L.IsLipNorm :=
  _root_.CStarAlgebra.ExtendedLipSeminorm.isLipNorm_iff.mpr
    ⟨(hL.eq_zero_iff 1).mpr ⟨1, (one_smul ℂ 1).symm⟩,
      hL.dense_lipschitzSubmodule, hL.isCompactQuantumMetric⟩

/-- Equivalence between `IsLSeminorm` and the canonical predicate
`CStarAlgebra.ExtendedLipSeminorm.IsLipNorm`. -/
theorem isLSeminorm_iff_isLipNorm [StarOrderedRing A] {L : ExtendedLipSeminorm A} :
    IsLSeminorm L ↔ L.IsLipNorm :=
  ⟨fun hL ↦ hL.isLipNorm,
    fun hL ↦ ⟨hL.dense_lipschitzSubmodule, hL.map_eq_zero_iff, hL.isCompactQuantumMetric⟩⟩

/-- The genuine `MetricSpace` on `TauCeti.stateSpace A` associated to an $L$-seminorm `L`,
factored onto `CStarAlgebra.ExtendedLipSeminorm.IsLipNorm.stateSpaceMetricSpace`. -/
@[expose, instance_reducible]
noncomputable def IsLSeminorm.metricSpace {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    MetricSpace (TauCeti.stateSpace A) :=
  hL.isLipNorm.stateSpaceMetricSpace

end LSeminorm

section FiniteDimensional

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- **Rieffel's finite-dimensional criterion** (Rieffel 1998, Proposition 1.6): on a
finite-dimensional unital $C^*$-algebra `A`, any `L : ExtendedLipSeminorm A` with dense domain and
scalar kernel `L a = 0 ↔ a ∈ ℂ • 1` satisfies `IsLSeminorm L`. -/
theorem isLSeminorm_of_finiteDimensional (L : ExtendedLipSeminorm A)
    (hdense : Dense (L.lipschitzSubmodule : Set A))
    (hker : ∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) :
    IsLSeminorm L := by
  have h1 : L.VanishesOnScalars :=
    _root_.CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff.mpr
      ((hker 1).mpr ⟨1, (one_smul ℂ 1).symm⟩)
  exact ⟨hdense, hker,
    (L.isLipNorm_of_finiteDimensional h1 hdense fun a ha ↦ (hker a).mp ha).isCompactQuantumMetric⟩

end FiniteDimensional

end ExtendedLipSeminorm

section Witnesses

/-- `twoPointLipSeminorm` from `PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm`
is an $L$-seminorm on `ℂ × ℂ`. -/
example : ExtendedLipSeminorm.IsLSeminorm twoPointLipSeminorm := by
  refine ⟨dense_lipschitzSubmodule_twoPointLipSeminorm, ?_,
    isCompactQuantumMetric_twoPointLipSeminorm⟩
  intro p
  simp only [twoPointLipSeminorm_apply, ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨p.1, Prod.ext (by simp) (by simp [h])⟩
  · rintro ⟨c, rfl⟩
    simp

/-- Negative witness: the zero extended Lip-seminorm on `ℂ × ℂ` is not an $L$-seminorm. -/
example : ¬ ExtendedLipSeminorm.IsLSeminorm (0 : ExtendedLipSeminorm (ℂ × ℂ)) := by
  intro h
  obtain ⟨c, hc⟩ := (h.eq_zero_iff ((1 : ℂ), (0 : ℂ))).mp rfl
  have h1 : (1 : ℂ) = c := by simpa using congrArg Prod.fst hc
  have h2 : (0 : ℂ) = c := by simpa using congrArg Prod.snd hc
  exact one_ne_zero (h1.trans h2.symm)

end Witnesses

end CStarAlgebra

end PaperLib
