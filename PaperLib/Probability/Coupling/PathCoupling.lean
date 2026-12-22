module

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Bubley--Dyer Path Coupling, Ollivier Coarse Ricci Curvature, and Wasserstein Mixing

This module develops edgewise Wasserstein path coupling, Ollivier coarse Ricci curvature, and
minimum-separation total-variation mixing bounds for Markov transition kernels on metric, extended
pseudometric, and connected simple-graph state spaces, building directly on `TauCeti`'s
$p$-Wasserstein distance (`TauCeti.wassersteinEDist`), finite-moment mixture estimates
(`TauCeti.wassersteinEDist_comp_le_mul`, `TauCeti.HasFiniteMoment.comp_kernel`), total variation
calculus (`MeasureTheory.etvDist`, `MeasureTheory.tvDist`), kernel powers (`IsMarkovKernel.pow`),
and `PaperLib`'s shortest-walk graph metric carrier (`SimpleGraph.WithGraphDist`).

## Main declarations

* `ProbabilityTheory.IsWassersteinContractive`, `ProbabilityTheory.ollivierCurvature`,
  `ProbabilityTheory.IsGeodesicChain`: $(p, c)$-Wasserstein contractive kernels, Ollivier coarse
  Ricci curvature (guarded by positive distance and finite first moments), and geodesic $R$-chains.
* `ProbabilityTheory.wassersteinEDist_apply_chain_le`,
  `ProbabilityTheory.isWassersteinContractive_of_iInf_chain_le`,
  `ProbabilityTheory.isWassersteinContractive_of_exists_isGeodesicChain`,
  `ProbabilityTheory.isWassersteinContractive_of_exists_isGeodesicChain_metric`: Bubley--Dyer path
  coupling from local $R$-edges to global $(p, c)$-Wasserstein contraction.
* `ProbabilityTheory.IsWassersteinContractive.hasFiniteMoment_comp`,
  `ProbabilityTheory.IsWassersteinContractive.wassersteinEDist_comp_le`,
  `ProbabilityTheory.IsWassersteinContractive.comp`,
  `ProbabilityTheory.IsWassersteinContractive.pow`,
  `ProbabilityTheory.IsWassersteinContractive.wassersteinEDist_pow_comp_le`,
  `ProbabilityTheory.isWassersteinContractive_one_iff_ollivierCurvature`: finite-moment
  preservation, semigroup contraction, and Ollivier curvature equivalence.
* `ProbabilityTheory.exists_isGeodesicChain_withGraphDist`,
  `ProbabilityTheory.isWassersteinContractive_withGraphDist_of_adj`,
  `ProbabilityTheory.isWassersteinContractive_one_withGraphDist_of_adj`,
  `ProbabilityTheory.ollivierCurvature_withGraphDist_ge_of_adj`: shortest-walk geodesic chains and
  path coupling on `SimpleGraph.WithGraphDist`.
* `ProbabilityTheory.mul_etvDist_le_two_mul_wassersteinEDist_one`,
  `ProbabilityTheory.tvDist_le_two_div_mul_wassersteinEDist_one`,
  `ProbabilityTheory.tvDist_pow_comp_le_of_isWassersteinContractive`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_of_isWassersteinContractive`,
  `ProbabilityTheory.pathGraph3DriftKernel`: minimum-separation $W_1$-to-TV bridge, exponential
  total-variation mixing, and $P_3$ (`SimpleGraph.pathGraph 3`) drift vs. identity witnesses.

## References

* Justin Salez, *Spectral gap and curvature of monotone Markov chains*, arXiv:2305.04688 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section WassersteinContractiveDefs

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- A kernel $\kappa$ on $(X, \mathcal{X})$ is $(p, c)$-Wasserstein contractive if
$W_p(\kappa(x, \cdot), \kappa(y, \cdot)) \le c\,d(x, y)$ for all $x, y \in X$. -/
def IsWassersteinContractive (p : ℝ≥0∞) (c : ℝ≥0) (κ : Kernel X X) : Prop :=
  ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y

/-- Equational unfolding of `ProbabilityTheory.IsWassersteinContractive`. -/
theorem isWassersteinContractive_def (p : ℝ≥0∞) (c : ℝ≥0) (κ : Kernel X X) :
    IsWassersteinContractive p c κ =
      ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y := (rfl)

/-- Defining characterization of `ProbabilityTheory.IsWassersteinContractive`. -/
@[simp, grind =] theorem isWassersteinContractive_iff {p : ℝ≥0∞} {c : ℝ≥0} {κ : Kernel X X} :
    IsWassersteinContractive p c κ ↔
      ∀ x y : X, wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y := Iff.rfl

/-- Pointwise bound extracted from `ProbabilityTheory.IsWassersteinContractive`. -/
theorem IsWassersteinContractive.apply {p : ℝ≥0∞} {c : ℝ≥0} {κ : Kernel X X}
    (h : IsWassersteinContractive p c κ) (x y : X) :
    wassersteinEDist p (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y := h x y

/-- Monotonicity of $(p, c)$-Wasserstein contractivity in the contraction constant $c$. -/
theorem IsWassersteinContractive.mono_const {p : ℝ≥0∞} {c₁ c₂ : ℝ≥0} {κ : Kernel X X}
    (h : IsWassersteinContractive p c₁ κ) (hc : c₁ ≤ c₂) : IsWassersteinContractive p c₂ κ :=
  fun x y ↦ (h x y).trans (by gcongr)

/-- When singletons are measurable and $p \neq 0$, the identity kernel `Kernel.id` is
$(p, 1)$-Wasserstein contractive without any measurability assumption on `edist`. -/
theorem isWassersteinContractive_id [MeasurableSingletonClass X] {p : ℝ≥0∞} (hp : p ≠ 0) :
    IsWassersteinContractive p 1 (Kernel.id : Kernel X X) := fun _ _ ↦ by
  simp [Kernel.id_apply, wassersteinEDist_dirac_dirac hp]

/-- When `edist` is jointly measurable, `Kernel.id` is $(p, 1)$-Wasserstein contractive for every
exponent $p \in [0, \infty]$, even without measurable singletons. -/
theorem isWassersteinContractive_id_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) :
    IsWassersteinContractive p 1 (Kernel.id : Kernel X X) := by
  intro x y
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Kernel.id_apply, Kernel.id_apply,
      wassersteinEDist_exponent_zero hd ⟨_, isCoupling_dirac_dirac x y⟩]
    exact zero_le
  · rw [Kernel.id_apply, Kernel.id_apply, ENNReal.coe_one, one_mul, wassersteinEDist_dirac_left hd]
    have hae : (fun z : X ↦ edist x z) =ᵐ[Measure.dirac y] fun _ ↦ edist x y :=
      ae_eq_dirac' (hd.comp (measurable_const.prodMk measurable_id))
    rw [eLpNorm_congr_ae hae, eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero (Measure.dirac y))]
    simp

end WassersteinContractiveDefs

section ConstContractive

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- For a jointly measurable extended pseudometric, every constant kernel `Kernel.const X μ` is
$(p, 0)$-Wasserstein contractive. -/
theorem isWassersteinContractive_const (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ : Measure X) : IsWassersteinContractive p 0 (Kernel.const X μ) := fun _ _ ↦ by
  simp [wassersteinEDist_self_of_measurable_edist hd p μ]

/-- On a space with measurable diagonal (`MeasurableEq X`), every constant kernel
`Kernel.const X μ` is $(p, 0)$-Wasserstein contractive. -/
theorem isWassersteinContractive_const_of_measurableEq [MeasurableEq X] (p : ℝ≥0∞)
    (μ : Measure X) : IsWassersteinContractive p 0 (Kernel.const X μ) := fun _ _ ↦ by simp

end ConstContractive

section OllivierCurvature

variable {X : Type*} [MeasurableSpace X]

/-- Ollivier coarse Ricci curvature $\kappa_{\mathrm{Oll}}(x, y) = 1 -
W_1(\kappa(x, \cdot), \kappa(y, \cdot)) / d(x, y)$ of $\kappa$ along $(x, y)$. -/
def ollivierCurvature [PseudoMetricSpace X] (κ : Kernel X X) (x y : X) : ℝ :=
  1 - (wassersteinEDist 1 (κ x) (κ y)).toReal / dist x y

/-- Equational unfolding of `ProbabilityTheory.ollivierCurvature`. -/
theorem ollivierCurvature_def [PseudoMetricSpace X] (κ : Kernel X X) (x y : X) :
    ollivierCurvature κ x y = 1 - (wassersteinEDist 1 (κ x) (κ y)).toReal / dist x y := (rfl)

/-- Symmetry of Ollivier coarse Ricci curvature when `edist` is jointly measurable. -/
theorem ollivierCurvature_comm [PseudoMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (κ : Kernel X X) (x y : X) :
    ollivierCurvature κ x y = ollivierCurvature κ y x := by
  simp only [ollivierCurvature_def, wassersteinEDist_comm hd, dist_comm]

/-- Pointwise equivalence between $1 - c \le \kappa_{\mathrm{Oll}}(x, y)$ and
$W_1(\kappa(x, \cdot), \kappa(y, \cdot)) \le c\,d(x, y)$ when $0 < d(x, y)$ and rows have finite
first moment. -/
theorem le_ollivierCurvature_iff [PseudoMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {κ : Kernel X X} [IsMarkovKernel κ]
    {c : ℝ≥0} {x y : X} (hxy : 0 < dist x y)
    (hκx : HasFiniteMoment 1 (κ x)) (hκy : HasFiniteMoment 1 (κ y)) :
    1 - (c : ℝ) ≤ ollivierCurvature κ x y ↔
      wassersteinEDist 1 (κ x) (κ y) ≤ (c : ℝ≥0∞) * edist x y := by
  have hfin : wassersteinEDist 1 (κ x) (κ y) ≠ ∞ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hκx).mp hκy
  rw [ollivierCurvature_def, sub_le_sub_iff_left, div_le_iff₀ hxy,
    ← ENNReal.le_ofReal_iff_toReal_le hfin (mul_nonneg (NNReal.coe_nonneg c) hxy.le),
    ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal, edist_dist]

/-- Along any pair $(x, y)$ with $0 < d(x, y)$ in a pseudometric space with measurable singletons,
the identity kernel `Kernel.id` has zero Ollivier coarse Ricci curvature. -/
theorem ollivierCurvature_id [PseudoMetricSpace X] [MeasurableSingletonClass X]
    {x y : X} (hxy : 0 < dist x y) :
    ollivierCurvature (Kernel.id : Kernel X X) x y = 0 := by
  rw [ollivierCurvature_def, Kernel.id_apply, Kernel.id_apply,
    wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    div_self hxy.ne', sub_self]

/-- Along any distinct pair $x \neq y$ in a metric space with measurable singletons, the identity
kernel `Kernel.id` has zero Ollivier coarse Ricci curvature. -/
theorem ollivierCurvature_id_of_ne [MetricSpace X] [MeasurableSingletonClass X] {x y : X}
    (hne : x ≠ y) : ollivierCurvature (Kernel.id : Kernel X X) x y = 0 :=
  ollivierCurvature_id (dist_pos.mpr hne)

end OllivierCurvature

section GeodesicChains

variable {X : Type*}

/-- A finite sequence $z : \mathrm{Fin}(m + 1) \to X$ is a geodesic $R$-chain from $x$ to $y$ if
$z_0 = x$, $z_m = y$, $R(z_i, z_{i+1})$ holds for all $0 \le i < m$, and
$\sum_{i=0}^{m-1} d(z_i, z_{i+1}) \le d(x, y)$. -/
def IsGeodesicChain [EDist X] (R : X → X → Prop) (x y : X) (m : ℕ) (z : Fin (m + 1) → X) : Prop :=
  z 0 = x ∧ z (Fin.last m) = y ∧ (∀ i : Fin m, R (z i.castSucc) (z i.succ)) ∧
    ∑ i : Fin m, edist (z i.castSucc) (z i.succ) ≤ edist x y

/-- Equational unfolding of `ProbabilityTheory.IsGeodesicChain`. -/
theorem isGeodesicChain_def [EDist X] (R : X → X → Prop) (x y : X) (m : ℕ)
    (z : Fin (m + 1) → X) :
    IsGeodesicChain R x y m z =
      (z 0 = x ∧ z (Fin.last m) = y ∧ (∀ i : Fin m, R (z i.castSucc) (z i.succ)) ∧
        ∑ i : Fin m, edist (z i.castSucc) (z i.succ) ≤ edist x y) := (rfl)

/-- Defining characterization of `ProbabilityTheory.IsGeodesicChain`. -/
@[simp, grind =] theorem isGeodesicChain_iff [EDist X] {R : X → X → Prop} {x y : X} {m : ℕ}
    {z : Fin (m + 1) → X} :
    IsGeodesicChain R x y m z ↔
      z 0 = x ∧ z (Fin.last m) = y ∧ (∀ i : Fin m, R (z i.castSucc) (z i.succ)) ∧
        ∑ i : Fin m, edist (z i.castSucc) (z i.succ) ≤ edist x y := Iff.rfl

section
variable [EDist X] {R : X → X → Prop} {x y : X} {m : ℕ} {z : Fin (m + 1) → X}

/-- Start-point identity `z 0 = x` of a geodesic `R`-chain. -/
theorem IsGeodesicChain.zero_eq (h : IsGeodesicChain R x y m z) : z 0 = x := h.1

/-- End-point identity `z (Fin.last m) = y` of a geodesic `R`-chain. -/
theorem IsGeodesicChain.last_eq (h : IsGeodesicChain R x y m z) : z (Fin.last m) = y := h.2.1

/-- Adjacent-step relation `R (z i.castSucc) (z i.succ)` along a geodesic `R`-chain. -/
theorem IsGeodesicChain.rel_step (h : IsGeodesicChain R x y m z) (i : Fin m) :
    R (z i.castSucc) (z i.succ) := h.2.2.1 i

/-- Total step-length bound `∑ i, edist (z i.castSucc) (z i.succ) ≤ edist x y` of a geodesic
`R`-chain. -/
theorem IsGeodesicChain.sum_edist_le (h : IsGeodesicChain R x y m z) :
    ∑ i : Fin m, edist (z i.castSucc) (z i.succ) ≤ edist x y := h.2.2.2
end

/-- Every point $x \in X$ admits the $0$-step reflexive geodesic $R$-chain `fun _ ↦ x`. -/
theorem isGeodesicChain_zero [EDist X] (R : X → X → Prop) (x : X) :
    IsGeodesicChain R x x 0 (fun _ ↦ x) := ⟨rfl, rfl, fun i ↦ Fin.elim0 i, by simp⟩

/-- Any adjacent pair $R(x, y)$ forms a $1$-step geodesic $R$-chain `![x, y]`. -/
theorem isGeodesicChain_one [EDist X] {R : X → X → Prop} {x y : X} (hR : R x y) :
    IsGeodesicChain R x y 1 ![x, y] := ⟨rfl, rfl, fun i ↦ Fin.eq_zero i ▸ hR, by simp⟩

private lemma edist_le_sum_chain [PseudoEMetricSpace X] :
    ∀ (m : ℕ) (z : Fin (m + 1) → X),
      edist (z 0) (z (Fin.last m)) ≤ ∑ i : Fin m, edist (z i.castSucc) (z i.succ)
  | 0, _ => by simp
  | m + 1, z => by
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last]
    refine (edist_triangle (z 0) (z (Fin.last m).castSucc) (z (Fin.last m).succ)).trans ?_
    gcongr
    exact edist_le_sum_chain m (fun j ↦ z j.castSucc)

/-- On an extended pseudometric space, the step lengths along any geodesic $R$-chain sum to
$d(x, y)$ with equality. -/
theorem IsGeodesicChain.sum_edist_eq [PseudoEMetricSpace X] {R : X → X → Prop} {x y : X}
    {m : ℕ} {z : Fin (m + 1) → X} (h : IsGeodesicChain R x y m z) :
    ∑ i : Fin m, edist (z i.castSucc) (z i.succ) = edist x y := by
  exact le_antisymm h.sum_edist_le (h.zero_eq ▸ h.last_eq ▸ edist_le_sum_chain m z)

end GeodesicChains

section BubleyDyer

/-- **Bubley--Dyer path coupling along a finite $R$-chain.** If a Markov kernel $\kappa$ on a
standard Borel extended pseudometric space contracts $W_p$ ($p \ge 1$) with factor $c$ along every
$R$-edge, then along any finite $R$-chain $(z_0, \dots, z_m)$ one has
$W_p(\kappa(z_0, \cdot), \kappa(z_m, \cdot)) \le c \sum_{i=0}^{m-1} d(z_i, z_{i+1})$. -/
theorem wassersteinEDist_apply_chain_le {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [PseudoEMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {c : ℝ≥0} {R : X → X → Prop} {κ : Kernel X X} [IsMarkovKernel κ]
    (hedge : ∀ ⦃u v : X⦄, R u v → wassersteinEDist p (κ u) (κ v) ≤ (c : ℝ≥0∞) * edist u v) :
    ∀ {m : ℕ} {z : Fin (m + 1) → X}, (∀ i : Fin m, R (z i.castSucc) (z i.succ)) →
      wassersteinEDist p (κ (z 0)) (κ (z (Fin.last m))) ≤
        (c : ℝ≥0∞) * ∑ i : Fin m, edist (z i.castSucc) (z i.succ)
  | 0, _, _ => by simp
  | m + 1, z, hz => by
    let z' : Fin (m + 1) → X := fun j ↦ z j.castSucc
    have hz' : ∀ j : Fin m, R (z' j.castSucc) (z' j.succ) := fun j ↦ by
      simpa only [z', Fin.succ_castSucc] using hz j.castSucc
    have ih := wassersteinEDist_apply_chain_le hd hp hedge hz'
    have hlast := hedge (hz (Fin.last m))
    rw [← Fin.succ_last]
    calc wassersteinEDist p (κ (z 0)) (κ (z (Fin.last m).succ))
        ≤ wassersteinEDist p (κ (z 0)) (κ (z (Fin.last m).castSucc)) +
            wassersteinEDist p (κ (z (Fin.last m).castSucc)) (κ (z (Fin.last m).succ)) :=
          wassersteinEDist_triangle hd hp _ _ _
      _ ≤ (c : ℝ≥0∞) * (∑ j : Fin m, edist (z' j.castSucc) (z' j.succ)) +
            (c : ℝ≥0∞) * edist (z (Fin.last m).castSucc) (z (Fin.last m).succ) :=
          add_le_add ih hlast
      _ = (c : ℝ≥0∞) * ∑ i : Fin (m + 1), edist (z i.castSucc) (z i.succ) := by
          rw [Fin.sum_univ_castSucc, mul_add]; simp only [z', Fin.succ_castSucc]

/-- **Bubley--Dyer path coupling (infimum-over-chains criterion).** If edgewise $(p, c)$-contraction
holds along $R$ ($p \ge 1$) and the infimum of chain lengths from $x$ to $y$ is at most $d(x, y)$
whenever $d(x, y) < \infty$ (with $c > 0$ or $d(x, y) < \infty$ everywhere), then $\kappa$ is
globally $(p, c)$-Wasserstein contractive. -/
theorem isWassersteinContractive_of_iInf_chain_le {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ≥0}
    {R : X → X → Prop} {κ : Kernel X X} [IsMarkovKernel κ]
    (hedge : ∀ ⦃u v : X⦄, R u v → wassersteinEDist p (κ u) (κ v) ≤ (c : ℝ≥0∞) * edist u v)
    (hchain : ∀ ⦃x y : X⦄, edist x y ≠ ∞ →
      (⨅ (m : ℕ) (z : Fin (m + 1) → X) (_ : z 0 = x) (_ : z (Fin.last m) = y)
        (_ : ∀ i : Fin m, R (z i.castSucc) (z i.succ)),
        ∑ i : Fin m, edist (z i.castSucc) (z i.succ)) ≤ edist x y)
    (hc_fin : 0 < c ∨ ∀ x y : X, edist x y ≠ ∞) :
    IsWassersteinContractive p c κ := by
  intro x y
  by_cases hxy : edist x y = ∞
  · rcases hc_fin with hc | hall
    · rw [hxy, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc.ne')]; exact le_top
    · exact absurd hxy (hall x y)
  · rcases eq_or_lt_of_le (zero_le (a := c)) with rfl | hc
    · have hlt := (hchain hxy).trans_lt (Ne.lt_top hxy)
      simp only [iInf_lt_iff] at hlt
      obtain ⟨m, z, rfl, rfl, hz, -⟩ := hlt
      simpa using wassersteinEDist_apply_chain_le hd hp hedge hz
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
      have hctop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (c : ℝ≥0∞)
      have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hε.ne', hctop⟩
      have hlt := (hchain hxy).trans_lt (ENNReal.lt_add_right hxy hδ0)
      simp only [iInf_lt_iff] at hlt
      obtain ⟨m, z, rfl, rfl, hz, hsum⟩ := hlt
      calc wassersteinEDist p (κ (z 0)) (κ (z (Fin.last m)))
          ≤ (c : ℝ≥0∞) * ∑ i : Fin m, edist (z i.castSucc) (z i.succ) :=
            wassersteinEDist_apply_chain_le hd hp hedge hz
        _ ≤ (c : ℝ≥0∞) * (edist (z 0) (z (Fin.last m)) + δ) := mul_le_mul_right hsum.le _
        _ = (c : ℝ≥0∞) * edist (z 0) (z (Fin.last m)) + ε := by
            rw [mul_add, ENNReal.mul_div_cancel hc0 hctop]

/-- **Bubley--Dyer path coupling (geodesic $R$-chain form).** If every finite-distance pair
$(x, y)$ admits a geodesic $R$-chain (and $c > 0$ or $d(x, y) < \infty$ everywhere), then edgewise
$(p, c)$-Wasserstein contraction along $R$ implies global $(p, c)$-Wasserstein contraction. -/
theorem isWassersteinContractive_of_exists_isGeodesicChain {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ≥0}
    {R : X → X → Prop} {κ : Kernel X X} [IsMarkovKernel κ]
    (hedge : ∀ ⦃u v : X⦄, R u v → wassersteinEDist p (κ u) (κ v) ≤ (c : ℝ≥0∞) * edist u v)
    (hgeo : ∀ ⦃x y : X⦄,
      edist x y ≠ ∞ → ∃ (m : ℕ) (z : Fin (m + 1) → X), IsGeodesicChain R x y m z)
    (hc_fin : 0 < c ∨ ∀ x y : X, edist x y ≠ ∞) :
    IsWassersteinContractive p c κ := by
  refine isWassersteinContractive_of_iInf_chain_le hd hp hedge (fun x y hxy ↦ ?_) hc_fin
  obtain ⟨m, z, hchain⟩ := hgeo hxy
  exact (iInf_le _ m).trans ((iInf_le _ z).trans ((iInf_le _ hchain.zero_eq).trans
    ((iInf_le _ hchain.last_eq).trans ((iInf_le _ hchain.rel_step).trans hchain.sum_edist_le))))

/-- **Bubley--Dyer path coupling on pseudometric spaces.** When $d$ is a real-valued pseudometric
on a standard Borel space $X$ and every pair $(x, y)$ admits a geodesic $R$-chain, edgewise
$(p, c)$-contraction implies global $(p, c)$-Wasserstein contraction for every $c \ge 0$. -/
theorem isWassersteinContractive_of_exists_isGeodesicChain_metric {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [PseudoMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ≥0}
    {R : X → X → Prop} {κ : Kernel X X} [IsMarkovKernel κ]
    (hedge : ∀ ⦃u v : X⦄, R u v → wassersteinEDist p (κ u) (κ v) ≤ (c : ℝ≥0∞) * edist u v)
    (hgeo : ∀ x y : X, ∃ (m : ℕ) (z : Fin (m + 1) → X), IsGeodesicChain R x y m z) :
    IsWassersteinContractive p c κ :=
  isWassersteinContractive_of_exists_isGeodesicChain hd hp hedge (fun x y _ ↦ hgeo x y)
    (Or.inr edist_ne_top)

end BubleyDyer

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra! hempty
  have h0 : (univ : Set α) = ∅ := eq_empty_of_forall_notMem fun x _ ↦ hempty.false x
  have h1 : μ univ = 1 := measure_univ
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

section SemigroupContraction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X] [StandardBorelSpace X]

/-- Every $(p, c)$-Wasserstein contractive Markov kernel ($p \ge 1$) whose rows have finite
$p$-moment automatically preserves finite $p$-moments of probability measures. -/
theorem IsWassersteinContractive.hasFiniteMoment_comp {p : ℝ≥0∞} (hp1 : 1 ≤ p) {c : ℝ≥0}
    {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive p c κ)
    (hmom : ∀ x : X, HasFiniteMoment p (κ x)) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment p μ) : HasFiniteMoment p (κ ∘ₘ μ) :=
  let ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  hμ.comp_kernel hp1 (.of_forall (hκ x₀)) (hmom x₀)

/-- Mixture contraction: if $\kappa$ is a $(p, c)$-Wasserstein contractive Markov kernel ($1 \le p
< \infty$) with finite-$p$-moment rows, then $W_p(\kappa \circ_{\mathrm{m}} \mu,
\kappa \circ_{\mathrm{m}} \nu) \le c\,W_p(\mu, \nu)$ for all probability measures $\mu, \nu$ of
finite $p$-moment. -/
theorem IsWassersteinContractive.wassersteinEDist_comp_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {c : ℝ≥0} {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive p c κ)
    (hmom : ∀ x : X, HasFiniteMoment p (κ x)) {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ (c : ℝ≥0∞) * wassersteinEDist p μ ν :=
  wassersteinEDist_comp_le_mul hp1 hp (hκ.hasFiniteMoment_comp hp1 hmom hμ)
    (hκ.hasFiniteMoment_comp hp1 hmom hν) hκ

/-- Composition of $(p, c_1)$- and $(p, c_2)$-Wasserstein contractive Markov kernels ($1 \le p <
\infty$) with finite-$p$-moment rows is $(p, c_1 c_2)$-Wasserstein contractive. -/
theorem IsWassersteinContractive.comp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {c₁ c₂ : ℝ≥0}
    {κ η : Kernel X X} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : IsWassersteinContractive p c₁ κ) (hη : IsWassersteinContractive p c₂ η)
    (hmom_κ : ∀ x : X, HasFiniteMoment p (κ x)) (hmom_η : ∀ x : X, HasFiniteMoment p (η x)) :
    IsWassersteinContractive p (c₁ * c₂) (η ∘ₖ κ) := by
  intro x y
  rw [Kernel.comp_apply, Kernel.comp_apply]
  calc wassersteinEDist p (η ∘ₘ κ x) (η ∘ₘ κ y)
      ≤ (c₂ : ℝ≥0∞) * wassersteinEDist p (κ x) (κ y) :=
        hη.wassersteinEDist_comp_le hp1 hp hmom_η (hmom_κ x) (hmom_κ y)
    _ ≤ (c₂ : ℝ≥0∞) * ((c₁ : ℝ≥0∞) * edist x y) := by gcongr; exact hκ x y
    _ = ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * edist x y := by
        rw [ENNReal.coe_mul, ← mul_assoc, mul_comm (c₂ : ℝ≥0∞)]

private theorem pow_contractive_and_moment {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {c : ℝ≥0}
    {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive p c κ)
    (hmom : ∀ x : X, HasFiniteMoment p (κ x)) :
    ∀ n : ℕ, IsWassersteinContractive p (c ^ n) (κ ^ n) ∧
      ∀ x : X, HasFiniteMoment p ((κ ^ n) x)
  | 0 => by
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    refine ⟨?_, fun x ↦ ?_⟩
    · simpa only [pow_zero, Kernel.one_def] using
        isWassersteinContractive_id_of_measurable_edist (X := X) measurable_edist p
    · simpa only [pow_zero, Kernel.one_def, Kernel.id_apply] using hasFiniteMoment_dirac p x
  | n + 1 => by
    obtain ⟨ih_c, ih_m⟩ := pow_contractive_and_moment hp1 hp hκ hmom n
    have hpow_eq : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := by rw [pow_succ]; rfl
    exact ⟨hpow_eq ▸ pow_succ' c n ▸ hκ.comp hp1 hp ih_c hmom ih_m,
      fun x ↦ hpow_eq ▸ Kernel.comp_apply (κ ^ n) κ x ▸ ih_c.hasFiniteMoment_comp hp1 ih_m (hmom x)⟩

/-- Every natural power $\kappa^n$ of a $(p, c)$-Wasserstein contractive Markov kernel ($1 \le p <
\infty$) with finite-$p$-moment rows has finite-$p$-moment rows. -/
theorem IsWassersteinContractive.hasFiniteMoment_pow {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {c : ℝ≥0} {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive p c κ)
    (hmom : ∀ x : X, HasFiniteMoment p (κ x)) (n : ℕ) (x : X) : HasFiniteMoment p ((κ ^ n) x) :=
  (pow_contractive_and_moment hp1 hp hκ hmom n).2 x

/-- Every natural power $\kappa^n$ of a $(p, c)$-Wasserstein contractive Markov kernel ($1 \le p <
\infty$) with finite-$p$-moment rows is $(p, c^n)$-Wasserstein contractive. -/
theorem IsWassersteinContractive.pow {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {c : ℝ≥0}
    {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive p c κ)
    (hmom : ∀ x, HasFiniteMoment p (κ x)) (n : ℕ) : IsWassersteinContractive p (c ^ n) (κ ^ n) :=
  (pow_contractive_and_moment hp1 hp hκ hmom n).1

/-- Multi-step mixture contraction: for $1 \le p < \infty$, if $\kappa$ is $(p, c)$-Wasserstein
contractive with finite-$p$-moment rows, then
$W_p(\kappa^n \circ_{\mathrm{m}} \mu, \kappa^n \circ_{\mathrm{m}} \nu) \le c^n\,W_p(\mu, \nu)$ for
all probability measures $\mu, \nu$ of finite $p$-moment and all $n \in \mathbb{N}$. -/
theorem IsWassersteinContractive.wassersteinEDist_pow_comp_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {c : ℝ≥0} {κ : Kernel X X} [IsMarkovKernel κ]
    (hκ : IsWassersteinContractive p c κ) (hmom : ∀ x : X, HasFiniteMoment p (κ x))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) (n : ℕ) :
    wassersteinEDist p ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν) ≤
      (c : ℝ≥0∞) ^ n * wassersteinEDist p μ ν := by
  rw [← ENNReal.coe_pow]
  exact (hκ.pow hp1 hp hmom n).wassersteinEDist_comp_le hp1 hp
    (hκ.hasFiniteMoment_pow hp1 hp hmom n) hμ hν

end SemigroupContraction

section OllivierEquivalence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- **Ollivier coarse Ricci curvature equivalence.** On a separable metric space equipped with an
opens-measurable $\sigma$-algebra, a Markov kernel $\kappa$ with finite-first-moment rows is
$(1, c)$-Wasserstein contractive if and only if $\kappa_{\mathrm{Oll}}(x, y) \ge 1 - c$ for all
distinct points $x \neq y$ in $X$. -/
theorem isWassersteinContractive_one_iff_ollivierCurvature {κ : Kernel X X} [IsMarkovKernel κ]
    (hmom : ∀ x : X, HasFiniteMoment 1 (κ x)) {c : ℝ≥0} :
    IsWassersteinContractive 1 c κ ↔
      ∀ ⦃x y : X⦄, x ≠ y → 1 - (c : ℝ) ≤ ollivierCurvature κ x y := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  refine ⟨fun hκ x y hne ↦
    (le_ollivierCurvature_iff measurable_edist (dist_pos.mpr hne) (hmom x) (hmom y)).mpr (hκ x y),
    fun holl x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [wassersteinEDist_self_of_measurable_edist measurable_edist]; exact zero_le
  · exact (le_ollivierCurvature_iff measurable_edist (dist_pos.mpr hxy) (hmom x) (hmom y)).mp
      (holl hxy)

end OllivierEquivalence

section GraphPathCoupling

private def withGraphDistEquiv {V : Type*} (G : SimpleGraph V) : G.WithGraphDist ≃ V := ⟨
  SimpleGraph.WithGraphDist.toVert, SimpleGraph.WithGraphDist.ofVert,
  SimpleGraph.WithGraphDist.ofVert_toVert, SimpleGraph.WithGraphDist.toVert_ofVert⟩

private lemma one_le_dist_withGraphDist {V : Type*} {G : SimpleGraph V} [hconn : Fact G.Connected]
    {x y : G.WithGraphDist} (hne : x ≠ y) : (1 : ℝ) ≤ dist x y := by
  have hne_v : x.toVert ≠ y.toVert := fun h ↦ hne (SimpleGraph.WithGraphDist.ext h)
  rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  exact_mod_cast (hconn.out x.toVert y.toVert).pos_dist_of_ne hne_v

private lemma discreteTopology_withGraphDist {V : Type*} {G : SimpleGraph V} [Fact G.Connected] :
    DiscreteTopology G.WithGraphDist := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  suffices hball : Metric.ball x (2⁻¹ : ℝ) = {x} by rw [← hball]; exact Metric.isOpen_ball
  ext y
  simp only [Metric.mem_ball, mem_singleton_iff]
  exact ⟨fun hlt ↦ by_contra fun hne ↦ by linarith [one_le_dist_withGraphDist hne],
    fun hy ↦ by simp [hy]⟩

/-- On any connected simple graph $G = (V, E)$, every pair of vertices $x, y \in V$ in
`SimpleGraph.WithGraphDist G` is joined by a geodesic adjacency chain along a shortest walk of
$G$. -/
theorem exists_isGeodesicChain_withGraphDist {V : Type*} {G : SimpleGraph V}
    [hconn : Fact G.Connected] (x y : G.WithGraphDist) :
    ∃ (m : ℕ) (z : Fin (m + 1) → G.WithGraphDist),
      IsGeodesicChain (fun u v ↦ G.Adj u.toVert v.toVert) x y m z := by
  obtain ⟨w, hw⟩ := hconn.out.exists_walk_length_eq_dist x.toVert y.toVert
  refine ⟨w.length, fun i ↦ .ofVert (w.getVert i.val), by ext; exact w.getVert_zero,
    by ext; exact w.getVert_length, fun i ↦ ?_, ?_⟩
  · simpa only [SimpleGraph.WithGraphDist.toVert_ofVert, Fin.val_castSucc, Fin.val_succ] using
      w.adj_getVert_succ i.isLt
  · have hstep : ∀ i : Fin w.length,
        edist (SimpleGraph.WithGraphDist.ofVert (Γ := G) (w.getVert i.castSucc.val))
          (.ofVert (w.getVert i.succ.val)) = 1 := fun i ↦ by
      simp [edist_dist, Fin.val_castSucc,
        SimpleGraph.realDist_eq_one_iff_adj.mpr (w.adj_getVert_succ i.isLt)]
    simp only [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [edist_dist, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hw,
      ENNReal.ofReal_natCast]

/-- **Bubley--Dyer path coupling on connected simple graphs (`SimpleGraph.WithGraphDist`).** On a
countable (in particular, finite) connected simple graph $G = (V, E)$ with discrete
$\sigma$-algebra, if a Markov kernel $\kappa$ satisfies $W_p(\kappa(u, \cdot), \kappa(v, \cdot))
\le c$ ($p \ge 1$) whenever $u$ and $v$ are adjacent in $G$, then $\kappa$ is globally
$(p, c)$-Wasserstein contractive with respect to the shortest-walk metric $d_G$. -/
theorem isWassersteinContractive_withGraphDist_of_adj {V : Type*} [Countable V]
    {G : SimpleGraph V} [Fact G.Connected] [MeasurableSpace G.WithGraphDist]
    [DiscreteMeasurableSpace G.WithGraphDist] {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ≥0}
    {κ : Kernel G.WithGraphDist G.WithGraphDist} [IsMarkovKernel κ]
    (hadj : ∀ ⦃u v : G.WithGraphDist⦄,
      G.Adj u.toVert v.toVert → wassersteinEDist p (κ u) (κ v) ≤ c) :
    IsWassersteinContractive p c κ := by
  have : Countable G.WithGraphDist := (withGraphDistEquiv G).countable_iff.mpr inferInstance
  refine isWassersteinContractive_of_exists_isGeodesicChain_metric Measurable.of_discrete hp
    (fun u v huv ↦ ?_) exists_isGeodesicChain_withGraphDist
  have hed : edist u v = 1 := by
    simp [edist_dist, SimpleGraph.realDist_eq_one_iff_adj.mpr huv]
  simpa only [hed, mul_one] using hadj huv

/-- **$1$-Wasserstein graph path coupling.** On a countable (in particular, finite) connected
simple graph $G = (V, E)$ with discrete $\sigma$-algebra, edgewise $1$-Wasserstein contraction
$W_1(\kappa(u, \cdot), \kappa(v, \cdot)) \le c$ implies $W_1(\kappa(x, \cdot), \kappa(y, \cdot))
\le c\,d_G(x, y)$ for all $x, y \in V$. -/
theorem isWassersteinContractive_one_withGraphDist_of_adj {V : Type*} [Countable V]
    {G : SimpleGraph V} [Fact G.Connected] [MeasurableSpace G.WithGraphDist]
    [DiscreteMeasurableSpace G.WithGraphDist] {c : ℝ≥0}
    {κ : Kernel G.WithGraphDist G.WithGraphDist} [IsMarkovKernel κ]
    (hadj : ∀ ⦃u v⦄, G.Adj u.toVert v.toVert → wassersteinEDist 1 (κ u) (κ v) ≤ c) :
    IsWassersteinContractive 1 c κ :=
  isWassersteinContractive_withGraphDist_of_adj le_rfl hadj

private lemma hasFiniteMoment_withGraphDist {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fact G.Connected] [MeasurableSpace G.WithGraphDist]
    [DiscreteMeasurableSpace G.WithGraphDist] (p : ℝ≥0∞)
    (ν : Measure G.WithGraphDist) [IsFiniteMeasure ν] [Nonempty G.WithGraphDist] :
    HasFiniteMoment p ν := by
  have : Finite G.WithGraphDist := (withGraphDistEquiv G).finite_iff.mpr inferInstance
  have : DiscreteTopology G.WithGraphDist := discreteTopology_withGraphDist
  exact hasFiniteMoment_of_boundedSpace ν

/-- On a finite connected simple graph $G = (V, E)$ with discrete $\sigma$-algebra, edgewise
$1$-Wasserstein contraction $W_1(\kappa(u, \cdot), \kappa(v, \cdot)) \le c$ implies Ollivier coarse
Ricci curvature $\kappa_{\mathrm{Oll}}(x, y) \ge 1 - c$ for all distinct $x \neq y$. -/
theorem ollivierCurvature_withGraphDist_ge_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fact G.Connected] [MeasurableSpace G.WithGraphDist] [DiscreteMeasurableSpace G.WithGraphDist]
    {c : ℝ≥0} {κ : Kernel G.WithGraphDist G.WithGraphDist} [IsMarkovKernel κ]
    (hadj : ∀ ⦃u v⦄, G.Adj u.toVert v.toVert → wassersteinEDist 1 (κ u) (κ v) ≤ c)
    {x y : G.WithGraphDist} (hne : x ≠ y) :
    1 - (c : ℝ) ≤ ollivierCurvature κ x y := by
  have : Nonempty G.WithGraphDist := ⟨x⟩
  have : Finite G.WithGraphDist := (withGraphDistEquiv G).finite_iff.mpr inferInstance
  have : Countable V := Finite.to_countable; have : Countable G.WithGraphDist := Finite.to_countable
  have : DiscreteTopology G.WithGraphDist := discreteTopology_withGraphDist
  exact (isWassersteinContractive_one_iff_ollivierCurvature
    (fun z ↦ hasFiniteMoment_withGraphDist 1 (κ z))).mp
    (isWassersteinContractive_one_withGraphDist_of_adj hadj) hne

end GraphPathCoupling

section TVBridge

/-- **Minimum-separation $W_1$-to-total-variation bridge (extended distance form).** If distinct
points of $X$ satisfy $d_{\min} \le d(x, y)$ and $\Delta_X$ and $d$ are measurable, then for any
finite measures $\mu, \nu$ with $\mu(X) = \nu(X)$,
$d_{\min}\,\|\mu - \nu\|_{\mathrm{TV}} \le 2\,W_1(\mu, \nu)$. -/
theorem mul_etvDist_le_two_mul_wassersteinEDist_one {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] [PseudoEMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {d_min : ℝ≥0∞} (hsep : ∀ ⦃x y : X⦄, x ≠ y → d_min ≤ edist x y)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    d_min * etvDist μ ν ≤ 2 * wassersteinEDist 1 μ ν := by
  rw [wassersteinEDist_one_eq_transportCost hd μ ν,
    ← transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
  refine le_transportCost fun π hπ ↦ ?_
  have hetv : etvDist μ ν ≤ 2 * π (Set.diagonal X)ᶜ := by
    rw [MeasureTheory.etvDist_le_two_mul_iff hmass]
    intro A hA
    rw [← hπ.measure_prod_univ hA, ← hπ.measure_univ_prod hA]
    refine (measure_mono (t := (univ ×ˢ A) ∪ (Set.diagonal X)ᶜ) fun z hz ↦ ?_).trans
      (measure_union_le _ _)
    by_cases hz2 : z.2 ∈ A
    · exact Or.inl ⟨trivial, hz2⟩
    · exact Or.inr fun hdiag ↦ hz2 (hdiag ▸ hz.1)
  have hD : MeasurableSet (Set.diagonal X)ᶜ :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hcost : d_min * π (Set.diagonal X)ᶜ ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
    rw [← lintegral_indicator_const hD d_min]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ (Set.diagonal X)ᶜ
    · rw [Set.indicator_of_mem hz]; exact hsep hz
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  calc d_min * etvDist μ ν
      ≤ d_min * (2 * π (Set.diagonal X)ᶜ) := by gcongr
    _ = 2 * (d_min * π (Set.diagonal X)ᶜ) := by ring
    _ ≤ 2 * ∫⁻ z, edist z.1 z.2 ∂π := by gcongr
    _ = ∫⁻ z, 2 * edist z.1 z.2 ∂π := (lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top).symm

/-- **Minimum-separation $W_1$-to-total-variation bridge (real `tvDist` form).** When $d_{\min} > 0$
lower-bounds `edist` on distinct points and $W_1(\mu, \nu) < \infty$, one has
$\|\mu - \nu\|_{\mathrm{TV}} \le (2 / d_{\min})\,W_1(\mu, \nu)$. -/
theorem tvDist_le_two_div_mul_wassersteinEDist_one {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] [PseudoEMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {d_min : ℝ} (hd_pos : 0 < d_min)
    (hsep : ∀ ⦃x y : X⦄, x ≠ y → ENNReal.ofReal d_min ≤ edist x y)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hfin : wassersteinEDist 1 μ ν ≠ ∞) :
    tvDist μ ν ≤ (2 / d_min) * (wassersteinEDist 1 μ ν).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (mul_etvDist_le_two_mul_wassersteinEDist_one hd hsep hmass)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd_pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat 2, ← tvDist] at hreal
  rwa [div_mul_eq_mul_div, le_div_iff₀ hd_pos, mul_comm]

/-- **Minimum-separation $W_1$-to-total-variation bridge on pseudometric spaces.** When
$0 < d_{\min} \le d(x, y)$ for all $x \neq y$ and $W_1(\mu, \nu) < \infty$, one has
$\|\mu - \nu\|_{\mathrm{TV}} \le (2 / d_{\min})\,W_1(\mu, \nu)$. -/
theorem tvDist_le_two_div_mul_wassersteinEDist_one_of_dist_ge {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] [PseudoMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {d_min : ℝ} (hd_pos : 0 < d_min) (hsep : ∀ ⦃x y : X⦄, x ≠ y → d_min ≤ dist x y)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hfin : wassersteinEDist 1 μ ν ≠ ∞) :
    tvDist μ ν ≤ (2 / d_min) * (wassersteinEDist 1 μ ν).toReal :=
  tvDist_le_two_div_mul_wassersteinEDist_one hd hd_pos
    (fun x y hne ↦ edist_dist x y ▸ ENNReal.ofReal_le_ofReal (hsep hne)) hmass hfin

end TVBridge

section ExponentialMixing

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X] [StandardBorelSpace X]

/-- **Quantitative $W_1$-to-total-variation mixing bound.** On a separable standard Borel metric
space with minimum separation $d_{\min} > 0$, a $(1, c)$-Wasserstein contractive Markov kernel
$\kappa$ with finite-first-moment rows satisfies
$\|\kappa^n \circ_{\mathrm{m}} \mu - \kappa^n \circ_{\mathrm{m}} \nu\|_{\mathrm{TV}}
\le (2 c^n / d_{\min})\,W_1(\mu, \nu)$ for all probability measures $\mu, \nu$ of finite first
moment and all $n \in \mathbb{N}$. -/
theorem tvDist_pow_comp_le_of_isWassersteinContractive {d_min : ℝ} (hd_pos : 0 < d_min)
    (hsep : ∀ ⦃x y : X⦄, x ≠ y → d_min ≤ dist x y) {c : ℝ≥0} {κ : Kernel X X} [IsMarkovKernel κ]
    (hκ : IsWassersteinContractive 1 c κ) (hmom : ∀ x : X, HasFiniteMoment 1 (κ x))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν) ≤
      (2 * (c : ℝ) ^ n / d_min) * (wassersteinEDist 1 μ ν).toReal := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hW_fin : wassersteinEDist 1 μ ν ≠ ∞ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).mp hν
  have hpow_le := hκ.wassersteinEDist_pow_comp_le le_rfl ENNReal.one_ne_top hmom hμ hν n
  have hrhs_fin : (c : ℝ≥0∞) ^ n * wassersteinEDist 1 μ ν ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hW_fin
  have htv := tvDist_le_two_div_mul_wassersteinEDist_one_of_dist_ge measurable_edist hd_pos hsep
    (by simp : ((κ ^ n : Kernel X X) ∘ₘ μ) univ = ((κ ^ n : Kernel X X) ∘ₘ ν) univ)
    (ne_top_of_le_ne_top hrhs_fin hpow_le)
  have hmono : (wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν)).toReal
      ≤ (c : ℝ) ^ n * (wassersteinEDist 1 μ ν).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using ENNReal.toReal_mono hrhs_fin hpow_le
  calc tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν)
      ≤ (2 / d_min) *
          (wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν)).toReal := htv
    _ ≤ (2 / d_min) * ((c : ℝ) ^ n * (wassersteinEDist 1 μ ν).toReal) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 * (c : ℝ) ^ n / d_min) * (wassersteinEDist 1 μ ν).toReal := by ring

/-- **Exponential total-variation mixing from strict $W_1$-contraction.** Under the hypotheses of
`ProbabilityTheory.tvDist_pow_comp_le_of_isWassersteinContractive` with $c < 1$,
$\|\kappa^n \circ_{\mathrm{m}} \mu - \kappa^n \circ_{\mathrm{m}} \nu\|_{\mathrm{TV}} \to 0$ as
$n \to \infty$. -/
theorem tendsto_tvDist_pow_comp_of_isWassersteinContractive {d_min : ℝ} (hd_pos : 0 < d_min)
    (hsep : ∀ ⦃x y : X⦄, x ≠ y → d_min ≤ dist x y) {c : ℝ≥0} (hc : (c : ℝ) < 1)
    {κ : Kernel X X} [IsMarkovKernel κ] (hκ : IsWassersteinContractive 1 c κ)
    (hmom : ∀ x : X, HasFiniteMoment 1 (κ x)) {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ ν))
      atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg c) hc
  have hupper : Tendsto (fun n : ℕ ↦
      (2 * (c : ℝ) ^ n / d_min) * (wassersteinEDist 1 μ ν).toReal) atTop (𝓝 0) := by
    simpa using ((hpow.const_mul 2).div_const d_min).mul_const (wassersteinEDist 1 μ ν).toReal
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (tvDist_pow_comp_le_of_isWassersteinContractive hd_pos hsep hκ hmom hμ hν) hupper

end ExponentialMixing

section GraphMixing

/-- On a finite connected simple graph $G = (V, E)$ with discrete $\sigma$-algebra, edgewise
$1$-Wasserstein contraction $W_1(\kappa(u, \cdot), \kappa(v, \cdot)) \le c$ yields
$\|\kappa^n \circ_{\mathrm{m}} \mu - \kappa^n \circ_{\mathrm{m}} \nu\|_{\mathrm{TV}} \le
2 c^n W_1(\mu, \nu)$ for all probability measures $\mu, \nu$ on `G.WithGraphDist`. -/
theorem tvDist_pow_comp_withGraphDist_le_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fact G.Connected] [MeasurableSpace G.WithGraphDist] [DiscreteMeasurableSpace G.WithGraphDist]
    {c : ℝ≥0} {κ : Kernel G.WithGraphDist G.WithGraphDist} [IsMarkovKernel κ]
    (hadj : ∀ ⦃u v⦄, G.Adj u.toVert v.toVert → wassersteinEDist 1 (κ u) (κ v) ≤ c)
    {μ ν : Measure G.WithGraphDist} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    tvDist ((κ ^ n : Kernel G.WithGraphDist G.WithGraphDist) ∘ₘ μ)
        ((κ ^ n : Kernel G.WithGraphDist G.WithGraphDist) ∘ₘ ν) ≤
      2 * (c : ℝ) ^ n * (wassersteinEDist 1 μ ν).toReal := by
  have : Nonempty G.WithGraphDist := nonempty_of_isProbabilityMeasure μ
  have : Finite G.WithGraphDist := (withGraphDistEquiv G).finite_iff.mpr inferInstance
  have : Countable V := Finite.to_countable; have : Countable G.WithGraphDist := Finite.to_countable
  have : DiscreteTopology G.WithGraphDist := discreteTopology_withGraphDist
  simpa only [div_one] using tvDist_pow_comp_le_of_isWassersteinContractive zero_lt_one
    (fun _ _ hne ↦ one_le_dist_withGraphDist hne)
    (isWassersteinContractive_one_withGraphDist_of_adj hadj)
    (fun x ↦ hasFiniteMoment_withGraphDist 1 (κ x))
    (hasFiniteMoment_withGraphDist 1 μ) (hasFiniteMoment_withGraphDist 1 ν) n

/-- On a finite connected simple graph $G = (V, E)$ with discrete $\sigma$-algebra, edgewise
$1$-Wasserstein contraction with $c < 1$ implies exponential total-variation mixing for all initial
probability measures $\mu, \nu$. -/
theorem tendsto_tvDist_pow_comp_withGraphDist_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fact G.Connected] [MeasurableSpace G.WithGraphDist] [DiscreteMeasurableSpace G.WithGraphDist]
    {c : ℝ≥0} (hc : (c : ℝ) < 1) {κ : Kernel G.WithGraphDist G.WithGraphDist} [IsMarkovKernel κ]
    (hadj : ∀ ⦃u v⦄, G.Adj u.toVert v.toVert → wassersteinEDist 1 (κ u) (κ v) ≤ c)
    {μ ν : Measure G.WithGraphDist} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel G.WithGraphDist G.WithGraphDist) ∘ₘ μ)
      ((κ ^ n : Kernel G.WithGraphDist G.WithGraphDist) ∘ₘ ν)) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg c) hc
  have hupper : Tendsto (fun n : ℕ ↦
      2 * (c : ℝ) ^ n * (wassersteinEDist 1 μ ν).toReal) atTop (𝓝 0) := by
    simpa using (hpow.const_mul 2).mul_const (wassersteinEDist 1 μ ν).toReal
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (tvDist_pow_comp_withGraphDist_le_of_adj hadj) hupper

end GraphMixing

section PathGraph3Witnesses

/-- Connectedness `Fact` instance for every nonempty path graph `SimpleGraph.pathGraph (n + 1)`. -/
scoped instance instFactConnectedPathGraphAddOne (n : ℕ) :
    Fact (SimpleGraph.pathGraph (n + 1)).Connected := ⟨SimpleGraph.connected_pathGraph_add_one n⟩

/-- Discrete `MeasurableSpace` instance on `(SimpleGraph.pathGraph n).WithGraphDist`. -/
scoped instance instMeasurableSpaceWithGraphDistPathGraph (n : ℕ) :
    MeasurableSpace (SimpleGraph.pathGraph n).WithGraphDist := ⊤

/-- `DiscreteMeasurableSpace` instance on `(SimpleGraph.pathGraph n).WithGraphDist`. -/
scoped instance instDiscreteMeasurableSpaceWithGraphDistPathGraph (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph.pathGraph n).WithGraphDist := ⟨fun _ ↦ trivial⟩

/-- The drift-toward-center Markov transition kernel on the connected three-vertex path graph
$P_3 = \{0, 1, 2\}$ (`SimpleGraph.pathGraph 3`):
$0 \mapsto \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $1 \mapsto \delta_1$, and
$2 \mapsto \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$. -/
def pathGraph3DriftKernel :
    Kernel (SimpleGraph.pathGraph 3).WithGraphDist (SimpleGraph.pathGraph 3).WithGraphDist where
  toFun x :=
    match x.toVert with
    | 0 => (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1)
    | 1 => Measure.dirac (.ofVert 1)
    | 2 => (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 2)
  measurable' := Measurable.of_discrete

/-- Equational unfolding of `ProbabilityTheory.pathGraph3DriftKernel` on a vertex. -/
theorem pathGraph3DriftKernel_def (x : (SimpleGraph.pathGraph 3).WithGraphDist) :
    pathGraph3DriftKernel x = match x.toVert with
      | 0 => (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1)
      | 1 => Measure.dirac (.ofVert 1)
      | 2 => (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 2) :=
  (rfl)

/-- Transition law of `pathGraph3DriftKernel` at vertex `0`. -/
@[simp, grind =] theorem pathGraph3DriftKernel_ofVert_zero :
    pathGraph3DriftKernel (.ofVert 0) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1) := (rfl)

/-- Transition law of `pathGraph3DriftKernel` at vertex `1`. -/
@[simp, grind =] theorem pathGraph3DriftKernel_ofVert_one :
    pathGraph3DriftKernel (.ofVert 1) = Measure.dirac (.ofVert 1) := (rfl)

/-- Transition law of `pathGraph3DriftKernel` at vertex `2`. -/
@[simp, grind =] theorem pathGraph3DriftKernel_ofVert_two :
    pathGraph3DriftKernel (.ofVert 2) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (.ofVert 2) := (rfl)

/-- `ProbabilityTheory.pathGraph3DriftKernel` is a Markov kernel. -/
scoped instance instIsMarkovKernelPathGraph3DriftKernel : IsMarkovKernel pathGraph3DriftKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩; rcases x with ⟨v⟩; fin_cases v <;> simp [ENNReal.inv_two_add_inv_two]

private lemma edist_pathGraph3_zero_one :
    edist (SimpleGraph.WithGraphDist.ofVert (Γ := SimpleGraph.pathGraph 3) 0) (.ofVert 1) = 1 := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  simp [edist_dist, SimpleGraph.realDist_eq_one_iff_adj.mpr h01]

private lemma edist_pathGraph3_one_two :
    edist (SimpleGraph.WithGraphDist.ofVert (Γ := SimpleGraph.pathGraph 3) 1) (.ofVert 2) = 1 := by
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  simp [edist_dist, SimpleGraph.realDist_eq_one_iff_adj.mpr h12]

/-- Along every edge of $P_3$, `pathGraph3DriftKernel` has exact $1$-Wasserstein distance $1/2$. -/
theorem wassersteinEDist_pathGraph3DriftKernel_eq_inv_two_of_adj
    {u v : (SimpleGraph.pathGraph 3).WithGraphDist}
    (hadj : (SimpleGraph.pathGraph 3).Adj u.toVert v.toVert) :
    wassersteinEDist 1 (pathGraph3DriftKernel u) (pathGraph3DriftKernel v) = 2⁻¹ := by
  have : Countable (SimpleGraph.pathGraph 3).WithGraphDist :=
    (withGraphDistEquiv _).countable_iff.mpr inferInstance
  have hd : Measurable fun z : (SimpleGraph.pathGraph 3).WithGraphDist × _ ↦ edist z.1 z.2 :=
    Measurable.of_discrete
  have hw01 : wassersteinEDist 1 (pathGraph3DriftKernel (.ofVert 0))
      (pathGraph3DriftKernel (.ofVert 1)) = 2⁻¹ := by
    rw [pathGraph3DriftKernel_ofVert_one, wassersteinEDist_dirac_right hd,
      eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
      pathGraph3DriftKernel_ofVert_zero]
    simp [lintegral_dirac' _ Measurable.of_discrete, edist_pathGraph3_zero_one]
  have hw21 : wassersteinEDist 1 (pathGraph3DriftKernel (.ofVert 2))
      (pathGraph3DriftKernel (.ofVert 1)) = 2⁻¹ := by
    rw [pathGraph3DriftKernel_ofVert_one, wassersteinEDist_dirac_right hd,
      eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
      pathGraph3DriftKernel_ofVert_two]
    simp [lintegral_dirac' _ Measurable.of_discrete, edist_comm, edist_pathGraph3_one_two]
  rcases u with ⟨iu⟩; rcases v with ⟨iv⟩
  rw [SimpleGraph.pathGraph_adj] at hadj
  fin_cases iu <;> fin_cases iv <;>
    first | exact hw01 | exact hw21 | (rw [wassersteinEDist_comm hd]; exact hw01) |
      (rw [wassersteinEDist_comm hd]; exact hw21) | simp at hadj

private lemma wassersteinEDist_pathGraph3DriftKernel_le
    ⦃u v : (SimpleGraph.pathGraph 3).WithGraphDist⦄
    (hadj : (SimpleGraph.pathGraph 3).Adj u.toVert v.toVert) :
    wassersteinEDist 1 (pathGraph3DriftKernel u) (pathGraph3DriftKernel v) ≤
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [wassersteinEDist_pathGraph3DriftKernel_eq_inv_two_of_adj hadj, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat]

/-- On $P_3$, `pathGraph3DriftKernel` is globally $(1, 1/2)$-Wasserstein contractive. -/
theorem isWassersteinContractive_pathGraph3DriftKernel :
    IsWassersteinContractive 1 (2⁻¹ : ℝ≥0) pathGraph3DriftKernel :=
  isWassersteinContractive_one_withGraphDist_of_adj wassersteinEDist_pathGraph3DriftKernel_le

/-- On $P_3$, `pathGraph3DriftKernel` has Ollivier coarse Ricci curvature $\ge 1/2$ along all
distinct pairs. -/
theorem ollivierCurvature_pathGraph3DriftKernel_ge
    {x y : (SimpleGraph.pathGraph 3).WithGraphDist} (hne : x ≠ y) :
    (2⁻¹ : ℝ) ≤ ollivierCurvature pathGraph3DriftKernel x y := by
  have h := ollivierCurvature_withGraphDist_ge_of_adj wassersteinEDist_pathGraph3DriftKernel_le hne
  linarith [show ((2⁻¹ : ℝ≥0) : ℝ) = (2⁻¹ : ℝ) by norm_num]

/-- Geometric total-variation mixing bound for `pathGraph3DriftKernel` on $P_3$. -/
theorem tvDist_pow_comp_pathGraph3DriftKernel_le
    {μ ν : Measure (SimpleGraph.pathGraph 3).WithGraphDist}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    tvDist ((pathGraph3DriftKernel ^ n : Kernel _ _) ∘ₘ μ)
      ((pathGraph3DriftKernel ^ n : Kernel _ _) ∘ₘ ν) ≤
      2 * (2⁻¹ : ℝ) ^ n * (wassersteinEDist 1 μ ν).toReal := by
  simpa using tvDist_pow_comp_withGraphDist_le_of_adj (μ := μ) (ν := ν)
    wassersteinEDist_pathGraph3DriftKernel_le n

/-- Exponential total-variation mixing of `pathGraph3DriftKernel` on $P_3$. -/
theorem tendsto_tvDist_pow_comp_pathGraph3DriftKernel
    {μ ν : Measure (SimpleGraph.pathGraph 3).WithGraphDist}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ tvDist ((pathGraph3DriftKernel ^ n : Kernel _ _) ∘ₘ μ)
      ((pathGraph3DriftKernel ^ n : Kernel _ _) ∘ₘ ν)) atTop (𝓝 0) :=
  tendsto_tvDist_pow_comp_withGraphDist_of_adj (by norm_num)
    wassersteinEDist_pathGraph3DriftKernel_le

/-- On $P_3$, the identity kernel `Kernel.id` is $(1, 1)$-Wasserstein contractive. -/
theorem isWassersteinContractive_id_pathGraph3 :
    IsWassersteinContractive 1 1 (Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
      (SimpleGraph.pathGraph 3).WithGraphDist) := isWassersteinContractive_id one_ne_zero

/-- On $P_3$, `Kernel.id` has zero Ollivier coarse Ricci curvature along distinct vertices. -/
theorem ollivierCurvature_id_pathGraph3 {x y : (SimpleGraph.pathGraph 3).WithGraphDist}
    (hne : x ≠ y) : ollivierCurvature (Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
      (SimpleGraph.pathGraph 3).WithGraphDist) x y = 0 := ollivierCurvature_id_of_ne hne

/-- On $P_3$, `Kernel.id` is not $(1, c)$-Wasserstein contractive for any $c < 1$. -/
theorem not_isWassersteinContractive_id_pathGraph3_of_lt_one {c : ℝ≥0} (hc : c < 1) :
    ¬ IsWassersteinContractive 1 c (Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
      (SimpleGraph.pathGraph 3).WithGraphDist) := by
  intro hcontr
  have hle := hcontr (.ofVert 0) (.ofVert 1)
  rw [Kernel.id_apply, Kernel.id_apply, wassersteinEDist_dirac_dirac one_ne_zero,
    edist_pathGraph3_zero_one, mul_one, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hle
  exact not_lt_of_ge hle hc

/-- For all $n \in \mathbb{N}$, the identity chain on $P_3$ started at $\delta_0$ and $\delta_1$
remains at maximal total variation distance $2$. -/
theorem tvDist_pow_id_dirac_pathGraph3 (n : ℕ) :
    tvDist
      (((Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
          (SimpleGraph.pathGraph 3).WithGraphDist) ^ n : Kernel _ _) ∘ₘ Measure.dirac (.ofVert 0))
      (((Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
          (SimpleGraph.pathGraph 3).WithGraphDist) ^ n : Kernel _ _) ∘ₘ Measure.dirac (.ofVert 1))
      = 2 := by
  have hne : (SimpleGraph.WithGraphDist.ofVert (Γ := SimpleGraph.pathGraph 3) 1) ≠ .ofVert 0 :=
    fun h ↦ by have hv := congrArg SimpleGraph.WithGraphDist.toVert h; norm_num at hv
  rw [← Kernel.one_def, one_pow, Kernel.one_def, Measure.id_comp, Measure.id_comp,
    MeasureTheory.tvDist_dirac_left]
  simp [Measure.real, hne]

/-- The identity chain on $P_3$ fails to mix in total variation from $\delta_0$ and $\delta_1$. -/
theorem not_tendsto_tvDist_pow_id_dirac_pathGraph3 :
    ¬ Tendsto (fun n : ℕ ↦ tvDist
        (((Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
            (SimpleGraph.pathGraph 3).WithGraphDist) ^ n : Kernel _ _) ∘ₘ
          Measure.dirac (.ofVert 0))
        (((Kernel.id : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
            (SimpleGraph.pathGraph 3).WithGraphDist) ^ n : Kernel _ _) ∘ₘ
          Measure.dirac (.ofVert 1)))
      atTop (𝓝 0) := by
  intro htend
  simp only [tvDist_pow_id_dirac_pathGraph3] at htend
  exact absurd (tendsto_nhds_unique htend tendsto_const_nhds) (by norm_num)

/-- Non-vacuity and non-tautology witness on `[Nontrivial]`
`(SimpleGraph.pathGraph 3).WithGraphDist` for `ProbabilityTheory.IsWassersteinContractive`. -/
theorem exists_nontrivial_isWassersteinContractive_and_not :
    Nontrivial (SimpleGraph.pathGraph 3).WithGraphDist ∧
      (∃ κ : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
          (SimpleGraph.pathGraph 3).WithGraphDist,
        IsMarkovKernel κ ∧ IsWassersteinContractive 1 (2⁻¹ : ℝ≥0) κ) ∧
      (∃ κ : Kernel (SimpleGraph.pathGraph 3).WithGraphDist
          (SimpleGraph.pathGraph 3).WithGraphDist,
        IsMarkovKernel κ ∧ ¬ IsWassersteinContractive 1 (2⁻¹ : ℝ≥0) κ) :=
  ⟨inferInstance,
    ⟨pathGraph3DriftKernel, inferInstance, isWassersteinContractive_pathGraph3DriftKernel⟩,
    ⟨Kernel.id, inferInstance,
      not_isWassersteinContractive_id_pathGraph3_of_lt_one (by norm_num)⟩⟩

/-- Non-vacuity and non-tautology witness on `[Nontrivial]`
`(SimpleGraph.pathGraph 3).WithGraphDist` for `ProbabilityTheory.IsGeodesicChain`. -/
theorem exists_nontrivial_isGeodesicChain_and_not :
    Nontrivial (SimpleGraph.pathGraph 3).WithGraphDist ∧
      IsGeodesicChain
        (fun u v : (SimpleGraph.pathGraph 3).WithGraphDist ↦
          (SimpleGraph.pathGraph 3).Adj u.toVert v.toVert)
        (.ofVert 0) (.ofVert 2) 2 ![.ofVert 0, .ofVert 1, .ofVert 2] ∧
      ¬ IsGeodesicChain
        (fun u v : (SimpleGraph.pathGraph 3).WithGraphDist ↦
          (SimpleGraph.pathGraph 3).Adj u.toVert v.toVert)
        (.ofVert 0) (.ofVert 0) 2 ![.ofVert 0, .ofVert 1, .ofVert 0] := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have hed02 : (2 : ℝ≥0∞) ≤
      edist (SimpleGraph.WithGraphDist.ofVert (Γ := SimpleGraph.pathGraph 3) 0) (.ofVert 2) := by
    have hnadj : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
    have hgt := (h01.reachable.trans h12.reachable).one_lt_dist_of_ne_of_not_adj (by decide) hnadj
    have hge2 : (2 : ℝ) ≤ (SimpleGraph.pathGraph 3).realDist 0 2 := by
      rw [SimpleGraph.realDist_def]; exact_mod_cast hgt
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hge2
  refine ⟨inferInstance, ⟨rfl, rfl, fun i ↦ by fin_cases i <;> [exact h01; exact h12], ?_⟩, ?_⟩
  · rw [Fin.sum_univ_two]
    simpa [edist_pathGraph3_zero_one, edist_pathGraph3_one_two, one_add_one_eq_two] using hed02
  · intro hbad
    have hsum := hbad.sum_edist_le
    let c : Fin 3 → (SimpleGraph.pathGraph 3).WithGraphDist := ![.ofVert 0, .ofVert 1, .ofVert 0]
    have h10 : edist (c 1) (c 2) = 1 :=
      (edist_comm (c 1) (c 2)).trans edist_pathGraph3_zero_one
    rw [Fin.sum_univ_two, edist_self, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two] at hsum
    change edist (c 0) (c 1) + edist (c 1) (c 2) ≤ 0 at hsum
    rw [show edist (c 0) (c 1) = 1 from edist_pathGraph3_zero_one, h10] at hsum
    norm_num at hsum

end PathGraph3Witnesses

end ProbabilityTheory

end
