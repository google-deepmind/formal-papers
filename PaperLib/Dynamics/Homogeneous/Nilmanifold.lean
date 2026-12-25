module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.DiscreteLattice
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import TauCeti.Topology.Algebra.Group.Heisenberg.Basic
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Ergodic.MeanErgodic
public import TauCeti.MeasureTheory.Group.Heisenberg.Basic

/-!
# The Real Heisenberg Nilmanifold, Central Circle Fibration, and Auslander–Green–Hahn Dichotomy

Constructs the compact Heisenberg nilmanifold $M_{\mathrm{H}} = H(\mathbb{R})/H(\mathbb{Z})$
over `TauCeti.HeisenbergGroup.intLattice`, its bi-invariant Haar measure and covolume-$1$
probability measure via the Malcev cube, its central circle fibration over
$(\mathbb{R}/\mathbb{Z})^2$, and the Auslander–Green–Hahn five-way dichotomy.

## Main declarations
- `TauCeti.HeisenbergGroup.haarMeasure`, `TauCeti.HeisenbergGroup.HeisenbergNilmanifold`,
  `TauCeti.HeisenbergGroup.malcevCube`, `TauCeti.HeisenbergGroup.nilmanifoldMeasure`,
  `TauCeti.HeisenbergGroup.centralShift`, `TauCeti.HeisenbergGroup.projTorus`,
  `TauCeti.HeisenbergGroup.auslander_green_hahn_tfae`.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Set TopologicalSpace UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise Topology

namespace TauCeti.HeisenbergGroup

section TopologicalInstances
variable {R : Type*} [TopologicalSpace R]

/-- Second-countability passes from `R` to `HeisenbergGroup R` via `homeomorphProd`. -/
instance instSecondCountableTopology [SecondCountableTopology R] :
    SecondCountableTopology (HeisenbergGroup R) := homeomorphProd.isInducing.secondCountableTopology

/-- Local compactness passes from `R` to `HeisenbergGroup R` via `homeomorphProd`. -/
instance instLocallyCompactSpace [LocallyCompactSpace R] :
    LocallyCompactSpace (HeisenbergGroup R) := homeomorphProd.isClosedEmbedding.locallyCompactSpace

/-- Connectedness passes from `R` to `HeisenbergGroup R` via `homeomorphProd`. -/
instance instConnectedSpace [ConnectedSpace R] :
    ConnectedSpace (HeisenbergGroup R) := homeomorphProd.connectedSpace_iff.mpr inferInstance

/-- Polish space structure passes from `R` to `HeisenbergGroup R` via `equivProd`. -/
instance instPolishSpace [PolishSpace R] :
    PolishSpace (HeisenbergGroup R) := Equiv.polishSpace_induced equivProd
end TopologicalInstances

/-- Standard Haar measure $\mu_{\mathrm{H}}$ on $H(\mathbb{R})$ from $\mathbb{R}^3$. -/
noncomputable def haarMeasure : Measure (HeisenbergGroup ℝ) := .map homeomorphProd.symm volume

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.haarMeasure`. -/
lemma haarMeasure_def : haarMeasure = Measure.map homeomorphProd.symm volume := rfl

/-- The compact real Heisenberg nilmanifold $M_{\mathrm{H}} = H(\mathbb{R})/H(\mathbb{Z})$. -/
abbrev HeisenbergNilmanifold : Type := HeisenbergGroup ℝ ⧸ intLattice

/-- The Malcev fundamental cube $\mathcal{F}_{\mathrm{H}} = [0, 1)^3 \subseteq H(\mathbb{R})$. -/
def malcevCube : Set (HeisenbergGroup ℝ) := {g | g.x ∈ Ico 0 1 ∧ g.y ∈ Ico 0 1 ∧ g.z ∈ Ico 0 1}

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.malcevCube`. -/
lemma malcevCube_def : malcevCube = {g | g.x ∈ Ico 0 1 ∧ g.y ∈ Ico 0 1 ∧ g.z ∈ Ico 0 1} := rfl

/-- Membership in `malcevCube` holds iff each coordinate lies in $[0, 1)$. -/
@[simp, grind =] lemma mem_malcevCube_iff {g : HeisenbergGroup ℝ} :
    g ∈ malcevCube ↔ g.x ∈ Ico 0 1 ∧ g.y ∈ Ico 0 1 ∧ g.z ∈ Ico 0 1 := Iff.rfl

/-- Canonical $H(\mathbb{R})$-invariant Borel probability measure on `HeisenbergNilmanifold`,
defined via `QuotientGroup.quotientMeasure intLattice haarMeasure malcevCube`. -/
noncomputable def nilmanifoldMeasure : Measure HeisenbergNilmanifold :=
  QuotientGroup.quotientMeasure intLattice haarMeasure malcevCube

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.nilmanifoldMeasure`. -/
lemma nilmanifoldMeasure_def :
    nilmanifoldMeasure = QuotientGroup.quotientMeasure intLattice haarMeasure malcevCube := rfl

/-- Pushforward representation of `nilmanifoldMeasure` via `haarMeasure.restrict malcevCube`. -/
lemma nilmanifoldMeasure_eq_map :
    nilmanifoldMeasure = Measure.map QuotientGroup.mk (haarMeasure.restrict malcevCube) := by
  rw [nilmanifoldMeasure_def, QuotientGroup.quotientMeasure_def]

/-- The central circle action $R_t(p) = (0, 0, t) \cdot p$ on `HeisenbergNilmanifold`. -/
def centralShift (t : ℝ) (p : HeisenbergNilmanifold) : HeisenbergNilmanifold :=
  (⟨0, 0, t⟩ : HeisenbergGroup ℝ) • p

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.centralShift`. -/
lemma centralShift_def (t : ℝ) (p : HeisenbergNilmanifold) : centralShift t p =
    (⟨0, 0, t⟩ : HeisenbergGroup ℝ) • p := rfl

/-- Explicit formula for `centralShift t` on a coset representative. -/
@[simp, grind =] lemma centralShift_mk (t : ℝ) (g : HeisenbergGroup ℝ) :
    centralShift t (QuotientGroup.mk g) = QuotientGroup.mk ⟨g.x, g.y, t + g.z⟩ := by
  change QuotientGroup.mk ((⟨0, 0, t⟩ : HeisenbergGroup ℝ) * g) = _; congr 1; ext <;> simp

/-- Horizontal coordinates modulo $\mathbb{Z}$ agree on left cosets of `intLattice`. -/
lemma projTorus_aux (g₁ g₂ : HeisenbergGroup ℝ) (h : QuotientGroup.leftRel intLattice g₁ g₂) :
    ![(g₁.x : UnitAddCircle), (g₁.y : UnitAddCircle)] =
      ![(g₂.x : UnitAddCircle), (g₂.y : UnitAddCircle)] := by
  obtain ⟨a, b, _, habc⟩ := mem_intLattice.mp (QuotientGroup.leftRel_apply.mp h)
  have hx := congrArg HeisenbergGroup.x habc; have hy := congrArg HeisenbergGroup.y habc
  simp only [mul_x, inv_x, mul_y, inv_y] at hx hy; ext i
  rw [show g₂.x = g₁.x + a by linarith, show g₂.y = g₁.y + b by linarith]; fin_cases i <;> simp

/-- Abelianization torus map $\pi_{\mathrm{ab}} : M_{\mathrm{H}} \to (\mathbb{R}/\mathbb{Z})^2$. -/
def projTorus : HeisenbergNilmanifold → UnitAddTorus (Fin 2) :=
  Quotient.lift (fun g ↦ ![(g.x : UnitAddCircle), (g.y : UnitAddCircle)]) projTorus_aux

/-- Definitional unfolding of `TauCeti.HeisenbergGroup.projTorus`. -/
lemma projTorus_def (p : HeisenbergNilmanifold) : projTorus p = Quotient.lift
    (fun g ↦ ![(g.x : UnitAddCircle), (g.y : UnitAddCircle)]) projTorus_aux p := rfl

/-- Evaluation of `projTorus` on a coset representative `QuotientGroup.mk g`. -/
@[simp, grind =] lemma projTorus_mk (g : HeisenbergGroup ℝ) :
    projTorus (QuotientGroup.mk g) = ![(g.x : UnitAddCircle), (g.y : UnitAddCircle)] := rfl

private lemma measurePreserving_shear_left (g : HeisenbergGroup ℝ) : MeasurePreserving
    (fun p : ℝ × ℝ × ℝ ↦ (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1)) volume volume :=
  (measurePreserving_add_left volume g.x).prod <|
    MeasurePreserving.skew_product (g := fun y z ↦ g.z + z + g.x * y)
      (measurePreserving_add_left volume g.y)
      ((show Continuous fun p : ℝ × ℝ ↦ g.z + p.2 + g.x * p.1 by fun_prop).measurable)
      (Eventually.of_forall fun y ↦ by
        rw [show (fun z : ℝ ↦ g.z + z + g.x * y) = (fun z ↦ (g.z + g.x * y) + z) by ext; ring]
        exact (measurePreserving_add_left volume (g.z + g.x * y)).map_eq)

private lemma measurePreserving_shear_right (g : HeisenbergGroup ℝ) : MeasurePreserving
    (fun p : ℝ × ℝ × ℝ ↦ (p.1 + g.x, p.2.1 + g.y, p.2.2 + g.z + p.1 * g.y)) volume volume :=
  MeasurePreserving.skew_product (g := fun x (q : ℝ × ℝ) ↦ (q.1 + g.y, q.2 + g.z + x * g.y))
    (measurePreserving_add_right volume g.x)
    ((show Continuous fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 + g.y, p.2.2 + g.z + p.1 * g.y) by
      fun_prop).measurable) (Eventually.of_forall fun x ↦ by
      rw [show (fun q : ℝ × ℝ ↦ (q.1 + g.y, q.2 + g.z + x * g.y)) =
        Prod.map (· + g.y) (· + (g.z + x * g.y)) by ext <;> simp [add_assoc]]
      exact ((measurePreserving_add_right volume g.y).prod
        (measurePreserving_add_right volume (g.z + x * g.y))).map_eq)

/-- Standard Lebesgue pushforward `haarMeasure` is left-invariant on `HeisenbergGroup ℝ`. -/
instance instIsMulLeftInvariantHaarMeasure : IsMulLeftInvariant haarMeasure where
  map_mul_left_eq_self g := by
    rw [haarMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), show ((g * ·) :
        HeisenbergGroup ℝ → HeisenbergGroup ℝ) ∘ homeomorphProd.symm = homeomorphProd.symm ∘
        fun p : ℝ × ℝ × ℝ ↦ (g.x + p.1, g.y + p.2.1, g.z + p.2.2 + g.x * p.2.1) by ext <;> simp,
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_shear_left g).map_eq]

/-- Standard Lebesgue pushforward `haarMeasure` is right-invariant on `HeisenbergGroup ℝ`. -/
instance instIsMulRightInvariantHaarMeasure : IsMulRightInvariant haarMeasure where
  map_mul_right_eq_self g := by
    rw [haarMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), show ((· * g) :
        HeisenbergGroup ℝ → HeisenbergGroup ℝ) ∘ homeomorphProd.symm = homeomorphProd.symm ∘
        fun p : ℝ × ℝ × ℝ ↦ (p.1 + g.x, p.2.1 + g.y, p.2.2 + g.z + p.1 * g.y) by ext <;> simp,
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_shear_right g).map_eq]

/-- `haarMeasure` is a regular Borel measure on `HeisenbergGroup ℝ`. -/
instance instRegularHaarMeasure : Regular haarMeasure := Regular.map homeomorphProd.symm

/-- `haarMeasure` is a Haar measure on `HeisenbergGroup ℝ`. -/
instance instIsHaarMeasureHaarMeasure : IsHaarMeasure haarMeasure where
  lt_top_of_isCompact := (IsFiniteMeasureOnCompacts.map _ homeomorphProd.symm).lt_top_of_isCompact
  open_pos := (homeomorphProd.symm.continuous_toFun.isOpenPosMeasure_map
      homeomorphProd.symm.surjective).open_pos

/-- The integer Heisenberg subgroup `intLattice` is closed in `HeisenbergGroup ℝ`. -/
theorem isClosed_intLattice : IsClosed (intLattice : Set (HeisenbergGroup ℝ)) :=
  Subgroup.isClosed_of_discreteTopology

/-- Typeclass instance recording closedness of `intLattice` in `HeisenbergGroup ℝ`. -/
instance instIsClosedIntLattice : IsClosed (intLattice : Set (HeisenbergGroup ℝ)) :=
  isClosed_intLattice

/-- The Malcev fundamental cube `malcevCube` is Borel measurable in `HeisenbergGroup ℝ`. -/
theorem measurableSet_malcevCube : MeasurableSet malcevCube := by
  rw [show malcevCube = homeomorphProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) by
    ext; simp]
  exact (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)).preimage
    homeomorphProd.continuous.measurable

private lemma floor_neg_eq {r : ℝ} {a : ℤ} (h0 : 0 ≤ r + a) (h1 : r + a < 1) : a = -⌊r⌋ := by
  have h : ⌊r⌋ = -a := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩; omega

private lemma sub_floor_mem_Ico (r : ℝ) : r - (⌊r⌋ : ℝ) ∈ Ico 0 1 :=
  ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩

/-- Every element $g \in H(\mathbb{R})$ admits a unique integer right translate
$g \gamma \in \mathcal{F}_{\mathrm{H}}$ ($\gamma \in H(\mathbb{Z})$) in the Malcev cube. -/
theorem existsUnique_mul_mem_malcevCube (g : HeisenbergGroup ℝ) :
    ∃! γ : intLattice, g * (γ : HeisenbergGroup ℝ) ∈ malcevCube := by
  let m : ℤ := ⌊g.x⌋; let n : ℤ := ⌊g.y⌋; let k : ℤ := -⌊g.z - g.x * (n : ℝ)⌋
  refine ⟨⟨⟨(-m : ℤ), (-n : ℤ), k⟩, mem_intLattice.mpr ⟨-m, -n, k, rfl⟩⟩, ?_, ?_⟩
  · simp only [mem_malcevCube_iff, mul_x, mul_y, mul_z, Int.cast_neg]
    exact ⟨by simpa [sub_eq_add_neg] using sub_floor_mem_Ico g.x,
      by simpa [sub_eq_add_neg] using sub_floor_mem_Ico g.y, by rw [show g.z + ↑k + g.x * -↑n =
        (g.z - g.x * ↑n) - ↑⌊g.z - g.x * ↑n⌋ by push_cast [k]; ring]; exact sub_floor_mem_Ico _⟩
  · rintro ⟨_, hγ'⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
    obtain ⟨a, b, c, rfl⟩ := mem_intLattice.mp hγ'
    obtain rfl : a = -m := floor_neg_eq hx0 hx1; obtain rfl : b = -n := floor_neg_eq hy0 hy1
    obtain rfl : c = k := floor_neg_eq (by simp only [mul_z] at hz0; push_cast at hz0 ⊢; linarith)
      (by simp only [mul_z] at hz1; push_cast at hz1 ⊢; linarith); rfl

/-- The Malcev cube `malcevCube` is a measurable fundamental domain for `intLattice.op`. -/
theorem isFundamentalDomain_op_malcevCube :
    IsFundamentalDomain intLattice.op malcevCube haarMeasure := by
  refine IsFundamentalDomain.mk' measurableSet_malcevCube.nullMeasurableSet fun g ↦ ?_
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_mul_mem_malcevCube g
  refine ⟨⟨MulOpposite.op (γ : HeisenbergGroup ℝ), γ.property⟩, hγ, fun ⟨γ', hγ'⟩ hmem ↦ ?_⟩
  ext; exact congrArg (fun u : intLattice ↦ MulOpposite.op (u : HeisenbergGroup ℝ))
    (huniq ⟨MulOpposite.unop γ', hγ'⟩ hmem)

private theorem isFundamentalDomain_left_malcevCube :
    IsFundamentalDomain intLattice malcevCube haarMeasure := by
  refine IsFundamentalDomain.mk' measurableSet_malcevCube.nullMeasurableSet fun g ↦ ?_
  let m : ℤ := ⌊g.x⌋; let n : ℤ := ⌊g.y⌋; let k : ℤ := -⌊g.z - (m : ℝ) * g.y⌋
  refine ⟨⟨⟨(-m : ℤ), (-n : ℤ), k⟩, mem_intLattice.mpr ⟨-m, -n, k, rfl⟩⟩, ?_, ?_⟩
  · change (⟨(-m : ℤ), (-n : ℤ), k⟩ : HeisenbergGroup ℝ) * g ∈ malcevCube
    simp only [mem_malcevCube_iff, mul_x, mul_y, mul_z, Int.cast_neg]
    exact ⟨by rw [show -↑m + g.x = g.x - ↑⌊g.x⌋ by ring]; exact sub_floor_mem_Ico _,
      by rw [show -↑n + g.y = g.y - ↑⌊g.y⌋ by ring]; exact sub_floor_mem_Ico _,
      by rw [show ↑k + g.z + -↑m * g.y = (g.z - ↑m * g.y) - ↑⌊g.z - ↑m * g.y⌋ by
        push_cast [k]; ring]; exact sub_floor_mem_Ico _⟩
  · rintro ⟨_, hγ'⟩ hmem; obtain ⟨a, b, c, rfl⟩ := mem_intLattice.mp hγ'
    change (⟨a, b, c⟩ : HeisenbergGroup ℝ) * g ∈ malcevCube at hmem
    simp only [mem_malcevCube_iff, mul_x, mul_y, mul_z, mem_Ico] at hmem
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩ := hmem
    obtain rfl : a = -m := floor_neg_eq (by linarith) (by linarith)
    obtain rfl : b = -n := floor_neg_eq (by linarith) (by linarith)
    obtain rfl : c = k := floor_neg_eq (by push_cast at hz0 ⊢; linarith)
      (by push_cast at hz1 ⊢; linarith); rfl

/-- The Malcev fundamental cube has Haar measure $1$. -/
theorem haarMeasure_malcevCube : haarMeasure malcevCube = 1 := by
  rw [haarMeasure_def, Measure.map_apply homeomorphProd.symm.continuous.measurable
    measurableSet_malcevCube, show homeomorphProd.symm ⁻¹' malcevCube =
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 by ext; simp,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul, one_mul]

/-- The compact cube $[0, 1]^3 \subseteq H(\mathbb{R})$ surjects onto `HeisenbergNilmanifold`. -/
theorem image_mk_closedMalcevCube :
    (QuotientGroup.mk : HeisenbergGroup ℝ → HeisenbergNilmanifold) ''
      {g | g.x ∈ Icc 0 1 ∧ g.y ∈ Icc 0 1 ∧ g.z ∈ Icc 0 1} = univ := by
  ext p; simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨γ, hγ, -⟩ := existsUnique_mul_mem_malcevCube g
  exact ⟨g * (γ : HeisenbergGroup ℝ), ⟨Ico_subset_Icc_self hγ.1,
    Ico_subset_Icc_self hγ.2.1, Ico_subset_Icc_self hγ.2.2⟩, QuotientGroup.eq.mpr (by simp)⟩

/-- `HeisenbergNilmanifold` is a compact topological space. -/
instance instCompactSpaceHeisenbergNilmanifold : CompactSpace HeisenbergNilmanifold := by
  have hK : IsCompact {g : HeisenbergGroup ℝ | g.x ∈ Icc 0 1 ∧ g.y ∈ Icc 0 1 ∧ g.z ∈ Icc 0 1} := by
    rw [show {g : HeisenbergGroup ℝ | g.x ∈ Icc 0 1 ∧ g.y ∈ Icc 0 1 ∧ g.z ∈ Icc 0 1} =
        homeomorphProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) by
      ext; simp only [mem_ofPred_eq, mem_preimage, homeomorphProd_apply, mem_prod, mem_Icc]]
    exact homeomorphProd.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact ⟨image_mk_closedMalcevCube ▸ hK.image QuotientGroup.continuous_mk⟩

/-- `HeisenbergNilmanifold` is a connected topological space. -/
instance instConnectedSpaceHeisenbergNilmanifold :
    ConnectedSpace HeisenbergNilmanifold := Quotient.instConnectedSpace

/-- `HeisenbergNilmanifold` is nontrivial. -/
instance instNontrivialHeisenbergNilmanifold : Nontrivial HeisenbergNilmanifold := by
  refine ⟨QuotientGroup.mk 1, QuotientGroup.mk ⟨(2 : ℝ)⁻¹, 0, 0⟩, fun h ↦ ?_⟩
  obtain ⟨a, _, _, habc⟩ := mem_intLattice.mp (QuotientGroup.eq.mp h)
  have hx : (2 : ℝ)⁻¹ = (a : ℝ) := by simpa using congrArg HeisenbergGroup.x habc
  have : (1 : ℤ) = 2 * a := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (a : ℝ))
  omega

/-- `HeisenbergNilmanifold` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceHeisenbergNilmanifold : T2Space HeisenbergNilmanifold := inferInstance

/-- `HeisenbergNilmanifold` has a second-countable topology. -/
instance instSecondCountableTopologyHeisenbergNilmanifold :
    SecondCountableTopology HeisenbergNilmanifold := QuotientGroup.instSecondCountableTopology _

/-- `HeisenbergNilmanifold` is metrizable. -/
instance instMetrizableSpaceHeisenbergNilmanifold :
    MetrizableSpace HeisenbergNilmanifold := inferInstance

/-- The quotient measurable space on `HeisenbergNilmanifold` is its Borel $\sigma$-algebra. -/
instance instBorelSpaceHeisenbergNilmanifold : BorelSpace HeisenbergNilmanifold :=
  CosetSpace.borelSpace

/-- The integer Heisenberg subgroup `intLattice` is a cocompact lattice in `HeisenbergGroup ℝ`. -/
theorem isCocompactLattice_intLattice : intLattice.IsCocompactLattice :=
  (Subgroup.isCocompactLattice_iff intLattice).mpr ⟨inferInstance, inferInstance⟩

private instance instSMulInvariantMeasureOpIntLattice :
    SMulInvariantMeasure intLattice.op (HeisenbergGroup ℝ) haarMeasure :=
  ⟨fun γ s _ ↦ measure_preimage_mul_right haarMeasure (MulOpposite.unop (γ : _)) s⟩

private instance instCountableOpIntLattice : Countable intLattice.op :=
  Function.Injective.countable (f := fun γ : intLattice.op ↦
    (⟨MulOpposite.unop (γ : (HeisenbergGroup ℝ)ᵐᵒᵖ), γ.property⟩ : intLattice))
    fun _ _ h ↦ by ext; exact MulOpposite.unop_injective (congrArg Subtype.val h)

/-- Right-action covolume of `intLattice.op` on `(HeisenbergGroup ℝ, haarMeasure)` equals $1$. -/
theorem covolume_op_intLattice : covolume intLattice.op (HeisenbergGroup ℝ) haarMeasure = 1 :=
  (isFundamentalDomain_op_malcevCube.covolume_eq_volume haarMeasure).trans haarMeasure_malcevCube

/-- Left-action covolume of `intLattice` on `(HeisenbergGroup ℝ, haarMeasure)` equals $1$. -/
theorem covolume_intLattice_left : covolume intLattice (HeisenbergGroup ℝ) haarMeasure = 1 :=
  (isFundamentalDomain_left_malcevCube.covolume_eq_volume haarMeasure).trans haarMeasure_malcevCube

/-- `intLattice` is a finite-covolume measure lattice in `(HeisenbergGroup ℝ, haarMeasure)`. -/
theorem isMeasureLattice_intLattice : intLattice.IsMeasureLattice haarMeasure :=
  (Subgroup.isMeasureLattice_iff intLattice haarMeasure).mpr ⟨inferInstance, inferInstance, ⟨_,
    isFundamentalDomain_left_malcevCube⟩, covolume_intLattice_left ▸ one_ne_zero,
    covolume_intLattice_left ▸ ENNReal.one_ne_top⟩

/-- `nilmanifoldMeasure` is a probability measure on `HeisenbergNilmanifold`. -/
instance instIsProbabilityMeasureNilmanifoldMeasure : IsProbabilityMeasure nilmanifoldMeasure :=
  ⟨by rw [nilmanifoldMeasure_def, QuotientGroup.quotientMeasure_univ, haarMeasure_malcevCube]⟩

/-- `nilmanifoldMeasure` is invariant under left translation by `HeisenbergGroup ℝ`. -/
instance instSMulInvariantMeasureNilmanifoldMeasure :
    SMulInvariantMeasure (HeisenbergGroup ℝ) HeisenbergNilmanifold nilmanifoldMeasure :=
  QuotientGroup.smulInvariantMeasure_quotientMeasure isFundamentalDomain_op_malcevCube

/-- `nilmanifoldMeasure` is positive on every nonempty open subset of `HeisenbergNilmanifold`. -/
instance instIsOpenPosMeasureNilmanifoldMeasure : nilmanifoldMeasure.IsOpenPosMeasure :=
  QuotientGroup.isOpenPosMeasure_quotientMeasure isFundamentalDomain_op_malcevCube

/-- The abelianization projection `projTorus` is continuous. -/
@[fun_prop] theorem continuous_projTorus : Continuous projTorus :=
  (QuotientGroup.isQuotientMap_mk intLattice).continuous_iff.mpr <| continuous_pi fun i ↦ by
    fin_cases i <;> [exact QuotientAddGroup.continuous_mk.comp continuous_x;
      exact QuotientAddGroup.continuous_mk.comp continuous_y]

/-- The abelianization projection `projTorus` is an open map. -/
theorem isOpenMap_projTorus : IsOpenMap projTorus := by
  refine QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.mpr ?_; let e : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun q ↦ ![q.1, q.2], invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ by simp, right_inv := fun f ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
      continuous_invFun := by fun_prop }
  rw [show projTorus ∘ (QuotientGroup.mk : HeisenbergGroup ℝ → HeisenbergNilmanifold) =
      torusMk ∘ e ∘ Prod.map id Prod.fst ∘ homeomorphProd by ext g i; fin_cases i <;> simp [e]]
  exact isOpenQuotientMap_torusMk.isOpenMap.comp <|
    e.isOpenMap.comp ((IsOpenMap.id.prodMap isOpenMap_fst).comp homeomorphProd.isOpenMap)

/-- The abelianization projection `projTorus` is surjective onto `UnitAddTorus (Fin 2)`. -/
theorem surjective_projTorus : Surjective projTorus := fun z ↦
  let ⟨v, hv⟩ := surjective_torusMk z
  ⟨QuotientGroup.mk ⟨v 0, v 1, 0⟩, by ext i; fin_cases i <;> simpa using congr_fun hv _⟩

/-- `projTorus` is invariant under the central circle action `centralShift`. -/
@[simp] theorem projTorus_centralShift (t : ℝ) (p : HeisenbergNilmanifold) :
    projTorus (centralShift t p) = projTorus p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p; rw [centralShift_mk, projTorus_mk, projTorus_mk]

/-- `projTorus` is equivariant with respect to left translation by $g \in H(\mathbb{R})$ and
horizontal torus addition on `UnitAddTorus (Fin 2)`. -/
@[simp] theorem projTorus_smul (g : HeisenbergGroup ℝ) (p : HeisenbergNilmanifold) :
    projTorus (g • p) = ![(g.x : UnitAddCircle), (g.y : UnitAddCircle)] + projTorus p := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective p; change projTorus (QuotientGroup.mk (g * h)) = _
  rw [projTorus_mk, projTorus_mk]; ext i; fin_cases i <;> simp [QuotientAddGroup.mk_add]

/-- Pushing forward `nilmanifoldMeasure` along `projTorus` yields `volume` on `UnitAddTorus`. -/
theorem measurePreserving_projTorus : MeasurePreserving projTorus nilmanifoldMeasure volume := by
  have hm2 : Measurable (homeomorphProd.symm : ℝ × ℝ × ℝ → HeisenbergGroup ℝ) := by fun_prop
  refine ⟨by fun_prop, ?_⟩; rw [nilmanifoldMeasure_eq_map, show haarMeasure.restrict malcevCube =
      Measure.map homeomorphProd.symm (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico 0 1 ×ˢ Ico 0 1)) by
    ext s hs; rw [Measure.restrict_apply hs, haarMeasure_def, Measure.map_apply hm2
      (hs.inter measurableSet_malcevCube), Measure.map_apply hm2 hs, Measure.restrict_apply
      (hm2 hs), preimage_inter, show homeomorphProd.symm ⁻¹' malcevCube =
      Ico (0 : ℝ) 1 ×ˢ Ico 0 1 ×ˢ Ico 0 1 by ext; simp],
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hm2]
  set μI : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1); have : IsProbabilityMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  have hf1 : MeasurePreserving (fun x : ℝ ↦ (x : UnitAddCircle)) μI AddCircle.haarAddCircle := by
    refine ⟨QuotientAddGroup.continuous_mk.measurable, ?_⟩
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hmp
    change Measure.map (fun x : ℝ ↦ (x : UnitAddCircle)) (volume.restrict (Ico 0 1)) = _
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hmp.map_eq
  rw [show (volume : Measure (ℝ × ℝ × ℝ)).restrict
        (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = μI.prod (μI.prod μI) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict, Measure.volume_eq_prod,
        Measure.prod_restrict], TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
    show (projTorus ∘ (QuotientGroup.mk : HeisenbergGroup ℝ → HeisenbergNilmanifold)) ∘
      homeomorphProd.symm = (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm ∘
        Prod.map (fun x : ℝ ↦ (x : UnitAddCircle)) (fun q : ℝ × ℝ ↦ (q.1 : UnitAddCircle)) by
      ext p i; fin_cases i <;> simp]
  exact ((measurePreserving_finTwoArrow (AddCircle.haarAddCircle : Measure UnitAddCircle)).symm.comp
    (hf1.prod (hf1.comp (measurePreserving_fst (μ := μI) (ν := μI))))).map_eq

/-- Two points on `HeisenbergNilmanifold` have equal `projTorus` image iff they lie in the same
`centralShift` fiber. -/
theorem projTorus_eq_iff_exists_centralShift {p q : HeisenbergNilmanifold} :
    projTorus p = projTorus q ↔ ∃ t : ℝ, centralShift t p = q := by
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ by rw [← ht, projTorus_centralShift]⟩
  obtain ⟨m, hm⟩ := torusMk_eq_iff.mp (show torusMk ![g₁.x, g₁.y] = torusMk ![g₂.x, g₂.y] by
    ext i; have hi := congr_fun h i; fin_cases i <;> simpa using hi)
  have hx : g₂.x = g₁.x + m 0 := by simpa using congr_fun hm 0
  have hy : g₂.y = g₁.y + m 1 := by simpa using congr_fun hm 1
  refine ⟨g₂.z - g₁.z - g₁.x * m 1, ?_⟩; rw [centralShift_mk]
  exact QuotientGroup.eq.mpr (mem_intLattice.mpr ⟨m 0, m 1, 0,
    by ext <;> [simp [hx]; simp [hy]; (simp [hy]; ring)]⟩)

/-- `centralShift t` fixes `p : HeisenbergNilmanifold` if and only if $t \in \mathbb{Z}$. -/
theorem centralShift_eq_self_iff {t : ℝ} {p : HeisenbergNilmanifold} :
    centralShift t p = p ↔ ∃ k : ℤ, t = k := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rw [centralShift_mk, QuotientGroup.eq, mem_intLattice]
  refine ⟨fun ⟨_, _, c, habc⟩ ↦ ⟨-c, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨0, 0, -k, by
    ext <;> [simp; simp; (simp [hk]; ring)]⟩⟩
  have hz := congrArg HeisenbergGroup.z habc
  simp only [mul_z, inv_z, inv_x] at hz; push_cast; linarith

/-- Explicit integer linear relation criterion for `UnitAddTorus.IsNonResonantModZ ![α, β]`. -/
theorem isNonResonantModZ_pair_iff {α β : ℝ} : IsNonResonantModZ ![α, β] ↔
    ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → ¬ ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = k := by
  rw [isNonResonantModZ_iff]; refine ⟨fun h m n hmn ⟨k, hk⟩ ↦ h ![m, n] (fun h0 ↦
    hmn.elim (fun hm ↦ hm (congr_fun h0 0)) (fun hn ↦ hn (congr_fun h0 1))) k
      (by simpa [Fin.sum_univ_two] using hk), fun h γ hγ k hk ↦ ?_⟩
  have hmn : γ 0 ≠ 0 ∨ γ 1 ≠ 0 := by by_contra! hc; exact hγ (by ext i; fin_cases i <;> simp [hc])
  exact h (γ 0) (γ 1) hmn ⟨k, by simpa [Fin.sum_univ_two] using hk⟩

private lemma iterate_smul_nilmanifold (g : HeisenbergGroup ℝ) (r : ℕ) (p : HeisenbergNilmanifold) :
    ((g • · : HeisenbergNilmanifold → HeisenbergNilmanifold)^[r]) p = (g ^ r) • p := by
  induction r generalizing p with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', ih, ← mul_smul, ← pow_succ']

/-- Minimality of `(g • ·)` on `HeisenbergNilmanifold` iff every forward orbit is dense. -/
theorem isMinimalSubset_univ_smul_iff_forall_dense_orbit {g : HeisenbergGroup ℝ} :
    Dynamics.IsMinimalSubset (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold) univ ↔
      ∀ p : HeisenbergNilmanifold, Dense (range fun r : ℕ ↦ (g ^ r) • p) := by
  rw [Dynamics.isMinimalSubset_univ_iff (continuous_const_smul g),
    and_iff_right (inferInstance : Nonempty HeisenbergNilmanifold)]
  exact forall_congr' fun _ ↦ by simp_rw [iterate_smul_nilmanifold]

section SpectralHelpers
open Finset
private lemma central_comm (t : ℝ) (g : HeisenbergGroup ℝ) :
    (⟨0, 0, t⟩ : HeisenbergGroup ℝ) * g = g * ⟨0, 0, t⟩ := by ext <;> simp [add_comm]

private lemma centralShift_smul_comm (t : ℝ) (g : HeisenbergGroup ℝ) (p : HeisenbergNilmanifold) :
    centralShift t (g • p) = g • centralShift t p := by
  rw [centralShift_def, centralShift_def, ← mul_smul, ← mul_smul, central_comm]

private lemma centralShift_zero (p : HeisenbergNilmanifold) : centralShift 0 p = p := by
  rw [centralShift_def, show (⟨0, 0, 0⟩ : HeisenbergGroup ℝ) = 1 from rfl, one_smul]

private lemma centralShift_add (s t : ℝ) (p : HeisenbergNilmanifold) :
    centralShift (s + t) p = centralShift s (centralShift t p) := by
  rw [centralShift_def, centralShift_def, centralShift_def,
    show (⟨0, 0, s + t⟩ : HeisenbergGroup ℝ) = ⟨0, 0, s⟩ * ⟨0, 0, t⟩ by ext <;> simp, mul_smul]

private def circleShift (u : UnitAddCircle) (p : HeisenbergNilmanifold) : HeisenbergNilmanifold :=
  Quotient.liftOn u (fun t : ℝ ↦ centralShift t p) fun t₁ t₂ h ↦ by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h)
    have ht : t₂ = (m : ℝ) + t₁ := by simp only [zsmul_one] at hm; linarith
    rw [ht, centralShift_add, centralShift_eq_self_iff.mpr ⟨m, rfl⟩]

private lemma circleShift_coe (t : ℝ) (p : HeisenbergNilmanifold) :
    circleShift (t : UnitAddCircle) p = centralShift t p := rfl

private lemma circleShift_zero (p : HeisenbergNilmanifold) :
    circleShift 0 p = p := centralShift_zero p

private lemma circleShift_add (u v : UnitAddCircle) (p : HeisenbergNilmanifold) :
    circleShift (u + v) p = circleShift u (circleShift v p) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [← QuotientAddGroup.mk_add]; exact centralShift_add s t p

private lemma continuous_uncurry_circleShift : Continuous (uncurry circleShift) := by
  refine (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr ?_
  have hc1 : Continuous (fun q : ℝ × HeisenbergNilmanifold ↦ (⟨0, 0, q.1⟩ : HeisenbergGroup ℝ)) :=
    continuous_iff.mpr ⟨continuous_const, continuous_const, continuous_fst⟩
  exact Continuous.smul hc1 continuous_snd

private noncomputable def vertModeSet (k : ℤ) : Set C(HeisenbergNilmanifold, ℂ) :=
  {F | ∀ t p, F (centralShift t p) = AddCircle.fourier k (t : UnitAddCircle) * F p}

private noncomputable def vertProj (k : ℤ) (F : C(HeisenbergNilmanifold, ℂ)) :
    C(HeisenbergNilmanifold, ℂ) :=
  ⟨fun p ↦ ∫ u : UnitAddCircle,
      AddCircle.fourier (-k) u • F (circleShift u p) ∂AddCircle.haarAddCircle, by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := AddCircle.haarAddCircle) (((AddCircle.fourier (-k)).continuous.comp continuous_snd).smul
        (F.continuous_toFun.comp
          (continuous_uncurry_circleShift.comp (continuous_snd.prodMk continuous_fst))))
      isCompact_univ⟩

private lemma vertProj_mem_vertModeSet (k : ℤ) (F : C(HeisenbergNilmanifold, ℂ)) :
    vertProj k F ∈ vertModeSet k := fun t p ↦ by
  simp only [vertProj, ← circleShift_coe]; set s : UnitAddCircle := (t : UnitAddCircle)
  have hmp : MeasurePreserving (Homeomorph.addRight s).toMeasurableEquiv
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
      (measurePreserving_add_right (volume : Measure UnitAddCircle) s)
  have hint' : ∫ u : UnitAddCircle,
        AddCircle.fourier (-k) u • F (circleShift (u + s) p) ∂AddCircle.haarAddCircle =
      ∫ u : UnitAddCircle,
        AddCircle.fourier (-k) (u - s) • F (circleShift u p) ∂AddCircle.haarAddCircle :=
    Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ by
      change AddCircle.fourier (-k) u • F (circleShift (u + s) p) =
        AddCircle.fourier (-k) ((u + s) - s) • F (circleShift (u + s) p)
      rw [add_sub_cancel_right]))
      (hmp.integral_comp'
        (g := fun u ↦ AddCircle.fourier (-k) (u - s) • F (circleShift u p)))
  change (∫ u, AddCircle.fourier (-k) u • F (circleShift u (circleShift s p))
      ∂AddCircle.haarAddCircle) =
    AddCircle.fourier k s *
      ∫ u, AddCircle.fourier (-k) u • F (circleShift u p) ∂AddCircle.haarAddCircle
  simp_rw [← circleShift_add]; rw [hint', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hf : AddCircle.fourier (-k) (u - s) = AddCircle.fourier (-k) u * AddCircle.fourier k s := by
    rw [sub_eq_add_neg, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← AddCircle.fourier_apply, smul_neg, neg_smul, neg_neg, ← AddCircle.fourier_apply]
  simp only [smul_eq_mul, hf]; ring

private noncomputable def vertSpan : Submodule ℂ C(HeisenbergNilmanifold, ℂ) :=
  .span ℂ (⋃ k : ℤ, vertModeSet k)

private lemma dense_vertSpan : Dense (vertSpan : Set C(HeisenbergNilmanifold, ℂ)) := by
  have h1 : (1 : C(HeisenbergNilmanifold, ℂ)) ∈ vertSpan :=
    Submodule.subset_span (mem_iUnion.mpr ⟨0, fun _ _ ↦ by simp⟩)
  let A : StarSubalgebra ℂ C(HeisenbergNilmanifold, ℂ) :=
    { carrier := vertSpan, one_mem' := h1, add_mem' := vertSpan.add_mem,
      zero_mem' := vertSpan.zero_mem,
      algebraMap_mem' := fun c ↦ Algebra.algebraMap_eq_smul_one (A := C(HeisenbergNilmanifold, ℂ))
        c ▸ vertSpan.smul_mem c h1,
      mul_mem' := fun {F₁ F₂} hF₁ hF₂ ↦ by
        induction hF₁, hF₂ using Submodule.span_induction₂ with
        | mem_mem f₁ f₂ hf₁ hf₂ =>
          obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hf₁; obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hf₂
          exact Submodule.subset_span (mem_iUnion.mpr ⟨k₁ + k₂, fun t p ↦ by
            simp only [mul_apply, hk₁ t p, hk₂ t p, AddCircle.fourier_add]; ring⟩)
        | zero_left | zero_right => simp [vertSpan]
        | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact vertSpan.add_mem a b
        | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact vertSpan.add_mem a b
        | smul_left r _ _ _ _ a => rw [smul_mul_assoc]; exact vertSpan.smul_mem r a
        | smul_right r _ _ _ _ a => rw [mul_smul_comm]; exact vertSpan.smul_mem r a,
      star_mem' := fun {F} hF ↦ by
        induction hF using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨k, hk⟩ := mem_iUnion.mp hf; refine Submodule.subset_span (mem_iUnion.mpr ⟨-k, ?_⟩)
          intro t p
          change conj (f (centralShift t p)) = AddCircle.fourier (-k) ↑t * conj (f p)
          rw [hk t p, map_mul, ← AddCircle.fourier_neg]
        | zero => simp [vertSpan]
        | add _ _ _ _ a b => rw [star_add]; exact vertSpan.add_mem a b
        | smul c _ _ a => rw [star_smul]; exact vertSpan.smul_mem (star c) a }
  have hA : A.topologicalClosure = ⊤ := by
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      fun p₁ p₂ hne ↦ ?_
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p₁)) (isClosed_singleton (x := p₂)) (disjoint_singleton.mpr hne)
    let F : C(HeisenbergNilmanifold, ℂ) :=
        ⟨fun q ↦ (f q : ℂ), Complex.continuous_ofReal.comp f.continuous_toFun⟩
    have hF_ne : F p₁ ≠ F p₂ := by simp [F, hf0 (mem_singleton p₁), hf1 (mem_singleton p₂)]
    by_contra! hsep
    have hc_orb (p : HeisenbergNilmanifold) : Continuous fun u ↦ F (circleShift u p) :=
      F.continuous_toFun.comp (continuous_uncurry_circleShift.comp
          (continuous_id.prodMk continuous_const))
    let G : C(UnitAddCircle, ℂ) := ⟨fun u ↦ F (circleShift u p₁) - F (circleShift u p₂),
      (hc_orb p₁).sub (hc_orb p₂)⟩
    have hG_coeff : ∀ k : ℤ, AddCircle.fourierCoeff (⇑G) k = 0 := fun k ↦ by
      have hi (p : HeisenbergNilmanifold) :
          Integrable (fun u : UnitAddCircle ↦ F (circleShift u p)) AddCircle.haarAddCircle :=
        (hc_orb p).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [show (⇑G : UnitAddCircle → ℂ) =
            (fun u ↦ F (circleShift u p₁)) + (-(fun u ↦ F (circleShift u p₂))) by
          ext u; simp [G, sub_eq_add_neg], AddCircle.fourierCoeff_add (hi p₁) (hi p₂).neg,
        Pi.add_apply, show AddCircle.fourierCoeff (-(fun u ↦ F (circleShift u p₂))) k =
          -AddCircle.fourierCoeff (fun u ↦ F (circleShift u p₂)) k by
          simpa using AddCircle.fourierCoeff_const_smul (fun u ↦ F (circleShift u p₂)) (-1 : ℂ) k,
        ← sub_eq_add_neg, sub_eq_zero]
      exact hsep _ ⟨vertProj k F,
        Submodule.subset_span (mem_iUnion.mpr ⟨k, vertProj_mem_vertModeSet k F⟩), rfl⟩
    have h0 := congrArg (fun g : C(UnitAddCircle, ℂ) ↦ g 0)
      ((ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero G).mpr hG_coeff)
    change F (circleShift 0 p₁) - F (circleShift 0 p₂) = 0 at h0
    rw [circleShift_zero, circleShift_zero, sub_eq_zero] at h0; exact hF_ne h0
  exact fun F ↦ show F ∈ A.topologicalClosure by rw [hA]; trivial

private lemma measurePreserving_smul_nilmanifold (g : HeisenbergGroup ℝ) :
    MeasurePreserving (g • ·) nilmanifoldMeasure nilmanifoldMeasure := measurePreserving_smul g _

private lemma secondCountableTopology_L2 : SecondCountableTopology (Lp ℂ 2 nilmanifoldMeasure) := by
  have : nilmanifoldMeasure.WeaklyRegular :=
    have : Regular nilmanifoldMeasure := inferInstance; inferInstance
  have : SeparableSpace (Lp ℂ 2 nilmanifoldMeasure) :=
    (ContinuousMap.toLp_denseRange ℂ nilmanifoldMeasure ℂ (p := 2) (by simp)).separableSpace
      (ContinuousLinearMap.continuous _)
  exact UniformSpace.secondCountable_of_separable _

private noncomputable def koopmanLI (g : HeisenbergGroup ℝ) :
    Lp ℂ 2 nilmanifoldMeasure →ₗᵢ[ℂ] Lp ℂ 2 nilmanifoldMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (g • ·) (measurePreserving_smul_nilmanifold g)

private lemma koopmanLI_mul (g₁ g₂ : HeisenbergGroup ℝ) (Φ : Lp ℂ 2 nilmanifoldMeasure) :
    koopmanLI g₂ (koopmanLI g₁ Φ) = koopmanLI (g₁ * g₂) Φ := by
  apply Lp.ext; have h1 : koopmanLI g₂ (koopmanLI g₁ Φ) =ᵐ[nilmanifoldMeasure]
      (koopmanLI g₁ Φ : HeisenbergNilmanifold → ℂ) ∘ (g₂ • ·) := by
    simpa [koopmanLI] using
      Lp.coeFn_compMeasurePreserving (koopmanLI g₁ Φ) (measurePreserving_smul_nilmanifold g₂)
  have h2 := (measurePreserving_smul_nilmanifold g₂).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving Φ (measurePreserving_smul_nilmanifold g₁))
  have h3 := Lp.coeFn_compMeasurePreserving Φ (measurePreserving_smul_nilmanifold (g₁ * g₂))
  exact (h1.trans h2).trans (Filter.EventuallyEq.trans
    (Eventually.of_forall fun _ ↦ by simp [Function.comp_apply, mul_smul]) h3.symm)

private lemma koopmanLI_iterate (g : HeisenbergGroup ℝ) (h : ℕ) (Φ : Lp ℂ 2 nilmanifoldMeasure) :
    (((koopmanLI g).toContinuousLinearMap :
      Lp ℂ 2 nilmanifoldMeasure →L[ℂ] Lp ℂ 2 nilmanifoldMeasure)^[h]) Φ = koopmanLI (g ^ h) Φ := by
  induction h with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]; apply Lp.ext; symm
    exact (Lp.coeFn_compMeasurePreserving Φ (measurePreserving_smul_nilmanifold 1)).trans
      (Eventually.of_forall fun _ ↦ by simp)
  | succ h ih => rw [Function.iterate_succ_apply', ih, LinearIsometry.coe_toContinuousLinearMap,
      koopmanLI_mul, ← pow_succ]

private lemma coeFn_koopmanLI_toLp (g : HeisenbergGroup ℝ) (F : C(HeisenbergNilmanifold, ℂ)) :
    koopmanLI g (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F) =ᵐ[nilmanifoldMeasure]
      fun q ↦ F (g • q) := by
  simpa [koopmanLI, Function.comp_def] using
    (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F)
      (measurePreserving_smul_nilmanifold g)).trans
    ((measurePreserving_smul_nilmanifold g).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp nilmanifoldMeasure (p := 2) (𝕜 := ℂ) F))

private lemma inner_koopmanLI_toLp (g : HeisenbergGroup ℝ) (h₁ h₂ : ℕ)
    (F : C(HeisenbergNilmanifold, ℂ)) :
    ⟪koopmanLI (g ^ h₁) (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F),
      koopmanLI (g ^ h₂) (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F)⟫_ℂ =
      ∫ q, conj (F ((g ^ h₁) • q)) * F ((g ^ h₂) • q) ∂nilmanifoldMeasure := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_koopmanLI_toLp (g ^ h₁) F, coeFn_koopmanLI_toLp (g ^ h₂) F] with q hq1 hq2
  simp [RCLike.inner_apply, hq1, hq2, mul_comm]

private noncomputable def l2VertSpace (k : ℤ) : Submodule ℂ (Lp ℂ 2 nilmanifoldMeasure) :=
  { carrier := {Φ | ∀ t : ℝ, koopmanLI ⟨0, 0, t⟩ Φ = AddCircle.fourier k (t : UnitAddCircle) • Φ}
    add_mem' := fun hΦ hΨ t ↦ by rw [map_add, hΦ t, hΨ t, smul_add]
    zero_mem' := fun _ ↦ by simp, smul_mem' := fun _ _ hΦ t ↦ by rw [map_smul, hΦ t, smul_comm] }

private lemma isClosed_l2VertSpace (k : ℤ) :
    IsClosed (l2VertSpace k : Set (Lp ℂ 2 nilmanifoldMeasure)) := by
  rw [show (l2VertSpace k : Set _) = ⋂ t : ℝ, {Φ | (koopmanLI ⟨0, 0, t⟩).toContinuousLinearMap Φ =
      AddCircle.fourier k (t : UnitAddCircle) • Φ} by ext; simp [l2VertSpace]]
  exact isClosed_iInter fun _ ↦ isClosed_eq (ContinuousLinearMap.continuous _) (by fun_prop)

private lemma koopmanLI_mem_l2VertSpace (g : HeisenbergGroup ℝ) {k : ℤ}
    {Φ : Lp ℂ 2 nilmanifoldMeasure} (hΦ : Φ ∈ l2VertSpace k) : koopmanLI g Φ ∈ l2VertSpace k :=
  fun t ↦ by rw [koopmanLI_mul, ← central_comm, ← koopmanLI_mul, hΦ t, map_smul]

private lemma toLp_mem_l2VertSpace {k : ℤ} {F : C(HeisenbergNilmanifold, ℂ)}
    (hF : F ∈ vertModeSet k) : ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F ∈ l2VertSpace k :=
  fun t ↦ Lp.ext <| (coeFn_koopmanLI_toLp ⟨0, 0, t⟩ F).trans <| by
    filter_upwards [ContinuousMap.coeFn_toLp nilmanifoldMeasure (p := 2) (𝕜 := ℂ) F,
      Lp.coeFn_smul (AddCircle.fourier k (t : UnitAddCircle))
        (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F)]
      with p hp2 hp3; rw [hp3, Pi.smul_apply, hp2, smul_eq_mul, ← centralShift_def, hF t p]

private lemma eq_zero_of_uncountable_orthogonal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SecondCountableTopology H] [Uncountable ι] (v : ι → H) {r : ℝ}
    (hr : 0 ≤ r) (hnorm : ∀ i, ‖v i‖ = r)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) : r = 0 := by
  by_contra hr_ne; have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr_ne)
  have hdist : ∀ i j, i ≠ j → r ≤ dist (v i) (v j) := fun i j hij ↦ by
    rw [dist_eq_norm]; have hsq : ‖v i - v j‖ ^ 2 = 2 * r ^ 2 := by
      rw [@norm_sub_sq ℂ, horth hij, map_zero, mul_zero, sub_zero, hnorm i, hnorm j]; ring
    exact le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  exact not_countable <| Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (r / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball (by linarith [hdist i j hij]))
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (half_pos hr_pos)⟩)

private lemma conj_mul_fourier (k : ℤ) (u : UnitAddCircle) :
    conj (AddCircle.fourier k u) * AddCircle.fourier k u = 1 := by
  simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddCircle.fourier_apply]

private lemma fourier_one_injOn_Ico {θ₁ θ₂ : Ico (0 : ℝ) 1}
    (heq : AddCircle.fourier 1 ((θ₁ : ℝ) : UnitAddCircle) =
      AddCircle.fourier 1 ((θ₂ : ℝ) : UnitAddCircle)) :
    θ₁ = θ₂ := by
  have h1 : AddCircle.fourier 1 (((θ₁ : ℝ) - (θ₂ : ℝ) : ℝ) : UnitAddCircle) = 1 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_add_neg, AddCircle.fourier_apply, one_zsmul,
      AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_neg, Circle.coe_inv,
      ← AddCircle.fourier_one, ← AddCircle.fourier_one, heq]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one (conj_mul_fourier 1 _))
  rw [AddCircle.fourier_coe_apply, Complex.exp_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
  have hdiff : (θ₁ : ℝ) - (θ₂ : ℝ) = m := Complex.ofReal_inj.mp <|
    mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
      (by simpa [div_one, mul_comm, mul_left_comm, mul_assoc] using hm)
  have hθ1 := Set.mem_Ico.mp θ₁.property; have hθ2 := Set.mem_Ico.mp θ₂.property
  have hm0 : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < m),
    by exact_mod_cast (by linarith : (m : ℝ) < 1)⟩
  obtain rfl : m = 0 := by omega
  exact Subtype.ext (by simp at hdiff; linarith)

private lemma l2VertSpace_fixed_eq_zero {g : HeisenbergGroup ℝ} (hg_ne : g.x ≠ 0 ∨ g.y ≠ 0)
    {k : ℤ} (hk : k ≠ 0) {Φ : Lp ℂ 2 nilmanifoldMeasure} (hΦ_vert : Φ ∈ l2VertSpace k)
    (hΦ_fix : koopmanLI g Φ = Φ) : Φ = 0 := by
  have : SecondCountableTopology (Lp ℂ 2 nilmanifoldMeasure) := secondCountableTopology_L2
  have : Uncountable (Ico (0 : ℝ) 1) := not_countable_iff.mp fun hc ↦ by
    linarith [Cardinal.Real.Ico_countable_iff.mp (Set.countable_coe_iff.mpr hc)]
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let s_elem : Ico (0 : ℝ) 1 → HeisenbergGroup ℝ := fun θ ↦
    if g.x ≠ 0 then ⟨0, -((θ : ℝ) / ((k : ℝ) * g.x)), 0⟩ else ⟨(θ : ℝ) / ((k : ℝ) * g.y), 0, 0⟩
  have hs_comm : ∀ θ : Ico (0 : ℝ) 1,
      (k : ℝ) * (g.y * (s_elem θ).x - g.x * (s_elem θ).y) = (θ : ℝ) := fun θ ↦ by
    dsimp only [s_elem]; split_ifs with hx
    · simp only [mul_zero, zero_sub, mul_neg, neg_neg]; field_simp [hk_real, hx]
    · push Not at hx; have hy : g.y ≠ 0 := hg_ne.resolve_left (by simp [hx])
      simp only [hx, zero_mul, sub_zero]; field_simp [hk_real, hy]
  let v : Ico (0 : ℝ) 1 → Lp ℂ 2 nilmanifoldMeasure := fun θ ↦ koopmanLI (s_elem θ) Φ
  have hv_eig : ∀ θ : Ico (0 : ℝ) 1,
      koopmanLI g (v θ) = AddCircle.fourier 1 ((θ : ℝ) : UnitAddCircle) • v θ := fun θ ↦ by
    let s := s_elem θ; let δ : ℝ := g.y * s.x - g.x * s.y
    have hmul : s * g = (⟨0, 0, δ⟩ : HeisenbergGroup ℝ) * g * s := by ext <;> simp [δ] <;> ring
    rw [show koopmanLI g (v θ) = koopmanLI (s * g) Φ from koopmanLI_mul s g Φ, hmul,
      ← koopmanLI_mul, ← koopmanLI_mul, hΦ_vert δ, map_smul, hΦ_fix, map_smul,
      AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul, ← QuotientAddGroup.mk_zsmul,
      zsmul_eq_mul, hs_comm θ]
  have hv_orth : Pairwise fun θ₁ θ₂ ↦ ⟪v θ₁, v θ₂⟫_ℂ = 0 := fun θ₁ θ₂ hne ↦ by
    have hiso := (koopmanLI g).inner_map_map (v θ₁) (v θ₂)
    rw [hv_eig θ₁, hv_eig θ₂, inner_smul_left, inner_smul_right, ← mul_assoc] at hiso
    have hprod_ne : conj (AddCircle.fourier 1 ((θ₁ : ℝ) : UnitAddCircle)) *
        AddCircle.fourier 1 ((θ₂ : ℝ) : UnitAddCircle) ≠ 1 := fun hp1 ↦
      hne <| fourier_one_injOn_Ico <| by
        have hn1 := conj_mul_fourier 1 ((θ₁ : ℝ) : UnitAddCircle)
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hn1) (hn1.trans hp1.symm)
    exact (mul_eq_zero.mp (by linear_combination hiso :
      (conj (AddCircle.fourier 1 ((θ₁ : ℝ) : UnitAddCircle)) *
        AddCircle.fourier 1 ((θ₂ : ℝ) : UnitAddCircle) - 1) * ⟪v θ₁, v θ₂⟫_ℂ = 0)).resolve_left
        (sub_ne_zero.mpr hprod_ne)
  exact norm_eq_zero.mp <| eq_zero_of_uncountable_orthogonal v (norm_nonneg Φ)
    (fun θ ↦ (koopmanLI (s_elem θ)).norm_map Φ) hv_orth

private lemma integral_vertMode_ne_zero {k : ℤ} (hk : k ≠ 0) {F : C(HeisenbergNilmanifold, ℂ)}
    (hF : F ∈ vertModeSet k) : ∫ q, F q ∂nilmanifoldMeasure = 0 := by
  let t₀ : ℝ := (1 : ℝ) / 2 / (k : ℝ)
  have hint : ∫ q, F (centralShift t₀ q) ∂nilmanifoldMeasure = ∫ q, F q ∂nilmanifoldMeasure := by
    have hmap := integral_map (continuous_const_smul (⟨0, 0, t₀⟩ : HeisenbergGroup ℝ)).aemeasurable
      F.continuous.aestronglyMeasurable (μ := nilmanifoldMeasure)
    rwa [(measurePreserving_smul_nilmanifold ⟨0, 0, t₀⟩).map_eq, eq_comm] at hmap
  have heig : AddCircle.fourier k (t₀ : UnitAddCircle) = -1 := by
    have h0 := AddCircle.fourier_add_half_inv_index (T := 1) hk zero_lt_one (0 : UnitAddCircle)
    rw [zero_add, AddCircle.fourier_coe_apply, show @AddCircle.fourier 1 k 0 = 1 by
      rw [← QuotientAddGroup.mk_zero, AddCircle.fourier_coe_apply]; simp] at h0
    simpa [t₀] using h0
  rw [show (fun q ↦ F (centralShift t₀ q)) = fun q ↦ -F q by
    ext q; rw [hF t₀ q, heig, neg_one_mul], integral_neg] at hint
  exact (mul_eq_zero.mp (by linear_combination hint.symm :
    (2 : ℂ) * ∫ q, F q ∂nilmanifoldMeasure = 0)).resolve_left two_ne_zero

private lemma tendsto_cesaro_vertMode_zero {g : HeisenbergGroup ℝ}
    (hg : IsNonResonantModZ ![g.x, g.y]) {F : C(HeisenbergNilmanifold, ℂ)}
    (hF : F ∈ vertModeSet 0) (p : HeisenbergNilmanifold) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ r ∈ range N, F ((g ^ r) • p))
      atTop (𝓝 (∫ q, F q ∂nilmanifoldMeasure)) := by
  have hfac : FactorsThrough (⇑F) projTorus := fun q₁ q₂ hq ↦ by
    obtain ⟨t, rfl⟩ := projTorus_eq_iff_exists_centralShift.mp hq; simpa using (hF t q₁).symm
  have hquot : Topology.IsQuotientMap projTorus :=
    (IsOpenQuotientMap.mk surjective_projTorus continuous_projTorus
      isOpenMap_projTorus).isQuotientMap
  let Ft : C(UnitAddTorus (Fin 2), ℂ) := hquot.lift (f := ⟨projTorus, continuous_projTorus⟩) F hfac
  have hFt_comp : ∀ q, Ft (projTorus q) = F q := fun q ↦
    DFunLike.congr_fun (hquot.lift_comp (f := ⟨projTorus, continuous_projTorus⟩) F hfac) q
  rw [← show ∫ y : UnitAddTorus (Fin 2), Ft y = ∫ q, F q ∂nilmanifoldMeasure by
    rw [← measurePreserving_projTorus.map_eq,
      integral_map continuous_projTorus.aemeasurable Ft.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hFt_comp)]
  have horb : ∀ r : ℕ, projTorus ((g ^ r) • p) = projTorus p + r • torusMk ![g.x, g.y] := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_smul, projTorus_smul, ih, succ_nsmul]
      ext i; fin_cases i <;> simp [add_assoc, add_comm]
  exact (tendsto_cesaro_add_nsmul_continuousMap_complex_of_isNonResonantModZ hg (projTorus p)
    Ft).congr fun N ↦ congrArg ((N : ℂ)⁻¹ * ·) (sum_congr rfl fun r _ ↦ by
      rw [← hFt_comp ((g ^ r) • p), horb r])

private lemma tendsto_cesaro_corr_vertMode {g : HeisenbergGroup ℝ}
    (hg : IsNonResonantModZ ![g.x, g.y]) {k : ℤ} {F : C(HeisenbergNilmanifold, ℂ)}
    (hF : F ∈ vertModeSet k) (p : HeisenbergNilmanifold) (h₁ h₂ : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ r ∈ range N,
      conj (F ((g ^ (r + h₁)) • p)) * F ((g ^ (r + h₂)) • p))
      atTop (𝓝 ⟪koopmanLI (g ^ h₁) (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F),
        koopmanLI (g ^ h₂) (ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F)⟫_ℂ) := by
  let Ψ : C(HeisenbergNilmanifold, ℂ) := ⟨fun q ↦ conj (F ((g ^ h₁) • q)) * F ((g ^ h₂) • q),
    (Complex.continuous_conj.comp (F.continuous_toFun.comp (continuous_const_smul _))).mul
      (F.continuous_toFun.comp (continuous_const_smul _))⟩
  have hΨ_zero : Ψ ∈ vertModeSet 0 := fun t q ↦ by
    simp only [Ψ, ContinuousMap.coe_mk, AddCircle.fourier_zero]
    rw [← centralShift_smul_comm, ← centralShift_smul_comm, hF t _, hF t _, map_mul]
    linear_combination (conj (F ((g ^ h₁) • q)) * F ((g ^ h₂) • q)) *
      conj_mul_fourier k (t : UnitAddCircle)
  rw [inner_koopmanLI_toLp]; refine (tendsto_cesaro_vertMode_zero hg hΨ_zero p).congr fun N ↦
    congrArg ((N : ℂ)⁻¹ * ·) (sum_congr rfl fun r _ ↦ ?_)
  simp only [Ψ, ContinuousMap.coe_mk, pow_add, mul_smul, add_comm r]

private lemma van_der_corput_cesaro_eq_zero {u : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ r, ‖u r‖ ≤ M)
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ c : ℝ, c < ε ^ 2 ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r ∈ range N,
        ‖(H : ℂ)⁻¹ * ∑ h ∈ range H, u (r + h)‖ ^ 2) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ r ∈ range N, u r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨H, hH1, c, hc_lt, hN_tendsto⟩ := hlim (ε / 2) (half_pos hε)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hH_ne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hN_tendsto).2 ((ε / 2) ^ 2) hc_lt)
  have htend0 : Tendsto (fun N : ℕ ↦ (H : ℝ) * M * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((H : ℝ) * M)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <| htend0.eventually (gt_mem_nhds (half_pos hε))
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hshift : ∀ h : ℕ, ‖∑ r ∈ range N, (u r - u (r + h))‖ ≤ 2 * (h : ℝ) * M := fun h ↦ by
    induction h with
    | zero => simp
    | succ h ih =>
      have hstep (M₀ : ℕ) : ∑ r ∈ range M₀, (u (r + h) - u (r + (h + 1))) = u h - u (M₀ + h) := by
        induction M₀ with
        | zero => simp
        | succ K ihK => rw [sum_range_succ, ihK, show K + (h + 1) = K + 1 + h by omega]; ring
      rw [show (∑ r ∈ range N, (u r - u (r + (h + 1)))) = ∑ r ∈ range N, ((u r - u (r + h)) +
          (u (r + h) - u (r + (h + 1)))) from sum_congr rfl fun _ _ ↦ by ring,
        sum_add_distrib, hstep N, Nat.cast_succ]
      exact ((norm_add_le _ _).trans (add_le_add ih ((norm_sub_le _ _).trans
        (add_le_add (hu h) (hu (N + h)))))).trans_eq (by ring)
  have hdecomp : (N : ℂ)⁻¹ * (∑ r ∈ range N, u r) =
      (N : ℂ)⁻¹ * (H : ℂ)⁻¹ * (∑ h ∈ range H, ∑ r ∈ range N, (u r - u (r + h))) +
      (N : ℂ)⁻¹ * (∑ r ∈ range N, (H : ℂ)⁻¹ * ∑ h ∈ range H, u (r + h)) := by
    rw [show (∑ h ∈ range H, ∑ r ∈ range N, (u r - u (r + h))) = (H : ℂ) * (∑ r ∈ range N, u r) -
      ∑ r ∈ range N, ∑ h ∈ range H, u (r + h) by rw [Finset.sum_comm]; simp [sum_sub_distrib,
        mul_sum], ← mul_sum]; field_simp [hH_ne]; ring
  have hbnd1 : ‖(N : ℂ)⁻¹ * (H : ℂ)⁻¹ *
      (∑ h ∈ range H, ∑ r ∈ range N, (u r - u (r + h)))‖ < ε / 2 := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    have hsum_h : ‖∑ h ∈ range H, ∑ r ∈ range N, (u r - u (r + h))‖ ≤ (H : ℝ) ^ 2 * M := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun h _ ↦ hshift h).trans ?_)
      rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ hM
      clear hshift hdecomp hN₁ hN₂ htend0 hN_tendsto hH_pos hH_ne hH1; induction H with
      | zero => simp
      | succ K ihK => rw [sum_range_succ, Nat.cast_succ]; nlinarith
    refine ((mul_le_mul_of_nonneg_left hsum_h (by positivity)).trans_eq
      (by field_simp [hH_pos.ne'])).trans_lt (hN₂ N (by omega))
  have hbnd2 : ‖(N : ℂ)⁻¹ * ∑ r ∈ range N, (H : ℂ)⁻¹ * ∑ h ∈ range H, u (r + h)‖ < ε / 2 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    set a : ℕ → ℝ := fun r ↦ ‖(H : ℂ)⁻¹ * ∑ h ∈ range H, u (r + h)‖
    have hsq : (∑ r ∈ range N, a r) ^ 2 ≤ (N : ℝ) * ∑ r ∈ range N, a r ^ 2 := by
      simpa using _root_.sq_sum_le_card_mul_sum_sq (s := range N) (f := a)
    have hcs : ((N : ℝ)⁻¹ * ∑ r ∈ range N, a r) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ r ∈ range N, a r ^ 2 :=
      (((show _ = (N : ℝ)⁻¹ ^ 2 * (∑ r ∈ range N, a r) ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by field_simp [hN_pos.ne']))
    have hlt_sq := hcs.trans_lt (hN₁ N (by omega))
    have hlt_avg : (N : ℝ)⁻¹ * ∑ r ∈ range N, a r < ε / 2 := by
      nlinarith [show 0 ≤ (N : ℝ)⁻¹ * ∑ r ∈ range N, a r from
        mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_lt hlt_avg
  rw [dist_zero_right, hdecomp]; exact (norm_add_le _ _).trans_lt (by linarith)

private lemma norm_sq_sum_eq_re_sum_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {H : ℕ} (w : ℕ → E) :
    ‖(H : ℂ)⁻¹ • ∑ h ∈ range H, w h‖ ^ 2 = RCLike.re (((H : ℂ)⁻¹ * conj ((H : ℂ)⁻¹)) *
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, ⟪w h₁, w h₂⟫_ℂ) := by
  rw [@norm_sq_eq_re_inner ℂ, inner_smul_left, inner_smul_right, sum_inner,
    show (∑ h₁ ∈ range H, ⟪w h₁, ∑ h₂ ∈ range H, w h₂⟫_ℂ) =
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, ⟪w h₁, w h₂⟫_ℂ from sum_congr rfl fun _ _ ↦ inner_sum _ _ _,
    ← mul_assoc, mul_comm (conj ((H : ℂ)⁻¹))]

private lemma tendsto_cesaro_vertMode_ne_zero {g : HeisenbergGroup ℝ}
    (hg : IsNonResonantModZ ![g.x, g.y]) {k : ℤ} (hk : k ≠ 0)
    {F : C(HeisenbergNilmanifold, ℂ)} (hF : F ∈ vertModeSet k) (p : HeisenbergNilmanifold) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ r ∈ range N, F ((g ^ r) • p))
      atTop (𝓝 (∫ q, F q ∂nilmanifoldMeasure)) := by
  rw [integral_vertMode_ne_zero hk hF]; have hg_ne : g.x ≠ 0 ∨ g.y ≠ 0 := by
    by_contra! hc; exact not_isNonResonantModZ_zero
      ((show (![g.x, g.y] : Fin 2 → ℝ) = 0 by ext i; fin_cases i <;> simp [hc]) ▸ hg)
  let Φ : Lp ℂ 2 nilmanifoldMeasure := ContinuousMap.toLp 2 nilmanifoldMeasure ℂ F
  let mp := measurePreserving_smul_nilmanifold g
  have hmet := TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) (g • ·) mp Φ
  have hproj_mem : TauCeti.Probability.metProjection (𝕜 := ℂ) (g • ·) mp Φ ∈ l2VertSpace k := by
    refine (isClosed_l2VertSpace k).mem_of_tendsto hmet (Eventually.of_forall fun H ↦ ?_)
    rw [birkhoffAverage, birkhoffSum]
    refine (l2VertSpace k).smul_mem _ ((l2VertSpace k).sum_mem fun h _ ↦ ?_)
    change (((koopmanLI g).toContinuousLinearMap)^[h]) Φ ∈ l2VertSpace k
    rw [koopmanLI_iterate]; exact koopmanLI_mem_l2VertSpace (g ^ h) (toLp_mem_l2VertSpace hF)
  have hproj_fix : koopmanLI g (TauCeti.Probability.metProjection (𝕜 := ℂ) (g • ·) mp Φ) =
      TauCeti.Probability.metProjection (𝕜 := ℂ) (g • ·) mp Φ := by
    have hm := TauCeti.Probability.metProjection_mem_fixedSpace (𝕜 := ℂ) (g • ·) mp Φ
    rw [TauCeti.Probability.mem_fixedSpace_iff] at hm; simpa [koopmanLI, mp] using hm
  rw [l2VertSpace_fixed_eq_zero hg_ne hk hproj_mem hproj_fix] at hmet
  have hmet_zero : Tendsto (fun H : ℕ ↦ ‖(H : ℂ)⁻¹ • ∑ h ∈ range H, koopmanLI (g ^ h) Φ‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm := (continuous_pow 2).continuousAt.tendsto.comp hmet.norm
    simp only [norm_zero, zero_pow two_ne_zero] at hnorm
    exact hnorm.congr fun H ↦ congrArg (fun x ↦ ‖x‖ ^ 2)
      (congrArg ((H : ℂ)⁻¹ • ·) (sum_congr rfl fun h _ ↦ koopmanLI_iterate g h Φ))
  refine van_der_corput_cesaro_eq_zero (norm_nonneg F) (fun _ ↦ F.norm_coe_le_norm _) fun ε hε ↦ ?_
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hmet_zero.eventually (gt_mem_nhds (pow_pos hε 2)))
  let H := max H₀ 1
  refine ⟨H, le_max_right _ _, ‖(H : ℂ)⁻¹ • ∑ h ∈ range H, koopmanLI (g ^ h) Φ‖ ^ 2,
    hH₀ H (le_max_left _ _), ?_⟩
  rw [norm_sq_sum_eq_re_sum_inner]; have hfs : ∀ (s : Finset ℕ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ),
      (∀ i ∈ s, Tendsto (a i) atTop (𝓝 (b i))) →
      Tendsto (fun N ↦ ∑ i ∈ s, a i N) atTop (𝓝 (∑ i ∈ s, b i)) := fun s a b hab ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simpa [Finset.sum_insert hi] using
        (hab i (mem_insert_self i s)).add (ih fun j hj ↦ hab j (mem_insert_of_mem hj))
  have hsum_tendsto := (hfs (range H) _ _ fun h₁ _ ↦ hfs (range H) _ _ fun h₂ _ ↦
    tendsto_cesaro_corr_vertMode hg hF p h₁ h₂).const_mul ((H : ℂ)⁻¹ * conj ((H : ℂ)⁻¹))
  refine (Complex.continuous_re.continuousAt.tendsto.comp hsum_tendsto).congr fun N ↦ ?_
  simp only [Function.comp_apply]; let term : ℕ → ℕ → ℕ → ℂ := fun r h₁ h₂ ↦
    conj (F ((g ^ (r + h₁)) • p)) * F ((g ^ (r + h₂)) • p)
  have hpull_N : ((H : ℂ)⁻¹ * conj ((H : ℂ)⁻¹)) *
      (∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (N : ℂ)⁻¹ * ∑ r ∈ range N, term r h₁ h₂) =
      (N : ℂ)⁻¹ * ∑ r ∈ range N, ((H : ℂ)⁻¹ * conj ((H : ℂ)⁻¹)) *
        ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, term r h₁ h₂ := by
    have h1 : (∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (N : ℂ)⁻¹ * ∑ r ∈ range N, term r h₁ h₂) =
        ∑ h₁ ∈ range H, (N : ℂ)⁻¹ * ∑ r ∈ range N, ∑ h₂ ∈ range H, term r h₁ h₂ :=
      sum_congr rfl fun _ _ ↦ by rw [← mul_sum, Finset.sum_comm]
    rw [h1, ← mul_sum, Finset.sum_comm, mul_left_comm, ← mul_sum]
  rw [hpull_N, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg ((N : ℝ)⁻¹ * ·) (sum_congr rfl fun r _ ↦ ?_)
  simpa [term, smul_eq_mul, RCLike.inner_apply, mul_comm] using
    (norm_sq_sum_eq_re_sum_inner (H := H) (fun h ↦ F ((g ^ (r + h)) • p))).symm

private lemma tendsto_cesaro_vertSpan {g : HeisenbergGroup ℝ} (hg : IsNonResonantModZ ![g.x, g.y])
    {F : C(HeisenbergNilmanifold, ℂ)} (hF : F ∈ vertSpan) (p : HeisenbergNilmanifold) : Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ r ∈ range N, F ((g ^ r) • p))
      atTop (𝓝 (∫ q, F q ∂nilmanifoldMeasure)) := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk⟩ := mem_iUnion.mp hf; rcases eq_or_ne k 0 with rfl | hk0
    · exact tendsto_cesaro_vertMode_zero hg hk p
    · exact tendsto_cesaro_vertMode_ne_zero hg hk0 hk p
  | zero => simp
  | add f₁ f₂ _ _ ih1 ih2 =>
    rw [show (∫ q, (f₁ + f₂) q ∂nilmanifoldMeasure) = _ + _ from integral_add
      (f₁.continuous_toFun.integrable_of_hasCompactSupport (.of_compactSpace _))
      (f₂.continuous_toFun.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact (ih1.add ih2).congr fun _ ↦ by simp [sum_add_distrib, mul_add]
  | smul c f _ ih =>
    rw [show (∫ q, (c • f) q ∂nilmanifoldMeasure) = c * _ from integral_const_mul c _]
    exact (ih.const_mul c).congr fun _ ↦ by simp [← mul_sum, mul_left_comm]

private lemma isStrictlyErgodic_smul_of_isNonResonantModZ {g : HeisenbergGroup ℝ}
    (hg : IsNonResonantModZ ![g.x, g.y]) :
    IsStrictlyErgodic (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold) := by
  have hcont : Continuous (g • · : _ → HeisenbergNilmanifold) := continuous_const_smul g
  let reMap (F : C(HeisenbergNilmanifold, ℂ)) : C(HeisenbergNilmanifold, ℝ) :=
    ⟨fun q ↦ (F q).re, Complex.continuous_re.comp F.continuous_toFun⟩
  have hD : Dense (reMap '' (vertSpan : Set C(HeisenbergNilmanifold, ℂ))) := fun f ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      let Fc : C(HeisenbergNilmanifold, ℂ) :=
          ⟨fun q ↦ f q, Complex.continuous_ofReal.comp f.continuous_toFun⟩
      obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp (dense_vertSpan Fc) ε hε
      refine ⟨reMap P, ⟨P, hP, rfl⟩, ?_⟩; rw [dist_eq_norm] at hdist ⊢
      refine ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun q ↦ ?_).trans_lt hdist
      simpa [reMap, Fc, Real.norm_eq_abs] using (Complex.abs_re_le_norm (Fc q - P q)).trans
        ((Fc - P).norm_coe_le_norm q)
  have hue : IsUniquelyErgodic (g • · : _ → HeisenbergNilmanifold) :=
    (isUniquelyErgodic_iff_exists_dense_tendsto_birkhoffAverage hcont).mpr ⟨_, hD, by
      rintro _ ⟨P, hP, rfl⟩; refine ⟨(∫ q, P q ∂nilmanifoldMeasure).re, fun p ↦ ?_⟩
      refine (Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_cesaro_vertSpan hg hP p)).congr fun N ↦ ?_
      simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul, reMap,
        ContinuousMap.coe_mk, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
      exact congrArg ((N : ℝ)⁻¹ * ·) (sum_congr rfl fun r _ ↦ by rw [iterate_smul_nilmanifold])⟩
  exact (isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure hcont).mpr
    ⟨hue, hue.eq_uniqueErgodicMeasure (measurePreserving_smul g nilmanifoldMeasure)
      inferInstance ▸ inferInstance⟩

private lemma not_ergodic_minimal_of_resonant {g : HeisenbergGroup ℝ}
    (hres : ¬ IsNonResonantModZ ![g.x, g.y]) : ¬ Ergodic (g • ·) nilmanifoldMeasure ∧
      ¬ Dynamics.IsMinimalSubset (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold) univ := by
  rw [isNonResonantModZ_iff_mFourier_torusMk_ne_one] at hres; push Not at hres
  obtain ⟨k, hk_ne, hk_eq⟩ := hres
  let χ : C(HeisenbergNilmanifold, ℂ) := (mFourier k).comp ⟨projTorus, continuous_projTorus⟩
  have hχ_inv (p : HeisenbergNilmanifold) : χ (g • p) = χ p := by
    change mFourier k (projTorus (g • p)) = mFourier k (projTorus p)
    rw [projTorus_smul, show (![(g.x : UnitAddCircle), (g.y : UnitAddCircle)] : UnitAddTorus _) =
      torusMk ![g.x, g.y] by ext i; fin_cases i <;> rfl, mFourier_apply_add, hk_eq, one_mul]
  have hχ_int : ∫ p, χ p ∂nilmanifoldMeasure = 0 := by
    have hmap := integral_map continuous_projTorus.aemeasurable
      (mFourier k).continuous.aestronglyMeasurable (μ := nilmanifoldMeasure)
    rw [measurePreserving_projTorus.map_eq] at hmap
    change ∫ p, mFourier k (projTorus p) ∂nilmanifoldMeasure = 0
    rw [← hmap, TauCeti.UnitAddTorus.integral_mFourier]; simp [hk_ne]
  refine ⟨fun herg ↦ ?_, fun hmin ↦ ?_⟩
  · obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae χ.continuous.aestronglyMeasurable
      (Eventually.of_forall hχ_inv)
    have hc0 : c = 0 := by
      have hc' : (⇑χ : HeisenbergNilmanifold → ℂ) =ᵐ[nilmanifoldMeasure] fun _ ↦ c := hc
      simpa [integral_congr_ae hc', integral_const] using hχ_int
    obtain ⟨p₀, hp₀⟩ := hc.exists; have hn := UnitAddTorus.norm_mFourier_apply k (projTorus p₀)
    change ‖χ p₀‖ = 1 at hn; rw [hp₀, Function.const_apply, hc0, norm_zero] at hn
    exact zero_ne_one hn
  · have hK := hmin.eq_of_subset (subset_univ {p | χ p = 1}) ⟨QuotientGroup.mk 1, by
      change mFourier k (projTorus (QuotientGroup.mk 1)) = 1
      rw [show projTorus (QuotientGroup.mk 1) = 0 by ext i; fin_cases i <;> simp]; simp [mFourier]⟩
      (isClosed_eq χ.continuous_toFun continuous_const) fun p hp ↦ (hχ_inv p).trans hp
    have h1 : ∀ p, χ p = 1 := eq_univ_iff_forall.mp hK
    exact zero_ne_one (hχ_int.symm.trans (by simp [h1]))
end SpectralHelpers

/-- **Auslander–Green–Hahn five-way ergodicity dichotomy on the Heisenberg nilmanifold**:
for any $g \in H(\mathbb{R})$, left translation `(g • ·)` on `HeisenbergNilmanifold` has equivalent:
(1) `IsNonResonantModZ ![g.x, g.y]`, (2) `Ergodic (g • ·) nilmanifoldMeasure`, (3) unique
ergodicity, (4) strict ergodicity, and (5) topological minimality on `univ`. -/
theorem auslander_green_hahn_tfae (g : HeisenbergGroup ℝ) : List.TFAE
    [IsNonResonantModZ ![g.x, g.y], Ergodic (g • ·) nilmanifoldMeasure,
      IsUniquelyErgodic (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold),
      IsStrictlyErgodic (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold),
      Dynamics.IsMinimalSubset (g • · : HeisenbergNilmanifold → HeisenbergNilmanifold) univ] := by
  tfae_have 1 → 4 := isStrictlyErgodic_smul_of_isNonResonantModZ
  tfae_have 4 → 3 := fun h ↦ h.isUniquelyErgodic
  tfae_have 3 → 2 := fun h ↦ h.ergodic_of_measurePreserving (measurePreserving_smul g _)
  tfae_have 2 → 1 := fun h ↦ by by_contra h0; exact (not_ergodic_minimal_of_resonant h0).1 h
  tfae_have 4 → 5 := fun h ↦ h.isMinimalSubset_univ
  tfae_have 5 → 1 := fun h ↦ by by_contra h0; exact (not_ergodic_minimal_of_resonant h0).2 h
  tfae_finish

/-- `(g • ·)` is ergodic for `nilmanifoldMeasure` iff `![g.x, g.y]` is non-resonant. -/
theorem ergodic_smul_iff_isNonResonantModZ {g : HeisenbergGroup ℝ} : Ergodic (g • ·)
    nilmanifoldMeasure ↔ IsNonResonantModZ ![g.x, g.y] := (auslander_green_hahn_tfae g).out 2 1

/-- `(g • ·)` is uniquely ergodic iff `![g.x, g.y]` is non-resonant modulo $\mathbb{Z}^2$. -/
theorem isUniquelyErgodic_smul_iff_isNonResonantModZ {g : HeisenbergGroup ℝ} : IsUniquelyErgodic
    (g • · : _ → HeisenbergNilmanifold) ↔ IsNonResonantModZ ![g.x, g.y] :=
  (auslander_green_hahn_tfae g).out 3 1

/-- `(g • ·)` is strictly ergodic iff `![g.x, g.y]` is non-resonant modulo $\mathbb{Z}^2$. -/
theorem isStrictlyErgodic_smul_iff_isNonResonantModZ {g : HeisenbergGroup ℝ} : IsStrictlyErgodic
    (g • · : _ → HeisenbergNilmanifold) ↔ IsNonResonantModZ ![g.x, g.y] :=
  (auslander_green_hahn_tfae g).out 4 1

/-- `(g • ·)` is minimal on `univ` iff `![g.x, g.y]` is non-resonant modulo $\mathbb{Z}^2$. -/
theorem isMinimalSubset_univ_smul_iff_isNonResonantModZ {g : HeisenbergGroup ℝ} :
    Dynamics.IsMinimalSubset (g • · : _ → HeisenbergNilmanifold) univ ↔
      IsNonResonantModZ ![g.x, g.y] := (auslander_green_hahn_tfae g).out 5 1

/-- Ergodicity of `(g • ·)` for `nilmanifoldMeasure` is equivalent to unique ergodicity. -/
theorem ergodic_smul_iff_isUniquelyErgodic {g : HeisenbergGroup ℝ} : Ergodic (g • ·)
    nilmanifoldMeasure ↔ IsUniquelyErgodic (g • · : _ → HeisenbergNilmanifold) :=
  (auslander_green_hahn_tfae g).out 2 3

/-- Ergodicity of `(g • ·)` for `nilmanifoldMeasure` is equivalent to strict ergodicity. -/
theorem ergodic_smul_iff_isStrictlyErgodic {g : HeisenbergGroup ℝ} : Ergodic (g • ·)
    nilmanifoldMeasure ↔ IsStrictlyErgodic (g • · : _ → HeisenbergNilmanifold) :=
  (auslander_green_hahn_tfae g).out 2 4

/-- Ergodicity of `(g • ·)` for `nilmanifoldMeasure` is equivalent to topological minimality. -/
theorem ergodic_smul_iff_isMinimalSubset_univ {g : HeisenbergGroup ℝ} : Ergodic (g • ·)
    nilmanifoldMeasure ↔ Dynamics.IsMinimalSubset (g • · : _ → HeisenbergNilmanifold) univ :=
  (auslander_green_hahn_tfae g).out 2 5

/-- Unique ergodicity of `(g • ·)` on `HeisenbergNilmanifold` is equivalent to strict ergodicity. -/
theorem isUniquelyErgodic_smul_iff_isStrictlyErgodic {g : HeisenbergGroup ℝ} : IsUniquelyErgodic
    (g • · : _ → HeisenbergNilmanifold) ↔ IsStrictlyErgodic (g • · : _ → HeisenbergNilmanifold) :=
  (auslander_green_hahn_tfae g).out 3 4

/-- Unique ergodicity of `(g • ·)` on `HeisenbergNilmanifold` is equivalent to minimality. -/
theorem isUniquelyErgodic_smul_iff_isMinimalSubset_univ {g : HeisenbergGroup ℝ} :
    IsUniquelyErgodic (g • · : _ → HeisenbergNilmanifold) ↔
      Dynamics.IsMinimalSubset (g • · : _ → HeisenbergNilmanifold) univ :=
  (auslander_green_hahn_tfae g).out 3 5

/-- Strict ergodicity of `(g • ·)` on `HeisenbergNilmanifold` is equivalent to minimality. -/
theorem isStrictlyErgodic_smul_iff_isMinimalSubset_univ {g : HeisenbergGroup ℝ} :
    IsStrictlyErgodic (g • · : _ → HeisenbergNilmanifold) ↔
      Dynamics.IsMinimalSubset (g • · : _ → HeisenbergNilmanifold) univ :=
  (auslander_green_hahn_tfae g).out 4 5

/-- When `(g • ·)` is uniquely ergodic, its unique invariant measure is `nilmanifoldMeasure`. -/
theorem uniqueErgodicMeasure_smul {g : HeisenbergGroup ℝ}
    (h : IsUniquelyErgodic (g • · : _ → HeisenbergNilmanifold)) :
    h.uniqueErgodicMeasure = nilmanifoldMeasure :=
  (h.eq_uniqueErgodicMeasure (measurePreserving_smul g nilmanifoldMeasure) inferInstance).symm

/-- Non-resonant horizontal frequencies yield uniform Birkhoff convergence to the integral. -/
theorem tendstoUniformly_birkhoffAverage_smul {g : HeisenbergGroup ℝ}
    (hg : IsNonResonantModZ ![g.x, g.y]) (F : C(HeisenbergNilmanifold, ℝ)) : TendstoUniformly
      (fun N p ↦ birkhoffAverage ℝ (g • ·) F N p) (fun _ ↦ ∫ q, F q ∂nilmanifoldMeasure) atTop :=
  let hue := isUniquelyErgodic_smul_iff_isNonResonantModZ.mpr hg
  uniqueErgodicMeasure_smul hue ▸
    hue.tendstoUniformly_birkhoffAverage_integral (continuous_const_smul g) F

/-- The horizontal frequency pair `![√2, √3]` is non-resonant modulo $\mathbb{Z}^2$. -/
theorem isNonResonantModZ_sqrt_two_sqrt_three : IsNonResonantModZ ![Real.sqrt 2, Real.sqrt 3] := by
  rw [isNonResonantModZ_pair_iff]; rintro m n hmn ⟨k, hk⟩
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); rcases eq_or_ne m 0 with rfl | hm
  · exact (by simpa using Nat.prime_three.irrational_sqrt : Irrational (Real.sqrt 3)).ne_rational
      k n (eq_div_of_mul_eq (Int.cast_ne_zero.mpr (hmn.resolve_left (by simp)))
        (by simp only [Int.cast_zero, zero_mul, zero_add] at hk; linarith))
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Int.cast_zero] at hk; have hsq2 : 2 * (m : ℝ) ^ 2 = 3 * (n : ℝ) ^ 2 := by
        have := congrArg (· ^ 2) (by linarith : (m : ℝ) * Real.sqrt 2 = -(n : ℝ) * Real.sqrt 3)
        nlinarith
      have hn0 : n ≠ 0 := fun hn0 ↦ by subst hn0; simp [hm] at hsq2
      have hsq6 : Irrational (Real.sqrt 6) := by
        rw [irrational_sqrt_ofNat_iff]; rintro ⟨r, hr⟩; have : r ≤ 3 := by nlinarith
        interval_cases r <;> omega
      have h1 := congrArg Real.sqrt (by push_cast; linarith : (((2 * m : ℤ) : ℝ) ^ 2) = 6 * n ^ 2)
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at h1
      exact hsq6.ne_rational |2 * m| |n| (eq_div_of_mul_eq
        (Int.cast_ne_zero.mpr (abs_ne_zero.mpr hn0)) (by push_cast; simpa [mul_comm] using h1.symm))
    · have := congrArg (· ^ 2) (by linarith : (m : ℝ) * Real.sqrt 2 - k = -(n : ℝ) * Real.sqrt 3)
      refine irrational_sqrt_two.ne_rational (2 * m ^ 2 + k ^ 2 - 3 * n ^ 2) (2 * m * k)
        (eq_div_of_mul_eq (Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hm) hk0)) ?_)
      push_cast; nlinarith

/-- Left translation by $g_0 = (\sqrt{2}, \sqrt{3}, 0)$ is strictly ergodic. -/
theorem isStrictlyErgodic_smul_sqrt_two_sqrt_three : IsStrictlyErgodic
    ((⟨Real.sqrt 2, Real.sqrt 3, 0⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  isStrictlyErgodic_smul_iff_isNonResonantModZ.mpr isNonResonantModZ_sqrt_two_sqrt_three

/-- Left translation by $g_0 = (\sqrt{2}, \sqrt{3}, 0)$ is ergodic for `nilmanifoldMeasure`. -/
theorem ergodic_smul_sqrt_two_sqrt_three :
    Ergodic ((⟨Real.sqrt 2, Real.sqrt 3, 0⟩ : HeisenbergGroup ℝ) • ·) nilmanifoldMeasure :=
  ergodic_smul_iff_isNonResonantModZ.mpr isNonResonantModZ_sqrt_two_sqrt_three

/-- Left translation by $g_0 = (\sqrt{2}, \sqrt{3}, 0)$ is uniquely ergodic. -/
theorem isUniquelyErgodic_smul_sqrt_two_sqrt_three : IsUniquelyErgodic
    ((⟨Real.sqrt 2, Real.sqrt 3, 0⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  isUniquelyErgodic_smul_iff_isNonResonantModZ.mpr isNonResonantModZ_sqrt_two_sqrt_three

/-- Every forward orbit under $g_0 = (\sqrt{2}, \sqrt{3}, 0)$ is dense. -/
theorem dense_orbit_smul_sqrt_two_sqrt_three (p : HeisenbergNilmanifold) :
    Dense (range fun r : ℕ ↦ ((⟨Real.sqrt 2, Real.sqrt 3, 0⟩ : HeisenbergGroup ℝ) ^ r) • p) :=
  (isMinimalSubset_univ_smul_iff_forall_dense_orbit.mp
    isStrictlyErgodic_smul_sqrt_two_sqrt_three.isMinimalSubset_univ) p

/-- For any $\beta \in \mathbb{R}$, `![0, β]` is resonant modulo $\mathbb{Z}^2$ via $(1, 0)$. -/
theorem not_isNonResonantModZ_zero_fst (β : ℝ) : ¬ IsNonResonantModZ ![0, β] := by
  rw [isNonResonantModZ_pair_iff]; push Not; exact ⟨1, 0, Or.inl one_ne_zero, 0, by norm_num⟩

/-- Left translation by $(0, \beta, \delta)$ is not ergodic with respect to `nilmanifoldMeasure`. -/
theorem not_ergodic_smul_zero_x (β δ : ℝ) :
    ¬ Ergodic ((⟨0, β, δ⟩ : HeisenbergGroup ℝ) • ·) nilmanifoldMeasure :=
  mt ergodic_smul_iff_isNonResonantModZ.mp (not_isNonResonantModZ_zero_fst β)

/-- Left translation by $(0, \beta, \delta)$ on `HeisenbergNilmanifold` is not uniquely ergodic. -/
theorem not_isUniquelyErgodic_smul_zero_x (β δ : ℝ) : ¬ IsUniquelyErgodic
    ((⟨0, β, δ⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  mt isUniquelyErgodic_smul_iff_isNonResonantModZ.mp (not_isNonResonantModZ_zero_fst β)

/-- Left translation by $(0, \beta, \delta)$ on `HeisenbergNilmanifold` is not strictly ergodic. -/
theorem not_isStrictlyErgodic_smul_zero_x (β δ : ℝ) : ¬ IsStrictlyErgodic
    ((⟨0, β, δ⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  mt isStrictlyErgodic_smul_iff_isNonResonantModZ.mp (not_isNonResonantModZ_zero_fst β)

/-- Left translation by $(0, \beta, \delta)$ on `HeisenbergNilmanifold` is not minimal. -/
theorem not_forall_dense_orbit_smul_zero_x (β δ : ℝ) : ¬ ∀ p : HeisenbergNilmanifold,
    Dense (range fun r : ℕ ↦ ((⟨0, β, δ⟩ : HeisenbergGroup ℝ) ^ r) • p) :=
  mt (isMinimalSubset_univ_smul_iff_isNonResonantModZ.mp ∘
    isMinimalSubset_univ_smul_iff_forall_dense_orbit.mpr) (not_isNonResonantModZ_zero_fst β)

/-- Specialization of `not_ergodic_smul_zero_x` to $g_1 = (0, \sqrt{2}, \sqrt{3})$. -/
theorem not_ergodic_smul_zero_sqrt_two_sqrt_three :
    ¬ Ergodic ((⟨0, Real.sqrt 2, Real.sqrt 3⟩ : HeisenbergGroup ℝ) • ·) nilmanifoldMeasure :=
  not_ergodic_smul_zero_x (Real.sqrt 2) (Real.sqrt 3)

/-- Specialization of `not_isUniquelyErgodic_smul_zero_x` to $g_1 = (0, \sqrt{2}, \sqrt{3})$. -/
theorem not_isUniquelyErgodic_smul_zero_sqrt_two_sqrt_three : ¬ IsUniquelyErgodic
    ((⟨0, Real.sqrt 2, Real.sqrt 3⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  not_isUniquelyErgodic_smul_zero_x (Real.sqrt 2) (Real.sqrt 3)

/-- Specialization of `not_isStrictlyErgodic_smul_zero_x` to $g_1 = (0, \sqrt{2}, \sqrt{3})$. -/
theorem not_isStrictlyErgodic_smul_zero_sqrt_two_sqrt_three : ¬ IsStrictlyErgodic
    ((⟨0, Real.sqrt 2, Real.sqrt 3⟩ : HeisenbergGroup ℝ) • · : _ → HeisenbergNilmanifold) :=
  not_isStrictlyErgodic_smul_zero_x (Real.sqrt 2) (Real.sqrt 3)

/-- Specialization of `not_forall_dense_orbit_smul_zero_x` to $g_1 = (0, \sqrt{2}, \sqrt{3})$. -/
theorem not_forall_dense_orbit_smul_zero_sqrt_two_sqrt_three : ¬ ∀ p : HeisenbergNilmanifold,
    Dense (range fun r : ℕ ↦ ((⟨0, Real.sqrt 2, Real.sqrt 3⟩ : HeisenbergGroup ℝ) ^ r) • p) :=
  not_forall_dense_orbit_smul_zero_x (Real.sqrt 2) (Real.sqrt 3)

end TauCeti.HeisenbergGroup
