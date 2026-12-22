/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.PadicBallMeasure
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.NumberTheory.LocalField.NormedField

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# $p$-Adic Analytic Manifolds, Differential Forms, and Volume Measures

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$ and finite residue
field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$. This module develops the foundations
of $p$-adic analytic $n$-manifolds over $K$ under standard Lean axioms:

1. **Analytic structure groupoid on $K^n$**: `PaperLib.LocalField.IsPadicAnalyticOn` defines
   locally $K$-analytic maps on open subsets of $\mathrm{Fin}\ n \to K$ via convergent power
   series (`AnalyticOnNhd`) with respect to the normalized ultrametric norm on $K$, yielding the
   pregroupoid `PaperLib.LocalField.analyticPregroupoid` and structure groupoid
   `PaperLib.LocalField.analyticGroupoid`.
2. **Coordinate balls, Haar measure, and disjoint polydiscs**: `PaperLib.LocalField.coordBall`,
   `PaperLib.LocalField.haarProd`, and `PaperLib.LocalField.DisjointPolydisc K r n` model closed
   coordinate balls, normalized product Haar measure on $K^n$, and $r$ disjoint copies of
   $\mathcal{O}_K^n$.
3. **Analytic isomorphisms and coordinate subdivision**:
   `PaperLib.LocalField.AnalyticManifoldIso` is defined canonically via Mathlib's
   `Structomorph (analyticGroupoid K n) X Y`. Under standard Lean axioms,
   `PaperLib.LocalField.subdivideOneCoordinateIso` subdivides a single coordinate of one polydisc
   into $q$ cosets to construct an explicit isomorphism
   $r \cdot \mathcal{O}_K^n \cong (r + q - 1) \cdot \mathcal{O}_K^n$ for $r \ge 1, n \ge 1$,
   yielding `PaperLib.LocalField.disjointPolydisc_analyticIso_of_modEq` whenever
   $r \equiv r' \pmod{q - 1}$, while
   `PaperLib.LocalField.not_disjointPolydisc_analyticIso_of_zero_dim` proves sharpness of
   $n \ge 1$.
4. **Nowhere vanishing analytic $n$-forms and volume measures**:
   `PaperLib.LocalField.NowhereVanishingAnalyticForm` represents nowhere vanishing analytic top
   differential forms via local analytic densities and the Jacobian determinant cocycle law,
   supporting pullback `PaperLib.LocalField.pullbackTopForm` along analytic isomorphisms and
   inducing finite Borel measures `PaperLib.LocalField.AnalyticVolumeMeasure`.

## Main definitions

* `PaperLib.LocalField.IsPadicAnalyticOn`, `PaperLib.LocalField.analyticPregroupoid`,
  `PaperLib.LocalField.analyticGroupoid`: locally $K$-analytic maps and the $p$-adic analytic
  structure groupoid on $K^n$.
* `PaperLib.LocalField.coordBall`, `PaperLib.LocalField.haarProd`,
  `PaperLib.LocalField.DisjointPolydisc`, `PaperLib.LocalField.disjointPolydiscChart`,
  `PaperLib.LocalField.disjointPolydiscChartedSpace`: coordinate balls, normalized product Haar
  measure, and $r \cdot \mathcal{O}_K^n$.
* `PaperLib.LocalField.AnalyticManifoldIso`, `PaperLib.LocalField.subdivideOneCoordinateIso`,
  `PaperLib.LocalField.NowhereVanishingAnalyticForm`, `PaperLib.LocalField.pullbackTopForm`,
  `PaperLib.LocalField.AnalyticVolumeMeasure`: analytic isomorphisms, top-forms, and measures.

## Main results

* `PaperLib.LocalField.pi_normedTopologicalSpace_eq`, `PaperLib.LocalField.isCompact_coordBall`,
  `PaperLib.LocalField.isClopen_coordBall`, `PaperLib.LocalField.haarProd_coordBall`,
  `PaperLib.LocalField.disjointPolydisc_hasGroupoid`: topology and Haar volume on $K^n$.
* `PaperLib.LocalField.disjointPolydisc_analyticIso_of_modEq`,
  `PaperLib.LocalField.not_disjointPolydisc_analyticIso_of_zero_dim`: classification modulo
  $q - 1$ for $n \ge 1$ and $n = 0$ sharpness.
* `PaperLib.LocalField.analyticAt_jacobianDet`,
  `PaperLib.LocalField.jacobianDet_comp_of_eventuallyEq`,
  `PaperLib.LocalField.jacobianDet_ne_zero_of_leftInverse`: analytic Jacobian cocycle laws.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, Ch. 5, §5.1, ISBN 3-540-12546-9.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 2–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped ENNReal Manifold NNReal Pointwise WithZero

namespace PaperLib.LocalField

open UnitaryDoubling

universe u v w z

/-! ### 1. Analytic Structure Groupoid on `Fin n → K` -/

section AnalyticGroupoid

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A map `f : (Fin n → K) → (Fin n → K)` is $p$-adic analytic on `s` if it is locally given by
convergent power series with respect to the normalized ultrametric norm of `K`. -/
@[expose]
def IsPadicAnalyticOn (n : ℕ) (f : (Fin n → K) → (Fin n → K)) (s : Set (Fin n → K)) : Prop :=
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  AnalyticOnNhd K f s

/-- Defining equation for `IsPadicAnalyticOn`. -/
theorem isPadicAnalyticOn_def (n : ℕ) (f : (Fin n → K) → (Fin n → K)) (s : Set (Fin n → K)) :
    IsPadicAnalyticOn K n f s =
      (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
       AnalyticOnNhd K f s) :=
  rfl

/-- Characterization of `IsPadicAnalyticOn`. -/
@[simp]
theorem isPadicAnalyticOn_iff (n : ℕ) (f : (Fin n → K) → (Fin n → K)) (s : Set (Fin n → K)) :
    IsPadicAnalyticOn K n f s ↔
      (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
       AnalyticOnNhd K f s) :=
  Iff.rfl

/-- The identity map is $p$-adic analytic on `Set.univ`. -/
theorem isPadicAnalyticOn_id (n : ℕ) :
    IsPadicAnalyticOn K n id (Set.univ : Set (Fin n → K)) := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact analyticOnNhd_id

/-- Every diagonal affine map `z ↦ a + c • z` is $p$-adic analytic on `Set.univ`. -/
theorem isPadicAnalyticOn_affine (n : ℕ) (a : Fin n → K) (c : K) :
    IsPadicAnalyticOn K n (fun z : Fin n → K ↦ fun j ↦ a j + c * z j) Set.univ := by
  dsimp only [isPadicAnalyticOn_def]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  intro z _
  have hlin : (fun w : Fin n → K ↦ fun j ↦ a j + c * w j) = fun w ↦ a + (c • id) w := by
    ext w j
    simp
  rw [hlin]
  exact analyticAt_const.add analyticAt_id.const_smul

private theorem isOpen_normed_of_isOpen {n : ℕ} {s : Set (Fin n → K)}
    (hs : @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ ‹TopologicalSpace K›)) s) :
    @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ (TauCeti.normalizedNontriviallyNormedField K).toUniformSpace.toTopologicalSpace))
      s :=
  (congrArg (fun τ : TopologicalSpace K ↦
    @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ τ)) s)
    (TauCeti.normalizedNormedField_topology_eq K)).mpr hs

private theorem pi_normedTopologicalSpace_pure {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (n : ℕ) :
    (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ 𝕜) (fun _ ↦ inferInstance) := by
  refine TopologicalSpace.ext_nhds fun z ↦ ?_
  rw [nhds_pi]

/-- The sup-norm product topology induced by `TauCeti.normalizedNontriviallyNormedField K`
on `Fin n → K` agrees with the ambient product topology. -/
theorem pi_normedTopologicalSpace_eq (n : ℕ) :
    (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
     (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _).toUniformSpace.toTopologicalSpace) =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›) := by
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  refine (@pi_normedTopologicalSpace_pure K instNorm n).trans ?_
  exact congrArg (fun τ : TopologicalSpace K ↦
    @Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ τ))
    (TauCeti.normalizedNormedField_topology_eq K)

/-- The pregroupoid of $p$-adic locally analytic maps on `Fin n → K`. -/
@[expose]
noncomputable def analyticPregroupoid (n : ℕ) : Pregroupoid (Fin n → K) where
  property f s := IsPadicAnalyticOn K n f s
  comp {f g u v} hf hg _ _ _ := by
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    intro x hx
    exact (hg (f x) hx.2).comp (hf x hx.1)
  id_mem := isPadicAnalyticOn_id K n
  locality {f u} _ h := by
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    intro x hx
    obtain ⟨v, _, hxv, hfv⟩ := h x hx
    exact hfv x ⟨hx, hxv⟩
  congr {f g u} hu hfg hf := by
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    exact hf.congr (isOpen_normed_of_isOpen K hu) (fun x hx ↦ (hfg x hx).symm)

/-- The structure groupoid of $p$-adic bi-analytic local homeomorphisms on `Fin n → K`. -/
@[expose]
noncomputable def analyticGroupoid (n : ℕ) : StructureGroupoid (Fin n → K) :=
  (analyticPregroupoid K n).groupoid

/-- Every open partial homeomorphism in `analyticGroupoid K n` has $p$-adic analytic forward and
inverse maps on its source and target. -/
@[simp]
theorem mem_analyticGroupoid_iff {n : ℕ} {e : OpenPartialHomeomorph (Fin n → K) (Fin n → K)} :
    e ∈ analyticGroupoid K n ↔
      IsPadicAnalyticOn K n e e.source ∧ IsPadicAnalyticOn K n e.symm e.target :=
  Iff.rfl

end AnalyticGroupoid

/-! ### 2. Coordinate Balls and Normalized Product Haar Measure on `K^n` -/

section CoordinateBallsAndHaar

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The closed coordinate ball $B_m(a) = a + (\varpi^m \mathcal{O}_K)^n \subseteq K^n$ of center
`a : Fin n → K` and valuation depth `m : ℤ`. -/
@[expose]
def coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) : Set (Fin n → K) :=
  {x : Fin n → K | ∀ i : Fin n, x i - a i ∈ valBall K m}

/-- Defining equation for `coordBall`. -/
theorem coordBall_def (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m = {x : Fin n → K | ∀ i : Fin n, x i - a i ∈ valBall K m} :=
  rfl

/-- Membership characterization of `coordBall`. -/
@[grind =]
theorem mem_coordBall_iff {n : ℕ} {a x : Fin n → K} {m : ℤ} :
    x ∈ coordBall K n a m ↔ ∀ i : Fin n, x i - a i ∈ valBall K m :=
  Iff.rfl

private theorem coordBall_eq_pi (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m =
      Set.pi Set.univ (fun i : Fin n ↦ a i +ᵥ valBall K m) := by
  ext x
  simp only [mem_coordBall_iff, Set.mem_pi, mem_univ, forall_true_left, mem_vadd_set,
    vadd_eq_add]
  refine ⟨fun hx i ↦ ⟨x i - a i, hx i, add_sub_cancel _ _⟩, fun hx i ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx i
  simpa [← hxy] using hy

private theorem coordBall_eq_vadd_pi (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m =
      a +ᵥ Set.pi Set.univ (fun _ : Fin n ↦ valBall K m) := by
  ext x
  simp only [mem_coordBall_iff, mem_vadd_set, Set.mem_pi, mem_univ, forall_true_left, vadd_eq_add]
  refine ⟨fun hx ↦ ⟨fun i ↦ x i - a i, hx, funext fun i ↦ add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩ i
  simpa using hy i

/-- The coordinate ball `coordBall K n 0 0` is the unit polydisc $\mathcal{O}_K^n$. -/
@[simp, grind =]
theorem coordBall_zero_zero (n : ℕ) :
    coordBall K n 0 0 = {x : Fin n → K | ∀ i : Fin n, x i ∈ (𝒪[K] : Set K)} := by
  ext x
  simp [mem_coordBall_iff]

/-- Coordinate balls are compact in `Fin n → K`. -/
theorem isCompact_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) :
    IsCompact (coordBall K n a m) := by
  rw [coordBall_eq_vadd_pi]
  exact (isCompact_univ_pi fun _ ↦ isCompact_valBall m).vadd a

/-- Coordinate balls are open and closed in `Fin n → K`. -/
theorem isClopen_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) :
    IsClopen (coordBall K n a m) := by
  rw [coordBall_eq_vadd_pi]
  exact ⟨(isClosed_set_pi fun _ _ ↦ isClosed_valBall m).vadd a,
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_valBall m).vadd a⟩

/-- The canonical normalized product Haar measure on `Fin n → K`, giving unit mass to
$\mathcal{O}_K^n$. -/
@[expose]
noncomputable def haarProd [MeasurableSpace K] [BorelSpace K] (n : ℕ) : Measure (Fin n → K) :=
  Measure.pi (fun _ : Fin n ↦ localFieldAddHaar K)

/-- Defining equation for `haarProd`. -/
theorem haarProd_def [MeasurableSpace K] [BorelSpace K] (n : ℕ) :
    haarProd K n = Measure.pi (fun _ : Fin n ↦ localFieldAddHaar K) :=
  rfl

/-- Volume of a coordinate ball in `Fin n → K`:
`haarProd K n (coordBall K n a m) = q ^ (-m * n)`. -/
@[simp, grind =]
theorem haarProd_coordBall [MeasurableSpace K] [BorelSpace K] (n : ℕ) (a : Fin n → K) (m : ℤ) :
    haarProd K n (coordBall K n a m) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ)) ^ n := by
  rw [coordBall_eq_pi, haarProd_def, Measure.pi_pi]
  simp [measure_vadd, localFieldAddHaar_valBall]

/-- `haarProd K n` gives mass `1` to the unit polydisc $\mathcal{O}_K^n$. -/
theorem haarProd_coordBall_zero_zero [MeasurableSpace K] [BorelSpace K] (n : ℕ) :
    haarProd K n (coordBall K n 0 0) = 1 := by
  rw [haarProd_coordBall]
  simp

end CoordinateBallsAndHaar

/-! ### 3. Disjoint Polydisc Manifold `DisjointPolydisc K r n` -/

section DisjointPolydisc

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The disjoint union $r \cdot \mathcal{O}_K^n = \mathrm{Fin}\ r \times (\mathrm{Fin}\ n \to
\mathcal{O}_K)$ of `r` copies of the unit polydisc $\mathcal{O}_K^n$. -/
abbrev DisjointPolydisc (r n : ℕ) : Type u :=
  Fin r × (Fin n → 𝒪[K])

/-- `DisjointPolydisc K r n` is compact for all `r, n : ℕ`. -/
scoped instance instCompactSpaceDisjointPolydisc (r n : ℕ) :
    CompactSpace (DisjointPolydisc K r n) := by
  have : CompactSpace (𝒪[K]) :=
    isCompact_iff_compactSpace.mp (IsNonarchimedeanLocalField.isCompact_closedBall K 1)
  infer_instance

private theorem continuous_integerProj_fn :
    Continuous (fun x : K ↦
      @dite 𝒪[K] (x ∈ 𝒪[K]) (Classical.propDecidable _) (fun hx ↦ ⟨x, hx⟩) (fun _ ↦ 0)) := by
  classical
  let g : K → K := fun x ↦ if x ∈ 𝒪[K] then x else 0
  have hg_mem : ∀ x, g x ∈ (𝒪[K] : Set K) := fun x ↦ by
    dsimp only [g]; split_ifs with h <;> [exact h; exact zero_mem _]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ 𝒪[K]
    · refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Valuation.isOpen_integer.mem_nhds hx] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    · have hclosed : IsClosed (𝒪[K] : Set K) :=
        (IsNonarchimedeanLocalField.isCompact_closedBall K 1).isClosed
      refine (continuousAt_const (y := (0 : K))).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have heq : (fun x : K ↦
      @dite 𝒪[K] (x ∈ 𝒪[K]) (Classical.propDecidable _) (fun hx ↦ ⟨x, hx⟩) (fun _ ↦ 0)) =
      Set.codRestrict g (𝒪[K] : Set K) hg_mem := by
    ext x : 1; apply Subtype.ext; dsimp only [g, Set.codRestrict]; split_ifs <;> rfl
  rw [heq]; exact hg_cont.codRestrict hg_mem

/-- The open partial homeomorphism identifying the `i`-th copy `{i} × 𝒪_K^n` of
`DisjointPolydisc K r n` with `coordBall K n 0 0 ⊆ (Fin n → K)`. -/
noncomputable def disjointPolydiscChart (r n : ℕ) (i : Fin r) :
    OpenPartialHomeomorph (DisjointPolydisc K r n) (Fin n → K) where
  toFun p := fun j ↦ (p.2 j : K)
  invFun x := (i, fun j ↦
    @dite 𝒪[K] (x j ∈ 𝒪[K]) (Classical.propDecidable _) (fun hx ↦ ⟨x j, hx⟩) (fun _ ↦ 0))
  source := {p | p.1 = i}
  target := coordBall K n 0 0
  map_source' p _ := by
    simp only [coordBall_zero_zero, Set.mem_ofPred_eq]; exact fun j ↦ (p.2 j).property
  map_target' _ _ := rfl
  left_inv' p hp := by
    simp only [Set.mem_ofPred_eq] at hp
    apply Prod.ext hp.symm; ext j; dsimp only
    split_ifs with h
    · rfl
    · exact absurd (p.2 j).property h
  right_inv' x hx := by
    rw [coordBall_zero_zero, Set.mem_ofPred_eq] at hx
    ext j; dsimp only
    split_ifs with h
    · rfl
    · exact absurd (hx j) h
  open_source := (isOpen_discrete {i}).preimage continuous_fst
  open_target := (isClopen_coordBall K n 0 0).isOpen
  continuousOn_toFun :=
    (continuous_pi fun j ↦ continuous_subtypeVal.comp
      ((continuous_apply j).comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_const.prodMk
      (continuous_pi fun j ↦ (continuous_integerProj_fn K).comp (continuous_apply j))).continuousOn

/-- Continuity of the inverse chart `(disjointPolydiscChart K r n i).symm`. -/
theorem continuous_disjointPolydiscChart_symm (r n : ℕ) (i : Fin r) :
    Continuous (disjointPolydiscChart K r n i).symm := by
  unfold disjointPolydiscChart
  exact continuous_const.prodMk
    (continuous_pi fun j ↦ (continuous_integerProj_fn K).comp (continuous_apply j))

/-- Forward evaluation of `disjointPolydiscChart`. -/
@[simp]
theorem disjointPolydiscChart_apply (r n : ℕ) (i : Fin r) (p : DisjointPolydisc K r n) (j : Fin n) :
    disjointPolydiscChart K r n i p j = (p.2 j : K) := by
  unfold disjointPolydiscChart; rfl

/-- First component of `(disjointPolydiscChart K r n i).symm`. -/
@[simp]
theorem disjointPolydiscChart_symm_fst (r n : ℕ) (i : Fin r) (x : Fin n → K) :
    ((disjointPolydiscChart K r n i).symm x).1 = i := by
  unfold disjointPolydiscChart; rfl

/-- Second component of `(disjointPolydiscChart K r n i).symm` on `coordBall K n 0 0`. -/
theorem disjointPolydiscChart_symm_snd_of_mem (r n : ℕ) (i : Fin r) {x : Fin n → K}
    (hx : x ∈ coordBall K n 0 0) (j : Fin n) :
    (((disjointPolydiscChart K r n i).symm x).2 j : K) = x j :=
  congr_fun ((disjointPolydiscChart K r n i).right_inv hx) j

/-- Source of `disjointPolydiscChart`. -/
@[simp]
theorem disjointPolydiscChart_source (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).source = {p : DisjointPolydisc K r n | p.1 = i} := by
  unfold disjointPolydiscChart; rfl

/-- Target of `disjointPolydiscChart`. -/
@[simp]
theorem disjointPolydiscChart_target (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).target = coordBall K n 0 0 := by
  unfold disjointPolydiscChart; rfl

/-- Charted space structure on `DisjointPolydisc K r n` via the `r` disjoint polydisc charts
`disjointPolydiscChart K r n i`. -/
@[expose, instance_reducible]
noncomputable def disjointPolydiscChartedSpace (r n : ℕ) :
    ChartedSpace (Fin n → K) (DisjointPolydisc K r n) where
  atlas := Set.range (disjointPolydiscChart K r n)
  chartAt p := disjointPolydiscChart K r n p.1
  mem_chart_source p := by rw [disjointPolydiscChart_source]; rfl
  chart_mem_atlas p := ⟨p.1, rfl⟩

/-- Scoped `ChartedSpace` instance for `DisjointPolydisc K r n`. -/
@[instance_reducible]
noncomputable scoped instance instChartedSpaceDisjointPolydisc (r n : ℕ) :
    ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
  disjointPolydiscChartedSpace K r n

/-- `DisjointPolydisc K r n` is a $p$-adic analytic $n$-manifold (`HasGroupoid` for
`analyticGroupoid K n`). -/
theorem disjointPolydisc_hasGroupoid (r n : ℕ) :
    HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) := by
  refine ⟨fun {e e'} he he' ↦ ?_⟩
  rcases he with ⟨i, rfl⟩; rcases he' with ⟨i', rfl⟩
  rw [mem_analyticGroupoid_iff]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  by_cases hii : i = i'
  · subst hii
    let tr := (disjointPolydiscChart K r n i).symm ≫ₕ disjointPolydiscChart K r n i
    exact ⟨(analyticOnNhd_id (𝕜 := K) (s := tr.source)).congr
        (isOpen_normed_of_isOpen K tr.open_source)
        (fun z hz ↦ ((disjointPolydiscChart K r n i).right_inv hz.1).symm),
      (analyticOnNhd_id (𝕜 := K) (s := tr.target)).congr
        (isOpen_normed_of_isOpen K tr.open_target)
        (fun z hz ↦ ((disjointPolydiscChart K r n i).right_inv hz.1).symm)⟩
  · have hemp : ((disjointPolydiscChart K r n i).symm ≫ₕ
        disjointPolydiscChart K r n i').source = ∅ := by
      ext z; simp only [trans_source, mem_inter_iff, mem_preimage, disjointPolydiscChart_source,
        Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hz2; exact hii ((disjointPolydiscChart_symm_fst K r n i z).symm.trans hz2)
    have hemp' : ((disjointPolydiscChart K r n i).symm ≫ₕ
        disjointPolydiscChart K r n i').target = ∅ := by
      ext z; rw [trans_target, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.symm_target,
        disjointPolydiscChart_source, mem_empty_iff_false, iff_false, not_and]
      intro _ hz2
      exact hii ((show ((disjointPolydiscChart K r n i').symm z).1 = i from hz2).symm.trans
        (disjointPolydiscChart_symm_fst K r n i' z))
    rw [isPadicAnalyticOn_def, isPadicAnalyticOn_def, hemp, hemp']
    exact ⟨analyticOnNhd_empty, analyticOnNhd_empty⟩

/-- Scoped `HasGroupoid` instance for `DisjointPolydisc K r n`. -/
scoped instance instHasGroupoidDisjointPolydisc (r n : ℕ) :
    HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
  disjointPolydisc_hasGroupoid K r n

end DisjointPolydisc

/-! ### 4. $p$-Adic Analytic Isomorphisms and Coordinate Subdivision -/

section AnalyticIso

/-- A $p$-adic analytic isomorphism (bi-analytic homeomorphism) between two $p$-adic analytic
$n$-manifolds `X` and `Y`, represented canonically via Mathlib's `Structomorph`. -/
noncomputable abbrev AnalyticManifoldIso (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) (X : Type v) (Y : Type w)
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y] :=
  Structomorph (analyticGroupoid K n) X Y

/-- Reflexivity of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.refl (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) (X : Type v)
    [TopologicalSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)] :
    AnalyticManifoldIso K n X X :=
  Structomorph.refl X

/-- Symmetry of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.symm {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    (f : AnalyticManifoldIso K n X Y) : AnalyticManifoldIso K n Y X :=
  Structomorph.symm f

/-- Transitivity of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.trans {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {X : Type v} {Y : Type w} {Z : Type z}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y] [ChartedSpace (Fin n → K) Z]
    (f : AnalyticManifoldIso K n X Y) (g : AnalyticManifoldIso K n Y Z) :
    AnalyticManifoldIso K n X Z :=
  Structomorph.trans f g

section AnalyticIsoBridges

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {X : Type v} {Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]

/-- Construct a $p$-adic analytic isomorphism (`Structomorph (analyticGroupoid K n) X Y`) from a
homeomorphism `h : X ≃ₜ Y` whose forward and inverse chart expressions are locally $p$-adic
analytic on overlaps. -/
noncomputable def AnalyticManifoldIso.ofHomeomorph (h : X ≃ₜ Y)
    (h_fwd : ∀ e₁ ∈ atlas (Fin n → K) X, ∀ e₂ ∈ atlas (Fin n → K) Y,
      IsPadicAnalyticOn K n (e₂ ∘ h ∘ e₁.symm)
        (e₁.target ∩ e₁.symm ⁻¹' (h ⁻¹' e₂.source)))
    (h_bwd : ∀ e₂ ∈ atlas (Fin n → K) Y, ∀ e₁ ∈ atlas (Fin n → K) X,
      IsPadicAnalyticOn K n (e₁ ∘ h.symm ∘ e₂.symm)
        (e₂.target ∩ e₂.symm ⁻¹' (h.symm ⁻¹' e₁.source))) :
    AnalyticManifoldIso K n X Y :=
  { h with
    mem_groupoid := fun e₁ e₂ he₁ he₂ ↦ by
      rw [mem_analyticGroupoid_iff]
      have hsrc : (e₁.symm ≫ₕ h.toOpenPartialHomeomorph ≫ₕ e₂).source =
          e₁.target ∩ e₁.symm ⁻¹' (h ⁻¹' e₂.source) := by simp
      have htgt : (e₁.symm ≫ₕ h.toOpenPartialHomeomorph ≫ₕ e₂).target =
          e₂.target ∩ e₂.symm ⁻¹' (h.symm ⁻¹' e₁.source) := by simp; rfl
      rw [hsrc, htgt]
      exact ⟨h_fwd e₁ he₁ e₂ he₂, h_bwd e₂ he₂ e₁ he₁⟩ }

/-- The underlying homeomorphism of `AnalyticManifoldIso.ofHomeomorph h ...` is `h`. -/
@[simp]
theorem AnalyticManifoldIso.ofHomeomorph_toHomeomorph (h : X ≃ₜ Y)
    (h_fwd : ∀ e₁ ∈ atlas (Fin n → K) X, ∀ e₂ ∈ atlas (Fin n → K) Y,
      IsPadicAnalyticOn K n (e₂ ∘ h ∘ e₁.symm)
        (e₁.target ∩ e₁.symm ⁻¹' (h ⁻¹' e₂.source)))
    (h_bwd : ∀ e₂ ∈ atlas (Fin n → K) Y, ∀ e₁ ∈ atlas (Fin n → K) X,
      IsPadicAnalyticOn K n (e₁ ∘ h.symm ∘ e₂.symm)
        (e₂.target ∩ e₂.symm ⁻¹' (h.symm ⁻¹' e₁.source))) :
    (AnalyticManifoldIso.ofHomeomorph h h_fwd h_bwd).toHomeomorph = h := by
  unfold AnalyticManifoldIso.ofHomeomorph; rfl

/-- Chart transition expressions of a `p`-adic analytic isomorphism `f` are locally `p`-adic
analytic on chart overlaps. -/
theorem AnalyticManifoldIso.analyticOn_chart (f : AnalyticManifoldIso K n X Y)
    (e₁ : OpenPartialHomeomorph X (Fin n → K)) (he₁ : e₁ ∈ atlas (Fin n → K) X)
    (e₂ : OpenPartialHomeomorph Y (Fin n → K)) (he₂ : e₂ ∈ atlas (Fin n → K) Y) :
    IsPadicAnalyticOn K n (e₂ ∘ f.toEquiv ∘ e₁.symm)
      (e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source)) := by
  have hmem := ((mem_analyticGroupoid_iff K).mp (f.mem_groupoid e₁ e₂ he₁ he₂)).1
  have hsrc : (e₁.symm ≫ₕ f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e₂).source =
      e₁.target ∩ e₁.symm ⁻¹' (f.toEquiv ⁻¹' e₂.source) := by simp
  rwa [hsrc] at hmem

/-- Inverse chart transition expressions of a `p`-adic analytic isomorphism `f` are locally
`p`-adic analytic on chart overlaps. -/
theorem AnalyticManifoldIso.analyticOn_chart_symm (f : AnalyticManifoldIso K n X Y)
    (e₂ : OpenPartialHomeomorph Y (Fin n → K)) (he₂ : e₂ ∈ atlas (Fin n → K) Y)
    (e₁ : OpenPartialHomeomorph X (Fin n → K)) (he₁ : e₁ ∈ atlas (Fin n → K) X) :
    IsPadicAnalyticOn K n (e₁ ∘ f.toEquiv.symm ∘ e₂.symm)
      (e₂.target ∩ e₂.symm ⁻¹' (f.toEquiv.symm ⁻¹' e₁.source)) := by
  have hmem := ((mem_analyticGroupoid_iff K).mp (f.symm.mem_groupoid e₂ e₁ he₂ he₁)).1
  have hsrc : (e₂.symm ≫ₕ f.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e₁).source =
      e₂.target ∩ e₂.symm ⁻¹' (f.toEquiv.symm ⁻¹' e₁.source) := by simp; rfl
  rwa [hsrc] at hmem

end AnalyticIsoBridges

private noncomputable def residueSection (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝓀[K]) : 𝒪[K] := by
  classical
  exact if r = 0 then 0 else Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[K])) r

private theorem residue_residueSection (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝓀[K]) :
    IsLocalRing.residue 𝒪[K] (residueSection K r) = r := by
  classical
  by_cases hr : r = 0
  · subst hr; simp [residueSection]
  · simp only [residueSection, hr, ite_false]
    exact Function.surjInv_eq (IsLocalRing.residue_surjective (R := 𝒪[K])) r

private theorem existsUnique_integer_decomp (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    ∃! ry : 𝓀[K] × 𝒪[K], x = residueSection K ry.1 + ϖ * ry.2 := by
  have hmem : ϖ ∣ x - residueSection K (IsLocalRing.residue 𝒪[K] x) := by
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      ← IsLocalRing.residue_eq_zero_iff, map_sub, residue_residueSection, sub_self]
  refine ⟨⟨IsLocalRing.residue 𝒪[K] x, Classical.choose hmem⟩, ?_, ?_⟩
  · dsimp only; linear_combination Classical.choose_spec hmem
  · rintro ⟨r', y'⟩ hxy
    have hr : IsLocalRing.residue 𝒪[K] x = r' := by
      rw [hxy, map_add, map_mul, residue_residueSection,
        (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, zero_mul, add_zero]
    subst hr
    have hspec := Classical.choose_spec hmem
    have hy : ϖ * Classical.choose hmem = ϖ * y' := by linear_combination -hspec + hxy
    exact Prod.ext rfl (mul_left_cancel₀ hϖ.ne_zero hy.symm)

private theorem isPadicAnalyticOn_singleCoordAffine_aux {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (n : ℕ) (j₀ : Fin n) (a c : 𝕜) :
    AnalyticOnNhd 𝕜
      (fun z : Fin n → 𝕜 ↦ fun j ↦ if j = j₀ then a + c * z j₀ else z j) Set.univ := by
  classical
  let b : Fin n → 𝕜 := fun j ↦ if j = j₀ then a else 0
  let L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    { toFun := fun z j ↦ if j = j₀ then c * z j₀ else z j
      map_add' := fun x y ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj, mul_add]
      map_smul' := fun r x ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj, mul_left_comm]
      cont := continuous_pi fun j ↦ by
        by_cases hj : j = j₀
        · simp only [hj, ite_true]; exact continuous_const.mul (continuous_apply j₀)
        · simp only [hj, ite_false]; exact continuous_apply j }
  have hfn : (fun z : Fin n → 𝕜 ↦ fun j ↦ if j = j₀ then a + c * z j₀ else z j) =
      fun z ↦ b + L z := by
    ext z j
    dsimp only [b, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    split_ifs <;> ring
  rw [hfn]; intro z _; exact analyticAt_const.add (L.analyticAt z)

private theorem isPadicAnalyticOn_singleCoordAffine_congr (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} (j₀ : Fin n) (a c : K)
    {s : Set (Fin n → K)} (hs : IsOpen s) {g : (Fin n → K) → (Fin n → K)}
    (hg : ∀ z ∈ s, (fun j ↦ if j = j₀ then a + c * z j₀ else z j) = g z) :
    IsPadicAnalyticOn K n g s := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact ((isPadicAnalyticOn_singleCoordAffine_aux n j₀ a c).mono (subset_univ _)).congr
    (isOpen_normed_of_isOpen K hs) hg

private theorem isPadicAnalyticOn_id_congr (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {s : Set (Fin n → K)} (hs : IsOpen s) {g : (Fin n → K) → (Fin n → K)}
    (hg : ∀ z ∈ s, z = g z) :
    IsPadicAnalyticOn K n g s := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact (analyticOnNhd_id (𝕜 := K) (s := s)).congr (isOpen_normed_of_isOpen K hs) hg

private theorem isPadicAnalyticOn_disjointPolydisc_empty_overlap (K : Type u) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n r₁ r₂ : ℕ}
    (i₁ : Fin r₁) (i₂ : Fin r₂) (e : DisjointPolydisc K r₁ n → DisjointPolydisc K r₂ n)
    (f : (Fin n → K) → (Fin n → K))
    (habs : ∀ z ∈ (disjointPolydiscChart K r₁ n i₁).target,
      (e ((disjointPolydiscChart K r₁ n i₁).symm z)).1 = i₂ → False) :
    IsPadicAnalyticOn K n f
      ((disjointPolydiscChart K r₁ n i₁).target ∩
        (disjointPolydiscChart K r₁ n i₁).symm ⁻¹'
          (e ⁻¹' (disjointPolydiscChart K r₂ n i₂).source)) := by
  have hemp : (disjointPolydiscChart K r₁ n i₁).target ∩
      (disjointPolydiscChart K r₁ n i₁).symm ⁻¹'
        (e ⁻¹' (disjointPolydiscChart K r₂ n i₂).source) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, disjointPolydiscChart_source,
      Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hz hsrc ↦ habs z hz hsrc
  rw [hemp]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  exact analyticOnNhd_empty

private noncomputable def chosenUniformizer (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : 𝒪[K] :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible 𝒪[K])

private theorem chosenUniformizer_irreducible (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Irreducible (chosenUniformizer K) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪[K])

private noncomputable def subdivideResidueEquiv (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Fin (Nat.card 𝓀[K]) ≃ 𝓀[K] :=
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm

private noncomputable def subdivideDecomp (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : 𝒪[K]) : 𝓀[K] × 𝒪[K] :=
  Classical.choose (existsUnique_integer_decomp K (chosenUniformizer_irreducible K) x)

private theorem subdivideDecomp_spec (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : 𝒪[K]) :
    x = residueSection K (subdivideDecomp K x).1 +
      chosenUniformizer K * (subdivideDecomp K x).2 :=
  (Classical.choose_spec
    (existsUnique_integer_decomp K (chosenUniformizer_irreducible K) x)).1

private theorem subdivideDecomp_unique (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (c : 𝓀[K]) (y : 𝒪[K]) :
    subdivideDecomp K (residueSection K c + chosenUniformizer K * y) = (c, y) :=
  ((Classical.choose_spec (existsUnique_integer_decomp K (chosenUniformizer_irreducible K)
    (residueSection K c + chosenUniformizer K * y))).2 (c, y) rfl).symm

private noncomputable def subdivideFwd (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r n : ℕ} (hn : 1 ≤ n)
    (p : DisjointPolydisc K r n) : DisjointPolydisc K (r + (Nat.card 𝓀[K] - 1)) n := by
  classical
  let q := Nat.card 𝓀[K]
  have hq_pos : 1 ≤ q := Nat.card_pos
  exact if hp0 : p.1.val = 0 then
    let dy := subdivideDecomp K (p.2 ⟨0, hn⟩)
    (⟨((subdivideResidueEquiv K).symm dy.1).val, by omega⟩,
      fun j ↦ if j = ⟨0, hn⟩ then dy.2 else p.2 j)
  else (⟨q + (p.1.val - 1), by omega⟩, p.2)

private noncomputable def subdivideBwd (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (p' : DisjointPolydisc K (r + (Nat.card 𝓀[K] - 1)) n) : DisjointPolydisc K r n := by
  classical
  let q := Nat.card 𝓀[K]
  have hq_pos : 1 ≤ q := Nat.card_pos
  exact if hq : p'.1.val < q then
    let c := subdivideResidueEquiv K ⟨p'.1.val, hq⟩
    (⟨0, hr⟩,
      fun j ↦ if j = ⟨0, hn⟩ then residueSection K c + chosenUniformizer K * p'.2 ⟨0, hn⟩
        else p'.2 j)
  else (⟨(p'.1.val - q) + 1, by omega⟩, p'.2)

private noncomputable def subdivideOneCoordinateHomeo (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    DisjointPolydisc K r n ≃ₜ DisjointPolydisc K (r + (Nat.card 𝓀[K] - 1)) n := by
  classical
  let q := Nat.card 𝓀[K]; let eRes := subdivideResidueEquiv K
  have hleft : Function.LeftInverse (subdivideBwd K hr hn) (subdivideFwd K hn) := fun p ↦ by
    dsimp only [subdivideFwd, subdivideBwd]; split_ifs with hp0 hlt
    · refine Prod.ext (Fin.ext hp0.symm) (funext fun j ↦ ?_)
      by_cases hj : j = ⟨0, hn⟩
      · simp only [hj, ite_true]
        rw [show (⟨(eRes.symm (subdivideDecomp K (p.2 ⟨0, hn⟩)).1).val, hlt⟩ : Fin q) =
          eRes.symm (subdivideDecomp K (p.2 ⟨0, hn⟩)).1 from Fin.ext rfl, Equiv.apply_symm_apply]
        exact (subdivideDecomp_spec K (p.2 ⟨0, hn⟩)).symm
      · simp only [hj, ite_false]
    · exact False.elim (hlt (eRes.symm _).isLt)
    · exfalso; dsimp only at *; omega
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  have hright : Function.RightInverse (subdivideBwd K hr hn) (subdivideFwd K hn) := fun p' ↦ by
    dsimp only [subdivideFwd, subdivideBwd]; split_ifs with hq hp0
    · have h1 : subdivideDecomp K (residueSection K (eRes ⟨p'.1.val, hq⟩) +
          chosenUniformizer K * p'.2 ⟨0, hn⟩) = (eRes ⟨p'.1.val, hq⟩, p'.2 ⟨0, hn⟩) :=
        subdivideDecomp_unique K _ _
      refine Prod.ext (Fin.ext ?_) (funext fun j ↦ ?_)
      · dsimp only; simp only [ite_true]; rw [h1]
        exact congrArg Fin.val (eRes.symm_apply_apply ⟨p'.1.val, hq⟩)
      · by_cases hj : j = ⟨0, hn⟩
        · simp only [hj, ite_true]; exact congrArg Prod.snd h1
        · simp only [hj, ite_false]
    · exact False.elim (hp0 rfl)
    · exfalso; omega
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  have hcont_inv : Continuous (subdivideBwd K hr hn) := by
    rw [continuous_iff_continuousAt]; intro p'
    have hU : IsOpen {x : DisjointPolydisc K (r + (q - 1)) n | x.1 = p'.1} :=
      (isOpen_discrete {p'.1}).preimage continuous_fst
    by_cases hq : p'.1.val < q
    · have hev : subdivideBwd K hr hn =ᶠ[𝓝 p'] fun x ↦ (⟨0, hr⟩, fun j ↦
          if j = ⟨0, hn⟩ then residueSection K (eRes ⟨p'.1.val, hq⟩) +
            chosenUniformizer K * x.2 ⟨0, hn⟩
          else x.2 j) := by
        filter_upwards [hU.mem_nhds rfl] with x hx
        have hx' : x.1 = p'.1 := hx
        have hxq : x.1.val < Nat.card 𝓀[K] := hx' ▸ hq
        dsimp only [subdivideBwd]; rw [dite_eq_left hxq]
        refine Prod.ext rfl (funext fun j ↦ ?_)
        rw [show (⟨x.1.val, hxq⟩ : Fin q) = ⟨p'.1.val, hq⟩ from
          Fin.ext (congrArg (Fin.val : Fin (r + (q - 1)) → ℕ) hx')]
      refine ContinuousAt.congr ?_ hev.symm
      refine ContinuousAt.prodMk continuousAt_const (continuousAt_pi.mpr fun j ↦ ?_)
      by_cases hj : j = ⟨0, hn⟩
      · simp only [hj, ite_true]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply (⟨0, hn⟩ : Fin n)).continuousAt.comp continuous_snd.continuousAt))
      · simp only [hj, ite_false]
        exact (continuous_apply j).continuousAt.comp continuous_snd.continuousAt
    · have hev : subdivideBwd K hr hn =ᶠ[𝓝 p'] fun x ↦ (⟨(p'.1.val - q) + 1, by
          have := p'.1.isLt; have : 1 ≤ q := Nat.card_pos; omega⟩, x.2) := by
        filter_upwards [hU.mem_nhds rfl] with x hx
        have hxq : ¬ x.1.val < q := fun hlt ↦ hq (hx ▸ hlt)
        dsimp only [subdivideBwd]; rw [dite_eq_right hxq]
        exact Prod.ext (Fin.ext (congrArg (fun a ↦ a - q + 1) (congrArg Fin.val hx))) rfl
      exact (continuousAt_const.prodMk continuous_snd.continuousAt).congr hev.symm
  exact (hcont_inv.homeoOfEquivCompactToT2
    (f := ⟨subdivideBwd K hr hn, subdivideFwd K hn, hright, hleft⟩)).symm

/-- Subdividing coordinate `⟨0, hn⟩` of component `⟨0, hr⟩` into `q = Nat.card 𝓀[K]` cosets
`residueSection K c + ϖ₀ * y₀` (leaving coordinates `j ≠ ⟨0, hn⟩` unchanged) gives an explicit
$p$-adic analytic isomorphism
$$r \cdot \mathcal{O}_K^n \;\cong\; (r + q - 1) \cdot \mathcal{O}_K^n$$
for all $r \ge 1$ and $n \ge 1$. -/
noncomputable def subdivideOneCoordinateIso (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    AnalyticManifoldIso K n (DisjointPolydisc K r n)
      (DisjointPolydisc K (r + (Nat.card 𝓀[K] - 1)) n) := by
  classical
  let q := Nat.card 𝓀[K]; let ϖ₀ := chosenUniformizer K
  have hϖ_ne : (ϖ₀ : K) ≠ 0 := fun h ↦ (chosenUniformizer_irreducible K).ne_zero (Subtype.ext h)
  let eRes := subdivideResidueEquiv K; let hHomeo := subdivideOneCoordinateHomeo K hr hn
  refine AnalyticManifoldIso.ofHomeomorph hHomeo (fun e₁ he₁ e₂ he₂ ↦ ?_)
    (fun e₂ he₂ e₁ he₁ ↦ ?_)
  · rcases he₁ with ⟨i₁, rfl⟩; rcases he₂ with ⟨i₂, rfl⟩
    let dom := (disjointPolydiscChart K r n i₁).target ∩ (disjointPolydiscChart K r n i₁).symm ⁻¹'
      (hHomeo ⁻¹' (disjointPolydiscChart K (r + (q - 1)) n i₂).source)
    have hdom_open : IsOpen dom :=
      (disjointPolydiscChart K r n i₁).continuousOn_invFun.isOpen_inter_preimage
        (disjointPolydiscChart K r n i₁).open_target
        (hHomeo.continuous_toFun.isOpen_preimage _
          (disjointPolydiscChart K (r + (q - 1)) n i₂).open_source)
    by_cases hi₁ : i₁.val = 0
    · by_cases hi₂ : i₂.val < q
      · let c := eRes ⟨i₂.val, hi₂⟩
        refine isPadicAnalyticOn_singleCoordAffine_congr K ⟨0, hn⟩
          (-(residueSection K c : K) * (ϖ₀ : K)⁻¹) (ϖ₀ : K)⁻¹ hdom_open fun z hz ↦ ?_
        have hsrc : (subdivideFwd K hn ((disjointPolydiscChart K r n i₁).symm z)).1 = i₂ := hz.2
        change _ = (disjointPolydiscChart K (r + (q - 1)) n i₂)
          (subdivideFwd K hn ((disjointPolydiscChart K r n i₁).symm z))
        have hp0 : ((disjointPolydiscChart K r n i₁).symm z).1.val = 0 := hi₁
        dsimp only [subdivideFwd] at hsrc ⊢; rw [dite_eq_left hp0] at hsrc ⊢
        have hc_eq : (subdivideDecomp K (((disjointPolydiscChart K r n i₁).symm z).2 ⟨0, hn⟩)).1 =
            c := by
          have hval : (⟨(eRes.symm (subdivideDecomp K
              (((disjointPolydiscChart K r n i₁).symm z).2 ⟨0, hn⟩)).1).val,
              (eRes.symm _).isLt⟩ : Fin q).val = (⟨i₂.val, hi₂⟩ : Fin q).val :=
            congrArg (Fin.val : Fin (r + (q - 1)) → ℕ) hsrc
          simpa [c] using congrArg eRes (Fin.ext hval)
        ext j; have hzj := disjointPolydiscChart_symm_snd_of_mem K r n i₁ hz.1 j
        by_cases hj : j = ⟨0, hn⟩
        · have hdec : z ⟨0, hn⟩ = (residueSection K c : K) + (ϖ₀ : K) *
              ((subdivideDecomp K (((disjointPolydiscChart K r n i₁).symm z).2 ⟨0,
                hn⟩)).2 : K) := by
            rw [← disjointPolydiscChart_symm_snd_of_mem K r n i₁ hz.1 ⟨0, hn⟩, ← hc_eq]
            exact congrArg Subtype.val
              (subdivideDecomp_spec K (((disjointPolydiscChart K r n i₁).symm z).2 ⟨0, hn⟩))
          simp only [disjointPolydiscChart_apply, hj, ite_true]; rw [hdec]; field_simp [hϖ_ne]
          ring
        · simp only [disjointPolydiscChart_apply, hj, ite_false]; exact hzj.symm
      · refine isPadicAnalyticOn_disjointPolydisc_empty_overlap K i₁ i₂ hHomeo _ fun z _ hsrc ↦ ?_
        have hp0 : ((disjointPolydiscChart K r n i₁).symm z).1.val = 0 := hi₁
        change (subdivideFwd K hn ((disjointPolydiscChart K r n i₁).symm z)).1 = i₂ at hsrc
        dsimp only [subdivideFwd] at hsrc; rw [dite_eq_left hp0] at hsrc
        exact hi₂ (congrArg (Fin.val : Fin (r + (q - 1)) → ℕ) hsrc ▸ (eRes.symm _).isLt)
    · by_cases hi₂ : i₂.val = q + (i₁.val - 1)
      · refine isPadicAnalyticOn_id_congr K hdom_open fun z hz ↦ ?_
        have hp0 : ¬ ((disjointPolydiscChart K r n i₁).symm z).1.val = 0 := hi₁
        change _ = (disjointPolydiscChart K (r + (q - 1)) n i₂)
          (subdivideFwd K hn ((disjointPolydiscChart K r n i₁).symm z))
        dsimp only [subdivideFwd]; rw [dite_eq_right hp0]
        ext j; exact (disjointPolydiscChart_symm_snd_of_mem K r n i₁ hz.1 j).symm
      · refine isPadicAnalyticOn_disjointPolydisc_empty_overlap K i₁ i₂ hHomeo _ fun z _ hsrc ↦ ?_
        have hp0 : ¬ ((disjointPolydiscChart K r n i₁).symm z).1.val = 0 := hi₁
        change (subdivideFwd K hn ((disjointPolydiscChart K r n i₁).symm z)).1 = i₂ at hsrc
        dsimp only [subdivideFwd] at hsrc; rw [dite_eq_right hp0] at hsrc
        exact hi₂ (congrArg (Fin.val : Fin (r + (q - 1)) → ℕ) hsrc).symm
  · rcases he₂ with ⟨i₂, rfl⟩; rcases he₁ with ⟨i₁, rfl⟩
    let dom := (disjointPolydiscChart K (r + (q - 1)) n i₂).target ∩
      (disjointPolydiscChart K (r + (q - 1)) n i₂).symm ⁻¹'
        (hHomeo.symm ⁻¹' (disjointPolydiscChart K r n i₁).source)
    have hdom_open : IsOpen dom :=
      (disjointPolydiscChart K (r + (q - 1)) n i₂).continuousOn_invFun.isOpen_inter_preimage
        (disjointPolydiscChart K (r + (q - 1)) n i₂).open_target
        (hHomeo.continuous_invFun.isOpen_preimage _ (disjointPolydiscChart K r n i₁).open_source)
    by_cases hi₂ : i₂.val < q
    · by_cases hi₁ : i₁.val = 0
      · refine isPadicAnalyticOn_singleCoordAffine_congr K ⟨0, hn⟩
          (residueSection K (eRes ⟨i₂.val, hi₂⟩) : K) (ϖ₀ : K) hdom_open fun z hz ↦ ?_
        have hqlt : ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z).1.val < q := hi₂
        change _ = (disjointPolydiscChart K r n i₁)
          (subdivideBwd K hr hn ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z))
        dsimp only [subdivideBwd]; rw [dite_eq_left hqlt]
        ext j; have hzj := disjointPolydiscChart_symm_snd_of_mem K (r + (q - 1)) n i₂ hz.1 j
        by_cases hj : j = ⟨0, hn⟩
        · rw [disjointPolydiscChart_apply]; simp only [hj, ite_true]; push_cast
          rw [disjointPolydiscChart_symm_snd_of_mem K (r + (q - 1)) n i₂ hz.1 ⟨0, hn⟩]; rfl
        · rw [disjointPolydiscChart_apply]; simp only [hj, ite_false]; exact hzj.symm
      · refine isPadicAnalyticOn_disjointPolydisc_empty_overlap K i₂ i₁ hHomeo.symm _
          fun z _ hsrc ↦ ?_
        have hqlt : ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z).1.val < q := hi₂
        change (subdivideBwd K hr hn
          ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z)).1 = i₁ at hsrc
        dsimp only [subdivideBwd] at hsrc; rw [dite_eq_left hqlt] at hsrc
        exact hi₁ (congrArg Fin.val hsrc).symm
    · by_cases hi₁ : i₁.val = (i₂.val - q) + 1
      · refine isPadicAnalyticOn_id_congr K hdom_open fun z hz ↦ ?_
        have hqlt : ¬ ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z).1.val < q := hi₂
        change _ = (disjointPolydiscChart K r n i₁)
          (subdivideBwd K hr hn ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z))
        dsimp only [subdivideBwd]; rw [dite_eq_right hqlt]
        ext j; exact (disjointPolydiscChart_symm_snd_of_mem K (r + (q - 1)) n i₂ hz.1 j).symm
      · refine isPadicAnalyticOn_disjointPolydisc_empty_overlap K i₂ i₁ hHomeo.symm _
          fun z _ hsrc ↦ ?_
        have hqlt : ¬ ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z).1.val < q := hi₂
        change (subdivideBwd K hr hn
          ((disjointPolydiscChart K (r + (q - 1)) n i₂).symm z)).1 = i₁ at hsrc
        dsimp only [subdivideBwd] at hsrc; rw [dite_eq_right hqlt] at hsrc
        exact hi₁ (congrArg Fin.val hsrc).symm

section SubdivideAPI

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)

/-- `subdivideOneCoordinateIso` shifts any nonzero polydisc component index `i` (`i.1 ≠ 0`) to
`Nat.card 𝓀[K] + (i.1 - 1)` while preserving all coordinates `x`. -/
theorem subdivideOneCoordinateIso_apply_of_ne_zero {i : Fin r} (hi : i.val ≠ 0) (x : Fin n → 𝒪[K]) :
    (subdivideOneCoordinateIso K hr hn).toHomeomorph (i, x) =
      (⟨Nat.card 𝓀[K] + (i.val - 1), by have := i.isLt; omega⟩, x) := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change subdivideFwd K hn (i, x) = _; dsimp only [subdivideFwd]; rw [dite_eq_right hi]

/-- `subdivideOneCoordinateIso` maps the `0`-th polydisc component into components with index
`< Nat.card 𝓀[K]`. -/
theorem subdivideOneCoordinateIso_apply_zero_fst_lt (x : Fin n → 𝒪[K]) :
    ((subdivideOneCoordinateIso K hr hn).toHomeomorph (⟨0, hr⟩, x)).1.val < Nat.card 𝓀[K] := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change (subdivideFwd K hn (⟨0, hr⟩, x)).1.val < _
  dsimp only [subdivideFwd]; rw [dite_eq_left rfl]; exact ((subdivideResidueEquiv K).symm _).isLt

/-- On component `0`, `subdivideOneCoordinateIso` leaves coordinates `j ≠ ⟨0, hn⟩` unchanged. -/
theorem subdivideOneCoordinateIso_apply_zero_snd_of_ne (x : Fin n → 𝒪[K]) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    ((subdivideOneCoordinateIso K hr hn).toHomeomorph (⟨0, hr⟩, x)).2 j = x j := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change (subdivideFwd K hn (⟨0, hr⟩, x)).2 j = _
  dsimp only [subdivideFwd]; rw [dite_eq_left rfl]; simp [hj]

/-- The inverse of `subdivideOneCoordinateIso` sends components `i'.1 < Nat.card 𝓀[K]` back to
component `⟨0, hr⟩`. -/
theorem subdivideOneCoordinateIso_symm_apply_fst_of_lt {i' : Fin (r + (Nat.card 𝓀[K] - 1))}
    (hq : i'.val < Nat.card 𝓀[K]) (y : Fin n → 𝒪[K]) :
    ((subdivideOneCoordinateIso K hr hn).toHomeomorph.symm (i', y)).1 = ⟨0, hr⟩ := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change (subdivideBwd K hr hn (i', y)).1 = _; dsimp only [subdivideBwd]; rw [dite_eq_left hq]

/-- On components `i'.1 < Nat.card 𝓀[K]`, the inverse of `subdivideOneCoordinateIso` leaves
coordinates `j ≠ ⟨0, hn⟩` unchanged. -/
theorem subdivideOneCoordinateIso_symm_apply_snd_of_ne {i' : Fin (r + (Nat.card 𝓀[K] - 1))}
    (hq : i'.val < Nat.card 𝓀[K]) (y : Fin n → 𝒪[K]) {j : Fin n} (hj : j ≠ ⟨0, hn⟩) :
    ((subdivideOneCoordinateIso K hr hn).toHomeomorph.symm (i', y)).2 j = y j := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change (subdivideBwd K hr hn (i', y)).2 j = _
  dsimp only [subdivideBwd]; rw [dite_eq_left hq]; simp [hj]

/-- The inverse of `subdivideOneCoordinateIso` shifts components `i'.1 ≥ Nat.card 𝓀[K]` back to
`(i'.1 - Nat.card 𝓀[K]) + 1` while preserving all coordinates `y`. -/
theorem subdivideOneCoordinateIso_symm_apply_of_le {i' : Fin (r + (Nat.card 𝓀[K] - 1))}
    (hq : Nat.card 𝓀[K] ≤ i'.val) (y : Fin n → 𝒪[K]) :
    (subdivideOneCoordinateIso K hr hn).toHomeomorph.symm (i', y) =
      (⟨(i'.val - Nat.card 𝓀[K]) + 1, by
        have := i'.isLt; have : 1 ≤ Nat.card 𝓀[K] := Nat.card_pos; omega⟩, y) := by
  unfold subdivideOneCoordinateIso; rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  change subdivideBwd K hr hn (i', y) = _
  dsimp only [subdivideBwd]; rw [dite_eq_right (not_lt.mpr hq)]

end SubdivideAPI

/-- For $r, r' \ge 1$ and $n \ge 1$, whenever $r \equiv r' \pmod{q - 1}$ where $q = \lvert \kappa_K
\rvert$, the disjoint polydisc manifolds $r \cdot \mathcal{O}_K^n$ and $r' \cdot \mathcal{O}_K^n$
are $p$-adic analytically isomorphic (proved under standard Lean axioms). -/
theorem disjointPolydisc_analyticIso_of_modEq (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r r' n : ℕ}
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hn : 1 ≤ n)
    (hmod : r ≡ r' [MOD Nat.card 𝓀[K] - 1]) :
    Nonempty (AnalyticManifoldIso K n (DisjointPolydisc K r n) (DisjointPolydisc K r' n)) := by
  let step := Nat.card 𝓀[K] - 1
  have hadd_mul : ∀ (a m : ℕ), 1 ≤ a →
      Nonempty (AnalyticManifoldIso K n (DisjointPolydisc K a n)
        (DisjointPolydisc K (a + m * step) n)) := by
    intro a m ha
    induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨AnalyticManifoldIso.refl K n (DisjointPolydisc K a n)⟩
    | succ m ih =>
      obtain ⟨f⟩ := ih
      have ha' : 1 ≤ a + m * step := by omega
      have heq : a + (m + 1) * step = (a + m * step) + step := by ring
      rw [heq]
      exact ⟨f.trans (subdivideOneCoordinateIso K ha' hn)⟩
  rcases le_or_gt r r' with hle | hgt
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hr'_eq : r' = r + m * step := by
      dsimp only [step] at hm ⊢; rw [Nat.mul_comm] at hm; omega
    subst hr'_eq; exact hadd_mul r m hr
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod.symm
    have hr_eq : r = r' + m * step := by
      dsimp only [step] at hm ⊢; rw [Nat.mul_comm] at hm; omega
    subst hr_eq; obtain ⟨f⟩ := hadd_mul r' m hr'; exact ⟨f.symm⟩

/-- Sharpness of `1 ≤ n`: in dimension `0`, distinct numbers of points `r ≠ r'` yield
non-isomorphic $0$-dimensional manifolds `DisjointPolydisc K r 0` and
`DisjointPolydisc K r' 0`. -/
theorem not_disjointPolydisc_analyticIso_of_zero_dim (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r r' : ℕ} (hrr' : r ≠ r') :
    IsEmpty (AnalyticManifoldIso K 0 (DisjointPolydisc K r 0) (DisjointPolydisc K r' 0)) :=
  ⟨fun f ↦ by
    have heqv : Fin r ≃ Fin r' :=
      (Equiv.prodUnique (Fin r) (Fin 0 → 𝒪[K])).symm.trans
        (f.toEquiv.trans (Equiv.prodUnique (Fin r') (Fin 0 → 𝒪[K])))
    have hcard := Fintype.card_congr heqv
    simp only [Fintype.card_fin] at hcard
    exact hrr' hcard⟩

end AnalyticIso

/-! ### 5. Nowhere Vanishing Analytic $n$-Forms, Pullback, and Volume Measures -/

section AnalyticFormsAndVolume

/-- A nowhere vanishing analytic differential $n$-form $\omega$ on a $p$-adic analytic
$n$-manifold `X`, represented on charts `e ∈ atlas (Fin n → K) X` by nowhere-vanishing
analytic density functions `coeff e : (Fin n → K) → K` satisfying the Jacobian determinant
cocycle transformation law on chart overlaps. -/
@[ext]
structure NowhereVanishingAnalyticForm (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) (X : Type v)
    [TopologicalSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] where
  /-- Local analytic coefficient `f_U` in `ω|_U = f_U dx_1 ∧ ... ∧ dx_n`. -/
  coeff : OpenPartialHomeomorph X (Fin n → K) → (Fin n → K) → K
  /-- `coeff e` is locally analytic on `e.target` for every chart `e` in the atlas. -/
  analyticOn_coeff : ∀ e ∈ atlas (Fin n → K) X,
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    AnalyticOnNhd K (coeff e) e.target
  /-- `coeff e` is nowhere vanishing on `e.target`. -/
  coeff_ne_zero : ∀ e ∈ atlas (Fin n → K) X, ∀ z ∈ e.target, coeff e z ≠ 0
  /-- Jacobian cocycle law: `f_U(z) = f_V((ψ ∘ φ⁻¹)(z)) · det(D(ψ ∘ φ⁻¹)(z))` on overlaps. -/
  cocycle : ∀ e₁ ∈ atlas (Fin n → K) X,
    ∀ e₂ ∈ atlas (Fin n → K) X,
    ∀ z ∈ (e₁.symm ≫ₕ e₂).source,
      let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      coeff e₁ z = coeff e₂ ((e₁.symm ≫ₕ e₂) z) *
        (fderiv K (e₁.symm ≫ₕ e₂) z).toMatrix'.det

section JacobianDet

private theorem analyticAt_det_pure {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n : ℕ} {ψ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z₀ : Fin n → 𝕜} (hψ : AnalyticAt 𝕜 ψ z₀) :
    AnalyticAt 𝕜 (fun z ↦ (fderiv 𝕜 ψ z).toMatrix'.det) z₀ := by
  classical
  have hentry : ∀ i j : Fin n, AnalyticAt 𝕜 (fun z ↦ (fderiv 𝕜 ψ z).toMatrix' i j) z₀ :=
    fun i j ↦ by
      let ev : ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) →L[𝕜] 𝕜 :=
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ 𝕜) i).comp
          (ContinuousLinearMap.apply 𝕜 (Fin n → 𝕜) (Pi.single j 1))
      have hev : (fun z ↦ (fderiv 𝕜 ψ z).toMatrix' i j) = ev ∘ fderiv 𝕜 ψ := by
        ext z; exact LinearMap.toMatrix'_apply (fderiv 𝕜 ψ z : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) i j
      rw [hev]; exact (ev.analyticAt (fderiv 𝕜 ψ z₀)).comp hψ.fderiv
  have hdet : (fun z ↦ (fderiv 𝕜 ψ z).toMatrix'.det) =
      ∑ σ : Equiv.Perm (Fin n), fun z ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        ∏ i : Fin n, (fderiv 𝕜 ψ z).toMatrix' (σ i) i := by
    ext z; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine Finset.analyticAt_sum Finset.univ fun σ _ ↦ analyticAt_const.mul ?_
  convert Finset.analyticAt_prod Finset.univ fun i _ ↦ hentry (σ i) i; simp

private theorem analyticAt_det_transport {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτ : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    {ψ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z₀ : Fin n → 𝕜} (hψ : AnalyticAt 𝕜 ψ z₀) :
    AnalyticAt 𝕜 (fun z ↦
      (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi ψ z).toMatrix'.det) z₀ := by
  cases hτ; rw [pi_normedTopologicalSpace_pure n]; exact analyticAt_det_pure hψ

private theorem fderiv_comp_det_transport {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτ : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    {φ₁ φ₂ ψ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z : Fin n → 𝕜}
    (hφ₂ : AnalyticAt 𝕜 φ₂ (φ₁ z)) (hφ₁ : AnalyticAt 𝕜 φ₁ z)
    (hev : ψ =ᶠ[@nhds (Fin n → 𝕜) τPi z] φ₂ ∘ φ₁) :
    (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi ψ z).toMatrix'.det =
      (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi φ₂ (φ₁ z)).toMatrix'.det *
      (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi φ₁ z).toMatrix'.det := by
  cases hτ
  have hev' : ψ =ᶠ[𝓝 z] φ₂ ∘ φ₁ := by rwa [← pi_normedTopologicalSpace_pure n]
  have hcomp : fderiv 𝕜 ψ z = (fderiv 𝕜 φ₂ (φ₁ z)).comp (fderiv 𝕜 φ₁ z) := by
    simpa only [pi_normedTopologicalSpace_pure n] using
      (Filter.EventuallyEq.fderiv_eq hev').trans
        (fderiv_comp z hφ₂.differentiableAt hφ₁.differentiableAt)
  rw [pi_normedTopologicalSpace_pure n, hcomp]
  change (LinearMap.toMatrix' ((fderiv 𝕜 φ₂ (φ₁ z) : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).comp
    (fderiv 𝕜 φ₁ z : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)))).det = _
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul]

private theorem fderiv_inv_det_ne_zero_transport {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτ : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    {φ ψ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z : Fin n → 𝕜}
    (hψ : AnalyticAt 𝕜 ψ (φ z)) (hφ : AnalyticAt 𝕜 φ z)
    (hev : ψ ∘ φ =ᶠ[@nhds (Fin n → 𝕜) τPi z] id) :
    (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi φ z).toMatrix'.det ≠ 0 := by
  cases hτ
  have hev' : ψ ∘ φ =ᶠ[𝓝 z] id := by rwa [← pi_normedTopologicalSpace_pure n]
  have hcomp : (fderiv 𝕜 ψ (φ z)).comp (fderiv 𝕜 φ z) =
      ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := by
    simpa only [pi_normedTopologicalSpace_pure n] using
      (fderiv_comp z hψ.differentiableAt hφ.differentiableAt).symm.trans
        ((Filter.EventuallyEq.fderiv_eq hev').trans fderiv_id)
  have hm := congrArg (fun L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) ↦
    (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).toMatrix'.det) hcomp
  change (LinearMap.toMatrix' ((fderiv 𝕜 ψ (φ z) : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).comp
    (fderiv 𝕜 φ z : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)))).det =
    (LinearMap.toMatrix' (LinearMap.id : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜))).det at hm
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul, LinearMap.toMatrix'_id, Matrix.det_one] at hm
  exact right_ne_zero_of_mul_eq_one hm

private theorem fderiv_id_eventuallyEq_transport {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτ : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    {φ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z : Fin n → 𝕜}
    (hev : φ =ᶠ[@nhds (Fin n → 𝕜) τPi z] id) :
    @fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi φ z =
      ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := by
  cases hτ
  have hev' : φ =ᶠ[𝓝 z] id := by rwa [← pi_normedTopologicalSpace_pure n]
  simpa only [pi_normedTopologicalSpace_pure n] using
    (Filter.EventuallyEq.fderiv_eq hev').trans (fderiv_id (𝕜 := 𝕜) (E := Fin n → 𝕜))

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- If `ψ : (Fin n → K) → (Fin n → K)` is analytic at `z₀`, then its Jacobian determinant
`z ↦ (fderiv K ψ z).toMatrix'.det` is analytic at `z₀`. -/
theorem analyticAt_jacobianDet {n : ℕ} {ψ : (Fin n → K) → (Fin n → K)} {z₀ : Fin n → K}
    (hψ : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
          AnalyticAt K ψ z₀) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    AnalyticAt K (fun z ↦ (fderiv K ψ z).toMatrix'.det) z₀ :=
  @analyticAt_det_transport K (TauCeti.normalizedNontriviallyNormedField K)
    (TauCeti.normalizedNormedField_completeSpace K) n _ (pi_normedTopologicalSpace_eq K n) ψ z₀ hψ

/-- Chain rule for Jacobian determinants of locally analytic maps on `Fin n → K` agreeing
with a composition on a neighborhood of `z`. -/
theorem jacobianDet_comp_of_eventuallyEq {n : ℕ}
    {φ₁ φ₂ ψ : (Fin n → K) → (Fin n → K)} {z : Fin n → K}
    (hφ₂ : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
           AnalyticAt K φ₂ (φ₁ z))
    (hφ₁ : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
           AnalyticAt K φ₁ z)
    (hev : ψ =ᶠ[𝓝 z] φ₂ ∘ φ₁) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    (fderiv K ψ z).toMatrix'.det =
      (fderiv K φ₂ (φ₁ z)).toMatrix'.det * (fderiv K φ₁ z).toMatrix'.det :=
  @fderiv_comp_det_transport K (TauCeti.normalizedNontriviallyNormedField K) n _
    (pi_normedTopologicalSpace_eq K n) φ₁ φ₂ ψ z hφ₂ hφ₁ hev

/-- Nonvanishing of the Jacobian determinant for a locally analytic map `φ` admitting a
locally analytic left inverse `ψ` near `z`. -/
theorem jacobianDet_ne_zero_of_leftInverse {n : ℕ}
    {φ ψ : (Fin n → K) → (Fin n → K)} {z : Fin n → K}
    (hψ : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
          AnalyticAt K ψ (φ z))
    (hφ : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
          AnalyticAt K φ z)
    (hev : ψ ∘ φ =ᶠ[𝓝 z] id) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    (fderiv K φ z).toMatrix'.det ≠ 0 :=
  @fderiv_inv_det_ne_zero_transport K (TauCeti.normalizedNontriviallyNormedField K) n _
    (pi_normedTopologicalSpace_eq K n) φ ψ z hψ hφ hev

end JacobianDet

section PullbackTopForm

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {X : Type v} {Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
  [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]

omit [HasGroupoid X (analyticGroupoid K n)] in
private theorem pullbackTopForm_analyticOn_coeff (f : AnalyticManifoldIso K n X Y)
    (ωY : NowhereVanishingAnalyticForm K n Y)
    (e : OpenPartialHomeomorph X (Fin n → K)) (he : e ∈ atlas (Fin n → K) X) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    AnalyticOnNhd K (fun z ↦
      let c := chartAt (Fin n → K) (f.toEquiv (e.symm z))
      ωY.coeff c (c (f.toEquiv (e.symm z))) *
        (fderiv K (c ∘ f.toEquiv ∘ e.symm) z).toMatrix'.det) e.target := by
  dsimp only
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  intro z₀ hz₀
  let y₀ : Y := f.toEquiv (e.symm z₀)
  let c₀ := chartAt (Fin n → K) y₀
  have hc₀_atlas : c₀ ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y₀
  have hy₀_src : y₀ ∈ c₀.source := mem_chart_source (Fin n → K) y₀
  let U := e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' c₀.source)
  have hU_open : IsOpen U := e.continuousOn_invFun.isOpen_inter_preimage e.open_target
    (f.continuous_toFun.isOpen_preimage _ c₀.open_source)
  let ψ : (Fin n → K) → (Fin n → K) := c₀ ∘ f.toEquiv ∘ e.symm
  have hψ_ana : AnalyticAt K ψ z₀ :=
    (isPadicAnalyticOn_iff K n _ _).mp
      (AnalyticManifoldIso.analyticOn_chart f e he c₀ hc₀_atlas) z₀ ⟨hz₀, hy₀_src⟩
  have hω_ana : AnalyticAt K (ωY.coeff c₀) (ψ z₀) :=
    ωY.analyticOn_coeff c₀ hc₀_atlas (ψ z₀) (c₀.map_source hy₀_src)
  have hprod_ana : AnalyticAt K (fun z ↦ ωY.coeff c₀ (ψ z) * (fderiv K ψ z).toMatrix'.det) z₀ :=
    (hω_ana.comp hψ_ana).mul (analyticAt_jacobianDet hψ_ana)
  have hev₀ : (fun z ↦ ωY.coeff c₀ (ψ z) * (fderiv K ψ z).toMatrix'.det) =ᶠ[𝓝 z₀]
      (fun z ↦ let c := chartAt (Fin n → K) (f.toEquiv (e.symm z))
        ωY.coeff c (c (f.toEquiv (e.symm z))) *
          (fderiv K (c ∘ f.toEquiv ∘ e.symm) z).toMatrix'.det) := by
    filter_upwards [hU_open.mem_nhds ⟨hz₀, hy₀_src⟩] with z hz
    let y : Y := f.toEquiv (e.symm z)
    let c := chartAt (Fin n → K) y
    have hc_atlas : c ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y
    have hy_src : y ∈ c.source := mem_chart_source (Fin n → K) y
    let φ₁ : (Fin n → K) → (Fin n → K) := c ∘ f.toEquiv ∘ e.symm
    let φ₂ : (Fin n → K) → (Fin n → K) := c.symm ≫ₕ c₀
    have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' c.source)) :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target
        (f.continuous_toFun.isOpen_preimage _ c.open_source)
    have hev : ψ =ᶠ[𝓝 z] φ₂ ∘ φ₁ := by
      filter_upwards [hV_open.mem_nhds ⟨hz.1, hy_src⟩] with w hw
      have hw_src : f.toEquiv (e.symm w) ∈ c.source := hw.2
      simp only [ψ, φ₁, φ₂, Function.comp_apply, trans_apply, c.left_inv hw_src]
    have hφ₁_ana : AnalyticAt K φ₁ z := (isPadicAnalyticOn_iff K n _ _).mp
      (AnalyticManifoldIso.analyticOn_chart f e he c hc_atlas) z ⟨hz.1, hy_src⟩
    have hw_trans : c y ∈ (c.symm ≫ₕ c₀).source := by
      refine ⟨c.map_source hy_src, ?_⟩
      change c.symm (c y) ∈ c₀.source
      rw [c.left_inv hy_src]; exact hz.2
    have hφ₂_ana : AnalyticAt K φ₂ (c y) := (isPadicAnalyticOn_iff K n _ _).mp
      ((mem_analyticGroupoid_iff K).mp (HasGroupoid.compatible hc_atlas hc₀_atlas)).1
      (c y) hw_trans
    have hdet_comp := jacobianDet_comp_of_eventuallyEq hφ₂_ana hφ₁_ana hev
    have hcoc := ωY.cocycle c hc_atlas c₀ hc₀_atlas (c y) hw_trans
    have hcy_eq : (c.symm ≫ₕ c₀) (c y) = c₀ y := by simp only [trans_apply, c.left_inv hy_src]
    dsimp only
    change ωY.coeff c₀ (c₀ y) * (fderiv K ψ z).toMatrix'.det =
      ωY.coeff c (c y) * (fderiv K φ₁ z).toMatrix'.det
    rw [hdet_comp, show (fderiv K φ₂ (φ₁ z)).toMatrix'.det =
      (fderiv K (c.symm ≫ₕ c₀) (c y)).toMatrix'.det from rfl, ← mul_assoc, ← hcy_eq, ← hcoc]
  have hnhds : @nhds (Fin n → K)
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _).toUniformSpace.toTopologicalSpace z₀ =
      𝓝 z₀ :=
    congrFun (congrArg (@nhds (Fin n → K)) (pi_normedTopologicalSpace_eq K n)) z₀
  exact hprod_ana.congr (hnhds.symm ▸ hev₀)

omit [HasGroupoid X (analyticGroupoid K n)] in
private theorem pullbackTopForm_coeff_ne_zero (f : AnalyticManifoldIso K n X Y)
    (ωY : NowhereVanishingAnalyticForm K n Y)
    (e : OpenPartialHomeomorph X (Fin n → K)) (he : e ∈ atlas (Fin n → K) X)
    (z : Fin n → K) (hz : z ∈ e.target) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    let c := chartAt (Fin n → K) (f.toEquiv (e.symm z))
    ωY.coeff c (c (f.toEquiv (e.symm z))) *
      (fderiv K (c ∘ f.toEquiv ∘ e.symm) z).toMatrix'.det ≠ 0 := by
  dsimp only
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  let y : Y := f.toEquiv (e.symm z); let c := chartAt (Fin n → K) y
  have hc_atlas : c ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y
  have hy_src : y ∈ c.source := mem_chart_source (Fin n → K) y
  have h1 : ωY.coeff c (c y) ≠ 0 := ωY.coeff_ne_zero c hc_atlas (c y) (c.map_source hy_src)
  let φ : (Fin n → K) → (Fin n → K) := c ∘ f.toEquiv ∘ e.symm
  let ψ : (Fin n → K) → (Fin n → K) := e ∘ f.toEquiv.symm ∘ c.symm
  have hφ_ana : AnalyticAt K φ z := (isPadicAnalyticOn_iff K n _ _).mp
    (AnalyticManifoldIso.analyticOn_chart f e he c hc_atlas) z ⟨hz, hy_src⟩
  have hψ_ana : AnalyticAt K ψ (c y) := by
    refine (isPadicAnalyticOn_iff K n _ _).mp
      (AnalyticManifoldIso.analyticOn_chart_symm f c hc_atlas e he) (c y)
      ⟨c.map_source hy_src, ?_⟩
    rw [mem_preimage, mem_preimage, c.left_inv hy_src]
    change f.toEquiv.symm (f.toEquiv (e.symm z)) ∈ e.source
    rw [Equiv.symm_apply_apply]; exact e.map_target hz
  have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' c.source)) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target
      (f.continuous_toFun.isOpen_preimage _ c.open_source)
  have hev : ψ ∘ φ =ᶠ[𝓝 z] id := by
    filter_upwards [hV_open.mem_nhds ⟨hz, hy_src⟩] with w hw
    have hw_src : f.toEquiv (e.symm w) ∈ c.source := hw.2
    simp only [ψ, φ, Function.comp_apply, id_eq, c.left_inv hw_src, Equiv.symm_apply_apply,
      e.right_inv hw.1]
  exact mul_ne_zero h1 (jacobianDet_ne_zero_of_leftInverse hψ_ana hφ_ana hev)

private theorem pullbackTopForm_cocycle (f : AnalyticManifoldIso K n X Y)
    (ωY : NowhereVanishingAnalyticForm K n Y)
    (e₁ : OpenPartialHomeomorph X (Fin n → K)) (he₁ : e₁ ∈ atlas (Fin n → K) X)
    (e₂ : OpenPartialHomeomorph X (Fin n → K)) (he₂ : e₂ ∈ atlas (Fin n → K) X)
    (z : Fin n → K) (hz : z ∈ (e₁.symm ≫ₕ e₂).source) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    let c₁ := chartAt (Fin n → K) (f.toEquiv (e₁.symm z))
    let c₂ := chartAt (Fin n → K) (f.toEquiv (e₂.symm ((e₁.symm ≫ₕ e₂) z)))
    ωY.coeff c₁ (c₁ (f.toEquiv (e₁.symm z))) *
        (fderiv K (c₁ ∘ f.toEquiv ∘ e₁.symm) z).toMatrix'.det =
      (ωY.coeff c₂ (c₂ (f.toEquiv (e₂.symm ((e₁.symm ≫ₕ e₂) z)))) *
        (fderiv K (c₂ ∘ f.toEquiv ∘ e₂.symm) ((e₁.symm ≫ₕ e₂) z)).toMatrix'.det) *
      (fderiv K (e₁.symm ≫ₕ e₂) z).toMatrix'.det := by
  dsimp only
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hz2 : e₁.symm z ∈ e₂.source := hz.2
  have he2_inv : e₂.symm ((e₁.symm ≫ₕ e₂) z) = e₁.symm z := by
    simp only [trans_apply, e₂.left_inv hz2]
  let y : Y := f.toEquiv (e₁.symm z); let c := chartAt (Fin n → K) y
  have hc_atlas : c ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y
  have hy_src : y ∈ c.source := mem_chart_source (Fin n → K) y
  let z₂ : Fin n → K := (e₁.symm ≫ₕ e₂) z
  let φ₁ : (Fin n → K) → (Fin n → K) := e₁.symm ≫ₕ e₂
  let φ₂ : (Fin n → K) → (Fin n → K) := c ∘ f.toEquiv ∘ e₂.symm
  have hev : (c ∘ f.toEquiv ∘ e₁.symm) =ᶠ[𝓝 z] φ₂ ∘ φ₁ := by
    filter_upwards [(e₁.symm ≫ₕ e₂).open_source.mem_nhds hz] with w hw
    have hw2 : e₁.symm w ∈ e₂.source := hw.2
    simp only [φ₁, φ₂, Function.comp_apply, trans_apply, e₂.left_inv hw2]
  have hφ₁_ana : AnalyticAt K φ₁ z := (isPadicAnalyticOn_iff K n _ _).mp
    ((mem_analyticGroupoid_iff K).mp (HasGroupoid.compatible he₁ he₂)).1 z hz
  have hφ₂_ana : AnalyticAt K φ₂ z₂ := by
    refine (isPadicAnalyticOn_iff K n _ _).mp
      (AnalyticManifoldIso.analyticOn_chart f e₂ he₂ c hc_atlas) z₂ ⟨e₂.map_source hz2, ?_⟩
    change f.toEquiv (e₂.symm z₂) ∈ c.source; dsimp only [z₂]; rw [he2_inv]; exact hy_src
  have hdet_comp := jacobianDet_comp_of_eventuallyEq hφ₂_ana hφ₁_ana hev
  rw [he2_inv]
  change ωY.coeff c (c y) * (fderiv K (c ∘ f.toEquiv ∘ e₁.symm) z).toMatrix'.det =
    (ωY.coeff c (c y) * (fderiv K φ₂ z₂).toMatrix'.det) * (fderiv K φ₁ z).toMatrix'.det
  rw [hdet_comp, mul_assoc]

/-- Pullback `f^* ωY` of a nowhere vanishing analytic $n$-form `ωY` along a $p$-adic analytic
isomorphism `f : AnalyticManifoldIso K n X Y`. -/
noncomputable def pullbackTopForm (f : AnalyticManifoldIso K n X Y)
    (ωY : NowhereVanishingAnalyticForm K n Y) : NowhereVanishingAnalyticForm K n X where
  coeff e z :=
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    let c := chartAt (Fin n → K) (f.toEquiv (e.symm z))
    ωY.coeff c (c (f.toEquiv (e.symm z))) * (fderiv K (c ∘ f.toEquiv ∘ e.symm) z).toMatrix'.det
  analyticOn_coeff e he := pullbackTopForm_analyticOn_coeff f ωY e he
  coeff_ne_zero e he z hz := pullbackTopForm_coeff_ne_zero f ωY e he z hz
  cocycle e₁ he₁ e₂ he₂ z hz := pullbackTopForm_cocycle f ωY e₁ he₁ e₂ he₂ z hz

/-- Coefficient formula for `pullbackTopForm`. -/
@[simp]
theorem pullbackTopForm_coeff (f : AnalyticManifoldIso K n X Y)
    (ωY : NowhereVanishingAnalyticForm K n Y)
    (e : OpenPartialHomeomorph X (Fin n → K)) (z : Fin n → K) :
    (pullbackTopForm f ωY).coeff e z =
      let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      let c := chartAt (Fin n → K) (f.toEquiv (e.symm z))
      ωY.coeff c (c (f.toEquiv (e.symm z))) *
        (fderiv K (c ∘ f.toEquiv ∘ e.symm) z).toMatrix'.det := by
  unfold pullbackTopForm; rfl

end PullbackTopForm

section DisjointPolydiscMeasure

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical unit volume form $dx_1 \wedge \dots \wedge dx_n$ (`coeff = 1`) on
`DisjointPolydisc K r n`. -/
noncomputable def disjointPolydiscTopForm (r n : ℕ) :
    NowhereVanishingAnalyticForm K n (DisjointPolydisc K r n) := by
  refine
    { coeff := fun _ _ ↦ 1
      analyticOn_coeff := fun _ _ ↦ by
        let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
        exact analyticOnNhd_const
      coeff_ne_zero := fun _ _ _ _ ↦ one_ne_zero
      cocycle := fun e₁ he₁ e₂ he₂ z hz ↦ ?_ }
  rcases he₁ with ⟨i₁, rfl⟩; rcases he₂ with ⟨i₂, rfl⟩
  have h2 : ((disjointPolydiscChart K r n i₁).symm z).1 = i₂ := hz.2
  have hi : i₁ = i₂ := (disjointPolydiscChart_symm_fst K r n i₁ z).symm.trans h2
  subst hi
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hev : (↑((disjointPolydiscChart K r n i₁).symm ≫ₕ disjointPolydiscChart K r n i₁) :
      (Fin n → K) → (Fin n → K)) =ᶠ[@nhds (Fin n → K)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›)) z] id := by
    have hop : @IsOpen (Fin n → K)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›))
        ((disjointPolydiscChart K r n i₁).symm ≫ₕ disjointPolydiscChart K r n i₁).source :=
      ((disjointPolydiscChart K r n i₁).symm ≫ₕ disjointPolydiscChart K r n i₁).open_source
    filter_upwards [@IsOpen.mem_nhds (Fin n → K)
      (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›))
      z _ hop hz] with w hw
    exact (disjointPolydiscChart K r n i₁).right_inv hw.1
  have hid := @fderiv_id_eventuallyEq_transport K instNorm n _
    (pi_normedTopologicalSpace_eq K n) _ z hev
  dsimp only; rw [hid]; simp

/-- The unit differential `disjointPolydiscTopForm K r n` has constant coefficient `1` in every
chart. -/
@[simp]
theorem disjointPolydiscTopForm_coeff (r n : ℕ)
    (e : OpenPartialHomeomorph (DisjointPolydisc K r n) (Fin n → K)) (z : Fin n → K) :
    (disjointPolydiscTopForm K r n).coeff e z = 1 := by
  unfold disjointPolydiscTopForm; rfl

/-- A volume-form measure `μ_ω` on a $p$-adic analytic $n$-manifold `X` induced by a nowhere
vanishing analytic differential $n$-form `ω`: on every chart subset `A ⊆ e.source`,
`μ_ω(A) = ∫_{z ∈ e '' A} |f_e(z)|_K dz`. -/
@[ext]
structure AnalyticVolumeMeasure [MeasurableSpace K] [BorelSpace K] {n : ℕ} {X : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] (ω : NowhereVanishingAnalyticForm K n X) where
  /-- The glued Borel measure `μ_ω` on `X`. -/
  measure : Measure X
  /-- `μ_ω` is a finite measure on `X`. -/
  isFiniteMeasure : IsFiniteMeasure measure
  /-- Local chart integration formula: on any chart `e` and measurable subset `A ⊆ e.source`,
  `μ_ω(A)` equals the weighted Haar integral of `|ω.coeff e|` on `e '' A`. -/
  measure_eq_chart_integral : ∀ e ∈ atlas (Fin n → K) X,
    ∀ A : Set X, MeasurableSet A → A ⊆ e.source →
      measure A =
        ∫⁻ z in e '' A, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ω.coeff e z))
          ∂(haarProd K n)

/-- Measurability of the inverse chart `(disjointPolydiscChart K r n i).symm` into the product
measurable space on `DisjointPolydisc K r n`. -/
theorem measurable_disjointPolydiscChart_symm [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) (i : Fin r) : Measurable (disjointPolydiscChart K r n i).symm := by
  have _ : BorelSpace (𝒪[K]) := Subtype.borelSpace _
  have _ : SecondCountableTopology (𝒪[K]) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (Fin n → 𝒪[K]) := inferInstance
  have _ : BorelSpace (DisjointPolydisc K r n) := inferInstance
  exact (continuous_disjointPolydiscChart_symm K r n i).measurable

private theorem disjointPolydisc_sumMeasure_univ [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    (Measure.sum fun i : Fin r ↦ Measure.map (disjointPolydiscChart K r n i).symm
      ((haarProd K n).restrict (coordBall K n 0 0))) Set.univ = (r : ℝ≥0∞) := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ i : Fin r, Measure.map (disjointPolydiscChart K r n i).symm
      ((haarProd K n).restrict (coordBall K n 0 0)) Set.univ = 1 := fun i ↦ by
    rw [Measure.map_apply (measurable_disjointPolydiscChart_symm K r n i) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, haarProd_coordBall_zero_zero]
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- The canonical glued Borel volume measure `μ_ω` on `DisjointPolydisc K r n` associated with
`disjointPolydiscTopForm K r n`. -/
noncomputable def disjointPolydiscVolumeMeasure [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    AnalyticVolumeMeasure K (disjointPolydiscTopForm K r n) := by
  let μ : Measure (DisjointPolydisc K r n) := Measure.sum fun i : Fin r ↦
    Measure.map (disjointPolydiscChart K r n i).symm ((haarProd K n).restrict (coordBall K n 0 0))
  refine
    { measure := μ
      isFiniteMeasure :=
        ⟨(disjointPolydisc_sumMeasure_univ K r n) ▸ (ENNReal.natCast_ne_top r).lt_top⟩
      measure_eq_chart_integral := fun e he A hA hAsub ↦ ?_ }
  rcases he with ⟨i₀, rfl⟩
  have hrhs : (∫⁻ z in disjointPolydiscChart K r n i₀ '' A,
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((disjointPolydiscTopForm K r n).coeff (disjointPolydiscChart K r n i₀) z))
      ∂(haarProd K n)) = haarProd K n (disjointPolydiscChart K r n i₀ '' A) := by
    have h1 : ∀ z, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((disjointPolydiscTopForm K r n).coeff (disjointPolydiscChart K r n i₀) z)) = 1 :=
      fun _ ↦ by simp
    simp_rw [h1]; exact setLIntegral_one _
  rw [hrhs, Measure.sum_apply _ hA, tsum_eq_single i₀]
  · rw [Measure.map_apply (measurable_disjointPolydiscChart_symm K r n i₀) hA,
      Measure.restrict_apply ((measurable_disjointPolydiscChart_symm K r n i₀) hA)]
    congr 1; ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨fun ⟨hzA, hzB⟩ ↦ ⟨(disjointPolydiscChart K r n i₀).symm z, hzA,
      (disjointPolydiscChart K r n i₀).right_inv hzB⟩, ?_⟩
    rintro ⟨p, hpA, rfl⟩
    exact ⟨by rwa [(disjointPolydiscChart K r n i₀).left_inv (hAsub hpA)],
      (disjointPolydiscChart K r n i₀).map_source (hAsub hpA)⟩
  · intro i hi
    rw [Measure.map_apply (measurable_disjointPolydiscChart_symm K r n i) hA,
      Measure.restrict_apply ((measurable_disjointPolydiscChart_symm K r n i) hA)]
    have hemp : (disjointPolydiscChart K r n i).symm ⁻¹' A ∩ coordBall K n 0 0 = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hzA _
      have hp1 : ((disjointPolydiscChart K r n i).symm z).1 = i₀ := hAsub hzA
      exact hi ((disjointPolydiscChart_symm_fst K r n i z).symm.trans hp1)
    rw [hemp, measure_empty]

/-- Explicit formula for `(disjointPolydiscVolumeMeasure K r n).measure`. -/
theorem disjointPolydiscVolumeMeasure_measure [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    (disjointPolydiscVolumeMeasure K r n).measure =
      Measure.sum fun i : Fin r ↦ Measure.map (disjointPolydiscChart K r n i).symm
        ((haarProd K n).restrict (coordBall K n 0 0)) := by
  unfold disjointPolydiscVolumeMeasure; rfl

/-- Total volume of `DisjointPolydisc K r n` under `disjointPolydiscVolumeMeasure K r n` is `r`. -/
@[simp]
theorem disjointPolydiscVolumeMeasure_measure_univ [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    (disjointPolydiscVolumeMeasure K r n).measure Set.univ = (r : ℝ≥0∞) := by
  rw [disjointPolydiscVolumeMeasure_measure]
  exact disjointPolydisc_sumMeasure_univ K r n

/-- Real-valued total volume of `DisjointPolydisc K r n` under `disjointPolydiscVolumeMeasure K r n`
is `r`. -/
@[simp]
theorem disjointPolydiscVolumeMeasure_measure_real_univ [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) :
    (disjointPolydiscVolumeMeasure K r n).measure.real Set.univ = (r : ℝ) := by
  simp [Measure.real, disjointPolydiscVolumeMeasure_measure_univ]

end DisjointPolydiscMeasure

end AnalyticFormsAndVolume

end PaperLib.LocalField
