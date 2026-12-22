module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.Infinite
public import PaperLib.Topology.Hyperspace.BoundedCloseds
public import PaperLib.Topology.MetricSpace.LipschitzDistortion

/-!
# Bounded Contraction Families and Attractors of Infinite Iterated Function Systems

This module develops bounded indexed families of maps, diameter and scaling extensions for the
extended optimal Lipschitz constant `Metric.eLipschitzConst` (from
`PaperLib.Dynamics.IteratedFunctionSystem.Infinite`), contracting infinite iterated function
systems (IIFS) `Dynamics.IsIIFSOfContractions`, the closed Hutchinson--Barnsley operator
`Dynamics.setClosedHutchinsonOp` and its hyperspace restriction `boundedHutchinsonOp` on
`TopologicalSpace.NonemptyBoundedCloseds`, Secelean's / Miculescu--Mihail's fundamental attractor
theorem for contracting IIFS, and concrete countable-branch witnesses on $\mathbb{R}$ reusing
`Dynamics.unboundedShiftIFS`.

## Main declarations

- `Metric.IsBoundedFamily`, `Metric.isBoundedFamily_def`, `Metric.isBoundedFamily_iff`,
  `Metric.IsBoundedFamily.isBounded_iUnion_image`, `Metric.IsBoundedFamily.isBounded_image`,
  `Metric.isBoundedFamily_of_finite`: bounded indexed families of maps between pseudometric spaces
  and automatic boundedness of finite Lipschitz families.
- `Metric.ediam_image_le_eLipschitzConst_mul_ediam`,
  `Metric.dist_le_toReal_eLipschitzConst_mul_dist`,
  `Metric.diam_image_le_toReal_eLipschitzConst_mul_diam`,
  `Metric.eLipschitzConst_eq_lipschitzUpperConst`,
  `Metric.eLipschitzConst_eq_ofReal_of_dist_eq`: extended and real-valued distance and diameter
  bounds controlled by `Metric.eLipschitzConst`, agreement with `Metric.lipschitzUpperConst`, and
  exact scaling evaluation on nontrivial metric spaces.
- `Dynamics.setClosedHutchinsonOp`, `Dynamics.setClosedHutchinsonOp_def`,
  `Dynamics.setClosedHutchinsonOp_apply`,
  `Dynamics.setClosedHutchinsonOp_eq_closure_setHutchinsonOp`,
  `Dynamics.setClosedHutchinsonOp_mono`, `Dynamics.isClosed_setClosedHutchinsonOp`,
  `Dynamics.nonempty_setClosedHutchinsonOp`: closed Hutchinson--Barnsley union operator
  $G_{\mathcal{S}}(B) = \overline{\bigcup_i w_i(B)}$.
- `Dynamics.IsIIFSOfContractions`, `Dynamics.contractionFactor`,
  `Dynamics.contractionFactor_lt_one`, `Dynamics.lipschitzWith_contractionFactor`,
  `Dynamics.contractingWith_branch`, `Dynamics.IsHyperbolicIFS.isIIFSOfContractions`,
  `Dynamics.IsIIFSOfContractions.isHyperbolicIFS`: contracting IIFS predicate, uniform
  contraction factor $c = \sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(w_i) < 1$, and finite-IFS
  bridge.
- `Dynamics.IsIIFSOfContractions.boundedHutchinsonOp`,
  `Dynamics.IsIIFSOfContractions.coe_boundedHutchinsonOp`,
  `Dynamics.IsIIFSOfContractions.lipschitzWith_boundedHutchinsonOp`,
  `Dynamics.IsIIFSOfContractions.eLipschitzConst_boundedHutchinsonOp_le`,
  `Dynamics.IsIIFSOfContractions.contractingWith_boundedHutchinsonOp`: hyperspace
  Hutchinson--Barnsley operator on `TopologicalSpace.NonemptyBoundedCloseds` and its
  $c$-contractivity.
- `Dynamics.IsIIFSOfContractions.attractor`,
  `Dynamics.IsIIFSOfContractions.boundedHutchinsonOp_attractor`,
  `Dynamics.IsIIFSOfContractions.setClosedHutchinsonOp_attractor`,
  `Dynamics.IsIIFSOfContractions.image_attractor_subset`,
  `Dynamics.IsIIFSOfContractions.eq_attractor_of_boundedHutchinsonOp_eq`,
  `Dynamics.IsIIFSOfContractions.eq_attractor_of_setClosedHutchinsonOp_eq`,
  `Dynamics.IsIIFSOfContractions.existsUnique_fixedPoint_boundedHutchinsonOp`,
  `Dynamics.IsIIFSOfContractions.tendsto_iterate_boundedHutchinsonOp`,
  `Dynamics.IsIIFSOfContractions.dist_iterate_boundedHutchinsonOp_attractor_le`: Secelean's
  fundamental attractor theorem for contracting IIFS on nonempty complete metric spaces.
- `Dynamics.geometricContractionIIFS`, `Dynamics.isIIFSOfContractions_geometricContractionIIFS`,
  `Dynamics.coe_attractor_geometricContractionIIFS`,
  `Dynamics.setHutchinsonOp_attractor_ne_geometricContractionIIFS`,
  `Dynamics.eLipschitzConst_unboundedShiftIFS`, `Dynamics.not_isBoundedFamily_unboundedShiftIFS`,
  `Dynamics.not_isIIFSOfContractions_unboundedShiftIFS`: countable-branch contracting IIFS
  with non-closed $F_{\mathcal{S}}(A)$ and unbounded contraction family counterexample
  (`Dynamics.unboundedShiftIFS`) on $\mathbb{R}$.

## References

* Bogdan-Alexandru Luchian, *Applications of the Tarski-Kantorovitch Fixed-Point Principle to
  the study of Infinite Iterated Function Systems*, arXiv:2110.04650 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Bornology ENNReal Filter Metric Set TopologicalSpace
open scoped NNReal Topology

namespace Metric

/-! ### Part 1: Bounded Map Families and Extensions of `Metric.eLipschitzConst` -/

section BoundedFamily

variable {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- An indexed family of maps $f : \iota \to X \to Y$ between pseudometric spaces is a *bounded
family* if the union $\bigcup_{i \in \iota} f_i(A)$ is bounded whenever $A \subseteq X$ is
bounded. -/
def IsBoundedFamily (f : ι → X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsBounded A → IsBounded (⋃ i : ι, f i '' A)

lemma isBoundedFamily_def (f : ι → X → Y) :
    IsBoundedFamily f = (∀ ⦃A : Set X⦄, IsBounded A → IsBounded (⋃ i : ι, f i '' A)) := rfl

@[simp, grind =]
lemma isBoundedFamily_iff {f : ι → X → Y} :
    IsBoundedFamily f ↔ ∀ ⦃A : Set X⦄, IsBounded A → IsBounded (⋃ i : ι, f i '' A) := Iff.rfl

/-- A bounded family sends any bounded subset `A : Set X` to a bounded indexed union
$\bigcup_{i \in \iota} f_i(A)$. -/
theorem IsBoundedFamily.isBounded_iUnion_image {f : ι → X → Y} (hf : IsBoundedFamily f)
    {A : Set X} (hA : IsBounded A) : IsBounded (⋃ i : ι, f i '' A) :=
  hf hA

/-- Each individual branch of a bounded family preserves boundedness of subsets. -/
theorem IsBoundedFamily.isBounded_image {f : ι → X → Y} (hf : IsBoundedFamily f) (i : ι)
    {A : Set X} (hA : IsBounded A) : IsBounded (f i '' A) :=
  (hf hA).subset (subset_iUnion (fun j ↦ f j '' A) i)

/-- Every finite indexed family of Lipschitz maps between pseudometric spaces is a bounded
family. -/
theorem isBoundedFamily_of_finite [Finite ι] {f : ι → X → Y} (hf : ∀ i : ι, IsLipschitz (f i)) :
    IsBoundedFamily f := by
  intro A hA
  refine isBounded_iUnion.mpr fun i ↦ ?_
  obtain ⟨K, hK⟩ := isLipschitz_iff.mp (hf i)
  exact hK.isBounded_image hA

end BoundedFamily

section ELipschitzConstExtensions

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Extended diameter bound controlled by `Metric.eLipschitzConst`:
$\mathrm{ediam}(f(A)) \le \mathrm{Lip}_{\mathrm{e}}(f)\, \mathrm{ediam}(A)$ in
$\mathbb{R}_{\ge 0}^\infty$ for every map `f : X → Y` and every subset `A : Set X`. -/
theorem ediam_image_le_eLipschitzConst_mul_ediam (f : X → Y) (A : Set X) :
    ediam (f '' A) ≤ eLipschitzConst f * ediam A := by
  refine ediam_le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (edist_le_eLipschitzConst_mul f x y).trans (by have := edist_le_ediam_of_mem hx hy; gcongr)

/-- Real distance bound for a map with finite `Metric.eLipschitzConst`:
$\mathrm{dist}(f(x), f(y)) \le \mathrm{Lip}_{\mathrm{e}}(f).\mathrm{toReal}\,
\mathrm{dist}(x, y)$. -/
theorem dist_le_toReal_eLipschitzConst_mul_dist {f : X → Y} (hf : eLipschitzConst f < ⊤)
    (x y : X) : dist (f x) (f y) ≤ (eLipschitzConst f).toReal * dist x y := by
  have hmul : eLipschitzConst f * edist x y ≠ ⊤ := ENNReal.mul_ne_top hf.ne (edist_ne_top x y)
  have h := ENNReal.toReal_mono hmul (edist_le_eLipschitzConst_mul f x y)
  simpa only [ENNReal.toReal_mul, ← dist_edist] using h

/-- Real diameter bound for the image of a bounded subset under a map with finite
`Metric.eLipschitzConst`:
$\mathrm{diam}(f(A)) \le \mathrm{Lip}_{\mathrm{e}}(f).\mathrm{toReal}\, \mathrm{diam}(A)$. -/
theorem diam_image_le_toReal_eLipschitzConst_mul_diam {f : X → Y} (hf : eLipschitzConst f < ⊤)
    {A : Set X} (hA : IsBounded A) :
    diam (f '' A) ≤ (eLipschitzConst f).toReal * diam A := by
  have hmul : eLipschitzConst f * ediam A ≠ ⊤ := ENNReal.mul_ne_top hf.ne hA.ediam_ne_top
  have h := ENNReal.toReal_mono hmul (ediam_image_le_eLipschitzConst_mul_ediam f A)
  simpa only [ENNReal.toReal_mul, diam] using h

/-- Agreement between `Metric.eLipschitzConst` and `Metric.lipschitzUpperConst` for maps out of
a metric space. -/
theorem eLipschitzConst_eq_lipschitzUpperConst (f : X → Y) :
    eLipschitzConst f = lipschitzUpperConst f := by
  by_cases hf : IsLipschitz f
  · rw [hf.eLipschitzConst_eq_ofReal_lipschitzSeminorm, lipschitzUpperConst_of_isLipschitz hf]
  · rw [eLipschitzConst_eq_top_iff_not_isLipschitz.mpr hf,
      lipschitzUpperConst_eq_top_of_not_isLipschitz hf]

/-- Exact evaluation of `Metric.eLipschitzConst` for a map on a nontrivial metric space scaling
distances uniformly by a factor `c ≥ 0`. -/
theorem eLipschitzConst_eq_ofReal_of_dist_eq [Nontrivial X] {f : X → Y} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x y : X, dist (f x) (f y) = c * dist x y) :
    eLipschitzConst f = ENNReal.ofReal c := by
  have hle : eLipschitzConst f ≤ ENNReal.ofReal c := by
    let K : ℝ≥0 := ⟨c, hc⟩
    have hK : (K : ℝ≥0∞) = ENNReal.ofReal c := (ENNReal.ofReal_eq_coe_nnreal hc).symm
    exact hK ▸ (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ (hf x y).le).eLipschitzConst_le
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hge : ENNReal.ofReal c ≤ eLipschitzConst f := by
    have h0 : edist x y ≠ 0 := mt edist_eq_zero.mp hxy
    have hmul : ENNReal.ofReal c * edist x y ≤ edist (f x) (f y) := by
      rw [edist_dist, edist_dist, hf x y, ENNReal.ofReal_mul hc]
    exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (edist_ne_top x y))).mpr hmul |>.trans
      (le_eLipschitzConst_of_edist_ne_zero f h0)
  exact le_antisymm hle hge

end ELipschitzConstExtensions

end Metric

namespace Dynamics

/-! ### Part 2: Closed Hutchinson Operator and Contracting Infinite Iterated Function Systems -/

section SetClosedHutchinsonOp

variable {ι X : Type*} [TopologicalSpace X]

/-- The closed Hutchinson--Barnsley operator
$G_{\mathcal{S}}(B) := \overline{\bigcup_{i \in \iota} w_i(B)}$ associated with an indexed family
of self-maps `w : ι → X → X`. -/
def setClosedHutchinsonOp (w : ι → X → X) (B : Set X) : Set X :=
  _root_.closure (⋃ i : ι, w i '' B)

lemma setClosedHutchinsonOp_def (w : ι → X → X) :
    setClosedHutchinsonOp w = fun B : Set X ↦ _root_.closure (⋃ i : ι, w i '' B) := rfl

@[simp]
lemma setClosedHutchinsonOp_apply (w : ι → X → X) (B : Set X) :
    setClosedHutchinsonOp w B = _root_.closure (⋃ i : ι, w i '' B) := rfl

/-- Agreement between `Dynamics.setClosedHutchinsonOp w B` and the closure of
`Dynamics.setHutchinsonOp w B`. -/
lemma setClosedHutchinsonOp_eq_closure_setHutchinsonOp (w : ι → X → X) (B : Set X) :
    setClosedHutchinsonOp w B = _root_.closure (setHutchinsonOp w B) := by
  rw [setClosedHutchinsonOp_apply, setHutchinsonOp_apply]

/-- Each branch image `w i '' B` is contained in `Dynamics.setClosedHutchinsonOp w B`. -/
lemma image_subset_setClosedHutchinsonOp (w : ι → X → X) (B : Set X) (i : ι) :
    w i '' B ⊆ setClosedHutchinsonOp w B :=
  (subset_iUnion (fun j ↦ w j '' B) i).trans subset_closure

/-- Monotonicity of `Dynamics.setClosedHutchinsonOp w` with respect to subset inclusion. -/
theorem mono_setClosedHutchinsonOp (w : ι → X → X) : Monotone (setClosedHutchinsonOp w) :=
  fun _ _ hAB ↦ closure_mono (iUnion_mono fun _ ↦ image_mono hAB)

/-- Pointwise inclusion monotonicity of `Dynamics.setClosedHutchinsonOp`. -/
lemma setClosedHutchinsonOp_mono {w : ι → X → X} {A B : Set X} (hAB : A ⊆ B) :
    setClosedHutchinsonOp w A ⊆ setClosedHutchinsonOp w B :=
  mono_setClosedHutchinsonOp w hAB

/-- Every value of `Dynamics.setClosedHutchinsonOp w B` is a closed subset of `X`. -/
lemma isClosed_setClosedHutchinsonOp (w : ι → X → X) (B : Set X) :
    IsClosed (setClosedHutchinsonOp w B) :=
  isClosed_closure

/-- When `ι` is nonempty, `Dynamics.setClosedHutchinsonOp w B` preserves nonemptiness of `B`. -/
lemma nonempty_setClosedHutchinsonOp [Nonempty ι] (w : ι → X → X) {B : Set X} (hB : B.Nonempty) :
    (setClosedHutchinsonOp w B).Nonempty :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ((hB.image (w i₀)).mono (subset_iUnion (fun i ↦ w i '' B) i₀)).closure

end SetClosedHutchinsonOp

section IIFSOfContractions

variable {ι X : Type*} [MetricSpace X]

/-- An indexed family `w : ι → X → X` on a metric space `X` is an *IIFS of contractions* if `w` is
a bounded family (`Metric.IsBoundedFamily w`) and the supremum of branch extended Lipschitz
constants $\sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(w_i)$ is strictly less than $1$. -/
def IsIIFSOfContractions (w : ι → X → X) : Prop :=
  Metric.IsBoundedFamily w ∧ ⨆ i : ι, Metric.eLipschitzConst (w i) < 1

lemma isIIFSOfContractions_def (w : ι → X → X) :
    IsIIFSOfContractions w =
      (Metric.IsBoundedFamily w ∧ ⨆ i : ι, Metric.eLipschitzConst (w i) < 1) := rfl

@[simp, grind =]
lemma isIIFSOfContractions_iff {w : ι → X → X} :
    IsIIFSOfContractions w ↔
      Metric.IsBoundedFamily w ∧ ⨆ i : ι, Metric.eLipschitzConst (w i) < 1 :=
  Iff.rfl

/-- An IIFS of contractions forms a bounded family of maps. -/
lemma IsIIFSOfContractions.isBoundedFamily {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Metric.IsBoundedFamily w := hw.1

/-- An IIFS of contractions satisfies $\sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(w_i) < 1$. -/
lemma IsIIFSOfContractions.iSup_eLipschitzConst_lt_one {w : ι → X → X}
    (hw : IsIIFSOfContractions w) : ⨆ i : ι, Metric.eLipschitzConst (w i) < 1 := hw.2

/-- Every branch `w i` of an IIFS of contractions satisfies
`Metric.eLipschitzConst (w i) < 1`. -/
lemma IsIIFSOfContractions.eLipschitzConst_lt_one {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (i : ι) : Metric.eLipschitzConst (w i) < 1 :=
  (le_iSup (fun j ↦ Metric.eLipschitzConst (w j)) i).trans_lt hw.iSup_eLipschitzConst_lt_one

/-- Every branch `w i` of an IIFS of contractions is Lipschitz. -/
lemma IsIIFSOfContractions.isLipschitz {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι) :
    Metric.IsLipschitz (w i) :=
  Metric.eLipschitzConst_lt_top_iff_isLipschitz.mp
    ((hw.eLipschitzConst_lt_one i).trans ENNReal.one_lt_top)

/-- Every branch `w i` of an IIFS of contractions is continuous. -/
lemma IsIIFSOfContractions.continuous {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι) :
    Continuous (w i) := (hw.isLipschitz i).continuous

/-- The uniform real contraction factor
$c := \bigl(\sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(w_i)\bigr).\mathrm{toReal}$
associated with a family `w : ι → X → X`. -/
noncomputable def contractionFactor (w : ι → X → X) : ℝ :=
  (⨆ i : ι, Metric.eLipschitzConst (w i)).toReal

lemma contractionFactor_def (w : ι → X → X) :
    contractionFactor w = (⨆ i : ι, Metric.eLipschitzConst (w i)).toReal := rfl

/-- `Dynamics.contractionFactor w` is always nonnegative. -/
lemma contractionFactor_nonneg (w : ι → X → X) : 0 ≤ contractionFactor w := ENNReal.toReal_nonneg

private lemma coe_contractionFactor_eq {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    ENNReal.ofNNReal ⟨contractionFactor w, contractionFactor_nonneg w⟩ =
      ⨆ i : ι, Metric.eLipschitzConst (w i) := by
  have hne : ⨆ i : ι, Metric.eLipschitzConst (w i) ≠ ⊤ :=
    (hw.iSup_eLipschitzConst_lt_one.trans ENNReal.one_lt_top).ne
  exact (ENNReal.ofReal_eq_coe_nnreal (contractionFactor_nonneg w)).symm.trans
    (by rw [contractionFactor_def, ENNReal.ofReal_toReal hne])

/-- For an IIFS of contractions, `Dynamics.contractionFactor w < 1`. -/
theorem contractionFactor_lt_one {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    contractionFactor w < 1 := by
  have h := (ENNReal.toReal_strict_mono ENNReal.one_ne_top) hw.iSup_eLipschitzConst_lt_one
  simpa only [contractionFactor_def, ENNReal.toReal_one] using h

/-- Every branch `w i` of an IIFS of contractions is Lipschitz with constant
`Dynamics.contractionFactor w`. -/
theorem lipschitzWith_contractionFactor {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι) :
    LipschitzWith ⟨contractionFactor w, contractionFactor_nonneg w⟩ (w i) := fun x y ↦ by
  have hle : Metric.eLipschitzConst (w i) ≤ ⨆ j : ι, Metric.eLipschitzConst (w j) :=
    le_iSup (fun j ↦ Metric.eLipschitzConst (w j)) i
  rw [coe_contractionFactor_eq hw]
  exact (Metric.edist_le_eLipschitzConst_mul (w i) x y).trans (by gcongr)

/-- Every branch `w i` of an IIFS of contractions is strictly contracting with factor
`Dynamics.contractionFactor w`. -/
theorem contractingWith_branch {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι) :
    ContractingWith ⟨contractionFactor w, contractionFactor_nonneg w⟩ (w i) :=
  ⟨NNReal.coe_lt_coe.mp (contractionFactor_lt_one hw), lipschitzWith_contractionFactor hw i⟩

/-- An IIFS of contractions satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem IsIIFSOfContractions.isHyperbolicIFS {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    IsHyperbolicIFS w :=
  isHyperbolicIFS_iff.mpr ⟨⟨contractionFactor w, contractionFactor_nonneg w⟩,
    isHyperbolicIFSWith_iff.mpr
      ⟨NNReal.coe_lt_coe.mp (contractionFactor_lt_one hw), lipschitzWith_contractionFactor hw⟩⟩

/-- Finite-IFS bridge: every finite hyperbolic IFS on a metric space is an IIFS of contractions. -/
theorem IsHyperbolicIFS.isIIFSOfContractions [Finite ι] {w : ι → X → X}
    (hw : IsHyperbolicIFS w) : IsIIFSOfContractions w := by
  obtain ⟨r, hr⟩ := isHyperbolicIFS_iff.mp hw
  refine isIIFSOfContractions_iff.mpr
    ⟨Metric.isBoundedFamily_of_finite fun i ↦ (hr.lipschitzWith i).isLipschitz, ?_⟩
  have hsup : ⨆ i : ι, Metric.eLipschitzConst (w i) ≤ (r : ℝ≥0∞) :=
    iSup_le fun i ↦ (hr.lipschitzWith i).eLipschitzConst_le
  exact hsup.trans_lt (ENNReal.coe_lt_one_iff.mpr hr.lt_one)

end IIFSOfContractions

/-! ### Part 3: Hyperspace Contraction and Secelean's Attractor Theorem -/

namespace IsIIFSOfContractions

section BoundedHutchinsonOp

variable {ι X : Type*} [MetricSpace X] [Nonempty ι]

/-- Restriction of the closed Hutchinson--Barnsley operator $G_{\mathcal{S}}$ of an IIFS of
contractions `w` to the Hausdorff metric space `TopologicalSpace.NonemptyBoundedCloseds X`. -/
noncomputable def boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (B : NonemptyBoundedCloseds X) : NonemptyBoundedCloseds X :=
  NonemptyBoundedCloseds.closure (⋃ i : ι, w i '' (B : Set X))
    (let ⟨i₀⟩ := ‹Nonempty ι›;
      (B.nonempty.image (w i₀)).mono (subset_iUnion (fun i ↦ w i '' (B : Set X)) i₀))
    (hw.isBoundedFamily.isBounded_iUnion_image B.isBounded)

lemma boundedHutchinsonOp_def {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (B : NonemptyBoundedCloseds X) :
    hw.boundedHutchinsonOp B =
      NonemptyBoundedCloseds.closure (⋃ i : ι, w i '' (B : Set X))
        (let ⟨i₀⟩ := ‹Nonempty ι›;
          (B.nonempty.image (w i₀)).mono (subset_iUnion (fun i ↦ w i '' (B : Set X)) i₀))
        (hw.isBoundedFamily.isBounded_iUnion_image B.isBounded) := rfl

@[simp, norm_cast, grind =]
lemma coe_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (B : NonemptyBoundedCloseds X) :
    (hw.boundedHutchinsonOp B : Set X) = _root_.closure (⋃ i : ι, w i '' (B : Set X)) := by
  rw [boundedHutchinsonOp_def, NonemptyBoundedCloseds.coe_closure]

/-- Agreement between `(hw.boundedHutchinsonOp B : Set X)` and
`Dynamics.setClosedHutchinsonOp w (B : Set X)`. -/
lemma coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (B : NonemptyBoundedCloseds X) :
    (hw.boundedHutchinsonOp B : Set X) = setClosedHutchinsonOp w (B : Set X) := by
  rw [coe_boundedHutchinsonOp, setClosedHutchinsonOp_apply]

/-- Each branch image `w i '' (B : Set X)` is contained in `(hw.boundedHutchinsonOp B : Set X)`. -/
lemma image_subset_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (B : NonemptyBoundedCloseds X) (i : ι) :
    w i '' (B : Set X) ⊆ (hw.boundedHutchinsonOp B : Set X) := by
  rw [coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp]
  exact image_subset_setClosedHutchinsonOp w (B : Set X) i

/-- Monotonicity of `hw.boundedHutchinsonOp` on `TopologicalSpace.NonemptyBoundedCloseds X`. -/
theorem mono_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Monotone hw.boundedHutchinsonOp := fun _ _ hAB ↦ by
  change (_ : Set X) ⊆ (_ : Set X)
  rw [coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp,
    coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp]
  exact setClosedHutchinsonOp_mono hAB

/-- Pointwise order monotonicity of `hw.boundedHutchinsonOp`. -/
lemma boundedHutchinsonOp_mono {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {A B : NonemptyBoundedCloseds X} (hAB : A ≤ B) :
    hw.boundedHutchinsonOp A ≤ hw.boundedHutchinsonOp B :=
  hw.mono_boundedHutchinsonOp hAB

/-- For an IIFS of contractions `w`, the hyperspace operator `hw.boundedHutchinsonOp` on
`TopologicalSpace.NonemptyBoundedCloseds X` is Lipschitz with constant
`Dynamics.contractionFactor w`. -/
theorem lipschitzWith_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    LipschitzWith ⟨contractionFactor w, contractionFactor_nonneg w⟩ hw.boundedHutchinsonOp := by
  intro A B
  rw [ClosedBoundeds.edist_eq, ClosedBoundeds.edist_eq,
    coe_boundedHutchinsonOp, coe_boundedHutchinsonOp, hausdorffEDist_closure]
  refine hausdorffEDist_iUnion_le.trans <| iSup_le fun i ↦ ?_
  refine (Metric.hausdorffEDist_image_le_eLipschitzConst_mul
    (hw.isLipschitz i) A.nonempty B.nonempty).trans ?_
  rw [coe_contractionFactor_eq hw]
  exact mul_le_mul_left (le_iSup (fun j ↦ Metric.eLipschitzConst (w j)) i) _

/-- For any `K : ℝ≥0` dominating $\sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(w_i)$, the
hyperspace operator `hw.boundedHutchinsonOp` is `K`-Lipschitz on
`TopologicalSpace.NonemptyBoundedCloseds X`. -/
theorem lipschitzWith_boundedHutchinsonOp_of_le {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {K : ℝ≥0} (hK : ⨆ i : ι, Metric.eLipschitzConst (w i) ≤ K) :
    LipschitzWith K hw.boundedHutchinsonOp := by
  have hle : (⟨contractionFactor w, contractionFactor_nonneg w⟩ : ℝ≥0) ≤ K :=
    ENNReal.coe_le_coe.mp (by rw [coe_contractionFactor_eq hw]; exact hK)
  exact hw.lipschitzWith_boundedHutchinsonOp.weaken hle

/-- Hausdorff distance contraction bound for `hw.boundedHutchinsonOp` on
`TopologicalSpace.NonemptyBoundedCloseds X`. -/
theorem dist_boundedHutchinsonOp_le {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (A B : NonemptyBoundedCloseds X) :
    dist (hw.boundedHutchinsonOp A) (hw.boundedHutchinsonOp B) ≤
      contractionFactor w * dist A B :=
  hw.lipschitzWith_boundedHutchinsonOp.dist_le_mul A B

/-- Lipschitz constant bound
$\mathrm{Lip}_{\mathrm{e}}(G_{\mathcal{S}}) \le \sup_{i \in \iota}
\mathrm{Lip}_{\mathrm{e}}(w_i)$ for `hw.boundedHutchinsonOp` on
`TopologicalSpace.NonemptyBoundedCloseds X`. -/
theorem eLipschitzConst_boundedHutchinsonOp_le {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Metric.eLipschitzConst hw.boundedHutchinsonOp ≤ ⨆ i : ι, Metric.eLipschitzConst (w i) :=
  hw.lipschitzWith_boundedHutchinsonOp.eLipschitzConst_le.trans_eq (coe_contractionFactor_eq hw)

/-- Strict contractivity of `hw.boundedHutchinsonOp` on
`TopologicalSpace.NonemptyBoundedCloseds X` with factor `Dynamics.contractionFactor w`. -/
theorem contractingWith_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    ContractingWith ⟨contractionFactor w, contractionFactor_nonneg w⟩ hw.boundedHutchinsonOp :=
  ⟨NNReal.coe_lt_coe.mp (contractionFactor_lt_one hw), hw.lipschitzWith_boundedHutchinsonOp⟩

end BoundedHutchinsonOp

section IIFSAttractor

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty ι]

/-- **Attractor of a contracting IIFS**: the unique fixed point of `hw.boundedHutchinsonOp` in the
complete metric space `TopologicalSpace.NonemptyBoundedCloseds X`. -/
noncomputable def attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    NonemptyBoundedCloseds X :=
  ContractingWith.fixedPoint hw.boundedHutchinsonOp hw.contractingWith_boundedHutchinsonOp

lemma attractor_def {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    hw.attractor =
      ContractingWith.fixedPoint hw.boundedHutchinsonOp hw.contractingWith_boundedHutchinsonOp :=
  rfl

/-- The attractor `hw.attractor` is a fixed point of `hw.boundedHutchinsonOp`. -/
@[simp, grind =]
theorem boundedHutchinsonOp_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    hw.boundedHutchinsonOp hw.attractor = hw.attractor :=
  ContractingWith.fixedPoint_isFixedPt hw.contractingWith_boundedHutchinsonOp

/-- Set-level closed self-similarity of the IIFS attractor:
$G_{\mathcal{S}}(A(\mathcal{S})) = A(\mathcal{S})$. -/
theorem setClosedHutchinsonOp_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    setClosedHutchinsonOp w (hw.attractor : Set X) = hw.attractor := by
  rw [← hw.coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp hw.attractor,
    hw.boundedHutchinsonOp_attractor]

/-- Each branch image of `hw.attractor` is contained in `hw.attractor`. -/
theorem image_attractor_subset {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι) :
    w i '' (hw.attractor : Set X) ⊆ (hw.attractor : Set X) :=
  (hw.image_subset_boundedHutchinsonOp hw.attractor i).trans_eq
    (congrArg SetLike.coe hw.boundedHutchinsonOp_attractor)

/-- Any nonempty closed bounded set `B : TopologicalSpace.NonemptyBoundedCloseds X` fixed by
`hw.boundedHutchinsonOp` coincides with `hw.attractor`. -/
theorem eq_attractor_of_boundedHutchinsonOp_eq {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {B : NonemptyBoundedCloseds X} (hB : hw.boundedHutchinsonOp B = B) :
    B = hw.attractor :=
  ContractingWith.fixedPoint_unique hw.contractingWith_boundedHutchinsonOp hB

/-- Any `B : TopologicalSpace.NonemptyBoundedCloseds X` satisfying
`setClosedHutchinsonOp w (B : Set X) = B` coincides with `hw.attractor`. -/
theorem eq_attractor_of_setClosedHutchinsonOp_eq {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {B : NonemptyBoundedCloseds X} (hB : setClosedHutchinsonOp w (B : Set X) = B) :
    B = hw.attractor :=
  hw.eq_attractor_of_boundedHutchinsonOp_eq
    (SetLike.coe_injective (by rw [hw.coe_boundedHutchinsonOp_eq_setClosedHutchinsonOp, hB]))

/-- **Existence and uniqueness for contracting IIFS**: `hw.boundedHutchinsonOp` has a unique fixed
point in `TopologicalSpace.NonemptyBoundedCloseds X`. -/
theorem existsUnique_fixedPoint_boundedHutchinsonOp {w : ι → X → X}
    (hw : IsIIFSOfContractions w) :
    ∃! A : NonemptyBoundedCloseds X, hw.boundedHutchinsonOp A = A :=
  ⟨hw.attractor, hw.boundedHutchinsonOp_attractor,
    fun _ hA ↦ hw.eq_attractor_of_boundedHutchinsonOp_eq hA⟩

/-- For every initial `A₀ : TopologicalSpace.NonemptyBoundedCloseds X`, the iterates
`hw.boundedHutchinsonOp^[n] A₀` converge to `hw.attractor` in the Hausdorff metric. -/
theorem tendsto_iterate_boundedHutchinsonOp {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (A₀ : NonemptyBoundedCloseds X) :
    Tendsto (fun n ↦ hw.boundedHutchinsonOp^[n] A₀) atTop (𝓝 hw.attractor) :=
  ContractingWith.tendsto_iterate_fixedPoint hw.contractingWith_boundedHutchinsonOp A₀

/-- Quantitative Banach error bound for iterates of `hw.boundedHutchinsonOp`:
$d_{\mathrm{H}}(A_n, A(\mathcal{S})) \le \frac{c^n}{1 - c}\, d_{\mathrm{H}}(A_0, A_1)$ where
$A_1 = G_{\mathcal{S}}(A_0)$. -/
theorem dist_iterate_boundedHutchinsonOp_attractor_le {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (A₀ : NonemptyBoundedCloseds X) (n : ℕ) :
    dist (hw.boundedHutchinsonOp^[n] A₀) hw.attractor ≤
      contractionFactor w ^ n / (1 - contractionFactor w) *
        dist A₀ (hw.boundedHutchinsonOp A₀) := by
  have h := ContractingWith.apriori_dist_iterate_fixedPoint_le
    hw.contractingWith_boundedHutchinsonOp A₀ n
  exact h.trans_eq (by change dist A₀ (hw.boundedHutchinsonOp A₀) * contractionFactor w ^ n /
    (1 - contractionFactor w) = _; ring)

end IIFSAttractor

end IsIIFSOfContractions

/-! ### Part 4: Concrete Countable-Branch Witnesses on `ℝ` -/

section ConcreteWitnesses

/-- Countable-branch contracting IIFS on $\mathbb{R}$ defined by
$f_n(x) := \frac{x}{3} + \frac{1}{2^{n+1}}$ ($n \in \mathbb{N}$). -/
noncomputable def geometricContractionIIFS : ℕ → ℝ → ℝ :=
  fun n x ↦ x / 3 + (1 / 2 : ℝ) ^ (n + 1)

lemma geometricContractionIIFS_def :
    geometricContractionIIFS = fun n x ↦ x / 3 + (1 / 2 : ℝ) ^ (n + 1) := rfl

@[simp, grind =]
lemma geometricContractionIIFS_apply (n : ℕ) (x : ℝ) :
    geometricContractionIIFS n x = x / 3 + (1 / 2 : ℝ) ^ (n + 1) := rfl

/-- Each branch of `Dynamics.geometricContractionIIFS` has extended Lipschitz constant
`ENNReal.ofReal (1 / 3)`. -/
theorem eLipschitzConst_geometricContractionIIFS (n : ℕ) :
    Metric.eLipschitzConst (geometricContractionIIFS n) = ENNReal.ofReal (1 / 3) := by
  refine Metric.eLipschitzConst_eq_ofReal_of_dist_eq (by norm_num) fun x y ↦ ?_
  simp only [geometricContractionIIFS_apply, Real.dist_eq]
  rw [show x / 3 + (1 / 2 : ℝ) ^ (n + 1) - (y / 3 + (1 / 2 : ℝ) ^ (n + 1)) =
      (1 / 3 : ℝ) * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]

/-- Positive witness: `Dynamics.geometricContractionIIFS` is a bounded family on $\mathbb{R}$. -/
theorem isBoundedFamily_geometricContractionIIFS :
    Metric.IsBoundedFamily geometricContractionIIFS := by
  intro A hA
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp hA
  refine (isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨|R| / 3 + 1, ?_⟩
  intro y hy
  obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
  have hxR : |x| ≤ |R| := by
    have h0 := mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at h0
    exact h0.trans (le_abs_self R)
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [mem_closedBall, Real.dist_eq, sub_zero, geometricContractionIIFS_apply]
  calc |x / 3 + (1 / 2 : ℝ) ^ (n + 1)|
    _ ≤ |x / 3| + |(1 / 2 : ℝ) ^ (n + 1)| := abs_add_le _ _
    _ = |x| / 3 + (1 / 2 : ℝ) ^ (n + 1) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hpow_pos]
    _ ≤ |R| / 3 + 1 := add_le_add (div_le_div_of_nonneg_right hxR (by norm_num)) hpow

/-- Positive witness: `Dynamics.geometricContractionIIFS` is an IIFS of contractions on
$\mathbb{R}$. -/
theorem isIIFSOfContractions_geometricContractionIIFS :
    IsIIFSOfContractions geometricContractionIIFS := by
  refine isIIFSOfContractions_iff.mpr ⟨isBoundedFamily_geometricContractionIIFS, ?_⟩
  simp_rw [eLipschitzConst_geometricContractionIIFS]
  rw [iSup_const]
  exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- The contraction factor of `Dynamics.geometricContractionIIFS` equals `1 / 3`. -/
theorem contractionFactor_geometricContractionIIFS :
    contractionFactor geometricContractionIIFS = 1 / 3 := by
  rw [contractionFactor_def]
  simp_rw [eLipschitzConst_geometricContractionIIFS]
  rw [iSup_const, ENNReal.toReal_ofReal (by norm_num)]

/-- Exact evaluation of the unclosed Hutchinson union on $[0, 3/4]$:
$F_{\mathcal{S}}([0, 3/4]) = (0, 3/4]$. -/
theorem setHutchinsonOp_geometricContractionIIFS_Icc :
    setHutchinsonOp geometricContractionIIFS (Icc (0 : ℝ) (3 / 4)) = Ioc 0 (3 / 4) := by
  rw [setHutchinsonOp_apply]
  ext y
  simp only [mem_iUnion, mem_image, mem_Icc, mem_Ioc, geometricContractionIIFS_apply]
  constructor
  · rintro ⟨n, x, ⟨hx₀, hx₁⟩, rfl⟩
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hpow_n : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by rw [pow_succ']; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy₀, hy₁⟩
    by_cases h12 : (1 / 2 : ℝ) ≤ y
    · refine ⟨0, 3 * (y - 1 / 2), ⟨by linarith, by linarith⟩, by ring⟩
    · by_cases h14 : (1 / 4 : ℝ) ≤ y
      · refine ⟨1, 3 * (y - 1 / 4), ⟨by linarith, by linarith⟩, by ring⟩
      · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hy₀ (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨n, 3 * (y - (1 / 2 : ℝ) ^ (n + 1)), ⟨?_, ?_⟩, by ring⟩
        · have hn_nn : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
          have hn1 : (1 / 2 : ℝ) ^ (n + 1) < y := lt_of_le_of_lt (by rw [pow_succ']; linarith) hn
          linarith
        · have hpow_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
          linarith

/-- Exact evaluation of the closed Hutchinson operator on $[0, 3/4]$:
$G_{\mathcal{S}}([0, 3/4]) = [0, 3/4]$. -/
theorem setClosedHutchinsonOp_geometricContractionIIFS_Icc :
    setClosedHutchinsonOp geometricContractionIIFS (Icc (0 : ℝ) (3 / 4)) = Icc 0 (3 / 4) := by
  rw [setClosedHutchinsonOp_eq_closure_setHutchinsonOp,
    setHutchinsonOp_geometricContractionIIFS_Icc,
    closure_Ioc (by norm_num : (0 : ℝ) ≠ 3 / 4)]

/-- Identification of the attractor of `Dynamics.geometricContractionIIFS` as the interval
$[0, 3/4]$. -/
theorem coe_attractor_geometricContractionIIFS :
    (isIIFSOfContractions_geometricContractionIIFS.attractor : Set ℝ) = Icc 0 (3 / 4) := by
  let B : NonemptyBoundedCloseds ℝ :=
    ⟨Icc 0 (3 / 4), ⟨⟨0, by norm_num⟩, isClosed_Icc, isBounded_Icc 0 (3 / 4)⟩⟩
  have hB : B = isIIFSOfContractions_geometricContractionIIFS.attractor :=
    isIIFSOfContractions_geometricContractionIIFS.eq_attractor_of_setClosedHutchinsonOp_eq
      setClosedHutchinsonOp_geometricContractionIIFS_Icc
  exact congrArg SetLike.coe hB.symm

/-- Essential closure witness: on the attractor $[0, 3/4]$ of `Dynamics.geometricContractionIIFS`,
the unclosed Hutchinson union $F_{\mathcal{S}}(A)$ fails to equal $A$. -/
theorem setHutchinsonOp_attractor_ne_geometricContractionIIFS :
    setHutchinsonOp geometricContractionIIFS
        (isIIFSOfContractions_geometricContractionIIFS.attractor : Set ℝ) ≠
      (isIIFSOfContractions_geometricContractionIIFS.attractor : Set ℝ) := by
  rw [coe_attractor_geometricContractionIIFS, setHutchinsonOp_geometricContractionIIFS_Icc]
  intro heq
  have h0 : (0 : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := heq ▸ ⟨le_rfl, by norm_num⟩
  exact h0.1.false

/-- Every branch of `Dynamics.unboundedShiftIFS` has extended Lipschitz constant
`ENNReal.ofReal (1 / 2)`. -/
theorem eLipschitzConst_unboundedShiftIFS (n : ℕ) :
    Metric.eLipschitzConst (unboundedShiftIFS n) = ENNReal.ofReal (1 / 2) := by
  refine Metric.eLipschitzConst_eq_ofReal_of_dist_eq (by norm_num) fun x y ↦ ?_
  simp only [unboundedShiftIFS_apply, Real.dist_eq]
  rw [show x / 2 + (n : ℝ) - (y / 2 + (n : ℝ)) = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_nonneg (by norm_num)]

/-- Negative witness: `Dynamics.unboundedShiftIFS` fails `Metric.IsBoundedFamily` on
$\mathbb{R}$. -/
theorem not_isBoundedFamily_unboundedShiftIFS : ¬ Metric.IsBoundedFamily unboundedShiftIFS :=
  fun h ↦ not_isBoundedIFS_unboundedShiftIFS
    ⟨fun n ↦ (isHyperbolicIFSWith_unboundedShiftIFS.lipschitzWith n).continuous, fun _ hA ↦ h hA⟩

/-- Negative witness: `Dynamics.unboundedShiftIFS` is not an IIFS of contractions. -/
theorem not_isIIFSOfContractions_unboundedShiftIFS : ¬ IsIIFSOfContractions unboundedShiftIFS :=
  fun h ↦ not_isBoundedFamily_unboundedShiftIFS h.isBoundedFamily

/-- Existential positive witness of a countable-branch contracting IIFS on $\mathbb{R}$. -/
theorem exists_isIIFSOfContractions_nat : ∃ w : ℕ → ℝ → ℝ, IsIIFSOfContractions w :=
  ⟨geometricContractionIIFS, isIIFSOfContractions_geometricContractionIIFS⟩

/-- Separation witness on $\mathbb{R}$: `Dynamics.IsHyperbolicIFS` does not imply
`Dynamics.IsIIFSOfContractions` when the index set $\iota = \mathbb{N}$ is infinite. -/
theorem exists_isHyperbolicIFS_not_isIIFSOfContractions_nat :
    ∃ w : ℕ → ℝ → ℝ, IsHyperbolicIFS w ∧ ¬ IsIIFSOfContractions w :=
  ⟨unboundedShiftIFS, isHyperbolicIFSWith_unboundedShiftIFS.isHyperbolicIFS,
    not_isIIFSOfContractions_unboundedShiftIFS⟩

end ConcreteWitnesses

end Dynamics
