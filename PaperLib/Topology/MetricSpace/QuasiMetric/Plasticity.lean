module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Metric and Quasi-Metric Plasticity, Total Boundedness, and Dense Rigidity

This module develops metric and $T_0$-quasi-metric plasticity and rigidity
(`PaperLib.Metric.IsPlastic`, `PaperLib.Metric.IsNonexpansivelyRigid`,
`PaperLib.Metric.IsQPlastic`, `PaperLib.Metric.IsQRigid`), their invariance
under isometric and quasi-isometric equivalences (`PaperLib.IsometryEquiv.isPlastic_iff`,
`PaperLib.IsometryEquiv.isRigid_iff`, `PaperLib.Metric.QuasiMetricEquiv.isQPlastic_iff`,
`Metric.QuasiMetricEquiv.isQRigid_iff`) and dual passage (`Metric.isQPlastic_dualPremetric_iff`,
`Metric.isQRigid_dualPremetric_iff`), the Freudenthal--Hurewicz (1936) and
Naimpally--Piotrowski--Wingler (2006) plasticity theorems for totally bounded and compact metric and
$T_0$-quasi-metric spaces, $c$-crowded spaces (`Metric.IsCCrowded`), the
Banakh--Mazurenko--Zavarzina (2026) dense-rigidity theorem (proved under standard Lean axioms) for
separable $c$-crowded metric and $T_0$-quasi-metric spaces, and concrete witnesses on intervals,
$\mathbb{R}$, $\mathbb{Z}$, and asymmetric normed real vector spaces.

## Main declarations

- `Metric.IsPlastic`, `Metric.IsNonexpansivelyRigid`, `Metric.IsNonexpansivelyRigid.isPlastic`,
  `IsometryEquiv.isPlastic_iff`, `IsometryEquiv.isRigid_iff`, `Metric.isRigid_of_subsingleton`,
  `Metric.isPlastic_of_subsingleton`: metric plasticity and rigidity with invariance and
  subsingleton witnesses.
- `Metric.IsQPlastic`, `Metric.IsQRigid`, `Metric.IsQRigid.isQPlastic`,
  `Metric.isQPlastic_dist_iff_isPlastic`, `Metric.isQRigid_dist_iff_isRigid`,
  `Metric.isQPlastic_symmetrizeDist_iff_isPlastic_symmetrized`,
  `Metric.isQRigid_symmetrizeDist_iff_isRigid_symmetrized`,
  `Metric.isQPlastic_dualPremetric_iff`, `Metric.isQRigid_dualPremetric_iff`,
  `Metric.QuasiMetricEquiv.isQPlastic_iff`, `Metric.QuasiMetricEquiv.isQRigid_iff`,
  `Metric.IsQRigid.of_isRigid_symmetrized`,
  `Metric.IsQuasiNonexpansive.isQuasiMetricEmbedding_of_sumSymmetrizeDist_eq`,
  `Metric.IsQuasiNonexpansive.isQuasiMetricEmbedding_of_bijective_of_finite`,
  `Metric.isQPlastic_of_finite`: $q$-plasticity, $q$-rigidity, sum-symmetrization preservation, and
  finite-order plasticity.
- `Metric.dist_eq_of_surjective_nonexpansive_of_totallyBounded`,
  `Metric.IsPlastic.of_totallyBounded`, `Metric.IsPlastic.of_compactSpace`,
  `Metric.isQuasiMetricIsometry_of_totallyBounded_symmetrized`,
  `Metric.IsQPlastic.of_totallyBounded_symmetrized`,
  `Metric.IsQPlastic.of_compactSpace_symmetrized`:
  Freudenthal--Hurewicz and Naimpally--Piotrowski--Wingler plasticity for totally bounded and
  compact spaces.
- `Metric.IsCCrowded`, `Homeomorph.isCCrowded_iff`,
  `Metric.exists_dense_isRigid_of_isCCrowded`, `Metric.exists_dense_isQRigid_of_isCCrowded`:
  $c$-crowded spaces and Banakh--Mazurenko--Zavarzina dense rigidity for separable $c$-crowded
  metric and $T_0$-quasi-metric spaces.
- `Metric.isPlastic_Icc`, `Metric.not_isPlastic_real`, `Metric.isCCrowded_real`,
  `Metric.exists_dense_isRigid_real`, `Metric.isQPlastic_upperQuasiMetricInt`,
  `Metric.not_isQRigid_upperQuasiMetricInt`, `Metric.AsymmetricNorm.not_isQPlastic`,
  `Metric.not_isQPlastic_upperQuasiMetric`: positive and negative plasticity, $c$-crowdedness, and
  dense-rigidity witnesses.

## References

* Collins Amburo Agyingi, *Nonexpansive Bijections in $T_0$-Quasi-Metric Spaces and Their
  $q$-Hyperconvex Hulls*, arXiv:2610.10077 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace UniformSpace
open scoped Cardinal NNReal Ordinal Topology

open Metric

namespace PaperLib.Metric

/-! ### Metric and $T_0$-Quasi-Metric Plasticity and Rigidity -/

section DefinitionsAndBasic

variable {X Y : Type*}

/-- A pseudometric space $X$ is *plastic* (more precisely, bijectively nonexpansively plastic) if
every bijective nonexpansive self-map $F : X \to X$ preserves all distances. -/
@[expose]
def IsPlastic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) →
    ∀ x y, dist (F x) (F y) = dist x y

lemma isPlastic_def (X : Type*) [PseudoMetricSpace X] :
    IsPlastic X =
      (∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) →
        ∀ x y, dist (F x) (F y) = dist x y) := rfl

@[grind =]
lemma isPlastic_iff {X : Type*} [PseudoMetricSpace X] :
    IsPlastic X ↔
      ∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) →
        ∀ x y, dist (F x) (F y) = dist x y := Iff.rfl

/-- A pseudometric space $X$ is *rigid* (with respect to nonexpansive bijections) if every
bijective nonexpansive self-map $F : X \to X$ equals the identity map. -/
@[expose]
def IsNonexpansivelyRigid (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) → ∀ x, F x = x

lemma isNonexpansivelyRigid_def (X : Type*) [PseudoMetricSpace X] :
    IsNonexpansivelyRigid X =
      (∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) →
        ∀ x, F x = x) := rfl

@[grind =]
lemma isNonexpansivelyRigid_iff {X : Type*} [PseudoMetricSpace X] :
    IsNonexpansivelyRigid X ↔
      ∀ F : X → X, Function.Bijective F → (∀ x y, dist (F x) (F y) ≤ dist x y) →
        ∀ x, F x = x := Iff.rfl

/-- Every rigid pseudometric space is plastic. -/
theorem IsNonexpansivelyRigid.isPlastic {X : Type*} [PseudoMetricSpace X]
    (hX : IsNonexpansivelyRigid X) : IsPlastic X :=
  fun F hF hne x y ↦ by rw [hX F hF hne x, hX F hF hne y]

private lemma isPlastic_of_isometryEquiv {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (φ : A ≃ᵢ B) (hA : IsPlastic A) : IsPlastic B := by
  intro G hG hne u v
  have hF : ∀ x y, dist (φ.symm (G (φ x))) (φ.symm (G (φ y))) = dist x y :=
    hA (φ.symm ∘ G ∘ φ) (φ.symm.bijective.comp (hG.comp φ.bijective)) fun x y ↦ by
      simpa only [comp_apply, φ.symm.dist_eq, φ.dist_eq] using hne (φ x) (φ y)
  have heq := hF (φ.symm u) (φ.symm v)
  simpa only [φ.symm.dist_eq, φ.apply_symm_apply] using heq

private lemma isRigid_of_isometryEquiv {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (φ : A ≃ᵢ B) (hA : IsNonexpansivelyRigid A) : IsNonexpansivelyRigid B := by
  intro G hG hne u
  have hF : ∀ x, φ.symm (G (φ x)) = x :=
    hA (φ.symm ∘ G ∘ φ) (φ.symm.bijective.comp (hG.comp φ.bijective)) fun x y ↦ by
      simpa only [comp_apply, φ.symm.dist_eq, φ.dist_eq] using hne (φ x) (φ y)
  simpa only [φ.apply_symm_apply] using congrArg φ (hF (φ.symm u))

end DefinitionsAndBasic

end PaperLib.Metric

namespace PaperLib.IsometryEquiv

/-- Plasticity is invariant under isometric equivalences `IsometryEquiv`. -/
theorem isPlastic_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : PaperLib.Metric.IsPlastic X ↔ PaperLib.Metric.IsPlastic Y :=
  ⟨PaperLib.Metric.isPlastic_of_isometryEquiv e,
    PaperLib.Metric.isPlastic_of_isometryEquiv e.symm⟩

/-- Rigidity is invariant under isometric equivalences `IsometryEquiv`. -/
theorem isRigid_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    PaperLib.Metric.IsNonexpansivelyRigid X ↔ PaperLib.Metric.IsNonexpansivelyRigid Y :=
  ⟨PaperLib.Metric.isRigid_of_isometryEquiv e,
    PaperLib.Metric.isRigid_of_isometryEquiv e.symm⟩

end PaperLib.IsometryEquiv

namespace PaperLib.Metric

section DefinitionsAndBasic

variable {X Y : Type*}

/-- Every subsingleton pseudometric space is rigid. -/
theorem isRigid_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    IsNonexpansivelyRigid X :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- Every subsingleton pseudometric space is plastic. -/
theorem isPlastic_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    IsPlastic X :=
  (isRigid_of_subsingleton X).isPlastic

/-- A space $(X, d)$ is *$q$-plastic* if every bijective quasi-nonexpansive self-map
$F : X \to X$ is a quasi-metric isometric embedding. -/
@[expose]
def IsQPlastic {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F → IsQuasiMetricEmbedding d d F

lemma isQPlastic_def {X : Type*} (d : X → X → ℝ) :
    IsQPlastic d =
      (∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F →
        IsQuasiMetricEmbedding d d F) := rfl

@[grind =]
lemma isQPlastic_iff {X : Type*} {d : X → X → ℝ} :
    IsQPlastic d ↔
      ∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F →
        IsQuasiMetricEmbedding d d F := Iff.rfl

/-- A space $(X, d)$ is *$q$-rigid* if every bijective quasi-nonexpansive self-map $F : X \to X$
equals the identity map. -/
@[expose]
def IsQRigid {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F → ∀ x, F x = x

lemma isQRigid_def {X : Type*} (d : X → X → ℝ) :
    IsQRigid d =
      (∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F → ∀ x, F x = x) := rfl

@[grind =]
lemma isQRigid_iff {X : Type*} {d : X → X → ℝ} :
    IsQRigid d ↔
      ∀ F : X → X, Function.Bijective F → IsQuasiNonexpansive d d F → ∀ x, F x = x := Iff.rfl

/-- Every $q$-rigid space is $q$-plastic. -/
theorem IsQRigid.isQPlastic {X : Type*} {d : X → X → ℝ} (hd : IsQRigid d) : IsQPlastic d :=
  fun F hF hne x y ↦ by rw [hd F hF hne x, hd F hF hne y]

/-- On any pseudometric space $X$, `dist` is $q$-plastic if and only if $X$ is plastic. -/
theorem isQPlastic_dist_iff_isPlastic {X : Type*} [PseudoMetricSpace X] :
    IsQPlastic (dist : X → X → ℝ) ↔ IsPlastic X := by
  simp only [isQPlastic_iff, isPlastic_iff, isQuasiNonexpansive_iff, isQuasiMetricEmbedding_iff]

/-- On any pseudometric space $X$, `dist` is $q$-rigid if and only if $X$ is rigid. -/
theorem isQRigid_dist_iff_isRigid {X : Type*} [PseudoMetricSpace X] :
    IsQRigid (dist : X → X → ℝ) ↔ IsNonexpansivelyRigid X := by
  simp only [isQRigid_iff, isNonexpansivelyRigid_iff, isQuasiNonexpansive_iff]

/-- For a $T_0$-quasi-metric $d$, `symmetrizeDist d` is $q$-plastic if and only if `Symmetrized d`
is plastic. -/
theorem isQPlastic_symmetrizeDist_iff_isPlastic_symmetrized {X : Type*} (d : X → X → ℝ)
    [IsT0QuasiMetric d] : IsQPlastic (symmetrizeDist d) ↔ IsPlastic (Symmetrized d) := by
  refine ⟨fun h F hF hne p q ↦ ?_, fun h F hF hne x y ↦ ?_⟩
  · have hG := h (ofSymm d ∘ F ∘ toSymm d)
      ((ofSymm d).bijective.comp (hF.comp (toSymm d).bijective)) fun x y ↦ by
        rw [comp_apply, comp_apply, comp_apply, comp_apply, ← dist_toSymm, ← dist_toSymm,
          toSymm_ofSymm, toSymm_ofSymm]
        exact hne (toSymm d x) (toSymm d y)
    have heq := hG (ofSymm d p) (ofSymm d q)
    rw [comp_apply, comp_apply, comp_apply, comp_apply, ← dist_toSymm, ← dist_toSymm,
      toSymm_ofSymm, toSymm_ofSymm] at heq
    exact heq
  · have hG := h (toSymm d ∘ F ∘ ofSymm d)
      ((toSymm d).bijective.comp (hF.comp (ofSymm d).bijective)) fun p q ↦ by
        rw [comp_apply, comp_apply, comp_apply, comp_apply, dist_toSymm, dist_symmetrized_def]
        exact hne (ofSymm d p) (ofSymm d q)
    have heq := hG (toSymm d x) (toSymm d y)
    rw [comp_apply, comp_apply, comp_apply, comp_apply, dist_toSymm, dist_toSymm,
      ofSymm_toSymm, ofSymm_toSymm] at heq
    exact heq

/-- For a $T_0$-quasi-metric $d$, `symmetrizeDist d` is $q$-rigid if and only if `Symmetrized d`
is rigid. -/
theorem isQRigid_symmetrizeDist_iff_isRigid_symmetrized {X : Type*} (d : X → X → ℝ)
    [IsT0QuasiMetric d] : IsQRigid (symmetrizeDist d) ↔ IsNonexpansivelyRigid (Symmetrized d) := by
  refine ⟨fun h F hF hne p ↦ ?_, fun h F hF hne x ↦ ?_⟩
  · have hG := h (ofSymm d ∘ F ∘ toSymm d)
      ((ofSymm d).bijective.comp (hF.comp (toSymm d).bijective)) (fun x y ↦ by
        rw [comp_apply, comp_apply, comp_apply, comp_apply, ← dist_toSymm, ← dist_toSymm,
          toSymm_ofSymm, toSymm_ofSymm]
        exact hne (toSymm d x) (toSymm d y)) (ofSymm d p)
    simpa only [comp_apply, toSymm_ofSymm] using congrArg (toSymm d) hG
  · have hG := h (toSymm d ∘ F ∘ ofSymm d)
      ((toSymm d).bijective.comp (hF.comp (ofSymm d).bijective)) (fun p q ↦ by
        rw [comp_apply, comp_apply, comp_apply, comp_apply, dist_toSymm, dist_symmetrized_def]
        exact hne (ofSymm d p) (ofSymm d q)) (toSymm d x)
    simpa only [comp_apply, ofSymm_toSymm] using congrArg (ofSymm d) hG

/-- If the symmetrized metric space `Symmetrized d` is rigid, then $d$ is $q$-rigid. -/
theorem IsQRigid.of_isRigid_symmetrized {X : Type*} {d : X → X → ℝ} [IsT0QuasiMetric d]
    (h : IsNonexpansivelyRigid (Symmetrized d)) : IsQRigid d := fun F hF hne x ↦
  (isQRigid_symmetrizeDist_iff_isRigid_symmetrized d).mpr h F hF hne.symmetrizeDist x

/-- A function $d$ is $q$-plastic if and only if its dual `QuasiUniformity.dualPremetric d` is
$q$-plastic. -/
theorem isQPlastic_dualPremetric_iff {X : Type*} (d : X → X → ℝ) :
    IsQPlastic (QuasiUniformity.dualPremetric d) ↔ IsQPlastic d :=
  ⟨fun h F hF hne x y ↦ h F hF hne.dualPremetric y x,
    fun h F hF hne x y ↦ h F hF hne.dualPremetric y x⟩

/-- A function $d$ is $q$-rigid if and only if its dual `QuasiUniformity.dualPremetric d` is
$q$-rigid. -/
theorem isQRigid_dualPremetric_iff {X : Type*} (d : X → X → ℝ) :
    IsQRigid (QuasiUniformity.dualPremetric d) ↔ IsQRigid d :=
  ⟨fun h F hF hne ↦ h F hF hne.dualPremetric, fun h F hF hne ↦ h F hF hne.dualPremetric⟩

private lemma isQPlastic_of_quasiMetricEquiv {A B : Type*} {dA : A → A → ℝ} {dB : B → B → ℝ}
    (φ : QuasiMetricEquiv dA dB) (hA : IsQPlastic dA) : IsQPlastic dB := by
  intro G hG hne u v
  have hF := hA (φ.symm ∘ G ∘ φ)
    (φ.symm.isQuasiMetricIsometry.1.comp (hG.comp φ.isQuasiMetricIsometry.1))
    (φ.symm.isQuasiMetricEmbedding.isQuasiNonexpansive.comp
      (hne.comp φ.isQuasiMetricEmbedding.isQuasiNonexpansive))
  have heq := hF (φ.symm u) (φ.symm v)
  simpa only [comp_apply, φ.symm.map_dist, φ.apply_symm_apply] using heq

/-- $q$-Plasticity is invariant under `Metric.QuasiMetricEquiv`. -/
theorem QuasiMetricEquiv.isQPlastic_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    (e : QuasiMetricEquiv dX dY) : IsQPlastic dX ↔ IsQPlastic dY :=
  ⟨isQPlastic_of_quasiMetricEquiv e, isQPlastic_of_quasiMetricEquiv e.symm⟩

private lemma isQRigid_of_quasiMetricEquiv {A B : Type*} {dA : A → A → ℝ} {dB : B → B → ℝ}
    (φ : QuasiMetricEquiv dA dB) (hA : IsQRigid dA) : IsQRigid dB := by
  intro G hG hne u
  have hF := hA (φ.symm ∘ G ∘ φ)
    (φ.symm.isQuasiMetricIsometry.1.comp (hG.comp φ.isQuasiMetricIsometry.1))
    (φ.symm.isQuasiMetricEmbedding.isQuasiNonexpansive.comp
      (hne.comp φ.isQuasiMetricEmbedding.isQuasiNonexpansive)) (φ.symm u)
  simpa only [comp_apply, φ.apply_symm_apply] using congrArg φ hF

/-- $q$-Rigidity is invariant under `Metric.QuasiMetricEquiv`. -/
theorem QuasiMetricEquiv.isQRigid_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    (e : QuasiMetricEquiv dX dY) : IsQRigid dX ↔ IsQRigid dY :=
  ⟨isQRigid_of_quasiMetricEquiv e, isQRigid_of_quasiMetricEquiv e.symm⟩

/-- Every subsingleton space is $q$-rigid. -/
theorem isQRigid_of_subsingleton {X : Type*} (d : X → X → ℝ) [Subsingleton X] : IsQRigid d :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- Every subsingleton space is $q$-plastic. -/
theorem isQPlastic_of_subsingleton {X : Type*} (d : X → X → ℝ) [Subsingleton X] : IsQPlastic d :=
  (isQRigid_of_subsingleton d).isQPlastic

/-- Any quasi-nonexpansive map that preserves the additive symmetrization `Metric.sumSymmetrizeDist`
is a quasi-metric isometric embedding. -/
theorem IsQuasiNonexpansive.isQuasiMetricEmbedding_of_sumSymmetrizeDist_eq
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {F : X → Y} (hne : IsQuasiNonexpansive dX dY F)
    (hsum : ∀ x y, Metric.sumSymmetrizeDist dY (F x) (F y) = Metric.sumSymmetrizeDist dX x y) :
    IsQuasiMetricEmbedding dX dY F := by
  intro x y
  have h₁ : dY (F x) (F y) ≤ dX x y := hne x y
  have h₂ : dY (F y) (F x) ≤ dX y x := hne y x
  have hs := hsum x y
  simp only [sumSymmetrizeDist_apply] at hs
  linarith

private lemma isQuasiNonexpansive_iterate {d : X → X → ℝ} {F : X → X}
    (hF : IsQuasiNonexpansive d d F) : ∀ n : ℕ, IsQuasiNonexpansive d d (F^[n])
  | 0 => IsQuasiNonexpansive.id d
  | n + 1 => fun x y ↦ by
    simpa only [Function.iterate_succ_apply'] using
      (hF (F^[n] x) (F^[n] y)).trans (isQuasiNonexpansive_iterate hF n x y)

/-- Every bijective quasi-nonexpansive self-map of a finite space is a quasi-metric isometric
embedding. -/
theorem IsQuasiNonexpansive.isQuasiMetricEmbedding_of_bijective_of_finite [Finite X]
    {d : X → X → ℝ} {F : X → X} (hF : Function.Bijective F) (hne : IsQuasiNonexpansive d d F) :
    IsQuasiMetricEmbedding d d F := by
  classical
  let σ : Equiv.Perm X := Equiv.ofBijective F hF
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := hfin.orderOf_pos
  have hpow : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have hiter : ∀ k : ℕ, ∀ x : X, F^[k] x = (σ ^ k) x := fun k x ↦ by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih x]
      rfl
  intro x y
  refine le_antisymm (hne x y) ?_
  have hN : orderOf σ = (orderOf σ - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hx : F^[orderOf σ] x = x := by rw [hiter, hpow]; rfl
  have hy : F^[orderOf σ] y = y := by rw [hiter, hpow]; rfl
  have hx' : F^[orderOf σ] x = F^[orderOf σ - 1] (F x) := by
    conv_lhs => rw [hN, Function.iterate_succ_apply]
  have hy' : F^[orderOf σ] y = F^[orderOf σ - 1] (F y) := by
    conv_lhs => rw [hN, Function.iterate_succ_apply]
  calc
    d x y = d (F^[orderOf σ] x) (F^[orderOf σ] y) := by rw [hx, hy]
    _ = d (F^[orderOf σ - 1] (F x)) (F^[orderOf σ - 1] (F y)) := by rw [hx', hy']
    _ ≤ d (F x) (F y) := isQuasiNonexpansive_iterate hne (orderOf σ - 1) (F x) (F y)

/-- Every finite space is $q$-plastic. -/
theorem isQPlastic_of_finite {X : Type*} (d : X → X → ℝ) [Finite X] : IsQPlastic d :=
  fun _ hF hne ↦ hne.isQuasiMetricEmbedding_of_bijective_of_finite hF

/-- Every finite pseudometric space is plastic. -/
theorem isPlastic_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X] : IsPlastic X :=
  isQPlastic_dist_iff_isPlastic.mp (isQPlastic_of_finite dist)

end DefinitionsAndBasic

/-! ### Freudenthal--Hurewicz and Naimpally--Piotrowski--Wingler Plasticity Theorems -/

section TotallyBoundedPlasticity

private lemma backward_orbit_iterate {X : Type*} {F g : X → X} (hFg : ∀ z, F (g z) = z)
    (a : X) : ∀ j r : ℕ, F^[j] (g^[r + j] a) = g^[r] a
  | 0, r => rfl
  | j + 1, r => by
    rw [show r + (j + 1) = (r + j) + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_succ_apply', hFg]
    exact backward_orbit_iterate hFg a j r

private lemma dist_iterate_le {X : Type*} [PseudoMetricSpace X] {F : X → X}
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∀ n : ℕ, ∀ x y : X, dist (F^[n] x) (F^[n] y) ≤ dist x y
  | 0, _, _ => le_rfl
  | n + 1, x, y => by
    simpa only [Function.iterate_succ_apply'] using
      (hne (F^[n] x) (F^[n] y)).trans (dist_iterate_le hne n x y)

/-- **Freudenthal--Hurewicz (1936) and Naimpally--Piotrowski--Wingler (2006)**: every surjective
nonexpansive self-map of a totally bounded pseudometric space preserves all distances. -/
theorem dist_eq_of_surjective_nonexpansive_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {F : X → X} (hsurj : Function.Surjective F)
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (x y : X) : dist (F x) (F y) = dist x y := by
  refine le_antisymm (hne x y) ?_
  by_contra! hlt
  set ε : ℝ := dist x y - dist (F x) (F y)
  have hε : 0 < ε := sub_pos.mpr hlt
  let g : X → X := fun z ↦ Classical.choose (hsurj z)
  have hFg : ∀ z, F (g z) = z := fun z ↦ Classical.choose_spec (hsurj z)
  let xseq : ℕ → X := fun n ↦ g^[n] x
  let yseq : ℕ → X := fun n ↦ g^[n] y
  have hsep : ∀ m n : ℕ, m < n → ε / 2 ≤ dist (xseq m, yseq m) (xseq n, yseq n) := by
    intro m n hmn
    let k : ℕ := n - m - 1
    have hn : n = k + (m + 1) := by omega
    have hxm : F^[m + 1] (xseq m) = F x := by
      have hb := backward_orbit_iterate hFg x m 0
      rw [zero_add] at hb
      rw [Function.iterate_succ_apply']
      dsimp only [xseq]
      rw [hb]
      rfl
    have hym : F^[m + 1] (yseq m) = F y := by
      have hb := backward_orbit_iterate hFg y m 0
      rw [zero_add] at hb
      rw [Function.iterate_succ_apply']
      dsimp only [yseq]
      rw [hb]
      rfl
    have hxn : F^[m + 1] (xseq n) = xseq k := by
      simpa only [xseq, hn] using backward_orbit_iterate hFg x (m + 1) k
    have hyn : F^[m + 1] (yseq n) = yseq k := by
      simpa only [yseq, hn] using backward_orbit_iterate hFg y (m + 1) k
    have hx_ret : F^[k] (xseq k) = x := by
      have hb := backward_orbit_iterate hFg x k 0
      rwa [zero_add] at hb
    have hy_ret : F^[k] (yseq k) = y := by
      have hb := backward_orbit_iterate hFg y k 0
      rwa [zero_add] at hb
    have hx0 : dist x y ≤ dist (xseq k) (yseq k) := by
      rw [← hx_ret, ← hy_ret]
      exact dist_iterate_le hne k (xseq k) (yseq k)
    have htri : dist (xseq k) (yseq k) ≤
        dist (xseq k) (F x) + dist (F x) (F y) + dist (F y) (yseq k) :=
      dist_triangle4 _ _ _ _
    have hdx : dist (xseq k) (F x) ≤ dist (xseq m) (xseq n) := by
      rw [← hxn, ← hxm, dist_comm (xseq m) (xseq n)]
      exact dist_iterate_le hne (m + 1) (xseq n) (xseq m)
    have hdy : dist (F y) (yseq k) ≤ dist (yseq m) (yseq n) := by
      rw [← hym, ← hyn]
      exact dist_iterate_le hne (m + 1) (yseq m) (yseq n)
    have hsum : ε ≤ dist (xseq m) (xseq n) + dist (yseq m) (yseq n) := by linarith
    rw [Prod.dist_eq]
    linarith [hsum, le_max_left (dist (xseq m) (xseq n)) (dist (yseq m) (yseq n)),
      le_max_right (dist (xseq m) (xseq n)) (dist (yseq m) (yseq n))]
  obtain ⟨s, hsfin, hscov⟩ := Metric.totallyBounded_iff.mp htb (ε / 4) (div_pos hε (by norm_num))
  have hmem : ∀ z : X, ∃ a ∈ s, z ∈ Metric.ball a (ε / 4) := fun z ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hscov (Set.mem_univ z)
  let c : ℕ → ↥s × ↥s := fun n ↦
    (⟨Classical.choose (hmem (xseq n)), (Classical.choose_spec (hmem (xseq n))).1⟩,
     ⟨Classical.choose (hmem (yseq n)), (Classical.choose_spec (hmem (yseq n))).1⟩)
  have hcx : ∀ n : ℕ, dist (xseq n) (c n).1.val < ε / 4 := fun n ↦
    (Classical.choose_spec (hmem (xseq n))).2
  have hcy : ∀ n : ℕ, dist (yseq n) (c n).2.val < ε / 4 := fun n ↦
    (Classical.choose_spec (hmem (yseq n))).2
  have _ : Finite ↥s := hsfin
  have _ : Finite (↥s × ↥s) := inferInstance
  obtain ⟨m, n, hne_mn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hcm1 : (c m).1 = (c n).1 := congrArg Prod.fst hcmn
  have hcm2 : (c m).2 = (c n).2 := congrArg Prod.snd hcmn
  have hclose_x : dist (xseq m) (xseq n) < ε / 2 := by
    have h1 : dist (xseq m) (c n).1.val < ε / 4 := by rw [← hcm1]; exact hcx m
    have h2 : dist (c n).1.val (xseq n) < ε / 4 := by rw [dist_comm]; exact hcx n
    linarith [dist_triangle (xseq m) (c n).1.val (xseq n)]
  have hclose_y : dist (yseq m) (yseq n) < ε / 2 := by
    have h1 : dist (yseq m) (c n).2.val < ε / 4 := by rw [← hcm2]; exact hcy m
    have h2 : dist (c n).2.val (yseq n) < ε / 4 := by rw [dist_comm]; exact hcy n
    linarith [dist_triangle (yseq m) (c n).2.val (yseq n)]
  have hclose : dist (xseq m, yseq m) (xseq n, yseq n) < ε / 2 := by
    rw [Prod.dist_eq]
    exact max_lt hclose_x hclose_y
  rcases lt_or_gt_of_ne hne_mn with hlt_mn | hgt_mn
  · linarith [hsep m n hlt_mn]
  · rw [dist_comm] at hclose
    linarith [hsep n m hgt_mn]

/-- Every surjective nonexpansive self-map of a totally bounded metric space is a bijective
isometry. -/
theorem bijective_isometry_of_surjective_nonexpansive_of_totallyBounded {X : Type*} [MetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {F : X → X} (hsurj : Function.Surjective F)
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) : Function.Bijective F ∧ Isometry F := by
  have hisom : Isometry F :=
    Isometry.of_dist_eq (dist_eq_of_surjective_nonexpansive_of_totallyBounded htb hsurj hne)
  exact ⟨⟨hisom.injective, hsurj⟩, hisom⟩

/-- Every totally bounded pseudometric space is plastic. -/
theorem IsPlastic.of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) : IsPlastic X :=
  fun _ hF hne ↦ dist_eq_of_surjective_nonexpansive_of_totallyBounded htb hF.surjective hne

/-- Every compact pseudometric space is plastic. -/
theorem IsPlastic.of_compactSpace (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    IsPlastic X :=
  IsPlastic.of_totallyBounded isCompact_univ.totallyBounded

/-- If the symmetrized metric space `Symmetrized d` is totally bounded, then every surjective
quasi-nonexpansive self-map of $(X, d)$ is a quasi-metric isometry. -/
theorem isQuasiMetricIsometry_of_totallyBounded_symmetrized {X : Type*} (d : X → X → ℝ)
    [IsT0QuasiMetric d] (htb : TotallyBounded (Set.univ : Set (Symmetrized d))) {F : X → X}
    (hsurj : Function.Surjective F) (hne : IsQuasiNonexpansive d d F) :
    IsQuasiMetricIsometry d d F := by
  let _instM : MetricSpace X := sumSymmetrizeMetricSpace d
  have htb_sum : @TotallyBounded X _instM.toUniformSpace (Set.univ : Set X) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    refine ⟨ofSymm d '' t, htfin.image _, fun x _ ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := by
      simpa only [Set.mem_iUnion, exists_prop] using htcov (Set.mem_univ (toSymm d x))
    refine Set.mem_iUnion₂.mpr ⟨ofSymm d y, Set.mem_image_of_mem _ hy, ?_⟩
    change @dist X _instM.toDist x (ofSymm d y) < ε
    rw [dist_sumSymmetrizeMetricSpace]
    have hball : symmetrizeDist d x (ofSymm d y) < ε / 2 := by
      simpa only [Metric.mem_ball, dist_symmetrized_def, ofSymm_toSymm] using hxy
    linarith [sumSymmetrizeDist_le_two_mul_symmetrizeDist d x (ofSymm d y)]
  have hne_sum : ∀ x y, @dist X _instM.toDist (F x) (F y) ≤ @dist X _instM.toDist x y :=
    fun x y ↦ by
      simpa only [dist_sumSymmetrizeMetricSpace] using hne.sumSymmetrizeDist x y
  have hsum_eq : ∀ x y, sumSymmetrizeDist d (F x) (F y) = sumSymmetrizeDist d x y := fun x y ↦ by
    simpa only [dist_sumSymmetrizeMetricSpace] using
      @dist_eq_of_surjective_nonexpansive_of_totallyBounded X _instM.toPseudoMetricSpace
        htb_sum F hsurj hne_sum x y
  have hemb : IsQuasiMetricEmbedding d d F :=
    hne.isQuasiMetricEmbedding_of_sumSymmetrizeDist_eq hsum_eq
  exact ⟨⟨hemb.injective, hsurj⟩, hemb⟩

/-- Every $T_0$-quasi-metric space whose maximum symmetrization `Symmetrized d` is totally bounded
is $q$-plastic. -/
theorem IsQPlastic.of_totallyBounded_symmetrized {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d]
    (htb : TotallyBounded (Set.univ : Set (Symmetrized d))) : IsQPlastic d :=
  fun _ hF hne ↦ (isQuasiMetricIsometry_of_totallyBounded_symmetrized d htb hF.surjective hne).2

/-- Every $T_0$-quasi-metric space whose maximum symmetrization `Symmetrized d` is compact is
$q$-plastic. -/
theorem IsQPlastic.of_compactSpace_symmetrized {X : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d]
    [CompactSpace (Symmetrized d)] : IsQPlastic d :=
  IsQPlastic.of_totallyBounded_symmetrized d isCompact_univ.totallyBounded

end TotallyBoundedPlasticity

/-! ### $c$-Crowded Spaces and Banakh--Mazurenko--Zavarzina Dense Rigidity -/

section CCrowdedAndDenseRigidity

/-- A topological space $X$ is *$c$-crowded* if every nonempty open subset $U \subseteq X$
contains an uncountable compact subset $K \subseteq U$. -/
@[expose]
def IsCCrowded (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ K : Set X, K ⊆ U ∧ IsCompact K ∧ ¬ K.Countable

lemma isCCrowded_def (X : Type*) [TopologicalSpace X] :
    IsCCrowded X =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ K : Set X, K ⊆ U ∧ IsCompact K ∧ ¬ K.Countable) :=
  rfl

@[grind =]
lemma isCCrowded_iff {X : Type*} [TopologicalSpace X] :
    IsCCrowded X ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ K : Set X, K ⊆ U ∧ IsCompact K ∧ ¬ K.Countable :=
  Iff.rfl

private lemma isCCrowded_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (hA : IsCCrowded A) : IsCCrowded B := by
  intro U hUo hUne
  have hpre_ne : (φ ⁻¹' U).Nonempty :=
    let ⟨y, hy⟩ := hUne
    ⟨φ.symm y, by simpa only [Set.mem_preimage, φ.apply_symm_apply] using hy⟩
  obtain ⟨K, hKU, hKc, hKnc⟩ := hA (φ ⁻¹' U) (hUo.preimage φ.continuous) hpre_ne
  refine ⟨φ '' K, Set.image_subset_iff.mpr hKU, hKc.image φ.continuous, fun hcnt ↦ hKnc ?_⟩
  exact (hcnt.preimage φ.injective).mono (Set.subset_preimage_image φ K)

end CCrowdedAndDenseRigidity

end PaperLib.Metric

namespace PaperLib.Homeomorph

/-- Being $c$-crowded is preserved under homeomorphisms. -/
theorem isCCrowded_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : PaperLib.Metric.IsCCrowded X ↔ PaperLib.Metric.IsCCrowded Y :=
  ⟨PaperLib.Metric.isCCrowded_of_homeomorph e, PaperLib.Metric.isCCrowded_of_homeomorph e.symm⟩

end PaperLib.Homeomorph

namespace PaperLib.Metric

section CCrowdedAndDenseRigidity

universe u

private lemma continuum_le_mk_of_isCompact_not_countable {X : Type u} [MetricSpace X]
    [SeparableSpace X] {K : Set X} (hKc : IsCompact K) (hKnc : ¬ K.Countable) :
    (Cardinal.continuum : Cardinal.{u}) ≤ #↥K := by
  have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hcompK : CompleteSpace ↥K := completeSpace_coe_iff_isComplete.mpr hKc.isComplete
  have hunc : ¬ (Set.univ : Set ↥K).Countable := by
    simpa only [Set.countable_univ_iff, Set.countable_coe_iff] using hKnc
  obtain ⟨f, -, -, hfinj⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable hunc
  have hle : Cardinal.lift.{u, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, u} #↥K :=
    Cardinal.lift_mk_le'.mpr ⟨⟨f, hfinj⟩⟩
  have hcantor : #(ℕ → Bool) = (Cardinal.continuum : Cardinal.{0}) := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [hcantor, Cardinal.lift_continuum, Cardinal.lift_id'] at hle
  exact hle

private lemma dense_coe_image_of_dense {X : Type u} [MetricSpace X] {D : Set X} (hD : Dense D) :
    Dense (((↑) : X → UniformSpace.Completion X) '' D) :=
  UniformSpace.Completion.isDenseInducing_coe.dense_image.mpr hD

private lemma mk_completion_le_continuum (X : Type u) [MetricSpace X] [SeparableSpace X] :
    #(UniformSpace.Completion X) ≤ (Cardinal.continuum : Cardinal.{u}) := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hdense : Dense (((↑) : X → UniformSpace.Completion X) '' D₀) :=
    dense_coe_image_of_dense hD₀_dense
  let dMap : UniformSpace.Completion X → (↥D₀ → ULift.{u, 0} ℝ) :=
    fun z d ↦ ⟨dist z (d.val : UniformSpace.Completion X)⟩
  have hinj : Function.Injective dMap := by
    intro z₁ z₂ hz
    let S : Set (UniformSpace.Completion X) := {w | dist z₁ w = dist z₂ w}
    have hSclosed : IsClosed S :=
      isClosed_eq (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
    have hSsub : (((↑) : X → UniformSpace.Completion X) '' D₀) ⊆ S := by
      rintro _ ⟨d, hd, rfl⟩
      exact congrArg ULift.down (congrFun hz ⟨d, hd⟩)
    have hSuniv : S = Set.univ :=
      Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal hSsub hSclosed)
    have hz₂ : z₂ ∈ S := hSuniv ▸ Set.mem_univ z₂
    exact eq_of_dist_eq_zero (by simpa only [S, Set.mem_ofPred_eq, dist_self] using hz₂)
  have hle₁ : #(UniformSpace.Completion X) ≤ #(↥D₀ → ULift.{u, 0} ℝ) :=
    Cardinal.mk_le_of_injective hinj
  have hle₂ : #(↥D₀ → ULift.{u, 0} ℝ) ≤ (Cardinal.continuum : Cardinal.{u}) := by
    rw [← Cardinal.power_def, Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    calc
      (Cardinal.continuum : Cardinal.{u}) ^ #↥D₀
        ≤ (Cardinal.continuum : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero
            (Cardinal.le_aleph0_iff_set_countable.mpr hD₀_cnt)
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  exact hle₁.trans hle₂

private lemma mk_lipschitz_completion_ne_id_le_continuum (X : Type u) [MetricSpace X]
    [SeparableSpace X] :
    #{g : UniformSpace.Completion X → UniformSpace.Completion X //
        LipschitzWith 1 g ∧ g ≠ id} ≤ (Cardinal.continuum : Cardinal.{u}) := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hdense : Dense (((↑) : X → UniformSpace.Completion X) '' D₀) :=
    dense_coe_image_of_dense hD₀_dense
  let res : {g : UniformSpace.Completion X → UniformSpace.Completion X //
      LipschitzWith 1 g ∧ g ≠ id} → (↥D₀ → UniformSpace.Completion X) :=
    fun g d ↦ g.val (d.val : UniformSpace.Completion X)
  have hinj : Function.Injective res := by
    intro g₁ g₂ hres
    apply Subtype.ext
    refine g₁.property.1.continuous.ext_on hdense g₂.property.1.continuous ?_
    rintro _ ⟨d, hd, rfl⟩
    exact congrFun hres ⟨d, hd⟩
  calc
    #{g : UniformSpace.Completion X → UniformSpace.Completion X // LipschitzWith 1 g ∧ g ≠ id}
      ≤ #(↥D₀ → UniformSpace.Completion X) := Cardinal.mk_le_of_injective hinj
    _ = #(UniformSpace.Completion X) ^ #↥D₀ := (Cardinal.power_def _ _).symm
    _ ≤ (Cardinal.continuum : Cardinal.{u}) ^ #↥D₀ :=
        Cardinal.power_le_power_right (mk_completion_le_continuum X)
    _ ≤ (Cardinal.continuum : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero
          (Cardinal.le_aleph0_iff_set_countable.mpr hD₀_cnt)
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

private def DenseRigidityStep (X : Type u) [MetricSpace X] : Type u :=
  {p : Set X × Set (UniformSpace.Completion X) // #↥p.1 ≤ 2 ∧ #↥p.2 ≤ 1}

private lemma dense_rigidity_stage_step {X : Type u} [MetricSpace X] [SeparableSpace X]
    (hc : IsCCrowded X) {I : Type u} [LinearOrder I]
    (hI_lt : ∀ i : I, #(Set.Iio i) < (Cardinal.continuum : Cardinal.{u}))
    {D₀ : Set X} (hD₀_cnt : D₀.Countable) (i : I)
    (prev : ∀ j : I, j < i → DenseRigidityStep X)
    {g : UniformSpace.Completion X → UniformSpace.Completion X}
    (hg_lip : LipschitzWith 1 g) (hg_ne : g ≠ id) :
    ∃ p : DenseRigidityStep X,
      (∀ z ∈ p.val.1, (z : UniformSpace.Completion X) ∉ ⋃ j : Set.Iio i,
          (prev j.val j.property).val.2) ∧
      (∀ w ∈ p.val.2, w ∉ ((↑) : X → UniformSpace.Completion X) ''
        (D₀ ∪ ⋃ j : Set.Iio i, (prev j.val j.property).val.1)) ∧
      Disjoint (((↑) : X → UniformSpace.Completion X) '' p.val.1) p.val.2 ∧
      ((∃ x ∈ p.val.1, g (x : UniformSpace.Completion X) ∈ p.val.2) ∨
        (∃ x₁ ∈ p.val.1, ∃ x₂ ∈ p.val.1, x₁ ≠ x₂ ∧
          g (x₁ : UniformSpace.Completion X) = g (x₂ : UniformSpace.Completion X))) := by
  let A_prev : Set X := D₀ ∪ ⋃ j : Set.Iio i, (prev j.val j.property).val.1
  let B_prev : Set (UniformSpace.Completion X) := ⋃ j : Set.Iio i, (prev j.val j.property).val.2
  have hIio : #(Set.Iio i) < (Cardinal.continuum : Cardinal.{u}) := hI_lt i
  have hA_lt : #↥A_prev < (Cardinal.continuum : Cardinal.{u}) := by
    have hD₀_lt : #↥D₀ < (Cardinal.continuum : Cardinal.{u}) :=
      (Cardinal.le_aleph0_iff_set_countable.mpr hD₀_cnt).trans_lt Cardinal.aleph0_lt_continuum
    have hU_le : #↥(⋃ j : Set.Iio i, (prev j.val j.property).val.1) ≤ #(Set.Iio i) * 2 :=
      (Cardinal.mk_iUnion_le (fun j : Set.Iio i ↦ (prev j.val j.property).val.1)).trans
        (_root_.mul_le_mul' le_rfl (ciSup_le' fun j ↦ (prev j.val j.property).property.1))
    have hU_lt : #↥(⋃ j : Set.Iio i, (prev j.val j.property).val.1) <
        (Cardinal.continuum : Cardinal.{u}) :=
      hU_le.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hIio
        (Cardinal.nat_lt_continuum 2))
    exact (Cardinal.mk_union_le D₀ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hD₀_lt hU_lt)
  have hB_lt : #↥B_prev < (Cardinal.continuum : Cardinal.{u}) := by
    have hU_le : #↥B_prev ≤ #(Set.Iio i) * 1 :=
      (Cardinal.mk_iUnion_le (fun j : Set.Iio i ↦ (prev j.val j.property).val.2)).trans
        (_root_.mul_le_mul' le_rfl (ciSup_le' fun j ↦ (prev j.val j.property).property.2))
    rw [mul_one] at hU_le
    exact hU_le.trans_lt hIio
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hg_ne
  set δ : ℝ := dist z₀ (g z₀)
  have hδ : 0 < δ := dist_pos.mpr hz₀.symm
  let W : Set (UniformSpace.Completion X) := Metric.ball z₀ (δ / 3)
  let U : Set X := ((↑) : X → UniformSpace.Completion X) ⁻¹' W
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage (UniformSpace.Completion.continuous_coe X)
  have hU_ne : U.Nonempty :=
    UniformSpace.Completion.denseRange_coe.exists_mem_open Metric.isOpen_ball
      ⟨z₀, Metric.mem_ball_self (by positivity)⟩
  have hU_ne_fix :
      ∀ x ∈ U, g (x : UniformSpace.Completion X) ≠ (x : UniformSpace.Completion X) := by
    intro x hx hfx
    have hxW : dist (x : UniformSpace.Completion X) z₀ < δ / 3 := hx
    have hgx : dist (x : UniformSpace.Completion X) (g z₀) < δ / 3 := by
      have hlip := hg_lip.dist_le_mul (x : UniformSpace.Completion X) z₀
      rw [NNReal.coe_one, one_mul, hfx] at hlip
      linarith
    have htri : dist z₀ (g z₀) ≤
        dist z₀ (x : UniformSpace.Completion X) +
        dist (x : UniformSpace.Completion X) (g z₀) := dist_triangle _ _ _
    rw [dist_comm z₀ (x : UniformSpace.Completion X)] at htri
    linarith
  obtain ⟨K, hKU, hKc, hKnc⟩ := hc U hU_open hU_ne
  have hK_ge : (Cardinal.continuum : Cardinal.{u}) ≤ #↥K :=
    continuum_le_mk_of_isCompact_not_countable hKc hKnc
  let K' : Set X := {x ∈ K | (x : UniformSpace.Completion X) ∉ B_prev}
  have hK'_ge : (Cardinal.continuum : Cardinal.{u}) ≤ #↥K' := by
    by_contra! hK'_lt
    let K_bad : Set X := K ∩ (((↑) : X → UniformSpace.Completion X) ⁻¹' B_prev)
    have hK_bad_inj : Function.Injective
        (fun x : ↥K_bad ↦ (⟨(x.val : UniformSpace.Completion X), x.property.2⟩ : ↥B_prev)) :=
      fun _ _ h ↦ Subtype.ext (UniformSpace.Completion.coe_injective X (congrArg Subtype.val h))
    have hK_bad_lt : #↥K_bad < (Cardinal.continuum : Cardinal.{u}) :=
      (Cardinal.mk_le_of_injective hK_bad_inj).trans_lt hB_lt
    have hK_sub : K ⊆ K' ∪ K_bad := fun x hx ↦ by
      by_cases hxB : (x : UniformSpace.Completion X) ∈ B_prev
      · exact Or.inr ⟨hx, hxB⟩
      · exact Or.inl ⟨hx, hxB⟩
    have hK_lt : #↥K < (Cardinal.continuum : Cardinal.{u}) :=
      (Cardinal.mk_le_mk_of_subset hK_sub).trans_lt
        ((Cardinal.mk_union_le K' K_bad).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hK'_lt hK_bad_lt))
    exact not_le_of_gt hK_lt hK_ge
  let Im : Set (UniformSpace.Completion X) := g '' (((↑) : X → UniformSpace.Completion X) '' K')
  rcases lt_or_ge #↥Im (Cardinal.continuum : Cardinal.{u}) with hIm_lt | hIm_ge
  · let φ : ↥K' → ↥Im := fun x ↦ ⟨g (x.val : UniformSpace.Completion X),
      ⟨(x.val : UniformSpace.Completion X), Set.mem_image_of_mem _ x.property, rfl⟩⟩
    have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
      not_le_of_gt ((Cardinal.mk_le_of_injective hinj).trans_lt hIm_lt) hK'_ge
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨x₁, x₂, heq, hne⟩ := hnot_inj
    have hne_val : x₁.val ≠ x₂.val := fun h ↦ hne (Subtype.ext h)
    have hA_card : #↥({x₁.val, x₂.val} : Set X) ≤ 2 := by
      have h1 : #↥({x₁.val} : Set X) = 1 := Cardinal.mk_singleton x₁.val
      have h2 : #↥({x₂.val} : Set X) = 1 := Cardinal.mk_singleton x₂.val
      calc
        #↥({x₁.val, x₂.val} : Set X) ≤ #↥({x₁.val} : Set X) + #↥({x₂.val} : Set X) :=
          Cardinal.mk_union_le {x₁.val} {x₂.val}
        _ = 1 + 1 := by rw [h1, h2]
        _ = 2 := by norm_num
    refine ⟨⟨({x₁.val, x₂.val}, ∅), hA_card, by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact x₁.property.2
      · rw [Set.mem_singleton_iff.mp hz']; exact x₂.property.2
    · intro w hw; exact False.elim hw
    · exact disjoint_empty _
    · exact Or.inr ⟨x₁.val, Set.mem_insert _ _, x₂.val, Set.mem_insert_of_mem _ rfl, hne_val,
        congrArg Subtype.val heq⟩
  · have hA_img_lt : #↥(((↑) : X → UniformSpace.Completion X) '' A_prev) <
        (Cardinal.continuum : Cardinal.{u}) :=
      Cardinal.mk_image_le.trans_lt hA_lt
    have hnot_sub : ¬ Im ⊆ ((↑) : X → UniformSpace.Completion X) '' A_prev := fun hsub ↦
      not_le_of_gt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hA_img_lt) hIm_ge
    obtain ⟨y, hyIm, hyA⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨_, ⟨x, hxK', rfl⟩, rfl⟩ := hyIm
    refine ⟨⟨({x}, {g (x : UniformSpace.Completion X)}), by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hxK'.2
    · intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hyA
    · rw [Set.image_singleton, Set.disjoint_singleton]
      exact (hU_ne_fix x (hKU hxK'.1)).symm
    · exact Or.inl ⟨x, Set.mem_singleton x, Set.mem_singleton _⟩

/-- **Banakh--Mazurenko--Zavarzina (2026) Metric Dense-Rigidity Theorem**: every separable
$c$-crowded metric space $(X, \rho)$ contains a dense rigid subspace $A \subseteq X$. -/
theorem exists_dense_isRigid_of_isCCrowded {X : Type u} [MetricSpace X] [SeparableSpace X]
    (hc : IsCCrowded X) : ∃ A : Set X, Dense A ∧ IsNonexpansivelyRigid A := by
  classical
  rcases isEmpty_or_nonempty X with hemp | _
  · refine ⟨∅, dense_iff_inter_open.mpr fun U _ ⟨x, _⟩ ↦ (hemp.false x).elim, ?_⟩
    exact isRigid_of_subsingleton ↥(∅ : Set X)
  · obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense X
    let ℱ : Type u :=
      {g : UniformSpace.Completion X → UniformSpace.Completion X // LipschitzWith 1 g ∧ g ≠ id}
    let I : Type u := (#ℱ).ord.ToType
    have heq_card : #I = #ℱ := Cardinal.mk_ord_toType (#ℱ)
    obtain ⟨e⟩ := Cardinal.eq.mp heq_card
    have hI_lt : ∀ i : I, #(Set.Iio i) < (Cardinal.continuum : Cardinal.{u}) := fun i ↦ by
      have hord : Cardinal.ord #I = typeLT I := by
        rw [heq_card, Ordinal.type_toType]
      exact (Cardinal.mk_Iio_lt i hord).trans_le
        (heq_card.symm ▸ mk_lipschitz_completion_ne_id_le_continuum X)
    let step : ∀ i : I, (∀ j : I, j < i → DenseRigidityStep X) → DenseRigidityStep X :=
      fun i prev ↦ Classical.choose
        (dense_rigidity_stage_step hc hI_lt hD₀_cnt i prev (e i).property.1 (e i).property.2)
    let F : I → DenseRigidityStep X := WellFoundedLT.fix step
    have hF_spec : ∀ i : I,
        (∀ z ∈ (F i).val.1, (z : UniformSpace.Completion X) ∉ ⋃ j : Set.Iio i, (F j.val).val.2) ∧
        (∀ w ∈ (F i).val.2, w ∉ ((↑) : X → UniformSpace.Completion X) ''
          (D₀ ∪ ⋃ j : Set.Iio i, (F j.val).val.1)) ∧
        Disjoint (((↑) : X → UniformSpace.Completion X) '' (F i).val.1) (F i).val.2 ∧
        ((∃ x ∈ (F i).val.1, (e i).val (x : UniformSpace.Completion X) ∈ (F i).val.2) ∨
          (∃ x₁ ∈ (F i).val.1, ∃ x₂ ∈ (F i).val.1, x₁ ≠ x₂ ∧
            (e i).val (x₁ : UniformSpace.Completion X) =
                (e i).val (x₂ : UniformSpace.Completion X))) :=
      fun i ↦ by
        have hF_eq : F i = step i (fun j _ ↦ F j) := WellFoundedLT.fix_eq step i
        dsimp only [step] at hF_eq
        have hspec := Classical.choose_spec
          (dense_rigidity_stage_step hc hI_lt hD₀_cnt i (fun j _ ↦ F j) (e i).property.1
              (e i).property.2)
        rwa [hF_eq]
    let A : Set X := D₀ ∪ ⋃ i : I, (F i).val.1
    let B : Set (UniformSpace.Completion X) := ⋃ i : I, (F i).val.2
    have hAB : Disjoint (((↑) : X → UniformSpace.Completion X) '' A) B := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, haA, rfl⟩ haB
      obtain ⟨i, hiB⟩ := Set.mem_iUnion.mp haB
      rcases haA with haD₀ | haU
      · exact (hF_spec i).2.1 (a : UniformSpace.Completion X) hiB
          (Set.mem_image_of_mem _ (Or.inl haD₀))
      · obtain ⟨k, hkA⟩ := Set.mem_iUnion.mp haU
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact (hF_spec i).2.1 (a : UniformSpace.Completion X) hiB
            (Set.mem_image_of_mem _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hkA⟩)))
        · exact Set.disjoint_left.mp (hF_spec k).2.2.1
            (Set.mem_image_of_mem _ hkA) hiB
        · exact (hF_spec k).1 a hkA (Set.mem_iUnion.mpr ⟨⟨i, hik⟩, hiB⟩)
    have hAdense : Dense A := hD₀_dense.mono Set.subset_union_left
    refine ⟨A, hAdense, fun f hfbij hfne a ↦ ?_⟩
    by_contra! hfa
    let eA : ↥A → UniformSpace.Completion X := fun u ↦ (u.val : UniformSpace.Completion X)
    have heA_isom : Isometry eA := UniformSpace.Completion.coe_isometry.comp isometry_subtypeVal
    have hui : IsUniformInducing eA := heA_isom.isUniformInducing
    have hdense_eA : DenseRange eA := by
      have hrng : Set.range eA = ((↑) : X → UniformSpace.Completion X) '' A := by
        ext z; simp [eA]
      rw [DenseRange, hrng]
      exact dense_coe_image_of_dense hAdense
    let f' : ↥A → UniformSpace.Completion X := fun u ↦ ((f u).val : UniformSpace.Completion X)
    have hf'_lip : LipschitzWith 1 f' := LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa only [f', NNReal.coe_one, one_mul, UniformSpace.Completion.dist_eq, Subtype.dist_eq]
        using hfne u v
    let g : UniformSpace.Completion X → UniformSpace.Completion X :=
      (hui.isDenseInducing hdense_eA).extend f'
    have hg_cont : Continuous g :=
      (uniformContinuous_uniformly_extend hui hdense_eA hf'_lip.uniformContinuous).continuous
    have hg_eq : ∀ u : ↥A, g (u.val : UniformSpace.Completion X) =
        ((f u).val : UniformSpace.Completion X) :=
      uniformly_extend_of_ind hui hdense_eA hf'_lip.uniformContinuous
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [NNReal.coe_one, one_mul]
      let S : Set (UniformSpace.Completion X × UniformSpace.Completion X) :=
        {w | dist (g w.1) (g w.2) ≤ dist w.1 w.2}
      have hS_closed : IsClosed S :=
        isClosed_le ((hg_cont.comp continuous_fst).dist (hg_cont.comp continuous_snd))
          continuous_dist
      have hS_sub : (Set.range eA) ×ˢ (Set.range eA) ⊆ S := by
        rintro ⟨p₁, p₂⟩ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        dsimp only at hu hv
        rw [← hu, ← hv]
        change dist (g (u.val : UniformSpace.Completion X))
            (g (v.val : UniformSpace.Completion X)) ≤
          dist (u.val : UniformSpace.Completion X) (v.val : UniformSpace.Completion X)
        rw [hg_eq u, hg_eq v, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
        exact hfne u v
      have hrange_dense : Dense (Set.range eA) := dense_iff_closure_eq.mpr hdense_eA.closure_range
      have hS_dense : Dense ((Set.range eA) ×ˢ (Set.range eA)) :=
        hrange_dense.prod hrange_dense
      exact (hS_dense.closure_eq ▸ closure_minimal hS_sub hS_closed) (Set.mem_univ (p, q))
    have hg_ne : g ≠ id := fun hgid ↦ by
      have heq : ((f a).val : UniformSpace.Completion X) = (a.val : UniformSpace.Completion X) := by
        rw [← hg_eq a, hgid, id_eq]
      exact hfa (Subtype.ext (UniformSpace.Completion.coe_injective X heq))
    obtain ⟨i, hi⟩ := e.surjective ⟨g, hg_lip, hg_ne⟩
    have hei : (e i).val = g := congrArg Subtype.val hi
    rcases (hF_spec i).2.2.2 with ⟨x, hxF, hgx⟩ | ⟨x₁, hx₁, x₂, hx₂, hne_x, hgx⟩
    · have hxA : x ∈ A := Or.inr (Set.mem_iUnion.mpr ⟨i, hxF⟩)
      have hmemA : ((f ⟨x, hxA⟩).val : UniformSpace.Completion X) ∈
          ((↑) : X → UniformSpace.Completion X) '' A :=
        Set.mem_image_of_mem _ (f ⟨x, hxA⟩).property
      have hmemB : ((f ⟨x, hxA⟩).val : UniformSpace.Completion X) ∈ B := by
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [← hg_eq ⟨x, hxA⟩, ← hei]
        exact hgx
      exact Set.disjoint_left.mp hAB hmemA hmemB
    · have hx₁A : x₁ ∈ A := Or.inr (Set.mem_iUnion.mpr ⟨i, hx₁⟩)
      have hx₂A : x₂ ∈ A := Or.inr (Set.mem_iUnion.mpr ⟨i, hx₂⟩)
      have hfeq : f ⟨x₁, hx₁A⟩ = f ⟨x₂, hx₂A⟩ := by
        apply Subtype.ext
        apply UniformSpace.Completion.coe_injective X
        rw [← hg_eq ⟨x₁, hx₁A⟩, ← hg_eq ⟨x₂, hx₂A⟩, ← hei]
        exact hgx
      exact hne_x (congrArg Subtype.val (hfbij.injective hfeq))

/-- **$T_0$-Quasi-Metric Dense-Rigidity Theorem**: every $d^s$-separable, $d^s$-$c$-crowded
$T_0$-quasi-metric space $(X, d)$ contains a $d^s$-dense $q$-rigid subspace $A \subseteq X$. -/
theorem exists_dense_isQRigid_of_isCCrowded {X : Type u} (d : X → X → ℝ) [IsT0QuasiMetric d]
    [SeparableSpace (Symmetrized d)] (hc : IsCCrowded (Symmetrized d)) :
    ∃ A : Set X, Dense (toSymm d '' A) ∧ IsQRigid (restrictQuasiMetric d A) := by
  obtain ⟨B, hBdense, hBrigid⟩ := exists_dense_isRigid_of_isCCrowded hc
  refine ⟨ofSymm d '' B, ?_, ?_⟩
  · have himg : toSymm d '' (ofSymm d '' B) = B := by
      ext p; simp only [Set.mem_image, exists_exists_and_eq_and, toSymm_ofSymm, exists_eq_right]
    rwa [himg]
  · refine IsQRigid.of_isRigid_symmetrized ?_
    have himg : toSymm d '' (ofSymm d '' B) = B := by
      ext p; simp only [Set.mem_image, exists_exists_and_eq_and, toSymm_ofSymm, exists_eq_right]
    have hrigid_img : IsNonexpansivelyRigid ↥(toSymm d '' (ofSymm d '' B)) := by
      rw [himg]
      exact hBrigid
    exact (PaperLib.IsometryEquiv.isRigid_iff
      (restrictSymmIsometryEquiv (d := d) (ofSymm d '' B))).mpr hrigid_img

end CCrowdedAndDenseRigidity

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- Every closed real interval `Set.Icc a b` is plastic. -/
theorem isPlastic_Icc {a b : ℝ} : IsPlastic (Set.Icc a b) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact IsPlastic.of_compactSpace (Set.Icc a b)

/-- The real line $\mathbb{R}$ is not plastic. -/
theorem not_isPlastic_real : ¬ IsPlastic ℝ := by
  intro h
  let F : ℝ → ℝ := fun x ↦ x / 2
  have hbij : Function.Bijective F :=
    ⟨fun x y hxy ↦ by dsimp [F] at hxy; linarith, fun y ↦ ⟨2 * y, by dsimp [F]; ring⟩⟩
  have hne : ∀ x y : ℝ, dist (F x) (F y) ≤ dist x y := fun x y ↦ by
    dsimp [F]
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (x - y) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  have heq := h F hbij hne 0 1
  norm_num [F, Real.dist_eq] at heq

/-- The real line $\mathbb{R}$ is not rigid. -/
theorem not_isRigid_real : ¬ IsNonexpansivelyRigid ℝ := fun h ↦ not_isPlastic_real h.isPlastic

/-- The real line $\mathbb{R}$ is $c$-crowded. -/
theorem isCCrowded_real : IsCCrowded ℝ := by
  intro U hUo ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hr_lt : r < ε := half_lt_self hε
  refine ⟨Set.Icc (x - r) (x + r), fun y hy ↦ hball ?_, isCompact_Icc, fun hcnt ↦ ?_⟩
  · rw [Set.mem_Icc] at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hlt : (Cardinal.aleph0 : Cardinal.{0}) < #↥(Set.Icc (x - r) (x + r)) := by
      rw [Cardinal.mk_Icc_real (by linarith : x - r < x + r)]
      exact Cardinal.aleph0_lt_continuum
    exact not_le_of_gt hlt (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)

/-- Under standard Lean axioms there exists a dense rigid subset $A \subseteq \mathbb{R}$. -/
theorem exists_dense_isRigid_real : ∃ A : Set ℝ, Dense A ∧ IsNonexpansivelyRigid A :=
  exists_dense_isRigid_of_isCCrowded isCCrowded_real

/-- The upper $T_0$-quasi-metric integers $(\mathbb{Z}, u_{\mathbb{Z}})$ are $q$-plastic. -/
theorem isQPlastic_upperQuasiMetricInt : IsQPlastic upperQuasiMetricInt := by
  intro F hF hne m n
  have hmono : Monotone F := by
    intro a b hab
    have h0 : upperQuasiMetricInt b a = 0 := by
      rw [upperQuasiMetricInt_apply]
      exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast hab))
    have hle : upperQuasiMetricInt (F b) (F a) ≤ 0 := h0 ▸ hne b a
    rw [upperQuasiMetricInt_apply] at hle
    exact_mod_cast sub_nonpos.mp ((le_max_left _ _).trans hle)
  have hstrict : StrictMono F := hmono.strictMono_of_injective hF.injective
  have hsucc : ∀ k : ℤ, F (k + 1) = F k + 1 := by
    intro k
    have hle : F k + 1 ≤ F (k + 1) := hstrict (by omega)
    by_contra hne_succ
    have hlt : F k + 1 < F (k + 1) := lt_of_le_of_ne hle (Ne.symm hne_succ)
    obtain ⟨j, hj⟩ := hF.surjective (F k + 1)
    rcases le_or_gt j k with hjk | hkj
    · have : F j ≤ F k := hmono hjk
      omega
    · have : F (k + 1) ≤ F j := hmono (by omega)
      omega
  have hnat : ∀ n : ℕ, F n = n + F 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hsucc n, ih]
      ring
  have hneg : ∀ n : ℕ, F (-n) = -n + F 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hsucc (-(n : ℤ) - 1)
      rw [show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by ring] at hstep
      rw [Nat.cast_succ, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]
      linarith
  have htrans : ∀ k : ℤ, F k = k + F 0 := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨u, rfl | rfl⟩
    · exact hnat u
    · exact hneg u
  rw [upperQuasiMetricInt_apply, upperQuasiMetricInt_apply, htrans m, htrans n]
  push_cast
  ring_nf

/-- The upper $T_0$-quasi-metric integers $(\mathbb{Z}, u_{\mathbb{Z}})$ are not $q$-rigid. -/
theorem not_isQRigid_upperQuasiMetricInt : ¬ IsQRigid upperQuasiMetricInt := by
  intro h
  let F : ℤ → ℤ := fun n ↦ n + 1
  have hbij : Function.Bijective F :=
    ⟨fun a b hab ↦ by dsimp [F] at hab; omega, fun b ↦ ⟨b - 1, by dsimp [F]; ring⟩⟩
  have hne : IsQuasiNonexpansive upperQuasiMetricInt upperQuasiMetricInt F := fun m n ↦ by
    simp only [F, upperQuasiMetricInt_apply]
    push_cast
    ring_nf
    exact le_rfl
  have h0 := h F hbij hne 0
  norm_num [F] at h0

/-- No nontrivial asymmetric normed real vector space $(E, d_p)$ is $q$-plastic. -/
theorem AsymmetricNorm.not_isQPlastic {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E]
    (p : AsymmetricNorm E) : ¬ IsQPlastic p.quasiMetric := by
  intro h
  let F : E → E := fun v ↦ (1 / 2 : ℝ) • v
  have hbij : Function.Bijective F := by
    refine ⟨fun u v huv ↦ ?_, fun v ↦ ⟨(2 : ℝ) • v, ?_⟩⟩
    · simpa only [F, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using
        congrArg ((2 : ℝ) • ·) huv
    · simp only [F, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hne : IsQuasiNonexpansive p.quasiMetric p.quasiMetric F := fun u v ↦ by
    simp only [F, AsymmetricNorm.quasiMetric_apply, ← smul_sub,
      p.map_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [p.nonneg (v - u)]
  have hemb := h F hbij hne
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀' : p.quasiMetric 0 v₀ = 0 ∧ p.quasiMetric v₀ 0 = 0 → False := fun ⟨h₁, h₂⟩ ↦
    hv₀ ((IsT0QuasiMetric.eq_of_eq_zero h₁ h₂).symm)
  rcases lt_or_ge 0 (p.quasiMetric 0 v₀) with hpos | hle
  · have heq := hemb 0 v₀
    simp only [F, smul_zero, AsymmetricNorm.quasiMetric_apply, sub_zero,
      p.map_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at heq
    simp only [AsymmetricNorm.quasiMetric_apply, sub_zero] at hpos
    linarith
  · have hpos : 0 < p.quasiMetric v₀ 0 := by
      have h0 : p.quasiMetric 0 v₀ = 0 := le_antisymm hle (p.nonneg _)
      exact lt_of_le_of_ne (p.nonneg _) fun h1 ↦ hv₀' ⟨h0, h1.symm⟩
    have heq := hemb v₀ 0
    simp only [F, smul_zero, AsymmetricNorm.quasiMetric_apply, zero_sub, ← smul_neg,
      p.map_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at heq
    simp only [AsymmetricNorm.quasiMetric_apply, zero_sub] at hpos
    linarith

/-- The canonical upper $T_0$-quasi-metric on $\mathbb{R}$ is not $q$-plastic. -/
theorem not_isQPlastic_upperQuasiMetric : ¬ IsQPlastic upperQuasiMetric := by
  rw [upperQuasiMetric_eq_upperAsymmetricNorm_quasiMetric]
  exact upperAsymmetricNorm.not_isQPlastic

/-- For $n > 0$, `Metric.upperQuasiMetricPi n` is not $q$-plastic. -/
theorem not_isQPlastic_upperQuasiMetricPi {n : ℕ} (hn : 0 < n) :
    ¬ IsQPlastic (upperQuasiMetricPi n) := by
  intro h
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ (1 / 2 : ℝ) • x
  have hbij : Function.Bijective F := by
    refine ⟨fun u v huv ↦ ?_, fun v ↦ ⟨(2 : ℝ) • v, ?_⟩⟩
    · simpa only [F, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using
        congrArg ((2 : ℝ) • ·) huv
    · simp only [F, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hne : IsQuasiNonexpansive (upperQuasiMetricPi n) (upperQuasiMetricPi n) F := by
    intro u v
    rw [upperQuasiMetricPi_apply, Finset.fold_max_le]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [upperQuasiMetricPi_apply]
      exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    · have hc : max (v i - u i) 0 ≤ upperQuasiMetricPi n u v := by
        rw [upperQuasiMetricPi_apply]
        exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      have hcoord : max (F v i - F u i) 0 ≤ max (v i - u i) 0 := by
        simp only [F, Pi.smul_apply, smul_eq_mul]
        rcases le_total (u i) (v i) with huv | hvu
        · rw [max_eq_left (by linarith), max_eq_left (sub_nonneg.mpr huv)]
          linarith
        · rw [max_eq_right (by linarith), max_eq_right (sub_nonpos.mpr hvu)]
      exact hcoord.trans hc
  have heq := h F hbij hne (fun _ ↦ 0) (fun _ ↦ 1)
  have h1 : 1 ≤ upperQuasiMetricPi n (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hc : max ((1 : ℝ) - 0) 0 ≤ upperQuasiMetricPi n (fun _ ↦ 0) (fun _ ↦ 1) := by
      rw [upperQuasiMetricPi_apply]
      exact (Finset.le_fold_max _).mpr (Or.inr ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _, le_rfl⟩)
    linarith [le_max_left ((1 : ℝ) - 0) 0]
  have h2 : upperQuasiMetricPi n (F (fun _ ↦ 0)) (F (fun _ ↦ 1)) ≤ 1 / 2 := by
    rw [upperQuasiMetricPi_apply, Finset.fold_max_le]
    exact ⟨by norm_num, fun _ _ ↦ by simp [F]⟩
  linarith

end ConcreteWitnesses

end PaperLib.Metric
