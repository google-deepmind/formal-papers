module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SimilarityMatrix
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Positive Definite Metric Spaces, Monotonicity of Magnitude, and $L_1$ Positivity

This module develops Leinster--Meckes positive definiteness of pseudo-metric spaces at a real scale
$t \in \mathbb{R}$ (`Metric.IsPosDefAt`) and at unit scale (`Metric.IsPosDef`), inclusion
monotonicity of metric magnitude on positive definite spaces, and pure-proofs in Lean with standard
axioms that
$L_1(\mu)$, $\ell_1^N$, and $\mathbb{R}$ are positive definite.

## Main declarations

* `Metric.IsPosDefAt`, `Metric.IsPosDef`: positive definiteness of all finite similarity matrices
  $Z_{\mathrm{e}^{-t}}$ (respectively $Z_{\mathrm{e}^{-1}}$), with injective-tuple
  characterizations, separation (`IsPosDefAt.eq_of_dist_eq_zero`), permanence under `Subtype`,
  injective `Isometry`, and `IsometricEquiv`, equivalence with
  `MagnitudeHomology.IsPositiveMetricSpace` on finite spaces, and scale invariance on real normed
  spaces (`Metric.isPosDef_iff_forall_pos_isPosDefAt`).
* `Metric.one_le_metricMagnitude_of_posDef`, `Metric.one_le_metricMagnitude_finset_of_isPosDefAt`,
  `Metric.metricMagnitude_mono_of_isPosDefAt`: inclusion-monotonicity of finite metric magnitude
  for positive definite spaces via Cauchy--Schwarz in the similarity-matrix inner product.
* `Metric.posDef_hypercube_similarityMatrix`: positive definiteness of product kernels
  $\prod_{s \in S} (c_s + (1 - c_s) \delta_{x_s, y_s})$ on finite hypercubes $S \to \mathrm{Bool}$.
* `Metric.isPosDefAt_lp_one`, `Metric.isPosDef_lp_one`: pure-proof under standard Lean axioms that
  `MeasureTheory.Lp ℝ 1 μ` is positive definite for every s-finite measure `μ`, via Fubini's
  theorem on the threshold-epigraph partition and pullback from a finite hypercube.
* `Metric.isPosDefAt_lp_one_Icc`, `Metric.isPosDef_lp_one_Icc`, `Metric.piLpOneToLpOneIcc`,
  `Metric.isPosDefAt_piLp_one`, `Metric.isPosDef_piLp_one`, `Metric.isPosDefAt_real`,
  `Metric.isPosDef_real`: specialization to $L_1([0, 1])$, explicit isometric linear embedding
  $\ell_1^N \hookrightarrow L_1([0, 1])$, and positive definiteness of $\ell_1^N$ and $\mathbb{R}$.
* `Metric.isPosDefAt_twoPointInt`, `Metric.isPosDef_twoPointInt`,
  `Metric.not_isPosDefAt_twoPointInt_of_nonpos`, `Metric.not_isPosDefAt_firstCoordIntPair`,
  `Metric.not_isPosDef_firstCoordIntPair`: positive, sharpness, and negative witnesses.

## Source correspondence

* Standalone metric-magnitude module extending
  `PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SimilarityMatrix`.

## References

* Michael T. M. Emmerich, Mahboubeh Nezhadmoghaddam, Jesús Guillermo Falcón Cardona, *Exact
  Uniform L1 Spacing for Solow-Polasky Diversity on Lines and Ordered Pareto Fronts*,
  arXiv:2605.21922 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib

namespace Metric

open scoped ENNReal

/-! ### Positive definite pseudo-metric spaces and structural permanence -/

/-- A pseudo-metric space $M$ is *positive definite at scale* $t \in \mathbb{R}$ if for every
finite subset $F \subseteq M$, Leinster's similarity matrix $Z_{\mathrm{e}^{-t}}$ on $F$ is
positive definite (`Matrix.PosDef`). -/
@[expose] def IsPosDefAt (M : Type*) [PseudoMetricSpace M] (t : ℝ) : Prop :=
  MagnitudeHomology.IsPosDefAt M t

/-- A pseudo-metric space $M$ is *positive definite* if it is positive definite at unit scale
$t = 1$. -/
@[expose] def IsPosDef (M : Type*) [PseudoMetricSpace M] : Prop :=
  IsPosDefAt M 1

/-- Definitional characterization of `Metric.IsPosDefAt`. -/
@[grind =]
lemma isPosDefAt_iff {M : Type*} [PseudoMetricSpace M] {t : ℝ} :
    IsPosDefAt M t ↔
      ∀ F : Finset M, (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).PosDef :=
  Iff.rfl

/-- Definitional characterization of `Metric.IsPosDef`. -/
@[simp, grind =]
lemma isPosDef_iff {M : Type*} [PseudoMetricSpace M] :
    IsPosDef M ↔ IsPosDefAt M 1 :=
  Iff.rfl

/-- Extract positive definiteness of the similarity matrix on a finite subset $F \subseteq M$ from
`IsPosDefAt M t`. -/
theorem IsPosDefAt.posDef_finset {M : Type*} [PseudoMetricSpace M] {t : ℝ}
    (hM : IsPosDefAt M t) (F : Finset M) :
    (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).PosDef :=
  hM F

/-- Extract positive definiteness of the unit-scale similarity matrix on a finite subset
$F \subseteq M$ from `IsPosDef M`. -/
theorem IsPosDef.posDef_finset {M : Type*} [PseudoMetricSpace M]
    (hM : IsPosDef M) (F : Finset M) :
    (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-1))).PosDef :=
  hM F

/-- If $M$ is positive definite at scale $t$, then for every finite type $\iota$ and injective map
$f : \iota \to M$, the similarity matrix $((\mathrm{e}^{-t})^{d(f(i), f(j))})_{i,j}$ is
positive definite. -/
theorem IsPosDefAt.posDef_of_injective {M ι : Type*} [PseudoMetricSpace M] [Finite ι] {t : ℝ}
    (hM : IsPosDefAt M t) {f : ι → M} (hf : Function.Injective f) :
    (Matrix.of fun i j : ι ↦ (Real.exp (-t)) ^ dist (f i) (f j)).PosDef := by
  classical
  have := Fintype.ofFinite ι
  let F : Finset M := Finset.univ.image f
  let g : ι → ↥F := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Injective g := fun i j h ↦ hf (congrArg Subtype.val h)
  have hsub : (Matrix.of fun i j : ι ↦ (Real.exp (-t)) ^ dist (f i) (f j)) =
      (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).submatrix g g := by
    ext i j; rfl
  rw [hsub]
  exact (hM F).submatrix hg

/-- A pseudo-metric space $M$ is positive definite at scale $t$ if and only if every injective
finite tuple $f : \mathrm{Fin}\, n \to M$ has a positive definite similarity matrix. -/
theorem isPosDefAt_iff_forall_injective {M : Type*} [PseudoMetricSpace M] {t : ℝ} :
    IsPosDefAt M t ↔
      ∀ (n : ℕ) (f : Fin n → M), Function.Injective f →
        (Matrix.of fun i j : Fin n ↦ (Real.exp (-t)) ^ dist (f i) (f j)).PosDef := by
  refine ⟨fun hM n f hf ↦ hM.posDef_of_injective hf, fun h F ↦ ?_⟩
  let e : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let f : Fin F.card → M := fun k ↦ (e.symm k).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hmat : MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t)) =
      (Matrix.of fun i j : Fin F.card ↦ (Real.exp (-t)) ^ dist (f i) (f j)).submatrix e e := by
    ext x y
    simp [f, Subtype.dist_eq]
  rw [hmat]
  exact (h F.card f hf).submatrix e.injective

/-- A pseudo-metric space $M$ is positive definite if and only if every injective finite tuple
$f : \mathrm{Fin}\, n \to M$ has a positive definite unit-scale similarity matrix. -/
theorem isPosDef_iff_forall_injective {M : Type*} [PseudoMetricSpace M] :
    IsPosDef M ↔
      ∀ (n : ℕ) (f : Fin n → M), Function.Injective f →
        (Matrix.of fun i j : Fin n ↦ (Real.exp (-1)) ^ dist (f i) (f j)).PosDef :=
  isPosDefAt_iff_forall_injective

/-- Positive definiteness at scale $t$ implies metric separation: distinct points cannot have
distance $0$. -/
theorem IsPosDefAt.eq_of_dist_eq_zero {M : Type*} [PseudoMetricSpace M] {t : ℝ}
    (hM : IsPosDefAt M t) {x y : M} (hd : dist x y = 0) : x = y := by
  classical
  by_contra hxy
  let F : Finset M := {x, y}
  let x' : ↥F := ⟨x, Finset.mem_insert_self x {y}⟩
  let y' : ↥F := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
  let v : ↥F → ℝ := fun z ↦ if z = x' then 1 else if z = y' then -1 else 0
  have hv : v ≠ 0 := by
    intro hv0
    have hx0 := congrFun hv0 x'
    simp [v] at hx0
  have hpd := (hM F).dotProduct_mulVec_pos hv
  have hF_eq : (Finset.univ : Finset (↥F)) = {x', y'} := by
    ext ⟨z, hz⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp hz).imp (fun h ↦ Subtype.ext h)
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  have hsum : ∀ f : ↥F → ℝ, (∑ z : ↥F, f z) = f x' + f y' := fun f ↦ by
    rw [hF_eq, Finset.sum_pair hx'y']
  have hdx' : dist x' y' = 0 := hd
  have hdy' : dist y' x' = 0 := by rw [dist_comm]; exact hd
  have hquad : star v ⬝ᵥ (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).mulVec v =
      0 := by
    change ∑ a : ↥F, v a * (∑ b : ↥F, (Real.exp (-t)) ^ dist a b * v b) = 0
    simp only [hsum, v, ↓reduceIte, hx'y'.symm, dist_self, Real.rpow_zero, hdx', hdy']
    ring
  rw [hquad] at hpd
  exact lt_irrefl 0 hpd

/-- Positive definiteness implies metric separation: distinct points cannot have distance $0$. -/
theorem IsPosDef.eq_of_dist_eq_zero {M : Type*} [PseudoMetricSpace M]
    (hM : IsPosDef M) {x y : M} (hd : dist x y = 0) : x = y :=
  IsPosDefAt.eq_of_dist_eq_zero hM hd

/-- Positive definiteness at scale $t$ is inherited by every subset `S : Set M`. -/
theorem IsPosDefAt.subtype {M : Type*} [PseudoMetricSpace M] {t : ℝ}
    (hM : IsPosDefAt M t) (S : Set M) : IsPosDefAt S t := by
  intro F
  let G : Finset M := F.map ⟨Subtype.val, Subtype.val_injective⟩
  let e : ↥F → ↥G := fun x ↦ ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥G ↦ z.val) h))
  have hsub : MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t)) =
      (MagnitudeHomology.similarityMatrix (↥G) (Real.exp (-t))).submatrix e e := by
    ext a b; rfl
  rw [hsub]
  exact (hM G).submatrix he

/-- Positive definiteness is inherited by every subset `S : Set M`. -/
theorem IsPosDef.subtype {M : Type*} [PseudoMetricSpace M]
    (hM : IsPosDef M) (S : Set M) : IsPosDef S :=
  IsPosDefAt.subtype hM S

/-- An injective isometry into a pseudo-metric space that is positive definite at scale $t$ pulls
back positive definiteness at scale $t$. -/
theorem isPosDefAt_of_isometry_of_injective {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] {f : M → N} (hf : Isometry f)
    (hinj : Function.Injective f) {t : ℝ} (hN : IsPosDefAt N t) : IsPosDefAt M t := by
  rw [isPosDefAt_iff_forall_injective]
  intro n g hg
  have hcomp : Function.Injective (f ∘ g) := hinj.comp hg
  have hmat : (Matrix.of fun i j : Fin n ↦ (Real.exp (-t)) ^ dist (g i) (g j)) =
      Matrix.of fun i j : Fin n ↦ (Real.exp (-t)) ^ dist ((f ∘ g) i) ((f ∘ g) j) := by
    ext i j
    simp [hf.dist_eq]
  rw [hmat]
  exact hN.posDef_of_injective hcomp

/-- An isometry from a metric space into a pseudo-metric space that is positive definite at scale
$t$ pulls back positive definiteness at scale $t$. -/
theorem _root_.Isometry.isPosDefAt {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) {t : ℝ} (hN : IsPosDefAt N t) : IsPosDefAt M t :=
  isPosDefAt_of_isometry_of_injective hf hf.injective hN

/-- An isometry from a metric space into a pseudo-metric space that is positive definite pulls back
positive definiteness. -/
theorem _root_.Isometry.isPosDef {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) (hN : IsPosDef N) : IsPosDef M :=
  hf.isPosDefAt hN

/-- Positive definiteness at scale $t$ is invariant under `IsometryEquiv`. -/
theorem _root_.IsometryEquiv.isPosDefAt_iff {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] (e : M ≃ᵢ N) {t : ℝ} :
    IsPosDefAt M t ↔ IsPosDefAt N t :=
  ⟨fun hM ↦ isPosDefAt_of_isometry_of_injective e.symm.isometry e.symm.injective hM,
   fun hN ↦ isPosDefAt_of_isometry_of_injective e.isometry e.injective hN⟩

/-- Positive definiteness is invariant under `IsometryEquiv`. -/
theorem _root_.IsometryEquiv.isPosDef_iff {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] (e : M ≃ᵢ N) :
    IsPosDef M ↔ IsPosDef N :=
  e.isPosDefAt_iff

/-- If Leinster's similarity matrix $Z_{\mathrm{e}^{-t}}$ is positive definite on all of $X$,
then $X$ satisfies `IsPosDefAt X t`. -/
theorem isPosDefAt_of_posDef {X : Type*} [PseudoMetricSpace X] {t : ℝ}
    (h : (MagnitudeHomology.similarityMatrix X (Real.exp (-t))).PosDef) :
    IsPosDefAt X t :=
  MagnitudeHomology.isPosDefAt_of_posDef h

/-- For a finite pseudo-metric space $X$, Leinster--Meckes positivity
(`MagnitudeHomology.IsPositiveMetricSpace X`) is equivalent to `IsPosDefAt X t` for all $t > 0$. -/
theorem isPositiveMetricSpace_iff_forall_pos_isPosDefAt {X : Type*}
    [PseudoMetricSpace X] [Finite X] :
    MagnitudeHomology.IsPositiveMetricSpace X ↔ ∀ t : ℝ, 0 < t → IsPosDefAt X t := by
  have _ : Fintype X := Fintype.ofFinite X
  exact MagnitudeHomology.isPositiveMetricSpace_iff_forall_pos_isPosDefAt

/-- In any real seminormed space $V$, `IsPosDefAt V (c * t) ↔ IsPosDefAt V t` for all $c > 0$. -/
theorem isPosDefAt_smul_iff {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {t c : ℝ} (hc : 0 < c) : IsPosDefAt V (c * t) ↔ IsPosDefAt V t := by
  suffices h : ∀ {a : ℝ}, 0 < a → ∀ {s : ℝ}, IsPosDefAt V s → IsPosDefAt V (a * s) by
    refine ⟨fun hct ↦ ?_, fun ht ↦ h hc ht⟩
    have := h (inv_pos.mpr hc) hct
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  intro a ha s hs
  rw [isPosDefAt_iff_forall_injective]
  intro n f hf
  have hinj : Function.Injective (fun i ↦ a • f i) :=
    fun i j h ↦ hf (smul_right_injective V ha.ne' h)
  have hpd := hs.posDef_of_injective hinj
  have hmat : (Matrix.of fun i j : Fin n ↦ (Real.exp (-(a * s))) ^ dist (f i) (f j)) =
      Matrix.of fun i j : Fin n ↦ (Real.exp (-s)) ^ dist (a • f i) (a • f j) := by
    ext i j
    simp only [Matrix.of_apply, ← Real.exp_mul, dist_smul₀, Real.norm_of_nonneg ha.le]
    congr 1
    ring
  rwa [hmat]

/-- A real normed space $V$ is positive definite at unit scale if and only if it is positive
definite at every positive scale $t > 0$. -/
theorem isPosDef_iff_forall_pos_isPosDefAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsPosDef V ↔ ∀ t : ℝ, 0 < t → IsPosDefAt V t := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ h 1 one_pos⟩
  have hmul : t * 1 = t := mul_one t
  rw [← hmul]
  exact (isPosDefAt_smul_iff ht).mpr h

/-! ### Inclusion-monotonicity of metric magnitude for positive definite spaces -/

/-- On any nonempty finite pseudo-metric space $X$ whose similarity matrix $Z_q$ is positive
definite, the metric magnitude satisfies $\mathrm{Mag}(X; q) \ge 1$. -/
theorem one_le_metricMagnitude_of_posDef {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] {q : ℝ}
    (hpd : (MagnitudeHomology.similarityMatrix X q).PosDef) :
    1 ≤ MagnitudeHomology.metricMagnitude X q :=
  MagnitudeHomology.one_le_metricMagnitude_of_posDef hpd

/-- For any space $M$ that is positive definite at scale $t$ and any nonempty finite subset
$F \subseteq M$, $\mathrm{Mag}(F; \mathrm{e}^{-t}) \ge 1$. -/
theorem one_le_metricMagnitude_finset_of_isPosDefAt {M : Type*} [PseudoMetricSpace M]
    [DecidableEq M] {t : ℝ} (hM : IsPosDefAt M t) {F : Finset M} (hF : F.Nonempty) :
    1 ≤ MagnitudeHomology.metricMagnitude (↥F) (Real.exp (-t)) :=
  have : Nonempty (↥F) := hF.coe_sort
  one_le_metricMagnitude_of_posDef (hM F)

/-- Inclusion-monotonicity of metric magnitude for positive definite spaces: if $M$ is positive
definite at scale $t$ and $F_1 \subseteq F_2$ are finite subsets of $M$, then
$\mathrm{Mag}(F_1; \mathrm{e}^{-t}) \le \mathrm{Mag}(F_2; \mathrm{e}^{-t})$. -/
theorem metricMagnitude_mono_of_isPosDefAt {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {t : ℝ} (hM : IsPosDefAt M t) {F₁ F₂ : Finset M} (hsub : F₁ ⊆ F₂) :
    MagnitudeHomology.metricMagnitude (↥F₁) (Real.exp (-t)) ≤
      MagnitudeHomology.metricMagnitude (↥F₂) (Real.exp (-t)) :=
  MagnitudeHomology.metricMagnitude_mono_of_isPosDefAt hM hsub

/-- Inclusion-monotonicity of unit-scale metric magnitude for positive definite spaces. -/
theorem metricMagnitude_mono_of_isPosDef {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    (hM : IsPosDef M) {F₁ F₂ : Finset M} (hsub : F₁ ⊆ F₂) :
    MagnitudeHomology.metricMagnitude (↥F₁) (Real.exp (-1)) ≤
      MagnitudeHomology.metricMagnitude (↥F₂) (Real.exp (-1)) :=
  metricMagnitude_mono_of_isPosDefAt hM hsub

/-! ### Hypercube matrix positivity and positive definiteness of `Lp ℝ 1 μ` -/

/-- For any finite type $\alpha$ and weights $c : \alpha \to (0, 1)$, the hypercube product matrix
$M(x, y) = \prod_{s \in \alpha} (\text{if } x_s = y_s \text{ then } 1 \text{ else } c_s)$ on
$\alpha \to \mathrm{Bool}$ is positive definite. -/
theorem posDef_hypercube_similarityMatrix {α : Type*} [Fintype α] {c : α → ℝ}
    (hc0 : ∀ s, 0 < c s) (hc1 : ∀ s, c s < 1) :
    (Matrix.of fun x y : α → Bool ↦
      ∏ s : α, (if x s = y s then (1 : ℝ) else c s)).PosDef := by
  classical
  let a : α → ℝ := fun s ↦ 1 - c s
  have ha : ∀ s, 0 < a s := fun s ↦ sub_pos.mpr (hc1 s)
  let K : Finset α → Matrix (α → Bool) (α → Bool) ℝ := fun T ↦
    Matrix.of fun x y ↦ if ∀ s ∈ T, x s = y s then 1 else 0
  let coeff : Finset α → ℝ := fun T ↦
    (∏ s ∈ T, a s) * (∏ s ∈ Finset.univ \ T, c s)
  have hcoeff_pos : ∀ T : Finset α, 0 < coeff T := fun T ↦
    mul_pos (Finset.prod_pos fun s _ ↦ ha s) (Finset.prod_pos fun s _ ↦ hc0 s)
  have hK_psd : ∀ T : Finset α, (K T).PosSemidef := fun T ↦ by
    let π : (α → Bool) → (↥T → Bool) := fun x s ↦ x s.val
    have hsub : K T = (1 : Matrix (↥T → Bool) (↥T → Bool) ℝ).submatrix π π := by
      ext x y
      simp only [K, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      congr 1
      exact propext ⟨fun h ↦ funext fun s ↦ h s.val s.property, fun h s hs ↦ congrFun h ⟨s, hs⟩⟩
    rw [hsub]
    exact Matrix.PosSemidef.one.submatrix π
  have hK_univ : K Finset.univ = (1 : Matrix (α → Bool) (α → Bool) ℝ) := by
    ext x y
    simp only [K, Matrix.of_apply, Matrix.one_apply]
    congr 1
    exact propext ⟨fun h ↦ funext fun s ↦ h s (Finset.mem_univ s), fun h s _ ↦ congrFun h s⟩
  have hdecomp : (Matrix.of fun x y : α → Bool ↦
      ∏ s : α, (if x s = y s then (1 : ℝ) else c s)) =
      ∑ T : Finset α, coeff T • K T := by
    ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ s : α,
        (if x s = y s then (1 : ℝ) else c s) =
          (a s * (if x s = y s then 1 else 0)) + c s := fun s ↦ by
      by_cases hxy : x s = y s <;> simp [a, hxy]
    simp_rw [hterm, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [Finset.prod_mul_distrib]
    have hprod_ind : (∏ s ∈ T, if x s = y s then (1 : ℝ) else 0) =
        if ∀ s ∈ T, x s = y s then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun s hs ↦ by simp [h s hs]
      · push Not at h
        obtain ⟨s, hsT, hsne⟩ := h
        exact Finset.prod_eq_zero hsT (by simp [hsne])
    rw [hprod_ind]
    dsimp [coeff, K]
    ring
  rw [hdecomp]
  have hsplit : (∑ T : Finset α, coeff T • K T) =
      coeff Finset.univ • K Finset.univ +
        ∑ T ∈ Finset.univ.erase Finset.univ, coeff T • K T :=
    (Finset.add_sum_erase Finset.univ (fun T ↦ coeff T • K T) (Finset.mem_univ Finset.univ)).symm
  rw [hsplit]
  have hpd_univ : (coeff Finset.univ • K Finset.univ).PosDef := by
    rw [hK_univ]
    exact Matrix.PosDef.one.smul (hcoeff_pos Finset.univ)
  have hpsd_rest : (∑ T ∈ Finset.univ.erase Finset.univ, coeff T • K T).PosSemidef :=
    Matrix.posSemidef_sum _ fun T _ ↦ (hK_psd T).smul (hcoeff_pos T).le
  exact hpd_univ.add_posSemidef hpsd_rest

private lemma volume_real_symmDiff_Iic (a b : ℝ) :
    MeasureTheory.volume {y : ℝ | (y ≤ a) ≠ (y ≤ b)} = ENNReal.ofReal |a - b| := by
  have hset : {y : ℝ | (y ≤ a) ≠ (y ≤ b)} = Set.Ioc (min a b) (max a b) := by
    ext y
    rcases le_total a b with hab | hba
    · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, min_eq_left hab, max_eq_right hab, ne_eq,
        eq_iff_iff]
      constructor
      · intro h
        have hya : ¬ (y ≤ a) := fun hya ↦ h ⟨fun _ ↦ hya.trans hab, fun _ ↦ hya⟩
        refine ⟨lt_of_not_ge hya, ?_⟩
        by_contra hyb
        exact h ⟨fun h1 ↦ absurd h1 hya, fun h2 ↦ absurd h2 hyb⟩
      · rintro ⟨hya, hyb⟩ h
        exact absurd (h.mpr hyb) (not_le_of_gt hya)
    · simp only [Set.mem_ofPred_eq, Set.mem_Ioc, min_eq_right hba, max_eq_left hba, ne_eq,
        eq_iff_iff]
      constructor
      · intro h
        have hyb : ¬ (y ≤ b) := fun hyb ↦ h ⟨fun _ ↦ hyb, fun _ ↦ hyb.trans hba⟩
        refine ⟨lt_of_not_ge hyb, ?_⟩
        by_contra hya
        exact h ⟨fun h1 ↦ absurd h1 hya, fun h2 ↦ absurd h2 hyb⟩
      · rintro ⟨hyb, hya⟩ h
        exact absurd (h.mp hya) (not_le_of_gt hyb)
  rw [hset, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]

/-- For every measurable space $\Omega$ and measure $\mu$, the space
`MeasureTheory.Lp ℝ 1 μ` is positive definite at every positive scale $t > 0$. -/
theorem isPosDefAt_lp_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {t : ℝ} (ht : 0 < t) :
    IsPosDefAt (MeasureTheory.Lp ℝ 1 μ) t := by
  classical
  intro F
  let ι : Type _ := ↥F
  let u : ι → MeasureTheory.Lp ℝ 1 μ := Subtype.val
  let f : ι → Ω → ℝ := fun i ↦ ⇑(u i)
  have hf_meas : ∀ i : ι, Measurable (f i) := fun i ↦
    (MeasureTheory.Lp.stronglyMeasurable (u i)).measurable
  let μp : MeasureTheory.Measure (Ω × ℝ) := μ.prod MeasureTheory.volume
  let D : ι → ι → Set (Ω × ℝ) := fun i j ↦ {p : Ω × ℝ | (p.2 ≤ f i p.1) ≠ (p.2 ≤ f j p.1)}
  have hD_meas : ∀ i j : ι, MeasurableSet (D i j) := fun i j ↦ by
    have hle : ∀ k : ι, MeasurableSet {p : Ω × ℝ | p.2 ≤ f k p.1} := fun k ↦
      measurableSet_le measurable_snd ((hf_meas k).comp measurable_fst)
    have heq : D i j = ({p : Ω × ℝ | p.2 ≤ f i p.1} \ {p : Ω × ℝ | p.2 ≤ f j p.1}) ∪
        ({p : Ω × ℝ | p.2 ≤ f j p.1} \ {p : Ω × ℝ | p.2 ≤ f i p.1}) := by
      ext p
      simp only [D, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, ne_eq]
      tauto
    rw [heq]
    exact ((hle i).diff (hle j)).union ((hle j).diff (hle i))
  have hD_meas_eq : ∀ i j : ι, μp (D i j) = ENNReal.ofReal (dist (u i) (u j)) := fun i j ↦ by
    rw [MeasureTheory.Measure.prod_apply (hD_meas i j)]
    have hinner : ∀ x : Ω, MeasureTheory.volume (Prod.mk x ⁻¹' D i j) =
        ‖(f i - f j) x‖ₑ := fun x ↦ by
      rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      exact volume_real_symmDiff_Iic (f i x) (f j x)
    simp_rw [hinner]
    have hsm : MeasureTheory.AEStronglyMeasurable (f i - f j) μ :=
      ((hf_meas i).sub (hf_meas j)).aestronglyMeasurable
    rw [← MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hsm, ← MeasureTheory.Lp.edist_def,
      MeasureTheory.Lp.edist_dist]
  let Ω' : Set (Ω × ℝ) := ⋃ i : ι, ⋃ j : ι, D i j
  have hΩ'_meas : MeasurableSet Ω' :=
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ hD_meas i j
  have hΩ'_lt_top : μp Ω' < ⊤ := by
    refine (MeasureTheory.measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
    refine (MeasureTheory.measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    rw [hD_meas_eq i j]
    exact ENNReal.ofReal_lt_top
  let σ : Ω × ℝ → (ι → Bool) := fun p i ↦ decide (p.2 ≤ f i p.1)
  have hσ_meas : Measurable σ := by
    refine Measurable.of_eval fun i ↦ ?_
    have hdec : (fun p : Ω × ℝ ↦ decide (p.2 ≤ f i p.1)) =
        fun p ↦ if p.2 ≤ f i p.1 then true else false := by
      ext p; by_cases h : p.2 ≤ f i p.1 <;> simp [h]
    rw [hdec]
    exact Measurable.ite (measurableSet_le measurable_snd ((hf_meas i).comp measurable_fst))
      measurable_const measurable_const
  let E : (ι → Bool) → Set (Ω × ℝ) := fun s ↦ Ω' ∩ σ ⁻¹' {s}
  have hE_meas : ∀ s, MeasurableSet (E s) := fun s ↦
    hΩ'_meas.inter (hσ_meas (MeasurableSet.singleton s))
  have hE_lt_top : ∀ s, μp (E s) < ⊤ := fun s ↦
    (MeasureTheory.measure_mono Set.inter_subset_left).trans_lt hΩ'_lt_top
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun s₁ s₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hD_eq : ∀ i j : ι,
      D i j = ⋃ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i ≠ s j), E s := by
    intro i j
    ext p
    simp only [E, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hp
      refine ⟨σ p, ?_, ⟨Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hp⟩⟩, rfl⟩⟩
      simpa [σ, D] using hp
    · rintro ⟨s, hsne, _, rfl⟩
      simpa [σ, D] using hsne
  have hdist_eq : ∀ i j : ι,
      dist (u i) (u j) =
        ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i ≠ s j), μp.real (E s) := by
    intro i j
    have hμ : μp (D i j) =
        ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i ≠ s j), μp (E s) := by
      rw [hD_eq i j]
      exact MeasureTheory.measure_biUnion_finset (fun s₁ _ s₂ _ hne ↦ hE_disj hne)
        (fun s _ ↦ hE_meas s)
    have hreal := congrArg ENNReal.toReal hμ
    rw [hD_meas_eq i j, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_sum (fun s _ ↦ (hE_lt_top s).ne)] at hreal
    exact hreal
  let w : (ι → Bool) → ℝ := fun s ↦ μp.real (E s)
  let S : Finset (ι → Bool) := Finset.univ.filter fun s ↦ 0 < w s
  have hw_nonneg : ∀ s, 0 ≤ w s := fun _ ↦ MeasureTheory.measureReal_nonneg
  have hdist_S : ∀ i j : ι,
      dist (u i) (u j) = ∑ s ∈ S, (if s i = s j then 0 else w s) := by
    intro i j
    rw [hdist_eq i j, Finset.sum_filter]
    have hsum1 : (∑ s : ι → Bool, if s i ≠ s j then w s else 0) =
        ∑ s ∈ S, (if s i = s j then 0 else w s) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : s i = s j <;> simp [h]
      · intro s _ hsS
        have hw0 : w s = 0 := le_antisymm (not_lt.mp (by simpa [S] using hsS)) (hw_nonneg s)
        by_cases h : s i = s j <;> simp [h, hw0]
    exact hsum1
  let c : ↥S → ℝ := fun s ↦ Real.exp (-t * w s.val)
  have hc0 : ∀ s : ↥S, 0 < c s := fun s ↦ Real.exp_pos _
  have hc1 : ∀ s : ↥S, c s < 1 := fun s ↦ by
    have hws : 0 < w s.val := (Finset.mem_filter.mp s.property).2
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hws)
  have hH := posDef_hypercube_similarityMatrix hc0 hc1
  let emb : ι → (↥S → Bool) := fun i s ↦ s.val i
  have hemb : Function.Injective emb := by
    intro i j hij
    have hd0 : dist (u i) (u j) = 0 := by
      rw [hdist_S i j]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsi : s i = s j := congrFun hij ⟨s, hs⟩
      simp [hsi]
    exact Subtype.ext (dist_eq_zero.mp hd0)
  have hmat : MagnitudeHomology.similarityMatrix ι (Real.exp (-t)) =
      (Matrix.of fun x y : ↥S → Bool ↦
        ∏ s : ↥S, (if x s = y s then (1 : ℝ) else c s)).submatrix emb emb := by
    ext i j
    simp only [MagnitudeHomology.similarityMatrix_apply, Matrix.submatrix_apply, Matrix.of_apply]
    change (Real.exp (-t)) ^ dist (u i) (u j) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp, hdist_S i j,
      Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    by_cases h : s.val i = s.val j <;> simp [emb, c, h]
  rw [hmat]
  exact hH.submatrix hemb

/-- For every measurable space $\Omega$ and measure $\mu$, the space
`MeasureTheory.Lp ℝ 1 μ` is positive definite. -/
theorem isPosDef_lp_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) :
    IsPosDef (MeasureTheory.Lp ℝ 1 μ) :=
  isPosDefAt_lp_one μ one_pos

/-! ### Specialization to $L_1([0,1])$, $\ell_1^N$, and $\mathbb{R}$ -/

/-- The space $L_1([0, 1])$ is positive definite at every positive scale $t > 0$. -/
theorem isPosDefAt_lp_one_Icc {t : ℝ} (ht : 0 < t) :
    IsPosDefAt (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) t :=
  isPosDefAt_lp_one _ ht

/-- The space $L_1([0, 1])$ is positive definite. -/
theorem isPosDef_lp_one_Icc :
    IsPosDef (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  isPosDefAt_lp_one_Icc one_pos

private noncomputable def unitIntervalSlice (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)

private lemma unitIntervalSlice_subset_Icc {N : ℕ} (k : Fin N) :
    unitIntervalSlice N k ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr k.pos
  refine ⟨le_trans (by positivity) ht.1, ?_⟩
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  exact ht.2.le.trans ((div_le_one hN).mpr hk1)

private lemma pairwise_disjoint_unitIntervalSlice (N : ℕ) :
    Pairwise (Function.onFun Disjoint (unitIntervalSlice N)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro t htj htk
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    have hle : ((j : ℝ) + 1) / N ≤ (k : ℝ) / N := div_le_div_of_nonneg_right hj1 hN.le
    linarith [htj.2, htk.1]
  · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
    have hle : ((k : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hk1 hN.le
    linarith [htk.2, htj.1]

private lemma volume_Icc_unitIntervalSlice {N : ℕ} (k : Fin N) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (unitIntervalSlice N k) =
      ENNReal.ofReal (1 / (N : ℝ)) := by
  have hsub : Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N) ⊆ Set.Icc (0 : ℝ) 1 :=
    unitIntervalSlice_subset_Icc k
  rw [unitIntervalSlice, MeasureTheory.Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr hsub, Real.volume_Ico]
  congr 1
  ring

private noncomputable def stepFunOfPiLp (N : ℕ) (x : PiLp 1 (fun _ : Fin N ↦ ℝ)) : ℝ → ℝ :=
  fun t ↦ ∑ k : Fin N, (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * x k) t

private lemma memLp_stepFunOfPiLp (N : ℕ) (x : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    MeasureTheory.MemLp (stepFunOfPiLp N x) 1
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hsum := MeasureTheory.memLp_finsetSum' (s := (Finset.univ : Finset (Fin N)))
    (p := 1) (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun k ↦ (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * x k)) fun k _ ↦
      MeasureTheory.memLp_indicator_const 1 measurableSet_Ico.nullMeasurableSet _
        (Or.inr (MeasureTheory.measure_ne_top _ _))
  convert hsum using 1
  ext t
  simp [stepFunOfPiLp]

private lemma coeFn_sum_indicatorConstLp (N : ℕ) (x : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    ⇑(∑ k : Fin N, MeasureTheory.indicatorConstLp
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) 1
      (measurableSet_Ico (a := (k : ℝ) / N) (b := ((k : ℝ) + 1) / N))
      (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * x k)) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] stepFunOfPiLp N x := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  refine (MeasureTheory.Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hterm : ∀ k : Fin N,
      ⇑(MeasureTheory.indicatorConstLp (μ := μ) 1
        (measurableSet_Ico (a := (k : ℝ) / N) (b := ((k : ℝ) + 1) / N))
        (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * x k)) =ᵐ[μ]
        (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * x k) := fun k ↦
    MeasureTheory.indicatorConstLp_coeFn
  have hall : ∀ᵐ t ∂μ, ∀ k : Fin N,
      ⇑(MeasureTheory.indicatorConstLp (μ := μ) 1
        (measurableSet_Ico (a := (k : ℝ) / N) (b := ((k : ℝ) + 1) / N))
        (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * x k)) t =
        (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * x k) t :=
    Filter.eventually_all.mpr hterm
  filter_upwards [hall] with t ht
  simp [stepFunOfPiLp, ht]

/-- Under standard Lean axioms, isometric linear embedding of $\ell_1^N$ (`PiLp 1 (fun _ : Fin N ↦
ℝ)`) into
$L_1([0, 1])$ (`MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Icc 0 1))`), sending the $k$-th
coordinate to $N \cdot \mathbf{1}_{[k/N, (k+1)/N)}$. -/
@[expose] noncomputable def piLpOneToLpOneIcc (N : ℕ) :
    PiLp 1 (fun _ : Fin N ↦ ℝ) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) where
  toFun x := ∑ k : Fin N,
    MeasureTheory.indicatorConstLp 1 (measurableSet_Ico (a := (k : ℝ) / N)
      (b := ((k : ℝ) + 1) / N)) (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * x k)
  map_add' x y := by
    simp only [PiLp.add_apply, mul_add, ← MeasureTheory.indicatorConstLp_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    refine MeasureTheory.Lp.ext ?_
    let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let g : PiLp 1 (fun _ : Fin N ↦ ℝ) → MeasureTheory.Lp ℝ 1 μ := fun z ↦
      ∑ k : Fin N, MeasureTheory.indicatorConstLp (μ := μ) 1
        (measurableSet_Ico (a := (k : ℝ) / N) (b := ((k : ℝ) + 1) / N))
        (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * z k)
    filter_upwards [coeFn_sum_indicatorConstLp N (c • x),
      MeasureTheory.Lp.coeFn_smul c (g x), coeFn_sum_indicatorConstLp N x] with
      t ht_cx ht_smul ht_x
    change (g (c • x)) t = (c • g x) t
    rw [ht_cx, ht_smul, Pi.smul_apply, smul_eq_mul, ht_x]
    simp only [stepFunOfPiLp, PiLp.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases htk : t ∈ unitIntervalSlice N k <;> simp [htk, mul_left_comm]
  norm_map' x := by
    let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let sumInd : MeasureTheory.Lp ℝ 1 μ := ∑ k : Fin N,
      MeasureTheory.indicatorConstLp (μ := μ) 1
        (measurableSet_Ico (a := (k : ℝ) / N) (b := ((k : ℝ) + 1) / N))
        (MeasureTheory.measure_ne_top _ _) ((N : ℝ) * x k)
    have hsm : MeasureTheory.AEStronglyMeasurable (stepFunOfPiLp N x) μ :=
      (memLp_stepFunOfPiLp N x).aestronglyMeasurable
    change ‖sumInd‖ = ‖x‖
    rw [MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (coeFn_sum_indicatorConstLp N x),
      MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_one_eq_integral_norm hsm]
    have hnorm : ∀ t : ℝ, ‖stepFunOfPiLp N x t‖ =
        ∑ k : Fin N, (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * |x k|) t := by
      intro t
      rw [Real.norm_eq_abs]
      by_cases hex : ∃ k₀ : Fin N, t ∈ unitIntervalSlice N k₀
      · obtain ⟨k₀, hk₀⟩ := hex
        have huniq : ∀ k : Fin N, k ≠ k₀ → t ∉ unitIntervalSlice N k := fun k hk hmem ↦
          Set.disjoint_left.mp (pairwise_disjoint_unitIntervalSlice N hk) hmem hk₀
        have hval : stepFunOfPiLp N x t = (N : ℝ) * x k₀ := by
          unfold stepFunOfPiLp
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hk; simp [huniq k hk]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        have hsum : (∑ k : Fin N,
            (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * |x k|) t) =
            (N : ℝ) * |x k₀| := by
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hk; simp [huniq k hk]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        rw [hval, hsum, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      · push Not at hex
        have hval : stepFunOfPiLp N x t = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
        have hsum : (∑ k : Fin N,
            (unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * |x k|) t) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
        rw [hval, hsum, abs_zero]
    simp_rw [hnorm]
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        MeasureTheory.Integrable
          ((unitIntervalSlice N k).indicator (fun _ ↦ (N : ℝ) * |x k|)) μ := fun k _ ↦
      (MeasureTheory.integrable_const ((N : ℝ) * |x k|)).indicator measurableSet_Ico
    rw [MeasureTheory.integral_finsetSum Finset.univ hint, PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unitIntervalSlice, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      ← unitIntervalSlice, volume_Icc_unitIntervalSlice k, ENNReal.toReal_ofReal (by positivity)]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
    rw [Real.norm_eq_abs]
    field_simp [hN]

/-- For every $N \in \mathbb{N}$ and $t > 0$, $\ell_1^N$ (`PiLp 1 (fun _ : Fin N ↦ ℝ)`) is
positive definite at scale $t$. -/
theorem isPosDefAt_piLp_one (N : ℕ) {t : ℝ} (ht : 0 < t) :
    IsPosDefAt (PiLp 1 (fun _ : Fin N ↦ ℝ)) t :=
  (piLpOneToLpOneIcc N).isometry.isPosDefAt (isPosDefAt_lp_one_Icc ht)

/-- For every $N \in \mathbb{N}$, $\ell_1^N$ (`PiLp 1 (fun _ : Fin N ↦ ℝ)`) is positive
definite. -/
theorem isPosDef_piLp_one (N : ℕ) :
    IsPosDef (PiLp 1 (fun _ : Fin N ↦ ℝ)) :=
  isPosDefAt_piLp_one N one_pos

private def realIsometryEquivPiLpOne : ℝ ≃ᵢ PiLp 1 (fun _ : Fin 1 ↦ ℝ) where
  toFun r := WithLp.toLp 1 (fun _ ↦ r)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := PiLp.ext fun i ↦ by fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [PiLp.dist_eq_of_L1]
    simp

/-- The real line $\mathbb{R}$ is positive definite at every positive scale $t > 0$. -/
theorem isPosDefAt_real {t : ℝ} (ht : 0 < t) : IsPosDefAt ℝ t :=
  realIsometryEquivPiLpOne.isPosDefAt_iff.mpr (isPosDefAt_piLp_one 1 ht)

/-- The real line $\mathbb{R}$ is positive definite. -/
theorem isPosDef_real : IsPosDef ℝ :=
  isPosDefAt_real one_pos

/-! ### Positive, sharpness, and negative witnesses -/

/-- Positive witness: `MagnitudeHomology.TwoPointInt` is positive definite at every positive scale
$t > 0$. -/
theorem isPosDefAt_twoPointInt {t : ℝ} (ht : 0 < t) :
    IsPosDefAt MagnitudeHomology.TwoPointInt t := by
  refine isPosDefAt_of_posDef ?_
  exact MagnitudeHomology.isPositiveMetricSpace_twoPointInt (Real.exp (-t)) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

/-- Positive witness: `MagnitudeHomology.TwoPointInt` is positive definite. -/
theorem isPosDef_twoPointInt : IsPosDef MagnitudeHomology.TwoPointInt :=
  isPosDefAt_twoPointInt one_pos

/-- Sharpness witness for $0 < t$: `MagnitudeHomology.TwoPointInt` fails `IsPosDefAt` at every
nonpositive scale $t \le 0$. -/
theorem not_isPosDefAt_twoPointInt_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    ¬ IsPosDefAt MagnitudeHomology.TwoPointInt t := by
  intro hpos
  let p0 : MagnitudeHomology.TwoPointInt := ⟨0, by decide⟩
  let p1 : MagnitudeHomology.TwoPointInt := ⟨1, by decide⟩
  have hp01 : p0 ≠ p1 := by decide
  let v : ↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt) → ℝ :=
    fun z ↦ if z.val = p0 then 1 else -1
  have hv : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨p0, Finset.mem_univ p0⟩
    simp [v] at h0
  have hpd := (hpos Finset.univ).dotProduct_mulVec_pos hv
  have huniv : (Finset.univ : Finset ↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt)) =
      {⟨p0, Finset.mem_univ p0⟩, ⟨p1, Finset.mem_univ p1⟩} := by
    decide
  have hne_sub :
      (⟨p0, Finset.mem_univ p0⟩ : ↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt)) ≠
        ⟨p1, Finset.mem_univ p1⟩ := by decide
  have hd01 : dist (p0 : ℤ) (p1 : ℤ) = 1 := by norm_num [p0, p1]
  have hd10 : dist (p1 : ℤ) (p0 : ℤ) = 1 := by norm_num [p0, p1]
  have hq : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht)
  have hquad : star v ⬝ᵥ
      (MagnitudeHomology.similarityMatrix
        (↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt)) (Real.exp (-t))).mulVec v =
      2 - 2 * Real.exp (-t) := by
    change ∑ a : ↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt),
        v a * (∑ b : ↥(Finset.univ : Finset MagnitudeHomology.TwoPointInt),
          (Real.exp (-t)) ^ dist a b * v b) = 2 - 2 * Real.exp (-t)
    simp only [huniv, Finset.sum_pair hne_sub, v, ↓reduceIte, hp01.symm, Subtype.dist_eq,
      dist_self, Real.rpow_zero, hd01, hd10, Real.rpow_one]
    ring
  rw [hquad] at hpd
  linarith

/-- Negative witness: the four-point pseudo-metric space `MagnitudeHomology.FirstCoordIntPair` is
not positive definite at any scale $t \in \mathbb{R}$. -/
theorem not_isPosDefAt_firstCoordIntPair (t : ℝ) :
    ¬ IsPosDefAt MagnitudeHomology.FirstCoordIntPair t := by
  intro h
  let p00 : MagnitudeHomology.FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let p01 : MagnitudeHomology.FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have hne : p00 ≠ p01 := by decide
  have hd : dist p00 p01 = 0 := dist_self p00.fst
  exact hne (h.eq_of_dist_eq_zero hd)

/-- Negative witness: `MagnitudeHomology.FirstCoordIntPair` is not positive definite. -/
theorem not_isPosDef_firstCoordIntPair :
    ¬ IsPosDef MagnitudeHomology.FirstCoordIntPair :=
  not_isPosDefAt_firstCoordIntPair 1

end Metric
