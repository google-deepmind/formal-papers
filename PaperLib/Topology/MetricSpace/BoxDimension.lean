module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Snowflaking

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounded Box Scaling and Upper Box-Counting Dimension

This module formalizes bounded box scaling (`Metric.HasBoxScaling`) and upper box-counting
(Minkowski--Bouligand) dimension (`Metric.upperBoxDim`) for subsets of arbitrary pseudometric
spaces.

Formulating upper box-counting dimension via power-law internal covering exponents in $[0, \infty]$
coupled with explicit metric boundedness (`Bornology.IsBounded`) eliminates logarithmic division
singularities at empty, singleton, and unbounded sets while matching classical small-scale covering
asymptotics. We establish subset monotonicity, vanishing on finite sets, infinite value on
unbounded sets, closure invariance, unconditional bi-Lipschitz invariance on subsets, exact scaling
by $\alpha^{-1}$ under snowflaking $d \mapsto d^\alpha$, and exact evaluation
$\overline{\dim}_{\mathrm{B}}([0, 1]) = 1$.

## Main declarations

- `Metric.HasBoxScaling`, `Metric.upperBoxDim`: $(C, s)$-box scaling and upper box-counting
  dimension in $[0, \infty]$ defined via `Bornology.IsBounded` and `Metric.coveringNumber`.
- `Metric.hasBoxScaling_def`, `Metric.hasBoxScaling_iff`, `Metric.upperBoxDim_def`,
  `Metric.upperBoxDim_le_of_hasBoxScaling`, `Metric.exists_hasBoxScaling_of_upperBoxDim_lt`,
  `Metric.HasBoxScaling.mono_const`: foundational API and infimum characterizations.
- `Metric.HasBoxScaling.mono_set`, `Metric.upperBoxDim_mono`, `Set.Finite.upperBoxDim_eq_zero`,
  `Metric.upperBoxDim_empty`, `Metric.upperBoxDim_singleton`,
  `Metric.upperBoxDim_eq_top_of_not_isBounded`, `Metric.HasBoxScaling.closure`,
  `Metric.upperBoxDim_closure`: subset monotonicity, finite-set vanishing, unbounded behavior, and
  closure invariance.
- `Metric.coveringNumber_image_le_of_lipschitzOnWith`,
  `Metric.coveringNumber_le_image_of_antilipschitzOnWith`,
  `Metric.forall_dist_eq_zero_of_biLipschitzOnWith_zero`,
  `BiLipschitzOnWith.upperBoxDim_image`: covering-number scaling and unconditional bi-Lipschitz
  invariance of upper box-counting dimension on subsets.
- `Metric.Snowflaking.hasBoxScaling_image_toSnowflaking_iff`,
  `Metric.Snowflaking.upperBoxDim_image_toSnowflaking`: snowflaking scaling of box scaling and
  upper box-counting dimension by $\alpha^{-1}$ for $0 < \alpha \le 1$.
- `Metric.upperBoxDim_Icc_zero_one`: exact evaluation $\overline{\dim}_{\mathrm{B}}([0, 1]) = 1$
  on $\mathbb{R}$.

## References

* Theresa C. Anderson, Juha Lehrbäck, Carlos Mudarra, Antti V. Vähäkangas, *Weakly porous sets
  and Muckenhoupt $A_p$ distance functions*, arXiv:2209.06284 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Definitions and Infimum Characterizations -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space satisfies $(C, s)$-box scaling
($C, s \in \mathbb{R}_{\ge 0}$) if $A$ is bounded and for all scales
$\varepsilon \in \mathbb{R}_{\ge 0}$ with $0 < \varepsilon \le 1$, the internal
$\varepsilon$-covering number satisfies $N_\varepsilon(A) \le C \cdot \varepsilon^{-s}$ in
$[0, \infty]$. -/
def HasBoxScaling (C s : ℝ≥0) (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ ⦃ε : ℝ≥0⦄, 0 < ε → ε ≤ 1 →
    (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))

/-- The upper box-counting (Minkowski--Bouligand) dimension
$\overline{\dim}_{\mathrm{B}}(A) \in [0, \infty]$ of a subset $A \subseteq X$ is the infimum of
exponents $s \in \mathbb{R}_{\ge 0}$ for which $A$ satisfies $(C, s)$-box scaling for some
$C \in \mathbb{R}_{\ge 0}$. -/
noncomputable def upperBoxDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasBoxScaling C s A), (s : ℝ≥0∞)

section BasicAPI

variable {C C' s : ℝ≥0} {A : Set X}

/-- Definitional unfolding of `Metric.HasBoxScaling`. -/
theorem hasBoxScaling_def :
    HasBoxScaling C s A =
      (Bornology.IsBounded A ∧ ∀ ⦃ε : ℝ≥0⦄, 0 < ε → ε ≤ 1 →
        (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))) :=
  rfl

/-- Logical characterization of `Metric.HasBoxScaling`. -/
@[simp, grind =]
theorem hasBoxScaling_iff :
    HasBoxScaling C s A ↔
      Bornology.IsBounded A ∧ ∀ ⦃ε : ℝ≥0⦄, 0 < ε → ε ≤ 1 →
        (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.upperBoxDim`. -/
theorem upperBoxDim_def (A : Set X) :
    upperBoxDim A = ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasBoxScaling C s A), (s : ℝ≥0∞) :=
  rfl

/-- If $A$ satisfies $(C, s)$-box scaling, then $\overline{\dim}_{\mathrm{B}}(A) \le s$. -/
theorem upperBoxDim_le_of_hasBoxScaling (h : HasBoxScaling C s A) :
    upperBoxDim A ≤ s :=
  iInf₂_le s ⟨C, h⟩

/-- If $\overline{\dim}_{\mathrm{B}}(A) < t$, there exist $s, C \in \mathbb{R}_{\ge 0}$ with
$(s : \mathbb{R}_{\ge 0\infty}) < t$ such that $A$ satisfies $(C, s)$-box scaling. -/
theorem exists_hasBoxScaling_of_upperBoxDim_lt {t : ℝ≥0∞} (ht : upperBoxDim A < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ ∃ C : ℝ≥0, HasBoxScaling C s A := by
  simp only [upperBoxDim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hCs, hst⟩
  exact ⟨s, hst, hCs⟩

/-- Increasing the prefactor $C$ preserves `Metric.HasBoxScaling`. -/
theorem HasBoxScaling.mono_const (h : HasBoxScaling C s A) (hC : C ≤ C') :
    HasBoxScaling C' s A :=
  ⟨h.1, fun _ hε0 hε1 ↦
    (h.2 hε0 hε1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hC zero_le))⟩

end BasicAPI

end Definitions

/-! ### Monotonicity, Finite Sets, Unbounded Sets, and Closure Invariance -/

section MonotonicityAndClosure

variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {C s : ℝ≥0}

/-- Subset transfer of box scaling: if $A \subseteq B$ and $B$ satisfies $(C, s)$-box scaling, then
$A$ satisfies $(2^s C, s)$-box scaling. -/
theorem HasBoxScaling.mono_set (h : HasBoxScaling C s B) (hAB : A ⊆ B) :
    HasBoxScaling (2 ^ (s : ℝ) * C) s A := by
  refine ⟨h.1.subset hAB, fun ε hε0 hε1 ↦ ?_⟩
  have hε2_pos : 0 < ε / 2 := half_pos hε0
  have hε2_le : ε / 2 ≤ 1 := (NNReal.half_le_self ε).trans hε1
  have hcov : (coveringNumber ε A : ℝ≥0∞) ≤ coveringNumber (ε / 2) B :=
    ENat.toENNReal_mono (coveringNumber_subset_le hAB)
  have hscale : C * (ε / 2)⁻¹ ^ (s : ℝ) = (2 ^ (s : ℝ) * C) * ε⁻¹ ^ (s : ℝ) := by
    rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]
    ring
  exact hcov.trans ((h.2 hε2_pos hε2_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- Subset monotonicity of upper box-counting dimension:
$A \subseteq B \implies \overline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(B)$. -/
@[gcongr]
theorem upperBoxDim_mono (hAB : A ⊆ B) : upperBoxDim A ≤ upperBoxDim B :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ upperBoxDim_le_of_hasBoxScaling (hC.mono_set hAB)

/-- Every finite subset $A \subseteq X$ has upper box-counting dimension $0$. -/
theorem _root_.Set.Finite.upperBoxDim_eq_zero (hA : A.Finite) : upperBoxDim A = 0 := by
  refine le_antisymm ?_ zero_le
  suffices h0 : HasBoxScaling hA.toFinset.card 0 A from
    by simpa only [ENNReal.coe_zero] using upperBoxDim_le_of_hasBoxScaling h0
  refine ⟨hA.isBounded, fun ε _ _ ↦ ?_⟩
  have hcov : coveringNumber ε A ≤ hA.toFinset.card :=
    (coveringNumber_le_encard_self A).trans_eq hA.encard_eq_coe_toFinset_card
  simpa only [NNReal.coe_zero, NNReal.rpow_zero, mul_one, ENNReal.coe_natCast,
    ENat.toENNReal_le_natCast] using hcov

/-- The empty set has upper box-counting dimension $0$. -/
@[simp]
theorem upperBoxDim_empty : upperBoxDim (∅ : Set X) = 0 :=
  finite_empty.upperBoxDim_eq_zero

/-- Every singleton has upper box-counting dimension $0$. -/
@[simp]
theorem upperBoxDim_singleton (x : X) : upperBoxDim ({x} : Set X) = 0 :=
  (finite_singleton x).upperBoxDim_eq_zero

/-- Any unbounded subset $A \subseteq X$ has $\overline{\dim}_{\mathrm{B}}(A) = \infty$. -/
theorem upperBoxDim_eq_top_of_not_isBounded (hA : ¬ Bornology.IsBounded A) :
    upperBoxDim A = ⊤ := by
  simp only [upperBoxDim, iInf_eq_top]
  rintro s ⟨C, hC⟩
  exact (hA hC.1).elim

/-- If $A$ satisfies $(C, s)$-box scaling, then $\overline{A}$ satisfies $(3^s C, s)$-box
scaling. -/
theorem HasBoxScaling.closure (h : HasBoxScaling C s A) :
    HasBoxScaling (3 ^ (s : ℝ) * C) s (_root_.closure A) := by
  refine ⟨h.1.closure, fun ε hε0 hε1 ↦ ?_⟩
  have hε3_pos : 0 < ε / 3 := div_pos hε0 (by norm_num)
  have hε3_le : ε / 3 ≤ 1 :=
    (div_le_self zero_le (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hε1
  have hcov_le : coveringNumber ε (_root_.closure A) ≤ coveringNumber (ε / 3) A := by
    refine le_iInf₂ fun D hDA ↦ le_iInf fun hD_cov ↦ ?_
    have hD_cl : D ⊆ _root_.closure A := hDA.trans subset_closure
    have hcov_cl : IsCover ε (_root_.closure A) D := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
      intro z hz
      have hε3_real : (0 : ℝ) < (ε : ℝ) / 3 := by
        have hε_real : (0 : ℝ) < ε := hε0
        linarith
      obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hz ((ε : ℝ) / 3) hε3_real
      rcases mem_iUnion₂.mp (hD_cov haA) with ⟨y, hyD, hay⟩
      refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
      rw [mem_closedBall] at hay ⊢
      rw [NNReal.coe_div, NNReal.coe_ofNat] at hay
      have htri := dist_triangle z a y
      linarith
    exact hcov_cl.coveringNumber_le_encard hD_cl
  have hscale : C * (ε / 3)⁻¹ ^ (s : ℝ) = (3 ^ (s : ℝ) * C) * ε⁻¹ ^ (s : ℝ) := by
    rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]
    ring
  exact (ENat.toENNReal_mono hcov_le).trans
    ((h.2 hε3_pos hε3_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- Closure invariance of upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(\overline{A}) = \overline{\dim}_{\mathrm{B}}(A)$. -/
@[simp]
theorem upperBoxDim_closure (A : Set X) : upperBoxDim (closure A) = upperBoxDim A := by
  refine le_antisymm ?_ (upperBoxDim_mono subset_closure)
  exact le_iInf₂ fun _ ⟨_, hC⟩ ↦ upperBoxDim_le_of_hasBoxScaling hC.closure

end MonotonicityAndClosure

/-! ### Bi-Lipschitz Invariance -/

section BiLipschitzInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pushing an internal cover forward along a $K_2$-Lipschitz map on $S$ scales covering radii by
$K_2$. -/
theorem coveringNumber_image_le_of_lipschitzOnWith {K₂ ε : ℝ≥0} {f : X → Y} {S : Set X}
    (hf : LipschitzOnWith K₂ f S) :
    coveringNumber (K₂ * ε) (f '' S) ≤ coveringNumber ε S := by
  refine le_iInf₂ fun D hDS ↦ le_iInf fun hD_cov ↦ ?_
  have himg_sub : f '' D ⊆ f '' S := image_mono hDS
  have himg_cov : IsCover (K₂ * ε) (f '' S) (f '' D) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
    rintro _ ⟨a, haS, rfl⟩
    rcases mem_iUnion₂.mp (hD_cov haS) with ⟨d, hdD, had⟩
    refine mem_iUnion₂.mpr ⟨f d, mem_image_of_mem f hdD, ?_⟩
    rw [mem_closedBall, NNReal.coe_mul]
    rw [mem_closedBall] at had
    exact (hf.dist_le_mul a haS d (hDS hdD)).trans (mul_le_mul_of_nonneg_left had K₂.coe_nonneg)
  exact (himg_cov.coveringNumber_le_encard himg_sub).trans (encard_image_le f D)

/-- Pulling an internal cover of $f(S)$ back along a $K_1$-antilipschitz map on $S$ scales covering
radii by $K_1$. -/
theorem coveringNumber_le_image_of_antilipschitzOnWith {K₁ ε : ℝ≥0} {f : X → Y} {S : Set X}
    (hf : AntilipschitzOnWith K₁ f S) :
    coveringNumber (K₁ * ε) S ≤ coveringNumber ε (f '' S) := by
  refine le_iInf₂ fun E hEfS ↦ le_iInf fun hE_cov ↦ ?_
  classical
  have hex : ∀ e : E, ∃ a ∈ S, f a = e.val := fun e ↦ by simpa using hEfS e.property
  choose g hgS hfg using hex
  let D : Set X := range g
  have hDS : D ⊆ S := range_subset_iff.mpr hgS
  have hD_cov : IsCover (K₁ * ε) S D := by
    rw [isCover_iff_subset_iUnion_closedBall] at hE_cov ⊢
    intro a haS
    rcases mem_iUnion₂.mp (hE_cov (mem_image_of_mem f haS)) with ⟨y, hyE, hfy⟩
    let e₀ : E := ⟨y, hyE⟩
    refine mem_iUnion₂.mpr ⟨g e₀, mem_range_self e₀, ?_⟩
    rw [mem_closedBall, NNReal.coe_mul]
    rw [mem_closedBall] at hfy
    have hanti := hf.le_mul_dist haS (hgS e₀)
    rw [hfg e₀] at hanti
    exact hanti.trans (mul_le_mul_of_nonneg_left hfy K₁.coe_nonneg)
  have hencard : D.encard ≤ E.encard := by
    have himg : D = g '' (univ : Set E) := image_univ.symm
    have huniv : (univ : Set E).encard = E.encard := by
      have heq : (Subtype.val : E → Y) '' (univ : Set E) = E := by simp
      exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard heq)
    rw [himg]
    exact (encard_image_le g univ).trans_eq huniv
  exact (hD_cov.coveringNumber_le_encard hDS).trans hencard

/-- Zero-pseudodiameter collapse: if $\mathrm{dist}(x, x') = 0$ for all $x, x' \in S$, then
$\overline{\dim}_{\mathrm{B}}(S) = 0$. -/
private lemma upperBoxDim_eq_zero_of_forall_dist_eq_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) :
    upperBoxDim S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hB : HasBoxScaling 1 0 S from
    by simpa only [ENNReal.coe_zero] using upperBoxDim_le_of_hasBoxScaling hB
  refine ⟨Metric.isBounded_iff.mpr ⟨0, fun x hx y hy ↦ (h0 x hx y hy).le⟩, fun ε _ _ ↦ ?_⟩
  have hed0 : ediam S ≤ 0 := by
    refine ediam_le fun a ha b hb ↦ ?_
    rw [edist_dist, h0 a ha b hb, ENNReal.ofReal_zero]
  have hed : ediam S ≤ ε := hed0.trans zero_le
  simpa using ENat.toENNReal_mono (coveringNumber_le_one_of_ediam_le hed)

/-- Boundedness preservation on subsets under $(K_1, K_2)$-bi-Lipschitz maps. -/
private lemma isBounded_image_iff_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    Bornology.IsBounded (f '' A) ↔ Bornology.IsBounded A := by
  have hdist := biLipschitzOnWith_iff_dist.mp hf
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨K₁ * max D 0, fun x hx y hy ↦ ?_⟩
    have hfy : dist (f x) (f y) ≤ max D 0 :=
      (hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (le_max_left D 0)
    exact (hdist x hx y hy).1.trans (mul_le_mul_of_nonneg_left hfy K₁.coe_nonneg)
  · rintro ⟨D, hD⟩
    refine ⟨K₂ * max D 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hdist x hx y hy).2.trans
      (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K₂.coe_nonneg)

/-- Zero-constant bi-Lipschitz collapse: if $K_1 = 0$ or $K_2 = 0$ and $f$ is
$(K_1, K_2)$-bi-Lipschitz on $A$, then both $A$ and $f(A)$ have pairwise distance $0$. -/
theorem forall_dist_eq_zero_of_biLipschitzOnWith_zero {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) (hK : K₁ = 0 ∨ K₂ = 0) :
    (∀ u ∈ f '' A, ∀ v ∈ f '' A, dist u v = 0) ∧ (∀ x ∈ A, ∀ y ∈ A, dist x y = 0) := by
  have hdist := biLipschitzOnWith_iff_dist.mp hf
  rcases hK with rfl | rfl
  · have hA0 : ∀ x ∈ A, ∀ y ∈ A, dist x y = 0 := fun x hx y hy ↦
      le_antisymm (by simpa using (hdist x hx y hy).1) dist_nonneg
    refine ⟨?_, hA0⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact le_antisymm (by simpa [hA0 x hx y hy] using (hdist x hx y hy).2) dist_nonneg
  · have hfA0 : ∀ u ∈ f '' A, ∀ v ∈ f '' A, dist u v = 0 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact le_antisymm (by simpa using (hdist x hx y hy).2) dist_nonneg
    refine ⟨hfA0, fun x hx y hy ↦ le_antisymm ?_ dist_nonneg⟩
    simpa [hfA0 (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy)]
      using (hdist x hx y hy).1

/-- Bi-Lipschitz invariance of upper box-counting dimension on subsets: for any
$K_1, K_2 \in \mathbb{R}_{\ge 0}$ and any map $f : X \to Y$ that is $(K_1, K_2)$-bi-Lipschitz on
$A$, $\overline{\dim}_{\mathrm{B}}(f(A)) = \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem _root_.BiLipschitzOnWith.upperBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    upperBoxDim (f '' A) = upperBoxDim A := by
  by_cases hK0 : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hfA0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK0
    rw [upperBoxDim_eq_zero_of_forall_dist_eq_zero hfA0,
      upperBoxDim_eq_zero_of_forall_dist_eq_zero hA0]
  · by_cases hA_bdd : Bornology.IsBounded A
    · let L₁ : ℝ≥0 := max K₁ 1
      let L₂ : ℝ≥0 := max K₂ 1
      have hL₁_one : (1 : ℝ≥0) ≤ L₁ := le_max_right K₁ 1
      have hL₂_one : (1 : ℝ≥0) ≤ L₂ := le_max_right K₂ 1
      have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁_one
      have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂_one
      have hfL : BiLipschitzOnWith L₁ L₂ f A :=
        hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
      have hfA_bdd : Bornology.IsBounded (f '' A) :=
        (isBounded_image_iff_of_biLipschitzOnWith hf).mpr hA_bdd
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
        refine upperBoxDim_le_of_hasBoxScaling (C := C * L₂ ^ (s : ℝ))
          ⟨hfA_bdd, fun ε hε0 hε1 ↦ ?_⟩
        let ε' : ℝ≥0 := ε / L₂
        have hε'_pos : 0 < ε' := div_pos hε0 hL₂_pos
        have hε'_le : ε' ≤ 1 := (div_le_self zero_le hL₂_one).trans hε1
        have hε_eq : ε = L₂ * ε' := by
          dsimp [ε']
          ext
          have hL₂_ne : (L₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₂_pos).ne'
          push_cast
          field_simp [hL₂_ne]
        have hcov : coveringNumber ε (f '' A) ≤ coveringNumber ε' A := by
          rw [hε_eq]
          exact coveringNumber_image_le_of_lipschitzOnWith hfL.lipschitzOnWith
        have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L₂ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
          dsimp [ε']
          rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
        exact (ENat.toENNReal_mono hcov).trans
          ((hC.2 hε'_pos hε'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))
      · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
        refine upperBoxDim_le_of_hasBoxScaling (C := C * L₁ ^ (s : ℝ))
          ⟨hA_bdd, fun ε hε0 hε1 ↦ ?_⟩
        let ε' : ℝ≥0 := ε / L₁
        have hε'_pos : 0 < ε' := div_pos hε0 hL₁_pos
        have hε'_le : ε' ≤ 1 := (div_le_self zero_le hL₁_one).trans hε1
        have hε_eq : ε = L₁ * ε' := by
          dsimp [ε']
          ext
          have hL₁_ne : (L₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₁_pos).ne'
          push_cast
          field_simp [hL₁_ne]
        have hcov : coveringNumber ε A ≤ coveringNumber ε' (f '' A) := by
          rw [hε_eq]
          exact coveringNumber_le_image_of_antilipschitzOnWith hfL.antilipschitzOnWith
        have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L₁ ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
          dsimp [ε']
          rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
        exact (ENat.toENNReal_mono hcov).trans
          ((hC.2 hε'_pos hε'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))
    · have hfA_unbdd : ¬ Bornology.IsBounded (f '' A) :=
        mt (isBounded_image_iff_of_biLipschitzOnWith hf).mp hA_bdd
      rw [upperBoxDim_eq_top_of_not_isBounded hfA_unbdd,
        upperBoxDim_eq_top_of_not_isBounded hA_bdd]

end BiLipschitzInvariance

/-! ### Snowflaking Scaling -/

section SnowflakingScaling

namespace Snowflaking

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1}

/-- Internal covering numbers under `Snowflaking.toSnowflaking` transform by raising the scale to
the power $\alpha$. -/
private lemma coveringNumber_image_toSnowflaking_eq (S : Set X) (r : ℝ≥0) :
    coveringNumber (r ^ α)
      (toSnowflaking '' S : Set (Snowflaking X α hα₀ hα₁)) =
      coveringNumber r S := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun D hDS ↦ le_iInf fun hD_cov ↦ ?_
    have himg_sub : (toSnowflaking '' D : Set (Snowflaking X α hα₀ hα₁)) ⊆ toSnowflaking '' S :=
      image_mono hDS
    have hcov : IsCover (r ^ α) (toSnowflaking '' S : Set (Snowflaking X α hα₀ hα₁))
        (toSnowflaking '' D) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
      rintro _ ⟨z, hzS, rfl⟩
      rcases mem_iUnion₂.mp (hD_cov hzS) with ⟨y, hyD, hzy⟩
      refine mem_iUnion₂.mpr ⟨toSnowflaking y, mem_image_of_mem _ hyD, ?_⟩
      rw [NNReal.coe_rpow, ← image_toSnowflaking_closedBall y r.coe_nonneg]
      exact mem_image_of_mem _ hzy
    exact (hcov.coveringNumber_le_encard himg_sub).trans (encard_image_le _ D)
  · refine le_iInf₂ fun E hES ↦ le_iInf fun hE_cov ↦ ?_
    have himg_sub : ofSnowflaking '' E ⊆ S := by
      simpa only [image_ofSnowflaking_image_toSnowflaking] using image_mono (f := ofSnowflaking) hES
    have hcov : IsCover r S (ofSnowflaking '' E) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hE_cov ⊢
      intro z hzS
      rcases mem_iUnion₂.mp (hE_cov (mem_image_of_mem _ hzS)) with ⟨y, hyE, hzy⟩
      refine mem_iUnion₂.mpr ⟨y.ofSnowflaking, mem_image_of_mem _ hyE, ?_⟩
      have hpre : z ∈ toSnowflaking ⁻¹' closedBall y ((r ^ α : ℝ≥0) : ℝ) := hzy
      rw [preimage_toSnowflaking_closedBall y (by positivity), NNReal.coe_rpow,
        Real.rpow_rpow_inv r.coe_nonneg hα₀.ne'] at hpre
      exact hpre
    exact (hcov.coveringNumber_le_encard himg_sub).trans (encard_image_le _ E)

/-- Equivalence between $(C, s)$-box scaling in $X$ and $(C, \alpha^{-1} s)$-box scaling in the
$\alpha$-snowflaked space. -/
theorem hasBoxScaling_image_toSnowflaking_iff {C s : ℝ≥0} {A : Set X} :
    HasBoxScaling C (Real.toNNReal α⁻¹ * s)
      (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) ↔
      HasBoxScaling C s A := by
  have hα_ne : α ≠ 0 := hα₀.ne'
  have hcoe_exp : ((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ) = α⁻¹ * (s : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hα₀.le)]
  constructor
  · rintro ⟨hbdd, hcov⟩
    refine ⟨isBounded_image_toSnowflaking_iff.mp hbdd, fun ε hε0 hε1 ↦ ?_⟩
    have hεα_pos : 0 < ε ^ α := by
      rw [← NNReal.coe_pos, NNReal.coe_rpow]
      exact Real.rpow_pos_of_pos hε0 α
    have hεα_le : ε ^ α ≤ 1 := by
      simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow hε1 hα₀.le
    have hstep := hcov hεα_pos hεα_le
    rw [coveringNumber_image_toSnowflaking_eq] at hstep
    have hpow : (ε ^ α)⁻¹ ^ (((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ)) = ε⁻¹ ^ (s : ℝ) := by
      rw [hcoe_exp, ← NNReal.inv_rpow, ← NNReal.rpow_mul, ← mul_assoc, mul_inv_cancel₀ hα_ne,
        one_mul]
    rwa [hpow] at hstep
  · rintro ⟨hbdd, hcov⟩
    refine ⟨isBounded_image_toSnowflaking_iff.mpr hbdd, fun ε hε0 hε1 ↦ ?_⟩
    let ε₁ : ℝ≥0 := ε ^ α⁻¹
    have hε₁_pos : 0 < ε₁ := by
      rw [← NNReal.coe_pos, NNReal.coe_rpow]
      exact Real.rpow_pos_of_pos hε0 α⁻¹
    have hε₁_le : ε₁ ≤ 1 := by
      simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow hε1 (inv_nonneg.mpr hα₀.le)
    have hε_eq : ε₁ ^ α = ε := by
      dsimp [ε₁]
      rw [← NNReal.rpow_mul, inv_mul_cancel₀ hα_ne, NNReal.rpow_one]
    rw [← hε_eq, coveringNumber_image_toSnowflaking_eq]
    have hpow :
        ε₁⁻¹ ^ (s : ℝ) = (ε₁ ^ α)⁻¹ ^ (((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ)) := by
      rw [hε_eq, hcoe_exp]
      dsimp [ε₁]
      rw [← NNReal.inv_rpow, ← NNReal.rpow_mul]
    exact (hcov hε₁_pos hε₁_le).trans_eq (congrArg (fun u ↦ ((C * u : ℝ≥0) : ℝ≥0∞)) hpow)

/-- Snowflaking scaling of upper box-counting dimension: for any subset $A \subseteq X$ and
exponent $0 < \alpha \le 1$,
$\overline{\dim}_{\mathrm{B}}(\mathrm{toSnowflaking}(A)) =
\alpha^{-1} \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem upperBoxDim_image_toSnowflaking (hα₀ : 0 < α) (hα₁ : α ≤ 1) (A : Set X) :
    upperBoxDim (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) =
      ENNReal.ofReal α⁻¹ * upperBoxDim A := by
  let c : ℝ≥0 := Real.toNNReal α⁻¹
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr (inv_pos.mpr hα₀)
  have hc_coe_ne_zero : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_eq : ENNReal.ofReal α⁻¹ = (c : ℝ≥0∞) := rfl
  rw [hc_eq, upperBoxDim_def, upperBoxDim_def,
    ENNReal.mul_iInf_of_ne hc_coe_ne_zero ENNReal.coe_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ ?_
    by_cases hs : ∃ C : ℝ≥0, HasBoxScaling C s A
    · rw [iInf_pos hs, ← ENNReal.coe_mul]
      rcases hs with ⟨C, hC⟩
      exact iInf₂_le (c * s) ⟨C, hasBoxScaling_image_toSnowflaking_iff.mpr hC⟩
    · rw [iInf_neg hs, ENNReal.mul_top hc_coe_ne_zero]
      exact le_top
  · refine le_iInf₂ fun t ⟨C, hCt⟩ ↦ ?_
    let s : ℝ≥0 := c⁻¹ * t
    have hcs : c * s = t := mul_inv_cancel_left₀ hc_pos.ne' t
    rw [← hcs] at hCt
    have hs : ∃ C : ℝ≥0, HasBoxScaling C s A :=
      ⟨C, hasBoxScaling_image_toSnowflaking_iff.mp hCt⟩
    refine (iInf_le _ s).trans ?_
    rw [iInf_pos hs, ← ENNReal.coe_mul, hcs]

end Snowflaking

end SnowflakingScaling

/-! ### Exact Evaluation on `[0, 1]` -/

section ExactEvaluations

/-- Direct $(2, 1)$-box scaling of $[0, 1] \subseteq \mathbb{R}$ by covering $[0, 1]$ with at most
$\lfloor 1 / \varepsilon \rfloor + 1 \le 2 \varepsilon^{-1}$ closed intervals of radius
$\varepsilon$ centered in $[0, 1]$. -/
private lemma hasBoxScaling_two_one_Icc_zero_one :
    HasBoxScaling 2 1 (Icc (0 : ℝ) 1) := by
  refine ⟨isBounded_Icc (0 : ℝ) 1, fun ε hε0 hε1 ↦ ?_⟩
  let n : ℕ := ⌊(1 : ℝ) / ε⌋₊
  let g : ℕ → ℝ := fun j ↦ min 1 ((2 * (j : ℝ) + 1) * ε)
  let S : Finset ℝ := (Finset.range (n + 1)).image g
  have hS_sub : (S : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
    exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hcov : IsCover ε (Icc (0 : ℝ) 1) (S : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro y hy
    have hε_pos : (0 : ℝ) < ε := hε0
    have h2ε_pos : (0 : ℝ) < 2 * ε := by linarith
    let j : ℕ := min ⌊y / (2 * ε)⌋₊ n
    have hj_mem : j ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
    refine mem_iUnion₂.mpr ⟨g j,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj_mem), ?_⟩
    rw [Real.closedBall_eq_Icc]
    have hnonneg : 0 ≤ y / (2 * ε) := div_nonneg hy.1 h2ε_pos.le
    rcases le_total ⌊y / (2 * ε)⌋₊ n with hle | hge
    · have hj_eq : j = ⌊y / (2 * ε)⌋₊ := min_eq_left hle
      have hfl_le : (j : ℝ) ≤ y / (2 * ε) := hj_eq ▸ Nat.floor_le hnonneg
      have hlt_fl : y / (2 * ε) < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one _
      have h1 := (le_div_iff₀ h2ε_pos).mp hfl_le
      have h2 := (div_lt_iff₀ h2ε_pos).mp hlt_fl
      refine ⟨by linarith [min_le_right 1 ((2 * (j : ℝ) + 1) * ε)], ?_⟩
      rcases le_total 1 ((2 * (j : ℝ) + 1) * ε) with h1le | hle1
      · linarith [min_eq_left h1le, hy.2]
      · linarith [min_eq_right hle1]
    · have hj_eq : j = n := min_eq_right hge
      have hn_le_fl : (n : ℝ) ≤ (⌊y / (2 * ε)⌋₊ : ℝ) := by exact_mod_cast hge
      have hfl_le : (⌊y / (2 * ε)⌋₊ : ℝ) ≤ y / (2 * ε) := Nat.floor_le hnonneg
      have h1 := (le_div_iff₀ h2ε_pos).mp (hn_le_fl.trans hfl_le)
      have h1_lt : (1 : ℝ) < ((n : ℝ) + 1) * ε :=
        (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one _)
      rw [hj_eq]
      refine ⟨by linarith [min_le_right 1 ((2 * (n : ℝ) + 1) * ε)], ?_⟩
      rcases le_total 1 ((2 * (n : ℝ) + 1) * ε) with h1le | hle1
      · linarith [min_eq_left h1le, hy.2]
      · linarith [min_eq_right hle1, hy.2]
  have hcard_le : S.card ≤ n + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range (n + 1))
  have hcov_le : coveringNumber ε (Icc (0 : ℝ) 1) ≤ (n + 1 : ℕ) :=
    (hcov.coveringNumber_le_encard hS_sub).trans <|
      (Set.encard_coe_eq_coe_finsetCard S).trans_le (Nat.cast_le.mpr hcard_le)
  have hreal_le : ((n + 1 : ℕ) : ℝ≥0) ≤ 2 * ε⁻¹ ^ (1 : ℝ) := by
    rw [NNReal.rpow_one, ← NNReal.coe_le_coe]
    push_cast
    have hn_le : (n : ℝ) ≤ 1 / (ε : ℝ) := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / (ε : ℝ) := (one_le_div (NNReal.coe_pos.mpr hε0)).mpr hε1
    rw [one_div] at hn_le h1_le
    linarith
  calc
    (coveringNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞)
      ≤ ((n + 1 : ℕ) : ℝ≥0∞) := ENat.toENNReal_mono hcov_le
    _ = ↑((n + 1 : ℕ) : ℝ≥0) := by simp
    _ ≤ ↑(2 * ε⁻¹ ^ (1 : ℝ)) := ENNReal.coe_le_coe.mpr hreal_le

/-- Grid packing lower bound on $[0, 1]$: for every $n \ge 1$ and $\varepsilon_n = (3n)^{-1}$,
$N_{\varepsilon_n}([0, 1]) \ge n + 1$, forcing $\overline{\dim}_{\mathrm{B}}([0, 1]) \ge 1$. -/
private lemma one_le_upperBoxDim_Icc_zero_one :
    1 ≤ upperBoxDim (Icc (0 : ℝ) 1) := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hs_lt
  have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs_lt
  have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (1 - (s : ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop h1s_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop ((C : ℝ) * (3 : ℝ) ^ (s : ℝ)))
  let n : ℕ := max N 1
  have hn_ge_N : N ≤ n := le_max_left N 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hn_real_pos : (0 : ℝ) < n := by positivity
  let ε : ℝ≥0 := (3 * (n : ℝ≥0))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hn_pos))
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    refine inv_le_one_of_one_le₀ ?_
    calc
      (1 : ℝ≥0) = 1 * 1 := (mul_one 1).symm
      _ ≤ 3 * (n : ℝ≥0) := mul_le_mul' (by norm_num) (Nat.one_le_cast.mpr hn_pos)
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) / n
  let G : Set ℝ := g '' (Finset.range (n + 1) : Set ℕ)
  have hG_sub : G ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨j, hj, rfl⟩
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hj_lt
    exact ⟨div_nonneg j.cast_nonneg hn_real_pos.le, (div_le_one hn_real_pos).mpr hj_le⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hmul : (i : ℝ) = (j : ℝ) := by
      have := congrArg (· * (n : ℝ)) hij
      dsimp [g] at this
      rwa [div_mul_cancel₀ _ hn_real_pos.ne', div_mul_cancel₀ _ hn_real_pos.ne'] at this
    exact Nat.cast_injective hmul
  have hG_sep : IsSeparated (2 * ε) G := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg g h)
    have hdiff_ge_one : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hdist_ge : 1 / (n : ℝ) ≤ dist (g i) (g j) := by
      dsimp [g]
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_real_pos]
      exact div_le_div_of_nonneg_right hdiff_ge_one hn_real_pos.le
    have h2ε_lt : ((2 * ε : ℝ≥0) : ℝ) < dist (g i) (g j) := by
      have h2ε_eq : ((2 * ε : ℝ≥0) : ℝ) = 2 / (3 * (n : ℝ)) := by
        dsimp [ε]
        push_cast
        ring
      rw [h2ε_eq]
      have hlt_frac : 2 / (3 * (n : ℝ)) < 1 / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hn_real_pos]
        linarith
      exact hlt_frac.trans_le hdist_ge
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h2ε_lt |>.trans_eq' (by simp)
  have hG_card : G.encard = n + 1 := by
    dsimp [G]
    rw [hg_inj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    push_cast
    rfl
  have hcov_ge : (n + 1 : ℕ∞) ≤ coveringNumber ε (Icc (0 : ℝ) 1) := by
    calc
      (n + 1 : ℕ∞) = G.encard := hG_card.symm
      _ ≤ packingNumber (2 * ε) (Icc (0 : ℝ) 1) := hG_sep.encard_le_packingNumber hG_sub
      _ ≤ externalCoveringNumber ε (Icc (0 : ℝ) 1) :=
          packingNumber_two_mul_le_externalCoveringNumber ε _
      _ ≤ coveringNumber ε (Icc (0 : ℝ) 1) := externalCoveringNumber_le_coveringNumber ε _
  have hupper := hC.2 hε_pos hε_le_one
  have hcomb : (((n + 1 : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
    exact (ENat.toENNReal_mono (by simpa using hcov_ge)).trans hupper
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  have hcomb_real : (n : ℝ) + 1 ≤ (C : ℝ) * (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (s : ℝ) := by
    have hε_inv : (ε⁻¹ : ℝ≥0) = 3 * (n : ℝ≥0) := inv_inv (3 * (n : ℝ≥0))
    rw [hε_inv, NNReal.mul_rpow] at hcomb
    push_cast at hcomb
    linarith
  have hn_gt := hN n hn_ge_N
  have hmul_gt :
      ((C : ℝ) * (3 : ℝ) ^ (s : ℝ)) * (n : ℝ) ^ (s : ℝ) <
        (n : ℝ) ^ (1 - (s : ℝ)) * (n : ℝ) ^ (s : ℝ) :=
    mul_lt_mul_of_pos_right hn_gt (Real.rpow_pos_of_pos hn_real_pos (s : ℝ))
  rw [← Real.rpow_add hn_real_pos, sub_add_cancel, Real.rpow_one] at hmul_gt
  linarith

/-- The upper box-counting dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$. -/
theorem upperBoxDim_Icc_zero_one : upperBoxDim (Icc (0 : ℝ) 1) = 1 := by
  have hle : upperBoxDim (Icc (0 : ℝ) 1) ≤ 1 := by
    simpa only [ENNReal.coe_one] using
      upperBoxDim_le_of_hasBoxScaling hasBoxScaling_two_one_Icc_zero_one
  exact le_antisymm hle one_le_upperBoxDim_Icc_zero_one

end ExactEvaluations

end Metric

end
