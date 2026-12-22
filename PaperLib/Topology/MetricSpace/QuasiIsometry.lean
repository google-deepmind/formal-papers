module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Topology.MetricSpace.Cover

/-!
# Quasi-Isometric Embeddings, Quasi-Isometries, and Coarse Equivalence

Quasi-isometries relax bi-Lipschitz equivalences by allowing bounded additive error at small scales
while preserving large-scale metric geometry. This module defines quasi-isometric embeddings
(`Metric.IsQuasiIsometricEmbedding`), rough isometric embeddings
(`Metric.IsRoughIsometricEmbedding`), quasi-isometries (`Metric.IsQuasiIsometry`), and
quasi-isometric equivalence (`Metric.IsQuasiIsometric`) on arbitrary pseudometric spaces.

We establish monotonicity and compositional closure, bridges from `BiLipschitzWith`, `Isometry`,
`IsometryEquiv`, and `Metric.IsCover`, existence of quasi-inverses, the unconditional equivalence
relation structure of `Metric.IsQuasiIsometric` (across empty and nonempty pseudometric spaces
alike), preservation of `BoundedSpace`, transfer of Gromov $\delta$-hyperbolicity along rough
isometric embeddings, and concrete positive and negative witnesses on $\mathbb{Z}$, $[0, 1]$, and
$\mathbb{R}$.

## Main declarations

- `Metric.IsQuasiIsometricEmbedding`: predicate asserting $1 \le L$, $0 \le C$, and
  $L^{-1}\,\mathrm{dist}(x, x') - C \le \mathrm{dist}(f(x), f(x')) \le L\,\mathrm{dist}(x, x') + C$
  for all $x, x' \in X$.
- `Metric.IsRoughIsometricEmbedding`: $(1, C)$-quasi-isometric embedding, characterized via
  $|\mathrm{dist}(f(x), f(x')) - \mathrm{dist}(x, x')| \le C$ in
  `Metric.isRoughIsometricEmbedding_iff_abs`.
- `Metric.IsQuasiIsometry`: $(L, C)$-quasi-isometric embedding whose range is $C$-quasi-dense
  (bridged to `Metric.IsCover` in `Metric.IsQuasiIsometry.isCover_range`).
- `Metric.IsQuasiIsometric`: existential coarse equivalence between pseudometric spaces, proved to
  be reflexive, symmetric, and transitive (`Metric.IsQuasiIsometric.refl`,
  `Metric.IsQuasiIsometric.symm`, `Metric.IsQuasiIsometric.trans`).
- `BiLipschitzWith.isQuasiIsometricEmbedding`, `Isometry.isRoughIsometricEmbedding_zero`,
  `Isometry.isQuasiIsometricEmbedding`, `IsometryEquiv.isQuasiIsometry`,
  `IsometryEquiv.isQuasiIsometric`: bridges from bi-Lipschitz and isometric maps.
- `Metric.IsQuasiIsometricEmbedding.comp`, `Metric.IsRoughIsometricEmbedding.comp`,
  `Metric.IsQuasiIsometry.comp`, `Metric.IsQuasiIsometry.exists_quasiInverse`: composition calculus
  and quasi-inverses with $(L, 3LC)$ distortion and $2LC$ displacement bound.
- `Metric.IsQuasiIsometry.boundedSpace_iff`, `Metric.IsQuasiIsometric.boundedSpace_iff`:
  boundedness invariance under quasi-isometries.
- `Metric.IsRoughIsometricEmbedding.isGromovHyperbolicWith`,
  `Metric.IsRoughIsometricEmbedding.isGromovHyperbolic`: pullback of Gromov hyperbolicity along
  rough isometric embeddings with constant $\delta + 2C$.
- `Metric.isQuasiIsometry_intCast_real`, `Metric.isQuasiIsometric_int_real`,
  `Int.instIsGromovHyperbolic`, `Metric.not_isQuasiIsometric_Icc_zero_one_real`,
  `Metric.not_isQuasiIsometricEmbedding_sq_real`: concrete integer-lattice and real-line witnesses.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Metric

/-! ### Definitions and Basic Simp / Cover Characterizations -/

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ between pseudometric spaces is an $(L, C)$-quasi-isometric embedding
($L, C \in \mathbb{R}$) if $1 \le L$, $0 \le C$, and
$L^{-1}\,\mathrm{dist}(x, x') - C \le \mathrm{dist}(f(x), f(x')) \le L\,\mathrm{dist}(x, x') + C$
for all $x, x' \in X$. -/
def IsQuasiIsometricEmbedding (L C : ℝ) (f : X → Y) : Prop :=
  1 ≤ L ∧ 0 ≤ C ∧
    ∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (f x) (f x') ∧
      dist (f x) (f x') ≤ L * dist x x' + C

/-- A map $f : X \to Y$ between pseudometric spaces is a $C$-rough isometric embedding
($C \in \mathbb{R}$) if it is a $(1, C)$-quasi-isometric embedding. -/
def IsRoughIsometricEmbedding (C : ℝ) (f : X → Y) : Prop :=
  IsQuasiIsometricEmbedding 1 C f

/-- A map $f : X \to Y$ between pseudometric spaces is an $(L, C)$-quasi-isometry
($L, C \in \mathbb{R}$) if it is an $(L, C)$-quasi-isometric embedding whose image is
$C$-quasi-dense in $Y$. -/
def IsQuasiIsometry (L C : ℝ) (f : X → Y) : Prop :=
  IsQuasiIsometricEmbedding L C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C

variable (X Y) in
/-- Two pseudometric spaces $X$ and $Y$ are quasi-isometric if there exist $L, C \in \mathbb{R}$
and an $(L, C)$-quasi-isometry $f : X \to Y$. -/
def IsQuasiIsometric : Prop :=
  ∃ (L C : ℝ) (f : X → Y), IsQuasiIsometry L C f

section BasicAPI

variable {L C : ℝ} {f : X → Y}

/-- Definitional unfolding of `Metric.IsQuasiIsometricEmbedding`. -/
theorem isQuasiIsometricEmbedding_def :
    IsQuasiIsometricEmbedding L C f =
      (1 ≤ L ∧ 0 ≤ C ∧
        ∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ L * dist x x' + C) :=
  rfl

/-- Logical characterization of `Metric.IsQuasiIsometricEmbedding`. -/
@[simp, grind =]
theorem isQuasiIsometricEmbedding_iff :
    IsQuasiIsometricEmbedding L C f ↔
      1 ≤ L ∧ 0 ≤ C ∧
        ∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ L * dist x x' + C :=
  Iff.rfl

/-- Definitional unfolding of `Metric.IsRoughIsometricEmbedding`. -/
theorem isRoughIsometricEmbedding_def :
    IsRoughIsometricEmbedding C f = IsQuasiIsometricEmbedding 1 C f :=
  rfl

/-- Logical characterization of `Metric.IsRoughIsometricEmbedding` as a $(1, C)$-quasi-isometric
embedding. -/
@[simp, grind =]
theorem isRoughIsometricEmbedding_iff :
    IsRoughIsometricEmbedding C f ↔ IsQuasiIsometricEmbedding 1 C f :=
  Iff.rfl

/-- Definitional unfolding of `Metric.IsQuasiIsometry`. -/
theorem isQuasiIsometry_def :
    IsQuasiIsometry L C f =
      (IsQuasiIsometricEmbedding L C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C) :=
  rfl

/-- Logical characterization of `Metric.IsQuasiIsometry`. -/
@[simp, grind =]
theorem isQuasiIsometry_iff :
    IsQuasiIsometry L C f ↔
      IsQuasiIsometricEmbedding L C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C :=
  Iff.rfl

variable (X Y) in
/-- Definitional unfolding of `Metric.IsQuasiIsometric`. -/
theorem isQuasiIsometric_def :
    IsQuasiIsometric X Y = ∃ (L C : ℝ) (f : X → Y), IsQuasiIsometry L C f :=
  rfl

/-- Logical characterization of `Metric.IsQuasiIsometric`. -/
@[simp, grind =]
theorem isQuasiIsometric_iff :
    IsQuasiIsometric X Y ↔ ∃ (L C : ℝ) (f : X → Y), IsQuasiIsometry L C f :=
  Iff.rfl

/-- Multiplicative constant lower bound $1 \le L$ of an $(L, C)$-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.one_le (hf : IsQuasiIsometricEmbedding L C f) : 1 ≤ L :=
  hf.1

/-- Strict positivity $0 < L$ of the multiplicative constant of an $(L, C)$-quasi-isometric
embedding. -/
theorem IsQuasiIsometricEmbedding.pos (hf : IsQuasiIsometricEmbedding L C f) : 0 < L :=
  zero_lt_one.trans_le hf.1

/-- Nonnegativity $0 \le C$ of the additive constant of an $(L, C)$-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.nonneg (hf : IsQuasiIsometricEmbedding L C f) : 0 ≤ C :=
  hf.2.1

/-- Pointwise lower distance bound of an $(L, C)$-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.le_dist (hf : IsQuasiIsometricEmbedding L C f) (x x' : X) :
    L⁻¹ * dist x x' - C ≤ dist (f x) (f x') :=
  (hf.2.2 x x').1

/-- Pointwise upper distance bound of an $(L, C)$-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.dist_le (hf : IsQuasiIsometricEmbedding L C f) (x x' : X) :
    dist (f x) (f x') ≤ L * dist x x' + C :=
  (hf.2.2 x x').2

/-- Views a $C$-rough isometric embedding as a $(1, C)$-quasi-isometric embedding. -/
theorem IsRoughIsometricEmbedding.isQuasiIsometricEmbedding
    (hf : IsRoughIsometricEmbedding C f) : IsQuasiIsometricEmbedding 1 C f :=
  hf

/-- Nonnegativity $0 \le C$ of the additive error of a $C$-rough isometric embedding. -/
theorem IsRoughIsometricEmbedding.nonneg (hf : IsRoughIsometricEmbedding C f) : 0 ≤ C :=
  hf.isQuasiIsometricEmbedding.nonneg

/-- Characterization of $C$-rough isometric embeddings via the absolute distance-distortion bound
$|\mathrm{dist}(f(x), f(x')) - \mathrm{dist}(x, x')| \le C$. -/
theorem isRoughIsometricEmbedding_iff_abs :
    IsRoughIsometricEmbedding C f ↔
      0 ≤ C ∧ ∀ x x' : X, |dist (f x) (f x') - dist x x'| ≤ C := by
  rw [isRoughIsometricEmbedding_iff, isQuasiIsometricEmbedding_iff]
  refine ⟨fun ⟨_, hC, h⟩ ↦ ⟨hC, fun x x' ↦ ?_⟩, fun ⟨hC, h⟩ ↦ ⟨le_rfl, hC, fun x x' ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := h x x'
    rw [inv_one, one_mul] at h₁
    rw [one_mul] at h₂
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (h x x')
    rw [inv_one, one_mul]
    exact ⟨by linarith, by linarith⟩

/-- Extracts the underlying $(L, C)$-quasi-isometric embedding from an $(L, C)$-quasi-isometry. -/
theorem IsQuasiIsometry.isQuasiIsometricEmbedding (hf : IsQuasiIsometry L C f) :
    IsQuasiIsometricEmbedding L C f :=
  hf.1

/-- Pointwise $C$-quasi-density witness for an $(L, C)$-quasi-isometry. -/
theorem IsQuasiIsometry.exists_dist_le (hf : IsQuasiIsometry L C f) (y : Y) :
    ∃ x : X, dist (f x) y ≤ C :=
  hf.2 y

/-- Every $(L, C)$-quasi-isometry witnesses `Metric.IsQuasiIsometric X Y`. -/
theorem IsQuasiIsometry.isQuasiIsometric (hf : IsQuasiIsometry L C f) : IsQuasiIsometric X Y :=
  ⟨L, C, f, hf⟩

/-- Bridge from the quasi-density of an $(L, C)$-quasi-isometry $f : X \to Y$ to `Metric.IsCover`:
`Set.range f` is a $C$-cover of `Set.univ`. -/
theorem IsQuasiIsometry.isCover_range (hf : IsQuasiIsometry L C f) :
    IsCover ⟨C, hf.isQuasiIsometricEmbedding.nonneg⟩ univ (range f) := by
  refine isCover_iff_subset_iUnion_closedBall.mpr fun y _ ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  refine mem_iUnion₂.mpr ⟨f x, mem_range_self x, ?_⟩
  rw [mem_closedBall, dist_comm]
  exact hx

end BasicAPI

end Definitions

/-! ### Calculus, Bridges, Quasi-Inverses, Equivalence Relation, and Boundedness -/

section Calculus

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Monotonicity of `Metric.IsQuasiIsometricEmbedding` in both the multiplicative constant $L$ and
the additive constant $C$. -/
theorem IsQuasiIsometricEmbedding.mono {L L' C C' : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (hL : L ≤ L') (hC : C ≤ C') :
    IsQuasiIsometricEmbedding L' C' f := by
  refine ⟨hf.one_le.trans hL, hf.nonneg.trans hC, fun x x' ↦ ?_⟩
  have hd : 0 ≤ dist x x' := dist_nonneg
  have hinv : L'⁻¹ ≤ L⁻¹ := inv_anti₀ hf.pos hL
  have hlo : L'⁻¹ * dist x x' ≤ L⁻¹ * dist x x' := mul_le_mul_of_nonneg_right hinv hd
  have hhi : L * dist x x' ≤ L' * dist x x' := mul_le_mul_of_nonneg_right hL hd
  exact ⟨by linarith [hf.le_dist x x'], by linarith [hf.dist_le x x']⟩

/-- Monotonicity of `Metric.IsRoughIsometricEmbedding` in the additive constant $C$. -/
theorem IsRoughIsometricEmbedding.mono {C C' : ℝ} {f : X → Y}
    (hf : IsRoughIsometricEmbedding C f) (hC : C ≤ C') :
    IsRoughIsometricEmbedding C' f :=
  hf.isQuasiIsometricEmbedding.mono le_rfl hC

/-- Monotonicity of `Metric.IsQuasiIsometry` in both constants $L$ and $C$. -/
theorem IsQuasiIsometry.mono {L L' C C' : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) (hL : L ≤ L') (hC : C ≤ C') :
    IsQuasiIsometry L' C' f :=
  ⟨hf.1.mono hL hC, fun y ↦
    let ⟨x, hx⟩ := hf.2 y
    ⟨x, hx.trans hC⟩⟩

/-- Every $(K_1, K_2)$-bi-Lipschitz map between pseudometric spaces is unconditionally a
$(\max(1, \max(K_1, K_2)), 0)$-quasi-isometric embedding (including when $K_1 = 0$ or $K_2 = 0$). -/
theorem _root_.BiLipschitzWith.isQuasiIsometricEmbedding {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) :
    IsQuasiIsometricEmbedding (max 1 (max (K₁ : ℝ) (K₂ : ℝ))) 0 f := by
  have hdist := biLipschitzWith_iff_dist.mp hf
  set L : ℝ := max 1 (max (K₁ : ℝ) (K₂ : ℝ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hK₁L : (K₁ : ℝ) ≤ L := (le_max_left (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right _ _)
  have hK₂L : (K₂ : ℝ) ≤ L := (le_max_right (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right _ _)
  refine ⟨hL1, le_rfl, fun x x' ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hdist x x'
  rw [sub_zero, add_zero]
  refine ⟨?_, h₂.trans (mul_le_mul_of_nonneg_right hK₂L dist_nonneg)⟩
  rcases eq_or_lt_of_le (K₁.coe_nonneg) with hK₁0 | hK₁pos
  · have hdx0 : dist x x' ≤ 0 := by simpa only [← hK₁0, zero_mul] using h₁
    have hdx_eq : dist x x' = 0 := le_antisymm hdx0 dist_nonneg
    rw [hdx_eq, mul_zero]
    exact dist_nonneg
  · have hinv : L⁻¹ ≤ (K₁ : ℝ)⁻¹ := inv_anti₀ hK₁pos hK₁L
    calc
      L⁻¹ * dist x x' ≤ (K₁ : ℝ)⁻¹ * dist x x' :=
        mul_le_mul_of_nonneg_right hinv dist_nonneg
      _ ≤ (K₁ : ℝ)⁻¹ * ((K₁ : ℝ) * dist (f x) (f x')) :=
        mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hK₁pos.le)
      _ = dist (f x) (f x') := inv_mul_cancel_left₀ hK₁pos.ne' _

/-- Every isometry between pseudometric spaces is a $0$-rough isometric embedding. -/
theorem _root_.Isometry.isRoughIsometricEmbedding_zero {f : X → Y} (hf : Isometry f) :
    IsRoughIsometricEmbedding 0 f :=
  isRoughIsometricEmbedding_iff_abs.mpr ⟨le_rfl, fun x x' ↦ by simp [hf.dist_eq x x']⟩

/-- Every isometry between pseudometric spaces is a $(1, 0)$-quasi-isometric embedding. -/
theorem _root_.Isometry.isQuasiIsometricEmbedding {f : X → Y} (hf : Isometry f) :
    IsQuasiIsometricEmbedding 1 0 f :=
  hf.isRoughIsometricEmbedding_zero

/-- Every isometric equivalence between pseudometric spaces is a $(1, 0)$-quasi-isometry. -/
theorem _root_.IsometryEquiv.isQuasiIsometry (e : X ≃ᵢ Y) :
    IsQuasiIsometry 1 0 e :=
  ⟨e.isometry.isQuasiIsometricEmbedding, fun y ↦ ⟨e.symm y, by simp⟩⟩

/-- Every isometric equivalence between pseudometric spaces witnesses `Metric.IsQuasiIsometric`. -/
theorem _root_.IsometryEquiv.isQuasiIsometric (e : X ≃ᵢ Y) :
    IsQuasiIsometric X Y :=
  e.isQuasiIsometry.isQuasiIsometric

/-- Composition of quasi-isometric embeddings: if $f : X \to Y$ is an $(L_1, C_1)$-quasi-isometric
embedding and $g : Y \to Z$ is an $(L_2, C_2)$-quasi-isometric embedding, then $g \circ f$ is an
$(L_1 L_2, L_2 C_1 + C_2)$-quasi-isometric embedding. -/
protected theorem IsQuasiIsometricEmbedding.comp {L₁ C₁ L₂ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsQuasiIsometricEmbedding L₂ C₂ g) (hf : IsQuasiIsometricEmbedding L₁ C₁ f) :
    IsQuasiIsometricEmbedding (L₁ * L₂) (L₂ * C₁ + C₂) (g ∘ f) := by
  have hL₁ : 1 ≤ L₁ := hf.one_le
  have hL₂ : 1 ≤ L₂ := hg.one_le
  have hC₁ : 0 ≤ C₁ := hf.nonneg
  have hC₂ : 0 ≤ C₂ := hg.nonneg
  have hL₂_pos : 0 < L₂ := hg.pos
  have hL₂_inv_le : L₂⁻¹ ≤ L₂ := (inv_le_one_of_one_le₀ hL₂).trans hL₂
  refine ⟨one_le_mul_of_one_le_of_one_le hL₁ hL₂, by positivity, fun x x' ↦ ?_⟩
  simp only [Function.comp_apply]
  constructor
  · have hg_lo := hg.le_dist (f x) (f x')
    have hf_lo := hf.le_dist x x'
    have hmul : L₂⁻¹ * (L₁⁻¹ * dist x x' - C₁) ≤ L₂⁻¹ * dist (f x) (f x') :=
      mul_le_mul_of_nonneg_left hf_lo (inv_nonneg.mpr hL₂_pos.le)
    have hC_step : L₂⁻¹ * C₁ ≤ L₂ * C₁ := mul_le_mul_of_nonneg_right hL₂_inv_le hC₁
    have hinv_mul : (L₁ * L₂)⁻¹ * dist x x' = L₂⁻¹ * (L₁⁻¹ * dist x x') := by
      rw [mul_inv_rev, mul_assoc]
    linarith
  · have hg_hi := hg.dist_le (f x) (f x')
    have hf_hi := hf.dist_le x x'
    have hmul : L₂ * dist (f x) (f x') ≤ L₂ * (L₁ * dist x x' + C₁) :=
      mul_le_mul_of_nonneg_left hf_hi hL₂_pos.le
    linarith

/-- Composition of rough isometric embeddings: if $f : X \to Y$ is a $C_1$-rough isometric
embedding and $g : Y \to Z$ is a $C_2$-rough isometric embedding, then $g \circ f$ is a
$(C_1 + C_2)$-rough isometric embedding. -/
protected theorem IsRoughIsometricEmbedding.comp {C₁ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsRoughIsometricEmbedding C₂ g) (hf : IsRoughIsometricEmbedding C₁ f) :
    IsRoughIsometricEmbedding (C₁ + C₂) (g ∘ f) := by
  simpa only [isRoughIsometricEmbedding_iff, one_mul] using
    hg.isQuasiIsometricEmbedding.comp hf.isQuasiIsometricEmbedding

/-- Composition of quasi-isometries: if $f : X \to Y$ is an $(L_1, C_1)$-quasi-isometry and
$g : Y \to Z$ is an $(L_2, C_2)$-quasi-isometry, then $g \circ f$ is an
$(L_1 L_2, L_2 C_1 + 2 C_2)$-quasi-isometry. -/
protected theorem IsQuasiIsometry.comp {L₁ C₁ L₂ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsQuasiIsometry L₂ C₂ g) (hf : IsQuasiIsometry L₁ C₁ f) :
    IsQuasiIsometry (L₁ * L₂) (L₂ * C₁ + 2 * C₂) (g ∘ f) := by
  have hC₂ : 0 ≤ C₂ := hg.1.nonneg
  have hL₂_pos : 0 < L₂ := hg.1.pos
  refine ⟨(hg.1.comp hf.1).mono le_rfl (by linarith), fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hg.exists_dist_le z
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  refine ⟨x, ?_⟩
  simp only [Function.comp_apply]
  have htri : dist (g (f x)) z ≤ dist (g (f x)) (g y) + dist (g y) z := dist_triangle _ _ _
  have hgf : dist (g (f x)) (g y) ≤ L₂ * dist (f x) y + C₂ := hg.1.dist_le (f x) y
  have hmul : L₂ * dist (f x) y ≤ L₂ * C₁ := mul_le_mul_of_nonneg_left hx hL₂_pos.le
  linarith

/-- Existence of a quasi-inverse for any $(L, C)$-quasi-isometry $f : X \to Y$: there exists a map
$g : Y \to X$ that is an $(L, 3LC)$-quasi-isometry and satisfies
$\mathrm{dist}(f(g(y)), y) \le C$ for all $y \in Y$ and
$\mathrm{dist}(g(f(x)), x) \le 2LC$ for all $x \in X$. -/
theorem IsQuasiIsometry.exists_quasiInverse {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) :
    ∃ g : Y → X, IsQuasiIsometry L (3 * L * C) g ∧
      (∀ y : Y, dist (f (g y)) y ≤ C) ∧
      (∀ x : X, dist (g (f x)) x ≤ 2 * L * C) := by
  classical
  let g : Y → X := fun y ↦ Classical.choose (hf.exists_dist_le y)
  have hfg : ∀ y : Y, dist (f (g y)) y ≤ C :=
    fun y ↦ Classical.choose_spec (hf.exists_dist_le y)
  have hL1 : 1 ≤ L := hf.1.one_le
  have hLpos : 0 < L := hf.1.pos
  have hC0 : 0 ≤ C := hf.1.nonneg
  have hgf : ∀ x : X, dist (g (f x)) x ≤ 2 * L * C := fun x ↦ by
    have h₁ := hf.1.le_dist (g (f x)) x
    have h₂ := hfg (f x)
    have h₃ : L⁻¹ * dist (g (f x)) x ≤ 2 * C := by linarith
    have hmul : L * (L⁻¹ * dist (g (f x)) x) ≤ L * (2 * C) :=
      mul_le_mul_of_nonneg_left h₃ hLpos.le
    rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
    linarith
  refine ⟨g, ⟨⟨hL1, by positivity, fun y y' ↦ ?_⟩, fun x ↦ ?_⟩, hfg, hgf⟩
  · have htri₁ : dist (f (g y)) (f (g y')) ≤ dist y y' + 2 * C := by
      have ht := dist_triangle4 (f (g y)) y y' (f (g y'))
      have hy' : dist y' (f (g y')) ≤ C := by rw [dist_comm]; exact hfg y'
      linarith [hfg y]
    have htri₂ : dist y y' ≤ dist (f (g y)) (f (g y')) + 2 * C := by
      have ht := dist_triangle4 y (f (g y)) (f (g y')) y'
      have hy : dist y (f (g y)) ≤ C := by rw [dist_comm]; exact hfg y
      linarith [hfg y']
    constructor
    · have hhi := hf.1.dist_le (g y) (g y')
      have hstep : dist y y' - 3 * C ≤ L * dist (g y) (g y') := by linarith
      have hmul : L⁻¹ * (dist y y' - 3 * C) ≤ L⁻¹ * (L * dist (g y) (g y')) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hLpos.le)
      rw [inv_mul_cancel_left₀ hLpos.ne'] at hmul
      have hinv_le : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL1).trans hL1
      have hC_le : 3 * L⁻¹ * C ≤ 3 * L * C := by nlinarith
      linarith
    · have hlo := hf.1.le_dist (g y) (g y')
      have hstep : L⁻¹ * dist (g y) (g y') ≤ dist y y' + 3 * C := by linarith
      have hmul : L * (L⁻¹ * dist (g y) (g y')) ≤ L * (dist y y' + 3 * C) :=
        mul_le_mul_of_nonneg_left hstep hLpos.le
      rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
      linarith
  · refine ⟨f x, (hgf x).trans ?_⟩
    nlinarith

variable (X) in
/-- Quasi-isometric equivalence is reflexive on all pseudometric spaces. -/
theorem IsQuasiIsometric.refl : IsQuasiIsometric X X :=
  (IsometryEquiv.refl X).isQuasiIsometric

/-- Quasi-isometric equivalence is symmetric on all pseudometric spaces (empty or nonempty). -/
theorem IsQuasiIsometric.symm (h : IsQuasiIsometric X Y) : IsQuasiIsometric Y X := by
  obtain ⟨L, C, f, hf⟩ := h
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact hg.isQuasiIsometric

/-- Quasi-isometric equivalence is transitive on all pseudometric spaces. -/
theorem IsQuasiIsometric.trans (hXY : IsQuasiIsometric X Y) (hYZ : IsQuasiIsometric Y Z) :
    IsQuasiIsometric X Z := by
  obtain ⟨L₁, C₁, f, hf⟩ := hXY
  obtain ⟨L₂, C₂, g, hg⟩ := hYZ
  exact (hg.comp hf).isQuasiIsometric

/-- A quasi-isometric embedding into a bounded pseudometric space forces the domain to be
bounded. -/
theorem IsQuasiIsometricEmbedding.boundedSpace {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) [BoundedSpace Y] : BoundedSpace X := by
  obtain ⟨D, hD⟩ := boundedSpace_iff.mp ‹BoundedSpace Y›
  refine boundedSpace_iff.mpr ⟨L * (D + C), fun x x' ↦ ?_⟩
  have hlo : L⁻¹ * dist x x' - C ≤ D := (hf.le_dist x x').trans (hD (f x) (f x'))
  have hstep : L⁻¹ * dist x x' ≤ D + C := by linarith
  have hLpos : 0 < L := hf.pos
  have hmul : L * (L⁻¹ * dist x x') ≤ L * (D + C) :=
    mul_le_mul_of_nonneg_left hstep hLpos.le
  rwa [mul_inv_cancel_left₀ hLpos.ne'] at hmul

/-- An $(L, C)$-quasi-isometry preserves boundedness in both directions. -/
theorem IsQuasiIsometry.boundedSpace_iff {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) : BoundedSpace X ↔ BoundedSpace Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ hf.isQuasiIsometricEmbedding.boundedSpace⟩
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact hg.isQuasiIsometricEmbedding.boundedSpace

/-- Quasi-isometric pseudometric spaces are simultaneously bounded or unbounded. -/
theorem IsQuasiIsometric.boundedSpace_iff (h : IsQuasiIsometric X Y) :
    BoundedSpace X ↔ BoundedSpace Y := by
  obtain ⟨L, C, f, hf⟩ := h
  exact hf.boundedSpace_iff

end Calculus

/-! ### Rough-Isometry Hyperbolicity Transfer and Concrete Witnesses -/

section HyperbolicityAndWitnesses

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of quantitative Gromov $\delta$-hyperbolicity along a $C$-rough isometric embedding:
if $f : X \to Y$ is a $C$-rough isometric embedding and $Y$ is $\delta$-hyperbolic, then $X$ is
$(\delta + 2C)$-hyperbolic. -/
theorem IsRoughIsometricEmbedding.isGromovHyperbolicWith {C δ : ℝ} {f : X → Y}
    (hf : IsRoughIsometricEmbedding C f) (hY : IsGromovHyperbolicWith δ Y) :
    IsGromovHyperbolicWith (δ + 2 * C) X := by
  obtain ⟨hδ, hfp⟩ := isGromovHyperbolicWith_iff_four_point.mp hY
  obtain ⟨hC, habs⟩ := isRoughIsometricEmbedding_iff_abs.mp hf
  refine isGromovHyperbolicWith_iff_four_point.mpr ⟨by linarith, fun x y z w ↦ ?_⟩
  have hxy : dist x y ≤ dist (f x) (f y) + C := by
    linarith [(abs_sub_le_iff.mp (habs x y)).2]
  have hzw : dist z w ≤ dist (f z) (f w) + C := by
    linarith [(abs_sub_le_iff.mp (habs z w)).2]
  have hxz : dist (f x) (f z) ≤ dist x z + C := by
    linarith [(abs_sub_le_iff.mp (habs x z)).1]
  have hyw : dist (f y) (f w) ≤ dist y w + C := by
    linarith [(abs_sub_le_iff.mp (habs y w)).1]
  have hxw : dist (f x) (f w) ≤ dist x w + C := by
    linarith [(abs_sub_le_iff.mp (habs x w)).1]
  have hyz : dist (f y) (f z) ≤ dist y z + C := by
    linarith [(abs_sub_le_iff.mp (habs y z)).1]
  have hYfp := hfp (f x) (f y) (f z) (f w)
  have hmax :
      max (dist (f x) (f z) + dist (f y) (f w)) (dist (f x) (f w) + dist (f y) (f z)) ≤
        max (dist x z + dist y w) (dist x w + dist y z) + 2 * C := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith) (by linarith)
  linarith

/-- Pullback of qualitative Gromov hyperbolicity along a rough isometric embedding. -/
theorem IsRoughIsometricEmbedding.isGromovHyperbolic [hY : IsGromovHyperbolic Y] {C : ℝ}
    {f : X → Y} (hf : IsRoughIsometricEmbedding C f) : IsGromovHyperbolic X := by
  obtain ⟨δ, hδ⟩ := (isGromovHyperbolic_iff Y).mp hY
  exact (hf.isGromovHyperbolicWith hδ).isGromovHyperbolic

/-- Positive witness: the canonical inclusion $\mathbb{Z} \hookrightarrow \mathbb{R}$ is a
$(1, 1)$-quasi-isometry. -/
theorem isQuasiIsometry_intCast_real : IsQuasiIsometry 1 1 ((↑) : ℤ → ℝ) := by
  have hisom : Isometry ((↑) : ℤ → ℝ) := Isometry.of_dist_eq fun m n ↦ by
    simp only [Int.dist_eq, Real.dist_eq]
  refine ⟨hisom.isQuasiIsometricEmbedding.mono le_rfl zero_le_one, fun y ↦ ⟨⌊y⌋, ?_⟩⟩
  have hlo : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hhi : y ≤ (⌊y⌋ : ℝ) + 1 := (Int.lt_floor_add_one y).le
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- The integer lattice $\mathbb{Z}$ and the real line $\mathbb{R}$ are quasi-isometric. -/
theorem isQuasiIsometric_int_real : IsQuasiIsometric ℤ ℝ :=
  isQuasiIsometry_intCast_real.isQuasiIsometric

/-- The integer lattice $\mathbb{Z}$ with its standard metric is Gromov hyperbolic. -/
instance _root_.Int.instIsGromovHyperbolic : IsGromovHyperbolic ℤ :=
  IsRoughIsometricEmbedding.isGromovHyperbolic
    isQuasiIsometry_intCast_real.isQuasiIsometricEmbedding

/-- Negative coarse witness: the compact unit interval $[0, 1]$ and $\mathbb{R}$ are not
quasi-isometric. -/
theorem not_isQuasiIsometric_Icc_zero_one_real :
    ¬ IsQuasiIsometric (Icc (0 : ℝ) 1) ℝ := by
  intro h
  have hIcc : BoundedSpace (Icc (0 : ℝ) 1) :=
    boundedSpace_iff.mpr ⟨1, fun a b ↦ by
      rw [Subtype.dist_eq]
      simpa only [sub_zero] using Real.dist_le_of_mem_Icc a.property b.property⟩
  have hR : BoundedSpace ℝ := h.boundedSpace_iff.mp hIcc
  obtain ⟨C, hC⟩ := boundedSpace_iff.mp hR
  have hpos : 0 < |C| + 1 := by positivity
  have hdist : dist (|C| + 1 : ℝ) 0 ≤ C := hC (|C| + 1) 0
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
  linarith [le_abs_self C]

/-- Negative nonlinear witness: the squaring map $x \mapsto x^2$ on $\mathbb{R}$ is not an
$(L, C)$-quasi-isometric embedding for any $L, C \in \mathbb{R}$. -/
theorem not_isQuasiIsometricEmbedding_sq_real (L C : ℝ) :
    ¬ IsQuasiIsometricEmbedding L C (fun x : ℝ ↦ x ^ 2) := by
  intro hf
  have hL : 1 ≤ L := hf.one_le
  have hC : 0 ≤ C := hf.nonneg
  let x : ℝ := L + C + 1
  have hx_pos : 0 < x := by linarith
  have hhi := hf.dist_le x 0
  have hdx : dist x 0 = x := by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
  have hdx2 : dist (x ^ 2) ((0 : ℝ) ^ 2) = x ^ 2 := by
    rw [Real.dist_eq, zero_pow two_ne_zero, sub_zero, abs_of_pos (pow_pos hx_pos 2)]
  rw [hdx, hdx2] at hhi
  nlinarith

end HyperbolicityAndWitnesses

end Metric

end
