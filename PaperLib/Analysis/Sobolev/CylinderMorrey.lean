module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Supercritical Cylinder Sobolev–Morrey Compactness and Diagonal Uniform Convergence

Under standard Lean axioms, this module develops bounded Lipschitz geometry and supercritical
Sobolev–Morrey compactness on truncated Euclidean cylinders
$\Omega \times (-M, M) \subset \mathbb{R}^n \times \mathbb{R}$ in
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`:

1. **Product cylinders and swap isometry**: `MeasureTheory.truncatedCylinderSet`,
   `MeasureTheory.cylinderOpen`, and the volume-preserving linear isometry
   `MeasureTheory.cylinderSwapLIE`.
2. **Uniform Lipschitz regularity of truncated cylinders**:
   `MeasureTheory.exists_isLipschitzDomainWith_cylinder` across side boundary points, flat
   top/bottom interiors, and rotated $45^\circ$ corner charts.
3. **Supercritical compact Morrey embedding and weak/diagonal uniform convergence**: for
   $r > n + 1$, `MeasureTheory.exists_compact_cylinderBoundedContCLM`, continuous-representative
   uniqueness, weak-to-uniform convergence, reflexive $W^{1,r}$ closure, simultaneous diagonal
   extraction across all $M > 0$, $C^1$ cylinder membership, and unit-ball witnesses on
   $B(0, 1) \subset \mathbb{R}^3$.

## Main declarations

* `MeasureTheory.truncatedCylinderSet`, `MeasureTheory.cylinderOpen`,
  `MeasureTheory.toLp_mem_cylinderOpen`, `MeasureTheory.cylinderSwapLIE`,
  `MeasureTheory.measurePreserving_cylinderSwapLIE`.
* `MeasureTheory.exists_isLipschitzDomainWith_cylinder`,
  `MeasureTheory.exists_isLipschitzDomainWith_cylinder_ball3`.
* `MeasureTheory.exists_compact_cylinderBoundedContCLM`,
  `MeasureTheory.cylinderBoundedCont_apply_eq_of_continuousOn`,
  `MeasureTheory.tendstoUniformlyOn_of_weak_w1p_cylinder`,
  `MeasureTheory.exists_w1p_cylinder_of_tendstoUniformlyOn`,
  `MeasureTheory.exists_subseq_tendstoUniformlyOn_all_cylinders`,
  `MeasureTheory.exists_w1p_cylinder_of_contDiff`,
  `MeasureTheory.exists_compact_cylinderBoundedContCLM_ball3`.

## References

* Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
  Superlinear-subcritical Controls*, arXiv:2408.09586 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Truncated Product Cylinders and Coordinate-Swap Isometry -/

section CylinderDomain

variable {n : ℕ}

/-- The truncated open-height cylinder $\Omega \times (-M, M)$ inside the $\ell^2$ Euclidean product
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
def truncatedCylinderSet (Ω : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
  {z | z.fst ∈ Ω ∧ z.snd ∈ Set.Ioo (-M) M}

/-- Definitional unfolding of `truncatedCylinderSet`. -/
theorem truncatedCylinderSet_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    truncatedCylinderSet Ω M = {z | z.fst ∈ Ω ∧ z.snd ∈ Set.Ioo (-M) M} := by rfl

@[simp, grind =] theorem mem_truncatedCylinderSet {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} :
    z ∈ truncatedCylinderSet Ω M ↔ z.fst ∈ Ω ∧ z.snd ∈ Set.Ioo (-M) M := by rfl

/-- If $\Omega \subseteq \mathbb{R}^n$ is open, then $\Omega \times (-M, M)$ is open. -/
theorem isOpen_truncatedCylinderSet {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (M : ℝ) : IsOpen (truncatedCylinderSet Ω M) :=
  (hΩ.preimage (WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n)) ℝ).fst).inter
    (isOpen_Ioo.preimage (WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n)) ℝ).snd)

/-- If $\Omega \subseteq \mathbb{R}^n$ is bounded, then $\Omega \times (-M, M)$ is bounded. -/
theorem isBounded_truncatedCylinderSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded Ω) (M : ℝ) : IsBounded (truncatedCylinderSet Ω M) :=
  (WithLp.prod_antilipschitzWith_ofLp 2 (EuclideanSpace ℝ (Fin n)) ℝ).isBounded_preimage
    (hΩ.prod (isBounded_Ioo (-M) M))

/-- If $\Omega$ is nonempty and $M > 0$, then $\Omega \times (-M, M)$ is nonempty. -/
theorem nonempty_truncatedCylinderSet {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hΩ : Ω.Nonempty) (hM : 0 < M) : (truncatedCylinderSet Ω M).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  exact ⟨WithLp.toLp 2 (x₀, 0), by simp [hx₀, hM]⟩

/-- If $\Omega \subseteq \mathbb{R}^n$ is open and nonempty and $M > 0$, then
$\Omega \times (-M, M)$ has strictly positive Lebesgue volume. -/
theorem measure_truncatedCylinderSet_pos {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hM : 0 < M) :
    0 < volume (truncatedCylinderSet Ω M) :=
  (isOpen_truncatedCylinderSet hΩ M).measure_pos volume (nonempty_truncatedCylinderSet hne hM)

/-- Bundled open truncated cylinder $\Omega \times (-M, M)$ for $\Omega \subseteq \mathbb{R}^n$. -/
def cylinderOpen (Ω : Opens (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    Opens (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
  ⟨truncatedCylinderSet (Ω : Set _) M, isOpen_truncatedCylinderSet Ω.isOpen M⟩

/-- Definitional unfolding of `cylinderOpen`. -/
theorem cylinderOpen_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    cylinderOpen Ω M =
      ⟨truncatedCylinderSet (Ω : Set _) M, isOpen_truncatedCylinderSet Ω.isOpen M⟩ := by rfl

@[simp, grind =] theorem coe_cylinderOpen (Ω : Opens (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    (cylinderOpen Ω M : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) =
      truncatedCylinderSet (Ω : Set _) M := by rfl

@[simp, grind =] theorem mem_cylinderOpen {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} :
    z ∈ cylinderOpen Ω M ↔ z.fst ∈ Ω ∧ z.snd ∈ Set.Ioo (-M) M := by rfl

/-- Explicit pair membership in `cylinderOpen Ω M`. -/
theorem toLp_mem_cylinderOpen {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ Set.Ioo (-M) M) :
    WithLp.toLp 2 (x, t) ∈ cylinderOpen Ω M := by simp [hx, ht]

/-- Canonical linear isometry equivalence swapping $(x, t) \in \mathbb{R}^n \times \mathbb{R}$ to
$(t, x) \in \mathbb{R} \times \mathbb{R}^n$ in the $\ell^2$ product metric. -/
def cylinderSwapLIE (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst)
  invFun w := WithLp.toLp 2 (w.snd, w.fst)
  left_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv w := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' z₁ z₂ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c z := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

/-- Definitional unfolding of `cylinderSwapLIE`. -/
theorem cylinderSwapLIE_def (n : ℕ) (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    cylinderSwapLIE n z = WithLp.toLp 2 (z.snd, z.fst) := by rfl

@[simp, grind =] theorem fst_cylinderSwapLIE (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cylinderSwapLIE n z).fst = z.snd := by simp [cylinderSwapLIE]

@[simp, grind =] theorem snd_cylinderSwapLIE (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    (cylinderSwapLIE n z).snd = z.fst := by simp [cylinderSwapLIE]

@[simp, grind =] theorem cylinderSwapLIE_symm_apply
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (cylinderSwapLIE n).symm w = WithLp.toLp 2 (w.snd, w.fst) := by rfl

/-- The coordinate-swap equivalence `cylinderSwapLIE n` preserves Lebesgue volume. -/
theorem measurePreserving_cylinderSwapLIE (n : ℕ) :
    MeasurePreserving (cylinderSwapLIE n) volume volume :=
  (cylinderSwapLIE n).measurePreserving

end CylinderDomain

/-! ### 2. Bounded Lipschitz Regularity of $\Omega \times (-M, M)$ -/

section CylinderLipschitz

variable {n : ℕ}

private lemma toLp_fst_snd_eq {A B : Type*} (z : WithLp 2 (A × B)) :
    WithLp.toLp 2 (z.fst, z.snd) = z := by
  apply WithLp.ofLp_injective 2; ext <;> rfl

/-- Linear involution negating the normal coordinate in `WithLp 2 (ℝ × E)`. -/
private def negFstLIE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) where
  toFun w := WithLp.toLp 2 (-w.fst, w.snd)
  invFun w := WithLp.toLp 2 (-w.fst, w.snd)
  left_inv w := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv w := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' w₁ w₂ := by apply WithLp.ofLp_injective 2; ext <;> simp [add_comm]
  map_smul' c w := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- Orthogonal coordinate rearrangement for side frontier points of $(-M, M) \times \Omega$. -/
private def sideChartLIE (hn : 0 < n)
    (R₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun w :=
    let e₀ := PDE.euclideanSplitEquiv hn
    WithLp.toLp 2 ((R₀ w.snd).fst, e₀.symm (WithLp.toLp 2 (w.fst, (R₀ w.snd).snd)))
  invFun u :=
    let e₀ := PDE.euclideanSplitEquiv hn
    WithLp.toLp 2 ((e₀ u.snd).fst, R₀.symm (WithLp.toLp 2 (u.fst, (e₀ u.snd).snd)))
  left_inv w := by
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.apply_symm_apply,
      toLp_fst_snd_eq, LinearIsometryEquiv.symm_apply_apply]
  right_inv u := by
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.apply_symm_apply,
      toLp_fst_snd_eq, LinearIsometryEquiv.symm_apply_apply]
  map_add' w₁ w₂ := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.mk_add_mk]
    refine Prod.ext (by simp [map_add]) ?_
    dsimp only; rw [← map_add]; congr 1; apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp]; ext <;> simp
  map_smul' c w := by
    apply WithLp.ofLp_injective 2
    rw [RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_mk]
    refine Prod.ext (by simp [map_smul]) ?_
    dsimp only; rw [← map_smul]; congr 1; apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp]; ext <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [← R₀.norm_map w.snd, WithLp.prod_norm_sq_eq_of_L2]; ring

private lemma sideChartLIE_symm_apply (hn : 0 < n)
    (R₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (sideChartLIE hn R₀).symm u = WithLp.toLp 2
      ((PDE.euclideanSplitEquiv hn u.snd).fst,
        R₀.symm (WithLp.toLp 2 (u.fst, (PDE.euclideanSplitEquiv hn u.snd).snd))) := rfl

private lemma rot45_inv_identities (a b : ℝ) :
    ((a + b) / Real.sqrt 2 + (a - b) / Real.sqrt 2) / Real.sqrt 2 = a ∧
      ((a + b) / Real.sqrt 2 - (a - b) / Real.sqrt 2) / Real.sqrt 2 = b := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : (a + b) / Real.sqrt 2 + (a - b) / Real.sqrt 2 = 2 * a / Real.sqrt 2 := by ring
  have h2 : (a + b) / Real.sqrt 2 - (a - b) / Real.sqrt 2 = 2 * b / Real.sqrt 2 := by ring
  rw [h1, h2, div_div, div_div, hsq2]; exact ⟨by ring, by ring⟩

/-- Orthogonal $45^\circ$-rotated coordinate map for top/bottom corner points of
$(-M, M) \times \Omega$ ($\sigma^2 = 1$). -/
private def cornerChartLIE (hn : 0 < n)
    (R₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun w :=
    let e₀ := PDE.euclideanSplitEquiv hn
    let y := R₀ w.snd
    WithLp.toLp 2 ((y.fst + σ * w.fst) / Real.sqrt 2,
      e₀.symm (WithLp.toLp 2 ((y.fst - σ * w.fst) / Real.sqrt 2, y.snd)))
  invFun u :=
    let eu := PDE.euclideanSplitEquiv hn u.snd
    WithLp.toLp 2 (σ * ((u.fst - eu.fst) / Real.sqrt 2),
      R₀.symm (WithLp.toLp 2 ((u.fst + eu.fst) / Real.sqrt 2, eu.snd)))
  left_inv w := by
    obtain ⟨hid₁, hid₂⟩ := rot45_inv_identities (R₀ w.snd).fst (σ * w.fst)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.apply_symm_apply, hid₁, hid₂,
      toLp_fst_snd_eq, LinearIsometryEquiv.symm_apply_apply]
    have hmul : σ * (σ * w.fst) = w.fst := by linear_combination w.fst * hσ
    rw [hmul, toLp_fst_snd_eq]
  right_inv u := by
    obtain ⟨hid₁, hid₂⟩ := rot45_inv_identities u.fst (PDE.euclideanSplitEquiv hn u.snd).fst
    have hmul : σ * (σ * ((u.fst - (PDE.euclideanSplitEquiv hn u.snd).fst) / Real.sqrt 2)) =
        (u.fst - (PDE.euclideanSplitEquiv hn u.snd).fst) / Real.sqrt 2 := by
      linear_combination ((u.fst - (PDE.euclideanSplitEquiv hn u.snd).fst) / Real.sqrt 2) * hσ
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.apply_symm_apply, hmul,
      hid₁, hid₂, toLp_fst_snd_eq, LinearIsometryEquiv.symm_apply_apply]
  map_add' w₁ w₂ := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.mk_add_mk]
    refine Prod.ext (by dsimp only; simp only [WithLp.add_fst, WithLp.add_snd, map_add]; ring) ?_
    dsimp only; rw [← map_add]; congr 1; apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.mk_add_mk]
    exact Prod.ext (by dsimp only; simp only [WithLp.add_fst, WithLp.add_snd, map_add]; ring)
      (by simp [map_add])
  map_smul' c w := by
    apply WithLp.ofLp_injective 2
    rw [RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_mk]
    refine Prod.ext
      (by dsimp only; simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_eq_mul]; ring) ?_
    dsimp only; rw [← map_smul]; congr 1; apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_mk]
    exact Prod.ext
      (by dsimp only; simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_eq_mul]; ring)
      (by simp [map_smul])
  norm_map' w := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
      div_pow, hsq2]
    rw [← R₀.norm_map w.snd, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    linear_combination w.fst ^ 2 * hσ

private lemma cornerChartLIE_symm_apply (hn : 0 < n)
    (R₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (σ : ℝ) (hσ : σ ^ 2 = 1) (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (cornerChartLIE hn R₀ σ hσ).symm u = WithLp.toLp 2
      (σ * ((u.fst - (PDE.euclideanSplitEquiv hn u.snd).fst) / Real.sqrt 2),
        R₀.symm (WithLp.toLp 2 ((u.fst + (PDE.euclideanSplitEquiv hn u.snd).fst) / Real.sqrt 2,
          (PDE.euclideanSplitEquiv hn u.snd).snd))) := rfl

/-- Local chart extraction on $\Omega \subset \mathbb{R}^n$ at $x_0 \in \partial\Omega$. -/
private lemma exists_linearChart_of_mem_frontier (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {L₀ : ℝ≥0}
    (hΩ₀ : (PDE.euclideanSplitEquiv hn '' Ω).IsLipschitzDomainWith L₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (R₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a₀ b₀ : ℝ),
      0 < a₀ ∧ 0 < b₀ ∧ φ 0 = 0 ∧ LipschitzWith L₀ φ ∧
      ∀ u ∈ normalCylinder a₀ b₀, x₀ + R₀.symm u ∈ Ω ↔ φ u.snd < u.fst := by
  let e₀ := PDE.euclideanSplitEquiv hn
  have hx₀' : e₀ x₀ ∈ frontier (e₀ '' Ω) := by
    rw [← e₀.coe_toHomeomorph, ← e₀.toHomeomorph.image_frontier, e₀.coe_toHomeomorph]
    exact mem_image_of_mem _ hx₀
  have hAt := ((Set.isLipschitzDomainWith_iff _ L₀).mp hΩ₀).2 _ hx₀'
  obtain ⟨c₀, φ, a₀, b₀, hc₀_zero, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hAt
  obtain ⟨ha₀, hb₀, hφ0, hφ_lip, hmem⟩ := (Set.isLipschitzChartWith_iff ..).mp hchart
  let c : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    e₀.toAffineIsometryEquiv.trans c₀
  have hc_zero : c x₀ = 0 := by simpa [c] using hc₀_zero
  let R₀ := c.linearIsometryEquiv
  have hc_symm : ∀ u, c.symm u = x₀ + R₀.symm u := fun u ↦
    c.symm_apply_eq.mpr
      (by simpa [R₀, hc_zero, vadd_eq_add, add_comm] using (c.map_vadd x₀ (R₀.symm u)).symm)
  refine ⟨R₀, φ, a₀, b₀, ha₀, hb₀, hφ0, hφ_lip, fun u hu ↦ ?_⟩
  have hec : e₀ (c.symm u) = c₀.symm u := e₀.apply_symm_apply (c₀.symm u)
  rw [← hc_symm u, ← e₀.injective.mem_set_image, hec]
  exact hmem u hu

private lemma mem_swapped_truncatedCylinderSet {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} :
    q ∈ cylinderSwapLIE n '' truncatedCylinderSet Ω M ↔ q.fst ∈ Ioo (-M) M ∧ q.snd ∈ Ω :=
  ⟨fun ⟨_, hz, h⟩ ↦ h ▸ ⟨hz.2, hz.1⟩, fun ⟨h1, h2⟩ ↦ ⟨WithLp.toLp 2 (q.snd, q.fst),
    by simp [h1, h2], by apply WithLp.ofLp_injective 2; ext <;> simp [cylinderSwapLIE_def]⟩⟩

/-- Flat boundary chart at a top or bottom interior frontier point $(t_0, x_0)$. -/
private lemma isLipschitzDomainAtWith_top_bottom {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {M : ℝ} (hΩ_open : IsOpen Ω) (hM : 0 < M) (L' : ℝ≥0)
    {p₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (hx₀ : p₀.snd ∈ Ω) (ht₀ : p₀.fst = -M ∨ p₀.fst = M) :
    (cylinderSwapLIE n '' truncatedCylinderSet Ω M).IsLipschitzDomainAtWith
      (E := EuclideanSpace ℝ (Fin n)) L' p₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open p₀.snd hx₀
  have hlip0 : LipschitzWith L' (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) :=
    (LipschitzWith.const 0).weaken (by positivity)
  rcases ht₀ with ht_bot | ht_top
  · let e := AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (-p₀)
    rw [Set.isLipschitzDomainAtWith_iff]
    refine ⟨e, fun _ ↦ 0, M, r, by simp [e, vadd_eq_add],
      (Set.isLipschitzChartWith_iff ..).mpr ⟨hM, hr, rfl, hlip0, fun w hw ↦ ?_⟩⟩
    rw [mem_normalCylinder] at hw
    have hsymm : e.symm w = p₀ + w := e.symm_apply_eq.mpr (by simp [e, vadd_eq_add])
    have hx_in : p₀.snd + w.snd ∈ Ω := hball (by simp [dist_eq_norm, hw.2.2])
    rw [hsymm, mem_swapped_truncatedCylinderSet]
    simp only [WithLp.add_fst, WithLp.add_snd, ht_bot, hx_in, and_true, mem_Ioo]
    exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith [hw.2.1]⟩⟩
  · let e := (AffineIsometryEquiv.constVAdd ℝ
        (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (-p₀)).trans
      (negFstLIE (EuclideanSpace ℝ (Fin n))).toAffineIsometryEquiv
    rw [Set.isLipschitzDomainAtWith_iff]
    refine ⟨e, fun _ ↦ 0, M, r, by simp [e, negFstLIE, vadd_eq_add],
      (Set.isLipschitzChartWith_iff ..).mpr ⟨hM, hr, rfl, hlip0, fun w hw ↦ ?_⟩⟩
    rw [mem_normalCylinder] at hw
    have hsymm : e.symm w = p₀ + negFstLIE (EuclideanSpace ℝ (Fin n)) w := by
      refine e.symm_apply_eq.mpr ?_
      simp only [e, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, neg_add_cancel_left,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv]
      apply WithLp.ofLp_injective 2; ext <;> simp [negFstLIE]
    have hx_in : p₀.snd + w.snd ∈ Ω := hball (by simp [dist_eq_norm, hw.2.2])
    rw [hsymm, mem_swapped_truncatedCylinderSet]
    simp only [negFstLIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, ht_top,
      hx_in, and_true, mem_Ioo]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith [hw.2.1], by linarith⟩⟩

/-- Side boundary chart at $(t_0, x_0)$ ($t_0 \in (-M, M)$, $x_0 \in \partial\Omega$). -/
private lemma isLipschitzDomainAtWith_side (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {L₀ L' : ℝ≥0}
    (hΩ₀ : (PDE.euclideanSplitEquiv hn '' Ω).IsLipschitzDomainWith L₀)
    (hLL' : L₀ ≤ L') {p₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (ht₀ : p₀.fst ∈ Ioo (-M) M) (hx₀ : p₀.snd ∈ frontier Ω) :
    (cylinderSwapLIE n '' truncatedCylinderSet Ω M).IsLipschitzDomainAtWith
      (E := EuclideanSpace ℝ (Fin n)) L' p₀ := by
  obtain ⟨R₀, φ, a₀, b₀, ha₀, hb₀, hφ0, hφ_lip, hchart_mem⟩ :=
    exists_linearChart_of_mem_frontier hn hΩ₀ hx₀
  let e₀ := PDE.euclideanSplitEquiv hn
  let Q₁ := sideChartLIE hn R₀
  let e := (AffineIsometryEquiv.constVAdd ℝ
    (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (-p₀)).trans Q₁.toAffineIsometryEquiv
  let B : ℝ := min b₀ (min (p₀.fst + M) (M - p₀.fst))
  have hB : 0 < B := lt_min hb₀ (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (e₀ z).snd
  have hψ_lip : LipschitzWith L' ψ := by
    refine (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_).weaken hLL'
    refine (hφ_lip.dist_le_mul (e₀ z₁).snd (e₀ z₂).snd).trans ?_
    gcongr
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.sub_snd, ← map_sub]
    exact (WithLp.norm_snd_le ℝ (e₀ (z₁ - z₂))).trans_eq (e₀.norm_map _)
  rw [Set.isLipschitzDomainAtWith_iff]
  refine ⟨e, ψ, a₀, B, by simp [e, vadd_eq_add],
    (Set.isLipschitzChartWith_iff ..).mpr ⟨ha₀, hB, by simp [ψ, hφ0], hψ_lip, fun w hw ↦ ?_⟩⟩
  rw [mem_normalCylinder] at hw
  have hsymm : e.symm w = p₀ + Q₁.symm w := e.symm_apply_eq.mpr (by simp [e, vadd_eq_add])
  have hnorm_ez : ‖e₀ w.snd‖ < B := by rw [e₀.norm_map]; exact hw.2.2
  have hfst_ez : |(e₀ w.snd).fst| < min (p₀.fst + M) (M - p₀.fst) :=
    ((Real.norm_eq_abs _).symm.trans_le (WithLp.norm_fst_le ℝ _)).trans_lt
      (hnorm_ez.trans_le (min_le_right _ _))
  have hsnd_ez : ‖(e₀ w.snd).snd‖ < b₀ :=
    (WithLp.norm_snd_le ℝ _).trans_lt (hnorm_ez.trans_le (min_le_left _ _))
  have ht_in : p₀.fst + (e₀ w.snd).fst ∈ Ioo (-M) M := by
    rw [lt_min_iff, abs_lt, abs_lt] at hfst_ez
    exact ⟨by linarith [hfst_ez.1.1], by linarith [hfst_ez.2.2]⟩
  have hu_cyl : WithLp.toLp 2 (w.fst, (e₀ w.snd).snd) ∈ normalCylinder a₀ b₀ := by
    simp [mem_normalCylinder, hw.1, hw.2.1, hsnd_ez]
  rw [hsymm, mem_swapped_truncatedCylinderSet, sideChartLIE_symm_apply]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  change (p₀.fst + (e₀ w.snd).fst ∈ Ioo (-M) M ∧
    p₀.snd + R₀.symm (WithLp.toLp 2 (w.fst, (e₀ w.snd).snd)) ∈ Ω) ↔ ψ w.snd < w.fst
  rw [and_iff_right ht_in, hchart_mem _ hu_cyl]; simp [ψ]

/-- Rotated $45^\circ$ corner boundary chart at $(t_0, x_0)$ ($t_0 \in \{-M, M\}$,
$x_0 \in \partial\Omega$). -/
private lemma isLipschitzDomainAtWith_corner (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hM : 0 < M) {L₀ : ℝ≥0}
    (hΩ₀ : (PDE.euclideanSplitEquiv hn '' Ω).IsLipschitzDomainWith L₀)
    {p₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (ht₀ : p₀.fst = -M ∨ p₀.fst = M) (hx₀ : p₀.snd ∈ frontier Ω) :
    (cylinderSwapLIE n '' truncatedCylinderSet Ω M).IsLipschitzDomainAtWith
      (E := EuclideanSpace ℝ (Fin n)) (Real.sqrt 2 * L₀ + 1).toNNReal p₀ := by
  obtain ⟨R₀, φ, a₀, b₀, ha₀, hb₀, hφ0, hφ_lip, hchart_mem⟩ :=
    exists_linearChart_of_mem_frontier hn hΩ₀ hx₀
  let e₀ := PDE.euclideanSplitEquiv hn
  obtain ⟨σ, hσ_sq, ht_iff⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      ∀ s : ℝ, p₀.fst + σ * s ∈ Ioo (-M) M ↔ 0 < s ∧ s < 2 * M := by
    rcases ht₀ with ht_bot | ht_top
    · exact ⟨1, by norm_num, fun s ↦ by rw [ht_bot, one_mul, mem_Ioo]; constructor <;>
        exact fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · exact ⟨-1, by norm_num, fun s ↦ by rw [ht_top, neg_one_mul, mem_Ioo]; constructor <;>
        exact fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let Q₃ := cornerChartLIE hn R₀ σ hσ_sq
  let e := (AffineIsometryEquiv.constVAdd ℝ
    (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (-p₀)).trans Q₃.toAffineIsometryEquiv
  let rc : ℝ := min (a₀ / 2) (min b₀ M)
  have hrc : 0 < rc := lt_min (half_pos ha₀) (lt_min hb₀ hM)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ max (Real.sqrt 2 * φ (e₀ z).snd - (e₀ z).fst) (e₀ z).fst
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have hψ_lip : LipschitzWith (Real.sqrt 2 * L₀ + 1).toNNReal ψ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have hv_le : |(e₀ z₁).fst - (e₀ z₂).fst| ≤ ‖z₁ - z₂‖ := by
      rw [← WithLp.sub_fst, ← map_sub, ← Real.norm_eq_abs]
      exact (WithLp.norm_fst_le ℝ _).trans_eq (e₀.norm_map _)
    have hy'_le : ‖(e₀ z₁).snd - (e₀ z₂).snd‖ ≤ ‖z₁ - z₂‖ := by
      rw [← WithLp.sub_snd, ← map_sub]
      exact (WithLp.norm_snd_le ℝ _).trans_eq (e₀.norm_map _)
    have hφ_le : |φ (e₀ z₁).snd - φ (e₀ z₂).snd| ≤ L₀ * ‖z₁ - z₂‖ := by
      have h1 := hφ_lip.dist_le_mul (e₀ z₁).snd (e₀ z₂).snd
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy'_le L₀.coe_nonneg)
    let p₁ := Real.sqrt 2 * φ (e₀ z₁).snd - (e₀ z₁).fst
    let p₂ := Real.sqrt 2 * φ (e₀ z₂).snd - (e₀ z₂).fst
    have hp_le : |p₁ - p₂| ≤ (Real.sqrt 2 * L₀ + 1) * ‖z₁ - z₂‖ := by
      have hrew : p₁ - p₂ =
          Real.sqrt 2 * (φ (e₀ z₁).snd - φ (e₀ z₂).snd) - ((e₀ z₁).fst - (e₀ z₂).fst) := by
        dsimp [p₁, p₂]; ring
      have htri : |p₁ - p₂| ≤
          Real.sqrt 2 * |φ (e₀ z₁).snd - φ (e₀ z₂).snd| + |(e₀ z₁).fst - (e₀ z₂).fst| := by
        rw [hrew]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hsqrt2_pos])
      nlinarith [mul_le_mul_of_nonneg_left hφ_le hsqrt2_pos.le]
    have hq_le : |(e₀ z₁).fst - (e₀ z₂).fst| ≤ (Real.sqrt 2 * L₀ + 1) * ‖z₁ - z₂‖ := by
      linarith [show 0 ≤ Real.sqrt 2 * (L₀ : ℝ) * ‖z₁ - z₂‖ by positivity]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hp_le hq_le)
  rw [Set.isLipschitzDomainAtWith_iff]
  refine ⟨e, ψ, rc, rc, by simp [e, vadd_eq_add],
    (Set.isLipschitzChartWith_iff ..).mpr ⟨hrc, hrc, by simp [ψ, hφ0], hψ_lip, fun w hw ↦ ?_⟩⟩
  rw [mem_normalCylinder] at hw
  have hsymm : e.symm w = p₀ + Q₃.symm w := e.symm_apply_eq.mpr (by simp [e, vadd_eq_add])
  have hu_abs : |w.fst| < rc := abs_lt.mpr ⟨hw.1, hw.2.1⟩
  have hnorm_ez : ‖e₀ w.snd‖ < rc := by rw [e₀.norm_map]; exact hw.2.2
  have hv_abs : |(e₀ w.snd).fst| < rc :=
    ((Real.norm_eq_abs _).symm.trans_le (WithLp.norm_fst_le ℝ _)).trans_lt hnorm_ez
  have hy'_lt : ‖(e₀ w.snd).snd‖ < b₀ :=
    (WithLp.norm_snd_le ℝ _).trans_lt
      (hnorm_ez.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy1_abs : |(w.fst + (e₀ w.snd).fst) / Real.sqrt 2| < a₀ := by
    rw [abs_div, abs_of_pos hsqrt2_pos]
    have hle1 := div_le_self (abs_nonneg (w.fst + (e₀ w.snd).fst)) hsqrt2_ge_one
    linarith [abs_add_le w.fst (e₀ w.snd).fst, min_le_left (a₀ / 2) (min b₀ M)]
  have hs_lt : (w.fst - (e₀ w.snd).fst) / Real.sqrt 2 < 2 * M := by
    have hle1 : (w.fst - (e₀ w.snd).fst) / Real.sqrt 2 ≤ |w.fst - (e₀ w.snd).fst| :=
      (le_abs_self _).trans (by
        rw [abs_div, abs_of_pos hsqrt2_pos]; exact div_le_self (abs_nonneg _) hsqrt2_ge_one)
    have hrc_M : rc ≤ M := (min_le_right _ _).trans (min_le_right _ _)
    linarith [abs_sub w.fst (e₀ w.snd).fst]
  rcases abs_lt.mp hy1_abs with ⟨hy1_lo, hy1_hi⟩
  have hu_cyl : WithLp.toLp 2 ((w.fst + (e₀ w.snd).fst) / Real.sqrt 2, (e₀ w.snd).snd) ∈
      normalCylinder a₀ b₀ := by simp [mem_normalCylinder, hy1_lo, hy1_hi, hy'_lt]
  rw [hsymm, mem_swapped_truncatedCylinderSet, cornerChartLIE_symm_apply]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  change (p₀.fst + σ * ((w.fst - (e₀ w.snd).fst) / Real.sqrt 2) ∈ Ioo (-M) M ∧
    p₀.snd + R₀.symm (WithLp.toLp 2
      ((w.fst + (e₀ w.snd).fst) / Real.sqrt 2, (e₀ w.snd).snd)) ∈ Ω) ↔ ψ w.snd < w.fst
  rw [ht_iff, and_iff_left hs_lt, hchart_mem _ hu_cyl]
  simp only [ψ, WithLp.toLp_fst, WithLp.toLp_snd, max_lt_iff,
    div_pos_iff_of_pos_right hsqrt2_pos, sub_pos, lt_div_iff₀ hsqrt2_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

/-- Every bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$ ($n > 0$) and positive half-height
$M > 0$ yield a bounded `TauCeti` Lipschitz domain $(-M, M) \times \Omega$ inside
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`. -/
theorem exists_isLipschitzDomainWith_cylinder {Ω : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain Ω) (hM : 0 < M) :
    ∃ L : ℝ≥0, (cylinderSwapLIE n '' truncatedCylinderSet Ω M).IsLipschitzDomainWith L ∧
      IsBounded (cylinderSwapLIE n '' truncatedCylinderSet Ω M) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hbdd, _, _, hLipBdry⟩
  rcases hasLipschitzBoundary_iff.mp hLipBdry with ⟨_, _, _, hΩ_open, _⟩
  obtain ⟨L₀, hΩ₀, _⟩ := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hn
  let L' : ℝ≥0 := (Real.sqrt 2 * L₀ + 1).toNNReal
  have hL₀_le : L₀ ≤ L' := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    nlinarith [L₀.coe_nonneg]
  have hS_open : IsOpen (cylinderSwapLIE n '' truncatedCylinderSet Ω M) :=
    (cylinderSwapLIE n).toHomeomorph.isOpenMap _ (isOpen_truncatedCylinderSet hΩ_open M)
  have hS_bdd : IsBounded (cylinderSwapLIE n '' truncatedCylinderSet Ω M) :=
    (cylinderSwapLIE n).isometry.lipschitzWith.isBounded_image
      (isBounded_truncatedCylinderSet hbdd M)
  refine ⟨L', (Set.isLipschitzDomainWith_iff _ L').mpr ⟨hS_open, fun p₀ hp₀ ↦ ?_⟩, hS_bdd⟩
  let hhomeo := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).toHomeomorph
  have himg : hhomeo '' (cylinderSwapLIE n '' truncatedCylinderSet Ω M) = Ioo (-M) M ×ˢ Ω := by
    ext ⟨t, x⟩; constructor
    · rintro ⟨q, hqS, hq⟩
      rcases mem_swapped_truncatedCylinderSet.mp hqS with ⟨hqt, hqx⟩
      exact ⟨congrArg Prod.fst hq ▸ hqt, congrArg Prod.snd hq ▸ hqx⟩
    · exact fun ⟨ht, hx⟩ ↦ ⟨WithLp.toLp 2 (t, x),
        mem_swapped_truncatedCylinderSet.mpr (by simp [ht, hx]), by simp [hhomeo]⟩
  have hp₀' : (p₀.fst, p₀.snd) ∈ frontier (Ioo (-M) M ×ˢ Ω) := by
    rw [← himg, ← hhomeo.image_frontier]; exact ⟨p₀, hp₀, rfl⟩
  have hsub_clos : frontier (Ioo (-M) M ×ˢ Ω) ⊆ Icc (-M) M ×ˢ closure Ω := by
    refine frontier_subset_closure.trans ?_
    rw [closure_prod_eq, closure_Ioo (by linarith : (-M : ℝ) ≠ M)]
  have hp₀_clos := hsub_clos hp₀'
  have hx_in_of_nfr : p₀.snd ∉ frontier Ω → p₀.snd ∈ Ω := fun hnf ↦ by
    rcases (closure_eq_interior_union_frontier Ω ▸ hp₀_clos.2 :
      p₀.snd ∈ interior Ω ∪ frontier Ω) with h | h
    · rwa [hΩ_open.interior_eq] at h
    · exact absurd h hnf
  by_cases ht_in : p₀.fst ∈ Ioo (-M) M
  · refine isLipschitzDomainAtWith_side hn hΩ₀ hL₀_le ht_in (by_contra fun hnf ↦ hp₀'.2 ?_)
    rw [(isOpen_Ioo.prod hΩ_open).interior_eq]; exact ⟨ht_in, hx_in_of_nfr hnf⟩
  · have ht_end : p₀.fst = -M ∨ p₀.fst = M := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht_in
      exact ht_in.imp (le_antisymm · hp₀_clos.1.1) (le_antisymm hp₀_clos.1.2 ·)
    by_cases hx_fr : p₀.snd ∈ frontier Ω
    · exact isLipschitzDomainAtWith_corner hn hM hΩ₀ ht_end hx_fr
    · exact isLipschitzDomainAtWith_top_bottom hΩ_open hM L' (hx_in_of_nfr hx_fr) ht_end

end CylinderLipschitz

/-! ### 3. Supercritical Compact Morrey Embedding and Weak/Diagonal Uniform Convergence -/

section CylinderMorrey

variable {n : ℕ}

private lemma exists_compact_cylinderBoundedContCLM_nnreal
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM : 0 < M) (hp : (n : ℝ) + 1 < p) :
    ∃ T : W1p volume (cylinderOpen Ω M) (p : ℝ≥0∞) →L[ℝ]
        ((cylinderOpen Ω M : Set _) →ᵇ ℝ),
      IsCompactOperator T ∧
        ∀ w, ∀ᵐ z ∂volume.restrict (cylinderOpen Ω M : Set _),
          ∀ hz : z ∈ cylinderOpen Ω M, T w ⟨z, hz⟩ = W1p.value w z := by
  let U := cylinderOpen Ω M
  obtain ⟨L, hV_lip, hV_bdd⟩ := exists_isLipschitzDomainWith_cylinder hn hΩ hM
  let V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    ⟨cylinderSwapLIE n '' (U : Set _), (cylinderSwapLIE n).toHomeomorph.isOpenMap _ U.isOpen⟩
  have hVU : (V : Set _) = (cylinderSwapLIE n).symm.toAffineIsometryEquiv ⁻¹' (U : Set _) := by
    ext y; simp only [V, mem_preimage, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa using hz,
      fun hy ↦ ⟨(cylinderSwapLIE n).symm y, hy, (cylinderSwapLIE n).apply_symm_apply y⟩⟩
  let S_W1p : W1p volume U (p : ℝ≥0∞) →L[ℝ] W1p volume V (p : ℝ≥0∞) :=
    W1p.compAffineIsometryEquivL (cylinderSwapLIE n).symm.toAffineIsometryEquiv hVU
  have hrank : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) = n + 1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin n))).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin, add_comm]
  have hp_gt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : ℝ≥0) < p := by
    rw [← NNReal.coe_lt_coe, hrank]; exact_mod_cast hp
  have hβ : (0 : ℝ≥0) <
      1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : ℝ≥0) / p :=
    tsub_pos_iff_lt.mpr ((div_lt_one (pos_of_gt hp_gt)).mpr hp_gt)
  obtain ⟨T₀, hT₀_comp, hT₀_ae⟩ :=
    W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith (Ω := V) (p := p)
      hp_gt hV_lip hV_bdd hβ
  let ι : C(↥(SetLike.coe U), ↥(closure (SetLike.coe V))) :=
    ⟨fun z ↦ ⟨cylinderSwapLIE n z.val, subset_closure (mem_image_of_mem _ z.property)⟩,
      ((cylinderSwapLIE n).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let P : HolderSpace 0 ↥(closure (SetLike.coe V)) ℝ →L[ℝ] (↥(SetLike.coe U) →ᵇ ℝ) :=
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ ι).comp
      (HolderSpace.toBoundedContinuousFunctionCLM (α := 0))
  refine ⟨P.comp (T₀.comp S_W1p), (hT₀_comp.comp_clm S_W1p).clm_comp P, fun w ↦ ?_⟩
  have hpull_T₀ : ∀ᵐ z ∂volume, ∀ hy : cylinderSwapLIE n z ∈ V,
      T₀ (S_W1p w) ⟨cylinderSwapLIE n z, subset_closure hy⟩ =
        W1p.value (S_W1p w) (cylinderSwapLIE n z) :=
    (measurePreserving_cylinderSwapLIE n).quasiMeasurePreserving.ae (hT₀_ae (S_W1p w))
  have hval_S := W1p.value_compAffineIsometryEquivL_ae
    (cylinderSwapLIE n).symm.toAffineIsometryEquiv hVU w
  have hres : MeasurePreserving (cylinderSwapLIE n) (volume.restrict (U : Set _))
      (volume.restrict (V : Set _)) :=
    (Set.preimage_image_eq (SetLike.coe U) (cylinderSwapLIE n).injective).symm ▸
      (measurePreserving_cylinderSwapLIE n).restrict_preimage V.isOpen.measurableSet
  have hpull_val : ∀ᵐ z ∂volume.restrict (U : Set _),
      W1p.value (S_W1p w) (cylinderSwapLIE n z) = W1p.value w z := by
    filter_upwards [hres.quasiMeasurePreserving.ae hval_S] with z hz; simpa using hz
  filter_upwards [ae_restrict_of_ae hpull_T₀, hpull_val] with z hz₁ hz₂ hzU
  have hyV : cylinderSwapLIE n z ∈ V := mem_image_of_mem _ hzU
  simp only [P, ι, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.compContinuousCLM_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    HolderSpace.toBoundedContinuousFunctionCLM_apply, HolderSpace.toBoundedContinuousFunction_apply]
  rw [hz₁ hyV, hz₂]

/-- **Supercritical compact Morrey embedding on bounded Lipschitz cylinders.** For $n > 0$,
a bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$, $M > 0$, and $r > n + 1$, there exists a
compact continuous linear operator from $W^{1,r}(\Omega \times (-M, M))$ into the Banach space of
bounded continuous functions on $\Omega \times (-M, M)$ representing `W1p.value` almost everywhere.
-/
theorem exists_compact_cylinderBoundedContCLM {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M r : ℝ} [hfact : Fact (1 ≤ ENNReal.ofReal r)] (hn : 0 < n)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM : 0 < M) (hr : (n : ℝ) + 1 < r) :
    ∃ T : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r) →L[ℝ]
        ((cylinderOpen Ω M : Set _) →ᵇ ℝ),
      IsCompactOperator T ∧
        ∀ w, ∀ᵐ z ∂volume.restrict (cylinderOpen Ω M : Set _),
          ∀ hz : z ∈ cylinderOpen Ω M, T w ⟨z, hz⟩ = W1p.value w z := by
  have hr_nn : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let p : ℝ≥0 := ⟨r, hr_nn⟩
  have hp_eq : ENNReal.ofReal r = (p : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr_nn
  revert hfact; rw [hp_eq]; intro hfact
  let _ : Fact (1 ≤ (p : ℝ≥0∞)) := hfact
  exact exists_compact_cylinderBoundedContCLM_nnreal hn hΩ hM hr

/-- **Pointwise uniqueness on continuous cylinder representatives.** If a bounded continuous
function $F$ on $\Omega \times (-M, M)$ agrees almost everywhere with `W1p.value w` and $g$ is
continuous on $\Omega \times (-M, M)$ also agreeing almost everywhere with `W1p.value w`, then
$F(x, t) = g(x, t)$ at **every** point $(x, t) \in \Omega \times (-M, M)$. -/
theorem cylinderBoundedCont_apply_eq_of_continuousOn
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)}
    {F : (cylinderOpen Ω M : Set _) →ᵇ ℝ}
    (hF : ∀ᵐ z ∂volume.restrict (cylinderOpen Ω M : Set _),
      ∀ hz : z ∈ cylinderOpen Ω M, F ⟨z, hz⟩ = W1p.value w z)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ContinuousOn g ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hw : W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)] fun z ↦ g (z.fst, z.snd))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Set.Ioo (-M) M) :
    F ⟨WithLp.toLp 2 (x, t), toLp_mem_cylinderOpen hx ht⟩ = g (x, t) := by
  let U : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := cylinderOpen Ω M
  let f₂ : ↥U → ℝ := fun p ↦ g (p.val.fst, p.val.snd)
  have hf₂_cont : Continuous f₂ :=
    hg.comp_continuous
      ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n)) ℝ).comp continuous_subtypeVal)
      fun p ↦ mem_cylinderOpen.mp p.property
  by_contra hne
  let p₀ : ↥U := ⟨WithLp.toLp 2 (x, t), toLp_mem_cylinderOpen hx ht⟩
  have hf₂_p₀ : f₂ p₀ = g (x, t) := by simp [f₂, p₀]
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_ne_fun F.continuous hf₂_cont)
  have hp₀W : p₀.val ∈ W :=
    show p₀ ∈ Subtype.val ⁻¹' W from hW_eq ▸ fun heq ↦ hne (heq.trans hf₂_p₀)
  have hpos : 0 < volume (W ∩ U) :=
    (hW_open.inter (cylinderOpen Ω M).isOpen).measure_pos volume ⟨p₀.val, hp₀W, p₀.property⟩
  have hae_eq : ∀ᵐ z ∂volume, z ∈ U → ∀ hz : z ∈ U, F ⟨z, hz⟩ = g (z.fst, z.snd) := by
    rw [← ae_restrict_iff' (cylinderOpen Ω M).isOpen.measurableSet]
    filter_upwards [hF, hw] with z hz₁ hz₂ hzU; exact (hz₁ hzU).trans hz₂
  refine hpos.ne' (measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae_eq))
  have hne_z : (⟨z, hz.2⟩ : ↥U) ∈ {y | F y ≠ f₂ y} :=
    hW_eq ▸ (hz.1 : (⟨z, hz.2⟩ : ↥U) ∈ Subtype.val ⁻¹' W)
  push Not; exact ⟨hz.2, hz.2, hne_z⟩

/-- **Weak-to-uniform convergence on bounded Lipschitz cylinders.** For $r > n + 1$, if
$w_k \rightharpoonup w$ weakly in $W^{1,r}(\Omega \times (-M, M))$ and $g_k, g$ are continuous
representatives of $w_k, w$ on $\Omega \times (-M, M)$, then $g_k \to g$ uniformly on
$\Omega \times (-M, M)$. -/
theorem tendstoUniformlyOn_of_weak_w1p_cylinder
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM : 0 < M) (hr : (n : ℝ) + 1 < r)
    {wseq : ℕ → W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)}
    {w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)}
    (hweak : Tendsto
      (fun k ↦ toWeakSpace ℝ (W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)) (wseq k))
      atTop (𝓝 (toWeakSpace ℝ (W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)) w)))
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hgseq_cont : ∀ k, ContinuousOn (gseq k) ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hg_cont : ContinuousOn g ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hgseq_val : ∀ k, W1p.value (wseq k) =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
      fun z ↦ gseq k (z.fst, z.snd))
    (hg_val : W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
      fun z ↦ g (z.fst, z.snd)) :
    TendstoUniformlyOn gseq g atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M) := by
  obtain ⟨T, hT_comp, hT_ae⟩ := exists_compact_cylinderBoundedContCLM hn hΩ hM hr
  have hnorm_lim : Tendsto (fun k ↦ T (wseq k)) atTop (𝓝 (T w)) :=
    ContinuousLinearMap.isDunfordPettis_def.mp hT_comp.isDunfordPettis hweak
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hnorm_lim ε hε] with k hk p hp
  have heq_k := cylinderBoundedCont_apply_eq_of_continuousOn (hT_ae (wseq k))
    (hgseq_cont k) (hgseq_val k) hp.1 hp.2
  have heq_w := cylinderBoundedCont_apply_eq_of_continuousOn (hT_ae w)
    hg_cont hg_val hp.1 hp.2
  rw [dist_comm, ← heq_k, ← heq_w]
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk

private lemma exists_continuousOn_cylinder_ae_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM : 0 < M) (hr : (n : ℝ) + 1 < r)
    (w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)) :
    ∃ gw : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContinuousOn gw ((Ω : Set _) ×ˢ Set.Ioo (-M) M) ∧
      W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)] fun z ↦ gw (z.fst, z.snd) := by
  classical
  obtain ⟨T, _, hT_ae⟩ := exists_compact_cylinderBoundedContCLM hn hΩ hM hr
  let gw : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    if hp : WithLp.toLp 2 p ∈ cylinderOpen Ω M then T w ⟨WithLp.toLp 2 p, hp⟩ else 0
  refine ⟨gw, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfn : ((Ω : Set _) ×ˢ Set.Ioo (-M) M).domRestrict gw =
        fun q ↦ T w ⟨WithLp.toLp 2 q.val, toLp_mem_cylinderOpen q.property.1 q.property.2⟩ := by
      ext q; exact dite_eq_left (toLp_mem_cylinderOpen q.property.1 q.property.2)
    rw [hfn]
    exact (T w).continuous.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) ℝ).symm.continuous.comp continuous_subtypeVal).subtype_mk _)
  · filter_upwards [hT_ae w, ae_restrict_mem (cylinderOpen Ω M).isOpen.measurableSet]
      with z hz hzU
    have hzp : WithLp.toLp 2 (z.fst, z.snd) = z := toLp_fst_snd_eq z
    dsimp only [gw]; rw [dite_eq_left (hzp.symm ▸ hzU)]
    have hsub : (⟨WithLp.toLp 2 (z.fst, z.snd), hzp.symm ▸ hzU⟩ :
        ↥(cylinderOpen Ω M : Set _)) = ⟨z, hzU⟩ := Subtype.ext hzp
    rw [hsub, hz hzU]

/-- **Reflexive $W^{1,r}$ closure under uniform convergence on bounded Lipschitz cylinders.**
If $w_k$ is bounded by $B$ in $W^{1,r}(\Omega \times (-M, M))$ ($r > n + 1$) with continuous
representatives $g_k$ converging uniformly on $\Omega \times (-M, M)$ to $g$, then $g$ is
continuous on $\Omega \times (-M, M)$ and represented almost everywhere by some
$w \in W^{1,r}(\Omega \times (-M, M))$ satisfying $\|w\| \le B$. -/
theorem exists_w1p_cylinder_of_tendstoUniformlyOn
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M r B : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hM : 0 < M) (hr : (n : ℝ) + 1 < r)
    {wseq : ℕ → W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)}
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw_norm : ∀ k, ‖wseq k‖ ≤ B)
    (hgseq_cont : ∀ k, ContinuousOn (gseq k) ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hgseq_val : ∀ k, W1p.value (wseq k) =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
      fun z ↦ gseq k (z.fst, z.snd))
    (hg_unif : TendstoUniformlyOn gseq g atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) :
    ContinuousOn g ((Ω : Set _) ×ˢ Set.Ioo (-M) M) ∧
      ∃ w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r),
        ‖w‖ ≤ B ∧ W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
          fun z ↦ g (z.fst, z.snd) := by
  have hg_cont : ContinuousOn g ((Ω : Set _) ×ˢ Set.Ioo (-M) M) :=
    hg_unif.continuousOn (Eventually.of_forall hgseq_cont).frequently
  refine ⟨hg_cont, ?_⟩
  let W := W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r)
  have hr1 : 1 < ENNReal.ofReal r :=
    ENNReal.one_lt_ofReal.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrefl := W1p.surjective_inclusionInDoubleDual (mu := volume)
    (Omega := cylinderOpen Ω M) hr1 ENNReal.ofReal_ne_top
  have hK : IsCompact (toWeakSpace ℝ W '' closedBall (0 : W) B) :=
    isCompact_toWeakSpace_closedBall hrefl 0 B
  obtain ⟨-, ⟨w, hw_ball, rfl⟩, φ, hφ, hweak⟩ :=
    isSeqCompact_toWeakSpace_of_isCompact hK (x := fun k ↦ toWeakSpace ℝ W (wseq k))
      fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hw_norm k))
  obtain ⟨gw, hgw_cont, hgw_val⟩ := exists_continuousOn_cylinder_ae_eq hn hΩ hM hr w
  have hunif_gw : TendstoUniformlyOn (fun j ↦ gseq (φ j)) gw atTop
      ((Ω : Set _) ×ˢ Set.Ioo (-M) M) :=
    tendstoUniformlyOn_of_weak_w1p_cylinder hn hΩ hM hr hweak
      (fun j ↦ hgseq_cont (φ j)) hgw_cont (fun j ↦ hgseq_val (φ j)) hgw_val
  have hunif_g : TendstoUniformlyOn (fun j ↦ gseq (φ j)) g atTop
      ((Ω : Set _) ×ˢ Set.Ioo (-M) M) := by
    rw [Metric.tendstoUniformlyOn_iff] at hg_unif ⊢
    exact fun ε hε ↦ hφ.tendsto_atTop.eventually (hg_unif ε hε)
  refine ⟨w, mem_closedBall_zero_iff.mp hw_ball, ?_⟩
  filter_upwards [hgw_val, ae_restrict_mem (cylinderOpen Ω M).isOpen.measurableSet] with z hz hzU
  have hp_mem : (z.fst, z.snd) ∈ (Ω : Set _) ×ˢ Set.Ioo (-M) M := mem_cylinderOpen.mp hzU
  exact hz.trans (tendsto_nhds_unique (hunif_gw.tendsto_at hp_mem) (hunif_g.tendsto_at hp_mem))

private lemma exists_subseq_forall_tendsto_toWeakSpace
    (X : ℕ → Type*) [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    [∀ m, SeparableSpace (X m)]
    (hrefl : ∀ m, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X m)))
    (R : ℕ → ℝ) (u : ∀ m, ℕ → X m) (hu : ∀ m k, ‖u m k‖ ≤ R m) :
    ∃ (φ : ℕ → ℕ) (w : ∀ m, X m), StrictMono φ ∧
      ∀ m, Tendsto (fun j ↦ toWeakSpace ℝ (X m) (u m (φ j))) atTop
        (𝓝 (toWeakSpace ℝ (X m) (w m))) := by
  let Km : ∀ m : ℕ, Set (WeakSpace ℝ (X m)) :=
    fun m ↦ toWeakSpace ℝ (X m) '' closedBall (0 : X m) (R m)
  have hKm_cpt : ∀ m, IsCompact (Km m) := fun m ↦
    isCompact_toWeakSpace_closedBall (hrefl m) 0 (R m)
  have _ : ∀ m, CompactSpace (Km m) := fun m ↦ isCompact_iff_compactSpace.mp (hKm_cpt m)
  have _ : ∀ m, MetrizableSpace (Km m) := fun m ↦
    metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact
      (IsSeparable.of_separableSpace _) (hKm_cpt m)
  obtain ⟨a_lim, φ, hφ, ha_lim⟩ := SeqCompactSpace.tendsto_subseq
    (fun k (m : ℕ) ↦ (⟨toWeakSpace ℝ (X m) (u m k), u m k,
      mem_closedBall_zero_iff.mpr (hu m k), rfl⟩ : Km m))
  have hex_w : ∀ m, ∃ wm : X m,
      Tendsto (fun j ↦ toWeakSpace ℝ (X m) (u m (φ j))) atTop (𝓝 (toWeakSpace ℝ (X m) wm)) := by
    intro m; obtain ⟨wm, -, hwm_eq⟩ := (a_lim m).property
    exact ⟨wm, hwm_eq.symm ▸
      (continuous_subtypeVal.tendsto (a_lim m)).comp ((tendsto_pi_nhds.mp ha_lim) m)⟩
  choose w hw using hex_w; exact ⟨φ, w, hφ, hw⟩

/-- **Simultaneous diagonal extraction across all finite cylinders $\Omega \times (-M, M)$.**
Given $n > 0$, a bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$, $r > n + 1$, a height-wise
bound $C : \mathbb{R} \to \mathbb{R}$, and functions $g_k$ continuous on $\Omega \times \mathbb{R}$
whose restrictions to every cylinder $\Omega \times (-M, M)$ ($M > 0$) have $W^{1,r}$ norms bounded
by $C(M)$, there exist a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and
a limit $g : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ continuous on
$\Omega \times \mathbb{R}$ such that $g_{\varphi(j)} \to g$ uniformly on $\Omega \times (-M, M)$
and $g \in W^{1,r}(\Omega \times (-M, M))$ with $\|w\| \le C(M)$ for all $M > 0$. -/
theorem exists_subseq_tendstoUniformlyOn_all_cylinders
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hr : (n : ℝ) + 1 < r) (C : ℝ → ℝ)
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hgseq_cont : ∀ k, ContinuousOn (gseq k) ((Ω : Set _) ×ˢ Set.univ))
    (hgseq_w1p : ∀ k, ∀ M > 0,
      ∃ w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r),
        ‖w‖ ≤ C M ∧ W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
          fun z ↦ gseq k (z.fst, z.snd)) :
    ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      StrictMono φ ∧
        ContinuousOn g ((Ω : Set _) ×ˢ Set.univ) ∧
        (∀ M > 0, TendstoUniformlyOn (fun j ↦ gseq (φ j)) g atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) ∧
        (∀ M > 0, ∃ w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r),
          ‖w‖ ≤ C M ∧ W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)]
            fun z ↦ g (z.fst, z.snd)) := by
  let Mm : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hMm_pos : ∀ m, 0 < Mm m := fun m ↦ by dsimp [Mm]; positivity
  choose wseq hwseq_norm hwseq_val using fun m k ↦ hgseq_w1p k (Mm m) (hMm_pos m)
  have hr1 : 1 < ENNReal.ofReal r :=
    ENNReal.one_lt_ofReal.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsep : ∀ m : ℕ, SeparableSpace
      (W1p volume (cylinderOpen Ω (Mm m)) (ENNReal.ofReal r)) :=
    fun _ ↦ W1p.separableSpace ENNReal.ofReal_ne_top
  obtain ⟨φ, wlim, hφ, hwlim_weak⟩ := @exists_subseq_forall_tendsto_toWeakSpace
    (fun m ↦ W1p volume (cylinderOpen Ω (Mm m)) (ENNReal.ofReal r))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hsep
    (fun m ↦ W1p.surjective_inclusionInDoubleDual (mu := volume)
      (Omega := cylinderOpen Ω (Mm m)) hr1 ENNReal.ofReal_ne_top)
    (fun m ↦ C (Mm m)) wseq hwseq_norm
  have hex_gm : ∀ m : ℕ, ∃ gm : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContinuousOn gm ((Ω : Set _) ×ˢ Set.Ioo (-Mm m) (Mm m)) ∧
      TendstoUniformlyOn (fun j ↦ gseq (φ j)) gm atTop
        ((Ω : Set _) ×ˢ Set.Ioo (-Mm m) (Mm m)) := fun m ↦ by
    obtain ⟨gm, hgm_cont, hgm_val⟩ :=
      exists_continuousOn_cylinder_ae_eq hn hΩ (hMm_pos m) hr (wlim m)
    exact ⟨gm, hgm_cont, tendstoUniformlyOn_of_weak_w1p_cylinder hn hΩ (hMm_pos m) hr
      (hwlim_weak m)
      (fun j ↦ (hgseq_cont (φ j)).mono (Set.prod_mono_right (subset_univ _)))
      hgm_cont (fun j ↦ hwseq_val m (φ j)) hgm_val⟩
  choose gm hgm_cont hgm_unif using hex_gm
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ gm (Nat.floor |p.2|) p
  have hp_in_floor : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      p.2 ∈ Set.Ioo (-Mm (Nat.floor |p.2|)) (Mm (Nat.floor |p.2|)) := fun p ↦
    abs_lt.mp (Nat.lt_floor_add_one |p.2|)
  have hg_eq_gm : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin n) × ℝ},
      p ∈ (Ω : Set _) ×ˢ Set.Ioo (-Mm m) (Mm m) → g p = gm m p :=
    fun m {p} hp ↦ tendsto_nhds_unique
      ((hgm_unif (Nat.floor |p.2|)).tendsto_at ⟨hp.1, hp_in_floor p⟩)
      ((hgm_unif m).tendsto_at hp)
  have hunif_all : ∀ M > 0, TendstoUniformlyOn (fun j ↦ gseq (φ j)) g atTop
      ((Ω : Set _) ×ˢ Set.Ioo (-M) M) := fun M _ ↦ by
    let m := Nat.floor M
    have hM_lt : M < Mm m := Nat.lt_floor_add_one M
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioo (-M) M ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioo (-Mm m) (Mm m) :=
      Set.prod_mono_right fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((hgm_unif m).congr_right fun p hp ↦ (hg_eq_gm m hp).symm).mono hsub
  have hg_cont_univ : ContinuousOn g ((Ω : Set _) ×ˢ Set.univ) := fun p hp ↦ by
    let m := Nat.floor |p.2|
    have hp_m : p ∈ (Ω : Set _) ×ˢ Set.Ioo (-Mm m) (Mm m) := ⟨hp.1, hp_in_floor p⟩
    have hcont_m : ContinuousOn g ((Ω : Set _) ×ˢ Set.Ioo (-Mm m) (Mm m)) :=
      (hgm_cont m).congr fun q hq ↦ hg_eq_gm m hq
    exact (hcont_m.continuousAt ((Ω.isOpen.prod isOpen_Ioo).mem_nhds hp_m)).continuousWithinAt
  refine ⟨φ, g, hφ, hg_cont_univ, hunif_all, fun M hM ↦ ?_⟩
  choose wM hwM_norm hwM_val using fun k ↦ hgseq_w1p k M hM
  exact (exists_w1p_cylinder_of_tendstoUniformlyOn hn hΩ hM hr
    (wseq := fun j ↦ wM (φ j)) (gseq := fun j ↦ gseq (φ j)) (fun j ↦ hwM_norm (φ j))
    (fun j ↦ (hgseq_cont (φ j)).mono (Set.prod_mono_right (subset_univ _)))
    (fun j ↦ hwM_val (φ j)) (hunif_all M hM)).2

/-- **$C^1$ functions belong to $W^{1,r}(\Omega \times (-M, M))$ on bounded bases $\Omega$.**
If $\Omega \subseteq \mathbb{R}^n$ is metrically bounded and $z \mapsto g(z_1, z_2)$ is $C^1$ on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`, then $g$ defines an element of
$W^{1,r}(\Omega \times (-M, M))$. -/
theorem exists_w1p_cylinder_of_contDiff
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ContDiff ℝ 1
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ g (z.fst, z.snd))) :
    ∃ w : W1p volume (cylinderOpen Ω M) (ENNReal.ofReal r),
      W1p.value w =ᵐ[volume.restrict (cylinderOpen Ω M : Set _)] fun z ↦ g (z.fst, z.snd) := by
  have hK : IsCompact (closure (cylinderOpen Ω M :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))) :=
    (isBounded_truncatedCylinderSet hΩ M).isCompact_closure
  obtain ⟨w, hw_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := cylinderOpen Ω M) (p := ENNReal.ofReal r)
    isOpen_univ hg.contDiffOn hK subset_closure (subset_univ _)
  exact ⟨w, hw_val⟩

/-! ### 4. Concrete Positive Witnesses on $B(0, 1) \subset \mathbb{R}^3$ -/

/-- Concrete positive witness: for every $M > 0$, $(-M, M) \times B(0, 1) \subset
\mathbb{R} \times \mathbb{R}^3$ is a bounded `TauCeti` Lipschitz domain. -/
theorem exists_isLipschitzDomainWith_cylinder_ball3 {M : ℝ} (hM : 0 < M) :
    ∃ L : ℝ≥0,
      (cylinderSwapLIE 3 ''
        truncatedCylinderSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) M).IsLipschitzDomainWith L ∧
      IsBounded
        (cylinderSwapLIE 3 '' truncatedCylinderSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) M) :=
  exists_isLipschitzDomainWith_cylinder (by decide)
    (isBoundedLipschitzDomain_ball3 0 zero_lt_one) hM

/-- Concrete positive witness: on $B_{\mathbb{R}^3}(0, 1) \times (-1, 1)$ at supercritical
exponent $r = 5 > 3 + 1$, the compact Sobolev–Morrey cylinder embedding exists and represents the
quadratic $C^1$ function $(x, t) \mapsto \|x\|^2 + t^2$ in $W^{1,5}$. -/
theorem exists_compact_cylinderBoundedContCLM_ball3 :
    let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let B3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    (∃ T : W1p volume (cylinderOpen B3 1) (ENNReal.ofReal 5) →L[ℝ]
        ((cylinderOpen B3 1 : Set _) →ᵇ ℝ),
      IsCompactOperator T ∧
        ∀ w, ∀ᵐ z ∂volume.restrict (cylinderOpen B3 1 : Set _),
          ∀ hz : z ∈ cylinderOpen B3 1, T w ⟨z, hz⟩ = W1p.value w z) ∧
    (∃ w : W1p volume (cylinderOpen B3 1) (ENNReal.ofReal 5),
      W1p.value w =ᵐ[volume.restrict (cylinderOpen B3 1 : Set _)]
        fun z ↦ ‖z.fst‖ ^ 2 + z.snd ^ 2) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 5) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let B3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  refine ⟨exists_compact_cylinderBoundedContCLM (by decide)
    (isBoundedLipschitzDomain_ball3 0 zero_lt_one) zero_lt_one (by norm_num), ?_⟩
  refine exists_w1p_cylinder_of_contDiff (Ω := B3) (M := 1) (r := 5) isBounded_ball
    (g := fun p ↦ ‖p.1‖ ^ 2 + p.2 ^ 2) ?_
  have hfst : ContDiff ℝ 1 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ z.fst) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).contDiff
  have hsnd : ContDiff ℝ 1 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ z.snd) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).contDiff
  exact ((contDiff_norm_sq ℝ).comp hfst).add (hsnd.pow 2)

end CylinderMorrey

end MeasureTheory

end
