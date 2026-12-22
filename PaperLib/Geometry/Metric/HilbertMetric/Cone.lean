/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Order.ConePart
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Hilbert Projective Metric and Thompson Metric on Cones

Let $V$ be a real normed space and let $K \subseteq V$ be a closed salient pointed cone. For
elements $x, y \in K$ lying in the same Birkhoff–Thompson part (`PaperLib.PointedCone.SamePart`)
with $y \ne 0$, the extremal domination ratios
\[
  M(x / y) = \inf \{\beta > 0 \mid \beta y - x \in K\}, \qquad
  m(x / y) = \sup \{\alpha > 0 \mid x - \alpha y \in K\}
\]
are strictly positive, attained, and satisfy $m(x / y) = M(y / x)^{-1} \le M(x / y)$. They induce
the Hilbert projective pseudometric $d_H(x, y) = \log(M(x / y) / m(x / y))$ and the Thompson
metric $d_T(x, y) = \log(\max\{M(x / y), M(y / x)\})$.

When $K$ is a closed normal cone and $\varphi \in V^*$ is a continuous linear functional that is
nonnegative on $K$ and strictly positive on $\mathrm{int}(K)$, the affine slice
$\Sigma_\varphi^\circ = \{x \in \mathrm{int}(K) \mid \varphi(x) = 1\}$ becomes a metric space under
both $d_H$ and $d_T$, with $d_H / 2 \le d_T \le d_H$, quasi-convexity of balls along affine
segments (Condition~(C)), equivalence with the norm topology, and completeness whenever $V$ is a
Banach space.

## Main definitions

- `PaperLib.PointedCone.IsNormalCone`: normal cones in real normed spaces.
- `PaperLib.PointedCone.maxRatio`, `PaperLib.PointedCone.minRatio`: extremal domination ratios
  $M(x / y)$ and $m(x / y)$.
- `PaperLib.PointedCone.hilbertDist`, `PaperLib.PointedCone.thompsonDist`: Hilbert projective
  distance and Thompson metric on a pointed cone.
- `PaperLib.PointedCone.ConeSlice`, `PaperLib.PointedCone.HilbertSlice`,
  `PaperLib.PointedCone.ThompsonSlice`: open affine cone slices and metric space wrappers.

## Main results

- `PaperLib.PointedCone.isNormalCone_iff_orderInterval`,
  `PaperLib.PointedCone.IsNormalCone.salient`:
  order-interval characterization and salience of normal cones.
- `PaperLib.PointedCone.maxRatio_le_iff`, `PaperLib.PointedCone.le_minRatio_iff`,
  `PaperLib.PointedCone.minRatio_eq_inv_maxRatio`, `PaperLib.PointedCone.maxRatio_mul_le`:
  guarded API for $M(x / y)$ and $m(x / y)$.
- `PaperLib.PointedCone.hilbertDist_triangle`, `PaperLib.PointedCone.thompsonDist_triangle`,
  `PaperLib.PointedCone.hilbertDist_convex_combo_le_max`,
  `PaperLib.PointedCone.thompsonDist_convex_combo_le_max`: metric axioms and Condition~(C).
- `PaperLib.PointedCone.half_hilbertDist_le_thompsonDist_of_mem_coneSlice`,
  `PaperLib.PointedCone.thompsonDist_le_hilbertDist_of_mem_coneSlice`,
  `PaperLib.PointedCone.HilbertSlice.homeomorphSubtype`,
  `PaperLib.PointedCone.ThompsonSlice.homeomorphSubtype`,
  `PaperLib.PointedCone.HilbertSlice.instCompleteSpace`,
  `PaperLib.PointedCone.ThompsonSlice.instCompleteSpace`:
  bi-Lipschitz equivalence, norm-topology homeomorphisms, and Banach completeness on cone slices.

## References

- G. Birkhoff, *Extensions of Jentzsch's Theorem*, Trans. Amer. Math. Soc. **85** (1957), 219–227,
  doi:10.1090/S0002-9947-1957-0087058-6.
- A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*,
  Proc. Amer. Math. Soc. **14** (1963), 438–443, doi:10.1090/S0002-9939-1963-0149237-7.
- K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, doi:10.1007/978-3-662-00547-7.
- R. D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Mem. Amer. Math. Soc.
  **75** (1988), no. 391, doi:10.1090/memo/0391.
* Aleksandra Huczek, Andrzej Wiśnicki, *Wolff-Denjoy theorems in geodesic spaces*,
  arXiv:2105.05509 (2021) (CC BY 4.0).

## Tags

Hilbert projective metric, Thompson metric, normal cone, Birkhoff–Thompson part
-/

public section

open Set Filter Topology

namespace PaperLib.PointedCone

/-! ### Normal cones -/

section NormalCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A pointed cone $K$ in a real normed space $V$ is *normal*
(`PaperLib.PointedCone.IsNormalCone K`) if there exists a
constant $C > 0$ such that $\|x\| \le C \|x + y\|$ for all $x, y \in K$. -/
@[expose] def IsNormalCone (K : _root_.PointedCone ℝ V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖x‖ ≤ C * ‖x + y‖

/-- Definitional equality for `PaperLib.PointedCone.IsNormalCone`. -/
theorem isNormalCone_def (K : _root_.PointedCone ℝ V) :
    IsNormalCone K = (∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖x‖ ≤ C * ‖x + y‖) := rfl

/-- Logical characterization of `PaperLib.PointedCone.IsNormalCone`. -/
@[grind =]
theorem isNormalCone_iff (K : _root_.PointedCone ℝ V) :
    IsNormalCone K ↔ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖x‖ ≤ C * ‖x + y‖ := Iff.rfl

/-- Order-interval characterization of normality: $K$ is normal if and only if there exists $C > 0$
such that $0 \le_K x \le_K y$ implies $\|x\| \le C \|y\|$. -/
theorem isNormalCone_iff_orderInterval (K : _root_.PointedCone ℝ V) :
    IsNormalCone K ↔ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y : V, y - x ∈ K → ‖x‖ ≤ C * ‖y‖ := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx y hyx ↦ ?_⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx y hy ↦ h x hx (x + y) (by simpa using hy)⟩⟩
  simpa [add_sub_cancel] using h x hx (y - x) hyx

/-- Every normal cone in a real normed space is salient ($K \cap (-K) = \{0\}$). -/
theorem IsNormalCone.salient {K : _root_.PointedCone ℝ V} (hK : IsNormalCone K) :
    (K : ConvexCone ℝ V).Salient := by
  obtain ⟨C, _, hC⟩ := hK
  intro x hx hx0 hnx
  have hle : ‖x‖ ≤ C * ‖x + (-x)‖ := hC x hx (-x) hnx
  simp only [add_neg_cancel, norm_zero, mul_zero] at hle
  exact hx0 (norm_le_zero_iff.mp hle)

end NormalCone

/-! ### Extremal cone ratios `M(x/y)` and `m(x/y)` -/

section ConeRatios

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The upper domination ratio $M(x / y) = \inf \{\beta > 0 \mid \beta \cdot y - x \in K\}$
relative to a pointed cone $K \subseteq V$. -/
@[expose] noncomputable def maxRatio (K : _root_.PointedCone ℝ V) (x y : V) : ℝ :=
  sInf {β : ℝ | 0 < β ∧ β • y - x ∈ K}

/-- The lower domination ratio $m(x / y) = \sup \{\alpha > 0 \mid x - \alpha \cdot y \in K\}$
relative to a pointed cone $K \subseteq V$. -/
@[expose] noncomputable def minRatio (K : _root_.PointedCone ℝ V) (x y : V) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ x - α • y ∈ K}

/-- Definitional equality for `PaperLib.PointedCone.maxRatio`. -/
theorem maxRatio_def (K : _root_.PointedCone ℝ V) (x y : V) :
    maxRatio K x y = sInf {β : ℝ | 0 < β ∧ β • y - x ∈ K} := rfl

/-- Definitional equality for `PaperLib.PointedCone.minRatio`. -/
theorem minRatio_def (K : _root_.PointedCone ℝ V) (x y : V) :
    minRatio K x y = sSup {α : ℝ | 0 < α ∧ x - α • y ∈ K} := rfl

end ConeRatios

section ConeRatiosNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem minRatio_set_le_maxRatio_set {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V} (hy_mem : y ∈ K) (hy : y ≠ 0)
    {α β : ℝ} (hα : x - α • y ∈ K) (hβ : β • y - x ∈ K) : α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hdiff : (β - α) • y ∈ K := by
    have hadd := K.add_mem hβ hα
    rwa [show (β • y - x) + (x - α • y) = (β - α) • y by rw [sub_smul, sub_add_sub_cancel]] at hadd
  have hpos : 0 < α - β := sub_pos.mpr hlt
  have hneg : -y ∈ K := by
    have hsmul := K.smul_mem (inv_pos.mpr hpos).le hdiff
    have heq : (α - β)⁻¹ • (β - α) • y = -y := by
      rw [smul_smul, ← neg_sub α β, mul_neg, inv_mul_cancel₀ hpos.ne', neg_one_smul]
    rwa [heq] at hsmul
  exact hK_sal y hy_mem hy hneg

private theorem maxRatio_set_nonempty {K : _root_.PointedCone ℝ V} {x y : V}
    (hxy : SamePart K x y) :
    {β : ℝ | 0 < β ∧ β • y - x ∈ K}.Nonempty := by
  obtain ⟨_, _, a, _, ha, _, _, hay⟩ := hxy
  exact ⟨a, ha, hay⟩

private theorem minRatio_set_nonempty {K : _root_.PointedCone ℝ V} {x y : V}
    (hxy : SamePart K x y) :
    {α : ℝ | 0 < α ∧ x - α • y ∈ K}.Nonempty := by
  obtain ⟨_, _, _, b, _, hb, hbx, _⟩ := hxy
  refine ⟨b⁻¹, inv_pos.mpr hb, ?_⟩
  have hmem := K.smul_mem (inv_pos.mpr hb).le hbx
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hmem

private theorem maxRatio_set_bddBelow {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    BddBelow {β : ℝ | 0 < β ∧ β • y - x ∈ K} := by
  obtain ⟨α, _, hα⟩ := minRatio_set_nonempty hxy
  exact ⟨α, fun _ hβ ↦ minRatio_set_le_maxRatio_set hK_sal hxy.right_mem hy hα hβ.2⟩

private theorem minRatio_set_bddAbove {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    BddAbove {α : ℝ | 0 < α ∧ x - α • y ∈ K} := by
  obtain ⟨β, _, hβ⟩ := maxRatio_set_nonempty hxy
  exact ⟨β, fun _ hα ↦ minRatio_set_le_maxRatio_set hK_sal hxy.right_mem hy hα.2 hβ⟩

/-- If $x$ and $y$ lie in the same part of a salient pointed cone $K$ with $y \ne 0$, then
$x \ne 0$. -/
theorem SamePart.left_ne_zero {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  exact hy ((samePart_zero_left_iff_eq_zero hK_sal).mp hxy)

/-- Positivity of $m(x/y)$ when $x, y$ lie in the same part of a salient pointed cone with
$y \ne 0$. -/
theorem minRatio_pos {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    0 < minRatio K x y := by
  obtain ⟨α, hα_pos, hα⟩ := minRatio_set_nonempty hxy
  exact lt_of_lt_of_le hα_pos (le_csSup (minRatio_set_bddAbove hK_sal hxy hy) ⟨hα_pos, hα⟩)

/-- Ordering $m(x/y) \le M(x/y)$ when $x, y$ lie in the same part of a salient pointed cone with
$y \ne 0$. -/
theorem minRatio_le_maxRatio {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    minRatio K x y ≤ maxRatio K x y :=
  csSup_le (minRatio_set_nonempty hxy) fun _ hα ↦
    le_csInf (maxRatio_set_nonempty hxy) fun _ hβ ↦
      minRatio_set_le_maxRatio_set hK_sal hxy.right_mem hy hα.2 hβ.2

/-- Positivity of $M(x/y)$ when $x, y$ lie in the same part of a salient pointed cone with
$y \ne 0$. -/
theorem maxRatio_pos {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V}
    (hxy : SamePart K x y) (hy : y ≠ 0) :
    0 < maxRatio K x y :=
  lt_of_lt_of_le (minRatio_pos hK_sal hxy hy) (minRatio_le_maxRatio hK_sal hxy hy)

/-- Attainment of the upper domination ratio: if $K$ is closed and salient and $x, y$ lie in the
same part with $y \ne 0$, then $M(x/y) \cdot y - x \in K$. -/
theorem maxRatio_smul_sub_mem {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    maxRatio K x y • y - x ∈ K := by
  have hf_closed : IsClosed ((fun β : ℝ ↦ β • y - x) ⁻¹' (K : Set V)) :=
    hK_closed.preimage (by fun_prop)
  have hsub : {β : ℝ | 0 < β ∧ β • y - x ∈ K} ⊆ (fun β : ℝ ↦ β • y - x) ⁻¹' (K : Set V) :=
    fun _ h ↦ h.2
  exact closure_minimal hsub hf_closed
    (csInf_mem_closure (maxRatio_set_nonempty hxy) (maxRatio_set_bddBelow hK_sal hxy hy))

/-- Attainment of the lower domination ratio: if $K$ is closed and salient and $x, y$ lie in the
same part with $y \ne 0$, then $x - m(x/y) \cdot y \in K$. -/
theorem sub_minRatio_smul_mem {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    x - minRatio K x y • y ∈ K := by
  have hg_closed : IsClosed ((fun α : ℝ ↦ x - α • y) ⁻¹' (K : Set V)) :=
    hK_closed.preimage (by fun_prop)
  have hsub : {α : ℝ | 0 < α ∧ x - α • y ∈ K} ⊆ (fun α : ℝ ↦ x - α • y) ⁻¹' (K : Set V) :=
    fun _ h ↦ h.2
  exact closure_minimal hsub hg_closed
    (csSup_mem_closure (minRatio_set_nonempty hxy) (minRatio_set_bddAbove hK_sal hxy hy))

/-- Characterization of $M(x/y) \le \beta$ for $\beta > 0$: $M(x/y) \le \beta$ if and only if
$\beta \cdot y - x \in K$. -/
theorem maxRatio_le_iff {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {β : ℝ} (hβ : 0 < β) :
    maxRatio K x y ≤ β ↔ β • y - x ∈ K := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ csInf_le (maxRatio_set_bddBelow hK_sal hxy hy) ⟨hβ, hmem⟩⟩
  have hadd := K.add_mem (K.smul_mem (sub_nonneg.mpr hle) hxy.right_mem)
    (maxRatio_smul_sub_mem hK_closed hK_sal hxy hy)
  rwa [show (β - maxRatio K x y) • y + (maxRatio K x y • y - x) = β • y - x by
    rw [sub_smul, sub_add_sub_cancel]] at hadd

/-- Characterization of $\alpha \le m(x/y)$ for $\alpha > 0$: $\alpha \le m(x/y)$ if and only if
$x - \alpha \cdot y \in K$. -/
theorem le_minRatio_iff {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {α : ℝ} (hα : 0 < α) :
    α ≤ minRatio K x y ↔ x - α • y ∈ K := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ le_csSup (minRatio_set_bddAbove hK_sal hxy hy) ⟨hα, hmem⟩⟩
  have hadd := K.add_mem (sub_minRatio_smul_mem hK_closed hK_sal hxy hy)
    (K.smul_mem (sub_nonneg.mpr hle) hxy.right_mem)
  rwa [show (x - minRatio K x y • y) + (minRatio K x y - α) • y = x - α • y by
    rw [sub_smul, sub_add_sub_cancel]] at hadd

/-- Reciprocal identity $m(x/y) = M(y/x)^{-1}$ for $x, y$ in the same part of a closed salient
cone with $y \ne 0$. -/
theorem minRatio_eq_inv_maxRatio {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    minRatio K x y = (maxRatio K y x)⁻¹ := by
  have hx : x ≠ 0 := SamePart.left_ne_zero hK_sal hxy hy
  have hm_pos : 0 < minRatio K x y := minRatio_pos hK_sal hxy hy
  have hMyx_pos : 0 < maxRatio K y x := maxRatio_pos hK_sal hxy.symm hx
  refine le_antisymm ?_ ?_
  · rw [le_inv_comm₀ hm_pos hMyx_pos,
      maxRatio_le_iff hK_closed hK_sal hxy.symm hx (inv_pos.mpr hm_pos)]
    have hmem := K.smul_mem (inv_pos.mpr hm_pos).le (sub_minRatio_smul_mem hK_closed hK_sal hxy hy)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul] at hmem
  · rw [le_minRatio_iff hK_closed hK_sal hxy hy (inv_pos.mpr hMyx_pos)]
    have hmem := K.smul_mem (inv_pos.mpr hMyx_pos).le
      (maxRatio_smul_sub_mem hK_closed hK_sal hxy.symm hx)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hMyx_pos.ne', one_smul] at hmem

/-- Submultiplicativity $M(x/z) \le M(x/y) \cdot M(y/z)$ on a Birkhoff–Thompson part of a closed
salient cone. -/
theorem maxRatio_mul_le {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hxy : SamePart K x y)
    (hyz : SamePart K y z) (hz : z ≠ 0) :
    maxRatio K x z ≤ maxRatio K x y * maxRatio K y z := by
  have hy : y ≠ 0 := SamePart.left_ne_zero hK_sal hyz hz
  have hMxy : 0 < maxRatio K x y := maxRatio_pos hK_sal hxy hy
  rw [maxRatio_le_iff hK_closed hK_sal (hxy.trans hyz) hz
    (mul_pos hMxy (maxRatio_pos hK_sal hyz hz))]
  have hadd := K.add_mem (K.smul_mem hMxy.le (maxRatio_smul_sub_mem hK_closed hK_sal hyz hz))
    (maxRatio_smul_sub_mem hK_closed hK_sal hxy hy)
  rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at hadd

/-- Self-ratio identity $M(x/x) = 1$ for any nonzero $x$ in a closed salient cone. -/
theorem maxRatio_self {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x : V} (hx_mem : x ∈ K) (hx : x ≠ 0) :
    maxRatio K x x = 1 :=
  le_antisymm
    ((maxRatio_le_iff hK_closed hK_sal (SamePart.refl hx_mem) hx
      zero_lt_one).mpr (by simp))
    (((le_minRatio_iff hK_closed hK_sal (SamePart.refl hx_mem) hx
      zero_lt_one).mpr (by simp)).trans
      (minRatio_le_maxRatio hK_sal (SamePart.refl hx_mem) hx))

/-- Self-ratio identity $m(x/x) = 1$ for any nonzero $x$ in a closed salient cone. -/
theorem minRatio_self {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x : V} (hx_mem : x ∈ K) (hx : x ≠ 0) :
    minRatio K x x = 1 := by
  rw [minRatio_eq_inv_maxRatio hK_closed hK_sal
    (SamePart.refl hx_mem) hx,
    maxRatio_self hK_closed hK_sal hx_mem hx, inv_one]

/-- Positive homogeneity in the first argument: $M((c \cdot x) / y) = c \cdot M(x / y)$ for
$c > 0$. -/
theorem maxRatio_smul_left {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    maxRatio K (c • x) y = c * maxRatio K x y := by
  have hM := maxRatio_pos hK_sal hxy hy
  have hcxy := hxy.smul_left hc
  have hM' := maxRatio_pos hK_sal hcxy hy
  refine le_antisymm ?_ ?_
  · rw [maxRatio_le_iff hK_closed hK_sal hcxy hy (mul_pos hc hM)]
    have hmem := K.smul_mem hc.le (maxRatio_smul_sub_mem hK_closed hK_sal hxy hy)
    rwa [smul_sub, ← mul_smul] at hmem
  · rw [mul_comm, ← le_div_iff₀ hc, maxRatio_le_iff hK_closed hK_sal hxy hy (div_pos hM' hc)]
    have hmem := K.smul_mem (inv_pos.mpr hc).le (maxRatio_smul_sub_mem hK_closed hK_sal hcxy hy)
    rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, inv_mul_eq_div] at hmem

/-- Positive homogeneity in the second argument: $M(x / (c \cdot y)) = c^{-1} \cdot M(x / y)$ for
$c > 0$. -/
theorem maxRatio_smul_right {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    maxRatio K x (c • y) = c⁻¹ * maxRatio K x y := by
  have hM := maxRatio_pos hK_sal hxy hy
  have hxyc := hxy.smul_right hc
  have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
  have hM' := maxRatio_pos hK_sal hxyc hcy
  refine le_antisymm ?_ ?_
  · rw [maxRatio_le_iff hK_closed hK_sal hxyc hcy (mul_pos (inv_pos.mpr hc) hM)]
    have hmem := maxRatio_smul_sub_mem hK_closed hK_sal hxy hy
    have heq : (c⁻¹ * maxRatio K x y) • (c • y) - x = maxRatio K x y • y - x := by
      rw [smul_smul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    rwa [heq]
  · rw [inv_mul_le_iff₀ hc, maxRatio_le_iff hK_closed hK_sal hxy hy (mul_pos hc hM')]
    have hmem := maxRatio_smul_sub_mem hK_closed hK_sal hxyc hcy
    rwa [smul_smul, mul_comm (maxRatio K x (c • y)) c] at hmem

/-- Positive homogeneity of $m(x/y)$ in the first argument: $m((c \cdot x) / y) = c \cdot m(x / y)$
for $c > 0$. -/
theorem minRatio_smul_left {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    minRatio K (c • x) y = c * minRatio K x y := by
  rw [minRatio_eq_inv_maxRatio hK_closed hK_sal (hxy.smul_left hc) hy,
    maxRatio_smul_right hK_closed hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy) hc,
    mul_inv, inv_inv, ← minRatio_eq_inv_maxRatio hK_closed hK_sal hxy hy]

/-- Positive homogeneity of $m(x/y)$ in the second argument:
$m(x / (c \cdot y)) = c^{-1} \cdot m(x / y)$ for $c > 0$. -/
theorem minRatio_smul_right {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    minRatio K x (c • y) = c⁻¹ * minRatio K x y := by
  rw [minRatio_eq_inv_maxRatio hK_closed hK_sal (hxy.smul_right hc) (smul_ne_zero hc.ne' hy),
    maxRatio_smul_left hK_closed hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy) hc,
    mul_inv, ← minRatio_eq_inv_maxRatio hK_closed hK_sal hxy hy]

end ConeRatiosNormed

/-! ### Hilbert and Thompson distances on cones -/

section ConeDistances

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Hilbert projective distance $d_H(x, y) = \log(M(x/y) / m(x/y))$ relative to a pointed
cone $K$, with $d_H(0, 0) = 0$. -/
@[expose] noncomputable def hilbertDist (K : _root_.PointedCone ℝ V) (x y : V) : ℝ :=
  @ite _ (x = 0 ∧ y = 0) (Classical.propDecidable _) 0
    (Real.log (maxRatio K x y / minRatio K x y))

/-- The Thompson metric distance $d_T(x, y) = \log(\max\{M(x/y), M(y/x)\})$ relative to a pointed
cone $K$, with $d_T(0, 0) = 0$. -/
@[expose] noncomputable def thompsonDist (K : _root_.PointedCone ℝ V) (x y : V) : ℝ :=
  @ite _ (x = 0 ∧ y = 0) (Classical.propDecidable _) 0
    (Real.log (max (maxRatio K x y) (maxRatio K y x)))

/-- Definitional equality for `PaperLib.PointedCone.hilbertDist`. -/
theorem hilbertDist_def (K : _root_.PointedCone ℝ V) (x y : V) :
    hilbertDist K x y =
      @ite _ (x = 0 ∧ y = 0) (Classical.propDecidable _) 0
        (Real.log (maxRatio K x y / minRatio K x y)) := rfl

/-- Definitional equality for `PaperLib.PointedCone.thompsonDist`. -/
theorem thompsonDist_def (K : _root_.PointedCone ℝ V) (x y : V) :
    thompsonDist K x y =
      @ite _ (x = 0 ∧ y = 0) (Classical.propDecidable _) 0
        (Real.log (max (maxRatio K x y) (maxRatio K y x))) := rfl

@[simp, grind =]
theorem hilbertDist_zero_zero (K : _root_.PointedCone ℝ V) : hilbertDist K 0 0 = 0 := by
  simp [hilbertDist]

@[simp, grind =]
theorem thompsonDist_zero_zero (K : _root_.PointedCone ℝ V) : thompsonDist K 0 0 = 0 := by
  simp [thompsonDist]

/-- Evaluation formula for `PaperLib.PointedCone.hilbertDist` when not both vectors vanish. -/
theorem hilbertDist_of_ne_zero {K : _root_.PointedCone ℝ V} {x y : V} (h : ¬ (x = 0 ∧ y = 0)) :
    hilbertDist K x y = Real.log (maxRatio K x y / minRatio K x y) := by
  simp [hilbertDist, h]

/-- Evaluation formula for `PaperLib.PointedCone.thompsonDist` when not both vectors vanish. -/
theorem thompsonDist_of_ne_zero {K : _root_.PointedCone ℝ V} {x y : V} (h : ¬ (x = 0 ∧ y = 0)) :
    thompsonDist K x y = Real.log (max (maxRatio K x y) (maxRatio K y x)) := by
  simp [thompsonDist, h]

end ConeDistances

section ConeDistanceProperties

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluation formula for `hilbertDist` at nonzero vectors:
$d_H(x, y) = \log(M(x/y) \cdot M(y/x))$. -/
theorem hilbertDist_eq_log_mul {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    hilbertDist K x y = Real.log (maxRatio K x y * maxRatio K y x) := by
  rw [hilbertDist_of_ne_zero (fun h ↦ hy h.2),
    minRatio_eq_inv_maxRatio hK_closed hK_sal hxy hy, div_inv_eq_mul]

/-- Evaluation formula for `thompsonDist` at nonzero vectors. -/
theorem thompsonDist_eq_log_max {K : _root_.PointedCone ℝ V} {x y : V} (hy : y ≠ 0) :
    thompsonDist K x y = Real.log (max (maxRatio K x y) (maxRatio K y x)) :=
  thompsonDist_of_ne_zero (fun h ↦ hy h.2)

/-- Nonnegativity of `hilbertDist` on a Birkhoff–Thompson part of a salient pointed cone. -/
theorem hilbertDist_nonneg {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) {x y : V} (hxy : SamePart K x y) :
    0 ≤ hilbertDist K x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2, hilbertDist_zero_zero]
  · have hy : y ≠ 0 := fun hy0 ↦
      h0 ⟨(samePart_zero_right_iff_eq_zero hK_sal).mp (hy0 ▸ hxy), hy0⟩
    rw [hilbertDist_of_ne_zero h0]
    exact Real.log_nonneg ((one_le_div (minRatio_pos hK_sal hxy hy)).mpr
      (minRatio_le_maxRatio hK_sal hxy hy))

/-- Nonnegativity of `thompsonDist` on a Birkhoff–Thompson part of a closed salient pointed cone. -/
theorem thompsonDist_nonneg {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) :
    0 ≤ thompsonDist K x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2, thompsonDist_zero_zero]
  · have hy : y ≠ 0 := fun hy0 ↦
      h0 ⟨(samePart_zero_right_iff_eq_zero hK_sal).mp (hy0 ▸ hxy), hy0⟩
    have hx : x ≠ 0 := SamePart.left_ne_zero hK_sal hxy hy
    have hpos1 := maxRatio_pos hK_sal hxy hy
    have hpos2 := maxRatio_pos hK_sal hxy.symm hx
    have hprod : 1 ≤ maxRatio K x y * maxRatio K y x := by
      have hm := minRatio_le_maxRatio hK_sal hxy hy
      rw [minRatio_eq_inv_maxRatio hK_closed hK_sal hxy hy] at hm
      have h1 := (inv_le_iff_one_le_mul₀ hpos2).mp hm
      linarith [mul_comm (maxRatio K x y) (maxRatio K y x)]
    rw [thompsonDist_of_ne_zero h0]
    apply Real.log_nonneg
    by_contra hlt
    push Not at hlt
    have h1 : maxRatio K x y < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : maxRatio K y x < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
    nlinarith

/-- Symmetry of `hilbertDist` on a Birkhoff–Thompson part of a closed salient cone. -/
theorem hilbertDist_comm {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) :
    hilbertDist K x y = hilbertDist K y x := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2]
  · have hy : y ≠ 0 := fun hy0 ↦
      h0 ⟨(samePart_zero_right_iff_eq_zero hK_sal).mp (hy0 ▸ hxy), hy0⟩
    rw [hilbertDist_eq_log_mul hK_closed hK_sal hxy hy,
      hilbertDist_eq_log_mul hK_closed hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy),
      mul_comm]

/-- Symmetry of `thompsonDist`. -/
theorem thompsonDist_comm (K : _root_.PointedCone ℝ V) (x y : V) :
    thompsonDist K x y = thompsonDist K y x := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1, h0.2]
  · rw [thompsonDist_of_ne_zero h0, thompsonDist_of_ne_zero (fun h ↦ h0 ⟨h.2, h.1⟩), max_comm]

/-- Self-distance vanishes for `hilbertDist` on a closed salient cone. -/
theorem hilbertDist_self {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x : V} (hx_mem : x ∈ K) :
    hilbertDist K x x = 0 := by
  by_cases hx : x = 0
  · rw [hx, hilbertDist_zero_zero]
  · rw [hilbertDist_eq_log_mul hK_closed hK_sal
      (SamePart.refl hx_mem) hx,
      maxRatio_self hK_closed hK_sal hx_mem hx, mul_one, Real.log_one]

/-- Self-distance vanishes for `thompsonDist` on a closed salient cone. -/
theorem thompsonDist_self {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x : V} (hx_mem : x ∈ K) :
    thompsonDist K x x = 0 := by
  by_cases hx : x = 0
  · rw [hx, thompsonDist_zero_zero]
  · rw [thompsonDist_eq_log_max hx, maxRatio_self hK_closed hK_sal hx_mem hx, max_self,
      Real.log_one]

/-- Triangle inequality for `hilbertDist` on a Birkhoff–Thompson part of a closed salient cone. -/
theorem hilbertDist_triangle {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hxy : SamePart K x y)
    (hyz : SamePart K y z) :
    hilbertDist K x z ≤ hilbertDist K x y + hilbertDist K y z := by
  by_cases hz : z = 0
  · subst hz
    obtain rfl := (samePart_zero_right_iff_eq_zero hK_sal).mp hyz
    obtain rfl := (samePart_zero_right_iff_eq_zero hK_sal).mp hxy
    simp
  · have hy := SamePart.left_ne_zero hK_sal hyz hz
    have hx := SamePart.left_ne_zero hK_sal hxy hy
    have hxz := hxy.trans hyz
    rw [hilbertDist_eq_log_mul hK_closed hK_sal hxz hz,
      hilbertDist_eq_log_mul hK_closed hK_sal hxy hy,
      hilbertDist_eq_log_mul hK_closed hK_sal hyz hz]
    have h1 := maxRatio_pos hK_sal hxy hy; have h2 := maxRatio_pos hK_sal hxy.symm hx
    have h3 := maxRatio_pos hK_sal hyz hz; have h4 := maxRatio_pos hK_sal hyz.symm hy
    have h5 := maxRatio_pos hK_sal hxz hz; have h6 := maxRatio_pos hK_sal hxz.symm hx
    rw [← Real.log_mul (mul_pos h1 h2).ne' (mul_pos h3 h4).ne']
    apply Real.log_le_log (mul_pos h5 h6)
    calc maxRatio K x z * maxRatio K z x
        ≤ (maxRatio K x y * maxRatio K y z) * (maxRatio K z y * maxRatio K y x) :=
          mul_le_mul (maxRatio_mul_le hK_closed hK_sal hxy hyz hz)
            (maxRatio_mul_le hK_closed hK_sal hyz.symm hxy.symm hx) h6.le (mul_pos h1 h3).le
      _ = maxRatio K x y * maxRatio K y x * (maxRatio K y z * maxRatio K z y) := by ring

/-- Triangle inequality for `thompsonDist` on a Birkhoff–Thompson part of a closed salient cone. -/
theorem thompsonDist_triangle {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hxy : SamePart K x y)
    (hyz : SamePart K y z) :
    thompsonDist K x z ≤ thompsonDist K x y + thompsonDist K y z := by
  by_cases hz : z = 0
  · subst hz
    obtain rfl := (samePart_zero_right_iff_eq_zero hK_sal).mp hyz
    obtain rfl := (samePart_zero_right_iff_eq_zero hK_sal).mp hxy
    simp
  · have hy := SamePart.left_ne_zero hK_sal hyz hz
    have hx := SamePart.left_ne_zero hK_sal hxy hy
    have hxz := hxy.trans hyz
    rw [thompsonDist_eq_log_max hz, thompsonDist_eq_log_max hy, thompsonDist_eq_log_max hz]
    have h3 := maxRatio_pos hK_sal hyz hz; have h4 := maxRatio_pos hK_sal hyz.symm hy
    have hmax1 : 0 < max (maxRatio K x y) (maxRatio K y x) :=
      lt_max_of_lt_left (maxRatio_pos hK_sal hxy hy)
    have hmax2 : 0 < max (maxRatio K y z) (maxRatio K z y) := lt_max_of_lt_left h3
    rw [← Real.log_mul hmax1.ne' hmax2.ne']
    refine Real.log_le_log (lt_max_of_lt_left (maxRatio_pos hK_sal hxz hz)) (max_le ?_ ?_)
    · exact (maxRatio_mul_le hK_closed hK_sal hxy hyz hz).trans
        (mul_le_mul (le_max_left _ _) (le_max_left _ _) h3.le hmax1.le)
    · exact (maxRatio_mul_le hK_closed hK_sal hyz.symm hxy.symm hx).trans <| by
        rw [mul_comm]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) h4.le hmax1.le

/-- Scale invariance of `hilbertDist` in the first argument under positive scalar multiplication. -/
theorem hilbertDist_smul_left {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    hilbertDist K (c • x) y = hilbertDist K x y := by
  rw [hilbertDist_eq_log_mul hK_closed hK_sal (hxy.smul_left hc) hy,
    hilbertDist_eq_log_mul hK_closed hK_sal hxy hy,
    maxRatio_smul_left hK_closed hK_sal hxy hy hc,
    maxRatio_smul_right hK_closed hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy) hc]
  congr 1; field_simp [hc.ne']

/-- Scale invariance of `hilbertDist` in the second argument under positive scalar
multiplication. -/
theorem hilbertDist_smul_right {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    hilbertDist K x (c • y) = hilbertDist K x y := by
  rw [hilbertDist_comm hK_closed hK_sal (hxy.smul_right hc),
    hilbertDist_smul_left hK_closed hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy) hc,
    hilbertDist_comm hK_closed hK_sal hxy.symm]

/-- Projective definiteness of `hilbertDist`: on a Birkhoff–Thompson part of a closed salient cone
with $y \ne 0$, $d_H(x, y) = 0$ if and only if $x = c \cdot y$ for some $c > 0$. -/
theorem hilbertDist_eq_zero_iff {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    hilbertDist K x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc, hEq⟩ ↦ ?_⟩
  · rw [hilbertDist_of_ne_zero (fun h ↦ hy h.2)] at h0
    have hm_pos := minRatio_pos hK_sal hxy hy
    have hM_pos := maxRatio_pos hK_sal hxy hy
    have hdiv_pos := div_pos hM_pos hm_pos
    have hdiv_eq : maxRatio K x y / minRatio K x y = 1 :=
      (Real.log_eq_zero.mp h0).resolve_left hdiv_pos.ne' |>.resolve_right (by linarith)
    have hEq_Mm : maxRatio K x y = minRatio K x y := (div_eq_one_iff_eq hm_pos.ne').mp hdiv_eq
    refine ⟨maxRatio K x y, hM_pos, ?_⟩
    have h1 := maxRatio_smul_sub_mem hK_closed hK_sal hxy hy
    have h2 : -(maxRatio K x y • y - x) ∈ K := by
      rw [neg_sub, hEq_Mm]; exact sub_minRatio_smul_mem hK_closed hK_sal hxy hy
    by_contra hne_xy
    exact hK_sal _ h1 (sub_ne_zero.mpr (Ne.symm hne_xy)) h2
  · subst hEq
    rw [hilbertDist_smul_left hK_closed hK_sal
      (SamePart.refl hxy.right_mem) hy hc,
      hilbertDist_self hK_closed hK_sal hxy.right_mem]

/-- Definiteness of `thompsonDist`: on a Birkhoff–Thompson part of a closed salient cone,
$d_T(x, y) = 0$ if and only if $x = y$. -/
theorem thompsonDist_eq_zero_iff {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hxy : SamePart K x y) :
    thompsonDist K x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ thompsonDist_self hK_closed hK_sal hxy.left_mem⟩
  by_cases hy : y = 0
  · subst hy; exact (samePart_zero_right_iff_eq_zero hK_sal).mp hxy
  · have hx := SamePart.left_ne_zero hK_sal hxy hy
    rw [thompsonDist_eq_log_max hy] at h0
    have hmax_pos : 0 < max (maxRatio K x y) (maxRatio K y x) :=
      lt_max_of_lt_left (maxRatio_pos hK_sal hxy hy)
    have hmax_eq : max (maxRatio K x y) (maxRatio K y x) = 1 :=
      (Real.log_eq_zero.mp h0).resolve_left hmax_pos.ne' |>.resolve_right (by linarith)
    have h1 : y - x ∈ K := by
      simpa using (maxRatio_le_iff hK_closed hK_sal hxy hy zero_lt_one).mp
        ((le_max_left _ _).trans_eq hmax_eq)
    have h2 : -(y - x) ∈ K := by
      rw [neg_sub]
      simpa using (maxRatio_le_iff hK_closed hK_sal hxy.symm hx zero_lt_one).mp
        ((le_max_right _ _).trans_eq hmax_eq)
    by_contra hne
    exact hK_sal _ h1 (sub_ne_zero.mpr (Ne.symm hne)) h2

/-- Every two points in the topological interior of a pointed cone $K$ lie in the same
Birkhoff–Thompson part of $K$. -/
theorem samePart_of_mem_interior {K : _root_.PointedCone ℝ V} {x y : V}
    (hx : x ∈ interior (K : Set V)) (hy : y ∈ interior (K : Set V)) :
    SamePart K x y := by
  have hdom : ∀ u ∈ interior (K : Set V), ∀ v : V, ∃ b : ℝ, 0 < b ∧ b • u - v ∈ K := by
    intro u hu v
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let b : ℝ := (‖v‖ + 1) / δ
    have hb : 0 < b := div_pos (by positivity) hδ
    refine ⟨b, hb, ?_⟩
    have hmem : u - b⁻¹ • v ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hb).le]
      have : b⁻¹ * ‖v‖ = δ * (‖v‖ / (‖v‖ + 1)) := by simp [b, div_eq_mul_inv]; ring
      rw [this]
      have hlt : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hsmul := K.smul_mem hb.le hmem
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at hsmul
  obtain ⟨b, hb, hbx⟩ := hdom x hx y
  obtain ⟨a, ha, hay⟩ := hdom y hy x
  exact ⟨interior_subset hx, interior_subset hy, a, b, ha, hb, hbx, hay⟩

/-- In a nontrivial real normed space, the apex $0$ does not lie in the interior of any salient
pointed cone. -/
theorem not_zero_mem_interior_of_salient [Nontrivial V] {K : _root_.PointedCone ℝ V}
    (hK_sal : (K : ConvexCone ℝ V).Salient) :
    (0 : V) ∉ interior (K : Set V) := by
  intro h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let t : ℝ := δ / (2 * ‖v‖)
  have ht : 0 < t := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hv))
  have htv_norm : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖v‖ = δ / 2 := by dsimp [t]; field_simp [(norm_pos_iff.mpr hv).ne']
    linarith
  exact hK_sal (t • v) (hball (by simpa [Metric.mem_ball, dist_eq_norm] using htv_norm))
    (smul_ne_zero ht.ne' hv) (hball (by simpa [Metric.mem_ball, dist_eq_norm] using htv_norm))

/-- Condition~(C) for the Hilbert projective distance: for any $x, y, z$ in the same nonzero
Birkhoff–Thompson part of a closed salient cone and any $s \in [0, 1]$,
$d_H(s x + (1 - s) y, z) \le \max\{d_H(x, z), d_H(y, z)\}$. -/
theorem hilbertDist_convex_combo_le_max {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hxz : SamePart K x z)
    (hyz : SamePart K y z) (hz : z ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hilbertDist K (s • x + (1 - s) • y) z ≤ max (hilbertDist K x z) (hilbertDist K y z) := by
  set w := s • x + (1 - s) • y
  have hwz : SamePart K w z :=
    (convex_setOf_samePart K z hxz.symm hyz.symm
      hs.1 (sub_nonneg.mpr hs.2) (by ring)).symm
  set α₁ := minRatio K x z; set β₁ := maxRatio K x z
  set α₂ := minRatio K y z; set β₂ := maxRatio K y z
  have hα₁ := minRatio_pos hK_sal hxz hz; have hα₂ := minRatio_pos hK_sal hyz hz
  have hβ₁ := maxRatio_pos hK_sal hxz hz; have hβ₂ := maxRatio_pos hK_sal hyz hz
  set αs := s * α₁ + (1 - s) * α₂; set βs := s * β₁ + (1 - s) * β₂
  have hpos_combo : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < s * p + (1 - s) * q := fun hp hq ↦ by
    by_cases hs0 : s = 0
    · simp [hs0, hq]
    · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), mul_nonneg (sub_nonneg.mpr hs.2) hq.le]
  have hαs_pos : 0 < αs := hpos_combo hα₁ hα₂
  have hβs_pos : 0 < βs := hpos_combo hβ₁ hβ₂
  have hαs_le : αs ≤ minRatio K w z := by
    rw [le_minRatio_iff hK_closed hK_sal hwz hz hαs_pos]
    have hadd := K.add_mem (K.smul_mem hs.1 (sub_minRatio_smul_mem hK_closed hK_sal hxz hz))
      (K.smul_mem (sub_nonneg.mpr hs.2) (sub_minRatio_smul_mem hK_closed hK_sal hyz hz))
    rwa [show s • (x - α₁ • z) + (1 - s) • (y - α₂ • z) = w - αs • z by
      simp only [w, αs, smul_sub, ← mul_smul, add_smul]; abel] at hadd
  have hβs_ge : maxRatio K w z ≤ βs := by
    rw [maxRatio_le_iff hK_closed hK_sal hwz hz hβs_pos]
    have hadd := K.add_mem (K.smul_mem hs.1 (maxRatio_smul_sub_mem hK_closed hK_sal hxz hz))
      (K.smul_mem (sub_nonneg.mpr hs.2) (maxRatio_smul_sub_mem hK_closed hK_sal hyz hz))
    rwa [show s • (β₁ • z - x) + (1 - s) • (β₂ • z - y) = βs • z - w by
      simp only [w, βs, smul_sub, ← mul_smul, add_smul]; abel] at hadd
  set r := max (hilbertDist K x z) (hilbertDist K y z)
  have h1 : β₁ / α₁ ≤ Real.exp r := by
    rw [← Real.log_le_iff_le_exp (div_pos hβ₁ hα₁), ← hilbertDist_of_ne_zero (fun h ↦ hz h.2)]
    exact le_max_left _ _
  have h2 : β₂ / α₂ ≤ Real.exp r := by
    rw [← Real.log_le_iff_le_exp (div_pos hβ₂ hα₂), ← hilbertDist_of_ne_zero (fun h ↦ hz h.2)]
    exact le_max_right _ _
  have hβs_le : βs ≤ Real.exp r * αs := by
    have hβ₁_le := (div_le_iff₀ hα₁).mp h1
    have hβ₂_le := (div_le_iff₀ hα₂).mp h2
    dsimp only [βs, αs]; nlinarith [hs.1, sub_nonneg.mpr hs.2]
  rw [hilbertDist_of_ne_zero (fun h ↦ hz h.2)]
  exact (Real.log_le_iff_le_exp (div_pos (maxRatio_pos hK_sal hwz hz)
    (minRatio_pos hK_sal hwz hz))).mpr <|
    (div_le_div₀ hβs_pos.le hβs_ge hαs_pos hαs_le).trans ((div_le_iff₀ hαs_pos).mpr hβs_le)

/-- Condition~(C) for the Thompson metric: for any $x, y, z$ in the same nonzero
Birkhoff–Thompson part of a closed salient cone and any $s \in [0, 1]$,
$d_T(s x + (1 - s) y, z) \le \max\{d_T(x, z), d_T(y, z)\}$. -/
theorem thompsonDist_convex_combo_le_max {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hxz : SamePart K x z)
    (hyz : SamePart K y z) (hz : z ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    thompsonDist K (s • x + (1 - s) • y) z ≤ max (thompsonDist K x z) (thompsonDist K y z) := by
  set w := s • x + (1 - s) • y
  have hwz : SamePart K w z :=
    (convex_setOf_samePart K z hxz.symm hyz.symm
      hs.1 (sub_nonneg.mpr hs.2) (by ring)).symm
  have hw := SamePart.left_ne_zero hK_sal hwz hz
  set r := max (thompsonDist K x z) (thompsonDist K y z)
  have hexp_pos := Real.exp_pos r
  have hinv_pos := Real.exp_pos (-r)
  have hbound : ∀ u, SamePart K u z → thompsonDist K u z ≤ r →
      Real.exp r • z - u ∈ K ∧ u - Real.exp (-r) • z ∈ K := by
    intro u huz hle
    rw [thompsonDist_eq_log_max hz] at hle
    have hmax_le := (Real.log_le_iff_le_exp
      (lt_max_of_lt_left (maxRatio_pos hK_sal huz hz))).mp hle
    refine ⟨(maxRatio_le_iff hK_closed hK_sal huz hz hexp_pos).mp
        ((le_max_left _ _).trans hmax_le), ?_⟩
    rw [← le_minRatio_iff hK_closed hK_sal huz hz hinv_pos,
      minRatio_eq_inv_maxRatio hK_closed hK_sal huz hz, Real.exp_neg]
    exact inv_anti₀ (maxRatio_pos hK_sal huz.symm (SamePart.left_ne_zero hK_sal huz hz))
      ((le_max_right _ _).trans hmax_le)
  obtain ⟨hx_hi, hx_lo⟩ := hbound x hxz (le_max_left _ _)
  obtain ⟨hy_hi, hy_lo⟩ := hbound y hyz (le_max_right _ _)
  have hw_hi : Real.exp r • z - w ∈ K := by
    have hadd := K.add_mem (K.smul_mem hs.1 hx_hi) (K.smul_mem (sub_nonneg.mpr hs.2) hy_hi)
    rwa [show s • (Real.exp r • z - x) + (1 - s) • (Real.exp r • z - y) = Real.exp r • z - w by
      simp only [w, smul_sub, ← mul_smul]; rw [← add_sub_add_comm, ← add_smul]
      congr 2; ring] at hadd
  have hw_lo : w - Real.exp (-r) • z ∈ K := by
    have hadd := K.add_mem (K.smul_mem hs.1 hx_lo) (K.smul_mem (sub_nonneg.mpr hs.2) hy_lo)
    rwa [show s • (x - Real.exp (-r) • z) + (1 - s) • (y - Real.exp (-r) • z) =
        w - Real.exp (-r) • z by
      simp only [w, smul_sub, ← mul_smul]; rw [← add_sub_add_comm, ← add_smul]
      congr 2; ring] at hadd
  have hMwz := (maxRatio_le_iff hK_closed hK_sal hwz hz hexp_pos).mpr hw_hi
  have hMzw : maxRatio K z w ≤ Real.exp r := by
    have hle := (le_minRatio_iff hK_closed hK_sal hwz hz hinv_pos).mpr hw_lo
    rw [minRatio_eq_inv_maxRatio hK_closed hK_sal hwz hz, Real.exp_neg] at hle
    exact (inv_le_inv₀ hexp_pos (maxRatio_pos hK_sal hwz.symm hw)).mp hle
  rw [thompsonDist_eq_log_max hz]
  exact (Real.log_le_iff_le_exp (lt_max_of_lt_left (maxRatio_pos hK_sal hwz hz))).mpr
    (max_le hMwz hMzw)

end ConeDistanceProperties

/-! ### Norm bounds from Thompson distance on normal cones -/

section NormComparison

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Quantitative norm-difference bound from Thompson distance on a closed normal cone: if $K$ is
closed and normal with constant $C > 0$, then for $x, y$ in the same nonzero part of $K$,
$\|x - y\| \le (2 C + 1) (e^{d_T(x, y)} - 1) \|y\|$. -/
theorem norm_sub_le_of_thompsonDist {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) {C : ℝ} (hC : 0 < C)
    (hC_norm : ∀ u ∈ K, ∀ v ∈ K, ‖u‖ ≤ C * ‖u + v‖)
    {x y : V} (hxy : SamePart K x y) (hy : y ≠ 0) :
    ‖x - y‖ ≤ (2 * C + 1) * (Real.exp (thompsonDist K x y) - 1) * ‖y‖ := by
  have hK_sal := IsNormalCone.salient ⟨C, hC, hC_norm⟩
  set r := thompsonDist K x y
  have hr := thompsonDist_nonneg hK_closed hK_sal hxy
  have hexp_ge : 1 ≤ Real.exp r := Real.one_le_exp hr
  have hinv_le : Real.exp (-r) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hexp_ge
  have hmax_le : max (maxRatio K x y) (maxRatio K y x) ≤ Real.exp r :=
    (Real.log_le_iff_le_exp (lt_max_of_lt_left (maxRatio_pos hK_sal hxy hy))).mp
      (by rw [← thompsonDist_eq_log_max hy])
  have hhi : Real.exp r • y - x ∈ K :=
    (maxRatio_le_iff hK_closed hK_sal hxy hy (Real.exp_pos r)).mp ((le_max_left _ _).trans hmax_le)
  have hlo : x - Real.exp (-r) • y ∈ K := by
    rw [← le_minRatio_iff hK_closed hK_sal hxy hy (Real.exp_pos (-r)),
      minRatio_eq_inv_maxRatio hK_closed hK_sal hxy hy, Real.exp_neg]
    exact inv_anti₀ (maxRatio_pos hK_sal hxy.symm (SamePart.left_ne_zero hK_sal hxy hy))
      ((le_max_right _ _).trans hmax_le)
  have hnorm_lo : ‖x - Real.exp (-r) • y‖ ≤ C * (Real.exp r - Real.exp (-r)) * ‖y‖ := by
    have hle := hC_norm _ hlo _ hhi
    have heq : (x - Real.exp (-r) • y) + (Real.exp r • y - x) = (Real.exp r - Real.exp (-r)) • y :=
      by rw [sub_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), ← mul_assoc] at hle
    exact hle
  have hnorm_tri : ‖x - y‖ ≤ ‖x - Real.exp (-r) • y‖ + (1 - Real.exp (-r)) * ‖y‖ := by
    have heq : x - y = (x - Real.exp (-r) • y) + (Real.exp (-r) - 1) • y := by
      rw [sub_smul, one_smul]; abel
    rw [heq]
    calc ‖(x - Real.exp (-r) • y) + (Real.exp (-r) - 1) • y‖
        ≤ ‖x - Real.exp (-r) • y‖ + ‖(Real.exp (-r) - 1) • y‖ := norm_add_le _ _
      _ = ‖x - Real.exp (-r) • y‖ + (1 - Real.exp (-r)) * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have h1_sub : 1 - Real.exp (-r) ≤ Real.exp r - 1 := by
    have hmul : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hdiff_le : Real.exp r - Real.exp (-r) ≤ 2 * (Real.exp r - 1) := by linarith
  have hCy : 0 ≤ C * ‖y‖ := mul_nonneg hC.le (norm_nonneg y)
  have hterm1 : C * (Real.exp r - Real.exp (-r)) * ‖y‖ ≤ C * (2 * (Real.exp r - 1)) * ‖y‖ := by
    have := mul_le_mul_of_nonneg_left hdiff_le hCy; linarith
  have hterm2 : (1 - Real.exp (-r)) * ‖y‖ ≤ (Real.exp r - 1) * ‖y‖ :=
    mul_le_mul_of_nonneg_right h1_sub (norm_nonneg y)
  linarith

/-- Quantitative upper bound on `thompsonDist` from a norm neighborhood inside `interior K`:
if `Metric.ball x δ ⊆ K` with `δ > 0`, and `‖y - x‖ < (1 - exp (-t)) * δ` for `t > 0`, then
`y ∈ interior K` and `thompsonDist K x y ≤ t`. -/
theorem thompsonDist_le_of_norm_sub_lt {K : _root_.PointedCone ℝ V}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y : V} (hx : x ∈ interior (K : Set V)) (hx0 : x ≠ 0)
    {δ t : ℝ} (hδ : 0 < δ) (hball : Metric.ball x δ ⊆ (K : Set V)) (ht : 0 < t)
    (hdist : ‖y - x‖ < (1 - Real.exp (-t)) * δ) :
    y ∈ interior (K : Set V) ∧ thompsonDist K x y ≤ t := by
  have hε_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hcoeff : 1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
    rw [Real.exp_neg]; field_simp [hexp_pos.ne']
  have h1_lt : ‖y - x‖ < δ := by nlinarith [Real.exp_pos (-t)]
  have hy_int : y ∈ interior (K : Set V) :=
    mem_interior.mpr ⟨Metric.ball x δ, hball, Metric.isOpen_ball,
      by rwa [Metric.mem_ball, dist_eq_norm]⟩
  have hxy := samePart_of_mem_interior hx hy_int
  have hy0 := SamePart.left_ne_zero hK_sal hxy.symm hx0
  have hMxy : maxRatio K x y ≤ Real.exp t := by
    rw [maxRatio_le_iff hK_closed hK_sal hxy hy0 hexp_pos]
    have hmem : x + (Real.exp t / (Real.exp t - 1)) • (y - x) ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hexp_pos hε_pos).le]
      rw [hcoeff] at hdist
      calc Real.exp t / (Real.exp t - 1) * ‖y - x‖
          < Real.exp t / (Real.exp t - 1) * ((Real.exp t - 1) / Real.exp t * δ) :=
            mul_lt_mul_of_pos_left hdist (div_pos hexp_pos hε_pos)
        _ = δ := by field_simp [hexp_pos.ne', hε_pos.ne']
    have hsmul := K.smul_mem hε_pos.le hmem
    rwa [show (Real.exp t - 1) • (x + (Real.exp t / (Real.exp t - 1)) • (y - x)) =
        Real.exp t • y - x by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hε_pos.ne', sub_smul, one_smul, smul_sub]; abel]
      at hsmul
  have hMyx : maxRatio K y x ≤ Real.exp t := by
    rw [maxRatio_le_iff hK_closed hK_sal hxy.symm hx0 hexp_pos]
    have hmem : x + (Real.exp t - 1)⁻¹ • (x - y) ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hε_pos).le, norm_sub_rev]
      rw [hcoeff] at hdist
      have hdist' : ‖y - x‖ < (Real.exp t - 1) * δ :=
        lt_of_lt_of_le hdist (by nlinarith [div_le_self hε_pos.le (Real.one_le_exp ht.le)])
      calc (Real.exp t - 1)⁻¹ * ‖y - x‖
          < (Real.exp t - 1)⁻¹ * ((Real.exp t - 1) * δ) :=
            mul_lt_mul_of_pos_left hdist' (inv_pos.mpr hε_pos)
        _ = δ := by field_simp [hε_pos.ne']
    have hsmul := K.smul_mem hε_pos.le hmem
    rwa [show (Real.exp t - 1) • (x + (Real.exp t - 1)⁻¹ • (x - y)) = Real.exp t • x - y by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul, sub_smul, one_smul]; abel]
      at hsmul
  refine ⟨hy_int, ?_⟩
  rw [thompsonDist_eq_log_max hy0]
  exact (Real.log_le_iff_le_exp (lt_max_of_lt_left (maxRatio_pos hK_sal hxy hy0))).mpr
    (max_le hMxy hMyx)

end NormComparison

/-! ### Positive functional slices, metric spaces, topology, and completeness -/

section ConeSlice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open cone slice $\Sigma_\varphi^\circ = \{x \in \mathrm{int}(K) \mid \varphi(x) = 1\}$
associated to a pointed cone $K$ and a continuous linear functional $\varphi \in V^*$. -/
@[expose] def ConeSlice (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) : Set V :=
  {x : V | x ∈ interior (K : Set V) ∧ φ x = 1}

/-- Definitional equality for `PaperLib.PointedCone.ConeSlice`. -/
theorem coneSlice_def (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) :
    ConeSlice K φ = {x : V | x ∈ interior (K : Set V) ∧ φ x = 1} := rfl

/-- Membership characterization for `PaperLib.PointedCone.ConeSlice`. -/
@[simp, grind =]
theorem mem_coneSlice_iff {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ} {x : V} :
    x ∈ ConeSlice K φ ↔ x ∈ interior (K : Set V) ∧ φ x = 1 := Iff.rfl

/-- Every point of `ConeSlice K φ` is nonzero (since $\varphi(x) = 1 \ne 0 = \varphi(0)$). -/
theorem ne_zero_of_mem_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ} {x : V}
    (hx : x ∈ ConeSlice K φ) : x ≠ 0 := fun h0 ↦
  zero_ne_one (α := ℝ) (by simpa [h0] using hx.2)

/-- Every two points of `ConeSlice K φ` lie in the same Birkhoff–Thompson part of $K$. -/
theorem samePart_of_mem_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ} {x y : V}
    (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) : SamePart K x y :=
  samePart_of_mem_interior hx.1 hy.1

/-- On a slice determined by a nonnegative functional $\varphi$ on $K$, every upper ratio satisfies
$1 \le M(x/y)$. -/
theorem one_le_maxRatio_of_mem_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    (hφ : ∀ u ∈ K, 0 ≤ φ u) {x y : V} (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) :
    1 ≤ maxRatio K x y := by
  have h0 := hφ _ (maxRatio_smul_sub_mem hK_closed hK_sal (samePart_of_mem_coneSlice hx hy)
    (ne_zero_of_mem_coneSlice hy))
  rwa [map_sub, map_smul, smul_eq_mul, hx.2, hy.2, mul_one, sub_nonneg] at h0

/-- Bi-Lipschitz lower bound $d_H(x, y) / 2 \le d_T(x, y)$ on `ConeSlice K φ` when $\varphi \ge 0$
on $K$. -/
theorem half_hilbertDist_le_thompsonDist_of_mem_coneSlice {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    (hφ : ∀ u ∈ K, 0 ≤ φ u) {x y : V} (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) :
    1 / 2 * hilbertDist K x y ≤ thompsonDist K x y := by
  have hy0 := ne_zero_of_mem_coneSlice hy
  have hpos1 : 0 < maxRatio K x y :=
    lt_of_lt_of_le zero_lt_one (one_le_maxRatio_of_mem_coneSlice hK_closed hK_sal hφ hx hy)
  have hpos2 : 0 < maxRatio K y x :=
    lt_of_lt_of_le zero_lt_one (one_le_maxRatio_of_mem_coneSlice hK_closed hK_sal hφ hy hx)
  rw [hilbertDist_eq_log_mul hK_closed hK_sal (samePart_of_mem_coneSlice hx hy) hy0,
    thompsonDist_eq_log_max hy0, Real.log_mul hpos1.ne' hpos2.ne']
  linarith [Real.log_le_log hpos1 (le_max_left (maxRatio K x y) (maxRatio K y x)),
    Real.log_le_log hpos2 (le_max_right (maxRatio K x y) (maxRatio K y x))]

/-- Bi-Lipschitz upper bound $d_T(x, y) \le d_H(x, y)$ on `ConeSlice K φ` when $\varphi \ge 0$ on
$K$. -/
theorem thompsonDist_le_hilbertDist_of_mem_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    (hφ : ∀ u ∈ K, 0 ≤ φ u) {x y : V} (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) :
    thompsonDist K x y ≤ hilbertDist K x y := by
  have hy0 := ne_zero_of_mem_coneSlice hy
  have hM1 := one_le_maxRatio_of_mem_coneSlice hK_closed hK_sal hφ hx hy
  have hM2 := one_le_maxRatio_of_mem_coneSlice hK_closed hK_sal hφ hy hx
  rw [hilbertDist_eq_log_mul hK_closed hK_sal (samePart_of_mem_coneSlice hx hy) hy0,
    thompsonDist_eq_log_max hy0]
  exact Real.log_le_log (lt_max_of_lt_left (lt_of_lt_of_le zero_lt_one hM1))
    (max_le (by nlinarith) (by nlinarith))

/-- Condition~(C) for `hilbertDist` on `ConeSlice K φ`. -/
theorem hilbertDist_convex_combo_le_max_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) (hz : z ∈ ConeSlice K φ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hilbertDist K (s • x + (1 - s) • y) z ≤ max (hilbertDist K x z) (hilbertDist K y z) :=
  hilbertDist_convex_combo_le_max hK_closed hK_sal
    (samePart_of_mem_coneSlice hx hz) (samePart_of_mem_coneSlice hy hz)
    (ne_zero_of_mem_coneSlice hz) hs

/-- Condition~(C) for `thompsonDist` on `ConeSlice K φ`. -/
theorem thompsonDist_convex_combo_le_max_coneSlice {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {x y z : V} (hx : x ∈ ConeSlice K φ) (hy : y ∈ ConeSlice K φ) (hz : z ∈ ConeSlice K φ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    thompsonDist K (s • x + (1 - s) • y) z ≤ max (thompsonDist K x z) (thompsonDist K y z) :=
  thompsonDist_convex_combo_le_max hK_closed hK_sal
    (samePart_of_mem_coneSlice hx hz) (samePart_of_mem_coneSlice hy hz)
    (ne_zero_of_mem_coneSlice hz) hs

/-- Type synonym wrapping `{x : V // x ∈ ConeSlice K φ}` equipped with the Hilbert projective
metric `PaperLib.PointedCone.hilbertDist`, avoiding any `MetricSpace` diamond with
`Subtype.metricSpace`. -/
@[ext]
structure HilbertSlice (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) where
  /-- The underlying vector in `V`. -/
  val : V
  /-- Membership proof in `ConeSlice K φ`. -/
  property : val ∈ ConeSlice K φ

/-- Type synonym wrapping `{x : V // x ∈ ConeSlice K φ}` equipped with the Thompson metric
`PaperLib.PointedCone.thompsonDist`, avoiding any `MetricSpace` diamond with
`Subtype.metricSpace`. -/
@[ext]
structure ThompsonSlice (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) where
  /-- The underlying vector in `V`. -/
  val : V
  /-- Membership proof in `ConeSlice K φ`. -/
  property : val ∈ ConeSlice K φ

private theorem exists_delta_norm_lt_of_thompson {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_norm : IsNormalCone K)
    {x : V} (hx : x ∈ ConeSlice K φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ ConeSlice K φ, thompsonDist K y x < δ → ‖y - x‖ < ε := by
  obtain ⟨C, hC, hC_norm⟩ := hK_norm
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (ne_zero_of_mem_coneSlice hx)
  let η : ℝ := ε / ((2 * C + 1) * ‖x‖)
  have hη : 0 < η := div_pos hε (mul_pos (by linarith) hx_norm_pos)
  refine ⟨Real.log (1 + η), Real.log_pos (by linarith), fun y hy hT ↦ ?_⟩
  have hbound := norm_sub_le_of_thompsonDist hK_closed hC hC_norm
    (samePart_of_mem_coneSlice hy hx) (ne_zero_of_mem_coneSlice hx)
  have hexp_lt : Real.exp (thompsonDist K y x) - 1 < η := by
    have := Real.exp_lt_exp.mpr hT; rw [Real.exp_log (by linarith)] at this; linarith
  calc ‖y - x‖
      ≤ (2 * C + 1) * (Real.exp (thompsonDist K y x) - 1) * ‖x‖ := hbound
    _ < (2 * C + 1) * η * ‖x‖ := by
        have := mul_pos (by linarith : (0 : ℝ) < 2 * C + 1) hx_norm_pos; nlinarith
    _ = ε := by dsimp [η]; field_simp [(by linarith : (2 * C + 1 : ℝ) ≠ 0), hx_norm_pos.ne']

namespace HilbertSlice

/-- Underlying equivalence between `HilbertSlice K φ` and `{x : V // x ∈ ConeSlice K φ}`. -/
def equivSubtype (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) :
    HilbertSlice K φ ≃ {x : V // x ∈ ConeSlice K φ} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) (x : HilbertSlice K φ) :
    (equivSubtype K φ x).val = x.val := by rfl

@[simp, grind =]
theorem equivSubtype_symm_apply (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ)
    (x : {x : V // x ∈ ConeSlice K φ}) :
    ((equivSubtype K φ).symm x).val = x.val := by rfl

/-- The Hilbert projective metric on `HilbertSlice K φ` when $K$ is closed and salient. -/
noncomputable instance instMetricSpace {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [hK_closed : Fact (IsClosed (K : Set V))] [hK_sal : Fact (K : ConvexCone ℝ V).Salient] :
    MetricSpace (HilbertSlice K φ) where
  dist x y := hilbertDist K x.val y.val
  dist_self x := hilbertDist_self hK_closed.out hK_sal.out (interior_subset x.property.1)
  dist_comm x y := hilbertDist_comm hK_closed.out hK_sal.out
    (samePart_of_mem_coneSlice x.property y.property)
  dist_triangle x y z := hilbertDist_triangle hK_closed.out hK_sal.out
    (samePart_of_mem_coneSlice x.property y.property)
    (samePart_of_mem_coneSlice y.property z.property)
  eq_of_dist_eq_zero {x y} h0 := by
    obtain ⟨c, _, hEq⟩ := (hilbertDist_eq_zero_iff hK_closed.out hK_sal.out
      (samePart_of_mem_coneSlice x.property y.property) (ne_zero_of_mem_coneSlice y.property)).mp h0
    have hc1 : c = 1 := by
      have hφ := congrArg φ hEq
      rw [x.property.2, map_smul, smul_eq_mul, y.property.2, mul_one] at hφ
      exact hφ.symm
    ext; rw [hEq, hc1, one_smul]

/-- Definitional formula for distance in `HilbertSlice K φ`. -/
@[simp, grind =]
theorem dist_eq {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (x y : HilbertSlice K φ) : dist x y = hilbertDist K x.val y.val := rfl

/-- Homeomorphism between `HilbertSlice K φ` (with the Hilbert metric topology) and
`{x : V // x ∈ ConeSlice K φ}` (with the norm subspace topology), assuming $K$ is closed and normal
and $\varphi \ge 0$ on $K$. -/
noncomputable def homeomorphSubtype {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [hK_closed : Fact (IsClosed (K : Set V))] [hK_sal : Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (hφ : ∀ u ∈ K, 0 ≤ φ u) :
    HilbertSlice K φ ≃ₜ {x : V // x ∈ ConeSlice K φ} where
  toEquiv := equivSubtype K φ
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hle⟩ := exists_delta_norm_lt_of_thompson hK_closed.out hK_norm x.property hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [dist_eq] at hy
    have hT := lt_of_le_of_lt (thompsonDist_le_hilbertDist_of_mem_coneSlice hK_closed.out hK_sal.out
      hφ y.property x.property) hy
    change dist (⟨y.val, y.property⟩ : {u : V // u ∈ ConeSlice K φ}) ⟨x.val, x.property⟩ < ε
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hle y.val y.property hT
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp x.property.1)
    refine ⟨(1 - Real.exp (-(ε / 4))) * δ,
      mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hδ, fun y hy ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hy
    have hT := (thompsonDist_le_of_norm_sub_lt hK_closed.out hK_sal.out x.property.1
      (ne_zero_of_mem_coneSlice x.property) hδ hball (by positivity) hy).2
    have hH := half_hilbertDist_le_thompsonDist_of_mem_coneSlice hK_closed.out hK_sal.out hφ
      x.property y.property
    change hilbertDist K y.val x.val < ε
    rw [hilbertDist_comm hK_closed.out hK_sal.out (samePart_of_mem_coneSlice y.property x.property)]
    linarith

@[simp, grind =]
theorem homeomorphSubtype_apply {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (hφ : ∀ u ∈ K, 0 ≤ φ u) (x : HilbertSlice K φ) :
    (homeomorphSubtype hK_norm hφ x).val = x.val := by rfl

@[simp, grind =]
theorem homeomorphSubtype_symm_apply {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (hφ : ∀ u ∈ K, 0 ≤ φ u) (x : {x : V // x ∈ ConeSlice K φ}) :
    ((homeomorphSubtype hK_norm hφ).symm x).val = x.val := by rfl

end HilbertSlice

namespace ThompsonSlice

/-- Underlying equivalence between `ThompsonSlice K φ` and `{x : V // x ∈ ConeSlice K φ}`. -/
def equivSubtype (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) :
    ThompsonSlice K φ ≃ {x : V // x ∈ ConeSlice K φ} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ) (x : ThompsonSlice K φ) :
    (equivSubtype K φ x).val = x.val := by rfl

@[simp, grind =]
theorem equivSubtype_symm_apply (K : _root_.PointedCone ℝ V) (φ : V →L[ℝ] ℝ)
    (x : {x : V // x ∈ ConeSlice K φ}) :
    ((equivSubtype K φ).symm x).val = x.val := by rfl

/-- The Thompson metric on `ThompsonSlice K φ` when $K$ is closed and salient. -/
noncomputable instance instMetricSpace {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [hK_closed : Fact (IsClosed (K : Set V))] [hK_sal : Fact (K : ConvexCone ℝ V).Salient] :
    MetricSpace (ThompsonSlice K φ) where
  dist x y := thompsonDist K x.val y.val
  dist_self x := thompsonDist_self hK_closed.out hK_sal.out (interior_subset x.property.1)
  dist_comm x y := thompsonDist_comm K x.val y.val
  dist_triangle x y z := thompsonDist_triangle hK_closed.out hK_sal.out
    (samePart_of_mem_coneSlice x.property y.property)
    (samePart_of_mem_coneSlice y.property z.property)
  eq_of_dist_eq_zero {x y} h0 := by
    ext
    exact (thompsonDist_eq_zero_iff hK_closed.out hK_sal.out
      (samePart_of_mem_coneSlice x.property y.property)).mp h0

/-- Definitional formula for distance in `ThompsonSlice K φ`. -/
@[simp, grind =]
theorem dist_eq {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (x y : ThompsonSlice K φ) : dist x y = thompsonDist K x.val y.val := rfl

/-- Homeomorphism between `ThompsonSlice K φ` (with the Thompson metric topology) and
`{x : V // x ∈ ConeSlice K φ}` (with the norm subspace topology), assuming $K$ is closed and
normal. -/
noncomputable def homeomorphSubtype {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [hK_closed : Fact (IsClosed (K : Set V))] [hK_sal : Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) :
    ThompsonSlice K φ ≃ₜ {x : V // x ∈ ConeSlice K φ} where
  toEquiv := equivSubtype K φ
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hle⟩ := exists_delta_norm_lt_of_thompson hK_closed.out hK_norm x.property hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [dist_eq] at hy
    change dist (⟨y.val, y.property⟩ : {u : V // u ∈ ConeSlice K φ}) ⟨x.val, x.property⟩ < ε
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hle y.val y.property hy
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp x.property.1)
    refine ⟨(1 - Real.exp (-(ε / 2))) * δ,
      mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hδ, fun y hy ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hy
    have hT := (thompsonDist_le_of_norm_sub_lt hK_closed.out hK_sal.out x.property.1
      (ne_zero_of_mem_coneSlice x.property) hδ hball (by positivity) hy).2
    change thompsonDist K y.val x.val < ε
    rw [thompsonDist_comm]
    linarith

@[simp, grind =]
theorem homeomorphSubtype_apply {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (x : ThompsonSlice K φ) :
    (homeomorphSubtype hK_norm x).val = x.val := by rfl

@[simp, grind =]
theorem homeomorphSubtype_symm_apply {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (x : {x : V // x ∈ ConeSlice K φ}) :
    ((homeomorphSubtype hK_norm).symm x).val = x.val := by rfl

end ThompsonSlice

private theorem exp_smul_sub_mem_of_thompsonDist_le {K : _root_.PointedCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hK_closed : IsClosed (K : Set V)) (hK_sal : (K : ConvexCone ℝ V).Salient)
    {a b : V} (ha : a ∈ ConeSlice K φ) (hb : b ∈ ConeSlice K φ) {ε : ℝ}
    (hT : thompsonDist K a b ≤ ε) : Real.exp ε • b - a ∈ K := by
  have hsp := samePart_of_mem_coneSlice ha hb; have hb0 := ne_zero_of_mem_coneSlice hb
  rw [thompsonDist_eq_log_max hb0] at hT
  exact (maxRatio_le_iff hK_closed hK_sal hsp hb0 (Real.exp_pos ε)).mp <|
    (le_max_left _ _).trans <| (Real.log_le_iff_le_exp
      (lt_max_of_lt_left (maxRatio_pos hK_sal hsp hb0))).mp hT

private theorem cauchySeq_thompson_converges [CompleteSpace V] {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ} (hK_closed : IsClosed (K : Set V)) (hK_norm : IsNormalCone K)
    {u : ℕ → V} (hu_mem : ∀ n, u n ∈ ConeSlice K φ)
    (hu_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, thompsonDist K (u m) (u n) < ε) :
    ∃ x : V, x ∈ ConeSlice K φ ∧ Tendsto (fun n ↦ thompsonDist K (u n) x) atTop (𝓝 0) := by
  have hK_sal := hK_norm.salient
  obtain ⟨C, hC, hC_norm⟩ := hK_norm
  obtain ⟨N₀, hN₀⟩ := hu_cauchy 1 one_pos
  have hnorm_bdd : ∀ n ≥ N₀, ‖u n‖ ≤ C * Real.exp 1 * ‖u N₀‖ := fun n hn ↦ by
    have hdiff := exp_smul_sub_mem_of_thompsonDist_le hK_closed hK_sal (hu_mem n) (hu_mem N₀)
      (hN₀ n hn N₀ le_rfl).le
    have := hC_norm (u n) (interior_subset (hu_mem n).1) _ hdiff
    rwa [add_sub_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le, ← mul_assoc] at this
  let B : ℝ := max (C * Real.exp 1 * ‖u N₀‖) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_norm_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let η : ℝ := ε / ((2 * C + 1) * B)
    have hη : 0 < η := div_pos hε (mul_pos (by linarith) hB_pos)
    obtain ⟨N₁, hN₁⟩ := hu_cauchy (Real.log (1 + η)) (Real.log_pos (by linarith))
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    have hexp_lt : Real.exp (thompsonDist K (u m) (u n)) - 1 < η := by
      have := Real.exp_lt_exp.mpr (hN₁ m (le_trans (le_max_right _ _) hm) n
        (le_trans (le_max_right _ _) hn))
      rw [Real.exp_log (by linarith)] at this; linarith
    have hbound := norm_sub_le_of_thompsonDist hK_closed hC hC_norm
      (samePart_of_mem_coneSlice (hu_mem m) (hu_mem n)) (ne_zero_of_mem_coneSlice (hu_mem n))
    have hBn : ‖u n‖ ≤ B := (hnorm_bdd n (le_trans (le_max_left _ _) hn)).trans (le_max_left _ _)
    have hpos_exp : 0 ≤ Real.exp (thompsonDist K (u m) (u n)) - 1 := by
      linarith [Real.one_le_exp (thompsonDist_nonneg hK_closed hK_sal
        (samePart_of_mem_coneSlice (hu_mem m) (hu_mem n)))]
    rw [dist_eq_norm]
    calc ‖u m - u n‖
        ≤ (2 * C + 1) * (Real.exp (thompsonDist K (u m) (u n)) - 1) * ‖u n‖ := hbound
      _ ≤ (2 * C + 1) * (Real.exp (thompsonDist K (u m) (u n)) - 1) * B :=
          mul_le_mul_of_nonneg_left hBn (mul_nonneg (by linarith) hpos_exp)
      _ < (2 * C + 1) * η * B := by
          have := mul_pos (by linarith : (0 : ℝ) < 2 * C + 1) hB_pos; nlinarith
      _ = ε := by dsimp [η]; field_simp [(by linarith : (2 * C + 1 : ℝ) ≠ 0), hB_pos.ne']
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hu_norm_cauchy
  have hφx : φ x = 1 := tendsto_nhds_unique
    (by
      have hlim_φ : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ x)) :=
        (φ.continuous.tendsto x).comp hx_lim
      rwa [show (fun n ↦ φ (u n)) = fun _ ↦ (1 : ℝ) from funext fun n ↦ (hu_mem n).2] at hlim_φ)
    tendsto_const_nhds
  have hlimit_sandwich : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Real.exp ε • u n - x ∈ K ∧ Real.exp ε • x - u n ∈ K := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun n hn ↦ ⟨hK_closed.mem_of_tendsto (tendsto_const_nhds.sub hx_lim)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ exp_smul_sub_mem_of_thompsonDist_le hK_closed hK_sal
        (hu_mem m) (hu_mem n) (hN m hm n hn).le⟩),
      hK_closed.mem_of_tendsto ((hx_lim.const_smul (Real.exp ε)).sub tendsto_const_nhds)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ exp_smul_sub_mem_of_thompsonDist_le hK_closed hK_sal
        (hu_mem n) (hu_mem m) (hN n hn m hm).le⟩)⟩⟩
  have hx_int : x ∈ interior (K : Set V) := by
    obtain ⟨N, hN⟩ := hlimit_sandwich 1 one_pos
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hu_mem N).1)
    refine mem_interior.mpr ⟨Metric.ball x (Real.exp (-1) * r), fun v hv ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos (Real.exp_pos (-1)) hr)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hv_ball : u N + Real.exp 1 • (v - x) ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos 1).le]
      calc Real.exp 1 * ‖v - x‖
          < Real.exp 1 * (Real.exp (-1) * r) := mul_lt_mul_of_pos_left hv (Real.exp_pos 1)
        _ = r := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hsum := K.add_mem (hN N le_rfl).2 hv_ball
    rw [show (Real.exp 1 • x - u N) + (u N + Real.exp 1 • (v - x)) = Real.exp 1 • v by
      rw [smul_sub]; abel] at hsum
    have hscaled := K.smul_mem (Real.exp_pos (-1)).le hsum
    rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hscaled
  have hx_slice : x ∈ ConeSlice K φ := ⟨hx_int, hφx⟩
  refine ⟨x, hx_slice, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlimit_sandwich (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsp := samePart_of_mem_coneSlice (hu_mem n) hx_slice
  have hx0 := ne_zero_of_mem_coneSlice hx_slice
  have hM1 := (maxRatio_le_iff hK_closed hK_sal hsp hx0 (Real.exp_pos (ε / 2))).mpr (hN n hn).2
  have hM2 := (maxRatio_le_iff hK_closed hK_sal hsp.symm (ne_zero_of_mem_coneSlice (hu_mem n))
    (Real.exp_pos (ε / 2))).mpr (hN n hn).1
  have hT_le : thompsonDist K (u n) x ≤ ε / 2 := by
    rw [thompsonDist_eq_log_max hx0]
    exact (Real.log_le_iff_le_exp (lt_max_of_lt_left (maxRatio_pos hK_sal hsp hx0))).mpr
      (max_le hM1 hM2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thompsonDist_nonneg hK_closed hK_sal hsp)]
  linarith

/-- Completeness of `ThompsonSlice K φ` when $V$ is a Banach space and $K$ is closed and normal. -/
theorem ThompsonSlice.completeSpace_of_isNormalCone [CompleteSpace V] {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ} [hK_closed : Fact (IsClosed (K : Set V))]
    [Fact (K : ConvexCone ℝ V).Salient] (hK_norm : IsNormalCone K) :
    CompleteSpace (ThompsonSlice K φ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx_slice, hlim⟩ := cauchySeq_thompson_converges hK_closed.out hK_norm
    (fun n ↦ (u n).property) fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  exact ⟨⟨x, hx_slice⟩, tendsto_iff_dist_tendsto_zero.mpr hlim⟩

/-- `CompleteSpace` instance for `ThompsonSlice K φ` when $V$ is complete and $K$ is closed and
normal. -/
instance ThompsonSlice.instCompleteSpace [CompleteSpace V] {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    [hK_norm : Fact (IsNormalCone K)] :
    CompleteSpace (ThompsonSlice K φ) :=
  ThompsonSlice.completeSpace_of_isNormalCone hK_norm.out

/-- Completeness of `HilbertSlice K φ` when $V$ is a Banach space, $K$ is closed and normal, and
$\varphi \ge 0$ on $K$. -/
theorem HilbertSlice.completeSpace_of_isNormalCone [CompleteSpace V] {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ} [hK_closed : Fact (IsClosed (K : Set V))]
    [hK_sal : Fact (K : ConvexCone ℝ V).Salient]
    (hK_norm : IsNormalCone K) (hφ : ∀ u ∈ K, 0 ≤ φ u) :
    CompleteSpace (HilbertSlice K φ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx_slice, hlim⟩ := cauchySeq_thompson_converges hK_closed.out hK_norm
    (fun n ↦ (u n).property) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ lt_of_le_of_lt
        (thompsonDist_le_hilbertDist_of_mem_coneSlice hK_closed.out hK_sal.out hφ
          (u m).property (u n).property) (hN m hm n hn)⟩
  refine ⟨⟨x, hx_slice⟩, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hlim.const_mul (2 : ℝ))⟩
  have hhalf := half_hilbertDist_le_thompsonDist_of_mem_coneSlice hK_closed.out hK_sal.out hφ
    (u n).property hx_slice
  change hilbertDist K (u n).val x ≤ 2 * thompsonDist K (u n).val x
  linarith

/-- `CompleteSpace` instance for `HilbertSlice K φ` when $V$ is complete, $K$ is closed and normal,
and $\varphi \ge 0$ on $K$. -/
instance HilbertSlice.instCompleteSpace [CompleteSpace V] {K : _root_.PointedCone ℝ V}
    {φ : V →L[ℝ] ℝ}
    [Fact (IsClosed (K : Set V))] [Fact (K : ConvexCone ℝ V).Salient]
    [hK_norm : Fact (IsNormalCone K)] [hφ : Fact (∀ u ∈ K, 0 ≤ φ u)] :
    CompleteSpace (HilbertSlice K φ) :=
  HilbertSlice.completeSpace_of_isNormalCone hK_norm.out hφ.out

end ConeSlice

/-! ### Positive and negative witnesses on `ℝ × ℝ` -/

section QuadrantWitnesses

/-- The standard nonnegative quadrant cone $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$ in
$\mathbb{R} \times \mathbb{R}$ is a normal cone (with constant $C = 1$). -/
theorem isNormalCone_prod_positive_real :
    IsNormalCone ((_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)) := by
  refine ⟨1, one_pos, fun x hx y hy ↦ ?_⟩
  rw [one_mul]
  change max ‖x.1‖ ‖x.2‖ ≤ max ‖x.1 + y.1‖ ‖x.2 + y.2‖
  have hx1 : 0 ≤ x.1 := hx.1; have hx2 : 0 ≤ x.2 := hx.2
  have hy1 : 0 ≤ y.1 := hy.1; have hy2 : 0 ≤ y.2 := hy.2
  simp only [Real.norm_of_nonneg hx1, Real.norm_of_nonneg hx2,
    Real.norm_of_nonneg (add_nonneg hx1 hy1), Real.norm_of_nonneg (add_nonneg hx2 hy2)]
  exact max_le_max (by linarith) (by linarith)

/-- Negative witness for `IsNormalCone`: the improper cone $\top$ on $\mathbb{R} \times \mathbb{R}$
is not normal (since it is not salient). -/
theorem not_isNormalCone_top_real_prod :
    ¬ IsNormalCone (⊤ : _root_.PointedCone ℝ (ℝ × ℝ)) := fun h ↦
  h.salient ((1 : ℝ), (0 : ℝ)) trivial (by simp) trivial

private theorem quadrant_closed_interior :
    let K : _root_.PointedCone ℝ (ℝ × ℝ) :=
      (_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)
    IsClosed (K : Set (ℝ × ℝ)) ∧
      interior (K : Set (ℝ × ℝ)) = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  intro K
  have hEq : (K : Set (ℝ × ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := rfl
  refine ⟨by rw [hEq]; exact isClosed_Ici.prod isClosed_Ici, ?_⟩
  rw [hEq, interior_prod_eq, interior_Ici]

private theorem quadrant_maxRatios :
    let K : _root_.PointedCone ℝ (ℝ × ℝ) :=
      (_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)
    maxRatio K ((1 / 2 : ℝ), (1 / 2 : ℝ)) ((1 / 4 : ℝ), (3 / 4 : ℝ)) = 2 ∧
      maxRatio K ((1 / 4 : ℝ), (3 / 4 : ℝ)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) = 3 / 2 := by
  intro K
  obtain ⟨hK_closed, hK_int⟩ := quadrant_closed_interior
  have hK_sal := isNormalCone_prod_positive_real.salient
  have hxy :
      SamePart K ((1 / 2 : ℝ), (1 / 2 : ℝ)) ((1 / 4 : ℝ), (3 / 4 : ℝ)) :=
    samePart_of_mem_interior (by rw [hK_int]; exact ⟨by norm_num, by norm_num⟩)
      (by rw [hK_int]; exact ⟨by norm_num, by norm_num⟩)
  have hx0 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have hy0 : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ≠ 0 := by norm_num
  refine ⟨le_antisymm ((maxRatio_le_iff hK_closed hK_sal hxy hy0 two_pos).mpr
      ⟨by change (0 : ℝ) ≤ 2 * (1 / 4) - 1 / 2; norm_num,
       by change (0 : ℝ) ≤ 2 * (3 / 4) - 1 / 2; norm_num⟩) ?_,
    le_antisymm ((maxRatio_le_iff hK_closed hK_sal hxy.symm hx0 (by norm_num)).mpr
      ⟨by change (0 : ℝ) ≤ (3 / 2) * (1 / 2) - 1 / 4; norm_num,
       by change (0 : ℝ) ≤ (3 / 2) * (1 / 2) - 3 / 4; norm_num⟩) ?_⟩
  · have h1 : (0 : ℝ) ≤ maxRatio K (1 / 2, 1 / 2) (1 / 4, 3 / 4) * (1 / 4) - 1 / 2 :=
      (maxRatio_smul_sub_mem hK_closed hK_sal hxy hy0).1
    linarith
  · have h2 : (0 : ℝ) ≤ maxRatio K (1 / 4, 3 / 4) (1 / 2, 1 / 2) * (1 / 2) - 3 / 4 :=
      (maxRatio_smul_sub_mem hK_closed hK_sal hxy.symm hx0).2
    linarith

/-- Positive witness on the standard quadrant cone in $\mathbb{R} \times \mathbb{R}$: for the
simplex slice $\varphi(u, v) = u + v$, the interior points $x = (1/2, 1/2)$ and $y = (1/4, 3/4)$
satisfy $d_H(x, y) = \log 3$. -/
private theorem hilbertDist_quadrant_witness :
    let K : _root_.PointedCone ℝ (ℝ × ℝ) :=
      (_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)
    let φ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ ConeSlice K φ ∧
      ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ ConeSlice K φ ∧
      hilbertDist K ((1 / 2 : ℝ), (1 / 2 : ℝ)) ((1 / 4 : ℝ), (3 / 4 : ℝ)) = Real.log 3 := by
  intro K φ
  obtain ⟨hK_closed, hK_int⟩ := quadrant_closed_interior
  have hx : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ ConeSlice K φ :=
    ⟨by rw [hK_int]; exact ⟨by norm_num, by norm_num⟩, by change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num⟩
  have hy : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ ConeSlice K φ :=
    ⟨by rw [hK_int]; exact ⟨by norm_num, by norm_num⟩, by change (1 / 4 : ℝ) + 3 / 4 = 1; norm_num⟩
  obtain ⟨hM1, hM2⟩ := quadrant_maxRatios
  refine ⟨hx, hy, ?_⟩
  rw [hilbertDist_eq_log_mul hK_closed isNormalCone_prod_positive_real.salient
    (samePart_of_mem_coneSlice hx hy) (ne_zero_of_mem_coneSlice hy), hM1, hM2]
  norm_num

/-- Positive witness for Thompson distance on the standard quadrant cone in
$\mathbb{R} \times \mathbb{R}$: $d_T((1/2, 1/2), (1/4, 3/4)) = \log 2$. -/
private theorem thompsonDist_quadrant_witness :
    let K : _root_.PointedCone ℝ (ℝ × ℝ) :=
      (_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)
    thompsonDist K ((1 / 2 : ℝ), (1 / 2 : ℝ)) ((1 / 4 : ℝ), (3 / 4 : ℝ)) = Real.log 2 := by
  intro K
  obtain ⟨hM1, hM2⟩ := quadrant_maxRatios
  rw [thompsonDist_eq_log_max (by norm_num : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ≠ 0), hM1, hM2,
    max_eq_left (by norm_num)]

/-- Negative witness for `ConeSlice`: the boundary point $(1, 0)$ satisfies $\varphi(1, 0) = 1$
yet does not belong to `ConeSlice K φ`. -/
theorem not_mem_coneSlice_quadrant_boundary :
    let K : _root_.PointedCone ℝ (ℝ × ℝ) :=
      (_root_.PointedCone.positive ℝ ℝ).prod (_root_.PointedCone.positive ℝ ℝ)
    let φ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    φ ((1 : ℝ), (0 : ℝ)) = 1 ∧ ((1 : ℝ), (0 : ℝ)) ∉ ConeSlice K φ := by
  intro K φ
  refine ⟨by change (1 : ℝ) + 0 = 1; norm_num, fun h ↦ ?_⟩
  have hmem := h.1
  rw [quadrant_closed_interior.2] at hmem
  exact lt_irrefl (0 : ℝ) hmem.2

end QuadrantWitnesses

end PaperLib.PointedCone
