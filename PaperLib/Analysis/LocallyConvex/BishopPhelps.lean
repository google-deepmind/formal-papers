module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Support Points of Convex Sets and the Bishop--Phelps Density Theorem

This module develops the theory of support points of convex sets in real topological vector spaces
and Banach spaces, proving the Bishop--Phelps support-point density theorem together with its
finite-dimensional exactness counterpart and the classical infinite-dimensional Hilbert-cube
counterexample in $\ell^2(\mathbb{N})$, all under standard Lean axioms.

Given a subset `s` of a real topological vector space `E`, a point `x ∈ s` is a *support point* of
`s` (`Convex.IsSupportPoint s x`) if some nonzero continuous linear functional `φ : StrongDual ℝ E`
attains its supremum over `s` at `x`. Every support point necessarily lies in `frontier s`, and when
`s` is convex with nonempty interior in a real topological vector space, every point of
`s \ interior s` is already a support point by open-set Hahn--Banach separation.

When `interior s = ∅`, finite and infinite dimensions diverge sharply:
- **Bishop--Phelps Theorem** (Bishop & Phelps, *Bull. Amer. Math. Soc.* 67 (1961), 97--98; Phelps,
  *J. Funct. Anal.* 17 (1974), 78--90): in any real Banach space `E`, the support points of a
  closed convex set `s` are dense in `frontier s` (and hence dense in `s` whenever
  `interior s = ∅`). The proof combines point-closed Hahn--Banach separation, the quantitative
  two-parameter Ekeland variational principle on `s`, and open-cone Hahn--Banach separation for the
  open Bishop--Phelps cone `{v : E | (1 / 2) * ‖v‖ < f v}`.
- **Finite-Dimensional Exactness**: in any finite-dimensional real normed space, if `s` is convex
  with `interior s = ∅`, then *every* point of `s` is a support point, so
  `{z | IsSupportPoint s z} = s \ interior s` for every convex set `s`.
- **Infinite-Dimensional Sharpness (Hilbert Cube in $\ell^2(\mathbb{N})$)** (Aliprantis & Border,
  *Infinite Dimensional Analysis* (2006)): the Hilbert cube
  `{x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |x n| ≤ (2⁻¹ : ℝ) ^ n}` in $\ell^2(\mathbb{N})$ is closed,
  bounded, and convex with empty interior and contains `0`, yet `0` is not a support point.

## Main declarations

- `Convex.IsSupportPoint`, `Convex.isSupportPoint_def`, `Convex.isSupportPoint_iff`,
  `Convex.IsSupportPoint.mem`, `Convex.IsSupportPoint.exists_strongDual`,
  `Convex.IsSupportPoint.notMem_interior`, `Convex.IsSupportPoint.mem_frontier`: support point
  predicate and topological boundary properties.
- `Convex.isSupportPoint_of_nonempty_interior`: exact support-point property at every point of
  `s \ interior s` when `interior s` is nonempty in a real topological vector space.
- `Convex.exists_isSupportPoint_dist_lt_of_mem_frontier`,
  `Convex.frontier_subset_closure_isSupportPoint`, `Convex.closure_isSupportPoint_eq_frontier`,
  `Convex.dense_isSupportPoint_of_interior_eq_empty`,
  `Convex.closure_isSupportPoint_eq_of_interior_eq_empty`: the **Bishop--Phelps Support Point
  Density Theorem** on real Banach spaces.
- `Convex.isSupportPoint_of_interior_eq_empty_of_finiteDimensional`,
  `Convex.isSupportPoint_of_notMem_interior_of_finiteDimensional`,
  `Convex.setOf_isSupportPoint_eq_frontier_of_finiteDimensional`: finite-dimensional exactness.
- `Convex.not_isSupportPoint_hilbertCube_zero`,
  `Convex.exists_isClosed_isBounded_interior_eq_empty_not_isSupportPoint`: Hilbert-cube sharpness
  witness on `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Yanglei Song, Berkan Dulek, Sinan Gezici, *Optimal Decision Rules for Composite Binary
  Hypothesis Testing under Neyman-Pearson Framework*, arXiv:2505.17851 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Set Topology

namespace Convex

/-! ### Support points and topological boundary properties -/

section Defs

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A point `x` is a *support point* of a subset `s` of a real topological vector space `E` if
`x ∈ s` and some nonzero continuous linear functional `φ : StrongDual ℝ E` attains its supremum
over `s` at `x` (`∀ y ∈ s, φ y ≤ φ x`). -/
def IsSupportPoint (s : Set E) (x : E) : Prop :=
  x ∈ s ∧ ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ y ∈ s, φ y ≤ φ x

/-- Definitional equality expanding `Convex.IsSupportPoint s x`. -/
theorem isSupportPoint_def (s : Set E) (x : E) :
    IsSupportPoint s x = (x ∈ s ∧ ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ y ∈ s, φ y ≤ φ x) :=
  propext Iff.rfl

/-- Characterization of `Convex.IsSupportPoint s x`. -/
theorem isSupportPoint_iff {s : Set E} {x : E} :
    IsSupportPoint s x ↔ x ∈ s ∧ ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ y ∈ s, φ y ≤ φ x :=
  Iff.rfl

/-- Every support point of `s` belongs to `s`. -/
theorem IsSupportPoint.mem {s : Set E} {x : E} (h : IsSupportPoint s x) : x ∈ s :=
  h.1

/-- Extraction of a nonzero supporting continuous linear functional at a support point. -/
theorem IsSupportPoint.exists_strongDual {s : Set E} {x : E} (h : IsSupportPoint s x) :
    ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ y ∈ s, φ y ≤ φ x :=
  h.2

end Defs

section TopologicalVectorSpace

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

/-- No support point of a set `s` in a real topological vector space can lie in `interior s`. -/
theorem IsSupportPoint.notMem_interior {s : Set E} {x : E} (h : IsSupportPoint s x) :
    x ∉ interior s := by
  rcases h with ⟨-, φ, hφ_ne, hmax⟩
  intro hx_int
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hφ_ne
  simp only [zero_apply] at hv
  obtain ⟨w, hw_pos⟩ : ∃ w : E, 0 < φ w := by
    rcases lt_trichotomy (φ v) 0 with hlt | heq | hgt
    · exact ⟨-v, by simp [hlt]⟩
    · exact absurd heq hv
    · exact ⟨v, hgt⟩
  have hcont : Continuous fun t : ℝ ↦ x + t • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ s :=
    (hcont.tendsto' 0 x (by simp)).eventually (mem_interior_iff_mem_nhds.mp hx_int)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : x + (δ / 2) • w ∈ s := hδ (y := δ / 2) (by
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ_pos)]
    linarith)
  have hle := hmax (x + (δ / 2) • w) hmem
  simp only [map_add, map_smul, smul_eq_mul] at hle
  have hpos : 0 < (δ / 2) * φ w := mul_pos (half_pos hδ_pos) hw_pos
  linarith

/-- Every support point of `s` in a real topological vector space belongs to `frontier s`. -/
theorem IsSupportPoint.mem_frontier {s : Set E} {x : E} (h : IsSupportPoint s x) :
    x ∈ frontier s :=
  ⟨subset_closure h.mem, h.notMem_interior⟩

/-- In a real topological vector space, if a convex set `s` has nonempty interior, then every
point `x ∈ s` outside `interior s` is an exact support point of `s`. -/
theorem isSupportPoint_of_nonempty_interior {s : Set E} (hs_conv : Convex ℝ s)
    (hs_int : (interior s).Nonempty) {x : E} (hx : x ∈ s) (hx_not_int : x ∉ interior s) :
    IsSupportPoint s x := by
  obtain ⟨φ, hφ_lt⟩ := geometric_hahn_banach_open_point hs_conv.interior isOpen_interior hx_not_int
  have ⟨y₀, hy₀⟩ := hs_int
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have := hφ_lt y₀ hy₀
    simp [h0] at this
  have hsub : closure (interior s) ⊆ {y : E | φ y ≤ φ x} :=
    closure_minimal (fun y hy ↦ (hφ_lt y hy).le) (isClosed_le φ.continuous continuous_const)
  rw [hs_conv.closure_interior_eq_closure_of_nonempty_interior hs_int] at hsub
  exact ⟨hx, φ, hφ_ne, fun y hy ↦ hsub (subset_closure hy)⟩

end TopologicalVectorSpace

/-! ### The Bishop--Phelps support-point density theorem -/

section BishopPhelps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isOpen_bishopPhelpsCone (f : StrongDual ℝ E) :
    IsOpen {v : E | (1 / 2 : ℝ) * ‖v‖ < f v} :=
  isOpen_lt (continuous_const.mul continuous_norm) f.continuous

private lemma convex_bishopPhelpsCone (f : StrongDual ℝ E) :
    Convex ℝ {v : E | (1 / 2 : ℝ) * ‖v‖ < f v} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hv₁ hv₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hv₂
  · calc
      (1 / 2 : ℝ) * ‖a • v₁ + b • v₂‖
        ≤ (1 / 2 : ℝ) * (‖a • v₁‖ + ‖b • v₂‖) := by
          gcongr
          exact norm_add_le _ _
      _ = a * ((1 / 2 : ℝ) * ‖v₁‖) + b * ((1 / 2 : ℝ) * ‖v₂‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          ring
      _ < a * f v₁ + b * f v₂ := by
          have h1 : a * ((1 / 2 : ℝ) * ‖v₁‖) < a * f v₁ := mul_lt_mul_of_pos_left hv₁ ha_pos
          have h2 : b * ((1 / 2 : ℝ) * ‖v₂‖) ≤ b * f v₂ := mul_le_mul_of_nonneg_left hv₂.le hb
          linarith
      _ = f (a • v₁ + b • v₂) := by simp [map_add, map_smul]

private lemma smul_mem_bishopPhelpsCone {f : StrongDual ℝ E} {v : E}
    (hv : v ∈ {w : E | (1 / 2 : ℝ) * ‖w‖ < f w}) {t : ℝ} (ht : 0 < t) :
    t • v ∈ {w : E | (1 / 2 : ℝ) * ‖w‖ < f w} := by
  simp only [mem_ofPred_eq] at hv ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_eq_mul]
  calc
    (1 / 2 : ℝ) * (t * ‖v‖) = t * ((1 / 2 : ℝ) * ‖v‖) := by ring
    _ < t * f v := mul_lt_mul_of_pos_left hv ht

private lemma nonempty_bishopPhelpsCone {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    {v : E | (1 / 2 : ℝ) * ‖v‖ < f v}.Nonempty := by
  obtain ⟨v₀, hv₀⟩ := f.exists_mul_lt_of_lt_opNorm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by rw [hf]; norm_num)
  rw [Real.norm_eq_abs] at hv₀
  rcases le_or_gt 0 (f v₀) with hnonneg | hneg
  · exact ⟨v₀, by rwa [abs_of_nonneg hnonneg] at hv₀⟩
  · refine ⟨-v₀, ?_⟩
    simp only [mem_ofPred_eq, norm_neg, map_neg]
    rwa [abs_of_neg hneg] at hv₀

/-- **Bishop--Phelps Support Point Density Theorem.** In a real Banach space `E`, for every closed
convex subset `s ⊆ E`, every boundary point `x ∈ frontier s`, and every `ε > 0`, there exists a
support point `z` of `s` with `dist z x < ε`. -/
theorem exists_isSupportPoint_dist_lt_of_mem_frontier [CompleteSpace E] {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) {x : E} (hx : x ∈ frontier s) {ε : ℝ}
    (hε : 0 < ε) : ∃ z, IsSupportPoint s z ∧ dist z x < ε := by
  have hx_mem : x ∈ s := hs_closed.closure_eq ▸ hx.1
  have hx_not_int : x ∉ interior s := hx.2
  have hnot_sub : ¬ Metric.ball x (ε / 4) ⊆ s := fun hsub ↦
    hx_not_int (mem_interior.mpr ⟨Metric.ball x (ε / 4), hsub, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨y₀, hy₀_ball, hy₀_notMem⟩ := not_subset.mp hnot_sub
  have hy₀_dist : dist y₀ x < ε / 4 := Metric.mem_ball.mp hy₀_ball
  obtain ⟨ψ, u, hψ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hs_conv hs_closed hy₀_notMem
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 := hψ_lt x hx_mem
    simp [h0] at h1 hu_lt
    linarith
  have hψ_norm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
  let f : StrongDual ℝ E := ‖ψ‖⁻¹ • ψ
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψ_norm_pos.le),
      inv_mul_cancel₀ hψ_norm_pos.ne']
  have hf_le : ∀ a ∈ s, f a ≤ f y₀ := fun a ha ↦ by
    simp only [f, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((hψ_lt a ha).trans hu_lt).le (inv_nonneg.mpr hψ_norm_pos.le)
  let φ_ek : E → ℝ := fun z ↦ -f z
  have hφ_lsc : LowerSemicontinuousOn φ_ek s :=
    f.continuous.neg.lowerSemicontinuous.lowerSemicontinuousOn s
  have hbdd : BddBelow (φ_ek '' s) := by
    refine ⟨-f y₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact neg_le_neg (hf_le a ha)
  have hinf_ge : -f y₀ ≤ sInf (φ_ek '' s) :=
    le_csInf ⟨φ_ek x, mem_image_of_mem φ_ek hx_mem⟩ (by
      rintro _ ⟨a, ha, rfl⟩
      exact neg_le_neg (hf_le a ha))
  have hfy_sub : f y₀ - f x < ε / 4 := by
    calc
      f y₀ - f x = f (y₀ - x) := (map_sub f y₀ x).symm
      _ ≤ ‖f (y₀ - x)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖y₀ - x‖ := f.le_opNorm (y₀ - x)
      _ = dist y₀ x := by rw [hf_norm, one_mul, dist_eq_norm]
      _ < ε / 4 := hy₀_dist
  have hmin : φ_ek x ≤ sInf (φ_ek '' s) + ε / 4 := by
    change -f x ≤ sInf (φ_ek '' s) + ε / 4
    linarith
  obtain ⟨z, hz_mem, -, hz_dist, hz_strict⟩ :=
    TauCeti.ekeland_on_isClosed hs_closed hφ_lsc hbdd (ε := ε / 4) (lam := ε / 2)
      (by positivity) (by positivity) hx_mem hmin
  have hratio : (ε / 4) / (ε / 2) = (1 / 2 : ℝ) := by
    field_simp [hε.ne']
    norm_num
  let K : Set E := {v : E | (1 / 2 : ℝ) * ‖v‖ < f v}
  have hshift_conv : Convex ℝ ((· - z) '' s) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, hs_conv hw₁ hw₂ ha hb hab, ?_⟩
    calc
      a • w₁ + b • w₂ - z = a • w₁ + b • w₂ - (a + b) • z := by rw [hab, one_smul]
      _ = a • (w₁ - z) + b • (w₂ - z) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hdisj : Disjoint K ((· - z) '' s) := by
    rw [disjoint_left]
    rintro v hv ⟨w, hw_mem, rfl⟩
    simp only [K, mem_ofPred_eq] at hv
    by_cases hwz : w = z
    · subst hwz
      simp at hv
    · have hst := hz_strict w hw_mem hwz
      rw [hratio, dist_eq_norm] at hst
      change -f z < -f w + (1 / 2 : ℝ) * ‖w - z‖ at hst
      have hfwz : f (w - z) = f w - f z := map_sub f w z
      linarith
  obtain ⟨η, c, hη_lt, hc_le⟩ :=
    geometric_hahn_banach_open (convex_bishopPhelpsCone f) (isOpen_bishopPhelpsCone f)
      hshift_conv hdisj
  obtain ⟨v₀, hv₀⟩ := nonempty_bishopPhelpsCone hf_norm
  have hc_le_zero : c ≤ 0 := by
    have h0 : (0 : E) ∈ (· - z) '' s := ⟨z, hz_mem, sub_self z⟩
    simpa using hc_le 0 h0
  have hc_nonneg : 0 ≤ c := by
    by_contra hc_neg
    push Not at hc_neg
    have hη_neg : η v₀ < 0 := (hη_lt v₀ hv₀).trans_le hc_le_zero
    have ht_pos : 0 < (c / 2) / η v₀ := div_pos_of_neg_of_neg (by linarith) hη_neg
    have hmem_t : ((c / 2) / η v₀) • v₀ ∈ K := smul_mem_bishopPhelpsCone hv₀ ht_pos
    have hlt_t := hη_lt _ hmem_t
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hη_neg.ne] at hlt_t
    linarith
  have hc_zero : c = 0 := le_antisymm hc_le_zero hc_nonneg
  have hneg_η_ne : -η ≠ 0 := by
    intro h0
    have hη0 : η = 0 := neg_eq_zero.mp h0
    have := hη_lt v₀ hv₀
    simp [hη0, hc_zero] at this
  refine ⟨z, ⟨hz_mem, -η, hneg_η_ne, fun w hw ↦ ?_⟩, by linarith⟩
  have hle := hc_le (w - z) ⟨w, hw, rfl⟩
  rw [hc_zero, map_sub] at hle
  simp only [neg_apply]
  linarith

/-- **Bishop--Phelps Theorem (Frontier Closure Form).** In a real Banach space, the frontier of
every closed convex set `s` is contained in the closure of its set of support points. -/
theorem frontier_subset_closure_isSupportPoint [CompleteSpace E] {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) :
    frontier s ⊆ closure {z | IsSupportPoint s z} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hdist⟩ :=
    hs_conv.exists_isSupportPoint_dist_lt_of_mem_frontier hs_closed hx hε
  exact ⟨z, hz, by rwa [dist_comm]⟩

/-- In a real Banach space, the closure of the set of support points of a closed convex set `s`
equals `frontier s`. -/
theorem closure_isSupportPoint_eq_frontier [CompleteSpace E] {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) :
    closure {z | IsSupportPoint s z} = frontier s :=
  Subset.antisymm
    (closure_minimal (fun _ hz ↦ hz.mem_frontier) isClosed_frontier)
    (hs_conv.frontier_subset_closure_isSupportPoint hs_closed)

/-- **Bishop--Phelps Density Theorem for Empty-Interior Closed Convex Sets.** In a real Banach
space, if `s` is closed and convex with `interior s = ∅`, then the support points of `s` are dense
in `s`. -/
theorem dense_isSupportPoint_of_interior_eq_empty [CompleteSpace E] {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) (hs_int : interior s = ∅) {x : E}
    (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε) : ∃ z, IsSupportPoint s z ∧ dist z x < ε :=
  hs_conv.exists_isSupportPoint_dist_lt_of_mem_frontier hs_closed
    ⟨subset_closure hx, by simp [hs_int]⟩ hε

/-- In a real Banach space, if `s` is closed and convex with `interior s = ∅`, then the closure of
the set of support points of `s` equals `s`. -/
theorem closure_isSupportPoint_eq_of_interior_eq_empty [CompleteSpace E] {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) (hs_int : interior s = ∅) :
    closure {z | IsSupportPoint s z} = s := by
  rw [hs_conv.closure_isSupportPoint_eq_frontier hs_closed, frontier, hs_closed.closure_eq, hs_int,
    sdiff_empty]

end BishopPhelps

/-! ### Finite-dimensional exactness -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if a convex set `s` has empty interior, then every
point `x ∈ s` is an exact support point of `s`. -/
theorem isSupportPoint_of_interior_eq_empty_of_finiteDimensional {s : Set E}
    (hs_conv : Convex ℝ s) (hs_int : interior s = ∅) {x : E} (hx : x ∈ s) :
    IsSupportPoint s x := by
  have hnot_nonempty : ¬ (interior (convexHull ℝ s)).Nonempty := by
    rw [hs_conv.convexHull_eq, hs_int]
    exact not_nonempty_empty
  have haff_ne_top : affineSpan ℝ s ≠ ⊤ :=
    mt interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hnot_nonempty
  let p : Submodule ℝ E := Submodule.span ℝ ((· - x) '' s)
  have hp_ne_top : p ≠ ⊤ := by
    intro hp_top
    apply haff_ne_top
    rw [eq_top_iff]
    intro y _
    have hyx : y - x ∈ p := hp_top.symm ▸ Submodule.mem_top
    have hp_le : p ≤ (affineSpan ℝ s).direction := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hw)
        (subset_affineSpan ℝ s hx)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction (hp_le hyx) (subset_affineSpan ℝ s hx)
    simpa [vadd_eq_add, sub_add_cancel] using hmem
  have hp_not_univ : (p : Set E) ≠ univ := by
    intro huniv
    apply hp_ne_top
    ext y
    simpa using eq_univ_iff_forall.mp huniv y
  obtain ⟨y₀, -, hy₀_notMem⟩ := not_subset.mp (fun h ↦ hp_not_univ (univ_subset_iff.mp h))
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point p.convex p.isClosed_of_finiteDimensional hy₀_notMem
  have hu_pos : 0 < u := by simpa using hφ_lt 0 p.zero_mem
  have hφ_zero : ∀ v ∈ p, φ v = 0 := by
    intro v hv
    by_contra hv_ne
    have hmem : (u / φ v) • v ∈ p := p.smul_mem (u / φ v) hv
    have hlt := hφ_lt _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hv_ne] at hlt
    exact lt_irrefl u hlt
  have hφ_ne : φ ≠ 0 := by
    intro h0
    simp [h0] at hu_lt
    linarith
  refine ⟨hx, φ, hφ_ne, fun y hy ↦ ?_⟩
  have hyx_mem : y - x ∈ p := Submodule.subset_span ⟨y, hy, rfl⟩
  have hsub_zero := hφ_zero (y - x) hyx_mem
  rw [map_sub] at hsub_zero
  linarith

/-- In a finite-dimensional real normed space, every point `x ∈ s` outside `interior s` of a
convex set `s` is an exact support point of `s`. -/
theorem isSupportPoint_of_notMem_interior_of_finiteDimensional {s : Set E}
    (hs_conv : Convex ℝ s) {x : E} (hx : x ∈ s) (hx_not_int : x ∉ interior s) :
    IsSupportPoint s x := by
  rcases eq_empty_or_nonempty (interior s) with hs_empty | hs_nonempty
  · exact hs_conv.isSupportPoint_of_interior_eq_empty_of_finiteDimensional hs_empty hx
  · exact hs_conv.isSupportPoint_of_nonempty_interior hs_nonempty hx hx_not_int

/-- In a finite-dimensional real normed space, the set of support points of a closed convex set
`s` coincides exactly with `frontier s`. -/
theorem setOf_isSupportPoint_eq_frontier_of_finiteDimensional {s : Set E}
    (hs_conv : Convex ℝ s) (hs_closed : IsClosed s) :
    {z | IsSupportPoint s z} = frontier s := by
  ext z
  constructor
  · exact fun hz ↦ hz.mem_frontier
  · intro hz
    exact hs_conv.isSupportPoint_of_notMem_interior_of_finiteDimensional
      (hs_closed.closure_eq ▸ hz.1) hz.2

end FiniteDimensional

/-! ### Infinite-dimensional sharpness: the Hilbert cube in $\ell^2(\mathbb{N})$ -/

section HilbertCube

private def hilbertCubeLpTwo : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |x n| ≤ (2⁻¹ : ℝ) ^ n}

private lemma zero_mem_hilbertCubeLpTwo : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ hilbertCubeLpTwo := by
  intro n
  simp

private lemma convex_hilbertCubeLpTwo : Convex ℝ hilbertCubeLpTwo := by
  intro x hx y hy a b ha hb hab n
  calc
    |(a • x + b • y) n| = |a * x n + b * y n| := rfl
    _ ≤ |a * x n| + |b * y n| := abs_add_le _ _
    _ = a * |x n| + b * |y n| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (2⁻¹ : ℝ) ^ n + b * (2⁻¹ : ℝ) ^ n := by gcongr; exacts [hx n, hy n]
    _ = (a + b) * (2⁻¹ : ℝ) ^ n := by ring
    _ = (2⁻¹ : ℝ) ^ n := by rw [hab, one_mul]

private lemma isClosed_hilbertCubeLpTwo : IsClosed hilbertCubeLpTwo := by
  have heq : hilbertCubeLpTwo =
      ⋂ n : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 2 | |x n| ≤ (2⁻¹ : ℝ) ^ n} := by
    ext x
    simp [hilbertCubeLpTwo]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  exact isClosed_le (continuous_abs.comp (lp.lipschitzWith_one_eval 2 n).continuous)
    continuous_const

private lemma isBounded_hilbertCubeLpTwo : Bornology.IsBounded hilbertCubeLpTwo := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by norm_num) fun F ↦ ?_
  have hsub : F ⊆ Finset.range (F.sup id + 1) := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    ∑ i ∈ F, ‖x i‖ ^ (2 : ENNReal).toReal ≤ ∑ i ∈ F, ((4⁻¹ : ℝ) ^ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi : ‖x i‖ ≤ (2⁻¹ : ℝ) ^ i := by simpa [Real.norm_eq_abs] using hx i
      have hsq : ‖x i‖ ^ (2 : ℕ) ≤ ((2⁻¹ : ℝ) ^ i) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) hxi 2
      have hpow : ‖x i‖ ^ (2 : ENNReal).toReal = ‖x i‖ ^ (2 : ℕ) := by norm_num
      have hfour : ((2⁻¹ : ℝ) ^ i) ^ (2 : ℕ) = (4⁻¹ : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rwa [hpow, ← hfour]
    _ ≤ ∑ i ∈ Finset.range (F.sup id + 1), (4⁻¹ : ℝ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ((4⁻¹ : ℝ) ^ (F.sup id + 1) - 1) / ((4⁻¹ : ℝ) - 1) :=
      geom_sum_eq (by norm_num) (F.sup id + 1)
    _ ≤ (2 : ℝ) ^ (2 : ENNReal).toReal := by
      norm_num
      have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (F.sup id + 1) := by positivity
      linarith

private lemma interior_hilbertCubeLpTwo_eq_empty : interior hilbertCubeLpTwo = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx_int
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos (by norm_num : (0 : ℝ) < 4))
    (by norm_num : (2⁻¹ : ℝ) < 1)
  let sgn : ℝ := if 0 ≤ x n then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp [sgn]
    split_ifs <;> norm_num
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := x + ((r / 2) * sgn) • lp.single 2 n (1 : ℝ)
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      lp.norm_single (by norm_num)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr_pos), hsgn_abs]
    norm_num
    linarith
  have hy_mem : y ∈ hilbertCubeLpTwo := hr_ball hy_ball
  have hyn : |y n| ≤ (2⁻¹ : ℝ) ^ n := hy_mem n
  have hval : |y n| = |x n| + r / 2 := by
    have hy_eval : y n = x n + (r / 2) * sgn := by
      change x n + (r / 2 * sgn) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) n =
        x n + r / 2 * sgn
      simp
    rw [hy_eval]
    dsimp [sgn]
    split_ifs with hxn
    · rw [mul_one, abs_of_nonneg hxn, abs_of_nonneg (by linarith)]
    · push Not at hxn
      rw [mul_neg_one, ← sub_eq_add_neg, abs_of_neg hxn, abs_of_neg (by linarith)]
      ring
  have hxn_nonneg : 0 ≤ |x n| := abs_nonneg _
  linarith

private lemma smul_single_mem_hilbertCubeLpTwo {n : ℕ} {c : ℝ} (hc : |c| ≤ (2⁻¹ : ℝ) ^ n) :
    c • lp.single 2 n (1 : ℝ) ∈ hilbertCubeLpTwo := by
  intro k
  rw [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hkn : k = n
  · subst hkn
    simpa using hc
  · simp [Pi.single_eq_of_ne hkn]

/-- In $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the origin `0` is not a support point of the
Hilbert cube `{x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |x n| ≤ (2⁻¹ : ℝ) ^ n}`. -/
theorem not_isSupportPoint_hilbertCube_zero :
    ¬ IsSupportPoint {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |x n| ≤ (2⁻¹ : ℝ) ^ n} 0 := by
  rintro ⟨-, φ, hφ_ne, hmax⟩
  apply hφ_ne
  ext z
  simp only [zero_apply]
  have hsingle_zero : ∀ n : ℕ, φ (lp.single 2 n (1 : ℝ)) = 0 := by
    intro n
    have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    have hle1 := hmax _ (smul_single_mem_hilbertCubeLpTwo (n := n) (c := (2⁻¹ : ℝ) ^ n)
      (by rw [abs_of_pos hpow_pos]))
    have hle2 := hmax _ (smul_single_mem_hilbertCubeLpTwo (n := n) (c := -((2⁻¹ : ℝ) ^ n))
      (by rw [abs_neg, abs_of_pos hpow_pos]))
    simp only [map_zero, map_smul, smul_eq_mul, neg_mul] at hle1 hle2
    nlinarith
  have hsum : HasSum (fun n : ℕ ↦ φ (lp.single 2 n (z n))) (φ z) :=
    (lp.hasSum_single (p := 2) (by norm_num) z).mapL φ
  have hterm_zero : (fun n : ℕ ↦ φ (lp.single 2 n (z n))) = 0 := by
    ext n
    have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (z n) =
        (z n) • lp.single 2 n (1 : ℝ) := by
      ext k
      rw [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, lp.single_apply, smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn
        simp
      · simp [Pi.single_eq_of_ne hkn]
    rw [hsmul, map_smul, hsingle_zero n, smul_zero, Pi.zero_apply]
  rw [hterm_zero] at hsum
  exact hsum.unique hasSum_zero

/-- **Infinite-Dimensional Sharpness of Bishop--Phelps.** On $\ell^2(\mathbb{N})$
(`lp (fun _ : ℕ ↦ ℝ) 2`), there exists a closed, bounded, convex set `s` with empty interior and
`0 ∈ s` such that `0` is not a support point of `s`. -/
theorem exists_isClosed_isBounded_interior_eq_empty_not_isSupportPoint :
    ∃ s : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Convex ℝ s ∧ IsClosed s ∧ Bornology.IsBounded s ∧ interior s = ∅ ∧
        (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ s ∧ ¬ IsSupportPoint s 0 :=
  ⟨hilbertCubeLpTwo, convex_hilbertCubeLpTwo, isClosed_hilbertCubeLpTwo,
    isBounded_hilbertCubeLpTwo, interior_hilbertCubeLpTwo_eq_empty, zero_mem_hilbertCubeLpTwo,
    not_isSupportPoint_hilbertCube_zero⟩

end HilbertCube

end Convex
