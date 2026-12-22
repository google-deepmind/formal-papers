module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Analysis.PSeries

/-!
# Pseudo-Hyperbolic and Non-Uniformly Pseudo-Hyperbolic Unstable Fixed Points

Foundational theory of direct-sum splitting projections, adapted max-norms, orthogonal
splitting norm equivalence, $(\mu, \lambda, \epsilon)$-pseudo-hyperbolicity, nonautonomous orbits,
and non-uniformly pseudo-hyperbolic (NPH) unstable fixed points (Mușat and Boumal, 2026).

## Main declarations

- `Submodule.subtypeNormSeminorm`, `Submodule.subtypeNormSeminorm_def`,
  `Submodule.subtypeNormSeminorm_apply`, `Submodule.subtypeNormSeminorm_pos_of_ne_zero`:
  restriction of the ambient norm seminorm to a real submodule.
- `Dynamics.complProjCs`, `Dynamics.complProjU`, `Dynamics.complProjCs_add_complProjU`,
  `Dynamics.complProjCs_of_mem_left`, `Dynamics.complProjU_of_mem_left`,
  `Dynamics.complProjCs_of_mem_right`, `Dynamics.complProjU_of_mem_right`,
  `Dynamics.complProj_unique`: complementary linear projections onto center-stable and unstable
  subspaces.
- `Dynamics.splitMaxNorm`, `Dynamics.splitMaxNorm_def`, `Dynamics.splitMaxNorm_nonneg`,
  `Dynamics.splitMaxNorm_smul`, `Dynamics.splitMaxNorm_add_le`,
  `Dynamics.splitMaxNorm_eq_zero_iff`, `Dynamics.splitMaxNorm_of_mem_left`,
  `Dynamics.splitMaxNorm_of_mem_right`: direct-sum max-seminorm and its norm properties.
- `Dynamics.splitMaxNorm_le_norm`, `Dynamics.norm_le_sqrt_two_mul_splitMaxNorm`,
  `Dynamics.norm_equivalent_orthogonal_split`,
  `Dynamics.exists_splitMaxNorm_eq_norm_witness`,
  `Dynamics.exists_norm_eq_sqrt_two_mul_splitMaxNorm_witness`: two-sided equivalence
  $\|w\|_{\max} \le \|w\| \le \sqrt{2}\|w\|_{\max}$ for orthogonal splittings and sharpness
  witnesses on $\mathbb{R}^2$.
- `Dynamics.IsPseudoHyperbolicOn`, `Dynamics.isPseudoHyperbolicOn_def`,
  `Dynamics.isPseudoHyperbolicOn_iff`, `Dynamics.IsPseudoHyperbolicOn.mono_set`,
  `Dynamics.IsPseudoHyperbolicOn.mono_eps`, `Dynamics.IsPseudoHyperbolicOn.injective_on_unstable`,
  `Dynamics.exists_isPseudoHyperbolicOn_fin_two`,
  `Dynamics.not_isPseudoHyperbolicOn_half_smul_fin_two`: $(\mu, \lambda, \epsilon)$-pseudo-
  hyperbolicity on an open neighborhood of the origin, monotonicity, unstable-subspace
  injectivity, and planar positive/negative witnesses.
- `Dynamics.nonautOrbit`, `Dynamics.nonautOrbit_zero`,
  `Dynamics.nonautOrbit_succ`, `Dynamics.nonautOrbit_add`,
  `Dynamics.IsNPHUnstableOrigin`, `Dynamics.shiftDynSystem`,
  `Dynamics.IsNPHUnstableFixedPoint`, `Dynamics.isNPHUnstableFixedPoint_zero_iff`,
  `Dynamics.IsNPHUnstableFixedPoint.shiftTime`,
  `Dynamics.IsNPHUnstableFixedPoint.congr_eventually`,
  `Dynamics.isNPHUnstableFixedPoint_harmonic_fin_two`,
  `Dynamics.not_isNPHUnstableFixedPoint_half_fin_two`: nonautonomous trajectories, NPH unstable
  origins and fixed points, time-shift and eventual-agreement invariance, and planar witnesses.

## References

* Jiseok Chae, Donghwan Kim, *Understanding Schedule-Free Methods in Nonconvex Optimization:
  Rate Guarantees and Escaping Saddles*, arXiv:2607.09167 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Submodule

/-- Restriction of the ambient norm seminorm `normSeminorm ℝ E` to a real submodule `S`. -/
noncomputable def subtypeNormSeminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) : Seminorm ℝ S :=
  (normSeminorm ℝ E).comp S.subtype

lemma subtypeNormSeminorm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) :
    S.subtypeNormSeminorm = (normSeminorm ℝ E).comp S.subtype := rfl

@[simp, grind =]
lemma subtypeNormSeminorm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (u : S) :
    S.subtypeNormSeminorm u = ‖(u : E)‖ := rfl

/-- On a normed real vector space, `Submodule.subtypeNormSeminorm S` is strictly positive on every
nonzero element of `S`. -/
lemma subtypeNormSeminorm_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) {u : S} (hu : u ≠ 0) :
    0 < S.subtypeNormSeminorm u :=
  norm_pos_iff.mpr (fun h0 ↦ hu (Subtype.ext h0))

end Submodule

namespace Dynamics

/-! ### 1. Direct-sum splitting projections and adapted max-norm -/

section SplittingMaxNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Ecs Eu : Submodule ℝ E}

/-- Linear projection onto the center-stable subspace `Ecs` along its complement `Eu`. -/
noncomputable def complProjCs (hcomp : IsCompl Ecs Eu) : E →ₗ[ℝ] Ecs :=
  Ecs.projectionOnto Eu hcomp

/-- Linear projection onto the unstable subspace `Eu` along its complement `Ecs`. -/
noncomputable def complProjU (hcomp : IsCompl Ecs Eu) : E →ₗ[ℝ] Eu :=
  Eu.projectionOnto Ecs hcomp.symm

lemma complProjCs_def (hcomp : IsCompl Ecs Eu) :
    complProjCs hcomp = Ecs.projectionOnto Eu hcomp := rfl

lemma complProjU_def (hcomp : IsCompl Ecs Eu) :
    complProjU hcomp = Eu.projectionOnto Ecs hcomp.symm := rfl

@[simp, grind =]
lemma complProjCs_add_complProjU (hcomp : IsCompl Ecs Eu) (w : E) :
    (complProjCs hcomp w : E) + (complProjU hcomp w : E) = w :=
  Submodule.projection_add_projection_eq_self hcomp w

@[simp, grind =]
lemma complProjCs_of_mem_left (hcomp : IsCompl Ecs Eu) {w : E} (hw : w ∈ Ecs) :
    complProjCs hcomp w = ⟨w, hw⟩ :=
  Ecs.projectionOnto_apply_of_mem_left hcomp hw

@[simp, grind =]
lemma complProjU_of_mem_left (hcomp : IsCompl Ecs Eu) {w : E} (hw : w ∈ Ecs) :
    complProjU hcomp w = 0 :=
  Eu.projectionOnto_apply_of_mem_right hcomp.symm hw

@[simp, grind =]
lemma complProjCs_of_mem_right (hcomp : IsCompl Ecs Eu) {w : E} (hw : w ∈ Eu) :
    complProjCs hcomp w = 0 :=
  Ecs.projectionOnto_apply_of_mem_right hcomp hw

@[simp, grind =]
lemma complProjU_of_mem_right (hcomp : IsCompl Ecs Eu) {w : E} (hw : w ∈ Eu) :
    complProjU hcomp w = ⟨w, hw⟩ :=
  Eu.projectionOnto_apply_of_mem_left hcomp.symm hw

lemma complProjCs_apply_left (hcomp : IsCompl Ecs Eu) (u : Ecs) :
    complProjCs hcomp u = u :=
  Ecs.projectionOnto_apply_left hcomp u

lemma complProjU_apply_right (hcomp : IsCompl Ecs Eu) (v : Eu) :
    complProjU hcomp v = v :=
  Eu.projectionOnto_apply_left hcomp.symm v

/-- Uniqueness of the direct-sum decomposition `w = u + v` with `u ∈ Ecs` and `v ∈ Eu`. -/
lemma complProj_unique (hcomp : IsCompl Ecs Eu) {u : Ecs} {v : Eu} {w : E}
    (huv : (u : E) + (v : E) = w) :
    complProjCs hcomp w = u ∧ complProjU hcomp w = v := by
  subst huv
  simp

/-- Adapted max-seminorm $\|w\|_{\max} = \max\{\|u\|_{\mathrm{cs}}, \|v\|_{\mathrm{u}}\}$
associated with a complementary splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$. -/
noncomputable def splitMaxNorm (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) : ℝ :=
  max (normCs (complProjCs hcomp w)) (normU (complProjU hcomp w))

lemma splitMaxNorm_def (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) :
    splitMaxNorm hcomp normCs normU w =
      max (normCs (complProjCs hcomp w)) (normU (complProjU hcomp w)) := rfl

lemma splitMaxNorm_nonneg (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) :
    0 ≤ splitMaxNorm hcomp normCs normU w :=
  le_max_of_le_left (apply_nonneg normCs _)

lemma le_splitMaxNorm_left (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) :
    normCs (complProjCs hcomp w) ≤ splitMaxNorm hcomp normCs normU w :=
  le_max_left _ _

lemma le_splitMaxNorm_right (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) :
    normU (complProjU hcomp w) ≤ splitMaxNorm hcomp normCs normU w :=
  le_max_right _ _

lemma splitMaxNorm_zero (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) :
    splitMaxNorm hcomp normCs normU 0 = 0 := by
  rw [splitMaxNorm_def, map_zero, map_zero, map_zero, map_zero, max_self]

@[simp, grind =]
lemma splitMaxNorm_smul (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (c : ℝ) (w : E) :
    splitMaxNorm hcomp normCs normU (c • w) =
      |c| * splitMaxNorm hcomp normCs normU w := by
  rw [splitMaxNorm_def, splitMaxNorm_def, (complProjCs hcomp).map_smul,
    (complProjU hcomp).map_smul, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs,
    mul_max_of_nonneg _ _ (abs_nonneg c)]

@[simp, grind =]
lemma splitMaxNorm_neg (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w : E) :
    splitMaxNorm hcomp normCs normU (-w) = splitMaxNorm hcomp normCs normU w := by
  simpa using splitMaxNorm_smul hcomp normCs normU (-1) w

lemma splitMaxNorm_add_le (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w₁ w₂ : E) :
    splitMaxNorm hcomp normCs normU (w₁ + w₂) ≤
      splitMaxNorm hcomp normCs normU w₁ + splitMaxNorm hcomp normCs normU w₂ := by
  rw [splitMaxNorm_def, (complProjCs hcomp).map_add, (complProjU hcomp).map_add]
  refine max_le ?_ ?_
  · exact (map_add_le_add normCs _ _).trans
      (add_le_add (le_splitMaxNorm_left hcomp normCs normU w₁)
        (le_splitMaxNorm_left hcomp normCs normU w₂))
  · exact (map_add_le_add normU _ _).trans
      (add_le_add (le_splitMaxNorm_right hcomp normCs normU w₁)
        (le_splitMaxNorm_right hcomp normCs normU w₂))

lemma splitMaxNorm_sub_le (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) (w₁ w₂ : E) :
    splitMaxNorm hcomp normCs normU (w₁ - w₂) ≤
      splitMaxNorm hcomp normCs normU w₁ + splitMaxNorm hcomp normCs normU w₂ := by
  rw [sub_eq_add_neg, ← splitMaxNorm_neg hcomp normCs normU w₂]
  exact splitMaxNorm_add_le hcomp normCs normU w₁ (-w₂)

/-- Definiteness of `splitMaxNorm` whenever `normCs` and `normU` are positive on nonzero vectors. -/
lemma splitMaxNorm_eq_zero_iff (hcomp : IsCompl Ecs Eu)
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hCs : ∀ u : Ecs, u ≠ 0 → 0 < normCs u) (hU : ∀ v : Eu, v ≠ 0 → 0 < normU v)
    (w : E) :
    splitMaxNorm hcomp normCs normU w = 0 ↔ w = 0 := by
  constructor
  · intro h0
    have hcs0 : normCs (complProjCs hcomp w) = 0 :=
      le_antisymm ((le_splitMaxNorm_left hcomp normCs normU w).trans h0.le)
        (apply_nonneg normCs _)
    have hu0 : normU (complProjU hcomp w) = 0 :=
      le_antisymm ((le_splitMaxNorm_right hcomp normCs normU w).trans h0.le)
        (apply_nonneg normU _)
    have hprojCs : complProjCs hcomp w = 0 := by
      by_contra hne
      exact (hCs _ hne).ne' hcs0
    have hprojU : complProjU hcomp w = 0 := by
      by_contra hne
      exact (hU _ hne).ne' hu0
    rw [← complProjCs_add_complProjU hcomp w, hprojCs, hprojU]
    simp
  · rintro rfl
    exact splitMaxNorm_zero hcomp normCs normU

@[simp, grind =]
lemma splitMaxNorm_of_mem_left (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) {w : E} (hw : w ∈ Ecs) :
    splitMaxNorm hcomp normCs normU w = normCs ⟨w, hw⟩ := by
  rw [splitMaxNorm_def, complProjCs_of_mem_left hcomp hw, complProjU_of_mem_left hcomp hw,
    map_zero, max_eq_left (apply_nonneg normCs _)]

@[simp, grind =]
lemma splitMaxNorm_of_mem_right (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) {w : E} (hw : w ∈ Eu) :
    splitMaxNorm hcomp normCs normU w = normU ⟨w, hw⟩ := by
  rw [splitMaxNorm_def, complProjCs_of_mem_right hcomp hw, complProjU_of_mem_right hcomp hw,
    map_zero, max_eq_right (apply_nonneg normU _)]

end SplittingMaxNorm

/-! ### 2. Orthogonal direct-sum norm equivalence and sharpness witnesses -/

section OrthogonalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ecs Eu : Submodule ℝ E}

private lemma norm_sq_eq_proj_add (hcomp : IsCompl Ecs Eu)
    (horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) (w : E) :
    ‖w‖ ^ 2 = ‖(complProjCs hcomp w : E)‖ ^ 2 + ‖(complProjU hcomp w : E)‖ ^ 2 := by
  have hsum : (complProjCs hcomp w : E) + (complProjU hcomp w : E) = w :=
    complProjCs_add_complProjU hcomp w
  have horth_w : ⟪(complProjCs hcomp w : E), (complProjU hcomp w : E)⟫ = 0 :=
    horth _ (complProjCs hcomp w).property _ (complProjU hcomp w).property
  calc
    ‖w‖ ^ 2 = ‖(complProjCs hcomp w : E) + (complProjU hcomp w : E)‖ ^ 2 := by rw [hsum]
    _ = ‖(complProjCs hcomp w : E)‖ ^ 2 +
          2 * ⟪(complProjCs hcomp w : E), (complProjU hcomp w : E)⟫ +
          ‖(complProjU hcomp w : E)‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖(complProjCs hcomp w : E)‖ ^ 2 + ‖(complProjU hcomp w : E)‖ ^ 2 := by
          rw [horth_w, mul_zero, add_zero]

/-- For an orthogonal splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$, the adapted max-norm
is bounded above by the ambient Hilbert norm: $\|w\|_{\max} \le \|w\|$. -/
theorem splitMaxNorm_le_norm (hcomp : IsCompl Ecs Eu)
    (horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) (w : E) :
    splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w ≤ ‖w‖ := by
  have hpyth := norm_sq_eq_proj_add hcomp horth w
  have hcs_sq : ‖(complProjCs hcomp w : E)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [sq_nonneg ‖(complProjU hcomp w : E)‖]
  have hu_sq : ‖(complProjU hcomp w : E)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [sq_nonneg ‖(complProjCs hcomp w : E)‖]
  have hcs : ‖(complProjCs hcomp w : E)‖ ≤ ‖w‖ :=
    (abs_le_of_sq_le_sq' hcs_sq (norm_nonneg w)).2
  have hu : ‖(complProjU hcomp w : E)‖ ≤ ‖w‖ :=
    (abs_le_of_sq_le_sq' hu_sq (norm_nonneg w)).2
  exact max_le hcs hu

/-- For an orthogonal splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$, the ambient Hilbert
norm is bounded above by $\sqrt{2}\,\|w\|_{\max}$. -/
theorem norm_le_sqrt_two_mul_splitMaxNorm (hcomp : IsCompl Ecs Eu)
    (horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) (w : E) :
    ‖w‖ ≤ Real.sqrt 2 * splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w := by
  set M := splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w
  have hM_nonneg : 0 ≤ M := splitMaxNorm_nonneg hcomp _ _ w
  have hcs : ‖(complProjCs hcomp w : E)‖ ≤ M :=
    le_splitMaxNorm_left hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w
  have hu : ‖(complProjU hcomp w : E)‖ ≤ M :=
    le_splitMaxNorm_right hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w
  have hcs_sq : ‖(complProjCs hcomp w : E)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hu_sq : ‖(complProjU hcomp w : E)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    calc
      ‖w‖ ^ 2 = ‖(complProjCs hcomp w : E)‖ ^ 2 + ‖(complProjU hcomp w : E)‖ ^ 2 :=
        norm_sq_eq_proj_add hcomp horth w
      _ ≤ M ^ 2 + M ^ 2 := add_le_add hcs_sq hu_sq
      _ = 2 * M ^ 2 := by ring
      _ = (Real.sqrt 2) ^ 2 * M ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (Real.sqrt 2 * M) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Two-sided norm equivalence $\|w\|_{\max} \le \|w\| \le \sqrt{2}\,\|w\|_{\max}$ on an
orthogonal direct-sum splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$. -/
theorem norm_equivalent_orthogonal_split (hcomp : IsCompl Ecs Eu)
    (horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) (w : E) :
    splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w ≤ ‖w‖ ∧
      ‖w‖ ≤ Real.sqrt 2 * splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w :=
  ⟨splitMaxNorm_le_norm hcomp horth w, norm_le_sqrt_two_mul_splitMaxNorm hcomp horth w⟩

end OrthogonalEquivalence

section PlanarHelpers

private noncomputable def coordSubspace (i : Fin 2) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}

private lemma single_ne_zero_fin_two (i : Fin 2) :
    EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro h0
  have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) h0
  simp at hi

private lemma finrank_coordSubspace (i : Fin 2) :
    Module.finrank ℝ (coordSubspace i) = 1 :=
  finrank_span_singleton (single_ne_zero_fin_two i)

private lemma coord_decomp_fin_two (w : EuclideanSpace ℝ (Fin 2)) :
    w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) = w := by
  ext i
  fin_cases i <;> simp

private lemma isCompl_coordSubspace :
    IsCompl (coordSubspace 0) (coordSubspace 1) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx0 hx1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx1
    have h0 : 0 = a := by
      simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hb
    subst h0
    simp
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← coord_decomp_fin_two w]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private lemma orth_coordSubspace :
    ∀ u ∈ coordSubspace 0, ∀ v ∈ coordSubspace 1, ⟪u, v⟫ = 0 := by
  intro u hu v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]

end PlanarHelpers

/-- Sharpness witness on $\mathbb{R}^2$: the lower bound $\|w\|_{\max} \le \|w\|$ is attained at
the nonzero coordinate vector $e_0$. -/
theorem exists_splitMaxNorm_eq_norm_witness :
    ∃ (Ecs Eu : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hcomp : IsCompl Ecs Eu),
      (∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) ∧
        ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
          splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w = ‖w‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ coordSubspace 0 := Submodule.subset_span rfl
  refine ⟨coordSubspace 0, coordSubspace 1, isCompl_coordSubspace, orth_coordSubspace,
    e₀, single_ne_zero_fin_two 0, ?_⟩
  rw [splitMaxNorm_of_mem_left isCompl_coordSubspace _ _ he₀_mem,
    Submodule.subtypeNormSeminorm_apply]

/-- Sharpness witness on $\mathbb{R}^2$: the upper bound $\|w\| \le \sqrt{2}\,\|w\|_{\max}$ is
attained at the nonzero diagonal vector $e_0 + e_1$. -/
theorem exists_norm_eq_sqrt_two_mul_splitMaxNorm_witness :
    ∃ (Ecs Eu : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hcomp : IsCompl Ecs Eu),
      (∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0) ∧
        ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
          ‖w‖ = Real.sqrt 2 *
            splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm w := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_mem : e₀ ∈ coordSubspace 0 := Submodule.subset_span rfl
  have he₁_mem : e₁ ∈ coordSubspace 1 := Submodule.subset_span rfl
  have hw_ne : e₀ + e₁ ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0
    simp [e₀, e₁] at hcoord
  refine ⟨coordSubspace 0, coordSubspace 1, isCompl_coordSubspace, orth_coordSubspace,
    e₀ + e₁, hw_ne, ?_⟩
  have hproj := complProj_unique isCompl_coordSubspace
    (u := ⟨e₀, he₀_mem⟩) (v := ⟨e₁, he₁_mem⟩) rfl
  have hmax : splitMaxNorm isCompl_coordSubspace (coordSubspace 0).subtypeNormSeminorm
      (coordSubspace 1).subtypeNormSeminorm (e₀ + e₁) = 1 := by
    rw [splitMaxNorm_def, hproj.1, hproj.2, Submodule.subtypeNormSeminorm_apply,
      Submodule.subtypeNormSeminorm_apply]
    simp [e₀, e₁]
  have horth01 : ⟪e₀, e₁⟫ = 0 := orth_coordSubspace e₀ he₀_mem e₁ he₁_mem
  have hnorm_sq : ‖e₀ + e₁‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [norm_add_sq_real, horth01, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp [e₀, e₁]
    norm_num
  have hnorm : ‖e₀ + e₁‖ = Real.sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hnorm_sq
  rw [hmax, mul_one, hnorm]

/-! ### 3. $(\mu, \lambda, \epsilon)$-Pseudo-hyperbolicity on an open neighborhood -/

section PseudoHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair $(h, T)$ is $(\mu, \lambda, \epsilon)$-pseudo-hyperbolic on an open neighborhood $U$ of
$0$ with respect to the complementary splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$ and
subspace norms $\|\cdot\|_{\mathrm{cs}}$, $\|\cdot\|_{\mathrm{u}}$ if $1 \le \lambda < \mu$,
$0 < \epsilon < (\mu - \lambda) / 4$, $h(0) = 0$, $T$ leaves $E_{\mathrm{cs}}$ and
$E_{\mathrm{u}}$ invariant with $\|T u\|_{\mathrm{cs}} \le \lambda \|u\|_{\mathrm{cs}}$ and
$\|T v\|_{\mathrm{u}} \ge \mu \|v\|_{\mathrm{u}}$, and $h - T$ is $\epsilon$-Lipschitz on $U$
with respect to the max-norm (Mușat and Boumal, 2026). -/
def IsPseudoHyperbolicOn (h : E → E) (T : E →ₗ[ℝ] E) (μ lam eps : ℝ) (U : Set E)
    {Ecs Eu : Submodule ℝ E} (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) : Prop :=
  1 ≤ lam ∧ lam < μ ∧ 0 < eps ∧ IsOpen U ∧ (0 : E) ∈ U ∧
    (∀ u : Ecs, u ≠ 0 → 0 < normCs u) ∧
    (∀ v : Eu, v ≠ 0 → 0 < normU v) ∧
    h 0 = 0 ∧
    (∀ u : Ecs, ∃ hTu : T u ∈ Ecs, normCs ⟨T u, hTu⟩ ≤ lam * normCs u) ∧
    (∀ v : Eu, ∃ hTv : T v ∈ Eu, μ * normU v ≤ normU ⟨T v, hTv⟩) ∧
    eps < (μ - lam) / 4 ∧
    ∀ w₁ ∈ U, ∀ w₂ ∈ U,
      splitMaxNorm hcomp normCs normU (h w₁ - T w₁ - (h w₂ - T w₂)) ≤
        eps * splitMaxNorm hcomp normCs normU (w₁ - w₂)

lemma isPseudoHyperbolicOn_def (h : E → E) (T : E →ₗ[ℝ] E) (μ lam eps : ℝ) (U : Set E)
    {Ecs Eu : Submodule ℝ E} (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu) :
    IsPseudoHyperbolicOn h T μ lam eps U hcomp normCs normU =
      (1 ≤ lam ∧ lam < μ ∧ 0 < eps ∧ IsOpen U ∧ (0 : E) ∈ U ∧
        (∀ u : Ecs, u ≠ 0 → 0 < normCs u) ∧
        (∀ v : Eu, v ≠ 0 → 0 < normU v) ∧
        h 0 = 0 ∧
        (∀ u : Ecs, ∃ hTu : T u ∈ Ecs, normCs ⟨T u, hTu⟩ ≤ lam * normCs u) ∧
        (∀ v : Eu, ∃ hTv : T v ∈ Eu, μ * normU v ≤ normU ⟨T v, hTv⟩) ∧
        eps < (μ - lam) / 4 ∧
        ∀ w₁ ∈ U, ∀ w₂ ∈ U,
          splitMaxNorm hcomp normCs normU (h w₁ - T w₁ - (h w₂ - T w₂)) ≤
            eps * splitMaxNorm hcomp normCs normU (w₁ - w₂)) := rfl

@[simp, grind =]
lemma isPseudoHyperbolicOn_iff {h : E → E} {T : E →ₗ[ℝ] E} {μ lam eps : ℝ} {U : Set E}
    {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu} :
    IsPseudoHyperbolicOn h T μ lam eps U hcomp normCs normU ↔
      (1 ≤ lam ∧ lam < μ ∧ 0 < eps ∧ IsOpen U ∧ (0 : E) ∈ U ∧
        (∀ u : Ecs, u ≠ 0 → 0 < normCs u) ∧
        (∀ v : Eu, v ≠ 0 → 0 < normU v) ∧
        h 0 = 0 ∧
        (∀ u : Ecs, ∃ hTu : T u ∈ Ecs, normCs ⟨T u, hTu⟩ ≤ lam * normCs u) ∧
        (∀ v : Eu, ∃ hTv : T v ∈ Eu, μ * normU v ≤ normU ⟨T v, hTv⟩) ∧
        eps < (μ - lam) / 4 ∧
        ∀ w₁ ∈ U, ∀ w₂ ∈ U,
          splitMaxNorm hcomp normCs normU (h w₁ - T w₁ - (h w₂ - T w₂)) ≤
            eps * splitMaxNorm hcomp normCs normU (w₁ - w₂)) := Iff.rfl

/-- Restriction of $(\mu, \lambda, \epsilon)$-pseudo-hyperbolicity to a smaller open neighborhood
of the origin. -/
theorem IsPseudoHyperbolicOn.mono_set {h : E → E} {T : E →ₗ[ℝ] E} {μ lam eps : ℝ}
    {U V : Set E} {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hPH : IsPseudoHyperbolicOn h T μ lam eps U hcomp normCs normU)
    (hV : IsOpen V) (h0V : (0 : E) ∈ V) (hVU : V ⊆ U) :
    IsPseudoHyperbolicOn h T μ lam eps V hcomp normCs normU := by
  rcases hPH with ⟨h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, hV, h0V, h6, h7, h8, h9, h10, h11,
    fun w₁ hw₁ w₂ hw₂ ↦ h12 w₁ (hVU hw₁) w₂ (hVU hw₂)⟩

/-- Monotonicity of $(\mu, \lambda, \epsilon)$-pseudo-hyperbolicity in the Lipschitz tolerance
$\epsilon < (\mu - \lambda) / 4$. -/
theorem IsPseudoHyperbolicOn.mono_eps {h : E → E} {T : E →ₗ[ℝ] E} {μ lam eps₁ eps₂ : ℝ}
    {U : Set E} {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hPH : IsPseudoHyperbolicOn h T μ lam eps₁ U hcomp normCs normU)
    (heps₂ : 0 < eps₂) (h₁₂ : eps₁ ≤ eps₂) (heps_lt : eps₂ < (μ - lam) / 4) :
    IsPseudoHyperbolicOn h T μ lam eps₂ U hcomp normCs normU := by
  rcases hPH with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, _, h12⟩
  refine ⟨h1, h2, heps₂, h4, h5, h6, h7, h8, h9, h10, heps_lt, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  exact (h12 w₁ hw₁ w₂ hw₂).trans
    (mul_le_mul_of_nonneg_right h₁₂ (splitMaxNorm_nonneg hcomp normCs normU (w₁ - w₂)))

/-- Quantitative expansion of `h` along the unstable slice `U ∩ Eu`. -/
theorem IsPseudoHyperbolicOn.sub_le_splitMaxNorm_on_unstable {h : E → E} {T : E →ₗ[ℝ] E}
    {μ lam eps : ℝ} {U : Set E} {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hPH : IsPseudoHyperbolicOn h T μ lam eps U hcomp normCs normU)
    {v₁ v₂ : Eu} (hv₁ : (v₁ : E) ∈ U) (hv₂ : (v₂ : E) ∈ U) :
    (μ - eps) * normU (v₁ - v₂) ≤ splitMaxNorm hcomp normCs normU (h v₁ - h v₂) := by
  rcases hPH with ⟨_, _, _, _, _, _, _, _, _, hT_u, _, hLip⟩
  obtain ⟨hTv, hTv_norm⟩ := hT_u (v₁ - v₂)
  have hdiff_mem : (v₁ : E) - (v₂ : E) ∈ Eu := Eu.sub_mem v₁.property v₂.property
  have hmax_diff : splitMaxNorm hcomp normCs normU ((v₁ : E) - (v₂ : E)) = normU (v₁ - v₂) :=
    splitMaxNorm_of_mem_right hcomp normCs normU hdiff_mem
  have hT_eq : T v₁ - T v₂ = (⟨T (v₁ - v₂), hTv⟩ : Eu) := by
    simp [map_sub]
  have hproj_T : complProjU hcomp (T v₁ - T v₂) = ⟨T (v₁ - v₂), hTv⟩ := by
    rw [hT_eq]
    exact complProjU_apply_right hcomp ⟨T (v₁ - v₂), hTv⟩
  have hlip_u : normU (complProjU hcomp (h v₁ - T v₁ - (h v₂ - T v₂))) ≤ eps * normU (v₁ - v₂) :=
    (le_splitMaxNorm_right hcomp normCs normU _).trans
      ((hLip v₁ hv₁ v₂ hv₂).trans_eq (by rw [hmax_diff]))
  have hdecomp : complProjU hcomp (T v₁ - T v₂) =
      complProjU hcomp (h v₁ - h v₂) - complProjU hcomp (h v₁ - T v₁ - (h v₂ - T v₂)) := by
    rw [← (complProjU hcomp).map_sub]
    congr 1
    abel
  have htri : normU ⟨T (v₁ - v₂), hTv⟩ ≤
      normU (complProjU hcomp (h v₁ - h v₂)) +
        normU (complProjU hcomp (h v₁ - T v₁ - (h v₂ - T v₂))) := by
    rw [← hproj_T, hdecomp]
    exact map_sub_le_add normU _ _
  have hchain : μ * normU (v₁ - v₂) ≤
      normU (complProjU hcomp (h v₁ - h v₂)) + eps * normU (v₁ - v₂) :=
    hTv_norm.trans (htri.trans (add_le_add le_rfl hlip_u))
  have hfinal : (μ - eps) * normU (v₁ - v₂) ≤ normU (complProjU hcomp (h v₁ - h v₂)) := by
    rw [sub_mul]
    linarith
  exact hfinal.trans (le_splitMaxNorm_right hcomp normCs normU (h v₁ - h v₂))

/-- A $(\mu, \lambda, \epsilon)$-pseudo-hyperbolic map `h` on `U` is injective on the unstable
neighborhood `U ∩ Eu`. -/
theorem IsPseudoHyperbolicOn.injective_on_unstable {h : E → E} {T : E →ₗ[ℝ] E}
    {μ lam eps : ℝ} {U : Set E} {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hPH : IsPseudoHyperbolicOn h T μ lam eps U hcomp normCs normU) :
    Set.InjOn h (U ∩ (Eu : Set E)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  let v₁ : Eu := ⟨w₁, hw₁.2⟩
  let v₂ : Eu := ⟨w₂, hw₂.2⟩
  have hbound := hPH.sub_le_splitMaxNorm_on_unstable (v₁ := v₁) (v₂ := v₂) hw₁.1 hw₂.1
  change (μ - eps) * normU (v₁ - v₂) ≤ splitMaxNorm hcomp normCs normU (h w₁ - h w₂) at hbound
  rw [heq, sub_self, splitMaxNorm_zero] at hbound
  rcases hPH with ⟨h1, h2, _, _, _, _, hU_pos, _, _, _, heps_lt, _⟩
  have hμ_eps : 0 < μ - eps := by linarith
  have hnorm_le : normU (v₁ - v₂) ≤ 0 := nonpos_of_mul_nonpos_right hbound hμ_eps
  have hv_eq : v₁ - v₂ = 0 := by
    by_contra hne
    exact (hU_pos (v₁ - v₂) hne).not_ge hnorm_le
  exact congr_arg Subtype.val (sub_eq_zero.mp hv_eq)

end PseudoHyperbolic

/-- Positive witness on $\mathbb{R}^2$: the hyperbolic saddle map $(u, v) \mapsto (u, 2 v)$ is
$(2, 1, 1/8)$-pseudo-hyperbolic on $\mathbb{R}^2$. -/
theorem exists_isPseudoHyperbolicOn_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ecs Eu : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hcomp : IsCompl Ecs Eu),
      IsPseudoHyperbolicOn
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[w 0, 2 * w 1])
        T 2 1 (1 / 8) Set.univ hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm := by
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ !₂[w 0, 2 * w 1]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.ofIsCompl isCompl_coordSubspace
      (coordSubspace 0).subtype ((2 : ℝ) • (coordSubspace 1).subtype)
  have hT_eq : ∀ w : EuclideanSpace ℝ (Fin 2), T w = h w := by
    intro w
    have hdecomp : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
        w 1 • EuclideanSpace.single 1 (1 : ℝ) := (coord_decomp_fin_two w).symm
    let u₀ : coordSubspace 0 := ⟨EuclideanSpace.single 0 1, Submodule.subset_span rfl⟩
    let v₁ : coordSubspace 1 := ⟨EuclideanSpace.single 1 1, Submodule.subset_span rfl⟩
    have hu_apply : T (u₀ : EuclideanSpace ℝ (Fin 2)) = (u₀ : EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ofIsCompl_apply_left isCompl_coordSubspace u₀
    have hv_apply : T (v₁ : EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • (v₁ : EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ofIsCompl_apply_right isCompl_coordSubspace v₁
    calc
      T w = T (w 0 • (u₀ : EuclideanSpace ℝ (Fin 2)) + w 1 • (v₁ : EuclideanSpace ℝ (Fin 2))) := by
        conv_lhs => rw [hdecomp]
      _ = w 0 • T (u₀ : EuclideanSpace ℝ (Fin 2)) + w 1 • T (v₁ : EuclideanSpace ℝ (Fin 2)) := by
        rw [map_add, map_smul, map_smul]
      _ = w 0 • (u₀ : EuclideanSpace ℝ (Fin 2)) +
          w 1 • ((2 : ℝ) • (v₁ : EuclideanSpace ℝ (Fin 2))) := by
        rw [hu_apply, hv_apply]
      _ = h w := by
        ext i
        fin_cases i <;> simp [h, u₀, v₁, mul_comm]
  refine ⟨T, coordSubspace 0, coordSubspace 1, isCompl_coordSubspace, ?_⟩
  refine ⟨le_rfl, by norm_num, by norm_num, isOpen_univ, Set.mem_univ 0,
    fun u hu ↦ (coordSubspace 0).subtypeNormSeminorm_pos_of_ne_zero hu,
    fun v hv ↦ (coordSubspace 1).subtypeNormSeminorm_pos_of_ne_zero hv,
    ?_, ?_, ?_, by norm_num, ?_⟩
  · ext i; fin_cases i <;> simp
  · intro u
    have hTu : T u = u := LinearMap.ofIsCompl_apply_left isCompl_coordSubspace u
    refine ⟨by rw [hTu]; exact u.property, ?_⟩
    simp [hTu]
  · intro v
    have hTv : T v = (2 : ℝ) • (v : EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ofIsCompl_apply_right isCompl_coordSubspace v
    refine ⟨by rw [hTv]; exact Submodule.smul_mem _ 2 v.property, ?_⟩
    simp [hTv, norm_smul]
  · intro w₁ _ w₂ _
    rw [hT_eq w₁, hT_eq w₂, sub_self, sub_self, sub_zero, splitMaxNorm_zero]
    exact mul_nonneg (by norm_num) (splitMaxNorm_nonneg _ _ _ _)

/-- General obstruction: a scalar contraction `w ↦ (1 / 2) • w` cannot be pseudo-hyperbolic for
any splitting with nontrivial unstable subspace `Eu`. -/
theorem not_isPseudoHyperbolicOn_half_smul_of_nontrivial_unstable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (μ lam eps : ℝ) (U : Set E)
    {Ecs Eu : Submodule ℝ E} (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
    (hEu : ∃ v₀ : Eu, v₀ ≠ 0) :
    ¬ IsPseudoHyperbolicOn (fun w : E ↦ (1 / 2 : ℝ) • w) T μ lam eps U hcomp normCs normU := by
  intro hPH
  rcases hPH with ⟨h1, h2, _, hopen, h0U, _, hU_pos, _, _, hT_u, heps_lt, hLip⟩
  obtain ⟨v₀, hv₀⟩ := hEu
  have hcont : Continuous (fun t : ℝ ↦ t • (v₀ : E)) :=
    continuous_id.smul continuous_const
  have hmem : ∀ᶠ t : ℝ in nhds 0, t • (v₀ : E) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds h0U)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hmem
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have htU : t • (v₀ : E) ∈ U := hball (by simp [t, Real.norm_eq_abs, abs_of_pos hδ_pos]; linarith)
  let v : Eu := t • v₀
  have hv_ne : v ≠ 0 := smul_ne_zero ht_pos.ne' hv₀
  have hvU : (v : E) ∈ U := htU
  obtain ⟨hTv, hTv_norm⟩ := hT_u v
  have hhalf_eq : (1 / 2 : ℝ) • (v : E) = ((1 / 2 : ℝ) • v : Eu) := rfl
  have hproj_half : complProjU hcomp ((1 / 2 : ℝ) • (v : E)) = (1 / 2 : ℝ) • v := by
    rw [hhalf_eq]
    exact complProjU_apply_right hcomp ((1 / 2 : ℝ) • v)
  have hproj_T : complProjU hcomp (T v) = ⟨T v, hTv⟩ :=
    complProjU_apply_right hcomp ⟨T v, hTv⟩
  have hlip_0 := hLip (v : E) hvU 0 h0U
  simp only [smul_zero, map_zero, sub_zero] at hlip_0
  have hmax_v : splitMaxNorm hcomp normCs normU (v : E) = normU v :=
    splitMaxNorm_of_mem_right hcomp normCs normU v.property
  have hlip_u : normU (complProjU hcomp ((1 / 2 : ℝ) • (v : E) - T v)) ≤ eps * normU v :=
    (le_splitMaxNorm_right hcomp normCs normU _).trans (hlip_0.trans_eq (by rw [hmax_v]))
  have htri : normU ⟨T v, hTv⟩ ≤
      normU ((1 / 2 : ℝ) • v) + normU (complProjU hcomp ((1 / 2 : ℝ) • (v : E) - T v)) := by
    have heq : (⟨T v, hTv⟩ : Eu) =
        (1 / 2 : ℝ) • v - complProjU hcomp ((1 / 2 : ℝ) • (v : E) - T v) := by
      rw [map_sub, hproj_half, hproj_T]
      abel
    rw [heq]
    exact map_sub_le_add normU _ _
  have hsmul_norm : normU ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) * normU v := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  have hmul : μ * normU v ≤ (1 / 2 + eps) * normU v := by
    linarith [hTv_norm, htri, hlip_u, hsmul_norm]
  have hμ_le : μ ≤ 1 / 2 + eps :=
    le_of_mul_le_mul_right hmul (hU_pos v hv_ne)
  linarith

/-- Negative witness on $\mathbb{R}^2$: the contraction $(u, v) \mapsto (u / 2, v / 2)$ fails to be
pseudo-hyperbolic for every choice of linearization, parameters, neighborhood, and splitting with
nontrivial unstable subspace. -/
theorem not_isPseudoHyperbolicOn_half_smul_fin_two
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (μ lam eps : ℝ) (U : Set (EuclideanSpace ℝ (Fin 2)))
    {Ecs Eu : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hcomp : IsCompl Ecs Eu)
    (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
    (hEu : Eu ≠ ⊥) :
    ¬ IsPseudoHyperbolicOn
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[w 0 / 2, w 1 / 2])
        T μ lam eps U hcomp normCs normU := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[w 0 / 2, w 1 / 2]) =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • w) := by
    ext w i
    fin_cases i <;> simp [div_eq_inv_mul, mul_comm]
  rw [hfun]
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEu
  exact not_isPseudoHyperbolicOn_half_smul_of_nontrivial_unstable
    T μ lam eps U hcomp normCs normU ⟨⟨v₀, hv₀_mem⟩, fun h0 ↦ hv₀_ne (congr_arg Subtype.val h0)⟩

/-! ### 4. Non-uniformly pseudo-hyperbolic (NPH) unstable fixed points and orbits -/

section NPHUnstable

/-- Forward trajectory $x_0, h_0(x_0), h_1(h_0(x_0)), \dots$ of a discrete-time nonautonomous
dynamical system $h : \mathbb{N} \to E \to E$. -/
def nonautOrbit {E : Type*} (h : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => h k (nonautOrbit h x₀ k)

@[simp, grind =]
lemma nonautOrbit_zero {E : Type*} (h : ℕ → E → E) (x₀ : E) :
    nonautOrbit h x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma nonautOrbit_succ {E : Type*} (h : ℕ → E → E) (x₀ : E) (k : ℕ) :
    nonautOrbit h x₀ (k + 1) = h k (nonautOrbit h x₀ k) := rfl

/-- Cocycle time-shift identity for nonautonomous trajectories. -/
lemma nonautOrbit_add {E : Type*} (h : ℕ → E → E) (x₀ : E) (k₀ j : ℕ) :
    nonautOrbit h x₀ (k₀ + j) =
      nonautOrbit (fun i ↦ h (i + k₀)) (nonautOrbit h x₀ k₀) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, nonautOrbit_succ, nonautOrbit_succ, ih, Nat.add_comm k₀ j]

/-- Origin $0$ is a *non-uniformly pseudo-hyperbolic (NPH) unstable fixed point* of $h$ if
$h_k(0) = 0$ for all $k$ and there exist a splitting $E = E_{\mathrm{cs}} \oplus E_{\mathrm{u}}$
with $\dim(E_{\mathrm{u}}) \ge 1$, subspace norms, linear maps $T_k$, positive parameter sequences
$(\mu_k, \lambda_k, \epsilon_k)$, a radius $r > 0$, and an index $K_0 \in \mathbb{N}$ such that
$(h_k, T_k)$ is $(\mu_k, \lambda_k, \epsilon_k / 4)$-pseudo-hyperbolic on $B_r(0)$ with
$\epsilon_k < (\mu_k - \lambda_k) / 4$ for all $k \ge K_0$, and
$\sum_{k = K_0}^\infty \epsilon_k / (\mu_k - 2 \epsilon_k) = \infty$ (Mușat and Boumal, 2026). -/
def IsNPHUnstableOrigin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → E → E) : Prop :=
  (∀ k : ℕ, h k 0 = 0) ∧
    ∃ (Ecs Eu : Submodule ℝ E) (hcomp : IsCompl Ecs Eu)
      (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
      (T : ℕ → E →ₗ[ℝ] E) (μ lam eps : ℕ → ℝ) (r : ℝ) (K₀ : ℕ),
      1 ≤ Module.finrank ℝ Eu ∧ 0 < r ∧
      (∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k) ∧
      (∀ k ≥ K₀, IsPseudoHyperbolicOn (h k) (T k) (μ k) (lam k) (eps k / 4)
        (Metric.ball 0 r) hcomp normCs normU) ∧
      (∀ k ≥ K₀, eps k < (μ k - lam k) / 4) ∧
      ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀)))

lemma isNPHUnstableOrigin_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → E → E) :
    IsNPHUnstableOrigin h =
      ((∀ k : ℕ, h k 0 = 0) ∧
        ∃ (Ecs Eu : Submodule ℝ E) (hcomp : IsCompl Ecs Eu)
          (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
          (T : ℕ → E →ₗ[ℝ] E) (μ lam eps : ℕ → ℝ) (r : ℝ) (K₀ : ℕ),
          1 ≤ Module.finrank ℝ Eu ∧ 0 < r ∧
          (∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k) ∧
          (∀ k ≥ K₀, IsPseudoHyperbolicOn (h k) (T k) (μ k) (lam k) (eps k / 4)
            (Metric.ball 0 r) hcomp normCs normU) ∧
          (∀ k ≥ K₀, eps k < (μ k - lam k) / 4) ∧
          ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀)))) := rfl

@[simp, grind =]
lemma isNPHUnstableOrigin_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → E → E} :
    IsNPHUnstableOrigin h ↔
      ((∀ k : ℕ, h k 0 = 0) ∧
        ∃ (Ecs Eu : Submodule ℝ E) (hcomp : IsCompl Ecs Eu)
          (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
          (T : ℕ → E →ₗ[ℝ] E) (μ lam eps : ℕ → ℝ) (r : ℝ) (K₀ : ℕ),
          1 ≤ Module.finrank ℝ Eu ∧ 0 < r ∧
          (∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k) ∧
          (∀ k ≥ K₀, IsPseudoHyperbolicOn (h k) (T k) (μ k) (lam k) (eps k / 4)
            (Metric.ball 0 r) hcomp normCs normU) ∧
          (∀ k ≥ K₀, eps k < (μ k - lam k) / 4) ∧
          ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀)))) := Iff.rfl

/-- Spatial translation $\tilde{h}_k(x) = h_k(x + w^*) - w^*$ centering a common fixed point
$w^*$ at the origin. -/
def shiftDynSystem {E : Type*} [AddGroup E] (h : ℕ → E → E) (wStar : E) : ℕ → E → E :=
  fun k x ↦ h k (x + wStar) - wStar

lemma shiftDynSystem_def {E : Type*} [AddGroup E] (h : ℕ → E → E) (wStar : E) :
    shiftDynSystem h wStar = fun k x ↦ h k (x + wStar) - wStar := rfl

@[simp, grind =]
lemma shiftDynSystem_apply {E : Type*} [AddGroup E] (h : ℕ → E → E) (wStar : E) (k : ℕ) (x : E) :
    shiftDynSystem h wStar k x = h k (x + wStar) - wStar := rfl

@[simp, grind =]
lemma shiftDynSystem_zero {E : Type*} [AddGroup E] (h : ℕ → E → E) :
    shiftDynSystem h 0 = h := by
  ext k x
  simp

/-- Orbit translation under `shiftDynSystem`. -/
lemma nonautOrbit_shiftDynSystem {E : Type*} [AddGroup E] (h : ℕ → E → E)
    (wStar x₀ : E) (k : ℕ) :
    nonautOrbit (shiftDynSystem h wStar) x₀ k =
      nonautOrbit h (x₀ + wStar) k - wStar := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [ih, sub_add_cancel]

/-- A point $w^*$ is an *NPH unstable fixed point* of $h$ if $h_k(w^*) = w^*$ for all $k$ and the
origin is an NPH unstable fixed point of the translated system `shiftDynSystem h wStar`. -/
def IsNPHUnstableFixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → E → E) (wStar : E) : Prop :=
  (∀ k : ℕ, h k wStar = wStar) ∧ IsNPHUnstableOrigin (shiftDynSystem h wStar)

lemma isNPHUnstableFixedPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → E → E) (wStar : E) :
    IsNPHUnstableFixedPoint h wStar =
      ((∀ k : ℕ, h k wStar = wStar) ∧ IsNPHUnstableOrigin (shiftDynSystem h wStar)) := rfl

@[simp, grind =]
lemma isNPHUnstableFixedPoint_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → E → E} {wStar : E} :
    IsNPHUnstableFixedPoint h wStar ↔
      ((∀ k : ℕ, h k wStar = wStar) ∧ IsNPHUnstableOrigin (shiftDynSystem h wStar)) := Iff.rfl

lemma isNPHUnstableFixedPoint_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℕ → E → E) :
    IsNPHUnstableFixedPoint h 0 ↔ IsNPHUnstableOrigin h := by
  rw [isNPHUnstableFixedPoint_iff, shiftDynSystem_zero]
  exact and_iff_right_of_imp (fun h0 ↦ h0.1)

/-- Time-shift invariance of `IsNPHUnstableOrigin`: if the origin is NPH unstable for `h`, then it
is also NPH unstable for `fun j ↦ h (j + k₀)`. -/
theorem IsNPHUnstableOrigin.shiftTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → E → E} (hOrig : IsNPHUnstableOrigin h) (k₀ : ℕ) :
    IsNPHUnstableOrigin (fun j ↦ h (j + k₀)) := by
  rcases hOrig with ⟨hzero, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r, K₀,
    hfin, hr, hpos, hPH, heps, hdiv⟩
  refine ⟨fun j ↦ hzero (j + k₀), Ecs, Eu, hcomp, normCs, normU,
    fun j ↦ T (j + k₀), fun j ↦ μ (j + k₀), fun j ↦ lam (j + k₀), fun j ↦ eps (j + k₀),
    r, K₀, hfin, hr, fun j ↦ hpos (j + k₀), ?_, ?_, ?_⟩
  · intro j hj
    exact hPH (j + k₀) (Nat.le_add_right_of_le hj)
  · intro j hj
    exact heps (j + k₀) (Nat.le_add_right_of_le hj)
  · intro hsum
    have hsum' : Summable (fun j : ℕ ↦
        (fun n : ℕ ↦ eps (n + K₀) / (μ (n + K₀) - 2 * eps (n + K₀))) (j + k₀)) := by
      simpa only [Nat.add_right_comm] using hsum
    exact hdiv ((summable_nat_add_iff k₀).mp hsum')

/-- Time-shift invariance of `IsNPHUnstableFixedPoint`: if `wStar` is an NPH unstable fixed point
of `h`, then `wStar` is also an NPH unstable fixed point of `fun j ↦ h (j + k₀)`. -/
theorem IsNPHUnstableFixedPoint.shiftTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → E → E} {wStar : E}
    (hFP : IsNPHUnstableFixedPoint h wStar) (k₀ : ℕ) :
    IsNPHUnstableFixedPoint (fun j ↦ h (j + k₀)) wStar :=
  ⟨fun j ↦ hFP.1 (j + k₀), hFP.2.shiftTime k₀⟩

/-- Tail-congruence invariance of `IsNPHUnstableOrigin`: if `h₁` and `h₂` agree for all
sufficiently large `k` and `h₂ k 0 = 0` for all `k`, then NPH instability of the origin transfers
from `h₁` to `h₂`. -/
theorem IsNPHUnstableOrigin.congr_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h₁ h₂ : ℕ → E → E}
    (h₁_orig : IsNPHUnstableOrigin h₁) (h₂_zero : ∀ k : ℕ, h₂ k 0 = 0)
    (h_ev : ∀ᶠ k in Filter.atTop, h₁ k = h₂ k) :
    IsNPHUnstableOrigin h₂ := by
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp h_ev
  rcases h₁_orig with ⟨_, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r, K₀,
    hfin, hr, hpos, hPH, heps, hdiv⟩
  refine ⟨h₂_zero, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r, max K₀ K₁,
    hfin, hr, hpos, ?_, ?_, ?_⟩
  · intro k hk
    rw [← hK₁ k (le_of_max_le_right hk)]
    exact hPH k (le_of_max_le_left hk)
  · intro k hk
    exact heps k (le_of_max_le_left hk)
  · intro hsum
    have hsum_all : Summable (fun n : ℕ ↦ eps n / (μ n - 2 * eps n)) :=
      (summable_nat_add_iff (max K₀ K₁)).mp hsum
    exact hdiv ((summable_nat_add_iff K₀).mpr hsum_all)

/-- Tail-congruence invariance of `IsNPHUnstableFixedPoint`: if `h₁` and `h₂` agree for all
sufficiently large `k` and `wStar` is a common fixed point of `h₂`, then NPH instability at
`wStar` transfers from `h₁` to `h₂`. -/
theorem IsNPHUnstableFixedPoint.congr_eventually {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h₁ h₂ : ℕ → E → E} {wStar : E}
    (h₁_fp : IsNPHUnstableFixedPoint h₁ wStar) (h₂_fp : ∀ k : ℕ, h₂ k wStar = wStar)
    (h_ev : ∀ᶠ k in Filter.atTop, h₁ k = h₂ k) :
    IsNPHUnstableFixedPoint h₂ wStar := by
  refine ⟨h₂_fp, h₁_fp.2.congr_eventually (fun k ↦ ?_) ?_⟩
  · simp [h₂_fp k]
  · filter_upwards [h_ev] with k hk
    ext x
    simp [hk]

/-- Positive NPH witness on $\mathbb{R}^2$: the time-dependent system
$h_k(x, y) = (x, (1 + 1 / (k + 1)) y)$ has the origin as an NPH unstable fixed point by harmonic
series divergence. -/
theorem isNPHUnstableFixedPoint_harmonic_fin_two :
    IsNPHUnstableFixedPoint
      (fun (k : ℕ) (w : EuclideanSpace ℝ (Fin 2)) ↦
        !₂[w 0, (1 + 1 / ((k : ℝ) + 1)) * w 1]) 0 := by
  rw [isNPHUnstableFixedPoint_zero_iff]
  let h : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k w ↦ !₂[w 0, (1 + 1 / ((k : ℝ) + 1)) * w 1]
  let μ : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let lam : ℕ → ℝ := fun _ ↦ 1
  let eps : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 1))
  let T : ℕ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ LinearMap.ofIsCompl isCompl_coordSubspace
      (coordSubspace 0).subtype (μ k • (coordSubspace 1).subtype)
  have hT_eq : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin 2)), T k w = h k w := by
    intro k w
    have hdecomp : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
        w 1 • EuclideanSpace.single 1 (1 : ℝ) := (coord_decomp_fin_two w).symm
    let u₀ : coordSubspace 0 := ⟨EuclideanSpace.single 0 1, Submodule.subset_span rfl⟩
    let v₁ : coordSubspace 1 := ⟨EuclideanSpace.single 1 1, Submodule.subset_span rfl⟩
    have hu_apply : T k (u₀ : EuclideanSpace ℝ (Fin 2)) = (u₀ : EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ofIsCompl_apply_left isCompl_coordSubspace u₀
    have hv_apply : T k (v₁ : EuclideanSpace ℝ (Fin 2)) =
        μ k • (v₁ : EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ofIsCompl_apply_right isCompl_coordSubspace v₁
    calc
      T k w = T k (w 0 • (u₀ : EuclideanSpace ℝ (Fin 2)) +
          w 1 • (v₁ : EuclideanSpace ℝ (Fin 2))) := by
        conv_lhs => rw [hdecomp]
      _ = w 0 • T k (u₀ : EuclideanSpace ℝ (Fin 2)) +
          w 1 • T k (v₁ : EuclideanSpace ℝ (Fin 2)) := by
        rw [map_add, map_smul, map_smul]
      _ = w 0 • (u₀ : EuclideanSpace ℝ (Fin 2)) +
          w 1 • (μ k • (v₁ : EuclideanSpace ℝ (Fin 2))) := by
        rw [hu_apply, hv_apply]
      _ = h k w := by
        ext i
        fin_cases i <;> simp [h, μ, u₀, v₁, mul_comm]
  refine ⟨fun k ↦ ?_, coordSubspace 0, coordSubspace 1, isCompl_coordSubspace,
    (coordSubspace 0).subtypeNormSeminorm, (coordSubspace 1).subtypeNormSeminorm,
    T, μ, lam, eps, 1, 0, ?_, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · rw [finrank_coordSubspace 1]
  · intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨?_, zero_lt_one, ?_⟩
    · dsimp only [μ]; positivity
    · dsimp only [eps]; positivity
  · intro k _
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hμ_gt : 1 < μ k := by dsimp only [μ]; linarith [div_pos zero_lt_one hk_pos]
    have hμ_nonneg : 0 ≤ μ k := by positivity
    have heps_pos : 0 < eps k / 4 := by dsimp only [eps]; positivity
    have hsub : μ k - lam k = 1 / ((k : ℝ) + 1) := by dsimp only [μ, lam]; ring
    have heps_lt : eps k / 4 < (μ k - lam k) / 4 := by
      rw [hsub]
      dsimp only [eps]
      have hdiv_lt : 1 / (8 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
        apply div_lt_div_of_pos_left zero_lt_one hk_pos
        linarith
      linarith
    refine ⟨le_rfl, hμ_gt, heps_pos, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      fun u hu ↦ (coordSubspace 0).subtypeNormSeminorm_pos_of_ne_zero hu,
      fun v hv ↦ (coordSubspace 1).subtypeNormSeminorm_pos_of_ne_zero hv,
      ?_, ?_, ?_, heps_lt, ?_⟩
    · ext i; fin_cases i <;> simp
    · intro u
      have hTu : T k u = u := LinearMap.ofIsCompl_apply_left isCompl_coordSubspace u
      refine ⟨by rw [hTu]; exact u.property, ?_⟩
      simp [lam, hTu]
    · intro v
      have hTv : T k v = μ k • (v : EuclideanSpace ℝ (Fin 2)) :=
        LinearMap.ofIsCompl_apply_right isCompl_coordSubspace v
      refine ⟨by rw [hTv]; exact Submodule.smul_mem _ (μ k) v.property, ?_⟩
      simp [hTv, norm_smul, abs_of_nonneg hμ_nonneg]
    · intro w₁ _ w₂ _
      rw [hT_eq k w₁, hT_eq k w₂, sub_self, sub_self, sub_zero, splitMaxNorm_zero]
      exact mul_nonneg heps_pos.le (splitMaxNorm_nonneg _ _ _ _)
  · intro k _
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsub : μ k - lam k = 1 / ((k : ℝ) + 1) := by dsimp only [μ, lam]; ring
    rw [hsub, div_div]
    dsimp only [eps]
    apply div_lt_div_of_pos_left zero_lt_one (by positivity)
    linarith
  · intro hsum
    have hlower : ∀ k : ℕ, (1 / 16 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        eps (k + 0) / (μ (k + 0) - 2 * eps (k + 0)) := by
      intro k
      simp only [Nat.add_zero]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hden_pos : 0 < μ k - 2 * eps k := by
        dsimp only [μ, eps]
        have hpos1 : 0 < 1 / ((k : ℝ) + 1) := div_pos zero_lt_one hk_pos
        have hsmall : 2 * (1 / (8 * ((k : ℝ) + 1))) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
        linarith
      have hden_le : μ k - 2 * eps k ≤ 2 := by
        dsimp only [μ, eps]
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
        have h2 : 0 ≤ 2 * (1 / (8 * ((k : ℝ) + 1))) := by positivity
        linarith
      have hcast : (((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one, one_div]
      rw [hcast]
      calc
        (1 / 16 : ℝ) * (1 / ((k : ℝ) + 1)) = (1 / (8 * ((k : ℝ) + 1))) / 2 := by
          field_simp
          ring
        _ ≤ (1 / (8 * ((k : ℝ) + 1))) / (μ k - 2 * eps k) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = eps k / (μ k - 2 * eps k) := rfl
    have hsum_scaled : Summable (fun k : ℕ ↦ (1 / 16 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹) :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity) hlower hsum
    have hsum_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa using hsum_scaled.mul_left 16
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum_shift)

/-- Negative NPH witness on $\mathbb{R}^2$: the origin is not an NPH unstable fixed point of the
autonomous contraction $(x, y) \mapsto (x / 2, y / 2)$. -/
theorem not_isNPHUnstableFixedPoint_half_fin_two :
    ¬ IsNPHUnstableFixedPoint
      (fun (_ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) ↦ !₂[w 0 / 2, w 1 / 2]) 0 := by
  rw [isNPHUnstableFixedPoint_zero_iff]
  rintro ⟨_, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r, K₀, hfin, _, _, hPH, _, _⟩
  have hfin_pos : 0 < Module.finrank ℝ Eu := lt_of_lt_of_le zero_lt_one hfin
  have hEu_nontriv : Nontrivial Eu := Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Eu)
  have hEu_ne_bot : Eu ≠ ⊥ := by
    intro hbot
    apply hv₀
    exact Subtype.ext (by simpa [hbot] using v₀.property)
  exact not_isPseudoHyperbolicOn_half_smul_fin_two
    (T K₀) (μ K₀) (lam K₀) (eps K₀ / 4) (Metric.ball 0 r) hcomp normCs normU hEu_ne_bot
    (hPH K₀ le_rfl)

end NPHUnstable

end Dynamics
