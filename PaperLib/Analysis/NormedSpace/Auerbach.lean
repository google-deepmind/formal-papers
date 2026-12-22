module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.Analysis.BanachLocalTheory.Auerbach

import TauCeti.Analysis.Normed.Module.KadecSnobar

/-!
# Auerbach Systems and Relative Projection Constants

This module develops normalized biorthogonal systems (*Auerbach systems*) and *relative projection
constants* of subspaces in seminormed and normed spaces:

1. **Auerbach systems (`NormedSpace.IsAuerbachSystem`, factored onto `TauCeti.IsAuerbachSystem`)**:
   linear independence, coordinate expansion on finite spans, dual functional bounds, two-sided
   `ℓ^∞`–`ℓ^1` norm bounds for linear combinations, and transport along surjective linear
   isometries.
2. **Auerbach–Taylor theorem (`NormedSpace.exists_isAuerbachSystem`)**: every finite-dimensional
   normed space over `ℝ` or `ℂ` admits an Auerbach basis, obtained by delegating to
   `TauCeti.exists_isAuerbach_basis` from `PaperLib.Analysis.BanachLocalTheory.Auerbach`.
3. **Auerbach subspace projections (`Submodule.exists_isIdempotentElem_range_eq_norm_le_finrank`)**:
   every finite-dimensional subspace `M` of a normed space over `ℝ` or `ℂ` is the range of a
   continuous idempotent projection of norm at most `Module.finrank 𝕜 M`.
4. **Relative projection constants (`Submodule.realRelativeProjectionConstant`)**: exact values on
   `⊥` and `⊤`, the `≥ 1` lower bound for nontrivial complemented subspaces, linear isometric
   invariance, the Kadec–Snobar `√(dim M)` and Auerbach `dim M` upper bounds, and Hilbert-space
   optimality `= 1` for nonzero subspaces admitting an orthogonal projection.

## Main declarations

* `NormedSpace.IsAuerbachSystem`: alias for `TauCeti.IsAuerbachSystem` (`‖e i‖ = 1`, `‖f i‖ = 1`,
  `f i (e j) = δ_{ij}`).
* `NormedSpace.IsAuerbachSystem.linearIndependent`: linear independence of any Auerbach family.
* `NormedSpace.IsAuerbachSystem.sum_apply_smul_eq`: unique coordinate expansion on finite spans.
* `NormedSpace.IsAuerbachSystem.norm_le_norm_sum_smul`,
  `NormedSpace.IsAuerbachSystem.norm_sum_smul_le_sum_norm`: two-sided `ℓ^∞`–`ℓ^1` norm estimates.
* `NormedSpace.exists_isAuerbachSystem`: the Auerbach–Taylor theorem on finite-dimensional normed
  spaces over `ℝ` or `ℂ`.
* `NormedSpace.exists_isAuerbachSystem_fin_two_real`,
  `NormedSpace.exists_not_isAuerbachSystem_fin_two_real`: positive and negative witnesses on
  `Fin 2 → ℝ`.
* `Submodule.exists_isIdempotentElem_range_eq_norm_le_finrank` (reused from
  `PaperLib.Analysis.BanachLocalTheory.Auerbach`): existence of a continuous linear projection
  onto a finite-dimensional subspace `M` with operator norm at most `Module.finrank 𝕜 M`.
* `Submodule.realRelativeProjectionConstant`: infimum of `‖P‖` over continuous idempotent linear
  maps `P : E →L[𝕜] E` with range `M`.
* `Submodule.realRelativeProjectionConstant_bot`, `Submodule.realRelativeProjectionConstant_top`,
  `Submodule.one_le_realRelativeProjectionConstant`: boundary values and sharp lower bound `≥ 1`.
* `LinearIsometryEquiv.realRelativeProjectionConstant_map`: invariance under surjective linear
  isometries.
* `Submodule.realRelativeProjectionConstant_le_sqrt_finrank`,
  `Submodule.realRelativeProjectionConstant_le_finrank`: Kadec–Snobar and Auerbach upper bounds.
* `Submodule.realRelativeProjectionConstant_eq_one_of_hasOrthogonalProjection`,
  `Submodule.realRelativeProjectionConstant_eq_one_of_isClosed`: Hilbert-space optimality
  `M.realRelativeProjectionConstant 𝕜 = 1` for nonzero orthocomplemented and closed subspaces.

## References

* Tomasz Kobos, Grzegorz Lewicki, *$2$-strong uniqueness of a best approximation and of minimal
  projections in complex polytope norms and their duals*, arXiv:2504.03542 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function Metric Module Set

namespace NormedSpace

section AuerbachGeneral

variable (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Families `e : ι → E` and `f : ι → StrongDual 𝕜 E` form an *Auerbach system* in `E` over `𝕜`
if every vector `e i` and every dual functional `f i` has norm `1`, and `f i (e j) = δ_{ij}` for
all `i, j : ι` (factored onto `TauCeti.IsAuerbachSystem`). -/
abbrev IsAuerbachSystem (e : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  TauCeti.IsAuerbachSystem e f

variable {𝕜}

/-- Defining characterization of `IsAuerbachSystem` under decidable index equality. -/
theorem isAuerbachSystem_def [DecidableEq ι] {e : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAuerbachSystem 𝕜 e f ↔
      (∀ i, ‖e i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧ ∀ i j, f i (e j) = if i = j then 1 else 0 :=
  TauCeti.isAuerbachSystem_def e f

/-- Characterization of `IsAuerbachSystem` without `DecidableEq` via diagonal and off-diagonal
pairings. -/
@[grind =]
theorem isAuerbachSystem_iff {e : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAuerbachSystem 𝕜 e f ↔
      (∀ i, ‖e i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧ (∀ i, f i (e i) = 1) ∧
        ∀ ⦃i j⦄, i ≠ j → f i (e j) = 0 := by
  classical
  rw [isAuerbachSystem_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩
  · rintro ⟨hdiag, hoff⟩ i j
    split_ifs with hij
    · exact hij ▸ hdiag i
    · exact hoff hij

namespace IsAuerbachSystem

/-- Every vector in an Auerbach system has unit norm. -/
theorem norm_vec {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f) (i : ι) :
    ‖e i‖ = 1 :=
  TauCeti.IsAuerbachSystem.norm_left h i

/-- Every dual functional in an Auerbach system has unit operator norm. -/
theorem norm_dual {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f) (i : ι) :
    ‖f i‖ = 1 :=
  TauCeti.IsAuerbachSystem.norm_right h i

/-- Kronecker-delta pairing formula for an Auerbach system. -/
theorem apply_eq [DecidableEq ι] {e : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAuerbachSystem 𝕜 e f) (i j : ι) :
    f i (e j) = if i = j then 1 else 0 :=
  TauCeti.IsAuerbachSystem.apply h i j

/-- Diagonal pairing `f i (e i) = 1` in an Auerbach system. -/
theorem apply_self {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f) (i : ι) :
    f i (e i) = 1 :=
  TauCeti.IsAuerbachSystem.apply_self h i

/-- Off-diagonal pairing `f i (e j) = 0` for `i ≠ j` in an Auerbach system. -/
theorem apply_ne {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    {i j : ι} (hij : i ≠ j) :
    f i (e j) = 0 :=
  TauCeti.IsAuerbachSystem.apply_ne h hij

/-- Each dual functional in an Auerbach system is `1`-bounded: `‖f i x‖ ≤ ‖x‖`. -/
theorem norm_apply_le {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    (i : ι) (x : E) :
    ‖f i x‖ ≤ ‖x‖ := by
  simpa only [h.norm_dual i, one_mul] using (f i).le_opNorm x

/-- Evaluating `f j` on a finite linear combination over `s : Finset ι` extracts the `j`-th
coefficient when `j ∈ s`. -/
theorem apply_sum_smul {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    (s : Finset ι) (c : ι → 𝕜) {j : ι} (hj : j ∈ s) :
    f j (∑ i ∈ s, c i • e i) = c j := by
  classical
  rw [map_sum]
  calc
    ∑ i ∈ s, f j (c i • e i) = ∑ i ∈ s, if j = i then c i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, h.apply_eq]
      split_ifs <;> simp
    _ = c j := by simp [hj]

/-- **Linear independence of Auerbach systems**: the vector family `e` of any Auerbach system over
`𝕜` is `𝕜`-linearly independent. -/
theorem linearIndependent {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f) :
    LinearIndependent 𝕜 e :=
  TauCeti.IsAuerbachSystem.linearIndependent h

section Fintype

variable [Fintype ι]

/-- Evaluating `f j` on a full finite linear combination `∑ i, c i • e i` recovers `c j`. -/
theorem apply_fintype_sum_smul {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    (c : ι → 𝕜) (j : ι) :
    f j (∑ i, c i • e i) = c j :=
  h.apply_sum_smul Finset.univ c (Finset.mem_univ j)

/-- **Coordinate expansion on finite spans**: every `x ∈ Submodule.span 𝕜 (Set.range e)` expands as
`x = ∑ i, f i x • e i`. -/
theorem sum_apply_smul_eq {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    {x : E} (hx : x ∈ Submodule.span 𝕜 (Set.range e)) :
    ∑ i, f i x • e i = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
  simp only [h.apply_fintype_sum_smul]

/-- **Uniqueness of Auerbach coordinates**: if `x = ∑ i, c i • e i`, then `c i = f i x`. -/
theorem eq_apply_of_sum_smul_eq {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    {c : ι → 𝕜} {x : E} (hx : ∑ i, c i • e i = x) (j : ι) :
    c j = f j x := by
  rw [← hx, h.apply_fintype_sum_smul]

/-- **Lower `ℓ^∞` coordinate bound**: `‖c j‖ ≤ ‖∑ i, c i • e i‖` for every `j : ι`. -/
theorem norm_le_norm_sum_smul {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f)
    (c : ι → 𝕜) (j : ι) :
    ‖c j‖ ≤ ‖∑ i, c i • e i‖ := by
  simpa only [h.apply_fintype_sum_smul] using h.norm_apply_le j (∑ i, c i • e i)

/-- **Upper `ℓ^1` triangle bound**: `‖∑ i, c i • e i‖ ≤ ∑ i, ‖c i‖`. -/
theorem norm_sum_smul_le_sum_norm {e : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAuerbachSystem 𝕜 e f) (c : ι → 𝕜) :
    ‖∑ i, c i • e i‖ ≤ ∑ i, ‖c i‖ := by
  calc
    ‖∑ i, c i • e i‖ ≤ ∑ i, ‖c i • e i‖ := norm_sum_le Finset.univ (fun i ↦ c i • e i)
    _ = ∑ i, ‖c i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, h.norm_vec i, mul_one]

end Fintype

/-- Transport an Auerbach system along a surjective `𝕜`-linear isometry `T : E ≃ₗᵢ[𝕜] F`. -/
theorem map {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {e : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsAuerbachSystem 𝕜 e f) (T : E ≃ₗᵢ[𝕜] F) :
    IsAuerbachSystem 𝕜 (fun i ↦ T (e i))
      (fun i ↦ (f i).comp T.symm.toLinearIsometry.toContinuousLinearMap) :=
  TauCeti.IsAuerbachSystem.map h T

end IsAuerbachSystem

end AuerbachGeneral

end NormedSpace

namespace LinearIsometryEquiv

/-- Invariance of Auerbach systems under `𝕜`-linear isometric equivalence. -/
theorem isAuerbachSystem_iff {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (T : E ≃ₗᵢ[𝕜] F)
    {e : ι → E} {f : ι → StrongDual 𝕜 E} :
    NormedSpace.IsAuerbachSystem 𝕜 (fun i ↦ T (e i))
        (fun i ↦ (f i).comp T.symm.toLinearIsometry.toContinuousLinearMap) ↔
      NormedSpace.IsAuerbachSystem 𝕜 e f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map T⟩
  convert h.map T.symm using 1
  · ext i
    exact (T.symm_apply_apply (e i)).symm
  · ext i x
    simp

end LinearIsometryEquiv

namespace NormedSpace

section AuerbachTaylor

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Auerbach–Taylor theorem**: every finite-dimensional normed space `E` over `ℝ` or `ℂ` admits
a basis `b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E` and dual functionals
`f : Fin (Module.finrank 𝕜 E) → StrongDual 𝕜 E` forming an Auerbach system. -/
theorem exists_isAuerbachSystem [FiniteDimensional 𝕜 E] :
    ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (f : Fin (Module.finrank 𝕜 E) → StrongDual 𝕜 E),
      IsAuerbachSystem 𝕜 b f := by
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := E)
  exact ⟨b, fun i ↦ (b.coord i).toContinuousLinearMap, hb.isAuerbachSystem⟩

end AuerbachTaylor

/-- Positive non-vacuity witness on `Fin 2 → ℝ`: the `2`-dimensional real supremum-norm plane admits
an Auerbach system indexed by `Fin 2`. -/
theorem exists_isAuerbachSystem_fin_two_real :
    ∃ (e : Fin 2 → (Fin 2 → ℝ)) (f : Fin 2 → StrongDual ℝ (Fin 2 → ℝ)),
      IsAuerbachSystem ℝ e f := by
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  obtain ⟨b, f, hbf⟩ := exists_isAuerbachSystem ℝ (Fin 2 → ℝ)
  let σ : Fin 2 ≃ Fin (Module.finrank ℝ (Fin 2 → ℝ)) := finCongr hfin.symm
  refine ⟨fun i ↦ b (σ i), fun i ↦ f (σ i), ?_⟩
  rw [isAuerbachSystem_iff]
  exact ⟨fun i ↦ hbf.norm_vec (σ i), fun i ↦ hbf.norm_dual (σ i),
    fun i ↦ hbf.apply_self (σ i), fun i j hij ↦ hbf.apply_ne (σ.injective.ne hij)⟩

/-- Negative non-tautology witness on `Fin 2 → ℝ`: the zero vector and zero functional families
indexed by `Fin 2` do not form an Auerbach system. -/
theorem exists_not_isAuerbachSystem_fin_two_real :
    ∃ (e : Fin 2 → (Fin 2 → ℝ)) (f : Fin 2 → StrongDual ℝ (Fin 2 → ℝ)),
      ¬ IsAuerbachSystem ℝ e f :=
  ⟨0, 0, fun h ↦ by simpa using h.norm_vec 0⟩

end NormedSpace

namespace Submodule

section RealRelativeProjectionConstant

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The *real relative projection constant* `λ_𝕜(M, E)` of a `𝕜`-linear subspace `M` of a
seminormed space `E` is the infimum in `ℝ` of `‖P‖` over all continuous idempotent linear operators
`P : E →L[𝕜] E` with range `M` (taking the real `sInf` value `0` when no such projection
exists). -/
noncomputable def realRelativeProjectionConstant (M : Submodule 𝕜 E) : ℝ :=
  sInf {r : ℝ | ∃ P : E →L[𝕜] E, IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M ∧ r = ‖P‖}

variable {𝕜}

/-- Unfolded set-infimum expression for `Submodule.realRelativeProjectionConstant`. -/
theorem realRelativeProjectionConstant_def (M : Submodule 𝕜 E) :
    M.realRelativeProjectionConstant 𝕜 =
      sInf {r : ℝ | ∃ P : E →L[𝕜] E,
        IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M ∧ r = ‖P‖} := by
  rfl

private theorem bddBelow_projectionNormSet (M : Submodule 𝕜 E) :
    BddBelow {r : ℝ | ∃ P : E →L[𝕜] E,
      IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M ∧ r = ‖P‖} :=
  ⟨0, by rintro _ ⟨P, -, -, rfl⟩; exact norm_nonneg P⟩

/-- The real relative projection constant is always nonnegative. -/
theorem realRelativeProjectionConstant_nonneg (M : Submodule 𝕜 E) :
    0 ≤ M.realRelativeProjectionConstant 𝕜 := by
  rw [realRelativeProjectionConstant_def]
  exact Real.sInf_nonneg fun _ ⟨P, _, _, hr⟩ ↦ hr ▸ norm_nonneg P

/-- Any continuous idempotent linear projection `P : E →L[𝕜] E` onto `M` bounds the real relative
projection constant from above: `M.realRelativeProjectionConstant 𝕜 ≤ ‖P‖`. -/
theorem realRelativeProjectionConstant_le_of_isIdempotentElem {M : Submodule 𝕜 E} {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (hrange : LinearMap.range P.toLinearMap = M) :
    M.realRelativeProjectionConstant 𝕜 ≤ ‖P‖ :=
  csInf_le (bddBelow_projectionNormSet M) ⟨P, hP, hrange, rfl⟩

/-- When `M` admits at least one continuous linear projection,
`c ≤ M.realRelativeProjectionConstant 𝕜` holds if and only if `c ≤ ‖P‖` for every continuous
idempotent projection `P` onto `M`. -/
theorem le_realRelativeProjectionConstant_iff {M : Submodule 𝕜 E}
    (hex : ∃ P : E →L[𝕜] E, IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M) {c : ℝ} :
    c ≤ M.realRelativeProjectionConstant 𝕜 ↔
      ∀ P : E →L[𝕜] E, IsIdempotentElem P → LinearMap.range P.toLinearMap = M → c ≤ ‖P‖ := by
  obtain ⟨P₀, hP₀, hr₀⟩ := hex
  have hne : {r : ℝ | ∃ P : E →L[𝕜] E,
      IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M ∧ r = ‖P‖}.Nonempty :=
    ⟨‖P₀‖, P₀, hP₀, hr₀, rfl⟩
  rw [realRelativeProjectionConstant_def, le_csInf_iff (bddBelow_projectionNormSet M) hne]
  constructor
  · intro h P hP hrange
    exact h ‖P‖ ⟨P, hP, hrange, rfl⟩
  · rintro h _ ⟨P, hP, hrange, rfl⟩
    exact h P hP hrange

/-- The zero subspace `{0}` has real relative projection constant `0`. -/
@[simp, grind =]
theorem realRelativeProjectionConstant_bot :
    (⊥ : Submodule 𝕜 E).realRelativeProjectionConstant 𝕜 = 0 := by
  refine le_antisymm ?_ (realRelativeProjectionConstant_nonneg ⊥)
  simpa only [norm_zero] using
    realRelativeProjectionConstant_le_of_isIdempotentElem (M := (⊥ : Submodule 𝕜 E))
      (P := (0 : E →L[𝕜] E)) IsIdempotentElem.zero LinearMap.range_zero

end RealRelativeProjectionConstant

section RealRelativeProjectionConstantNormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any nontrivial complemented subspace `M ≠ ⊥` admitting a continuous idempotent projection onto
`M` satisfies `1 ≤ M.realRelativeProjectionConstant 𝕜`. -/
theorem one_le_realRelativeProjectionConstant {M : Submodule 𝕜 E} (hM : M ≠ ⊥)
    (hex : ∃ P : E →L[𝕜] E, IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M) :
    1 ≤ M.realRelativeProjectionConstant 𝕜 := by
  rw [le_realRelativeProjectionConstant_iff hex]
  intro P hP hrange
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.2 hm0
  obtain ⟨y, rfl⟩ : m ∈ LinearMap.range P.toLinearMap := hrange.symm ▸ hm
  have hPy : P (P y) = P y := ContinuousLinearMap.ext_iff.1 hP y
  have hle : ‖P y‖ ≤ ‖P‖ * ‖P y‖ := by
    simpa only [hPy] using P.le_opNorm (P y)
  exact (le_mul_iff_one_le_left hm_pos).1 hle

/-- In a nontrivial normed space `E`, the full space `⊤` has real relative projection constant
`1`. -/
@[simp]
theorem realRelativeProjectionConstant_top [Nontrivial E] :
    (⊤ : Submodule 𝕜 E).realRelativeProjectionConstant 𝕜 = 1 := by
  have hid_idem : IsIdempotentElem (ContinuousLinearMap.id 𝕜 E) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hid_range : LinearMap.range (ContinuousLinearMap.id 𝕜 E).toLinearMap = ⊤ :=
    LinearMap.range_id
  apply le_antisymm
  · simpa only [ContinuousLinearMap.norm_id] using
      realRelativeProjectionConstant_le_of_isIdempotentElem hid_idem hid_range
  · exact one_le_realRelativeProjectionConstant top_ne_bot ⟨ContinuousLinearMap.id 𝕜 E, hid_idem,
      hid_range⟩

end RealRelativeProjectionConstantNormed

end Submodule

namespace LinearIsometryEquiv

private lemma conj_projection_mem {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] (U : X ≃ₗᵢ[𝕜] Y) {N : Submodule 𝕜 X} {r : ℝ}
    (hr : ∃ P : X →L[𝕜] X, IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = N ∧ r = ‖P‖) :
    ∃ Q : Y →L[𝕜] Y, IsIdempotentElem Q ∧
      LinearMap.range Q.toLinearMap = N.map U.toLinearMap ∧ r = ‖Q‖ := by
  obtain ⟨P, hP, hrange, rfl⟩ := hr
  let Q : Y →L[𝕜] Y :=
    U.toLinearIsometry.toContinuousLinearMap.comp
      (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  have hQ : IsIdempotentElem Q := by
    ext y
    have hPy : P (P (U.symm y)) = P (U.symm y) :=
      ContinuousLinearMap.ext_iff.1 hP (U.symm y)
    simp [Q, hPy]
  have hQrange : LinearMap.range Q.toLinearMap = N.map U.toLinearMap := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨P (U.symm w), hrange ▸ ⟨U.symm w, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := hrange.symm ▸ hx
      have hPx : P x = x := by
        rw [← hz]
        exact ContinuousLinearMap.ext_iff.1 hP z
      refine ⟨U x, ?_⟩
      change U (P (U.symm (U x))) = U x
      rw [U.symm_apply_apply, hPx]
  have hnorm : ‖P‖ = ‖Q‖ := by
    apply le_antisymm
    · refine P.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_
      have hx : ‖P x‖ = ‖Q (U x)‖ := by
        change ‖P x‖ = ‖U (P (U.symm (U x)))‖
        rw [U.symm_apply_apply, U.norm_map]
      rw [hx]
      exact (Q.le_opNorm (U x)).trans_eq (by rw [U.norm_map])
    · refine Q.opNorm_le_bound (norm_nonneg P) fun y ↦ ?_
      change ‖U (P (U.symm y))‖ ≤ ‖P‖ * ‖y‖
      rw [U.norm_map]
      exact (P.le_opNorm (U.symm y)).trans_eq (by rw [U.symm.norm_map])
  exact ⟨Q, hQ, hQrange, hnorm⟩

/-- **Linear isometric invariance of the real relative projection constant**: for any surjective
linear isometry `T : E ≃ₗᵢ[𝕜] F`, `(M.map T.toLinearMap).realRelativeProjectionConstant 𝕜` equals
`M.realRelativeProjectionConstant 𝕜`. -/
theorem realRelativeProjectionConstant_map {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (T : E ≃ₗᵢ[𝕜] F) (M : Submodule 𝕜 E) :
    (M.map T.toLinearMap).realRelativeProjectionConstant 𝕜 =
      M.realRelativeProjectionConstant 𝕜 := by
  simp only [Submodule.realRelativeProjectionConstant_def]
  congr 1
  ext r
  refine ⟨fun hr ↦ ?_, conj_projection_mem T⟩
  have hM : (M.map T.toLinearMap).map T.symm.toLinearMap = M := by
    ext x
    simp
  exact hM ▸ conj_projection_mem T.symm hr

end LinearIsometryEquiv

namespace Submodule

section SharpBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Kadec–Snobar upper bound on the real relative projection constant**: for every
finite-dimensional subspace `M` of a normed space `E` over `ℝ` or `ℂ`,
`M.realRelativeProjectionConstant 𝕜` is at most `√(Module.finrank 𝕜 M)`. -/
theorem realRelativeProjectionConstant_le_sqrt_finrank (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    M.realRelativeProjectionConstant 𝕜 ≤ √(Module.finrank 𝕜 M) := by
  obtain ⟨Q, hQ_id, hQ_norm⟩ := M.exists_projection_norm_le_sqrt_finrank
  let P : E →L[𝕜] E := M.subtypeL.comp Q
  have hP_idem : IsIdempotentElem P := by
    ext x
    change (Q (Q x) : E) = (Q x : E)
    rw [hQ_id (Q x)]
  have hP_range : LinearMap.range P.toLinearMap = M := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (Q y).property
    · intro hx
      refine ⟨x, ?_⟩
      change (Q x : E) = x
      exact congrArg Subtype.val (hQ_id ⟨x, hx⟩)
  have hP_norm : ‖P‖ ≤ √(Module.finrank 𝕜 M) := by
    refine P.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
    change ‖(Q x : E)‖ ≤ √(Module.finrank 𝕜 M) * ‖x‖
    exact (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg x))
  exact (realRelativeProjectionConstant_le_of_isIdempotentElem hP_idem hP_range).trans hP_norm

/-- **Auerbach upper bound on the real relative projection constant**: for every finite-dimensional
subspace `M` of a normed space `E` over `ℝ` or `ℂ`, `M.realRelativeProjectionConstant 𝕜` is at most
`Module.finrank 𝕜 M`. -/
theorem realRelativeProjectionConstant_le_finrank (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    M.realRelativeProjectionConstant 𝕜 ≤ Module.finrank 𝕜 M := by
  obtain ⟨P, hP, hrange, hnorm⟩ := M.exists_isIdempotentElem_range_eq_norm_le_finrank
  exact (realRelativeProjectionConstant_le_of_isIdempotentElem hP hrange).trans hnorm

end SharpBounds

section HilbertOptimality

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Hilbert-space optimality**: every nonzero subspace `M` of an inner product space over `ℝ` or
`ℂ` that admits an orthogonal projection (in particular, every nonzero closed subspace of a Hilbert
space) has real relative projection constant `1`. -/
theorem realRelativeProjectionConstant_eq_one_of_hasOrthogonalProjection
    (M : Submodule 𝕜 E) [M.HasOrthogonalProjection] (hM : M ≠ ⊥) :
    M.realRelativeProjectionConstant 𝕜 = 1 := by
  have h_idem : IsIdempotentElem M.starProjection := M.isIdempotentElem_starProjection
  have h_range : LinearMap.range M.starProjection.toLinearMap = M := M.range_starProjection
  apply le_antisymm
  · exact (realRelativeProjectionConstant_le_of_isIdempotentElem h_idem h_range).trans_eq
      (M.norm_starProjection hM)
  · exact one_le_realRelativeProjectionConstant hM ⟨M.starProjection, h_idem, h_range⟩

/-- In a Hilbert space over `ℝ` or `ℂ`, every nonzero closed subspace `M` has real relative
projection constant `1`. -/
theorem realRelativeProjectionConstant_eq_one_of_isClosed [CompleteSpace E]
    {M : Submodule 𝕜 E} (hM_closed : IsClosed (M : Set E)) (hM : M ≠ ⊥) :
    M.realRelativeProjectionConstant 𝕜 = 1 := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  exact M.realRelativeProjectionConstant_eq_one_of_hasOrthogonalProjection hM

end HilbertOptimality

end Submodule
