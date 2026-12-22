/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.Nonsingular
public import PaperLib.Geometry.RetractRational.Rationality
public import Mathlib.Topology.Homotopy.Basic

import PaperLib.Geometry.RetractRational.NonsingularProps
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact-Open Regular Approximation, Local Ambient Retractions, and Sharpness Witnesses

This module develops characterizations under standard Lean axioms, elementary base cases, and
hypothesis-sharpness counterexamples for regular approximation and resolution of rational maps into
real affine varieties:

1. **Compact-open closure vs uniform convergence on compacta**
   (`MvPolynomial.mem_closure_regularMap_eqOn_iff`, `MvPolynomial.mem_closure_regularMap_iff`,
   `MvPolynomial.mem_closure_regularMap_eqOn_iff_of_isCompact`,
   `MvPolynomial.mem_closure_regularMap_iff_of_isCompact`): equivalence between membership in the
   compact-open closure of (relative) regular maps in `C(X, Y)` and `ε`-uniform approximation on
   compact subsets of `X` (or globally on `X` when `X` is compact).
2. **Local ambient Zariski-open retractions from uniform retract rationality**
   (`MvPolynomial.IsUniformlyRetractRational.exists_ambient_zariskiOpen_retraction`): every point
   `y₀` of a uniformly retract rational real affine variety `Y ⊆ σ → ℝ` admits a Zariski-open
   neighborhood `W` in the ambient space `σ → ℝ` and a regular retraction `R : W → Y` fixing
   `Y ∩ W`.
3. **Elementary affine-space singleton base case**
   (`MvPolynomial.exists_isRegularMap_homotopic_univ`,
   `MvPolynomial.isRegularMap_restrict_singleton`,
   `MvPolynomial.exists_isRegularMap_eq_at_point_dist_lt_univ`,
   `MvPolynomial.mem_closure_regularMap_singleton_univ`): every continuous map
   `f : C(X, (Set.univ : Set (Fin m → ℝ)))` is homotopic to a regular map, restricts regularly to
   every singleton `{x₀.1}`, and lies in the compact-open closure of regular maps matching `f` at
   `x₀`.
4. **Hypothesis-sharpness counterexamples**:
   - Dropping homotopy-to-regular in relative regular approximation fails on the
     Zariski-irreducible nodal-isolated cubic `MvPolynomial.nodalIsolatedCubic` into
     `TauCeti.unitSphereLocus 0` (`MvPolynomial.not_mem_closure_regularMap_nodalIsolatedCubic`).
   - Dropping regularity of `f|_Z` fails for `u ↦ |u 0|` on `X = Z = TauCeti.unitSphereLocus 1`
     into `ℝ¹` (`MvPolynomial.not_mem_closure_regularMap_eqOn_abs_unitSphereLocus_one`).
   - Dropping compactness of the target `Ybar` in Hironaka's resolution of indeterminacies fails for
     `x ↦ (x 0)⁻¹` on `{x : Fin 1 → ℝ | x 0 ≠ 0}` into `ℝ¹`
     (`MvPolynomial.not_exists_compact_extension_inv_punctured_line`).
   - Dropping retract rationality of the target in curve approximation fails on the compact
     nonsingular Zariski-irreducible curve `MvPolynomial.twoOvalQuartic` into
     `TauCeti.unitSphereLocus 0`
     (`MvPolynomial.not_exists_isRegularMap_dist_lt_twoOvalQuartic`,
     `MvPolynomial.not_mem_closure_regularMap_twoOvalQuartic`).

## Main declarations

- `MvPolynomial.mem_closure_regularMap_eqOn_iff`, `MvPolynomial.mem_closure_regularMap_iff`,
  `MvPolynomial.mem_closure_regularMap_eqOn_iff_of_isCompact`,
  `MvPolynomial.mem_closure_regularMap_iff_of_isCompact`
- `MvPolynomial.IsUniformlyRetractRational.exists_ambient_zariskiOpen_retraction`
- `MvPolynomial.exists_isRegularMap_homotopic_univ`,
  `MvPolynomial.isRegularMap_restrict_singleton`,
  `MvPolynomial.exists_isRegularMap_eq_at_point_dist_lt_univ`,
  `MvPolynomial.mem_closure_regularMap_singleton_univ`
- `MvPolynomial.nodalIsolatedCubic`, `MvPolynomial.isAlgebraicSet_nodalIsolatedCubic`,
  `MvPolynomial.isZariskiIrreducible_nodalIsolatedCubic`,
  `MvPolynomial.nodalIsolatedCubicIndicator`,
  `MvPolynomial.not_mem_closure_regularMap_nodalIsolatedCubic`
- `MvPolynomial.not_mem_closure_regularMap_eqOn_abs_unitSphereLocus_one`
- `MvPolynomial.not_exists_compact_extension_inv_punctured_line`
- `MvPolynomial.twoOvalQuartic`, `MvPolynomial.isAlgebraicSet_twoOvalQuartic`,
  `MvPolynomial.isCompact_twoOvalQuartic`, `MvPolynomial.isZariskiIrreducible_twoOvalQuartic`,
  `MvPolynomial.isNonsingular_twoOvalQuartic`,
  `MvPolynomial.localKrullDim_twoOvalQuartic_eq_one`,
  `MvPolynomial.localKrullDim_twoOvalQuartic_le_one`,
  `MvPolynomial.twoOvalQuarticSignMap`,
  `MvPolynomial.not_exists_isRegularMap_dist_lt_twoOvalQuartic`,
  `MvPolynomial.not_mem_closure_regularMap_twoOvalQuartic`
- `PaperLib.Geometry.RetractRational` sharpness existence witnesses
  (`exists_isRetractRational_not_isNonsingular_not_isUniformlyRetractRational`,
  `exists_isRationallyConnected_not_isZariskiIrreducible_not_curveApprox`)

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Uniformity

namespace MvPolynomial

/-! ### 1. Compact-open closure vs uniform approximation on compacta -/

section CompactOpenClosure

private lemma nhds_compactOpen_hasBasis_dist {α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] (f : C(α, β)) :
    (𝓝 f).HasBasis (fun p : Set α × ℝ ↦ IsCompact p.1 ∧ 0 < p.2)
      (fun p ↦ {g : C(α, β) | ∀ x ∈ p.1, dist (g x) (f x) < p.2}) := by
  have hb := (@Metric.uniformity_basis_dist β _).compactConvergenceUniformity (α := α)
  refine (nhds_basis_uniformity' hb).to_hasBasis
    (fun p hp ↦ ⟨p, hp, fun g hg x hx ↦ by simpa [dist_comm] using hg x hx⟩)
    (fun p hp ↦ ⟨p, hp, fun g hg x hx ↦ by simpa [dist_comm] using hg x hx⟩)

private lemma mem_closure_compactOpen_iff_dist {α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] {S : Set C(α, β)} {f : C(α, β)} :
    f ∈ closure S ↔ ∀ K : Set α, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ S, ∀ x ∈ K, dist (g x) (f x) < ε := by
  rw [mem_closure_iff_frequently, (nhds_compactOpen_hasBasis_dist f).frequently_iff]
  exact ⟨fun h K hK ε hε ↦ let ⟨g, hgd, hgS⟩ := h (K, ε) ⟨hK, hε⟩; ⟨g, hgS, hgd⟩,
    fun h ⟨K, ε⟩ ⟨hK, hε⟩ ↦ let ⟨g, hgS, hgd⟩ := h K hK ε hε; ⟨g, hgd, hgS⟩⟩

/-- Membership of `f : C(X, Y)` in the compact-open closure of regular maps agreeing with `f` on
`Z ⊆ X` is equivalent to `ε`-uniform approximation on every compact subset `K ⊆ X` by regular maps
agreeing with `f` on `Z`. -/
theorem mem_closure_regularMap_eqOn_iff {σ τ : Type*} [Fintype τ] {X Z : Set (σ → ℝ)} (hZ : Z ⊆ X)
    {Y : Set (τ → ℝ)} {f : C(X, Y)} :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f' ∧
        ∀ z : Z, f' (Set.inclusion hZ z) = f (Set.inclusion hZ z)} ↔
      ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ g : X → Y, IsRegularMap g ∧
          (∀ z : Z, g (Set.inclusion hZ z) = f (Set.inclusion hZ z)) ∧
          ∀ x ∈ K, dist (g x) (f x) < ε := by
  rw [mem_closure_compactOpen_iff_dist]
  exact ⟨fun h K hK ε hε ↦ let ⟨g, ⟨hg, hgeq⟩, hd⟩ := h K hK ε hε; ⟨g, hg, hgeq, hd⟩,
    fun h K hK ε hε ↦ let ⟨g, hg, hgeq, hd⟩ := h K hK ε hε; ⟨⟨g, hg.continuous⟩, ⟨hg, hgeq⟩, hd⟩⟩

/-- Membership of `f : C(X, Y)` in the compact-open closure of regular maps is equivalent to
`ε`-uniform approximation on every compact subset `K ⊆ X` by regular maps `X → Y`. -/
theorem mem_closure_regularMap_iff {σ τ : Type*} [Fintype τ] {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    {f : C(X, Y)} :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f'} ↔
      ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ g : X → Y, IsRegularMap g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  rw [mem_closure_compactOpen_iff_dist]
  exact ⟨fun h K hK ε hε ↦ let ⟨g, hg, hd⟩ := h K hK ε hε; ⟨g, hg, hd⟩,
    fun h K hK ε hε ↦ let ⟨g, hg, hd⟩ := h K hK ε hε; ⟨⟨g, hg.continuous⟩, hg, hd⟩⟩

/-- When `X` is compact, membership of `f : C(X, Y)` in the compact-open closure of regular maps
agreeing with `f` on `Z ⊆ X` is equivalent to global `ε`-uniform approximation on `X` by regular
maps agreeing with `f` on `Z`. -/
theorem mem_closure_regularMap_eqOn_iff_of_isCompact {σ τ : Type*} [Fintype τ] {X Z : Set (σ → ℝ)}
    (hX : IsCompact X) (hZ : Z ⊆ X) {Y : Set (τ → ℝ)} {f : C(X, Y)} :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f' ∧
        ∀ z : Z, f' (Set.inclusion hZ z) = f (Set.inclusion hZ z)} ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ g : X → Y, IsRegularMap g ∧
          (∀ z : Z, g (Set.inclusion hZ z) = f (Set.inclusion hZ z)) ∧
          ∀ x : X, dist (g x) (f x) < ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  rw [mem_closure_regularMap_eqOn_iff]
  exact ⟨fun h ε hε ↦ let ⟨g, hg, hq, hd⟩ := h univ isCompact_univ ε hε
      ⟨g, hg, hq, fun x ↦ hd x (mem_univ x)⟩,
    fun h _ _ ε hε ↦ let ⟨g, hg, hq, hd⟩ := h ε hε; ⟨g, hg, hq, fun x _ ↦ hd x⟩⟩

/-- When `X` is compact, membership of `f : C(X, Y)` in the compact-open closure of regular maps is
equivalent to global `ε`-uniform approximation on `X` by regular maps `X → Y`. -/
theorem mem_closure_regularMap_iff_of_isCompact {σ τ : Type*} [Fintype τ] {X : Set (σ → ℝ)}
    (hX : IsCompact X) {Y : Set (τ → ℝ)} {f : C(X, Y)} :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f'} ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  rw [mem_closure_regularMap_iff]
  exact ⟨fun h ε hε ↦ let ⟨g, hg, hd⟩ := h univ isCompact_univ ε hε
      ⟨g, hg, fun x ↦ hd x (mem_univ x)⟩,
    fun h _ _ ε hε ↦ let ⟨g, hg, hd⟩ := h ε hε; ⟨g, hg, fun x _ ↦ hd x⟩⟩

end CompactOpenClosure

/-! ### 2. Local ambient Zariski-open retraction from uniform retract rationality -/

section AmbientRetraction

/-- Every point `y₀` of a uniformly retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`)
admits a Zariski-open neighborhood `W` in the ambient affine space `Set.univ : Set (σ → ℝ)` and a
regular retraction `R : W → Y` fixing every point of `Y ∩ W`. -/
theorem IsUniformlyRetractRational.exists_ambient_zariskiOpen_retraction {σ : Type*} [Finite σ]
    {Y : Set (σ → ℝ)} (hY : IsUniformlyRetractRational Y) (y₀ : Y) :
    ∃ (W : Set (σ → ℝ)) (R : W → Y),
      IsZariskiOpenIn W Set.univ ∧ y₀.val ∈ W ∧ IsRegularMap R ∧
        ∀ (y : σ → ℝ) (hyY : y ∈ Y) (hyW : y ∈ W), R ⟨y, hyW⟩ = ⟨y, hyY⟩ := by
  obtain ⟨_, hpt⟩ := isUniformlyRetractRational_iff.mp hY
  obtain ⟨n, U, V, i, r, hUopen, hy₀U, hVopen, hi, hr, hri⟩ := hpt y₀
  obtain ⟨P_U, hU_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hUopen
  obtain ⟨P, Q, hQne, hi_eq⟩ := hi.exists_common_denominator
  let W₀ : Set (σ → ℝ) := {z ∈ Set.univ | eval z (P_U * Q) ≠ 0}
  have hW₀_open : IsZariskiOpenIn W₀ Set.univ :=
    isZariskiOpenIn_iff_exists_eval_ne_zero.mpr ⟨P_U * Q, rfl⟩
  have hW₀_Qne : ∀ z : W₀, eval z.val Q ≠ 0 :=
      fun z hz0 ↦ z.property.2 (by rw [map_mul, hz0, mul_zero])
  let i_amb : W₀ → ↥(Set.univ : Set (Fin n → ℝ)) :=
    fun z ↦ ⟨fun j ↦ eval z.val (P j) / eval z.val Q, mem_univ _⟩
  have hi_amb_reg : IsRegularMap i_amb := fun j ↦ IsRegularFunction.div_mvPolynomial hW₀_Qne
  let W : Set (σ → ℝ) := Subtype.val '' (i_amb ⁻¹' (Subtype.val ⁻¹' V))
  have hW_open : IsZariskiOpenIn W Set.univ :=
    (hi_amb_reg.preimage_isZariskiOpenIn hVopen).trans hW₀_open
  have hU_sub_W₀ : U ⊆ W₀ := fun y hyU ↦ by
    have hy_mem : y ∈ Y ∧ eval y P_U ≠ 0 := by simpa [hU_eq] using hyU
    exact ⟨mem_univ y, by rw [map_mul]; exact mul_ne_zero hy_mem.2 (hQne ⟨y, hyU⟩)⟩
  have hi_amb_eq : ∀ y : U, (i_amb ⟨y.val, hU_sub_W₀ y.property⟩).val = (i y).val := fun y ↦
    funext fun j ↦ (hi_eq y j).symm
  have hU_sub_W : U ⊆ W := fun y hyU ↦ ⟨⟨y, hU_sub_W₀ hyU⟩, by
    change (i_amb ⟨y, hU_sub_W₀ hyU⟩).val ∈ V; rw [hi_amb_eq ⟨y, hyU⟩]; exact
        (i ⟨y, hyU⟩).property, rfl⟩
  have hW_in_W₀ : W ⊆ W₀ := (hi_amb_reg.preimage_isZariskiOpenIn hVopen).subset
  have hW_mem_V : ∀ z : W, (i_amb ⟨z.val, hW_in_W₀ z.property⟩).val ∈ V := fun z ↦ by
    obtain ⟨z', hz'V, heq⟩ := z.property
    exact (Subtype.ext heq : z' = ⟨z.val, hW_in_W₀ z.property⟩) ▸ hz'V
  let i_W : W → V := fun z ↦ ⟨(i_amb ⟨z.val, hW_in_W₀ z.property⟩).val, hW_mem_V z⟩
  have hi_W_reg : IsRegularMap i_W := (hi_amb_reg.restrict hW_in_W₀).codRestrict hW_mem_V
  let R : W → Y := Set.inclusion hUopen.subset ∘ r ∘ i_W
  refine ⟨W, R, hW_open, hU_sub_W hy₀U, (hr.comp hi_W_reg).comp_inclusion hUopen.subset,
    fun y hyY hyW ↦ ?_⟩
  have hyPU : eval y P_U ≠ 0 := fun h0 ↦ (hW_in_W₀ hyW).2 (by rw [map_mul, h0, zero_mul])
  have hyU : y ∈ U := hU_eq ▸ ⟨hyY, hyPU⟩
  have hi_eq_pt : i_W ⟨y, hyW⟩ = i ⟨y, hyU⟩ := Subtype.ext (hi_amb_eq ⟨y, hyU⟩)
  change Set.inclusion hUopen.subset (r (i_W ⟨y, hyW⟩)) = ⟨y, hyY⟩
  rw [hi_eq_pt, show r (i ⟨y, hyU⟩) = ⟨y, hyU⟩ from congrFun hri ⟨y, hyU⟩]

end AmbientRetraction

/-! ### 3. Elementary affine-space singleton base case -/

section SingletonAffineBaseCase

private lemma exists_mvPolynomial_dist_lt_of_isCompact {σ : Type*}
    {S : Set (σ → ℝ)} (hS : IsCompact S) (g : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial σ ℝ, ∀ z : S, |eval z.val P - g z| < ε := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let evalAlgHom : MvPolynomial σ ℝ →ₐ[ℝ] C(S, ℝ) :=
    { toFun := fun P ↦ ⟨fun z : S ↦ eval z.val P, (continuous_eval P).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : evalAlgHom.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : σ, x.val i ≠ y.val i := by
      by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
    exact ⟨fun z : S ↦ z.val i, ⟨evalAlgHom (X i), ⟨X i, rfl⟩, by ext z; simp [evalAlgHom]⟩, hi⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalAlgHom.range hsep
  have hg_mem : g ∈ closure (evalAlgHom.range : Set C(S, ℝ)) :=
    show g ∈ evalAlgHom.range.topologicalClosure by rw [hdense]; trivial
  obtain ⟨_, ⟨P, rfl⟩, hP_dist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  refine ⟨P, fun z ↦ ?_⟩
  have hlt : dist (evalAlgHom P z) (g z) < ε :=
    (ContinuousMap.dist_apply_le_dist z).trans_lt (by simpa [dist_comm] using hP_dist)
  simpa [evalAlgHom, Real.dist_eq] using hlt

/-- Every continuous map `f : C(X, (Set.univ : Set (Fin m → ℝ)))` into an affine space is homotopic
to a regular map (explicitly, the constant zero map via straight-line homotopy). -/
theorem exists_isRegularMap_homotopic_univ {σ : Type*} {X : Set (σ → ℝ)} {m : ℕ}
    (f : C(X, (Set.univ : Set (Fin m → ℝ)))) :
    ∃ (g : X → (Set.univ : Set (Fin m → ℝ))) (hg : IsRegularMap g),
      f.Homotopic ⟨g, hg.continuous⟩ := by
  let g : X → (Set.univ : Set (Fin m → ℝ)) := fun _ ↦ ⟨0, mem_univ _⟩
  have hg : IsRegularMap g := IsRegularMap.const ⟨0, mem_univ _⟩
  have hH_cont : Continuous (fun p : unitInterval × X ↦
      (⟨(1 - (p.1 : ℝ)) • (f p.2).val, mem_univ _⟩ : (Set.univ : Set (Fin m → ℝ)))) :=
    Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (f.continuous.comp continuous_snd))) _
  exact ⟨g, hg, ⟨{
    toContinuousMap := ⟨_, hH_cont⟩
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp [g]) }⟩⟩

/-- Restricting any map `f : X → Y` to a singleton `{x₀.1}` (`x₀ : X`) yields a regular map. -/
theorem isRegularMap_restrict_singleton {σ τ : Type*} {X : Set (σ → ℝ)} (x₀ : X)
    {Y : Set (τ → ℝ)} (f : X → Y) :
    IsRegularMap (fun z : ({x₀.val} : Set (σ → ℝ)) ↦
      f ⟨z.val, (Set.mem_singleton_iff.mp z.property).symm ▸ x₀.property⟩) :=
  (IsRegularMap.const (f x₀)).congr fun z ↦
    congrArg f (Subtype.ext (Set.mem_singleton_iff.mp z.property)).symm

/-- Given a compact subset `K ⊆ X`, a basepoint `x₀ : X`, `f : C(X, (Set.univ : Set (Fin m → ℝ)))`,
and `ε > 0`, there exists a regular map `g : X → (Set.univ : Set (Fin m → ℝ))` with `g x₀ = f x₀`
and `dist (g x) (f x) < ε` for all `x ∈ K`. -/
theorem exists_isRegularMap_eq_at_point_dist_lt_univ {σ : Type*} {X : Set (σ → ℝ)}
    (x₀ : X) {m : ℕ} (f : C(X, (Set.univ : Set (Fin m → ℝ)))) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → (Set.univ : Set (Fin m → ℝ)), IsRegularMap g ∧ g x₀ = f x₀ ∧
      ∀ x ∈ K, dist (g x) (f x) < ε := by
  let S : Set (σ → ℝ) := Subtype.val '' (K ∪ {x₀})
  have hS_compact : IsCompact S := (hK.union isCompact_singleton).image continuous_subtypeVal
  have hS_sub : S ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hx₀_S : x₀.val ∈ S := ⟨x₀, Or.inr (mem_singleton x₀), rfl⟩
  have hcoord : ∀ j : Fin m, ∃ P : MvPolynomial σ ℝ,
      ∀ z : S, |eval z.val P - (f ⟨z.val, hS_sub z.property⟩).val j| < ε / 2 := fun j ↦
    exists_mvPolynomial_dist_lt_of_isCompact hS_compact
      ⟨fun z : S ↦ (f ⟨z.val, hS_sub z.property⟩).val j, (continuous_apply j).comp
        (continuous_subtypeVal.comp (f.continuous.comp (continuous_inclusion hS_sub)))⟩
      (half_pos hε)
  choose P hP using hcoord
  let Q : Fin m → MvPolynomial σ ℝ := fun j ↦ P j + C ((f x₀).val j - eval x₀.val (P j))
  let g : X → (Set.univ : Set (Fin m → ℝ)) := fun x ↦ ⟨fun j ↦ eval x.val (Q j), mem_univ _⟩
  have hg_reg : IsRegularMap g := fun j ↦ IsRegularFunction.eval_mvPolynomial (Q j)
  have hgx₀ : g x₀ = f x₀ := Subtype.ext <| funext fun j ↦ by
    change eval x₀.val (P j + C ((f x₀).val j - eval x₀.val (P j))) = (f x₀).val j; simp
  refine ⟨g, hg_reg, hgx₀, fun x hxK ↦ ?_⟩
  change dist (g x).val (f x).val < ε
  rw [dist_pi_lt_iff hε]
  intro j
  have hx_S : x.val ∈ S := ⟨x, Or.inl hxK, rfl⟩
  have h1 := hP j ⟨x.val, hx_S⟩
  have h2 := hP j ⟨x₀.val, hx₀_S⟩
  rw [show (⟨x.val, hS_sub hx_S⟩ : X) = x from Subtype.ext rfl] at h1
  rw [show (⟨x₀.val, hS_sub hx₀_S⟩ : X) = x₀ from Subtype.ext rfl] at h2
  have hgj : (g x).val j = eval x.val (P j) + ((f x₀).val j - eval x₀.val (P j)) := by simp [g, Q]
  rw [Real.dist_eq, hgj]
  calc
    |(eval x.val (P j) + ((f x₀).val j - eval x₀.val (P j))) - (f x).val j|
      = |(eval x.val (P j) - (f x).val j) - (eval x₀.val (P j) - (f x₀).val j)| := by ring_nf
    _ ≤ |eval x.val (P j) - (f x).val j| + |eval x₀.val (P j) - (f x₀).val j| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Elementary affine-space singleton base case** for relative regular approximation into affine
spaces: for any `X ⊆ σ → ℝ`, `x₀ : X`, `m : ℕ`, and continuous map
`f : C(X, (Set.univ : Set (Fin m → ℝ)))`:
1. `f` is homotopic to a regular map,
2. the singleton restriction of `f` to `{x₀.1}` is regular, and
3. `f` belongs to the compact-open closure of regular maps matching `f` at `x₀` (both in pointwise
   `f' x₀ = f x₀` form and in relative `Set.inclusion` form). -/
theorem mem_closure_regularMap_singleton_univ {σ : Type*} {X : Set (σ → ℝ)}
    (x₀ : X) (m : ℕ) (f : C(X, (Set.univ : Set (Fin m → ℝ)))) :
    let hZ : ({x₀.val} : Set (σ → ℝ)) ⊆ X := Set.singleton_subset_iff.mpr x₀.property
    (∃ (g : X → (Set.univ : Set (Fin m → ℝ))) (hg : IsRegularMap g),
      f.Homotopic ⟨g, hg.continuous⟩) ∧
    IsRegularMap (fun z : ({x₀.val} : Set (σ → ℝ)) ↦
      f ⟨z.val, (Set.mem_singleton_iff.mp z.property).symm ▸ x₀.property⟩) ∧
    f ∈ closure {f' : C(X, (Set.univ : Set (Fin m → ℝ))) | IsRegularMap f' ∧ f' x₀ = f x₀} ∧
    f ∈ closure {f' : C(X, (Set.univ : Set (Fin m → ℝ))) | IsRegularMap f' ∧
      ∀ z : ({x₀.val} : Set (σ → ℝ)), f' (Set.inclusion hZ z) = f (Set.inclusion hZ z)} := by
  intro hZ
  have hcl_rel : f ∈ closure {f' : C(X, (Set.univ : Set (Fin m → ℝ))) | IsRegularMap f' ∧
      ∀ z : ({x₀.val} : Set (σ → ℝ)), f' (Set.inclusion hZ z) = f (Set.inclusion hZ z)} := by
    rw [mem_closure_regularMap_eqOn_iff]
    intro K hK ε hε
    obtain ⟨g, hg, hgx₀, hdist⟩ := exists_isRegularMap_eq_at_point_dist_lt_univ x₀ f hK hε
    exact ⟨g, hg, fun z ↦ by
      rw [show Set.inclusion hZ z =
          x₀ from Subtype.ext (Set.mem_singleton_iff.mp z.property), hgx₀],
      hdist⟩
  have hset_eq : {f' : C(X, (Set.univ : Set (Fin m → ℝ))) | IsRegularMap f' ∧ f' x₀ = f x₀} =
      {f' : C(X, (Set.univ : Set (Fin m → ℝ))) | IsRegularMap f' ∧
        ∀ z : ({x₀.val} : Set (σ → ℝ)), f' (Set.inclusion hZ z) = f (Set.inclusion hZ z)} := by
    ext f'
    refine ⟨fun ⟨hf', hpt⟩ ↦ ⟨hf', fun z ↦ ?_⟩,
      fun ⟨hf', hall⟩ ↦ ⟨hf', by simpa [Set.inclusion] using hall ⟨x₀.val, Set.mem_singleton
          x₀.val⟩⟩⟩
    rw [show Set.inclusion hZ z = x₀ from Subtype.ext (Set.mem_singleton_iff.mp z.property), hpt]
  exact ⟨exists_isRegularMap_homotopic_univ f, isRegularMap_restrict_singleton x₀ f,
    hset_eq ▸ hcl_rel, hcl_rel⟩

end SingletonAffineBaseCase

/-! ### 4. Hypothesis-sharpness counterexamples -/

section BivariateDivisionHelper

private noncomputable def univEquivFinOne : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  AlgEquiv.ofAlgHom (aeval ![Polynomial.X]) (Polynomial.aeval (X 0))
    (by apply Polynomial.algHom_ext; simp)
    (by apply MvPolynomial.algHom_ext; intro i; rw [Fin.eq_zero i]; simp)

private noncomputable def bivarToUnivarEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  ((renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℝ 1)).trans
    (Polynomial.mapAlgEquiv univEquivFinOne)

private lemma bivarToUnivarEquiv_X_zero :
    bivarToUnivarEquiv (X 0) = Polynomial.C Polynomial.X := by
  change (Polynomial.mapAlgEquiv univEquivFinOne)
    (finSuccEquiv ℝ 1 (rename (Equiv.swap (0 : Fin 2) 1) (X 0))) = Polynomial.C Polynomial.X
  rw [rename_X, show Equiv.swap (0 : Fin 2) 1 0 = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
  simp [univEquivFinOne]

private lemma bivarToUnivarEquiv_X_one : bivarToUnivarEquiv (X 1) = Polynomial.X := by
  change (Polynomial.mapAlgEquiv univEquivFinOne)
    (finSuccEquiv ℝ 1 (rename (Equiv.swap (0 : Fin 2) 1) (X 1))) = Polynomial.X
  rw [rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 from rfl, finSuccEquiv_X_zero]; simp

private lemma bivarToUnivarEquiv_C (c : ℝ) :
    bivarToUnivarEquiv (C c) = Polynomial.C (Polynomial.C c) := by
  change bivarToUnivarEquiv (algebraMap ℝ (MvPolynomial (Fin 2) ℝ) c) = _
  rw [AlgEquiv.commutes]; rfl

private lemma bivarToUnivarEquiv_aeval_X_zero (f : Polynomial ℝ) :
    bivarToUnivarEquiv (Polynomial.aeval (X 0) f) = Polynomial.C f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, Polynomial.C_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_eq, bivarToUnivarEquiv_C,
      bivarToUnivarEquiv_X_zero, ← Polynomial.C_pow, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma bivar_div_by_X1_sq_sub (P : MvPolynomial (Fin 2) ℝ) (h : Polynomial ℝ) :
    ∃ (Q : MvPolynomial (Fin 2) ℝ) (A B : Polynomial ℝ),
      P = Q * (X 1 ^ 2 - Polynomial.aeval (X 0) h) +
        Polynomial.aeval (X 0) A + Polynomial.aeval (X 0) B * X 1 := by
  let d : Polynomial (Polynomial ℝ) := Polynomial.X ^ 2 - Polynomial.C h
  have hd_monic : d.Monic := Polynomial.monic_X_pow_sub_C h two_ne_zero
  have hd_deg : d.degree = 2 := Polynomial.degree_X_pow_sub_C two_pos h
  let p := bivarToUnivarEquiv P
  let q := p /ₘ d
  let r := p %ₘ d
  have hdiv : r + d * q = p := Polynomial.modByMonic_add_div p d
  have hr_lt : r.degree < 2 := hd_deg ▸ Polynomial.degree_modByMonic_lt p hd_monic
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_; rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_lt (by norm_cast; omega))]
      simp [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  have hd_eq : bivarToUnivarEquiv (X 1 ^ 2 - Polynomial.aeval (X 0) h) = d := by
    rw [map_sub, map_pow, bivarToUnivarEquiv_X_one, bivarToUnivarEquiv_aeval_X_zero]
  refine ⟨bivarToUnivarEquiv.symm q, r.coeff 0, r.coeff 1, bivarToUnivarEquiv.injective ?_⟩
  rw [map_add, map_add, map_mul, map_mul, bivarToUnivarEquiv.apply_symm_apply, hd_eq,
    bivarToUnivarEquiv_aeval_X_zero, bivarToUnivarEquiv_aeval_X_zero, bivarToUnivarEquiv_X_one,
    add_assoc, ← hr_eq]
  change p = q * d + r; rw [mul_comm, add_comm, hdiv]

private lemma eval_aeval_X_zero (f : Polynomial ℝ) (a b : ℝ) :
    eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℝ) f) = Polynomial.eval a f := by
  induction f using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial _ _ => simp

private lemma poly_eq_zero_of_comp_X_sq_add_one {F : Polynomial ℝ}
    (hF : F.comp (Polynomial.X ^ 2 + 1) = 0) : F = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot F <| (Set.Ici_infinite (1 : ℝ)).mono fun s hs ↦ by
    have hs0 : 0 ≤ s - 1 := sub_nonneg.mpr hs
    let t := Real.sqrt (s - 1)
    have ht : t ^ 2 + 1 = s := by simp [t, Real.sq_sqrt hs0]
    change Polynomial.eval s F = 0
    rw [← ht]
    simpa using congrArg (Polynomial.eval t) hF

end BivariateDivisionHelper

/-! #### 4a. Sharpness of homotopy-to-regular: the nodal-isolated cubic -/

section NodalIsolatedCubic

/-- The plane nodal-isolated cubic curve `{x : Fin 2 → ℝ | x 0 ^ 2 * (x 0 - 1) = x 1 ^ 2}`,
consisting of the isolated Euclidean point `(0, 0)` and the smooth connected branch `{x 0 ≥ 1}`. -/
@[expose] def nodalIsolatedCubic : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ^ 2 * (x 0 - 1) = x 1 ^ 2}

/-- Explicit set-builder formula for `MvPolynomial.nodalIsolatedCubic`. -/
theorem nodalIsolatedCubic_def :
    nodalIsolatedCubic = {x : Fin 2 → ℝ | x 0 ^ 2 * (x 0 - 1) = x 1 ^ 2} := rfl

/-- Membership characterization for `MvPolynomial.nodalIsolatedCubic`. -/
@[simp, grind =]
theorem mem_nodalIsolatedCubic_iff {x : Fin 2 → ℝ} :
    x ∈ nodalIsolatedCubic ↔ x 0 ^ 2 * (x 0 - 1) = x 1 ^ 2 := Iff.rfl

/-- Positive `[Nontrivial]` witness: `(0, 0)` lies on `MvPolynomial.nodalIsolatedCubic`. -/
theorem zero_mem_nodalIsolatedCubic : (0 : Fin 2 → ℝ) ∈ nodalIsolatedCubic := by simp

/-- `(1, 0)` lies on `MvPolynomial.nodalIsolatedCubic`. -/
theorem one_zero_mem_nodalIsolatedCubic : (![1, 0] : Fin 2 → ℝ) ∈ nodalIsolatedCubic := by simp

/-- Negative `[Nontrivial]` witness: `(0, 1)` does not lie on `MvPolynomial.nodalIsolatedCubic`. -/
theorem zero_one_notMem_nodalIsolatedCubic : (![0, 1] : Fin 2 → ℝ) ∉ nodalIsolatedCubic := by
  simp

/-- Every point `x ∈ nodalIsolatedCubic` satisfies either `x = 0` or `1 ≤ x 0`. -/
theorem eq_zero_or_one_le_of_mem_nodalIsolatedCubic {x : Fin 2 → ℝ}
    (hx : x ∈ nodalIsolatedCubic) : x = 0 ∨ 1 ≤ x 0 := by
  rw [mem_nodalIsolatedCubic_iff] at hx
  by_cases hx0 : x 0 = 0
  · left
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by simpa [hx0] using hx.symm)
    ext i; fin_cases i <;> simp [hx0, hx1]
  · right
    have hprod_nonneg : 0 ≤ x 0 ^ 2 * (x 0 - 1) := hx ▸ sq_nonneg (x 1)
    linarith [nonneg_of_mul_nonneg_right hprod_nonneg (sq_pos_iff.mpr hx0)]

/-- `MvPolynomial.nodalIsolatedCubic` is a real algebraic set. -/
theorem isAlgebraicSet_nodalIsolatedCubic : IsAlgebraicSet ℝ nodalIsolatedCubic :=
  isAlgebraicSet_iff_exists_eval_eq_zero.mpr
    ⟨X 1 ^ 2 - X 0 ^ 2 * (X 0 - 1), by
      ext x
      simp only [mem_nodalIsolatedCubic_iff, Set.mem_ofPred_eq, map_sub, map_pow, map_mul, eval_X,
        map_one, sub_eq_zero]
      exact eq_comm⟩

/-- `MvPolynomial.nodalIsolatedCubic` is Zariski-irreducible over `ℝ`, even though `(0, 0)` is an
isolated point in its Euclidean topology. -/
theorem isZariskiIrreducible_nodalIsolatedCubic : IsZariskiIrreducible nodalIsolatedCubic := by
  rw [isZariskiIrreducible_def]
  refine ⟨⟨0, zero_mem_nodalIsolatedCubic⟩, fun W₁ W₂ hW₁ hW₂ hcov ↦ ?_⟩
  let γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → nodalIsolatedCubic :=
    fun t ↦ ⟨![t.val 0 ^ 2 + 1, t.val 0 * (t.val 0 ^ 2 + 1)], by
      rw [mem_nodalIsolatedCubic_iff]; dsimp; ring⟩
  have hγ_reg : IsRegularMap γ := fun j ↦ by
    fin_cases j
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 ^ 2 + 1)).congr fun t ↦ by simp [γ]
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 * (X 0 ^ 2 + 1))).congr fun t ↦ by simp [γ]
  have hbranch : ∀ W : Set (Fin 2 → ℝ), IsAlgebraicSet ℝ W →
      (∀ t : ℝ, ![t ^ 2 + 1, t * (t ^ 2 + 1)] ∈ W) → nodalIsolatedCubic ⊆ W := by
    intro W hW hWγ
    suffices hvan : vanishingIdeal ℝ W ≤ vanishingIdeal ℝ nodalIsolatedCubic by
      rw [← hW.zariskiClosure_eq, zariskiClosure_def]
      exact le_zeroLocus_iff_le_vanishingIdeal.mpr hvan
    intro P hP; rw [mem_vanishingIdeal_iff]
    let h_cub : Polynomial ℝ := Polynomial.X ^ 2 * (Polynomial.X - 1)
    obtain ⟨Q, A, B, hP_eq⟩ := bivar_div_by_X1_sq_sub P h_cub
    have hAB_eval : ∀ (a b : ℝ),
        eval ![a, b] (Q * (X 1 ^ 2 - Polynomial.aeval (X 0) h_cub) +
          Polynomial.aeval (X 0) A + Polynomial.aeval (X 0) B * X 1) =
        eval ![a, b] Q * (b ^ 2 - a ^ 2 * (a - 1)) +
          Polynomial.eval a A + Polynomial.eval a B * b := fun a b ↦ by
      simp [h_cub, map_add, map_mul, map_sub, map_pow, eval_aeval_X_zero]
    have hγP : ∀ t : ℝ, Polynomial.eval (t ^ 2 + 1) A +
        Polynomial.eval (t ^ 2 + 1) B * (t * (t ^ 2 + 1)) = 0 := fun t ↦ by
      have h0 : eval ![t ^ 2 + 1, t * (t ^ 2 + 1)] P = 0 := by
        simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP _ (hWγ t)
      rw [hP_eq, hAB_eval,
        show (t * (t ^ 2 + 1)) ^ 2 - (t ^ 2 + 1) ^ 2 * ((t ^ 2 + 1) - 1) = 0 by ring,
        mul_zero, zero_add] at h0
      exact h0
    have hA_zero : A = 0 := poly_eq_zero_of_comp_X_sq_add_one <|
      Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_univ.mono fun t _ ↦ by
        change Polynomial.eval t (A.comp (Polynomial.X ^ 2 + 1)) = 0
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        have hpos := hγP t; have hneg := hγP (-t)
        simp only [even_two.neg_pow, neg_mul] at hneg; linarith
    have hB_zero : B = 0 := poly_eq_zero_of_comp_X_sq_add_one <|
      Polynomial.eq_zero_of_infinite_isRoot _ <|
        (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono fun t ht ↦ by
          change Polynomial.eval t (B.comp (Polynomial.X ^ 2 + 1)) = 0
          simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one]
          have hpos := hγP t
          rw [hA_zero, Polynomial.eval_zero, zero_add] at hpos
          exact (mul_eq_zero.mp hpos).resolve_right
            (mul_ne_zero (fun h0 ↦ ht.2 (mem_singleton_iff.mpr h0)) (by positivity))
    intro x hx; rw [aeval_eq_eval]
    have hvec : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hvec, hP_eq, hAB_eval, hA_zero, hB_zero, Polynomial.eval_zero, add_zero, zero_mul,
      add_zero, sub_eq_zero.mpr hx.symm, mul_zero]
  obtain ⟨A₁, hA₁, hZ₁_eq⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hγ_reg.preimage_isZariskiClosedIn
      (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨W₁, hW₁, rfl⟩))
  obtain ⟨A₂, hA₂, hZ₂_eq⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hγ_reg.preimage_isZariskiClosedIn
      (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨W₂, hW₂, rfl⟩))
  have huniv_cov : (Set.univ : Set (Fin 1 → ℝ)) ⊆ A₁ ∪ A₂ := fun u hu ↦ by
    rcases hcov (γ ⟨u, hu⟩).property with h1 | h2
    · have hm : u ∈ Subtype.val '' (γ ⁻¹' (Subtype.val ⁻¹' (nodalIsolatedCubic ∩ W₁))) :=
        ⟨⟨u, hu⟩, ⟨(γ ⟨u, hu⟩).property, h1⟩, rfl⟩
      rw [hZ₁_eq] at hm; exact Or.inl hm.2
    · have hm : u ∈ Subtype.val '' (γ ⁻¹' (Subtype.val ⁻¹' (nodalIsolatedCubic ∩ W₂))) :=
        ⟨⟨u, hu⟩, ⟨(γ ⟨u, hu⟩).property, h2⟩, rfl⟩
      rw [hZ₂_eq] at hm; exact Or.inr hm.2
  rcases (isZariskiIrreducible_univ (K := ℝ) (σ := Fin 1)).2 A₁ A₂ hA₁ hA₂ huniv_cov with h1 | h2
  · left; refine hbranch W₁ hW₁ fun t ↦ ?_
    have hm : (fun _ : Fin 1 ↦ t) ∈
        Subtype.val '' (γ ⁻¹' (Subtype.val ⁻¹' (nodalIsolatedCubic ∩ W₁))) := by
      rw [hZ₁_eq]; exact ⟨mem_univ _, h1 (mem_univ _)⟩
    obtain ⟨u', hu', heq⟩ := hm
    exact (((Subtype.ext heq : u' = ⟨fun _ ↦ t, mem_univ _⟩) ▸ hu') :
      (γ ⟨fun _ ↦ t, mem_univ _⟩).val ∈ nodalIsolatedCubic ∩ W₁).2
  · right; refine hbranch W₂ hW₂ fun t ↦ ?_
    have hm : (fun _ : Fin 1 ↦ t) ∈
        Subtype.val '' (γ ⁻¹' (Subtype.val ⁻¹' (nodalIsolatedCubic ∩ W₂))) := by
      rw [hZ₂_eq]; exact ⟨mem_univ _, h2 (mem_univ _)⟩
    obtain ⟨u', hu', heq⟩ := hm
    exact (((Subtype.ext heq : u' = ⟨fun _ ↦ t, mem_univ _⟩) ▸ hu') :
      (γ ⟨fun _ ↦ t, mem_univ _⟩).val ∈ nodalIsolatedCubic ∩ W₂).2

/-- The continuous indicator map `C(nodalIsolatedCubic, TauCeti.unitSphereLocus 0)` sending the
isolated point `(0, 0)` (`x 0 < 1/2`) to `-e₀` (`-1`) and the smooth branch `{x 0 ≥ 1}` to `+e₀`
(`+1`). -/
noncomputable def nodalIsolatedCubicIndicator :
    C(nodalIsolatedCubic, TauCeti.unitSphereLocus 0) where
  toFun x := by
    classical
    exact if x.val 0 < 1 / 2 then
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
    else
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩
  continuous_toFun := by
    classical
    rw [continuous_iff_continuousAt]; intro x
    let negPole : TauCeti.unitSphereLocus 0 :=
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
    let posPole : TauCeti.unitSphereLocus 0 :=
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩
    rcases eq_zero_or_one_le_of_mem_nodalIsolatedCubic x.property with hx0 | hx1
    · have hlt : x.val 0 < (1 / 2 : ℝ) := by rw [hx0]; norm_num
      have hopen : IsOpen {y : nodalIsolatedCubic | y.val 0 < (1 / 2 : ℝ)} :=
        isOpen_lt ((continuous_apply 0).comp continuous_subtypeVal) continuous_const
      exact (continuousAt_const (y := negPole)).congr
        (Eventually.mono (hopen.mem_nhds hlt) fun y (hy : y.val 0 < 1 / 2) ↦ (ite_eq_left hy).symm)
    · have hgt : (1 / 2 : ℝ) < x.val 0 := by linarith
      have hopen : IsOpen {y : nodalIsolatedCubic | (1 / 2 : ℝ) < y.val 0} :=
        isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtypeVal)
      exact (continuousAt_const (y := posPole)).congr
        (Eventually.mono (hopen.mem_nhds hgt) fun y (hy : 1 / 2 < y.val 0) ↦
          (ite_eq_right (not_lt.mpr hy.le)).symm)

/-- Explicit underlying formula for `MvPolynomial.nodalIsolatedCubicIndicator`. -/
theorem nodalIsolatedCubicIndicator_def :
    ⇑nodalIsolatedCubicIndicator = fun x : nodalIsolatedCubic ↦ by
      classical
      exact if x.val 0 < 1 / 2 then
        (⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩ :
          TauCeti.unitSphereLocus 0)
      else
        ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ := by rfl

/-- Evaluation of `MvPolynomial.nodalIsolatedCubicIndicator` at `(0, 0)`. -/
@[simp, grind =]
theorem nodalIsolatedCubicIndicator_zero :
    nodalIsolatedCubicIndicator ⟨0, zero_mem_nodalIsolatedCubic⟩ =
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩ := by
  classical
  have h := congrFun nodalIsolatedCubicIndicator_def ⟨0, zero_mem_nodalIsolatedCubic⟩
  dsimp only at h
  rw [h, ite_eq_left (by norm_num : (0 : Fin 2 → ℝ) 0 < 1 / 2)]

/-- Evaluation of `MvPolynomial.nodalIsolatedCubicIndicator` on the branch `1 ≤ x 0`. -/
@[simp, grind =]
theorem nodalIsolatedCubicIndicator_of_one_le {x : nodalIsolatedCubic} (hx : 1 ≤ x.val 0) :
    nodalIsolatedCubicIndicator x =
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ := by
  classical
  have hnlt : ¬ x.val 0 < 1 / 2 := by linarith
  rw [congrFun nodalIsolatedCubicIndicator_def x, ite_eq_right hnlt]

private lemma mem_unitSphereLocus_zero_eq {z : Fin 1 → ℝ} (hz : z ∈ TauCeti.unitSphereLocus 0) :
    z 0 = 1 ∨ z 0 = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [TauCeti.mem_unitSphereLocus_iff] using hz)

private lemma isConstant_of_isRegularMap_to_unitSphereLocus_zero {σ : Type*} {X : Set (σ → ℝ)}
    (hX : IsZariskiIrreducible X) {g : X → TauCeti.unitSphereLocus 0} (hg : IsRegularMap g) :
    ∃ u : TauCeti.unitSphereLocus 0, ∀ x : X, g x = u := by
  let a : Fin 1 → ℝ := -TauCeti.northPoleVec 0
  let b : Fin 1 → ℝ := TauCeti.northPoleVec 0
  have hS0_cov : TauCeti.unitSphereLocus 0 ⊆ ({a} : Set (Fin 1 → ℝ)) ∪ {b} := fun z hz ↦ by
    rcases mem_unitSphereLocus_zero_eq hz with h1 | h1
    · exact Or.inr (mem_singleton_iff.mpr (funext fun i ↦ by rw [Fin.eq_zero i]; simp [b, h1]))
    · exact Or.inl (mem_singleton_iff.mpr (funext fun i ↦ by rw [Fin.eq_zero i]; simp [a, h1]))
  obtain ⟨A₁, hA₁, hZ₁_eq⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hg.preimage_isZariskiClosedIn
      (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨{a}, isAlgebraicSet_singleton a, rfl⟩))
  obtain ⟨A₂, hA₂, hZ₂_eq⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hg.preimage_isZariskiClosedIn
      (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨{b}, isAlgebraicSet_singleton b, rfl⟩))
  have hXcov : X ⊆ A₁ ∪ A₂ := fun x hx ↦ by
    rcases hS0_cov (g ⟨x, hx⟩).property with ha | hb
    · have hm : x ∈ Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' (TauCeti.unitSphereLocus 0 ∩ {a}))) :=
        ⟨⟨x, hx⟩, ⟨(g ⟨x, hx⟩).property, ha⟩, rfl⟩
      rw [hZ₁_eq] at hm; exact Or.inl hm.2
    · have hm : x ∈ Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' (TauCeti.unitSphereLocus 0 ∩ {b}))) :=
        ⟨⟨x, hx⟩, ⟨(g ⟨x, hx⟩).property, hb⟩, rfl⟩
      rw [hZ₂_eq] at hm; exact Or.inr hm.2
  rcases hX.2 A₁ A₂ hA₁ hA₂ hXcov with h1 | h2
  · refine ⟨⟨a, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩, fun x ↦ ?_⟩
    have hm : x.val ∈ Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹'
        (TauCeti.unitSphereLocus 0 ∩ {a}))) := by
      rw [hZ₁_eq]; exact ⟨x.property, h1 x.property⟩
    obtain ⟨x', hx', heq⟩ := hm
    exact Subtype.ext (mem_singleton_iff.mp (((Subtype.ext heq : x' = x) ▸ hx').2))
  · refine ⟨⟨b, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩, fun x ↦ ?_⟩
    have hm : x.val ∈ Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹'
        (TauCeti.unitSphereLocus 0 ∩ {b}))) := by
      rw [hZ₂_eq]; exact ⟨x.property, h2 x.property⟩
    obtain ⟨x', hx', heq⟩ := hm
    exact Subtype.ext (mem_singleton_iff.mp (((Subtype.ext heq : x' = x) ▸ hx').2))

/-- **Sharpness of the homotopy-to-regular hypothesis** for relative regular approximation into
uniformly retract rational varieties: `nodalIsolatedCubic` is an irreducible real affine variety,
`TauCeti.unitSphereLocus 0` is nonsingular and uniformly retract rational, `Z = ∅` is compact and
Zariski-closed with vacuous boundary regularity, yet `nodalIsolatedCubicIndicator` is neither
homotopic to any regular map nor in the compact-open closure of regular maps (in fact every regular
map has distance `≥ 2` on the two-point compact subset `{(0, 0), (1, 0)}`). -/
theorem not_mem_closure_regularMap_nodalIsolatedCubic :
    IsAlgebraicSet ℝ nodalIsolatedCubic ∧
    IsZariskiIrreducible nodalIsolatedCubic ∧
    IsUniformlyRetractRational (TauCeti.unitSphereLocus 0) ∧
    IsNonsingular ℝ (TauCeti.unitSphereLocus 0) ∧
    (∀ g : nodalIsolatedCubic → TauCeti.unitSphereLocus 0, IsRegularMap g →
      ∃ x ∈ ({⟨0, zero_mem_nodalIsolatedCubic⟩, ⟨![1, 0], one_zero_mem_nodalIsolatedCubic⟩} :
        Set nodalIsolatedCubic),
        1 ≤ dist (g x) (nodalIsolatedCubicIndicator x)) ∧
    nodalIsolatedCubicIndicator ∉
      closure {f' : C(nodalIsolatedCubic, TauCeti.unitSphereLocus 0) | IsRegularMap f'} := by
  have hsep : ∀ g : nodalIsolatedCubic → TauCeti.unitSphereLocus 0, IsRegularMap g →
      ∃ x ∈ ({⟨0, zero_mem_nodalIsolatedCubic⟩, ⟨![1, 0], one_zero_mem_nodalIsolatedCubic⟩} :
        Set nodalIsolatedCubic),
        1 ≤ dist (g x) (nodalIsolatedCubicIndicator x) := fun g hg ↦ by
    obtain ⟨u, hu⟩ :=
      isConstant_of_isRegularMap_to_unitSphereLocus_zero isZariskiIrreducible_nodalIsolatedCubic hg
    let p₀ : nodalIsolatedCubic := ⟨0, zero_mem_nodalIsolatedCubic⟩
    let p₁ : nodalIsolatedCubic := ⟨![1, 0], one_zero_mem_nodalIsolatedCubic⟩
    rcases mem_unitSphereLocus_zero_eq u.property with hu1 | hu_neg1
    · refine ⟨p₀, Or.inl rfl, ?_⟩
      have hd : dist (u.val 0) ((nodalIsolatedCubicIndicator p₀).val 0) ≤
          dist (g p₀) (nodalIsolatedCubicIndicator p₀) :=
        hu p₀ ▸ dist_le_pi_dist u.val (nodalIsolatedCubicIndicator p₀).val 0
      have hval : dist (u.val 0) ((nodalIsolatedCubicIndicator p₀).val 0) = 2 := by
        simp [p₀, hu1, Real.dist_eq]; norm_num
      linarith
    · refine ⟨p₁, Or.inr (mem_singleton p₁), ?_⟩
      have hd : dist (u.val 0) ((nodalIsolatedCubicIndicator p₁).val 0) ≤
          dist (g p₁) (nodalIsolatedCubicIndicator p₁) :=
        hu p₁ ▸ dist_le_pi_dist u.val (nodalIsolatedCubicIndicator p₁).val 0
      have hp₁ : nodalIsolatedCubicIndicator p₁ =
          ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ :=
        nodalIsolatedCubicIndicator_of_one_le (by simp [p₁])
      have hval : dist (u.val 0) ((nodalIsolatedCubicIndicator p₁).val 0) = 2 := by
        rw [hp₁]; simp [hu_neg1, Real.dist_eq]; norm_num
      linarith
  refine ⟨isAlgebraicSet_nodalIsolatedCubic, isZariskiIrreducible_nodalIsolatedCubic,
    isUniformlyRetractRational_unitSphereLocus_zero, isNonsingular_unitSphereLocus 0, hsep,
    fun hcl ↦ ?_⟩
  rw [mem_closure_regularMap_iff] at hcl
  obtain ⟨g, hg, hdist⟩ := hcl _ ((Set.finite_singleton _).insert _).isCompact 1 one_pos
  obtain ⟨x, hxK, hge⟩ := hsep g hg
  exact (hdist x hxK).not_ge hge

end NodalIsolatedCubic

/-! #### 4b. Sharpness of boundary regularity `IsRegularMap f|_Z`: `|u 0|` on `S¹` -/

section BoundaryRegularitySharpness

/-- **Sharpness of the boundary-regularity hypothesis** (`IsRegularMap f|_Z`) for relative regular
approximation: on `X = Z = TauCeti.unitSphereLocus 1` (`S¹`) into
`Y = (Set.univ : Set (Fin 1 → ℝ))` (`ℝ¹`), `Z` is compact and Zariski-closed in `X`, `Y` is
nonsingular and uniformly retract rational, and `f(u) = |u 0|` is continuous and homotopic to the
constant regular map `0`, yet no regular map agrees with `f` on `Z` and `f` does not belong to the
compact-open closure of regular maps matching `f` on `Z`. -/
theorem not_mem_closure_regularMap_eqOn_abs_unitSphereLocus_one :
    let X : Set (Fin 2 → ℝ) := TauCeti.unitSphereLocus 1
    let Y : Set (Fin 1 → ℝ) := Set.univ
    let f : C(X, Y) := ⟨fun u ↦ ⟨fun _ ↦ |u.val 0|, mem_univ _⟩,
      (continuous_pi fun _ ↦ continuous_abs_zero_unitSphereLocus_one).subtype_mk _⟩
    IsAlgebraicSet ℝ X ∧
    IsCompact X ∧
    IsZariskiClosedIn X X ∧
    IsUniformlyRetractRational Y ∧
    IsNonsingular ℝ Y ∧
    (∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩) ∧
    (¬ ∃ g : X → Y, IsRegularMap g ∧ ∀ z : X, g z = f z) ∧
    f ∉ closure {f' : C(X, Y) | IsRegularMap f' ∧
      ∀ z : X, f' (Set.inclusion Subset.rfl z) = f (Set.inclusion Subset.rfl z)} := by
  intro X Y f
  have hno_reg : ¬ ∃ g : X → Y, IsRegularMap g ∧ ∀ z : X, g z = f z := fun ⟨g, hg, hgf⟩ ↦
    not_isRegularFunction_abs_zero_unitSphereLocus_one
      ((hg 0).congr fun u ↦ congrFun (congrArg Subtype.val (hgf u)) 0)
  refine ⟨TauCeti.isAlgebraicSet_unitSphereLocus 1, TauCeti.isCompact_unitSphereLocus 1,
    isZariskiClosedIn_self X, isUniformlyRetractRational_univ, isNonsingular_univ,
    exists_isRegularMap_homotopic_univ f, hno_reg, fun hcl ↦ ?_⟩
  rw [mem_closure_regularMap_eqOn_iff] at hcl
  obtain ⟨g, hg, hgeq, _⟩ := hcl ∅ isCompact_empty 1 one_pos
  exact hno_reg ⟨g, hg, fun z ↦ hgeq z⟩

end BoundaryRegularitySharpness

/-! #### 4c. Sharpness of `IsCompact Ybar` in Hironaka resolution of rational maps -/

section HironakaCompactnessSharpness

/-- **Sharpness of target compactness** in Hironaka's resolution of indeterminacies of regular maps:
for the nonempty Zariski-open punctured line `V = {x : Fin 1 → ℝ | x 0 ≠ 0}` and the non-compact
nonsingular rational target `Ybar = (Set.univ : Set (Fin 1 → ℝ))`, the inversion map
`r(x) = (x 0)⁻¹` is regular on `V`, yet there do not exist any compact topological space `Z`,
continuous map `φ : V → Z`, and continuous map `R : Z → Ybar` satisfying `R ∘ φ = r`. -/
theorem not_exists_compact_extension_inv_punctured_line.{u} :
    let V : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ≠ 0}
    let Ybar : Set (Fin 1 → ℝ) := Set.univ
    let r : V → Ybar := fun x ↦ ⟨fun _ ↦ (x.val 0)⁻¹, mem_univ _⟩
    IsZariskiOpenIn V Set.univ ∧
    V.Nonempty ∧
    IsAlgebraicSet ℝ Ybar ∧
    IsNonsingular ℝ Ybar ∧
    IsRationalVariety Ybar ∧
    IsRegularMap r ∧
    ¬ ∃ (Z : Type u) (_ : TopologicalSpace Z), CompactSpace Z ∧
      ∃ (φ : V → Z) (R : Z → Ybar), Continuous φ ∧ Continuous R ∧ R ∘ φ = r := by
  intro V Ybar r
  have hV_open : IsZariskiOpenIn V Set.univ :=
    isZariskiOpenIn_iff_exists_eval_ne_zero.mpr ⟨X 0, by ext x; simp [V]⟩
  have hr_reg : IsRegularMap r := fun j ↦ by
    rw [Fin.eq_zero j]; exact ((IsRegularFunction.coord 0).inv fun x ↦ x.property).congr fun _ ↦ rfl
  refine ⟨hV_open, ⟨1, by simp [V]⟩, isAlgebraicSet_univ, isNonsingular_univ,
    isRationalVariety_univ, hr_reg, ?_⟩
  rintro ⟨Z, _, _, φ, R, _, hR_cont, hcomp⟩
  have hK : IsCompact ((fun y : Ybar ↦ y.val 0) '' Set.range R) :=
    (isCompact_range hR_cont).image ((continuous_apply 0).comp continuous_subtypeVal)
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  let v : V := ⟨fun _ ↦ (max M 0 + 1)⁻¹, inv_ne_zero (by positivity)⟩
  have hv_le : |(r v).val 0| ≤ M := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using
      hM ⟨r v, ⟨φ v, congrFun hcomp v⟩, rfl⟩
  have hv_val : (r v).val 0 = max M 0 + 1 := by simp [r, v]
  rw [hv_val, abs_of_pos (by positivity)] at hv_le
  linarith [le_max_left M 0]

end HironakaCompactnessSharpness

/-! #### 4d. Sharpness of retract rationality on curves: the two-oval quartic -/

section TwoOvalQuartic

/-- The compact nonsingular two-oval quartic curve
`{z : Fin 2 → ℝ | (z 0 ^ 2 - 2) ^ 2 + z 1 ^ 2 = 1}` in `ℝ²`. -/
@[expose] def twoOvalQuartic : Set (Fin 2 → ℝ) :=
  {z : Fin 2 → ℝ | (z 0 ^ 2 - 2) ^ 2 + z 1 ^ 2 = 1}

/-- Explicit set-builder formula for `MvPolynomial.twoOvalQuartic`. -/
theorem twoOvalQuartic_def :
    twoOvalQuartic = {z : Fin 2 → ℝ | (z 0 ^ 2 - 2) ^ 2 + z 1 ^ 2 = 1} := rfl

/-- Membership characterization for `MvPolynomial.twoOvalQuartic`. -/
@[simp, grind =]
theorem mem_twoOvalQuartic_iff {z : Fin 2 → ℝ} :
    z ∈ twoOvalQuartic ↔ (z 0 ^ 2 - 2) ^ 2 + z 1 ^ 2 = 1 := Iff.rfl

/-- Positive `[Nontrivial]` witness on the right oval: `(1, 0) ∈ twoOvalQuartic`. -/
theorem one_zero_mem_twoOvalQuartic : (![1, 0] : Fin 2 → ℝ) ∈ twoOvalQuartic := by
  rw [mem_twoOvalQuartic_iff]; norm_num

/-- Positive `[Nontrivial]` witness on the left oval: `(-1, 0) ∈ twoOvalQuartic`. -/
theorem neg_one_zero_mem_twoOvalQuartic : (![-1, 0] : Fin 2 → ℝ) ∈ twoOvalQuartic := by
  rw [mem_twoOvalQuartic_iff]; norm_num

/-- Negative `[Nontrivial]` witness: `(0, 0) ∉ twoOvalQuartic`. -/
theorem zero_notMem_twoOvalQuartic : (0 : Fin 2 → ℝ) ∉ twoOvalQuartic := by
  rw [mem_twoOvalQuartic_iff]; norm_num

/-- Coordinate bounds on `MvPolynomial.twoOvalQuartic`: every `z ∈ twoOvalQuartic` satisfies
`1 ≤ z 0 ^ 2`, `z 0 ^ 2 ≤ 3`, and `z 1 ^ 2 ≤ 1` (in particular `z 0 ≠ 0`). -/
theorem bounds_of_mem_twoOvalQuartic {z : Fin 2 → ℝ} (hz : z ∈ twoOvalQuartic) :
    1 ≤ z 0 ^ 2 ∧ z 0 ^ 2 ≤ 3 ∧ z 1 ^ 2 ≤ 1 := by
  rw [mem_twoOvalQuartic_iff] at hz
  have h1 : (z 0 ^ 2 - 2) ^ 2 ≤ 1 := by linarith [sq_nonneg (z 1)]
  have h2 : z 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (z 0 ^ 2 - 2)]
  have habs : |z 0 ^ 2 - 2| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hgt_sq : 1 < |z 0 ^ 2 - 2| ^ 2 := by nlinarith
    rw [sq_abs] at hgt_sq; linarith
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith, h2⟩

/-- `MvPolynomial.twoOvalQuartic` is a real algebraic set. -/
theorem isAlgebraicSet_twoOvalQuartic : IsAlgebraicSet ℝ twoOvalQuartic :=
  isAlgebraicSet_iff_exists_eval_eq_zero.mpr
    ⟨(X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1, by ext z; simp [sub_eq_zero]⟩

/-- `MvPolynomial.twoOvalQuartic` is compact in the Euclidean topology on `Fin 2 → ℝ`. -/
theorem isCompact_twoOvalQuartic : IsCompact twoOvalQuartic := by
  refine Metric.isCompact_of_isClosed_isBounded isAlgebraicSet_twoOvalQuartic.isClosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun z hz ↦ ?_⟩
  obtain ⟨_, hx2, hy2⟩ := bounds_of_mem_twoOvalQuartic hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun j ↦ ?_
  fin_cases j
  · change ‖z 0‖ ≤ 2; rw [Real.norm_eq_abs]
    by_contra hgt; push Not at hgt
    have hgt_sq : 4 < |z 0| ^ 2 := by nlinarith
    rw [sq_abs] at hgt_sq; linarith
  · change ‖z 1‖ ≤ 2; rw [Real.norm_eq_abs]
    by_contra hgt; push Not at hgt
    have hgt_sq : 4 < |z 1| ^ 2 := by nlinarith
    rw [sq_abs] at hgt_sq; linarith

private noncomputable def twoOvalQuarticPoly : MvPolynomial (Fin 2) ℝ :=
  X 1 ^ 2 - (1 - (X 0 ^ 2 - C 2) ^ 2)

private lemma eval_twoOvalQuarticPoly (z : Fin 2 → ℝ) :
    eval z twoOvalQuarticPoly = (z 0 ^ 2 - 2) ^ 2 + z 1 ^ 2 - 1 := by
  simp [twoOvalQuarticPoly]; ring

private lemma not_isSquare_one_sub_sq_sub_two :
    ¬ IsSquare (1 - (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 : Polynomial ℝ) := by
  rintro ⟨r, hr⟩
  let h : Polynomial ℝ := 1 - (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2
  have hexp : h = -(Polynomial.X ^ 4) + Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 3 := by
    dsimp [h]
    have h4 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) * 2 = Polynomial.C 4 := by
      rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    have h22 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) ^ 2 = Polynomial.C 4 := by
      rw [sq, ← map_mul]; norm_num
    have h14 : (1 : Polynomial ℝ) - Polynomial.C 4 = -Polynomial.C 3 := by
      rw [← Polynomial.C_1, ← Polynomial.C_sub, ← Polynomial.C_neg]; norm_num
    calc
      1 - (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2
        = -(Polynomial.X ^ 4) + (Polynomial.C (2 : ℝ) * 2) * Polynomial.X ^ 2 +
            (1 - Polynomial.C (2 : ℝ) ^ 2) := by ring
      _ = -(Polynomial.X ^ 4) + Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 3 := by
            rw [h4, h22, h14]; ring
  have hh_coeff4 : h.coeff 4 = -1 := by
    rw [hexp]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hh_deg : h.natDegree ≤ 4 := by rw [hexp]; compute_degree!
  have hh_deg_eq : h.natDegree = 4 :=
    le_antisymm hh_deg (Polynomial.le_natDegree_of_ne_zero (by rw [hh_coeff4]; norm_num))
  have hlead : h.leadingCoeff = r.leadingCoeff * r.leadingCoeff := by
    have h1 : h = r * r := hr; rw [h1, Polynomial.leadingCoeff_mul]
  have hh_lc : h.leadingCoeff = -1 := by rw [Polynomial.leadingCoeff, hh_deg_eq, hh_coeff4]
  linarith [mul_self_nonneg r.leadingCoeff]

/-- The vanishing ideal of `MvPolynomial.twoOvalQuartic` is generated by the single quartic
polynomial `(X 0 ^ 2 - 2) ^ 2 + X 1 ^ 2 - 1`. -/
theorem vanishingIdeal_twoOvalQuartic_eq_span :
    vanishingIdeal ℝ twoOvalQuartic =
      Ideal.span {(X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1} := by
  have hgen_eq : ((X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      twoOvalQuarticPoly := by dsimp [twoOvalQuarticPoly]; ring
  rw [hgen_eq]
  refine le_antisymm (fun P hP ↦ ?_) (Ideal.span_le.mpr fun p hp ↦ ?_)
  · let h_uni : Polynomial ℝ := 1 - (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2
    have haeval_h : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℝ) h_uni =
        1 - (X 0 ^ 2 - C 2) ^ 2 := by simp [h_uni]
    obtain ⟨Q, A, B, hP_eq⟩ := bivar_div_by_X1_sq_sub P h_uni
    rw [haeval_h] at hP_eq
    have hAB_eval : ∀ (a b : ℝ),
        eval ![a, b] (Q * twoOvalQuarticPoly +
          Polynomial.aeval (X 0) A + Polynomial.aeval (X 0) B * X 1) =
        eval ![a, b] Q * ((a ^ 2 - 2) ^ 2 + b ^ 2 - 1) +
          Polynomial.eval a A + Polynomial.eval a B * b := fun a b ↦ by
      simp [map_add, map_mul, eval_twoOvalQuarticPoly, eval_aeval_X_zero]
    have hpt_on : ∀ {a : ℝ}, a ∈ Set.Ioo (1 : ℝ) (Real.sqrt 3) →
        let b := Real.sqrt (1 - (a ^ 2 - 2) ^ 2)
        0 < b ∧ ![a, b] ∈ twoOvalQuartic ∧ ![a, -b] ∈ twoOvalQuartic := by
      intro a ha b
      have ha_pos : 0 < a := lt_trans zero_lt_one ha.1
      have ha2_gt1 : 1 < a ^ 2 := by nlinarith [ha.1]
      have ha2_lt3 : a ^ 2 < 3 := by
        have hlt_sq := mul_self_lt_mul_self ha_pos.le ha.2
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        linarith [show a ^ 2 = a * a by ring]
      have hsub_lt1 : (a ^ 2 - 2) ^ 2 < 1 := by nlinarith
      have hb_sq : b ^ 2 = 1 - (a ^ 2 - 2) ^ 2 := Real.sq_sqrt (by linarith)
      exact ⟨Real.sqrt_pos.mpr (by linarith),
        by rw [mem_twoOvalQuartic_iff]; simp [hb_sq],
        by rw [mem_twoOvalQuartic_iff]; simp [hb_sq]⟩
    have hIoo_inf : (Set.Ioo (1 : ℝ) (Real.sqrt 3)).Infinite :=
      Set.Ioo_infinite ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
    have hA_zero : A = 0 := Polynomial.eq_zero_of_infinite_isRoot A <|
      hIoo_inf.mono fun a ha ↦ by
        obtain ⟨_, hmem_pos, hmem_neg⟩ := hpt_on ha
        let b := Real.sqrt (1 - (a ^ 2 - 2) ^ 2)
        have h1 : eval ![a, b] P = 0 := by
          simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP ![a, b] hmem_pos
        have h2 : eval ![a, -b] P = 0 := by
          simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP ![a, -b] hmem_neg
        rw [hP_eq, show X 1 ^ 2 - (1 - (X 0 ^ 2 - C 2) ^ 2) = twoOvalQuarticPoly from rfl,
          hAB_eval] at h1 h2
        have hc1 : (a ^ 2 - 2) ^ 2 + b ^ 2 - 1 = 0 :=
          sub_eq_zero.mpr (mem_twoOvalQuartic_iff.mp hmem_pos)
        rw [hc1, mul_zero, zero_add] at h1
        rw [show (a ^ 2 - 2) ^ 2 + (-b) ^ 2 - 1 = 0 by simpa using hc1,
          mul_zero, zero_add, mul_neg] at h2
        change Polynomial.eval a A = 0; linarith
    have hB_zero : B = 0 := Polynomial.eq_zero_of_infinite_isRoot B <|
      hIoo_inf.mono fun a ha ↦ by
        obtain ⟨hb_pos, hmem_pos, _⟩ := hpt_on ha
        let b := Real.sqrt (1 - (a ^ 2 - 2) ^ 2)
        have h1 : eval ![a, b] P = 0 := by
          simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP ![a, b] hmem_pos
        have hc1 : (a ^ 2 - 2) ^ 2 + b ^ 2 - 1 = 0 :=
          sub_eq_zero.mpr (mem_twoOvalQuartic_iff.mp hmem_pos)
        rw [hP_eq, show X 1 ^ 2 - (1 - (X 0 ^ 2 - C 2) ^ 2) = twoOvalQuarticPoly from rfl,
          hAB_eval, hA_zero, Polynomial.eval_zero, add_zero, hc1, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_right hb_pos.ne'
    rw [hP_eq, hA_zero, hB_zero, map_zero, zero_mul, add_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨Q, mul_comm _ _⟩
  · change p ∈ vanishingIdeal ℝ twoOvalQuartic
    rw [Set.mem_singleton_iff.mp hp, mem_vanishingIdeal_iff]
    intro z hz; rw [aeval_eq_eval, eval_twoOvalQuarticPoly]; exact sub_eq_zero.mpr hz

private lemma isUnit_C_of_natDegree_eq_zero_of_mul_eq_one {p : Polynomial (Polynomial ℝ)}
    {q : Polynomial ℝ} (hp0 : p.natDegree = 0) (hlc : p.coeff 0 * q = 1) : IsUnit p := by
  have hu_c : IsUnit (p.coeff 0) := isUnit_iff_exists_inv.mpr ⟨q, hlc⟩
  have hdeg_c : (p.coeff 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_c
  have hc_ne : (p.coeff 0).coeff 0 ≠ 0 := fun h0 ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_c, h0, map_zero, zero_mul] at hlc
    exact zero_ne_one hlc
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.eq_C_of_natDegree_eq_zero hdeg_c]
  exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)⁻¹), by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, map_one]⟩

private lemma poly_eq_C_mul_X_add_C_of_natDegree_one {p : Polynomial (Polynomial ℝ)}
    (hp1 : p.natDegree = 1) :
    p = Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0) := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_; rcases n with _ | _ | n
  · simp
  · have hlc_eq : p.coeff 1 = p.leadingCoeff := by rw [← hp1, Polynomial.leadingCoeff]
    simp [hlc_eq]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]

/-- `MvPolynomial.twoOvalQuartic` is Zariski-irreducible over `ℝ`, even though it has two disjoint
Euclidean ovals. -/
theorem isZariskiIrreducible_twoOvalQuartic : IsZariskiIrreducible twoOvalQuartic := by
  rw [isZariskiIrreducible_iff_vanishingIdeal_isPrime, vanishingIdeal_twoOvalQuartic_eq_span]
  have hgen_eq : ((X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      twoOvalQuarticPoly := by dsimp [twoOvalQuarticPoly]; ring
  rw [hgen_eq, Ideal.span_singleton_prime (fun h0 ↦ by
    have hev := congrArg (eval 0) h0; rw [eval_twoOvalQuarticPoly] at hev; norm_num at hev)]
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
  let h_uni : Polynomial ℝ := 1 - (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2
  let d : Polynomial (Polynomial ℝ) := Polynomial.X ^ 2 - Polynomial.C h_uni
  have hd_eq : bivarToUnivarEquiv twoOvalQuarticPoly = d := by
    have haeval_h : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℝ) h_uni =
        1 - (X 0 ^ 2 - C 2) ^ 2 := by simp [h_uni]
    change bivarToUnivarEquiv (X 1 ^ 2 - (1 - (X 0 ^ 2 - C 2) ^ 2)) = d
    rw [← haeval_h, map_sub, map_pow, bivarToUnivarEquiv_X_one, bivarToUnivarEquiv_aeval_X_zero]
  suffices hd_irr : Irreducible d by
    rw [← hd_eq] at hd_irr
    exact (MulEquiv.irreducible_iff bivarToUnivarEquiv.toMulEquiv).mp hd_irr
  have hd_monic : d.Monic := Polynomial.monic_X_pow_sub_C h_uni two_ne_zero
  have hd_deg : d.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := h_uni)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ hd_monic.ne_zero (by rw [h0, zero_mul] at hab; exact hab)
  have hb_ne : b ≠ 0 := fun h0 ↦ hd_monic.ne_zero (by rw [h0, mul_zero] at hab; exact hab)
  have hdeg_sum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hd_deg]
  by_cases ha0 : a.natDegree = 0
  · left
    have h1 := congrArg Polynomial.leadingCoeff hab
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hd_monic.leadingCoeff,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
    exact isUnit_C_of_natDegree_eq_zero_of_mul_eq_one ha0 h1.symm
  · by_cases hb0 : b.natDegree = 0
    · right
      have h1 := congrArg Polynomial.leadingCoeff hab
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hd_monic.leadingCoeff,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_comm] at h1
      exact isUnit_C_of_natDegree_eq_zero_of_mul_eq_one hb0 h1.symm
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hb1 : b.natDegree = 1 := by omega
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hab
        rwa [hd_monic.leadingCoeff, Polynomial.leadingCoeff_mul, eq_comm] at h1
      have hdeg_alc : a.leadingCoeff.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩)
      let u : ℝ := a.leadingCoeff.coeff 0
      have ha_lc_eq : a.leadingCoeff = Polynomial.C u :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg_alc
      have hu_ne : u ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [ha_lc_eq, h0, map_zero, zero_mul] at hlc; exact hlc)
      have hb_lc_eq : b.leadingCoeff = Polynomial.C u⁻¹ := by
        apply mul_left_cancel₀ (show a.leadingCoeff ≠ 0 by rw [ha_lc_eq]; simpa using hu_ne)
        rw [hlc, ha_lc_eq, ← map_mul, mul_inv_cancel₀ hu_ne, map_one]
      have ha_form := ha_lc_eq ▸ poly_eq_C_mul_X_add_C_of_natDegree_one ha1
      have hb_form := hb_lc_eq ▸ poly_eq_C_mul_X_add_C_of_natDegree_one hb1
      have hc1 : Polynomial.C u * b.coeff 0 + Polynomial.C u⁻¹ * a.coeff 0 = 0 := by
        have hcoeff1 := congrArg (fun p : Polynomial (Polynomial ℝ) ↦ p.coeff 1) hab
        have hd1 : d.coeff 1 = 0 := by simp [d, Polynomial.coeff_X_pow]
        rw [hd1, ha_form, hb_form] at hcoeff1
        have hexp : (Polynomial.C (Polynomial.C u) * Polynomial.X + Polynomial.C (a.coeff 0)) *
            (Polynomial.C (Polynomial.C u⁻¹) * Polynomial.X + Polynomial.C (b.coeff 0)) =
            Polynomial.C (Polynomial.C u * Polynomial.C u⁻¹) * Polynomial.X ^ 2 +
            Polynomial.C (Polynomial.C u * b.coeff 0 + Polynomial.C u⁻¹ * a.coeff 0) *
              Polynomial.X + Polynomial.C (a.coeff 0 * b.coeff 0) := by
          simp only [Polynomial.C_add, Polynomial.C_mul]; ring
        have hsq1 : (Polynomial.C (Polynomial.C u * Polynomial.C u⁻¹) *
            Polynomial.X ^ 2).coeff 1 = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by decide), mul_zero]
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, hsq1, zero_add] at hcoeff1
        simpa using hcoeff1.symm
      have hc0 : a.coeff 0 * b.coeff 0 = -h_uni := by
        have hcoeff0 := congrArg (fun p : Polynomial (Polynomial ℝ) ↦ p.coeff 0) hab
        rw [show d.coeff 0 = -h_uni by simp [d], ha_form, hb_form] at hcoeff0
        simpa using hcoeff0.symm
      have hb0_eq : b.coeff 0 = -(Polynomial.C (u⁻¹ * u⁻¹) * a.coeff 0) := by
        have hmul := congrArg (Polynomial.C u⁻¹ * ·) hc1
        rw [mul_add, mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_ne, map_one,
          one_mul, ← mul_assoc, ← map_mul] at hmul
        exact eq_neg_of_add_eq_zero_left hmul
      refine not_isSquare_one_sub_sq_sub_two ⟨Polynomial.C u⁻¹ * a.coeff 0, neg_inj.mp ?_⟩
      rw [← hc0, hb0_eq]; simp only [map_mul]; ring

private lemma rank_jacobiMatrixAt_twoOvalQuartic_eq_one (x : twoOvalQuartic) :
    (TauCeti.jacobiMatrixAt
      (fun _ : Fin 1 ↦ ((X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ))
      x.val).rank = 1 := by
  let f : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ (X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1
  let J := TauCeti.jacobiMatrixAt f x.val
  have hle : J.rank ≤ 1 := (J.rank_le_height).trans (by simp)
  have hne_zero : J 0 0 ≠ 0 ∨ J 0 1 ≠ 0 := by
    have hJ0 : J 0 0 = 4 * x.val 0 * (x.val 0 ^ 2 - 2) := by
      simp [J, f, TauCeti.jacobiMatrixAt_apply, pderiv_X]; ring
    have hJ1 : J 0 1 = 2 * x.val 1 := by simp [J, f, TauCeti.jacobiMatrixAt_apply, pderiv_X]
    by_contra hall; push Not at hall
    rw [hJ0] at hall; rw [hJ1] at hall
    have hy0 : x.val 1 = 0 := by linarith [hall.2]
    obtain ⟨hx_ge1, _, _⟩ := bounds_of_mem_twoOvalQuartic x.property
    have hx_ne0 : x.val 0 ≠ 0 := fun h0 ↦ by rw [h0] at hx_ge1; norm_num at hx_ge1
    have hx2_eq2 : x.val 0 ^ 2 - 2 = 0 :=
      (mul_eq_zero.mp hall.1).resolve_left (mul_ne_zero four_ne_zero hx_ne0)
    have hmem := mem_twoOvalQuartic_iff.mp x.property
    rw [hx2_eq2, hy0] at hmem; norm_num at hmem
  have hpos : 1 ≤ J.rank := by
    have hspan_nt : Nontrivial (Submodule.span ℝ (Set.range J.col)) := by
      rcases hne_zero with h0 | h1
      · exact ⟨⟨0, ⟨J.col 0, Submodule.subset_span ⟨0, rfl⟩⟩,
          fun heq ↦ h0 (congrFun (congrArg Subtype.val heq.symm) 0)⟩⟩
      · exact ⟨⟨0, ⟨J.col 1, Submodule.subset_span ⟨1, rfl⟩⟩,
          fun heq ↦ h1 (congrFun (congrArg Subtype.val heq.symm) 0)⟩⟩
    rw [← Matrix.finrank_span_range_col]
    exact Module.finrank_pos
  exact le_antisymm hle hpos

/-- Every point of `MvPolynomial.twoOvalQuartic` has local Krull dimension `1`. -/
theorem localKrullDim_twoOvalQuartic_eq_one (x : twoOvalQuartic) :
    localKrullDim ℝ twoOvalQuartic x = 1 := by
  let f : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ (X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1
  have hspan : Ideal.span (Set.range f) = vanishingIdeal ℝ twoOvalQuartic := by
    rw [vanishingIdeal_twoOvalQuartic_eq_span]; congr 1; ext p; simp [f]
  have hle_sum := rank_jacobiMatrixAt_add_localKrullDim_le hspan x
  rw [rank_jacobiMatrixAt_twoOvalQuartic_eq_one x, Fintype.card_fin] at hle_sum
  have hle1 : localKrullDim ℝ twoOvalQuartic x ≤ 1 := by omega
  have hne0 : localKrullDim ℝ twoOvalQuartic x ≠ 0 := fun h0 ↦ by
    have hdim0 : ringKrullDim (coordStalk ℝ twoOvalQuartic x) = 0 := by
      rw [ringKrullDim_coordStalk_eq_localKrullDim, h0]; rfl
    have hle0 : Ring.KrullDimLE 0 (coordStalk ℝ twoOvalQuartic x) :=
      Ring.krullDimLE_iff.mpr (by rw [hdim0]; exact le_rfl)
    have hdom_R : IsDomain (CoordinateRing ℝ twoOvalQuartic) :=
      (Ideal.Quotient.isDomain_iff_prime _).mpr
        (isZariskiIrreducible_iff_vanishingIdeal_isPrime.mp isZariskiIrreducible_twoOvalQuartic)
    have hinj : Function.Injective
        (algebraMap (CoordinateRing ℝ twoOvalQuartic) (coordStalk ℝ twoOvalQuartic x)) :=
      IsLocalization.injective _
        (coordMaximalIdeal ℝ twoOvalQuartic x).primeCompl_le_nonZeroDivisors
    have hdom_S : IsDomain (coordStalk ℝ twoOvalQuartic x) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _
        (coordMaximalIdeal ℝ twoOvalQuartic x).primeCompl_le_nonZeroDivisors
    have hfield : IsField (coordStalk ℝ twoOvalQuartic x) := Ring.KrullDimLE.isField_of_isDomain
    have hbot : IsLocalRing.maximalIdeal (coordStalk ℝ twoOvalQuartic x) = ⊥ :=
      let _ : Field (coordStalk ℝ twoOvalQuartic x) := hfield.toField
      (IsLocalRing.eq_maximalIdeal Ideal.bot_isMaximal).symm
    let p_lin : MvPolynomial (Fin 2) ℝ := X 0 - C (x.val 0)
    let a : CoordinateRing ℝ twoOvalQuartic :=
      Ideal.Quotient.mk (vanishingIdeal ℝ twoOvalQuartic) p_lin
    have ha_mem : a ∈ coordMaximalIdeal ℝ twoOvalQuartic x := by
      rw [mk_mem_coordMaximalIdeal_iff]; simp [p_lin]
    have hmap_max : (coordMaximalIdeal ℝ twoOvalQuartic x).map
        (algebraMap (CoordinateRing ℝ twoOvalQuartic) (coordStalk ℝ twoOvalQuartic x)) =
          IsLocalRing.maximalIdeal (coordStalk ℝ twoOvalQuartic x) :=
      Localization.AtPrime.map_eq_maximalIdeal
    have ha_map_mem : algebraMap (CoordinateRing ℝ twoOvalQuartic) (coordStalk ℝ twoOvalQuartic x) a
        ∈ IsLocalRing.maximalIdeal (coordStalk ℝ twoOvalQuartic x) :=
      hmap_max ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [hbot, Ideal.mem_bot] at ha_map_mem
    have hp_van : p_lin ∈ vanishingIdeal ℝ twoOvalQuartic :=
      Ideal.Quotient.eq_zero_iff_mem.mp (hinj (ha_map_mem.trans (map_zero _).symm))
    have h1 := mem_vanishingIdeal_iff.mp hp_van ![1, 0] one_zero_mem_twoOvalQuartic
    have h2 := mem_vanishingIdeal_iff.mp hp_van ![-1, 0] neg_one_zero_mem_twoOvalQuartic
    simp [p_lin, aeval_eq_eval] at h1 h2; linarith
  omega

/-- Every point of `MvPolynomial.twoOvalQuartic` has local Krull dimension at most `1`. -/
theorem localKrullDim_twoOvalQuartic_le_one (x : twoOvalQuartic) :
    localKrullDim ℝ twoOvalQuartic x ≤ 1 :=
  (localKrullDim_twoOvalQuartic_eq_one x).le

/-- `MvPolynomial.twoOvalQuartic` is nonsingular over `ℝ`. -/
theorem isNonsingular_twoOvalQuartic : IsNonsingular ℝ twoOvalQuartic := fun x ↦ by
  let f : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ (X 0 ^ 2 - C 2) ^ 2 + X 1 ^ 2 - 1
  have hspan : Ideal.span (Set.range f) = vanishingIdeal ℝ twoOvalQuartic := by
    rw [vanishingIdeal_twoOvalQuartic_eq_span]; congr 1; ext p; simp [f]
  rw [isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq hspan x,
    rank_jacobiMatrixAt_twoOvalQuartic_eq_one x, localKrullDim_twoOvalQuartic_eq_one x,
    Fintype.card_fin]

/-- The continuous oval-sign map `C(twoOvalQuartic, TauCeti.unitSphereLocus 0)` sending the left
oval `{z 0 < 0}` to `-e₀` (`-1`) and the right oval `{z 0 > 0}` to `+e₀` (`+1`). -/
noncomputable def twoOvalQuarticSignMap : C(twoOvalQuartic, TauCeti.unitSphereLocus 0) where
  toFun z := by
    classical
    exact if z.val 0 < 0 then
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
    else
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩
  continuous_toFun := by
    classical
    rw [continuous_iff_continuousAt]; intro z
    let negPole : TauCeti.unitSphereLocus 0 :=
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
    let posPole : TauCeti.unitSphereLocus 0 :=
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩
    obtain ⟨hx_ge1, _, _⟩ := bounds_of_mem_twoOvalQuartic z.property
    have hx_ne0 : z.val 0 ≠ 0 := fun h0 ↦ by rw [h0] at hx_ge1; norm_num at hx_ge1
    rcases lt_or_gt_of_ne hx_ne0 with hneg | hpos
    · have hopen : IsOpen {w : twoOvalQuartic | w.val 0 < 0} :=
        isOpen_lt ((continuous_apply 0).comp continuous_subtypeVal) continuous_const
      exact (continuousAt_const (y := negPole)).congr
        (Eventually.mono (hopen.mem_nhds hneg) fun w (hw : w.val 0 < 0) ↦ (ite_eq_left hw).symm)
    · have hopen : IsOpen {w : twoOvalQuartic | 0 < w.val 0} :=
        isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtypeVal)
      exact (continuousAt_const (y := posPole)).congr
        (Eventually.mono (hopen.mem_nhds hpos) fun w (hw : 0 < w.val 0) ↦
          (ite_eq_right (not_lt.mpr hw.le)).symm)

/-- Explicit underlying formula for `MvPolynomial.twoOvalQuarticSignMap`. -/
theorem twoOvalQuarticSignMap_def :
    ⇑twoOvalQuarticSignMap = fun z : twoOvalQuartic ↦ by
      classical
      exact if z.val 0 < 0 then
        (⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩ :
          TauCeti.unitSphereLocus 0)
      else
        ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ := by rfl

/-- Evaluation of `MvPolynomial.twoOvalQuarticSignMap` on the left oval (`z 0 < 0`). -/
@[simp, grind =]
theorem twoOvalQuarticSignMap_of_neg {z : twoOvalQuartic} (hz : z.val 0 < 0) :
    twoOvalQuarticSignMap z =
      ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩ := by
  classical
  rw [congrFun twoOvalQuarticSignMap_def z, ite_eq_left hz]

/-- Evaluation of `MvPolynomial.twoOvalQuarticSignMap` on the right oval (`0 ≤ z 0`). -/
@[simp, grind =]
theorem twoOvalQuarticSignMap_of_nonneg {z : twoOvalQuartic} (hz : 0 ≤ z.val 0) :
    twoOvalQuarticSignMap z =
      ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ := by
  classical
  rw [congrFun twoOvalQuarticSignMap_def z, ite_eq_right (not_lt.mpr hz)]

/-- **Sharpness of retract rationality on curves**: `twoOvalQuartic` is a compact nonsingular
Zariski-irreducible real affine curve (`localKrullDim ≤ 1`) and `TauCeti.unitSphereLocus 0` is
compact, nonsingular, and uniformly retract rational (yet not retract rational), and there exists no
regular map `g : twoOvalQuartic → TauCeti.unitSphereLocus 0` satisfying
`∀ x, dist (g x) (twoOvalQuarticSignMap x) < 1`. -/
theorem not_exists_isRegularMap_dist_lt_twoOvalQuartic :
    ¬ ∃ g : twoOvalQuartic → TauCeti.unitSphereLocus 0,
      IsRegularMap g ∧ ∀ x : twoOvalQuartic, dist (g x) (twoOvalQuarticSignMap x) < 1 := by
  rintro ⟨g, hg, hdist⟩
  obtain ⟨u, hu⟩ :=
    isConstant_of_isRegularMap_to_unitSphereLocus_zero isZariskiIrreducible_twoOvalQuartic hg
  let q_neg : twoOvalQuartic := ⟨![-1, 0], neg_one_zero_mem_twoOvalQuartic⟩
  let q_pos : twoOvalQuartic := ⟨![1, 0], one_zero_mem_twoOvalQuartic⟩
  rcases mem_unitSphereLocus_zero_eq u.property with hu1 | hu_neg1
  · have hd : dist (u.val 0) ((twoOvalQuarticSignMap q_neg).val 0) ≤
        dist (g q_neg) (twoOvalQuarticSignMap q_neg) :=
      hu q_neg ▸ dist_le_pi_dist u.val (twoOvalQuarticSignMap q_neg).val 0
    have hsign : twoOvalQuarticSignMap q_neg =
        ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩ :=
      twoOvalQuarticSignMap_of_neg (by simp [q_neg])
    have hval : dist (u.val 0) ((twoOvalQuarticSignMap q_neg).val 0) = 2 := by
      rw [hsign]; simp [hu1, Real.dist_eq]; norm_num
    linarith [hdist q_neg]
  · have hd : dist (u.val 0) ((twoOvalQuarticSignMap q_pos).val 0) ≤
        dist (g q_pos) (twoOvalQuarticSignMap q_pos) :=
      hu q_pos ▸ dist_le_pi_dist u.val (twoOvalQuarticSignMap q_pos).val 0
    have hsign : twoOvalQuarticSignMap q_pos =
        ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩ :=
      twoOvalQuarticSignMap_of_nonneg (by simp [q_pos])
    have hval : dist (u.val 0) ((twoOvalQuarticSignMap q_pos).val 0) = 2 := by
      rw [hsign]; simp [hu_neg1, Real.dist_eq]; norm_num
    linarith [hdist q_pos]

/-- Compact-open formulation of `not_exists_isRegularMap_dist_lt_twoOvalQuartic`:
`twoOvalQuarticSignMap` does not belong to the closure of regular maps in
`C(twoOvalQuartic, TauCeti.unitSphereLocus 0)`. -/
theorem not_mem_closure_regularMap_twoOvalQuartic :
    twoOvalQuarticSignMap ∉
      closure {f' : C(twoOvalQuartic, TauCeti.unitSphereLocus 0) | IsRegularMap f'} := by
  rw [mem_closure_regularMap_iff_of_isCompact isCompact_twoOvalQuartic]
  exact fun h ↦ not_exists_isRegularMap_dist_lt_twoOvalQuartic (h 1 one_pos)

end TwoOvalQuartic

end MvPolynomial

end

namespace PaperLib.Geometry.RetractRational

open _root_.MvPolynomial

/-- **Sharpness of nonsingularity**: the plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}`
is retract rational, singular, and not uniformly retract rational. -/
public theorem exists_isRetractRational_not_isNonsingular_not_isUniformlyRetractRational :
    ∃ Y : Set (Fin 2 → ℝ),
      IsRetractRational Y ∧ ¬ IsNonsingular ℝ Y ∧ ¬ IsUniformlyRetractRational Y :=
  ⟨{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}, isRetractRational_cusp,
    not_isNonsingular_cusp, not_isUniformlyRetractRational_cusp⟩

/-- **Sharpness of Zariski irreducibility** in curve approximation: the compact nonsingular
two-oval quartic curve `MvPolynomial.twoOvalQuartic` (`localKrullDim ≤ 1`) and the target
`TauCeti.unitSphereLocus 0` satisfy compactness, nonsingularity, and pointwise (hence generic)
rational connectedness of `Y`, yet dropping `IsZariskiIrreducible Y` makes uniform regular
approximation fail at radius `ε = 1`. -/
public theorem exists_isRationallyConnected_not_isZariskiIrreducible_not_curveApprox :
    ∃ (X : Set (Fin 2 → ℝ)) (Y : Set (Fin 1 → ℝ)) (f : C(X, Y)),
      IsAlgebraicSet ℝ X ∧ IsCompact X ∧ IsNonsingular ℝ X ∧
      (∀ x : X, localKrullDim ℝ X x ≤ 1) ∧
      IsPointwiseRationallyConnected Y ∧ IsRationallyConnected Y ∧ IsNonsingular ℝ Y ∧
      ¬ IsZariskiIrreducible Y ∧
      ¬ ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < 1 :=
  ⟨twoOvalQuartic, TauCeti.unitSphereLocus 0, twoOvalQuarticSignMap,
    isAlgebraicSet_twoOvalQuartic, isCompact_twoOvalQuartic, isNonsingular_twoOvalQuartic,
    localKrullDim_twoOvalQuartic_le_one, isPointwiseRationallyConnected_unitSphereLocus 0,
    isRationallyConnected_unitSphereLocus_zero, isNonsingular_unitSphereLocus 0,
    not_isZariskiIrreducible_unitSphereLocus_zero,
    not_exists_isRegularMap_dist_lt_twoOvalQuartic⟩

end PaperLib.Geometry.RetractRational
