module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import PaperLib.LinearAlgebra.Projectivization.FlagKneser
public import PaperLib.LinearAlgebra.Projectivization.Frame

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Hyperplane Duality Counting, Equivalence Transport, and Quotient Arc Projections

This module develops general projective-geometry infrastructure for `(n, r)`-arcs in `ℙ F V`:

1. **Hyperplane duality counting**:
   via `Projectivization.Subspace.dualAnnihilator`, the hyperplanes of `ℙ F V` containing a
   projective subspace `S : Projectivization.Subspace F V` biject onto
   `ℙ F S.dualAnnihilator.submodule`, yielding `ncard_hyperplanes_le`, `ncard_hyperplanes`,
   `ncard_hyperplanes_through`, and `ncard_hyperplanes_through_pair`.
2. **Linear-equivalence transport**:
   pushforward along `Projectivization.mapEquiv e` for `e : V ≃ₗ[F] W` preserves hyperplanes,
   secants, tangents, externals, `(n, r)`-arcs, completeness, and maximal-arc status.
3. **Codimension-2 pencil bijection and general quotient-arc projection**:
   `hyperplaneThroughCodim2Equiv` identifies hyperplanes containing a codimension-`2` subspace `W`
   with `ℙ F (V ⧸ W)`, and projecting an `(n, r)`-arc `K ⊆ ℙ F V` from a `d`-dimensional subspace
   `W` meeting `K` in `d` points (such that every `(d + 1)`-subspace `x.submodule ⊔ W` for
   `x ∈ K \ W` meets `K` in at most `d + 1` points and some secant hyperplane contains `W`) maps
   `K \ W` injectively onto an `(n - d, r - d)`-arc in `ℙ F (V ⧸ W)`.

## Main definitions

* `PaperLib.Projectivization.hyperplaneThroughCodim2Equiv`: canonical bijection between hyperplanes
  containing a codimension-`2` subspace `W` and points of `ℙ F (V ⧸ W)`.

## Main results

* `PaperLib.Projectivization.ncard_hyperplanes_le`, `PaperLib.Projectivization.ncard_hyperplanes`,
  `PaperLib.Projectivization.ncard_hyperplanes_through`,
  `PaperLib.Projectivization.ncard_hyperplanes_through_pair`:
  exact hyperplane counts through subspaces, points, and pairs of distinct points.
* `PaperLib.Projectivization.isProjectiveHyperplane_map_iff`,
  `PaperLib.Projectivization.isSecantHyperplane_map_iff`,
  `PaperLib.Projectivization.isTangentHyperplane_map_iff`,
  `PaperLib.Projectivization.isExternalHyperplane_map_iff`,
  `PaperLib.Projectivization.isProjectiveArc_image_map_iff`,
  `PaperLib.Projectivization.isCompleteProjectiveArc_image_map_iff`,
  `PaperLib.Projectivization.isMaximalProjectiveArc_image_map_iff`:
  transport of projective arcs and hyperplane classes along `Projectivization.mapEquiv`.
* `PaperLib.Projectivization.hyperplaneThroughCodim2Equiv_eval`,
  `PaperLib.Projectivization.nonempty_quotient_projectivization`,
  `PaperLib.Projectivization.injOn_linearProjection_sdiff`,
  `PaperLib.Projectivization.ncard_inter_hyperplane_linearProjection_sdiff`,
  `PaperLib.Projectivization.isProjectiveArc_linearProjection_sdiff`:
  codimension-`2` pencil evaluation and general geometric quotient-arc projection.

## References

* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* J. W. P. Hirschfeld and L. Storme, *The packing problem in statistics, coding theory and
  finite projective spaces*, J. Statist. Plann. Inference **72** (1998), 355–380,
  `doi:10.1016/s0378-3758(98)00043-3`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
* J. A. Thas, *Construction of maximal arcs and partial geometries*, Geom. Dedicata **3** (1974),
  61–64, `doi:10.1007/bf00181361`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

section HyperplaneCounting

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private noncomputable def hyperplaneGeEquivDualSet (S : Projectivization.Subspace F V) :
    {H : Projectivization.Subspace F V | IsProjectiveHyperplane H ∧ S ≤ H} ≃
      {q : ℙ F (Module.Dual F V) | q ∈ S.dualAnnihilator} where
  toFun H :=
    have hdim : Module.finrank F H.val.dualAnnihilator.submodule = 1 := by
      have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator H.val
      have hH := H.property.1.finrank_submodule
      omega
    let q := mk'' H.val.dualAnnihilator.submodule hdim
    ⟨q, by
      change q ∈ S.dualAnnihilator
      rw [Subspace.mem_dualAnnihilator_iff]
      intro φ hφ v hv
      have hφ' : φ ∈ H.val.dualAnnihilator.submodule := by
        rwa [← submodule_mk'' H.val.dualAnnihilator.submodule hdim]
      have hle : H.val.dualAnnihilator ≤ S.dualAnnihilator :=
        Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr H.property.2
      have hφS : φ ∈ S.dualAnnihilator.submodule := Subspace.submodule.monotone hle hφ'
      rw [Subspace.submodule_dualAnnihilator, Submodule.mem_dualAnnihilator] at hφS
      exact hφS v hv⟩
  invFun q :=
    let H := (Subspace.span {q.val}).dualCoannihilator
    have hH_dual : H.dualAnnihilator = Subspace.span {q.val} :=
      Subspace.dualAnnihilator_dualCoannihilator _
    have hH_hyp : IsProjectiveHyperplane H := by
      rw [isProjectiveHyperplane_iff]
      have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator H
      rw [hH_dual, Subspace.submodule_span_singleton, finrank_submodule] at hsum
      omega
    have hSH : S ≤ H := by
      rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff, hH_dual,
        Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
      exact q.property
    ⟨H, hH_hyp, hSH⟩
  left_inv H := by
    apply Subtype.ext
    dsimp only
    have hspan : Subspace.span
        {mk'' H.val.dualAnnihilator.submodule (by
          have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator H.val
          have hH := H.property.1.finrank_submodule
          omega)} = H.val.dualAnnihilator := by
      apply Subspace.submodule.injective
      rw [Subspace.submodule_span_singleton, submodule_mk'']
    change (Subspace.span _).dualCoannihilator = H.val
    rw [hspan, Subspace.dualCoannihilator_dualAnnihilator]
  right_inv q := by
    apply Subtype.ext
    dsimp only
    have hdual :
        (Subspace.span {q.val}).dualCoannihilator.dualAnnihilator.submodule = q.val.submodule := by
      rw [Subspace.dualAnnihilator_dualCoannihilator, Subspace.submodule_span_singleton]
    apply submodule_injective
    rw [submodule_mk'', hdual]

/-- **General hyperplane count**: for a finite field `F` and a projective subspace `S` of
`ℙ F (Fin k → F)`, the set of hyperplanes containing `S` has cardinality
`∑ i ∈ Finset.range (k - Module.finrank F S.submodule), Nat.card F ^ i`. -/
theorem ncard_hyperplanes_le [Finite F] {k : ℕ} (S : Projectivization.Subspace F (Fin k → F)) :
    {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H ∧ S ≤ H}.ncard =
      ∑ i ∈ Finset.range (k - Module.finrank F S.submodule), Nat.card F ^ i := by
  let U : Projectivization.Subspace F (Module.Dual F (Fin k → F)) := S.dualAnnihilator
  let f : ℙ F U.submodule → ℙ F (Module.Dual F (Fin k → F)) :=
    Projectivization.map (K := F) (V := U.submodule) (L := F) (W := Module.Dual F (Fin k → F))
      (U.submodule.subtype : U.submodule →ₗ[F] Module.Dual F (Fin k → F))
      U.submodule.subtype_injective
  have hf_inj : Function.Injective f :=
    Projectivization.map_injective (K := F) (V := U.submodule) (L := F)
      (W := Module.Dual F (Fin k → F))
      (U.submodule.subtype : U.submodule →ₗ[F] Module.Dual F (Fin k → F))
      U.submodule.subtype_injective
  have hf_range : Set.range f = (U : Set (ℙ F (Module.Dual F (Fin k → F)))) := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Projectivization.ind with | h w hw =>
      dsimp only [f]
      rw [SetLike.mem_coe, Projectivization.map_mk, ← Subspace.mem_submodule_iff]
      exact w.property
    · intro hq
      induction q using Projectivization.ind with | h w hw =>
      have hwU : w ∈ U.submodule := (Subspace.mem_submodule_iff U hw).mpr hq
      have hw0 : (⟨w, hwU⟩ : U.submodule) ≠ 0 := fun h0 ↦ hw (congrArg Subtype.val h0)
      exact ⟨mk F ⟨w, hwU⟩ hw0, Projectivization.map_mk _ _ _ _⟩
  have heq_set :
      ({H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H ∧ S ≤ H}).ncard =
        (U : Set (ℙ F (Module.Dual F (Fin k → F)))).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (hyperplaneGeEquivDualSet S)
  have hdim : Module.finrank F U.submodule = k - Module.finrank F S.submodule := by
    have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator S
    rw [Module.finrank_fin_fun] at hsum
    change Module.finrank F S.submodule + Module.finrank F U.submodule = k at hsum
    omega
  rw [heq_set, ← hf_range, Set.ncard_range_of_injective hf_inj,
    Projectivization.card_of_finrank F U.submodule hdim]

/-- Total number of hyperplanes in `ℙ F (Fin k → F)` over a finite field `F` is
`∑ i ∈ Finset.range k, Nat.card F ^ i`. -/
theorem ncard_hyperplanes [Finite F] (k : ℕ) :
    {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H}.ncard =
      ∑ i ∈ Finset.range k, Nat.card F ^ i := by
  have hset : {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H} =
      {H : Projectivization.Subspace F (Fin k → F) |
        IsProjectiveHyperplane H ∧ (⊥ : Projectivization.Subspace F (Fin k → F)) ≤ H} := by
    ext H; simp
  rw [hset, ncard_hyperplanes_le (⊥ : Projectivization.Subspace F (Fin k → F)),
    Subspace.submodule.map_bot, finrank_bot, Nat.sub_zero]

/-- Number of hyperplanes in `ℙ F (Fin k → F)` containing a point `P` is
`∑ i ∈ Finset.range (k - 1), Nat.card F ^ i`. -/
theorem ncard_hyperplanes_through [Finite F] {k : ℕ} (P : ℙ F (Fin k → F)) :
    {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H ∧ P ∈ H}.ncard =
      ∑ i ∈ Finset.range (k - 1), Nat.card F ^ i := by
  have hset : {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H ∧ P ∈ H} =
      {H : Projectivization.Subspace F (Fin k →
        F) | IsProjectiveHyperplane H ∧ Subspace.span {P} ≤ H} := by
    ext H
    simp [Subspace.span_le_subspace_iff]
  rw [hset, ncard_hyperplanes_le (Subspace.span {P}), Subspace.submodule_span_singleton,
    P.finrank_submodule]

/-- Number of hyperplanes in `ℙ F (Fin k → F)` containing two distinct points `P ≠ Q` is
`∑ i ∈ Finset.range (k - 2), Nat.card F ^ i`. -/
theorem ncard_hyperplanes_through_pair [Finite F] {k : ℕ} {P Q : ℙ F (Fin k → F)}
    (hPQ : P ≠ Q) :
    {H : Projectivization.Subspace F (Fin k → F) | IsProjectiveHyperplane H ∧ P ∈ H ∧ Q ∈ H}.ncard =
      ∑ i ∈ Finset.range (k - 2), Nat.card F ^ i := by
  have hset : {H : Projectivization.Subspace F (Fin k →
    F) | IsProjectiveHyperplane H ∧ P ∈ H ∧ Q ∈ H} =
      {H : Projectivization.Subspace F (Fin k →
        F) | IsProjectiveHyperplane H ∧ joinLine P Q ≤ H} := by
    ext H
    simp [joinLine_le_iff]
  rw [hset, ncard_hyperplanes_le (joinLine P Q), finrank_submodule_joinLine_eq_two_iff.mpr hPQ]

end HyperplaneCounting

section LinearEquivTransport

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Pushing forward a hyperplane along a linear equivalence preserves `IsProjectiveHyperplane`. -/
theorem isProjectiveHyperplane_map_iff (e : V ≃ₗ[F] W) (H : Projectivization.Subspace F V) :
    IsProjectiveHyperplane (Subspace.map e.toLinearMap e.injective H) ↔
      IsProjectiveHyperplane H := by
  rw [isProjectiveHyperplane_iff, isProjectiveHyperplane_iff, Subspace.submodule_map,
    (Submodule.equivMapOfInjective e.toLinearMap e.injective H.submodule).finrank_eq.symm,
    e.finrank_eq]

private lemma mem_subspaceMap_iff_of_equiv (e : V ≃ₗ[F] W) (H : Projectivization.Subspace F V)
    (x : ℙ F V) :
    mapEquiv e x ∈ Subspace.map e.toLinearMap e.injective H ↔ x ∈ H := by
  rw [mapEquiv_apply, Subspace.mem_map_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (mapEquiv e).injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma ncard_image_inter_subspaceMap (e : V ≃ₗ[F] W) (K : Set (ℙ F V))
    (H : Projectivization.Subspace F V) :
    (mapEquiv e '' K ∩ (Subspace.map e.toLinearMap e.injective H : Set (ℙ F W))).ncard =
      (K ∩ H).ncard := by
  have heq : (mapEquiv e '' K ∩ (Subspace.map e.toLinearMap e.injective H : Set (ℙ F W))) =
      mapEquiv e '' (K ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyH⟩
      exact ⟨x, ⟨hx, (mem_subspaceMap_iff_of_equiv e H x).mp hyH⟩, rfl⟩
    · rintro ⟨x, ⟨hxK, hxH⟩, rfl⟩
      exact ⟨⟨x, hxK, rfl⟩, (mem_subspaceMap_iff_of_equiv e H x).mpr hxH⟩
  rw [heq, Set.ncard_image_of_injective _ (mapEquiv e).injective]

/-- Pushing forward along a linear equivalence preserves `IsSecantHyperplane`. -/
theorem isSecantHyperplane_map_iff (e : V ≃ₗ[F] W) (K : Set (ℙ F V)) (r : ℕ)
    (H : Projectivization.Subspace F V) :
    IsSecantHyperplane (mapEquiv e '' K) r (Subspace.map e.toLinearMap e.injective H) ↔
      IsSecantHyperplane K r H := by
  rw [isSecantHyperplane_iff, isSecantHyperplane_iff, isProjectiveHyperplane_map_iff,
    ncard_image_inter_subspaceMap]

/-- Pushing forward along a linear equivalence preserves `IsTangentHyperplane`. -/
theorem isTangentHyperplane_map_iff (e : V ≃ₗ[F] W) (K : Set (ℙ F V)) (r : ℕ)
    (H : Projectivization.Subspace F V) :
    IsTangentHyperplane (mapEquiv e '' K) r (Subspace.map e.toLinearMap e.injective H) ↔
      IsTangentHyperplane K r H := by
  rw [isTangentHyperplane_iff, isTangentHyperplane_iff, isProjectiveHyperplane_map_iff,
    ncard_image_inter_subspaceMap]

/-- Pushing forward along a linear equivalence preserves `IsExternalHyperplane`. -/
theorem isExternalHyperplane_map_iff (e : V ≃ₗ[F] W) (K : Set (ℙ F V))
    (H : Projectivization.Subspace F V) :
    IsExternalHyperplane (mapEquiv e '' K) (Subspace.map e.toLinearMap e.injective H) ↔
      IsExternalHyperplane K H := by
  rw [isExternalHyperplane_iff, isExternalHyperplane_iff, isProjectiveHyperplane_map_iff,
    ncard_image_inter_subspaceMap]

/-- Transporting a point set `K : Set (ℙ F V)` along a linear equivalence `e : V ≃ₗ[F] W`
preserves `(n, r)`-arc status. -/
theorem isProjectiveArc_image_map_iff (e : V ≃ₗ[F] W) (K : Set (ℙ F V)) (n r : ℕ) :
    IsProjectiveArc (mapEquiv e '' K) n r ↔ IsProjectiveArc K n r := by
  rw [isProjectiveArc_iff, isProjectiveArc_iff, e.finrank_eq,
    Set.ncard_image_of_injective K (mapEquiv e).injective]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcov : ∀ H' : Projectivization.Subspace F W, ∃ H : Projectivization.Subspace F V,
      H' = Subspace.map e.toLinearMap e.injective H := fun H' ↦
    ⟨Subspace.comap e.toLinearMap e.injective H', by
      apply Subspace.submodule.injective
      rw [Subspace.submodule_map, Subspace.submodule_comap, Submodule.map_comap_eq,
        LinearMap.range_eq_top.mpr e.surjective, top_inf_eq]⟩
  constructor
  · rintro ⟨hle, ⟨H', hH', hH'r⟩⟩
    obtain ⟨H, rfl⟩ := hcov H'
    refine ⟨fun H0 hH0 ↦ ?_, H, (isProjectiveHyperplane_map_iff e H).mp hH', ?_⟩
    · have := hle _ ((isProjectiveHyperplane_map_iff e H0).mpr hH0)
      rwa [ncard_image_inter_subspaceMap] at this
    · rwa [ncard_image_inter_subspaceMap] at hH'r
  · rintro ⟨hle, ⟨H, hH, hHr⟩⟩
    refine ⟨fun H' hH' ↦ ?_, Subspace.map e.toLinearMap e.injective H,
      (isProjectiveHyperplane_map_iff e H).mpr hH, ?_⟩
    · obtain ⟨H0, rfl⟩ := hcov H'
      rw [ncard_image_inter_subspaceMap]
      exact hle H0 ((isProjectiveHyperplane_map_iff e H0).mp hH')
    · rwa [ncard_image_inter_subspaceMap]

/-- Transporting a point set `K : Set (ℙ F V)` along a linear equivalence `e : V ≃ₗ[F] W`
preserves completeness. -/
theorem isCompleteProjectiveArc_image_map_iff (e : V ≃ₗ[F] W) (K : Set (ℙ F V)) (r : ℕ) :
    IsCompleteProjectiveArc (mapEquiv e '' K) r ↔ IsCompleteProjectiveArc K r := by
  rw [isCompleteProjectiveArc_iff, isCompleteProjectiveArc_iff,
    Set.ncard_image_of_injective K (mapEquiv e).injective]
  constructor
  · intro h P hPK hins
    apply h (mapEquiv e P) (fun ⟨Q, hQK, hQP⟩ ↦ hPK ((mapEquiv e).injective hQP ▸ hQK))
    rw [← Set.image_insert_eq]
    exact (isProjectiveArc_image_map_iff e (insert P K) (K.ncard + 1) r).mpr hins
  · intro h Q hQK hins
    let P := (mapEquiv e).symm Q
    have hPK : P ∉ K := fun hP ↦ hQK ⟨P, hP, (mapEquiv e).apply_symm_apply Q⟩
    apply h P hPK
    refine (isProjectiveArc_image_map_iff e (insert P K) (K.ncard + 1) r).mp ?_
    rwa [Set.image_insert_eq, (mapEquiv e).apply_symm_apply]

/-- Transporting a point set `K : Set (ℙ F V)` along a linear equivalence `e : V ≃ₗ[F] (Fin k → F)`
preserves `IsMaximalProjectiveArc`. -/
theorem isMaximalProjectiveArc_image_map_iff {k : ℕ} (e : V ≃ₗ[F] (Fin k → F))
    (K : Set (ℙ F V)) (s : ℕ) :
    IsMaximalProjectiveArc F (mapEquiv e '' K) s ↔
      IsProjectiveArc K ((s + 1) * (Nat.card F + 1) + k - 2) (k + s - 1) := by
  rw [isMaximalProjectiveArc_iff, isProjectiveArc_image_map_iff]

end LinearEquivTransport

section QuotientProjection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Canonical bijection between hyperplanes of `ℙ F V` containing a codimension-`2` subspace `W`
and points of the quotient projective line `ℙ F (V ⧸ W)`. -/
noncomputable def hyperplaneThroughCodim2Equiv
    {W : Submodule F V} (hW : Module.finrank F W + 2 = Module.finrank F V) :
    {H : Projectivization.Subspace F V | IsProjectiveHyperplane H ∧
      W.projectivization ≤ H} ≃ ℙ F (V ⧸ W) where
  toFun H :=
    have hWH : W ≤ H.val.submodule := by
      have := Subspace.submodule.monotone H.property.2
      rwa [Subspace.submodule.apply_symm_apply] at this
    have hdim : Module.finrank F (H.val.submodule.map W.mkQ) = 1 := by
      have hfm := Submodule.finrank_map_mkQ_eq hWH
      have hH := H.property.1.finrank_submodule
      omega
    mk'' (H.val.submodule.map W.mkQ) hdim
  invFun Q :=
    let Hsub := (Submodule.quotPointEquiv W).symm Q.submodule
    have hWH : W ≤ Hsub := Hsub.property
    have hmap : Hsub.val.map W.mkQ = Q.submodule :=
      (Submodule.quotPointEquiv W).apply_symm_apply Q.submodule
    have hdim : Module.finrank F Hsub.val + 1 = Module.finrank F V := by
      have hfm := Submodule.finrank_map_mkQ_eq hWH
      rw [hmap, Q.finrank_submodule] at hfm
      have hle := Submodule.finrank_mono hWH
      omega
    ⟨Hsub.val.projectivization, by
      rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
      exact hdim, by
      rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply,
        Subspace.submodule.apply_symm_apply]
      exact hWH⟩
  left_inv H := by
    apply Subtype.ext
    apply Subspace.submodule.injective
    dsimp only
    rw [Subspace.submodule.apply_symm_apply]
    have hWH : W ≤ H.val.submodule := by
      have := Subspace.submodule.monotone H.property.2
      rwa [Subspace.submodule.apply_symm_apply] at this
    have hdim : Module.finrank F (H.val.submodule.map W.mkQ) = 1 := by
      have hfm := Submodule.finrank_map_mkQ_eq hWH
      have hH := H.property.1.finrank_submodule
      omega
    have hsub : (mk'' (H.val.submodule.map W.mkQ) hdim).submodule =
        Submodule.quotPointEquiv W ⟨H.val.submodule, hWH⟩ := by
      rw [submodule_mk'']; rfl
    have heq : (Submodule.quotPointEquiv W).symm
        ((mk'' (H.val.submodule.map W.mkQ) hdim).submodule) = ⟨H.val.submodule, hWH⟩ := by
      rw [hsub, (Submodule.quotPointEquiv W).symm_apply_apply]
    exact congrArg Subtype.val heq
  right_inv Q := by
    apply submodule_injective
    dsimp only
    rw [submodule_mk'', Subspace.submodule.apply_symm_apply]
    exact (Submodule.quotPointEquiv W).apply_symm_apply Q.submodule

/-- Pointwise evaluation along the codimension-`2` pencil: for `Q : ℙ F (V ⧸ W)` and its lifted
hyperplane `H = ((hyperplaneThroughCodim2Equiv hW).symm Q).1`,
`((pointMultisetOfSet K).project W) Q + (K ∩ W.projectivization).ncard = (K ∩ H).ncard`. -/
theorem hyperplaneThroughCodim2Equiv_eval [Finite F] [Fintype (ℙ F V)]
    (K : Set (ℙ F V)) {W : Submodule F V} (hW : Module.finrank F W + 2 = Module.finrank F V)
    (Q : ℙ F (V ⧸ W)) :
    let H := ((hyperplaneThroughCodim2Equiv hW).symm Q).val
    ((pointMultisetOfSet K).project W) Q + (K ∩ (W.projectivization : Set (ℙ F V))).ncard =
      (K ∩ (H : Set (ℙ F V))).ncard := by
  intro H
  have : Finite (V ⧸ W) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (V ⧸ W)) := Fintype.ofFinite _
  let Hsub := (Submodule.quotPointEquiv W).symm Q.submodule
  have hWH : W ≤ Hsub.val := Hsub.property
  have hH_sub : H.submodule = Hsub.val := Subspace.submodule.apply_symm_apply _
  have hmap : Hsub.val.map W.mkQ = Q.submodule :=
    (Submodule.quotPointEquiv W).apply_symm_apply Q.submodule
  have hproj := (pointMultisetOfSet K).evalSubspace_project_add hWH
  rw [hmap, ← hH_sub, evalSubspace_pointMultisetOfSet, evalSubspace_pointMultisetOfSet,
    Subspace.submodule.symm_apply_apply] at hproj
  have heval_Q : ((pointMultisetOfSet K).project W).evalSubspace Q.submodule =
      ((pointMultisetOfSet K).project W) Q := by
    classical
    rw [TauCeti.PointMultiset.evalSubspace_def, Finset.sum_eq_single Q]
    · simp
    · intro Q' _ hne
      have hnot : ¬ Q'.submodule ≤ Q.submodule := fun hle ↦ hne <| submodule_injective <|
        Submodule.eq_of_le_of_finrank_eq hle (Q'.finrank_submodule.trans Q.finrank_submodule.symm)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ Q) hmem
  rwa [heval_Q] at hproj

/-- For a subspace `W ≤ V` with `Module.finrank F W < Module.finrank F V`, the quotient projective
space `ℙ F (V ⧸ W)` is nonempty. -/
theorem nonempty_quotient_projectivization {W : Submodule F V}
    (hW : Module.finrank F W < Module.finrank F V) :
    Nonempty (ℙ F (V ⧸ W)) := by
  have hq : 0 < Module.finrank F (V ⧸ W) := by
    have := W.finrank_quotient_add_finrank; omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := V ⧸ W)).mp hq
  exact ⟨mk F v hv⟩

/-- **Injectivity of quotient projection**: if `K ⊆ ℙ F V` is finite, `(K ∩ W.projectivization)`
has cardinality `d`, and every span `x.submodule ⊔ W` for `x ∈ K \ W.projectivization` meets `K`
in at most `d + 1` points, then `Projectivization.linearProjection W.mkQ` is injective on
`K \ W.projectivization`. -/
theorem injOn_linearProjection_sdiff {d : ℕ} {K : Set (ℙ F V)} (hKfin : K.Finite)
    {W : Submodule F V} (hWlt : Module.finrank F W < Module.finrank F V)
    (hKW : (K ∩ (W.projectivization : Set (ℙ F V))).ncard = d)
    (hspan : ∀ x ∈ K \ (W.projectivization : Set (ℙ F V)),
      (K ∩ ((x.submodule ⊔ W).projectivization : Set (ℙ F V))).ncard ≤ d + 1) :
    have : Nonempty (ℙ F (V ⧸ W)) := nonempty_quotient_projectivization hWlt
    Set.InjOn (Projectivization.linearProjection W.mkQ)
      (K \ (W.projectivization : Set (ℙ F V))) := by
  intro _ x hx y hy hxy
  have hdom_x : x ∈ Projectivization.linearProjectionDomain W.mkQ := by
    rw [mem_linearProjectionDomain_iff]
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, TauCeti.rep_mem_iff_submodule_le] at h0
    exact hx.2 ((Submodule.mem_projectivization_iff_submodule_le W x).mpr h0)
  have hdom_y : y ∈ Projectivization.linearProjectionDomain W.mkQ := by
    rw [mem_linearProjectionDomain_iff]
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, TauCeti.rep_mem_iff_submodule_le] at h0
    exact hy.2 ((Submodule.mem_projectivization_iff_submodule_le W y).mpr h0)
  have hsup := (linearProjection_eq_iff_submodule_sup_eq hdom_x hdom_y).mp hxy
  rw [Submodule.ker_mkQ] at hsup
  let U : Submodule F V := x.submodule ⊔ W
  have hU_le : (K ∩ (U.projectivization : Set (ℙ F V))).ncard ≤ d + 1 := hspan x hx
  by_contra hne
  have hKU_fin : (K ∩ (U.projectivization : Set (ℙ F V))).Finite :=
    hKfin.subset Set.inter_subset_left
  have hKW_fin : (K ∩ (W.projectivization : Set (ℙ F V))).Finite :=
    hKfin.subset Set.inter_subset_left
  have hW_sub : K ∩ (W.projectivization : Set _) ⊆ K ∩ (U.projectivization : Set _) :=
    fun P ⟨hPK, hPW⟩ ↦ ⟨hPK, (Submodule.mem_projectivization_iff_submodule_le U P).mpr
      (((Submodule.mem_projectivization_iff_submodule_le W P).mp hPW).trans le_sup_right)⟩
  have hxU : x ∈ K ∩ (U.projectivization : Set _) :=
    ⟨hx.1, (Submodule.mem_projectivization_iff_submodule_le U x).mpr le_sup_left⟩
  have hyU : y ∈ K ∩ (U.projectivization : Set _) :=
    ⟨hy.1, (Submodule.mem_projectivization_iff_submodule_le U y).mpr
      ((le_sup_left : y.submodule ≤ y.submodule ⊔ W).trans hsup.symm.le)⟩
  have hxW : x ∉ K ∩ (W.projectivization : Set _) := fun h ↦ hx.2 h.2
  have hyW : y ∉ K ∩ (W.projectivization : Set _) := fun h ↦ hy.2 h.2
  have h1 := Set.ncard_insert_of_notMem hxW hKW_fin
  have h2 := Set.ncard_insert_of_notMem
    (by simp [Ne.symm hne, hyW] : y ∉ insert x (K ∩ (W.projectivization : Set _)))
    (hKW_fin.insert x)
  have hsub : insert y (insert x (K ∩ (W.projectivization : Set _))) ⊆
      K ∩ (U.projectivization : Set _) := by
    intro P hP
    rcases hP with rfl | rfl | hPW
    · exact hyU
    · exact hxU
    · exact hW_sub hPW
  have hle := Set.ncard_le_ncard hsub hKU_fin
  rw [h2, h1, hKW] at hle
  omega

/-- **Hyperplane-intersection formula under quotient projection**: when
`Projectivization.linearProjection W.mkQ` is injective on `K \ W.projectivization` and
`(K ∩ W.projectivization).ncard = d`, every hyperplane
`H' : Projectivization.Subspace F (V ⧸ W)` lifts to
`H = ((Submodule.quotPointEquiv W).symm H'.submodule).projectivization` with
`(proj '' (K \ W) ∩ H').ncard + d = (K ∩ H).ncard`. -/
theorem ncard_inter_hyperplane_linearProjection_sdiff {d : ℕ} {K : Set (ℙ F V)} (hKfin : K.Finite)
    {W : Submodule F V} (hWlt : Module.finrank F W < Module.finrank F V)
    (hKW : (K ∩ (W.projectivization : Set (ℙ F V))).ncard = d)
    (hinj :
      have : Nonempty (ℙ F (V ⧸ W)) := nonempty_quotient_projectivization hWlt
      Set.InjOn (Projectivization.linearProjection W.mkQ)
        (K \ (W.projectivization : Set (ℙ F V))))
    (H' : Projectivization.Subspace F (V ⧸ W)) :
    have : Nonempty (ℙ F (V ⧸ W)) := nonempty_quotient_projectivization hWlt
    let H : Projectivization.Subspace F V :=
      (((Submodule.quotPointEquiv W).symm H'.submodule : Submodule F V).projectivization)
    (Projectivization.linearProjection W.mkQ ''
        (K \ (W.projectivization : Set (ℙ F V))) ∩ (H' : Set _)).ncard + d =
      (K ∩ (H : Set (ℙ F V))).ncard := by
  intro _ H
  let Hsub := (Submodule.quotPointEquiv W).symm H'.submodule
  have hWH : W ≤ Hsub.val := Hsub.property
  have hH_sub : H.submodule = Hsub.val := Subspace.submodule.apply_symm_apply _
  have hHsub_eq : Hsub.val = H'.submodule.comap W.mkQ := rfl
  have hmem_iff : ∀ x ∈ K \ (W.projectivization : Set (ℙ F V)),
      linearProjection W.mkQ x ∈ H' ↔ x ∈ H := by
    intro x hx
    have hnz : W.mkQ x.rep ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        TauCeti.rep_mem_iff_submodule_le] at h0
      exact hx.2 ((Submodule.mem_projectivization_iff_submodule_le W x).mpr h0)
    have hproj_eq : linearProjection W.mkQ x = mk F (W.mkQ x.rep) hnz := by
      conv_lhs => rw [← x.mk_rep]
      exact linearProjection_mk W.mkQ x.rep_ne_zero hnz
    rw [hproj_eq, ← Subspace.mem_submodule_iff H' hnz, ← Submodule.mem_comap, ← hHsub_eq,
      ← hH_sub, TauCeti.rep_mem_iff_submodule_le,
      ← Submodule.mem_projectivization_iff_submodule_le, Subspace.submodule.symm_apply_apply]
  have himg : linearProjection W.mkQ '' (K \ (W.projectivization : Set _)) ∩ (H' : Set _) =
      linearProjection W.mkQ '' ((K \ (W.projectivization : Set _)) ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyH'⟩
      exact ⟨x, ⟨hx, (hmem_iff x hx).mp hyH'⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxH⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hmem_iff x hx).mpr hxH⟩
  rw [himg, Set.InjOn.ncard_image (hinj.mono Set.inter_subset_left)]
  have hW_sub_H : W.projectivization ≤ H := by
    rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply, hH_sub]
    exact hWH
  have hpart : (K ∩ (W.projectivization : Set _)) ∪ ((K \ (W.projectivization : Set _)) ∩ H) =
      K ∩ (H : Set _) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff]
    constructor
    · rintro (⟨hxK, hxW⟩ | ⟨⟨hxK, _⟩, hxH⟩)
      · exact ⟨hxK, hW_sub_H hxW⟩
      · exact ⟨hxK, hxH⟩
    · rintro ⟨hxK, hxH⟩
      by_cases hxW : x ∈ (W.projectivization : Set _)
      · exact Or.inl ⟨hxK, hxW⟩
      · exact Or.inr ⟨⟨hxK, hxW⟩, hxH⟩
  have hdisj : Disjoint (K ∩ (W.projectivization : Set _))
      ((K \ (W.projectivization : Set _)) ∩ H) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx2.1.2 hx1.2
  rw [← hKW, add_comm,
    ← Set.ncard_union_eq hdisj (hKfin.subset Set.inter_subset_left)
      (hKfin.subset (Set.inter_subset_left.trans Set.sdiff_subset)),
    hpart]

/-- **General quotient-arc projection**: projecting a finite `(n, r)`-arc `K ⊆ ℙ F V` from a
`d`-dimensional subspace `W` (`d + 2 ≤ Module.finrank F V`) meeting `K` in `d` points yields an
`(n - d, r - d)`-arc in `ℙ F (V ⧸ W)` whenever `linearProjection W.mkQ` is injective on
`K \ W.projectivization` and some secant hyperplane of `K` contains `W`. -/
theorem isProjectiveArc_linearProjection_sdiff {n r d : ℕ} {K : Set (ℙ F V)} (hKfin : K.Finite)
    (hK : IsProjectiveArc K n r) {W : Submodule F V} (hWdim : Module.finrank F W = d)
    (hd : d + 2 ≤ Module.finrank F V) (hKW : (K ∩ (W.projectivization : Set (ℙ F V))).ncard = d)
    (hinj :
      have : Nonempty (ℙ F (V ⧸ W)) := nonempty_quotient_projectivization (by omega)
      Set.InjOn (Projectivization.linearProjection W.mkQ)
        (K \ (W.projectivization : Set (ℙ F V))))
    (hsec : ∃ H : Projectivization.Subspace F V, IsSecantHyperplane K r H ∧
      W.projectivization ≤ H) :
    have : Nonempty (ℙ F (V ⧸ W)) := nonempty_quotient_projectivization (by omega)
    IsProjectiveArc
      (Projectivization.linearProjection W.mkQ '' (K \ (W.projectivization : Set (ℙ F V))))
      (n - d) (r - d) := by
  intro _
  rw [isProjectiveArc_iff] at hK ⊢
  have hWlt : Module.finrank F W < Module.finrank F V := by omega
  have hquot_dim : Module.finrank F (V ⧸ W) = Module.finrank F V - d := by
    have := W.finrank_quotient_add_finrank; omega
  have hpart : (K ∩ (W.projectivization : Set _)) ∪ (K \ (W.projectivization : Set _)) = K :=
    Set.inter_union_sdiff K _
  have hdisj : Disjoint (K ∩ (W.projectivization : Set _)) (K \ (W.projectivization : Set _)) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx2.2 hx1.2
  have hdiff_card : (K \ (W.projectivization : Set _)).ncard = n - d := by
    have hcard : (K ∩ (W.projectivization : Set _)).ncard +
        (K \ (W.projectivization : Set _)).ncard = K.ncard := by
      rw [← Set.ncard_union_eq hdisj (hKfin.subset Set.inter_subset_left)
        (hKfin.subset Set.sdiff_subset), hpart]
    rw [hKW, hK.2.2.1] at hcard
    omega
  have himg_card : (linearProjection W.mkQ '' (K \ (W.projectivization : Set _))).ncard =
      n - d := by
    rw [Set.InjOn.ncard_image hinj, hdiff_card]
  have hd_le_r : d ≤ r := by
    have := hK.1; omega
  have hr_lt : r - d < n - d := by
    have := hK.2.1; omega
  refine ⟨by rw [hquot_dim]; have := hK.1; omega, hr_lt, himg_card, ?_, ?_⟩
  · intro H' hH'
    let Hsub := (Submodule.quotPointEquiv W).symm H'.submodule
    have hWH : W ≤ Hsub.val := Hsub.property
    have hmap : Hsub.val.map W.mkQ = H'.submodule :=
      (Submodule.quotPointEquiv W).apply_symm_apply H'.submodule
    have hH_hyp : IsProjectiveHyperplane Hsub.val.projectivization := by
      rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
      have hfm := Submodule.finrank_map_mkQ_eq hWH
      rw [hmap] at hfm
      have hH'_dim := hH'.finrank_submodule
      rw [hquot_dim] at hH'_dim
      have hle := Submodule.finrank_mono hWH
      omega
    have hev := ncard_inter_hyperplane_linearProjection_sdiff hKfin hWlt hKW hinj H'
    dsimp only at hev
    have hH_le := hK.2.2.2.1 Hsub.val.projectivization hH_hyp
    have hsub_eq : (Hsub.val : Submodule F V) =
        ((Submodule.quotPointEquiv W).symm H'.submodule : Submodule F V) := rfl
    rw [← hsub_eq] at hev
    omega
  · obtain ⟨H, hHs, hWH⟩ := hsec
    obtain ⟨hH, hHr⟩ := isSecantHyperplane_iff.mp hHs
    have hWH_sub : W ≤ H.submodule := by
      have := Subspace.submodule.monotone hWH
      rwa [Subspace.submodule.apply_symm_apply] at this
    let H' : Projectivization.Subspace F (V ⧸ W) := (H.submodule.map W.mkQ).projectivization
    have hH'_hyp : IsProjectiveHyperplane H' := by
      rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, hquot_dim]
      have hfm := Submodule.finrank_map_mkQ_eq hWH_sub
      have hHdim := hH.finrank_submodule
      omega
    have hlift_eq :
        (((Submodule.quotPointEquiv W).symm H'.submodule : Submodule F V).projectivization) =
          H := by
      apply Subspace.submodule.injective
      rw [Subspace.submodule.apply_symm_apply]
      have hH'sub : H'.submodule = Submodule.quotPointEquiv W ⟨H.submodule, hWH_sub⟩ :=
        Subspace.submodule.apply_symm_apply (H.submodule.map W.mkQ)
      have hpair : (Submodule.quotPointEquiv W).symm H'.submodule = ⟨H.submodule, hWH_sub⟩ := by
        rw [hH'sub]; exact (Submodule.quotPointEquiv W).symm_apply_apply _
      exact congrArg Subtype.val hpair
    have hev := ncard_inter_hyperplane_linearProjection_sdiff hKfin hWlt hKW hinj H'
    have hev' : (linearProjection W.mkQ ''
        (K \ (W.projectivization : Set (ℙ F V))) ∩ (H' : Set _)).ncard + d =
        (K ∩ (H : Set (ℙ F V))).ncard := by
      simpa only [hlift_eq] using hev
    rw [hHr] at hev'
    refine ⟨H', hH'_hyp, ?_⟩
    omega

end QuotientProjection

end PaperLib.Projectivization
