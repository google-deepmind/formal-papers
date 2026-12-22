/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.MongePoint

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orthocentric Simplices and the Monge Point

This module develops the general-dimension theory of orthocentric Euclidean `n`-simplices and
their Monge points in `Affine.Simplex`. An `n`-simplex is orthocentric if its `n + 1` altitudes
concur at a point in its affine span. We establish reindexing, affine-isometry, and
subspace-restriction invariances, unconditional orthocentricity in dimensions `0`, `1`, and `2`,
the opposite-edge orthogonality characterization for `n ≥ 1`, Monge point concurrence for `n ≥ 2`,
face inheritance and altitude-foot projection onto opposite facets for `n ≥ 3`, and explicit
three-dimensional orthocentric and non-orthocentric tetrahedra.

All results are proved under standard Lean axioms.

## Main definitions

- `Affine.Simplex.IsOrthocentric`: orthocentricity predicate for an `n`-simplex.
- `Affine.Simplex.orthocentricCornerSimplex3`, `Affine.Simplex.nonOrthocentricSimplex3`:
  concrete orthocentric and non-orthocentric `3`-simplices in `ℝ³`.

## Main results

- `Affine.Simplex.isOrthocentric_iff`, `Affine.Simplex.isOrthocentric_reindex_iff`,
  `Affine.Simplex.isOrthocentric_map_iff`, `Affine.Simplex.isOrthocentric_restrict_iff`,
  `Affine.Triangle.isOrthocentric`: basic characterizations, invariances, and low-dimensional
  cases.
- `Affine.Simplex.isOrthocentric_iff_forall_inner_vsub_eq_zero`,
  `Affine.Simplex.IsOrthocentric.inner_vsub_eq_zero`: opposite-edge orthogonality
  characterization for `n ≥ 1`.
- `Affine.Simplex.eq_mongePoint_of_forall_mem_altitude`,
  `Affine.Simplex.IsOrthocentric.mongePoint_mem_altitude`,
  `Affine.Simplex.isOrthocentric_iff_forall_mongePoint_mem_altitude`: concurrence of all altitudes
  at the Monge point for `n ≥ 2`.
- `Affine.Simplex.IsOrthocentric.face`, `Affine.Simplex.IsOrthocentric.faceOpposite`,
  `Affine.Simplex.IsOrthocentric.orthogonalProjection_faceOpposite_eq_mongePoint`,
  `Affine.Simplex.IsOrthocentric.altitudeFoot_eq_mongePoint_faceOpposite`: inheritance to faces
  and identification of altitude feet with opposite-facet Monge points.
- `Affine.Simplex.isOrthocentric_orthocentricCornerSimplex3`,
  `Affine.Simplex.mongePoint_orthocentricCornerSimplex3`,
  `Affine.Simplex.not_isOrthocentric_nonOrthocentricSimplex3`,
  `Affine.Simplex.exists_isOrthocentric_and_not_isOrthocentric_fin_three`: three-dimensional
  positive and negative witnesses.

## References

- M. Berger, *Geometry I*, Springer, 1987, doi:10.1007/978-3-540-93815-6.
- L. Gerber, "The orthocentric simplex as an extreme simplex", *Pacific Journal of Mathematics*
  **56** (1975), 97–111, doi:10.2140/pjm.1975.56.97.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139003858.
- I. J. Schoenberg, "Remarks to Maurice Fréchet's article *Sur la définition axiomatique d'une
  classe d'espaces distanciés vectoriellement applicable sur l'espace de Hilbert*", *Annals of
  Mathematics* **36** (1935), 724–732, doi:10.2307/1968654.
* Oleg Mushkarov, Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Affine

open AffineSubspace EuclideanGeometry Finset

section Basic

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

namespace Simplex

private lemma inner_vsub_eq_zero_of_mem_altitude {n : ℕ} {s : Simplex ℝ P n} {p : P}
    {i k l : Fin (n + 1)} (hp : p ∈ s.altitude i) (hki : k ≠ i) (hli : l ≠ i) :
    ⟪p -ᵥ s.points i, s.points k -ᵥ s.points l⟫ = 0 := by
  have hdir : p -ᵥ s.points i ∈ (s.altitude i).direction :=
    AffineSubspace.vsub_mem_direction hp (s.mem_altitude i)
  have hspan : s.points k -ᵥ s.points l ∈ vectorSpan ℝ (s.points '' {i}ᶜ) :=
    vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hki) (Set.mem_image_of_mem _ hli)
  exact s.vectorSpan_isOrtho_altitude_direction i hspan _ hdir

private lemma mem_altitude_of_forall_inner_vsub_eq_zero {n : ℕ} {s : Simplex ℝ P n} {p : P}
    {i : Fin (n + 1)} (hp : p ∈ affineSpan ℝ (Set.range s.points))
    (horth : ∀ k l : Fin (n + 1), k ≠ i → l ≠ i →
      ⟪p -ᵥ s.points i, s.points k -ᵥ s.points l⟫ = 0) :
    p ∈ s.altitude i := by
  rw [altitude_def, mem_inf_iff]
  refine ⟨?_, hp⟩
  rw [mem_mk', Submodule.mem_orthogonal', direction_affineSpan, vectorSpan_def]
  intro w hw
  refine Submodule.span_induction ?_ (inner_zero_right _)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  exact horth k l (by simpa using hk) (by simpa using hl)

/-- A Euclidean $n$-simplex is *orthocentric* if all $n + 1$ of its altitudes concur at a point in
its affine span. -/
@[expose] def IsOrthocentric {n : ℕ} (s : Simplex ℝ P n) : Prop :=
  ∃ p ∈ affineSpan ℝ (Set.range s.points), ∀ i, p ∈ s.altitude i

/-- Membership characterization of `Affine.Simplex.IsOrthocentric`. -/
theorem isOrthocentric_iff {n : ℕ} (s : Simplex ℝ P n) :
    s.IsOrthocentric ↔ ∃ p ∈ affineSpan ℝ (Set.range s.points), ∀ i, p ∈ s.altitude i :=
  Iff.rfl

/-- An $n$-simplex is orthocentric if and only if there exists a point lying on every altitude,
since every altitude is contained in the affine span of the simplex. -/
theorem isOrthocentric_iff_exists_forall_mem_altitude {n : ℕ} (s : Simplex ℝ P n) :
    s.IsOrthocentric ↔ ∃ p, ∀ i, p ∈ s.altitude i := by
  refine ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_, hp⟩⟩
  have h0 : p ∈ s.altitude 0 := hp 0
  rw [altitude_def, mem_inf_iff] at h0
  exact h0.2

/-- Orthocentricity is invariant under reindexing the vertices of a simplex. -/
@[simp, grind =]
theorem isOrthocentric_reindex_iff {m n : ℕ} (s : Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) :
    (s.reindex e).IsOrthocentric ↔ s.IsOrthocentric := by
  simp only [isOrthocentric_iff, reindex_range_points, altitude_reindex]
  constructor
  · rintro ⟨p, hp, ha⟩
    exact ⟨p, hp, fun i ↦ by simpa using ha (e i)⟩
  · rintro ⟨p, hp, ha⟩
    exact ⟨p, hp, fun i ↦ ha (e.symm i)⟩

/-- Orthocentricity is invariant under affine isometries. -/
@[simp, grind =]
theorem isOrthocentric_map_iff {V₂ P₂ : Type*} [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    {n : ℕ} (s : Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂) :
    (s.map f.toAffineMap f.injective).IsOrthocentric ↔ s.IsOrthocentric := by
  simp only [isOrthocentric_iff]
  constructor
  · rintro ⟨q, hq, ha⟩
    have hq' : q ∈ (affineSpan ℝ (Set.range s.points)).map f.toAffineMap := by
      simpa [AffineSubspace.map_span, Set.range_comp] using hq
    rcases AffineSubspace.mem_map.mp hq' with ⟨p, hp, rfl⟩
    refine ⟨p, hp, fun i ↦ ?_⟩
    have hi := ha i
    rw [altitude_map, AffineSubspace.mem_map] at hi
    rcases hi with ⟨p', hp', hp'eq⟩
    exact (f.injective hp'eq) ▸ hp'
  · rintro ⟨p, hp, ha⟩
    refine ⟨f p, ?_, fun i ↦ ?_⟩
    · rw [map_points, Set.range_comp, ← AffineSubspace.map_span]
      exact AffineSubspace.mem_map_of_mem f.toAffineMap hp
    · rw [altitude_map]
      exact AffineSubspace.mem_map_of_mem f.toAffineMap (ha i)

/-- Orthocentricity is invariant under restricting a simplex to an enclosing affine subspace. -/
@[simp]
theorem isOrthocentric_restrict_iff {n : ℕ} (s : Simplex ℝ P n) (S : AffineSubspace ℝ P)
    [Nonempty S] (hS : affineSpan ℝ (Set.range s.points) ≤ S) :
    (s.restrict S hS).IsOrthocentric ↔ s.IsOrthocentric := by
  have heq : (s.restrict S hS).map S.subtypeₐᵢ.toAffineMap S.subtypeₐᵢ.injective = s := by
    ext i
    rfl
  rw [← isOrthocentric_map_iff (s.restrict S hS) S.subtypeₐᵢ, heq]

/-- Every $0$-simplex is orthocentric. -/
theorem isOrthocentric_zero (s : Simplex ℝ P 0) : s.IsOrthocentric := by
  refine ⟨s.points 0, mem_affineSpan ℝ (Set.mem_range_self 0), fun i ↦ ?_⟩
  rw [Fin.fin_one_eq_zero i]
  exact s.mem_altitude 0

/-- Every $1$-simplex is orthocentric. -/
theorem isOrthocentric_one (s : Simplex ℝ P 1) : s.IsOrthocentric := by
  refine ⟨s.points 0, mem_affineSpan ℝ (Set.mem_range_self 0), fun i ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact s.mem_altitude 0
  · refine mem_altitude_of_forall_inner_vsub_eq_zero
      (mem_affineSpan ℝ (Set.mem_range_self 0)) fun k l hk hl ↦ ?_
    have hk0 : k = 0 := by fin_cases j; fin_cases k <;> simp_all
    have hl0 : l = 0 := by fin_cases j; fin_cases l <;> simp_all
    rw [hk0, hl0, vsub_self, inner_zero_right]

end Simplex

/-- Every triangle ($2$-simplex) in a Euclidean affine space is orthocentric, with all three
altitudes concurring at its orthocenter. -/
theorem Triangle.isOrthocentric (t : Triangle ℝ P) : t.IsOrthocentric :=
  ⟨t.orthocenter, t.orthocenter_mem_affineSpan, fun _ ↦ t.orthocenter_mem_altitude⟩

namespace Simplex

section EdgeCharacterization

private lemma exists_mem_vectorSpan_forall_inner_eq {n : ℕ} (s : Simplex ℝ P n) (α : ℝ) :
    ∃ v₀ ∈ vectorSpan ℝ (Set.range s.points),
      ∀ j : Fin n, ⟪v₀, s.points j.succ -ᵥ s.points 0⟫ = α := by
  let u : Fin n → V := fun i ↦ s.points i.succ -ᵥ s.points 0
  have hu_li : LinearIndependent ℝ u := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
    have heq : u = (fun i : { j : Fin (n + 1) // j ≠ 0 } ↦ s.points i -ᵥ s.points 0) ∘
        finSuccAboveEquiv 0 := by
      ext i
      simp [u, finSuccAboveEquiv_apply]
    rw [heq]
    exact hli.comp _ (finSuccAboveEquiv 0).injective
  let S : Submodule ℝ V := vectorSpan ℝ (Set.range s.points)
  have hu_mem : ∀ j : Fin n, u j ∈ S := fun j ↦
    vsub_mem_vectorSpan ℝ (Set.mem_range_self j.succ) (Set.mem_range_self 0)
  have hS_eq : Submodule.span ℝ (Set.range (fun j ↦ (⟨u j, hu_mem j⟩ : S))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    have hspan_u : Submodule.span ℝ (Set.range u) = S := by
      dsimp only [S]
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ s.points 0]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j.succ, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · simp
        · exact Submodule.subset_span ⟨k, rfl⟩
    rw [← hspan_u, Finsupp.mem_span_range_iff_exists_finsupp] at hw
    rcases hw with ⟨c, hc⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have huS_li : LinearIndependent ℝ (fun j : Fin n ↦ (⟨u j, hu_mem j⟩ : S)) :=
    LinearIndependent.of_comp S.subtype hu_li
  let b : Module.Basis (Fin n) ℝ S := Module.Basis.mk huS_li hS_eq.ge
  have : FiniteDimensional ℝ S := Module.Finite.of_basis b
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let φ : StrongDual ℝ S := (b.constr ℝ (fun _ ↦ α)).toContinuousLinearMap
  let v₀ : S := (InnerProductSpace.toDual ℝ S).symm φ
  refine ⟨(v₀ : V), v₀.property, fun j ↦ ?_⟩
  have hbj : (b j : V) = s.points j.succ -ᵥ s.points 0 := by simp [b, u]
  rw [← hbj, ← S.coe_inner v₀ (b j), InnerProductSpace.toDual_symm_apply]
  change (b.constr ℝ (fun _ ↦ α)) (b j) = α
  rw [Module.Basis.constr_basis]

/-- Forward direction: if $s$ is orthocentric, every pair of opposite edges is orthogonal. -/
theorem IsOrthocentric.inner_vsub_eq_zero {n : ℕ} {s : Simplex ℝ P n}
    (hs : s.IsOrthocentric) {i j k l : Fin (n + 1)}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⟪s.points i -ᵥ s.points j, s.points k -ᵥ s.points l⟫ = 0 := by
  rcases hs with ⟨p, _, hp⟩
  have hpi := inner_vsub_eq_zero_of_mem_altitude (hp i) hik.symm hil.symm
  have hpj := inner_vsub_eq_zero_of_mem_altitude (hp j) hjk.symm hjl.symm
  have hsub : s.points i -ᵥ s.points j = (p -ᵥ s.points j) - (p -ᵥ s.points i) := by
    rw [vsub_sub_vsub_cancel_left]
  rw [hsub, inner_sub_left, hpj, hpi, sub_zero]

/-- For $n \ge 1$, an $n$-simplex is orthocentric if and only if every edge is orthogonal to every
edge of the opposite $(n - 2)$-face (vacuously true for $n = 1, 2$). -/
theorem isOrthocentric_iff_forall_inner_vsub_eq_zero {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    s.IsOrthocentric ↔
      ∀ i j k l : Fin (n + 1), i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        ⟪s.points i -ᵥ s.points j, s.points k -ᵥ s.points l⟫ = 0 := by
  refine ⟨fun hs i j k l hik hil hjk hjl ↦ hs.inner_vsub_eq_zero hik hil hjk hjl, fun h ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact s.isOrthocentric_one
  -- Step 1: Show all off-diagonal edge inner products `⟪u i, u j⟫` (`i ≠ j`) equal a constant `α`.
  have hn2 : 1 < n := Nat.lt_of_le_of_ne (NeZero.one_le) (Ne.symm hn1)
  let u : Fin n → V := fun i ↦ s.points i.succ -ᵥ s.points 0
  let i₀ : Fin n := ⟨0, by lia⟩
  let i₁ : Fin n := ⟨1, hn2⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let α : ℝ := ⟪u i₀, u i₁⟫
  have hconst_zero : ∀ j : Fin n, j ≠ i₀ → ⟪u i₀, u j⟫ = α := by
    intro j hj
    have h0 : ⟪u i₀, u j - u i₁⟫ = 0 := by
      simpa [u, vsub_sub_vsub_cancel_right] using
        h i₀.succ 0 j.succ i₁.succ ((Fin.succ_injective n).ne hj.symm)
          ((Fin.succ_injective n).ne hi₀₁) (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero i₁).symm
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0
  have hconst : ∀ i j : Fin n, i ≠ j → ⟪u i, u j⟫ = α := by
    intro i j hij
    rcases eq_or_ne i i₀ with rfl | hi0
    · exact hconst_zero j hij.symm
    have hdiff : ⟪u i, u j - u i₀⟫ = 0 := by
      simpa [u, vsub_sub_vsub_cancel_right] using
        h i.succ 0 j.succ i₀.succ ((Fin.succ_injective n).ne hij)
          ((Fin.succ_injective n).ne hi0) (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero i₀).symm
    rw [inner_sub_right, sub_eq_zero] at hdiff
    rw [hdiff, real_inner_comm]
    exact hconst_zero i hi0
  -- Step 2: Obtain `v₀ ∈ vectorSpan ℝ (Set.range s.points)` with `⟪v₀, u j⟫ = α` via Riesz.
  obtain ⟨v₀, hv₀_mem, hv₀⟩ := exists_mem_vectorSpan_forall_inner_eq s α
  have hp_mem : v₀ +ᵥ s.points 0 ∈ affineSpan ℝ (Set.range s.points) := by
    rw [vadd_mem_iff_mem_of_mem_direction (by rwa [direction_affineSpan])]
    exact mem_affineSpan ℝ (Set.mem_range_self 0)
  -- Step 3: Verify `v₀ +ᵥ s.points 0` lies on every altitude `s.altitude i`.
  refine ⟨v₀ +ᵥ s.points 0, hp_mem, fun i ↦ ?_⟩
  refine mem_altitude_of_forall_inner_vsub_eq_zero hp_mem fun k l hki hli ↦ ?_
  have hedge : ∀ m : Fin (n + 1), m ≠ i →
      ⟪(v₀ +ᵥ s.points 0) -ᵥ s.points i, s.points m -ᵥ s.points 0⟫ =
        if i = 0 then α else 0 := fun m hm ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
      · exact (hm rfl).elim
      · rw [vadd_vsub]
        exact hv₀ m'
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i')]
      have hvec : (v₀ +ᵥ s.points 0) -ᵥ s.points i'.succ = v₀ - u i' := by
        rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev (s.points i'.succ) (s.points 0),
          ← sub_eq_add_neg]
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
      · rw [vsub_self, inner_zero_right]
      · have hm'i' : i' ≠ m' := ((Fin.succ_injective n).ne_iff.mp hm).symm
        rw [hvec, inner_sub_left, hv₀ m', hconst i' m' hm'i', sub_self]
  rw [← vsub_sub_vsub_cancel_right (s.points k) (s.points l) (s.points 0), inner_sub_right,
    hedge k hki, hedge l hli, sub_self]

end EdgeCharacterization

section MongePoint

/-- Any point lying on all altitudes of an $(m + 2)$-simplex equals its Monge point. -/
theorem eq_mongePoint_of_forall_mem_altitude {m : ℕ} {s : Simplex ℝ P (m + 2)} {p : P}
    (hp : ∀ i, p ∈ s.altitude i) : p = s.mongePoint := by
  refine s.eq_mongePoint_of_forall_mem_mongePlane (i₁ := 0) fun i₂ hi₂ ↦ ?_
  rw [mongePlane_def, mem_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_mk', Submodule.mem_orthogonal']
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
    rw [inner_smul_right]
    suffices h0 :
        ⟪p -ᵥ ({0, i₂}ᶜ : Finset (Fin (m + 3))).centroid ℝ s.points,
          s.points 0 -ᵥ s.points i₂⟫ = 0 by
      rw [h0, mul_zero]
    let fs : Finset (Fin (m + 3)) := {0, i₂}ᶜ
    have hfs : fs.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin,
        Finset.card_pair hi₂]
      omega
    have hsub : p -ᵥ fs.centroid ℝ s.points =
        ∑ k ∈ fs, fs.centroidWeights ℝ k • (p -ᵥ s.points k) := by
      rw [← neg_vsub_eq_vsub_rev, fs.centroid_vsub_const ℝ hfs,
        Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
          (fs.sum_centroidWeights_eq_one_of_nonempty ℝ hfs),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_neg, neg_vsub_eq_vsub_rev]
    rw [hsub, sum_inner]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkne : k ≠ 0 ∧ k ≠ i₂ := by
      simpa [fs, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hk
    rw [real_inner_smul_left,
      inner_vsub_eq_zero_of_mem_altitude (hp k) hkne.1.symm hkne.2.symm, mul_zero]
  · have h0 := hp 0
    rw [altitude_def, mem_inf_iff] at h0
    exact h0.2

/-- In an orthocentric $(m + 2)$-simplex, the Monge point lies on every altitude. -/
theorem IsOrthocentric.mongePoint_mem_altitude {m : ℕ} {s : Simplex ℝ P (m + 2)}
    (hs : s.IsOrthocentric) (i : Fin (m + 3)) : s.mongePoint ∈ s.altitude i := by
  rcases hs with ⟨p, _, hp⟩
  rw [← eq_mongePoint_of_forall_mem_altitude hp]
  exact hp i

/-- An $(m + 2)$-simplex is orthocentric if and only if its Monge point lies on every altitude. -/
theorem isOrthocentric_iff_forall_mongePoint_mem_altitude {m : ℕ} (s : Simplex ℝ P (m + 2)) :
    s.IsOrthocentric ↔ ∀ i, s.mongePoint ∈ s.altitude i :=
  ⟨fun hs i ↦ hs.mongePoint_mem_altitude i,
   fun h ↦ ⟨s.mongePoint, s.mongePoint_mem_affineSpan, h⟩⟩

end MongePoint

section Faces

/-- Every face of an orthocentric simplex is orthocentric. -/
theorem IsOrthocentric.face {n m : ℕ} {s : Simplex ℝ P n} (hs : s.IsOrthocentric)
    {fs : Finset (Fin (n + 1))} (hfs : #fs = m + 1) : (s.face hfs).IsOrthocentric := by
  cases m with
  | zero => exact (s.face hfs).isOrthocentric_zero
  | succ m' =>
    rw [isOrthocentric_iff_forall_inner_vsub_eq_zero]
    intro i j k l hik hil hjk hjl
    rcases eq_or_ne n 0 with rfl | hn0
    · have hcard := fs.card_le_univ
      simp [hfs] at hcard
    have : NeZero n := ⟨hn0⟩
    simp only [face_points]
    exact hs.inner_vsub_eq_zero
      ((fs.orderEmbOfFin hfs).injective.ne hik)
      ((fs.orderEmbOfFin hfs).injective.ne hil)
      ((fs.orderEmbOfFin hfs).injective.ne hjk)
      ((fs.orderEmbOfFin hfs).injective.ne hjl)

/-- Every facet opposite a vertex of an orthocentric $(m + 3)$-simplex is orthocentric. -/
theorem IsOrthocentric.faceOpposite {m : ℕ} {s : Simplex ℝ P (m + 3)} (hs : s.IsOrthocentric)
    (i₀ : Fin (m + 4)) : (s.faceOpposite i₀).IsOrthocentric :=
  hs.face _

/-- In an orthocentric $(m + 3)$-simplex, the orthogonal projection of any vertex onto the affine
span of its opposite facet equals the Monge point of that facet. -/
theorem IsOrthocentric.orthogonalProjection_faceOpposite_eq_mongePoint {m : ℕ}
    {s : Simplex ℝ P (m + 3)} (hs : s.IsOrthocentric) (i₀ : Fin (m + 4)) :
    (s.faceOpposite i₀).orthogonalProjectionSpan (s.points i₀) =
      (s.faceOpposite i₀).mongePoint := by
  let f : Simplex ℝ P (m + 2) := s.faceOpposite i₀
  let q : P := f.orthogonalProjectionSpan (s.points i₀)
  have hq_mem : q ∈ affineSpan ℝ (Set.range f.points) :=
    s.altitudeFoot_mem_affineSpan_faceOpposite i₀
  have hq_orth : s.points i₀ -ᵥ q ∈ (affineSpan ℝ (Set.range f.points)).directionᗮ :=
    vsub_orthogonalProjection_mem_direction_orthogonal _ _
  refine f.eq_mongePoint_of_forall_mem_altitude fun j ↦ ?_
  refine mem_altitude_of_forall_inner_vsub_eq_zero hq_mem fun k l hkj hlj ↦ ?_
  have h1 : ⟪q -ᵥ s.points i₀, f.points k -ᵥ f.points l⟫ = 0 := by
    have hdir : f.points k -ᵥ f.points l ∈ (affineSpan ℝ (Set.range f.points)).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self k))
        (mem_affineSpan ℝ (Set.mem_range_self l))
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left,
      Submodule.inner_left_of_mem_orthogonal hdir hq_orth, neg_zero]
  have h2 : ⟪s.points i₀ -ᵥ f.points j, f.points k -ᵥ f.points l⟫ = 0 := by
    change ⟪s.points i₀ -ᵥ (s.faceOpposite i₀).points j,
      (s.faceOpposite i₀).points k -ᵥ (s.faceOpposite i₀).points l⟫ = 0
    simp only [faceOpposite_point_eq_point_succAbove, Fin.cast_eq_self]
    exact hs.inner_vsub_eq_zero
      (Fin.succAbove_ne i₀ k).symm (Fin.succAbove_ne i₀ l).symm
      (Fin.succAbove_right_injective.ne hkj.symm)
      (Fin.succAbove_right_injective.ne hlj.symm)
  rw [← vsub_add_vsub_cancel q (s.points i₀) (f.points j), inner_add_left, h1, h2, zero_add]

/-- In an orthocentric $(m + 3)$-simplex, the altitude foot of any vertex coincides with the
Monge point of its opposite facet. -/
theorem IsOrthocentric.altitudeFoot_eq_mongePoint_faceOpposite {m : ℕ}
    {s : Simplex ℝ P (m + 3)} (hs : s.IsOrthocentric) (i₀ : Fin (m + 4)) :
    s.altitudeFoot i₀ = (s.faceOpposite i₀).mongePoint :=
  hs.orthogonalProjection_faceOpposite_eq_mongePoint i₀

end Faces

section Witnesses

private lemma sum_subtype_ne_zero_fin_four {M : Type*} [AddCommMonoid M]
    (f : { j : Fin 4 // j ≠ 0 } → M) :
    ∑ x : { j : Fin 4 // j ≠ 0 }, f x =
      f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have huniv : (Finset.univ : Finset { j : Fin 4 // j ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_assoc]

/-- Vertices $0, e_0, e_1, e_2 \in \mathbb{R}^3$ of the orthogonal corner tetrahedron. -/
@[expose] noncomputable def orthocentricCornerVertices3 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]

/-- Definitional unfolding of `Affine.Simplex.orthocentricCornerVertices3`. -/
theorem orthocentricCornerVertices3_def :
    orthocentricCornerVertices3 =
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] :=
  rfl

/-- Affine independence of `Affine.Simplex.orthocentricCornerVertices3`. -/
theorem affineIndependent_orthocentricCornerVertices3 :
    AffineIndependent ℝ orthocentricCornerVertices3 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  rw [sum_subtype_ne_zero_fin_four] at hg
  simp only [orthocentricCornerVertices3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, vsub_eq_sub, sub_zero] at hg
  have h0 : g ⟨1, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 : g ⟨2, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 : g ⟨3, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rcases i with ⟨j, hj⟩
  fin_cases j
  · exact absurd (Fin.ext rfl) hj
  · exact h0
  · exact h1
  · exact h2

/-- The orthogonal corner $3$-simplex $(0, e_0, e_1, e_2)$ in $\mathbb{R}^3$. -/
@[expose] noncomputable def orthocentricCornerSimplex3 : Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨orthocentricCornerVertices3, affineIndependent_orthocentricCornerVertices3⟩

/-- Definitional unfolding of `Affine.Simplex.orthocentricCornerSimplex3`. -/
theorem orthocentricCornerSimplex3_def :
    orthocentricCornerSimplex3 =
      ⟨orthocentricCornerVertices3, affineIndependent_orthocentricCornerVertices3⟩ :=
  rfl

/-- The origin lies on every altitude of `Affine.Simplex.orthocentricCornerSimplex3`. -/
theorem zero_mem_altitude_orthocentricCornerSimplex3 (i : Fin 4) :
    0 ∈ orthocentricCornerSimplex3.altitude i := by
  refine mem_altitude_of_forall_inner_vsub_eq_zero (mem_affineSpan ℝ ⟨0, rfl⟩) fun j k hji hki ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try exact False.elim (hji rfl)
  all_goals try exact False.elim (hki rfl)
  all_goals
    simp [orthocentricCornerSimplex3_def, orthocentricCornerVertices3_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

/-- The orthogonal corner $3$-simplex $(0, e_0, e_1, e_2)$ is orthocentric, with all four altitudes
concurring at $0$. -/
theorem isOrthocentric_orthocentricCornerSimplex3 :
    orthocentricCornerSimplex3.IsOrthocentric :=
  ⟨0, mem_affineSpan ℝ ⟨0, rfl⟩, zero_mem_altitude_orthocentricCornerSimplex3⟩

/-- The Monge point of the orthogonal corner $3$-simplex $(0, e_0, e_1, e_2)$ is $0$. -/
theorem mongePoint_orthocentricCornerSimplex3 :
    orthocentricCornerSimplex3.mongePoint = 0 :=
  (eq_mongePoint_of_forall_mem_altitude zero_mem_altitude_orthocentricCornerSimplex3).symm

/-- Vertices $0, e_0, e_1, e_0 + e_2 \in \mathbb{R}^3$ of a perturbed non-orthocentric tetrahedron.
-/
@[expose] noncomputable def nonOrthocentricVertices3 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1]

/-- Definitional unfolding of `Affine.Simplex.nonOrthocentricVertices3`. -/
theorem nonOrthocentricVertices3_def :
    nonOrthocentricVertices3 =
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1] :=
  rfl

/-- Affine independence of `Affine.Simplex.nonOrthocentricVertices3`. -/
theorem affineIndependent_nonOrthocentricVertices3 :
    AffineIndependent ℝ nonOrthocentricVertices3 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  rw [sum_subtype_ne_zero_fin_four] at hg
  simp only [nonOrthocentricVertices3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, vsub_eq_sub, sub_zero] at hg
  have h0 : g ⟨1, by decide⟩ + g ⟨3, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 : g ⟨2, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 : g ⟨3, by decide⟩ = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rcases i with ⟨j, hj⟩
  fin_cases j
  · exact absurd (Fin.ext rfl) hj
  · change g ⟨1, by decide⟩ = 0
    linarith
  · exact h1
  · exact h2

/-- The perturbed $3$-simplex $(0, e_0, e_1, e_0 + e_2)$ in $\mathbb{R}^3$. -/
@[expose] noncomputable def nonOrthocentricSimplex3 : Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨nonOrthocentricVertices3, affineIndependent_nonOrthocentricVertices3⟩

/-- Definitional unfolding of `Affine.Simplex.nonOrthocentricSimplex3`. -/
theorem nonOrthocentricSimplex3_def :
    nonOrthocentricSimplex3 =
      ⟨nonOrthocentricVertices3, affineIndependent_nonOrthocentricVertices3⟩ :=
  rfl

/-- The perturbed $3$-simplex $(0, e_0, e_1, e_0 + e_2)$ in $\mathbb{R}^3$ is not orthocentric,
since the opposite edges $p_3 - p_0 = e_0 + e_2$ and $p_1 - p_2 = e_0 - e_1$ have inner product $1$.
-/
theorem not_isOrthocentric_nonOrthocentricSimplex3 :
    ¬ nonOrthocentricSimplex3.IsOrthocentric := by
  intro hs
  have h0 := hs.inner_vsub_eq_zero (i := 3) (j := 0) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hval : ⟪nonOrthocentricSimplex3.points 3 -ᵥ nonOrthocentricSimplex3.points 0,
      nonOrthocentricSimplex3.points 1 -ᵥ nonOrthocentricSimplex3.points 2⟫ = 1 := by
    simp [nonOrthocentricSimplex3_def, nonOrthocentricVertices3_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  linarith

/-- Non-vacuity and non-tautology witness on $\mathbb{R}^3$: there exist both an orthocentric and
a non-orthocentric $3$-simplex. -/
theorem exists_isOrthocentric_and_not_isOrthocentric_fin_three :
    (∃ s : Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3, s.IsOrthocentric) ∧
      (∃ s : Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3, ¬ s.IsOrthocentric) :=
  ⟨⟨orthocentricCornerSimplex3, isOrthocentric_orthocentricCornerSimplex3⟩,
   ⟨nonOrthocentricSimplex3, not_isOrthocentric_nonOrthocentricSimplex3⟩⟩

end Witnesses

end Simplex

end Basic

end Affine
