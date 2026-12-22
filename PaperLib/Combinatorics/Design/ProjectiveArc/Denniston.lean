module

public import PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc
public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti
import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Denniston's Construction of Maximal Projective Arcs in Characteristic `2`

This module formalizes Denniston's (1969) explicit construction of maximal planar projective arcs
in Desarguesian projective planes `PG(2, q) = ℙ F (Fin 3 → F)` over finite fields `F` of
characteristic `2`:

1. **Projective embedding of Denniston's quadratic-form preimage**:
   given an element `θ : F` of absolute trace `1` over `𝔽₂` and an `𝔽₂`-linear subspace
   `A : Submodule (ZMod 2) F`, `PaperLib.Projectivization.dennistonProjectiveArc θ A` embeds the
   affine lift
   `FiniteFieldIncidence.dennistonLift θ A = {v : Fin 3 → F | v 2 = 1 ∧ R_θ(v 0, v 1) ∈ A}` into
   `ℙ F (Fin 3 → F)` via `v ↦ Projectivization.mk F v _`. Because `v 2 = 1` fixes the homogeneous
   representative, this map defines a canonical bijection `dennistonLiftEquivProjectiveArc θ A`
   onto `dennistonProjectiveArc θ A` of cardinality `(Nat.card A - 1) * q + Nat.card A`.
2. **Two-intersection line geometry and maximal-arc theorem**:
   every projective line `H` of `ℙ F (Fin 3 → F)` meets `dennistonProjectiveArc θ A` in either `0`
   or `Nat.card A` points (`ncard_dennistonProjectiveArc_inter_hyperplane_mem`), with the line at
   infinity `v 2 = 0` forming an explicit external line
   (`exists_isExternalHyperplane_dennistonProjectiveArc`). Consequently, whenever
   `Nat.card A = s + 2`, `dennistonProjectiveArc θ A` is a complete maximal
   `((s + 1) * (q + 1) + 1, s + 2)`-arc (`isMaximalProjectiveArc_dennistonProjectiveArc`), and its
   secant and external line counts are determined explicitly.
3. **Algebra-free existence theorem and `m^s(3, q)` evaluation**:
   over any finite field `F` with `Nat.card F = 2 ^ h`, whenever `0 < s ≤ Nat.card F - 2` and
   `s + 2 = 2 ^ e`, there exists a maximal projective arc of defect `s` in `ℙ F (Fin 3 → F)`
   (`exists_isMaximalProjectiveArc_fin_three_of_pow_two`), pinning
   `maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1`
   (`maxProjectiveArcSize_eq_of_pow_two`).
4. **Concrete non-trivial witness over `𝔽₈`**:
   over `GaloisField 2 3` (`q = 8, s = 2`), Denniston's construction produces a genuine non-trivial
   maximal `(28, 4)`-arc (`exists_isMaximalProjectiveArc_galoisField_two_three`) and proves
   `maxProjectiveArcSize (GaloisField 2 3) 3 2 = 28`
   (`maxProjectiveArcSize_galoisField_two_three_two`).

## Main definitions

* `PaperLib.Projectivization.dennistonProjectiveArc`: projective Denniston point set in
  `ℙ F (Fin 3 → F)`.
* `PaperLib.Projectivization.dennistonLiftEquivProjectiveArc`: canonical bijection between the
  affine lift `FiniteFieldIncidence.dennistonLift θ A` and `dennistonProjectiveArc θ A`.

## Main results

* `PaperLib.Projectivization.ncard_dennistonProjectiveArc`,
  `PaperLib.Projectivization.ncard_dennistonProjectiveArc_inter_subspace`,
  `PaperLib.Projectivization.ncard_dennistonProjectiveArc_inter_hyperplane_mem`,
  `PaperLib.Projectivization.exists_isExternalHyperplane_dennistonProjectiveArc`: cardinality,
  `{0, Nat.card A}` two-intersection property, and external line at infinity.
* `PaperLib.Projectivization.isMaximalProjectiveArc_dennistonProjectiveArc`,
  `PaperLib.Projectivization.isCompleteProjectiveArc_dennistonProjectiveArc`,
  `PaperLib.Projectivization.ncard_tangents_of_isMaximalProjectiveArc_fin_three`,
  `PaperLib.Projectivization.ncard_secants_of_isMaximalProjectiveArc_fin_three`: Denniston's
  maximal-arc theorem, completeness, and planar maximal-arc line counts.
* `PaperLib.Projectivization.exists_isMaximalProjectiveArc_fin_three_of_pow_two`,
  `PaperLib.Projectivization.maxProjectiveArcSize_eq_of_pow_two`: algebra-free existence and
  extremal size formula when `s + 2 = 2 ^ e` and `Nat.card F = 2 ^ h`.
* `PaperLib.Projectivization.exists_isMaximalProjectiveArc_galoisField_two_three`,
  `PaperLib.Projectivization.maxProjectiveArcSize_galoisField_two_three_two`: concrete `(28, 4)`-arc
  witness in `PG(2, 8)`.

## References

* R. H. F. Denniston, *Some maximal arcs in finite projective planes*, J. Combin. Theory **6**
  (1969), 317–319, `doi:10.1016/s0021-9800(69)80095-5`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* S. Ball, *Finite Geometry and Combinatorial Applications*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316257449`.
* J. A. Thas, *Construction of maximal arcs and partial geometries*, Geom. Dedicata **3** (1974),
  61–64, `doi:10.1007/bf00181361`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

private lemma ne_zero_of_mem_dennistonLift {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {θ : F} {A : Submodule (ZMod 2) F} {v : Fin 3 → F}
    (hv : v ∈ FiniteFieldIncidence.dennistonLift θ A) : v ≠ 0 := by
  intro h0
  have hv2 : v 2 = 1 := (FiniteFieldIncidence.mem_dennistonLift_iff θ A v).mp hv |>.1
  rw [h0] at hv2
  exact zero_ne_one hv2

private lemma eq_of_mem_dennistonLift_of_mk_eq {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {θ : F} {A : Submodule (ZMod 2) F} {u v : Fin 3 → F}
    (hu : u ∈ FiniteFieldIncidence.dennistonLift θ A)
    (hv : v ∈ FiniteFieldIncidence.dennistonLift θ A)
    {hu0 : u ≠ 0} {hv0 : v ≠ 0} (hmk : mk F u hu0 = mk F v hv0) : u = v := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F u v hu0 hv0).mp hmk
  have hu2 : u 2 = 1 := (FiniteFieldIncidence.mem_dennistonLift_iff θ A u).mp hu |>.1
  have hv2 : v 2 = 1 := (FiniteFieldIncidence.mem_dennistonLift_iff θ A v).mp hv |>.1
  have hc2 : c * v 2 = u 2 := congrFun hc 2
  rw [hu2, hv2, mul_one] at hc2
  rw [hc2, one_smul] at hc
  exact hc.symm

private lemma finite_subspace_fin_three (F : Type*) [Field F] [Finite F] :
    Finite (Projectivization.Subspace F (Fin 3 → F)) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Projectivization.Subspace F (Fin 3 → F) →
    Set (ℙ F (Fin 3 → F)))
    SetLike.coe_injective

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = {x : α | P x}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

section DennistonDefinition

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The **Denniston projective arc** in `ℙ F (Fin 3 → F)` associated to `θ : F` and an
`𝔽₂`-subspace `A : Submodule (ZMod 2) F`, defined as the projective image of the affine lift
`FiniteFieldIncidence.dennistonLift θ A` in the coordinate chart `v 2 = 1`. -/
def dennistonProjectiveArc (θ : F) (A : Submodule (ZMod 2) F) : Set (ℙ F (Fin 3 → F)) :=
  {P : ℙ F (Fin 3 → F) | ∃ v ∈ FiniteFieldIncidence.dennistonLift θ A, ∃ hv : v ≠ 0,
    Projectivization.mk F v hv = P}

theorem dennistonProjectiveArc_def (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonProjectiveArc θ A =
      {P : ℙ F (Fin 3 → F) | ∃ v ∈ FiniteFieldIncidence.dennistonLift θ A, ∃ hv : v ≠ 0,
        Projectivization.mk F v hv = P} := by rfl

@[grind =]
theorem mem_dennistonProjectiveArc_iff {θ : F} {A : Submodule (ZMod 2) F}
    {P : ℙ F (Fin 3 → F)} :
    P ∈ dennistonProjectiveArc θ A ↔
      ∃ v ∈ FiniteFieldIncidence.dennistonLift θ A, ∃ hv : v ≠ 0,
        Projectivization.mk F v hv = P := by rfl

/-- A vector `v` in the chart `v 2 = 1` represents a point of `dennistonProjectiveArc θ A` if and
only if `v ∈ FiniteFieldIncidence.dennistonLift θ A`. -/
theorem mk_mem_dennistonProjectiveArc_iff_of_two_eq_one {θ : F} {A : Submodule (ZMod 2) F}
    {v : Fin 3 → F} (hv : v ≠ 0) (hv2 : v 2 = 1) :
    mk F v hv ∈ dennistonProjectiveArc θ A ↔ v ∈ FiniteFieldIncidence.dennistonLift θ A := by
  constructor
  · rintro ⟨u, hu, hu0, hmk⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F u v hu0 hv).mp hmk
    have hu2 : u 2 = 1 := (FiniteFieldIncidence.mem_dennistonLift_iff θ A u).mp hu |>.1
    have hc2 : c * v 2 = u 2 := congrFun hc 2
    rw [hv2, hu2, mul_one] at hc2
    rw [hc2, one_smul] at hc
    rwa [hc]
  · intro hvA
    exact ⟨v, hvA, hv, rfl⟩

/-- Canonical bijection between the affine lift `FiniteFieldIncidence.dennistonLift θ A` and its
projective image `dennistonProjectiveArc θ A`. -/
noncomputable def dennistonLiftEquivProjectiveArc (θ : F) (A : Submodule (ZMod 2) F) :
    FiniteFieldIncidence.dennistonLift θ A ≃ dennistonProjectiveArc θ A := by
  exact Equiv.ofBijective
    (fun v ↦ ⟨mk F v.val (ne_zero_of_mem_dennistonLift v.property), v.val, v.property,
      ne_zero_of_mem_dennistonLift v.property, rfl⟩)
    ⟨fun u v huv ↦ Subtype.ext <|
        eq_of_mem_dennistonLift_of_mk_eq u.property v.property (Subtype.ext_iff.mp huv),
      fun ⟨_, w, hw, _, hmk⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext hmk⟩⟩

/-- Evaluation of `dennistonLiftEquivProjectiveArc θ A` as a homogeneous point `mk F v.1 hv`. -/
theorem coe_dennistonLiftEquivProjectiveArc_apply_mk (θ : F) (A : Submodule (ZMod 2) F)
    (v : FiniteFieldIncidence.dennistonLift θ A) (hv : v.val ≠ 0) :
    (dennistonLiftEquivProjectiveArc θ A v : ℙ F (Fin 3 → F)) = mk F v.val hv := by rfl

/-- For every projective subspace `L : Projectivization.Subspace F (Fin 3 → F)`, the intersection
cardinality `(dennistonProjectiveArc θ A ∩ L).ncard` equals the affine-lift intersection
cardinality `Nat.card (FiniteFieldIncidence.dennistonLift θ A ∩ L.submodule)`. -/
theorem ncard_dennistonProjectiveArc_inter_subspace (θ : F) (A : Submodule (ZMod 2) F)
    (L : Projectivization.Subspace F (Fin 3 → F)) :
    (dennistonProjectiveArc θ A ∩ (L : Set (ℙ F (Fin 3 → F)))).ncard =
      Nat.card ((FiniteFieldIncidence.dennistonLift θ A ∩
        (L.submodule : Set (Fin 3 → F)) : Set (Fin 3 → F))) := by
  let f : (FiniteFieldIncidence.dennistonLift θ A ∩
      (L.submodule : Set (Fin 3 → F)) : Set (Fin 3 → F)) →
      (dennistonProjectiveArc θ A ∩ (L : Set (ℙ F (Fin 3 → F))) : Set (ℙ F (Fin 3 → F))) :=
    fun v ↦
      ⟨mk F v.val (ne_zero_of_mem_dennistonLift v.property.1),
        ⟨v.val, v.property.1, ne_zero_of_mem_dennistonLift v.property.1, rfl⟩,
        (Subspace.mem_submodule_iff L (ne_zero_of_mem_dennistonLift v.property.1)).mp v.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (eq_of_mem_dennistonLift_of_mk_eq u.property.1 v.property.1
          (Subtype.ext_iff.mp huv))
    · rintro ⟨P, ⟨w, hwA, hw0, rfl⟩, hPL⟩
      have hwL : w ∈ L.submodule := (Subspace.mem_submodule_iff L hw0).mpr hPL
      exact ⟨⟨w, hwA, hwL⟩, Subtype.ext rfl⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- The coordinate hyperplane `v 2 = 0` at infinity is an external hyperplane to
`dennistonProjectiveArc θ A` for every `θ` and `A`. -/
theorem exists_isExternalHyperplane_dennistonProjectiveArc (θ : F) (A : Submodule (ZMod 2) F) :
    ∃ H : Projectivization.Subspace F (Fin 3 →
      F), IsExternalHyperplane (dennistonProjectiveArc θ A) H := by
  let W : Submodule F (Fin 3 → F) :=
    LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) 2)
  have hsurj : Function.Surjective (LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) 2) :=
    fun c ↦ ⟨![0, 0, c], rfl⟩
  have hWdim : Module.finrank F W + 1 = Module.finrank F (Fin 3 → F) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) 2)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
    change 1 + Module.finrank F W = Module.finrank F (Fin 3 → F) at h
    omega
  refine ⟨W.projectivization, ?_⟩
  rw [isExternalHyperplane_iff, isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply]
  refine ⟨hWdim, ?_⟩
  have hempty : dennistonProjectiveArc θ A ∩
      (W.projectivization : Set (ℙ F (Fin 3 → F))) = ∅ := by
    ext P
    simp only [Set.mem_inter_iff, mem_dennistonProjectiveArc_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨v, hvA, hv0, rfl⟩ hPW
    have hvW : v ∈ W := by
      have hmem := (Subspace.mem_submodule_iff W.projectivization hv0).mpr hPW
      rwa [Subspace.submodule.apply_symm_apply] at hmem
    have hv2_zero : v 2 = 0 := LinearMap.mem_ker.mp hvW
    have hv2_one : v 2 = 1 := (FiniteFieldIncidence.mem_dennistonLift_iff θ A v).mp hvA |>.1
    exact zero_ne_one (hv2_zero.symm.trans hv2_one)
  rw [hempty, Set.ncard_empty]

end DennistonDefinition

section DennistonMaximalArc

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- Cardinality of `dennistonProjectiveArc θ A` when `Algebra.trace (ZMod 2) F θ = 1`:
`(dennistonProjectiveArc θ A).ncard = (Nat.card A - 1) * Nat.card F + Nat.card A`. -/
theorem ncard_dennistonProjectiveArc {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1)
    (A : Submodule (ZMod 2) F) :
    (dennistonProjectiveArc θ A).ncard = (Nat.card A - 1) * Nat.card F + Nat.card A := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (dennistonLiftEquivProjectiveArc θ A),
    FiniteFieldIncidence.natCard_dennistonLift hθ A]

/-- **Denniston's two-intersection property (1969)**: every hyperplane (line) `H` of
`ℙ F (Fin 3 → F)` meets `dennistonProjectiveArc θ A` (`Algebra.trace (ZMod 2) F θ = 1`) in either
`0` or `Nat.card A` points. -/
theorem ncard_dennistonProjectiveArc_inter_hyperplane_mem {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    {H : Projectivization.Subspace F (Fin 3 → F)} (hH : IsProjectiveHyperplane H) :
    (dennistonProjectiveArc θ A ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard ∈
      ({0, Nat.card A} : Set ℕ) := by
  have hdim : Module.finrank F H.submodule = 2 := by
    have h := isProjectiveHyperplane_iff.mp hH
    rw [Module.finrank_fin_fun] at h
    omega
  rw [ncard_dennistonProjectiveArc_inter_subspace]
  exact FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_two hθ A
    H.submodule hdim

/-- **Denniston's maximal arc theorem (1969)**: over a finite field `F` of characteristic `2`
(equipped with `[Algebra (ZMod 2) F]`), if `Algebra.trace (ZMod 2) F θ = 1` and `A` is an
`𝔽₂`-subspace of `F` with `Nat.card A = s + 2`, then `dennistonProjectiveArc θ A` is a maximal
projective arc of defect `s` in `ℙ F (Fin 3 → F)`. -/
theorem isMaximalProjectiveArc_dennistonProjectiveArc {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) {A : Submodule (ZMod 2) F} {s : ℕ}
    (hA : Nat.card A = s + 2) :
    IsMaximalProjectiveArc F (dennistonProjectiveArc θ A) s := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [isMaximalProjectiveArc_iff, isProjectiveArc_iff,
    show (s + 1) * (Nat.card F + 1) + 3 - 2 = (s + 1) * (Nat.card F + 1) + 1 by omega,
    show 3 + s - 1 = s + 2 by omega]
  refine ⟨by rw [Module.finrank_fin_fun]; omega, by nlinarith, ?_, ?_, ?_⟩
  · rw [ncard_dennistonProjectiveArc hθ A, hA, show s + 2 - 1 = s + 1 by omega]
    ring
  · intro H hH
    have hmem := ncard_dennistonProjectiveArc_inter_hyperplane_mem hθ A hH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | hs
    · omega
    · omega
  · let v₀ : Fin 3 → F := ![0, 0, 1]
    have hv₀A : v₀ ∈ FiniteFieldIncidence.dennistonLift θ A := by
      rw [FiniteFieldIncidence.mem_dennistonLift_iff]
      refine ⟨rfl, ?_⟩
      change FiniteFieldIncidence.dennistonQuadForm θ (0 : F × F) ∈ A
      rw [FiniteFieldIncidence.dennistonQuadForm_zero]
      exact A.zero_mem
    have hv₀ : v₀ ≠ 0 := ne_zero_of_mem_dennistonLift hv₀A
    let P₀ : ℙ F (Fin 3 → F) := mk F v₀ hv₀
    have hP₀K : P₀ ∈ dennistonProjectiveArc θ A := ⟨v₀, hv₀A, hv₀, rfl⟩
    have hlt : Module.finrank F P₀.submodule.projectivization.submodule <
        Module.finrank F (Fin 3 → F) := by
      rw [Subspace.submodule.apply_symm_apply, P₀.finrank_submodule, Module.finrank_fin_fun]
      omega
    obtain ⟨H, hLH, hH⟩ := exists_hyperplane_le_of_finrank_lt hlt
    have hP₀H : P₀ ∈ H :=
      hLH ((Submodule.mem_projectivization_iff_submodule_le P₀.submodule P₀).mpr le_rfl)
    have hpos : 0 < (dennistonProjectiveArc θ A ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨P₀, hP₀K, hP₀H⟩
    have hmem := ncard_dennistonProjectiveArc_inter_hyperplane_mem hθ A hH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    refine ⟨H, hH, ?_⟩
    rcases hmem with h0 | hs
    · omega
    · exact hs.trans hA

/-- Every Denniston maximal arc `dennistonProjectiveArc θ A` (`Nat.card A = s + 2`) is complete. -/
theorem isCompleteProjectiveArc_dennistonProjectiveArc {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) {A : Submodule (ZMod 2) F} {s : ℕ}
    (hA : Nat.card A = s + 2) :
    IsCompleteProjectiveArc (dennistonProjectiveArc θ A) (s + 2) := by
  have hcomp := (isMaximalProjectiveArc_dennistonProjectiveArc hθ hA).isComplete (by omega : 2 ≤ 3)
  rwa [show 3 + s - 1 = s + 2 by omega] at hcomp

end DennistonMaximalArc

section MaximalPlanarLineCounts

variable {F : Type*} [Field F] [Finite F]

/-- A maximal arc `K` of defect `s` in `ℙ F (Fin 3 → F)` has zero tangent lines. -/
theorem ncard_tangents_of_isMaximalProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hK : IsMaximalProjectiveArc F K s) :
    {H : Projectivization.Subspace F (Fin 3 → F) | IsTangentHyperplane K (s + 2) H}.ncard = 0 := by
  have hempty : {H : Projectivization.Subspace F (Fin 3 →
    F) | IsTangentHyperplane K (s + 2) H} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, isTangentHyperplane_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hH hpos hlt
    rcases ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hH with h0 | hs
    · omega
    · omega
  rw [hempty, Set.ncard_empty]

/-- For every maximal arc `K` of defect `s` in `ℙ F (Fin 3 → F)`, the number of secant lines
satisfies
`(s + 2) * {H | IsSecantHyperplane K (s + 2) H}.ncard = ((s + 1) * (q + 1) + 1) * (q + 1)`. -/
theorem ncard_secants_of_isMaximalProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hK : IsMaximalProjectiveArc F K s) :
    (s + 2) * {H : Projectivization.Subspace F (Fin 3 → F) | IsSecantHyperplane K (s + 2) H}.ncard =
      ((s + 1) * (Nat.card F + 1) + 1) * (Nat.card F + 1) := by
  classical
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hfin_sub : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace_fin_three F
  let instSub : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
  let hyps := Finset.univ.filter (IsProjectiveHyperplane (F := F) (V := Fin 3 → F))
  have hsum := sum_hyperplanes_inter_ncard K hyps (fun H ↦ by simp [hyps])
  have hrange : (∑ i ∈ Finset.range (3 - 1), Nat.card F ^ i) = Nat.card F + 1 := by
    simp [Finset.sum_range_succ]
    ring
  have hK_card : K.ncard = (s + 1) * (Nat.card F + 1) + 1 := by
    have := hK_iff.2.2.1
    omega
  rw [hrange, hK_card] at hsum
  have hterm : ∀ H ∈ hyps, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard =
      if IsSecantHyperplane K (s + 2) H then s + 2 else 0 := fun H hH ↦ by
    have hH' : IsProjectiveHyperplane H := (Finset.mem_filter.mp hH).2
    rcases ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hH' with h0 | hs
    · have hnot : ¬ IsSecantHyperplane K (s + 2) H := by
        rw [isSecantHyperplane_iff]
        omega
      rw [ite_eq_right hnot, h0]
    · have hsec : IsSecantHyperplane K (s + 2) H := by
        rw [isSecantHyperplane_iff]
        exact ⟨hH', hs⟩
      rw [ite_eq_left hsec, hs]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    mul_comm] at hsum
  have hfilt : (hyps.filter (IsSecantHyperplane K (s + 2))).card =
      {H : Projectivization.Subspace F (Fin 3 → F) | IsSecantHyperplane K (s + 2) H}.ncard := by
    rw [← card_filter_eq_ncard]
    congr 1
    ext H
    simp only [hyps, Finset.mem_filter, Finset.mem_univ, true_and, isSecantHyperplane_iff]
    tauto
  rwa [hfilt] at hsum

end MaximalPlanarLineCounts

section PowTwoExistence

/-- **Denniston's existence theorem (algebra-free form)**: in `ℙ F (Fin 3 → F)` over any finite
field `F` of order `Nat.card F = 2 ^ h`, for every `s` with `0 < s ≤ Nat.card F - 2` and
`s + 2 = 2 ^ e`, there exists a maximal projective arc `K` of defect parameter `s`. -/
theorem exists_isMaximalProjectiveArc_fin_three_of_pow_two {F : Type*} [Field F] [Finite F]
    {s e h : ℕ} (hs_pos : 0 < s) (hs_le : s ≤ Nat.card F - 2) (hs_pow : s + 2 = 2 ^ e)
    (hq_pow : Nat.card F = 2 ^ h) :
    ∃ K : Set (ℙ F (Fin 3 → F)), IsMaximalProjectiveArc F K s := by
  let instFin : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : (ringChar F) ^ (n : ℕ) = 2 ^ h := by
    rw [← hcard, ← Nat.card_eq_fintype_card, hq_pow]
  have hdvd_pow : ringChar F ∣ 2 ^ h := by
    rw [← hcard']
    exact dvd_pow_self (ringChar F) n.ne_zero
  have hchar_eq : ringChar F = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd_pow)
  have hchar : CharP F 2 := ringChar.of_eq hchar_eq
  let instAlg : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfinrank : Module.finrank (ZMod 2) F = h := by
    have hmod := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [Nat.card_zmod, hq_pow] at hmod
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hmod).symm
  have hs_le_q : s + 2 ≤ Nat.card F := by omega
  have he_le : e ≤ Module.finrank (ZMod 2) F := by
    rw [hfinrank]
    have hpow_le : 2 ^ e ≤ 2 ^ h := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  obtain ⟨θ, hθ⟩ := FiniteFieldIncidence.exists_trace_eq_one_zmod_two F
  obtain ⟨A, -, hA_card⟩ := FiniteFieldIncidence.exists_zmod_two_submodule_finrank (F := F) he_le
  exact ⟨dennistonProjectiveArc θ A,
    isMaximalProjectiveArc_dennistonProjectiveArc hθ (hA_card.trans hs_pow.symm)⟩

/-- In `ℙ F (Fin 3 → F)` over a finite field `F` with `Nat.card F = 2 ^ h`, for every `s` with
`0 < s ≤ Nat.card F - 2` and `s + 2 = 2 ^ e`, Denniston's maximal arc construction establishes
`maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1`. -/
theorem maxProjectiveArcSize_eq_of_pow_two {F : Type*} [Field F] [Finite F]
    {s e h : ℕ} (hs_pos : 0 < s) (hs_le : s ≤ Nat.card F - 2) (hs_pow : s + 2 = 2 ^ e)
    (hq_pow : Nat.card F = 2 ^ h) :
    maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1 := by
  obtain ⟨K, hK⟩ := exists_isMaximalProjectiveArc_fin_three_of_pow_two hs_pos hs_le hs_pow hq_pow
  have heq := hK.maxProjectiveArcSize_eq (by omega : 2 ≤ 3)
  omega

private lemma natCard_galoisField_two_three : Nat.card (GaloisField 2 3) = 8 :=
  GaloisField.card 2 3 (by decide : 3 ≠ 0)

/-- Concrete non-trivial Denniston maximal arc witness in `PG(2, 8)`: over `GaloisField 2 3`
(`q = 8`), there exists a maximal `(28, 4)`-arc (`s = 2`, strictly between hyperovals `s = 0` and
affine-plane complements `s = 6`). -/
theorem exists_isMaximalProjectiveArc_galoisField_two_three :
    ∃ K : Set (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3)),
      IsMaximalProjectiveArc (GaloisField 2 3) K 2 := by
  have hq := natCard_galoisField_two_three
  exact exists_isMaximalProjectiveArc_fin_three_of_pow_two (F := GaloisField 2 3)
    (s := 2) (e := 2) (h := 3) (by decide) (by omega) (by decide) hq

/-- Over `GaloisField 2 3` (`q = 8`), the maximum size of a complete `(n, 4)`-arc in `PG(2, 8)`
(`s = 2`) equals `28`. -/
theorem maxProjectiveArcSize_galoisField_two_three_two :
    maxProjectiveArcSize (GaloisField 2 3) 3 2 = 28 := by
  have hq := natCard_galoisField_two_three
  have heq := maxProjectiveArcSize_eq_of_pow_two (F := GaloisField 2 3)
    (s := 2) (e := 2) (h := 3) (by decide) (by omega) (by decide) hq
  omega

end PowTwoExistence

end PaperLib.Projectivization
