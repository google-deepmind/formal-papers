/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Rank Flag Compression for Fredholm Groups

This module proves finite-rank flag compression for continuous cubes in the Fredholm group
`P.FredholmGroup` (`GL_P(E)`) relative to the cube boundary `Cube.boundary (Fin n)` under standard
Lean axioms, without assuming uniform operator-norm bounds `‖F.proj n‖ ≤ M` on the flag
projections:

1. **Hahn–Banach conjugation (Step A)**: Given a continuous cube `f : C(Fin n → I, P.FredholmGroup)`
   whose boundary values lie in `F.finiteGLSubgroup P N₀` (`GL(N₀)`) and whose offsets `f t - I`
   all have range contained in a fixed finite-dimensional subspace `Y₀`, we construct a small
   finite-rank perturbation `S ∈ P` (`‖S‖ < 1 / 2`) vanishing on `F.subspace N₀`, mapping into
   `F.compl N₀`, and moving `Y₀.map (1 - F.proj N₀)` into `F.subspace N` for some `N ≥ N₀`.
   Conjugating `f` by the continuous path `t ↦ I + t S` fixes the boundary pointwise and yields a
   homotopic cube `g₁` whose offsets have range in `F.subspace N`.
2. **Upper-triangular shear (Step B)**: Straight-line shearing of the offset `K₁(p)` to
   `K₁(p) ∘ P_N` preserves invertibility at every point `(s, p) ∈ I × I^n` (by block
   upper-triangular bijectivity and the bounded inverse theorem), fixes the boundary
   `GL(N₀) ≤ GL(N)` pointwise, and terminates at a cube `g` taking values in
   `F.finiteGLSubgroup P N` (`GL(N)`).

## Main declarations

* `PaperLib.ContinuousLinearMap.DeltaFlag.compress_finiteRank_cube_rel_boundary_deltaFlag`
* `PaperLib.ContinuousLinearMap.DeltaFlag.compress_finiteRank_cube_rel_boundary`

## References

* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*,
  Proc. Sympos. Pure Math. XV, Amer. Math. Soc. (1970), 45–94.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology 3 (1965), 271–279.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open _root_.ContinuousLinearMap
open _root_.ContinuousLinearMap.DeltaFlag
open scoped ContinuousMap InnerProductSpace unitInterval

namespace PaperLib.ContinuousLinearMap.DeltaFlag

section ContinuityHelpers

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma continuous_fredholmGroup_mul [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) :
    Continuous (fun p : P.FredholmGroup × P.FredholmGroup ↦ p.1 * p.2) := by
  rw [(NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset P).isInducing.continuous_iff]
  have hcomp :
      NormedPerturbationClass.FredholmGroup.toOffset ∘
          (fun p : P.FredholmGroup × P.FredholmGroup ↦ p.1 * p.2) =
        fun p ↦ p.1.toOffset + p.2.toOffset + p.1.toOffset * p.2.toOffset := by
    funext p
    exact NormedPerturbationClass.FredholmGroup.toOffset_mul p.1 p.2
  rw [hcomp]
  have h1 : Continuous (fun p : P.FredholmGroup × P.FredholmGroup ↦ p.1.toOffset) :=
    (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp continuous_fst
  have h2 : Continuous (fun p : P.FredholmGroup × P.FredholmGroup ↦ p.2.toOffset) :=
    (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp continuous_snd
  exact (h1.add h2).add (h1.mul h2)

private lemma continuous_fredholmGroup_ofOffset [CompleteSpace E] {X : Type*}
    [TopologicalSpace X] (P : NormedPerturbationClass 𝕜 E) {K : X → P.Carrier}
    (hK : Continuous K) (hU : ∀ x, K x ∈ P.openUnitOffset) :
    Continuous (fun x ↦ NormedPerturbationClass.FredholmGroup.ofOffset ⟨K x, hU x⟩) := by
  rw [(NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset P).isInducing.continuous_iff]
  have hcomp :
      NormedPerturbationClass.FredholmGroup.toOffset ∘
          (fun x ↦ NormedPerturbationClass.FredholmGroup.ofOffset ⟨K x, hU x⟩) = K := by
    funext x
    exact NormedPerturbationClass.FredholmGroup.toOffset_ofOffset ⟨K x, hU x⟩
  rw [hcomp]
  exact hK

private lemma continuous_compLeftL_const (P : NormedPerturbationClass 𝕜 E) (S : P.Carrier) :
    Continuous (fun A : E →L[𝕜] E ↦ P.compLeftL A S) := by
  let L : (E →L[𝕜] E) →L[𝕜] P.Carrier :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ P.compLeftL A S
        map_add' := fun A B ↦ by
          apply NormedPerturbationClass.Carrier.ext
          simp [_root_.ContinuousLinearMap.add_comp]
        map_smul' := fun c A ↦ by
          apply NormedPerturbationClass.Carrier.ext
          simp [_root_.ContinuousLinearMap.smul_comp] }
      (P.exists_bilateral_le.choose * ‖(1 : E →L[𝕜] E)‖ * ‖S‖)
      (fun A ↦ by
        have h := P.exists_bilateral_le.choose_spec.2 A (1 : E →L[𝕜] E) S.toSub
        simp only [NormedPerturbationClass.Carrier.toSub_coe] at h
        change ‖P.compLeftL A S‖ ≤ _
        rw [NormedPerturbationClass.Carrier.norm_def]
        calc P.classNorm (P.compLeftL A S).toSub
            = P.classNorm ⟨(A.comp S.toCLM).comp 1,
                P.comp_right_mem 1 (P.comp_left_mem A S.mem)⟩ := by
                  congr 1
                  ext v
                  simp
          _ ≤ P.exists_bilateral_le.choose * ‖A‖ * P.classNorm S.toSub *
                ‖(1 : E →L[𝕜] E)‖ := h
          _ = (P.exists_bilateral_le.choose * ‖(1 : E →L[𝕜] E)‖ * ‖S‖) * ‖A‖ := by
                rw [NormedPerturbationClass.Carrier.norm_def]
                ring)
  exact L.continuous

private lemma smul_mem_openUnitOffset_of_norm_lt_half [CompleteSpace E]
    {P : NormedPerturbationClass 𝕜 E} {S : P.Carrier} (hS : ‖S.toCLM‖ < 1 / 2) (t : I) :
    ((t : ℝ) : 𝕜) • S ∈ P.openUnitOffset := by
  rw [NormedPerturbationClass.mem_openUnitOffset_iff]
  have hlt : ‖-P.inclL (((t : ℝ) : 𝕜) • S)‖ < 1 := by
    rw [norm_neg, NormedPerturbationClass.inclL_apply,
      NormedPerturbationClass.Carrier.toCLM_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg t.property.1]
    calc (t : ℝ) * ‖S.toCLM‖ ≤ 1 * ‖S.toCLM‖ :=
        mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
      _ = ‖S.toCLM‖ := one_mul _
      _ < 1 / 2 := hS
      _ < 1 := by norm_num
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt

private def smallConjugatorPath [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (S : P.Carrier) (hS : ‖S.toCLM‖ < 1 / 2) : C(I, P.FredholmGroup) where
  toFun t := NormedPerturbationClass.FredholmGroup.ofOffset
    ⟨((t : ℝ) : 𝕜) • S, smul_mem_openUnitOffset_of_norm_lt_half hS t⟩
  continuous_toFun := continuous_fredholmGroup_ofOffset P
    (Continuous.smul (f := fun t : I ↦ ((t : ℝ) : 𝕜)) (g := fun _ : I ↦ S)
      (RCLike.continuous_ofReal.comp continuous_subtypeVal) continuous_const)
    (smul_mem_openUnitOffset_of_norm_lt_half hS)

private lemma smallConjugatorPath_zero [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (S : P.Carrier) (hS : ‖S.toCLM‖ < 1 / 2) :
    smallConjugatorPath P S hS 0 = 1 := by
  apply NormedPerturbationClass.FredholmGroup.toOffset_injective
  simp [smallConjugatorPath]

private lemma smallConjugatorPath_toUnit [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (S : P.Carrier) (hS : ‖S.toCLM‖ < 1 / 2) (t : I) :
    ((smallConjugatorPath P S hS t).toUnit : E →L[𝕜] E) = 1 + ((t : ℝ) : 𝕜) • S.toCLM := by
  simp [smallConjugatorPath]

private lemma continuous_smallConjugatorPath_inv [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (S : P.Carrier) (hS : ‖S.toCLM‖ < 1 / 2) :
    Continuous (fun t : I ↦ (smallConjugatorPath P S hS t)⁻¹) := by
  let u := smallConjugatorPath P S hS
  rw [(NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset P).isInducing.continuous_iff]
  have hformula :
      NormedPerturbationClass.FredholmGroup.toOffset ∘ (fun t : I ↦ (u t)⁻¹) =
        fun t : I ↦
          -(((t : ℝ) : 𝕜) • P.compLeftL (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) S) := by
    funext t
    apply NormedPerturbationClass.Carrier.ext
    dsimp only [Function.comp_apply]
    rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset,
      NormedPerturbationClass.FredholmGroup.toUnit_inv,
      NormedPerturbationClass.Carrier.toCLM_neg,
      NormedPerturbationClass.Carrier.toCLM_smul,
      NormedPerturbationClass.toCLM_compLeftL]
    have hmul : (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp ((u t).toUnit : E →L[𝕜] E) =
        1 := by
      change ((u t).toUnit⁻¹ * (u t).toUnit : (E →L[𝕜] E)ˣ).val = 1
      rw [inv_mul_cancel, Units.val_one]
    have hval : ((u t).toUnit : E →L[𝕜] E) = 1 + ((t : ℝ) : 𝕜) • S.toCLM :=
      smallConjugatorPath_toUnit P S hS t
    rw [hval, _root_.ContinuousLinearMap.comp_add, _root_.ContinuousLinearMap.one_def,
      _root_.ContinuousLinearMap.comp_id, ← _root_.ContinuousLinearMap.one_def,
      _root_.ContinuousLinearMap.comp_smul] at hmul
    have heq : (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 =
        -(((t : ℝ) : 𝕜) • (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp S.toCLM) := by
      rw [sub_eq_iff_eq_add]
      calc (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E)
          = ((((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) +
              ((t : ℝ) : 𝕜) • (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp S.toCLM) -
              ((t : ℝ) : 𝕜) • (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp S.toCLM := by
                abel
        _ = 1 - ((t : ℝ) : 𝕜) •
              (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp S.toCLM := by rw [hmul]
        _ = -(((t : ℝ) : 𝕜) •
              (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp S.toCLM) + 1 := by abel
    exact heq
  rw [hformula]
  have hUnit : Continuous (fun t : I ↦ (u t).toUnit) := by
    rw [Units.isOpenEmbedding_val.isInducing.continuous_iff]
    have hval : (Units.val ∘ fun t : I ↦ (u t).toUnit) =
        fun t : I ↦ 1 + ((t : ℝ) : 𝕜) • S.toCLM := by
      funext t
      exact smallConjugatorPath_toUnit P S hS t
    rw [hval]
    exact Continuous.add continuous_const
      (Continuous.smul (f := fun t : I ↦ ((t : ℝ) : 𝕜)) (g := fun _ : I ↦ S.toCLM)
        (RCLike.continuous_ofReal.comp continuous_subtypeVal) continuous_const)
  have hUnitInv : Continuous (fun t : I ↦ (((u t).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E)) :=
    Units.continuous_val.comp (continuous_inv.comp hUnit)
  have ht : Continuous (fun t : I ↦ ((t : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp continuous_subtypeVal
  exact (ht.smul ((continuous_compLeftL_const P S).comp hUnitInv)).neg

end ContinuityHelpers

section StepA

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_hahnBanach_perturbation
    {Δ : ℕ+ → ℕ} (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) (Y₀ : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 Y₀] :
    ∃ N : ℕ+, N₀ ≤ N ∧ ∃ S : E →L[𝕜] E,
      (S : E →ₗ[𝕜] E).HasFiniteRange ∧
      ‖S‖ < 1 / 2 ∧
      (∀ x ∈ F.subspace N₀, S x = 0) ∧
      (∀ v : E, S v ∈ F.compl N₀) ∧
      (∀ y ∈ Y₀, y + S y ∈ F.subspace N) := by
  classical
  let Q₀ : E →L[𝕜] E := _root_.ContinuousLinearMap.id 𝕜 E - F.proj N₀
  let Z₀ : Submodule 𝕜 E := Y₀.map Q₀.toLinearMap
  have hZ₀_fin : FiniteDimensional 𝕜 Z₀ := Module.Finite.map Y₀ Q₀.toLinearMap
  have hZ₀_compl : Z₀ ≤ F.compl N₀ := by
    rintro _ ⟨y, _, rfl⟩
    exact F.sub_proj_mem_compl N₀ y
  let r : ℕ := Module.finrank 𝕜 Z₀
  let b : Module.Basis (Fin r) 𝕜 Z₀ := Module.finBasis 𝕜 Z₀
  let z : Fin r → E := fun j ↦ (b j : E)
  have hz_compl : ∀ j : Fin r, z j ∈ F.compl N₀ := fun j ↦ hZ₀_compl (b j).property
  have hφ_ex : ∀ i : Fin r, ∃ φ : StrongDual 𝕜 E,
      (∀ x ∈ F.subspace N₀, φ x = 0) ∧
      (∀ j : Fin r, φ (z j) = if i = j then 1 else 0) := by
    intro i
    let ψ : StrongDual 𝕜 Z₀ := (b.coord i).toContinuousLinearMap
    obtain ⟨η, hη, -⟩ := exists_extension_norm_eq Z₀ ψ
    refine ⟨η.comp Q₀, fun x hx ↦ ?_, fun j ↦ ?_⟩
    · have hQx : Q₀ x = 0 := by
        change x - F.proj N₀ x = 0
        rw [F.proj_apply_mem N₀ hx, sub_self]
      simp [hQx]
    · have hQz : Q₀ (z j) = z j := by
        change z j - F.proj N₀ (z j) = z j
        rw [F.proj_apply_compl N₀ (hz_compl j), sub_zero]
      rw [_root_.ContinuousLinearMap.comp_apply, hQz]
      have hηj := hη (b j)
      simpa [ψ, z, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        eq_comm] using hηj
  choose φ hφ_sub hφ_z using hφ_ex
  let ε : ℝ := (2 * (∑ j : Fin r, ‖φ j‖ + 1))⁻¹
  have hε_pos : 0 < ε := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin r, ‖φ j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    dsimp [ε]
    positivity
  have hε_bound : (∑ j : Fin r, ‖φ j‖) * ε < 1 / 2 := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin r, ‖φ j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    have hden_pos : 0 < 2 * (∑ j : Fin r, ‖φ j‖ + 1) := by positivity
    dsimp [ε]
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let δ : ℝ := ε / (‖Q₀‖ + 1)
  have hδ_pos : 0 < δ := by
    have hQ₀_pos : 0 < ‖Q₀‖ + 1 := by positivity
    exact div_pos hε_pos hQ₀_pos
  have hw'_ex : ∀ j : Fin r, ∃ (Nj : ℕ+) (w' : E),
      w' ∈ F.subspace Nj ∧ ‖w' - z j‖ < δ := by
    intro j
    obtain ⟨w', hw', hdist⟩ := Metric.mem_closure_iff.1 (F.dense_iUnion (z j)) δ hδ_pos
    obtain ⟨Nj, hNj⟩ := Set.mem_iUnion.1 hw'
    refine ⟨Nj, w', hNj, ?_⟩
    rwa [dist_comm, dist_eq_norm] at hdist
  choose Nj w' hw'_mem hw'_dist using hw'_ex
  let Nmax : ℕ := max (N₀ : ℕ) (Finset.univ.sup fun j : Fin r ↦ (Nj j : ℕ))
  have hNmax_pos : 0 < Nmax := lt_of_lt_of_le N₀.pos (le_max_left _ _)
  let N : ℕ+ := ⟨Nmax, hNmax_pos⟩
  have hN₀ : N₀ ≤ N := (PNat.coe_le_coe N₀ N).1 (le_max_left _ _)
  have hNj_le : ∀ j : Fin r, Nj j ≤ N := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (Nj j : ℕ)) (Finset.mem_univ j)).trans (le_max_right _ _)
  let w : Fin r → E := fun j ↦ Q₀ (w' j)
  have hw_sub : ∀ j : Fin r, w j ∈ F.subspace N := fun j ↦ by
    have hw'_N : w' j ∈ F.subspace N := F.subspace_mono (hNj_le j) (hw'_mem j)
    have hproj_N : F.proj N₀ (w' j) ∈ F.subspace N :=
      F.subspace_mono hN₀ (F.proj_mem_subspace N₀ (w' j))
    exact (F.subspace N).sub_mem hw'_N hproj_N
  have hw_compl : ∀ j : Fin r, w j ∈ F.compl N₀ := fun j ↦
    F.sub_proj_mem_compl N₀ (w' j)
  have hw_dist : ∀ j : Fin r, ‖w j - z j‖ < ε := fun j ↦ by
    have hQz : Q₀ (z j) = z j := by
      change z j - F.proj N₀ (z j) = z j
      rw [F.proj_apply_compl N₀ (hz_compl j), sub_zero]
    have hdiff : w j - z j = Q₀ (w' j - z j) := by
      calc w j - z j = Q₀ (w' j) - Q₀ (z j) := by rw [hQz]
        _ = Q₀ (w' j - z j) := (Q₀.map_sub _ _).symm
    rw [hdiff]
    calc ‖Q₀ (w' j - z j)‖ ≤ ‖Q₀‖ * ‖w' j - z j‖ := Q₀.le_opNorm _
      _ ≤ (‖Q₀‖ + 1) * ‖w' j - z j‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖Q₀‖ + 1) * δ := mul_lt_mul_of_pos_left (hw'_dist j) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let S : E →L[𝕜] E := ∑ j : Fin r, (φ j).smulRight (w j - z j)
  have hS_apply : ∀ v : E, S v = ∑ j : Fin r, φ j v • (w j - z j) := fun v ↦ by
    dsimp only [S]
    simp only [sum_apply, _root_.ContinuousLinearMap.smulRight_apply]
  have hS_fin : (S : E →ₗ[𝕜] E).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    have hle : (S : E →ₗ[𝕜] E).range ≤
        Submodule.span 𝕜 (Set.range fun j : Fin r ↦ w j - z j) := by
      rintro _ ⟨v, rfl⟩
      change S v ∈ _
      rw [hS_apply v]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hfin_span :
        FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun j : Fin r ↦ w j - z j)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    exact (Module.Finite.iff_fg).1
      (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  have hS_norm : ‖S‖ < 1 / 2 := by
    have hsum1 : ‖S‖ ≤ ∑ j : Fin r, ‖(φ j).smulRight (w j - z j)‖ := norm_sum_le _ _
    have hsum2 : (∑ j : Fin r, ‖(φ j).smulRight (w j - z j)‖) ≤ ∑ j : Fin r, ‖φ j‖ * ε := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [_root_.ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (hw_dist j).le (norm_nonneg _)
    have hsum3 : (∑ j : Fin r, ‖φ j‖ * ε) = (∑ j : Fin r, ‖φ j‖) * ε :=
      (Finset.sum_mul _ _ _).symm
    exact (hsum1.trans hsum2).trans_lt (hsum3 ▸ hε_bound)
  have hS_sub : ∀ x ∈ F.subspace N₀, S x = 0 := fun x hx ↦ by
    rw [hS_apply x]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hφ_sub j x hx, zero_smul]
  have hS_compl : ∀ v : E, S v ∈ F.compl N₀ := fun v ↦ by
    rw [hS_apply v]
    exact Submodule.sum_mem _ fun j _ ↦
      (F.compl N₀).smul_mem _ ((F.compl N₀).sub_mem (hw_compl j) (hz_compl j))
  have hS_z : ∀ i : Fin r, z i + S (z i) = w i := fun i ↦ by
    have hSi : S (z i) = w i - z i := by
      rw [hS_apply (z i), Finset.sum_eq_single i]
      · rw [hφ_z i i, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), one_smul]
      · intro j _ hji
        rw [hφ_z j i, ite_eq_right_iff.2 (fun h ↦ absurd h hji), zero_smul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hSi]
    abel
  have hY₀_mem : ∀ y ∈ Y₀, y + S y ∈ F.subspace N := fun y hy ↦ by
    have hp : F.proj N₀ y ∈ F.subspace N₀ := F.proj_mem_subspace N₀ y
    have h1 : F.proj N₀ y + S (F.proj N₀ y) ∈ F.subspace N := by
      rw [hS_sub _ hp, add_zero]
      exact F.subspace_mono hN₀ hp
    have hQz : Q₀ y ∈ Z₀ := ⟨y, hy, rfl⟩
    let q : Z₀ := ⟨Q₀ y, hQz⟩
    have hQ_eq : Q₀ y = ∑ j : Fin r, (b.repr q j) • z j := by
      have hval : (q : E) = ((∑ j : Fin r, (b.repr q j) • b j : Z₀) : E) :=
        congrArg Subtype.val (b.sum_repr q).symm
      rw [Submodule.coe_sum] at hval
      exact hval
    have h2 : Q₀ y + S (Q₀ y) ∈ F.subspace N := by
      rw [hQ_eq, map_sum]
      have hsum : (∑ j : Fin r, (b.repr q j) • z j) +
          ∑ j : Fin r, S ((b.repr q j) • z j) =
          ∑ j : Fin r, (b.repr q j) • (z j + S (z j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_add]
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [hS_z j]
      exact (F.subspace N).smul_mem _ (hw_sub j)
    have hdecomp : y = F.proj N₀ y + Q₀ y := by
      change y = F.proj N₀ y + (y - F.proj N₀ y)
      abel
    have hadd : y + S y = (F.proj N₀ y + S (F.proj N₀ y)) + (Q₀ y + S (Q₀ y)) := by
      conv_lhs => rw [hdecomp, map_add]
      abel
    rw [hadd]
    exact (F.subspace N).add_mem h1 h2
  exact ⟨N, hN₀, S, hS_fin, hS_norm, hS_sub, hS_compl, hY₀_mem⟩

private lemma toCLM_conj_toOffset (P : NormedPerturbationClass 𝕜 E)
    (U G : P.FredholmGroup) (x : E) :
    (U * G * U⁻¹).toOffset.toCLM x =
      (U.toUnit : E →L[𝕜] E)
        (G.toOffset.toCLM (((U.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x)) := by
  rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset,
    NormedPerturbationClass.FredholmGroup.toCLM_toOffset,
    NormedPerturbationClass.FredholmGroup.toUnit_mul,
    NormedPerturbationClass.FredholmGroup.toUnit_mul,
    NormedPerturbationClass.FredholmGroup.toUnit_inv]
  set v : E := (((U.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x)
  have hid : (U.toUnit : E →L[𝕜] E) v = x := by
    change ((U.toUnit * U.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x = x
    rw [mul_inv_cancel, Units.val_one, one_apply_eq_self]
  have hmul :
      ((U.toUnit * G.toUnit * U.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x =
        (U.toUnit : E →L[𝕜] E) ((G.toUnit : E →L[𝕜] E) v) := by
    change ((U.toUnit : E →L[𝕜] E).comp
      ((G.toUnit : E →L[𝕜] E).comp ((U.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E))) x = _
    rfl
  rw [sub_apply, one_apply_eq_self, hmul]
  conv_lhs => arg 2; rw [← hid]
  rw [← map_sub, sub_apply, one_apply_eq_self]

private lemma stepA_homotopy_carrier [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) {Δ : ℕ+ → ℕ} (F : DeltaFlag 𝕜 E Δ) (N₀ N : ℕ+)
    (n : ℕ) (f : C(Fin n → I, P.FredholmGroup))
    (hfB : ∀ p ∈ Cube.boundary (Fin n), f p ∈ F.finiteGLSubgroup P N₀)
    (Y₀ : Submodule 𝕜 E)
    (hfY : ∀ p, LinearMap.range ((f p).toOffset.toCLM : E →ₗ[𝕜] E) ≤ Y₀)
    (S_P : P.Carrier) (hS_norm : ‖S_P.toCLM‖ < 1 / 2)
    (hS_sub : ∀ x ∈ F.subspace N₀, S_P.toCLM x = 0)
    (hS_compl : ∀ v : E, S_P.toCLM v ∈ F.compl N₀)
    (hY₀_mem : ∀ y ∈ Y₀, y + S_P.toCLM y ∈ F.subspace N) :
    ∃ g₁ : C(Fin n → I, P.FredholmGroup),
      f.HomotopicRel g₁ (Cube.boundary (Fin n)) ∧
      ∀ p, LinearMap.range ((g₁ p).toOffset.toCLM : E →ₗ[𝕜] E) ≤ F.subspace N := by
  let u := smallConjugatorPath P S_P hS_norm
  let Hfun : I × (Fin n → I) → P.FredholmGroup := fun x ↦ u x.1 * f x.2 * (u x.1)⁻¹
  have hH_cont : Continuous Hfun := by
    have hu1 : Continuous (fun x : I × (Fin n → I) ↦ u x.1) := u.continuous.comp continuous_fst
    have hf2 : Continuous (fun x : I × (Fin n → I) ↦ f x.2) := f.continuous.comp continuous_snd
    have huinv : Continuous (fun x : I × (Fin n → I) ↦ (u x.1)⁻¹) :=
      (continuous_smallConjugatorPath_inv P S_P hS_norm).comp continuous_fst
    have h12 : Continuous (fun x : I × (Fin n → I) ↦ u x.1 * f x.2) :=
      (continuous_fredholmGroup_mul P).comp (hu1.prodMk hf2)
    exact (continuous_fredholmGroup_mul P).comp (h12.prodMk huinv)
  let g₁ : C(Fin n → I, P.FredholmGroup) :=
    ⟨fun p ↦ Hfun (1, p),
      hH_cont.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)⟩
  let H : f.HomotopyRel g₁ (Cube.boundary (Fin n)) :=
    { toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun p ↦ by
        dsimp only [Hfun]
        have hu0 : u 0 = 1 := smallConjugatorPath_zero P S_P hS_norm
        rw [hu0, one_mul, inv_one, mul_one]
      map_one_left := fun p ↦ rfl
      prop' := fun t p hp ↦ by
        have hfp : (f p).toOffset ∈ F.matrixSubmodule P N₀ :=
          (F.mem_finiteGLSubgroup_iff P N₀).1 (hfB p hp)
        have hfp' := (F.mem_matrixSubmodule_iff P N₀).1 hfp
        have hSK : S_P.toCLM.comp (f p).toOffset.toCLM = 0 := by
          ext v
          have hv : (f p).toOffset.toCLM v ∈ F.subspace N₀ := by
            have hv0 : (f p).toOffset.toCLM (v - F.proj N₀ v) = 0 :=
              hfp'.2 _ (F.sub_proj_mem_compl N₀ v)
            rw [map_sub, sub_eq_zero] at hv0
            rw [hv0]
            exact hfp'.1 _ (F.proj_mem_subspace N₀ v)
          exact hS_sub _ hv
        have hKS : (f p).toOffset.toCLM.comp S_P.toCLM = 0 := by
          ext v
          exact hfp'.2 _ (hS_compl v)
        have hcomm : (u t).toUnit * (f p).toUnit = (f p).toUnit * (u t).toUnit := by
          apply Units.ext
          have huval : ((u t).toUnit : E →L[𝕜] E) = 1 + ((t : ℝ) : 𝕜) • S_P.toCLM :=
            smallConjugatorPath_toUnit P S_P hS_norm t
          have hfval : ((f p).toUnit : E →L[𝕜] E) = 1 + (f p).toOffset.toCLM := by
            rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset, add_sub_cancel]
          change ((u t).toUnit : E →L[𝕜] E).comp ((f p).toUnit : E →L[𝕜] E) =
            ((f p).toUnit : E →L[𝕜] E).comp ((u t).toUnit : E →L[𝕜] E)
          ext v
          rw [_root_.ContinuousLinearMap.comp_apply, _root_.ContinuousLinearMap.comp_apply,
            huval, hfval]
          have hSKv : S_P.toCLM ((f p).toOffset.toCLM v) = 0 :=
            congrArg (fun T : E →L[𝕜] E ↦ T v) hSK
          have hKSv : (f p).toOffset.toCLM (S_P.toCLM v) = 0 :=
            congrArg (fun T : E →L[𝕜] E ↦ T v) hKS
          simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, hSKv, hKSv,
            smul_zero, add_zero]
          abel
        apply NormedPerturbationClass.FredholmGroup.ext
        change (u t * f p * (u t)⁻¹).toUnit = (f p).toUnit
        rw [NormedPerturbationClass.FredholmGroup.toUnit_mul,
          NormedPerturbationClass.FredholmGroup.toUnit_mul,
          NormedPerturbationClass.FredholmGroup.toUnit_inv, hcomm, mul_inv_cancel_right] }
  refine ⟨g₁, ⟨H⟩, fun p ↦ ?_⟩
  rintro _ ⟨x, rfl⟩
  have hu1_val : ((u 1).toUnit : E →L[𝕜] E) = 1 + S_P.toCLM := by
    have h1 := smallConjugatorPath_toUnit P S_P hS_norm 1
    rw [Set.Icc.coe_one, RCLike.ofReal_one, one_smul] at h1
    exact h1
  set v : E := (((u 1).toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x
  set y : E := (f p).toOffset.toCLM v
  have hy : y ∈ Y₀ := hfY p ⟨v, rfl⟩
  have hoffset : (g₁ p).toOffset.toCLM x = y + S_P.toCLM y := by
    change (u 1 * f p * (u 1)⁻¹).toOffset.toCLM x = y + S_P.toCLM y
    rw [toCLM_conj_toOffset P (u 1) (f p) x, hu1_val, add_apply, one_apply_eq_self]
  change (g₁ p).toOffset.toCLM x ∈ F.subspace N
  rw [hoffset]
  exact hY₀_mem y hy

private lemma stepA_homotopy [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) {Δ : ℕ+ → ℕ} (F : DeltaFlag 𝕜 E Δ) (N₀ N : ℕ+)
    (n : ℕ) (f : C(Fin n → I, P.FredholmGroup))
    (hfB : ∀ p ∈ Cube.boundary (Fin n), f p ∈ F.finiteGLSubgroup P N₀)
    (Y₀ : Submodule 𝕜 E)
    (hfY : ∀ p, LinearMap.range ((f p).toOffset.toCLM : E →ₗ[𝕜] E) ≤ Y₀)
    (S : E →L[𝕜] E) (hS_fin : (S : E →ₗ[𝕜] E).HasFiniteRange) (hS_norm : ‖S‖ < 1 / 2)
    (hS_sub : ∀ x ∈ F.subspace N₀, S x = 0)
    (hS_compl : ∀ v : E, S v ∈ F.compl N₀)
    (hY₀_mem : ∀ y ∈ Y₀, y + S y ∈ F.subspace N) :
    ∃ g₁ : C(Fin n → I, P.FredholmGroup),
      f.HomotopicRel g₁ (Cube.boundary (Fin n)) ∧
      ∀ p, LinearMap.range ((g₁ p).toOffset.toCLM : E →ₗ[𝕜] E) ≤ F.subspace N :=
  stepA_homotopy_carrier P F N₀ N n f hfB Y₀ hfY
    ⟨S, P.finiteRank_le S hS_fin⟩ hS_norm hS_sub hS_compl hY₀_mem

end StepA

section StepB

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma stepB_isUnit_shear [CompleteSpace E] {Δ : ℕ+ → ℕ}
    (F : DeltaFlag 𝕜 E Δ) (N : ℕ+) {K : E →L[𝕜] E} (hK_unit : IsUnit (1 + K))
    (hK_range : LinearMap.range (K : E →ₗ[𝕜] E) ≤ F.subspace N) (a : 𝕜) :
    IsUnit (1 + ((1 - a) • K + a • K.comp (F.proj N))) := by
  let T : E →L[𝕜] E := 1 + ((1 - a) • K + a • K.comp (F.proj N))
  change IsUnit T
  rw [_root_.ContinuousLinearMap.isUnit_iff_bijective]
  have hK_mem : ∀ w : E, K w ∈ F.subspace N := fun w ↦ hK_range ⟨w, rfl⟩
  have h1K_bij : Function.Bijective (1 + K : E →L[𝕜] E) :=
    _root_.ContinuousLinearMap.isUnit_iff_bijective.1 hK_unit
  have hT_eq : ∀ v : E, T v =
      (1 + K) (F.proj N v) + (1 - a) • K (v - F.proj N v) + (v - F.proj N v) := fun v ↦ by
    have hv : v = F.proj N v + (v - F.proj N v) := (add_sub_cancel _ _).symm
    have hKv : K v = K (F.proj N v) + K (v - F.proj N v) := by
      conv_lhs => rw [hv, map_add]
    have hcomb : (1 - a) • K (F.proj N v) + a • K (F.proj N v) = K (F.proj N v) := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc T v = v + ((1 - a) • K v + a • K (F.proj N v)) := rfl
      _ = (F.proj N v + (v - F.proj N v)) +
            ((1 - a) • (K (F.proj N v) + K (v - F.proj N v)) + a • K (F.proj N v)) := by
              rw [hKv]
              conv_lhs => lhs; rw [hv]
      _ = (F.proj N v + ((1 - a) • K (F.proj N v) + a • K (F.proj N v))) +
            (1 - a) • K (v - F.proj N v) + (v - F.proj N v) := by
              rw [smul_add]
              abel
      _ = (1 + K) (F.proj N v) + (1 - a) • K (v - F.proj N v) + (v - F.proj N v) := by
              rw [hcomb]
              rfl
  let A : F.subspace N →ₗ[𝕜] F.subspace N :=
    { toFun := fun x ↦ ⟨(1 + K) x.val, (F.subspace N).add_mem x.property (hK_mem x.val)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (1 + K) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (1 + K) c x.val) }
  have hA_inj : Function.Injective A := fun x y hxy ↦
    Subtype.ext (h1K_bij.1 (congrArg Subtype.val hxy))
  have hA_surj : Function.Surjective A := LinearMap.injective_iff_surjective.1 hA_inj
  constructor
  · intro v₁ v₂ hv
    have h0 : T (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.1 hzero
    let v := v₁ - v₂
    change v = 0
    have hTv : T v = 0 := h0
    rw [hT_eq v] at hTv
    let u₁ : E := (1 + K) (F.proj N v) + (1 - a) • K (v - F.proj N v)
    have hu₁_sub : u₁ ∈ F.subspace N :=
      (F.subspace N).add_mem ((F.subspace N).add_mem (F.proj_mem_subspace N v) (hK_mem _))
        ((F.subspace N).smul_mem _ (hK_mem _))
    have hu₂_compl : v - F.proj N v ∈ F.compl N := F.sub_proj_mem_compl N v
    have hproj0 : F.proj N (u₁ + (v - F.proj N v)) = 0 := by
      rw [hTv, map_zero]
    rw [map_add, F.proj_apply_mem N hu₁_sub, F.proj_apply_compl N hu₂_compl, add_zero] at hproj0
    have hv_compl0 : v - F.proj N v = 0 := by
      have h1 : u₁ + (v - F.proj N v) = 0 := hTv
      rw [hproj0, zero_add] at h1
      exact h1
    have hv_eq : F.proj N v = v := (sub_eq_zero.1 hv_compl0).symm
    dsimp only [u₁] at hproj0
    rw [hv_compl0, map_zero, smul_zero, add_zero, hv_eq] at hproj0
    exact h1K_bij.1 (by simpa using hproj0)
  · intro y
    let rhs : E := F.proj N y - (1 - a) • K (y - F.proj N y)
    have hrhs_sub : rhs ∈ F.subspace N :=
      (F.subspace N).sub_mem (F.proj_mem_subspace N y) ((F.subspace N).smul_mem _ (hK_mem _))
    obtain ⟨x₁, hx₁⟩ := hA_surj ⟨rhs, hrhs_sub⟩
    have hx₁_val : (1 + K) x₁.val = rhs := congrArg Subtype.val hx₁
    let v : E := x₁.val + (y - F.proj N y)
    have hPv : F.proj N v = x₁.val := by
      rw [map_add, F.proj_apply_mem N x₁.property, F.proj_apply_compl N (F.sub_proj_mem_compl N y),
        add_zero]
    have hv_sub : v - F.proj N v = y - F.proj N y := by
      rw [hPv]
      dsimp [v]
      abel
    refine ⟨v, ?_⟩
    rw [hT_eq v, hv_sub, hPv, hx₁_val]
    dsimp [rhs]
    abel

private lemma stepB_homotopy [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) {Δ : ℕ+ → ℕ} (F : DeltaFlag 𝕜 E Δ) (N : ℕ+) (n : ℕ)
    (g₁ : C(Fin n → I, P.FredholmGroup))
    (hgB : ∀ p ∈ Cube.boundary (Fin n), g₁ p ∈ F.finiteGLSubgroup P N)
    (hg_range : ∀ p, LinearMap.range ((g₁ p).toOffset.toCLM : E →ₗ[𝕜] E) ≤ F.subspace N) :
    ∃ g : C(Fin n → I, P.FredholmGroup),
      g₁.HomotopicRel g (Cube.boundary (Fin n)) ∧
      ∀ p, g p ∈ F.finiteGLSubgroup P N := by
  let K₁ : (Fin n → I) → P.Carrier := fun p ↦ (g₁ p).toOffset
  have hK₁_cont : Continuous K₁ :=
    (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp g₁.continuous
  let K₂ : I × (Fin n → I) → P.Carrier := fun x ↦
    (1 - ((x.1 : ℝ) : 𝕜)) • K₁ x.2 + ((x.1 : ℝ) : 𝕜) • (P.compRightL (F.proj N) (K₁ x.2))
  have hK₂_cont : Continuous K₂ := by
    have ha : Continuous (fun x : I × (Fin n → I) ↦ ((x.1 : ℝ) : 𝕜)) :=
      RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
    have hK₁_snd : Continuous (fun x : I × (Fin n → I) ↦ K₁ x.2) := hK₁_cont.comp continuous_snd
    have hKR_snd : Continuous (fun x : I × (Fin n → I) ↦ P.compRightL (F.proj N) (K₁ x.2)) :=
      (P.compRightL (F.proj N)).continuous.comp hK₁_snd
    exact ((continuous_const.sub ha).smul hK₁_snd).add (ha.smul hKR_snd)
  have hK₂_unit : ∀ x : I × (Fin n → I), K₂ x ∈ P.openUnitOffset := fun x ↦ by
    rw [NormedPerturbationClass.mem_openUnitOffset_iff, NormedPerturbationClass.inclL_apply]
    have h1K : IsUnit (1 + (K₁ x.2).toCLM) := by
      have hEq : 1 + (K₁ x.2).toCLM = ((g₁ x.2).toUnit : E →L[𝕜] E) := by
        dsimp [K₁]
        rw [NormedPerturbationClass.FredholmGroup.toCLM_toOffset, add_sub_cancel]
      rw [hEq]
      exact (g₁ x.2).toUnit.isUnit
    have hCLM : (K₂ x).toCLM =
        (1 - ((x.1 : ℝ) : 𝕜)) • (K₁ x.2).toCLM +
          ((x.1 : ℝ) : 𝕜) • (K₁ x.2).toCLM.comp (F.proj N) := by
      simp [K₂]
    rw [hCLM]
    exact stepB_isUnit_shear F N h1K (hg_range x.2) ((x.1 : ℝ) : 𝕜)
  let Hfun : I × (Fin n → I) → P.FredholmGroup :=
    fun x ↦ NormedPerturbationClass.FredholmGroup.ofOffset ⟨K₂ x, hK₂_unit x⟩
  have hH_cont : Continuous Hfun := continuous_fredholmGroup_ofOffset P hK₂_cont hK₂_unit
  let g : C(Fin n → I, P.FredholmGroup) :=
    ⟨fun p ↦ Hfun (1, p), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  let H : g₁.HomotopyRel g (Cube.boundary (Fin n)) :=
    { toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun p ↦ by
        apply NormedPerturbationClass.FredholmGroup.toOffset_injective
        simp [Hfun, K₂, K₁]
      map_one_left := fun p ↦ rfl
      prop' := fun s p hp ↦ by
        apply NormedPerturbationClass.FredholmGroup.toOffset_injective
        have hp_sub :=
          (F.mem_matrixSubmodule_iff P N).1 ((F.mem_finiteGLSubgroup_iff P N).1 (hgB p hp))
        have hcompR : P.compRightL (F.proj N) (K₁ p) = K₁ p := by
          apply NormedPerturbationClass.Carrier.ext
          ext v
          rw [NormedPerturbationClass.toCLM_compRightL, _root_.ContinuousLinearMap.comp_apply]
          have hv : (K₁ p).toCLM (v - F.proj N v) = 0 := hp_sub.2 _ (F.sub_proj_mem_compl N v)
          rw [map_sub, sub_eq_zero] at hv
          exact hv.symm
        dsimp only [ContinuousMap.coe_mk, Hfun]
        rw [NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
        change K₂ (s, p) = K₁ p
        dsimp only [K₂]
        rw [hcompR, ← add_smul, sub_add_cancel, one_smul] }
  refine ⟨g, ⟨H⟩, fun p ↦ ?_⟩
  rw [F.mem_finiteGLSubgroup_iff P N, F.mem_matrixSubmodule_iff P N]
  have hg_off : (g p).toOffset = P.compRightL (F.proj N) (K₁ p) := by
    dsimp only [g, ContinuousMap.coe_mk, Hfun]
    rw [NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
    change K₂ (1, p) = _
    simp [K₂]
  rw [hg_off]
  refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [NormedPerturbationClass.toCLM_compRightL, _root_.ContinuousLinearMap.comp_apply]
    exact hg_range p ⟨F.proj N x, rfl⟩
  · rw [NormedPerturbationClass.toCLM_compRightL, _root_.ContinuousLinearMap.comp_apply,
      F.proj_apply_compl N hy, map_zero]

end StepB

section PublicAPI

/-- **Finite-rank flag compression relative to the cube boundary (`Δ`-flag version).**
Let `E` be a Banach space over `𝕜 ∈ {ℝ, ℂ}`, `P` a normed perturbation class on `E`, and `F` a
`Δ`-flag on `E` (without assuming any uniform norm bound on `F.proj n`). Any continuous `n`-cube
`f : C(Fin n → I, P.FredholmGroup)` mapping `Cube.boundary (Fin n)` into `F.finiteGLSubgroup P N₀`
whose offsets `f t - I` all have range contained in a fixed finite-dimensional subspace `Y₀` is
homotopic relative to `Cube.boundary (Fin n)` to a cube `g` taking values in
`F.finiteGLSubgroup P N` for some `N ≥ N₀`. -/
theorem compress_finiteRank_cube_rel_boundary_deltaFlag
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {Δ : ℕ+ → ℕ} (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) (n : ℕ)
    (f : C(Fin n → I, P.FredholmGroup))
    (hfB : ∀ t ∈ Cube.boundary (Fin n), f t ∈ F.finiteGLSubgroup P N₀)
    (hfY : ∃ Y₀ : Submodule 𝕜 E, FiniteDimensional 𝕜 Y₀ ∧
      ∀ t, LinearMap.range ((f t).toOffset.toCLM : E →ₗ[𝕜] E) ≤ Y₀) :
    ∃ N : ℕ+, N₀ ≤ N ∧ ∃ g : C(Fin n → I, P.FredholmGroup),
      f.HomotopicRel g (Cube.boundary (Fin n)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N := by
  obtain ⟨Y₀, hY₀_fin, hfY₀⟩ := hfY
  obtain ⟨N, hN₀, S, hS_fin, hS_norm, hS_sub, hS_compl, hY₀_mem⟩ :=
    exists_hahnBanach_perturbation F N₀ Y₀
  obtain ⟨g₁, hfg₁, hg₁_range⟩ :=
    stepA_homotopy P F N₀ N n f hfB Y₀ hfY₀ S hS_fin hS_norm hS_sub hS_compl hY₀_mem
  have hg₁_B : ∀ t ∈ Cube.boundary (Fin n), g₁ t ∈ F.finiteGLSubgroup P N := fun t ht ↦ by
    rw [← hfg₁.fst_eq_snd ht]
    exact F.finiteGLSubgroup_mono_of_le P hN₀ (hfB t ht)
  obtain ⟨g, hg₁g, hgN⟩ := stepB_homotopy P F N n g₁ hg₁_B hg₁_range
  exact ⟨N, hN₀, g, hfg₁.trans hg₁g, hgN⟩

/-- **Finite-rank flag compression relative to the cube boundary (`NatFlag` version).**
Any continuous `n`-cube `f : C(Fin n → I, P.FredholmGroup)` taking values in `GL(N₀)` on
`Cube.boundary (Fin n)` with uniformly finite-dimensional offset range is homotopic relative to
`Cube.boundary (Fin n)` to a cube `g` taking values in `GL(N)` for some `N ≥ N₀`. -/
theorem compress_finiteRank_cube_rel_boundary
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) (N₀ : ℕ+) (n : ℕ)
    (f : C(Fin n → I, P.FredholmGroup))
    (hfB : ∀ t ∈ Cube.boundary (Fin n), f t ∈ F.finiteGLSubgroup P N₀)
    (hfY : ∃ Y₀ : Submodule 𝕜 E, FiniteDimensional 𝕜 Y₀ ∧
      ∀ t, LinearMap.range ((f t).toOffset.toCLM : E →ₗ[𝕜] E) ≤ Y₀) :
    ∃ N : ℕ+, N₀ ≤ N ∧ ∃ g : C(Fin n → I, P.FredholmGroup),
      f.HomotopicRel g (Cube.boundary (Fin n)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N :=
  compress_finiteRank_cube_rel_boundary_deltaFlag P F N₀ n f hfB hfY

end PublicAPI

section Witness

private lemma memℓp_geomHalf : Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine (hsum.mul_left (4 : ℝ)⁻¹).congr fun n ↦ ?_
  have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
  have hsq : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
  rw [hsq, pow_succ']

private noncomputable def geomHalfL2 : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1), memℓp_geomHalf⟩

private lemma geomHalfL2_apply (n : ℕ) : geomHalfL2 n = (2 : ℝ)⁻¹ ^ (n + 1) := rfl

private lemma norm_geomHalfL2_lt_one : ‖geomHalfL2‖ < 1 := by
  have hle : (∑' n : ℕ, ‖geomHalfL2 n‖ ^ (2 : ℝ)) ≤ 1 / 3 := by
    have hrew : (fun n : ℕ ↦ ‖geomHalfL2 n‖ ^ (2 : ℝ)) =
      fun n : ℕ ↦ (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n := by
      funext n
      have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      simp only [geomHalfL2_apply, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg hpos]
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
      have hsq : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
      rw [hsq, pow_succ']
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hn : ‖geomHalfL2‖ = (∑' n : ℕ, ‖geomHalfL2 n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simpa [ENNReal.toReal_ofNat] using lp.norm_eq_tsum_rpow (p := 2) (by simp) geomHalfL2
  rw [hn]
  have hpow : (∑' n : ℕ, ‖geomHalfL2 n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ (1 / 3 : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by positivity)
  have h3 : (1 / 3 : ℝ) ^ (1 / (2 : ℝ)) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
  exact hpow.trans_lt h3

/- **Non-degenerate concrete witness on `ℓ²(ℕ, ℝ)`.**
For `E = ℓ²(ℕ, ℝ)` with the canonical Hilbert-basis `ℕ`-flag and the compact Banach perturbation
class, there exists a continuous `1`-cube `f : C(Fin 1 → I, P.FredholmGroup)` taking boundary
values in `GL(1)` with uniformly rank-`≤ 1` offset whose midpoint `f (fun _ ↦ 1/2)` lies outside
`GL(m)` for every `m : ℕ+`, yet `f` is homotopic relative to `Cube.boundary (Fin 1)` to a `1`-cube
`g` valued in `GL(N)` for some `N ≥ 1`. -/
private theorem exists_compress_finiteRank_cube_rel_boundary_realL2_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    let F := hilbertBasisNatFlag b
    let P := (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass
    ∃ f : C(Fin 1 → I, P.FredholmGroup),
      (∀ t ∈ Cube.boundary (Fin 1), f t ∈ F.finiteGLSubgroup P 1) ∧
      (∃ Y₀ : Submodule ℝ E, FiniteDimensional ℝ Y₀ ∧
        ∀ t, LinearMap.range ((f t).toOffset.toCLM : E →ₗ[ℝ] E) ≤ Y₀) ∧
      (∀ m : ℕ+, f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) ∉ F.finiteGLSubgroup P m) ∧
      ∃ N : ℕ+, 1 ≤ N ∧ ∃ g : C(Fin 1 → I, P.FredholmGroup),
        f.HomotopicRel g (Cube.boundary (Fin 1)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N := by
  intro E b F P
  let K₀ : E →L[ℝ] E := (innerSL ℝ geomHalfL2).smulRight geomHalfL2
  have hK₀_fin : (K₀ : E →ₗ[ℝ] E).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    have hle : (K₀ : E →ₗ[ℝ] E).range ≤ Submodule.span ℝ {geomHalfL2} := by
      rintro _ ⟨v, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hspan : FiniteDimensional ℝ (Submodule.span ℝ {geomHalfL2}) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton geomHalfL2)
    exact (Module.Finite.iff_fg).1
      (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  let K₀_P : P.Carrier := ⟨K₀, P.finiteRank_le K₀ hK₀_fin⟩
  have hK₀_norm : ‖K₀‖ < 1 := by
    have hinner_norm : ‖innerSL ℝ geomHalfL2‖ ≤ ‖geomHalfL2‖ :=
      _root_.ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [innerSL_apply_apply]
        exact norm_inner_le_norm _ _
    rw [_root_.ContinuousLinearMap.norm_smulRight_apply]
    calc ‖innerSL ℝ geomHalfL2‖ * ‖geomHalfL2‖ ≤ ‖geomHalfL2‖ * ‖geomHalfL2‖ :=
          mul_le_mul_of_nonneg_right hinner_norm (norm_nonneg _)
      _ < 1 * 1 :=
          mul_lt_mul' norm_geomHalfL2_lt_one.le norm_geomHalfL2_lt_one (norm_nonneg _) zero_lt_one
      _ = 1 := one_mul 1
  let wt : (Fin 1 → I) → ℝ := fun t ↦ (t 0 : ℝ) * (1 - (t 0 : ℝ))
  have hwt_cont : Continuous wt :=
    (continuous_subtypeVal.comp (continuous_apply 0)).mul
      (continuous_const.sub (continuous_subtypeVal.comp (continuous_apply 0)))
  have hwt_mem : ∀ t : Fin 1 → I, wt t • K₀_P ∈ P.openUnitOffset := fun t ↦ by
    rw [NormedPerturbationClass.mem_openUnitOffset_iff, NormedPerturbationClass.inclL_apply,
      NormedPerturbationClass.Carrier.toCLM_smul]
    have hlt : ‖-(wt t • K₀)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      have hnonneg : 0 ≤ wt t := mul_nonneg (t 0).property.1 (sub_nonneg.2 (t 0).property.2)
      have hle1 : wt t ≤ 1 := by
        have ht0 : (t 0 : ℝ) ≤ 1 := (t 0).property.2
        have ht1 : 1 - (t 0 : ℝ) ≤ 1 := sub_le_self 1 (t 0).property.1
        nlinarith
      rw [abs_of_nonneg hnonneg]
      calc wt t * ‖K₀‖ ≤ 1 * ‖K₀‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = ‖K₀‖ := one_mul _
        _ < 1 := hK₀_norm
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hlt
  let f : C(Fin 1 → I, P.FredholmGroup) :=
    ⟨fun t ↦ NormedPerturbationClass.FredholmGroup.ofOffset ⟨wt t • K₀_P, hwt_mem t⟩,
      continuous_fredholmGroup_ofOffset P (hwt_cont.smul (continuous_const (y := K₀_P))) hwt_mem⟩
  have hfB : ∀ t ∈ Cube.boundary (Fin 1), f t ∈ F.finiteGLSubgroup P 1 := by
    intro t ht
    obtain ⟨i, hi⟩ := ht
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hwt0 : wt t = 0 := by
      rcases hi with h0 | h1
      · simp [wt, h0]
      · simp [wt, h1]
    have hf1 : f t = 1 := by
      apply NormedPerturbationClass.FredholmGroup.toOffset_injective
      simp [f, hwt0]
    rw [hf1]
    exact (F.finiteGLSubgroup P 1).one_mem
  have hfY : ∃ Y₀ : Submodule ℝ E, FiniteDimensional ℝ Y₀ ∧
      ∀ t, LinearMap.range ((f t).toOffset.toCLM : E →ₗ[ℝ] E) ≤ Y₀ := by
    refine ⟨Submodule.span ℝ {geomHalfL2},
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton geomHalfL2), fun t ↦ ?_⟩
    rintro _ ⟨v, rfl⟩
    have hoff : (f t).toOffset = wt t • K₀_P :=
      NormedPerturbationClass.FredholmGroup.toOffset_ofOffset _
    change (f t).toOffset.toCLM v ∈ Submodule.span ℝ {geomHalfL2}
    rw [hoff, NormedPerturbationClass.Carrier.toCLM_smul, smul_apply]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hmid : ∀ m : ℕ+, f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) ∉ F.finiteGLSubgroup P m := by
    intro m hm
    let t₀ : Fin 1 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hm' := (F.mem_matrixSubmodule_iff P m).1 ((F.mem_finiteGLSubgroup_iff P m).1 hm)
    have hmem_sub : (f t₀).toOffset.toCLM (F.proj m geomHalfL2) ∈ F.subspace m :=
      hm'.1 _ (F.proj_mem_subspace m geomHalfL2)
    have hzero_compl : (f t₀).toOffset.toCLM (geomHalfL2 - F.proj m geomHalfL2) = 0 :=
      hm'.2 _ (F.sub_proj_mem_compl m geomHalfL2)
    have hK_mem : (f t₀).toOffset.toCLM geomHalfL2 ∈ F.subspace m := by
      have hdecomp : geomHalfL2 = F.proj m geomHalfL2 + (geomHalfL2 - F.proj m geomHalfL2) :=
        (add_sub_cancel _ _).symm
      change (f t₀).toOffset.toCLM geomHalfL2 ∈ F.subspace m
      rw [hdecomp, map_add, hzero_compl, add_zero]
      exact hmem_sub
    have hcoeff_ne : wt t₀ * ⟪geomHalfL2, geomHalfL2⟫_ℝ ≠ 0 := by
      have hwt_val : wt t₀ = 1 / 4 := by norm_num [wt, t₀]
      have hgeom_ne : geomHalfL2 ≠ 0 := by
        intro h0
        have h00 := congrArg (fun x : E ↦ x 0) h0
        change (2 : ℝ)⁻¹ ^ (0 + 1) = 0 at h00
        norm_num at h00
      have hinn_ne : ⟪geomHalfL2, geomHalfL2⟫_ℝ ≠ 0 :=
        (inner_self_ne_zero (𝕜 := ℝ)).2 hgeom_ne
      rw [hwt_val]
      exact mul_ne_zero (by norm_num) hinn_ne
    have hgeom_mem : geomHalfL2 ∈ F.subspace m := by
      have hval : (f t₀).toOffset.toCLM geomHalfL2 =
          (wt t₀ * ⟪geomHalfL2, geomHalfL2⟫_ℝ) • geomHalfL2 := by
        have hoff : (f t₀).toOffset = wt t₀ • K₀_P :=
          NormedPerturbationClass.FredholmGroup.toOffset_ofOffset _
        rw [hoff, NormedPerturbationClass.Carrier.toCLM_smul, smul_apply]
        change wt t₀ • (innerSL ℝ geomHalfL2 geomHalfL2 • geomHalfL2) = _
        rw [innerSL_apply_apply, smul_smul]
      rw [hval] at hK_mem
      have hinv := (F.subspace m).smul_mem (wt t₀ * ⟪geomHalfL2, geomHalfL2⟫_ℝ)⁻¹ hK_mem
      rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hinv
    have hproj_eq : F.proj m geomHalfL2 = geomHalfL2 := F.proj_apply_mem m hgeom_mem
    have hcoord_m : (F.proj m geomHalfL2) (m : ℕ) = 0 := by
      have hproj_schauder : F.proj m geomHalfL2 = b.toSchauderBasis.proj (m : ℕ) geomHalfL2 := by
        dsimp only [F]
        rw [hilbertBasisNatFlag_proj]
      rw [hproj_schauder, SchauderBasis.proj_apply]
      have hb_repr : b.repr = LinearIsometryEquiv.refl ℝ E := rfl
      have hsum : (∑ i ∈ Finset.range (m : ℕ),
          b.toSchauderBasis.coord i geomHalfL2 • b.toSchauderBasis i) (m : ℕ) =
          ∑ i ∈ Finset.range (m : ℕ),
            b.toSchauderBasis.coord i geomHalfL2 * (b i) (m : ℕ) := by
        dsimp only [E]
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hsum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < (m : ℕ) := Finset.mem_range.1 hi
      have hbi : (b i) (m : ℕ) = 0 := by
        have hn : (b i) (m : ℕ) = (b.repr (b i)) (m : ℕ) := by rw [hb_repr]; rfl
        rw [hn, b.repr_apply_apply, real_inner_comm, orthonormal_iff_ite.1 b.orthonormal i (m : ℕ),
          ite_eq_right_iff.2 (fun h ↦ absurd h hi_lt.ne)]
      rw [hbi, mul_zero]
    rw [hproj_eq] at hcoord_m
    change (2 : ℝ)⁻¹ ^ ((m : ℕ) + 1) = 0 at hcoord_m
    exact absurd hcoord_m (by positivity)
  obtain ⟨N, hN, g, hfg, hgN⟩ := compress_finiteRank_cube_rel_boundary P F 1 1 f hfB hfY
  exact ⟨f, hfB, hfY, hmid, N, hN, g, hfg, hgN⟩

end Witness

end PaperLib.ContinuousLinearMap.DeltaFlag
