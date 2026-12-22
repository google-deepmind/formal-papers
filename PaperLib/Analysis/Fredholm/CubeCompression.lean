/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import PaperLib.Analysis.Fredholm.PerturbationClass
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup

import PaperLib.Analysis.Fredholm.FiniteRankCompression
import PaperLib.Analysis.Fredholm.QuotientBundleLift
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Homotopy.Cube.Radius

/-!
# Full Cube Compression for Fredholm Groups

This module proves full flag compression for continuous cubes in the Fredholm group
`P.FredholmGroup` (`GL_P(E)`) associated with any normed perturbation class `P` on a Banach space
`E` over `𝕜` (`[RCLike 𝕜]`) equipped with a `Δ`-flag or `ℕ`-flag `F`, without assuming uniform
operator-norm bounds on `F.proj n` or density of finite-rank operators in `P`:

1. **Radial collar deformation** (`collarHomotopyFun`): radially expands the inner cube
   `cubeRadius t ≤ 1 / 2` and pushes the collar `1 / 2 ≤ cubeRadius t` onto
   `Cube.boundary (Fin n)` relative to `Cube.boundary (Fin n)`, so that a cube taking boundary
   values in `F.finiteGLSubgroup P N₀` becomes valued in `F.finiteGLSubgroup P N₀` on the entire
   collar `1 / 2 ≤ cubeRadius t`.
2. **Partition-of-unity approximation** (`exists_homotopic_pou_approx`): using a finite open cover
   and partition of unity on `{t | cubeRadius t ≤ 3 / 4}` together with convexity of open balls
   inside `P.openUnitOffset` and a radial cutoff, deforms a collar-normalized cube relative to
   `Cube.boundary (Fin n)` to a cube whose offsets lie in
   `F.matrixSubmodule P N₀ ⊔ Submodule.span 𝕜 (Set.range d)` for finitely many approximants `d`
   from any subset `S ⊆ P.Carrier` approximating the cube on `{t | cubeRadius t ≤ 3 / 4}`.
3. **Full cube compression**
   (`PaperLib.ContinuousLinearMap.DeltaFlag.compress_cube_rel_boundary_deltaFlag`,
   `PaperLib.ContinuousLinearMap.DeltaFlag.compress_cube_rel_boundary`): chains collar
   deformation, partition-of-unity approximation with `S = Set.univ`, quotient bundle cube lifting
   into `finiteRankClosure P`
   (`PaperLib.ContinuousLinearMap.NormedPerturbationClass.quotientLift_cube`), a second collar
   deformation, partition-of-unity approximation into `finiteRankSubmodule P`, and finite-rank
   flag compression
   (`PaperLib.ContinuousLinearMap.DeltaFlag.compress_finiteRank_cube_rel_boundary_deltaFlag`) to
   deform any `n`-cube with boundary in `GL(N₀)` relative to `Cube.boundary (Fin n)` into `GL(N)`
   for some `N ≥ N₀`.
4. **Concrete example**: on `ℓ²(ℕ, ℝ)` with the canonical Hilbert-basis flag and
   `compactBanachPerturbationClass`, exhibits an explicit `1`-cube equal to `1` on
   `Cube.boundary (Fin 1)` whose midpoint offset is compact of infinite rank (hence outside
   `finiteRankSubmodule P` and outside `GL(m)` for every `m : ℕ+`), yet compresses relative to
   `Cube.boundary (Fin 1)` into `GL(N)` for some `N ≥ 1`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.ContinuousLinearMap.DeltaFlag.compress_cube_rel_boundary_deltaFlag`
* `PaperLib.ContinuousLinearMap.DeltaFlag.compress_cube_rel_boundary`

## References

* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach
  manifolds*, Proc. Sympos. Pure Math. XV, Amer. Math. Soc. (1970), 45–94.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology 3 (1965), 271–279.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open _root_.ContinuousLinearMap
open _root_.ContinuousLinearMap.DeltaFlag
open PaperLib.ContinuousLinearMap.NormedPerturbationClass
open scoped ContinuousMap InnerProductSpace unitInterval
open scoped PaperLib.ContinuousLinearMap.NormedPerturbationClass

namespace PaperLib.ContinuousLinearMap.DeltaFlag

section CollarDeformation

private def collarFactor (r : ℝ) : ℝ := (max (1 / 2 : ℝ) r)⁻¹

private lemma continuous_collarFactor : Continuous collarFactor := by
  unfold collarFactor
  refine Continuous.inv₀ (continuous_const.max continuous_id) fun r ↦ ?_
  have h : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) r := le_max_left _ _
  linarith

private lemma collarFactor_one : collarFactor 1 = 1 := by
  unfold collarFactor
  norm_num

private lemma collarFactor_eq_inv_of_half_le {r : ℝ} (hr : 1 / 2 ≤ r) :
    collarFactor r = r⁻¹ := by
  unfold collarFactor
  rw [max_eq_right hr]

private def collarHomotopyFun (n : ℕ) (p : I × (Fin n → I)) : Fin n → I :=
  TauCeti.cubeScale ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * collarFactor (TauCeti.cubeRadius p.2)) p.2

private lemma continuous_collarHomotopyFun (n : ℕ) : Continuous (collarHomotopyFun n) := by
  unfold collarHomotopyFun
  refine TauCeti.continuous_cubeScale.comp (Continuous.prodMk ?_ continuous_snd)
  have hs : Continuous (fun p : I × (Fin n → I) ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hc : Continuous (fun p : I × (Fin n → I) ↦ collarFactor (TauCeti.cubeRadius p.2)) :=
    continuous_collarFactor.comp (TauCeti.continuous_cubeRadius.comp continuous_snd)
  exact (continuous_const.sub hs).add (hs.mul hc)

private lemma collarHomotopyFun_zero (n : ℕ) (t : Fin n → I) :
    collarHomotopyFun n (0, t) = t := by
  simp [collarHomotopyFun]

private lemma collarHomotopyFun_boundary (n : ℕ) (s : I) {t : Fin n → I}
    (ht : t ∈ Cube.boundary (Fin n)) : collarHomotopyFun n (s, t) = t := by
  have hr : TauCeti.cubeRadius t = 1 := (TauCeti.cubeRadius_eq_one_iff t).2 ht
  simp [collarHomotopyFun, hr, collarFactor_one]

private def collarMap (n : ℕ) : C(Fin n → I, Fin n → I) where
  toFun t := collarHomotopyFun n (1, t)
  continuous_toFun :=
    (continuous_collarHomotopyFun n).comp (continuous_const.prodMk continuous_id)

private lemma collarMap_mem_boundary {n : ℕ} {t : Fin n → I}
    (ht : 1 / 2 ≤ TauCeti.cubeRadius t) : collarMap n t ∈ Cube.boundary (Fin n) := by
  rw [← TauCeti.cubeRadius_eq_one_iff]
  change TauCeti.cubeRadius (collarHomotopyFun n (1, t)) = 1
  have hrpos : 0 < TauCeti.cubeRadius t := by linarith
  have hscale : (1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * collarFactor (TauCeti.cubeRadius t) =
      (TauCeti.cubeRadius t)⁻¹ := by
    simp [collarFactor_eq_inv_of_half_le ht]
  rw [collarHomotopyFun, hscale, TauCeti.cubeRadius_cubeScale (by positivity)]
  · exact inv_mul_cancel₀ hrpos.ne'
  · rw [inv_mul_cancel₀ hrpos.ne']

private lemma collar_homotopy {X : Type*} [TopologicalSpace X] (n : ℕ) (h : C(Fin n → I, X)) :
    h.HomotopicRel (h.comp (collarMap n)) (Cube.boundary (Fin n)) := by
  refine ⟨{
    toFun := fun p ↦ h (collarHomotopyFun n p)
    continuous_toFun := h.continuous.comp (continuous_collarHomotopyFun n)
    map_zero_left := fun t ↦ congrArg h (collarHomotopyFun_zero n t)
    map_one_left := fun _ ↦ rfl
    prop' := fun s t ht ↦ congrArg h (collarHomotopyFun_boundary n s ht) }⟩

end CollarDeformation

section POUApprox

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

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

private lemma continuous_finset_sum_fun {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def radialCutoff (r : ℝ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (3 / 4 - r))

private lemma continuous_radialCutoff : Continuous radialCutoff :=
  continuous_projIcc.comp (continuous_const.mul (continuous_const.sub continuous_id))

private lemma radialCutoff_eq_zero_of_le {r : ℝ} (hr : 3 / 4 ≤ r) :
    (radialCutoff r : ℝ) = 0 :=
  congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (by linarith))

private lemma radialCutoff_eq_one_of_le {r : ℝ} (hr : r ≤ 1 / 2) :
    (radialCutoff r : ℝ) = 1 :=
  congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by linarith))

private lemma pou_interp_mem_ball {P : NormedPerturbationClass 𝕜 E} {c K₀ : P.Carrier} {m : ℕ}
    {w : Fin m → ℝ} {d : Fin m → P.Carrier} {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hK₀ : dist K₀ c < r / 3)
    (hd : ∀ j, w j ≠ 0 → dist (d j) c < r) :
    dist (((1 - a : ℝ) : 𝕜) • K₀ + (a : 𝕜) • ∑ j, ((w j : ℝ) : 𝕜) • d j) c < r := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ w j ≠ 0)
  have hwS : ∑ j ∈ S, w j = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_ne_zero (s := Finset.univ) (f := w)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hwS
    norm_num at hwS
  have hsum_d : ∑ j : Fin m, ((w j : ℝ) : 𝕜) • d j = ∑ j ∈ S, ((w j : ℝ) : 𝕜) • d j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have hj0 : w j = 0 := by simpa [S] using hjS
    simp [hj0]
  have hsum_c : ∑ j ∈ S, ((w j : ℝ) : 𝕜) • c = c := by
    rw [← Finset.sum_smul]
    have hsum_coe : (∑ j ∈ S, ((w j : ℝ) : 𝕜)) = 1 := by
      rw [← RCLike.ofReal_sum, hwS, RCLike.ofReal_one]
    rw [hsum_coe, one_smul]
  have hdiff :
      (((1 - a : ℝ) : 𝕜) • K₀ + (a : 𝕜) • ∑ j, ((w j : ℝ) : 𝕜) • d j) - c =
        ((1 - a : ℝ) : 𝕜) • (K₀ - c) +
          (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • (d j - c) := by
    have h1 : c = ((1 - a : ℝ) : 𝕜) • c + (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • c := by
      rw [hsum_c, ← add_smul, ← RCLike.ofReal_add, sub_add_cancel, RCLike.ofReal_one, one_smul]
    calc (((1 - a : ℝ) : 𝕜) • K₀ + (a : 𝕜) • ∑ j, ((w j : ℝ) : 𝕜) • d j) - c
        = (((1 - a : ℝ) : 𝕜) • K₀ + (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • d j) -
            (((1 - a : ℝ) : 𝕜) • c + (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • c) := by
              rw [hsum_d]; conv_lhs => rhs; rw [h1]
      _ = (((1 - a : ℝ) : 𝕜) • K₀ - ((1 - a : ℝ) : 𝕜) • c) +
            ((a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • d j -
              (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • c) := by abel
      _ = ((1 - a : ℝ) : 𝕜) • (K₀ - c) +
            (a : 𝕜) • ∑ j ∈ S, ((w j : ℝ) : 𝕜) • (d j - c) := by
              rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib]
              congr 2
              refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hsum_norm :
      ‖∑ j ∈ S, ((w j : ℝ) : 𝕜) • (d j - c)‖ ≤ ∑ j ∈ S, w j * dist (d j) c := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 j), ← dist_eq_norm]
  have hsum_lt : ∑ j ∈ S, w j * dist (d j) c < r := by
    have hlt : ∑ j ∈ S, w j * dist (d j) c < ∑ j ∈ S, w j * r := by
      refine Finset.sum_lt_sum_of_nonempty hS_ne fun j hj ↦ ?_
      have hj_ne : w j ≠ 0 := (Finset.mem_filter.1 hj).2
      have hj_pos : 0 < w j := lt_of_le_of_ne (hw0 j) hj_ne.symm
      exact mul_lt_mul_of_pos_left (hd j hj_ne) hj_pos
    rwa [← Finset.sum_mul, hwS, one_mul] at hlt
  have hnorm_le :
      dist (((1 - a : ℝ) : 𝕜) • K₀ + (a : 𝕜) • ∑ j, ((w j : ℝ) : 𝕜) • d j) c ≤
        (1 - a) * dist K₀ c + a * ∑ j ∈ S, w j * dist (d j) c := by
    rw [dist_eq_norm, hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 ha1), ← dist_eq_norm]
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha0]
      exact mul_le_mul_of_nonneg_left hsum_norm ha0
  have hK₀' : dist K₀ c < r := hK₀.trans (by linarith)
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
  · linarith
  · have h1 : (1 - a) * dist K₀ c < (1 - a) * r :=
      mul_lt_mul_of_pos_left hK₀' (sub_pos.2 ha1_lt)
    have h2 : a * ∑ j ∈ S, w j * dist (d j) c ≤ a * r :=
      mul_le_mul_of_nonneg_left hsum_lt.le ha0
    linarith

private lemma exists_finite_pou_cover [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ) (h : C(Fin n → I, P.FredholmGroup))
    (S : Set P.Carrier)
    (hS_approx : ∀ t, TauCeti.cubeRadius t ≤ 3 / 4 →
      ∀ ε : ℝ, 0 < ε → ∃ d ∈ S, dist d (h t).toOffset < ε) :
    ∃ (m : ℕ) (t : Fin m → Fin n → I) (rad : Fin m → ℝ) (d : Fin m → P.Carrier)
      (φ : Fin m → C(Fin n → I, ℝ)),
      (∀ j, 0 < rad j) ∧
      (∀ j, Metric.ball (h (t j)).toOffset (rad j) ⊆ P.openUnitOffset) ∧
      (∀ j, d j ∈ S) ∧
      (∀ j, dist (d j) (h (t j)).toOffset < rad j / 3) ∧
      (∀ j, tsupport (φ j) ⊆ {u | dist (h u).toOffset (h (t j)).toOffset < rad j / 3}) ∧
      Set.EqOn (∑ j, φ j) 1 {u | TauCeti.cubeRadius u ≤ 3 / 4} ∧
      (∀ j u, φ j u ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  let T : Set (Fin n → I) := {u | TauCeti.cubeRadius u ≤ 3 / 4}
  have hT_closed : IsClosed T := isClosed_le TauCeti.continuous_cubeRadius continuous_const
  have hT_compact : IsCompact T := hT_closed.isCompact
  have hr_ex : ∀ u : T, ∃ r : ℝ, 0 < r ∧ Metric.ball (h u.val).toOffset r ⊆ P.openUnitOffset :=
    fun u ↦ Metric.isOpen_iff.1 P.isOpen_openUnitOffset _ (h u.val).toOffset_mem_openUnitOffset
  choose r₀ hr₀_pos hr₀_ball using hr_ex
  have hd_ex : ∀ u : T, ∃ d : P.Carrier, d ∈ S ∧ dist d (h u.val).toOffset < r₀ u / 3 :=
    fun u ↦ hS_approx u.val u.property (r₀ u / 3) (div_pos (hr₀_pos u) (by norm_num))
  choose d₀ hd₀_mem hd₀_dist using hd_ex
  let U : T → Set (Fin n → I) :=
    fun u ↦ {v | dist (h v).toOffset (h u.val).toOffset < r₀ u / 3}
  have htoOff_cont : Continuous (fun v : Fin n → I ↦ (h v).toOffset) :=
    (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp h.continuous
  have hU_open : ∀ u : T, IsOpen (U u) := fun u ↦
    Metric.isOpen_ball.preimage htoOff_cont
  have hT_cov : T ⊆ ⋃ u : T, U u := fun v hv ↦ by
    refine Set.mem_iUnion.2 ⟨⟨v, hv⟩, ?_⟩
    change dist (h v).toOffset (h v).toOffset < r₀ ⟨v, hv⟩ / 3
    rw [dist_self]
    exact div_pos (hr₀_pos ⟨v, hv⟩) (by norm_num)
  obtain ⟨F_cov, hF_cov⟩ := hT_compact.elim_finite_subcover U hU_open hT_cov
  let m : ℕ := F_cov.card
  let e := F_cov.equivFin
  let t : Fin m → Fin n → I := fun j ↦ (e.symm j).val.val
  let rad : Fin m → ℝ := fun j ↦ r₀ (e.symm j).val
  let d : Fin m → P.Carrier := fun j ↦ d₀ (e.symm j).val
  let s : Fin m → Set (Fin n → I) := fun j ↦ U (e.symm j).val
  have hs_open : ∀ j : Fin m, IsOpen (s j) := fun j ↦ hU_open (e.symm j).val
  have hT_sub : T ⊆ ⋃ j : Fin m, s j := fun v hv ↦ by
    obtain ⟨u, huF, hvu⟩ := Set.mem_iUnion₂.1 (hF_cov hv)
    refine Set.mem_iUnion.2 ⟨e ⟨u, huF⟩, ?_⟩
    change v ∈ U (e.symm (e ⟨u, huF⟩)).val
    rw [e.symm_apply_apply]
    exact hvu
  obtain ⟨φ, hφ_supp, hφ_sum, hφ_Icc, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hs_open hT_compact hT_sub
  exact ⟨m, t, rad, d, φ,
    fun j ↦ hr₀_pos _, fun j ↦ hr₀_ball _, fun j ↦ hd₀_mem _, fun j ↦ hd₀_dist _,
    hφ_supp, hφ_sum, fun j u ↦ hφ_Icc j u⟩

private lemma exists_homotopic_pou_approx [CompleteSpace E]
    {Δ : ℕ+ → ℕ} (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+)
    (n : ℕ) (h : C(Fin n → I, P.FredholmGroup))
    (hh_collar : ∀ t, 1 / 2 ≤ TauCeti.cubeRadius t → h t ∈ F.finiteGLSubgroup P N₀)
    (S : Set P.Carrier)
    (hS_approx : ∀ t, TauCeti.cubeRadius t ≤ 3 / 4 →
      ∀ ε : ℝ, 0 < ε → ∃ d ∈ S, dist d (h t).toOffset < ε) :
    ∃ (m : ℕ) (d : Fin m → P.Carrier), (∀ j, d j ∈ S) ∧
      ∃ h' : C(Fin n → I, P.FredholmGroup),
        h.HomotopicRel h' (Cube.boundary (Fin n)) ∧
        ∀ t, (h' t).toOffset ∈ F.matrixSubmodule P N₀ ⊔ Submodule.span 𝕜 (Set.range d) := by
  obtain ⟨m, t, rad, d, φ, hrad_pos, hrad_ball, hd_mem, hd_dist, hφ_supp, hφ_sum, hφ_Icc⟩ :=
    exists_finite_pou_cover P n h S hS_approx
  let g_pou : (Fin n → I) → P.Carrier := fun u ↦ ∑ j : Fin m, ((φ j u : ℝ) : 𝕜) • d j
  have hg_pou_cont : Continuous g_pou :=
    continuous_finset_sum_fun Finset.univ (fun j u ↦ ((φ j u : ℝ) : 𝕜) • d j) fun j _ ↦
      Continuous.smul (f := fun u : Fin n → I ↦ ((φ j u : ℝ) : 𝕜)) (g := fun _ ↦ d j)
        (RCLike.continuous_ofReal.comp (φ j).continuous) continuous_const
  let cut : (Fin n → I) → ℝ := fun u ↦ (radialCutoff (TauCeti.cubeRadius u) : ℝ)
  have hcut_cont : Continuous cut :=
    continuous_subtypeVal.comp (continuous_radialCutoff.comp TauCeti.continuous_cubeRadius)
  let K_interp : I × (Fin n → I) → P.Carrier := fun p ↦
    ((1 - (p.1 : ℝ) * cut p.2 : ℝ) : 𝕜) • (h p.2).toOffset +
      (((p.1 : ℝ) * cut p.2 : ℝ) : 𝕜) • g_pou p.2
  have hK_interp_cont : Continuous K_interp := by
    have ha : Continuous (fun p : I × (Fin n → I) ↦ (p.1 : ℝ) * cut p.2) :=
      (continuous_subtypeVal.comp continuous_fst).mul (hcut_cont.comp continuous_snd)
    have hK₀ : Continuous (fun p : I × (Fin n → I) ↦ (h p.2).toOffset) :=
      (NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp
        (h.continuous.comp continuous_snd)
    have hgp : Continuous (fun p : I × (Fin n → I) ↦ g_pou p.2) :=
      hg_pou_cont.comp continuous_snd
    have hsub : Continuous (fun p : I × (Fin n → I) ↦ 1 - (p.1 : ℝ) * cut p.2) :=
      continuous_const.sub ha
    have hc1 : Continuous (fun p : I × (Fin n → I) ↦
        ((1 - (p.1 : ℝ) * cut p.2 : ℝ) : 𝕜) • (h p.2).toOffset) :=
      Continuous.smul (f := fun p : I × (Fin n → I) ↦ ((1 - (p.1 : ℝ) * cut p.2 : ℝ) : 𝕜))
        (RCLike.continuous_ofReal.comp hsub) hK₀
    have hc2 : Continuous (fun p : I × (Fin n → I) ↦
        (((p.1 : ℝ) * cut p.2 : ℝ) : 𝕜) • g_pou p.2) :=
      Continuous.smul (f := fun p : I × (Fin n → I) ↦ (((p.1 : ℝ) * cut p.2 : ℝ) : 𝕜))
        (RCLike.continuous_ofReal.comp ha) hgp
    exact hc1.add hc2
  have hK_interp_open : ∀ p : I × (Fin n → I), K_interp p ∈ P.openUnitOffset := fun ⟨s, u⟩ ↦ by
    by_cases hu : 3 / 4 ≤ TauCeti.cubeRadius u
    · have hcut0 : cut u = 0 := radialCutoff_eq_zero_of_le hu
      have hEq : K_interp (s, u) = (h u).toOffset := by
        simp [K_interp, hcut0]
      rw [hEq]
      exact (h u).toOffset_mem_openUnitOffset
    · have huT : u ∈ {v : Fin n → I | TauCeti.cubeRadius v ≤ 3 / 4} := le_of_not_ge hu
      have hsum_eq : ∑ j : Fin m, φ j u = 1 := by
        simpa [Finset.sum_apply] using hφ_sum huT
      let S_u : Finset (Fin m) := Finset.univ.filter (fun j ↦ φ j u ≠ 0)
      have hS_u_ne : S_u.Nonempty := by
        by_contra hne
        have hzero : ∀ j : Fin m, φ j u = 0 := fun j ↦ by
          by_contra hne_j
          exact hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hne_j⟩⟩
        rw [Finset.sum_eq_zero fun j _ ↦ hzero j] at hsum_eq
        norm_num at hsum_eq
      obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image S_u rad hS_u_ne
      have hi₀_supp : u ∈ tsupport (φ i₀) :=
        subset_tsupport (φ i₀) (Finset.mem_filter.1 hi₀).2
      have hKu : dist (h u).toOffset (h (t i₀)).toOffset < rad i₀ / 3 := hφ_supp i₀ hi₀_supp
      have hd_i₀ : ∀ j : Fin m, φ j u ≠ 0 → dist (d j) (h (t i₀)).toOffset < rad i₀ :=
        fun j hj ↦ by
          have hjS : j ∈ S_u := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
          have hrad_le : rad j ≤ rad i₀ := hi₀_max j hjS
          have hj_supp : u ∈ tsupport (φ j) := subset_tsupport (φ j) hj
          have h1 : dist (h u).toOffset (h (t j)).toOffset < rad j / 3 := hφ_supp j hj_supp
          have h2 : dist (d j) (h (t j)).toOffset < rad j / 3 := hd_dist j
          calc dist (d j) (h (t i₀)).toOffset
              ≤ dist (d j) (h (t j)).toOffset + dist (h (t j)).toOffset (h u).toOffset +
                  dist (h u).toOffset (h (t i₀)).toOffset := by
                    have t1 := dist_triangle (d j) (h (t j)).toOffset (h (t i₀)).toOffset
                    have t2 := dist_triangle (h (t j)).toOffset (h u).toOffset (h (t i₀)).toOffset
                    linarith
            _ < rad i₀ / 3 + rad i₀ / 3 + rad i₀ / 3 := by
                  rw [dist_comm (h (t j)).toOffset (h u).toOffset]
                  linarith
            _ = rad i₀ := by ring
      have ha0 : 0 ≤ (s : ℝ) * cut u :=
        mul_nonneg s.property.1 (radialCutoff (TauCeti.cubeRadius u)).property.1
      have ha1 : (s : ℝ) * cut u ≤ 1 := by
        have h1 : (s : ℝ) ≤ 1 := s.property.2
        have h2 : cut u ≤ 1 := (radialCutoff (TauCeti.cubeRadius u)).property.2
        nlinarith [s.property.1, (radialCutoff (TauCeti.cubeRadius u)).property.1]
      exact hrad_ball i₀
        (pou_interp_mem_ball (hrad_pos i₀) ha0 ha1 (fun j ↦ (hφ_Icc j u).1) hsum_eq hKu hd_i₀)
  let Hfun : I × (Fin n → I) → P.FredholmGroup := fun p ↦
    NormedPerturbationClass.FredholmGroup.ofOffset ⟨K_interp p, hK_interp_open p⟩
  have hH_cont : Continuous Hfun :=
    continuous_fredholmGroup_ofOffset P hK_interp_cont hK_interp_open
  let h' : C(Fin n → I, P.FredholmGroup) :=
    ⟨fun u ↦ Hfun (1, u), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  let H : h.HomotopyRel h' (Cube.boundary (Fin n)) :=
    { toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun u ↦ by
        apply NormedPerturbationClass.FredholmGroup.toOffset_injective
        simp [Hfun, K_interp]
      map_one_left := fun _ ↦ rfl
      prop' := fun s u hu ↦ by
        apply NormedPerturbationClass.FredholmGroup.toOffset_injective
        have hrad1 : TauCeti.cubeRadius u = 1 := (TauCeti.cubeRadius_eq_one_iff u).2 hu
        have hcut0 : cut u = 0 := radialCutoff_eq_zero_of_le (by linarith)
        simp [Hfun, K_interp, hcut0] }
  refine ⟨m, d, hd_mem, h', ⟨H⟩, fun u ↦ ?_⟩
  have hgpou_mem : g_pou u ∈ Submodule.span 𝕜 (Set.range d) := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hoff : (h' u).toOffset =
      ((1 - cut u : ℝ) : 𝕜) • (h u).toOffset + ((cut u : ℝ) : 𝕜) • g_pou u := by
    change (NormedPerturbationClass.FredholmGroup.ofOffset
      ⟨K_interp (1, u), hK_interp_open (1, u)⟩).toOffset = _
    rw [NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
    simp [K_interp]
  rw [hoff]
  by_cases hu : TauCeti.cubeRadius u ≤ 1 / 2
  · have hcut1 : cut u = 1 := radialCutoff_eq_one_of_le hu
    rw [hcut1, sub_self, RCLike.ofReal_zero, zero_smul, zero_add, RCLike.ofReal_one, one_smul]
    exact Submodule.mem_sup_right hgpou_mem
  · have hu_ge : 1 / 2 ≤ TauCeti.cubeRadius u := le_of_not_ge hu
    have hmat : (h u).toOffset ∈ F.matrixSubmodule P N₀ :=
      (F.mem_finiteGLSubgroup_iff P N₀).1 (hh_collar u hu_ge)
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left hmat))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hgpou_mem))

end POUApprox

section Assembly

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma finiteDimensional_sup {A B : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B] :
    FiniteDimensional 𝕜 ↥(A ⊔ B) := by
  let φ : A × B →ₗ[𝕜] E :=
    { toFun := fun p ↦ (p.1 : E) + (p.2 : E)
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c p ↦ by simp }
  have hrange : LinearMap.range φ = A ⊔ B := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a.val, a.property, b.val, b.property, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← hrange]
  exact LinearMap.finiteDimensional_range φ

private lemma finiteDimensional_iSup_fin :
    ∀ {k : ℕ} (W : Fin k → Submodule 𝕜 E),
      (∀ j, FiniteDimensional 𝕜 (W j)) → FiniteDimensional 𝕜 ↥(⨆ j : Fin k, W j)
  | 0, W, _ => by
    have hbot : (⨆ j : Fin 0, W j) = ⊥ := by
      refine le_antisymm (iSup_le fun j ↦ Fin.elim0 j) bot_le
    rw [hbot]
    infer_instance
  | k + 1, W, hW => by
    have hsplit : (⨆ j : Fin (k + 1), W j) = W 0 ⊔ ⨆ j : Fin k, W j.succ := by
      refine le_antisymm ?_ ?_
      · refine iSup_le (Fin.cases _root_.le_sup_left fun j ↦ ?_)
        exact (_root_.le_iSup (fun i : Fin k ↦ W i.succ) j).trans _root_.le_sup_right
      · exact sup_le (_root_.le_iSup W 0) (iSup_le fun j ↦ _root_.le_iSup W j.succ)
    rw [hsplit]
    have h0 : FiniteDimensional 𝕜 (W 0) := hW 0
    have htail : FiniteDimensional 𝕜 ↥(⨆ j : Fin k, W j.succ) :=
      finiteDimensional_iSup_fin (fun j ↦ W j.succ) (fun j ↦ hW j.succ)
    exact finiteDimensional_sup

private lemma matrixSubmodule_le_finiteRankSubmodule {Δ : ℕ+ → ℕ}
    (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) :
    F.matrixSubmodule P N₀ ≤ finiteRankSubmodule P := by
  intro K hK
  rw [mem_finiteRankSubmodule_iff P, LinearMap.hasFiniteRange_iff_range]
  have hK' := (F.mem_matrixSubmodule_iff P N₀).1 hK
  have hle : LinearMap.range (K.toCLM : E →ₗ[𝕜] E) ≤ F.subspace N₀ := by
    rintro _ ⟨v, rfl⟩
    have hv0 : K.toCLM (v - F.proj N₀ v) = 0 := hK'.2 _ (F.sub_proj_mem_compl N₀ v)
    rw [map_sub, sub_eq_zero] at hv0
    change K.toCLM v ∈ F.subspace N₀
    rw [hv0]
    exact hK'.1 _ (F.proj_mem_subspace N₀ v)
  have hfin : FiniteDimensional 𝕜 (LinearMap.range (K.toCLM : E →ₗ[𝕜] E)) :=
    Submodule.finiteDimensional_of_le hle
  exact (Module.Finite.iff_fg).1 hfin

private lemma quotientMkL_mem_span_of_mem_sup {Δ : ℕ+ → ℕ}
    (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) {m : ℕ}
    (d : Fin m → P.Carrier) {K : P.Carrier}
    (hK : K ∈ F.matrixSubmodule P N₀ ⊔ Submodule.span 𝕜 (Set.range d)) :
    quotientMkL P K ∈ Submodule.span 𝕜 (Set.range fun j ↦ quotientMkL P (d j)) := by
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 hK
  have hA_cl : A ∈ finiteRankClosure P :=
    finiteRankSubmodule_le_finiteRankClosure P (matrixSubmodule_le_finiteRankSubmodule P F N₀ hA)
  have hA_q : quotientMkL P A = 0 := (quotientMkL_eq_zero_iff P).2 hA_cl
  rw [map_add, hA_q, zero_add]
  have hB_map : quotientMkL P B ∈
      (Submodule.span 𝕜 (Set.range d)).map (quotientMkL P).toLinearMap :=
    Submodule.mem_map_of_mem hB
  rw [Submodule.map_span] at hB_map
  have himg : ((quotientMkL P).toLinearMap '' Set.range d) =
      Set.range fun j ↦ quotientMkL P (d j) := by
    ext q
    simp
  rwa [himg] at hB_map

private lemma range_le_sup_iSup_of_mem_sup {Δ : ℕ+ → ℕ}
    (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) {k : ℕ}
    (R : Fin k → P.Carrier) {K : P.Carrier}
    (hK : K ∈ F.matrixSubmodule P N₀ ⊔ Submodule.span 𝕜 (Set.range R)) :
    LinearMap.range (K.toCLM : E →ₗ[𝕜] E) ≤
      F.subspace N₀ ⊔ ⨆ j : Fin k, LinearMap.range ((R j).toCLM : E →ₗ[𝕜] E) := by
  let Y₁ : Submodule 𝕜 E := ⨆ j : Fin k, LinearMap.range ((R j).toCLM : E →ₗ[𝕜] E)
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 hK
  have hA' := (F.mem_matrixSubmodule_iff P N₀).1 hA
  have hA_range : ∀ v : E, A.toCLM v ∈ F.subspace N₀ := fun v ↦ by
    have hv0 : A.toCLM (v - F.proj N₀ v) = 0 := hA'.2 _ (F.sub_proj_mem_compl N₀ v)
    rw [map_sub, sub_eq_zero] at hv0
    rw [hv0]
    exact hA'.1 _ (F.proj_mem_subspace N₀ v)
  let W : Submodule 𝕜 P.Carrier :=
    { carrier := {X : P.Carrier | ∀ v : E, X.toCLM v ∈ Y₁}
      zero_mem' := fun v ↦ by simp [Y₁]
      add_mem' := fun {X Y} hX hY v ↦ by
        rw [NormedPerturbationClass.Carrier.toCLM_add, add_apply]
        exact Y₁.add_mem (hX v) (hY v)
      smul_mem' := fun c X hX v ↦ by
        rw [NormedPerturbationClass.Carrier.toCLM_smul, smul_apply]
        exact Y₁.smul_mem c (hX v) }
  have hspan_le : Submodule.span 𝕜 (Set.range R) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩ v
    exact _root_.le_iSup (fun i : Fin k ↦ LinearMap.range ((R i).toCLM : E →ₗ[𝕜] E)) j ⟨v, rfl⟩
  have hB_range : ∀ v : E, B.toCLM v ∈ Y₁ := hspan_le hB
  rintro _ ⟨v, rfl⟩
  change (A + B).toCLM v ∈ F.subspace N₀ ⊔ Y₁
  rw [NormedPerturbationClass.Carrier.toCLM_add, add_apply]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (hA_range v)) (Submodule.mem_sup_right (hB_range v))

/-- **Full cube compression relative to the cube boundary (`Δ`-flag version).**
For any normed perturbation class `P` and `Δ`-flag `F` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`,
any continuous `n`-cube `f : C(Fin n → I, P.FredholmGroup)` mapping `Cube.boundary (Fin n)` into
`F.finiteGLSubgroup P N₀` is homotopic relative to `Cube.boundary (Fin n)` to a cube `g` taking
values in `F.finiteGLSubgroup P N` for some `N ≥ N₀`. -/
theorem compress_cube_rel_boundary_deltaFlag [CompleteSpace E]
    {Δ : ℕ+ → ℕ} (P : NormedPerturbationClass 𝕜 E) (F : DeltaFlag 𝕜 E Δ) (N₀ : ℕ+) (n : ℕ)
    (f : C(Fin n → I, P.FredholmGroup))
    (hfB : ∀ t ∈ Cube.boundary (Fin n), f t ∈ F.finiteGLSubgroup P N₀) :
    ∃ N : ℕ+, N₀ ≤ N ∧ ∃ g : C(Fin n → I, P.FredholmGroup),
      f.HomotopicRel g (Cube.boundary (Fin n)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N := by
  let f₁ : C(Fin n → I, P.FredholmGroup) := f.comp (collarMap n)
  have hf₁_hom : f.HomotopicRel f₁ (Cube.boundary (Fin n)) := collar_homotopy n f
  have hf₁_collar : ∀ t, 1 / 2 ≤ TauCeti.cubeRadius t → f₁ t ∈ F.finiteGLSubgroup P N₀ :=
    fun t ht ↦ hfB (collarMap n t) (collarMap_mem_boundary ht)
  obtain ⟨m, d, -, f₂, hf₂_hom, hf₂_sup⟩ :=
    exists_homotopic_pou_approx P F N₀ n f₁ hf₁_collar Set.univ
      fun t _ ε hε ↦ ⟨(f₁ t).toOffset, trivial, by simpa using hε⟩
  let V : Submodule 𝕜 (P.Carrier ⧸ finiteRankClosure P) :=
    Submodule.span 𝕜 (Set.range fun j : Fin m ↦ quotientMkL P (d j))
  have hV_fin : FiniteDimensional 𝕜 V :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hf₂V : ∀ t, quotientMkL P (f₂ t).toOffset ∈ V :=
    fun t ↦ quotientMkL_mem_span_of_mem_sup P F N₀ d (hf₂_sup t)
  have hf₂B : ∀ t ∈ Cube.boundary (Fin n), quotientMkL P (f₂ t).toOffset = 0 := fun t ht ↦ by
    have hft : f₂ t = f t := by
      rw [← hf₂_hom.fst_eq_snd ht, ← hf₁_hom.fst_eq_snd ht]
    rw [hft]
    have hmat : (f t).toOffset ∈ F.matrixSubmodule P N₀ :=
      (F.mem_finiteGLSubgroup_iff P N₀).1 (hfB t ht)
    exact (quotientMkL_eq_zero_iff P).2
      (finiteRankSubmodule_le_finiteRankClosure P
        (matrixSubmodule_le_finiteRankSubmodule P F N₀ hmat))
  obtain ⟨f₃, hf₃_hom, hf₃_cl⟩ := quotientLift_cube P V n f₂ hf₂V hf₂B
  let f₄ : C(Fin n → I, P.FredholmGroup) := f₃.comp (collarMap n)
  have hf₄_hom : f₃.HomotopicRel f₄ (Cube.boundary (Fin n)) := collar_homotopy n f₃
  have hf₄_collar : ∀ t, 1 / 2 ≤ TauCeti.cubeRadius t → f₄ t ∈ F.finiteGLSubgroup P N₀ :=
    fun t ht ↦ by
      have hbd : collarMap n t ∈ Cube.boundary (Fin n) := collarMap_mem_boundary ht
      have heq : f₄ t = f (collarMap n t) := by
        change f₃ (collarMap n t) = f (collarMap n t)
        rw [← hf₃_hom.fst_eq_snd hbd, ← hf₂_hom.fst_eq_snd hbd, ← hf₁_hom.fst_eq_snd hbd]
      rw [heq]
      exact hfB (collarMap n t) hbd
  have hf₄_approx : ∀ t, TauCeti.cubeRadius t ≤ 3 / 4 →
      ∀ ε : ℝ, 0 < ε → ∃ R ∈ (finiteRankSubmodule P : Set P.Carrier), dist R (f₄ t).toOffset < ε :=
    fun t _ ε hε ↦ by
      have hcl : (f₄ t).toOffset ∈ finiteRankClosure P := hf₃_cl (collarMap n t)
      rw [finiteRankClosure_def P] at hcl
      obtain ⟨R, hRmem, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
      exact ⟨R, hRmem, by rwa [dist_comm]⟩
  obtain ⟨k, R, hR_fin, f₅, hf₅_hom, hf₅_sup⟩ :=
    exists_homotopic_pou_approx P F N₀ n f₄ hf₄_collar (finiteRankSubmodule P : Set P.Carrier)
      hf₄_approx
  let Y₀ : Submodule 𝕜 E :=
    F.subspace N₀ ⊔ ⨆ j : Fin k, LinearMap.range ((R j).toCLM : E →ₗ[𝕜] E)
  have hY₀_fin : FiniteDimensional 𝕜 Y₀ := by
    have htail : FiniteDimensional 𝕜 ↥(⨆ j : Fin k, LinearMap.range ((R j).toCLM : E →ₗ[𝕜] E)) :=
      finiteDimensional_iSup_fin _ fun j ↦ by
        have hfg : (R j).toCLM.toLinearMap.HasFiniteRange :=
          (mem_finiteRankSubmodule_iff P).1 (hR_fin j)
        exact (Module.Finite.iff_fg).2 (LinearMap.hasFiniteRange_iff_range.1 hfg)
    have hhead : FiniteDimensional 𝕜 (F.subspace N₀) := F.finiteDimensional N₀
    exact finiteDimensional_sup
  have hf₅_Y : ∀ t, LinearMap.range ((f₅ t).toOffset.toCLM : E →ₗ[𝕜] E) ≤ Y₀ :=
    fun t ↦ range_le_sup_iSup_of_mem_sup P F N₀ R (hf₅_sup t)
  have hf₅_B : ∀ t ∈ Cube.boundary (Fin n), f₅ t ∈ F.finiteGLSubgroup P N₀ := fun t ht ↦ by
    have heq : f₅ t = f t := by
      rw [← hf₅_hom.fst_eq_snd ht, ← hf₄_hom.fst_eq_snd ht, ← hf₃_hom.fst_eq_snd ht,
        ← hf₂_hom.fst_eq_snd ht, ← hf₁_hom.fst_eq_snd ht]
    rw [heq]
    exact hfB t ht
  obtain ⟨N, hN₀, g, hfg, hgN⟩ :=
    compress_finiteRank_cube_rel_boundary_deltaFlag P F N₀ n f₅ hf₅_B ⟨Y₀, hY₀_fin, hf₅_Y⟩
  have htot : f.HomotopicRel g (Cube.boundary (Fin n)) :=
    ((((hf₁_hom.trans hf₂_hom).trans hf₃_hom).trans hf₄_hom).trans hf₅_hom).trans hfg
  exact ⟨N, hN₀, g, htot, hgN⟩

/-- **Full cube compression relative to the cube boundary (`NatFlag` version).**
For any normed perturbation class `P` and `ℕ`-flag `F` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`,
any continuous `n`-cube `f : C(Fin n → I, P.FredholmGroup)` taking boundary values in `GL(N₀)` is
homotopic relative to `Cube.boundary (Fin n)` to a cube `g` taking values in `GL(N)` for some
`N ≥ N₀`. -/
theorem compress_cube_rel_boundary [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) (N₀ : ℕ+) (n : ℕ)
    (f : C(Fin n → unitInterval, P.FredholmGroup))
    (hfB : ∀ t ∈ Cube.boundary (Fin n), f t ∈ F.finiteGLSubgroup P N₀) :
    ∃ N : ℕ+, N₀ ≤ N ∧ ∃ g : C(Fin n → unitInterval, P.FredholmGroup),
      f.HomotopicRel g (Cube.boundary (Fin n)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N :=
  compress_cube_rel_boundary_deltaFlag P F N₀ n f hfB

end Assembly

section Witness

private def diagHalfOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * x n,
          (lp.memℓp x).mono' fun n ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (pow_nonneg (by positivity) _)]
            have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            exact mul_le_of_le_one_left (abs_nonneg _) hpow⟩
      map_add' := fun x y ↦ by
        ext n
        change (2 : ℝ)⁻¹ ^ (n + 1) * (x + y) n =
          (2 : ℝ)⁻¹ ^ (n + 1) * x n + (2 : ℝ)⁻¹ ^ (n + 1) * y n
        rw [FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change (2 : ℝ)⁻¹ ^ (n + 1) * (c • x) n = c * ((2 : ℝ)⁻¹ ^ (n + 1) * x n)
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    (1 / 2)
    (fun x ↦ by
      refine (lp.norm_mono (by norm_num) fun n ↦ ?_).trans
        ((lp.norm_const_smul_le (by norm_num) (1 / 2 : ℝ) x).trans_eq (by
          rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]))
      change ‖(2 : ℝ)⁻¹ ^ (n + 1) * x n‖ ≤ ‖(1 / 2 : ℝ) * x n‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (by positivity) _),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 2 := by
        rw [pow_succ']
        nlinarith [pow_le_one₀ (n := n) (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]
      exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _))

private lemma diagHalfOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagHalfOp x n = (2 : ℝ)⁻¹ ^ (n + 1) * x n := by
  rw [diagHalfOp, LinearMap.mkContinuous_apply]
  rfl

private def diagHalfTrunc (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ i ∈ Finset.range m,
    ((2 : ℝ)⁻¹ ^ (i + 1)) •
      ((lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i).comp
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i))

private lemma diagHalfTrunc_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagHalfTrunc m x n = if n < m then (2 : ℝ)⁻¹ ^ (n + 1) * x n else 0 := by
  dsimp only [diagHalfTrunc]
  rw [sum_apply, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ i ∈ Finset.range m,
      (((2 : ℝ)⁻¹ ^ (i + 1) •
        ((lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i).comp
          (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i))) x) n =
        if n = i then (2 : ℝ)⁻¹ ^ (i + 1) * x i else 0 := fun i _ ↦ by
    rw [smul_apply, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.evalCLM_apply]
    change (2 : ℝ)⁻¹ ^ (i + 1) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) n = _
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs with hni
    · subst hni; rfl
    · simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hnm
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hni
      simp [hni.symm]
    · intro hn
      exact absurd (Finset.mem_range.2 hnm) hn
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.1 hi
    have hni : n ≠ i := fun h ↦ hnm (h ▸ him)
    simp [hni]

private lemma isCompactOperator_diagHalfOp : IsCompactOperator diagHalfOp := by
  have hfin : ∀ m : ℕ, IsCompactOperator (diagHalfTrunc m) := fun m ↦ by
    apply LinearMap.HasFiniteRange.isCompactOperator
    rw [LinearMap.hasFiniteRange_iff_range]
    let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      Submodule.span ℝ (Set.image (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ))
        (Finset.range m))
    have hS_fin : FiniteDimensional ℝ S :=
      FiniteDimensional.span_of_finite ℝ
        ((Finset.range m).finite_toSet.image
          (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)))
    have hle : LinearMap.range (diagHalfTrunc m : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] _) ≤ S := by
      rintro _ ⟨x, rfl⟩
      change diagHalfTrunc m x ∈ S
      dsimp only [diagHalfTrunc]
      rw [sum_apply]
      refine Submodule.sum_mem S fun i hi ↦ ?_
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        lp.singleContinuousLinearMap_apply, lp.evalCLM_apply]
      have hsingle : lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i) =
          x i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ) := by
        ext k
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
        split_ifs <;> ring
      change (2 : ℝ)⁻¹ ^ (i + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i) ∈ S
      rw [hsingle]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩))
    exact (Module.Finite.iff_fg).1 (Submodule.finiteDimensional_of_le hle)
  have hbound : ∀ m : ℕ, ‖diagHalfOp - diagHalfTrunc m‖ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := fun m ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hle : ‖(diagHalfOp - diagHalfTrunc m) x‖ ≤ ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) • x‖ := by
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      change |diagHalfOp x n - diagHalfTrunc m x n| ≤ |(2 : ℝ)⁻¹ ^ (m + 1) * x n|
      rw [diagHalfOp_apply, diagHalfTrunc_apply]
      split_ifs with hnm
      · rw [sub_self, abs_zero]
        exact abs_nonneg _
      · rw [sub_zero, abs_mul, abs_mul,
          abs_of_nonneg (a := (2 : ℝ)⁻¹ ^ (n + 1)) (by positivity),
          abs_of_nonneg (a := (2 : ℝ)⁻¹ ^ (m + 1)) (by positivity)]
        have hmn : m ≤ n := Nat.le_of_not_lt hnm
        have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    exact hle.trans ((lp.norm_const_smul_le (by norm_num) ((2 : ℝ)⁻¹ ^ (m + 1)) x).trans_eq (by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)]))
  have htend : Tendsto diagHalfTrunc atTop (𝓝 diagHalfOp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m ↦ norm_nonneg _) (fun m ↦ by rw [norm_sub_rev]; exact hbound m)
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hfin)

/- **Non-degenerate concrete witness on `ℓ²(ℕ, ℝ)`.**
For `E = ℓ²(ℕ, ℝ)` with the canonical Hilbert-basis `ℕ`-flag and the compact Banach perturbation
class, there exists a continuous `1`-cube `f : C(Fin 1 → I, P.FredholmGroup)` taking boundary
values in `GL(1)` whose midpoint offset `(f (fun _ ↦ 1/2)).toOffset` is non-finite-rank (hence
outside `finiteRankSubmodule P` and outside `GL(m)` for every `m : ℕ+`), yet `f` is homotopic
relative to `Cube.boundary (Fin 1)` to a `1`-cube `g` valued in `GL(N)` for some `N ≥ 1`. -/
private theorem compress_cube_rel_boundary_realL2_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    let F := hilbertBasisNatFlag b
    let P := (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass
    ¬ FiniteDimensional ℝ E ∧
      ∃ f : C(Fin 1 → I, P.FredholmGroup),
        (∀ t ∈ Cube.boundary (Fin 1), f t ∈ F.finiteGLSubgroup P 1) ∧
        ((f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)).toOffset ∉ finiteRankSubmodule P) ∧
        (∀ m : ℕ+, f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) ∉ F.finiteGLSubgroup P m) ∧
        ∃ N : ℕ+, 1 ≤ N ∧ ∃ g : C(Fin 1 → I, P.FredholmGroup),
          f.HomotopicRel g (Cube.boundary (Fin 1)) ∧ ∀ t, g t ∈ F.finiteGLSubgroup P N := by
  intro E b F P
  have hinf : ¬ FiniteDimensional ℝ E := F.not_finiteDimensional
  have hK₀_mem : diagHalfOp ∈ P.toSubmodule := by
    change diagHalfOp ∈ P.toPerturbationClass
    rw [BanachPerturbationClass.toNormedPerturbationClass_toPerturbationClass,
      mem_compactBanachPerturbationClass_iff]
    exact isCompactOperator_diagHalfOp
  let K₀_P : P.Carrier := ⟨diagHalfOp, hK₀_mem⟩
  have hK₀_norm : ‖diagHalfOp‖ < 1 := by
    have hle : ‖diagHalfOp‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
        have h1 : ‖diagHalfOp x‖ ≤ ‖(1 / 2 : ℝ) • x‖ :=
          lp.norm_mono (by norm_num) fun n ↦ by
            change |diagHalfOp x n| ≤ |(1 / 2 : ℝ) * x n|
            rw [diagHalfOp_apply, abs_mul, abs_mul,
              abs_of_nonneg (pow_nonneg (by positivity) _),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 2 := by
              rw [pow_succ']
              nlinarith [pow_le_one₀ (n := n) (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)]
            exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        exact h1.trans ((lp.norm_const_smul_le (by norm_num) (1 / 2 : ℝ) x).trans_eq (by
          rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))
    linarith
  let wt : (Fin 1 → I) → ℝ := fun t ↦ (t 0 : ℝ) * (1 - (t 0 : ℝ))
  have hwt_cont : Continuous wt :=
    (continuous_subtypeVal.comp (continuous_apply 0)).mul
      (continuous_const.sub (continuous_subtypeVal.comp (continuous_apply 0)))
  have hwt_mem : ∀ t : Fin 1 → I, wt t • K₀_P ∈ P.openUnitOffset := fun t ↦ by
    rw [NormedPerturbationClass.mem_openUnitOffset_iff, NormedPerturbationClass.inclL_apply,
      NormedPerturbationClass.Carrier.toCLM_smul]
    have hlt : ‖-(wt t • diagHalfOp)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      have hnonneg : 0 ≤ wt t := mul_nonneg (t 0).property.1 (sub_nonneg.2 (t 0).property.2)
      have hle1 : wt t ≤ 1 := by
        have ht0 : (t 0 : ℝ) ≤ 1 := (t 0).property.2
        have ht1 : 1 - (t 0 : ℝ) ≤ 1 := sub_le_self 1 (t 0).property.1
        nlinarith
      rw [abs_of_nonneg hnonneg]
      calc wt t * ‖diagHalfOp‖ ≤ 1 * ‖diagHalfOp‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = ‖diagHalfOp‖ := one_mul _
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
  have hmid_nfr : (f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)).toOffset ∉
      finiteRankSubmodule P := by
    intro hmem
    let t₀ : Fin 1 → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hrange_fin : FiniteDimensional ℝ (LinearMap.range ((f t₀).toOffset.toCLM : E →ₗ[ℝ] E)) :=
      (Module.Finite.iff_fg).2
        (LinearMap.hasFiniteRange_iff_range.1 ((mem_finiteRankSubmodule_iff P).1 hmem))
    have hsingle_mem : ∀ n : ℕ,
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
          LinearMap.range ((f t₀).toOffset.toCLM : E →ₗ[ℝ] E) := fun n ↦ by
      refine ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (4 * (2 : ℝ) ^ (n + 1)), ?_⟩
      have hoff : (f t₀).toOffset = wt t₀ • K₀_P :=
        NormedPerturbationClass.FredholmGroup.toOffset_ofOffset _
      have hwt_val : wt t₀ = 1 / 4 := by norm_num [wt, t₀]
      change (f t₀).toOffset.toCLM
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (4 * (2 : ℝ) ^ (n + 1))) =
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
      rw [hoff, NormedPerturbationClass.Carrier.toCLM_smul, smul_apply, hwt_val]
      ext k
      change (1 / 4 : ℝ) *
          (diagHalfOp (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (4 * (2 : ℝ) ^ (n + 1))) k) =
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) k
      rw [diagHalfOp_apply]
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs with hnk
      · subst hnk
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        calc (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1) * (4 * (2 : ℝ) ^ (k + 1)))
            = ((1 / 4 : ℝ) * 4) * ((2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ (k + 1)) := by ring
          _ = 1 := by rw [hpow]; norm_num
      · ring
    have hli : LinearIndependent ℝ (fun n : ℕ ↦
        (⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), hsingle_mem n⟩ :
          LinearMap.range ((f t₀).toOffset.toCLM : E →ₗ[ℝ] E))) := by
      have hli₀ : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ) : ℕ → E) :=
        lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)
      exact hli₀.of_comp (LinearMap.range ((f t₀).toOffset.toCLM : E →ₗ[ℝ] E)).subtype
    exact Infinite.not_finite hli.finite
  have hmid_gl : ∀ m : ℕ+, f (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) ∉ F.finiteGLSubgroup P m :=
    fun m hm ↦ hmid_nfr (matrixSubmodule_le_finiteRankSubmodule P F m
      ((F.mem_finiteGLSubgroup_iff P m).1 hm))
  obtain ⟨N, hN, g, hfg, hgN⟩ := compress_cube_rel_boundary P F 1 1 f hfB
  exact ⟨hinf, f, hfB, hmid_nfr, hmid_gl, N, hN, g, hfg, hgN⟩

end Witness

end PaperLib.ContinuousLinearMap.DeltaFlag
