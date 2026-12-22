module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension

/-!
# Uniform Equidistribution, `(t, d)`-Sequences, and Domain Retention

This module formalizes uniform equidistribution of sequences on bounded domains in
`EuclideanSpace ℝ (Fin d)`, proves the `b`-adic and dyadic box frequency criteria on the unit
cube, establishes affine-box transfer of equidistribution, defines base-`b` `(t, d)`-sequences and
proves their equidistribution on `[0, 1)^d`, and proves equidistribution of retained subsequences
on bounded domains with null frontier.

## Main declarations

- `QMC.unitOpenCube`, `QMC.unitHalfOpenBox`, `QMC.unitClosedBox`, `QMC.bAdicBoxVec`,
  `QMC.bAdicBox`, `QMC.dyadicBox`: canonical unit cubes and `b`-adic/dyadic subboxes in
  `EuclideanSpace ℝ (Fin d)`.
- `QMC.IsEquidistributedOn`, `QMC.IsEquidistributedOn.tendsto_of_continuousOn`: equidistribution
  on bounded sets and extension to functions continuous on the closure via Tietze extension.
- `QMC.isEquidistributedOn_unitHalfOpenBox_of_bAdicBox`,
  `QMC.isEquidistributedOn_unitCube_of_dyadicBox`, `QMC.IsEquidistributedOn.comp_affineBox`:
  `b`-adic/dyadic box frequency criteria and affine-box transfer.
- `QMC.IsTSequence`, `QMC.isEquidistributedOn_unitHalfOpenBox_of_isTSequence`: base-`b`
  `(t, d)`-sequences and their equidistribution on `[0, 1)^d`.
- `QMC.retainInSet`, `QMC.tendsto_retained_of_isEquidistributedOn_of_ae_subset`,
  `QMC.tendsto_retained_of_isEquidistributedOn_of_frontier_null`: domain-retention limit theorem
  for subsequences falling inside bounded null-frontier subsets.

## References

* Fanze Kong, Zhouyuan Qin, Shuangquan Xie, *Energetic Variational Deep Learning for Solving
  High-Dimensional Stationary Fokker-Planck Equations*, arXiv:2610.03325 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace QMC

/-! ### Unit cubes, `b`-adic subboxes, and `IsEquidistributedOn` -/

/-- The open `d`-dimensional unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitOpenCube (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.PDE.openBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)

lemma unitOpenCube_def (d : ℕ) :
    unitOpenCube d = TauCeti.PDE.openBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

@[simp, grind =] lemma mem_unitOpenCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitOpenCube d ↔ ∀ j, 0 < x j ∧ x j < 1 := by
  rw [unitOpenCube_def, TauCeti.PDE.mem_openBox_iff]

/-- The half-open `d`-dimensional unit cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitHalfOpenBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, 0 ≤ x j ∧ x j < 1}

lemma unitHalfOpenBox_def (d : ℕ) :
    unitHalfOpenBox d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 ≤ x j ∧ x j < 1} := rfl

@[simp, grind =] lemma mem_unitHalfOpenBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHalfOpenBox d ↔ ∀ j, 0 ≤ x j ∧ x j < 1 := Iff.rfl

/-- The closed `d`-dimensional unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitClosedBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1}

lemma unitClosedBox_def (d : ℕ) :
    unitClosedBox d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := rfl

@[simp, grind =] lemma mem_unitClosedBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitClosedBox d ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := Iff.rfl

/-- A `b`-adic subbox `∏ j, [c j / b^(k j), (c j + 1) / b^(k j))` in `EuclideanSpace ℝ (Fin d)`. -/
def bAdicBoxVec (b : ℕ) {d : ℕ} (k c : Fin d → ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, (c j : ℝ) / (b : ℝ) ^ k j ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j}

lemma bAdicBoxVec_def (b : ℕ) {d : ℕ} (k c : Fin d → ℕ) :
    bAdicBoxVec b k c = {x : EuclideanSpace ℝ (Fin d) | ∀ j,
      (c j : ℝ) / (b : ℝ) ^ k j ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j} := rfl

@[simp, grind =] lemma mem_bAdicBoxVec_iff (b : ℕ) {d : ℕ} (k c : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ bAdicBoxVec b k c ↔
      ∀ j, (c j : ℝ) / (b : ℝ) ^ k j ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j :=
  Iff.rfl

/-- A uniform-resolution `b`-adic subbox `∏ j, [c j / b^k, (c j + 1) / b^k)`. -/
def bAdicBox (b : ℕ) {d : ℕ} (k : ℕ) (c : Fin d → ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  bAdicBoxVec b (fun _ ↦ k) c

lemma bAdicBox_def (b : ℕ) {d : ℕ} (k : ℕ) (c : Fin d → ℕ) :
    bAdicBox b k c = bAdicBoxVec b (fun _ ↦ k) c := rfl

@[simp, grind =] lemma mem_bAdicBox_iff (b : ℕ) {d : ℕ} (k : ℕ) (c : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ bAdicBox b k c ↔
      ∀ j, (c j : ℝ) / (b : ℝ) ^ k ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k := Iff.rfl

/-- A dyadic subbox `∏ j, [c j / 2^k, (c j + 1) / 2^k)` in `EuclideanSpace ℝ (Fin d)`. -/
def dyadicBox {d : ℕ} (k : ℕ) (c : Fin d → ℕ) : Set (EuclideanSpace ℝ (Fin d)) := bAdicBox 2 k c

lemma dyadicBox_def {d : ℕ} (k : ℕ) (c : Fin d → ℕ) : dyadicBox k c = bAdicBox 2 k c := rfl

@[simp, grind =] lemma mem_dyadicBox_iff {d : ℕ} (k : ℕ) (c : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ dyadicBox k c ↔
      ∀ j, (c j : ℝ) / (2 : ℝ) ^ k ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := Iff.rfl

lemma unitOpenCube_subset_unitHalfOpenBox (d : ℕ) :
    (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitHalfOpenBox d :=
  fun _ hx j ↦ let h := mem_unitOpenCube_iff.1 hx j; ⟨h.1.le, h.2⟩

lemma unitHalfOpenBox_subset_unitClosedBox (d : ℕ) :
    unitHalfOpenBox d ⊆ unitClosedBox d := fun _ hx j ↦ ⟨(hx j).1, (hx j).2.le⟩

lemma isClosed_unitClosedBox (d : ℕ) : IsClosed (unitClosedBox d) := by
  rw [unitClosedBox_def, show {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j ∧ x j ≤ 1} by ext x; simp]
  exact isClosed_iInter fun j ↦ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

lemma isCompact_unitClosedBox (d : ℕ) : IsCompact (unitClosedBox d) := by
  have hsub : unitClosedBox d ⊆ (TauCeti.PDE.openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 2) :
      Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff]
    exact fun j ↦ ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hcomp := ((TauCeti.PDE.isBounded_openBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 2)).subset
    hsub).isCompact_closure
  rwa [(isClosed_unitClosedBox d).closure_eq] at hcomp

private lemma measurableSet_coord_box {d : ℕ} (P : Fin d → ℝ → Prop)
    (hP : ∀ i, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | P i (x i)}) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, P i (x i)} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, P i (x i)} =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | P i (x i)} by ext x; simp]
  exact MeasurableSet.iInter hP

lemma measurableSet_unitHalfOpenBox (d : ℕ) : MeasurableSet (unitHalfOpenBox d) :=
  measurableSet_coord_box (fun _ t ↦ 0 ≤ t ∧ t < 1) fun j ↦
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ j).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ j).measurable measurable_const)

lemma measurableSet_bAdicBoxVec (b : ℕ) {d : ℕ} (k c : Fin d → ℕ) :
    MeasurableSet (bAdicBoxVec b k c) :=
  measurableSet_coord_box (fun j t ↦
      (c j : ℝ) / (b : ℝ) ^ k j ≤ t ∧ t < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j) fun j ↦
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ j).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ j).measurable measurable_const)

lemma measurableSet_bAdicBox (b : ℕ) {d : ℕ} (k : ℕ) (c : Fin d → ℕ) :
    MeasurableSet (bAdicBox b k c) := measurableSet_bAdicBoxVec b (fun _ ↦ k) c

private lemma volume_box_of_Ico {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} =
      ENNReal.ofReal (∏ i : Fin d, (b i - a i)) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i ↦ Set.Ico (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i < b i} := by ext x; simp
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp_rw [Real.volume_Ico]; rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (hab i)]

lemma volume_unitOpenCube (d : ℕ) :
    volume (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [unitOpenCube_def, TauCeti.PDE.volume_openBox (fun _ ↦ zero_le_one)]; simp

lemma volume_unitHalfOpenBox (d : ℕ) : volume (unitHalfOpenBox d) = 1 := by
  rw [unitHalfOpenBox_def, volume_box_of_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)]; simp

lemma volume_bAdicBox {b d : ℕ} (hb : 0 < b) (k : ℕ) (c : Fin d → ℕ) :
    volume (bAdicBox b k c) = ENNReal.ofReal ((b : ℝ)⁻¹ ^ (d * k)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [bAdicBox_def, bAdicBoxVec_def,
    volume_box_of_Ico _ _ (fun j ↦ by gcongr; exact_mod_cast Nat.le_succ (c j))]
  congr 1
  have hterm : ∀ j : Fin d,
      ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k - (c j : ℝ) / (b : ℝ) ^ k = (b : ℝ)⁻¹ ^ k := fun j ↦ by
    push_cast; rw [inv_pow]; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k d]

lemma bAdicBox_subset_unitHalfOpenBox {b d k : ℕ} (hb : 0 < b) {c : Fin d → ℕ}
    (hc : ∀ j, c j < b ^ k) : bAdicBox b k c ⊆ unitHalfOpenBox d := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  intro x hx j; refine ⟨le_trans (by positivity) (hx j).1, (hx j).2.trans_le ?_⟩
  rw [div_le_one (by positivity)]; exact_mod_cast (hc j : c j + 1 ≤ b ^ k)

/-- Equidistribution of a sequence `X : ℕ → EuclideanSpace ℝ (Fin d)` on a subset `S`: all points
lie in `S`, `0 < volume.real S`, and empirical averages over `Finset.range N` converge to the
normalized Lebesgue integral `(volume.real S)⁻¹ ∫ x in S, f x` for every continuous function `f`. -/
def IsEquidistributedOn (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ n, X n ∈ S) ∧ 0 < volume.real S ∧
    ∀ f : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun N : ℕ ↦ (volume.real S / (N : ℝ)) * ∑ i ∈ Finset.range N, f (X i))
        atTop (nhds (∫ x in S, f x))

lemma isEquidistributedOn_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsEquidistributedOn d S X ↔
      (∀ n, X n ∈ S) ∧ 0 < volume.real S ∧
        ∀ f : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
          Tendsto (fun N : ℕ ↦ (volume.real S / (N : ℝ)) * ∑ i ∈ Finset.range N, f (X i))
            atTop (nhds (∫ x in S, f x)) := Iff.rfl

/-- Equidistribution on `S` extends from globally continuous maps to any function continuous on
`closure S`, via Tietze extension on the closed set `closure S`. -/
theorem IsEquidistributedOn.tendsto_of_continuousOn {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : IsEquidistributedOn d S X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure S)) :
    Tendsto (fun N : ℕ ↦ (volume.real S / (N : ℝ)) * ∑ i ∈ Finset.range N, f (X i))
      atTop (nhds (∫ x in S, f x)) := by
  let f₀ : ContinuousMap (closure S) ℝ :=
    ⟨(closure S).domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq isClosed_closure
  have hge : ∀ x ∈ closure S, g x = f x := fun x hx ↦ DFunLike.congr_fun hg ⟨x, hx⟩
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, f (X i) = ∑ i ∈ Finset.range N, g (X i) :=
    fun N ↦ Finset.sum_congr rfl fun i _ ↦ (hge (X i) (subset_closure (hX.1 i))).symm
  have hae : ∀ᵐ x ∂(volume.restrict S), x ∈ closure S := by
    rw [ae_iff]; change (volume.restrict S) (closure S)ᶜ = 0
    rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet,
      Set.inter_comm, ← Set.sdiff_eq, Set.sdiff_eq_empty.2 subset_closure, measure_empty]
  have hint : ∫ x in S, f x = ∫ x in S, g x :=
    integral_congr_ae (hae.mono fun x hx ↦ (hge x hx).symm)
  simpa only [hsum, hint] using hX.2.2 g

/-- **Base-`b` box criterion for equidistribution on `[0, 1)^d`**: if `X` lies in `[0, 1)^d` and
for every `k : ℕ` and `c : Fin d → ℕ` (`c j < b^k`) the empirical frequency in `bAdicBox b k c`
converges to `(b : ℝ)⁻¹ ^ (d * k)`, then `X` is equidistributed on `[0, 1)^d`. -/
theorem isEquidistributedOn_unitHalfOpenBox_of_bAdicBox {b d : ℕ} (hb : 1 < b)
    {X : ℕ → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, X n ∈ unitHalfOpenBox d)
    (hfreq : ∀ (k : ℕ) (c : Fin d → ℕ), (∀ j, c j < b ^ k) →
      Tendsto (fun N : ℕ ↦
        (((@Finset.filter ℕ (fun n ↦ X n ∈ bAdicBox b k c) (Classical.decPred _)
          (Finset.range N)).card : ℝ) / (N : ℝ)))
        atTop (nhds ((b : ℝ)⁻¹ ^ (d * k)))) :
    IsEquidistributedOn d (unitHalfOpenBox d) X := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hvol_one : volume.real (unitHalfOpenBox d) = 1 := by
    simp [Measure.real_def, volume_unitHalfOpenBox]
  refine ⟨hX, by rw [hvol_one]; exact zero_lt_one, fun f ↦ ?_⟩
  rw [hvol_one]; simp_rw [one_div]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_unitClosedBox d).uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε / 4) (by linarith)
  have hbinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (Real.sqrt d + 1) * (b : ℝ)⁻¹ ^ k < δ :=
    ((by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.2 hbpos.le) hbinv_lt) :
      Tendsto (fun k : ℕ ↦ (Real.sqrt d + 1) * (b : ℝ)⁻¹ ^ k) atTop (nhds 0)).eventually
      (gt_mem_nhds hδpos)).exists
  let I : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (b ^ k)
  let xc : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ WithLp.toLp 2 fun j ↦ (c j : ℝ) / (b : ℝ) ^ k
  have hxc_mem : ∀ c ∈ I, xc c ∈ unitClosedBox d := fun c hc j ↦ ⟨by positivity, by
    change (c j : ℝ) / (b : ℝ) ^ k ≤ 1; rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.mem_range.1 (Fintype.mem_piFinset.1 hc j)).le⟩
  have hdist_box : ∀ c ∈ I, ∀ x ∈ bAdicBox b k c, dist x (xc c) < δ := fun c _ x hx ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ j : Fin d, ‖(x - xc c) j‖ ^ 2 ≤ ((b : ℝ)⁻¹ ^ k) ^ 2 := fun j ↦ by
      have hxj := hx j
      have hsub : 0 ≤ x j - xc c j ∧ x j - xc c j < (b : ℝ)⁻¹ ^ k := by
        change 0 ≤ x j - (c j : ℝ) / (b : ℝ) ^ k ∧ x j - (c j : ℝ) / (b : ℝ) ^ k < (b : ℝ)⁻¹ ^ k
        have hdiff : ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k - (c j : ℝ) / (b : ℝ) ^ k =
            (b : ℝ)⁻¹ ^ k := by push_cast; rw [inv_pow]; ring
        exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg hsub.1]
      exact pow_le_pow_left₀ hsub.1 hsub.2.le 2
    have hsum_le : ∑ j : Fin d, ‖(x - xc c) j‖ ^ 2 ≤ (d : ℝ) * ((b : ℝ)⁻¹ ^ k) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hsqrt_le : √(∑ j : Fin d, ‖(x - xc c) j‖ ^ 2) ≤ Real.sqrt d * (b : ℝ)⁻¹ ^ k :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)])
    have hp : 0 < (b : ℝ)⁻¹ ^ k := by positivity
    exact lt_of_le_of_lt hsqrt_le ((by nlinarith :
      Real.sqrt d * (b : ℝ)⁻¹ ^ k < (Real.sqrt d + 1) * (b : ℝ)⁻¹ ^ k).trans hk)
  have hpart : ∀ x ∈ unitHalfOpenBox d, ∃! c ∈ I, x ∈ bAdicBox b k c := fun x hx ↦ by
    let c₀ : Fin d → ℕ := fun j ↦ Nat.floor (x j * (b : ℝ) ^ k)
    have hc₀_mem : c₀ ∈ I := Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 (by
      rw [Nat.floor_lt (mul_nonneg (hx j).1 (by positivity))]
      calc x j * (b : ℝ) ^ k < 1 * (b : ℝ) ^ k := mul_lt_mul_of_pos_right (hx j).2 (by positivity)
        _ = ((b ^ k : ℕ) : ℝ) := by push_cast; ring)
    have hx_mem : x ∈ bAdicBox b k c₀ := fun j ↦ by
      have h0 : 0 ≤ x j * (b : ℝ) ^ k := mul_nonneg (hx j).1 (by positivity)
      exact ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le h0),
        (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
    refine ⟨c₀, ⟨hc₀_mem, hx_mem⟩, fun c ⟨_, hxc⟩ ↦ ?_⟩
    ext j; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k ≤ (c₀ j : ℝ) / (b : ℝ) ^ k := by
        gcongr; exact_mod_cast hlt
      linarith [(hxc j).2, (hx_mem j).1]
    · have h1 : ((c₀ j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k ≤ (c j : ℝ) / (b : ℝ) ^ k := by
        gcongr; exact_mod_cast hgt
      linarith [(hx_mem j).2, (hxc j).1]
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ c ∈ I, if x ∈ bAdicBox b k c then f (xc c) else 0
  have hg_close : ∀ x ∈ unitHalfOpenBox d, |f x - g x| < ε / 4 := fun x hx ↦ by
    obtain ⟨c₀, ⟨hc₀I, hxc₀⟩, huniq⟩ := hpart x hx
    have hgx : g x = f (xc c₀) := by
      dsimp only [g]
      rw [Finset.sum_eq_single c₀ (fun c hc hne ↦ by
        by_cases hxc : x ∈ bAdicBox b k c
        · exact absurd (huniq c ⟨hc, hxc⟩) hne
        · simp [hxc]) (fun hnot ↦ absurd hc₀I hnot)]
      simp [hxc₀]
    rw [hgx, ← Real.dist_eq]
    exact hδ x (unitHalfOpenBox_subset_unitClosedBox d hx) (xc c₀) (hxc_mem c₀ hc₀I)
      (hdist_box c₀ hc₀I x hxc₀)
  have hind : ∀ c : Fin d → ℕ, (fun x ↦ if x ∈ bAdicBox b k c then f (xc c) else 0) =
      (bAdicBox b k c).indicator (fun _ ↦ f (xc c)) := fun c ↦ by ext x; simp [Set.indicator]
  have hint_term : ∀ c ∈ I, IntegrableOn
      (fun x ↦ if x ∈ bAdicBox b k c then f (xc c) else 0) (unitHalfOpenBox d) volume := by
    intro c _
    rw [hind c]
    exact (integrableOn_const (C := f (xc c))
      (by rw [volume_unitHalfOpenBox]; exact ENNReal.one_ne_top)).indicator
      (measurableSet_bAdicBox b k c)
  have hg_int_eq : ∫ x in unitHalfOpenBox d, g x = ∑ c ∈ I, (b : ℝ)⁻¹ ^ (d * k) * f (xc c) := by
    change ∫ x in unitHalfOpenBox d, ∑ c ∈ I, (if x ∈ bAdicBox b k c then f (xc c) else 0) = _
    rw [integral_finsetSum I hint_term]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsub := bAdicBox_subset_unitHalfOpenBox (by omega) fun j ↦
      Finset.mem_range.1 (Fintype.mem_piFinset.1 hc j)
    rw [hind c, setIntegral_indicator (measurableSet_bAdicBox b k c),
      Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, Measure.real_def,
      volume_bAdicBox (by omega), ENNReal.toReal_ofReal (by positivity)]
  have hf_int : IntegrableOn f (unitHalfOpenBox d) volume :=
    (f.continuous.continuousOn.integrableOn_compact (isCompact_unitClosedBox d)).mono_set
      (unitHalfOpenBox_subset_unitClosedBox d)
  have hint_diff : |(∫ x in unitHalfOpenBox d, f x) - (∫ x in unitHalfOpenBox d, g x)| ≤ ε / 4 := by
    rw [← integral_sub hf_int (integrable_finsetSum I hint_term)]
    have hfin : IsFiniteMeasure (volume.restrict (unitHalfOpenBox d)) :=
      ⟨by simp [volume_unitHalfOpenBox]⟩
    calc |∫ x in unitHalfOpenBox d, (f x - g x)|
        ≤ ∫ x in unitHalfOpenBox d, |f x - g x| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in unitHalfOpenBox d, (ε / 4 : ℝ) := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const (ε / 4))
          (by rw [EventuallyLE, ae_restrict_iff' (measurableSet_unitHalfOpenBox d)]
              exact Eventually.of_forall fun x hx ↦ (hg_close x hx).le)
      _ = (ε / 4 : ℝ) := by simp [hvol_one]
  have hfreq_g : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i))
      atTop (nhds (∫ x in unitHalfOpenBox d, g x)) := by
    rw [hg_int_eq]
    have heq : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i) =
        ∑ c ∈ I, ((((Finset.range N).filter fun i ↦ X i ∈ bAdicBox b k c).card : ℝ) / (N : ℝ)) *
          f (xc c) := fun N ↦ by
      dsimp only [g]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    simp_rw [heq]; refine tendsto_finsetSum I fun c hc ↦ ?_
    have hc_lt : ∀ j, c j < b ^ k := fun j ↦ Finset.mem_range.1 (Fintype.mem_piFinset.1 hc j)
    have hfilt : ∀ N : ℕ, ((Finset.range N).filter fun n ↦ X n ∈ bAdicBox b k c) =
        (@Finset.filter ℕ (fun n ↦ X n ∈ bAdicBox b k c) (Classical.decPred _)
          (Finset.range N)) := fun _ ↦ rfl
    simpa only [hfilt] using (hfreq k c hc_lt).mul_const (f (xc c))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hfreq_g) (ε / 4) (by linarith)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N₀) hN))
  have havg_diff : |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (X i) -
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i)| ≤ ε / 4 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hN1)]
    calc (N : ℝ)⁻¹ * |∑ i ∈ Finset.range N, (f (X i) - g (X i))|
        ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, |f (X i) - g (X i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range N, (ε / 4 : ℝ) := by
          gcongr with i _; exact (hg_close (X i) (hX i)).le
      _ = ε / 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN1.ne']
  have hmid : |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i) -
      ∫ x in unitHalfOpenBox d, g x| < ε / 4 :=
    Real.dist_eq _ _ ▸ hN₀ N (le_trans (le_max_right 1 N₀) hN)
  rw [Real.dist_eq]
  have htri2 : |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i) - ∫ x in unitHalfOpenBox d, f x| ≤
      |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i) - ∫ x in unitHalfOpenBox d, g x| +
        |(∫ x in unitHalfOpenBox d, g x) - ∫ x in unitHalfOpenBox d, f x| := abs_sub_le _ _ _
  rw [abs_sub_comm (∫ x in unitHalfOpenBox d, g x)] at htri2
  linarith [abs_sub_le ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (X i))
    ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i)) (∫ x in unitHalfOpenBox d, f x)]

/-- **Dyadic box criterion for equidistribution on `(0, 1)^d`**: if `X` stays in `unitOpenCube d`
and empirical frequencies in every dyadic subbox `dyadicBox k c` (`c j < 2^k`) converge to
`(2⁻¹ : ℝ) ^ (d * k)`, then `X` is equidistributed on `unitOpenCube d`. -/
theorem isEquidistributedOn_unitCube_of_dyadicBox {d : ℕ}
    {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, X n ∈ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))
    (hfreq : ∀ (k : ℕ) (c : Fin d → ℕ), (∀ j, c j < 2 ^ k) →
      Tendsto (fun N : ℕ ↦
        (((@Finset.filter ℕ (fun n ↦ X n ∈ dyadicBox k c) (Classical.decPred _)
          (Finset.range N)).card : ℝ) / (N : ℝ)))
        atTop (nhds ((2⁻¹ : ℝ) ^ (d * k)))) :
    IsEquidistributedOn d (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) X := by
  have heq := isEquidistributedOn_unitHalfOpenBox_of_bAdicBox (b := 2) (by omega)
    (fun n ↦ unitOpenCube_subset_unitHalfOpenBox d (hX n))
    (fun k c hc ↦ by simpa [dyadicBox_def] using hfreq k c hc)
  have hvol_o : volume.real (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    simp [Measure.real_def, volume_unitOpenCube]
  have hvol_h : volume.real (unitHalfOpenBox d) = 1 := by
    simp [Measure.real_def, volume_unitHalfOpenBox]
  have hae : (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] unitHalfOpenBox d :=
    ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 (unitOpenCube_subset_unitHalfOpenBox d),
      measure_empty], by
      rw [measure_sdiff (unitOpenCube_subset_unitHalfOpenBox d)
        (unitOpenCube d).isOpen.measurableSet.nullMeasurableSet
        (by rw [volume_unitOpenCube]; exact ENNReal.one_ne_top),
        volume_unitOpenCube, volume_unitHalfOpenBox, tsub_self]⟩
  refine ⟨hX, by rw [hvol_o]; exact zero_lt_one, fun f ↦ ?_⟩
  rw [hvol_o, setIntegral_congr_set hae]; simpa [hvol_h] using heq.2.2 f

/-- Affine scaling from `unitOpenCube d` onto an arbitrary nonempty open box `openBox a b` preserves
equidistribution. -/
theorem IsEquidistributedOn.comp_affineBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : IsEquidistributedOn d (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) X) :
    IsEquidistributedOn d (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d)))
      (fun n ↦ WithLp.toLp 2 fun i ↦ a i + (b i - a i) * X n i) := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 fun i ↦ a i + (b i - a i) * y i
  have hΦ_cont : Continuous Φ := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_const.add
      (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
  have hΦ_mem : ∀ n, Φ (X n) ∈ (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    intro n; rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff]; intro i
    have h01 := mem_unitOpenCube_iff.1 (hX.1 n) i
    have hba : 0 < b i - a i := sub_pos.2 (hab i)
    change a i < a i + (b i - a i) * X n i ∧ a i + (b i - a i) * X n i < b i
    constructor <;> nlinarith [h01.1, h01.2]
  have hprod_pos : 0 < ∏ i : Fin d, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.2 (hab i)
  have hvol_box : volume.real (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, (b i - a i) := by
    rw [Measure.real_def, TauCeti.PDE.volume_openBox (fun i ↦ (hab i).le),
      ENNReal.toReal_ofReal hprod_pos.le]
  have hvol_unit : volume.real (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    simp [Measure.real_def, volume_unitOpenCube]
  refine ⟨hΦ_mem, hvol_box ▸ hprod_pos, fun f ↦ ?_⟩
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ a i + (b i - a i) * y i
  have he_unit : Measure.map e (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) := by
    have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =
        (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [e, unitOpenCube_def]
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).map_eq
  have he_box : Measure.map e
      (volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) =
      Measure.pi fun i : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i)) := by
    have hpre : e ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) =
        (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [e]
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).map_eq
  have hφ_meas : Measurable φ := measurable_pi_iff.2 fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have h1d : ∀ (i : Fin d) (s : Set ℝ), MeasurableSet s →
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
        ((fun t ↦ a i + (b i - a i) * t) ⁻¹' s) = ENNReal.ofReal (b i - a i)⁻¹ *
          ((volume : Measure ℝ).restrict (Set.Ioo (a i) (b i))) s := fun i s hs ↦ by
    have hba : b i - a i ≠ 0 := (sub_pos.2 (hab i)).ne'
    have hba_pos : 0 < b i - a i := sub_pos.2 (hab i)
    have hpre_i : (fun t ↦ a i + (b i - a i) * t) ⁻¹' (s ∩ Set.Ioo (a i) (b i)) =
        (fun t ↦ a i + (b i - a i) * t) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by nlinarith, by nlinarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by nlinarith, by nlinarith⟩⟩
    rw [Measure.restrict_apply (hs.preimage (by fun_prop)), ← hpre_i, Measure.restrict_apply hs]
    let g1 : ℝ → ℝ := fun t ↦ (b i - a i) * t; let g2 : ℝ → ℝ := fun t ↦ a i + t
    have hmul_app : volume (g1 ⁻¹' (g2 ⁻¹' (s ∩ Set.Ioo (a i) (b i)))) =
        ENNReal.ofReal |(b i - a i)⁻¹| * volume (g2 ⁻¹' (s ∩ Set.Ioo (a i) (b i))) := by
      have h := congrArg (fun μ : Measure ℝ ↦ μ (g2 ⁻¹' (s ∩ Set.Ioo (a i) (b i))))
        (Real.map_volume_mul_left hba)
      rwa [Measure.map_apply (by fun_prop)
        ((hs.inter measurableSet_Ioo).preimage (by fun_prop))] at h
    change volume (g1 ⁻¹' (g2 ⁻¹' (s ∩ Set.Ioo (a i) (b i)))) = _
    rw [hmul_app, abs_of_pos (inv_pos.2 hba_pos),
      (measurePreserving_add_left (volume : Measure ℝ) (a i)).measure_preimage
        (hs.inter measurableSet_Ioo).nullMeasurableSet]
  let ν' : Fin d → Measure ℝ := fun i ↦
    ENNReal.ofReal (b i - a i)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i))
  have hfin_ν' : ∀ i, IsFiniteMeasure (ν' i) := fun i ↦ ⟨by
    simp only [ν', smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hmap : Measure.map Φ (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) =
      ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ •
        volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    have hmap_pi : Measure.map φ
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) =
        Measure.pi ν' := (Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply hφ_meas (.univ_pi hs),
        show φ ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i ↦ (fun t ↦ a i + (b i - a i) * t) ⁻¹' (s i)
          by ext y; simp [φ], Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simpa [ν', smul_apply, smul_eq_mul] using h1d i (s i) (hs i)).symm
    have hsmul_pi : ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ •
        (Measure.pi fun i : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i))) =
        Measure.pi ν' := (Measure.pi_eq fun s hs ↦ by
      rw [smul_apply, smul_eq_mul, Measure.pi_pi,
        show ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ =
            ∏ i : Fin d, ENNReal.ofReal (b i - a i)⁻¹ by
          rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg]
          exact fun i _ ↦ (inv_pos.2 (sub_pos.2 (hab i))).le, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [ν', smul_eq_mul]).symm
    have hmap_e := congrArg (Measure.map e.symm) (by
      rw [Measure.map_map e.measurable hΦ_cont.measurable,
        show e ∘ Φ = φ ∘ e by ext y i; simp [e, Φ, φ],
        ← Measure.map_map hφ_meas e.measurable, he_unit, hmap_pi,
        Measure.map_smul _ e.measurable.aemeasurable, he_box, hsmul_pi] :
      Measure.map e (Measure.map Φ
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))) =
      Measure.map e (ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ •
        volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id, Measure.map_id] at hmap_e
  have hint_eq : (∏ i : Fin d, (b i - a i)) *
      ∫ y in (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))), f (Φ y) =
      ∫ z in (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))), f z := by
    rw [← integral_map hΦ_cont.aemeasurable f.continuous.aestronglyMeasurable,
      hmap, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
  have hrew : (fun N : ℕ ↦ (volume.real (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin d))) /
      (N : ℝ)) * ∑ i ∈ Finset.range N, f (Φ (X i))) =
      fun N : ℕ ↦ (∏ i : Fin d, (b i - a i)) *
        ((volume.real (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) / (N : ℝ)) *
          ∑ i ∈ Finset.range N, (f.comp ⟨Φ, hΦ_cont⟩) (X i)) := by
    ext N; rw [hvol_box, hvol_unit]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]; ring
  rw [hrew, ← hint_eq]; exact tendsto_const_nhds.mul (hX.2.2 (f.comp ⟨Φ, hΦ_cont⟩))

/-! ### Base-`b` `(t, d)`-sequences and equidistribution -/

/-- A sequence `x : ℕ → Fin d → ℝ` is a base-`b` `(t, d)`-sequence if every point lies in
`[0, 1)^d` and for every `m ≥ t`, every block index `r`, and every elementary interval of
dimensions `k : Fin d → ℕ` with `∑ j, k j = m - t`, exactly `b ^ t` points among
`{x (r * b^m + i) | 0 ≤ i < b^m}` fall in each elementary subbox. -/
def IsTSequence (b t d : ℕ) (x : ℕ → Fin d → ℝ) : Prop :=
  (∀ n j, x n j ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ m, t ≤ m → ∀ (r : ℕ) (k : Fin d → ℕ), ∑ j, k j = m - t →
      ∀ c : Fin d → ℕ, (∀ j, c j < b ^ k j) →
        (@Finset.filter ℕ (fun i ↦ ∀ j : Fin d, x (r * b ^ m + i) j ∈
            Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j))
          (Classical.decPred _) (Finset.range (b ^ m))).card = b ^ t

lemma isTSequence_def (b t d : ℕ) (x : ℕ → Fin d → ℝ) :
    IsTSequence b t d x ↔
      (∀ n j, x n j ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ m, t ≤ m → ∀ (r : ℕ) (k : Fin d → ℕ), ∑ j, k j = m - t →
          ∀ c : Fin d → ℕ, (∀ j, c j < b ^ k j) →
            (@Finset.filter ℕ (fun i ↦ ∀ j : Fin d, x (r * b ^ m + i) j ∈
                Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j))
              (Classical.decPred _) (Finset.range (b ^ m))).card = b ^ t := Iff.rfl

/-- Every base-`b` `(t, d)`-sequence (`1 < b`) is equidistributed on `[0, 1)^d`. -/
theorem isEquidistributedOn_unitHalfOpenBox_of_isTSequence {b t d : ℕ} (hb : 1 < b)
    {x : ℕ → Fin d → ℝ} (hx : IsTSequence b t d x) :
    IsEquidistributedOn d (unitHalfOpenBox d) (fun n ↦ WithLp.toLp 2 (x n)) := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  refine isEquidistributedOn_unitHalfOpenBox_of_bAdicBox hb (fun n j ↦ hx.1 n j) fun k c hc ↦ ?_
  let m : ℕ := t + d * k
  have hm_ge : t ≤ m := Nat.le_add_right t (d * k)
  have hsum_k : ∑ _ : Fin d, k = m - t := by
    simp [m, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  let P : ℕ → Prop := fun n ↦ WithLp.toLp 2 (x n) ∈ bAdicBox b k c
  have hbm_pos : 0 < b ^ m := pow_pos (by omega) m
  have hblock : ∀ r : ℕ, ((Finset.range (b ^ m)).filter fun i ↦ P (r * b ^ m + i)).card =
      b ^ t := fun r ↦ by
    have hts := hx.2 m hm_ge r (fun _ ↦ k) hsum_k c (fun j ↦ hc j)
    simpa only [P, mem_bAdicBox_iff, Set.mem_Ico, Finset.filter_congr_decidable] using hts
  have hcount_blocks : ∀ Q : ℕ, ((Finset.range (Q * b ^ m)).filter P).card = Q * b ^ t := by
    intro Q; induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul]
      let f_emb : ℕ ↪ ℕ := ⟨fun i ↦ Q * b ^ m + i, fun _ _ h ↦ Nat.add_left_cancel h⟩
      have hsplit : Finset.range (Q * b ^ m + b ^ m) =
          Finset.range (Q * b ^ m) ∪ (Finset.range (b ^ m)).map f_emb := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map]
        refine ⟨fun hn ↦ if hlt : n < Q * b ^ m then Or.inl hlt else Or.inr
          ⟨n - Q * b ^ m, by omega, by change Q * b ^ m + (n - Q * b ^ m) = n; omega⟩, ?_⟩
        rintro (hn | ⟨i, hi, heq⟩)
        · exact Nat.lt_add_right _ hn
        · rw [← heq]; exact Nat.add_lt_add_left hi _
      have hdisj : Disjoint (Finset.range (Q * b ^ m)) ((Finset.range (b ^ m)).map f_emb) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        obtain ⟨i, _, heq⟩ := Finset.mem_map.1 hn2
        change Q * b ^ m + i = n at heq; rw [Finset.mem_range] at hn1; omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, Finset.filter_map,
        Finset.card_map]
      have hblk : ((Finset.range (b ^ m)).filter (P ∘ f_emb)).card = b ^ t := by
        change ((Finset.range (b ^ m)).filter fun i ↦ P (Q * b ^ m + i)).card = b ^ t
        exact hblock Q
      rw [hblk, Nat.succ_mul]
  have hbounds : ∀ N : ℕ, ((N / b ^ m : ℕ) : ℝ) * (b ^ t : ℝ) ≤
      (((@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card : ℝ)) ∧
      (((@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card : ℝ)) ≤
        ((N / b ^ m : ℕ) : ℝ) * (b ^ t : ℝ) + (b ^ m : ℝ) := fun N ↦ by
    set Q := N / b ^ m
    have hdiv : Q * b ^ m + N % b ^ m = N := by rw [mul_comm]; exact Nat.div_add_mod N (b ^ m)
    have hR : N % b ^ m < b ^ m := Nat.mod_lt N hbm_pos
    have hlow : Q * b ^ t ≤ ((Finset.range N).filter P).card := by
      rw [← hcount_blocks Q]; exact Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (by rw [← hdiv]; exact Nat.le_add_right _ _)))
    have hsub2 : (Finset.range N).filter P ⊆
        (Finset.range (Q * b ^ m)).filter P ∪ Finset.Ico (Q * b ^ m) N := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact if hlt : n < Q * b ^ m then Or.inl ⟨hlt, hn.2⟩ else Or.inr ⟨by omega, hn.1⟩
    have hhi : ((Finset.range N).filter P).card ≤ Q * b ^ t + b ^ m :=
      (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by
        rw [hcount_blocks Q, Nat.card_Ico, ← hdiv, Nat.add_sub_cancel_left]
        exact Nat.add_le_add_left hR.le _))
    simpa only [Finset.filter_congr_decidable] using
      And.intro (by exact_mod_cast hlow) (by exact_mod_cast hhi)
  have hlim_ratio : (b ^ t : ℝ) / (b ^ m : ℝ) = (b : ℝ)⁻¹ ^ (d * k) := by
    rw [inv_pow, show m = t + d * k from rfl, pow_add]
    have hbt_ne : (b : ℝ) ^ t ≠ 0 := pow_ne_zero t hbpos.ne'; field_simp
  have hlo_t : Tendsto (fun N : ℕ ↦ (b ^ t : ℝ) / (b ^ m : ℝ) - (b ^ t : ℝ) / (N : ℝ))
      atTop (nhds ((b : ℝ)⁻¹ ^ (d * k))) := by
    rw [hlim_ratio]; simpa only [sub_zero] using (tendsto_const_nhds (x := (b : ℝ)⁻¹ ^ (d * k))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hhi_t : Tendsto (fun N : ℕ ↦ (b ^ t : ℝ) / (b ^ m : ℝ) + (b ^ m : ℝ) / (N : ℝ))
      atTop (nhds ((b : ℝ)⁻¹ ^ (d * k))) := by
    rw [hlim_ratio]; simpa only [add_zero] using (tendsto_const_nhds (x := (b : ℝ)⁻¹ ^ (d * k))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hbm_posR : (0 : ℝ) < (b ^ m : ℝ) := by positivity
    have hQ_ge : (N : ℝ) / (b ^ m : ℝ) - 1 < ((N / b ^ m : ℕ) : ℝ) := by
      have hdiv_lt : (N : ℝ) < (((N / b ^ m : ℕ) : ℝ) + 1) * (b ^ m : ℝ) := by
        exact_mod_cast (by have := Nat.lt_mul_div_succ N hbm_pos; linarith)
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hbm_posR]; linarith
    have h1 := (hbounds N).1
    calc (b ^ t : ℝ) / (b ^ m : ℝ) - (b ^ t : ℝ) / (N : ℝ)
        = (((N : ℝ) / (b ^ m : ℝ) - 1) * (b ^ t : ℝ)) / (N : ℝ) := by field_simp
      _ ≤ (((N / b ^ m : ℕ) : ℝ) * (b ^ t : ℝ)) / (N : ℝ) := by gcongr
      _ ≤ ((@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ) := by
          gcongr
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hbm_posR : (0 : ℝ) < (b ^ m : ℝ) := by positivity
    have hQ_le : ((N / b ^ m : ℕ) : ℝ) ≤ (N : ℝ) / (b ^ m : ℝ) := by
      rw [le_div_iff₀ hbm_posR]; exact_mod_cast Nat.div_mul_le_self N (b ^ m)
    have h2 := (hbounds N).2
    calc ((@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)
        ≤ (((N / b ^ m : ℕ) : ℝ) * (b ^ t : ℝ) + (b ^ m : ℝ)) / (N : ℝ) := by gcongr
      _ ≤ ((N : ℝ) / (b ^ m : ℝ) * (b ^ t : ℝ) + (b ^ m : ℝ)) / (N : ℝ) := by gcongr
      _ = (b ^ t : ℝ) / (b ^ m : ℝ) + (b ^ m : ℝ) / (N : ℝ) := by field_simp

/-! ### Domain retention on null-frontier domains -/

/-- Subsequence `k ↦ X (Nat.nth (fun i ↦ X i ∈ Ω) k)` retaining only those points of `X` that lie
in `Ω`. -/
noncomputable def retainInSet {α : Type*} (X : ℕ → α) (Ω : Set α) (k : ℕ) : α :=
  X (Nat.nth (fun i ↦ X i ∈ Ω) k)

lemma retainInSet_def {α : Type*} (X : ℕ → α) (Ω : Set α) (k : ℕ) :
    retainInSet X Ω k = X (Nat.nth (fun i ↦ X i ∈ Ω) k) := rfl

private lemma tendsto_weighted_indicator_of_isEquidistributedOn {d : ℕ}
    {B Ω : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : IsEquidistributedOn d B X) (hΩB : volume (Ω \ B) = 0)
    (hΩ_bd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume.real Ω)
    (hΩ_fr : volume (frontier Ω) = 0) (f : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun N : ℕ ↦ (volume.real B / (N : ℝ)) * ∑ i ∈ Finset.range N, Ω.indicator f (X i))
      atTop (nhds (∫ x in Ω, f x)) := by
  classical
  let K := closure Ω; let U := interior Ω
  have hK_closed : IsClosed K := isClosed_closure
  have hK_compact : IsCompact K := hΩ_bd.isCompact_closure
  have hΩ_ne : Ω.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.1 hemp, measureReal_empty] at hΩ_pos
    exact lt_irrefl 0 hΩ_pos
  have hK_ne : K.Nonempty := hΩ_ne.mono subset_closure
  have hKU_null : volume (K \ U) = 0 := hΩ_fr
  have hΩ_meas : NullMeasurableSet Ω volume := by
    have hnull := measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure) hKU_null
    rw [← Set.union_sdiff_cancel (interior_subset (s := Ω))]
    exact isOpen_interior.nullMeasurableSet.union (NullMeasurableSet.of_null hnull)
  have hBK_ae : B ∩ K =ᵐ[volume] Ω := ae_eq_set.2
    ⟨measure_mono_null (show (B ∩ K) \ Ω ⊆ K \ U from fun x hx ↦
        ⟨hx.1.2, fun hxU ↦ hx.2 (interior_subset hxU)⟩) hKU_null,
      measure_mono_null (show Ω \ (B ∩ K) ⊆ Ω \ B from fun x hx ↦
        ⟨hx.1, fun hxB ↦ hx.2 ⟨hxB, subset_closure hx.1⟩⟩) hΩB⟩
  have hBU_ae : B ∩ U =ᵐ[volume] Ω := ae_eq_set.2
    ⟨by rw [Set.sdiff_eq_empty.2 (Set.inter_subset_right.trans interior_subset), measure_empty],
      measure_mono_null (show Ω \ (B ∩ U) ⊆ (Ω \ B) ∪ (K \ U) from fun x hx ↦ if hxB : x ∈ B
        then Or.inr ⟨subset_closure hx.1, fun hxU ↦ hx.2 ⟨hxB, hxU⟩⟩ else Or.inl ⟨hx.1, hxB⟩)
        (measure_union_null hΩB hKU_null)⟩
  have tendsto_nonneg : ∀ g : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ, (∀ x, 0 ≤ g x) →
      Tendsto (fun N : ℕ ↦ (volume.real B / (N : ℝ)) * ∑ i ∈ Finset.range N, Ω.indicator g (X i))
        atTop (nhds (∫ x in Ω, g x)) := fun g hg_nonneg ↦ by
    obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_closedBall 0
    let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun m x ↦ max 0 (1 - Metric.infDist x K * ((m : ℝ) + 1))
    let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun m x ↦ if Uᶜ.Nonempty then min 1 (Metric.infDist x Uᶜ * ((m : ℝ) + 1)) else 1
    have hφ_cont : ∀ m, Continuous (φ m) := fun m ↦ continuous_const.max
      (continuous_const.sub ((Metric.continuous_infDist_pt K).mul continuous_const))
    have hψ_cont : ∀ m, Continuous (ψ m) := fun m ↦ by
      dsimp only [ψ]; split_ifs
      · exact continuous_const.min ((Metric.continuous_infDist_pt Uᶜ).mul continuous_const)
      · exact continuous_const
    have hφ_bounds : ∀ m x, K.indicator (fun _ ↦ (1 : ℝ)) x ≤ φ m x ∧ φ m x ≤ 1 := fun m x ↦
      ⟨by by_cases hxK : x ∈ K
          · simp [hxK, φ, Metric.infDist_zero_of_mem hxK]
          · simp [hxK, φ],
        max_le zero_le_one (sub_le_self _ (mul_nonneg Metric.infDist_nonneg (by positivity)))⟩
    have hψ_bounds : ∀ m x, 0 ≤ ψ m x ∧ ψ m x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := fun m x ↦ by
      dsimp only [ψ]; split_ifs with hUc
      · refine ⟨le_min zero_le_one (mul_nonneg Metric.infDist_nonneg (by positivity)), ?_⟩
        by_cases hxU : x ∈ U
        · simp [hxU]
        · have hxUc : x ∈ Uᶜ := hxU; simp [hxU, Metric.infDist_zero_of_mem hxUc]
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; simp [hUc]
    have hmul_ge : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (N₀ m : ℕ),
        1 / ((N₀ : ℝ) + 1) < Metric.infDist x S → N₀ ≤ m →
        1 ≤ Metric.infDist x S * ((m : ℝ) + 1) := fun S x N₀ m hN₀ hm ↦ by
      have hm1 : (N₀ : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      calc (1 : ℝ) = (1 / ((N₀ : ℝ) + 1)) * ((N₀ : ℝ) + 1) := by field_simp
        _ ≤ Metric.infDist x S * ((m : ℝ) + 1) :=
          mul_le_mul hN₀.le hm1 (by positivity) Metric.infDist_nonneg
    have hφ_tendsto : ∀ x,
        Tendsto (fun m ↦ φ m x) atTop (nhds (K.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hxK : x ∈ K
      · simp [hxK, φ, Metric.infDist_zero_of_mem hxK]
      · simp only [Set.indicator_of_notMem hxK]
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt ((hK_closed.notMem_iff_infDist_pos hK_ne).1 hxK)
        refine tendsto_const_nhds.congr' (eventually_ge_atTop N₀ |>.mono fun m hm ↦ ?_)
        have h1 := hmul_ge K x N₀ m hN₀ hm; simp [φ]; linarith
    have hψ_tendsto : ∀ x,
        Tendsto (fun m ↦ ψ m x) atTop (nhds (U.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      dsimp only [ψ]; split_ifs with hUc
      · by_cases hxU : x ∈ U
        · simp only [Set.indicator_of_mem hxU]
          obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt
            ((isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h ↦ h hxU))
          refine tendsto_const_nhds.congr' (eventually_ge_atTop N₀ |>.mono fun m hm ↦ ?_)
          simpa using hmul_ge Uᶜ x N₀ m hN₀ hm
        · have hxUc : x ∈ Uᶜ := hxU; simp [hxU, Metric.infDist_zero_of_mem hxUc]
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; simp [hUc]
    let Cball := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2)
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := Cball.indicator (fun x ↦ g x)
    have hbound_int : Integrable bound (volume.restrict B) :=
      ((integrable_indicator_iff measurableSet_closedBall).2
        (g.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 2)))).restrict
    have hφ_supp : ∀ m x, x ∉ Cball → φ m x = 0 := fun m x hxC ↦ by
      have hx_gt : R + 2 < dist x 0 := by simpa [Cball, Metric.mem_closedBall] using hxC
      have hinf_ge : 2 ≤ Metric.infDist x K := (Metric.le_infDist hK_ne).2 fun y hyK ↦ by
        linarith [dist_triangle x y 0, Metric.mem_closedBall.1 (hR hyK)]
      have h1 : 1 ≤ Metric.infDist x K * ((m : ℝ) + 1) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith
      simp [φ]; linarith
    have hψ_supp : ∀ m x, x ∉ Cball → ψ m x = 0 := fun m x hxC ↦
      le_antisymm ((hψ_bounds m x).2.trans (by simp [show x ∉ U from fun h ↦ hxC
        ((interior_subset.trans subset_closure |>.trans hR |>.trans
          (Metric.closedBall_subset_closedBall (by linarith))) h)])) (hψ_bounds m x).1
    have hint_dom : ∀ (χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
        (S₀ : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S₀ → B ∩ S₀ =ᵐ[volume] Ω →
        (∀ m, Continuous (χ m)) → (∀ m x, 0 ≤ χ m x ∧ χ m x ≤ 1) →
        (∀ m x, x ∉ Cball → χ m x = 0) →
        (∀ x, Tendsto (fun m ↦ χ m x) atTop (nhds (S₀.indicator (fun _ ↦ (1 : ℝ)) x))) →
        Tendsto (fun m ↦ ∫ x in B, χ m x * g x) atTop (nhds (∫ x in Ω, g x)) :=
      fun χ S₀ hS₀_meas hBS_ae hχ_cont hχ_bd hχ_supp hχ_ten ↦ by
        have heq_lim : ∫ x in B, S₀.indicator (fun _ ↦ (1 : ℝ)) x * g x = ∫ x in Ω, g x := by
          rw [show (fun x ↦ S₀.indicator (fun _ ↦ (1 : ℝ)) x * g x) = S₀.indicator g by
                ext x; by_cases hx : x ∈ S₀ <;> simp [hx],
            setIntegral_indicator hS₀_meas, setIntegral_congr_set hBS_ae]
        rw [← heq_lim]
        refine tendsto_integral_of_dominated_convergence bound
          (fun m ↦ ((hχ_cont m).mul g.continuous).aestronglyMeasurable) hbound_int
          (fun m ↦ Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ (hχ_ten x).mul_const (g x))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_bd m x).1 (hg_nonneg x))]
        dsimp only [bound]; by_cases hxC : x ∈ Cball
        · rw [Set.indicator_of_mem hxC]; exact mul_le_of_le_one_left (hg_nonneg x) (hχ_bd m x).2
        · rw [Set.indicator_of_notMem hxC, hχ_supp m x hxC, zero_mul]
    have hφ_int_tendsto : Tendsto (fun m ↦ ∫ x in B, φ m x * g x) atTop (nhds (∫ x in Ω, g x)) :=
      hint_dom φ K isClosed_closure.measurableSet hBK_ae hφ_cont
        (fun m x ↦ ⟨le_max_left 0 _, (hφ_bounds m x).2⟩) hφ_supp hφ_tendsto
    have hψ_int_tendsto : Tendsto (fun m ↦ ∫ x in B, ψ m x * g x) atTop (nhds (∫ x in Ω, g x)) :=
      hint_dom ψ U isOpen_interior.measurableSet hBU_ae hψ_cont (fun m x ↦ ⟨(hψ_bounds m x).1,
        (hψ_bounds m x).2.trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)⟩)
        hψ_supp hψ_tendsto
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.1 hφ_int_tendsto) (ε / 2) (by linarith)
    obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.1 hψ_int_tendsto) (ε / 2) (by linarith)
    let m := max m₁ m₂
    have hmφ : ∫ x in B, φ m x * g x < (∫ x in Ω, g x) + ε / 2 := by
      have h := (abs_lt.1 (Real.dist_eq _ _ ▸ hm₁ m (le_max_left m₁ m₂))).2; linarith
    have hmψ : (∫ x in Ω, g x) - ε / 2 < ∫ x in B, ψ m x * g x := by
      have h := (abs_lt.1 (Real.dist_eq _ _ ▸ hm₂ m (le_max_right m₁ m₂))).1; linarith
    let Gφ : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
      ⟨fun x ↦ φ m x * g x, (hφ_cont m).mul g.continuous⟩
    let Gψ : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
      ⟨fun x ↦ ψ m x * g x, (hψ_cont m).mul g.continuous⟩
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 (hX.2.2 Gφ)) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 (hX.2.2 Gψ)) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    obtain ⟨h1a, h1b⟩ := abs_lt.1 (Real.dist_eq _ _ ▸ hN₁ N (le_trans (le_max_left N₁ N₂) hN))
    obtain ⟨h2a, h2b⟩ := abs_lt.1 (Real.dist_eq _ _ ▸ hN₂ N (le_trans (le_max_right N₁ N₂) hN))
    have hGφ_int : ∫ x in B, Gφ x = ∫ x in B, φ m x * g x := rfl
    have hGψ_int : ∫ x in B, Gψ x = ∫ x in B, ψ m x * g x := rfl
    rw [hGφ_int] at h1a h1b; rw [hGψ_int] at h2a h2b
    have hle_sum : ∑ i ∈ Finset.range N, Gψ (X i) ≤ ∑ i ∈ Finset.range N, Ω.indicator g (X i) :=
      Finset.sum_le_sum fun i _ ↦ by
        change ψ m (X i) * g (X i) ≤ _; by_cases hi : X i ∈ Ω
        · rw [Set.indicator_of_mem hi]; exact mul_le_of_le_one_left (hg_nonneg _)
            ((hψ_bounds m (X i)).2.trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _))
        · rw [Set.indicator_of_notMem hi]; have hxU : X i ∉ U := fun h ↦ hi (interior_subset h)
          have hψ0 : ψ m (X i) = 0 := le_antisymm ((hψ_bounds m _).2.trans (by simp [hxU]))
            (hψ_bounds m _).1
          simp [hψ0]
    have hsum_le : ∑ i ∈ Finset.range N, Ω.indicator g (X i) ≤ ∑ i ∈ Finset.range N, Gφ (X i) :=
      Finset.sum_le_sum fun i _ ↦ by
        change _ ≤ φ m (X i) * g (X i); by_cases hi : X i ∈ Ω
        · rw [Set.indicator_of_mem hi]; have h1K := (hφ_bounds m (X i)).1
          rw [Set.indicator_of_mem (show X i ∈ K from subset_closure hi)] at h1K
          exact le_mul_of_one_le_left (hg_nonneg _) h1K
        · rw [Set.indicator_of_notMem hi]; exact mul_nonneg (le_max_left 0 _) (hg_nonneg _)
    have hc_nonneg : 0 ≤ volume.real B / (N : ℝ) := div_nonneg hX.2.1.le (Nat.cast_nonneg N)
    have hlow_avg := mul_le_mul_of_nonneg_left hle_sum hc_nonneg
    have hhi_avg := mul_le_mul_of_nonneg_left hsum_le hc_nonneg
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  let fpos : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
    ⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩
  let fneg : ContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
    ⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩
  have hdecomp : ∀ x, f x = fpos x - fneg x := fun x ↦ by
    change f x = max (f x) 0 - max (-f x) 0; rcases le_total 0 (f x) with h | h <;> simp [h]
  have hfpos_int : IntegrableOn fpos Ω volume :=
    (fpos.continuous.continuousOn.integrableOn_compact hK_compact).mono_set subset_closure
  have hfneg_int : IntegrableOn fneg Ω volume :=
    (fneg.continuous.continuousOn.integrableOn_compact hK_compact).mono_set subset_closure
  have hint_sub : ∫ x in Ω, f x = (∫ x in Ω, fpos x) - (∫ x in Ω, fneg x) := by
    rw [← integral_sub hfpos_int hfneg_int]
    exact setIntegral_congr_ae₀ hΩ_meas (Eventually.of_forall fun x _ ↦ hdecomp x)
  have hsum_sub : ∀ N : ℕ, (volume.real B / (N : ℝ)) * ∑ i ∈ Finset.range N, Ω.indicator f (X i) =
      (volume.real B / (N : ℝ)) * ∑ i ∈ Finset.range N, Ω.indicator fpos (X i) -
        (volume.real B / (N : ℝ)) * ∑ i ∈ Finset.range N, Ω.indicator fneg (X i) := fun N ↦ by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : X i ∈ Ω <;> simp [hi, hdecomp]
  simp_rw [hsum_sub, hint_sub]
  exact (tendsto_nonneg fpos (fun x ↦ le_max_right _ _)).sub
    (tendsto_nonneg fneg (fun x ↦ le_max_right _ _))

/-- Generalization of `QMC.tendsto_retained_of_isEquidistributedOn_of_frontier_null` assuming only
`volume (Ω \ B) = 0`. -/
theorem tendsto_retained_of_isEquidistributedOn_of_ae_subset {d : ℕ}
    {B Ω : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : IsEquidistributedOn d B X) (hΩB : volume (Ω \ B) = 0)
    (hΩ_bd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume.real Ω)
    (hΩ_fr : volume (frontier Ω) = 0) :
    {i : ℕ | X i ∈ Ω}.Infinite ∧
      Tendsto (fun N : ℕ ↦
        (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
          (Finset.range N)).card : ℝ) / (N : ℝ)))
        atTop (nhds (volume.real Ω / volume.real B)) ∧
      IsEquidistributedOn d Ω (retainInSet X Ω) := by
  classical
  have h1 : Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
        (Finset.range N)).card : ℝ) / (N : ℝ)))
      atTop (nhds (volume.real Ω / volume.real B)) := by
    have hmul := (tendsto_weighted_indicator_of_isEquidistributedOn hX hΩB hΩ_bd hΩ_pos hΩ_fr
      (ContinuousMap.const _ (1 : ℝ))).const_mul (volume.real B)⁻¹
    simp only [ContinuousMap.const_apply] at hmul
    have hrew : (fun N : ℕ ↦ (volume.real B)⁻¹ * ((volume.real B / (N : ℝ)) *
          ∑ i ∈ Finset.range N, Ω.indicator (fun _ ↦ (1 : ℝ)) (X i))) =
        fun N : ℕ ↦ (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
          (Finset.range N)).card : ℝ) / (N : ℝ)) := by
      ext N; have hcard : ∑ i ∈ Finset.range N, Ω.indicator (fun _ ↦ (1 : ℝ)) (X i) =
          (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
            (Finset.range N)).card : ℝ)) := by simp [Set.indicator_apply, Finset.sum_boole]
      rw [hcard]; have hBne : volume.real B ≠ 0 := hX.2.1.ne'; field_simp [hBne]
    rw [show (volume.real B)⁻¹ * ∫ _ in Ω, (1 : ℝ) = volume.real Ω / volume.real B by
      rw [setIntegral_const, smul_eq_mul, mul_one, div_eq_inv_mul]] at hmul
    exact hmul.congr fun N ↦ congrFun hrew N
  have hinf : {i : ℕ | X i ∈ Ω}.Infinite := by
    by_contra hfin; rw [Set.not_infinite] at hfin; let M : ℕ := hfin.toFinset.card
    have hle : ∀ N ≥ 1, (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
        (Finset.range N)).card : ℝ) / (N : ℝ)) ≤ (M : ℝ) / (N : ℝ) := fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      gcongr; exact_mod_cast Finset.card_le_card fun i hi ↦ by
        rw [Finset.mem_filter] at hi; exact hfin.mem_toFinset.2 hi.2
    have hle_lim : volume.real Ω / volume.real B ≤ 0 := le_of_tendsto_of_tendsto h1
      (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (eventually_ge_atTop 1 |>.mono fun N hN ↦ hle N hN)
    exact not_lt_of_ge hle_lim (div_pos hΩ_pos hX.2.1)
  refine ⟨hinf, h1, fun k ↦ Nat.nth_mem_of_infinite hinf k, hΩ_pos, fun f ↦ ?_⟩
  let p : ℕ → Prop := fun i ↦ X i ∈ Ω; have hinf_p : (Set.ofPred p).Infinite := hinf
  let Nseq : ℕ → ℕ := fun K ↦ Nat.nth p K
  have hN_tendsto : Tendsto Nseq atTop atTop := (Nat.nth_strictMono hinf_p).tendsto_atTop
  have himg : ∀ K : ℕ, (Finset.range K).image (Nat.nth p) =
      (@Finset.filter ℕ p (Classical.decPred _) (Finset.range (Nseq K))) := fun K ↦ by
    ext i; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    refine ⟨?_, fun ⟨hi, hip⟩ ↦ ?_⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Nat.nth_lt_nth hinf_p).2 hk, Nat.nth_mem_of_infinite hinf_p k⟩
    · obtain ⟨k, rfl⟩ : i ∈ Set.range (Nat.nth p) := by
        rw [Nat.range_nth_of_infinite hinf_p]; exact hip
      exact ⟨k, (Nat.nth_lt_nth hinf_p).1 hi, rfl⟩
  have hbij : ∀ K : ℕ, ∑ k ∈ Finset.range K, f (retainInSet X Ω k) =
      ∑ i ∈ Finset.range (Nseq K), Ω.indicator f (X i) := fun K ↦ by
    simp only [retainInSet_def]
    rw [← Finset.sum_image (f := fun i ↦ f (X i)) (fun _ _ _ _ h ↦ Nat.nth_injective hinf_p h),
      himg K, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : p i <;> simp [p, hi]
  have hcard_Nseq : ∀ K : ℕ, ((@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
      (Finset.range (Nseq K))).card : ℝ) = (K : ℝ) := fun K ↦ by
    congr 1; rw [show (@Finset.filter ℕ (fun i ↦ X i ∈ Ω) (Classical.decPred _)
        (Finset.range (Nseq K))) = (Finset.range K).image (Nat.nth p) from (himg K).symm,
      Finset.card_image_of_injective _ (Nat.nth_injective hinf_p), Finset.card_range]
  have hratio_K : Tendsto (fun K : ℕ ↦ (K : ℝ) / (Nseq K : ℝ)) atTop
      (nhds (volume.real Ω / volume.real B)) := by
    simpa only [Function.comp_def, hcard_Nseq] using h1.comp hN_tendsto
  have hinv_ratio : Tendsto (fun K : ℕ ↦
      (volume.real Ω / volume.real B) * ((Nseq K : ℝ) / (K : ℝ))) atTop (nhds 1) := by
    have hrew : (fun K : ℕ ↦ (volume.real Ω / volume.real B) * ((Nseq K : ℝ) / (K : ℝ))) =
        fun K : ℕ ↦ (volume.real Ω / volume.real B) * ((K : ℝ) / (Nseq K : ℝ))⁻¹ := by
      ext K; rw [inv_div]
    rw [hrew, show (1 : ℝ) = (volume.real Ω / volume.real B) * (volume.real Ω / volume.real B)⁻¹
      from (mul_inv_cancel₀ (div_pos hΩ_pos hX.2.1).ne').symm]
    exact tendsto_const_nhds.mul (hratio_K.inv₀ (div_pos hΩ_pos hX.2.1).ne')
  have hwt_K : Tendsto (fun K : ℕ ↦ (volume.real B / (Nseq K : ℝ)) *
      ∑ i ∈ Finset.range (Nseq K), Ω.indicator f (X i)) atTop (nhds (∫ x in Ω, f x)) :=
    (tendsto_weighted_indicator_of_isEquidistributedOn hX hΩB hΩ_bd hΩ_pos hΩ_fr f).comp hN_tendsto
  have hprod := hinv_ratio.mul hwt_K; rw [one_mul] at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun K hK ↦ ?_)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ge : K ≤ Nseq K := (Nat.nth_strictMono hinf_p).id_le K
  have hN0 : (Nseq K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB0 : volume.real B ≠ 0 := hX.2.1.ne'
  dsimp only; rw [hbij K]; field_simp [hK0, hN0, hB0]

/-- **Domain-retention equidistribution theorem**: if `X` is equidistributed on `B`, `Ω ⊆ B` is
bounded with positive volume and null frontier, then `X` hits `Ω` infinitely often with asymptotic
hit fraction `volume.real Ω / volume.real B`, and the retained subsequence `retainInSet X Ω` is
equidistributed on `Ω`. -/
theorem tendsto_retained_of_isEquidistributedOn_of_frontier_null {d : ℕ}
    {B Ω : Set (EuclideanSpace ℝ (Fin d))} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hX : IsEquidistributedOn d B X) (hsub : Ω ⊆ B)
    (hΩ_bd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume.real Ω)
    (hΩ_fr : volume (frontier Ω) = 0) :
    {i : ℕ | X i ∈ Ω}.Infinite ∧ Tendsto (fun N : ℕ ↦ (((@Finset.filter ℕ (fun i ↦ X i ∈ Ω)
        (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)))
      atTop (nhds (volume.real Ω / volume.real B)) ∧ IsEquidistributedOn d Ω (retainInSet X Ω) :=
  tendsto_retained_of_isEquidistributedOn_of_ae_subset hX
    (by rw [Set.sdiff_eq_empty.2 hsub, measure_empty]) hΩ_bd hΩ_pos hΩ_fr

end QMC
