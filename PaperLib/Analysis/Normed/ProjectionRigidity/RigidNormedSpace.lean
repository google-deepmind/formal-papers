module

public import PaperLib.Analysis.Normed.ProjectionRigidity.DegreeSixNorm
public import PaperLib.Analysis.Normed.ProjectionRigidity.GridUnisolvence
public import PaperLib.Analysis.Normed.ProjectionRigidity.OperatorRigidity

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Rigid Finite-Dimensional Normed Spaces and Dimension-Independent Codimension-$k$ Bounds

This module completes the construction of arbitrarily Euclidean-close finite-dimensional real normed
spaces lacking intermediate `1`-complemented subspaces and upgrades them via finite `ℓ_∞`-direct
sums to dimension-independent codimension-`k` lower bounds:

1. **Obstruction maps and bad weight loci (`def:rns-obstruction-locus`):**
   On each Grassmannian chart `(I, J)`, the five-fold polarization obstruction evaluates to
   `PaperLib.NormedSpace.chartObstructionMap I J yz t = chartObstructionBase I J yz +
   (obstructionMatrix I J yz).mulVec t`, defining the bad parameter loci
   `PaperLib.NormedSpace.badWeightLocusChart I J` and `PaperLib.NormedSpace.badWeightLocus n`. Every
   `1`-complemented intermediate subspace `M` forces the weights `t` into `badWeightLocus n`
   (`PaperLib.NormedSpace.mem_badWeightLocus_of_isOneComplemented`).
2. **Lebesgue nullity via local inversion and lower-dimensional Sard (`lem:rns-measure-zero`):**
   Covering `chartOpenDomain I J` by finitely many invertible-minor domains `U_{S₀}` and
   countably many compact closed balls, solving locally for the `S₀`-coordinates via
   Cramer/adjugate inversion, and applying
   `DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank` on each slice with Tonelli's
   theorem shows `volume (badWeightLocusChart I J) = 0` and `volume (badWeightLocus n) = 0`.
3. **Existence of rigid spaces and uniform projection lower bounds
   (`thm:rns-rigid-normed-space`, `cor:rns-rigid-uniform-bound`):**
   Positivity of the box `(0, δ)^Q` yields arbitrarily small positive weights avoiding
   `badWeightLocus n`, giving `DegreeSixSpace` spaces within Banach–Mazur distance `< 1 + ε` of
   `EuclideanSpace ℝ (Fin n)` with no intermediate `1`-complemented subspaces and with a uniform
   projection norm and relative projection constant lower bound `c(n) > 1`.
4. **Dimension-independent codimension-`k` shadiness (`thm:rns-codim-uniform-shady`):**
   Applying `PaperLib.NormedSpace.exists_isShadyInCodim_of_forall_isOneComplemented_isometry` to a
   `1`-complemented-covered `PiLp ⊤` sum of rigid spaces of dimensions `k + 2` and `k + 3` yields
   a dimension-independent shadiness constant `c_k > 1` for all `n ≥ k + 2`.

## Main declarations

- `PaperLib.NormedSpace.chartObstructionBase`, `PaperLib.NormedSpace.chartObstructionBase_def`,
  `PaperLib.NormedSpace.chartObstructionBase_apply`: Euclidean baseline polarization obstruction on
  chart basis tuples.
- `PaperLib.NormedSpace.chartObstructionMap`, `PaperLib.NormedSpace.chartObstructionMap_def`,
  `PaperLib.NormedSpace.chartObstructionMap_apply`,
  `PaperLib.NormedSpace.chartObstructionMap_eq_add_mulVec`: affine chart polarization obstruction
  and linear expansion.
- `PaperLib.NormedSpace.badWeightLocusChart`, `PaperLib.NormedSpace.badWeightLocusChart_def`,
  `PaperLib.NormedSpace.mem_badWeightLocusChart_iff`, `PaperLib.NormedSpace.badWeightLocus`,
  `PaperLib.NormedSpace.badWeightLocus_def`, `PaperLib.NormedSpace.mem_badWeightLocus_iff`,
  `PaperLib.NormedSpace.mem_badWeightLocus_of_isOneComplemented`: bad parameter loci and containment
  for weights admitting `1`-complemented intermediate subspaces.
- `PaperLib.NormedSpace.volume_badWeightLocusChart_eq_zero`,
  `PaperLib.NormedSpace.volume_badWeightLocus_eq_zero`: Lebesgue measure zero of the obstruction
  parameter loci.
- `PaperLib.NormedSpace.exists_weights_degreeSixSpace_no_isOneComplemented`,
  `PaperLib.NormedSpace.exists_degreeSixSpace_no_isOneComplemented`,
  `PaperLib.NormedSpace.exists_degreeSixSpace_uniform_lower_bound`: existence of arbitrarily
  Euclidean-close rigid spaces and uniform intermediate projection lower bounds `c(n) > 1`.
- `PaperLib.NormedSpace.exists_degreeSixSpace_isShadyInCodim`,
  `PaperLib.NormedSpace.exists_uniform_isShadyInCodim`: codimension-`k` shady degree-`6` spaces and
  dimension-independent uniform shadiness across all `n ≥ k + 2`.
- `PaperLib.NormedSpace.degreeSixSpace_no_isOneComplemented_witness_fin_three`,
  `PaperLib.NormedSpace.not_exists_isShadyInCodim_dim_succ`: concrete `3`-dimensional witness and
  dimension-threshold sharpness.

## References

* Tomasz Kobos, *Finite-dimensional normed spaces without small-norm hyperplane projections*,
  arXiv:2610.09113 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Module Set
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace PaperLib

namespace NormedSpace

/-! ### Chart Obstruction Maps and Bad Weight Loci -/

section ObstructionMaps

/-- Euclidean baseline polarization obstruction `B₀(u_{α₀}(Y), ..., u_{α₄}(Y), v_j(Z))` on a
Grassmannian chart `(I, J)`. -/
noncomputable def chartObstructionBase {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) : MonotoneTuple I 5 × ↥J → ℝ :=
  fun (α, j) ↦
    polarSixEuclid n
      (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j))

/-- Defining formula for `PaperLib.NormedSpace.chartObstructionBase`. -/
theorem chartObstructionBase_def {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J) :
    chartObstructionBase I J yz = fun (α, j) ↦
      polarSixEuclid n
        (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j)) :=
  (rfl)

/-- Pointwise evaluation formula for `PaperLib.NormedSpace.chartObstructionBase`. -/
@[simp, grind =]
theorem chartObstructionBase_apply {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J)
    (α : MonotoneTuple I 5) (j : ↥J) :
    chartObstructionBase I J yz (α, j) =
      polarSixEuclid n
        (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j)) :=
  (rfl)

/-- Perturbed six-fold polarization obstruction map `Ψ_{I, J}(Y, Z; t)` evaluated on chart basis
tuples `(α, j) : MonotoneTuple I 5 × ↥J`. -/
noncomputable def chartObstructionMap {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) (t : GridNonzero n → ℝ) : MonotoneTuple I 5 × ↥J → ℝ :=
  fun (α, j) ↦
    polarSixPerturbed (fun q : GridNonzero n ↦ gridVec q.val) t
      (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j))

/-- Defining formula for `PaperLib.NormedSpace.chartObstructionMap`. -/
theorem chartObstructionMap_def {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) (t : GridNonzero n → ℝ) :
    chartObstructionMap I J yz t = fun (α, j) ↦
      polarSixPerturbed (fun q : GridNonzero n ↦ gridVec q.val) t
        (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j)) :=
  (rfl)

/-- Pointwise evaluation formula for `PaperLib.NormedSpace.chartObstructionMap`. -/
@[simp, grind =]
theorem chartObstructionMap_apply {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) (t : GridNonzero n → ℝ) (α : MonotoneTuple I 5) (j : ↥J) :
    chartObstructionMap I J yz t (α, j) =
      polarSixPerturbed (fun q : GridNonzero n ↦ gridVec q.val) t
        (Fin.snoc (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j)) :=
  (rfl)

/-- Affine decomposition of `chartObstructionMap` into the Euclidean baseline
`chartObstructionBase` plus the linearized matrix action `(obstructionMatrix I J yz).mulVec t`. -/
theorem chartObstructionMap_eq_add_mulVec {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) (t : GridNonzero n → ℝ) :
    chartObstructionMap I J yz t =
      chartObstructionBase I J yz + (obstructionMatrix I J yz).mulVec t := by
  ext ⟨α, j⟩
  rw [Pi.add_apply, chartObstructionMap_apply, chartObstructionBase_apply,
    polarSixPerturbed_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [polarSixProj_apply, obstructionMatrix_apply, mul_comm (t q)]
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Chart-level bad parameter locus `ℬ_{I, J}`: weight vectors `t : GridNonzero n → ℝ` for which
there exists `yz ∈ chartOpenDomain I J` solving `chartObstructionMap I J yz t = 0`. -/
def badWeightLocusChart {n : ℕ} (I J : Finset (Fin n)) : Set (GridNonzero n → ℝ) :=
  {t | ∃ yz ∈ chartOpenDomain I J, chartObstructionMap I J yz t = 0}

/-- Defining formula for `PaperLib.NormedSpace.badWeightLocusChart`. -/
theorem badWeightLocusChart_def {n : ℕ} (I J : Finset (Fin n)) :
    badWeightLocusChart I J =
      {t | ∃ yz ∈ chartOpenDomain I J, chartObstructionMap I J yz t = 0} :=
  (rfl)

/-- Membership characterization for `PaperLib.NormedSpace.badWeightLocusChart`. -/
@[grind =]
theorem mem_badWeightLocusChart_iff {n : ℕ} {I J : Finset (Fin n)} {t : GridNonzero n → ℝ} :
    t ∈ badWeightLocusChart I J ↔
      ∃ yz ∈ chartOpenDomain I J, chartObstructionMap I J yz t = 0 :=
  Iff.rfl

/-- Total bad weight locus `ℬ_n`: union of `badWeightLocusChart I J` over all chart index pairs
`(I, J)` with `2 ≤ I.card`, `1 ≤ J.card`, and `I.card + J.card = n`. -/
def badWeightLocus (n : ℕ) : Set (GridNonzero n → ℝ) :=
  {t | ∃ I J : Finset (Fin n),
    2 ≤ I.card ∧ 1 ≤ J.card ∧ I.card + J.card = n ∧ t ∈ badWeightLocusChart I J}

/-- Defining formula for `PaperLib.NormedSpace.badWeightLocus`. -/
theorem badWeightLocus_def (n : ℕ) :
    badWeightLocus n =
      {t | ∃ I J : Finset (Fin n),
        2 ≤ I.card ∧ 1 ≤ J.card ∧ I.card + J.card = n ∧ t ∈ badWeightLocusChart I J} :=
  (rfl)

/-- Membership characterization for `PaperLib.NormedSpace.badWeightLocus`. -/
@[grind =]
theorem mem_badWeightLocus_iff {n : ℕ} {t : GridNonzero n → ℝ} :
    t ∈ badWeightLocus n ↔
      ∃ I J : Finset (Fin n),
        2 ≤ I.card ∧ 1 ≤ J.card ∧ I.card + J.card = n ∧ t ∈ badWeightLocusChart I J :=
  Iff.rfl

/-- If `DegreeSixSpace (fun q ↦ gridVec q.1) t` possesses a `1`-complemented subspace `M` with
`2 ≤ finrank ℝ M` and `finrank ℝ M + 1 ≤ n`, then `(fun q ↦ (t q : ℝ)) ∈ badWeightLocus n`. -/
theorem mem_badWeightLocus_of_isOneComplemented {n : ℕ} {t : GridNonzero n → ℝ≥0}
    {M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t)}
    (hM : M.IsOneComplemented) (hM_lo : 2 ≤ Module.finrank ℝ M)
    (hM_hi : Module.finrank ℝ M + 1 ≤ n) :
    (fun q ↦ (t q : ℝ)) ∈ badWeightLocus n := by
  obtain ⟨K, hMK, hpolar⟩ := polarSixPerturbed_eq_zero_of_isOneComplemented hM
  let M' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := M.map toEuclidean.toLinearMap
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map toEuclidean.toLinearMap
  have hM'K' : IsCompl M' K' := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨m, hm, rfl⟩ ⟨k, hk, hkm⟩
      have heq : k = m := toEuclidean.injective hkm
      have hmK : m ∈ M ⊓ K := ⟨hm, heq ▸ hk⟩
      rw [hMK.disjoint.eq_bot] at hmK
      have hm0 : m = 0 := hmK
      simp [hm0]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro x
      obtain ⟨m, k, hm, hk, hmk⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.1 hMK.codisjoint (toEuclidean.symm x)
      refine ⟨toEuclidean m, toEuclidean k, ⟨m, hm, rfl⟩, ⟨k, hk, rfl⟩, ?_⟩
      rw [← map_add, hmk, LinearEquiv.apply_symm_apply]
  have hM'_dim : Module.finrank ℝ M' = Module.finrank ℝ M :=
    (toEuclidean.submoduleMap M).finrank_eq.symm
  have hM'K'_sum : Module.finrank ℝ M' + Module.finrank ℝ K' = n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq M' K'
    rw [hM'K'.codisjoint.eq_top, hM'K'.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_euclideanSpace_fin] at hsum
    exact hsum.symm
  obtain ⟨I, J, yz, hI_card, hJ_card, hyz_open, hrange, hker⟩ := exists_chart_of_isCompl hM'K'
  have hI_lo : 2 ≤ I.card := by omega
  have hcard : I.card + J.card = n := by omega
  have hJ_lo : 1 ≤ J.card := by omega
  refine mem_badWeightLocus_iff.2 ⟨I, J, hI_lo, hJ_lo, hcard, mem_badWeightLocusChart_iff.2 ?_⟩
  refine ⟨yz, hyz_open, ?_⟩
  ext ⟨α, j⟩
  rw [chartObstructionMap_apply, Pi.zero_apply]
  have hu_mem : ∀ r : Fin 5,
      ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t
        (chartBasisVec I yz.1 (α.val r)) ∈ M := by
    intro r
    obtain ⟨m, hm, hmeq⟩ := (hrange ▸ chartBasisVec_mem_chartRangeSubmodule I yz.1 (α.val r) :
      chartBasisVec I yz.1 (α.val r) ∈ M')
    rw [← hmeq]
    change ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t (toEuclidean m) ∈ M
    rwa [ofEuclidean_toEuclidean]
  have hv_mem :
      ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t (chartBasisVec J yz.2 j) ∈ K := by
    obtain ⟨k, hk, hkeq⟩ := (hker ▸ chartBasisVec_mem_chartKerSubmodule J yz.2 j :
      chartBasisVec J yz.2 j ∈ K')
    rw [← hkeq]
    change ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t (toEuclidean k) ∈ K
    rwa [ofEuclidean_toEuclidean]
  let u : Fin 5 → M := fun r ↦
    ⟨ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t (chartBasisVec I yz.1 (α.val r)),
      hu_mem r⟩
  let v : K :=
    ⟨ofEuclidean (fun q : GridNonzero n ↦ gridVec q.val) t (chartBasisVec J yz.2 j), hv_mem⟩
  have hsnoc : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j) =
      Fin.snoc (fun r ↦ toEuclidean (u r).val) (toEuclidean v.val) := by
    funext i
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last]
      dsimp only [v]
      rw [toEuclidean_ofEuclidean]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      dsimp only [u]
      rw [toEuclidean_ofEuclidean]
  rw [hsnoc]
  exact hpolar u v

end ObstructionMaps

/-! ### Measure-Zero Elimination via Local Inversion and Low-Dimensional Sard -/

section MeasureZero

private theorem differentiable_finsetProd {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x
      rw [Finset.prod_insert ha]
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiable_matrixDet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ}
    (hM : ∀ i j, Differentiable ℝ fun x ↦ M x i j) :
    Differentiable ℝ fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul ?_
  exact differentiable_finsetProd Finset.univ fun i _ ↦ hM (σ i) i

private theorem differentiable_matrixAdjugate {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ}
    (hM : ∀ i j, Differentiable ℝ fun x ↦ M x i j) (i j : ι) :
    Differentiable ℝ fun x ↦ (M x).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiable_matrixDet fun k l ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    simp
  · simpa [Matrix.updateRow_apply, hkj] using hM k l

private theorem differentiable_chartBasisVec_fst {n : ℕ} (I J : Finset (Fin n)) (i : ↥I) :
    Differentiable ℝ fun yz : ChartSpace I J ↦ chartBasisVec I yz.1 i := by
  rw [differentiable_piLp]
  intro r
  simp only [chartBasisVec_apply]
  by_cases hr : r ∈ I
  · simp only [hr, ↓reduceDIte]
    exact differentiable_const _
  · simp only [hr, ↓reduceDIte]
    fun_prop

private theorem differentiable_chartBasisVec_snd {n : ℕ} (I J : Finset (Fin n)) (j : ↥J) :
    Differentiable ℝ fun yz : ChartSpace I J ↦ chartBasisVec J yz.2 j := by
  rw [differentiable_piLp]
  intro r
  simp only [chartBasisVec_apply]
  by_cases hr : r ∈ J
  · simp only [hr, ↓reduceDIte]
    exact differentiable_const _
  · simp only [hr, ↓reduceDIte]
    fun_prop

private theorem differentiable_obstructionMatrix_entry {n : ℕ} (I J : Finset (Fin n))
    (p : MonotoneTuple I 5 × ↥J) (q : GridNonzero n) :
    Differentiable ℝ fun yz : ChartSpace I J ↦ obstructionMatrix I J yz p q := by
  rcases p with ⟨α, j⟩
  simp only [obstructionMatrix_apply]
  refine Differentiable.mul ?_ ?_
  · refine differentiable_finsetProd Finset.univ fun r _ ↦ ?_
    exact (differentiable_const _).inner ℝ (differentiable_chartBasisVec_fst I J (α.val r))
  · exact (differentiable_const _).inner ℝ (differentiable_chartBasisVec_snd I J j)

private theorem differentiable_chartObstructionBase_entry {n : ℕ} (I J : Finset (Fin n))
    (p : MonotoneTuple I 5 × ↥J) :
    Differentiable ℝ fun yz : ChartSpace I J ↦ chartObstructionBase I J yz p := by
  rcases p with ⟨α, j⟩
  simp only [chartObstructionBase_apply, polarSixEuclid_apply]
  refine (differentiable_const _).mul (Differentiable.fun_sum fun σ _ ↦ ?_)
  let w : Fin 6 → ChartSpace I J → EuclideanSpace ℝ (Fin n) := fun k yz ↦
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n))
      (fun r ↦ chartBasisVec I yz.1 (α.val r)) (chartBasisVec J yz.2 j) k
  have hw_diff : ∀ k : Fin 6, Differentiable ℝ (w k) := fun k ↦ by
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simpa only [w, Fin.snoc_last] using differentiable_chartBasisVec_snd I J j
    · simpa only [w, Fin.snoc_castSucc] using differentiable_chartBasisVec_fst I J (α.val r)
  exact ((hw_diff (σ 0)).inner ℝ (hw_diff (σ 1))).mul
    ((hw_diff (σ 2)).inner ℝ (hw_diff (σ 3))) |>.mul
    ((hw_diff (σ 4)).inner ℝ (hw_diff (σ 5)))

private noncomputable def chartRangePred {n : ℕ} {I J : Finset (Fin n)}
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) (q : GridNonzero n) : Prop :=
  q ∈ Finset.univ.image S₀

private instance instDecidablePredChartRangePred {n : ℕ} {I J : Finset (Fin n)}
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) : DecidablePred (chartRangePred S₀) :=
  fun q ↦ inferInstanceAs (Decidable (q ∈ Finset.univ.image S₀))

private noncomputable def chartRangeEquiv {n : ℕ} {I J : Finset (Fin n)}
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) :
    (MonotoneTuple I 5 × ↥J) ≃ {q : GridNonzero n // chartRangePred S₀ q} where
  toFun p := ⟨S₀ p, Finset.mem_image_of_mem S₀ (Finset.mem_univ p)⟩
  invFun q := (Finset.mem_image.1 q.property).choose
  left_inv p := S₀.injective (Finset.mem_image.1
    (Finset.mem_image_of_mem S₀ (Finset.mem_univ p))).choose_spec.2
  right_inv q := Subtype.ext (Finset.mem_image.1 q.property).choose_spec.2

private theorem chartRangeEquiv_apply {n : ℕ} {I J : Finset (Fin n)}
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) (p : MonotoneTuple I 5 × ↥J) :
    (chartRangeEquiv S₀ p).val = S₀ p :=
  rfl

private noncomputable def chartSolveMap {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n)
    (yz : ChartSpace I J)
    (t₂ : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) :
    {q : GridNonzero n // chartRangePred S₀ q} → ℝ :=
  fun q ↦
    (-Matrix.mulVec ((obstructionMatrix I J yz).submatrix id S₀)⁻¹
      (chartObstructionBase I J yz +
        Matrix.mulVec ((obstructionMatrix I J yz).submatrix id Subtype.val) t₂))
      ((chartRangeEquiv S₀).symm q)

private theorem chartObstructionMap_piEquiv_eq_zero_iff {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n)
    {yz : ChartSpace I J}
    (hdet : ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0)
    (t₁ : {q : GridNonzero n // chartRangePred S₀ q} → ℝ)
    (t₂ : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) :
    chartObstructionMap I J yz
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : GridNonzero n ↦ ℝ)
          (chartRangePred S₀)).symm (t₁, t₂)) = 0 ↔
      t₁ = chartSolveMap I J S₀ yz t₂ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : GridNonzero n ↦ ℝ) (chartRangePred S₀)
  let A : Matrix (MonotoneTuple I 5 × ↥J) (MonotoneTuple I 5 × ↥J) ℝ :=
    (obstructionMatrix I J yz).submatrix id S₀
  let B : Matrix (MonotoneTuple I 5 × ↥J) {q : GridNonzero n // ¬ chartRangePred S₀ q} ℝ :=
    (obstructionMatrix I J yz).submatrix id Subtype.val
  let t : GridNonzero n → ℝ := e.symm (t₁, t₂)
  have ht_in : ∀ p : MonotoneTuple I 5 × ↥J, t (S₀ p) = t₁ (chartRangeEquiv S₀ p) := by
    intro p
    change (Equiv.piEquivPiSubtypeProd (chartRangePred S₀) (fun _ ↦ ℝ)).symm (t₁, t₂) (S₀ p) =
      t₁ (chartRangeEquiv S₀ p)
    have hp : chartRangePred S₀ (S₀ p) := (chartRangeEquiv S₀ p).property
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp only [hp, ↓reduceDIte]
    rfl
  have ht_out : ∀ q : {q : GridNonzero n // ¬ chartRangePred S₀ q}, t q.val = t₂ q := by
    intro q
    change (Equiv.piEquivPiSubtypeProd (chartRangePred S₀) (fun _ ↦ ℝ)).symm (t₁, t₂) q.val = t₂ q
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp only [q.property, ↓reduceDIte]
  have hmul : (obstructionMatrix I J yz).mulVec t =
      A.mulVec (t₁ ∘ chartRangeEquiv S₀) + B.mulVec t₂ := by
    ext p
    change (∑ i : GridNonzero n, obstructionMatrix I J yz p i * t i) =
      (∑ j : MonotoneTuple I 5 × ↥J, A p j * (t₁ ∘ chartRangeEquiv S₀) j) +
        (∑ k : {q : GridNonzero n // ¬ chartRangePred S₀ q}, B p k * t₂ k)
    rw [← Fintype.sum_subtype_add_sum_subtype (chartRangePred S₀)
      (fun i ↦ obstructionMatrix I J yz p i * t i)]
    congr 1
    · refine Fintype.sum_equiv (chartRangeEquiv S₀).symm _ _ fun q ↦ ?_
      change obstructionMatrix I J yz p q.val * t q.val =
        A p ((chartRangeEquiv S₀).symm q) * t₁ (chartRangeEquiv S₀ ((chartRangeEquiv S₀).symm q))
      have hq : q.val = S₀ ((chartRangeEquiv S₀).symm q) :=
        congrArg Subtype.val ((chartRangeEquiv S₀).apply_symm_apply q).symm
      rw [hq, ht_in]
      rfl
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [B]
      rw [Matrix.submatrix_apply, id_eq, ht_out q]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  rw [chartObstructionMap_eq_add_mulVec, hmul, ← add_assoc]
  constructor
  · intro hzero
    have hmul_eq : A.mulVec (t₁ ∘ chartRangeEquiv S₀) =
        -(chartObstructionBase I J yz + B.mulVec t₂) := by
      have hcomm : A.mulVec (t₁ ∘ chartRangeEquiv S₀) +
          (chartObstructionBase I J yz + B.mulVec t₂) = 0 := by
        simpa only [add_assoc, add_comm (chartObstructionBase I J yz)] using hzero
      exact eq_neg_of_add_eq_zero_left hcomm
    have hinv := congrArg (A⁻¹).mulVec hmul_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hinv
    ext q
    have hq := congrFun hinv ((chartRangeEquiv S₀).symm q)
    simpa [chartSolveMap, A, B, (chartRangeEquiv S₀).apply_symm_apply q] using hq
  · intro hsolve
    have hcomp : t₁ ∘ chartRangeEquiv S₀ =
        -(A⁻¹.mulVec (chartObstructionBase I J yz + B.mulVec t₂)) := by
      ext p
      rw [Function.comp_apply, hsolve, chartSolveMap, (chartRangeEquiv S₀).symm_apply_apply]
    rw [hcomp, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit,
      Matrix.one_mulVec]
    abel

private theorem chartSolveMap_apply {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) (yz : ChartSpace I J)
    (t₂ : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ)
    (q : {q : GridNonzero n // chartRangePred S₀ q}) :
    chartSolveMap I J S₀ yz t₂ q =
      -(((obstructionMatrix I J yz).submatrix id S₀).det⁻¹ *
        ∑ m : MonotoneTuple I 5 × ↥J,
          ((obstructionMatrix I J yz).submatrix id S₀).adjugate
              ((chartRangeEquiv S₀).symm q) m *
            (chartObstructionBase I J yz m +
              ∑ r : {r : GridNonzero n // ¬ chartRangePred S₀ r},
                obstructionMatrix I J yz m r.val * t₂ r)) := by
  simp only [chartSolveMap, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_inj, Matrix.mulVec, dotProduct]
  rfl

private theorem differentiable_obstructionSubmatrix_det {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) :
    Differentiable ℝ fun yz : ChartSpace I J ↦
      ((obstructionMatrix I J yz).submatrix id S₀).det :=
  differentiable_matrixDet fun i j ↦ differentiable_obstructionMatrix_entry I J i (S₀ j)

private theorem differentiable_obstructionSubmatrix_adjugate {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n)
    (i j : MonotoneTuple I 5 × ↥J) :
    Differentiable ℝ fun yz : ChartSpace I J ↦
      ((obstructionMatrix I J yz).submatrix id S₀).adjugate i j :=
  differentiable_matrixAdjugate (fun a b ↦ differentiable_obstructionMatrix_entry I J a (S₀ b)) i j

private theorem differentiableOn_chartSolveMap {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) :
    DifferentiableOn ℝ
      (fun p : ChartSpace I J × ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) ↦
        chartSolveMap I J S₀ p.1 p.2)
      ({yz : ChartSpace I J |
        ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0} ×ˢ Set.univ) := by
  rw [differentiableOn_pi]
  intro q
  simp_rw [chartSolveMap_apply]
  refine DifferentiableOn.neg (DifferentiableOn.mul ?_ ?_)
  · refine DifferentiableOn.inv
      ((differentiable_obstructionSubmatrix_det I J S₀).comp (by fun_prop)).differentiableOn ?_
    rintro ⟨yz, t₂⟩ ⟨hyz, _⟩
    exact hyz
  · refine DifferentiableOn.fun_sum fun m _ ↦ DifferentiableOn.mul ?_ ?_
    · exact ((differentiable_obstructionSubmatrix_adjugate I J S₀
        ((chartRangeEquiv S₀).symm q) m).comp (by fun_prop)).differentiableOn
    · refine DifferentiableOn.add
        ((differentiable_chartObstructionBase_entry I J m).comp (by fun_prop)).differentiableOn
        (DifferentiableOn.fun_sum fun r _ ↦ DifferentiableOn.mul ?_ (by fun_prop))
      exact ((differentiable_obstructionMatrix_entry I J m r.val).comp
        (by fun_prop)).differentiableOn

private theorem differentiableOn_chartSolveMap_slice {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n)
    (t₂ : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) :
    DifferentiableOn ℝ (fun yz : ChartSpace I J ↦ chartSolveMap I J S₀ yz t₂)
      {yz : ChartSpace I J | ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0} := by
  rw [differentiableOn_pi]
  intro q
  simp_rw [chartSolveMap_apply]
  refine DifferentiableOn.neg (DifferentiableOn.mul ?_ ?_)
  · exact DifferentiableOn.inv (differentiable_obstructionSubmatrix_det I J S₀).differentiableOn
      fun yz hyz ↦ hyz
  · refine DifferentiableOn.fun_sum fun m _ ↦ DifferentiableOn.mul
      (differentiable_obstructionSubmatrix_adjugate I J S₀
        ((chartRangeEquiv S₀).symm q) m).differentiableOn ?_
    refine DifferentiableOn.add
      (differentiable_chartObstructionBase_entry I J m).differentiableOn
      (DifferentiableOn.fun_sum fun r _ ↦ ?_)
    exact ((differentiable_obstructionMatrix_entry I J m r.val).mul
      (differentiable_const (t₂ r))).differentiableOn

private theorem volume_badLocusBall_eq_zero {n : ℕ} {I J : Finset (Fin n)}
    (hI : 2 ≤ I.card) (hJ : 1 ≤ J.card) (hcard : I.card + J.card = n)
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n)
    (c : ChartSpace I J) (r : ℝ)
    (hball : Metric.closedBall c r ⊆
      {yz : ChartSpace I J | ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0}) :
    volume {t : GridNonzero n → ℝ |
      ∃ yz ∈ Metric.closedBall c r, chartObstructionMap I J yz t = 0} = 0 := by
  let K : Set (ChartSpace I J) := Metric.closedBall c r
  let U : Set (ChartSpace I J) :=
    {yz : ChartSpace I J | ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0}
  let E : Set (GridNonzero n → ℝ) :=
    {t | ∃ yz ∈ K, chartObstructionMap I J yz t = 0}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : GridNonzero n ↦ ℝ) (chartRangePred S₀)
  let E' : Set (({q : GridNonzero n // chartRangePred S₀ q} → ℝ) ×
      ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ)) :=
    e.symm ⁻¹' E
  have hE'_eq : E' = {p | ∃ yz ∈ K, p.1 = chartSolveMap I J S₀ yz p.2} := by
    ext ⟨t₁, t₂⟩
    simp only [E', Set.mem_preimage, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨yz, hyzK, heq⟩ ↦ ⟨yz, hyzK,
        (chartObstructionMap_piEquiv_eq_zero_iff I J S₀ (hball hyzK) t₁ t₂).1 heq⟩,
      fun ⟨yz, hyzK, heq⟩ ↦ ⟨yz, hyzK,
        (chartObstructionMap_piEquiv_eq_zero_iff I J S₀ (hball hyzK) t₁ t₂).2 heq⟩⟩
  have hcont_prod : ContinuousOn
      (fun p : ChartSpace I J × ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) ↦
        (chartSolveMap I J S₀ p.1 p.2, p.2))
      (U ×ˢ Set.univ) :=
    (differentiableOn_chartSolveMap I J S₀).continuousOn.prodMk continuousOn_snd
  have : ProperSpace (ChartSpace I J) := FiniteDimensional.proper_rclike ℝ (ChartSpace I J)
  have : ProperSpace ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) :=
    FiniteDimensional.proper_rclike ℝ ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ)
  let C : ℕ → Set (({q : GridNonzero n // chartRangePred S₀ q} → ℝ) ×
      ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ)) :=
    fun R ↦ (fun p : ChartSpace I J × ({q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) ↦
      (chartSolveMap I J S₀ p.1 p.2, p.2)) '' (K ×ˢ Metric.closedBall 0 (R : ℝ))
  have hE'_union : E' = ⋃ R : ℕ, C R := by
    ext ⟨t₁, t₂⟩
    rw [hE'_eq, Set.mem_iUnion]
    refine ⟨fun ⟨yz, hyzK, ht1⟩ ↦ ⟨Nat.ceil ‖t₂‖, (yz, t₂),
        ⟨hyzK, by rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖t₂‖⟩,
        Prod.ext ht1.symm rfl⟩,
      fun ⟨R, ⟨yz, s₂⟩, ⟨hyzK, _⟩, hpair⟩ ↦ ?_⟩
    obtain ⟨ht1, hs2⟩ := Prod.mk.inj hpair
    rw [← hs2]
    exact ⟨yz, hyzK, ht1.symm⟩
  have hE'_meas : MeasurableSet E' := by
    rw [hE'_union]
    refine MeasurableSet.iUnion fun R ↦ ?_
    have hcomp : IsCompact (K ×ˢ Metric.closedBall
        (0 : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ) R) :=
      (isCompact_closedBall c r).prod (isCompact_closedBall 0 (R : ℝ))
    exact (hcomp.image_of_continuousOn
      (hcont_prod.mono (Set.prod_mono hball (Set.subset_univ _)))).isClosed.measurableSet
  have hslice : ∀ t₂ : {q : GridNonzero n // ¬ chartRangePred S₀ q} → ℝ,
      volume ((fun t₁ ↦ (t₁, t₂)) ⁻¹' E') = 0 := by
    intro t₂
    have hpre : (fun t₁ ↦ (t₁, t₂)) ⁻¹' E' = (fun yz ↦ chartSolveMap I J S₀ yz t₂) '' K := by
      ext t₁
      simp only [Set.mem_preimage, hE'_eq, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨yz, hyzK, heq⟩ ↦ ⟨yz, hyzK, heq.symm⟩,
        fun ⟨yz, hyzK, heq⟩ ↦ ⟨yz, hyzK, heq.symm⟩⟩
    rw [hpre]
    have hdim : Module.finrank ℝ (ChartSpace I J) <
        Module.finrank ℝ ({q : GridNonzero n // chartRangePred S₀ q} → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (chartRangeEquiv S₀).symm]
      exact finrank_chartSpace_lt_card_monotoneTuple_prod hI hJ hcard
    exact ((differentiableOn_chartSolveMap_slice I J S₀ t₂).mono
      hball).addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim
  have hE'_vol : volume E' = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hE'_meas]
    simp only [hslice, lintegral_zero]
  have hpreE : e ⁻¹' E' = E := by ext t; simp [E']
  have hE_vol : volume E = volume E' := by
    rw [← hpreE]
    exact (volume_preserving_piEquivPiSubtypeProd
      (fun _ : GridNonzero n ↦ ℝ) (chartRangePred S₀)).measure_preimage
        hE'_meas.nullMeasurableSet
  exact hE_vol.trans hE'_vol

/-- **Measure-zero elimination on a single Grassmannian chart (`lem:rns-measure-zero`).**
Whenever `2 ≤ I.card`, `1 ≤ J.card`, and `I.card + J.card = n`, the chart bad weight locus
`badWeightLocusChart I J ⊆ (GridNonzero n → ℝ)` has Lebesgue measure zero. -/
theorem volume_badWeightLocusChart_eq_zero {n : ℕ} {I J : Finset (Fin n)}
    (hI : 2 ≤ I.card) (hJ : 1 ≤ J.card) (hcard : I.card + J.card = n) :
    volume (badWeightLocusChart I J) = 0 := by
  classical
  let U : (MonotoneTuple I 5 × ↥J ↪ GridNonzero n) → Set (ChartSpace I J) := fun S₀ ↦
    {yz : ChartSpace I J | ((obstructionMatrix I J yz).submatrix id S₀).det ≠ 0}
  have hcover_open : chartOpenDomain I J ⊆ ⋃ S₀, U S₀ := by
    intro yz hyz
    obtain ⟨S₀, hS₀⟩ := exists_invertible_submatrix_obstructionMatrix hcard hyz
    exact Set.mem_iUnion.2 ⟨S₀, isUnit_iff_ne_zero.1 hS₀⟩
  have hbad_sub : badWeightLocusChart I J ⊆
      ⋃ S₀, {t : GridNonzero n → ℝ | ∃ yz ∈ U S₀, chartObstructionMap I J yz t = 0} := by
    rintro t ht
    obtain ⟨yz, hyz, hzero⟩ := mem_badWeightLocusChart_iff.1 ht
    obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 (hcover_open hyz)
    exact Set.mem_iUnion.2 ⟨S₀, yz, hS₀, hzero⟩
  have hfin_emb : Finite (MonotoneTuple I 5 × ↥J ↪ GridNonzero n) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine measure_mono_null hbad_sub (measure_iUnion_null fun S₀ ↦ ?_)
  have hU_open : IsOpen (U S₀) :=
    isOpen_ne_fun (continuous_obstructionMatrix_submatrix_det I J S₀) continuous_const
  let seq : ℕ → ChartSpace I J := TopologicalSpace.denseSeq (ChartSpace I J)
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq (ChartSpace I J)
  let balls : {p : ℕ × ℕ // Metric.closedBall (seq p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U S₀} →
      Set (ChartSpace I J) := fun p ↦
    Metric.closedBall (seq p.val.1) (1 / ((p.val.2 : ℝ) + 1))
  have hU_cover : U S₀ ⊆ ⋃ p, balls p := by
    intro yz hyz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open yz hyz
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hdense yz (1 / ((m : ℝ) + 1)) (by positivity)
    have hsub : Metric.closedBall (seq k) (1 / ((m : ℝ) + 1)) ⊆ U S₀ := by
      intro w hw
      refine hball ?_
      rw [Metric.mem_ball]
      calc dist w yz ≤ dist w (seq k) + dist (seq k) yz := dist_triangle w (seq k) yz
        _ = dist w (seq k) + dist yz (seq k) := by rw [dist_comm (seq k) yz]
        _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
          add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hw) hk
        _ < ε / 2 + ε / 2 := add_lt_add hm hm
        _ = ε := add_halves ε
    exact Set.mem_iUnion.2 ⟨⟨(k, m), hsub⟩, hk.le⟩
  have hsub_ball :
      {t : GridNonzero n → ℝ | ∃ yz ∈ U S₀, chartObstructionMap I J yz t = 0} ⊆
        ⋃ p, {t : GridNonzero n → ℝ | ∃ yz ∈ balls p, chartObstructionMap I J yz t = 0} := by
    rintro t ⟨yz, hyzU, hzero⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (hU_cover hyzU)
    exact Set.mem_iUnion.2 ⟨p, yz, hp, hzero⟩
  refine measure_mono_null hsub_ball (measure_iUnion_null fun p ↦ ?_)
  exact volume_badLocusBall_eq_zero hI hJ hcard S₀ (seq p.val.1)
    (1 / ((p.val.2 : ℝ) + 1)) p.property

/-- **Global measure-zero elimination (`lem:rns-measure-zero`).** The union
`badWeightLocus n ⊆ (GridNonzero n → ℝ)` over all intermediate Grassmannian charts has Lebesgue
measure zero. -/
theorem volume_badWeightLocus_eq_zero (n : ℕ) :
    volume (badWeightLocus n) = 0 := by
  classical
  have heq : badWeightLocus n =
      ⋃ p : {p : Finset (Fin n) × Finset (Fin n) //
          2 ≤ p.1.card ∧ 1 ≤ p.2.card ∧ p.1.card + p.2.card = n},
        badWeightLocusChart p.val.1 p.val.2 := by
    ext t
    simp only [mem_badWeightLocus_iff, Set.mem_iUnion, Subtype.exists, Prod.exists]
    exact ⟨fun ⟨I, J, hI, hJ, hcard, ht⟩ ↦ ⟨I, J, ⟨hI, hJ, hcard⟩, ht⟩,
      fun ⟨I, J, ⟨hI, hJ, hcard⟩, ht⟩ ↦ ⟨I, J, hI, hJ, hcard, ht⟩⟩
  rw [heq]
  exact measure_iUnion_null fun p ↦
    volume_badWeightLocusChart_eq_zero p.property.1 p.property.2.1 p.property.2.2

end MeasureZero

/-! ### Existence of Rigid Spaces, Uniform Bounds, and Codimension-k Shadiness -/

section ExistenceAndRigidity

/-- Existence of arbitrarily small strictly positive weights `t : GridNonzero n → ℝ≥0` (`t q < δ`)
for which `DegreeSixSpace (fun q ↦ gridVec q.1) t` admits no `1`-complemented subspace of
dimension `2 ≤ d ≤ n - 1`. -/
theorem exists_weights_degreeSixSpace_no_isOneComplemented (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : GridNonzero n → ℝ≥0,
      (∀ q, 0 < (t q : ℝ) ∧ (t q : ℝ) < δ) ∧
      ∀ M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t),
        2 ≤ Module.finrank ℝ M → Module.finrank ℝ M + 1 ≤ n → ¬ M.IsOneComplemented := by
  let box : Set (GridNonzero n → ℝ) := Set.univ.pi fun _ : GridNonzero n ↦ Set.Ioo (0 : ℝ) δ
  have hbox_pos : volume box ≠ 0 := by
    rw [volume_pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun q _ ↦ ?_
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.2 hδ).ne'
  have hne : (box \ badWeightLocus n).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmpty
    have hzero : volume box = 0 := measure_mono_null hEmpty (volume_badWeightLocus_eq_zero n)
    exact hbox_pos hzero
  obtain ⟨tR, htR_box, htR_not_bad⟩ := hne
  have htR_bounds : ∀ q : GridNonzero n, 0 < tR q ∧ tR q < δ := fun q ↦
    htR_box q (Set.mem_univ q)
  let t : GridNonzero n → ℝ≥0 := fun q ↦ ⟨tR q, (htR_bounds q).1.le⟩
  refine ⟨t, htR_bounds, fun M hM_lo hM_hi hM_1comp ↦ ?_⟩
  exact htR_not_bad (mem_badWeightLocus_of_isOneComplemented hM_1comp hM_lo hM_hi)

/-- **Existence of Euclidean-close rigid finite-dimensional normed spaces
(`thm:rns-rigid-normed-space`).** For every `n : ℕ` and `ε > 0`, there exist strictly positive
weights `t : GridNonzero n → ℝ≥0` such that `DegreeSixSpace (fun q ↦ gridVec q.1) t` has
Banach–Mazur distance `< 1 + ε` to `EuclideanSpace ℝ (Fin n)` and possesses no `1`-complemented
subspace of dimension `2 ≤ d ≤ n - 1`. -/
theorem exists_degreeSixSpace_no_isOneComplemented (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : GridNonzero n → ℝ≥0,
      (∀ q, 0 < (t q : ℝ)) ∧
      TauCeti.banachMazurDist ℝ
        (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t)
        (EuclideanSpace ℝ (Fin n)) < 1 + ε ∧
      ∀ M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t),
        2 ≤ Module.finrank ℝ M → Module.finrank ℝ M + 1 ≤ n → ¬ M.IsOneComplemented := by
  obtain ⟨δ, hδ_pos, hδ_bm⟩ :=
    exists_delta_banachMazurDist_degreeSixSpace_lt (fun q : GridNonzero n ↦ gridVec q.val) hε
  obtain ⟨t, ht_bounds, ht_rigid⟩ :=
    exists_weights_degreeSixSpace_no_isOneComplemented n hδ_pos
  exact ⟨t, fun q ↦ (ht_bounds q).1, hδ_bm t fun q ↦ (ht_bounds q).2, ht_rigid⟩

/-- **Quantitative uniform projection lower bound in every dimension
(`cor:rns-rigid-uniform-bound`).** For every `n : ℕ` and `ε > 0`, there exist weights `t` and a
constant `c > 1` such that `DegreeSixSpace (fun q ↦ gridVec q.1) t` has Banach–Mazur distance
`< 1 + ε` to `EuclideanSpace ℝ (Fin n)` and every continuous linear retraction onto an intermediate
subspace (`2 ≤ finrank ℝ M ≤ n - 1`) has norm at least `c` (and relative projection constant
`≥ ENNReal.ofReal c`). -/
theorem exists_degreeSixSpace_uniform_lower_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : GridNonzero n → ℝ≥0) (c : ℝ), 1 < c ∧
      TauCeti.banachMazurDist ℝ
        (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t)
        (EuclideanSpace ℝ (Fin n)) < 1 + ε ∧
      (∀ M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t),
        2 ≤ Module.finrank ℝ M → Module.finrank ℝ M + 1 ≤ n →
        ∀ P : DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t →L[ℝ] M,
          (∀ y : M, P y = y) → c ≤ ‖P‖) ∧
      (∀ M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t),
        2 ≤ Module.finrank ℝ M → Module.finrank ℝ M + 1 ≤ n →
        ENNReal.ofReal c ≤ M.relativeProjectionConstant) := by
  obtain ⟨t, _, hbm, hno⟩ := exists_degreeSixSpace_no_isOneComplemented n hε
  obtain ⟨c, hc_gt, hc_bound⟩ :=
    exists_one_lt_norm_projection_of_not_isOneComplemented
      {d : ℕ | 2 ≤ d ∧ d + 1 ≤ n} fun M ⟨hlo, hhi⟩ ↦ hno M hlo hhi
  refine ⟨t, c, hc_gt, hbm, fun M hlo hhi P hP ↦ hc_bound M ⟨hlo, hhi⟩ P hP,
    fun M hlo hhi ↦ ?_⟩
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro P hP
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hc_bound M ⟨hlo, hhi⟩ P hP)

/-- **Codimension-`k` shady degree-`6` spaces.** For every `n ≥ k + 2`, there exist
weights `t` and `c > 1` such that `DegreeSixSpace (fun q ↦ gridVec q.1) t` is `c`-shady in
codimension `k`. -/
theorem exists_degreeSixSpace_isShadyInCodim {k n : ℕ} (hn : k + 2 ≤ n) :
    ∃ (t : GridNonzero n → ℝ≥0) (c : ℝ), 1 < c ∧
      IsShadyInCodim c k (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) t) := by
  obtain ⟨t, c, hc_gt, _, hc_bound, _⟩ :=
    exists_degreeSixSpace_uniform_lower_bound n zero_lt_one
  refine ⟨t, c, hc_gt, ?_⟩
  rw [isShadyInCodim_iff]
  intro Y hlo hhi P hP
  rw [finrank_degreeSixSpace] at hlo hhi
  exact hc_bound Y (by omega) hhi P hP

section UniversePolymorphic

universe u

private def uliftLinearIsometryEquiv (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ULift.{u} X ≃ₗᵢ[ℝ] X where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private def twoSpace (V₀ V₁ : Type u) : Bool → Type u
  | true => V₀
  | false => V₁

private noncomputable instance instNormedAddCommGroupTwoSpace {V₀ V₁ : Type u}
    [NormedAddCommGroup V₀] [NormedAddCommGroup V₁] :
    ∀ b : Bool, NormedAddCommGroup (twoSpace V₀ V₁ b)
  | true => (inferInstance : NormedAddCommGroup V₀)
  | false => (inferInstance : NormedAddCommGroup V₁)

private noncomputable instance instNormedSpaceTwoSpace {V₀ V₁ : Type u}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] :
    ∀ b : Bool, NormedSpace ℝ (twoSpace V₀ V₁ b)
  | true => (inferInstance : NormedSpace ℝ V₀)
  | false => (inferInstance : NormedSpace ℝ V₁)

private instance instFiniteDimensionalTwoSpace {V₀ V₁ : Type u}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] :
    ∀ b : Bool, FiniteDimensional ℝ (twoSpace V₀ V₁ b)
  | true => (inferInstance : FiniteDimensional ℝ V₀)
  | false => (inferInstance : FiniteDimensional ℝ V₁)

private theorem exists_uniform_isShadyInCodim_large (k : ℕ) (hk : 1 ≤ k)
    (V₀ V₁ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    (hdim₀ : Module.finrank ℝ V₀ = k + 2) (hdim₁ : Module.finrank ℝ V₁ = k + 3)
    (hshady₀ : ∃ c > 1, IsShadyInCodim c k V₀) (hshady₁ : ∃ c > 1, IsShadyInCodim c k V₁) :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, (k + 1) * (k + 2) ≤ n →
      ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
          (_ : FiniteDimensional ℝ X),
        Module.finrank ℝ X = n ∧ IsShadyInCodim c k X := by
  have hdimV : ∀ b : Bool, k + 2 ≤ Module.finrank ℝ (twoSpace V₀ V₁ b) := fun b ↦ match b with
    | true => by
      have h : Module.finrank ℝ (twoSpace V₀ V₁ true) = Module.finrank ℝ V₀ := rfl
      omega
    | false => by
      have h : Module.finrank ℝ (twoSpace V₀ V₁ false) = Module.finrank ℝ V₁ := rfl
      omega
  have hshadyV : ∀ b : Bool, ∃ c > 1, IsShadyInCodim c k (twoSpace V₀ V₁ b) := fun b ↦ match b with
    | true => hshady₀
    | false => hshady₁
  obtain ⟨c_star, hc_star_gt, htransfer⟩ :=
    exists_isShadyInCodim_of_forall_isOneComplemented_isometry k hk (twoSpace V₀ V₁) hdimV hshadyV
  refine ⟨c_star, hc_star_gt, fun n hn ↦ ?_⟩
  let q : ℕ := n / (k + 2)
  let r : ℕ := n % (k + 2)
  have hq_ge : k + 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 hn
  have hr_lt : r < k + 2 := Nat.mod_lt n (by omega)
  have hr_le : r ≤ q := by omega
  let a : ℕ := q - r
  let b : ℕ := r
  have hdim_sum : a * (k + 2) + b * (k + 3) = n := by
    have hdiv : (k + 2) * q + r = n := Nat.div_add_mod n (k + 2)
    calc a * (k + 2) + b * (k + 3)
        = (q - r) * (k + 2) + r * (k + 2) + r := by ring
      _ = ((q - r) + r) * (k + 2) + r := by ring
      _ = q * (k + 2) + r := by rw [Nat.sub_add_cancel hr_le]
      _ = n := by linarith
  let idx : Fin a ⊕ Fin b → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let X : Type u := PiLp ⊤ (fun s : Fin a ⊕ Fin b ↦ twoSpace V₀ V₁ (idx s))
  have hdimX : Module.finrank ℝ X = n := by
    have heq := (PiLp.continuousLinearEquiv ⊤ ℝ
      (fun s : Fin a ⊕ Fin b ↦ twoSpace V₀ V₁ (idx s))).toLinearEquiv.finrank_eq
    have hsum_inl : (∑ i : Fin a, Module.finrank ℝ (twoSpace V₀ V₁ (idx (Sum.inl i)))) =
        a * Module.finrank ℝ V₀ := by
      have hterm : ∀ i : Fin a,
          Module.finrank ℝ (twoSpace V₀ V₁ (idx (Sum.inl i))) = Module.finrank ℝ V₀ :=
        fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hsum_inr : (∑ j : Fin b, Module.finrank ℝ (twoSpace V₀ V₁ (idx (Sum.inr j)))) =
        b * Module.finrank ℝ V₁ := by
      have hterm : ∀ j : Fin b,
          Module.finrank ℝ (twoSpace V₀ V₁ (idx (Sum.inr j))) = Module.finrank ℝ V₁ :=
        fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [heq, Module.finrank_pi_fintype, Fintype.sum_sum_type, hsum_inl, hsum_inr, hdim₀, hdim₁,
      hdim_sum]
  refine ⟨X, inferInstance, inferInstance, inferInstance, hdimX, ?_⟩
  have hdimX_ge : k + 2 ≤ Module.finrank ℝ X := by
    rw [hdimX]
    exact le_trans (Nat.le_mul_of_pos_left (k + 2) (by omega)) hn
  refine htransfer hdimX_ge fun x hx ↦ ?_
  obtain ⟨s, W, hxW, hW_1c, -, hW_iso⟩ :=
    exists_isOneComplemented_linearIsometryEquiv_piLp_top (fun s ↦ twoSpace V₀ V₁ (idx s)) hx
  exact ⟨idx s, W, hxW, hW_1c, hW_iso⟩

/-- **Dimension-independent codimension-`k` uniform lower bound (`thm:rns-codim-uniform-shady`
(ii)).** For every integer `k ≥ 1`, there exists a constant `c > 1` depending only on `k` such that
for every dimension `n ≥ k + 2`, there exists an `n`-dimensional finite-dimensional real normed
space that is `c`-shady in codimension `k`. -/
theorem exists_uniform_isShadyInCodim (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, k + 2 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧ IsShadyInCodim c k X := by
  obtain ⟨t₀, c₀, hc₀, hshady₀⟩ := exists_degreeSixSpace_isShadyInCodim (k := k) (n := k + 2) le_rfl
  obtain ⟨t₁, c₁, hc₁, hshady₁⟩ :=
    exists_degreeSixSpace_isShadyInCodim (k := k) (n := k + 3) (by omega)
  let V₀ : Type u :=
    ULift.{u} (DegreeSixSpace (fun q : GridNonzero (k + 2) ↦ gridVec q.val) t₀)
  let V₁ : Type u :=
    ULift.{u} (DegreeSixSpace (fun q : GridNonzero (k + 3) ↦ gridVec q.val) t₁)
  let e₀ := uliftLinearIsometryEquiv.{u}
    (DegreeSixSpace (fun q : GridNonzero (k + 2) ↦ gridVec q.val) t₀)
  let e₁ := uliftLinearIsometryEquiv.{u}
    (DegreeSixSpace (fun q : GridNonzero (k + 3) ↦ gridVec q.val) t₁)
  have hdim₀ : Module.finrank ℝ V₀ = k + 2 :=
    e₀.toLinearEquiv.finrank_eq.trans (finrank_degreeSixSpace _ _)
  have hdim₁ : Module.finrank ℝ V₁ = k + 3 :=
    e₁.toLinearEquiv.finrank_eq.trans (finrank_degreeSixSpace _ _)
  have hshady₀' : IsShadyInCodim c₀ k V₀ := (LinearIsometryEquiv.isShadyInCodim_iff e₀).2 hshady₀
  have hshady₁' : IsShadyInCodim c₁ k V₁ := (LinearIsometryEquiv.isShadyInCodim_iff e₁).2 hshady₁
  obtain ⟨c_star, hc_star_gt, hlarge⟩ :=
    exists_uniform_isShadyInCodim_large k hk V₀ V₁ hdim₀ hdim₁
      ⟨c₀, hc₀, hshady₀'⟩ ⟨c₁, hc₁, hshady₁'⟩
  have hsmall_exists : ∀ m : {m : ℕ // k + 2 ≤ m},
      ∃ (t : GridNonzero m.val → ℝ≥0) (c : ℝ), 1 < c ∧
        IsShadyInCodim c k (DegreeSixSpace (fun q : GridNonzero m.val ↦ gridVec q.val) t) :=
    fun m ↦ exists_degreeSixSpace_isShadyInCodim m.property
  choose t_small c_small hc_small_gt hshady_small using hsmall_exists
  let S : Finset ℕ := Finset.Ico (k + 2) ((k + 1) * (k + 2))
  have hS_ne : S.Nonempty := by
    refine ⟨k + 2, Finset.mem_Ico.2 ⟨le_rfl, ?_⟩⟩
    nlinarith
  let c_map : ℕ → ℝ := fun m ↦ if hm : k + 2 ≤ m then c_small ⟨m, hm⟩ else c_star
  let c : ℝ := min c_star (S.inf' hS_ne c_map)
  have hc_inf_gt : 1 < S.inf' hS_ne c_map := by
    rw [Finset.lt_inf'_iff]
    intro m hm
    have hm_ge : k + 2 ≤ m := (Finset.mem_Ico.1 hm).1
    simpa [c_map, hm_ge] using hc_small_gt ⟨m, hm_ge⟩
  refine ⟨c, lt_min hc_star_gt hc_inf_gt, fun n hn ↦ ?_⟩
  by_cases hlt : n < (k + 1) * (k + 2)
  · have hnS : n ∈ S := Finset.mem_Ico.2 ⟨hn, hlt⟩
    have hc_le : c ≤ c_small ⟨n, hn⟩ := by
      calc c ≤ S.inf' hS_ne c_map := min_le_right _ _
        _ ≤ c_map n := Finset.inf'_le c_map hnS
        _ = c_small ⟨n, hn⟩ := by simp [c_map, hn]
    let e := uliftLinearIsometryEquiv.{u}
      (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) (t_small ⟨n, hn⟩))
    exact ⟨ULift.{u} (DegreeSixSpace (fun q : GridNonzero n ↦ gridVec q.val) (t_small ⟨n, hn⟩)),
      inferInstance, inferInstance, inferInstance,
      e.toLinearEquiv.finrank_eq.trans (finrank_degreeSixSpace _ _),
      (LinearIsometryEquiv.isShadyInCodim_iff e).2 ((hshady_small ⟨n, hn⟩).mono hc_le)⟩
  · obtain ⟨X, inst1, inst2, inst3, hdimX, hshadyX⟩ := hlarge n (by omega)
    exact ⟨X, inst1, inst2, inst3, hdimX, hshadyX.mono (min_le_left _ _)⟩

end UniversePolymorphic

end ExistenceAndRigidity

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Three-dimensional rigid space witness.** In dimension `3`, there exist strictly positive
weights `t : GridNonzero 3 → ℝ≥0` such that `DegreeSixSpace (fun q ↦ gridVec q.1) t` has
dimension `3`, Banach–Mazur distance `< 3 / 2` to `EuclideanSpace ℝ (Fin 3)`, and no
`1`-complemented `2`-dimensional subspace. -/
theorem degreeSixSpace_no_isOneComplemented_witness_fin_three :
    ∃ t : GridNonzero 3 → ℝ≥0,
      (∀ q, 0 < (t q : ℝ)) ∧
      Module.finrank ℝ (DegreeSixSpace (fun q : GridNonzero 3 ↦ gridVec q.val) t) = 3 ∧
      TauCeti.banachMazurDist ℝ
        (DegreeSixSpace (fun q : GridNonzero 3 ↦ gridVec q.val) t)
        (EuclideanSpace ℝ (Fin 3)) < 3 / 2 ∧
      ∀ M : Submodule ℝ (DegreeSixSpace (fun q : GridNonzero 3 ↦ gridVec q.val) t),
        Module.finrank ℝ M = 2 → ¬ M.IsOneComplemented := by
  obtain ⟨t, ht_pos, hbm, hno⟩ :=
    exists_degreeSixSpace_no_isOneComplemented 3 (ε := 1 / 2) (by norm_num)
  refine ⟨t, ht_pos, finrank_degreeSixSpace _ _, by norm_num at hbm ⊢; exact hbm,
    fun M hM ↦ hno M (by omega) (by omega)⟩

/-- **Dimension-threshold sharpness at `n = k + 1`.** For every `k ≥ 1` and `c > 1`, no
`(k + 1)`-dimensional real normed space can be `c`-shady in codimension `k`, showing that
`k + 2 ≤ n` is sharp in `exists_uniform_isShadyInCodim`. -/
theorem not_exists_isShadyInCodim_dim_succ.{u} {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) :
    ¬ ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (_ : FiniteDimensional ℝ X),
      Module.finrank ℝ X = k + 1 ∧ IsShadyInCodim c k X := by
  rintro ⟨X, _, _, _, hdim, hshady⟩
  exact not_isShadyInCodim_of_one_le_finrank_le_succ hk hc (by omega) (by omega) hshady

/-- **Six-dimensional `ℓ_∞`-sum codimension-`1` shadiness witness.** Taking a `3`-dimensional
codimension-`1` `c`-shady `DegreeSixSpace` `V₀` (for some `c > 1`), the `6`-dimensional
`ℓ_∞`-direct sum `PiLp ⊤ (fun _ : Fin 2 ↦ V₀)` is also `c`-shady in codimension `1`. -/
private theorem exists_isShadyInCodim_codim_one_fin_six_witness :
    ∃ (t : GridNonzero 3 → ℝ≥0) (c : ℝ),
      let V₀ := DegreeSixSpace (fun q : GridNonzero 3 ↦ gridVec q.val) t
      1 < c ∧
      Module.finrank ℝ V₀ = 3 ∧
      IsShadyInCodim c 1 V₀ ∧
      Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ V₀)) = 6 ∧
      IsShadyInCodim c 1 (PiLp ⊤ (fun _ : Fin 2 ↦ V₀)) := by
  obtain ⟨t, c₀, hc₀, hshady₀⟩ :=
    exists_degreeSixSpace_isShadyInCodim (k := 1) (n := 3) (by omega)
  let V₀ := DegreeSixSpace (fun q : GridNonzero 3 ↦ gridVec q.val) t
  obtain ⟨c₁, hc₁, htransfer⟩ :=
    exists_isShadyInCodim_of_forall_isOneComplemented_isometry 1 le_rfl (fun _ : Unit ↦ V₀)
      (fun _ ↦ by dsimp [V₀]; rw [finrank_degreeSixSpace])
      (fun _ ↦ ⟨c₀, hc₀, hshady₀⟩)
  let X := PiLp ⊤ (fun _ : Fin 2 ↦ V₀)
  have hdimX : Module.finrank ℝ X = 6 := by
    have heq := (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ V₀)).toLinearEquiv.finrank_eq
    rw [heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    dsimp [V₀]
    rw [finrank_degreeSixSpace]
  have hshadyX : IsShadyInCodim c₁ 1 X := by
    refine htransfer (by omega) fun x hx ↦ ?_
    obtain ⟨_, W, hxW, hW_1c, -, hW_iso⟩ :=
      exists_isOneComplemented_linearIsometryEquiv_piLp_top (fun _ : Fin 2 ↦ V₀) hx
    exact ⟨(), W, hxW, hW_1c, hW_iso⟩
  exact ⟨t, min c₀ c₁, lt_min hc₀ hc₁, finrank_degreeSixSpace _ _,
    hshady₀.mono (min_le_left _ _), hdimX, hshadyX.mono (min_le_right _ _)⟩

end Witnesses

end NormedSpace

end PaperLib
