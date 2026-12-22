/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import TauCeti.Analysis.Matrix.CharPowerSeries.TwoSided
public import TauCeti.RingTheory.PowerSeries.Entire.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.Matrix.FiniteCompression
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Fredholm Determinant and Closed-Walk Trace Formula over Nonarchimedean Fields

Establishes the nuclear matrix trace formula linking the characteristic power series
`Matrix.charPowerSeries` of an infinite matrix satisfying a two-sided ultrametric decay bound
`‖A i j‖ ≤ σ ^ (w i - w' j)` (`0 < σ < 1`, `w i - w' i → +∞`) to the formal exponential
`PowerSeries.seqZeta` of its closed-walk traces `closedWalkTrace A k`, together with the
row-finite matrix power realization `rowFinPow` used in Dwork's trace formula.

## Main declarations

* `AlgebraicGeometry.Dwork.pathProd`, `AlgebraicGeometry.Dwork.rowFinPow`,
  `AlgebraicGeometry.Dwork.closedWalkTrace`, `AlgebraicGeometry.Dwork.closedWalkTrace_def`
* `AlgebraicGeometry.Dwork.matrix_pow_succ_apply_eq_sum_pathProd`,
  `AlgebraicGeometry.Dwork.rowFinPow_succ_eq_tsum_pathProd`
* `AlgebraicGeometry.Dwork.summable_closedWalk`,
  `AlgebraicGeometry.Dwork.tendsto_trace_pow_finiteCompression`,
  `AlgebraicGeometry.Dwork.mul_charCoeff_eq_neg_sum_closedWalkTrace`
* `AlgebraicGeometry.Dwork.charPowerSeries_eq_seqZeta_neg_closedWalkTrace`,
  `AlgebraicGeometry.Dwork.closedWalkTrace_eq_tsum_diag_rowFinPow`,
  `AlgebraicGeometry.Dwork.charPowerSeries_isEntire_and_eq_seqZeta`
* `AlgebraicGeometry.Dwork.pathProd_and_rowFinPow_witness`
-/

@[expose] public section

open Filter Topology Finset
open scoped PowerSeries

namespace AlgebraicGeometry.Dwork

section PathAndRowFin

variable {ι R : Type*} [CommRing R]

/-- Product of matrix entries along a length-`k + 1` walk `u → γ 0 → ⋯ → γ (k - 1) → v`. -/
def pathProd (A : Matrix ι ι R) : ∀ {k : ℕ}, ι → (Fin k → ι) → ι → R
  | 0, u, _, v => A u v
  | _ + 1, u, γ, v => A u (γ 0) * pathProd A (γ 0) (fun j ↦ γ j.succ) v

/-- Length-1 walk product `pathProd A u γ v` reduces to the single entry `A u v`. -/
@[simp, grind =]
theorem pathProd_zero (A : Matrix ι ι R) (u v : ι) (γ : Fin 0 → ι) :
    pathProd A u γ v = A u v := rfl

/-- Step recurrence for `pathProd` along a length-`k + 2` walk. -/
@[simp, grind =]
theorem pathProd_succ (A : Matrix ι ι R) {k : ℕ} (u v : ι) (γ : Fin (k + 1) → ι) :
    pathProd A u γ v = A u (γ 0) * pathProd A (γ 0) (fun j ↦ γ j.succ) v := rfl

/-- Over a finite index type `α`, the `(u, v)`-entry of `B ^ (k + 1)` equals the sum of
`pathProd B u γ v` over all length-`k + 1` walks from `u` to `v`. -/
theorem matrix_pow_succ_apply_eq_sum_pathProd {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α R) :
    ∀ (k : ℕ) (u v : α), (B ^ (k + 1)) u v = ∑ γ : Fin k → α, pathProd B u γ v
  | 0, u, v => by simp
  | k + 1, u, v => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_succ_apply_eq_sum_pathProd B k _ v, mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ ↦ α) _ _ fun _ ↦ by
      simp [Fin.consEquiv, pathProd_succ]

/-- Powers of a row-finite matrix `A` whose `u`-th row vanishes outside `supp u`. -/
def rowFinPow [DecidableEq ι] (A : Matrix ι ι R) (supp : ι → Finset ι) : ℕ → Matrix ι ι R
  | 0 => 1
  | m + 1 => fun u v ↦ ∑ w ∈ supp u, A u w * rowFinPow A supp m w v

/-- The zeroth row-finite power `rowFinPow A supp 0` is the identity matrix `1`. -/
@[simp, grind =]
theorem rowFinPow_zero [DecidableEq ι] (A : Matrix ι ι R) (supp : ι → Finset ι) :
    rowFinPow A supp 0 = 1 := rfl

/-- Recursive entry formula for `rowFinPow A supp (m + 1)`. -/
theorem rowFinPow_succ [DecidableEq ι] (A : Matrix ι ι R) (supp : ι → Finset ι)
    (m : ℕ) (u v : ι) :
    rowFinPow A supp (m + 1) u v = ∑ w ∈ supp u, A u w * rowFinPow A supp m w v := rfl

/-- The first row-finite power `rowFinPow A supp 1` agrees entrywise with `A` whenever every row
`A u` is supported on `supp u`. -/
theorem rowFinPow_one [DecidableEq ι] {A : Matrix ι ι R} {supp : ι → Finset ι}
    (hsupp : ∀ u w, w ∉ supp u → A u w = 0) (u v : ι) :
    rowFinPow A supp 1 u v = A u v := by
  simp only [rowFinPow_succ, rowFinPow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq']
  split_ifs with hv
  · rfl
  · exact (hsupp u v hv).symm

/-- For a row-finite matrix `A` supported on `supp`, the walk product `pathProd A u γ v` vanishes
outside a finite set of intermediate paths `γ : Fin k → ι`. -/
theorem exists_finset_support_pathProd {A : Matrix ι ι R} {supp : ι → Finset ι}
    (hsupp : ∀ u w, w ∉ supp u → A u w = 0) :
    ∀ (k : ℕ) (u v : ι), ∃ T : Finset (Fin k → ι), ∀ γ, γ ∉ T → pathProd A u γ v = 0
  | 0, _, _ => ⟨univ, fun γ hγ ↦ (hγ (mem_univ γ)).elim⟩
  | k + 1, u, v => by
    classical
    choose T hT using fun w : ι ↦ exists_finset_support_pathProd hsupp k w v
    refine ⟨(supp u).biUnion fun w ↦ (T w).image (Fin.cons w), fun γ hγ ↦ ?_⟩
    rw [pathProd_succ]
    by_cases hw : γ 0 ∈ supp u
    · refine mul_eq_zero_of_right _ (hT (γ 0) _ fun hmem ↦ hγ <| mem_biUnion.mpr
        ⟨γ 0, hw, mem_image.mpr ⟨_, hmem, funext fun i ↦ Fin.cases (by simp) (by simp) i⟩⟩)
    · rw [hsupp u (γ 0) hw, zero_mul]

end PathAndRowFin

section TwoSidedBounds

variable {ι R : Type*} [NormedField R] [CompleteSpace R] [IsUltrametricDist R]

omit [CompleteSpace R] [IsUltrametricDist R] in
/-- Multiplicative norm bound on `pathProd A u γ v` inherited from a two-sided entrywise bound
`‖A i j‖ ≤ σ ^ (w i - w' j)` with `0 < σ`. -/
theorem norm_pathProd_le_zpow {A : Matrix ι ι R} {σ : ℝ} (hσ₀ : 0 < σ)
    {w w' : ι → ℤ} (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j)) :
    ∀ {k : ℕ} (u v : ι) (γ : Fin k → ι),
      ‖pathProd A u γ v‖ ≤ σ ^ ((w u - w' v) + ∑ j : Fin k, (w (γ j) - w' (γ j)))
  | 0, u, v, _ => by simpa using hA u v
  | k + 1, u, v, γ => by
    rw [pathProd_succ, norm_mul]
    refine (mul_le_mul (hA u (γ 0)) (norm_pathProd_le_zpow hσ₀ hA (γ 0) v (fun j ↦ γ j.succ))
      (norm_nonneg _) (zpow_nonneg hσ₀.le _)).trans_eq ?_
    rw [← zpow_add₀ hσ₀.ne', Fin.sum_univ_succ]; congr 1; ring

private lemma tendsto_sum_cofinite_atTop {δ : ι → ℤ} (hδ : Tendsto δ cofinite atTop) (k : ℕ) :
    Tendsto (fun p : ι × (Fin k → ι) ↦ δ p.1 + ∑ j : Fin k, δ (p.2 j)) cofinite atTop := by
  classical
  have hneg : {i : ι | δ i < 0}.Finite := by
    simpa only [not_le] using eventually_cofinite.mp (hδ.eventually (eventually_ge_atTop (0 : ℤ)))
  let M : ℤ := hneg.toFinset.fold min 0 δ
  have hM0 : M ≤ 0 := (fold_min_le (b := 0) (f := δ) (c := 0)).mpr (Or.inl le_rfl)
  have hM : ∀ i, M ≤ δ i := fun i ↦ by
    by_cases hi : δ i < 0
    · exact (fold_min_le (b := 0) (f := δ) (c := δ i)).mpr
        (Or.inr ⟨i, hneg.mem_toFinset.mpr hi, le_rfl⟩)
    · exact hM0.trans (not_lt.mp hi)
  rw [tendsto_atTop]; intro B
  let C : ℤ := B - (k : ℤ) * M
  have hF : {i : ι | δ i < C}.Finite := by
    simpa only [not_le] using eventually_cofinite.mp (hδ.eventually (eventually_ge_atTop C))
  refine eventually_cofinite.mpr ((hF.toFinset ×ˢ Fintype.piFinset fun _ : Fin k ↦
    hF.toFinset).finite_toSet.subset fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hp
  rw [mem_coe, mem_product, Fintype.mem_piFinset]
  have hsum : (k : ℤ) * M ≤ ∑ j : Fin k, δ (p.2 j) :=
    (by simp : (k : ℤ) * M = ∑ _ : Fin k, M).trans_le (sum_le_sum fun j _ ↦ hM (p.2 j))
  refine ⟨hF.mem_toFinset.mpr (show δ p.1 < C by dsimp only [C]; linarith),
    fun j ↦ hF.mem_toFinset.mpr ?_⟩
  change δ (p.2 j) < C
  have hrest : ((k : ℤ) - 1) * M ≤ ∑ l ∈ univ.erase j, δ (p.2 l) := by
    have hc : ((univ.erase j : Finset (Fin k)).card : ℤ) = (k : ℤ) - 1 := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      have := Fin.pos j; omega
    exact (by rw [sum_const, nsmul_eq_mul, hc] : ((k : ℤ) - 1) * M = ∑ _ ∈ univ.erase j, M).trans_le
      (sum_le_sum fun l _ ↦ hM (p.2 l))
  have hsp := (add_sum_erase univ (fun l ↦ δ (p.2 l)) (mem_univ j)).symm
  have := hM p.1; dsimp only [C]; linarith

/-- Under a two-sided decay bound `‖A i j‖ ≤ σ ^ (w i - w' j)` with `0 < σ < 1` and
`w i - w' i → +∞` along the cofinite filter, the family of closed-walk products of length `k + 1`
is unconditionally summable over `ι × (Fin k → ι)`. -/
theorem summable_closedWalk {A : Matrix ι ι R} {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {w w' : ι → ℤ} (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) (k : ℕ) :
    Summable (fun p : ι × (Fin k → ι) ↦ pathProd A p.1 p.2 p.1) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_pathProd_le_zpow hσ₀ hA p.1 p.1 p.2) ?_
  simpa only [Function.comp_def, Real.rpow_intCast] using
    (tendsto_rpow_atTop_of_base_lt_one σ (by linarith) hσ₁).comp
      (tendsto_intCast_atTop_atTop.comp (tendsto_sum_cofinite_atTop hw k))

/-- The unconditional trace of `A ^ (k + 1)` defined via all closed walks of length `k + 1`. -/
noncomputable def closedWalkTrace (A : Matrix ι ι R) (k : ℕ) : R :=
  ∑' p : ι × (Fin k → ι), pathProd A p.1 p.2 p.1

omit [CompleteSpace R] [IsUltrametricDist R] in
/-- Definitional unfolding of `closedWalkTrace` as an infinite sum over length-`k + 1` closed
walks. -/
theorem closedWalkTrace_def (A : Matrix ι ι R) (k : ℕ) :
    closedWalkTrace A k = ∑' p : ι × (Fin k → ι), pathProd A p.1 p.2 p.1 :=
  rfl

end TwoSidedBounds

section TwoSidedTrace

variable {ι R : Type*} [DecidableEq ι]
  [NormedField R] [CompleteSpace R] [IsUltrametricDist R]

/-- The traces of `(k + 1)`-st powers of finite principal compressions of `A` converge along
`Finset ι` to `closedWalkTrace A k`. -/
theorem tendsto_trace_pow_finiteCompression {A : Matrix ι ι R} {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w w' : ι → ℤ}
    (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) (k : ℕ) :
    Tendsto (fun S : Finset ι ↦
      ((A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) ^ (k + 1)).trace)
      atTop (𝓝 (closedWalkTrace A k)) := by
  have hP : Tendsto (fun S : Finset ι ↦ S ×ˢ Fintype.piFinset fun _ : Fin k ↦ S) atTop atTop :=
    tendsto_atTop_atTop.mpr fun T ↦
      ⟨T.image Prod.fst ∪ T.biUnion fun p ↦ univ.image p.2, fun S hS p hp ↦
        mem_product.mpr ⟨hS (mem_union_left _ (mem_image_of_mem _ hp)), Fintype.mem_piFinset.mpr
          fun j ↦ hS (mem_union_right _
            (mem_biUnion.mpr ⟨p, hp, mem_image_of_mem _ (mem_univ j)⟩))⟩⟩
  refine ((summable_closedWalk hσ₀ hσ₁ hA hw k).hasSum.comp hP).congr fun S ↦ ?_
  let A_S := A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)
  change (∑ p ∈ S ×ˢ Fintype.piFinset fun _ : Fin k ↦ S, pathProd A p.1 p.2 p.1) =
    (A_S ^ (k + 1)).trace
  simp only [Matrix.trace, Matrix.diag_apply, matrix_pow_succ_apply_eq_sum_pathProd,
    ← Fintype.sum_prod_type']
  have hpath : ∀ {m : ℕ} (u v : S) (γ : Fin m → S),
      pathProd A_S u γ v = pathProd A u.val (fun j ↦ (γ j).val) v.val := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih => intro u v γ; rw [pathProd_succ, pathProd_succ, ih]; rfl
  refine sum_bij (fun p hp ↦ (⟨p.1, (mem_product.mp hp).1⟩,
      fun j ↦ ⟨p.2 j, (Fintype.mem_piFinset.mp (mem_product.mp hp).2) j⟩))
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg (·.1.val) h) (funext fun j ↦ congrArg (fun x ↦
        (x.2 j).val) h))
    (fun q _ ↦ ⟨(q.1.val, fun j ↦ (q.2 j).val),
      mem_product.mpr ⟨q.1.property, Fintype.mem_piFinset.mpr fun j ↦ (q.2 j).property⟩,
      Prod.ext (Subtype.ext rfl) (funext fun _ ↦ rfl)⟩)
    (fun p hp ↦ (hpath ⟨p.1, (mem_product.mp hp).1⟩ ⟨p.1, (mem_product.mp hp).1⟩
      (fun j ↦ ⟨p.2 j, (Fintype.mem_piFinset.mp (mem_product.mp hp).2) j⟩)).symm)

/-- Newton's identity for infinite matrices satisfying a two-sided decay bound:
`r * A.charCoeff r = -∑_{j < r} A.charCoeff (r - (j + 1)) * closedWalkTrace A j`. -/
theorem mul_charCoeff_eq_neg_sum_closedWalkTrace {A : Matrix ι ι R} {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w w' : ι → ℤ}
    (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) (r : ℕ) :
    (r : R) * A.charCoeff r =
      -∑ j ∈ range r, A.charCoeff (r - (j + 1)) * closedWalkTrace A j := by
  have hc : ∀ n, Tendsto (fun S : Finset ι ↦
      (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).charpolyRev.coeff n)
      atTop (𝓝 (A.charCoeff n)) := fun n ↦
    TauCeti.tendsto_coeff_charpolyRev_finiteCompression n
      (Matrix.summable_principalMinor_of_zpow hσ₀ hσ₁ hA hw n)
  have ht := tendsto_trace_pow_finiteCompression hσ₀ hσ₁ hA hw
  have hs : ∀ s : Finset ℕ, Tendsto (fun S : Finset ι ↦
      ∑ j ∈ s, (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).charpolyRev.coeff
        (r - (j + 1)) *
        ((A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) ^ (j + 1)).trace)
      atTop (𝓝 (∑ j ∈ s, A.charCoeff (r - (j + 1)) * closedWalkTrace A j)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa only [sum_empty] using tendsto_const_nhds
    | insert a s ha ih => simp_rw [sum_insert ha]; exact ((hc (r - (a + 1))).mul (ht a)).add ih
  exact tendsto_nhds_unique
    (((hc r).const_mul (r : R)).congr fun S ↦ Matrix.mul_coeff_charpolyRev_eq_neg_sum _ r)
    (hs (range r)).neg

/-- Fredholm determinant exponential formula: the characteristic power series `A.charPowerSeries`
equals `PowerSeries.seqZeta` of the negated closed-walk traces. -/
theorem charPowerSeries_eq_seqZeta_neg_closedWalkTrace [Algebra ℚ R] {A : Matrix ι ι R} {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w w' : ι → ℤ}
    (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) :
    A.charPowerSeries =
      PowerSeries.seqZeta (fun m ↦ match m with | 0 => 0 | k + 1 => -closedWalkTrace A k) := by
  let c : ℕ → R := fun m ↦ match m with | 0 => 0 | k + 1 => -closedWalkTrace A k
  rw [← PowerSeries.logOf_inj (Matrix.constantCoeff_charPowerSeries A)
    (PowerSeries.constantCoeff_seqZeta c), PowerSeries.logOf_seqZeta,
    PowerSeries.logOf_eq_mk_iff (Matrix.constantCoeff_charPowerSeries A)]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, Matrix.coeff_charPowerSeries,
    Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
      PowerSeries.coeff i (PowerSeries.mk fun k ↦ c (k + 1)) *
        PowerSeries.coeff j A.charPowerSeries]
  simp only [PowerSeries.coeff_mk, Matrix.coeff_charPowerSeries, c, neg_mul, sum_neg_distrib]
  have hre : ∑ j ∈ range (n + 1), closedWalkTrace A j * A.charCoeff (n - j) =
      ∑ j ∈ range (n + 1), A.charCoeff (n + 1 - (j + 1)) * closedWalkTrace A j :=
    sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right, mul_comm]
  rw [hre, ← mul_charCoeff_eq_neg_sum_closedWalkTrace hσ₀ hσ₁ hA hw (n + 1), mul_comm]
  push_cast; rfl

omit [CompleteSpace R] [IsUltrametricDist R] in
/-- For a row-finite matrix `A` supported on `supp`, the `(u, v)`-entry of
`rowFinPow A supp (k + 1)` equals the infinite sum of `pathProd A u γ v` over all length-`k + 1`
walks from `u` to `v`. -/
theorem rowFinPow_succ_eq_tsum_pathProd {A : Matrix ι ι R} {supp : ι → Finset ι}
    (hsupp : ∀ u w, w ∉ supp u → A u w = 0) :
    ∀ (k : ℕ) (u v : ι),
      rowFinPow A supp (k + 1) u v = ∑' γ : Fin k → ι, pathProd A u γ v
  | 0, u, v => by rw [rowFinPow_one hsupp, tsum_fintype, Fintype.sum_unique]; rfl
  | k + 1, u, v => by
    rw [rowFinPow_succ]
    choose T hT using fun w : ι ↦ exists_finset_support_pathProd hsupp k w v
    have hfin : ∀ w, (∑' γ' : Fin k → ι, pathProd A w γ' v) = ∑ γ' ∈ T w, pathProd A w γ' v :=
      fun w ↦ tsum_eq_sum (s := T w) (hT w)
    simp_rw [rowFinPow_succ_eq_tsum_pathProd hsupp k _ v, hfin, mul_sum]
    let e : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι) := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ι)
    rw [← e.tsum_eq]
    let S := (supp u).biUnion fun w ↦ (T w).map ⟨fun γ' ↦ (w, γ'), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hS : ∀ p : ι × (Fin k → ι), p ∉ S → pathProd A u (e p) v = 0 := fun p hp ↦ by
      rw [show pathProd A u (e p) v = A u p.1 * pathProd A p.1 p.2 v by
        simp [e, Fin.consEquiv, pathProd_succ]]
      by_cases hw : p.1 ∈ supp u
      · exact mul_eq_zero_of_right _ (hT p.1 p.2 fun h ↦ hp <| mem_biUnion.mpr
          ⟨p.1, hw, mem_map.mpr ⟨p.2, h, rfl⟩⟩)
      · rw [hsupp u p.1 hw, zero_mul]
    rw [tsum_eq_sum (s := S) hS, sum_biUnion]
    · exact sum_congr rfl fun w _ ↦ by
        rw [sum_map]; exact sum_congr rfl fun γ' _ ↦ by
          simp only [e, Fin.consEquiv, pathProd_succ, Equiv.coe_fn_mk, Fin.cons_zero,
            Fin.cons_succ]; rfl
    · intro w₁ _ w₂ _ hne
      refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases mem_map.mp hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

/-- For a row-finite matrix `A` satisfying a two-sided decay bound, `closedWalkTrace A k` equals the
diagonal sum `∑' u, rowFinPow A supp (k + 1) u u`. -/
theorem closedWalkTrace_eq_tsum_diag_rowFinPow {A : Matrix ι ι R} {supp : ι → Finset ι}
    (hsupp : ∀ u w, w ∉ supp u → A u w = 0)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w w' : ι → ℤ}
    (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) (k : ℕ) :
    closedWalkTrace A k = ∑' u : ι, rowFinPow A supp (k + 1) u u := by
  have hinner : ∀ u, Summable (fun γ : Fin k → ι ↦ pathProd A u γ u) := fun u ↦ by
    obtain ⟨T, hT⟩ := exists_finset_support_pathProd hsupp k u u
    exact summable_of_ne_finset_zero (s := T) hT
  rw [closedWalkTrace, (summable_closedWalk hσ₀ hσ₁ hA hw k).tsum_prod' hinner]
  exact tsum_congr fun u ↦ (rowFinPow_succ_eq_tsum_pathProd hsupp k u u).symm

/-- Main Fredholm determinant theorem for row-finite matrices with two-sided ultrametric decay:
`A.charPowerSeries` is entire with constant term `1` and equals `PowerSeries.seqZeta` of the
negated diagonal traces of `rowFinPow A supp m`. -/
theorem charPowerSeries_isEntire_and_eq_seqZeta [Algebra ℚ R] {A : Matrix ι ι R}
    {supp : ι → Finset ι} (hsupp : ∀ u w, w ∉ supp u → A u w = 0)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {w w' : ι → ℤ}
    (hA : ∀ i j, ‖A i j‖ ≤ σ ^ (w i - w' j))
    (hw : Tendsto (fun i ↦ w i - w' i) cofinite atTop) :
    A.charPowerSeries.IsEntire ∧
      PowerSeries.constantCoeff A.charPowerSeries = 1 ∧
      A.charPowerSeries =
        PowerSeries.seqZeta (fun m ↦ -∑' u : ι, rowFinPow A supp m u u) := by
  refine ⟨PowerSeries.isEntire_iff.mpr fun ρ ↦
      Matrix.isRestricted_charPowerSeries_of_zpow hσ₀ hσ₁ hA hw ρ,
    Matrix.constantCoeff_charPowerSeries A, ?_⟩
  rw [charPowerSeries_eq_seqZeta_neg_closedWalkTrace hσ₀ hσ₁ hA hw]
  refine PowerSeries.seqZeta_congr fun m hm ↦ ?_
  rcases m with _ | k
  · exact (hm rfl).elim
  · simp only [closedWalkTrace_eq_tsum_diag_rowFinPow hsupp hσ₀ hσ₁ hA hw k]

end TwoSidedTrace

/-- Concrete witness under standard Lean axioms evaluating `pathProd` and `rowFinPow` on a
nontrivial `2 × 2` integer
matrix. -/
theorem pathProd_and_rowFinPow_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else 1
    pathProd A 0 (fun _ : Fin 1 ↦ (1 : Fin 2)) 0 = 1 ∧
      rowFinPow A (fun _ ↦ Finset.univ) 2 0 0 = 5 ∧
      rowFinPow A (fun _ ↦ Finset.univ) 2 0 1 = 4 := by
  simp [rowFinPow_succ, Fin.sum_univ_two]

end AlgebraicGeometry.Dwork
