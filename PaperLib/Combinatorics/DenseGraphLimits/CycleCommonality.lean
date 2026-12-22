module

public import PaperLib.Combinatorics.DenseGraphLimits.Commonality
public import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.DenseGraphLimits.Counting
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Alternating 2-Block Kernel and Cycle Commonality

This module constructs the `0`-regular `±1` alternating 2-block symmetric kernel and proves
Sidorenko's theorem that every cycle graph `cycleGraph k` (`3 ≤ k`) is common:

1. **Alternating 2-block kernel**:
   `fin2AlternatingKernel` on `(Fin 2, uniform)` and its unit-interval pullback
   `halfIntervalAlternatingKernel` on `([0, 1], volume)`, both `0`-regular with cycle
   homomorphism density `(-1) ^ k` for all `k ≥ 3`.
2. **Cycle commonality for all `k ≥ 3`**:
   a proof under standard Lean axioms that `(cycleGraph k).IsCommon` holds for every `k ≥ 3`:
   even cycles follow from the Rayleigh quotient on the top adjacency eigenvalue, and odd cycles
   follow from rank-1 spectral interlacing of `(2 • A - J) ± J` combined with monotonicity and
   midpoint clamping of `x ↦ x ^ k`.

## Main declarations

- `DenseGraphLimits.fin2AlternatingKernel`, `DenseGraphLimits.fin2AlternatingKernel_apply`,
  `DenseGraphLimits.isRegularOf_zero_fin2AlternatingKernel`,
  `DenseGraphLimits.kernelHomDensity_cycleGraph_fin2AlternatingKernel`
- `DenseGraphLimits.halfIntervalAlternatingKernel`,
  `DenseGraphLimits.halfIntervalAlternatingKernel_apply`,
  `DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one`,
  `DenseGraphLimits.isRegularOf_zero_halfIntervalAlternatingKernel`,
  `DenseGraphLimits.kernelHomDensity_cycleGraph_halfIntervalAlternatingKernel`
- `SimpleGraph.isCommon_cycleGraph`

## References

* Natalie Behague, Natasha Morrison, Jonathan A. Noel, *Common pairs of graphs*,
  arXiv:2208.02045 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Matrix unitInterval

/-! ### 1. Alternating 2-block kernel and cycle homomorphism densities -/

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

private def fin2AltMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 1

private lemma fin2AltMatrix_symm (i j : Fin 2) : fin2AltMatrix i j = fin2AltMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma fin2AltMatrix_sq : fin2AltMatrix ^ 2 = (-2 : ℝ) • fin2AltMatrix := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [fin2AltMatrix] <;> norm_num

private lemma fin2AltMatrix_pow_succ (m : ℕ) :
    fin2AltMatrix ^ (m + 1) = (-2 : ℝ) ^ m • fin2AltMatrix := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Matrix.mul_smul, ← sq, fin2AltMatrix_sq, smul_smul]
    congr 1

private lemma fin2AltMatrix_pow_trace (m : ℕ) :
    (fin2AltMatrix ^ (m + 1)).trace = (-2 : ℝ) ^ (m + 1) := by
  rw [fin2AltMatrix_pow_succ, Matrix.trace_smul, smul_eq_mul]
  have htr : fin2AltMatrix.trace = -2 := by
    simp [Matrix.trace, fin2AltMatrix]
  rw [htr, pow_succ]

/-- The `2 × 2` alternating `±1` symmetric kernel on `(Fin 2, uniform)` taking value `-1` on the
diagonal and `+1` off the diagonal. -/
def fin2AlternatingKernel :
    SymmKernel (Fin 2) (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) :=
  SymmKernel.ofMatrix (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))
    (fun i j ↦ fin2AltMatrix i j) fin2AltMatrix_symm

@[simp, grind =]
theorem fin2AlternatingKernel_apply (i j : Fin 2) :
    fin2AlternatingKernel i j = if i = j then (-1 : ℝ) else 1 := by
  rw [fin2AlternatingKernel, SymmKernel.ofMatrix_apply, fin2AltMatrix, Matrix.of_apply]

private lemma fin2UniformMeasure_singleton (i : Fin 2) :
    (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) {i} = (1 / 2 : ENNReal) := by
  simp [uniformOn_univ]

/-- `fin2AlternatingKernel` is `0`-regular. -/
theorem isRegularOf_zero_fin2AlternatingKernel : fin2AlternatingKernel.IsRegularOf 0 := by
  rw [SymmKernel.isRegularOf_iff]
  refine ae_of_all _ fun i ↦ ?_
  rw [SymmKernel.degree_def, integral_fintype (fin2AlternatingKernel.integrable_slice i)]
  have hreal : ∀ j : Fin 2,
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)).real {j} = 1 / 2 := fun j ↦ by
    rw [measureReal_def, fin2UniformMeasure_singleton]
    norm_num
  simp_rw [hreal, smul_eq_mul, Fin.sum_univ_two, fin2AlternatingKernel_apply]
  fin_cases i <;> norm_num

private lemma fin2UniformMeasure_pi_singleton {n : ℕ} (x : Fin n → Fin 2) :
    (Measure.pi fun _ : Fin n ↦
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))).real {x} = (1 / 2 : ℝ) ^ n := by
  rw [measureReal_def]
  have hs : ({x} : Set (Fin n → Fin 2)) = Set.univ.pi fun i ↦ ({x i} : Set (Fin 2)) := by
    ext y; simp [funext_iff]
  rw [hs, Measure.pi_pi]
  simp_rw [fin2UniformMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow]
  norm_num

private def matrixWalkProd {κ : Type*} (M : Matrix κ κ ℝ) (a b : κ) :
    ∀ m : ℕ, (Fin m → κ) → ℝ
  | 0, _ => M a b
  | m + 1, x => M a (x 0) * matrixWalkProd M (x 0) b m (Fin.tail x)

private lemma sum_matrixWalkProd {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ)
    (a b : κ) :
    ∀ m : ℕ, (∑ x : Fin m → κ, matrixWalkProd M a b m x) = (M ^ (m + 1)) a b
  | 0 => by simp [matrixWalkProd, pow_one]
  | m + 1 => by
    rw [pow_succ', Matrix.mul_apply]
    let e : (Fin (m + 1) → κ) ≃ κ × (Fin m → κ) := (Fin.consEquiv fun _ : Fin (m + 1) ↦ κ).symm
    rw [Fintype.sum_equiv e _ (fun p : κ × (Fin m → κ) ↦ M a p.1 * matrixWalkProd M p.1 b m p.2)
      fun x ↦ by
        simp only [matrixWalkProd, e]
        rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, sum_matrixWalkProd M u b m]

private lemma prod_cycle_eq_matrixWalkProd {κ : Type*} (M : Matrix κ κ ℝ) :
    ∀ (m : ℕ) (a : κ) (x : Fin (m + 1) → κ),
      (∏ i : Fin (m + 2),
          M ((Fin.cons a x : Fin (m + 2) → κ) i) ((Fin.cons a x : Fin (m + 2) → κ) (i + 1))) =
        matrixWalkProd M a a (m + 1) x := by
  suffices hgen : ∀ (m : ℕ) (a b : κ) (x : Fin m → κ),
      M a (if h : 0 < m then x ⟨0, h⟩ else b) *
          (∏ i : Fin m, M (x i) (if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else b)) =
        matrixWalkProd M a b m x by
    intro m a x
    have hspec := hgen (m + 1) a a x
    rw [Fin.prod_univ_succ]
    have h0 : (Fin.cons a x : Fin (m + 2) → κ) 0 = a := rfl
    have h1 : (Fin.cons a x : Fin (m + 2) → κ) 1 = x 0 := by
      have : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
      rw [this, Fin.cons_succ]
    rw [h0, zero_add, h1]
    have htail : (∏ i : Fin (m + 1),
        M ((Fin.cons a x : Fin (m + 2) → κ) i.succ)
          ((Fin.cons a x : Fin (m + 2) → κ) (i.succ + 1))) =
        ∏ i : Fin (m + 1),
          M (x i) (if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else a) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.cons_succ]
      by_cases hi : i.val + 1 < m + 1
      · have hdi : (if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else a) =
            x ⟨i.val + 1, hi⟩ := by
          split_ifs
          rfl
        have hsucc : i.succ + 1 = Fin.succ ⟨i.val + 1, hi⟩ := by
          ext
          simp only [Fin.val_add, Fin.val_succ, Fin.val_one_of_two_le (by omega : 2 ≤ m + 2)]
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hdi, hsucc, Fin.cons_succ]
      · have hdi : (if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else a) = a := by
          split_ifs
          rfl
        have him : i.val = m := by omega
        have hzero : i.succ + 1 = 0 := by
          ext
          simp only [Fin.val_add, Fin.val_succ, him,
            Fin.val_one_of_two_le (by omega : 2 ≤ m + 2), Fin.val_zero]
          exact Nat.mod_self _
        rw [hdi, hzero, Fin.cons_zero]
    rw [htail]
    have hdi0 : (if h : 0 < m + 1 then x ⟨0, h⟩ else a) = x 0 := by
      split_ifs <;> first | rfl | omega
    rw [hdi0] at hspec
    exact hspec
  intro m
  induction m with
  | zero =>
    intro a b x
    simp [matrixWalkProd]
  | succ m ih =>
    intro a b x
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hdi0 : (if h : 0 < m + 1 then x ⟨0, h⟩ else b) = x 0 := by
      split_ifs
      rfl
    rw [matrixWalkProd, Fin.prod_univ_succ, hdi0]
    have htail := ih (x 0) b (Fin.tail x)
    rw [← htail]
    simp only [Fin.val_zero, zero_add]
    congr 2
    · split_ifs <;> first | rfl | (exfalso; omega)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.val < m := i.isLt
      simp only [Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega)

private lemma trace_pow_eq_sum_cycle_prod {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (m : ℕ) :
    (∑ x : Fin (m + 2) → κ, ∏ i : Fin (m + 2), M (x i) (x (i + 1))) = (M ^ (m + 2)).trace := by
  let e : (Fin (m + 2) → κ) ≃ κ × (Fin (m + 1) → κ) :=
    (Fin.consEquiv fun _ : Fin (m + 2) ↦ κ).symm
  rw [Fintype.sum_equiv e _
    (fun p : κ × (Fin (m + 1) → κ) ↦
      ∏ i : Fin (m + 2),
        M ((Fin.cons p.1 p.2 : Fin (m + 2) → κ) i)
          ((Fin.cons p.1 p.2 : Fin (m + 2) → κ) (i + 1)))
    (fun x ↦ by
      have hx : Fin.cons (e x).1 (e x).2 = x := Fin.cons_self_tail x
      rw [hx])]
  rw [Fintype.sum_prod_type]
  simp_rw [prod_cycle_eq_matrixWalkProd, sum_matrixWalkProd, Matrix.trace, Matrix.diag_apply]

/-- For every `k ≥ 3`, the cycle homomorphism density of `cycleGraph k` in `fin2AlternatingKernel`
equals `(-1 : ℝ) ^ k`. -/
theorem kernelHomDensity_cycleGraph_fin2AlternatingKernel {k : ℕ} (hk : 3 ≤ k) :
    kernelHomDensity (SimpleGraph.cycleGraph k) fin2AlternatingKernel = (-1 : ℝ) ^ k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [kernelHomDensity_def, integral_fintype (SymmKernel.integrable_prod_edgeFactor _ _)]
  have hpi : ∀ x : Fin (m + 2) → Fin 2,
      (Measure.pi fun _ : Fin (m + 2) ↦
        (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))).real {x} =
          (1 / 2 : ℝ) ^ (m + 2) :=
    fun x ↦ fin2UniformMeasure_pi_singleton x
  simp_rw [hpi, smul_eq_mul, ← Finset.mul_sum]
  have hedge_eq : (SimpleGraph.cycleGraph (m + 2)).edgeFinset =
      Finset.univ.image (fun i : Fin (m + 2) ↦ s(i, i + 1)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      constructor
      · intro huv
        rw [SimpleGraph.mem_edgeSet] at huv
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
        · exact ⟨u, Finset.mem_univ _, by rw [h]⟩
        · exact ⟨v, Finset.mem_univ _, by rw [h, Sym2.eq_swap]⟩
      · rintro ⟨i, -, hi⟩
        have hcyc := TauCeti.cycleGraph_adj_add_one hk i
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcyc
        · exact hcyc.symm
  have hinj_edge : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))),
      ∀ j ∈ (Finset.univ : Finset (Fin (m + 2))), s(i, i + 1) = s(j, j + 1) → i = j := by
    intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨hij, _⟩ | ⟨hij, hji⟩
    · exact hij
    · exfalso
      have h2 : (2 : Fin (m + 2)) = 0 := by
        calc (2 : Fin (m + 2)) = 1 + 1 := Fin.ext (by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m + 2)])
          _ = (j + 1 + 1) - j := by abel
          _ = (i + 1) - j := by rw [← hij]
          _ = j - j := by rw [hji]
          _ = 0 := sub_self j
      have hval : (2 : ℕ) % (m + 2) = 0 := congrArg Fin.val h2
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hprod : ∀ x : Fin (m + 2) → Fin 2,
      (∏ e ∈ (SimpleGraph.cycleGraph (m + 2)).edgeFinset, fin2AlternatingKernel.edgeFactor x e) =
        ∏ i : Fin (m + 2), fin2AltMatrix (x i) (x (i + 1)) := by
    intro x
    rw [hedge_eq, Finset.prod_image hinj_edge]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [SymmKernel.edgeFactor_mk, fin2AlternatingKernel_apply]
    rfl
  simp_rw [hprod]
  rw [trace_pow_eq_sum_cycle_prod fin2AltMatrix m, fin2AltMatrix_pow_trace (m + 1)]
  rw [show (m + 1 + 1) = m + 2 by ring,
    show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow, ← mul_assoc,
    mul_comm ((1 / 2 : ℝ) ^ (m + 2)) ((-1 : ℝ) ^ (m + 2)), mul_assoc, ← mul_pow]
  norm_num

private def halfPartition (x : I) : Fin 2 :=
  if (x : ℝ) ≤ 1 / 2 then 0 else 1

private lemma measurable_halfPartition : Measurable halfPartition :=
  Measurable.ite
    (measurableSet_le continuous_subtypeVal.measurable measurable_const)
    measurable_const measurable_const

private lemma volume_Iic_half :
    (volume : Measure I) {x : I | (x : ℝ) ≤ 1 / 2} = (1 / 2 : ENNReal) := by
  have hreal : ((volume : Measure I) {x : I | (x : ℝ) ≤ 1 / 2}).toReal = 1 / 2 := by
    have hs : MeasurableSet {x : I | (x : ℝ) ≤ 1 / 2} :=
      measurableSet_le continuous_subtypeVal.measurable measurable_const
    have hind : ∀ x : I, Set.indicator {x : I | (x : ℝ) ≤ 1 / 2} (1 : I → ℝ) x =
        if (x : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0 := fun x ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [← Measure.real_def, ← integral_indicator_one hs]
    simp_rw [hind]
    rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun t : ℝ ↦ if t ≤ 1 / 2 then 1 else 0)]
    have hint1 :
        IntervalIntegrable (fun t : ℝ ↦ if t ≤ 1 / 2 then (1 : ℝ) else 0) volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := 1)).mono_fun'
        ((measurable_const.ite (measurableSet_le measurable_id measurable_const)
          measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by dsimp only; split_ifs <;> norm_num)
    have hint2 :
        IntervalIntegrable (fun t : ℝ ↦ if t ≤ 1 / 2 then (1 : ℝ) else 0) volume (1 / 2) 1 :=
      (intervalIntegrable_const (c := 1)).mono_fun'
        ((measurable_const.ite (measurableSet_le measurable_id measurable_const)
          measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by dsimp only; split_ifs <;> norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hL : (∫ t in (0 : ℝ)..(1 / 2), if t ≤ 1 / 2 then (1 : ℝ) else 0) = 1 / 2 := by
      have hcon : (∫ t in (0 : ℝ)..(1 / 2), if t ≤ 1 / 2 then (1 : ℝ) else 0) =
          ∫ t in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          split_ifs with h
          · rfl
          · exact absurd ht.2 h)
      rw [hcon, intervalIntegral.integral_const]
      norm_num
    have hR : (∫ t in (1 / 2 : ℝ)..1, if t ≤ 1 / 2 then (1 : ℝ) else 0) = 0 := by
      have hcon : (∫ t in (1 / 2 : ℝ)..1, if t ≤ 1 / 2 then (1 : ℝ) else 0) =
          ∫ t in (1 / 2 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          split_ifs with h
          · exact absurd h (not_le.mpr ht.1)
          · rfl)
      rw [hcon, intervalIntegral.integral_zero]
    rw [hL, hR, add_zero]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num)).mp
    (by simpa using hreal)

private lemma measurePreserving_halfPartition :
    MeasurePreserving halfPartition volume
      (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) := by
  refine ⟨measurable_halfPartition, Measure.ext_of_singleton fun i ↦ ?_⟩
  rw [Measure.map_apply measurable_halfPartition (measurableSet_singleton _),
    fin2UniformMeasure_singleton]
  fin_cases i <;> dsimp
  · have hpre : halfPartition ⁻¹' {(0 : Fin 2)} = {x : I | (x : ℝ) ≤ 1 / 2} := by
      ext x; simp [halfPartition]
    rw [hpre, volume_Iic_half]
  · have hpre : halfPartition ⁻¹' {(1 : Fin 2)} = ({x : I | (x : ℝ) ≤ 1 / 2})ᶜ := by
      ext x
      simp [halfPartition]
    have hs : MeasurableSet {x : I | (x : ℝ) ≤ 1 / 2} :=
      measurableSet_le continuous_subtypeVal.measurable measurable_const
    rw [hpre, measure_compl hs (measure_ne_top _ _), measure_univ, volume_Iic_half]
    norm_num

/-- The unit-interval `2 × 2` alternating `±1` kernel `B` on `([0, 1], volume)` equal to `-1` on
`[0, 1/2]^2 ∪ (1/2, 1]^2` and `+1` on the off-diagonal blocks. -/
def halfIntervalAlternatingKernel : SymmKernel I (volume : Measure I) :=
  fin2AlternatingKernel.comap halfPartition measurable_halfPartition volume

@[simp, grind =]
theorem halfIntervalAlternatingKernel_apply (x y : I) :
    halfIntervalAlternatingKernel x y =
      if (x : ℝ) ≤ 1 / 2 ↔ (y : ℝ) ≤ 1 / 2 then (-1 : ℝ) else 1 := by
  rw [halfIntervalAlternatingKernel, SymmKernel.comap_apply, fin2AlternatingKernel_apply]
  dsimp only [halfPartition]
  simp only [one_div]
  by_cases hx : (x : ℝ) ≤ 2⁻¹ <;> by_cases hy : (y : ℝ) ≤ 2⁻¹ <;> simp [hx, hy]

theorem abs_halfIntervalAlternatingKernel_le_one (x y : I) :
    |halfIntervalAlternatingKernel x y| ≤ 1 := by
  rw [halfIntervalAlternatingKernel_apply]
  split_ifs <;> norm_num

/-- `halfIntervalAlternatingKernel` is `0`-regular. -/
theorem isRegularOf_zero_halfIntervalAlternatingKernel :
    halfIntervalAlternatingKernel.IsRegularOf 0 :=
  isRegularOf_zero_fin2AlternatingKernel.comap measurePreserving_halfPartition

/-- For every `k ≥ 3`,
`kernelHomDensity (cycleGraph k) halfIntervalAlternatingKernel = (-1) ^ k`. -/
theorem kernelHomDensity_cycleGraph_halfIntervalAlternatingKernel {k : ℕ} (hk : 3 ≤ k) :
    kernelHomDensity (SimpleGraph.cycleGraph k) halfIntervalAlternatingKernel = (-1 : ℝ) ^ k := by
  rw [halfIntervalAlternatingKernel,
    kernelHomDensity_comap (SimpleGraph.cycleGraph k) fin2AlternatingKernel
      measurePreserving_halfPartition,
    kernelHomDensity_cycleGraph_fin2AlternatingKernel hk]

end DenseGraphLimits

/-! ### 2. Cycle commonality for all lengths `k ≥ 3` -/

namespace SimpleGraph

section CycleCommon

open TauCeti.DenseGraphLimits

private lemma two_pow_one_sub_le_pow_add_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) : (2 : ℝ) ^ (1 - (m : ℤ)) ≤ p ^ m + (1 - p) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · have h1 : (1 : ℝ) + (m : ℝ) * (2 * p - 1) ≤ (1 + (2 * p - 1)) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have h2 : (1 : ℝ) + (m : ℝ) * (1 - 2 * p) ≤ (1 + (1 - 2 * p)) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have hsum : (2 : ℝ) ≤ (2 * p) ^ m + (2 * (1 - p)) ^ m := by
      have h1' : 1 + (m : ℝ) * (2 * p - 1) ≤ (2 * p) ^ m := by
        simpa only [add_sub_cancel] using h1
      have h2' : 1 + (m : ℝ) * (1 - 2 * p) ≤ (2 * (1 - p)) ^ m := by
        convert h2 using 2
        ring
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ m ≤ ((2 * p) ^ m + (2 * (1 - p)) ^ m) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right hsum hpow_pos.le
    have hLHS : (2 : ℝ) / (2 : ℝ) ^ m = (2 : ℝ) ^ (1 - (m : ℤ)) := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
    have hRHS : ((2 * p) ^ m + (2 * (1 - p)) ^ m) / (2 : ℝ) ^ m = p ^ m + (1 - p) ^ m := by
      rw [mul_pow, mul_pow, add_div]
      have h2ne : ((2 : ℝ) ^ m) ≠ 0 := hpow_pos.ne'
      field_simp [h2ne]
    rwa [hLHS, hRHS] at hdiv

private lemma walk_eq_of_length_eq_of_getVert_eq {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ {v : V} {w₁ w₂ : G.Walk u v}, w₁.length = w₂.length →
      (∀ j, j ≤ w₁.length → w₁.getVert j = w₂.getVert j) → w₁ = w₂
  | _, .nil, .nil, _, _ => rfl
  | _, .nil, .cons _ _, hlen, _ => by simp at hlen
  | _, .cons _ _, .nil, hlen, _ => by simp at hlen
  | _, .cons (v := b₁) h₁ q₁, .cons (v := b₂) h₂ q₂, hlen, hget => by
    have hb : b₁ = b₂ := by simpa using hget 1 (by simp)
    subst hb
    congr 1
    refine walk_eq_of_length_eq_of_getVert_eq (by simpa using hlen) fun j hj ↦ ?_
    simpa using hget (j + 1) (by simp; omega)

private def walkFromCycleHom {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 3 ≤ k)
    (f : cycleGraph k →g G) :
    ∀ r : ℕ, r ≤ k → G.Walk (f ⟨(k - r) % k, Nat.mod_lt _ (by omega)⟩) (f ⟨0, by omega⟩)
  | 0, _ =>
    Walk.copy .nil (congrArg f (Fin.ext (by simp))) rfl
  | r + 1, hr =>
    let _ : NeZero k := ⟨by omega⟩
    let hk_pos : 0 < k := by omega
    let hlt : k - (r + 1) < k := by omega
    let m : Fin k := ⟨k - (r + 1), hlt⟩
    let hadj : (cycleGraph k).Adj m (m + 1) := TauCeti.cycleGraph_adj_add_one hk m
    let hm1 : (m + 1 : Fin k) = ⟨(k - r) % k, Nat.mod_lt _ hk_pos⟩ := by
      ext
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega)]
      congr 1
      change k - (r + 1) + 1 = k - r
      omega
    let hf_adj : G.Adj (f m) (f ⟨(k - r) % k, Nat.mod_lt _ hk_pos⟩) := by
      rw [← hm1]
      exact f.map_adj hadj
    Walk.copy (Walk.cons hf_adj (walkFromCycleHom hk f r (by omega)))
      (congrArg f (Fin.ext (Nat.mod_eq_of_lt hlt).symm)) rfl

private lemma length_walkFromCycleHom {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 3 ≤ k)
    (f : cycleGraph k →g G) : ∀ (r : ℕ) (hr : r ≤ k), (walkFromCycleHom hk f r hr).length = r
  | 0, _ => by
    dsimp only [walkFromCycleHom]
    rw [Walk.length_copy, Walk.length_nil]
  | r + 1, hr => by
    dsimp only [walkFromCycleHom]
    rw [Walk.length_copy, Walk.length_cons, length_walkFromCycleHom hk f r (by omega)]

private lemma getVert_walkFromCycleHom {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 3 ≤ k)
    (f : cycleGraph k →g G) : ∀ (r : ℕ) (hr : r ≤ k) (j : ℕ), j ≤ r →
      (walkFromCycleHom hk f r hr).getVert j = f ⟨(k - r + j) % k, Nat.mod_lt _ (by omega)⟩
  | 0, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    dsimp only [walkFromCycleHom]
    rw [Walk.getVert_copy, Walk.getVert_zero]
    congr 1; ext; simp
  | r + 1, hr, j, hj => by
    dsimp only [walkFromCycleHom]
    rw [Walk.getVert_copy]
    cases j with
    | zero =>
      rw [Walk.getVert_zero]
      congr 1; ext
      simp [Nat.mod_eq_of_lt (by omega : k - (r + 1) < k)]
    | succ j =>
      rw [Walk.getVert_cons _ _ (Nat.succ_ne_zero j)]
      simp only [Nat.succ_sub_one]
      rw [getVert_walkFromCycleHom hk f r (by omega) j (by omega)]
      rw [show k - r + j = k - (r + 1) + (j + 1) by omega]

private def cycleGraphHomEquivClosedWalk {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k →g G) ≃ Σ u : Fin n, {w : G.Walk u u // w.length = k} where
  toFun f := ⟨f ⟨0, by omega⟩,
    ⟨(walkFromCycleHom hk f k le_rfl).copy (congrArg f (Fin.ext (by simp))) rfl,
      by rw [Walk.length_copy, length_walkFromCycleHom]⟩⟩
  invFun := fun ⟨u, w, hlen⟩ ↦
    { toFun := fun i ↦ w.getVert i.val
      map_rel' := fun {i j} hij ↦ by
        have : NeZero k := ⟨by omega⟩
        have hadj_succ : ∀ m : Fin k,
            G.Adj (w.getVert m.val) (w.getVert (m + 1).val) := fun m ↦ by
          by_cases hm : m.val + 1 < k
          · have h1 : (m + 1).val = m.val + 1 := by
              rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt hm]
            rw [h1]
            exact w.adj_getVert_succ (by omega)
          · have hmk : m.val + 1 = k := by omega
            have h0 : (m + 1).val = 0 := by
              rw [Fin.val_add, Fin.val_one_of_two_le (by omega), hmk, Nat.mod_self]
            have hlen0 : w.getVert k = w.getVert 0 := by
              rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
            rw [h0, ← hlen0, ← congrArg w.getVert hmk]
            exact w.adj_getVert_succ (by omega)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with h | h
        · rw [h]; exact hadj_succ i
        · rw [h]; exact (hadj_succ j).symm }
  left_inv f := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    change ((walkFromCycleHom hk f k le_rfl).copy _ rfl).getVert i.val = f i
    rw [Walk.getVert_copy, getVert_walkFromCycleHom hk f k le_rfl i.val (by omega)]
    simp [Nat.mod_eq_of_lt i.isLt]
  right_inv := by
    rintro ⟨u, w, hlen⟩
    have h_eq : ∀ {a b : Fin n} (hab : a = b) {w₁ : G.Walk a a} {w₂ : G.Walk b b}
        {hl₁ : w₁.length = k} {hl₂ : w₂.length = k},
        w₁.copy hab hab = w₂ →
        (⟨a, ⟨w₁, hl₁⟩⟩ : Σ x : Fin n, {w : G.Walk x x // w.length = k}) = ⟨b, ⟨w₂, hl₂⟩⟩ := by
      rintro a _ rfl w₁ w₂ hl₁ hl₂ hw
      simp only [Walk.copy_rfl_rfl] at hw
      subst hw
      rfl
    have hlast : ∀ (f : cycleGraph k →g G),
        (walkFromCycleHom hk f k le_rfl).getVert k = f ⟨0, by omega⟩ := fun f ↦ by
      have hv := (walkFromCycleHom hk f k le_rfl).getVert_length
      rwa [length_walkFromCycleHom hk f k le_rfl] at hv
    have hu : w.getVert 0 = u := w.getVert_zero
    refine h_eq hu ?_
    refine walk_eq_of_length_eq_of_getVert_eq ?_ fun j hj ↦ ?_
    · rw [Walk.length_copy, Walk.length_copy, length_walkFromCycleHom, hlen]
    · rw [Walk.length_copy, Walk.length_copy, length_walkFromCycleHom] at hj
      rw [Walk.getVert_copy, Walk.getVert_copy]
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [hlast]
        change w.getVert 0 = w.getVert j
        rw [hu, ← hlen, w.getVert_length]
      · rw [getVert_walkFromCycleHom hk _ k le_rfl j hj]
        simp only [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt hlt]
        rfl

private lemma homDensityFin_cycleGraph_eq_trace_div {n k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    homDensityFin (cycleGraph k) G = ((G.adjMatrix ℝ) ^ k).trace / (n : ℝ) ^ k := by
  rw [homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
    Nat.card_congr (cycleGraphHomEquivClosedWalk hk), Nat.card_eq_fintype_card,
    Fintype.card_sigma, trace_adjMatrix_pow_eq_card_closedWalks]

private lemma adjMatrix_compl_add_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] :
    (Gᶜ).adjMatrix ℝ + 1 = Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - G.adjMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [adjMatrix_apply]
  · simp [adjMatrix_apply, compl_adj, hij]; split_ifs <;> ring

private lemma trace_pow_nonneg_and_le_of_entry_in_Icc {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hB0 : ∀ i j, 0 ≤ B i j) (hB1 : ∀ i j, B i j ≤ 1) :
    ∀ r : ℕ, 0 ≤ (B ^ r).trace ∧ (B ^ r).trace ≤ (n : ℝ) ^ max r 1 := by
  have hentry :
      ∀ r : ℕ, 1 ≤ r → ∀ i j : Fin n, 0 ≤ (B ^ r) i j ∧ (B ^ r) i j ≤ (n : ℝ) ^ (r - 1) := by
    intro r
    induction r with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ i j
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa using ⟨hB0 i j, hB1 i j⟩
      · rw [pow_succ, Matrix.mul_apply]
        have hsum0 : 0 ≤ ∑ m : Fin n, (B ^ r) i m * B m j :=
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih hr i m).1 (hB0 m j)
        have hsum1 : ∑ m : Fin n, (B ^ r) i m * B m j ≤ (n : ℝ) ^ r := by
          calc ∑ m : Fin n, (B ^ r) i m * B m j
              ≤ ∑ _m : Fin n, (n : ℝ) ^ (r - 1) * 1 :=
                Finset.sum_le_sum fun m _ ↦ mul_le_mul (ih hr i m).2 (hB1 m j) (hB0 m j)
                  (by positivity)
            _ = (n : ℝ) * (n : ℝ) ^ (r - 1) := by simp
            _ = (n : ℝ) ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
        simpa [Nat.add_sub_cancel] using ⟨hsum0, hsum1⟩
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Matrix.trace]
  · rw [max_eq_left hr, Matrix.trace]
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hentry r hr i i).1, ?_⟩
    calc ∑ i : Fin n, (B ^ r) i i
        ≤ ∑ _i : Fin n, (n : ℝ) ^ (r - 1) := Finset.sum_le_sum fun i _ ↦ (hentry r hr i i).2
      _ = (n : ℝ) * (n : ℝ) ^ (r - 1) := by simp
      _ = (n : ℝ) ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]

private lemma trace_add_one_pow_sub_trace_pow_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB0 : ∀ i j, 0 ≤ B i j) (hB1 : ∀ i j, B i j ≤ 1) :
    ((B + 1) ^ k).trace - (B ^ k).trace ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) := by
  have hcomm : Commute B 1 := Commute.one_right B
  rw [hcomm.add_pow k, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, Matrix.trace_add,
    add_sub_cancel_right, Matrix.trace_sum]
  simp_rw [← nsmul_eq_mul', Matrix.trace_smul, nsmul_eq_mul]
  calc ∑ j ∈ Finset.range k, (k.choose j : ℝ) * (B ^ j).trace
      ≤ ∑ j ∈ Finset.range k, (k.choose j : ℝ) * (n : ℝ) ^ (k - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have htr := (trace_pow_nonneg_and_le_of_entry_in_Icc hn hB0 hB1 j).2
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hpow : (n : ℝ) ^ max j 1 ≤ (n : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ hn1 (by omega)
        exact mul_le_mul_of_nonneg_left (htr.trans hpow) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range k, (k.choose j : ℝ)) * (n : ℝ) ^ (k - 1) := by
        rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [← h2, Finset.sum_range_succ]
        linarith [(Nat.cast_nonneg (α := ℝ) (k.choose k))]

private lemma trace_even_pow_ge_of_symm_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk : Even k)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (hW0 : ∀ i j, 0 ≤ W i j) :
    ((∑ i : Fin n, ∑ j : Fin n, W i j) / (n : ℝ)) ^ k ≤ (W ^ k).trace := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htr : (W ^ k).trace = ∑ i : Fin (Fintype.card (Fin n)), hW.eigenvalues₀ i ^ k := by
    rw [hW.trace_pow_eq_sum_eigenvalues_pow k]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
      rw [hW.eigenvalues_apply_equivOfCardEq]).symm
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hW.isSymm ones
  have hdot1 : ones ⬝ᵥ ones = n := by simp [dotProduct, ones]
  have hdot2 : ones ⬝ᵥ (W *ᵥ ones) = ∑ i : Fin n, ∑ j : Fin n, W i j := by
    simp [dotProduct, Matrix.mulVec, ones]
  rw [hdot1, hdot2] at hray
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have havg_nonneg : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, W i j) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW0 i j) hn_pos.le
  have havg_le :
      (∑ i : Fin n, ∑ j : Fin n, W i j) / (n : ℝ) ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (div_le_iff₀ hn_pos).mpr hray
  obtain ⟨m, rfl⟩ := hk
  have hev_nonneg : ∀ i : Fin (Fintype.card (Fin n)), 0 ≤ hW.eigenvalues₀ i ^ (m + m) := fun i ↦ by
    rw [← two_mul, pow_mul']
    exact sq_nonneg _
  calc ((∑ i : Fin n, ∑ j : Fin n, W i j) / (n : ℝ)) ^ (m + m)
      ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ^ (m + m) :=
        pow_le_pow_left₀ havg_nonneg havg_le _
    _ ≤ ∑ i : Fin (Fintype.card (Fin n)), hW.eigenvalues₀ i ^ (m + m) :=
        Finset.single_le_sum (fun i _ ↦ hev_nonneg i) (Finset.mem_univ _)
    _ = (W ^ (m + m)).trace := htr.symm

private lemma odd_pow_sub_ge_outside {k : ℕ} (hk : Odd k) {c x y : ℝ} (hc : 0 ≤ c)
    (hyx : y ≤ x) (hcase : c ≤ y ∨ x ≤ -c) :
    (k : ℝ) * c ^ (k - 1) * (x - y) ≤ x ^ k - y ^ k := by
  have hkpos : 1 ≤ k := hk.pos
  have hfactor : x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
    rw [mul_comm, geom_sum₂_mul x y k]
  rw [hfactor]
  have hsum_ge : (k : ℝ) * c ^ (k - 1) ≤ ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
    calc (k : ℝ) * c ^ (k - 1)
        = ∑ _j ∈ Finset.range k, c ^ (k - 1) := by simp [Finset.sum_const]
      _ ≤ ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rcases hcase with hcy | hxc
        · have hy0 : 0 ≤ y := hc.trans hcy
          have hx0 : 0 ≤ x := hy0.trans hyx
          have h1 : c ^ j ≤ x ^ j := pow_le_pow_left₀ hc (hcy.trans hyx) j
          have h2 : c ^ (k - 1 - j) ≤ y ^ (k - 1 - j) := pow_le_pow_left₀ hc hcy _
          have hpow : c ^ j * c ^ (k - 1 - j) = c ^ (k - 1) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [← hpow]
          exact mul_le_mul h1 h2 (pow_nonneg hc _) (pow_nonneg hx0 _)
        · have hy : y ≤ -c := hyx.trans hxc
          have h1 : c ≤ -x := by linarith
          have h2 : c ≤ -y := by linarith
          have hx0 : 0 ≤ -x := hc.trans h1
          have hy0 : 0 ≤ -y := hc.trans h2
          have hp1 : c ^ j ≤ (-x) ^ j := pow_le_pow_left₀ hc h1 j
          have hp2 : c ^ (k - 1 - j) ≤ (-y) ^ (k - 1 - j) := pow_le_pow_left₀ hc h2 _
          have hmul : c ^ (k - 1) ≤ (-x) ^ j * (-y) ^ (k - 1 - j) := by
            have hpow : c ^ j * c ^ (k - 1 - j) = c ^ (k - 1) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [← hpow]
            exact mul_le_mul hp1 hp2 (pow_nonneg hc _) (pow_nonneg hx0 _)
          have hpar : Even (k - 1) := by
            rcases hk with ⟨m, rfl⟩
            exact ⟨m, by omega⟩
          have hsign : (-x) ^ j * (-y) ^ (k - 1 - j) = x ^ j * y ^ (k - 1 - j) := by
            rw [neg_pow x j, neg_pow y (k - 1 - j)]
            calc ((-1 : ℝ) ^ j * x ^ j) * ((-1 : ℝ) ^ (k - 1 - j) * y ^ (k - 1 - j))
                = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - 1 - j) * (x ^ j * y ^ (k - 1 - j)) := by ring
              _ = (-1 : ℝ) ^ (j + (k - 1 - j)) * (x ^ j * y ^ (k - 1 - j)) := by rw [← pow_add]
              _ = x ^ j * y ^ (k - 1 - j) := by
                  rw [Nat.add_sub_cancel' (by omega : j ≤ k - 1), hpar.neg_one_pow, one_mul]
          rwa [← hsign]
  rw [mul_comm ((k : ℝ) * c ^ (k - 1))]
  exact mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hyx)

private lemma odd_pow_sub_le_inside {k : ℕ} {c u v : ℝ} (hc : 0 ≤ c) (huv : u ≤ v)
    (hu : -c ≤ u) (hv : v ≤ c) :
    v ^ k - u ^ k ≤ (k : ℝ) * c ^ (k - 1) * (v - u) := by
  have hfactor : v ^ k - u ^ k = (v - u) * ∑ j ∈ Finset.range k, v ^ j * u ^ (k - 1 - j) := by
    rw [mul_comm, geom_sum₂_mul v u k]
  rw [hfactor, mul_comm ((k : ℝ) * c ^ (k - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr huv)
  calc ∑ j ∈ Finset.range k, v ^ j * u ^ (k - 1 - j)
      ≤ ∑ j ∈ Finset.range k, |v ^ j * u ^ (k - 1 - j)| :=
        Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ ≤ ∑ _j ∈ Finset.range k, c ^ (k - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [abs_mul, abs_pow, abs_pow]
        have hv_abs : |v| ≤ c := abs_le.mpr ⟨hu.trans huv, hv⟩
        have hu_abs : |u| ≤ c := abs_le.mpr ⟨hu, huv.trans hv⟩
        have h1 : |v| ^ j ≤ c ^ j := pow_le_pow_left₀ (abs_nonneg _) hv_abs j
        have h2 : |u| ^ (k - 1 - j) ≤ c ^ (k - 1 - j) := pow_le_pow_left₀ (abs_nonneg _) hu_abs _
        calc |v| ^ j * |u| ^ (k - 1 - j)
            ≤ c ^ j * c ^ (k - 1 - j) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = c ^ (k - 1) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    _ = (k : ℝ) * c ^ (k - 1) := by simp [Finset.sum_const]

private lemma odd_pow_clamp_diff_ge {k : ℕ} (hk : Odd k) {c a b : ℝ} (hc : 0 ≤ c) (hba : b ≤ a) :
    (k : ℝ) * c ^ (k - 1) * ((a - b) - (max (-c) (min c a) - max (-c) (min c b))) ≤
      (a ^ k - b ^ k) - ((max (-c) (min c a)) ^ k - (max (-c) (min c b)) ^ k) := by
  let a' := max (-c) (min c a)
  let b' := max (-c) (min c b)
  change (k : ℝ) * c ^ (k - 1) * ((a - b) - (a' - b')) ≤ (a ^ k - b ^ k) - (a' ^ k - b' ^ k)
  by_cases ha_hi : c ≤ a
  · have ha' : a' = c := by dsimp [a']; rw [min_eq_left ha_hi, max_eq_right (by linarith)]
    have ha_ineq : (k : ℝ) * c ^ (k - 1) * (a - c) ≤ a ^ k - c ^ k :=
      odd_pow_sub_ge_outside hk hc ha_hi (Or.inl le_rfl)
    by_cases hb_lo : b ≤ -c
    · have hb' : b' = -c := by
        dsimp [b']; rw [min_eq_right (hb_lo.trans (by linarith)), max_eq_left hb_lo]
      have hb_ineq : (k : ℝ) * c ^ (k - 1) * (-c - b) ≤ (-c) ^ k - b ^ k :=
        odd_pow_sub_ge_outside hk hc hb_lo (Or.inr le_rfl)
      rw [ha', hb']
      have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (c - -c)) =
          (k : ℝ) * c ^ (k - 1) * (a - c) + (k : ℝ) * c ^ (k - 1) * (-c - b) := by ring
      linarith
    · push Not at hb_lo
      by_cases hb_hi : c ≤ b
      · have hb' : b' = c := by dsimp [b']; rw [min_eq_left hb_hi, max_eq_right (by linarith)]
        have hfull : (k : ℝ) * c ^ (k - 1) * (a - b) ≤ a ^ k - b ^ k :=
          odd_pow_sub_ge_outside hk hc hba (Or.inl hb_hi)
        rw [ha', hb']
        have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (c - c)) =
            (k : ℝ) * c ^ (k - 1) * (a - b) := by ring
        linarith
      · push Not at hb_hi
        have hb' : b' = b := by
          dsimp [b']; rw [min_eq_right hb_hi.le, max_eq_right hb_lo.le]
        rw [ha', hb']
        have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (c - b)) =
            (k : ℝ) * c ^ (k - 1) * (a - c) := by ring
        linarith
  · push Not at ha_hi
    have hb_le : b ≤ c := hba.trans ha_hi.le
    by_cases ha_lo : a ≤ -c
    · have ha' : a' = -c := by
        dsimp [a']; rw [min_eq_right (ha_lo.trans (by linarith)), max_eq_left ha_lo]
      have hb_lo : b ≤ -c := hba.trans ha_lo
      have hb' : b' = -c := by
        dsimp [b']; rw [min_eq_right (hb_lo.trans (by linarith)), max_eq_left hb_lo]
      have hfull : (k : ℝ) * c ^ (k - 1) * (a - b) ≤ a ^ k - b ^ k :=
        odd_pow_sub_ge_outside hk hc hba (Or.inr ha_lo)
      rw [ha', hb']
      have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (-c - -c)) =
          (k : ℝ) * c ^ (k - 1) * (a - b) := by ring
      linarith
    · push Not at ha_lo
      have ha' : a' = a := by dsimp [a']; rw [min_eq_right ha_hi.le, max_eq_right ha_lo.le]
      by_cases hb_lo : b ≤ -c
      · have hb' : b' = -c := by
          dsimp [b']; rw [min_eq_right (hb_lo.trans (by linarith)), max_eq_left hb_lo]
        have hb_ineq : (k : ℝ) * c ^ (k - 1) * (-c - b) ≤ (-c) ^ k - b ^ k :=
          odd_pow_sub_ge_outside hk hc hb_lo (Or.inr le_rfl)
        rw [ha', hb']
        have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (a - -c)) =
            (k : ℝ) * c ^ (k - 1) * (-c - b) := by ring
        linarith
      · push Not at hb_lo
        have hb' : b' = b := by dsimp [b']; rw [min_eq_right hb_le, max_eq_right hb_lo.le]
        rw [ha', hb']
        have hlin : (k : ℝ) * c ^ (k - 1) * ((a - b) - (a - b)) = 0 := by ring
        linarith

private lemma sum_interlaced_telescope (m : ℕ) (u v : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (v j.castSucc - u j.succ)) =
      (∑ i : Fin (m + 1), (v i - u i)) + u 0 - v (Fin.last m) := by
  simp_rw [Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := v), Fin.sum_univ_succ (f := u)]
  ring

private lemma odd_pow_sum_interlaced_ge {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (α β : Fin n → ℝ) (hba : ∀ i, β i ≤ α i)
    (hinter : ∀ j : ℕ, ∀ hj : j + 1 < n, α ⟨j + 1, hj⟩ ≤ β ⟨j, by omega⟩)
    (hsum : ∑ i : Fin n, (α i - β i) = 2 * (n : ℝ)) :
    2 * (n : ℝ) ^ k ≤ ∑ i : Fin n, (α i ^ k - β i ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let c : ℝ := ((m + 1 : ℕ) : ℝ)
  have hc : 0 ≤ c := by positivity
  let α' : Fin (m + 1) → ℝ := fun i ↦ max (-c) (min c (α i))
  let β' : Fin (m + 1) → ℝ := fun i ↦ max (-c) (min c (β i))
  have hinter' : ∀ j : Fin m, α' j.succ ≤ β' j.castSucc := fun j ↦
    max_le_max_left _ (min_le_min_left _ (hinter j.val (by omega)))
  have hbdd_α' : ∀ i, -c ≤ α' i ∧ α' i ≤ c := fun i ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hbdd_β' : ∀ i, -c ≤ β' i ∧ β' i ≤ c := fun i ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let gaps : ℝ := (c ^ k - α' 0 ^ k) +
    (∑ j : Fin m, (β' j.castSucc ^ k - α' j.succ ^ k)) +
    (β' (Fin.last m) ^ k - (-c) ^ k)
  let gap_len : ℝ := (c - α' 0) +
    (∑ j : Fin m, (β' j.castSucc - α' j.succ)) +
    (β' (Fin.last m) - (-c))
  have htele_pow : c ^ k - (-c) ^ k = (∑ i : Fin (m + 1), (α' i ^ k - β' i ^ k)) + gaps := by
    dsimp only [gaps]
    rw [sum_interlaced_telescope m (fun i ↦ α' i ^ k) (fun i ↦ β' i ^ k)]
    have hneg :
        ∑ i : Fin (m + 1), (β' i ^ k - α' i ^ k) = -∑ i : Fin (m + 1), (α' i ^ k - β' i ^ k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg]
    ring
  have htele_len : 2 * c = (∑ i : Fin (m + 1), (α' i - β' i)) + gap_len := by
    dsimp only [gap_len]
    rw [sum_interlaced_telescope m α' β']
    have hneg : ∑ i : Fin (m + 1), (β' i - α' i) = -∑ i : Fin (m + 1), (α' i - β' i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg]
    ring
  have hgap_bound : gaps ≤ (k : ℝ) * c ^ (k - 1) * gap_len := by
    have hg1 : c ^ k - α' 0 ^ k ≤ (k : ℝ) * c ^ (k - 1) * (c - α' 0) :=
      odd_pow_sub_le_inside hc (hbdd_α' _).2 (hbdd_α' _).1 le_rfl
    have hg2 : (∑ j : Fin m, (β' j.castSucc ^ k - α' j.succ ^ k)) ≤
        (k : ℝ) * c ^ (k - 1) * ∑ j : Fin m, (β' j.castSucc - α' j.succ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ odd_pow_sub_le_inside hc (hinter' j)
        (hbdd_α' _).1 (hbdd_β' _).2
    have hg3 : β' (Fin.last m) ^ k - (-c) ^ k ≤
        (k : ℝ) * c ^ (k - 1) * (β' (Fin.last m) - (-c)) :=
      odd_pow_sub_le_inside hc (hbdd_β' _).1 le_rfl (hbdd_β' _).2
    dsimp only [gaps, gap_len]
    linarith
  have houtside_bound : (k : ℝ) * c ^ (k - 1) * ((∑ i : Fin (m + 1), (α i - β i)) -
      (∑ i : Fin (m + 1), (α' i - β' i))) ≤
      (∑ i : Fin (m + 1), (α i ^ k - β i ^ k)) - (∑ i : Fin (m + 1), (α' i ^ k - β' i ^ k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ odd_pow_clamp_diff_ge hk hc (hba i)
  have h2ck : c ^ k - (-c) ^ k = 2 * c ^ k := by
    rw [hk.neg_pow]; ring
  rw [hsum] at houtside_bound
  dsimp only [c] at htele_pow htele_len hgap_bound h2ck
  have hlen_sub : 2 * ((m + 1 : ℕ) : ℝ) - ∑ i : Fin (m + 1), (α' i - β' i) = gap_len := by
    linarith
  rw [hlen_sub] at houtside_bound
  linarith

private lemma trace_odd_pow_add_compl_ge {n k : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    2 * (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k ≤
      (A ^ k).trace + ((Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - A) ^ k).trace := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ : J.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; rfl
  let M : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • A - J
  have hM : M.IsHermitian := (hA.smul (by simp : IsSelfAdjoint (2 : ℝ))).sub hJ
  have hMJ1 : (M + J).IsHermitian := hM.add hJ
  have hMJ2 : (M - J).IsHermitian := hM.sub hJ
  have h1 : M + J = (2 : ℝ) • A := by simp [M]
  have h2 : J - M = (2 : ℝ) • (J - A) := by
    ext i j; simp [M]; ring
  have hneg : J - M = -(M - J) := by abel
  have smul_pow_mat : ∀ (r : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (m : ℕ),
      (r • X) ^ m = r ^ m • X ^ m := by
    intro r X m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_succ X m,
        mul_comm (r ^ m) r, ← pow_succ' r m]
  have htr_eq : (2 : ℝ) ^ k * ((A ^ k).trace + ((J - A) ^ k).trace) =
      ((M + J) ^ k).trace - ((M - J) ^ k).trace := by
    have hp1 : ((2 : ℝ) • A) ^ k = (2 : ℝ) ^ k • A ^ k := smul_pow_mat 2 A k
    have hp2 : ((2 : ℝ) • (J - A)) ^ k = (2 : ℝ) ^ k • (J - A) ^ k := smul_pow_mat 2 (J - A) k
    have hp3 : (-(M - J)) ^ k = -((M - J) ^ k) := by
      rw [← neg_one_smul ℝ (M - J), smul_pow_mat, hk.neg_one_pow, neg_one_smul]
    rw [← h1] at hp1
    rw [← h2, hneg, hp3] at hp2
    have htr1 := congrArg Matrix.trace hp1
    have htr2 := congrArg Matrix.trace hp2
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_neg] at htr1 htr2
    linarith
  have hdiff : (M + J) - (M - J) = (2 : ℝ) • J := by
    ext i j; simp [M]; ring
  have hpsd : ((M + J) - (M - J)).PosSemidef := by
    rw [hdiff]
    refine Matrix.PosSemidef.smul ⟨hJ, fun x ↦ ?_⟩ (by norm_num)
    simp only [star_trivial, J, Matrix.of_apply, mul_one]
    have hsum_sq : (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * xj) = (x.sum fun _ xi ↦ xi) ^ 2 := by
      simp_rw [← Finsupp.mul_sum]
      rw [← Finsupp.sum_mul, sq]
    rw [hsum_sq]
    exact sq_nonneg _
  have hrank : ((M + J) - (M - J)).rank ≤ 1 := by
    rw [hdiff]
    refine (Matrix.rank_le_iff_exists_eq_mul ((2 : ℝ) • J) 1).mpr ?_
    refine ⟨Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 1), ?_⟩
    ext i j
    simp [Matrix.mul_apply, J]
  let N := Fintype.card (Fin n)
  have hN : 1 ≤ N := by simpa [N] using hn
  let α : Fin N → ℝ := hMJ1.eigenvalues₀
  let β : Fin N → ℝ := hMJ2.eigenvalues₀
  have hba : ∀ i, β i ≤ α i := fun i ↦ hMJ2.eigenvalues₀_le_of_posSemidef_sub hMJ1 hpsd i
  have hinter : ∀ j : ℕ, ∀ hj : j + 1 < N, α ⟨j + 1, hj⟩ ≤ β ⟨j, by omega⟩ := fun j hj ↦
    hMJ1.eigenvalues₀_le_of_rank_sub_le hMJ2 hrank (by simp)
  have heqCard : Fintype.card (Fin N) = Fintype.card (Fin n) := Fintype.card_fin N
  have hsum_eig : ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian),
      ∑ i : Fin N, hW.eigenvalues₀ i = W.trace := by
    intro W hW
    rw [hW.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq heqCard) _ _ fun i ↦ by
      rw [hW.eigenvalues_apply_equivOfCardEq]
  have hsum : ∑ i : Fin N, (α i - β i) = 2 * (N : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_eig _ hMJ1, hsum_eig _ hMJ2, ← Matrix.trace_sub, hdiff]
    simp [Matrix.trace, J, N]
    ring
  have hpow_sum_eq : ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian),
      (W ^ k).trace = ∑ i : Fin N, hW.eigenvalues₀ i ^ k := by
    intro W hW
    rw [hW.trace_pow_eq_sum_eigenvalues_pow k]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq heqCard) _ _ fun i ↦ by
      rw [hW.eigenvalues_apply_equivOfCardEq]).symm
  have hbound := odd_pow_sum_interlaced_ge hN hk α β hba hinter hsum
  rw [Finset.sum_sub_distrib, ← hpow_sum_eq (M + J) hMJ1, ← hpow_sum_eq (M - J) hMJ2,
    ← htr_eq] at hbound
  dsimp [N] at hbound
  rw [Fintype.card_fin] at hbound
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv := div_le_div_of_nonneg_right hbound h2pow.le
  rw [mul_div_cancel_left₀ _ h2pow.ne'] at hdiv
  calc 2 * (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k
      = (2 * (n : ℝ) ^ k) / (2 : ℝ) ^ k := by rw [one_div, inv_pow]; ring
    _ ≤ (A ^ k).trace + ((J - A) ^ k).trace := hdiv

/-- **Sidorenko's cycle commonality theorem**: every cycle graph `cycleGraph k` (`3 ≤ k`) is
common (`(cycleGraph k).IsCommon`). -/
theorem isCommon_cycleGraph {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).IsCommon := by
  classical
  refine (isCommon_tfae (cycleGraph k)).out 3 1 |>.mp ?_
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 : ℝ) ^ k / ε)
  refine ⟨max N₀ 1, fun n hn G ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hedge : ((cycleGraph k).edgeFinset.card : ℤ) = k := by
    rw [card_edgeFinset_cycleGraph hk]
  rw [hedge, homDensityFin_cycleGraph_eq_trace_div hk G,
    homDensityFin_cycleGraph_eq_trace_div hk Gᶜ]
  let A := G.adjMatrix ℝ
  let B := (Gᶜ).adjMatrix ℝ
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hJA : J - A = B + 1 := (adjMatrix_compl_add_one G).symm
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    simp [B, adjMatrix_apply]; split_ifs <;> norm_num
  have hB1 : ∀ i j, B i j ≤ 1 := fun i j ↦ by
    simp [B, adjMatrix_apply]; split_ifs <;> norm_num
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    simp [A, adjMatrix_apply]; split_ifs <;> norm_num
  have hA1 : ∀ i j, A i j ≤ 1 := fun i j ↦ by
    simp [A, adjMatrix_apply]; split_ifs <;> norm_num
  have hJA0 : ∀ i j, 0 ≤ (J - A) i j := fun i j ↦ by
    change 0 ≤ 1 - A i j
    linarith [hA1 i j]
  have hJA_herm : (J - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [J, A, adjMatrix_apply, adj_comm]
  have hmain_tr : 2 * (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k ≤ (A ^ k).trace + ((J - A) ^ k).trace := by
    rcases Nat.even_or_odd k with hev | hodd
    · have htr1 := trace_even_pow_ge_of_symm_nonneg hn1 hev G.isHermitian_adjMatrix_real hA0
      have htr2 := trace_even_pow_ge_of_symm_nonneg hn1 hev hJA_herm hJA0
      let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA0 i j
      have hSn : S ≤ (n : ℝ) ^ 2 := by
        calc S ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA1 i j
          _ = (n : ℝ) ^ 2 := by simp [sq]
      have hcomp : ∑ i : Fin n, ∑ j : Fin n, (J - A) i j = (n : ℝ) ^ 2 - S := by
        simp [S, J, Finset.sum_sub_distrib, sq]
      let p : ℝ := S / (n : ℝ) ^ 2
      have hp0 : 0 ≤ p := div_nonneg hS0 (by positivity)
      have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr hSn
      have hS_eq : S / (n : ℝ) = (n : ℝ) * p := by
        dsimp [p]; field_simp [hn_pos.ne']
      have hc_eq : ((n : ℝ) ^ 2 - S) / (n : ℝ) = (n : ℝ) * (1 - p) := by
        dsimp [p]; field_simp [hn_pos.ne']
      rw [hS_eq] at htr1
      rw [hcomp, hc_eq] at htr2
      have hconv := two_pow_one_sub_le_pow_add_one_sub_pow hp0 hp1 k
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv] at hconv
      have hcomb : (2 : ℝ) * (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k ≤
          ((n : ℝ) * p) ^ k + ((n : ℝ) * (1 - p)) ^ k := by
        rw [mul_pow, mul_pow, ← mul_add, one_div, inv_pow]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ k from by positivity]
      linarith
    · exact trace_odd_pow_add_compl_ge hn1 hodd A G.isHermitian_adjMatrix_real
  have hdiff_tr : ((J - A) ^ k).trace - (B ^ k).trace ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) := by
    rw [hJA]
    exact trace_add_one_pow_sub_trace_pow_le hn1 (by omega) hB0 hB1
  have hdiv_main : 2 * (1 / 2 : ℝ) ^ k ≤
      (A ^ k).trace / (n : ℝ) ^ k + ((J - A) ^ k).trace / (n : ℝ) ^ k := by
    rw [← add_div]
    exact (le_div_iff₀ hnk_pos).mpr hmain_tr
  have hdiv_err : ((J - A) ^ k).trace / (n : ℝ) ^ k - (B ^ k).trace / (n : ℝ) ^ k ≤
      (2 : ℝ) ^ k / (n : ℝ) := by
    rw [← sub_div]
    have hpowk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc (((J - A) ^ k).trace - (B ^ k).trace) / (n : ℝ) ^ k
        ≤ ((2 : ℝ) ^ k * (n : ℝ) ^ (k - 1)) / ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by
          rw [← hpowk]
          exact div_le_div_of_nonneg_right hdiff_tr hnk_pos.le
      _ = (2 : ℝ) ^ k / (n : ℝ) := by
          have hpn : (n : ℝ) ^ (k - 1) ≠ 0 := by positivity
          field_simp [hpn, hn_pos.ne']
  have heps_err : (2 : ℝ) ^ k / (n : ℝ) ≤ ε := by
    have hlt : (2 : ℝ) ^ k / ε < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN₀)
    have hmul : (2 : ℝ) ^ k < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have h2z : (2 : ℝ) ^ (1 - (k : ℤ)) = 2 * (1 / 2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  rw [h2z]
  linarith

end CycleCommon

end SimpleGraph

end
