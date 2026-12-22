module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Probability.Kernel.Randomization

/-!
# Four-Block Walsh Kernel and Jagger--Šťovíček--Thomason Spectral-Cycle Bounds

This module develops the `4 × 4` block-diagonal `±1` symmetric kernel
`DenseGraphLimits.fin4WalshKernel` on `(Fin 4, uniform)` (equal to `+1` on the diagonal and `-1`
off the diagonal) and its unit-interval pullback `DenseGraphLimits.quarterIntervalWalshKernel` via
the `4`-cell equipartition `TauCeti.unitInterval.cellFin 4`.

Using discrete Walsh--Hadamard expansion over `ZMod 2 × ZMod 2` and binary cycle/cut-space
duality (`SimpleGraph.cycleSpace`), we prove under standard Lean axioms the three bounds from
Lemma 10 of Jagger, Šťovíček, and Thomason (1996):

1. `t(K₄, K) = -1 / 2`.
2. `|t(F, K)| ≤ 1 / 2` for every nonempty finite simple graph `F ≠ ⊥`.
3. `|t(F, K)| ≤ 1 / 4` for every connected graph `F` on `3` or `4` vertices not isomorphic to
   `K₄`.

We also expose `DenseGraphLimits.unitIntervalPairCoding`, a measure-preserving map
`([0, 1], volume) → ([0, 1]^2, volume.prod volume)` constructed via
`TauCeti.Probability.unitIntervalCoding`, enabling tensor powers on `([0, 1], volume)`.

## Main declarations

- `DenseGraphLimits.unitIntervalPairCoding`,
  `DenseGraphLimits.measurePreserving_unitIntervalPairCoding`
- `DenseGraphLimits.fin4WalshKernel`, `DenseGraphLimits.fin4WalshKernel_apply`,
  `DenseGraphLimits.isRegularOf_fin4WalshKernel`
- `DenseGraphLimits.quarterIntervalWalshKernel`,
  `DenseGraphLimits.quarterIntervalWalshKernel_apply`,
  `DenseGraphLimits.abs_quarterIntervalWalshKernel_le_one`,
  `DenseGraphLimits.isRegularOf_quarterIntervalWalshKernel`
- `DenseGraphLimits.kernelHomDensity_top_fin_four_fin4WalshKernel`,
  `DenseGraphLimits.abs_kernelHomDensity_fin4WalshKernel_le_half`,
  `DenseGraphLimits.abs_kernelHomDensity_fin4WalshKernel_le_fourth`
- `DenseGraphLimits.kernelHomDensity_top_fin_four_quarterIntervalWalshKernel`,
  `DenseGraphLimits.abs_kernelHomDensity_quarterIntervalWalshKernel_le_half`,
  `DenseGraphLimits.abs_kernelHomDensity_quarterIntervalWalshKernel_le_fourth`

## References

* Natalie Behague, Natasha Morrison, Jonathan A. Noel, *Common pairs of graphs*,
  arXiv:2208.02045 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped unitInterval

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Measure-preserving coding of the unit square by the unit interval -/

/-- A measurable coding map `I → I × I` pushing `volume` forward to `volume.prod volume`. -/
def unitIntervalPairCoding : I → I × I :=
  TauCeti.Probability.unitIntervalCoding (I × I)
    ⟨(volume : Measure I).prod (volume : Measure I), inferInstance⟩

/-- `unitIntervalPairCoding` is measure preserving from `(I, volume)` to
`(I × I, volume.prod volume)`. -/
theorem measurePreserving_unitIntervalPairCoding :
    MeasurePreserving unitIntervalPairCoding volume ((volume : Measure I).prod volume) := by
  refine ⟨TauCeti.Probability.measurable_unitIntervalCoding _, ?_⟩
  exact TauCeti.Probability.map_volume_unitIntervalCoding
    ⟨(volume : Measure I).prod (volume : Measure I), inferInstance⟩

/-! ### 2. The 4-block Walsh kernel on Fin 4 and [0, 1] -/

private lemma fin4UniformMeasure_singleton (i : Fin 4) :
    (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4)) {i} = (1 / 4 : ENNReal) := by
  simp [uniformOn_univ]

private lemma fin4UniformMeasure_pi_singleton {V : Type*} [Fintype V] (x : V → Fin 4) :
    (Measure.pi fun _ : V ↦
      (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4))).real {x} =
        (1 / 4 : ℝ) ^ Fintype.card V := by
  rw [measureReal_def]
  have hs : ({x} : Set (V → Fin 4)) = Set.univ.pi fun v ↦ ({x v} : Set (Fin 4)) := by
    ext y; simp [funext_iff]
  rw [hs, Measure.pi_pi]
  simp_rw [fin4UniformMeasure_singleton, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.toReal_pow]
  norm_num

private def fin4WalshMatrix (i j : Fin 4) : ℝ :=
  if i = j then 1 else -1

private lemma fin4WalshMatrix_symm (i j : Fin 4) : fin4WalshMatrix i j = fin4WalshMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The `4 × 4` block-diagonal `±1` symmetric kernel on `(Fin 4, uniform)` equal to `+1` on the
diagonal and `-1` off the diagonal. -/
def fin4WalshKernel : SymmKernel (Fin 4) (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4)) :=
  SymmKernel.ofMatrix (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4))
    fin4WalshMatrix fin4WalshMatrix_symm

@[simp, grind =]
theorem fin4WalshKernel_apply (i j : Fin 4) :
    fin4WalshKernel i j = if i = j then (1 : ℝ) else -1 := by
  rw [fin4WalshKernel, SymmKernel.ofMatrix_apply, fin4WalshMatrix]

/-- `fin4WalshKernel` is `(-1 / 2)`-regular. -/
theorem isRegularOf_fin4WalshKernel : fin4WalshKernel.IsRegularOf (-1 / 2) := by
  rw [SymmKernel.isRegularOf_iff]
  refine ae_of_all _ fun i ↦ ?_
  rw [SymmKernel.degree_def, integral_fintype (fin4WalshKernel.integrable_slice i)]
  have hreal : ∀ j : Fin 4,
      (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4)).real {j} = 1 / 4 := fun j ↦ by
    rw [measureReal_def, fin4UniformMeasure_singleton]
    norm_num
  simp_rw [hreal, smul_eq_mul, Fin.sum_univ_four, fin4WalshKernel_apply]
  fin_cases i <;> norm_num

/-- The `4`-block Walsh symmetric kernel on `([0, 1], volume)` equal to `+1` when `x` and `y` lie
in the same quarter cell `cellFin 4` and `-1` otherwise. -/
def quarterIntervalWalshKernel : SymmKernel I (volume : Measure I) :=
  fin4WalshKernel.comap (TauCeti.unitInterval.cellFin 4) TauCeti.unitInterval.measurable_cellFin
    volume

@[simp, grind =]
theorem quarterIntervalWalshKernel_apply (x y : I) :
    quarterIntervalWalshKernel x y =
      if TauCeti.unitInterval.cellIdx 4 x = TauCeti.unitInterval.cellIdx 4 y then (1 : ℝ)
      else -1 := by
  rw [quarterIntervalWalshKernel, SymmKernel.comap_apply, fin4WalshKernel_apply]
  have hiff : TauCeti.unitInterval.cellFin 4 x = TauCeti.unitInterval.cellFin 4 y ↔
      TauCeti.unitInterval.cellIdx 4 x = TauCeti.unitInterval.cellIdx 4 y := by
    rw [Fin.ext_iff, TauCeti.unitInterval.coe_cellFin, TauCeti.unitInterval.coe_cellFin]
  simp only [hiff]

theorem abs_quarterIntervalWalshKernel_le_one (x y : I) :
    |quarterIntervalWalshKernel x y| ≤ 1 := by
  rw [quarterIntervalWalshKernel_apply]
  split_ifs <;> norm_num

/-- `quarterIntervalWalshKernel` is `(-1 / 2)`-regular. -/
theorem isRegularOf_quarterIntervalWalshKernel :
    quarterIntervalWalshKernel.IsRegularOf (-1 / 2) :=
  isRegularOf_fin4WalshKernel.comap (TauCeti.unitInterval.measurePreserving_cellFin (m := 4))

/-! ### 3. Walsh--Hadamard expansion and binary cycle-space duality -/

private def fin4ToPair : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (0, 1)
    | 3 => (1, 1)
  invFun
    | (0, 0) => 0
    | (1, 0) => 1
    | (0, 1) => 2
    | (1, 1) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private def dot2 (u v : ZMod 2 × ZMod 2) : ZMod 2 :=
  u.1 * v.1 + u.2 * v.2

private def signBit (t : ZMod 2) : ℝ :=
  if t = 0 then 1 else -1

private lemma signBit_zero : signBit 0 = 1 := rfl

private lemma zmodTwo_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmodTwo_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  have h : (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    revert a b; decide
  have hR := congrArg (Int.cast (R := ℝ)) h
  simpa only [signBit, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] using hR

private lemma prod_signBit {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, signBit (f i)) = signBit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [signBit_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, signBit_add]

private def walshWeight (ξ : ZMod 2 × ZMod 2) : ℝ :=
  if ξ = 0 then -1 else 1

private lemma fin4WalshMatrix_eq_walshSum (a b : Fin 4) :
    fin4WalshMatrix a b =
      (1 / 2 : ℝ) *
        ∑ ξ : ZMod 2 × ZMod 2, walshWeight ξ * signBit (dot2 ξ (fin4ToPair a + fin4ToPair b)) := by
  have hsum : ∀ p q : ZMod 2 × ZMod 2,
      (∑ ξ : ZMod 2 × ZMod 2, walshWeight ξ * signBit (dot2 ξ (p + q))) =
        if p = q then (2 : ℝ) else -2 := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    have hz : (∑ ξ : ZMod 2 × ZMod 2,
        (if ξ = 0 then (-1 : ℤ) else 1) *
          (if ξ.1 * (p1 + q1) + ξ.2 * (p2 + q2) = 0 then 1 else -1)) =
        if p1 = q1 ∧ p2 = q2 then 2 else -2 := by
      revert p1 p2 q1 q2; decide
    have hz' : (∑ ξ : ZMod 2 × ZMod 2, walshWeight ξ * signBit (dot2 ξ ((p1, p2) + (q1, q2)))) =
        if p1 = q1 ∧ p2 = q2 then (2 : ℝ) else -2 := by
      simp_rw [show ∀ ξ : ZMod 2 × ZMod 2,
          walshWeight ξ * signBit (dot2 ξ ((p1, p2) + (q1, q2))) =
            (((if ξ = 0 then (-1 : ℤ) else 1) *
              (if ξ.1 * (p1 + q1) + ξ.2 * (p2 + q2) = 0 then 1 else -1) : ℤ) : ℝ) from
        fun ξ ↦ by
          by_cases h1 : ξ = 0 <;> by_cases h2 : ξ.1 * (p1 + q1) + ξ.2 * (p2 + q2) = 0 <;>
            simp [walshWeight, signBit, dot2, h1, h2]]
      rw [← Int.cast_sum, hz]
      simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_neg]
    simpa only [Prod.ext_iff] using hz'
  rw [hsum, fin4WalshMatrix]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    norm_num
  · have hp : fin4ToPair a ≠ fin4ToPair b := fun h ↦ hab (fin4ToPair.injective h)
    simp only [hab, hp, ↓reduceIte]
    norm_num

private def edgePairSum {V : Type*} (x : V → Fin 4) : Sym2 V → ZMod 2 × ZMod 2 :=
  Sym2.lift ⟨fun u v ↦ fin4ToPair (x u) + fin4ToPair (x v), fun _ _ ↦ add_comm _ _⟩

private lemma edgeFactor_fin4WalshKernel_eq {V : Type*} (x : V → Fin 4) (e : Sym2 V) :
    fin4WalshKernel.edgeFactor x e =
      (1 / 2 : ℝ) * ∑ ξ : ZMod 2 × ZMod 2, walshWeight ξ * signBit (dot2 ξ (edgePairSum x e)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SymmKernel.edgeFactor_mk, fin4WalshKernel_apply]
    change fin4WalshMatrix (x u) (x v) = _
    rw [fin4WalshMatrix_eq_walshSum]
    rfl

private lemma sum_dot2_edgePairSum {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [Fintype F.edgeSet] (ξ : F.edgeFinset → ZMod 2 × ZMod 2)
    (x : V → Fin 4) :
    (∑ e : F.edgeFinset, dot2 (ξ e) (edgePairSum x e.val)) =
      ∑ v : V,
        dot2 (F.modTwoBoundary (fun e ↦ (ξ e).1) v, F.modTwoBoundary (fun e ↦ (ξ e).2) v)
          (fin4ToPair (x v)) := by
  have he_sum : ∀ e : F.edgeFinset,
      edgePairSum x e.val = ∑ v : V, if v ∈ e.val then fin4ToPair (x v) else 0 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := F.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      change fin4ToPair (x a) + fin4ToPair (x b) =
        ∑ v : V, if v ∈ s(a, b) then fin4ToPair (x v) else 0
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hfilt, Finset.sum_pair hab]
  have h1 : ∀ e : F.edgeFinset, dot2 (ξ e) (edgePairSum x e.val) =
      ∑ v : V, if v ∈ e.val then dot2 (ξ e) (fin4ToPair (x v)) else 0 := by
    intro e
    rw [he_sum e]
    simp only [dot2, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · ring
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [SimpleGraph.modTwoBoundary_apply, dot2, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · ring
  · simp

private lemma sum_signBit_dot2_fin4 (u : ZMod 2 × ZMod 2) :
    (∑ y : Fin 4, signBit (dot2 u (fin4ToPair y))) = if u = 0 then (4 : ℝ) else 0 := by
  rcases u with ⟨u1, u2⟩
  have h : (∑ y : Fin 4,
      (if dot2 (u1, u2) (fin4ToPair y) = 0 then (1 : ℤ) else -1)) =
      if (u1, u2) = 0 then 4 else 0 := by
    revert u1 u2; decide
  have hR := congrArg (Int.cast (R := ℝ)) h
  simpa only [signBit, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat, Int.cast_zero] using hR

private lemma walshWeight_eq_neg_signBit (a b : ZMod 2) :
    walshWeight (a, b) = -signBit (a + b + a * b) := by
  have h : (if (a, b) = 0 then (-1 : ℤ) else 1) = -(if a + b + a * b = 0 then 1 else -1) := by
    revert a b; decide
  have hR := congrArg (Int.cast (R := ℝ)) h
  simpa only [walshWeight, signBit, Int.cast_ite, Int.cast_one, Int.cast_neg] using hR

private lemma kernelHomDensity_fin4WalshKernel_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [instE : Fintype F.edgeSet] :
    kernelHomDensity F fin4WalshKernel =
      (-1 : ℝ) ^ F.edgeFinset.card * (1 / 2 : ℝ) ^ F.edgeFinset.card *
        ∑ ξ₁ : F.cycleSpace, ∑ ξ₂ : F.cycleSpace,
          signBit (∑ e : F.edgeFinset, (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e)) := by
  classical
  have hpi : ∀ x : V → Fin 4,
      (Measure.pi fun _ : V ↦
        (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4))).real {x} =
          (1 / 4 : ℝ) ^ Fintype.card V :=
    fun x ↦ fin4UniformMeasure_pi_singleton x
  rw [kernelHomDensity_def, integral_fintype (SymmKernel.integrable_prod_edgeFactor _ _)]
  have hfe : ∀ inst : Fintype F.edgeSet,
      @SimpleGraph.edgeFinset V F inst = @SimpleGraph.edgeFinset V F instE :=
    fun _ ↦ by ext e; simp
  simp_rw [hfe]
  simp_rw [hpi, smul_eq_mul, ← Finset.mul_sum]
  have hprod_x : ∀ x : V → Fin 4,
      (∏ e ∈ F.edgeFinset, fin4WalshKernel.edgeFactor x e) =
        (1 / 2 : ℝ) ^ F.edgeFinset.card *
          ∑ ξ : F.edgeFinset → ZMod 2 × ZMod 2,
            (∏ e : F.edgeFinset, walshWeight (ξ e)) *
              ∏ e : F.edgeFinset, signBit (dot2 (ξ e) (edgePairSum x e.val)) := by
    intro x
    rw [← Finset.prod_coe_sort F.edgeFinset]
    simp_rw [edgeFactor_fin4WalshKernel_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod_x, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ ξ : F.edgeFinset → ZMod 2 × ZMod 2,
      (∑ x : V → Fin 4,
        (∏ e : F.edgeFinset, walshWeight (ξ e)) *
          ∏ e : F.edgeFinset, signBit (dot2 (ξ e) (edgePairSum x e.val))) =
        (∏ e : F.edgeFinset, walshWeight (ξ e)) *
          if (fun e ↦ (ξ e).1) ∈ F.cycleSpace ∧ (fun e ↦ (ξ e).2) ∈ F.cycleSpace then
            (4 : ℝ) ^ Fintype.card V
          else 0 := by
    intro ξ
    rw [← Finset.mul_sum]
    congr 1
    have hprod_v : ∀ x : V → Fin 4,
        (∏ e : F.edgeFinset, signBit (dot2 (ξ e) (edgePairSum x e.val))) =
          ∏ v : V, signBit
            (dot2 (F.modTwoBoundary (fun e ↦ (ξ e).1) v, F.modTwoBoundary (fun e ↦ (ξ e).2) v)
              (fin4ToPair (x v))) := by
      intro x
      rw [prod_signBit, prod_signBit, sum_dot2_edgePairSum]
    simp_rw [hprod_v]
    rw [← Fintype.prod_sum (fun v y ↦
      signBit (dot2 (F.modTwoBoundary (fun e ↦ (ξ e).1) v,
        F.modTwoBoundary (fun e ↦ (ξ e).2) v) (fin4ToPair y)))]
    simp_rw [sum_signBit_dot2_fin4]
    by_cases hcyc : (fun e ↦ (ξ e).1) ∈ F.cycleSpace ∧ (fun e ↦ (ξ e).2) ∈ F.cycleSpace
    · simp only [hcyc, and_self, ↓reduceIte]
      have hb : ∀ v : V,
          (F.modTwoBoundary (fun e ↦ (ξ e).1) v, F.modTwoBoundary (fun e ↦ (ξ e).2) v) = 0 := by
        intro v
        ext
        · exact congrFun ((F.mem_cycleSpace_iff_modTwoBoundary _).mp hcyc.1) v
        · exact congrFun ((F.mem_cycleSpace_iff_modTwoBoundary _).mp hcyc.2) v
      have hzero : ∀ v : V,
          (if (F.modTwoBoundary (fun e ↦ (ξ e).1) v,
            F.modTwoBoundary (fun e ↦ (ξ e).2) v) = 0 then (4 : ℝ) else 0) = 4 :=
        fun v ↦ by simp only [hb v, ↓reduceIte]
      simp only [hzero, Finset.prod_const, Finset.card_univ]
    · simp only [hcyc, ↓reduceIte]
      have hne : ∃ v : V,
          (F.modTwoBoundary (fun e ↦ (ξ e).1) v, F.modTwoBoundary (fun e ↦ (ξ e).2) v) ≠ 0 := by
        by_contra! h0
        apply hcyc
        rw [F.mem_cycleSpace_iff_modTwoBoundary, F.mem_cycleSpace_iff_modTwoBoundary]
        exact ⟨funext fun v ↦ congrArg Prod.fst (h0 v), funext fun v ↦ congrArg Prod.snd (h0 v)⟩
      obtain ⟨v, hv⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, ↓reduceIte])
  simp_rw [hinner]
  let ePair : (F.edgeFinset → ZMod 2 × ZMod 2) ≃
      (F.edgeFinset → ZMod 2) × (F.edgeFinset → ZMod 2) :=
    { toFun := fun ξ ↦ (fun e ↦ (ξ e).1, fun e ↦ (ξ e).2)
      invFun := fun p e ↦ (p.1 e, p.2 e)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv ePair
      (fun ξ ↦ (∏ e : F.edgeFinset, walshWeight (ξ e)) *
        if (fun e ↦ (ξ e).1) ∈ F.cycleSpace ∧ (fun e ↦ (ξ e).2) ∈ F.cycleSpace then
          (4 : ℝ) ^ Fintype.card V
        else 0)
      (fun p ↦ (∏ e : F.edgeFinset, walshWeight (p.1 e, p.2 e)) *
        if p.1 ∈ F.cycleSpace ∧ p.2 ∈ F.cycleSpace then (4 : ℝ) ^ Fintype.card V else 0)
      fun _ ↦ rfl]
  rw [Fintype.sum_prod_type]
  have h4 : (1 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ Fintype.card V = 1 := by
    rw [← mul_pow]; norm_num
  have hsplit : ∀ ξ₁ ξ₂ : F.edgeFinset → ZMod 2,
      (∏ e : F.edgeFinset, walshWeight (ξ₁ e, ξ₂ e)) *
        (if ξ₁ ∈ F.cycleSpace ∧ ξ₂ ∈ F.cycleSpace then (4 : ℝ) ^ Fintype.card V else 0) =
        (4 : ℝ) ^ Fintype.card V *
          (if ξ₁ ∈ F.cycleSpace then
            if ξ₂ ∈ F.cycleSpace then ∏ e : F.edgeFinset, walshWeight (ξ₁ e, ξ₂ e) else 0
          else 0) := by
    intro ξ₁ ξ₂
    by_cases h1 : ξ₁ ∈ F.cycleSpace <;> by_cases h2 : ξ₂ ∈ F.cycleSpace <;> simp [h1, h2, mul_comm]
  simp_rw [hsplit, ← Finset.mul_sum]
  have h4mul : (1 / 4 : ℝ) ^ Fintype.card V * ((1 / 2 : ℝ) ^ F.edgeFinset.card *
      ((4 : ℝ) ^ Fintype.card V *
        ∑ ξ₁ : F.edgeFinset → ZMod 2,
          if ξ₁ ∈ F.cycleSpace then
            ∑ ξ₂ : F.edgeFinset → ZMod 2,
              if ξ₂ ∈ F.cycleSpace then ∏ e : F.edgeFinset, walshWeight (ξ₁ e, ξ₂ e) else 0
          else 0)) =
      (1 / 2 : ℝ) ^ F.edgeFinset.card *
        ∑ ξ₁ : F.edgeFinset → ZMod 2,
          if ξ₁ ∈ F.cycleSpace then
            ∑ ξ₂ : F.edgeFinset → ZMod 2,
              if ξ₂ ∈ F.cycleSpace then ∏ e : F.edgeFinset, walshWeight (ξ₁ e, ξ₂ e) else 0
          else 0 := by
    calc (1 / 4 : ℝ) ^ Fintype.card V * ((1 / 2 : ℝ) ^ F.edgeFinset.card *
          ((4 : ℝ) ^ Fintype.card V * _))
        = ((1 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ Fintype.card V) *
            ((1 / 2 : ℝ) ^ F.edgeFinset.card * _) := by ring
      _ = (1 / 2 : ℝ) ^ F.edgeFinset.card * _ := by rw [h4, one_mul]
  have hpull : ∀ (P : Prop) [Decidable P] (g : (F.edgeFinset → ZMod 2) → ℝ),
      (∑ ξ₂ : F.edgeFinset → ZMod 2, if P then g ξ₂ else 0) =
        if P then ∑ ξ₂ : F.edgeFinset → ZMod 2, g ξ₂ else 0 :=
    fun P _ g ↦ by split_ifs <;> simp
  simp_rw [hpull]
  rw [h4mul]
  have hsum_cyc : ∀ g : (F.edgeFinset → ZMod 2) → ℝ,
      (∑ ξ : F.edgeFinset → ZMod 2, if ξ ∈ F.cycleSpace then g ξ else 0) =
        ∑ ξ : F.cycleSpace, g ξ.val := by
    intro g
    rw [← Finset.sum_filter]
    let s : Finset (F.edgeFinset → ZMod 2) := Finset.univ.filter (· ∈ F.cycleSpace)
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp [s]) _ _ fun _ ↦ rfl
  simp_rw [hsum_cyc]
  have hprod_eq : ∀ ξ₁ ξ₂ : F.cycleSpace,
      (∏ e : F.edgeFinset, walshWeight (ξ₁.val e, ξ₂.val e)) =
        (-1 : ℝ) ^ F.edgeFinset.card *
          signBit (∑ e : F.edgeFinset, (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e)) := by
    intro ξ₁ ξ₂
    calc ∏ e : F.edgeFinset, walshWeight (ξ₁.val e, ξ₂.val e)
        = ∏ e : F.edgeFinset, (-signBit (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e)) := by
          refine Finset.prod_congr rfl fun e _ ↦ ?_
          rw [walshWeight_eq_neg_signBit]
          congr 2; ring
      _ = ∏ e : F.edgeFinset, (-1 : ℝ) * signBit (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e) := by
          refine Finset.prod_congr rfl fun e _ ↦ neg_eq_neg_one_mul _
      _ = (-1 : ℝ) ^ F.edgeFinset.card *
            signBit (∑ e : F.edgeFinset, (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            prod_signBit]
  simp_rw [hprod_eq, ← Finset.mul_sum]
  ring

private lemma signBit_add_one (t : ZMod 2) : signBit (t + 1) = -signBit t := by
  have h : (if t + 1 = 0 then (1 : ℤ) else -1) = -(if t = 0 then 1 else -1) := by
    revert t; decide
  have hR := congrArg (Int.cast (R := ℝ)) h
  simpa only [signBit, Int.cast_ite, Int.cast_one, Int.cast_neg] using hR

private lemma sum_signBit_linearMap {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    (φ : M →ₗ[ZMod 2] ZMod 2) [Decidable (φ = 0)] :
    (∑ x : M, signBit (φ x)) = if φ = 0 then (Fintype.card M : ℝ) else 0 := by
  by_cases hφ : φ = 0
  · subst hφ
    simp [signBit_zero]
  · simp only [hφ, ↓reduceIte]
    have hz : ∃ z : M, φ z = 1 := by
      by_contra! h0
      apply hφ
      ext z
      have hz0 := h0 z
      have htwo : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases htwo (φ z) with hzero | hone
      · exact hzero
      · exact absurd hone hz0
    obtain ⟨z, hz_eq⟩ := hz
    have hsum_neg : (∑ x : M, signBit (φ x)) = -∑ x : M, signBit (φ x) := by
      calc (∑ x : M, signBit (φ x))
          = ∑ x : M, signBit (φ (x + z)) :=
            (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : M, (-signBit (φ x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_add, hz_eq, signBit_add_one]
        _ = -∑ x : M, signBit (φ x) := Finset.sum_neg_distrib _
    linarith

private def dotDualEquiv (E : Type*) [Fintype E] [DecidableEq E] :
    (E → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (E → ZMod 2) where
  toFun g :=
    { toFun := fun f ↦ ∑ e : E, f e * g e
      map_add' := fun f₁ f₂ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  invFun φ e := φ (Pi.single e 1)
  map_add' g₁ g₂ := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c g := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  left_inv g := by
    funext e
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single e]
    · simp [Pi.single_eq_same]
    · intro e' _ he'; simp [Pi.single_eq_of_ne he']
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  right_inv φ := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hf : f = ∑ e : E, f e • Pi.single e (1 : ZMod 2) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 2 [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_eq_mul]

private def cycleOrthogonal {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] : Submodule (ZMod 2) (F.edgeFinset → ZMod 2) :=
  F.cycleSpace.dualAnnihilator.comap (dotDualEquiv F.edgeFinset).toLinearMap

private lemma mem_cycleOrthogonal_iff {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (g : F.edgeFinset → ZMod 2) :
    g ∈ cycleOrthogonal F ↔ ∀ f ∈ F.cycleSpace, (∑ e : F.edgeFinset, f e * g e) = 0 := by
  rw [cycleOrthogonal, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  exact ⟨fun h f hf ↦ h f hf, fun h f hf ↦ h f hf⟩

private lemma card_cycleSpace_mul_card_cycleOrthogonal {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] :
    Nat.card F.cycleSpace * Nat.card (cycleOrthogonal F) = 2 ^ F.edgeFinset.card := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Finite (Module.Dual (ZMod 2) (F.edgeFinset → ZMod 2)) :=
    Finite.of_equiv _ (dotDualEquiv F.edgeFinset).toEquiv
  let _ : Fintype F.cycleSpace.dualAnnihilator := Fintype.ofFinite _
  let _ : Fintype (cycleOrthogonal F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hfin := Subspace.finrank_add_finrank_dualAnnihilator_eq F.cycleSpace
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
  have heq : cycleOrthogonal F ≃ F.cycleSpace.dualAnnihilator :=
    { toFun := fun x ↦ ⟨dotDualEquiv F.edgeFinset x.val, x.property⟩
      invFun := fun φ ↦ ⟨(dotDualEquiv F.edgeFinset).symm φ.val, by
        rw [cycleOrthogonal, Submodule.mem_comap]
        simp⟩
      left_inv := fun x ↦ Subtype.ext ((dotDualEquiv F.edgeFinset).left_inv x.val)
      right_inv := fun φ ↦ Subtype.ext ((dotDualEquiv F.edgeFinset).right_inv φ.val) }
  have hc1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F.cycleSpace)
  have hc2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F.cycleSpace.dualAnnihilator)
  rw [ZMod.card 2] at hc1 hc2
  rw [Fintype.card_congr heq, hc1, hc2, ← pow_add, hfin]

private lemma abs_kernelHomDensity_fin4WalshKernel_le_inv_card {V : Type*} [Fintype V]
    [DecidableEq V] (F : SimpleGraph V) [Fintype F.edgeSet] (T : Finset (cycleOrthogonal F))
    (hT_ne : T.Nonempty)
    (hT_disj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a.val - b.val) ∉ F.cycleSpace) :
    |kernelHomDensity F fin4WalshKernel| ≤ 1 / (T.card : ℝ) := by
  classical
  rw [kernelHomDensity_fin4WalshKernel_eq F]
  let oneVec : F.edgeFinset → ZMod 2 := fun _ ↦ 1
  let L : F.cycleSpace → F.cycleSpace →ₗ[ZMod 2] ZMod 2 := fun ξ₁ ↦
    { toFun := fun ξ₂ ↦ ∑ e : F.edgeFinset, (1 + ξ₁.val e) * ξ₂.val e
      map_add' := fun a b ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hL_zero : ∀ ξ₁ : F.cycleSpace, L ξ₁ = 0 ↔ oneVec + ξ₁.val ∈ cycleOrthogonal F := by
    intro ξ₁
    rw [mem_cycleOrthogonal_iff]
    constructor
    · intro hL f hf
      have h0 := LinearMap.ext_iff.mp hL ⟨f, hf⟩
      simpa [L, oneVec, mul_comm] using h0
    · intro hmem
      ext ⟨f, hf⟩
      simpa [L, oneVec, mul_comm] using hmem f hf
  have hinner : ∀ ξ₁ : F.cycleSpace,
      (∑ ξ₂ : F.cycleSpace, signBit (∑ e : F.edgeFinset, (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e))) =
        if oneVec + ξ₁.val ∈ cycleOrthogonal F then
          (Fintype.card F.cycleSpace : ℝ) * signBit (∑ e : F.edgeFinset, ξ₁.val e)
        else 0 := by
    intro ξ₁
    have hsplit : ∀ ξ₂ : F.cycleSpace,
        signBit (∑ e : F.edgeFinset, (ξ₁.val e + (1 + ξ₁.val e) * ξ₂.val e)) =
          signBit (∑ e : F.edgeFinset, ξ₁.val e) * signBit (L ξ₁ ξ₂) := by
      intro ξ₂
      rw [Finset.sum_add_distrib, signBit_add]
      rfl
    simp_rw [hsplit, ← Finset.mul_sum, sum_signBit_linearMap, hL_zero]
    split_ifs <;> ring
  simp_rw [hinner]
  let S : Finset F.cycleSpace := Finset.univ.filter fun ξ₁ ↦ oneVec + ξ₁.val ∈ cycleOrthogonal F
  have hsum_eq :
      (∑ ξ₁ : F.cycleSpace,
        if oneVec + ξ₁.val ∈ cycleOrthogonal F then
          (Fintype.card F.cycleSpace : ℝ) * signBit (∑ e : F.edgeFinset, ξ₁.val e)
        else 0) =
        (Fintype.card F.cycleSpace : ℝ) * ∑ ξ₁ ∈ S, signBit (∑ e : F.edgeFinset, ξ₁.val e) := by
    rw [← Finset.sum_filter]
    simp_rw [← Finset.mul_sum]
    rfl
  rw [hsum_eq]
  have habs_val :
      |(-1 : ℝ) ^ F.edgeFinset.card * (1 / 2 : ℝ) ^ F.edgeFinset.card *
        ((Fintype.card F.cycleSpace : ℝ) *
          ∑ ξ₁ ∈ S, signBit (∑ e : F.edgeFinset, ξ₁.val e))| ≤
        (1 / 2 : ℝ) ^ F.edgeFinset.card * (Fintype.card F.cycleSpace : ℝ) * (S.card : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ ξ₁ ∈ S, signBit (∑ e : F.edgeFinset, ξ₁.val e)|
        ≤ ∑ ξ₁ ∈ S, |signBit (∑ e : F.edgeFinset, ξ₁.val e)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _ξ₁ ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
          dsimp only [signBit]
          split_ifs <;> norm_num
      _ = (S.card : ℝ) := by simp
  refine habs_val.trans ?_
  by_cases hS : S.Nonempty
  · obtain ⟨ξ₀, hξ₀⟩ := hS
    have hξ₀_mem : oneVec + ξ₀.val ∈ cycleOrthogonal F := (Finset.mem_filter.mp hξ₀).2
    let _ : Fintype ↥(F.cycleSpace ⊓ cycleOrthogonal F) := Fintype.ofFinite _
    let _ : Fintype (cycleOrthogonal F) := Fintype.ofFinite _
    have hS_le : S.card ≤ Fintype.card ↥(F.cycleSpace ⊓ cycleOrthogonal F) := by
      let f : S → ↥(F.cycleSpace ⊓ cycleOrthogonal F) := fun ξ ↦
        ⟨ξ.val.val - ξ₀.val, Submodule.mem_inf.mpr
          ⟨F.cycleSpace.sub_mem ξ.val.property ξ₀.property, by
            have hsub : ξ.val.val - ξ₀.val = (oneVec + ξ.val.val) - (oneVec + ξ₀.val) := by abel
            rw [hsub]
            exact (cycleOrthogonal F).sub_mem (Finset.mem_filter.mp ξ.property).2 hξ₀_mem⟩⟩
      have hinj : Function.Injective f := by
        intro a b hab
        have hval : a.val.val - ξ₀.val = b.val.val - ξ₀.val := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext (sub_left_inj.mp hval))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
    have hprod_le : Fintype.card ↥(F.cycleSpace ⊓ cycleOrthogonal F) * T.card ≤
        Fintype.card (cycleOrthogonal F) := by
      let g : ↥(F.cycleSpace ⊓ cycleOrthogonal F) × T → cycleOrthogonal F := fun p ↦
        ⟨p.1.val + p.2.val.val, (cycleOrthogonal F).add_mem
            (Submodule.mem_inf.mp p.1.property).2 p.2.val.property⟩
      have hinj : Function.Injective g := by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h
        have hval : x₁.val + t₁.val.val = x₂.val + t₂.val.val := congrArg Subtype.val h
        have hdiff : t₁.val.val - t₂.val.val = x₂.val - x₁.val := eq_sub_of_add_eq (by
          calc (t₁.val.val - t₂.val.val) + x₁.val = (x₁.val + t₁.val.val) - t₂.val.val := by abel
            _ = (x₂.val + t₂.val.val) - t₂.val.val := by rw [hval]
            _ = x₂.val := add_sub_cancel_right _ _)
        have ht_eq : t₁ = t₂ := by
          by_contra hne
          have hnot := hT_disj t₁.val t₁.property t₂.val t₂.property (fun h' ↦ hne (Subtype.ext h'))
          rw [hdiff] at hnot
          exact hnot (F.cycleSpace.sub_mem
            (Submodule.mem_inf.mp x₂.property).1 (Submodule.mem_inf.mp x₁.property).1)
        subst ht_eq
        have hx_eq : x₁ = x₂ := Subtype.ext (add_right_cancel hval)
        exact Prod.ext hx_eq rfl
      have hcard := Fintype.card_le_of_injective g hinj
      simpa only [Fintype.card_prod, Fintype.card_coe] using hcard
    have hmul_le : Fintype.card F.cycleSpace * S.card * T.card ≤ 2 ^ F.edgeFinset.card := by
      calc Fintype.card F.cycleSpace * S.card * T.card
          ≤ Fintype.card F.cycleSpace *
              (Fintype.card ↥(F.cycleSpace ⊓ cycleOrthogonal F) * T.card) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS_le)
        _ ≤ Fintype.card F.cycleSpace * Fintype.card (cycleOrthogonal F) :=
            Nat.mul_le_mul_left _ hprod_le
        _ = 2 ^ F.edgeFinset.card := by
            rw [← Nat.card_eq_fintype_card (α := F.cycleSpace),
              ← Nat.card_eq_fintype_card (α := cycleOrthogonal F)]
            exact card_cycleSpace_mul_card_cycleOrthogonal F
    have hmul_real : (Fintype.card F.cycleSpace : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (2 : ℝ) ^ F.edgeFinset.card := by
      exact_mod_cast hmul_le
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_ne.card_pos
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ F.edgeFinset.card := by positivity
    refine (le_div_iff₀ hT_pos).mpr ?_
    calc (1 / 2 : ℝ) ^ F.edgeFinset.card * (Fintype.card F.cycleSpace : ℝ) * (S.card : ℝ) *
          (T.card : ℝ)
        = ((Fintype.card F.cycleSpace : ℝ) * (S.card : ℝ) * (T.card : ℝ)) /
            (2 : ℝ) ^ F.edgeFinset.card := by
          rw [one_div, inv_pow]; ring
      _ ≤ (2 : ℝ) ^ F.edgeFinset.card / (2 : ℝ) ^ F.edgeFinset.card :=
          div_le_div_of_nonneg_right hmul_real h2_pos.le
      _ = 1 := div_self h2_pos.ne'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

private def vertexCut {V : Type*} [DecidableEq V] (F : SimpleGraph V) [Fintype F.edgeSet]
    (u : V) : F.edgeFinset → ZMod 2 :=
  fun e ↦ if u ∈ e.val then 1 else 0

private lemma vertexCut_mem_cycleOrthogonal {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] (u : V) :
    vertexCut F u ∈ cycleOrthogonal F := by
  rw [mem_cycleOrthogonal_iff]
  intro f hf
  have hbound := congrFun ((F.mem_cycleSpace_iff_modTwoBoundary f).mp hf) u
  rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply] at hbound
  rw [← hbound]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [vertexCut]
  split_ifs <;> simp

private lemma modTwoBoundary_vertexCut_of_adj {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] {u v : V} (huv : F.Adj u v) :
    F.modTwoBoundary (vertexCut F u) v = 1 := by
  rw [SimpleGraph.modTwoBoundary_apply]
  let e₀ : F.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
  rw [Finset.sum_eq_single e₀]
  · simp [e₀, vertexCut]
  · intro e _ he
    have hnot : ¬ (v ∈ e.val ∧ u ∈ e.val) := by
      rintro ⟨hv, hu⟩
      apply he
      rcases e with ⟨e1, _⟩
      induction e1 using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv.ne
        · exact Subtype.ext rfl
        · exact Subtype.ext Sym2.eq_swap
        · exact absurd rfl huv.ne
    by_cases hv : v ∈ e.val
    · have hu : u ∉ e.val := fun hu ↦ hnot ⟨hv, hu⟩
      simp [hv, vertexCut, hu]
    · simp [hv]
  · intro hnot; exact absurd (Finset.mem_univ e₀) hnot

private lemma vertexCut_notMem_cycleSpace_of_adj {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] {u v : V} (huv : F.Adj u v) :
    vertexCut F u ∉ F.cycleSpace := by
  intro hmem
  have h0 := congrFun ((F.mem_cycleSpace_iff_modTwoBoundary _).mp hmem) v
  rw [modTwoBoundary_vertexCut_of_adj F huv, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma vertexCut_add_notMem_cycleSpace {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] {u v w : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (hnadj : ¬ F.Adj v u) (hadj : F.Adj v w) :
    vertexCut F u + vertexCut F w ∉ F.cycleSpace := by
  intro hmem
  have h0 := congrFun ((F.mem_cycleSpace_iff_modTwoBoundary _).mp hmem) v
  rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply] at h0
  let e₀ : F.edgeFinset := ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  have huw : u ≠ w := fun h ↦ hnadj (h ▸ hadj)
  have hsum :
      (∑ e : F.edgeFinset, if v ∈ e.val then (vertexCut F u + vertexCut F w) e else 0) = 1 := by
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, vertexCut, hvu.symm, huw, hvw.symm]
    · intro e _ he
      by_cases hv : v ∈ e.val
      · have he1 : e.val ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp e.property
        rcases e with ⟨e1, _⟩
        induction e1 using Sym2.ind with
        | _ x y =>
          have hxy : F.Adj x y := he1
          simp only [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · have hyw : y ≠ w := fun h ↦ he (Subtype.ext (congrArg (fun z ↦ s(v, z)) h))
            have hyu : y ≠ u := fun h ↦ hnadj (h ▸ hxy)
            simp [vertexCut, hvu.symm, hvw.symm, hyu.symm, hyw.symm]
          · have hxw : x ≠ w :=
              fun h ↦ he (Subtype.ext ((congrArg (fun z ↦ s(z, v)) h).trans Sym2.eq_swap))
            have hxu : x ≠ u := fun h ↦ hnadj (h ▸ hxy.symm)
            simp [vertexCut, hvu.symm, hvw.symm, hxu.symm, hxw.symm]
      · simp [hv]
    · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
  rw [hsum] at h0
  exact one_ne_zero h0

private lemma four_card_finset_of_cuts {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [Fintype F.edgeSet] {c₁ c₂ : cycleOrthogonal F}
    (hc₁ : c₁.val ∉ F.cycleSpace) (hc₂ : c₂.val ∉ F.cycleSpace)
    (hc₁₂ : c₁.val + c₂.val ∉ F.cycleSpace) :
    |kernelHomDensity F fin4WalshKernel| ≤ 1 / 4 := by
  classical
  have hdiff2 : ∀ x y : F.edgeFinset → ZMod 2, x - y = x + y := fun x y ↦ by
    ext e; exact CharTwo.sub_eq_add _ _
  have hzero : (0 : F.edgeFinset → ZMod 2) ∈ F.cycleSpace := F.cycleSpace.zero_mem
  have hc1_ne0 : c₁ ≠ 0 := fun h ↦ hc₁ (h ▸ hzero)
  have hc2_ne0 : c₂ ≠ 0 := fun h ↦ hc₂ (h ▸ hzero)
  have hc12_ne0 : c₁ + c₂ ≠ 0 := fun h ↦ hc₁₂ (by
    rw [show c₁.val + c₂.val = (c₁ + c₂).val from rfl, h]
    exact hzero)
  have hc1_ne2 : c₁ ≠ c₂ := fun h ↦ hc₁₂ (by
    have hz : c₁.val + c₂.val = 0 := by
      rw [h]
      ext e; exact CharTwo.add_self_eq_zero _
    rw [hz]; exact hzero)
  have hc1_ne12 : c₁ ≠ c₁ + c₂ := fun h ↦ hc₂ (by
    have hc20 : c₂ = 0 := by rw [← add_sub_cancel_left c₁ c₂, ← h, sub_self]
    rw [hc20]; exact hzero)
  have hc2_ne12 : c₂ ≠ c₁ + c₂ := fun h ↦ hc₁ (by
    have hc10 : c₁ = 0 := by rw [← add_sub_cancel_right c₁ c₂, ← h, sub_self]
    rw [hc10]; exact hzero)
  let T : Finset (cycleOrthogonal F) := {0, c₁, c₂, c₁ + c₂}
  have hcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hc2_ne12]
    · simp [hc1_ne2, hc1_ne12]
    · simp [hc1_ne0.symm, hc2_ne0.symm, hc12_ne0.symm]
  have hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a.val - b.val) ∉ F.cycleSpace := by
    intro a ha b hb hab
    rw [hdiff2]
    have hself : ∀ x : cycleOrthogonal F, x.val + x.val = 0 := fun x ↦ by
      ext e; exact CharTwo.add_self_eq_zero _
    have hcoe0 : (0 : cycleOrthogonal F).val = 0 := rfl
    have hcoe12 : (c₁ + c₂).val = c₁.val + c₂.val := rfl
    have hc1_c12 : c₁.val + (c₁.val + c₂.val) = c₂.val := by
      rw [← add_assoc, hself c₁, zero_add]
    have hc2_c12 : c₂.val + (c₁.val + c₂.val) = c₁.val := by
      rw [add_comm c₁.val c₂.val, ← add_assoc, hself c₂, zero_add]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha0 | ha1 | ha2 | ha3 <;> rcases hb with hb0 | hb1 | hb2 | hb3
    · exact absurd (ha0.trans hb0.symm) hab
    · rw [ha0, hb1, hcoe0, zero_add]; exact hc₁
    · rw [ha0, hb2, hcoe0, zero_add]; exact hc₂
    · rw [ha0, hb3, hcoe0, zero_add]; exact hc₁₂
    · rw [ha1, hb0, hcoe0, add_zero]; exact hc₁
    · exact absurd (ha1.trans hb1.symm) hab
    · rw [ha1, hb2]; exact hc₁₂
    · rw [ha1, hb3, hcoe12, hc1_c12]; exact hc₂
    · rw [ha2, hb0, hcoe0, add_zero]; exact hc₂
    · rw [ha2, hb1, add_comm]; exact hc₁₂
    · exact absurd (ha2.trans hb2.symm) hab
    · rw [ha2, hb3, hcoe12, hc2_c12]; exact hc₁
    · rw [ha3, hb0, hcoe0, add_zero]; exact hc₁₂
    · rw [ha3, hb1, hcoe12, add_comm (c₁.val + c₂.val), hc1_c12]; exact hc₂
    · rw [ha3, hb2, hcoe12, add_comm (c₁.val + c₂.val), hc2_c12]; exact hc₁
    · exact absurd (ha3.trans hb3.symm) hab
  have hle := abs_kernelHomDensity_fin4WalshKernel_le_inv_card F T ⟨0, by simp [T]⟩ hdisj
  rwa [hcard, show (4 : ℕ) = (4 : ℝ) from by norm_num] at hle

/-! ### 4. Jagger--Šťovíček--Thomason Lemma 10 bounds -/

private def k4WalshInt (a b c : Fin 4) : ℤ :=
  (if 0 = a then (1 : ℤ) else -1) * (if 0 = b then 1 else -1) * (if 0 = c then 1 else -1) *
    (if a = b then 1 else -1) * (if a = c then 1 else -1) * (if b = c then 1 else -1)

private lemma sum_k4WalshInt :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, k4WalshInt a b c) = -32 := by
  decide

/-- Jagger--Šťovíček--Thomason Lemma 10 (1): `t(K₄, fin4WalshKernel) = -1 / 2`. -/
theorem kernelHomDensity_top_fin_four_fin4WalshKernel :
    kernelHomDensity (⊤ : SimpleGraph (Fin 4)) fin4WalshKernel = -1 / 2 := by
  classical
  rw [kernelHomDensity_def, integral_fintype (SymmKernel.integrable_prod_edgeFactor _ _)]
  have hpi : ∀ x : Fin 4 → Fin 4,
      (Measure.pi fun _ : Fin 4 ↦
        (uniformOn (Set.univ : Set (Fin 4)) : Measure (Fin 4))).real {x} = (1 / 4 : ℝ) ^ 4 :=
    fun x ↦ by simpa [Fintype.card_fin] using fin4UniformMeasure_pi_singleton x
  simp_rw [hpi, smul_eq_mul, ← Finset.mul_sum]
  have hedge : (⊤ : SimpleGraph (Fin 4)).edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v => fin_cases u <;> fin_cases v <;> decide
  let eShift : (Fin 4 → Fin 4) ≃ Fin 4 × (Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun x ↦ (x 0, (x 1 - x 0, x 2 - x 0, x 3 - x 0))
      invFun := fun p ↦ ![p.1, p.1 + p.2.1, p.1 + p.2.2.1, p.1 + p.2.2.2]
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨c, a, b, d⟩ ↦ by
        simp }
  have hprod : ∀ p : Fin 4 × (Fin 4 × Fin 4 × Fin 4),
      (∏ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset,
        fin4WalshKernel.edgeFactor (eShift.symm p) e) =
        ((k4WalshInt p.2.1 p.2.2.1 p.2.2.2 : ℤ) : ℝ) := by
    rintro ⟨c, a, b, d⟩
    rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [SymmKernel.edgeFactor_mk, fin4WalshKernel_apply, eShift, Equiv.coe_fn_symm_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, k4WalshInt, Int.cast_mul, Int.cast_ite, Int.cast_one,
      Int.cast_neg]
    have h01 : (c = c + a) ↔ (0 = a) := by
      constructor
      · intro h; simpa using congrArg (fun z ↦ z - c) h
      · intro h; rw [← h, add_zero]
    have h02 : (c = c + b) ↔ (0 = b) := by
      constructor
      · intro h; simpa using congrArg (fun z ↦ z - c) h
      · intro h; rw [← h, add_zero]
    have h03 : (c = c + d) ↔ (0 = d) := by
      constructor
      · intro h; simpa using congrArg (fun z ↦ z - c) h
      · intro h; rw [← h, add_zero]
    have h12 : (c + a = c + b) ↔ (a = b) := add_left_cancel_iff
    have h13 : (c + a = c + d) ↔ (a = d) := add_left_cancel_iff
    have h23 : (c + b = c + d) ↔ (b = d) := add_left_cancel_iff
    simp only [h01, h02, h03, h12, h13, h23]
    ring
  rw [Fintype.sum_equiv eShift _ (fun p ↦ ∏ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset,
      fin4WalshKernel.edgeFactor (eShift.symm p) e) (fun x ↦ by simp)]
  simp_rw [hprod]
  simp_rw [Fintype.sum_prod_type]
  have hconst :
      (∑ _c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ((k4WalshInt a b d : ℤ) : ℝ)) =
        4 * ((∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, k4WalshInt a b d : ℤ) : ℝ) := by
    simp [Finset.sum_const, Int.cast_sum]
  rw [hconst, sum_k4WalshInt]
  norm_num

/-- Jagger--Šťovíček--Thomason Lemma 10 (2): `|t(F, fin4WalshKernel)| ≤ 1 / 2` for every nonempty
finite simple graph `F ≠ ⊥`. -/
theorem abs_kernelHomDensity_fin4WalshKernel_le_half {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : F ≠ ⊥) :
    |kernelHomDensity F fin4WalshKernel| ≤ 1 / 2 := by
  classical
  have hedge : ∃ u v : V, F.Adj u v := by
    by_contra! hno
    apply hF
    ext u v
    simp [hno u v]
  obtain ⟨u, v, huv⟩ := hedge
  let c : cycleOrthogonal F := ⟨vertexCut F u, vertexCut_mem_cycleOrthogonal F u⟩
  have hnc : c.val ∉ F.cycleSpace := vertexCut_notMem_cycleSpace_of_adj F huv
  have hcne : c ≠ 0 := fun h ↦ hnc (by simp [h, F.cycleSpace.zero_mem])
  let T : Finset (cycleOrthogonal F) := {0, c}
  have hcard : T.card = 2 := Finset.card_pair hcne.symm
  have hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a.val - b.val) ∉ F.cycleSpace := by
    intro a ha b hb hab
    have hdiff : a.val - b.val = a.val + b.val := by ext e; exact CharTwo.sub_eq_add _ _
    rw [hdiff]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simpa using hnc
    · simpa using hnc
    · exact absurd rfl hab
  have hle := abs_kernelHomDensity_fin4WalshKernel_le_inv_card F T ⟨0, by simp [T]⟩ hdisj
  rwa [hcard, show ((2 : ℕ) : ℝ) = 2 from by norm_num] at hle

/-- Jagger--Šťovíček--Thomason Lemma 10 (3): `|t(F, fin4WalshKernel)| ≤ 1 / 4` for every
connected finite simple graph `F` on `3` or `4` vertices not isomorphic to `K₄`. -/
theorem abs_kernelHomDensity_fin4WalshKernel_le_fourth {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hconn : F.Connected)
    (hcard : Fintype.card V = 3 ∨
      (Fintype.card V = 4 ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))))) :
    |kernelHomDensity F fin4WalshKernel| ≤ 1 / 4 := by
  classical
  have hdeg : ∀ x : V, ∃ y : V, F.Adj x y := fun x ↦ by
    have hlt : 1 < Fintype.card V := by
      rcases hcard with h3 | ⟨h4, _⟩ <;> omega
    obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card hlt x
    obtain ⟨w⟩ := hconn x y
    cases w with
    | nil => exact absurd rfl hyx
    | cons hadj _ => exact ⟨_, hadj⟩
  rcases hcard with h3 | ⟨h4, hnotk4⟩
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hne
    obtain ⟨v, huv⟩ := hdeg u
    have hsub : ¬ (Finset.univ : Finset V) ⊆ {u, v} := by
      intro hs
      have hcard_le := (Finset.card_le_card hs).trans (Finset.card_le_two)
      rw [Finset.card_univ, h3] at hcard_le
      omega
    obtain ⟨w, -, hwu_v⟩ := Finset.not_subset.mp hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwu_v
    obtain ⟨hwu, hwv⟩ := hwu_v
    obtain ⟨z, hwz⟩ := hdeg w
    have hsum : vertexCut F u + vertexCut F v = vertexCut F w := by
      ext ⟨e, he⟩
      have he_set : e ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := F.ne_of_adj he_set
        have hall : ∀ a : V, a = u ∨ a = v ∨ a = w := fun a ↦ by
          by_contra! ha
          have hs : ({a, u, v, w} : Finset V).card ≤ Fintype.card V :=
            Finset.card_le_univ _
          have h4 : ({a, u, v, w} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [ha.1, ha.2.1, ha.2.2]),
              Finset.card_insert_of_notMem (by simp [huv.ne, Ne.symm hwu]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hwv]),
              Finset.card_singleton]
          omega
        change (if u ∈ s(x, y) then (1 : ZMod 2) else 0) +
            (if v ∈ s(x, y) then 1 else 0) =
          if w ∈ s(x, y) then 1 else 0
        rcases hall x with hx | hx | hx <;> rcases hall y with hy | hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy]; simp [Sym2.mem_iff, hwu, hwv, zmodTwo_one_add_one]
        · rw [hx, hy]; simp [Sym2.mem_iff, huv.ne.symm, Ne.symm hwv]
        · rw [hx, hy]; simp [Sym2.mem_iff, hwu, hwv, zmodTwo_one_add_one]
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy]; simp [Sym2.mem_iff, huv.ne, Ne.symm hwu]
        · rw [hx, hy]; simp [Sym2.mem_iff, Ne.symm hwv, huv.ne.symm]
        · rw [hx, hy]; simp [Sym2.mem_iff, Ne.symm hwu, huv.ne]
        · exact absurd (hx.trans hy.symm) hxy
    let c₁ : cycleOrthogonal F := ⟨vertexCut F u, vertexCut_mem_cycleOrthogonal F u⟩
    let c₂ : cycleOrthogonal F := ⟨vertexCut F v, vertexCut_mem_cycleOrthogonal F v⟩
    have hc₁ : c₁.val ∉ F.cycleSpace := vertexCut_notMem_cycleSpace_of_adj F huv
    have hc₂ : c₂.val ∉ F.cycleSpace := vertexCut_notMem_cycleSpace_of_adj F huv.symm
    have hc₁₂ : c₁.val + c₂.val ∉ F.cycleSpace := by
      change vertexCut F u + vertexCut F v ∉ F.cycleSpace
      rw [hsum]
      exact vertexCut_notMem_cycleSpace_of_adj F hwz
    exact four_card_finset_of_cuts F hc₁ hc₂ hc₁₂
  · have hnot_top : ∃ a b : V, a ≠ b ∧ ¬ F.Adj a b := by
      by_contra! htop
      have hFeq : F = ⊤ := by
        ext x y
        constructor
        · intro hxy; exact hxy.ne
        · intro hne; exact htop x y hne
      let eV : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
      have hiso : F ≃g (⊤ : SimpleGraph (Fin 4)) :=
        ⟨eV, fun {x y} ↦ by
          rw [hFeq, top_adj, top_adj]
          exact eV.injective.ne_iff⟩
      exact hnotk4.false hiso
    obtain ⟨a, b, hab, hnab⟩ := hnot_top
    obtain ⟨c, hbc⟩ := hdeg b
    have hba : b ≠ a := hab.symm
    have hnba : ¬ F.Adj b a := fun h ↦ hnab h.symm
    let c₁ : cycleOrthogonal F := ⟨vertexCut F a, vertexCut_mem_cycleOrthogonal F a⟩
    let c₂ : cycleOrthogonal F := ⟨vertexCut F c, vertexCut_mem_cycleOrthogonal F c⟩
    obtain ⟨d, had⟩ := hdeg a
    have hc₁ : c₁.val ∉ F.cycleSpace := vertexCut_notMem_cycleSpace_of_adj F had
    have hc₂ : c₂.val ∉ F.cycleSpace := vertexCut_notMem_cycleSpace_of_adj F hbc.symm
    have hc₁₂ : c₁.val + c₂.val ∉ F.cycleSpace :=
      vertexCut_add_notMem_cycleSpace F hba hbc.ne hnba hbc
    exact four_card_finset_of_cuts F hc₁ hc₂ hc₁₂

/-- Jagger--Šťovíček--Thomason Lemma 10 (1) on `([0, 1], volume)`:
`t(K₄, quarterIntervalWalshKernel) = -1 / 2`. -/
theorem kernelHomDensity_top_fin_four_quarterIntervalWalshKernel :
    kernelHomDensity (⊤ : SimpleGraph (Fin 4)) quarterIntervalWalshKernel = -1 / 2 := by
  rw [quarterIntervalWalshKernel,
    kernelHomDensity_comap _ fin4WalshKernel
      (TauCeti.unitInterval.measurePreserving_cellFin (m := 4))]
  exact kernelHomDensity_top_fin_four_fin4WalshKernel

/-- Jagger--Šťovíček--Thomason Lemma 10 (2) on `([0, 1], volume)`:
`|t(F, quarterIntervalWalshKernel)| ≤ 1 / 2` for every nonempty finite simple graph `F ≠ ⊥`. -/
theorem abs_kernelHomDensity_quarterIntervalWalshKernel_le_half {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : F ≠ ⊥) :
    |kernelHomDensity F quarterIntervalWalshKernel| ≤ 1 / 2 := by
  rw [quarterIntervalWalshKernel,
    kernelHomDensity_comap F fin4WalshKernel
      (TauCeti.unitInterval.measurePreserving_cellFin (m := 4))]
  exact abs_kernelHomDensity_fin4WalshKernel_le_half hF

/-- Jagger--Šťovíček--Thomason Lemma 10 (3) on `([0, 1], volume)`:
`|t(F, quarterIntervalWalshKernel)| ≤ 1 / 4` for every connected finite simple graph `F` on `3`
or `4` vertices not isomorphic to `K₄`. -/
theorem abs_kernelHomDensity_quarterIntervalWalshKernel_le_fourth {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hconn : F.Connected)
    (hcard : Fintype.card V = 3 ∨
      (Fintype.card V = 4 ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))))) :
    |kernelHomDensity F quarterIntervalWalshKernel| ≤ 1 / 4 := by
  rw [quarterIntervalWalshKernel,
    kernelHomDensity_comap F fin4WalshKernel
      (TauCeti.unitInterval.measurePreserving_cellFin (m := 4))]
  exact abs_kernelHomDensity_fin4WalshKernel_le_fourth hconn hcard

end DenseGraphLimits

end
