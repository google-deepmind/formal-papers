module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Scalar and Signed-Generator Integer Partitions

The scalar partition counting function `PaperLib.Combinatorics.scalarPartitionCount d s` gives the
number of nonnegative integer solutions `x : ι →₀ ℕ` to the linear Diophantine equation
$\sum_i d_i x_i = s$ for positive integer generators $d_i > 0$ (returning `0` when $s < 0$ or any
$d_i = 0$), together with its ordinary generating series identity in `PowerSeries R` and its
signed-generator extension `PaperLib.Combinatorics.signedScalarPartitionCount d s` for nonzero
integer generators $d_i \in \mathbb{Z} \setminus \{0\}$ via `PaperLib.PowerSeries.signedGeomSeries`
in Laurent series `HahnSeries ℤ R`.

## Main declarations

- `PaperLib.Combinatorics.scalarPartitionCount`: scalar partition count $W(s, \mathbf{d})$ for
  $s \in \mathbb{Z}$ and weights $d : \iota \to \mathbb{N}$ (guarded by `0 ≤ s ∧ ∀ i, 0 < d i`).
- `PaperLib.Combinatorics.scalarPartitionCount_eq_card_weightedFinsuppAntidiag`: bijection with
  `Finset.weightedFinsuppAntidiag`.
- `PaperLib.Combinatorics.scalarPartitionCount_sub_add`: single-generator deletion recurrence for
  positive weights.
- `PaperLib.PowerSeries.mk_scalarPartitionCount_mul_prod_one_sub_X_pow`: generating series identity
  $(\sum_{s \ge 0} W(s, \mathbf{d})\, t^s)\prod_i (1 - t^{d_i}) = 1$ in `PowerSeries R`.
- `PaperLib.PowerSeries.signedGeomSeries`,
  `PaperLib.HahnSeries.one_sub_single_mul_ofPowerSeries_signedGeomSeries`: power series
  representative of $(1 - t^a)^{-1}$ for $a \in \mathbb{Z} \setminus \{0\}$ and its inversion
  identity in `HahnSeries ℤ R`.
- `PaperLib.Combinatorics.signedScalarPartitionCount`,
  `PaperLib.Combinatorics.signedScalarPartitionCount_eq_signed_shift`: signed-generator partition
  count $W(s, \mathbf{d})$ and its exact sign-and-shift evaluation formula via nonnegative
  generators.
- `PaperLib.HahnSeries.prod_ofPowerSeries_signedGeomSeries_coeff`: generating-series coefficient
  identity in `HahnSeries ℤ R` for arbitrary nonzero integer generators.

## References

* Boris Y. Rubinstein, *Unbounded knapsack problem and double partitions*, arXiv:2506.23499
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Combinatorics

section ScalarCount

/-- Finiteness of the solution set `{e : ι →₀ ℕ | Finsupp.weight d e = n}` when `ι` is finite
and every generator `d i` is positive. -/
theorem finite_weight_eq {ι : Type*} [Finite ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    {e : ι →₀ ℕ | Finsupp.weight d e = n}.Finite :=
  Finsupp.finite_of_nat_weight_eq d (fun i ↦ (hd i).ne') n

variable {ι : Type*} [Fintype ι]

/-- The scalar partition count $W(s, \mathbf{d})$: the number of nonnegative integer solutions
`x : ι →₀ ℕ` to $\sum_i d_i x_i = s$, guarded to `0` when $s < 0$ or any weight $d_i = 0$. -/
noncomputable def scalarPartitionCount (d : ι → ℕ) (s : ℤ) : ℕ := by
  classical
  exact if 0 ≤ s ∧ ∀ i, 0 < d i then
    Nat.card {e : ι →₀ ℕ // Finsupp.weight d e = s.toNat}
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.scalarPartitionCount`. -/
theorem scalarPartitionCount_def (d : ι → ℕ) (s : ℤ) :
    scalarPartitionCount d s = by
      classical
      exact if 0 ≤ s ∧ ∀ i, 0 < d i then
        Nat.card {e : ι →₀ ℕ // Finsupp.weight d e = s.toNat}
      else 0 := by rfl

/-- Negative targets admit no nonnegative scalar partitions. -/
@[simp, grind =] theorem scalarPartitionCount_of_neg (d : ι → ℕ) {s : ℤ} (hs : s < 0) :
    scalarPartitionCount d s = 0 := by
  classical
  rw [scalarPartitionCount_def, ite_eq_right (fun h ↦ (not_le_of_gt hs h.1).elim)]

/-- Scalar partition counts default to `0` if any generator weight fails to be positive. -/
theorem scalarPartitionCount_of_not_pos {d : ι → ℕ} (hd : ¬ ∀ i, 0 < d i) (s : ℤ) :
    scalarPartitionCount d s = 0 := by
  classical
  rw [scalarPartitionCount_def, ite_eq_right (fun h ↦ (hd h.2).elim)]

/-- Evaluation of `PaperLib.Combinatorics.scalarPartitionCount` for nonnegative integer targets and
strictly positive weights. -/
theorem scalarPartitionCount_of_nonneg {d : ι → ℕ} (hd : ∀ i, 0 < d i) {s : ℤ} (hs : 0 ≤ s) :
    scalarPartitionCount d s = Nat.card {e : ι →₀ ℕ // Finsupp.weight d e = s.toNat} := by
  classical
  rw [scalarPartitionCount_def, ite_eq_left ⟨hs, hd⟩]

/-- Evaluation of `PaperLib.Combinatorics.scalarPartitionCount` at a natural number target
`(n : ℤ)`. -/
theorem scalarPartitionCount_natCast {d : ι → ℕ} (hd : ∀ i, 0 < d i) (n : ℕ) :
    scalarPartitionCount d (n : ℤ) = Nat.card {e : ι →₀ ℕ // Finsupp.weight d e = n} := by
  simpa using scalarPartitionCount_of_nonneg hd (Int.natCast_nonneg n)

/-- Bridge between `PaperLib.Combinatorics.scalarPartitionCount` and
`Finset.weightedFinsuppAntidiag`. -/
theorem scalarPartitionCount_eq_card_weightedFinsuppAntidiag {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (n : ℕ) :
    scalarPartitionCount d (n : ℤ) =
      #(univ.weightedFinsuppAntidiag (fun i : ι ↦ (⟨d i, hd i⟩ : ℕ+)) n) := by
  rw [scalarPartitionCount_natCast hd n, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
  have hmem := Finset.mem_weightedFinsuppAntidiag (s := (univ : Finset ι))
    (m := fun i : ι ↦ (⟨d i, hd i⟩ : ℕ+)) (n := n) (l := e)
  rw [hmem]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]

/-- Zero is partitioned in a unique way (by the zero tuple) for any positive weight family. -/
@[simp, grind =] theorem scalarPartitionCount_zero {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    scalarPartitionCount d 0 = 1 := by
  rw [scalarPartitionCount_of_nonneg hd le_rfl, Int.toNat_zero]
  have hdnt : Finsupp.NonTorsionWeight ℕ d :=
    Finsupp.nonTorsionWeight_of ℕ d fun i ↦ (hd i).ne'
  have huniq : Unique {e : ι →₀ ℕ // Finsupp.weight d e = 0} :=
    { default := ⟨0, by simp⟩
      uniq := fun ⟨e, he⟩ ↦ Subtype.ext ((Finsupp.weight_eq_zero_iff_eq_zero d).mp he) }
  exact Nat.card_unique

/-- For an empty generator index type and nonnegative target `s`, the scalar partition count is `1`
at `s = 0` and `0` otherwise. -/
theorem scalarPartitionCount_empty [IsEmpty ι] (d : ι → ℕ) {s : ℤ} (hs : 0 ≤ s) :
    scalarPartitionCount d s = if s = 0 then 1 else 0 := by
  have hd : ∀ i, 0 < d i := IsEmpty.elim inferInstance
  split_ifs with hs0
  · subst hs0; exact scalarPartitionCount_zero hd
  · rw [scalarPartitionCount_of_nonneg hd hs]
    have hempty : IsEmpty {e : ι →₀ ℕ // Finsupp.weight d e = s.toNat} :=
      ⟨fun ⟨e, he⟩ ↦ by
        have he0 : e = 0 := Subsingleton.elim e 0
        rw [he0, map_zero] at he
        exact hs0 (by omega)⟩
    exact Nat.card_of_isEmpty

/-- Reindexing generators along an equivalence preserves
`PaperLib.Combinatorics.scalarPartitionCount`. -/
theorem scalarPartitionCount_congr_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) {d : ι → ℕ}
    {d' : κ → ℕ} (hd' : ∀ i, d' (e i) = d i) (s : ℤ) :
    scalarPartitionCount d s = scalarPartitionCount d' s := by
  classical
  by_cases hs : 0 ≤ s
  · by_cases hd : ∀ i, 0 < d i
    · have hd'pos : ∀ j, 0 < d' j := fun j ↦ by
        have h := hd' (e.symm j)
        rw [e.apply_symm_apply] at h
        rw [h]; exact hd (e.symm j)
      rw [scalarPartitionCount_of_nonneg hd hs, scalarPartitionCount_of_nonneg hd'pos hs]
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨Finsupp.equivMapDomain e x.val, by
            refine Eq.trans ?_ x.property
            rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
            simp only [smul_eq_mul, Finsupp.equivMapDomain_apply]
            exact (Fintype.sum_equiv e (fun i ↦ x.val i * d i)
              (fun j ↦ x.val (e.symm j) * d' j) fun i ↦ by simp [hd' i]).symm⟩
          invFun := fun y ↦ ⟨Finsupp.equivMapDomain e.symm y.val, by
            refine Eq.trans ?_ y.property
            rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
            simp only [smul_eq_mul, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
            exact Fintype.sum_equiv e (fun i ↦ y.val (e i) * d i) (fun j ↦ y.val j * d' j)
              fun i ↦ by simp [hd' i]⟩
          left_inv := fun x ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
          right_inv := fun y ↦ Subtype.ext <| Finsupp.ext fun j ↦ by simp }
    · have hd'neg : ¬ ∀ j, 0 < d' j := fun h ↦ hd fun i ↦ by
        rw [← hd' i]; exact h (e i)
      rw [scalarPartitionCount_of_not_pos hd, scalarPartitionCount_of_not_pos hd'neg]
  · rw [not_le] at hs
    simp [hs]

/-- Deleting-or-using recurrence for `PaperLib.Combinatorics.scalarPartitionCount` at generator `j`:
solutions either satisfy `x j = 0` or `x j ≥ 1`. -/
theorem scalarPartitionCount_sub_add [DecidableEq ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (j : ι) {s : ℤ} (hs : 0 ≤ s) :
    scalarPartitionCount d s =
      scalarPartitionCount (fun i : {i : ι // i ≠ j} ↦ d i.val) s +
        scalarPartitionCount d (s - d j) := by
  classical
  have hd' : ∀ i : {i : ι // i ≠ j}, 0 < d i.val := fun i ↦ hd i.val
  rw [scalarPartitionCount_of_nonneg hd hs, scalarPartitionCount_of_nonneg hd' hs]
  let S0 : Set (ι →₀ ℕ) := {e : ι →₀ ℕ | Finsupp.weight d e = s.toNat ∧ e j = 0}
  let S1 : Set (ι →₀ ℕ) := {e : ι →₀ ℕ | Finsupp.weight d e = s.toNat ∧ e j ≠ 0}
  have hfin0 : Finite S0 :=
    ((finite_weight_eq d hd s.toNat).subset (by rintro _ ⟨h1, _⟩; exact h1)).to_subtype
  have hfin1 : Finite S1 :=
    ((finite_weight_eq d hd s.toNat).subset (by rintro _ ⟨h1, _⟩; exact h1)).to_subtype
  have hsplit : {e : ι →₀ ℕ // Finsupp.weight d e = s.toNat} ≃ S0 ⊕ S1 :=
    { toFun := fun ⟨e, he⟩ ↦ if hj : e j = 0 then .inl ⟨e, he, hj⟩ else .inr ⟨e, he, hj⟩
      invFun := Sum.elim (fun x ↦ ⟨x.val, x.property.1⟩) (fun x ↦ ⟨x.val, x.property.1⟩)
      left_inv := fun ⟨e, he⟩ ↦ by by_cases hj : e j = 0 <;> simp [hj]
      right_inv := fun x ↦ by
        rcases x with ⟨e, he, hj⟩ | ⟨e, he, hj⟩ <;> simp [hj] }
  rw [Nat.card_congr hsplit, Nat.card_sum]
  congr 1
  · refine Nat.card_congr
      { toFun := fun x ↦ ⟨Finsupp.comapDomain Subtype.val x.val Subtype.val_injective.injOn, by
          refine Eq.trans ?_ x.property.1
          rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
          simp only [smul_eq_mul]
          rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ i = j)]
          have h0 : ∑ i ∈ univ.filter (fun i ↦ i = j), x.val i * d i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rcases Finset.mem_filter.mp hi with ⟨_, rfl⟩
            simp [x.property.2]
          rw [h0, zero_add]
          refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, mem_univ _, rfl⟩) (fun i _ ↦ ?_)
          · simp [i.property]
          · simp [Finsupp.comapDomain_apply]⟩
        invFun := fun y ↦ ⟨Finsupp.mapDomain Subtype.val y.val, by
          refine Eq.trans ?_ y.property
          rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
          simp only [smul_eq_mul]
          rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ i = j)]
          have h0 : ∑ i ∈ univ.filter (fun i ↦ i = j),
              (Finsupp.mapDomain Subtype.val y.val) i * d i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rcases Finset.mem_filter.mp hi with ⟨_, rfl⟩
            rw [Finsupp.mapDomain_of_notMem_range]
            · simp
            · rintro ⟨z, hz⟩; exact z.property hz
          rw [h0, zero_add]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ by simp [i.property])
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, mem_univ _, rfl⟩) fun i _ ↦ by
              rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective], by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨z, hz⟩; exact z.property hz⟩
        left_inv := fun x ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          by_cases hi : i = j
          · subst hi
            rw [x.property.2, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨z, hz⟩
            exact z.property hz
          · have hsub : i = (⟨i, hi⟩ : {k : ι // k ≠ j}).val := rfl
            conv_lhs => rw [hsub]
            rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
              Finsupp.comapDomain_apply]
        right_inv := fun y ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          rw [Finsupp.comapDomain_apply,
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective] }
  · by_cases hdj : (d j : ℤ) ≤ s
    · have hsub_nonneg : 0 ≤ s - d j := sub_nonneg.mpr hdj
      have hdj_le : d j ≤ s.toNat := by omega
      have htoNat : (s - d j).toNat = s.toNat - d j := by omega
      rw [scalarPartitionCount_of_nonneg hd hsub_nonneg, htoNat]
      refine Nat.card_congr
        { toFun := fun ⟨e, he, hj⟩ ↦ ⟨e - Finsupp.single j 1, ?_⟩
          invFun := fun ⟨f, hf⟩ ↦ ⟨f + Finsupp.single j 1, ?_, ?_⟩
          left_inv := fun ⟨e, he, hj⟩ ↦ Subtype.ext (Finsupp.sub_add_single_one_cancel hj)
          right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (by
            ext i; by_cases hi : i = j <;> simp [hi]) }
      · have hwt := Finsupp.weight_sub_single_add (w := d) hj
        rw [he] at hwt; omega
      · rw [map_add, Finsupp.weight_single, smul_eq_mul, one_mul, hf]
        exact Nat.sub_add_cancel hdj_le
      · simp
    · rw [not_le] at hdj
      rw [scalarPartitionCount_of_neg d (sub_neg.mpr hdj)]
      have hempty : IsEmpty S1 := ⟨fun ⟨e, he, hj⟩ ↦ by
        have hle : d j ≤ Finsupp.weight d e :=
          Finsupp.le_weight_of_ne_zero (fun _ ↦ Nat.zero_le _) hj
        rw [he] at hle; omega⟩
      exact Nat.card_of_isEmpty

/-- Explicit count for positive weights `d = ![1, 2]` at `s = 4`: there are `3` scalar partitions
`4 = 4·1 + 0·2 = 2·1 + 1·2 = 0·1 + 2·2`. -/
theorem scalarPartitionCount_one_two_four :
    scalarPartitionCount (![1, 2] : Fin 2 → ℕ) 4 = 3 := by
  have hd : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> decide
  change scalarPartitionCount (![1, 2] : Fin 2 → ℕ) ((4 : ℕ) : ℤ) = 3
  rw [scalarPartitionCount_eq_card_weightedFinsuppAntidiag hd 4]
  have h1 : ∀ e : Fin 2 →₀ ℕ,
      e ∈ univ.weightedFinsuppAntidiag (fun i : Fin 2 ↦ (⟨![1, 2] i, hd i⟩ : ℕ+)) 4 ↔
        (e 0, e 1) ∈ ({(4, 0), (2, 1), (0, 2)} : Finset (ℕ × ℕ)) := by
    intro e
    have hmem := Finset.mem_weightedFinsuppAntidiag (s := (univ : Finset (Fin 2)))
      (m := fun i : Fin 2 ↦ (⟨![1, 2] i, hd i⟩ : ℕ+)) (n := 4) (l := e)
    rw [hmem]
    simp only [subset_univ, true_and, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, PNat.mk_coe, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; omega
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;> simp [h0, h1]
  have hinj : Function.Injective (fun e : Fin 2 →₀ ℕ ↦ (e 0, e 1)) := fun a b hab ↦ by
    ext i; fin_cases i
    · exact congrArg Prod.fst hab
    · exact congrArg Prod.snd hab
  have hcard : #(univ.weightedFinsuppAntidiag (fun i : Fin 2 ↦ (⟨![1, 2] i, hd i⟩ : ℕ+)) 4) =
      #({(4, 0), (2, 1), (0, 2)} : Finset (ℕ × ℕ)) := by
    refine Finset.card_bij (fun e _ ↦ (e 0, e 1)) (fun e he ↦ (h1 e).mp he)
      (fun a _ b _ hab ↦ hinj hab) ?_
    rintro ⟨a, b⟩ hab
    refine ⟨Finsupp.equivFunOnFinite.symm ![a, b], (h1 _).mpr ?_, ?_⟩
    · simpa using hab
    · simp
  rw [hcard]; decide

end ScalarCount

end PaperLib.Combinatorics

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section PositiveGeneratingSeries

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Product-of-expanded-geometric-series representation of the scalar partition generating series
$\sum_{s \ge 0} W(s, \mathbf{d})\, t^s = \prod_i (1 - t^{d_i})^{-1}$. -/
theorem mk_scalarPartitionCount_eq_prod_expand {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (mk fun n : ℕ ↦ (PaperLib.Combinatorics.scalarPartitionCount d n : R)) =
      ∏ i : ι, expand (d i) (hd i).ne' (mk 1 : _root_.PowerSeries R) := by
  ext n
  rw [coeff_mk,
    PaperLib.Combinatorics.scalarPartitionCount_eq_card_weightedFinsuppAntidiag hd n,
    ← coeff_prod_expand_mk_one (univ : Finset ι) (fun i ↦ (⟨d i, hd i⟩ : ℕ+)) n]
  rfl

/-- Generating series inversion identity for scalar partitions over any commutative ring `R`:
$(\sum_{s \ge 0} W(s, \mathbf{d})\, t^s) \prod_i (1 - t^{d_i}) = 1$. -/
theorem mk_scalarPartitionCount_mul_prod_one_sub_X_pow {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (mk fun n : ℕ ↦ (PaperLib.Combinatorics.scalarPartitionCount d n : R)) *
      ∏ i : ι, (1 - X ^ d i) = 1 := by
  have hcongr : (mk fun n : ℕ ↦ (PaperLib.Combinatorics.scalarPartitionCount d n : R)) =
      mk fun n : ℕ ↦ (Nat.card {e : ι →₀ ℕ // Finsupp.weight d e = n} : R) := by
    ext n; simp [PaperLib.Combinatorics.scalarPartitionCount_natCast hd n]
  rw [hcongr]
  exact mk_natCard_weight_mul_prod_one_sub_X_pow fun i ↦ (hd i).ne'

end PositiveGeneratingSeries

section SignedGeometricSeries

variable (R : Type*) [CommRing R]

/-- Formal power series in ascending nonnegative powers representing $(1 - t^a)^{-1}$ for
$a \in \mathbb{Z} \setminus \{0\}$: $(1 - t^a)^{-1}$ when $a > 0$, and $-t^{|a|}(1 - t^{|a|})^{-1}$
when $a < 0$. -/
noncomputable def signedGeomSeries (a : ℤ) (ha : a ≠ 0) : _root_.PowerSeries R :=
  if 0 < a then
    expand a.natAbs (Int.natAbs_ne_zero.mpr ha) (mk 1 : _root_.PowerSeries R)
  else
    -(X ^ a.natAbs * expand a.natAbs (Int.natAbs_ne_zero.mpr ha) (mk 1 : _root_.PowerSeries R))

/-- Explicit definition of `PaperLib.PowerSeries.signedGeomSeries`. -/
theorem signedGeomSeries_def (a : ℤ) (ha : a ≠ 0) :
    signedGeomSeries R a ha =
      if 0 < a then
        expand a.natAbs (Int.natAbs_ne_zero.mpr ha) (mk 1 : _root_.PowerSeries R)
      else
        -(X ^ a.natAbs *
          expand a.natAbs (Int.natAbs_ne_zero.mpr ha) (mk 1 : _root_.PowerSeries R)) := by rfl

/-- Evaluation of `PaperLib.PowerSeries.signedGeomSeries` for a positive exponent $a > 0$. -/
theorem signedGeomSeries_of_pos {a : ℤ} (ha : 0 < a) :
    signedGeomSeries R a ha.ne' =
      expand a.natAbs (Int.natAbs_ne_zero.mpr ha.ne') (mk 1 : _root_.PowerSeries R) := by
  rw [signedGeomSeries_def, ite_eq_left ha]

/-- Evaluation of `PaperLib.PowerSeries.signedGeomSeries` for a negative exponent $a < 0$. -/
theorem signedGeomSeries_of_neg {a : ℤ} (ha : a < 0) :
    signedGeomSeries R a ha.ne =
      -(X ^ a.natAbs *
        expand a.natAbs (Int.natAbs_ne_zero.mpr ha.ne) (mk 1 : _root_.PowerSeries R)) := by
  rw [signedGeomSeries_def, ite_eq_right (not_lt_of_gt ha)]

end SignedGeometricSeries

end PaperLib.PowerSeries

namespace PaperLib.HahnSeries

open _root_.HahnSeries

variable {R : Type*} [CommRing R]

private lemma single_neg_mul_single (m : ℕ) :
    (single (-(m : ℤ)) (1 : R) : R⟦ℤ⟧) * single (m : ℤ) (1 : R) = 1 := by
  rw [_root_.HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- In `HahnSeries ℤ R`, `PaperLib.PowerSeries.signedGeomSeries R a ha` is the two-sided inverse
of $1 - t^a$ for every nonzero integer exponent $a \neq 0$ (both $a > 0$ and $a < 0$). -/
theorem one_sub_single_mul_ofPowerSeries_signedGeomSeries (a : ℤ) (ha : a ≠ 0) :
    (1 - single a (1 : R) : R⟦ℤ⟧) *
      ofPowerSeries ℤ R (PaperLib.PowerSeries.signedGeomSeries R a ha) = 1 := by
  set m : ℕ := a.natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr ha
  set f : _root_.PowerSeries R :=
    _root_.PowerSeries.expand m hm (_root_.PowerSeries.mk 1 : _root_.PowerSeries R)
  have hmul : (1 - single (m : ℤ) (1 : R) : R⟦ℤ⟧) * ofPowerSeries ℤ R f = 1 := by
    have h1 := congrArg (ofPowerSeries ℤ R)
      (_root_.PowerSeries.expand_mk_one_mul_one_sub_X_pow (R := R) m hm)
    simp only [map_mul, map_sub, map_one, ofPowerSeries_X_pow] at h1
    rw [mul_comm] at h1
    simpa [f] using h1
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have ha_eq : a = -(m : ℤ) := by omega
    have hs_eq : (single a (1 : R) : R⟦ℤ⟧) = single (-(m : ℤ)) (1 : R) :=
      congrArg (fun k ↦ single k (1 : R)) ha_eq
    rw [PaperLib.PowerSeries.signedGeomSeries_of_neg R hneg, map_neg, map_mul, ofPowerSeries_X_pow]
    change (1 - single a (1 : R)) * -(single (m : ℤ) (1 : R) * ofPowerSeries ℤ R f) = 1
    calc (1 - single a (1 : R)) * -(single (m : ℤ) (1 : R) * ofPowerSeries ℤ R f)
        = (-(1 - single (-(m : ℤ)) (1 : R)) * single (m : ℤ) (1 : R)) *
            ofPowerSeries ℤ R f := by rw [hs_eq]; ring
      _ = (1 - single (m : ℤ) (1 : R)) * ofPowerSeries ℤ R f := by
          rw [neg_mul, sub_mul, one_mul, single_neg_mul_single, neg_sub]
      _ = 1 := hmul
  · exact absurd rfl ha
  · have ha_eq : a = (m : ℤ) := by omega
    have hs_eq : (single a (1 : R) : R⟦ℤ⟧) = single (m : ℤ) (1 : R) :=
      congrArg (fun k ↦ single k (1 : R)) ha_eq
    rw [PaperLib.PowerSeries.signedGeomSeries_of_pos R hpos, hs_eq]
    exact hmul

/-- Commuted inverse identity for `PaperLib.PowerSeries.signedGeomSeries` in `HahnSeries ℤ R`. -/
theorem ofPowerSeries_signedGeomSeries_mul_one_sub_single (a : ℤ) (ha : a ≠ 0) :
    ofPowerSeries ℤ R (PaperLib.PowerSeries.signedGeomSeries R a ha) *
      (1 - single a (1 : R) : R⟦ℤ⟧) = 1 := by
  rw [mul_comm, one_sub_single_mul_ofPowerSeries_signedGeomSeries]

end PaperLib.HahnSeries

namespace PaperLib.Combinatorics

section SignedScalarCount

variable {ι : Type*} [Fintype ι]

/-- Signed-generator scalar partition count $W(s, \mathbf{d}) \in \mathbb{Z}$ for nonzero integer
generators `d : ι → ℤ`, defined as the coefficient of $t^s$ in $\prod_i (1 - t^{d_i})^{-1}$ via
its sign-and-shift reduction to positive generators $|d_i|$ (defaulting to `0` if any $d_i = 0$). -/
noncomputable def signedScalarPartitionCount (d : ι → ℤ) (s : ℤ) : ℤ :=
  if ∀ i, d i ≠ 0 then
    let negs := univ.filter fun i : ι ↦ d i < 0
    (-1 : ℤ) ^ (#negs) *
      (scalarPartitionCount (fun i ↦ (d i).natAbs) (s + ∑ i ∈ negs, d i) : ℤ)
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.signedScalarPartitionCount`. -/
theorem signedScalarPartitionCount_def (d : ι → ℤ) (s : ℤ) :
    signedScalarPartitionCount d s =
      if ∀ i, d i ≠ 0 then
        let negs := univ.filter fun i : ι ↦ d i < 0
        (-1 : ℤ) ^ (#negs) *
          (scalarPartitionCount (fun i ↦ (d i).natAbs) (s + ∑ i ∈ negs, d i) : ℤ)
      else 0 := by rfl

/-- Exact sign-and-shift evaluation formula for
`PaperLib.Combinatorics.signedScalarPartitionCount` when every generator $d_i \neq 0$:
$$W(s, \mathbf{d}) = (-1)^k\, W\!\left(s + \sum_{d_i < 0} d_i,\; |\mathbf{d}|\right),$$
where $k$ is the number of indices $i$ with $d_i < 0$. -/
theorem signedScalarPartitionCount_eq_signed_shift {d : ι → ℤ} (hd : ∀ i, d i ≠ 0) (s : ℤ) :
    signedScalarPartitionCount d s =
      (-1 : ℤ) ^ (#(univ.filter fun i : ι ↦ d i < 0)) *
        (scalarPartitionCount (fun i ↦ (d i).natAbs)
          (s + ∑ i ∈ univ.filter fun i : ι ↦ d i < 0, d i) : ℤ) := by
  rw [signedScalarPartitionCount_def, ite_eq_left hd]

/-- When all generators are strictly positive, `PaperLib.Combinatorics.signedScalarPartitionCount`
reduces directly to `PaperLib.Combinatorics.scalarPartitionCount`. -/
@[simp, grind =] theorem signedScalarPartitionCount_of_pos {d : ι → ℤ} (hd : ∀ i, 0 < d i)
    (s : ℤ) :
    signedScalarPartitionCount d s = (scalarPartitionCount (fun i ↦ (d i).natAbs) s : ℤ) := by
  have hne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hempty : (univ.filter fun i : ι ↦ d i < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt_of_gt (hd i)
  rw [signedScalarPartitionCount_eq_signed_shift hne, hempty]
  simp

/-- If `s + ∑_{d_i < 0} d_i < 0`, then
`PaperLib.Combinatorics.signedScalarPartitionCount d s = 0`. -/
theorem signedScalarPartitionCount_of_lt_neg_sum (d : ι → ℤ) {s : ℤ}
    (hs : s + ∑ i ∈ univ.filter fun i : ι ↦ d i < 0, d i < 0) :
    signedScalarPartitionCount d s = 0 := by
  by_cases hd : ∀ i, d i ≠ 0
  · rw [signedScalarPartitionCount_eq_signed_shift hd,
      scalarPartitionCount_of_neg _ hs, Nat.cast_zero, mul_zero]
  · rw [signedScalarPartitionCount_def, ite_eq_right hd]

/-- Signed partition count vanishes when `s < 0`, since negative generators shift the argument
further below zero. -/
theorem signedScalarPartitionCount_of_neg (d : ι → ℤ) {s : ℤ} (hs : s < 0) :
    signedScalarPartitionCount d s = 0 := by
  refine signedScalarPartitionCount_of_lt_neg_sum d ?_
  have hsum : ∑ i ∈ univ.filter fun i : ι ↦ d i < 0, d i ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
  linarith

/-- Reindexing generators along an equivalence preserves
`PaperLib.Combinatorics.signedScalarPartitionCount`. -/
theorem signedScalarPartitionCount_congr_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    {d : ι → ℤ} {d' : κ → ℤ} (hd' : ∀ i, d' (e i) = d i) (s : ℤ) :
    signedScalarPartitionCount d s = signedScalarPartitionCount d' s := by
  by_cases hd : ∀ i, d i ≠ 0
  · have hd'ne : ∀ j, d' j ≠ 0 := fun j ↦ by
      have h := hd' (e.symm j)
      rw [e.apply_symm_apply] at h
      rw [h]; exact hd (e.symm j)
    rw [signedScalarPartitionCount_eq_signed_shift hd,
      signedScalarPartitionCount_eq_signed_shift hd'ne]
    have hcard :
        #(univ.filter fun i : ι ↦ d i < 0) = #(univ.filter fun j : κ ↦ d' j < 0) := by
      refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · simpa [hd'] using hi
      · have h := hd' (e.symm j)
        rw [e.apply_symm_apply] at h
        simpa [h] using hj
    have hsum : ∑ i ∈ univ.filter (fun i : ι ↦ d i < 0), d i =
        ∑ j ∈ univ.filter (fun j : κ ↦ d' j < 0), d' j := by
      refine Finset.sum_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa [hd'] using hi)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, by
          have h := hd' (e.symm j); rw [e.apply_symm_apply] at h
          simpa [h] using hj, e.apply_symm_apply j⟩)
        (fun i _ ↦ (hd' i).symm)
    rw [hcard, hsum, scalarPartitionCount_congr_equiv e (d' := fun j ↦ (d' j).natAbs)
      (fun i ↦ congrArg Int.natAbs (hd' i))]
  · have hd'not : ¬ ∀ j, d' j ≠ 0 := fun h ↦ hd fun i ↦ by
      rw [← hd' i]; exact h (e i)
    rw [signedScalarPartitionCount_def, ite_eq_right hd, signedScalarPartitionCount_def,
      ite_eq_right hd'not]

/-- Explicit signed partition witness for `d = ![1, -2]` at `s = 0` and `s = 2`:
$W(0, \{1, -2\}) = 0$ and $W(2, \{1, -2\}) = -1$. -/
theorem signedScalarPartitionCount_one_neg_two :
    signedScalarPartitionCount (![1, -2] : Fin 2 → ℤ) 0 = 0 ∧
      signedScalarPartitionCount (![1, -2] : Fin 2 → ℤ) 2 = -1 := by
  have hd : ∀ i : Fin 2, (![1, -2] : Fin 2 → ℤ) i ≠ 0 := by
    intro i; fin_cases i <;> decide
  have hnegs : (univ.filter fun i : Fin 2 ↦ (![1, -2] : Fin 2 → ℤ) i < 0) = {1} := by decide
  have hpos : ∀ i : Fin 2, 0 < ((![1, -2] : Fin 2 → ℤ) i).natAbs := by
    intro i; fin_cases i <;> decide
  refine ⟨?_, ?_⟩
  · rw [signedScalarPartitionCount_eq_signed_shift hd, hnegs]
    norm_num [scalarPartitionCount_of_neg]
  · rw [signedScalarPartitionCount_eq_signed_shift hd, hnegs]
    norm_num [scalarPartitionCount_zero hpos]

end SignedScalarCount

end PaperLib.Combinatorics

namespace PaperLib.HahnSeries

open _root_.HahnSeries

section SignedScalarGeneratingSeries

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Two-sided inverse identity for the product of signed geometric series in `HahnSeries ℤ R`:
$$\left(\prod_i (1 - t^{d_i})^{-1}\right) \prod_i (1 - t^{d_i}) = 1$$
for any finite family of nonzero integer generators `d : ι → ℤ`. -/
theorem prod_ofPowerSeries_signedGeomSeries_mul_prod_one_sub_single {d : ι → ℤ}
    (hd : ∀ i, d i ≠ 0) :
    (∏ i : ι, ofPowerSeries ℤ R (PaperLib.PowerSeries.signedGeomSeries R (d i) (hd i))) *
      ∏ i : ι, (1 - single (d i) (1 : R) : R⟦ℤ⟧) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ ofPowerSeries_signedGeomSeries_mul_one_sub_single (d i) (hd i)

/-- Coefficient formula for the product of signed geometric series in `HahnSeries ℤ R`:
for every $s \in \mathbb{Z}$, the $t^s$-coefficient of $\prod_i (1 - t^{d_i})^{-1}$ equals
`PaperLib.Combinatorics.signedScalarPartitionCount d s` cast into `R`. -/
theorem prod_ofPowerSeries_signedGeomSeries_coeff {d : ι → ℤ} (hd : ∀ i, d i ≠ 0) (s : ℤ) :
    (∏ i : ι, ofPowerSeries ℤ R
      (PaperLib.PowerSeries.signedGeomSeries R (d i) (hd i))).coeff s =
      (PaperLib.Combinatorics.signedScalarPartitionCount d s : R) := by
  classical
  let negs : Finset ι := univ.filter fun i ↦ d i < 0
  let absd : ι → ℕ := fun i ↦ (d i).natAbs
  have habs_pos : ∀ i, 0 < absd i := fun i ↦ Int.natAbs_pos.mpr (hd i)
  have hprod_ps :
      ∏ i : ι, PaperLib.PowerSeries.signedGeomSeries R (d i) (hd i) =
        (-1 : _root_.PowerSeries R) ^ (#negs) *
          (_root_.PowerSeries.X ^ (∑ i ∈ negs, absd i) *
            ∏ i : ι, _root_.PowerSeries.expand (absd i) (habs_pos i).ne'
              (_root_.PowerSeries.mk 1 : _root_.PowerSeries R)) := by
    have hsplit : ∀ i : ι, PaperLib.PowerSeries.signedGeomSeries R (d i) (hd i) =
        (if d i < 0 then (-_root_.PowerSeries.X ^ absd i : _root_.PowerSeries R) else 1) *
          _root_.PowerSeries.expand (absd i) (habs_pos i).ne'
            (_root_.PowerSeries.mk 1 : _root_.PowerSeries R) := by
      intro i
      by_cases hi : d i < 0
      · rw [PaperLib.PowerSeries.signedGeomSeries_of_neg R hi, ite_eq_left hi, neg_mul]
      · have hpos : 0 < d i := lt_of_le_of_ne (not_lt.mp hi) (hd i).symm
        rw [PaperLib.PowerSeries.signedGeomSeries_of_pos R hpos, ite_eq_right hi, one_mul]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    rw [← mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := univ) (p := fun i : ι ↦ d i < 0)]
    have hnot : ∏ i ∈ univ.filter (fun i : ι ↦ ¬ d i < 0),
        (if d i < 0 then (-_root_.PowerSeries.X ^ absd i : _root_.PowerSeries R) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [ite_eq_right (Finset.mem_filter.mp hi).2]
    rw [hnot, mul_one]
    have hnegs : ∏ i ∈ negs,
        (if d i < 0 then (-_root_.PowerSeries.X ^ absd i : _root_.PowerSeries R) else 1) =
        ∏ i ∈ negs, ((-1 : _root_.PowerSeries R) * _root_.PowerSeries.X ^ absd i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_left (Finset.mem_filter.mp hi).2, neg_one_mul]
    rw [hnegs, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hof : (∏ i : ι, ofPowerSeries ℤ R (PaperLib.PowerSeries.signedGeomSeries R (d i) (hd i))) =
      ofPowerSeries ℤ R ((-1 : _root_.PowerSeries R) ^ (#negs) *
        (_root_.PowerSeries.X ^ (∑ i ∈ negs, absd i) *
          ∏ i : ι, _root_.PowerSeries.expand (absd i) (habs_pos i).ne'
            (_root_.PowerSeries.mk 1 : _root_.PowerSeries R))) := by
    rw [← map_prod, hprod_ps]
  rw [hof, map_mul, map_pow, map_neg, map_one, map_mul, ofPowerSeries_X_pow,
    ← PaperLib.PowerSeries.mk_scalarPartitionCount_eq_prod_expand (R := R) habs_pos]
  set F : R⟦ℤ⟧ := ofPowerSeries ℤ R
    (_root_.PowerSeries.mk fun n : ℕ ↦ (PaperLib.Combinatorics.scalarPartitionCount absd n : R))
  have hneg1 : ((-1 : R⟦ℤ⟧) ^ (#negs)) * single ((∑ i ∈ negs, absd i : ℕ) : ℤ) (1 : R) =
      single ((∑ i ∈ negs, absd i : ℕ) : ℤ) ((-1 : R) ^ (#negs)) := by
    rw [← _root_.HahnSeries.C_one, ← map_neg, ← map_pow, _root_.HahnSeries.C_mul_eq_smul]
    ext k
    simp [_root_.HahnSeries.coeff_single]
  rw [← mul_assoc, hneg1, _root_.HahnSeries.coeff_single_mul,
    PaperLib.Combinatorics.signedScalarPartitionCount_eq_signed_shift hd]
  have hshift : (∑ i ∈ negs, absd i : ℕ) + ∑ i ∈ negs, d i = 0 := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : d i < 0 := (Finset.mem_filter.mp hi).2
    have hnat : (absd i : ℤ) = -d i := Int.ofNat_natAbs_of_nonpos hlt.le
    omega
  have hs_eq : s - ((∑ i ∈ negs, absd i : ℕ) : ℤ) = s + ∑ i ∈ negs, d i := by omega
  rw [hs_eq]
  rcases le_or_gt 0 (s + ∑ i ∈ negs, d i) with hnonneg | hneg
  · set m := (s + ∑ i ∈ negs, d i).toNat
    have hm : (m : ℤ) = s + ∑ i ∈ negs, d i := Int.toNat_of_nonneg hnonneg
    rw [← hm, ofPowerSeries_apply_coeff, _root_.PowerSeries.coeff_mk]
    push_cast
    rfl
  · have hlt0 : s + ∑ i ∈ negs, d i < 0 := hneg
    have hF0 : F.coeff (s + ∑ i ∈ negs, d i) = 0 := by
      dsimp only [F]
      rw [ofPowerSeries_apply, _root_.HahnSeries.embDomain_notin_image_support]
      rintro ⟨n, -, hn⟩
      change (n : ℤ) = s + ∑ i ∈ negs, d i at hn
      omega
    rw [hF0, mul_zero, PaperLib.Combinatorics.scalarPartitionCount_of_neg _ hlt0]
    simp

end SignedScalarGeneratingSeries

end PaperLib.HahnSeries
