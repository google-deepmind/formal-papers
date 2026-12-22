module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.Nat.ModEq

import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Multi-Overpartitions, Infinite Theta Products, and Mod-4 Congruences

Enumerative foundations and generating-series identities for `k`-component overpartitions
(`MultiOverpartition k n`) and odd overpartitions (`OddMultiOverpartition k n`), together with the
Hirschhorn–Sellers theta-function product factorization for `oddOverpartitionSeries` and the
complete unconditional modulo-`4` characterization of `oddOverpartitionCount n`.

## Main declarations

- `Nat.Partition.MultiOverpartition`, `Nat.Partition.OddMultiOverpartition`,
  `Nat.Partition.overpartitionMultiCount`, `Nat.Partition.oddOverpartitionMultiCount`,
  `Nat.Partition.multiOverpartitionZeroEquiv`, `Nat.Partition.multiOverpartitionOneEquiv`,
  `Nat.Partition.multiOverpartitionSuccEquiv`, `Nat.Partition.oddMultiOverpartitionZeroEquiv`,
  `Nat.Partition.oddMultiOverpartitionOneEquiv`, `Nat.Partition.oddMultiOverpartitionSuccEquiv`,
  and exact recurrences (`*_zero_left`, `*_one_left`, `*_succ_left`, `*_zero_right`).
- `Nat.Partition.exampleOddMultiOverpartitionThreeFifteen`,
  `Nat.Partition.oddOverpartitionMultiCount_zero_three`,
  `Nat.Partition.oddOverpartitionMultiCount_one_three`,
  `Nat.Partition.oddOverpartitionMultiCount_two_four`,
  `Nat.Partition.oddOverpartitionMultiCount_four_one`.
- `Nat.Partition.overpartitionMultiSeries`, `Nat.Partition.oddOverpartitionMultiSeries`,
  `Nat.Partition.overpartitionMultiSeries_eq_pow`,
  `Nat.Partition.oddOverpartitionMultiSeries_eq_pow`,
  `Nat.Partition.oddOverpartitionSeries_mul_pentagonal_sq_expand_four`,
  `Nat.Partition.overpartitionMultiSeries_mul_pentagonalSeries_pow`,
  `Nat.Partition.oddOverpartitionMultiSeries_mul_pentagonalSeries_pow`,
  `Nat.Partition.hasProd_overpartitionMultiSeries`,
  `Nat.Partition.overpartitionMultiSeries_eq_tprod`,
  `Nat.Partition.hasProd_oddOverpartitionMultiSeries`,
  `Nat.Partition.oddOverpartitionMultiSeries_eq_tprod`.
- `Nat.Partition.overpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries_sq`,
  `Nat.Partition.oddOverpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries`,
  `Nat.Partition.hasProd_oddOverpartitionSeries_ramanujanPhi`,
  `Nat.Partition.oddOverpartitionSeries_eq_ramanujanPhi_mul_tprod`,
  `Nat.Partition.oddOverpartitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi`,
  `Nat.Partition.oddOverpartitionCount_mod_four`,
  `Nat.Partition.oddOverpartitionCount_mod_four_eq_zero_iff`.

## References

* Manjil P. Saikia, Abhishek Sarma, James A. Sellers, *Arithmetic properties modulo powers of
  $2$ for overpartition $k$-tuples with odd parts*, arXiv:2312.12011 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open PowerSeries (X expand rescale pentagonalSeries ramanujanPhi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem hasProd_pow_discrete {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (hf : HasProd f g) (k : ℕ) :
    HasProd (fun n ↦ f n ^ k) (g ^ k) := by
  induction k with | zero => simp [hasProd_one] | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h; simp [hc] at h1
  have hinv : Ring.inverse b = a := by
    calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
      _ = a * (b * Ring.inverse b) := mul_assoc a b _
      _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]
  rw [hinv]; calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b h0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_two_pow_eq_sum_image_sort {n : ℕ} (s : Finset (Nat.Partition n)) :
    ∑ p ∈ s, 2 ^ p.parts.toFinset.card =
      ∑ w ∈ s.image (fun p ↦ p.parts.sort (· ≥ ·)), 2 ^ w.toFinset.card := by
  rw [Finset.sum_image fun a _ b _ h ↦ sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

/-! ### Canonical Multi-Overpartition Carriers and Inductive Equivalences -/

/-- A `k`-component family of overpartitions whose sizes sum to `n`. -/
@[ext] structure MultiOverpartition (k n : ℕ) where
  /-- Component sizes `sizes i` for `i : Fin k`. -/
  sizes : Fin k → ℕ
  /-- Overpartition `(p, S)` of `sizes i` in each component `i : Fin k`. -/
  parts : ∀ i : Fin k, Nat.Partition (sizes i) × Finset ℕ
  /-- Overpartition admissibility in each component `i : Fin k`. -/
  parts_mem : ∀ i : Fin k, IsOverpartition (parts i).1 (parts i).2
  /-- Total size constraint `∑ i : Fin k, sizes i = n`. -/
  sum_sizes : ∑ i : Fin k, sizes i = n
deriving DecidableEq

/-- A `k`-component family of odd overpartitions whose sizes sum to `n`. -/
@[ext] structure OddMultiOverpartition (k n : ℕ) where
  /-- Component sizes `sizes i` for `i : Fin k`. -/
  sizes : Fin k → ℕ
  /-- Odd overpartition `(p, S)` of `sizes i` in each component `i : Fin k`. -/
  parts : ∀ i : Fin k, Nat.Partition (sizes i) × Finset ℕ
  /-- Odd overpartition admissibility in each component `i : Fin k`. -/
  parts_mem : ∀ i : Fin k, IsOddOverpartition (parts i).1 (parts i).2
  /-- Total size constraint `∑ i : Fin k, sizes i = n`. -/
  sum_sizes : ∑ i : Fin k, sizes i = n
deriving DecidableEq

/-- Componentwise extensionality for `Nat.Partition.MultiOverpartition`. -/
theorem MultiOverpartition.ext_parts {k n : ℕ} {x y : MultiOverpartition k n}
    (hs : ∀ i, x.sizes i = y.sizes i) (hp : ∀ i, (x.parts i).1.parts = (y.parts i).1.parts)
    (hS : ∀ i, (x.parts i).2 = (y.parts i).2) : x = y := by
  obtain ⟨sx, px, pmx, sumx⟩ := x; obtain ⟨sy, py, pmy, sumy⟩ := y
  have hs' : sx = sy := funext hs; subst hs'
  have hp' : px = py := funext fun i ↦ Prod.ext (Nat.Partition.ext (hp i)) (hS i)
  subst hp'; rfl

/-- Componentwise extensionality for `Nat.Partition.OddMultiOverpartition`. -/
theorem OddMultiOverpartition.ext_parts {k n : ℕ} {x y : OddMultiOverpartition k n}
    (hs : ∀ i, x.sizes i = y.sizes i) (hp : ∀ i, (x.parts i).1.parts = (y.parts i).1.parts)
    (hS : ∀ i, (x.parts i).2 = (y.parts i).2) : x = y := by
  obtain ⟨sx, px, pmx, sumx⟩ := x; obtain ⟨sy, py, pmy, sumy⟩ := y
  have hs' : sx = sy := funext hs; subst hs'
  have hp' : px = py := funext fun i ↦ Prod.ext (Nat.Partition.ext (hp i)) (hS i)
  subst hp'; rfl

/-- `Fintype` instance on `Nat.Partition.MultiOverpartition k n`. -/
instance instFintypeMultiOverpartition (k n : ℕ) : Fintype (MultiOverpartition k n) :=
  Fintype.ofEquiv
    {f : Fin k → (m : Fin (n + 1)) × {x // x ∈ overpartitions m.val} // (∑ i, (f i).1.val) = n}
    { toFun := fun f ↦ ⟨fun i ↦ (f.val i).1.val, fun i ↦ (f.val i).2.val,
        fun i ↦ mem_overpartitions.mp (f.val i).2.property, f.property⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨⟨x.sizes i, Nat.lt_succ_of_le ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_sizes)⟩,
        ⟨x.parts i, mem_overpartitions.mpr (x.parts_mem i)⟩⟩, x.sum_sizes⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦
        Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext rfl)))
      right_inv := fun x ↦ by cases x; rfl }

/-- `Fintype` instance on `Nat.Partition.OddMultiOverpartition k n`. -/
instance instFintypeOddMultiOverpartition (k n : ℕ) : Fintype (OddMultiOverpartition k n) :=
  Fintype.ofEquiv
    {f : Fin k → (m : Fin (n + 1)) × {x // x ∈ oddOverpartitions m.val} // (∑ i, (f i).1.val) = n}
    { toFun := fun f ↦ ⟨fun i ↦ (f.val i).1.val, fun i ↦ (f.val i).2.val,
        fun i ↦ mem_oddOverpartitions.mp (f.val i).2.property, f.property⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨⟨x.sizes i, Nat.lt_succ_of_le ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_sizes)⟩,
        ⟨x.parts i, mem_oddOverpartitions.mpr (x.parts_mem i)⟩⟩, x.sum_sizes⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦
        Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext rfl)))
      right_inv := fun x ↦ by cases x; rfl }

/-- The `k`-component overpartition counting function `\overline{p}_k(n)`. -/
def overpartitionMultiCount (k n : ℕ) : ℕ := Fintype.card (MultiOverpartition k n)

theorem overpartitionMultiCount_def (k n : ℕ) :
    overpartitionMultiCount k n = Fintype.card (MultiOverpartition k n) := rfl

/-- The `k`-component odd overpartition counting function `\overline{p}_{o,k}(n)`. -/
def oddOverpartitionMultiCount (k n : ℕ) : ℕ := Fintype.card (OddMultiOverpartition k n)

theorem oddOverpartitionMultiCount_def (k n : ℕ) :
    oddOverpartitionMultiCount k n = Fintype.card (OddMultiOverpartition k n) := rfl

/-- Canonical equivalence identifying `0`-component overpartitions of `n` with `PLift (n = 0)`. -/
def multiOverpartitionZeroEquiv (n : ℕ) : MultiOverpartition 0 n ≃ PLift (n = 0) where
  toFun x := PLift.up (by simpa using x.sum_sizes.symm)
  invFun y := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simpa using y.down.symm⟩
  left_inv _ := MultiOverpartition.ext_parts (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i)
  right_inv _ := rfl

theorem multiOverpartitionZeroEquiv_symm_apply_sizes (n : ℕ) (y : PLift (n = 0))
    (i : Fin 0) : ((multiOverpartitionZeroEquiv n).symm y).sizes i = Fin.elim0 i := Fin.elim0 i

/-- Canonical equivalence identifying `0`-component odd overpartitions of `n` with
`PLift (n = 0)`. -/
def oddMultiOverpartitionZeroEquiv (n : ℕ) : OddMultiOverpartition 0 n ≃ PLift (n = 0) where
  toFun x := PLift.up (by simpa using x.sum_sizes.symm)
  invFun y := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simpa using y.down.symm⟩
  left_inv _ := OddMultiOverpartition.ext_parts (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i)
  right_inv _ := rfl

theorem oddMultiOverpartitionZeroEquiv_symm_apply_sizes (n : ℕ) (y : PLift (n = 0))
    (i : Fin 0) : ((oddMultiOverpartitionZeroEquiv n).symm y).sizes i = Fin.elim0 i := Fin.elim0 i

/-- Canonical equivalence identifying `1`-component overpartitions of `n` with `overpartitions n`.
-/
def multiOverpartitionOneEquiv (n : ℕ) :
    MultiOverpartition 1 n ≃ {x // x ∈ overpartitions n} where
  toFun x := ⟨(⟨(x.parts 0).1.parts, (x.parts 0).1.parts_pos,
    (x.parts 0).1.parts_sum.trans (by simpa using x.sum_sizes)⟩, (x.parts 0).2),
    mem_overpartitions.mpr (x.parts_mem 0)⟩
  invFun y := ⟨fun _ ↦ n, fun _ ↦ y.val, fun _ ↦ mem_overpartitions.mp y.property, by simp⟩
  left_inv x := by
    have hx0 : x.sizes 0 = n := by simpa using x.sum_sizes
    refine MultiOverpartition.ext_parts (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) <;>
      rw [Subsingleton.elim i 0]; exact hx0.symm
  right_inv _ := Subtype.ext (Prod.ext (Nat.Partition.ext rfl) rfl)

@[simp] theorem multiOverpartitionOneEquiv_apply_parts (n : ℕ) (x : MultiOverpartition 1 n) :
    (multiOverpartitionOneEquiv n x).val.1.parts = (x.parts 0).1.parts := rfl

@[simp] theorem multiOverpartitionOneEquiv_apply_snd (n : ℕ) (x : MultiOverpartition 1 n) :
    (multiOverpartitionOneEquiv n x).val.2 = (x.parts 0).2 := rfl

@[simp] theorem multiOverpartitionOneEquiv_symm_apply_sizes (n : ℕ)
    (y : {x // x ∈ overpartitions n}) (i : Fin 1) :
    ((multiOverpartitionOneEquiv n).symm y).sizes i = n := rfl

@[simp] theorem multiOverpartitionOneEquiv_symm_apply_parts (n : ℕ)
    (y : {x // x ∈ overpartitions n}) (i : Fin 1) :
    ((multiOverpartitionOneEquiv n).symm y).parts i = y.val := rfl

/-- Canonical equivalence identifying `1`-component odd overpartitions of `n` with
`oddOverpartitions n`. -/
def oddMultiOverpartitionOneEquiv (n : ℕ) :
    OddMultiOverpartition 1 n ≃ {x // x ∈ oddOverpartitions n} where
  toFun x := ⟨(⟨(x.parts 0).1.parts, (x.parts 0).1.parts_pos,
    (x.parts 0).1.parts_sum.trans (by simpa using x.sum_sizes)⟩, (x.parts 0).2),
    mem_oddOverpartitions.mpr ⟨by simpa [odds, restricted] using
      (isOddOverpartition_iff.mp (x.parts_mem 0)).1,
      (isOddOverpartition_iff.mp (x.parts_mem 0)).2⟩⟩
  invFun y := ⟨fun _ ↦ n, fun _ ↦ y.val, fun _ ↦ mem_oddOverpartitions.mp y.property, by simp⟩
  left_inv x := by
    have hx0 : x.sizes 0 = n := by simpa using x.sum_sizes
    refine OddMultiOverpartition.ext_parts (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) <;>
      rw [Subsingleton.elim i 0]; exact hx0.symm
  right_inv _ := Subtype.ext (Prod.ext (Nat.Partition.ext rfl) rfl)

@[simp] theorem oddMultiOverpartitionOneEquiv_apply_parts (n : ℕ) (x : OddMultiOverpartition 1 n) :
    (oddMultiOverpartitionOneEquiv n x).val.1.parts = (x.parts 0).1.parts := rfl

@[simp] theorem oddMultiOverpartitionOneEquiv_apply_snd (n : ℕ) (x : OddMultiOverpartition 1 n) :
    (oddMultiOverpartitionOneEquiv n x).val.2 = (x.parts 0).2 := rfl

@[simp] theorem oddMultiOverpartitionOneEquiv_symm_apply_sizes (n : ℕ)
    (y : {x // x ∈ oddOverpartitions n}) (i : Fin 1) :
    ((oddMultiOverpartitionOneEquiv n).symm y).sizes i = n := rfl

@[simp] theorem oddMultiOverpartitionOneEquiv_symm_apply_parts (n : ℕ)
    (y : {x // x ∈ oddOverpartitions n}) (i : Fin 1) :
    ((oddMultiOverpartitionOneEquiv n).symm y).parts i = y.val := rfl

/-- Canonical inductive equivalence splitting a `(k + 1)`-component overpartition of `n` along
`Finset.antidiagonal n` into a `k`-component overpartition and an overpartition. -/
def multiOverpartitionSuccEquiv (k n : ℕ) :
    MultiOverpartition (k + 1) n ≃
      Σ a : Finset.antidiagonal n,
        MultiOverpartition k a.val.1 × {x // x ∈ overpartitions a.val.2} where
  toFun x :=
    ⟨⟨(∑ j : Fin k, x.sizes j.castSucc, x.sizes (Fin.last k)),
      Finset.mem_antidiagonal.mpr (by rw [← Fin.sum_univ_castSucc, x.sum_sizes])⟩,
      ⟨fun j ↦ x.sizes j.castSucc, fun j ↦ x.parts j.castSucc,
        fun j ↦ x.parts_mem j.castSucc, rfl⟩,
      ⟨x.parts (Fin.last k), mem_overpartitions.mpr (x.parts_mem (Fin.last k))⟩⟩
  invFun z := match z with
    | ⟨a, y, l⟩ =>
      let sizes : Fin (k + 1) → ℕ := fun i ↦ if h : i.val < k then y.sizes ⟨i.val, h⟩ else a.val.2
      let parts : ∀ i : Fin (k + 1), Nat.Partition (sizes i) × Finset ℕ := fun i ↦
        if h : i.val < k then
          (⟨(y.parts ⟨i.val, h⟩).1.parts, (y.parts ⟨i.val, h⟩).1.parts_pos,
            (y.parts ⟨i.val, h⟩).1.parts_sum.trans (by simp [sizes, h])⟩, (y.parts ⟨i.val, h⟩).2)
        else
          (⟨l.val.1.parts, l.val.1.parts_pos,
            l.val.1.parts_sum.trans (by simp [sizes, h])⟩, l.val.2)
      ⟨sizes, parts, fun i ↦ by
        dsimp only [parts]; rw [isOverpartition_iff]; split_ifs with h
        · exact isOverpartition_iff.mp (y.parts_mem ⟨i.val, h⟩)
        · have hlm := isOverpartition_iff.mp (mem_overpartitions.mp l.property); exact hlm,
        by
          rw [Fin.sum_univ_castSucc, show (∑ j : Fin k, sizes j.castSucc) = a.val.1 from
            (Finset.sum_congr rfl fun j _ ↦ by simp [sizes, j.isLt]).trans y.sum_sizes,
            show sizes (Fin.last k) = a.val.2 by simp [sizes]]
          exact Finset.mem_antidiagonal.mp a.property⟩
  left_inv x := by
    refine MultiOverpartition.ext_parts (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) <;>
    · dsimp only; by_cases h : i.val < k
      · simp [h, show (⟨i.val, h⟩ : Fin k).castSucc = i from Fin.ext rfl]
      · have hil : i = Fin.last k := Fin.ext (by simp; omega); subst hil; simp
  right_inv z := by
    obtain ⟨⟨⟨m₁, m₂⟩, hm⟩, y, l⟩ := z
    have hext : ∀ (a₁ a₂ : Finset.antidiagonal n) (y₁ : MultiOverpartition k a₁.val.1)
        (y₂ : MultiOverpartition k a₂.val.1) (l₁ : {x // x ∈ overpartitions a₁.val.2})
        (l₂ : {x // x ∈ overpartitions a₂.val.2}), a₁ = a₂ →
        (∀ i, y₁.sizes i = y₂.sizes i) →
        (∀ i, (y₁.parts i).1.parts = (y₂.parts i).1.parts) →
        (∀ i, (y₁.parts i).2 = (y₂.parts i).2) →
        l₁.val.1.parts = l₂.val.1.parts → l₁.val.2 = l₂.val.2 →
        (⟨a₁, y₁, l₁⟩ : Σ a : Finset.antidiagonal n,
          MultiOverpartition k a.val.1 × {x // x ∈ overpartitions a.val.2}) = ⟨a₂, y₂, l₂⟩ := by
      intro _ _ _ _ _ _ ha hs hp hS hlp hlS; subst ha
      exact congrArg (Sigma.mk _) (Prod.ext (MultiOverpartition.ext_parts hs hp hS)
        (Subtype.ext (Prod.ext (Nat.Partition.ext hlp) hlS)))
    refine hext _ _ _ _ _ _ (Subtype.ext (Prod.ext ?_ (by simp)))
      (fun i ↦ by simp [Fin.val_castSucc, i.isLt]) (fun i ↦ by simp [Fin.val_castSucc, i.isLt])
      (fun i ↦ by simp [Fin.val_castSucc, i.isLt]) (by simp) (by simp)
    dsimp only; exact (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castSucc, j.isLt]).trans
      y.sum_sizes

@[simp] theorem multiOverpartitionSuccEquiv_apply_fst (k n : ℕ) (x : MultiOverpartition (k + 1) n) :
    (multiOverpartitionSuccEquiv k n x).1.val =
      (∑ j : Fin k, x.sizes j.castSucc, x.sizes (Fin.last k)) := rfl

@[simp] theorem multiOverpartitionSuccEquiv_symm_apply_sizes_castSucc (k n : ℕ)
    (z : Σ a : Finset.antidiagonal n,
      MultiOverpartition k a.val.1 × {x // x ∈ overpartitions a.val.2}) (j : Fin k) :
    ((multiOverpartitionSuccEquiv k n).symm z).sizes j.castSucc = z.2.1.sizes j := by
  dsimp [multiOverpartitionSuccEquiv]; simp [j.isLt]

@[simp] theorem multiOverpartitionSuccEquiv_symm_apply_sizes_last (k n : ℕ)
    (z : Σ a : Finset.antidiagonal n,
      MultiOverpartition k a.val.1 × {x // x ∈ overpartitions a.val.2}) :
    ((multiOverpartitionSuccEquiv k n).symm z).sizes (Fin.last k) = z.1.val.2 := by
  dsimp [multiOverpartitionSuccEquiv]; simp

/-- Canonical inductive equivalence splitting a `(k + 1)`-component odd overpartition of `n` along
`Finset.antidiagonal n` into a `k`-component odd overpartition and an odd overpartition. -/
def oddMultiOverpartitionSuccEquiv (k n : ℕ) :
    OddMultiOverpartition (k + 1) n ≃
      Σ a : Finset.antidiagonal n,
        OddMultiOverpartition k a.val.1 × {x // x ∈ oddOverpartitions a.val.2} where
  toFun x :=
    ⟨⟨(∑ j : Fin k, x.sizes j.castSucc, x.sizes (Fin.last k)),
      Finset.mem_antidiagonal.mpr (by rw [← Fin.sum_univ_castSucc, x.sum_sizes])⟩,
      ⟨fun j ↦ x.sizes j.castSucc, fun j ↦ x.parts j.castSucc,
        fun j ↦ x.parts_mem j.castSucc, rfl⟩,
      ⟨x.parts (Fin.last k), mem_oddOverpartitions.mpr (x.parts_mem (Fin.last k))⟩⟩
  invFun z := match z with
    | ⟨a, y, l⟩ =>
      let sizes : Fin (k + 1) → ℕ := fun i ↦ if h : i.val < k then y.sizes ⟨i.val, h⟩ else a.val.2
      let parts : ∀ i : Fin (k + 1), Nat.Partition (sizes i) × Finset ℕ := fun i ↦
        if h : i.val < k then
          (⟨(y.parts ⟨i.val, h⟩).1.parts, (y.parts ⟨i.val, h⟩).1.parts_pos,
            (y.parts ⟨i.val, h⟩).1.parts_sum.trans (by simp [sizes, h])⟩, (y.parts ⟨i.val, h⟩).2)
        else
          (⟨l.val.1.parts, l.val.1.parts_pos,
            l.val.1.parts_sum.trans (by simp [sizes, h])⟩, l.val.2)
      ⟨sizes, parts, fun i ↦ by
        dsimp only [parts]; rw [isOddOverpartition_iff]; split_ifs with h
        · have hym := isOddOverpartition_iff.mp (y.parts_mem ⟨i.val, h⟩)
          exact ⟨by simpa [odds, restricted] using hym.1, hym.2⟩
        · have hlm := isOddOverpartition_iff.mp (mem_oddOverpartitions.mp l.property)
          exact ⟨by simpa [odds, restricted] using hlm.1, hlm.2⟩,
        by
          rw [Fin.sum_univ_castSucc, show (∑ j : Fin k, sizes j.castSucc) = a.val.1 from
            (Finset.sum_congr rfl fun j _ ↦ by simp [sizes, j.isLt]).trans y.sum_sizes,
            show sizes (Fin.last k) = a.val.2 by simp [sizes]]
          exact Finset.mem_antidiagonal.mp a.property⟩
  left_inv x := by
    refine OddMultiOverpartition.ext_parts (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) <;>
    · dsimp only; by_cases h : i.val < k
      · simp [h, show (⟨i.val, h⟩ : Fin k).castSucc = i from Fin.ext rfl]
      · have hil : i = Fin.last k := Fin.ext (by simp; omega); subst hil; simp
  right_inv z := by
    obtain ⟨⟨⟨m₁, m₂⟩, hm⟩, y, l⟩ := z
    have hext : ∀ (a₁ a₂ : Finset.antidiagonal n) (y₁ : OddMultiOverpartition k a₁.val.1)
        (y₂ : OddMultiOverpartition k a₂.val.1) (l₁ : {x // x ∈ oddOverpartitions a₁.val.2})
        (l₂ : {x // x ∈ oddOverpartitions a₂.val.2}), a₁ = a₂ →
        (∀ i, y₁.sizes i = y₂.sizes i) →
        (∀ i, (y₁.parts i).1.parts = (y₂.parts i).1.parts) →
        (∀ i, (y₁.parts i).2 = (y₂.parts i).2) →
        l₁.val.1.parts = l₂.val.1.parts → l₁.val.2 = l₂.val.2 →
        (⟨a₁, y₁, l₁⟩ : Σ a : Finset.antidiagonal n, OddMultiOverpartition k a.val.1 ×
          {x // x ∈ oddOverpartitions a.val.2}) = ⟨a₂, y₂, l₂⟩ := by
      intro _ _ _ _ _ _ ha hs hp hS hlp hlS; subst ha
      exact congrArg (Sigma.mk _) (Prod.ext (OddMultiOverpartition.ext_parts hs hp hS)
        (Subtype.ext (Prod.ext (Nat.Partition.ext hlp) hlS)))
    refine hext _ _ _ _ _ _ (Subtype.ext (Prod.ext ?_ (by simp)))
      (fun i ↦ by simp [Fin.val_castSucc, i.isLt]) (fun i ↦ by simp [Fin.val_castSucc, i.isLt])
      (fun i ↦ by simp [Fin.val_castSucc, i.isLt]) (by simp) (by simp)
    dsimp only; exact (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castSucc, j.isLt]).trans
      y.sum_sizes

@[simp] theorem oddMultiOverpartitionSuccEquiv_apply_fst (k n : ℕ)
    (x : OddMultiOverpartition (k + 1) n) :
    (oddMultiOverpartitionSuccEquiv k n x).1.val =
      (∑ j : Fin k, x.sizes j.castSucc, x.sizes (Fin.last k)) := rfl

@[simp] theorem oddMultiOverpartitionSuccEquiv_symm_apply_sizes_castSucc (k n : ℕ)
    (z : Σ a : Finset.antidiagonal n,
      OddMultiOverpartition k a.val.1 × {x // x ∈ oddOverpartitions a.val.2}) (j : Fin k) :
    ((oddMultiOverpartitionSuccEquiv k n).symm z).sizes j.castSucc = z.2.1.sizes j := by
  dsimp [oddMultiOverpartitionSuccEquiv]; simp [j.isLt]

@[simp] theorem oddMultiOverpartitionSuccEquiv_symm_apply_sizes_last (k n : ℕ)
    (z : Σ a : Finset.antidiagonal n,
      OddMultiOverpartition k a.val.1 × {x // x ∈ oddOverpartitions a.val.2}) :
    ((oddMultiOverpartitionSuccEquiv k n).symm z).sizes (Fin.last k) = z.1.val.2 := by
  dsimp [oddMultiOverpartitionSuccEquiv]; simp

/-! ### Counting Recurrences and Exact Evaluations -/

/-- Exact value of `\overline{p}_0(n)`: `1` for `n = 0` and `0` otherwise. -/
theorem overpartitionMultiCount_zero_left (n : ℕ) :
    overpartitionMultiCount 0 n = if n = 0 then 1 else 0 := by
  rw [overpartitionMultiCount_def, Fintype.card_congr (multiOverpartitionZeroEquiv n)]
  split_ifs with h <;> simp [h]

/-- Identification `\overline{p}_1(n) = \overline{p}(n)`. -/
theorem overpartitionMultiCount_one_left (n : ℕ) :
    overpartitionMultiCount 1 n = overpartitionCount n := by
  rw [overpartitionMultiCount_def, Fintype.card_congr (multiOverpartitionOneEquiv n),
    Fintype.card_coe, overpartitionCount_def]

/-- Inductive convolution recurrence for `\overline{p}_{k + 1}(n)`. -/
theorem overpartitionMultiCount_succ_left (k n : ℕ) :
    overpartitionMultiCount (k + 1) n =
      ∑ x ∈ Finset.antidiagonal n, overpartitionMultiCount k x.1 * overpartitionCount x.2 := by
  rw [overpartitionMultiCount_def, Fintype.card_congr (multiOverpartitionSuccEquiv k n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, ← overpartitionMultiCount_def,
    ← overpartitionCount_def]
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun x ↦ overpartitionMultiCount k x.1 * overpartitionCount x.2)

/-- Exact evaluation `\overline{p}_k(0) = 1` for all `k`. -/
@[simp] theorem overpartitionMultiCount_zero_right (k : ℕ) : overpartitionMultiCount k 0 = 1 := by
  induction k with
  | zero => simp [overpartitionMultiCount_zero_left]
  | succ k ih =>
    rw [overpartitionMultiCount_succ_left, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih,
      overpartitionCount_zero, mul_one]

/-- Exact value of `\overline{p}_{o, 0}(n)`: `1` for `n = 0` and `0` otherwise. -/
theorem oddOverpartitionMultiCount_zero_left (n : ℕ) :
    oddOverpartitionMultiCount 0 n = if n = 0 then 1 else 0 := by
  rw [oddOverpartitionMultiCount_def, Fintype.card_congr (oddMultiOverpartitionZeroEquiv n)]
  split_ifs with h <;> simp [h]

/-- Identification `\overline{p}_{o, 1}(n) = \overline{p}_o(n)`. -/
theorem oddOverpartitionMultiCount_one_left (n : ℕ) :
    oddOverpartitionMultiCount 1 n = oddOverpartitionCount n := by
  rw [oddOverpartitionMultiCount_def, Fintype.card_congr (oddMultiOverpartitionOneEquiv n),
    Fintype.card_coe, oddOverpartitionCount_def]

/-- Inductive convolution recurrence for `\overline{p}_{o, k + 1}(n)`. -/
theorem oddOverpartitionMultiCount_succ_left (k n : ℕ) :
    oddOverpartitionMultiCount (k + 1) n =
      ∑ x ∈ Finset.antidiagonal n,
        oddOverpartitionMultiCount k x.1 * oddOverpartitionCount x.2 := by
  rw [oddOverpartitionMultiCount_def, Fintype.card_congr (oddMultiOverpartitionSuccEquiv k n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, ← oddOverpartitionMultiCount_def,
    ← oddOverpartitionCount_def]
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun x ↦ oddOverpartitionMultiCount k x.1 * oddOverpartitionCount x.2)

/-- Exact evaluation `\overline{p}_{o, k}(0) = 1` for all `k`. -/
@[simp] theorem oddOverpartitionMultiCount_zero_right (k : ℕ) :
    oddOverpartitionMultiCount k 0 = 1 := by
  induction k with
  | zero => simp [oddOverpartitionMultiCount_zero_left]
  | succ k ih =>
    rw [oddOverpartitionMultiCount_succ_left, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      ih, oddOverpartitionCount_zero, mul_one]

/-- Concrete witness `OddMultiOverpartition 3 15` representing
`(\overline{3} + \overline{1} + 1, \overline{5}, \overline{1} + 1 + 1 + 1 + 1)`. -/
def exampleOddMultiOverpartitionThreeFifteen : OddMultiOverpartition 3 15 where
  sizes := fun _ ↦ 5
  parts i := match i with
    | ⟨0, _⟩ => (Nat.Partition.ofSums 5 (↑[3, 1, 1] : Multiset ℕ) (by decide), {3, 1})
    | ⟨1, _⟩ => (indiscrete 5, {5})
    | ⟨2, _⟩ => (Nat.Partition.ofSums 5 (↑[1, 1, 1, 1, 1] : Multiset ℕ) (by decide), {1})
  parts_mem i := by
    fin_cases i <;> simp only [isOddOverpartition_iff, odds, restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.Partition.ofSums_parts,
      indiscrete_parts (by decide : (5 : ℕ) ≠ 0)] <;> decide
  sum_sizes := by decide

/-- Positivity `\overline{p}_{o, 3}(15) > 0`. -/
theorem oddOverpartitionMultiCount_three_fifteen_pos : 0 < oddOverpartitionMultiCount 3 15 :=
  Fintype.card_pos_iff.mpr ⟨exampleOddMultiOverpartitionThreeFifteen⟩

private theorem oddOverpartitionCount_three : oddOverpartitionCount 3 = 4 := by
  rw [oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort]
  have himg : (odds 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3], [1, 1, 1]} := by
    ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
      have hodd : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x ∧ x % 2 = 1 := fun x hx ↦
        ⟨p.parts_pos (by simpa using hx), Nat.not_even_iff.mp (hp x (by simpa using hx))⟩
      have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := sum_sort_parts p
      generalize p.parts.sort (· ≥ ·) = l at hs hodd hsum ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
    · rintro (rfl | rfl)
      · refine ⟨⟨(↑[3] : Multiset ℕ), by simp, by simp⟩, ?_, sort_coe_of_pairwise (by decide)⟩
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; decide
      · exact ⟨⟨(↑[1, 1, 1] : Multiset ℕ), by simp, by simp⟩, by simp [odds, restricted],
          sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

private theorem oddOverpartitionCount_four : oddOverpartitionCount 4 = 6 := by
  rw [oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort]
  have himg : (odds 4).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3, 1], [1, 1, 1, 1]} := by
    ext w; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases sort_parts_four p with h | h | h | h | h
      · exfalso; exact hp 4 (by rw [← Multiset.mem_sort (· ≥ ·), h]; simp) (by decide)
      · exact Or.inl h
      · exfalso; exact hp 2 (by rw [← Multiset.mem_sort (· ≥ ·), h]; simp) (by decide)
      · exfalso; exact hp 2 (by rw [← Multiset.mem_sort (· ≥ ·), h]; simp) (by decide)
      · exact Or.inr h
    · rintro (rfl | rfl)
      · refine ⟨⟨(↑[3, 1] : Multiset ℕ), by simp, by decide⟩, ?_,
          sort_coe_of_pairwise (by decide)⟩
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl) <;> decide
      · exact ⟨⟨(↑[1, 1, 1, 1] : Multiset ℕ), by simp, by decide⟩,
          by simp [odds, restricted], sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

/-- Exact evaluation `\overline{p}_{o, 3}(0) = 1`. -/
theorem oddOverpartitionMultiCount_zero_three : oddOverpartitionMultiCount 3 0 = 1 :=
  oddOverpartitionMultiCount_zero_right 3

private theorem oddOverpartitionMultiCount_two_one : oddOverpartitionMultiCount 2 1 = 4 := by
  rw [oddOverpartitionMultiCount_succ_left,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [oddOverpartitionMultiCount_one_left, oddOverpartitionCount_zero, oddOverpartitionCount_one]

/-- Exact evaluation `\overline{p}_{o, 3}(1) = 6`. -/
theorem oddOverpartitionMultiCount_one_three : oddOverpartitionMultiCount 3 1 = 6 := by
  rw [oddOverpartitionMultiCount_succ_left,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide),
    oddOverpartitionMultiCount_two_one]
  simp [oddOverpartitionCount_zero, oddOverpartitionCount_one]

/-- Exact evaluation `\overline{p}_{o, 2}(4) = 32`. -/
theorem oddOverpartitionMultiCount_two_four : oddOverpartitionMultiCount 2 4 = 32 := by
  rw [oddOverpartitionMultiCount_succ_left,
    show Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} by decide]
  simp [oddOverpartitionMultiCount_one_left, oddOverpartitionCount_zero, oddOverpartitionCount_one,
    oddOverpartitionCount_two, oddOverpartitionCount_three, oddOverpartitionCount_four]

/-- Exact evaluation `\overline{p}_{o, 4}(1) = 8`. -/
theorem oddOverpartitionMultiCount_four_one : oddOverpartitionMultiCount 4 1 = 8 := by
  rw [oddOverpartitionMultiCount_succ_left,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide),
    oddOverpartitionMultiCount_one_three]
  simp [oddOverpartitionCount_zero, oddOverpartitionCount_one]

/-! ### Generating Series and Infinite Products for Multi-Overpartitions -/

section MultiGeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} overpartitionMultiCount k n X^n ∈ R⟦X⟧`. -/
noncomputable def overpartitionMultiSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionMultiCount k n : R)

lemma overpartitionMultiSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    overpartitionMultiSeries R k = PowerSeries.mk fun n ↦ (overpartitionMultiCount k n : R) := rfl

@[simp, grind =] lemma coeff_overpartitionMultiSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (overpartitionMultiSeries R k).coeff n = (overpartitionMultiCount k n : R) :=
  PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_overpartitionMultiSeries (R : Type*) [Semiring R] (k : ℕ) :
    (overpartitionMultiSeries R k).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_overpartitionMultiSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (overpartitionMultiSeries R k) = overpartitionMultiSeries S k :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} oddOverpartitionMultiCount k n X^n ∈ R⟦X⟧`. -/
noncomputable def oddOverpartitionMultiSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddOverpartitionMultiCount k n : R)

lemma oddOverpartitionMultiSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    oddOverpartitionMultiSeries R k =
      PowerSeries.mk fun n ↦ (oddOverpartitionMultiCount k n : R) := rfl

@[simp, grind =] lemma coeff_oddOverpartitionMultiSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (oddOverpartitionMultiSeries R k).coeff n = (oddOverpartitionMultiCount k n : R) :=
  PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_oddOverpartitionMultiSeries (R : Type*) [Semiring R] (k : ℕ) :
    (oddOverpartitionMultiSeries R k).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] lemma map_oddOverpartitionMultiSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (oddOverpartitionMultiSeries R k) = oddOverpartitionMultiSeries S k :=
  PowerSeries.ext fun _ ↦ by simp

/-- Specialization `overpartitionMultiSeries R 0 = 1`. -/
@[simp] theorem overpartitionMultiSeries_zero (R : Type*) [Semiring R] :
    overpartitionMultiSeries R 0 = 1 := by
  ext n; rw [coeff_overpartitionMultiSeries, overpartitionMultiCount_zero_left,
    PowerSeries.coeff_one]; split_ifs <;> simp

/-- Specialization `overpartitionMultiSeries R 1 = overpartitionSeries R`. -/
@[simp] theorem overpartitionMultiSeries_one (R : Type*) [Semiring R] :
    overpartitionMultiSeries R 1 = overpartitionSeries R := by
  ext n; simp [overpartitionMultiCount_one_left]

/-- Specialization `oddOverpartitionMultiSeries R 0 = 1`. -/
@[simp] theorem oddOverpartitionMultiSeries_zero (R : Type*) [Semiring R] :
    oddOverpartitionMultiSeries R 0 = 1 := by
  ext n; rw [coeff_oddOverpartitionMultiSeries, oddOverpartitionMultiCount_zero_left,
    PowerSeries.coeff_one]; split_ifs <;> simp

/-- Specialization `oddOverpartitionMultiSeries R 1 = oddOverpartitionSeries R`. -/
@[simp] theorem oddOverpartitionMultiSeries_one (R : Type*) [Semiring R] :
    oddOverpartitionMultiSeries R 1 = oddOverpartitionSeries R := by
  ext n; simp [oddOverpartitionMultiCount_one_left]

/-- Power identity `overpartitionMultiSeries R k = overpartitionSeries R ^ k`. -/
theorem overpartitionMultiSeries_eq_pow (R : Type*) [Semiring R] (k : ℕ) :
    overpartitionMultiSeries R k = overpartitionSeries R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext n; rw [coeff_overpartitionMultiSeries, overpartitionMultiCount_succ_left, pow_succ,
      PowerSeries.coeff_mul, Nat.cast_sum, ← ih]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Power identity `oddOverpartitionMultiSeries R k = oddOverpartitionSeries R ^ k`. -/
theorem oddOverpartitionMultiSeries_eq_pow (R : Type*) [Semiring R] (k : ℕ) :
    oddOverpartitionMultiSeries R k = oddOverpartitionSeries R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext n; rw [coeff_oddOverpartitionMultiSeries, oddOverpartitionMultiCount_succ_left, pow_succ,
      PowerSeries.coeff_mul, Nat.cast_sum, ← ih]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

end MultiGeneratingSeries

section MultiPentagonalAndProducts

/-- Denominator-free pentagonal relation
`oddOverpartitionSeries R * pentagonalSeries R ^ 2 * expand 4 (pentagonalSeries R) =
expand 2 (pentagonalSeries R) ^ 3`. -/
theorem oddOverpartitionSeries_mul_pentagonal_sq_expand_four
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let top : TopologicalSpace R := ⊥; have hdisc : DiscreteTopology R := ⟨rfl⟩
  set P := pentagonalSeries R; set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  set O_ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))
  set Op := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))
  have hP : P = O_ * E2 := (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hO : oddOverpartitionSeries R * O_ = Op := by
    rw [oddOverpartitionSeries_mul_tprod_one_sub_odd, oddDistinctsSeries_eq_tprod]
  have h4 : Op * O_ * E4 = E2 := by
    rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd,
      PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]
  calc oddOverpartitionSeries R * P ^ 2 * E4
      = (oddOverpartitionSeries R * O_) * O_ * E4 * E2 ^ 2 := by rw [hP]; ring
    _ = (Op * O_ * E4) * E2 ^ 2 := by rw [hO]
    _ = E2 ^ 3 := by rw [h4]; ring

/-- Denominator-free pentagonal relation for `overpartitionMultiSeries R k`. -/
theorem overpartitionMultiSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] (k : ℕ) :
    overpartitionMultiSeries R k * pentagonalSeries R ^ (2 * k) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ k := by
  rw [overpartitionMultiSeries_eq_pow, pow_mul, ← mul_pow,
    overpartitionSeries_mul_pentagonalSeries_sq]

/-- Denominator-free pentagonal relation for `oddOverpartitionMultiSeries R k`. -/
theorem oddOverpartitionMultiSeries_mul_pentagonalSeries_pow (R : Type*) [CommRing R] (k : ℕ) :
    oddOverpartitionMultiSeries R k * pentagonalSeries R ^ (2 * k) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ k =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * k) := by
  rw [oddOverpartitionMultiSeries_eq_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow,
    oddOverpartitionSeries_mul_pentagonal_sq_expand_four]

/-- Infinite product `∏_{n ≥ 0} ((1 + X^{n + 1})(1 - X^{n + 1})^{-1})^k =
overpartitionMultiSeries R k` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_overpartitionMultiSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasProd (fun n : ℕ ↦ ((1 + X ^ (n + 1)) * Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧)) ^ k)
      (overpartitionMultiSeries R k) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let top : TopologicalSpace R := ⊥; have hdisc : DiscreteTopology R := ⟨rfl⟩
  have hp := hasProd_pow_discrete (hasProd_overpartitionSeries R) k
  rw [← overpartitionMultiSeries_eq_pow] at hp; exact eventually_coeff_of_hasProd_discrete hp d

/-- Quotient infinite product representation of `overpartitionMultiSeries R k`. -/
theorem overpartitionMultiSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    overpartitionMultiSeries R k =
      (∏' n : ℕ, (1 + X ^ (n + 1))) ^ k * Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1))) ^ k := by
  rw [overpartitionMultiSeries_eq_pow, overpartitionSeries_eq_tprod, mul_pow]

/-- Infinite product `∏_{n ≥ 0} ((1 + X^{2n + 1})(1 - X^{2n + 1})^{-1})^k =
oddOverpartitionMultiSeries R k` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_oddOverpartitionMultiSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (k : ℕ) :
    HasProd (fun n : ℕ ↦ ((1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧)) ^ k)
      (oddOverpartitionMultiSeries R k) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let top : TopologicalSpace R := ⊥; have hdisc : DiscreteTopology R := ⟨rfl⟩
  have hp := hasProd_pow_discrete (hasProd_oddOverpartitionSeries R) k
  rw [← oddOverpartitionMultiSeries_eq_pow] at hp; exact eventually_coeff_of_hasProd_discrete hp d

/-- Quotient infinite product representation of `oddOverpartitionMultiSeries R k`. -/
theorem oddOverpartitionMultiSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (k : ℕ) :
    oddOverpartitionMultiSeries R k =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) ^ k *
        Ring.inverse (∏' n : ℕ, (1 - X ^ (2 * n + 1))) ^ k := by
  rw [oddOverpartitionMultiSeries_eq_pow, oddOverpartitionSeries_eq_tprod, mul_pow]

/-- Over a topological field `K`, `∏_{n ≥ 0} ((1 + X^{n + 1})(1 - X^{n + 1})⁻¹)^k =
overpartitionMultiSeries K k`. -/
theorem hasProd_overpartitionMultiSeries_inv (K : Type*) [Field K] [TopologicalSpace K]
    (k : ℕ) :
    HasProd (fun n : ℕ ↦ ((1 + X ^ (n + 1)) * (1 - X ^ (n + 1) : K⟦X⟧)⁻¹) ^ k)
      (overpartitionMultiSeries K k) :=
  (hasProd_overpartitionMultiSeries K k).congr_fun fun n ↦ by
    rw [ringInverse_eq_inv_of_mul_eq_one
      (PowerSeries.inv_mul_cancel (1 - X ^ (n + 1) : K⟦X⟧) (by simp))]

/-- Over a topological field `K`, `∏_{n ≥ 0} ((1 + X^{2n + 1})(1 - X^{2n + 1})⁻¹)^k =
oddOverpartitionMultiSeries K k`. -/
theorem hasProd_oddOverpartitionMultiSeries_inv (K : Type*) [Field K] [TopologicalSpace K]
    (k : ℕ) :
    HasProd (fun n : ℕ ↦ ((1 + X ^ (2 * n + 1)) * (1 - X ^ (2 * n + 1) : K⟦X⟧)⁻¹) ^ k)
      (oddOverpartitionMultiSeries K k) :=
  (hasProd_oddOverpartitionMultiSeries K k).congr_fun fun n ↦ by
    rw [ringInverse_eq_inv_of_mul_eq_one
      (PowerSeries.inv_mul_cancel (1 - X ^ (2 * n + 1) : K⟦X⟧) (by simp))]

/-- Over a Hausdorff field `K`, `overpartitionMultiSeries K k` as a quotient of `tprod`s. -/
theorem overpartitionMultiSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] (k : ℕ) :
    overpartitionMultiSeries K k =
      (∏' n : ℕ, (1 + X ^ (n + 1))) ^ k * (∏' n : ℕ, (1 - X ^ (n + 1)))⁻¹ ^ k := by
  rw [overpartitionMultiSeries_eq_pow, overpartitionSeries_eq_tprod_inv, mul_pow]

/-- Over a Hausdorff field `K`, `oddOverpartitionMultiSeries K k` as a quotient of `tprod`s. -/
theorem oddOverpartitionMultiSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] (k : ℕ) :
    oddOverpartitionMultiSeries K k =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1))) ^ k * (∏' n : ℕ, (1 - X ^ (2 * n + 1)))⁻¹ ^ k := by
  rw [oddOverpartitionMultiSeries_eq_pow, oddOverpartitionSeries_eq_tprod_inv, mul_pow]

end MultiPentagonalAndProducts

/-! ### Hirschhorn–Sellers Theta Product and Modulo-4 Characterization -/

section HirschhornSellers

private theorem expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, mul_assoc, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]
    by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd p hp _ hp'

private theorem expand_eq_of_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p = q) (f : R⟦X⟧) : expand p hp f = expand q hq f := by
  subst h; rfl

private theorem expand_two_overpartitionSeries_mul_E2_sq (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (overpartitionSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (overpartitionSeries_mul_pentagonalSeries_sq R)
  rwa [map_mul, map_pow, expand_expand_eq] at h

/-- Theta-product identity `overpartitionSeries R = ramanujanPhi R *
expand 2 (overpartitionSeries R) ^ 2`. -/
theorem overpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries_sq
    (R : Type*) [CommRing R] :
    overpartitionSeries R =
      ramanujanPhi R * expand 2 (NeZero.ne 2) (overpartitionSeries R) ^ 2 := by
  have hu : IsUnit
      (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  have h1 := overpartitionSeries_mul_pentagonalSeries_sq R
  have h2 := expand_two_overpartitionSeries_mul_E2_sq R
  have h3 := PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  calc overpartitionSeries R *
        (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2)
      = (overpartitionSeries R * pentagonalSeries R ^ 2) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) * (expand 2 (NeZero.ne 2)
          (overpartitionSeries R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) ^ 2 := by
        rw [h1, h2]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
          expand 2 (NeZero.ne 2) (overpartitionSeries R) ^ 2 := by ring
    _ = ramanujanPhi R * expand 2 (NeZero.ne 2) (overpartitionSeries R) ^ 2 *
          (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) := by
        rw [← h3]; ring

/-- Theta-product identity `oddOverpartitionSeries R = ramanujanPhi R *
expand 2 (overpartitionSeries R)`. -/
theorem oddOverpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R =
      ramanujanPhi R * expand 2 (NeZero.ne 2) (overpartitionSeries R) := by
  have hu : IsUnit (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) :=
    (((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 4))).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2)
  refine hu.mul_right_cancel ?_
  have h1 := oddOverpartitionSeries_mul_pentagonal_sq_expand_four R
  have h2 := expand_two_overpartitionSeries_mul_E2_sq R
  have h3 := PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  calc oddOverpartitionSeries R * (pentagonalSeries R ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2)
      = (oddOverpartitionSeries R * pentagonalSeries R ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 := by rw [h1]; ring
    _ = ramanujanPhi R * pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by rw [← h3]; ring
    _ = ramanujanPhi R * expand 2 (NeZero.ne 2) (overpartitionSeries R) *
          (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by rw [← h2]; ring

private theorem expand_two_overpartitionSeries_eq_prod_mul (R : Type*) [CommRing R] (N : ℕ) :
    expand 2 (NeZero.ne 2) (overpartitionSeries R) =
      (∏ i ∈ Finset.range N,
        expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ i)) *
      expand (2 ^ (N + 1)) (pow_ne_zero (N + 1) (NeZero.ne 2))
        (overpartitionSeries R) ^ (2 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    conv_lhs => rw [ih]
    congr 1
    have hstep := congrArg (expand (2 ^ (N + 1)) (pow_ne_zero (N + 1) (NeZero.ne 2)))
      (overpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries_sq R)
    rw [map_mul, map_pow, expand_expand_eq,
      expand_eq_of_eq (mul_ne_zero (pow_ne_zero (N + 1) (NeZero.ne 2)) (NeZero.ne 2))
        (pow_ne_zero (N + 1 + 1) (NeZero.ne 2)) (by ring)] at hstep
    rw [hstep, mul_pow, ← pow_mul, ← pow_succ']

private theorem X_pow_dvd_expand_pow_sub_one {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {g : R⟦X⟧} (hg : g.constantCoeff = 1) (k : ℕ) : X ^ m ∣ expand m hm g ^ k - 1 := by
  have h1 : X ^ m ∣ expand m hm g - 1 := by
    simpa [hg] using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff m hm g
  exact h1.trans ⟨∑ j ∈ Finset.range k, expand m hm g ^ j,
    by rw [mul_comm]; exact (geom_sum_mul _ k).symm⟩

private theorem hasProd_of_cutoff_factorization {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (g : R⟦X⟧) (M : ℕ → ℕ) (hrem : ℕ → R⟦X⟧)
    (hf : ∀ d i, M d ≤ i → X ^ (d + 1) ∣ f i - 1) (hr : ∀ d, X ^ (d + 1) ∣ hrem d - 1)
    (heq : ∀ d, g = (∏ i ∈ Finset.range (M d), f i) * hrem d) : HasProd f g := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  rw [Filter.eventually_atTop]; refine ⟨Finset.range (M d), fun s hs ↦ ?_⟩
  have hcut : (∏ i ∈ s, f i).coeff d = (∏ i ∈ Finset.range (M d), f i).coeff d :=
    PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun i hi ↦
      hf d i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))
  obtain ⟨q, hq⟩ := hr d; have hfac := heq d
  rw [sub_eq_iff_eq_add.mp hq, mul_add, mul_one] at hfac
  have hcoeff : g.coeff d = (∏ i ∈ Finset.range (M d), f i).coeff d := by
    conv_lhs => rw [hfac]
    rw [map_add, show (∏ i ∈ Finset.range (M d), f i) * (X ^ (d + 1) * q) =
        X ^ (d + 1) * ((∏ i ∈ Finset.range (M d), f i) * q) by ring,
      PowerSeries.coeff_X_pow_mul']; simp
  exact hcut.trans hcoeff.symm

/-- **Hirschhorn–Sellers infinite theta product** in `PowerSeries.WithPiTopology`:
`∏_{i ≥ 0} \varphi(X^{2^i})^{2^{i-1}} = \overline{P}_o(X)`. -/
theorem hasProd_oddOverpartitionSeries_ramanujanPhi (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ if i = 0 then ramanujanPhi R
        else expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ (i - 1)))
      (oddOverpartitionSeries R) := by
  let f : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then ramanujanPhi R
    else expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ (i - 1))
  refine hasProd_of_cutoff_factorization f (oddOverpartitionSeries R) (· + 1)
    (fun d ↦ expand (2 ^ (d + 1)) (pow_ne_zero (d + 1) (NeZero.ne 2))
      (overpartitionSeries R) ^ (2 ^ d)) ?_ ?_ ?_
  · intro d i hi; have hi0 : i ≠ 0 := by omega
    have hpow : d + 1 ≤ 2 ^ i := (Nat.lt_two_pow_self (n := d + 1)).le.trans
      (Nat.pow_le_pow_right (by decide) hi)
    simp only [f, hi0, ↓reduceIte]
    exact (pow_dvd_pow (X : R⟦X⟧) hpow).trans (X_pow_dvd_expand_pow_sub_one
      (pow_ne_zero i (NeZero.ne 2)) (PowerSeries.constantCoeff_ramanujanPhi R) (2 ^ (i - 1)))
  · intro d
    exact (pow_dvd_pow (X : R⟦X⟧) (Nat.lt_two_pow_self (n := d + 1)).le).trans
      (X_pow_dvd_expand_pow_sub_one (pow_ne_zero (d + 1) (NeZero.ne 2))
        (constantCoeff_overpartitionSeries R) (2 ^ d))
  · intro d
    have hprod : ∏ i ∈ Finset.range (d + 1), f i = ramanujanPhi R * ∏ i ∈ Finset.range d,
        expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ i) := by
      rw [Finset.prod_range_succ', mul_comm, show f 0 = ramanujanPhi R from rfl]; congr 1
    rw [hprod, mul_assoc, ← expand_two_overpartitionSeries_eq_prod_mul R d,
      oddOverpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries]

/-- Equality form of the **Hirschhorn–Sellers infinite theta product** over a Hausdorff ring `R`:
`oddOverpartitionSeries R = ramanujanPhi R * ∏' i, expand (2^(i+1)) (ramanujanPhi R) ^ (2^i)`. -/
theorem oddOverpartitionSeries_eq_ramanujanPhi_mul_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    oddOverpartitionSeries R = ramanujanPhi R *
        ∏' i : ℕ, expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
          (ramanujanPhi R) ^ (2 ^ i) := by
  let g : ℕ → R⟦X⟧ := fun i ↦
    expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ i)
  have hp : HasProd g (expand 2 (NeZero.ne 2) (overpartitionSeries R)) := by
    refine hasProd_of_cutoff_factorization g _ (fun d ↦ d)
      (fun d ↦ expand (2 ^ (d + 1)) (pow_ne_zero (d + 1) (NeZero.ne 2))
        (overpartitionSeries R) ^ (2 ^ d)) ?_ ?_ (expand_two_overpartitionSeries_eq_prod_mul R)
    · intro d i hi
      have hpow : d + 1 ≤ 2 ^ (i + 1) := (Nat.lt_two_pow_self (n := d + 1)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact (pow_dvd_pow (X : R⟦X⟧) hpow).trans (X_pow_dvd_expand_pow_sub_one
        (pow_ne_zero (i + 1) (NeZero.ne 2)) (PowerSeries.constantCoeff_ramanujanPhi R) (2 ^ i))
    · intro d
      exact (pow_dvd_pow (X : R⟦X⟧) (Nat.lt_two_pow_self (n := d + 1)).le).trans
        (X_pow_dvd_expand_pow_sub_one (pow_ne_zero (d + 1) (NeZero.ne 2))
          (constantCoeff_overpartitionSeries R) (2 ^ d))
  rw [hp.tprod_eq, oddOverpartitionSeries_eq_ramanujanPhi_mul_expand_two_overpartitionSeries]

/-- Theta-function identity `\overline{P}_o(X) \varphi(-X^2) = \varphi(X)` over any commutative
ring `R`. -/
theorem oddOverpartitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi
    (R : Type*) [CommRing R] :
    oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      ramanujanPhi R := by
  let top : TopologicalSpace R := ⊥; have hdisc : DiscreteTopology R := ⟨rfl⟩
  set O_ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))
  set Op := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))
  set Q4 := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hu : IsUnit O_ :=
    .of_mul_eq_one_right _ (PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := R))
  refine hu.mul_right_cancel ?_
  have hO : oddOverpartitionSeries R * O_ = Op := by
    rw [oddOverpartitionSeries_mul_tprod_one_sub_odd, oddDistinctsSeries_eq_tprod]
  have h4 : Q4 * E4 = E2 := PowerSeries.tprod_one_sub_four_add_two_mul_expand_four
  have hpm : Op * O_ = Q4 := PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd
  calc (oddOverpartitionSeries R * expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R))) * O_
      = (oddOverpartitionSeries R * O_) *
          expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) := by ring
    _ = Op * (Q4 ^ 2 * E4) := by
        rw [hO, PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_eq_tprod]
    _ = Op * Q4 * (Q4 * E4) := by ring
    _ = Op * (Op * O_) * E2 := by rw [hpm, h4]
    _ = (Op ^ 2 * E2) * O_ := by ring
    _ = ramanujanPhi R * O_ := by rw [PowerSeries.ramanujanPhi_eq_tprod]

private theorem not_isSquare_and_two_dvd_isSquare_half :
    ∀ m : ℕ, 0 < m → ∀ k : ℕ, m ^ 2 ≠ 2 * k ^ 2 := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm k hmk
    have hm_even : Even m := by
      by_contra hodd; have hsq : Odd (m ^ 2) := (Nat.not_even_iff_odd.mp hodd).pow
      exact (Nat.not_even_iff_odd.mpr hsq) ⟨k ^ 2, by rw [hmk]; ring⟩
    obtain ⟨m', rfl⟩ := hm_even
    have hk_even : Even k := by
      by_contra hodd; have hsq : Odd (k ^ 2) := (Nat.not_even_iff_odd.mp hodd).pow
      exact (Nat.not_even_iff_odd.mpr hsq) ⟨m' ^ 2, by linarith⟩
    obtain ⟨k', rfl⟩ := hk_even
    exact ih m' (by omega) (by omega) k' (by linarith)

private theorem not_isSquare_and_two_dvd_isSquare_half_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ (IsSquare n ∧ 2 ∣ n ∧ IsSquare (n / 2)) := by
  rintro ⟨⟨m, hm⟩, h2, ⟨k, hk⟩⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hm; omega
  have hmk : m ^ 2 = 2 * k ^ 2 := by have := Nat.mul_div_cancel' h2; nlinarith [sq m, sq k]
  exact not_isSquare_and_two_dvd_isSquare_half m hm0 k hmk

private theorem coeff_two_mul_int (F : ℤ⟦X⟧) (m : ℕ) : (2 * F).coeff m = 2 * F.coeff m := by
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]

/-- **Hirschhorn–Sellers modulo-4 characterization**: for every `n ≥ 1`,
`oddOverpartitionCount n % 4 = if IsSquare n ∨ (2 ∣ n ∧ IsSquare (n / 2)) then 2 else 0`. -/
theorem oddOverpartitionCount_mod_four {n : ℕ} (hn : 1 ≤ n) :
    oddOverpartitionCount n % 4 =
      if IsSquare n ∨ (2 ∣ n ∧ IsSquare (n / 2)) then 2 else 0 := by
  let A₁ : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
    if m = 0 then 0 else ((oddOverpartitionCount m / 2 : ℕ) : ℤ)
  let B : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
    if m = 0 then 0 else if 2 ∣ m ∧ IsSquare (m / 2) then (-1 : ℤ) ^ (m / 2) else 0
  let C : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else if IsSquare m then 1 else 0
  have hA : oddOverpartitionSeries ℤ = 1 + 2 * A₁ := by
    ext m; rw [coeff_oddOverpartitionSeries, map_add, PowerSeries.coeff_one, coeff_two_mul_int,
      PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hmul : 2 * (oddOverpartitionCount m / 2) = oddOverpartitionCount m :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp
          (even_oddOverpartitionCount_of_pos (Nat.pos_of_ne_zero hm0)))
      simp only [hm0, ↓reduceIte, zero_add]; exact_mod_cast hmul.symm
  have hB : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) = 1 + 2 * B := by
    ext m; rw [map_add, PowerSeries.coeff_one, coeff_two_mul_int, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show (0 : ℕ) = 2 * 0 by rfl, PowerSeries.coeff_expand_mul]
      simp [PowerSeries.coeff_rescale]
    · simp only [hm0, ↓reduceIte, zero_add]
      by_cases h2 : 2 ∣ m
      · obtain ⟨q, rfl⟩ := h2; have hq0 : q ≠ 0 := by omega
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale,
          PowerSeries.coeff_ramanujanPhi_eq_ite_isSquare]
        simp only [hq0, ↓reduceIte, dvd_mul_right, true_and, show 2 * q / 2 = q by omega]
        split_ifs <;> ring
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]; simp [h2]
  have hC : ramanujanPhi ℤ = 1 + 2 * C := by
    ext m; rw [PowerSeries.coeff_ramanujanPhi_eq_ite_isSquare, map_add, PowerSeries.coeff_one,
      coeff_two_mul_int, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp only [hm0, ↓reduceIte, zero_add]; split_ifs <;> simp
  have hid := oddOverpartitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi ℤ
  rw [hA, hB, hC] at hid
  have hdiff : (2 : ℤ⟦X⟧) * (A₁ + B + 2 * (A₁ * B)) = 2 * C := by
    calc (2 : ℤ⟦X⟧) * (A₁ + B + 2 * (A₁ * B)) = (1 + 2 * A₁) * (1 + 2 * B) - 1 := by ring
      _ = (1 + 2 * C) - 1 := by rw [hid]
      _ = 2 * C := by ring
  have h2cancel : A₁ + B + 2 * (A₁ * B) = C := by
    ext m; have hm := congrArg (PowerSeries.coeff m) hdiff
    rw [coeff_two_mul_int, coeff_two_mul_int] at hm; exact mul_left_cancel₀ (by decide) hm
  have hcoeff := congrArg (PowerSeries.coeff n) h2cancel
  simp only [map_add, coeff_two_mul_int] at hcoeff
  have hn0 : n ≠ 0 := by omega
  have hA_coeff : (2 * A₁.coeff n : ℤ) = (oddOverpartitionCount n : ℤ) := by
    have hm := congrArg (PowerSeries.coeff n) hA
    rw [coeff_oddOverpartitionSeries, map_add, PowerSeries.coeff_one, coeff_two_mul_int] at hm
    simpa [hn0] using hm.symm
  have hmod : (oddOverpartitionCount n : ℤ) % 4 = (2 * C.coeff n - 2 * B.coeff n) % 4 := by
    rw [← hA_coeff, show 2 * A₁.coeff n =
      (2 * C.coeff n - 2 * B.coeff n) + 4 * (-((A₁ * B).coeff n)) by linarith]; omega
  have hz : (oddOverpartitionCount n : ℤ) % 4 =
      if IsSquare n ∨ (2 ∣ n ∧ IsSquare (n / 2)) then 2 else 0 := by
    rw [hmod, show C.coeff n = if IsSquare n then 1 else 0 by simp [C, hn0],
      show B.coeff n = if 2 ∣ n ∧ IsSquare (n / 2) then (-1 : ℤ) ^ (n / 2) else 0 by
        simp [B, hn0]]
    by_cases hsq : IsSquare n
    · have hnot : ¬ (2 ∣ n ∧ IsSquare (n / 2)) := fun h2 ↦
        not_isSquare_and_two_dvd_isSquare_half_of_pos hn ⟨hsq, h2⟩
      simp [hsq, hnot]
    · by_cases h2 : 2 ∣ n ∧ IsSquare (n / 2)
      · simp only [hsq, ↓reduceIte, h2, mul_zero, zero_sub]
        rcases Nat.even_or_odd (n / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, (show Even (k + k) from ⟨k, rfl⟩).neg_one_pow]; simp
        · rw [hk, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow]; simp
      · simp [hsq, h2]
  exact_mod_cast hz

/-- **Hirschhorn–Sellers modulo-4 congruence criterion**: for every `n ≥ 1`,
`oddOverpartitionCount n ≡ 0 [MOD 4]` if and only if `n` is neither a square nor twice a square.
-/
theorem oddOverpartitionCount_mod_four_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    oddOverpartitionCount n ≡ 0 [MOD 4] ↔ ¬ IsSquare n ∧ ¬ (2 ∣ n ∧ IsSquare (n / 2)) := by
  rw [Nat.ModEq, Nat.zero_mod, oddOverpartitionCount_mod_four hn]
  by_cases h : IsSquare n ∨ (2 ∣ n ∧ IsSquare (n / 2))
  · simp only [h, ↓reduceIte, OfNat.ofNat_ne_zero, false_iff, not_and]
    exact fun hnsq h2 ↦ h.elim hnsq fun ⟨ha, hb⟩ ↦ h2 ha hb
  · simp only [h, ↓reduceIte, true_iff]; rwa [not_or] at h

end HirschhornSellers

end Nat.Partition
