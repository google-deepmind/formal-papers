module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Minimal

import PaperLib.Combinatorics.Additive.PartitionRank.DiagonalRank
import PaperLib.Combinatorics.Additive.PartitionRank.TriangularRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases

/-!
# Multi-Indexed Tensor Slice Rank and Sawin–Tao's Functional Maximal-Support Lemma

This module bridges multi-indexed tensor slice rank (`IsTensorSliceAt`, `IsTensorSlice`,
`HasTensorSliceRankLe`, `tensorSliceRank`) and Sawin–Tao's functional maximal-support covering
bound to the canonical carrier `PaperLib.Function.HasSliceRankLe` / `PaperLib.Function.sliceRank`
over arbitrary dependent multi-indexed tensors `T : (∀ i : ι, A i) → K`:

1. **Multi-Indexed Coordinate Slices and Slice Rank**:
   - `IsTensorSliceAt j S` and `IsTensorSlice S`: aliases of `PaperLib.Function.IsModeSlice` and
     `PaperLib.Function.IsSlice` (`isTensorSliceAt_def`, `isTensorSliceAt_zero`,
     `isTensorSliceAt_smul`, `isTensorSliceAt_iff_exists_indep`, `isTensorSlice_def`,
     `isTensorSlice_iff`, `isTensorSlice_zero`).
   - `HasTensorSliceRankLe T r` and `tensorSliceRank T`: aliases of
     `PaperLib.Function.HasSliceRankLe` and `PaperLib.Function.sliceRank`
     (`hasTensorSliceRankLe_def`, `HasTensorSliceRankLe.mono`, `hasTensorSliceRankLe_zero_iff`,
     `hasTensorSliceRankLe_add`, `hasTensorSliceRankLe_iff_exists_coordCounts`,
     `hasTensorSliceRankLe_card_of_index`, `hasTensorSliceRankLe_card`,
     `hasTensorSliceRankLe_finThree_iff`, `tensorSliceRank_def`,
     `hasTensorSliceRankLe_tensorSliceRank`, `tensorSliceRank_le_iff`, `le_tensorSliceRank_iff`,
     `tensorSliceRank_le_card`, `tensorSliceRank_zero`, `tensorSliceRank_eq_zero_iff`,
     `tensorSliceRank_pos_iff`, `tensorSliceRank_eq_one_of_isTensorSlice`,
     `tensorSliceRank_add_le`, `tensorSliceRank_finThree_eq`,
     `hasTensorSliceRankLe_comp_coordEquiv`, `tensorSliceRank_comp_coordEquiv`).
2. **Tensor Support and Sawin–Tao's Functional Maximal-Support Lemma**:
   - `tensorSupport T` and `maxTensorSupport T`: nonzero support and product-order maximal support
     of `T` (`tensorSupport_def`, `mem_tensorSupport`, `maxTensorSupport_def`,
     `mem_maxTensorSupport`, `mem_maxTensorSupport_iff_maximal`,
     `maxTensorSupport_subset_tensorSupport`).
   - `HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
     `exists_cover_maxTensorSupport_le_tensorSliceRank`, `coverMaxTensorSupportCardSet_nonempty`,
     `sInf_cover_maxTensorSupport_le_tensorSliceRank`: deduced from
     `PaperLib.Function.exists_cover_sum_card_image_le_sliceRank`.
3. **Diagonal Tensor Slice Rank and Sharpness Witnesses**:
   - `HasTensorSliceRankLe.diag_card_le` and `tensorSliceRank_diag_eq_card`: deduced from
     `PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card`.
   - `tensorSliceRank_diag_finThree_eq_two` and `tensorSliceRank_diag_finOne_sharp`: concrete
     non-vacuity and sharpness witnesses.

## Main declarations

* `IsTensorSliceAt`, `isTensorSliceAt_def`, `isTensorSliceAt_zero`, `isTensorSliceAt_smul`,
  `isTensorSliceAt_iff_exists_indep`
* `IsTensorSlice`, `isTensorSlice_def`, `isTensorSlice_iff`, `isTensorSlice_zero`
* `HasTensorSliceRankLe`, `hasTensorSliceRankLe_def`, `HasTensorSliceRankLe.mono`,
  `hasTensorSliceRankLe_zero_iff`, `hasTensorSliceRankLe_add`,
  `hasTensorSliceRankLe_iff_exists_coordCounts`, `hasTensorSliceRankLe_card_of_index`,
  `hasTensorSliceRankLe_card`, `hasTensorSliceRankLe_finThree_iff`,
  `hasTensorSliceRankLe_comp_coordEquiv`
* `tensorSliceRank`, `tensorSliceRank_def`, `hasTensorSliceRankLe_tensorSliceRank`,
  `tensorSliceRank_le_iff`, `le_tensorSliceRank_iff`, `tensorSliceRank_le_card`,
  `tensorSliceRank_zero`, `tensorSliceRank_eq_zero_iff`, `tensorSliceRank_pos_iff`,
  `tensorSliceRank_eq_one_of_isTensorSlice`, `tensorSliceRank_add_le`,
  `tensorSliceRank_finThree_eq`, `tensorSliceRank_comp_coordEquiv`
* `tensorSupport`, `tensorSupport_def`, `mem_tensorSupport`, `maxTensorSupport`,
  `maxTensorSupport_def`, `mem_maxTensorSupport`, `mem_maxTensorSupport_iff_maximal`,
  `maxTensorSupport_subset_tensorSupport`
* `HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
  `exists_cover_maxTensorSupport_le_tensorSliceRank`, `coverMaxTensorSupportCardSet_nonempty`,
  `sInf_cover_maxTensorSupport_le_tensorSliceRank`
* `HasTensorSliceRankLe.diag_card_le`, `tensorSliceRank_diag_eq_card`
* `tensorSliceRank_diag_finThree_eq_two`, `tensorSliceRank_diag_finOne_sharp`

## Source correspondence

* Tao and Sawin (2016), *Notes on the "slice rank" of tensors*
  (`HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
  `sInf_cover_maxTensorSupport_le_tensorSliceRank`, `tensorSliceRank_diag_eq_card`).

## References

* Omran Ahmadi, Hassan Norouzi, *On the Slice Rank of Tensors in P-Echelon Form*,
  arXiv:2607.19168 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Multi-Indexed Coordinate Slices and Slice Rank -/

section TensorSlices

variable {ι : Type*} {A : ι → Type*} {K : Type*}

/-- A multi-indexed tensor `S : (∀ i : ι, A i) → K` is a *coordinate slice at `j : ι`* if it
factors as `S x = f (x j) * g (fun i : {i // i ≠ j} ↦ x i.1)`. -/
@[expose]
def IsTensorSliceAt [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) : Prop :=
  PaperLib.Function.IsModeSlice j S

/-- Definitional characterization of `IsTensorSliceAt`. -/
theorem isTensorSliceAt_def [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) :
    IsTensorSliceAt j S ↔
      ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.val) → K),
        ∀ x : ∀ i : ι, A i, S x = f (x j) * g (fun i ↦ x i.val) :=
  Iff.rfl

/-- The zero tensor is a coordinate slice at every index `j : ι`. -/
theorem isTensorSliceAt_zero [CommSemiring K] (j : ι) :
    IsTensorSliceAt j (0 : (∀ i : ι, A i) → K) :=
  ⟨0, 0, fun x ↦ by simp⟩

/-- Scalar multiples of coordinate slices at `j` remain coordinate slices at `j`. -/
theorem isTensorSliceAt_smul [CommSemiring K] {j : ι} {S : (∀ i : ι, A i) → K}
    (c : K) (hS : IsTensorSliceAt j S) : IsTensorSliceAt j (c • S) := by
  rcases hS with ⟨f, g, hfg⟩
  exact ⟨c • f, g, fun x ↦ by simp [hfg x, smul_eq_mul, mul_assoc]⟩

/-- A tensor `S` is a coordinate slice at `j` if and only if it factors as `f (x j) * g x` where
`g` is independent of the `j`-th coordinate. -/
theorem isTensorSliceAt_iff_exists_indep [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) :
    IsTensorSliceAt j S ↔
      ∃ (f : A j → K) (g : (∀ i : ι, A i) → K),
        (∀ x y : ∀ i : ι, A i, (∀ i, i ≠ j → x i = y i) → g x = g y) ∧
        ∀ x : ∀ i : ι, A i, S x = f (x j) * g x := by
  classical
  constructor
  · rintro ⟨f, g, hfg⟩
    refine ⟨f, (fun x ↦ g (fun i ↦ x i.val)), fun x y hxy ↦ ?_, hfg⟩
    exact congrArg g (funext fun i ↦ hxy i.val i.property)
  · rintro ⟨f, g, hg, hfg⟩
    by_cases hAj : Nonempty (A j)
    · obtain ⟨a₀⟩ := hAj
      refine ⟨f, (fun u ↦ g (fun i ↦ if hi : i = j then hi ▸ a₀ else u ⟨i, hi⟩)), fun x ↦ ?_⟩
      rw [hfg x]
      congr 1
      refine hg x _ fun i hi ↦ ?_
      simp [hi]
    · refine ⟨f, 0, fun x ↦ False.elim (hAj ⟨x j⟩)⟩

/-- A multi-indexed tensor `S : (∀ i : ι, A i) → K` is a *tensor slice* if it is a coordinate slice
at some index `j : ι`. -/
@[expose]
def IsTensorSlice [CommSemiring K] (S : (∀ i : ι, A i) → K) : Prop :=
  PaperLib.Function.IsSlice S

/-- Definitional equality unfolding `IsTensorSlice`. -/
theorem isTensorSlice_def [CommSemiring K] (S : (∀ i : ι, A i) → K) :
    IsTensorSlice S = (∃ j : ι, IsTensorSliceAt j S) :=
  rfl

/-- Existential characterization of `IsTensorSlice`. -/
@[simp]
theorem isTensorSlice_iff [CommSemiring K] (S : (∀ i : ι, A i) → K) :
    IsTensorSlice S ↔ ∃ j : ι, IsTensorSliceAt j S :=
  Iff.rfl

/-- Over a nonempty index type `ι`, the zero tensor is a tensor slice. -/
theorem isTensorSlice_zero [CommSemiring K] [Nonempty ι] :
    IsTensorSlice (0 : (∀ i : ι, A i) → K) :=
  ⟨Classical.arbitrary ι, isTensorSliceAt_zero _⟩

/-- A multi-indexed tensor `T : (∀ i : ι, A i) → K` has *slice rank at most `r`* if it is a sum
of `k ≤ r` tensor slices. -/
@[expose]
def HasTensorSliceRankLe [CommSemiring K] (T : (∀ i : ι, A i) → K) (r : ℕ) : Prop :=
  PaperLib.Function.HasSliceRankLe T r

/-- Definitional characterization of `HasTensorSliceRankLe`. -/
theorem hasTensorSliceRankLe_def [CommSemiring K] (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔
      ∃ (k : ℕ), k ≤ r ∧ ∃ (S : Fin k → (∀ i : ι, A i) → K),
        (∀ m : Fin k, IsTensorSlice (S m)) ∧ ∀ x : ∀ i : ι, A i, T x = ∑ m : Fin k, S m x := by
  constructor
  · rintro ⟨k, S, hkr, hS, rfl⟩
    exact ⟨k, hkr, S, hS, fun x ↦ by simp⟩
  · rintro ⟨k, hkr, S, hS, hT⟩
    exact ⟨k, S, hkr, hS, funext fun x ↦ by simpa using hT x⟩

/-- Slice-rank upper bounds are monotone in `r`. -/
theorem HasTensorSliceRankLe.mono [CommSemiring K] {T : (∀ i : ι, A i) → K} {r s : ℕ}
    (h : HasTensorSliceRankLe T r) (hrs : r ≤ s) : HasTensorSliceRankLe T s :=
  PaperLib.Function.HasSliceRankLe.mono h hrs

/-- A tensor has slice rank at most `0` if and only if it is identically zero. -/
@[simp]
theorem hasTensorSliceRankLe_zero_iff [CommSemiring K] (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T 0 ↔ T = 0 :=
  PaperLib.Function.hasSliceRankLe_zero_iff

/-- Slice rank is subadditive under tensor addition. -/
theorem hasTensorSliceRankLe_add [CommSemiring K] {T₁ T₂ : (∀ i : ι, A i) → K} {r₁ r₂ : ℕ}
    (h₁ : HasTensorSliceRankLe T₁ r₁) (h₂ : HasTensorSliceRankLe T₂ r₂) :
    HasTensorSliceRankLe (T₁ + T₂) (r₁ + r₂) :=
  PaperLib.Function.HasSliceRankLe.add h₁ h₂

private lemma sliceAt_cast {ι : Type*} {A : ι → Type*} {K : Type*} [CommSemiring K]
    {j j' : ι} (h : j' = j) (S : (∀ i : ι, A i) → K) (hS : IsTensorSliceAt j' S) :
    ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.val) → K),
      ∀ x : ∀ i : ι, A i, S x = f (x j) * g (fun i ↦ x i.val) := by
  subst h
  exact hS

/-- Over a finite index type `ι`, `HasTensorSliceRankLe T r` is equivalent to partitioning the
slice count into coordinate counts `c : ι → ℕ` summing to at most `r`. -/
theorem hasTensorSliceRankLe_iff_exists_coordCounts [CommSemiring K] [Fintype ι]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔
      ∃ (c : ι → ℕ), (∑ j : ι, c j) ≤ r ∧
        ∃ (f : ∀ j : ι, Fin (c j) → A j → K)
          (g : ∀ j : ι, Fin (c j) → (∀ i : {i : ι // i ≠ j}, A i.val) → K),
          ∀ x : ∀ i : ι, A i,
            T x = ∑ j : ι, ∑ m : Fin (c j), f j m (x j) * g j m (fun i ↦ x i.val) := by
  classical
  rw [hasTensorSliceRankLe_def]
  constructor
  · rintro ⟨k, hkr, S, hS, hT⟩
    choose coord hcoord using hS
    let fiber : ι → Finset (Fin k) := fun j ↦ Finset.univ.filter fun m : Fin k ↦ coord m = j
    let c : ι → ℕ := fun j ↦ (fiber j).card
    have heqFiber : ∀ j : ι, {m : Fin k // coord m = j} ≃ Fin (c j) := fun j ↦
      (Equiv.subtypeEquivRight fun m ↦ by simp [fiber]).trans (Finset.equivFin (fiber j))
    let e : (Σ j : ι, Fin (c j)) ≃ Fin k :=
      (Equiv.sigmaCongrRight fun j ↦ (heqFiber j).symm).trans (Equiv.sigmaFiberEquiv coord)
    have hcoord_e : ∀ (j : ι) (m : Fin (c j)), coord (e ⟨j, m⟩) = j := fun j m ↦
      ((heqFiber j).symm m).property
    have hsum_c : (∑ j : ι, c j) = k := by
      have hcard := Fintype.card_congr e
      simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard
    have hslice : ∀ (j : ι) (m : Fin (c j)),
        ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.val) → K),
          ∀ x : ∀ i : ι, A i, S (e ⟨j, m⟩) x = f (x j) * g (fun i ↦ x i.val) :=
      fun j m ↦ sliceAt_cast (hcoord_e j m) (S (e ⟨j, m⟩)) (hcoord (e ⟨j, m⟩))
    choose f g hfg using hslice
    refine ⟨c, hsum_c ▸ hkr, f, g, fun x ↦ ?_⟩
    rw [hT x, ← Fintype.sum_equiv e (fun p ↦ S (e p) x) (fun m ↦ S m x) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ hfg j m x
  · rintro ⟨c, hcr, f, g, hT⟩
    let k : ℕ := ∑ j : ι, c j
    have hcard : Fintype.card (Σ j : ι, Fin (c j)) = Fintype.card (Fin k) := by
      simp [k]
    let e : (Σ j : ι, Fin (c j)) ≃ Fin k := Fintype.equivOfCardEq hcard
    let S : Fin k → (∀ i : ι, A i) → K := fun m x ↦
      f (e.symm m).1 (e.symm m).2 (x (e.symm m).1) *
        g (e.symm m).1 (e.symm m).2 (fun i ↦ x i.val)
    refine ⟨k, hcr, S, fun m ↦ ⟨(e.symm m).1, f (e.symm m).1 (e.symm m).2,
      g (e.symm m).1 (e.symm m).2, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    rw [hT x, ← Fintype.sum_equiv e (fun p ↦ S (e p) x) (fun m ↦ S m x) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [S]
    rw [e.symm_apply_apply]

/-- Every multi-indexed tensor `T` over finite coordinate types has slice rank at most
`Fintype.card (A j₀)` for any index `j₀ : ι`. -/
theorem hasTensorSliceRankLe_card_of_index [CommSemiring K] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (j₀ : ι) :
    HasTensorSliceRankLe T (Fintype.card (A j₀)) := by
  classical
  rw [hasTensorSliceRankLe_def]
  let k : ℕ := Fintype.card (A j₀)
  let e : Fin k ≃ A j₀ := (Fintype.equivFin (A j₀)).symm
  let S : Fin k → (∀ i : ι, A i) → K := fun m x ↦
    (if x j₀ = e m then (1 : K) else 0) *
      T (fun i ↦ if hi : i = j₀ then hi ▸ e m else x i)
  refine ⟨k, le_rfl, S, fun m ↦ ⟨j₀, (fun a ↦ if a = e m then 1 else 0),
    (fun u ↦ T (fun i ↦ if hi : i = j₀ then hi ▸ e m else u ⟨i, hi⟩)), fun x ↦ ?_⟩,
    fun x ↦ ?_⟩
  · simp only [S]
  · let m₀ : Fin k := e.symm (x j₀)
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : e m₀ = x j₀ := e.apply_symm_apply (x j₀)
      have hx_eq : (fun i : ι ↦ if hi : i = j₀ then hi ▸ e m₀ else x i) = x := by
        ext i
        split_ifs with hi
        · subst hi
          exact hm₀
        · rfl
      have h1 : (if x j₀ = e m₀ then (1 : K) else 0) = 1 := ite_eq_left hm₀.symm
      dsimp only [S]
      rw [hx_eq, h1, one_mul]
    · intro m _ hm
      have hne : x j₀ ≠ e m := fun h ↦ hm (by rw [← e.symm_apply_apply m, ← h])
      have h0 : (if x j₀ = e m then (1 : K) else 0) = 0 := ite_eq_right hne
      dsimp only [S]
      rw [h0, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m₀) hm

/-- Every multi-indexed tensor `T` over a nonempty index type and finite coordinate types has
slice rank at most `Fintype.card (A (Classical.arbitrary ι))`. -/
theorem hasTensorSliceRankLe_card [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T (Fintype.card (A (Classical.arbitrary ι))) :=
  hasTensorSliceRankLe_card_of_index T (Classical.arbitrary ι)

/-- On `Fin 3 → I`, multi-indexed slice rank `HasTensorSliceRankLe T r` is equivalent to
three-tensor slice rank `HasSliceRankLe (fun x y z ↦ T ![x, y, z]) r`. -/
theorem hasTensorSliceRankLe_finThree_iff {I K : Type*} [CommSemiring K]
    (T : (Fin 3 → I) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔ HasSliceRankLe (fun x y z ↦ T ![x, y, z]) r := by
  rw [hasTensorSliceRankLe_iff_exists_coordCounts, hasSliceRankLe_def]
  constructor
  · rintro ⟨c, hcr, f, g, hT⟩
    refine ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three] using hcr,
      f 0, (fun a y z ↦ g 0 a fun i ↦ if i.val = 1 then y else z),
      f 1, (fun b x z ↦ g 1 b fun i ↦ if i.val = 0 then x else z),
      f 2, (fun d x y ↦ g 2 d fun i ↦ if i.val = 0 then x else y),
      fun x y z ↦ ?_⟩
    have h0 : (fun i : {i : Fin 3 // i ≠ 0} ↦ ![x, y, z] i.val) =
        fun i ↦ if i.val = 1 then y else z := by
      ext ⟨i, hi⟩
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · rfl
    have h1 : (fun i : {i : Fin 3 // i ≠ 1} ↦ ![x, y, z] i.val) =
        fun i ↦ if i.val = 0 then x else z := by
      ext ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · rfl
    have h2 : (fun i : {i : Fin 3 // i ≠ 2} ↦ ![x, y, z] i.val) =
        fun i ↦ if i.val = 0 then x else y := by
      ext ⟨i, hi⟩
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    simpa [Fin.sum_univ_three, h0, h1, h2] using hT ![x, y, z]
  · rintro ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    let c : Fin 3 → ℕ := ![r₁, r₂, r₃]
    let f : ∀ j : Fin 3, Fin (c j) → I → K := fun j m ↦
      if hj0 : j = 0 then f₁ (m.cast (by simp [c, hj0]))
      else if hj1 : j = 1 then f₂ (m.cast (by simp [c, hj1]))
      else f₃ (m.cast (by
        have hj2 : j = 2 := by omega
        simp [c, hj2]))
    let g : ∀ j : Fin 3, Fin (c j) → (∀ i : {i : Fin 3 // i ≠ j}, I) → K := fun j m u ↦
      if hj0 : j = 0 then
        g₁ (m.cast (by simp [c, hj0])) (u ⟨1, by simp [hj0]⟩) (u ⟨2, by simp [hj0]⟩)
      else if hj1 : j = 1 then
        g₂ (m.cast (by simp [c, hj1])) (u ⟨0, by simp [hj1]⟩) (u ⟨2, by simp [hj1]⟩)
      else
        have hj2 : j = 2 := by omega
        g₃ (m.cast (by simp [c, hj2])) (u ⟨0, by simp [hj2]⟩) (u ⟨1, by simp [hj2]⟩)
    refine ⟨c, by simpa [c, Fin.sum_univ_three] using hsum, f, g, fun x ↦ ?_⟩
    have hx : x = ![x 0, x 1, x 2] := by
      ext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    rw [hT (x 0) (x 1) (x 2), Fin.sum_univ_three]
    simp [c, f, g]
    rfl

/-- **Multi-Indexed Tensor Slice Rank**: for `T : (∀ i : ι, A i) → K` over a commutative semiring
`K`, nonempty index type `ι`, and finite coordinate types `A i`, the minimum `r : ℕ` such that
`HasTensorSliceRankLe T r`. -/
noncomputable def tensorSliceRank [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) : ℕ :=
  min (PaperLib.Function.sliceRank T) (Fintype.card (A (Classical.arbitrary ι)))

private theorem tensorSliceRank_eq_sliceRank [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T = PaperLib.Function.sliceRank T :=
  Nat.min_eq_left (PaperLib.Function.HasSliceRankLe.sliceRank_le (hasTensorSliceRankLe_card T))

/-- Definitional expansion of `tensorSliceRank`. -/
theorem tensorSliceRank_def [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T =
      @Nat.find _ (Classical.decPred _)
        ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩ := by
  classical
  have hex : ∃ n, HasTensorSliceRankLe T n :=
    ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩
  have hex_mem : {r : ℕ | PaperLib.Function.HasSliceRankLe T r}.Nonempty := hex
  rw [tensorSliceRank_eq_sliceRank, PaperLib.Function.sliceRank_def]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (@Nat.find_spec _ (Classical.decPred _) hex)
  · exact @Nat.find_min' _ (Classical.decPred _) hex _ (Nat.sInf_mem hex_mem)

/-- Every finite multi-indexed tensor admits a slice decomposition of size `tensorSliceRank T`. -/
theorem hasTensorSliceRankLe_tensorSliceRank [CommSemiring K] [Nonempty ι]
    [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T (tensorSliceRank T) := by
  rw [tensorSliceRank_eq_sliceRank, PaperLib.Function.sliceRank_def]
  exact Nat.sInf_mem (s := {r : ℕ | PaperLib.Function.HasSliceRankLe T r})
    ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩

/-- Slice-rank upper bound characterization via `tensorSliceRank`. -/
@[simp, grind =]
theorem tensorSliceRank_le_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    tensorSliceRank T ≤ r ↔ HasTensorSliceRankLe T r :=
  ⟨fun hle ↦ (hasTensorSliceRankLe_tensorSliceRank T).mono hle,
    fun hr ↦ (PaperLib.Function.HasSliceRankLe.sliceRank_le hr).trans' (Nat.min_le_left _ _)⟩

/-- Lower bound characterization of `tensorSliceRank`. -/
theorem le_tensorSliceRank_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    r ≤ tensorSliceRank T ↔ ∀ s < r, ¬ HasTensorSliceRankLe T s := by
  classical
  simpa only [tensorSliceRank_def] using
    @Nat.le_find_iff (HasTensorSliceRankLe T) (Classical.decPred _)
      ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩ r

/-- The tensor slice rank of `T` is at most `Fintype.card (A (Classical.arbitrary ι))`. -/
theorem tensorSliceRank_le_card [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T ≤ Fintype.card (A (Classical.arbitrary ι)) :=
  (tensorSliceRank_le_iff T _).mpr (hasTensorSliceRankLe_card T)

/-- The zero tensor has slice rank `0`. -/
@[simp]
theorem tensorSliceRank_zero [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)] :
    tensorSliceRank (0 : (∀ i : ι, A i) → K) = 0 := by
  rw [tensorSliceRank_eq_sliceRank, PaperLib.Function.sliceRank_zero]

/-- A tensor has slice rank `0` if and only if it is identically zero. -/
theorem tensorSliceRank_eq_zero_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorSliceRank_le_iff, hasTensorSliceRankLe_zero_iff]

/-- A tensor has positive slice rank if and only if it is nonzero. -/
theorem tensorSliceRank_pos_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    0 < tensorSliceRank T ↔ T ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, tensorSliceRank_eq_zero_iff]

/-- Every nonzero tensor slice has slice rank `1`. -/
theorem tensorSliceRank_eq_one_of_isTensorSlice [CommSemiring K] [Nonempty ι]
    [∀ i, Fintype (A i)] {S : (∀ i : ι, A i) → K} (hS : IsTensorSlice S) (hne : S ≠ 0) :
    tensorSliceRank S = 1 := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_def]
    exact ⟨1, le_rfl, fun _ ↦ S, fun _ ↦ hS, fun x ↦ by simp⟩
  · exact (tensorSliceRank_pos_iff S).mpr hne

/-- Subadditivity of `tensorSliceRank`. -/
theorem tensorSliceRank_add_le [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T₁ T₂ : (∀ i : ι, A i) → K) :
    tensorSliceRank (T₁ + T₂) ≤ tensorSliceRank T₁ + tensorSliceRank T₂ :=
  (tensorSliceRank_le_iff _ _).mpr
    (hasTensorSliceRankLe_add (hasTensorSliceRankLe_tensorSliceRank T₁)
      (hasTensorSliceRankLe_tensorSliceRank T₂))

/-- On `Fin 3 → I`, `tensorSliceRank T` coincides with `sliceRank (fun x y z ↦ T ![x, y, z])`. -/
theorem tensorSliceRank_finThree_eq {I K : Type*} [CommSemiring K] [Fintype I]
    (T : (Fin 3 → I) → K) :
    tensorSliceRank T = sliceRank (fun x y z ↦ T ![x, y, z]) := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_finThree_iff]
    exact hasSliceRankLe_sliceRank _
  · rw [sliceRank_le_iff, ← hasTensorSliceRankLe_finThree_iff]
    exact hasTensorSliceRankLe_tensorSliceRank T

/-- Precomposing each coordinate with a bijection preserves slice-rank upper bounds. -/
theorem hasTensorSliceRankLe_comp_coordEquiv {ι : Type*} {A B : ι → Type*} {K : Type*}
    [CommSemiring K] (φ : ∀ i : ι, B i ≃ A i) (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) r ↔
      HasTensorSliceRankLe T r := by
  constructor
  · intro h
    have h' := PaperLib.Function.HasSliceRankLe.comp h (fun i ↦ (φ i).symm)
    simpa [HasTensorSliceRankLe] using h'
  · intro h
    exact PaperLib.Function.HasSliceRankLe.comp h (fun i ↦ φ i)

/-- Precomposing each coordinate with a bijection preserves `tensorSliceRank`. -/
theorem tensorSliceRank_comp_coordEquiv {ι : Type*} {A B : ι → Type*} {K : Type*}
    [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (φ : ∀ i : ι, B i ≃ A i) (T : (∀ i : ι, A i) → K) :
    tensorSliceRank (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) = tensorSliceRank T := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_comp_coordEquiv]
    exact hasTensorSliceRankLe_tensorSliceRank T
  · rw [tensorSliceRank_le_iff, ← hasTensorSliceRankLe_comp_coordEquiv φ]
    exact hasTensorSliceRankLe_tensorSliceRank _

end TensorSlices

/-! ### 2. Tensor Support and Sawin–Tao's Functional Maximal-Support Lemma -/

section SawinTao

/-- The support of a finite multi-indexed tensor `T`, consisting of all tuples `x` with
`T x ≠ 0`. -/
@[expose]
noncomputable def tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    Finset (∀ i : ι, A i) := by
  classical
  exact Finset.univ.filter fun x ↦ T x ≠ 0

/-- Definitional expansion of `tensorSupport`. -/
theorem tensorSupport_def {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    tensorSupport T = by classical exact Finset.univ.filter fun x ↦ T x ≠ 0 :=
  rfl

/-- Membership characterization of `tensorSupport`. -/
@[simp, grind =]
theorem mem_tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K)
    (x : ∀ i : ι, A i) :
    x ∈ tensorSupport T ↔ T x ≠ 0 := by
  classical
  simp [tensorSupport]

/-- The maximal support of a finite multi-indexed tensor `T`, consisting of the maximal elements
of `tensorSupport T` with respect to the coordinatewise product order. -/
@[expose]
noncomputable def maxTensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    Finset (∀ i : ι, A i) := by
  classical
  exact (tensorSupport T).filter fun x ↦ ∀ y ∈ tensorSupport T, x ≤ y → y ≤ x

/-- Definitional expansion of `maxTensorSupport`. -/
theorem maxTensorSupport_def {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    maxTensorSupport T =
      by classical exact (tensorSupport T).filter fun x ↦ ∀ y ∈ tensorSupport T, x ≤ y → y ≤ x :=
  rfl

/-- Membership characterization of `maxTensorSupport` for partially ordered coordinate types. -/
@[simp, grind =]
theorem mem_maxTensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, PartialOrder (A i)]
    (T : (∀ i : ι, A i) → K) (x : ∀ i : ι, A i) :
    x ∈ maxTensorSupport T ↔ T x ≠ 0 ∧ ∀ y : ∀ i : ι, A i, T y ≠ 0 → x ≤ y → y = x := by
  classical
  rw [maxTensorSupport_def, Finset.mem_filter, mem_tensorSupport]
  simp only [mem_tensorSupport]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦
    ⟨fun h hxy ↦ le_antisymm (h hxy) hxy, fun h hxy ↦ (h hxy).le⟩

/-- Membership in `maxTensorSupport T` is equivalent to `Maximal (· ∈ tensorSupport T) x`. -/
theorem mem_maxTensorSupport_iff_maximal {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) (x : ∀ i : ι, A i) :
    x ∈ maxTensorSupport T ↔ Maximal (· ∈ tensorSupport T) x := by
  classical
  rw [maxTensorSupport_def, Finset.mem_filter]
  rfl

/-- The maximal support of `T` is a subset of `tensorSupport T`. -/
theorem maxTensorSupport_subset_tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    maxTensorSupport T ⊆ tensorSupport T := by
  classical
  rw [maxTensorSupport_def]
  exact Finset.filter_subset _ _

/-- **Sawin–Tao Functional Maximal-Support Lemma**: if `T : (∀ i : ι, A i) → K` over a field `K`
and finite linearly ordered coordinate domains `A i` has slice rank at most `r`, then
`maxTensorSupport T` can be covered by coordinate subsets `C j` (`j : ι`) whose `j`-th coordinate
projections have total cardinality at most `r`. -/
theorem HasTensorSliceRankLe.exists_cover_maxTensorSupport
    {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] {T : (∀ i : ι, A i) → K} {r : ℕ}
    (hr : HasTensorSliceRankLe T r) :
    ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      ∑ j : ι, ((C j).image (fun x ↦ x j)).card ≤ r := by
  classical
  by_cases hι : Nonempty ι
  · let _ : ∀ i, Finite (A i) := fun i ↦ inferInstance
    obtain ⟨Γ, hΓ_cov, hΓ_card⟩ := PaperLib.Function.exists_cover_sum_card_image_le_sliceRank T
    refine ⟨Γ, ?_, hΓ_card.trans (PaperLib.Function.HasSliceRankLe.sliceRank_le hr)⟩
    ext x
    rw [Finset.mem_biUnion, mem_maxTensorSupport]
    simp only [Finset.mem_univ, true_and, ← hΓ_cov, PaperLib.Function.mem_maximalSupport_iff]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rcases hr with ⟨m, S, _, hS, hT⟩
    have hm0 : m = 0 := by
      by_contra hm
      obtain ⟨i, _⟩ := hS ⟨0, Nat.pos_of_ne_zero hm⟩
      exact IsEmpty.false i
    subst hm0
    have hT0 : T = 0 := by simpa using hT
    refine ⟨fun _ ↦ ∅, ?_, by simp⟩
    ext x
    simp [hT0]

/-- Sawin–Tao maximal-support covering bound in terms of `tensorSliceRank T`. -/
theorem exists_cover_maxTensorSupport_le_tensorSliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] (T : (∀ i : ι, A i) → K) :
    ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      ∑ j : ι, ((C j).image (fun x ↦ x j)).card ≤ tensorSliceRank T :=
  (hasTensorSliceRankLe_tensorSliceRank T).exists_cover_maxTensorSupport

/-- The set of coordinate-projection cover cardinalities of `maxTensorSupport T` is nonempty
whenever `ι` is nonempty. -/
theorem coverMaxTensorSupportCardSet_nonempty
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Preorder (A i)] [∀ i, DecidableEq (A i)]
    {K : Type*} [Zero K] (T : (∀ i : ι, A i) → K) :
    ({n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card}).Nonempty := by
  classical
  let j₀ : ι := Classical.arbitrary ι
  let C : ι → Finset (∀ i : ι, A i) := fun j ↦ if j = j₀ then maxTensorSupport T else ∅
  refine ⟨∑ j : ι, ((C j).image (fun x ↦ x j)).card, C, ?_, rfl⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hj0
    · exact hj
    · exact absurd hj (Finset.notMem_empty x)
  · intro hx
    exact ⟨j₀, by simp [hx]⟩

/-- The minimum total coordinate-projection cardinality of a cover of `maxTensorSupport T` is at
most `tensorSliceRank T`. -/
theorem sInf_cover_maxTensorSupport_le_tensorSliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] (T : (∀ i : ι, A i) → K) :
    sInf {n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card} ≤ tensorSliceRank T := by
  obtain ⟨C, hU, hcard⟩ := exists_cover_maxTensorSupport_le_tensorSliceRank T
  have hmem : (∑ j : ι, ((C j).image (fun x ↦ x j)).card) ∈
      {n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
        Finset.univ.biUnion C = maxTensorSupport T ∧
        n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card} :=
    ⟨C, hU, rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

end SawinTao

/-! ### 3. Diagonal Tensor Slice Rank and Sharpness Witnesses -/

section DiagonalAndWitnesses

/-- Over any field `K` and finite index type `ι` with `2 ≤ Fintype.card ι`, any diagonal tensor
`T : (ι → B) → K` (`T (fun _ ↦ b) ≠ 0` and `T x ≠ 0 → ∀ i j, x i = x j`) has slice-rank lower
bound `Fintype.card B ≤ r`. -/
theorem HasTensorSliceRankLe.diag_card_le {ι B K : Type*} [Field K] [Fintype ι]
    [Fintype B] (hι : 2 ≤ Fintype.card ι) {T : (ι → B) → K}
    (hdiag : ∀ b : B, T (fun _ ↦ b) ≠ 0)
    (hoff : ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j)
    {r : ℕ} (hr : HasTensorSliceRankLe T r) :
    Fintype.card B ≤ r :=
  (PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card hι ⟨hdiag, hoff⟩).symm.trans_le
    (PaperLib.Function.HasSliceRankLe.sliceRank_le hr)

/-- Over any field `K` and finite index type `ι` with `2 ≤ Fintype.card ι`, any diagonal tensor
`T : (ι → B) → K` has `tensorSliceRank T = Fintype.card B`. -/
theorem tensorSliceRank_diag_eq_card {ι B K : Type*} [Field K] [Fintype ι] [Fintype B]
    (hι : 2 ≤ Fintype.card ι) {T : (ι → B) → K}
    (hdiag : ∀ b : B, T (fun _ ↦ b) ≠ 0)
    (hoff : ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j) :
    let instNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    tensorSliceRank T = Fintype.card B := by
  intro instNonempty
  rw [tensorSliceRank_eq_sliceRank]
  exact PaperLib.Function.IsDiagonalTensor.sliceRank_eq_card hι ⟨hdiag, hoff⟩

/-- Non-vacuity witness for `tensorSliceRank_diag_eq_card`: the diagonal `3`-tensor on `Fin 2`
over `ZMod 3` has `tensorSliceRank = 2`. -/
theorem tensorSliceRank_diag_finThree_eq_two :
    tensorSliceRank
      (fun x : Fin 3 → Fin 2 ↦ if x 0 = x 1 ∧ x 1 = x 2 then (1 : ZMod 3) else 0) = 2 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Fintype.card_fin] using tensorSliceRank_diag_eq_card
    (ι := Fin 3) (B := Fin 2) (K := ZMod 3) (by decide)
    (fun b ↦ by simp)
    (fun x hne i j ↦ by
      split_ifs at hne with h
      · fin_cases i <;> fin_cases j <;> simp_all
      · exact absurd rfl hne)

/-- Sharpness witness for the `2 ≤ Fintype.card ι` hypothesis in `tensorSliceRank_diag_eq_card`:
on `ι = Fin 1` and `B = Fin 2` over `ℚ`, the diagonal tensor satisfies both diagonal conditions
yet has `tensorSliceRank T = 1 < 2 = Fintype.card (Fin 2)`. -/
theorem tensorSliceRank_diag_finOne_sharp :
    ∃ T : (Fin 1 → Fin 2) → ℚ,
      (∀ b : Fin 2, T (fun _ ↦ b) ≠ 0) ∧
      (∀ x : Fin 1 → Fin 2, T x ≠ 0 → ∀ i j : Fin 1, x i = x j) ∧
      tensorSliceRank T = 1 ∧
      tensorSliceRank T < Fintype.card (Fin 2) := by
  let T : (Fin 1 → Fin 2) → ℚ := fun x ↦ if ∀ i j : Fin 1, x i = x j then 1 else 0
  have hT_one : ∀ x : Fin 1 → Fin 2, T x = 1 := fun x ↦ by simp [T]
  have hslice : IsTensorSlice T :=
    ⟨0, (fun _ ↦ 1), (fun _ ↦ 1), fun x ↦ by simp [hT_one x]⟩
  have hne : T ≠ 0 := fun h ↦ by
    have h0 := congrFun h (fun _ ↦ 0)
    simp [hT_one] at h0
  have hrank : tensorSliceRank T = 1 := tensorSliceRank_eq_one_of_isTensorSlice hslice hne
  refine ⟨T, fun b ↦ by simp [hT_one], fun x _ i j ↦ congrArg x (Subsingleton.elim i j), hrank, ?_⟩
  rw [hrank, Fintype.card_fin]
  omega

/-- Sharp equality witness for `sInf_cover_maxTensorSupport_le_tensorSliceRank`: on `Fin 2 → Fin 2`
over `ℚ`, the anti-diagonal tensor `fun x ↦ if x 0 ≠ x 1 then 1 else 0` has maximal support
`{![0, 1], ![1, 0]}`, minimum coordinate-projection cover size `2`, and `tensorSliceRank = 2`. -/
private theorem sInf_cover_maxTensorSupport_witness :
    let T : (Fin 2 → Fin 2) → ℚ := fun x ↦ if x 0 ≠ x 1 then 1 else 0
    sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} = 2 ∧
    tensorSliceRank T = 2 := by
  intro T
  let x01 : Fin 2 → Fin 2 := ![0, 1]
  let x10 : Fin 2 → Fin 2 := ![1, 0]
  have hx01_max : x01 ∈ maxTensorSupport T := (mem_maxTensorSupport T x01).mpr (by decide)
  have hx10_max : x10 ∈ maxTensorSupport T := (mem_maxTensorSupport T x10).mpr (by decide)
  have hge_two : ∀ n ∈ {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card}, 2 ≤ n := by
    rintro n ⟨C, hU, rfl⟩
    have h1 : x01 ∈ Finset.univ.biUnion C := by rw [hU]; exact hx01_max
    have h2 : x10 ∈ Finset.univ.biUnion C := by rw [hU]; exact hx10_max
    obtain ⟨j1, _, hj1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j2, _, hj2⟩ := Finset.mem_biUnion.mp h2
    rw [Fin.sum_univ_two]
    fin_cases j1 <;> fin_cases j2
    · have h0_mem : (0 : Fin 2) ∈ (C 0).image (fun x ↦ x 0) :=
        Finset.mem_image.mpr ⟨x01, hj1, rfl⟩
      have h1_mem : (1 : Fin 2) ∈ (C 0).image (fun x ↦ x 0) :=
        Finset.mem_image.mpr ⟨x10, hj2, rfl⟩
      have hcard0 : 2 ≤ ((C 0).image (fun x ↦ x 0)).card := by
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ (C 0).image (fun x ↦ x 0) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact le_trans (by decide) (Finset.card_le_card hsub)
      omega
    · have hc0 : 1 ≤ ((C 0).image (fun x ↦ x 0)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨x01, hj1, rfl⟩⟩
      have hc1 : 1 ≤ ((C 1).image (fun x ↦ x 1)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨x10, hj2, rfl⟩⟩
      omega
    · have hc0 : 1 ≤ ((C 0).image (fun x ↦ x 0)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨x10, hj2, rfl⟩⟩
      have hc1 : 1 ≤ ((C 1).image (fun x ↦ x 1)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨x01, hj1, rfl⟩⟩
      omega
    · have h1_mem : (1 : Fin 2) ∈ (C 1).image (fun x ↦ x 1) :=
        Finset.mem_image.mpr ⟨x01, hj1, rfl⟩
      have h0_mem : (0 : Fin 2) ∈ (C 1).image (fun x ↦ x 1) :=
        Finset.mem_image.mpr ⟨x10, hj2, rfl⟩
      have hcard1 : 2 ≤ ((C 1).image (fun x ↦ x 1)).card := by
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ (C 1).image (fun x ↦ x 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact le_trans (by decide) (Finset.card_le_card hsub)
      omega
  have hrank_le : tensorSliceRank T ≤ 2 := by
    rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_def]
    let S₀ : (Fin 2 → Fin 2) → ℚ := fun x ↦
      (if x 0 = 0 then 1 else 0) * (if x 1 = 1 then 1 else 0)
    let S₁ : (Fin 2 → Fin 2) → ℚ := fun x ↦
      (if x 0 = 1 then 1 else 0) * (if x 1 = 0 then 1 else 0)
    refine ⟨2, le_rfl, ![S₀, S₁], fun m ↦ ?_, fun x ↦ ?_⟩
    · fin_cases m
      · exact ⟨0, (fun a ↦ if a = 0 then 1 else 0),
          (fun u ↦ if u ⟨1, by decide⟩ = 1 then 1 else 0), fun _ ↦ rfl⟩
      · exact ⟨0, (fun a ↦ if a = 1 then 1 else 0),
          (fun u ↦ if u ⟨1, by decide⟩ = 0 then 1 else 0), fun _ ↦ rfl⟩
    · have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
        simp [T, S₀, S₁, Fin.sum_univ_two, h0, h1]
  have hsInf_le : sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} ≤ tensorSliceRank T :=
    sInf_cover_maxTensorSupport_le_tensorSliceRank T
  have hle_sInf : 2 ≤ sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} :=
    le_csInf (coverMaxTensorSupportCardSet_nonempty T) hge_two
  omega

end DiagonalAndWitnesses

end
