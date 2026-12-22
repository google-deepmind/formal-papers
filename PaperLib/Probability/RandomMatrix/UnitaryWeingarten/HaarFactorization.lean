/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.ComplexReflection
public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.ComplexSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Haar Factorization on `U(n)` via Complex Reflections and Virtual Isometries

This module proves the Bourgade–Najnudel–Nikeghbali Haar factorization on the unitary group
`unitaryGroup (Fin (n + 1)) ℂ`: under the measurable equivalence `Matrix.reflectionBlockEquiv`
`(x, V) ↦ reflectionUnitary x * unitaryBlockDiagOne V` from `S^{2n+1} × U(n)` to `U(n + 1)`, the
product of the uniform complex sphere measure and the normalized Haar probability measure on
`U(n)` pushes forward to the normalized Haar probability measure on `U(n + 1)`.

Iterating this one-step decomposition gives the virtual isometry product representation
`Matrix.virtualIsometryProd` of Haar measure on `U(n)` as the pushforward of the product of
independent uniform sphere measures on `∏_{k=0}^{n-1} S^{2k+1}`, together with the last-column
truncation property.

## Main declarations

* `ProbabilityTheory.map_reflectionBlockEquiv_uniformSphereMeasure_prod_haarProb`:
  `reflectionBlockEquiv` pushes `uniformSphereMeasure × haarProb U(n)` forward to
  `haarProb U(n + 1)`.
* `ProbabilityTheory.measurePreserving_reflectionBlockEquiv`: `MeasurePreserving` form.
* `ProbabilityTheory.integral_unitaryGroup_haarProb_eq_integral_integral`: Fubini integral
  splitting over `S^{2n+1}` and `U(n)`.
* `Matrix.blockEmbed`, `Matrix.virtualIsometryProd`,
  `Matrix.virtualIsometryProd_eq_list_prod`: top-left unitary block embedding and the iterated
  reflection product `R̃_n * ... * R̃_1`.
* `ProbabilityTheory.sphereProdMeasure`,
  `ProbabilityTheory.map_virtualIsometryProd_sphereProdMeasure`,
  `Matrix.virtualIsometryProd_col_eq_tail`: product sphere measure pushes forward to
  `haarProb U(n)`, with the last `n - k` columns determined by `R̃_n * ... * R̃_{k+1}`.

## References

* Benoît Collins, Sho Matsumoto, *Weingarten Calculus with Virtual Isometries*, arXiv:2510.21186
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Matrix

section BlockEmbed

/-- Top-left block embedding `M_k(ℂ) → M_n(ℂ)` for `k ≤ n`, placing `A` in the top-left
`k × k` block and `1` along the remaining diagonal entries. -/
def blockEmbedMat {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < k then
      if hj : j.val < k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

@[simp]
theorem blockEmbedMat_apply_lt_lt {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    {i j : Fin n} (hi : i.val < k) (hj : j.val < k) :
    blockEmbedMat A i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp [blockEmbedMat, hi, hj]

theorem blockEmbedMat_apply_castLE {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) :
    blockEmbedMat A (Fin.castLE hk i) (Fin.castLE hk j) = A i j := by
  simp [blockEmbedMat, i.isLt, j.isLt]

@[simp]
theorem blockEmbedMat_apply_ge {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    {i j : Fin n} (hi : k ≤ i.val) :
    blockEmbedMat A i j = if i = j then 1 else 0 := by
  have hnot : ¬i.val < k := Nat.not_lt.mpr hi
  simp [blockEmbedMat, hnot]

@[simp]
theorem blockEmbedMat_apply_lt_ge {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    {i j : Fin n} (hi : i.val < k) (hj : k ≤ j.val) :
    blockEmbedMat A i j = 0 := by
  have hnot : ¬j.val < k := Nat.not_lt.mpr hj
  simp [blockEmbedMat, hi, hnot]

@[simp]
theorem blockEmbedMat_one {k n : ℕ} :
    blockEmbedMat (n := n) (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext i j
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · simp [blockEmbedMat, hi, hj, Matrix.one_apply, Fin.ext_iff]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [blockEmbedMat, hi, hj, Matrix.one_apply, hne]
  · simp [blockEmbedMat, hi, Matrix.one_apply]

theorem blockEmbedMat_mul {k n : ℕ} (hk : k ≤ n) (A B : Matrix (Fin k) (Fin k) ℂ) :
    blockEmbedMat (n := n) (A * B) = blockEmbedMat (n := n) A * blockEmbedMat (n := n) B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · rw [blockEmbedMat_apply_lt_lt (A * B) hi hj, Matrix.mul_apply]
      have hcongr :
          ∑ l : Fin n, blockEmbedMat (n := n) A i l * blockEmbedMat (n := n) B l j =
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < k),
              blockEmbedMat (n := n) A i l * blockEmbedMat (n := n) B l j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_).symm
        have hlge : k ≤ l.val := Nat.not_lt.mp (by simpa using hl)
        rw [blockEmbedMat_apply_lt_ge A hi hlge, zero_mul]
      rw [hcongr]
      refine Finset.sum_bij (fun (l : Fin k) _ ↦ Fin.castLE hk l)
        (fun (l : Fin k) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun a _ b _ hab ↦ Fin.castLE_injective hk hab)
        (fun l hl ↦
          ⟨(⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin k), Finset.mem_univ _, Fin.ext rfl⟩)
        fun l _ ↦ ?_
      simp [blockEmbedMat, hi, hj, l.isLt]
    · have hjge : k ≤ j.val := Nat.not_lt.mp hj
      rw [blockEmbedMat_apply_lt_ge (A * B) hi hjge]
      refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
      by_cases hl : l.val < k
      · rw [blockEmbedMat_apply_lt_ge B hl hjge, mul_zero]
      · rw [blockEmbedMat_apply_lt_ge A hi (Nat.not_lt.mp hl), zero_mul]
  · have hige : k ≤ i.val := Nat.not_lt.mp hi
    rw [blockEmbedMat_apply_ge (A * B) hige]
    have hterm : ∀ l : Fin n,
        blockEmbedMat (n := n) A i l * blockEmbedMat (n := n) B l j =
          if i = l then blockEmbedMat (n := n) B i j else 0 := fun l ↦ by
      rw [blockEmbedMat_apply_ge A hige]
      by_cases h : i = l <;> simp [h]
    simp [hterm, blockEmbedMat_apply_ge B hige]

theorem blockEmbedMat_conjTranspose {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    (blockEmbedMat (n := n) A)ᴴ = blockEmbedMat (n := n) Aᴴ := by
  ext i j
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simp [blockEmbedMat, hi, hj]
  · have hjge : k ≤ j.val := Nat.not_lt.mp hj
    have hne : j ≠ i := by rintro rfl; omega
    simp [blockEmbedMat, hi, hj, hne]
  · have hige : k ≤ i.val := Nat.not_lt.mp hi
    have hne : j ≠ i := by rintro rfl; omega
    simp [blockEmbedMat, hi, hj, hne.symm]
  · simp only [Matrix.conjTranspose_apply, blockEmbedMat, Matrix.of_apply, hi, ↓reduceDIte, hj]
    by_cases h : i = j <;> simp [h, eq_comm]

theorem blockEmbedMat_mem_unitaryGroup {k n : ℕ} (hk : k ≤ n) {U : Matrix (Fin k) (Fin k) ℂ}
    (hU : U ∈ unitaryGroup (Fin k) ℂ) :
    blockEmbedMat (n := n) U ∈ unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  have hstar : star (blockEmbedMat (n := n) U) = blockEmbedMat (n := n) (star U) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, blockEmbedMat_conjTranspose]
  rw [hstar, ← blockEmbedMat_mul hk, hU, blockEmbedMat_one]

/-- Top-left block monoid embedding `U(k) →* U(n)` for `k ≤ n`. -/
def blockEmbed {k n : ℕ} (hk : k ≤ n) : unitaryGroup (Fin k) ℂ →* unitaryGroup (Fin n) ℂ where
  toFun U := ⟨blockEmbedMat (n := n) U.val, blockEmbedMat_mem_unitaryGroup hk U.property⟩
  map_one' := Subtype.ext blockEmbedMat_one
  map_mul' U V := Subtype.ext (blockEmbedMat_mul hk U.val V.val)

@[simp]
theorem coe_blockEmbed {k n : ℕ} (hk : k ≤ n) (U : unitaryGroup (Fin k) ℂ) :
    (blockEmbed hk U : Matrix (Fin n) (Fin n) ℂ) = blockEmbedMat (n := n) U.val :=
  rfl

@[simp]
theorem blockEmbed_refl {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    blockEmbed le_rfl U = U := by
  ext i j
  simp

theorem blockEmbed_succ {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    blockEmbed (Nat.le_succ n) U = unitaryBlockDiagOne U := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [blockEmbedMat]
    | cast j => simp [blockEmbedMat, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [blockEmbedMat, i.isLt]
    | cast j => simp [blockEmbedMat, i.isLt, j.isLt]

theorem blockEmbed_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (U : unitaryGroup (Fin k) ℂ) :
    blockEmbed hmn (blockEmbed hkm U) = blockEmbed (hkm.trans hmn) U := by
  ext i j
  by_cases hi : i.val < k
  · have him : i.val < m := lt_of_lt_of_le hi hkm
    by_cases hj : j.val < k
    · have hjm : j.val < m := lt_of_lt_of_le hj hkm
      simp [blockEmbedMat, hi, hj, him, hjm]
    · by_cases hjm : j.val < m
      · simp [blockEmbedMat, hi, hj, him, hjm]
      · simp [blockEmbedMat, hi, hj, him, hjm]
  · by_cases him : i.val < m
    · by_cases hjm : j.val < m
      · simp [blockEmbedMat, hi, him, hjm, Fin.ext_iff]
      · have hne_ij : i ≠ j := fun h ↦ hjm (h ▸ him)
        simp [blockEmbedMat, hi, him, hjm, hne_ij]
    · simp [blockEmbedMat, hi, him]

@[fun_prop]
theorem continuous_blockEmbed {k n : ℕ} (hk : k ≤ n) :
    Continuous (blockEmbed hk) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j ↦ ?_
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · have hfn : (fun U : unitaryGroup (Fin k) ℂ ↦ blockEmbedMat (n := n) U.val i j) =
          fun U ↦ U.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ :=
        funext fun U ↦ blockEmbedMat_apply_lt_lt U.val hi hj
      rw [hfn]
      exact Continuous.matrix_elem continuous_subtypeVal
        (⟨i.val, hi⟩ : Fin k) (⟨j.val, hj⟩ : Fin k)
    · have hfn : (fun U : unitaryGroup (Fin k) ℂ ↦ blockEmbedMat (n := n) U.val i j) = 0 :=
        funext fun U ↦ blockEmbedMat_apply_lt_ge U.val hi (Nat.not_lt.mp hj)
      rw [hfn]
      exact continuous_const
  · have hfn : (fun U : unitaryGroup (Fin k) ℂ ↦ blockEmbedMat (n := n) U.val i j) =
        fun _ ↦ if i = j then 1 else 0 :=
      funext fun U ↦ blockEmbedMat_apply_ge U.val (Nat.not_lt.mp hi)
    rw [hfn]
    exact continuous_const

@[fun_prop]
theorem measurable_blockEmbed {k n : ℕ} (hk : k ≤ n) :
    Measurable (blockEmbed hk) :=
  (continuous_blockEmbed hk).measurable

end BlockEmbed

section VirtualIsometryProd

/-- Transport a unit sphere vector along an equality of dimensions. -/
def sphereCast {m n : ℕ} (h : m = n) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  fun x ↦ h ▸ x

@[simp]
theorem sphereCast_rfl {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    sphereCast rfl x = x :=
  rfl

@[fun_prop]
theorem measurable_sphereCast {m n : ℕ} (h : m = n) :
    Measurable (sphereCast h) := by
  subst h
  exact measurable_id

/-- Iterated reflection product `R̃_n * R̃_{n-1} * ... * R̃_1 ∈ U(n)` built recursively from
independent complex unit sphere vectors `x k ∈ S^{2k+1}` (`0 ≤ k < n`). -/
def virtualIsometryProd :
    ∀ n : ℕ, (∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) →
      unitaryGroup (Fin n) ℂ
  | 0, _ => 1
  | n + 1, x =>
    reflectionUnitary (sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n))) *
      unitaryBlockDiagOne (virtualIsometryProd n fun k ↦ x k.castSucc)

@[simp]
theorem virtualIsometryProd_zero
    (x : ∀ k : Fin 0, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    virtualIsometryProd 0 x = 1 :=
  rfl

theorem virtualIsometryProd_succ {n : ℕ}
    (x : ∀ k : Fin (n + 1), Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    virtualIsometryProd (n + 1) x =
      reflectionUnitary (sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n))) *
        unitaryBlockDiagOne (virtualIsometryProd n fun k ↦ x k.castSucc) :=
  rfl

@[fun_prop]
theorem measurable_virtualIsometryProd :
    ∀ n : ℕ, Measurable (virtualIsometryProd n)
  | 0 => measurable_const
  | n + 1 => by
    have hlast : Measurable fun x : ∀ k : Fin (n + 1),
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 ↦
        reflectionUnitary (sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n))) :=
      measurable_reflectionUnitary.comp
        ((measurable_sphereCast _).comp (measurable_pi_apply (Fin.last n)))
    have hrest : Measurable fun x : ∀ k : Fin (n + 1),
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 ↦
        unitaryBlockDiagOne (virtualIsometryProd n fun k ↦ x k.castSucc) := by
      have hsub : Measurable fun x : ∀ k : Fin (n + 1),
          Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 ↦
          (fun k : Fin n ↦ x k.castSucc) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
      exact measurable_unitaryBlockDiagOne.comp ((measurable_virtualIsometryProd n).comp hsub)
    have hmul : Measurable fun q : unitaryGroup (Fin (n + 1)) ℂ × unitaryGroup (Fin (n + 1)) ℂ ↦
        q.1 * q.2 :=
      Measurable.subtype_mk
        ((measurable_subtypeVal.comp measurable_fst).mul
          (measurable_subtypeVal.comp measurable_snd))
    have hfun : virtualIsometryProd (n + 1) = fun x ↦
        reflectionUnitary (sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n))) *
          unitaryBlockDiagOne (virtualIsometryProd n fun k ↦ x k.castSucc) :=
      funext fun x ↦ virtualIsometryProd_succ x
    rw [hfun]
    exact hmul.comp (hlast.prodMk hrest)

private theorem list_finRange_succ_append (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_finRange] at hi1
    by_cases h : i < n
    · have h1 : i < ((List.finRange n).map Fin.castSucc).length := by simpa using h
      rw [List.getElem_append_left h1]
      simp
    · have hi_eq : i = n := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      ext
      simp

/-- Embedding of `reflectionUnitary (x k)` from `U(k + 1)` into `U(n)`. -/
def virtualIsometryFactor {n : ℕ}
    (x : ∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (k : Fin n) : unitaryGroup (Fin n) ℂ :=
  blockEmbed k.isLt (reflectionUnitary (x k))

/-- `virtualIsometryProd n x` equals the descending product `R̃_n * ... * R̃_1`, where
`R̃_k = virtualIsometryFactor x k`. -/
theorem virtualIsometryProd_eq_list_prod :
    ∀ (n : ℕ) (x : ∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1),
      virtualIsometryProd n x =
        ((List.finRange n).reverse.map (virtualIsometryFactor x)).prod
  | 0, x => by simp
  | n + 1, x => by
    rw [virtualIsometryProd_succ, virtualIsometryProd_eq_list_prod n (fun k ↦ x k.castSucc),
      list_finRange_succ_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons]
    have hlast : virtualIsometryFactor x (Fin.last n) =
        reflectionUnitary (sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n))) := by
      dsimp only [virtualIsometryFactor, sphereCast]
      have hval : (Fin.last n).val = n := Fin.val_last n
      have hstep : ∀ (m : ℕ) (hm : m = n) (hm' : m + 1 ≤ n + 1)
          (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1),
          blockEmbed hm' (reflectionUnitary v) =
            reflectionUnitary ((congrArg (· + 1) hm) ▸ v) := by
        intro m hm hm' v
        subst hm
        exact blockEmbed_refl (reflectionUnitary v)
      exact hstep (Fin.last n).val hval (Fin.last n).isLt (x (Fin.last n))
    have hmap : unitaryBlockDiagOne
        (((List.finRange n).reverse.map (virtualIsometryFactor fun k ↦ x k.castSucc)).prod) =
        (((List.finRange n).map Fin.castSucc).reverse.map (virtualIsometryFactor x)).prod := by
      rw [← blockEmbed_succ, map_list_prod]
      simp only [List.map_reverse, List.map_map]
      congr 2
      refine List.map_congr_left fun k _ ↦ ?_
      exact blockEmbed_trans k.isLt (Nat.le_succ n) (reflectionUnitary (x k.castSucc))
    rw [hlast, hmap]

/-- Truncated descending product of the top `n - k` reflections `R̃_n * ... * R̃_{k+1}`. -/
def virtualIsometryTail {n : ℕ} (k : ℕ)
    (x : ∀ j : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (j + 1))) 1) :
    unitaryGroup (Fin n) ℂ :=
  (((List.finRange n).drop k).reverse.map (virtualIsometryFactor x)).prod

private theorem list_finRange_take_eq_map {k n : ℕ} (hk : k ≤ n) :
    (List.finRange n).take k = (List.finRange k).map (Fin.castLE hk) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    simp

/-- For any `k ≤ n`, `virtualIsometryProd n x` factors as
`virtualIsometryTail k x * blockEmbed hk (virtualIsometryProd k (fun j ↦ x (Fin.castLE hk j)))`. -/
theorem virtualIsometryProd_eq_tail_mul_head {n k : ℕ} (hk : k ≤ n)
    (x : ∀ j : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (j + 1))) 1) :
    virtualIsometryProd n x =
      virtualIsometryTail k x *
        blockEmbed hk (virtualIsometryProd k fun j ↦ x (Fin.castLE hk j)) := by
  rw [virtualIsometryProd_eq_list_prod n x, virtualIsometryProd_eq_list_prod k,
    virtualIsometryTail]
  have htake : List.finRange n =
      (List.finRange k).map (Fin.castLE hk) ++ (List.finRange n).drop k := by
    rw [← list_finRange_take_eq_map hk, List.take_append_drop]
  conv_lhs => rw [htake, List.reverse_append, List.map_append, List.prod_append]
  congr 1
  rw [map_list_prod]
  simp only [List.map_reverse, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  exact (blockEmbed_trans j.isLt hk (reflectionUnitary (x (Fin.castLE hk j)))).symm

/-- Multiplying on the right by `blockEmbed hk V` preserves all columns `j` with `k ≤ j.1`. -/
theorem mul_blockEmbed_apply_ge {k n : ℕ} (hk : k ≤ n) (A : unitaryGroup (Fin n) ℂ)
    (V : unitaryGroup (Fin k) ℂ) (i : Fin n) {j : Fin n} (hj : k ≤ j.val) :
    ((A * blockEmbed hk V : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      (A : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [Submonoid.coe_mul, Matrix.mul_apply, coe_blockEmbed]
  have hterm : ∀ l : Fin n,
      (A : Matrix (Fin n) (Fin n) ℂ) i l * blockEmbedMat (n := n) V.val l j =
        if l = j then (A : Matrix (Fin n) (Fin n) ℂ) i j else 0 := fun l ↦ by
    by_cases hl : l.val < k
    · have hne : l ≠ j := fun h ↦ by omega
      simp [blockEmbedMat_apply_lt_ge V.val hl hj, hne]
    · have hlge : k ≤ l.val := Nat.not_lt.mp hl
      rw [blockEmbedMat_apply_ge V.val hlge]
      by_cases hlj : l = j <;> simp [hlj]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  simp

/-- For `k ≤ n`, the columns `j` with `k ≤ j.1` of `virtualIsometryProd n x` depend only on
`virtualIsometryTail k x` (`R̃_n * ... * R̃_{k+1}`). -/
theorem virtualIsometryProd_col_eq_tail {n k : ℕ} (hk : k ≤ n)
    (x : ∀ j : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (j + 1))) 1)
    (i : Fin n) {j : Fin n} (hj : k ≤ j.val) :
    (virtualIsometryProd n x : Matrix (Fin n) (Fin n) ℂ) i j =
      (virtualIsometryTail k x : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [virtualIsometryProd_eq_tail_mul_head hk x]
  exact mul_blockEmbed_apply_ge hk _ _ i hj

end VirtualIsometryProd

end Matrix

namespace ProbabilityTheory

section BNNFactorization

private lemma measurable_unitary_smul_sphere {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) :
    Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv W • x := by
  refine Continuous.measurable (continuous_induced_rng.2 ?_)
  have hfn :
      (Subtype.val ∘ fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv W • x) =
        fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv W
            (x : EuclideanSpace ℂ (Fin n)) := by
    ext x i
    rw [Function.comp_apply, LinearIsometryEquiv.coe_smul_unitSphere]
  rw [hfn]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv W).continuous.comp continuous_subtypeVal

/-- Left multiplication by `W ∈ U(n + 1)` acts on the product `S^{2n+1} × U(n)` as the skew map
`(x, V) ↦ (W • x, neretinProj (W * reflectionUnitary x) * V)`. -/
private def skewLeftAction {n : ℕ} (W : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × Matrix.unitaryGroup (Fin n) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × Matrix.unitaryGroup (Fin n) ℂ :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv W • p.1,
    Matrix.neretinProj (W * Matrix.reflectionUnitary p.1) * p.2)

@[fun_prop]
private lemma measurable_skewLeftAction {n : ℕ} (W : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    Measurable (skewLeftAction W) := by
  have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
      Matrix.unitaryGroup (Fin n) ℂ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv W • p.1 :=
    (measurable_unitary_smul_sphere W).comp measurable_fst
  have hmul : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      W * Matrix.reflectionUnitary x := by
    refine Measurable.subtype_mk ?_
    exact measurable_const.mul (measurable_subtypeVal.comp Matrix.measurable_reflectionUnitary)
  have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
      Matrix.unitaryGroup (Fin n) ℂ ↦
      Matrix.neretinProj (W * Matrix.reflectionUnitary p.1) * p.2 := by
    have hm : Measurable fun q : Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
        q.1 * q.2 :=
      Measurable.subtype_mk
        ((measurable_subtypeVal.comp measurable_fst).mul
          (measurable_subtypeVal.comp measurable_snd))
    exact hm.comp
      ((Matrix.measurable_neretinProj.comp (hmul.comp measurable_fst)).prodMk measurable_snd)
  exact h1.prodMk h2

private lemma measurePreserving_skewLeftAction {n : ℕ} (W : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    MeasurePreserving (skewLeftAction W)
      ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)))
      ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))) := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))
  let ν : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
    TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  refine ⟨measurable_skewLeftAction W, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_skewLeftAction W) hA]
  have hpre : MeasurableSet (skewLeftAction W ⁻¹' A) :=
    hA.preimage (measurable_skewLeftAction W)
  rw [Measure.prod_apply hpre, Measure.prod_apply hA]
  have hinner : ∀ x,
      ν (Prod.mk x ⁻¹' (skewLeftAction W ⁻¹' A)) =
        ν (Prod.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv W • x) ⁻¹' A) := by
    intro x
    let K := Matrix.neretinProj (W * Matrix.reflectionUnitary x)
    have hset : Prod.mk x ⁻¹' (skewLeftAction W ⁻¹' A) =
        (K * ·) ⁻¹' (Prod.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv W • x) ⁻¹' A) := by
      ext V; rfl
    rw [hset]
    exact measure_preimage_mul ν K _
  have hrot : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv W • x :=
    measurable_unitary_smul_sphere W
  have hmeas_g : Measurable fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      ν (Prod.mk y ⁻¹' A) :=
    measurable_measure_prodMk_left hA
  calc
    ∫⁻ x, ν (Prod.mk x ⁻¹' (skewLeftAction W ⁻¹' A)) ∂σ
      = ∫⁻ x, ν (Prod.mk (Matrix.UnitaryGroup.toLinearIsometryEquiv W • x) ⁻¹' A) ∂σ :=
          lintegral_congr hinner
    _ = ∫⁻ y, ν (Prod.mk y ⁻¹' A) ∂(σ.map fun x ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv W • x) := by
          rw [lintegral_map hmeas_g hrot]
    _ = ∫⁻ y, ν (Prod.mk y ⁻¹' A) ∂σ := by
          rw [map_unitary_uniformSphereMeasure]

/-- **Bourgade–Najnudel–Nikeghbali Haar factorization**: under `Matrix.reflectionBlockEquiv`
`(x, V) ↦ reflectionUnitary x * unitaryBlockDiagOne V`, the product measure
`uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1))) × haarProb U(n)` pushes forward to the
normalized Haar probability measure on `U(n + 1)`. -/
theorem map_reflectionBlockEquiv_uniformSphereMeasure_prod_haarProb (n : ℕ) :
    ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))).map
        Matrix.reflectionBlockEquiv =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))
  let ν : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
    TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  let μ : Measure (Matrix.unitaryGroup (Fin (n + 1)) ℂ) :=
    (σ.prod ν).map Matrix.reflectionBlockEquiv
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff Matrix.reflectionBlockEquiv.measurable.aemeasurable).mpr
      inferInstance
  have hleft : μ.IsMulLeftInvariant := by
    refine ⟨fun W ↦ ?_⟩
    rw [Measure.map_map (measurable_const_mul W) Matrix.reflectionBlockEquiv.measurable]
    have hcomp : ((W * ·) ∘ Matrix.reflectionBlockEquiv) =
        Matrix.reflectionBlockEquiv ∘ skewLeftAction W := by
      ext ⟨x, V⟩ i j
      exact congrArg (fun M : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦ M.val i j)
        (Matrix.mul_reflectionBlockEquiv W x V)
    rw [hcomp,
      ← Measure.map_map Matrix.reflectionBlockEquiv.measurable (measurable_skewLeftAction W),
      (measurePreserving_skewLeftAction W).map_eq]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ)) (by simp)

/-- `Matrix.reflectionBlockEquiv` is measure-preserving from `σ_{n+1} ⊗ haarProb U(n)` to
`haarProb U(n + 1)`. -/
theorem measurePreserving_reflectionBlockEquiv (n : ℕ) :
    MeasurePreserving Matrix.reflectionBlockEquiv
      ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ)) :=
  ⟨Matrix.reflectionBlockEquiv.measurable,
    map_reflectionBlockEquiv_uniformSphereMeasure_prod_haarProb n⟩

/-- Fubini / BNN integral splitting for integrable functions on `U(n + 1)`:
`∫ U, f U ∂haarProb U(n + 1) =
  ∫ x, ∫ V, f (reflectionUnitary x * unitaryBlockDiagOne V) ∂haarProb U(n) ∂σ_{n+1}`. -/
theorem integral_unitaryGroup_haarProb_eq_integral_integral {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Matrix.unitaryGroup (Fin (n + 1)) ℂ → F}
    (hf : Integrable f (TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ))) :
    ∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ) =
      ∫ x, (∫ V, f (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1))) := by
  have hcomp : Integrable (f ∘ Matrix.reflectionBlockEquiv)
      ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))) :=
    (measurePreserving_reflectionBlockEquiv n).integrable_comp_emb
      Matrix.reflectionBlockEquiv.measurableEmbedding |>.mpr hf
  rw [← (measurePreserving_reflectionBlockEquiv n).integral_comp' f]
  exact integral_prod _ hcomp

end BNNFactorization

section IteratedProduct

/-- Product of independent uniform complex sphere measures `⨂_{k=0}^{n-1} σ_{k+1}` on
`∏ k : Fin n, S^{2k+1}`. -/
def sphereProdMeasure (n : ℕ) :
    Measure (∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
  Measure.pi fun k ↦ uniformSphereMeasure (EuclideanSpace ℂ (Fin (k + 1)))

instance isProbabilityMeasure_sphereProdMeasure (n : ℕ) :
    IsProbabilityMeasure (sphereProdMeasure n) := by
  rw [sphereProdMeasure]
  infer_instance

private def sphereCastEquiv {m n : ℕ} (h : m = n) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  subst h
  exact MeasurableEquiv.refl _

private lemma sphereCastEquiv_eq_sphereCast {m n : ℕ} (h : m = n)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    sphereCastEquiv h v = Matrix.sphereCast h v := by
  subst h
  rfl

private lemma measurePreserving_sphereCastEquiv {m n : ℕ} (h : m = n) :
    MeasurePreserving (sphereCastEquiv h)
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin m)))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  subst h
  exact MeasurePreserving.id _

private def piCastEquiv {n : ℕ} (g : Fin n → Fin (n + 1)) (hg : g = Fin.castSucc) :
    (∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin ((g k).val + 1))) 1) ≃ᵐ
      (∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k.val + 1))) 1) := by
  subst hg
  exact MeasurableEquiv.refl _

private lemma measurePreserving_piCastEquiv {n : ℕ} (g : Fin n → Fin (n + 1))
    (hg : g = Fin.castSucc) :
    MeasurePreserving (piCastEquiv g hg)
      (Measure.pi fun k : Fin n ↦ uniformSphereMeasure (EuclideanSpace ℂ (Fin ((g k).val + 1))))
      (sphereProdMeasure n) := by
  subst hg
  exact MeasurePreserving.id _

private lemma piCastEquiv_comp_apply {n : ℕ}
    (x : ∀ k : Fin (n + 1), Metric.sphere (0 : EuclideanSpace ℂ (Fin (k.val + 1))) 1)
    (g : Fin n → Fin (n + 1)) (hg : g = Fin.castSucc) :
    piCastEquiv g hg (fun k : Fin n ↦ x (g k)) = fun k : Fin n ↦ x k.castSucc := by
  subst hg
  rfl

/-- **Iterated BNN virtual isometry theorem**: pushing forward `sphereProdMeasure n` along
`Matrix.virtualIsometryProd n` yields the normalized Haar probability measure on `U(n)`. -/
theorem map_virtualIsometryProd_sphereProdMeasure :
    ∀ n : ℕ,
      (sphereProdMeasure n).map (Matrix.virtualIsometryProd n) =
        TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  | 0 => by
    have _ : Unique (Matrix.unitaryGroup (Fin 0) ℂ) :=
      ⟨⟨1⟩, fun U ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    have _ : IsProbabilityMeasure
        ((sphereProdMeasure 0).map (Matrix.virtualIsometryProd 0)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Matrix.measurable_virtualIsometryProd 0).aemeasurable).mpr inferInstance
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
        rw [Unique.eq_default y, ← Unique.eq_default x]; exact hx
      simp [huniv]
  | n + 1 => by
    let α : Fin (n + 1) → Type _ :=
      fun k ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin (k.val + 1))) 1
    let μk : ∀ k : Fin (n + 1), Measure (α k) :=
      fun k ↦ uniformSphereMeasure (EuclideanSpace ℂ (Fin (k.val + 1)))
    have : ∀ k : Fin (n + 1), IsProbabilityMeasure (μk k) := fun k ↦ inferInstance
    let e0 : (∀ k : Fin (n + 1), α k) ≃ᵐ
        α (Fin.last n) × (∀ k : Fin n, α ((Fin.last n).succAbove k)) :=
      MeasurableEquiv.piFinSuccAbove α (Fin.last n)
    have he0 : MeasurePreserving e0 (sphereProdMeasure (n + 1))
        ((μk (Fin.last n)).prod (Measure.pi fun k : Fin n ↦ μk ((Fin.last n).succAbove k))) :=
      measurePreserving_piFinSuccAbove μk (Fin.last n)
    let eCastSucc := piCastEquiv (Fin.last n).succAbove Fin.succAbove_last
    let eCast := sphereCastEquiv (congrArg (· + 1) (Fin.val_last n))
    let e : (∀ k : Fin (n + 1), α k) ≃ᵐ
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
          (∀ k : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
      e0.trans (eCast.prodCongr eCastSucc)
    have heCastSucc : MeasurePreserving eCastSucc
        (Measure.pi fun k : Fin n ↦ μk ((Fin.last n).succAbove k))
        (sphereProdMeasure n) :=
      measurePreserving_piCastEquiv (Fin.last n).succAbove Fin.succAbove_last
    have heCast : MeasurePreserving eCast (μk (Fin.last n))
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))) :=
      measurePreserving_sphereCastEquiv (congrArg (· + 1) (Fin.val_last n))
    have he : MeasurePreserving e (sphereProdMeasure (n + 1))
        ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod (sphereProdMeasure n)) :=
      he0.trans (heCast.prod heCastSucc)
    have hprod : MeasurePreserving
        (Prod.map id (Matrix.virtualIsometryProd n))
        ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod (sphereProdMeasure n))
        ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))).prod
          (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))) :=
      (MeasurePreserving.id _).prod
        ⟨Matrix.measurable_virtualIsometryProd n, map_virtualIsometryProd_sphereProdMeasure n⟩
    have hcomp : Matrix.virtualIsometryProd (n + 1) =
        Matrix.reflectionBlockEquiv ∘ (Prod.map id (Matrix.virtualIsometryProd n)) ∘ e := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, Matrix.virtualIsometryProd_succ,
        Matrix.reflectionBlockEquiv_apply]
      have he1 : (e x).1 = Matrix.sphereCast (congrArg (· + 1) (Fin.val_last n)) (x (Fin.last n)) :=
        sphereCastEquiv_eq_sphereCast _ _
      have he2 : (e x).2 = fun k : Fin n ↦ x k.castSucc :=
        piCastEquiv_comp_apply x (Fin.last n).succAbove Fin.succAbove_last
      rw [Prod.map_apply, id_eq, he1, he2]
    rw [hcomp, ← Measure.map_map Matrix.reflectionBlockEquiv.measurable
        ((measurable_id.prodMap (Matrix.measurable_virtualIsometryProd n)).comp e.measurable),
      ← Measure.map_map (measurable_id.prodMap (Matrix.measurable_virtualIsometryProd n))
        e.measurable,
      he.map_eq, hprod.map_eq, map_reflectionBlockEquiv_uniformSphereMeasure_prod_haarProb]

end IteratedProduct

end ProbabilityTheory

end
