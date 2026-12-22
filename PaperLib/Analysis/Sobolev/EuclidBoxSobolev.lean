module

public import PaperLib.Analysis.Calculus.FullSpaceDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Multi-Index Sobolev Balls on Axis-Aligned Euclidean Boxes

Develops open axis-aligned boxes (`openEuclidBox`) and topological/Lebesgue-measure bridges for
`euclidBox` (`PaperLib.Analysis.Calculus.FullSpaceDivergence`), multi-index coordinate partial
derivatives (`euclidCoordDeriv`, `euclidMultiIndexDeriv`), multi-index weak derivatives
(`HasMultiIndexWeakDerivOn`), and integer-order $W^{m,\infty}$ Sobolev balls (`MemSobolevBall`)
on `EuclideanSpace ℝ (Fin d)`, together with classical $C^m$ membership bridges and a $W^{2,\infty}$
piecewise-linear kink obstruction.

## Main declarations

* `MeasureTheory.openEuclidBox`, `MeasureTheory.openEuclidBox_isOpen`,
  `MeasureTheory.euclidBox_isClosed`, `MeasureTheory.isCompact_euclidBox`,
  `MeasureTheory.interior_euclidBox`, `MeasureTheory.closure_openEuclidBox`,
  `MeasureTheory.volume_euclidBox`, `MeasureTheory.volume_openEuclidBox`
* `MeasureTheory.euclidCoordDeriv`, `MeasureTheory.euclidMultiIndexDeriv`
* `MeasureTheory.HasMultiIndexWeakDerivOn`, `MeasureTheory.MemSobolevBall`
* `MeasureTheory.memSobolevBall_of_contDiff`, `MeasureTheory.memSobolevBall_of_contDiffOn`,
  `MeasureTheory.memSobolevBall_const`, `MeasureTheory.memSobolevBall_zero`
* `MeasureTheory.not_memSobolevBall_two_max_sub`

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Pointwise Topology
/-! ### 1. Closed and Open Axis-Aligned Boxes in Euclidean Space -/

section EuclidBox

/-- Open axis-aligned box $\prod_{i=1}^d (a_i, b_i)$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def openEuclidBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i ∈ Ioo (a i) (b i)}

lemma openEuclidBox_def {d : ℕ} (a b : Fin d → ℝ) :
    openEuclidBox a b = {x | ∀ i, x.ofLp i ∈ Ioo (a i) (b i)} := rfl

lemma mem_euclidBox {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ euclidBox a b ↔ ∀ i, x.ofLp i ∈ Icc (a i) (b i) :=
  Iff.rfl

@[simp, grind =] lemma mem_openEuclidBox {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ openEuclidBox a b ↔ ∀ i, x.ofLp i ∈ Ioo (a i) (b i) :=
  Iff.rfl

/-- Every open axis-aligned box is contained in the corresponding closed box. -/
lemma openEuclidBox_subset_euclidBox {d : ℕ} (a b : Fin d → ℝ) :
    openEuclidBox a b ⊆ euclidBox a b := fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

private def piHomeomorphEuclid (d : ℕ) : (EuclideanSpace ℝ (Fin d)) ≃ₜ (Fin d → ℝ) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).toHomeomorph

private lemma preimage_pi_Icc_euclidBox {d : ℕ} (a b : Fin d → ℝ) :
    (piHomeomorphEuclid d) ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i)) = euclidBox a b := by
  ext x; simp [piHomeomorphEuclid, Pi.le_def, forall_and]

private lemma preimage_pi_Ioo_openEuclidBox {d : ℕ} (a b : Fin d → ℝ) :
    (piHomeomorphEuclid d) ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) = openEuclidBox a b := by
  ext x; simp [piHomeomorphEuclid]

/-- Every open axis-aligned box `openEuclidBox a b` is open. -/
theorem openEuclidBox_isOpen {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openEuclidBox a b) := by
  rw [← preimage_pi_Ioo_openEuclidBox]
  exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (piHomeomorphEuclid d).continuous

/-- Every closed axis-aligned box `euclidBox a b` is closed. -/
theorem euclidBox_isClosed {d : ℕ} (a b : Fin d → ℝ) : IsClosed (euclidBox a b) := by
  rw [← preimage_pi_Icc_euclidBox]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (piHomeomorphEuclid d).continuous

/-- Every closed axis-aligned box `euclidBox a b` is compact. -/
theorem isCompact_euclidBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (euclidBox a b) := by
  rw [← preimage_pi_Icc_euclidBox]
  exact (piHomeomorphEuclid d).isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The topological interior of `euclidBox a b` equals `openEuclidBox a b`. -/
@[simp] theorem interior_euclidBox {d : ℕ} (a b : Fin d → ℝ) :
    interior (euclidBox a b) = openEuclidBox a b := by
  rw [← preimage_pi_Icc_euclidBox, ← preimage_pi_Ioo_openEuclidBox,
    ← (piHomeomorphEuclid d).preimage_interior, interior_pi_set finite_univ]
  congr 1; ext i; simp [interior_Icc]

/-- The closure of a nonempty open box `openEuclidBox a b` equals `euclidBox a b`. -/
theorem closure_openEuclidBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    closure (openEuclidBox a b) = euclidBox a b := by
  rw [← preimage_pi_Ioo_openEuclidBox, ← preimage_pi_Icc_euclidBox,
    ← (piHomeomorphEuclid d).preimage_closure, closure_pi_set]
  congr 1; ext x; simp [closure_Ioo (hab _).ne, Pi.le_def]

/-- Nonemptiness of `openEuclidBox a b` when `a i < b i` for all `i`. -/
lemma openEuclidBox_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    (openEuclidBox a b).Nonempty :=
  ⟨WithLp.toLp 2 fun i ↦ (a i + b i) / 2, fun i ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩

/-- Nonemptiness of `euclidBox a b` when `a i ≤ b i` for all `i`. -/
lemma euclidBox_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (euclidBox a b).Nonempty := ⟨WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- Measurability of `openEuclidBox a b`. -/
lemma measurableSet_openEuclidBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (openEuclidBox a b) :=
  (openEuclidBox_isOpen a b).measurableSet

/-- Lebesgue volume of a closed box `euclidBox a b`. -/
theorem volume_euclidBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (euclidBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : euclidBox a b = e ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i)) := by
    ext x; simp [e, Pi.le_def, forall_and]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet)]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]; exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc

/-- Lebesgue volume of an open box `openEuclidBox a b`. -/
theorem volume_openEuclidBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (openEuclidBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : openEuclidBox a b = e ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) := by ext x; simp [e]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet)]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]; exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Ioo

/-- The boundary layer `euclidBox a b \ openEuclidBox a b` has Lebesgue measure zero. -/
theorem volume_euclidBox_diff_openEuclidBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (euclidBox a b \ openEuclidBox a b) = 0 := by
  rw [measure_sdiff (openEuclidBox_subset_euclidBox a b)
    (measurableSet_openEuclidBox a b).nullMeasurableSet
    (ne_top_of_le_ne_top (isCompact_euclidBox a b).measure_lt_top.ne
      (measure_mono (openEuclidBox_subset_euclidBox a b))),
    volume_euclidBox a b, volume_openEuclidBox a b, tsub_self]

/-- Restricting Lebesgue measure to `openEuclidBox a b` or `euclidBox a b` gives the same
measure. -/
theorem volume_restrict_openEuclidBox_eq {d : ℕ} (a b : Fin d → ℝ) :
    volume.restrict (openEuclidBox a b) = volume.restrict (euclidBox a b) :=
  Measure.restrict_congr_set <| ae_eq_set.mpr
    ⟨by rw [sdiff_eq_empty.mpr (openEuclidBox_subset_euclidBox a b), measure_empty],
     volume_euclidBox_diff_openEuclidBox a b⟩

lemma mem_euclidBox_finOne {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ euclidBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ↔ x.ofLp 0 ∈ Icc a b := by
  simp [Fin.forall_fin_one]

lemma mem_openEuclidBox_finOne {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ openEuclidBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ↔ x.ofLp 0 ∈ Ioo a b := by
  simp [Fin.forall_fin_one]

lemma mem_euclidBox_zero_const {d : ℕ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidBox (0 : Fin d → ℝ) (fun _ ↦ τ) ↔ ∀ i, x.ofLp i ∈ Icc 0 τ := by simp

lemma mem_euclidBox_neg_one_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) ↔
      ∀ i, x.ofLp i ∈ Icc (-1) 1 := by simp

end EuclidBox

/-! ### 2. Multi-Index Coordinate Partial Derivatives -/

section MultiIndexDeriv

/-- First coordinate partial derivative $\partial_i \varphi(x) = D\varphi(x)(e_i)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidCoordDeriv {d : ℕ} (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Pointwise evaluation formula for `euclidCoordDeriv`. -/
lemma euclidCoordDeriv_apply {d : ℕ} (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDeriv i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- Multi-index coordinate partial derivative
$D^\alpha \varphi = \partial_1^{\alpha_1} \cdots \partial_d^{\alpha_d} \varphi$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidMultiIndexDeriv {d : ℕ} (α : Fin d → ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr d (fun i acc ↦ (euclidCoordDeriv i)^[α i] ∘ acc) id φ

lemma euclidMultiIndexDeriv_def {d : ℕ} (α : Fin d → ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclidMultiIndexDeriv α φ =
      Fin.foldr d (fun i acc ↦ (euclidCoordDeriv i)^[α i] ∘ acc) id φ := rfl

@[simp] lemma euclidMultiIndexDeriv_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclidMultiIndexDeriv (0 : Fin d → ℕ) φ = φ := by
  unfold euclidMultiIndexDeriv
  let rec aux : ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, f i = 0) →
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (emb : Fin n → Fin d),
      Fin.foldr n (fun i acc ↦ (euclidCoordDeriv (emb i))^[f i] ∘ acc) id g = g
    | 0, _, _, _, _ => by simp
    | n + 1, f, hf, g, emb => by
        rw [Fin.foldr_succ]; simp only [Function.comp_apply, hf 0, Function.iterate_zero_apply]
        exact aux n (fun i ↦ f i.succ) (fun i ↦ hf i.succ) g (fun i ↦ emb i.succ)
  exact aux d 0 (fun _ ↦ rfl) φ id

/-- Smoothness preservation for the first coordinate partial derivative `euclidCoordDeriv`. -/
lemma contDiff_euclidCoordDeriv {d : ℕ} (i : Fin d) {n : ℕ∞}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (n + 1) φ) :
    ContDiff ℝ n (euclidCoordDeriv i φ) := (hφ.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_iterate_euclidCoordDeriv {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) {n : ℕ∞} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (n + k) φ → ContDiff ℝ n ((euclidCoordDeriv i)^[k] φ)
  | 0, _, _, hφ => by simpa using hφ
  | k + 1, n, _, hφ => by
      rw [Function.iterate_succ_apply]
      exact contDiff_iterate_euclidCoordDeriv i k (contDiff_euclidCoordDeriv i
        (by simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using hφ))

private lemma hasCompactSupport_euclidCoordDeriv {d : ℕ} (i : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (euclidCoordDeriv i φ) :=
  hφ.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

private lemma tsupport_euclidCoordDeriv_subset {d : ℕ} (i : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : tsupport (euclidCoordDeriv i φ) ⊆ tsupport φ :=
  closure_minimal (fun x hx ↦ by
    rw [Function.mem_support] at hx; by_contra hnx
    exact hx (by simp [euclidCoordDeriv, fderiv_of_notMem_tsupport ℝ hnx])) (isClosed_tsupport φ)

private lemma hasCompactSupport_iterate_euclidCoordDeriv {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport φ → HasCompactSupport ((euclidCoordDeriv i)^[k] φ)
  | 0, _, hφ => by simpa using hφ
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply']
      exact hasCompactSupport_euclidCoordDeriv i
        (hasCompactSupport_iterate_euclidCoordDeriv i k hφ)

private lemma tsupport_iterate_euclidCoordDeriv_subset {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport ((euclidCoordDeriv i)^[k] φ) ⊆ tsupport φ
  | 0, _ => by simp
  | k + 1, φ => by
      rw [Function.iterate_succ_apply']
      exact (tsupport_euclidCoordDeriv_subset i _).trans
        (tsupport_iterate_euclidCoordDeriv_subset i k φ)

private lemma eq_zero_of_sum_eq_zero {d : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = 0) : β = 0 :=
  funext fun j ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ.le)

private lemma sum_update_add_one {k : ℕ} {β : Fin k → ℕ} {j : Fin k} {b : ℕ} (hb : β j = b + 1) :
    ∑ l, Function.update β j b l + 1 = ∑ l, β l := by
  have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update β j b) (Finset.mem_univ j)
  simp only [Function.update_self, hb] at h1 h2
  have h3 : ∑ l ∈ Finset.univ.erase j, Function.update β j b l =
      ∑ l ∈ Finset.univ.erase j, β l :=
    Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
  omega

private lemma exists_eq_succ_of_sum_eq_succ {d k : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = k + 1) :
    ∃ (j : Fin d) (b : ℕ), β j = b + 1 ∧ ∑ l, Function.update β j b l = k := by
  have hex : ∃ j, β j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j, β j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
  obtain ⟨j, hj⟩ := hex; obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact ⟨j, b, hb, by linarith [sum_update_add_one hb]⟩

private lemma contDiff_foldr_euclidCoordDeriv {d : ℕ} {m : ℕ∞} :
    ∀ (k : ℕ) (f : Fin k → ℕ) (emb : Fin k → Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (m + (∑ j, f j : ℕ)) ψ →
      ContDiff ℝ m (Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id ψ)
  | 0, _, _, _, hψ => by simpa using hψ
  | k + 1, f, emb, _, hψ => by
      rw [Fin.foldr_succ, Function.comp_apply]
      exact contDiff_iterate_euclidCoordDeriv (emb 0) (f 0)
        (contDiff_foldr_euclidCoordDeriv k (fun j ↦ f j.succ) (fun j ↦ emb j.succ)
          (hψ.of_le (by rw [Fin.sum_univ_succ]; push_cast; exact le_of_eq (by ring))))

/-- Smoothness of `euclidMultiIndexDeriv α φ` when `φ` has order `n + ∑ i, α i`. -/
lemma contDiff_euclidMultiIndexDeriv {d : ℕ} (α : Fin d → ℕ) {n : ℕ∞}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (n + (∑ i, α i : ℕ)) φ) :
    ContDiff ℝ n (euclidMultiIndexDeriv α φ) := contDiff_foldr_euclidCoordDeriv d α id hφ

/-- Compact support preservation under `euclidMultiIndexDeriv`. -/
lemma hasCompactSupport_euclidMultiIndexDeriv {d : ℕ} (α : Fin d → ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (euclidMultiIndexDeriv α φ) := by
  unfold euclidMultiIndexDeriv
  let rec aux : ∀ (k : ℕ) (f : Fin k → ℕ) (emb : Fin k → Fin d)
      {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport ψ → HasCompactSupport
        (Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id ψ)
    | 0, _, _, _, hψ => by simpa using hψ
    | k + 1, f, emb, _, hψ => by
        rw [Fin.foldr_succ, Function.comp_apply]
        exact hasCompactSupport_iterate_euclidCoordDeriv (emb 0) (f 0) (aux k _ _ hψ)
  exact aux d α id hφ

/-- Topological support inclusion `tsupport (euclidMultiIndexDeriv α φ) ⊆ tsupport φ`. -/
lemma tsupport_euclidMultiIndexDeriv_subset {d : ℕ} (α : Fin d → ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (euclidMultiIndexDeriv α φ) ⊆ tsupport φ := by
  unfold euclidMultiIndexDeriv
  let rec aux : ∀ (k : ℕ) (f : Fin k → ℕ) (emb : Fin k → Fin d)
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id ψ) ⊆
        tsupport ψ
    | 0, _, _, _ => by simp
    | k + 1, f, emb, ψ => by
        rw [Fin.foldr_succ, Function.comp_apply]
        exact (tsupport_iterate_euclidCoordDeriv_subset (emb 0) (f 0) _).trans (aux k _ _ ψ)
  exact aux d α id φ

/-- Commutativity of coordinate partial derivatives on `C^2` functions (Schwarz's theorem). -/
lemma euclidCoordDeriv_comm {d : ℕ} (i j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    euclidCoordDeriv i (euclidCoordDeriv j φ) = euclidCoordDeriv j (euclidCoordDeriv i φ) := by
  ext x
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hstep (a b : Fin d) : euclidCoordDeriv a (euclidCoordDeriv b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    unfold euclidCoordDeriv
    rw [fderiv_clm_apply ((h1.differentiable one_ne_zero) x) (differentiableAt_const _)]; simp
  rw [hstep i j, hstep j i]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

private lemma euclidCoordDeriv_iterate_comm {d : ℕ} (i j : Fin d) :
    ∀ (k : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (k + 1 : ℕ) φ →
      euclidCoordDeriv i ((euclidCoordDeriv j)^[k] φ) =
        (euclidCoordDeriv j)^[k] (euclidCoordDeriv i φ)
  | 0, _, _ => by simp
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        euclidCoordDeriv_comm i j (contDiff_iterate_euclidCoordDeriv j k (n := 2)
          (hφ.of_le (by norm_cast; omega))),
        euclidCoordDeriv_iterate_comm i j k (hφ.of_le (by exact_mod_cast Nat.le_succ _))]

private lemma euclidCoordDeriv_foldr_comm {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) (f : Fin k → ℕ) (emb : Fin k → Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (1 + ∑ j, f j : ℕ) ψ →
      euclidCoordDeriv i
        (Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id ψ) =
        Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id
          (euclidCoordDeriv i ψ)
  | 0, _, _, _, _ => by simp
  | k + 1, f, emb, _, hψ => by
      simp only [Fin.foldr_succ, Function.comp_apply]
      rw [euclidCoordDeriv_iterate_comm i (emb 0) (f 0)
          (contDiff_foldr_euclidCoordDeriv (m := (f 0 + 1 : ℕ)) k (fun j ↦ f j.succ)
            (fun j ↦ emb j.succ) (hψ.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))),
        ← euclidCoordDeriv_foldr_comm i k (fun j ↦ f j.succ) (fun j ↦ emb j.succ)
          (hψ.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))]

/-- Peeling off a single coordinate derivative on the outside of `euclidMultiIndexDeriv α φ`. -/
lemma euclidMultiIndexDeriv_peel_outer {d : ℕ} {α : Fin d → ℕ} (i : Fin d) {c : ℕ}
    (hαi : α i = c + 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (∑ j, α j : ℕ) φ) :
    euclidMultiIndexDeriv α φ =
      euclidCoordDeriv i (euclidMultiIndexDeriv (Function.update α i c) φ) := by
  unfold euclidMultiIndexDeriv
  let rec aux : ∀ (k : ℕ) (f : Fin k → ℕ) (emb : Fin k → Fin d) (i₀ : Fin k)
      (_ : f i₀ = c + 1) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (∑ j, f j : ℕ) ψ →
      Fin.foldr k (fun j acc ↦ (euclidCoordDeriv (emb j))^[f j] ∘ acc) id ψ =
        euclidCoordDeriv (emb i₀)
          (Fin.foldr k (fun j acc ↦
            (euclidCoordDeriv (emb j))^[Function.update f i₀ c j] ∘ acc) id ψ)
    | 0, _, _, i₀, _, _, _ => Fin.elim0 i₀
    | k + 1, f, emb, i₀, hf0, ψ, hψ => by
        rw [Fin.foldr_succ, Fin.foldr_succ, Function.comp_apply, Function.comp_apply]
        induction i₀ using Fin.cases with
        | zero =>
            simp only [Function.update_self, hf0]
            simp_rw [show ∀ j : Fin k, Function.update f 0 c j.succ = f j.succ from
              fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _]
            rw [Function.iterate_succ_apply']
        | succ i' =>
            simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm]
            simp_rw [show ∀ j : Fin k, Function.update f i'.succ c j.succ =
                Function.update (fun l : Fin k ↦ f l.succ) i' c j from
              fun j ↦ by simp [Function.update_apply, Fin.succ_inj]]
            rw [aux k (fun j ↦ f j.succ) (fun j ↦ emb j.succ) i' hf0
              (hψ.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega))]
            have hsum_eq := sum_update_add_one (β := fun j : Fin k ↦ f j.succ) (j := i') hf0
            exact (euclidCoordDeriv_iterate_comm (emb i'.succ) (emb 0) (f 0)
              (contDiff_foldr_euclidCoordDeriv (m := (f 0 + 1 : ℕ)) k _ _
                (hψ.of_le (by rw [Fin.sum_univ_succ]; norm_cast; omega)))).symm
  exact aux d α id i hαi hφ

/-- Peeling off a single coordinate derivative on the inside of `euclidMultiIndexDeriv α φ`. -/
lemma euclidMultiIndexDeriv_peel {d : ℕ} {α : Fin d → ℕ} (i : Fin d) {c : ℕ}
    (hαi : α i = c + 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (∑ j, α j : ℕ) φ) :
    euclidMultiIndexDeriv α φ =
      euclidMultiIndexDeriv (Function.update α i c) (euclidCoordDeriv i φ) := by
  rw [euclidMultiIndexDeriv_peel_outer i hαi hφ]
  exact euclidCoordDeriv_foldr_comm i d (Function.update α i c) id
    (hφ.of_le (by have := sum_update_add_one hαi; norm_cast; omega))

/-- Linearity of `euclidCoordDeriv` on differentiable functions. -/
lemma euclidCoordDeriv_add {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    euclidCoordDeriv i (f + g) = euclidCoordDeriv i f + euclidCoordDeriv i g := by
  ext x; simp [euclidCoordDeriv, fderiv_add (hf x) (hg x)]

/-- Scalar multiplication law for `euclidCoordDeriv` on differentiable functions. -/
lemma euclidCoordDeriv_const_smul {d : ℕ} (i : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    euclidCoordDeriv i (c • f) = c • euclidCoordDeriv i f := by
  ext x; simp [euclidCoordDeriv, fderiv_const_smul (hf x) c]

/-- Linearity of `euclidMultiIndexDeriv` on `C^{|α|}` functions. -/
lemma euclidMultiIndexDeriv_add {d : ℕ} (α : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (∑ i, α i : ℕ) f) (hg : ContDiff ℝ (∑ i, α i : ℕ) g) :
    euclidMultiIndexDeriv α (f + g) = euclidMultiIndexDeriv α f + euclidMultiIndexDeriv α g := by
  suffices H : ∀ (k : ℕ) (β : Fin d → ℕ), ∑ i, β i = k →
      ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k u → ContDiff ℝ k v →
      euclidMultiIndexDeriv β (u + v) = euclidMultiIndexDeriv β u + euclidMultiIndexDeriv β v from
    H (∑ i, α i) α rfl hf hg
  intro k; induction k with
  | zero => intro β hβ _ _ _ _; rcases eq_zero_of_sum_eq_zero hβ with rfl; simp
  | succ k ih =>
      intro β hβ u v hu hv
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hβ
      have hu' : ContDiff ℝ (∑ l, β l : ℕ) u := by rwa [hβ]
      have hv' : ContDiff ℝ (∑ l, β l : ℕ) v := by rwa [hβ]
      have hsum_add : ContDiff ℝ (∑ l, β l : ℕ) (u + v) := hβ ▸ hu.add hv
      rw [euclidMultiIndexDeriv_peel j hb hsum_add, euclidMultiIndexDeriv_peel j hb hu',
        euclidMultiIndexDeriv_peel j hb hv',
        euclidCoordDeriv_add j (hu.differentiable (by norm_cast))
          (hv.differentiable (by norm_cast))]
      exact ih _ hupd (contDiff_euclidCoordDeriv j (by exact_mod_cast hu))
        (contDiff_euclidCoordDeriv j (by exact_mod_cast hv))

/-- Scalar multiplication law for `euclidMultiIndexDeriv` on `C^{|α|}` functions. -/
lemma euclidMultiIndexDeriv_const_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ i, α i : ℕ) f) :
    euclidMultiIndexDeriv α (c • f) = c • euclidMultiIndexDeriv α f := by
  suffices H : ∀ (k : ℕ) (β : Fin d → ℕ), ∑ i, β i = k →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k u →
      euclidMultiIndexDeriv β (c • u) = c • euclidMultiIndexDeriv β u from
    H (∑ i, α i) α rfl hf
  intro k; induction k with
  | zero => intro β hβ _ _; rcases eq_zero_of_sum_eq_zero hβ with rfl; simp
  | succ k ih =>
      intro β hβ u hu
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hβ
      have hu' : ContDiff ℝ (∑ l, β l : ℕ) u := by rwa [hβ]
      have hsmul : ContDiff ℝ (∑ l, β l : ℕ) (c • u) := hβ ▸ hu.const_smul c
      rw [euclidMultiIndexDeriv_peel j hb hsmul, euclidMultiIndexDeriv_peel j hb hu',
        euclidCoordDeriv_const_smul j c (hu.differentiable (by norm_cast))]
      exact ih _ hupd (contDiff_euclidCoordDeriv j (by exact_mod_cast hu))

/-- Pointwise bound on `|euclidMultiIndexDeriv α φ x|` by `‖iteratedFDeriv ℝ k φ x‖`
when `ContDiff ℝ k φ` and `∑ i, α i = k`. -/
theorem abs_euclidMultiIndexDeriv_le_norm_iteratedFDeriv {d k : ℕ} {α : Fin d → ℕ}
    (hα : ∑ i, α i = k) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ k φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |euclidMultiIndexDeriv α φ x| ≤ ‖iteratedFDeriv ℝ k φ x‖ := by
  suffices H : ∀ (n : ℕ) (β : Fin d → ℕ), ∑ i, β i = n →
      ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ n ψ →
      ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ r, ‖v r‖ ≤ 1) ∧ ∀ y, euclidMultiIndexDeriv β ψ y = iteratedFDeriv ℝ n ψ y v by
    obtain ⟨v, hv, heq⟩ := H k α hα hφ
    rw [heq x, ← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k φ x) v).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun r _ ↦ norm_nonneg (v r)) fun r _ ↦ hv r))
  intro n; induction n with
  | zero =>
      intro β hβ _ _; rcases eq_zero_of_sum_eq_zero hβ with rfl
      exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun _ ↦ by simp⟩
  | succ n ih =>
      intro β hβ ψ hψ
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hβ
      obtain ⟨v', hv', heq'⟩ := ih _ hupd (hψ.of_le (by exact_mod_cast Nat.le_add_right n 1))
      refine ⟨Fin.cons (EuclideanSpace.single j 1) v',
        Fin.cases (by simp [PiLp.norm_single]) fun r' ↦ by simpa using hv' r', fun y ↦ ?_⟩
      have hψ' : ContDiff ℝ (∑ l, β l : ℕ) ψ := by rwa [hβ]
      rw [euclidMultiIndexDeriv_peel_outer j hb hψ', euclidCoordDeriv, funext heq',
        iteratedFDeriv_succ_apply_left]
      have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))
        ℝ v').hasFDerivAt.comp y
        ((hψ.differentiable_iteratedFDeriv (m := n) (by norm_cast; omega) y).hasFDerivAt)
      change (fderiv ℝ (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ v' ∘ iteratedFDeriv ℝ n ψ) y)
        (EuclideanSpace.single j 1) = _
      rw [happ.fderiv]; simp

end MultiIndexDeriv

/-! ### 3. Multi-Index Distributional Weak Derivatives -/

section WeakDeriv

/-- Multi-index distributional weak derivative $D^\alpha f = w$ on `U ⊆ EuclideanSpace ℝ (Fin d)`
via integration by parts against smooth compactly supported test functions. -/
@[expose] def HasMultiIndexWeakDerivOn {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) (f w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn w U volume ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, HasCompactSupport φ → ContDiff ℝ (⊤ : ℕ∞) φ →
    tsupport φ ⊆ U → ∫ x in U, f x * euclidMultiIndexDeriv α φ x =
      (-1 : ℝ) ^ (∑ i, α i) * ∫ x in U, w x * φ x

lemma hasMultiIndexWeakDerivOn_def {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {f w : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasMultiIndexWeakDerivOn U α f w ↔
      LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn w U volume ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, HasCompactSupport φ → ContDiff ℝ (⊤ : ℕ∞) φ →
        tsupport φ ⊆ U → ∫ x in U, f x * euclidMultiIndexDeriv α φ x =
          (-1 : ℝ) ^ (∑ i, α i) * ∫ x in U, w x * φ x := Iff.rfl

@[simp, grind =] lemma hasMultiIndexWeakDerivOn_iff {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {α : Fin d → ℕ} {f w : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasMultiIndexWeakDerivOn U α f w ↔
      LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn w U volume ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, HasCompactSupport φ → ContDiff ℝ (⊤ : ℕ∞) φ →
        tsupport φ ⊆ U → ∫ x in U, f x * euclidMultiIndexDeriv α φ x =
          (-1 : ℝ) ^ (∑ i, α i) * ∫ x in U, w x * φ x := Iff.rfl

/-- Every locally integrable function is its own zero-th multi-index weak derivative. -/
lemma hasMultiIndexWeakDerivOn_zero {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrableOn f U volume) :
    HasMultiIndexWeakDerivOn U 0 f f := ⟨hf, hf, fun _ _ _ _ ↦ by simp⟩

private lemma integrable_mul_of_hasCompactSupport {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrableOn f U volume)
    (hφ_cs : HasCompactSupport φ) (hφ_cont : Continuous φ) (hφ_sub : tsupport φ ⊆ U) :
    Integrable (fun x ↦ f x * φ x) volume :=
  hf.integrable_smul_right_of_hasCompactSupport hφ_cont.continuousOn hφ_cs hφ_sub

/-- Almost-everywhere uniqueness of multi-index weak derivatives on open sets. -/
theorem HasMultiIndexWeakDerivOn.ae_eq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {α : Fin d → ℕ} {f w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasMultiIndexWeakDerivOn U α f w₁) (h₂ : HasMultiIndexWeakDerivOn U α f w₂) :
    w₁ =ᵐ[volume.restrict U] w₂ := by
  have hzero : ∀ᵐ x ∂volume, x ∈ U → (w₁ - w₂) x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.2.1.sub h₂.2.1)
      fun φ hφ_cd hφ_cs hφ_sub ↦ ?_
    have hint_eq : (∫ x in U, w₁ x * φ x) = ∫ x in U, w₂ x * φ x :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num))
        ((h₁.2.2 φ hφ_cs hφ_cd hφ_sub).symm.trans (h₂.2.2 φ hφ_cs hφ_cd hφ_sub))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)],
      show (fun x ↦ φ x • (w₁ - w₂) x) = fun x ↦ w₁ x * φ x - w₂ x * φ x by
        ext x; simp [mul_sub, mul_comm],
      integral_sub
        (integrable_mul_of_hasCompactSupport h₁.2.1 hφ_cs hφ_cd.continuous hφ_sub).integrableOn
        (integrable_mul_of_hasCompactSupport h₂.2.1 hφ_cs hφ_cd.continuous hφ_sub).integrableOn,
      hint_eq, sub_self]
  exact (ae_restrict_iff' hU.measurableSet).mpr
    (hzero.mono fun _ hx hxU ↦ sub_eq_zero.mp (hx hxU))

/-- Invariance of `HasMultiIndexWeakDerivOn` under almost-everywhere equality on `U`. -/
theorem HasMultiIndexWeakDerivOn.congr_ae {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {f₁ w₁ f₂ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasMultiIndexWeakDerivOn U α f₁ w₁) (hf : f₁ =ᵐ[volume.restrict U] f₂)
    (hw : w₁ =ᵐ[volume.restrict U] w₂) : HasMultiIndexWeakDerivOn U α f₂ w₂ :=
  ⟨h.1.congr hf, h.2.1.congr hw, fun φ hφ_cs hφ_cd hφ_sub ↦
    (integral_congr_ae (hf.symm.mono fun _ hx ↦
      congrArg (· * euclidMultiIndexDeriv α φ _) hx)).trans
      ((h.2.2 φ hφ_cs hφ_cd hφ_sub).trans
        (congrArg _ (integral_congr_ae (hw.mono fun _ hx ↦ congrArg (· * φ _) hx))))⟩

/-- Subset monotonicity of `HasMultiIndexWeakDerivOn`. -/
theorem HasMultiIndexWeakDerivOn.mono {d : ℕ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasMultiIndexWeakDerivOn U₂ α f w) (hsub : U₁ ⊆ U₂) :
    HasMultiIndexWeakDerivOn U₁ α f w := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
  have hset {S : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
      (hg : tsupport g ⊆ S) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ x in S, v x * g x) = ∫ x, v x * g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hx (hg hm)]
  have hα_sub := (tsupport_euclidMultiIndexDeriv_subset α φ).trans hφ_sub
  rw [hset hα_sub f, ← hset (hα_sub.trans hsub) f, hset hφ_sub w, ← hset (hφ_sub.trans hsub) w]
  exact h.2.2 φ hφ_cs hφ_cd (hφ_sub.trans hsub)

/-- Closure of `HasMultiIndexWeakDerivOn` under addition. -/
theorem HasMultiIndexWeakDerivOn.add {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {f₁ w₁ f₂ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasMultiIndexWeakDerivOn U α f₁ w₁) (h₂ : HasMultiIndexWeakDerivOn U α f₂ w₂) :
    HasMultiIndexWeakDerivOn U α (f₁ + f₂) (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
  have hα_cs := hasCompactSupport_euclidMultiIndexDeriv α hφ_cs
  have hα_cd := (contDiff_euclidMultiIndexDeriv α (n := 0) (contDiff_infty.mp hφ_cd _)).continuous
  have hα_sub := (tsupport_euclidMultiIndexDeriv_subset α φ).trans hφ_sub
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_of_hasCompactSupport h₁.1 hα_cs hα_cd hα_sub).integrableOn
      (integrable_mul_of_hasCompactSupport h₂.1 hα_cs hα_cd hα_sub).integrableOn,
    integral_add (integrable_mul_of_hasCompactSupport h₁.2.1 hφ_cs hφ_cd.continuous
      hφ_sub).integrableOn
      (integrable_mul_of_hasCompactSupport h₂.2.1 hφ_cs hφ_cd.continuous hφ_sub).integrableOn,
    mul_add, h₁.2.2 φ hφ_cs hφ_cd hφ_sub, h₂.2.2 φ hφ_cs hφ_cd hφ_sub]

/-- Closure of `HasMultiIndexWeakDerivOn` under real scalar multiplication. -/
theorem HasMultiIndexWeakDerivOn.const_smul {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} (c : ℝ) {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasMultiIndexWeakDerivOn U α f w) :
    HasMultiIndexWeakDerivOn U α (c • f) (c • w) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    h.2.2 φ hφ_cs hφ_cd hφ_sub]; ring

/-- Closure of `HasMultiIndexWeakDerivOn` under subtraction. -/
theorem HasMultiIndexWeakDerivOn.sub {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {α : Fin d → ℕ} {f₁ w₁ f₂ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasMultiIndexWeakDerivOn U α f₁ w₁) (h₂ : HasMultiIndexWeakDerivOn U α f₂ w₂) :
    HasMultiIndexWeakDerivOn U α (f₁ - f₂) (w₁ - w₂) :=
  (h₁.add (h₂.const_smul (-1))).congr_ae
    (EventuallyEq.of_eq (funext fun _ ↦ by simp [sub_eq_add_neg]))
    (EventuallyEq.of_eq (funext fun _ ↦ by simp [sub_eq_add_neg]))

private lemma setIntegral_euclidCoordDeriv_mul_add_eq_zero {d : ℕ} (i : Fin d)
    {U : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg_cs : HasCompactSupport g) (hg_cd : ContDiff ℝ 1 g)
    (hg_sub : tsupport g ⊆ U) :
    (∫ x in U, euclidCoordDeriv i f x * g x) +
      (∫ x in U, f x * euclidCoordDeriv i g x) = 0 := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := volume) (hf.mul hg_cd) hg_cs.mul_left v
  have hderiv : (fun x ↦ fderiv ℝ (fun y ↦ f y * g y) x v) =
      fun x ↦ euclidCoordDeriv i f x * g x + f x * euclidCoordDeriv i g x := by
    ext x; rw [((hf.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hg_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [euclidCoordDeriv, v]; ring
  have hint1 : Integrable (fun x ↦ euclidCoordDeriv i f x * g x) volume :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg_cd.continuous).integrable_of_hasCompactSupport hg_cs.mul_left
  have hint2 : Integrable (fun x ↦ f x * euclidCoordDeriv i g x) volume :=
    (hf.continuous.mul ((hg_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hg_cs.fderiv_apply (𝕜 := ℝ) v).mul_left
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hx (hg_sub hm)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [euclidCoordDeriv, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hg_sub hm)],
    ← integral_add hint1 hint2, ← hderiv]; exact h0

/-- Classical-to-weak derivative bridge for globally `C^{|α|}` functions. -/
theorem hasMultiIndexWeakDerivOn_of_contDiff {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ i, α i : ℕ) f) :
    HasMultiIndexWeakDerivOn U α f (euclidMultiIndexDeriv α f) := by
  suffices H : ∀ (k : ℕ) (β : Fin d → ℕ), ∑ i, β i = k →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k u →
      HasMultiIndexWeakDerivOn U β u (euclidMultiIndexDeriv β u) from H (∑ i, α i) α rfl hf
  intro k; induction k with
  | zero =>
      intro β hβ u hu; rcases eq_zero_of_sum_eq_zero hβ with rfl
      simpa using
        hasMultiIndexWeakDerivOn_zero (hu.continuous.locallyIntegrable.locallyIntegrableOn U)
  | succ k ih =>
      intro β hβ u hu
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hβ
      have hu' : ContDiff ℝ (∑ l, β l : ℕ) u := by rwa [hβ]
      have hwd_upd := ih _ hupd (contDiff_euclidCoordDeriv j (by exact_mod_cast hu))
      refine ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn U,
        (contDiff_euclidMultiIndexDeriv β (n := 0) (by simpa using hu')).continuous
          |>.locallyIntegrable.locallyIntegrableOn U, fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
      rw [euclidMultiIndexDeriv_peel_outer j hb (contDiff_infty.mp hφ_cd (∑ l, β l)),
        euclidMultiIndexDeriv_peel j hb hu']
      have h2 := setIntegral_euclidCoordDeriv_mul_add_eq_zero j
        (hu.of_le (by exact_mod_cast Nat.le_add_left 1 k))
        (hasCompactSupport_euclidMultiIndexDeriv (Function.update β j b) hφ_cs)
        (contDiff_euclidMultiIndexDeriv (Function.update β j b) (n := 1)
          (contDiff_infty.mp hφ_cd _))
        ((tsupport_euclidMultiIndexDeriv_subset (Function.update β j b) φ).trans hφ_sub)
      have hint_eq : (∫ x in U, u x *
          euclidCoordDeriv j (euclidMultiIndexDeriv (Function.update β j b) φ) x) =
          -(∫ x in U, euclidCoordDeriv j u x *
            euclidMultiIndexDeriv (Function.update β j b) φ x) := by linarith
      rw [hint_eq, hwd_upd.2.2 φ hφ_cs hφ_cd hφ_sub, hβ, hupd, pow_succ']; ring

private lemma euclidMultiIndexDeriv_congr_of_eqOn {d : ℕ} (α : Fin d → ℕ)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : EqOn f g V) :
    EqOn (euclidMultiIndexDeriv α f) (euclidMultiIndexDeriv α g) V := by
  let rec hstep (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} :
      ∀ (r : ℕ) {a₁ a₂ : EuclideanSpace ℝ (Fin d) → ℝ}, a₁ =ᶠ[𝓝 x] a₂ →
      (euclidCoordDeriv i)^[r] a₁ =ᶠ[𝓝 x] (euclidCoordDeriv i)^[r] a₂
    | 0, _, _, ha => by simpa using ha
    | r + 1, _, _, ha => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        filter_upwards [(hstep i r ha).eventually_nhds] with y hy
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i 1)) (EventuallyEq.fderiv_eq hy)
  let rec hf (x : EuclideanSpace ℝ (Fin d)) :
      ∀ (m : ℕ) (g : Fin m → ℕ) (e' : Fin m → Fin d) {χ₁ χ₂ : EuclideanSpace ℝ (Fin d) → ℝ},
        χ₁ =ᶠ[𝓝 x] χ₂ →
        Fin.foldr m (fun l acc ↦ (euclidCoordDeriv (e' l))^[g l] ∘ acc) id χ₁ =ᶠ[𝓝 x]
          Fin.foldr m (fun l acc ↦ (euclidCoordDeriv (e' l))^[g l] ∘ acc) id χ₂
    | 0, _, _, _, _, hχ => by simpa using hχ
    | m + 1, g, e', _, _, hχ => by
        simp only [Fin.foldr_succ, Function.comp_apply]
        exact hstep (e' 0) (g 0) (hf x m _ _ hχ)
  exact fun x hx ↦
    (hf x d α id (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hfg)).self_of_nhds

/-- Classical-to-weak derivative bridge for functions `ContDiffOn ℝ (∑ i, α i : ℕ) f U` on an
open set `U`. -/
theorem hasMultiIndexWeakDerivOn_of_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (α : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (∑ i, α i : ℕ) f U) :
    HasMultiIndexWeakDerivOn U α f (euclidMultiIndexDeriv α f) := by
  have hmul_cd : ∀ {χ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
      tsupport χ ⊆ U → ContDiff ℝ (∑ i, α i : ℕ) (fun y ↦ χ y * f y) := by
    intro χ hχ_cd hχ_sub
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ tsupport χ
    · exact ((contDiff_infty.mp hχ_cd (∑ i, α i)).contDiffAt :
        ContDiffAt ℝ (∑ i, α i : ℕ) χ y).mul
          ((hf y (hχ_sub hy)).contDiffAt (hU.mem_nhds (hχ_sub hy)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hcont_w : ContinuousOn (euclidMultiIndexDeriv α f) U := fun x hx ↦ by
    obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_sub⟩ :=
      (isCompact_singleton (x := x)).exists_contDiff_cutoff hU (singleton_subset_iff.mpr hx)
    have hxV : x ∈ interior (χ ⁻¹' {1}) := hχ_one (mem_singleton x)
    have hcongr := euclidMultiIndexDeriv_congr_of_eqOn α (V := interior (χ ⁻¹' {1}))
      isOpen_interior (f := f) (g := fun y ↦ χ y * f y) fun y hy ↦ by
        simp [show χ y = 1 from interior_subset hy]
    refine ((contDiff_euclidMultiIndexDeriv α (n := 0) (by simpa using hmul_cd hχ_cd hχ_sub))
      |>.continuous.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (hcongr hxV)
    filter_upwards [nhdsWithin_le_nhds (isOpen_interior.mem_nhds hxV)] with y hy using hcongr hy
  refine ⟨hf.continuousOn.locallyIntegrableOn hU.measurableSet,
    hcont_w.locallyIntegrableOn hU.measurableSet, fun φ hφ_cs hφ_cd hφ_sub ↦ ?_⟩
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_sub⟩ := hφ_cs.isCompact.exists_contDiff_cutoff hU hφ_sub
  let f' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  have heq_V : EqOn f f' (interior (χ ⁻¹' {1})) := fun y hy ↦ by
    simp [f', show χ y = 1 from interior_subset hy]
  have hw_eq_V := euclidMultiIndexDeriv_congr_of_eqOn α isOpen_interior heq_V
  have hwd' := (hasMultiIndexWeakDerivOn_of_contDiff U α
    (by exact_mod_cast hmul_cd hχ_cd hχ_sub)).2.2 φ hφ_cs hφ_cd hφ_sub
  rw [setIntegral_congr_fun hU.measurableSet (f := fun x ↦ f x * euclidMultiIndexDeriv α φ x)
      (g := fun x ↦ f' x * euclidMultiIndexDeriv α φ x) fun x _ ↦ by
      dsimp only; by_cases hx : x ∈ tsupport φ
      · rw [heq_V (hχ_one hx)]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (tsupport_euclidMultiIndexDeriv_subset α φ hm)],
    setIntegral_congr_fun hU.measurableSet (f := fun x ↦ euclidMultiIndexDeriv α f x * φ x)
      (g := fun x ↦ euclidMultiIndexDeriv α f' x * φ x) fun x _ ↦ by
      dsimp only; by_cases hx : x ∈ tsupport φ
      · rw [hw_eq_V (hχ_one hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx], hwd']

end WeakDeriv

/-! ### 4. Integer-Order $W^{m,\infty}$ Sobolev Balls -/

section SobolevBall

/-- Integer-order Sobolev ball $W^{m,\infty}_M(X)$ on $X \subseteq \mathbb{R}^d$:
$0 \le M$, $\|f\|_{L^\infty(X)} \le M$, and for every multi-index $|\alpha| \le m$, $f$ admits
a distributional weak derivative $D^\alpha f = w$ on $\mathrm{int}(X)$ with
$\|w\|_{L^\infty(\mathrm{int}(X))} \le M$. -/
@[expose] def MemSobolevBall {d : ℕ} (m : ℕ) (M : ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ M ∧ AEStronglyMeasurable f (volume.restrict X) ∧ (∀ᵐ x ∂(volume.restrict X), |f x| ≤ M) ∧
  ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
    HasMultiIndexWeakDerivOn (interior X) α f w ∧
    ∀ᵐ x ∂(volume.restrict (interior X)), |w x| ≤ M

/-- Definitional unfolding of `MemSobolevBall`. -/
lemma memSobolevBall_def {d m : ℕ} {M : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemSobolevBall m M X f ↔
      0 ≤ M ∧ AEStronglyMeasurable f (volume.restrict X) ∧
      (∀ᵐ x ∂(volume.restrict X), |f x| ≤ M) ∧
      ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
        HasMultiIndexWeakDerivOn (interior X) α f w ∧
        ∀ᵐ x ∂(volume.restrict (interior X)), |w x| ≤ M := Iff.rfl

/-- `simp` / `grind` characterization of `MemSobolevBall`. -/
@[simp, grind =] lemma memSobolevBall_iff {d m : ℕ} {M : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemSobolevBall m M X f ↔
      0 ≤ M ∧ AEStronglyMeasurable f (volume.restrict X) ∧
      (∀ᵐ x ∂(volume.restrict X), |f x| ≤ M) ∧
      ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
        HasMultiIndexWeakDerivOn (interior X) α f w ∧
        ∀ᵐ x ∂(volume.restrict (interior X)), |w x| ≤ M := Iff.rfl

/-- Nonnegativity of the Sobolev ball radius `M`. -/
lemma MemSobolevBall.nonneg {d m : ℕ} {M : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemSobolevBall m M X f) : 0 ≤ M := hf.1

/-- Monotonicity of `MemSobolevBall` in the radius `M`. -/
lemma MemSobolevBall.mono_radius {d m : ℕ} {M₁ M₂ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hM : M₁ ≤ M₂) (hf : MemSobolevBall m M₁ X f) :
    MemSobolevBall m M₂ X f :=
  ⟨hf.1.trans hM, hf.2.1, hf.2.2.1.mono fun _ hx ↦ hx.trans hM, fun α hα ↦
    let ⟨w, hw, hwb⟩ := hf.2.2.2 α hα; ⟨w, hw, hwb.mono fun _ hx ↦ hx.trans hM⟩⟩

/-- Monotonicity of `MemSobolevBall` in the derivative order `m`. -/
lemma MemSobolevBall.mono_order {d m₁ m₂ : ℕ} {M : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hm : m₁ ≤ m₂) (hf : MemSobolevBall m₂ M X f) :
    MemSobolevBall m₁ M X f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun α hα ↦ hf.2.2.2 α (hα.trans hm)⟩

/-- Closure of `MemSobolevBall` under negation. -/
lemma MemSobolevBall.neg {d m : ℕ} {M : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemSobolevBall m M X f) :
    MemSobolevBall m M X (-f) :=
  ⟨hf.1, hf.2.1.neg, hf.2.2.1.mono fun _ hx ↦ by simpa using hx, fun α hα ↦
    let ⟨w, hw, hwb⟩ := hf.2.2.2 α hα
    ⟨-w, by simpa using hw.const_smul (-1), hwb.mono fun _ hx ↦ by simpa using hx⟩⟩

/-- Closure of `MemSobolevBall` under addition (summing the radii). -/
lemma MemSobolevBall.add {d m : ℕ} {M₁ M₂ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemSobolevBall m M₁ X f) (hg : MemSobolevBall m M₂ X g) :
    MemSobolevBall m (M₁ + M₂) X (f + g) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, ?_, fun α hα ↦ ?_⟩
  · filter_upwards [hf.2.2.1, hg.2.2.1] with x h1 h2 using
      (abs_add_le _ _).trans (add_le_add h1 h2)
  · obtain ⟨wf, hwf, h1⟩ := hf.2.2.2 α hα; obtain ⟨wg, hwg, h2⟩ := hg.2.2.2 α hα
    exact ⟨wf + wg, hwf.add hwg, by
      filter_upwards [h1, h2] with x a b using (abs_add_le _ _).trans (add_le_add a b)⟩

/-- Closure of `MemSobolevBall` under subtraction (summing the radii). -/
lemma MemSobolevBall.sub {d m : ℕ} {M₁ M₂ : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemSobolevBall m M₁ X f) (hg : MemSobolevBall m M₂ X g) :
    MemSobolevBall m (M₁ + M₂) X (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Closure of `MemSobolevBall` under scalar multiplication. -/
lemma MemSobolevBall.smul {d m : ℕ} {M : ℝ} (c : ℝ) {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemSobolevBall m M X f) :
    MemSobolevBall m (|c| * M) X (c • f) := by
  refine ⟨mul_nonneg (abs_nonneg c) hf.1, hf.2.1.const_smul c, ?_, fun α hα ↦ ?_⟩
  · filter_upwards [hf.2.2.1] with x hx
    simpa [abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  · obtain ⟨w, hw, hwb⟩ := hf.2.2.2 α hα
    exact ⟨c • w, hw.const_smul c, by
      filter_upwards [hwb] with x hx
      simpa [abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg c)⟩

/-- Globally `C^m` functions whose multi-index derivatives of order `≤ m` are bounded by `M` on
`X` belong to `MemSobolevBall m M X`. -/
theorem memSobolevBall_of_contDiff {d m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ m f)
    (hbnd : ∀ x ∈ X, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m → |euclidMultiIndexDeriv α f x| ≤ M) :
    MemSobolevBall m M X f := by
  refine ⟨hM, hf.continuous.aestronglyMeasurable, ?_, fun α hα ↦ ?_⟩
  · rw [ae_restrict_iff' hX]
    exact Eventually.of_forall fun x hx ↦ by simpa using hbnd x hx 0 (by simp)
  · refine ⟨euclidMultiIndexDeriv α f,
      hasMultiIndexWeakDerivOn_of_contDiff (interior X) α
        (hf.of_le (by exact_mod_cast hα)), ?_⟩
    rw [ae_restrict_iff' measurableSet_interior]
    exact Eventually.of_forall fun x hx ↦ hbnd x (interior_subset hx) α hα

/-- Functions `ContDiffOn ℝ m f (interior X)` whose multi-index derivatives of order `≤ m` are
bounded by `M` on `interior X` and with `|f| ≤ M` a.e. on `X` belong to `MemSobolevBall m M X`. -/
theorem memSobolevBall_of_contDiffOn {d m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict X))
    (hf_bnd : ∀ᵐ x ∂(volume.restrict X), |f x| ≤ M)
    (hf : ContDiffOn ℝ m f (interior X))
    (hbnd : ∀ x ∈ interior X, ∀ α : Fin d → ℕ, ∑ i, α i ≤ m →
      |euclidMultiIndexDeriv α f x| ≤ M) :
    MemSobolevBall m M X f := by
  refine ⟨hM, hf_meas, hf_bnd, fun α hα ↦ ?_⟩
  refine ⟨euclidMultiIndexDeriv α f,
    hasMultiIndexWeakDerivOn_of_contDiffOn isOpen_interior α
      (hf.of_le (by exact_mod_cast hα)), ?_⟩
  rw [ae_restrict_iff' measurableSet_interior]
  exact Eventually.of_forall fun x hx ↦ hbnd x hx α hα

/-- Constant functions `|c| ≤ M` belong to `MemSobolevBall m M X`. -/
theorem memSobolevBall_const {d m : ℕ} {M c : ℝ} (hc : |c| ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) :
    MemSobolevBall m M X (fun _ ↦ c) := by
  refine memSobolevBall_of_contDiff ((abs_nonneg c).trans hc) hX contDiff_const fun x _ α _ ↦ ?_
  by_cases h0 : α = 0
  · subst h0; simpa using hc
  · have hex : ∃ j, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext hall)
    obtain ⟨j, hj⟩ := hex
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [euclidMultiIndexDeriv_peel j hb contDiff_const]
    have hzero : euclidCoordDeriv j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
      ext y; simp [euclidCoordDeriv]
    rw [hzero]
    have h0' : euclidMultiIndexDeriv (Function.update α j b) 0 = 0 := by
      have := euclidMultiIndexDeriv_const_smul (Function.update α j b) (0 : ℝ)
        (f := fun _ ↦ (1 : ℝ)) contDiff_const
      simpa using this
    rw [h0', Pi.zero_apply, abs_zero]
    exact (abs_nonneg c).trans hc

/-- The zero function belongs to `MemSobolevBall m M X` whenever `0 ≤ M`. -/
theorem memSobolevBall_zero {d m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) :
    MemSobolevBall m M X 0 :=
  memSobolevBall_const (m := m) (c := 0) (by simpa using hM) hX

/-- Piecewise-linear kink obstruction at order $m = 2$: on a 1D box $[a_0, b_0]$ with an
interior kink $c \in (a_0, b_0)$, the function $x \mapsto \max(0, x_0 - c)$ does not lie in
$W^{2,\infty}_M([a_0, b_0])$ for any $M \in \mathbb{R}$. -/
theorem not_memSobolevBall_two_max_sub {a b : Fin 1 → ℝ} {c : ℝ}
    (hac : a 0 < c) (hcb : c < b 0) (M : ℝ) :
    ¬ MemSobolevBall 2 M (euclidBox a b)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (x.ofLp 0 - c)) := by
  intro hmem
  have hM : 0 ≤ M := hmem.1
  let α : Fin 1 → ℕ := fun _ ↦ 2
  obtain ⟨w, hwd, hwb⟩ := hmem.2.2.2 α (by simp [α])
  rw [interior_euclidBox] at hwd hwb
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let r : ℝ := min (min ((c - a 0) / 2) ((b 0 - c) / 2)) (1 / (2 * M + 1))
  have hr_pos : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hr_le : r ≤ min ((c - a 0) / 2) ((b 0 - c) / 2) := min_le_left _ _
  have hr_lt1 : r < c - a 0 := by linarith [hr_le, min_le_left ((c - a 0) / 2) ((b 0 - c) / 2)]
  have hr_lt2 : r < b 0 - c := by linarith [hr_le, min_le_right ((c - a 0) / 2) ((b 0 - c) / 2)]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ψ ((x.ofLp 0 - c) / r)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ψ.contDiff.comp ((proj0.contDiff.sub contDiff_const).div_const r)
  have hφ_supp : Function.support φ ⊆ closedBall (WithLp.toLp 2 fun _ : Fin 1 ↦ c) r := by
    intro x hx
    have hs : (x.ofLp 0 - c) / r ∈ Function.support ψ := by
      simpa [φ, Function.mem_support] using hx
    rw [ψ.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos hr_pos, div_lt_one hr_pos] at hs
    simpa [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.default_eq_zero,
      Real.sqrt_sq_eq_abs] using hs.le
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ r) hφ_supp
  have hφ_tsupp : tsupport φ ⊆ openEuclidBox a b :=
    (closure_minimal hφ_supp isClosed_closedBall).trans fun x hx i ↦ by
      fin_cases i
      have hxb : |x.ofLp 0 - c| ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.default_eq_zero,
          Real.sqrt_sq_eq_abs] using hx
      rw [abs_le] at hxb
      change x.ofLp 0 ∈ Ioo (a 0) (b 0)
      exact ⟨by linarith [hxb.1, hr_lt1], by linarith [hxb.2, hr_lt2]⟩
  have hlin (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0 - c) / r) (r⁻¹ • proj0) x := by
    convert ((proj0.hasFDerivAt (x := x)).sub_const c).const_mul r⁻¹ using 1
    ext y; simp [proj0, div_eq_inv_mul]
  have hψ_diff : Differentiable ℝ ψ := (ψ.contDiff (n := 1)).differentiable one_ne_zero
  have hcd_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := (contDiff_infty_iff_deriv.mp ψ.contDiff).2
  have hcd_d2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hcd_d1).2
  have h1_diff : Differentiable ℝ (deriv ψ) :=
    (contDiff_infty.mp hcd_d1 1).differentiable one_ne_zero
  have hderiv1 (x : EuclideanSpace ℝ (Fin 1)) :
      euclidCoordDeriv 0 φ x = r⁻¹ * deriv ψ ((x.ofLp 0 - c) / r) := by
    have hcomp := (hψ_diff ((x.ofLp 0 - c) / r)).hasDerivAt.comp_hasFDerivAt x (hlin x)
    rw [euclidCoordDeriv]
    change (fderiv ℝ (ψ ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0 - c) / r) x)
      (EuclideanSpace.single 0 1) = _
    rw [hcomp.fderiv]; simp [proj0, EuclideanSpace.proj, smul_eq_mul, mul_comm]
  have hderiv2 (x : EuclideanSpace ℝ (Fin 1)) :
      euclidMultiIndexDeriv α φ x = r⁻¹ ^ 2 * deriv (deriv ψ) ((x.ofLp 0 - c) / r) := by
    have hcomp := ((h1_diff ((x.ofLp 0 - c) / r)).hasDerivAt.comp_hasFDerivAt
      x (hlin x)).const_mul r⁻¹
    rw [show euclidMultiIndexDeriv α φ x = euclidCoordDeriv 0 (euclidCoordDeriv 0 φ) x by
        simp [euclidMultiIndexDeriv, α, Fin.foldr_succ], funext hderiv1, euclidCoordDeriv]
    change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
      r⁻¹ * (deriv ψ ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0 - c) / r) y) x)
      (EuclideanSpace.single 0 1) = _
    rw [hcomp.fderiv]; simp [proj0, EuclideanSpace.proj, smul_eq_mul]; ring
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he1_mp : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have he1_pre : e1 ⁻¹' openEuclidBox a b = Ioo (a 0) (b 0) := by ext t; simp [e1]
  have hwd_eq := hwd.2.2 φ hφ_cs hφ_cd hφ_tsupp
  have hlhs_val : (∫ x in openEuclidBox a b,
      max 0 (x.ofLp 0 - c) * euclidMultiIndexDeriv α φ x) = 1 := by
    rw [← he1_mp.setIntegral_preimage_emb e1.measurableEmbedding _ (openEuclidBox a b), he1_pre]
    simp only [show ∀ t : ℝ, (e1 t).ofLp 0 = t from fun _ ↦ rfl, hderiv2]
    have hcr_lt : c + 2 * r ≤ b 0 := by linarith [hr_le.trans (min_le_right _ _)]
    have hint_all : IntervalIntegrable
        (fun t : ℝ ↦ max 0 (t - c) * (r⁻¹ ^ 2 * deriv (deriv ψ) ((t - c) / r))) volume
        (a 0) (b 0) :=
      ((continuous_const.max (continuous_id.sub continuous_const)).mul
        (continuous_const.mul (hcd_d2.continuous.comp
          ((continuous_id.sub continuous_const).div_const r)))).intervalIntegrable _ _
    have hsub1 : uIcc (a 0) c ⊆ uIcc (a 0) (b 0) := by
      rw [uIcc_of_le hac.le, uIcc_of_le (hac.trans hcb).le]; exact Icc_subset_Icc_right hcb.le
    have hsub2 : uIcc c (b 0) ⊆ uIcc (a 0) (b 0) := by
      rw [uIcc_of_le hcb.le, uIcc_of_le (hac.trans hcb).le]; exact Icc_subset_Icc_left hac.le
    have hsub3 : uIcc c (c + 2 * r) ⊆ uIcc c (b 0) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hcb.le]; exact Icc_subset_Icc_right hcr_lt
    have hsub4 : uIcc (c + 2 * r) (b 0) ⊆ uIcc c (b 0) := by
      rw [uIcc_of_le hcr_lt, uIcc_of_le hcb.le]; exact Icc_subset_Icc_left (by linarith)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hac.trans hcb).le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set hsub1) (hint_all.mono_set hsub2),
      show ∫ t in a 0..c, max 0 (t - c) * (r⁻¹ ^ 2 * deriv (deriv ψ) ((t - c) / r)) = 0 by
        rw [intervalIntegral.integral_of_le hac.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          simp [max_eq_left (show t - c ≤ 0 by linarith [ht.2])],
      zero_add, ← intervalIntegral.integral_add_adjacent_intervals
        ((hint_all.mono_set hsub2).mono_set hsub3) ((hint_all.mono_set hsub2).mono_set hsub4)]
    have hnot_ge (z : ℝ) (hz : 1 < z) : z ∉ tsupport ψ := fun hm ↦ by
      rw [ψ.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hm
      linarith [hm.2, show ψ.rOut = 1 from rfl]
    have htail : ∫ t in (c + 2 * r)..b 0,
        max 0 (t - c) * (r⁻¹ ^ 2 * deriv (deriv ψ) ((t - c) / r)) = 0 := by
      rw [intervalIntegral.integral_of_le hcr_lt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have h0' : deriv ψ =ᶠ[𝓝 ((t - c) / r)] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
          (hnot_ge _ ((one_lt_div hr_pos).mpr (by linarith [ht.1])))] with z hz
        exact deriv_of_notMem_tsupport hz
      simp [h0'.deriv_eq]
    rw [htail, add_zero, intervalIntegral.integral_of_le (show c ≤ c + 2 * r by linarith),
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        by rw [max_eq_right (sub_nonneg.mpr ht.1.le)],
      ← intervalIntegral.integral_of_le (show c ≤ c + 2 * r by linarith)]
    let F : ℝ → ℝ := fun t ↦ (t - c) * r⁻¹ * deriv ψ ((t - c) / r) - ψ ((t - c) / r)
    have hF_deriv (t : ℝ) (_ : t ∈ uIcc c (c + 2 * r)) :
        HasDerivAt F ((t - c) * (r⁻¹ ^ 2 * deriv (deriv ψ) ((t - c) / r))) t := by
      have haff : HasDerivAt (fun s : ℝ ↦ (s - c) / r) r⁻¹ t := by
        simpa [div_eq_inv_mul] using ((hasDerivAt_id t).sub_const c).div_const r
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - c) * r⁻¹) r⁻¹ t := by
        simpa [mul_comm] using ((hasDerivAt_id t).sub_const c).mul_const r⁻¹
      have hd2 : HasDerivAt (fun s : ℝ ↦ deriv ψ ((s - c) / r))
          (deriv (deriv ψ) ((t - c) / r) * r⁻¹) t :=
        HasDerivAt.comp (h₂ := deriv ψ) t ((h1_diff _).hasDerivAt) haff
      have hd3 : HasDerivAt (fun s : ℝ ↦ ψ ((s - c) / r)) (deriv ψ ((t - c) / r) * r⁻¹) t :=
        HasDerivAt.comp (h₂ := fun u : ℝ ↦ ψ u) t ((hψ_diff _).hasDerivAt) haff
      exact ((hd1.mul hd2).sub hd3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((continuous_id.sub continuous_const).mul
        (continuous_const.mul (hcd_d2.continuous.comp
          ((continuous_id.sub continuous_const).div_const r)))).intervalIntegrable _ _)]
    dsimp only [F]
    rw [show (c + 2 * r - c) / r = 2 by field_simp [hr_pos.ne']; ring,
      show (c - c) / r = 0 by ring,
      ψ.zero_of_le_dist (by simp [show ψ.rOut = 1 from rfl]),
      deriv_of_notMem_tsupport (hnot_ge 2 one_lt_two),
      ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)]; ring
  have hrhs_le :
      |(-1 : ℝ) ^ (∑ i : Fin 1, α i) * ∫ x in openEuclidBox a b, w x * φ x| ≤ 2 * M * r := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← he1_mp.setIntegral_preimage_emb e1.measurableEmbedding _ (openEuclidBox a b), he1_pre]
    have hmp_res : MeasurePreserving e1 (volume.restrict (Ioo (a 0) (b 0)))
        (volume.restrict (openEuclidBox a b)) := by
      rw [← he1_pre]; exact he1_mp.restrict_preimage_emb e1.measurableEmbedding _
    have hdom : ∀ᵐ t ∂(volume.restrict (Ioo (a 0) (b 0))),
        ‖w (e1 t) * φ (e1 t)‖ ≤ (Ioo (c - r) (c + r)).indicator (fun _ ↦ M) t := by
      filter_upwards [hmp_res.quasiMeasurePreserving.ae hwb] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hmem_t : t ∈ Ioo (c - r) (c + r)
      · rw [indicator_of_mem hmem_t]
        exact (mul_le_mul ht (by rw [abs_of_nonneg ψ.nonneg]; exact ψ.le_one)
          (abs_nonneg _) hM).trans_eq (mul_one M)
      · rw [indicator_of_notMem hmem_t]
        have hφ0 : φ (e1 t) = 0 := by
          by_contra hne
          have hs : (t - c) / r ∈ Function.support ψ := hne
          rw [ψ.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
            abs_of_pos hr_pos, div_lt_one hr_pos, abs_lt] at hs
          exact hmem_t ⟨by linarith [hs.1, show ψ.rOut = 1 from rfl],
            by linarith [hs.2, show ψ.rOut = 1 from rfl]⟩
        simp [hφ0]
    have hint_ind : Integrable ((Ioo (c - r) (c + r)).indicator (fun _ ↦ M))
        (volume.restrict (Ioo (a 0) (b 0))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const
        (by rw [Measure.restrict_apply measurableSet_Ioo]
            exact ((measure_mono inter_subset_left).trans_lt
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne))
    refine (norm_integral_le_of_norm_le hint_ind hdom).trans ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
      Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) (by linarith)),
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; linarith
  rw [hlhs_val] at hwd_eq
  have h1_le : (1 : ℝ) ≤ 2 * M * r :=
    (by norm_num : (1 : ℝ) = |(1 : ℝ)|).trans_le ((congrArg abs hwd_eq).trans_le hrhs_le)
  have hlt : 2 * M * r < 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
      (by rw [show 2 * M * (1 / (2 * M + 1)) = (2 * M) / (2 * M + 1) by ring]
          exact (div_lt_one (by positivity)).mpr (by linarith))
  linarith

end SobolevBall

end MeasureTheory
