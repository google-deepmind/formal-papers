module

public import PaperLib.Dynamics.NonautonomousDichotomy.ModuleNormCocycle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weighted Bounded Sequence Spaces, Spectral Bands, and Nemytskii Shifts

The Banach space `BoundedSeqSpace S` of two-sided sequences bounded with respect to a sequence of
module norms `S : ℤ → ModuleNorm ℝ X`, coordinate fiber embeddings and evaluations, fiber-preserving
maps, the weighted linear shift equivalence `seqShiftCLE`, complexification modulus spectra,
hyperbolic spectral band decompositions, and `C^1` regularity with global Lipschitz derivative
bounds for the perturbed Nemytskii shift `seqNonlinearShift`.

## Main declarations

* `Dynamics.BoundedSeqSpace`, `Dynamics.seqSingleCLM`, `Dynamics.seqEvalCLM`,
  `Dynamics.IsSeqFiberPreserving`, `Dynamics.seqShiftCLE`: the Banach space `Y_∞(S)` of
  `S`-bounded two-sided sequences, fiber inclusion/evaluation, fiber-preserving maps, and the
  linear shift equivalence `(B^* x)_n = B_{n - 1} x_{n - 1}`.
* `Dynamics.complexModulusSpectrum`, `Dynamics.IsSpectralBandFamily`,
  `Dynamics.HasSpectralBandGap`, `Dynamics.HasNarrowSpectralBands`,
  `Dynamics.spectralHolderBound`, `Dynamics.spectralHolderBound_pos`: complexification modulus
  spectrum, spectral band gap/narrowness predicates, and positivity of the critical Hölder bound.
* `Dynamics.IsSeqC11Perturbation`, `Dynamics.seqNonlinearShift`,
  `Dynamics.contDiff_seqNonlinearShift`: `C^{1,1}` nonautonomous perturbations and `C^1`
  regularity and Fréchet derivative bounds of `(F x)_n = B_{n-1} x_{n-1} + f_{n-1}(x_{n-1})`.

## References

* Lucas Backes, Davor Dragicevic, Wenmeng Zhang, *Smooth linearization of nonautonomous dynamics
  under polynomial behaviour*, arXiv:2210.04804 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped Topology NNReal

/-! ### Weighted sequence Banach space `BoundedSeqSpace S` -/

/-- Two-sided weighted `ℓ^∞` space `Y_∞(S)` of sequences `x : ℤ → X` uniformly bounded with
respect to `S : ℤ → ModuleNorm ℝ X`. -/
@[ext]
structure BoundedSeqSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℤ → ModuleNorm ℝ X) where
  /-- Underlying sequence `ℤ → X`. -/
  toFun : ℤ → X
  /-- Uniform bound on `S n (toFun n)` over `n : ℤ`. -/
  bdd' : ∃ C : ℝ, ∀ n : ℤ, S n (toFun n) ≤ C

namespace BoundedSeqSpace

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : ℤ → ModuleNorm ℝ X}

/-- Function coercion from `BoundedSeqSpace S` to `ℤ → X`. -/
instance instFunLike : FunLike (BoundedSeqSpace S) ℤ X where
  coe := toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Extensionality for `BoundedSeqSpace S`. -/
@[ext] theorem ext_apply {x y : BoundedSeqSpace S} (h : ∀ n : ℤ, x n = y n) : x = y :=
  DFunLike.ext x y h

/-- Coercion of `BoundedSeqSpace.mk` to a function. -/
@[simp, grind =] lemma coe_mk (f : ℤ → X) (hf : ∃ C : ℝ, ∀ n : ℤ, S n (f n) ≤ C) :
    ⇑(mk f hf : BoundedSeqSpace S) = f := rfl

/-- Pointwise evaluation of `BoundedSeqSpace.mk`. -/
@[simp, grind =] lemma mk_apply (f : ℤ → X) (hf : ∃ C : ℝ, ∀ n : ℤ, S n (f n) ≤ C) (n : ℤ) :
    (mk f hf : BoundedSeqSpace S) n = f n := rfl

private lemma bddAbove_range_norm (x : BoundedSeqSpace S) :
    BddAbove (range fun n : ℤ ↦ S n (x n)) :=
  let ⟨C, hC⟩ := x.bdd'; ⟨C, forall_mem_range.mpr hC⟩

/-- Zero element of `BoundedSeqSpace S`. -/
instance instZero : Zero (BoundedSeqSpace S) := ⟨⟨0, 0, fun _ ↦ by simp⟩⟩

/-- Pointwise addition on `BoundedSeqSpace S`. -/
instance instAdd : Add (BoundedSeqSpace S) :=
  ⟨fun x y ↦ ⟨⇑x + ⇑y, let ⟨Cx, hCx⟩ := x.bdd'; let ⟨Cy, hCy⟩ := y.bdd'
    ⟨Cx + Cy, fun n ↦ ((S n).apply_add_le (x n) (y n)).trans (add_le_add (hCx n) (hCy n))⟩⟩⟩

/-- Pointwise negation on `BoundedSeqSpace S`. -/
instance instNeg : Neg (BoundedSeqSpace S) :=
  ⟨fun x ↦ ⟨-⇑x, let ⟨Cx, hCx⟩ := x.bdd'
    ⟨Cx, fun n ↦ by rw [Pi.neg_apply, (S n).apply_neg]; exact hCx n⟩⟩⟩

/-- Pointwise subtraction on `BoundedSeqSpace S`. -/
instance instSub : Sub (BoundedSeqSpace S) :=
  ⟨fun x y ↦ ⟨⇑x - ⇑y, let ⟨Cx, hCx⟩ := x.bdd'; let ⟨Cy, hCy⟩ := y.bdd'
    ⟨Cx + Cy, fun n ↦ ((S n).apply_sub_le (x n) (y n)).trans (add_le_add (hCx n) (hCy n))⟩⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `BoundedSeqSpace S`. -/
instance instSMulNat : SMul ℕ (BoundedSeqSpace S) :=
  ⟨fun k x ↦ ⟨k • ⇑x, let ⟨Cx, hCx⟩ := x.bdd'; ⟨‖(k : ℝ)‖ * max Cx 0, fun n ↦ by
    rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, (S n).apply_smul]
    gcongr; exact (hCx n).trans (le_max_left _ _)⟩⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `BoundedSeqSpace S`. -/
instance instSMulInt : SMul ℤ (BoundedSeqSpace S) :=
  ⟨fun k x ↦ ⟨k • ⇑x, let ⟨Cx, hCx⟩ := x.bdd'; ⟨‖(k : ℝ)‖ * max Cx 0, fun n ↦ by
    rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, (S n).apply_smul]
    gcongr; exact (hCx n).trans (le_max_left _ _)⟩⟩⟩

/-- Pointwise real scalar multiplication on `BoundedSeqSpace S`. -/
instance instSMulReal : SMul ℝ (BoundedSeqSpace S) :=
  ⟨fun c x ↦ ⟨c • ⇑x, let ⟨Cx, hCx⟩ := x.bdd'; ⟨‖c‖ * max Cx 0, fun n ↦ by
    rw [Pi.smul_apply, (S n).apply_smul]; gcongr; exact (hCx n).trans (le_max_left _ _)⟩⟩⟩

/-- Pointwise evaluation of `0 : BoundedSeqSpace S`. -/
@[simp, grind =] lemma zero_apply (n : ℤ) : (0 : BoundedSeqSpace S) n = 0 := rfl

/-- Pointwise evaluation of a sum in `BoundedSeqSpace S`. -/
@[simp, grind =] lemma add_apply (x y : BoundedSeqSpace S) (n : ℤ) : (x + y) n = x n + y n := rfl

/-- Pointwise evaluation of a negation in `BoundedSeqSpace S`. -/
@[simp, grind =] lemma neg_apply (x : BoundedSeqSpace S) (n : ℤ) : (-x) n = -x n := rfl

/-- Pointwise evaluation of a difference in `BoundedSeqSpace S`. -/
@[simp, grind =] lemma sub_apply (x y : BoundedSeqSpace S) (n : ℤ) : (x - y) n = x n - y n := rfl

/-- Pointwise evaluation of a real scalar multiple in `BoundedSeqSpace S`. -/
@[simp, grind =] lemma smul_apply (c : ℝ) (x : BoundedSeqSpace S) (n : ℤ) :
    (c • x) n = c • x n := rfl

/-- Additive commutative group structure on `BoundedSeqSpace S`. -/
instance instAddCommGroup : AddCommGroup (BoundedSeqSpace S) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `BoundedSeqSpace S`. -/
instance instModule : Module ℝ (BoundedSeqSpace S) :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Weighted supremum norm `‖x‖ = sup_{n ∈ ℤ} S n (x n)` on `BoundedSeqSpace S`. -/
noncomputable instance instNorm : Norm (BoundedSeqSpace S) :=
  ⟨fun x ↦ sSup (range fun n : ℤ ↦ S n (x n))⟩

/-- Definitional expansion of the norm on `BoundedSeqSpace S`. -/
lemma norm_def (x : BoundedSeqSpace S) : ‖x‖ = sSup (range fun n : ℤ ↦ S n (x n)) := rfl

/-- Pointwise coordinate bound `S n (x n) ≤ ‖x‖` for `x : BoundedSeqSpace S`. -/
lemma apply_norm_le (x : BoundedSeqSpace S) (n : ℤ) : S n (x n) ≤ ‖x‖ :=
  le_csSup (bddAbove_range_norm x) (mem_range_self n)

/-- Characterization of upper bounds `‖x‖ ≤ C` for `0 ≤ C`. -/
lemma norm_le_iff {x : BoundedSeqSpace S} {C : ℝ} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ n : ℤ, S n (x n) ≤ C :=
  ⟨fun h n ↦ (apply_norm_le x n).trans h, fun h ↦ Real.sSup_le (forall_mem_range.mpr h) hC⟩

/-- Unconditional characterization of upper bounds `‖x‖ ≤ C` on `BoundedSeqSpace S`. -/
lemma norm_le {x : BoundedSeqSpace S} {C : ℝ} : ‖x‖ ≤ C ↔ ∀ n : ℤ, S n (x n) ≤ C :=
  ⟨fun h n ↦ (apply_norm_le x n).trans h,
    fun h ↦ csSup_le (range_nonempty _) (forall_mem_range.mpr h)⟩

private lemma norm_zero_eq : ‖(0 : BoundedSeqSpace S)‖ = 0 :=
  le_antisymm ((norm_le_iff le_rfl).mpr fun _ ↦ by simp)
    (((S 0).apply_nonneg 0).trans (apply_norm_le 0 0))

private lemma norm_add_le_add (x y : BoundedSeqSpace S) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_le.mpr fun n ↦
    ((S n).apply_add_le (x n) (y n)).trans (add_le_add (apply_norm_le x n) (apply_norm_le y n))

private lemma norm_neg_eq (x : BoundedSeqSpace S) : ‖-x‖ = ‖x‖ :=
  le_antisymm
    (norm_le.mpr fun n ↦ by simpa only [neg_apply, (S n).apply_neg] using apply_norm_le x n)
    (norm_le.mpr fun n ↦ by simpa only [neg_apply, (S n).apply_neg] using apply_norm_le (-x) n)

/-- `NormedAddCommGroup` structure on `BoundedSeqSpace S` with `‖x‖ = sup_{n ∈ ℤ} S n (x n)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedSeqSpace S) where
  dist x y := ‖-x + y‖
  dist_self _ := by simp [norm_zero_eq]
  dist_comm x y := by rw [show -x + y = -(-y + x) by abel, norm_neg_eq]
  dist_triangle x y z := by
    rw [show -x + z = (-x + y) + (-y + z) by abel]; exact norm_add_le_add _ _
  eq_of_dist_eq_zero {x y} h := by
    ext n; have hn : S n (-x n + y n) ≤ 0 := by simpa [h] using apply_norm_le (-x + y) n
    exact neg_add_eq_zero.mp
      (((S n).apply_eq_zero_iff).mp (le_antisymm hn ((S n).apply_nonneg _)))
  dist_eq _ _ := rfl

/-- `NormedSpace ℝ` structure on `BoundedSeqSpace S`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedSeqSpace S) where
  norm_smul_le c x :=
    (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg x))).mpr fun n ↦ by
      rw [smul_apply, (S n).apply_smul]; gcongr; exact apply_norm_le x n

/-- Completeness of `BoundedSeqSpace S` when `X` is complete and `IsEquivNormSeq S` holds. -/
instance instCompleteSpace [CompleteSpace X] [IsEquivNormSeq S] :
    CompleteSpace (BoundedSeqSpace S) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ n : ℤ, ∃ z : X, Tendsto (fun i : ℕ ↦ u i n) atTop (𝓝 z) := fun n ↦ by
    obtain ⟨c₁, hc₁, _, _, hbd⟩ := IsEquivNormSeq.equiv_norm (S := S) n
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (c₁ * ε) (mul_pos hc₁ hε)
    refine ⟨N, fun i hi j hj ↦ ?_⟩; rw [dist_eq_norm]
    have h1 : c₁ * ‖u i n - u j n‖ ≤ S n (u i n - u j n) := (hbd (u i n - u j n)).1
    have h2 : S n (u i n - u j n) ≤ ‖u i - u j‖ := apply_norm_le (u i - u j) n
    have h3 : ‖u i - u j‖ < c₁ * ε := by simpa [dist_eq_norm] using hN i hi j hj
    exact lt_of_mul_lt_mul_left (h1.trans_lt (h2.trans_lt h3)) hc₁.le
  choose f hf using hcoord
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range
  have hf_bdd : ∀ n : ℤ, S n (f n) ≤ M := fun n ↦
    le_of_tendsto'
      (((IsEquivNormSeq.equiv_norm (S := S) n).continuous).continuousAt.tendsto.comp (hf n))
      fun i ↦ (apply_norm_le (u i) n).trans (hM (u i) (mem_range_self i))
  let a : BoundedSeqSpace S := ⟨f, M, hf_bdd⟩
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi ↦ ?_⟩; rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).mpr fun n ↦ ?_).trans_lt (half_lt_self hε)
  have hcont : Continuous fun z : X ↦ S n (u i n - z) :=
    ((IsEquivNormSeq.equiv_norm (S := S) n).continuous).comp (continuous_const.sub continuous_id)
  refine le_of_tendsto (hcont.continuousAt.tendsto.comp (hf n))
    (eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
  exact (apply_norm_le (u i - u j) n).trans (by simpa [dist_eq_norm] using (hN i hi j hj).le)

/-- `BoundedSeqSpace S` is nontrivial whenever the fiber space `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (BoundedSeqSpace S) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨⟨fun n ↦ if n = 0 then v else 0, S 0 v, fun n ↦ ?_⟩, 0, fun h ↦ hv ?_⟩
  · split_ifs with hn
    · subst hn; exact le_rfl
    · rw [(S n).apply_zero]; exact (S 0).apply_nonneg v
  · simpa using DFunLike.congr_fun h 0

end Normed

end BoundedSeqSpace

/-! ### Fiber inclusion/evaluation, linear shift, spectral bands, and Nemytskii shift -/

section SequenceOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuous linear inclusion `X →L[ℝ] BoundedSeqSpace S` supported at coordinate `m : ℤ`. -/
noncomputable def seqSingleCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ) :
    X →L[ℝ] BoundedSeqSpace S :=
  let L : X →ₗ[ℝ] BoundedSeqSpace S :=
    { toFun := fun v ↦ ⟨fun n ↦ if n = m then v else 0, S m v, fun n ↦ by
        split_ifs with h
        · subst h; exact le_rfl
        · rw [(S n).apply_zero]; exact (S m).apply_nonneg v⟩
      map_add' := fun v w ↦ by
        ext n
        change (if n = m then v + w else 0) = (if n = m then v else 0) + (if n = m then w else 0)
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext n; change (if n = m then c • v else 0) = c • (if n = m then v else 0)
        split_ifs <;> simp }
  L.mkContinuous (IsEquivNormSeq.equiv_norm (S := S) m).choose_spec.2.choose fun v ↦ by
    have hc₂ := (IsEquivNormSeq.equiv_norm (S := S) m).choose_spec.2.choose_spec
    refine (BoundedSeqSpace.norm_le_iff (mul_nonneg hc₂.1.le (norm_nonneg v))).mpr fun n ↦ ?_
    change S n (if n = m then v else 0) ≤ _
    split_ifs with h
    · subst h; exact (hc₂.2 v).2
    · rw [(S n).apply_zero]; exact mul_nonneg hc₂.1.le (norm_nonneg v)

/-- Pointwise evaluation of `seqSingleCLM S m v` at index `n`. -/
@[simp, grind =] lemma seqSingleCLM_apply (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ)
    (v : X) (n : ℤ) : seqSingleCLM S m v n = if n = m then v else 0 := rfl

/-- The norm of `seqSingleCLM S m v` in `BoundedSeqSpace S` equals `S m v`. -/
@[simp, grind =] lemma norm_seqSingleCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ)
    (v : X) : ‖seqSingleCLM S m v‖ = S m v := by
  refine le_antisymm ((BoundedSeqSpace.norm_le_iff ((S m).apply_nonneg v)).mpr fun n ↦ ?_)
    (by simpa [seqSingleCLM_apply] using BoundedSeqSpace.apply_norm_le (seqSingleCLM S m v) m)
  rw [seqSingleCLM_apply]; split_ifs with h
  · subst h; exact le_rfl
  · rw [(S n).apply_zero]; exact (S m).apply_nonneg v

/-- Continuous linear evaluation `BoundedSeqSpace S →L[ℝ] X` at coordinate `m : ℤ`. -/
noncomputable def seqEvalCLM (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ) :
    BoundedSeqSpace S →L[ℝ] X :=
  let L : BoundedSeqSpace S →ₗ[ℝ] X :=
    { toFun := fun x ↦ x m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous ((IsEquivNormSeq.equiv_norm (S := S) m).choose)⁻¹ fun x ↦ by
    have hc₁ := (IsEquivNormSeq.equiv_norm (S := S) m).choose_spec
    exact (le_inv_mul_iff₀ hc₁.1).mpr
      (((hc₁.2.choose_spec.2 (x m)).1).trans (BoundedSeqSpace.apply_norm_le x m))

/-- Definitional evaluation of `seqEvalCLM S m` at `x : BoundedSeqSpace S`. -/
@[grind =] lemma seqEvalCLM_apply (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ)
    (x : BoundedSeqSpace S) : seqEvalCLM S m x = x m := rfl

/-- Norm bound `S m (seqEvalCLM S m x) ≤ ‖x‖` in the `m`-th fiber norm. -/
lemma apply_seqEvalCLM_le (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (m : ℤ)
    (x : BoundedSeqSpace S) : S m (seqEvalCLM S m x) ≤ ‖x‖ := BoundedSeqSpace.apply_norm_le x m

/-- Evaluating `seqSingleCLM S m v` at `m` recovers `v`. -/
@[simp, grind =] lemma seqEvalCLM_seqSingleCLM_self (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (m : ℤ) (v : X) : seqEvalCLM S m (seqSingleCLM S m v) = v := by simp [seqEvalCLM_apply]

/-- Evaluating `seqSingleCLM S m v` at `k ≠ m` yields `0`. -/
lemma seqEvalCLM_seqSingleCLM_of_ne (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] {k m : ℤ}
    (hne : k ≠ m) (v : X) : seqEvalCLM S k (seqSingleCLM S m v) = 0 := by
  simp [seqEvalCLM_apply, hne]

/-- Predicate that `Φ : BoundedSeqSpace S → BoundedSeqSpace S` is fiber-preserving, i.e., for each
`n : ℤ`, the `n`-th coordinate `(Φ x) n` depends only on `x n`. -/
def IsSeqFiberPreserving {S : ℤ → ModuleNorm ℝ X}
    (Φ : BoundedSeqSpace S → BoundedSeqSpace S) : Prop :=
  ∀ (n : ℤ) (x y : BoundedSeqSpace S), x n = y n → Φ x n = Φ y n

/-- Definitional expansion of `Dynamics.IsSeqFiberPreserving`. -/
lemma isSeqFiberPreserving_def {S : ℤ → ModuleNorm ℝ X}
    (Φ : BoundedSeqSpace S → BoundedSeqSpace S) :
    IsSeqFiberPreserving Φ =
      (∀ (n : ℤ) (x y : BoundedSeqSpace S), x n = y n → Φ x n = Φ y n) := rfl

/-- Characterization of `Dynamics.IsSeqFiberPreserving`. -/
@[simp, grind =] lemma isSeqFiberPreserving_iff {S : ℤ → ModuleNorm ℝ X}
    {Φ : BoundedSeqSpace S → BoundedSeqSpace S} :
    IsSeqFiberPreserving Φ ↔ ∀ (n : ℤ) (x y : BoundedSeqSpace S), x n = y n → Φ x n = Φ y n :=
  Iff.rfl

/-- The identity map on `BoundedSeqSpace S` is fiber-preserving. -/
lemma IsSeqFiberPreserving.id {S : ℤ → ModuleNorm ℝ X} :
    IsSeqFiberPreserving (id : BoundedSeqSpace S → BoundedSeqSpace S) :=
  fun _ _ _ h ↦ h

/-- A fiber-preserving map fixing `0` maps single-coordinate vectors into the same fiber. -/
lemma IsSeqFiberPreserving.apply_seqSingleCLM {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]
    {Φ : BoundedSeqSpace S → BoundedSeqSpace S} (hΦ : IsSeqFiberPreserving Φ) (h0 : Φ 0 = 0)
    (m : ℤ) (v : X) :
    Φ (seqSingleCLM S m v) = seqSingleCLM S m (seqEvalCLM S m (Φ (seqSingleCLM S m v))) := by
  ext n
  rw [seqSingleCLM_apply]
  split_ifs with h
  · subst h; rfl
  · calc Φ (seqSingleCLM S m v) n = Φ 0 n := hΦ n _ 0 (by simp [h])
      _ = 0 := by simp [h0]

/-- The inverse of a fiber-preserving bijection on `BoundedSeqSpace S` is also fiber-preserving. -/
lemma IsSeqFiberPreserving.symm {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S]
    {Φ : BoundedSeqSpace S ≃ BoundedSeqSpace S} (hΦ : IsSeqFiberPreserving Φ) :
    IsSeqFiberPreserving Φ.symm := by
  intro n u w huw
  let x : BoundedSeqSpace S := Φ.symm u
  let y : BoundedSeqSpace S := Φ.symm w
  let z : BoundedSeqSpace S := x + seqSingleCLM S n (y n - x n)
  have hΦz : Φ z = Φ x := by
    ext k
    by_cases hk : k = n
    · subst hk
      have hzy : z k = y k := by simp [z]
      rw [hΦ k z y hzy, Φ.apply_symm_apply, Φ.apply_symm_apply, huw]
    · exact hΦ k z x (by simp [z, hk])
  have hzn : z n = x n := DFunLike.congr_fun (Φ.injective hΦz) n
  have hyn : z n = y n := by simp [z]
  exact (hyn.symm.trans hzn).symm

private lemma shift_fwd_bound {S : ℤ → ModuleNorm ℝ X} {B : ℤ → (X ≃L[ℝ] X)} {K a : ℝ}
    (hKa : HasSeqExpGrowthWith S B K a) (x : BoundedSeqSpace S) (n : ℤ) :
    S n (B (n - 1) (x (n - 1))) ≤ K * Real.exp a * ‖x‖ := by
  have h := hKa.apply_le (n - 1) (x (n - 1)); rw [sub_add_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le x (n - 1))
    (mul_nonneg hKa.1.le (Real.exp_pos a).le))

private lemma shift_inv_bound {S : ℤ → ModuleNorm ℝ X} {B : ℤ → (X ≃L[ℝ] X)} {K a : ℝ}
    (hKa : HasSeqExpGrowthWith S B K a) (y : BoundedSeqSpace S) (n : ℤ) :
    S n ((B n).symm (y (n + 1))) ≤ K * Real.exp a * ‖y‖ :=
  (hKa.symm_apply_le n (y (n + 1))).trans (mul_le_mul_of_nonneg_left
    (BoundedSeqSpace.apply_norm_le y (n + 1)) (mul_nonneg hKa.1.le (Real.exp_pos a).le))

/-- Linear shift equivalence `B^* : BoundedSeqSpace S ≃L[ℝ] BoundedSeqSpace S` given by
`(B^* x)_n = B_{n - 1}(x_{n - 1})` with inverse `(y)_n = B_n⁻¹(y_{n + 1})`. -/
noncomputable def seqShiftCLE (S : ℤ → ModuleNorm ℝ X) (B : ℤ → (X ≃L[ℝ] X))
    (hB : HasSeqExpGrowth S B) : BoundedSeqSpace S ≃L[ℝ] BoundedSeqSpace S :=
  let fwdLin : BoundedSeqSpace S →ₗ[ℝ] BoundedSeqSpace S :=
    { toFun := fun x ↦ ⟨fun n ↦ B (n - 1) (x (n - 1)), by
        obtain ⟨K, a, hKa⟩ := hB; exact ⟨K * Real.exp a * ‖x‖, shift_fwd_bound hKa x⟩⟩
      map_add' := fun x y ↦ by ext n; exact map_add (B (n - 1)) (x (n - 1)) (y (n - 1))
      map_smul' := fun c x ↦ by ext n; exact map_smul (B (n - 1)) c (x (n - 1)) }
  let invLin : BoundedSeqSpace S →ₗ[ℝ] BoundedSeqSpace S :=
    { toFun := fun y ↦ ⟨fun n ↦ (B n).symm (y (n + 1)), by
        obtain ⟨K, a, hKa⟩ := hB; exact ⟨K * Real.exp a * ‖y‖, shift_inv_bound hKa y⟩⟩
      map_add' := fun x y ↦ by ext n; exact map_add (B n).symm (x (n + 1)) (y (n + 1))
      map_smul' := fun c x ↦ by ext n; exact map_smul (B n).symm c (x (n + 1)) }
  have hcont_fwd : Continuous fwdLin := by
    obtain ⟨K, a, hKa⟩ := hB
    refine (fwdLin.mkContinuous (K * Real.exp a) fun x ↦ ?_).continuous
    exact (BoundedSeqSpace.norm_le_iff
      (mul_nonneg (mul_nonneg hKa.1.le (Real.exp_pos a).le) (norm_nonneg x))).mpr
      (shift_fwd_bound hKa x)
  have hcont_inv : Continuous invLin := by
    obtain ⟨K, a, hKa⟩ := hB
    refine (invLin.mkContinuous (K * Real.exp a) fun y ↦ ?_).continuous
    exact (BoundedSeqSpace.norm_le_iff
      (mul_nonneg (mul_nonneg hKa.1.le (Real.exp_pos a).le) (norm_nonneg y))).mpr
      (shift_inv_bound hKa y)
  ContinuousLinearEquiv.ofContinuousLinearMap
    { toLinearMap := fwdLin, cont := hcont_fwd } { toLinearMap := invLin, cont := hcont_inv }
    (ContinuousLinearMap.ext fun y ↦ by ext n; dsimp [fwdLin, invLin]; rw [sub_add_cancel]; simp)
    (ContinuousLinearMap.ext fun x ↦ by
      ext n; dsimp [fwdLin, invLin]; rw [add_sub_cancel_right]; simp)

/-- Pointwise evaluation of `seqShiftCLE S B hB x` at index `n`. -/
@[simp, grind =] lemma seqShiftCLE_apply (S : ℤ → ModuleNorm ℝ X) (B : ℤ → (X ≃L[ℝ] X))
    (hB : HasSeqExpGrowth S B) (x : BoundedSeqSpace S) (n : ℤ) :
    seqShiftCLE S B hB x n = B (n - 1) (x (n - 1)) := rfl

/-- Pointwise evaluation of `(seqShiftCLE S B hB).symm y` at index `n`. -/
@[simp, grind =] lemma seqShiftCLE_symm_apply (S : ℤ → ModuleNorm ℝ X) (B : ℤ → (X ≃L[ℝ] X))
    (hB : HasSeqExpGrowth S B) (y : BoundedSeqSpace S) (n : ℤ) :
    (seqShiftCLE S B hB).symm y n = (B n).symm (y (n + 1)) := rfl

/-- `seqShiftCLE` shifts `seqSingleCLM S m v` to `seqSingleCLM S (m + 1) (B m v)`. -/
lemma seqShiftCLE_single (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (B : ℤ → (X ≃L[ℝ] X))
    (hB : HasSeqExpGrowth S B) (m : ℤ) (v : X) :
    seqShiftCLE S B hB (seqSingleCLM S m v) = seqSingleCLM S (m + 1) (B m v) := by
  ext n; simp only [seqShiftCLE_apply, seqSingleCLM_apply]
  by_cases h : n = m + 1
  · subst h; simp
  · have h' : n - 1 ≠ m := fun heq ↦ h (by omega); simp [h, h']

end SequenceOperators

/-! ### Complexification modulus spectrum and spectral band conditions -/

section SpectralBands

/-- Modulus spectrum `{‖z‖ : z ∈ σ_ℂ(L_ℂ)} ⊆ ℝ` of the complexification of `L : Y →L[ℝ] Y`. -/
def complexModulusSpectrum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] Y) : Set ℝ := {r : ℝ | ∃ z ∈ spectrum ℂ L.complexify, ‖z‖ = r}

/-- Definitional expansion of `Dynamics.complexModulusSpectrum`. -/
lemma complexModulusSpectrum_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] Y) :
    complexModulusSpectrum L = {r : ℝ | ∃ z ∈ spectrum ℂ L.complexify, ‖z‖ = r} := rfl

/-- Membership characterization for `Dynamics.complexModulusSpectrum`. -/
@[simp, grind =] lemma mem_complexModulusSpectrum_iff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : Y →L[ℝ] Y} {r : ℝ} :
    r ∈ complexModulusSpectrum L ↔ ∃ z ∈ spectrum ℂ L.complexify, ‖z‖ = r := Iff.rfl

/-- Hyperbolic ordered spectral band family `0 < a_0 ≤ b_0 < ⋯ < a_{k-1} ≤ b_{k-1} < 1 <
a_k ≤ b_k < ⋯ < a_{r-1} ≤ b_{r-1}` with `1 ≤ k < r`. -/
def IsSpectralBandFamily (r k : ℕ) (a b : Fin r → ℝ) : Prop :=
  ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r), 0 < a ⟨0, by omega⟩ ∧ (∀ i : Fin r, a i ≤ b i) ∧
    (∀ i j : Fin r, i < j → b i < a j) ∧ b ⟨k - 1, by omega⟩ < 1 ∧ 1 < a ⟨k, hk_lt⟩

/-- Definitional expansion of `Dynamics.IsSpectralBandFamily`. -/
lemma isSpectralBandFamily_def (r k : ℕ) (a b : Fin r → ℝ) :
    IsSpectralBandFamily r k a b = (∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      0 < a ⟨0, by omega⟩ ∧ (∀ i : Fin r, a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
        b ⟨k - 1, by omega⟩ < 1 ∧ 1 < a ⟨k, hk_lt⟩) := rfl

/-- Characterization of `Dynamics.IsSpectralBandFamily`. -/
@[simp, grind =] lemma isSpectralBandFamily_iff {r k : ℕ} {a b : Fin r → ℝ} :
    IsSpectralBandFamily r k a b ↔ ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      0 < a ⟨0, by omega⟩ ∧ (∀ i : Fin r, a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
        b ⟨k - 1, by omega⟩ < 1 ∧ 1 < a ⟨k, hk_lt⟩ := Iff.rfl

/-- Spectral gap condition `max(b_{r-1}, a_0⁻¹) < a_k / b_{k-1}` across the unit circle. -/
def HasSpectralBandGap (r k : ℕ) (a b : Fin r → ℝ) : Prop :=
  ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
    max (b ⟨r - 1, by omega⟩) (a ⟨0, by omega⟩)⁻¹ < a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩

/-- Definitional expansion of `Dynamics.HasSpectralBandGap`. -/
lemma hasSpectralBandGap_def (r k : ℕ) (a b : Fin r → ℝ) :
    HasSpectralBandGap r k a b = (∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      max (b ⟨r - 1, by omega⟩) (a ⟨0, by omega⟩)⁻¹ < a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩) := rfl

/-- Characterization of `Dynamics.HasSpectralBandGap`. -/
@[simp, grind =] lemma hasSpectralBandGap_iff {r k : ℕ} {a b : Fin r → ℝ} :
    HasSpectralBandGap r k a b ↔ ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      max (b ⟨r - 1, by omega⟩) (a ⟨0, by omega⟩)⁻¹ < a ⟨k, hk_lt⟩ / b ⟨k - 1, by omega⟩ :=
  Iff.rfl

/-- Band-narrowness non-resonance condition `b_i / a_i < b_{k-1}⁻¹` for `i < k` and
`b_j / a_j < a_k` for `k ≤ j`. -/
def HasNarrowSpectralBands (r k : ℕ) (a b : Fin r → ℝ) : Prop :=
  ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
    (∀ i : Fin r, i.val < k → b i / a i < (b ⟨k - 1, by omega⟩)⁻¹) ∧
    (∀ j : Fin r, k ≤ j.val → b j / a j < a ⟨k, hk_lt⟩)

/-- Definitional expansion of `Dynamics.HasNarrowSpectralBands`. -/
lemma hasNarrowSpectralBands_def (r k : ℕ) (a b : Fin r → ℝ) :
    HasNarrowSpectralBands r k a b = (∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      (∀ i : Fin r, i.val < k → b i / a i < (b ⟨k - 1, by omega⟩)⁻¹) ∧
      (∀ j : Fin r, k ≤ j.val → b j / a j < a ⟨k, hk_lt⟩)) := rfl

/-- Characterization of `Dynamics.HasNarrowSpectralBands`. -/
@[simp, grind =] lemma hasNarrowSpectralBands_iff {r k : ℕ} {a b : Fin r → ℝ} :
    HasNarrowSpectralBands r k a b ↔ ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
      (∀ i : Fin r, i.val < k → b i / a i < (b ⟨k - 1, by omega⟩)⁻¹) ∧
      (∀ j : Fin r, k ≤ j.val → b j / a j < a ⟨k, hk_lt⟩) := Iff.rfl

/-- Critical upper bound `min((log a_k - log b_{k-1}) / log b_{r-1},
(log a_k - log b_{k-1}) / log(a_0⁻¹))` for the Hölder linearization exponent. -/
noncomputable def spectralHolderBound (r k : ℕ) (hk_pos : 1 ≤ k) (hk_lt : k < r)
    (a b : Fin r → ℝ) : ℝ :=
  min ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) / Real.log (b ⟨r - 1, by omega⟩))
    ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) / Real.log (a ⟨0, by omega⟩)⁻¹)

/-- Definitional expansion of `Dynamics.spectralHolderBound`. -/
lemma spectralHolderBound_def (r k : ℕ) (hk_pos : 1 ≤ k) (hk_lt : k < r) (a b : Fin r → ℝ) :
    spectralHolderBound r k hk_pos hk_lt a b =
      min ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) /
          Real.log (b ⟨r - 1, by omega⟩))
        ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) /
          Real.log (a ⟨0, by omega⟩)⁻¹) := rfl

/-- For any hyperbolic ordered spectral band family, `spectralHolderBound` is strictly positive. -/
theorem spectralHolderBound_pos {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (h : IsSpectralBandFamily r k a b) : 0 < spectralHolderBound r k hk_pos hk_lt a b := by
  obtain ⟨_, _, ha0_pos, hab, hsep, hbk_lt, hak_gt⟩ := h
  have ha_pos : ∀ i : Fin r, 0 < a i := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi | hi
    · rwa [show i = ⟨0, by omega⟩ from Fin.ext hi.symm]
    · exact (ha0_pos.trans_le (hab ⟨0, by omega⟩)).trans
        (hsep ⟨0, by omega⟩ i (show (⟨0, by omega⟩ : Fin r) < i from hi))
  have hbk_pos : 0 < b ⟨k - 1, by omega⟩ := (ha_pos _).trans_le (hab _)
  have hnum_pos : 0 < Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩) :=
    sub_pos.mpr (Real.log_lt_log hbk_pos (hbk_lt.trans hak_gt))
  have hbr_gt_one : 1 < b ⟨r - 1, by omega⟩ := by
    rcases eq_or_lt_of_le (show k ≤ r - 1 by omega) with hkr | hkr
    · exact hak_gt.trans_le ((Fin.ext hkr : (⟨k, hk_lt⟩ : Fin r) = ⟨r - 1, by omega⟩) ▸ hab _)
    · exact ((hak_gt.trans_le (hab _)).trans
        (hsep _ _ (show (⟨k, hk_lt⟩ : Fin r) < ⟨r - 1, by omega⟩ from hkr))).trans_le (hab _)
  have ha0_lt_one : a ⟨0, by omega⟩ < 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le (k - 1)) with hk0 | hk0
    · exact (hab _).trans_lt ((Fin.ext hk0 : (⟨0, by omega⟩ : Fin r) = ⟨k - 1, by omega⟩) ▸ hbk_lt)
    · exact ((hab _).trans_lt
        (hsep _ _ (show (⟨0, by omega⟩ : Fin r) < ⟨k - 1, by omega⟩ from hk0))).trans
        ((hab _).trans_lt hbk_lt)
  exact lt_min (div_pos hnum_pos (Real.log_pos hbr_gt_one))
    (div_pos hnum_pos (Real.log_pos ((one_lt_inv₀ ha0_pos).mpr ha0_lt_one)))

end SpectralBands

/-! ### `C^{1,1}` perturbations and smooth Nemytskii shift operator -/

section NonlinearShift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sequence `f : ℤ → X → X` of `C^1` perturbations vanishing to first order at `0` with uniform
weighted derivative bound `η > 0` and Lipschitz-derivative constant `L > 0` with respect to `S`. -/
def IsSeqC11Perturbation (S : ℤ → ModuleNorm ℝ X) (η L : ℝ) (f : ℤ → X → X) : Prop :=
  0 < η ∧ 0 < L ∧ (∀ n : ℤ, ContDiff ℝ 1 (f n)) ∧ (∀ n : ℤ, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
    (∀ (n : ℤ) (x v : X), S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧
    (∀ (n : ℤ) (x y v : X),
      S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v)

/-- Definitional expansion of `Dynamics.IsSeqC11Perturbation`. -/
lemma isSeqC11Perturbation_def (S : ℤ → ModuleNorm ℝ X) (η L : ℝ) (f : ℤ → X → X) :
    IsSeqC11Perturbation S η L f =
      (0 < η ∧ 0 < L ∧ (∀ n : ℤ, ContDiff ℝ 1 (f n)) ∧
        (∀ n : ℤ, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
        (∀ (n : ℤ) (x v : X), S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧
        (∀ (n : ℤ) (x y v : X),
          S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v)) := rfl

/-- Characterization of `Dynamics.IsSeqC11Perturbation`. -/
@[simp, grind =] lemma isSeqC11Perturbation_iff {S : ℤ → ModuleNorm ℝ X} {η L : ℝ}
    {f : ℤ → X → X} : IsSeqC11Perturbation S η L f ↔
      0 < η ∧ 0 < L ∧ (∀ n : ℤ, ContDiff ℝ 1 (f n)) ∧
        (∀ n : ℤ, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
        (∀ (n : ℤ) (x v : X), S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧
        (∀ (n : ℤ) (x y v : X),
          S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v) := Iff.rfl

private lemma moduleNorm_apply_one_le_of_hasDerivAt {ν : ModuleNorm ℝ X} (hν : ν.IsEquivToNorm)
    {g g' : ℝ → X} {C : ℝ} (hg0 : g 0 = 0) (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1, ν (g' t) ≤ C) : ν (g 1) ≤ C := by
  have hcont_ν : Continuous ν := hν.continuous
  obtain ⟨_, _, c₂, hc₂, hupper⟩ := hν
  have hcont_νg : ContinuousOn (fun t ↦ ν (g t)) (Icc 0 1) :=
    hcont_ν.comp_continuousOn fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have h_fenc := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t ↦ ν (g t)) (B := fun t ↦ C * t) (B' := fun _ ↦ C) (a := 0) (b := 1)
    hcont_νg (by simp [hg0]) (continuous_const.mul continuous_id).continuousOn
    (fun t _ ↦ by simpa using (hasDerivWithinAt_id t (Ici t)).const_mul C)
    (fun t ht r hr ↦ ?_)
  · simpa using h_fenc (right_mem_Icc.mpr zero_le_one)
  · have hε : 0 < (r - C) / c₂ := div_pos (sub_pos.mpr hr) hc₂
    have hslope : Tendsto (slope g t) (𝓝[>] t) (𝓝 (g' t)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg t (Ico_subset_Icc_self ht))).mono_left
        (nhdsWithin_mono t fun _ hz ↦ ne_of_gt hz)
    have hev₁ : ∀ᶠ z in 𝓝[>] t, ‖slope g t z - g' t‖ < (r - C) / c₂ := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hslope) _ hε
    have hev₂ : ∀ᶠ z in 𝓝[>] t, t < z := eventually_nhdsWithin_of_forall fun _ hz ↦ hz
    refine (hev₁.and hev₂).frequently.mono fun z ⟨hz_dist, htz⟩ ↦ ?_
    have hpos : 0 < z - t := sub_pos.mpr htz
    calc slope (fun s ↦ ν (g s)) t z
        = (z - t)⁻¹ * (ν (g z) - ν (g t)) := by simp only [slope_def_field, div_eq_inv_mul]
      _ ≤ (z - t)⁻¹ * ν (g z - g t) := by
          gcongr; exact (le_abs_self _).trans (ν.abs_sub_apply_le (g z) (g t))
      _ = ν (g' t + (slope g t z - g' t)) := by
          rw [add_sub_cancel, slope_def_module, ν.apply_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos)]
      _ ≤ ν (g' t) + ν (slope g t z - g' t) := ν.apply_add_le _ _
      _ ≤ C + c₂ * ‖slope g t z - g' t‖ := add_le_add (hbound t ht) (hupper _).2
      _ < C + c₂ * ((r - C) / c₂) := by gcongr
      _ = r := by rw [mul_div_cancel₀ _ hc₂.ne']; ring

private lemma perturbation_apply_le {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S] {η L : ℝ}
    {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f) (k : ℤ) (x : X) :
    S (k + 1) (f k x) ≤ η * S k x := by
  have hdiff : Differentiable ℝ (f k) := (hf.2.2.1 k).differentiable one_ne_zero
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f k (s • x)) (fderiv ℝ (f k) (t • x) x) t := fun t _ ↦
    HasFDerivAt.comp_hasDerivAt t (hdiff (t • x)).hasFDerivAt
      (by simpa using (hasDerivAt_id t).smul_const x)
  simpa using moduleNorm_apply_one_le_of_hasDerivAt
    (IsEquivNormSeq.equiv_norm (S := S) (k + 1)) (by simp [(hf.2.2.2.1 k).1]) hg
    fun t _ ↦ hf.2.2.2.2.1 k (t • x) x

private lemma perturbation_taylor_le {S : ℤ → ModuleNorm ℝ X} [IsEquivNormSeq S] {η L : ℝ}
    {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f) (k : ℤ) (x v : X) :
    S (k + 1) (f k (x + v) - f k x - fderiv ℝ (f k) x v) ≤ L * S k v ^ 2 := by
  have hdiff : Differentiable ℝ (f k) := (hf.2.2.1 k).differentiable one_ne_zero
  let g : ℝ → X := fun s ↦ f k (x + s • v) - f k x - s • fderiv ℝ (f k) x v
  let g' : ℝ → X := fun s ↦ (fderiv ℝ (f k) (x + s • v) - fderiv ℝ (f k) x) v
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f k (x + s • v)) (fderiv ℝ (f k) (x + t • v) v) t :=
      HasFDerivAt.comp_hasDerivAt t (hdiff (x + t • v)).hasFDerivAt
        (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ (f k) x v) (fderiv ℝ (f k) x v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ (f k) x v)
    change HasDerivAt g (fderiv ℝ (f k) (x + t • v) v - fderiv ℝ (f k) x v) t
    exact (h1.sub_const (f k x)).sub h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, S (k + 1) (g' t) ≤ L * S k v ^ 2 := fun t ht ↦ by
    calc S (k + 1) (g' t) ≤ L * S k ((x + t • v) - x) * S k v := hf.2.2.2.2.2 k (x + t • v) x v
      _ = L * (‖t‖ * S k v) * S k v := by rw [add_sub_cancel_left, (S k).apply_smul]
      _ ≤ L * (1 * S k v) * S k v := by
          have ht1 : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.le
          have hL : 0 ≤ L := hf.2.1.le; gcongr
      _ = L * S k v ^ 2 := by ring
  simpa [g] using moduleNorm_apply_one_le_of_hasDerivAt
    (IsEquivNormSeq.equiv_norm (S := S) (k + 1)) (by simp [g]) hg hbound

/-- Perturbed nonautonomous Nemytskii shift `(F x)_n = B_{n-1}(x_{n-1}) + f_{n-1}(x_{n-1})` on
`BoundedSeqSpace S`. -/
noncomputable def seqNonlinearShift (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) : BoundedSeqSpace S → BoundedSeqSpace S := fun x ↦
  ⟨fun n ↦ B (n - 1) (x (n - 1)) + f (n - 1) (x (n - 1)), by
    obtain ⟨K, a, hKa⟩ := hB; refine ⟨(K * Real.exp a + η) * ‖x‖, fun n ↦ ?_⟩
    have h2 := perturbation_apply_le hf (n - 1) (x (n - 1)); rw [sub_add_cancel] at h2
    calc S n (B (n - 1) (x (n - 1)) + f (n - 1) (x (n - 1)))
        ≤ S n (B (n - 1) (x (n - 1))) + S n (f (n - 1) (x (n - 1))) := (S n).apply_add_le _ _
      _ ≤ K * Real.exp a * ‖x‖ + η * ‖x‖ := add_le_add (shift_fwd_bound hKa x n)
          (h2.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le x (n - 1)) hf.1.le))
      _ = (K * Real.exp a + η) * ‖x‖ := by ring⟩

/-- Pointwise evaluation of `seqNonlinearShift S B hB hf x` at index `n`. -/
@[simp, grind =] lemma seqNonlinearShift_apply (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x : BoundedSeqSpace S) (n : ℤ) :
    seqNonlinearShift S B hB hf x n = B (n - 1) (x (n - 1)) + f (n - 1) (x (n - 1)) := rfl

/-- `seqNonlinearShift` fixes `0`. -/
@[simp] lemma seqNonlinearShift_zero (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) : seqNonlinearShift S B hB hf 0 = 0 := by
  ext n; simp [(hf.2.2.2.1 (n - 1)).1]

/-- `seqNonlinearShift` sends `seqSingleCLM S m v` to `seqSingleCLM S (m + 1) (B m v + f m v)`. -/
lemma seqNonlinearShift_single (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (B : ℤ → (X ≃L[ℝ] X))
    (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f)
    (m : ℤ) (v : X) : seqNonlinearShift S B hB hf (seqSingleCLM S m v) =
      seqSingleCLM S (m + 1) (B m v + f m v) := by
  ext n; simp only [seqNonlinearShift_apply, seqSingleCLM_apply]
  by_cases h : n = m + 1
  · subst h; simp
  · have h' : n - 1 ≠ m := fun heq ↦ h (by omega); simp [h, h', (hf.2.2.2.1 (n - 1)).1]

private noncomputable def seqPerturbationFDerivCLM (S : ℤ → ModuleNorm ℝ X) {η L : ℝ}
    {f : ℤ → X → X} (hf : IsSeqC11Perturbation S η L f) (x : BoundedSeqSpace S) :
    BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S :=
  let hbd (v : BoundedSeqSpace S) (n : ℤ) :
      S n (fderiv ℝ (f (n - 1)) (x (n - 1)) (v (n - 1))) ≤ η * ‖v‖ := by
    have h := hf.2.2.2.2.1 (n - 1) (x (n - 1)) (v (n - 1)); rw [sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le v (n - 1)) hf.1.le)
  let lin : BoundedSeqSpace S →ₗ[ℝ] BoundedSeqSpace S :=
    { toFun := fun v ↦ ⟨fun n ↦ fderiv ℝ (f (n - 1)) (x (n - 1)) (v (n - 1)), η * ‖v‖, hbd v⟩
      map_add' := fun v w ↦ by
        ext n; exact map_add (fderiv ℝ (f (n - 1)) (x (n - 1))) (v (n - 1)) (w (n - 1))
      map_smul' := fun c v ↦ by
        ext n; exact map_smul (fderiv ℝ (f (n - 1)) (x (n - 1))) c (v (n - 1)) }
  lin.mkContinuous η fun v ↦
    (BoundedSeqSpace.norm_le_iff (mul_nonneg hf.1.le (norm_nonneg v))).mpr (hbd v)

private lemma hasFDerivAt_seqNonlinearShift (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x : BoundedSeqSpace S) :
    HasFDerivAt (seqNonlinearShift S B hB hf)
      ((seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) +
        seqPerturbationFDerivCLM S hf x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; filter_upwards [Metric.ball_mem_nhds 0 (div_pos hc hf.2.1)] with v hv
  have hv_lt : L * ‖v‖ ≤ c := (le_div_iff₀' hf.2.1).mp (mem_ball_zero_iff.mp hv).le
  have hquad : ‖seqNonlinearShift S B hB hf (x + v) - seqNonlinearShift S B hB hf x -
      ((seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) +
        seqPerturbationFDerivCLM S hf x) v‖ ≤ L * ‖v‖ ^ 2 := by
    refine (BoundedSeqSpace.norm_le_iff (mul_nonneg hf.2.1.le (sq_nonneg ‖v‖))).mpr fun n ↦ ?_
    have hrem : (seqNonlinearShift S B hB hf (x + v) - seqNonlinearShift S B hB hf x -
        ((seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) +
          seqPerturbationFDerivCLM S hf x) v) n =
        f (n - 1) (x (n - 1) + v (n - 1)) - f (n - 1) (x (n - 1)) -
          fderiv ℝ (f (n - 1)) (x (n - 1)) (v (n - 1)) := by
      simp only [BoundedSeqSpace.sub_apply, BoundedSeqSpace.add_apply, seqNonlinearShift_apply,
        add_apply, ContinuousLinearEquiv.coe_coe, seqShiftCLE_apply, map_add]
      change _ + _ - (_ + _) - (_ + fderiv ℝ (f (n - 1)) (x (n - 1)) (v (n - 1))) = _; abel
    rw [hrem]
    have htay := perturbation_taylor_le hf (n - 1) (x (n - 1)) (v (n - 1))
    rw [sub_add_cancel] at htay; refine htay.trans ?_
    have hv_n : S (n - 1) (v (n - 1)) ≤ ‖v‖ := BoundedSeqSpace.apply_norm_le v (n - 1)
    have hL : 0 ≤ L := hf.2.1.le; gcongr
  calc _ ≤ L * ‖v‖ ^ 2 := hquad
    _ = (L * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hv_lt (norm_nonneg v)

/-- Pointwise evaluation of the Fréchet derivative of `seqNonlinearShift S B hB hf`. -/
@[simp] lemma fderiv_seqNonlinearShift_apply (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x v : BoundedSeqSpace S) (n : ℤ) :
    fderiv ℝ (seqNonlinearShift S B hB hf) x v n =
      B (n - 1) (v (n - 1)) + fderiv ℝ (f (n - 1)) (x (n - 1)) (v (n - 1)) := by
  rw [(hasFDerivAt_seqNonlinearShift S B hB hf x).fderiv]; rfl

/-- At `0`, the Fréchet derivative of `seqNonlinearShift` equals `seqShiftCLE`. -/
theorem fderiv_seqNonlinearShift_zero (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) : fderiv ℝ (seqNonlinearShift S B hB hf) 0 =
      (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S) := by
  ext v n; simp [(hf.2.2.2.1 (n - 1)).2]

/-- Uniform operator-norm bound `‖Df(x) - B^*‖ ≤ η` on `BoundedSeqSpace S`. -/
theorem norm_fderiv_seqNonlinearShift_sub_le (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x : BoundedSeqSpace S) :
    ‖fderiv ℝ (seqNonlinearShift S B hB hf) x -
        (seqShiftCLE S B hB : BoundedSeqSpace S →L[ℝ] BoundedSeqSpace S)‖ ≤ η := by
  refine ContinuousLinearMap.opNorm_le_bound _ hf.1.le fun v ↦ ?_
  refine (BoundedSeqSpace.norm_le_iff (mul_nonneg hf.1.le (norm_nonneg v))).mpr fun n ↦ ?_
  simp only [sub_apply, BoundedSeqSpace.sub_apply, fderiv_seqNonlinearShift_apply,
    ContinuousLinearEquiv.coe_coe, seqShiftCLE_apply, add_sub_cancel_left]
  have h := hf.2.2.2.2.1 (n - 1) (x (n - 1)) (v (n - 1)); rw [sub_add_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (BoundedSeqSpace.apply_norm_le v (n - 1)) hf.1.le)

/-- Global `L`-Lipschitz bound on `fderiv ℝ (seqNonlinearShift S B hB hf)`. -/
theorem norm_fderiv_seqNonlinearShift_sub_fderiv_le (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) (x y : BoundedSeqSpace S) :
    ‖fderiv ℝ (seqNonlinearShift S B hB hf) x -
        fderiv ℝ (seqNonlinearShift S B hB hf) y‖ ≤ L * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hf.2.1.le (norm_nonneg (x - y)))
    fun v ↦ ?_
  refine (BoundedSeqSpace.norm_le_iff
    (mul_nonneg (mul_nonneg hf.2.1.le (norm_nonneg (x - y))) (norm_nonneg v))).mpr fun n ↦ ?_
  simp only [sub_apply, BoundedSeqSpace.sub_apply, fderiv_seqNonlinearShift_apply,
    add_sub_add_left_eq_sub]
  rw [← sub_apply (fderiv ℝ (f (n - 1)) (x (n - 1))) (fderiv ℝ (f (n - 1)) (y (n - 1)))]
  have hlip := hf.2.2.2.2.2 (n - 1) (x (n - 1)) (y (n - 1)) (v (n - 1))
  rw [sub_add_cancel] at hlip; refine hlip.trans ?_
  have hxy : S (n - 1) (x (n - 1) - y (n - 1)) ≤ ‖x - y‖ :=
    BoundedSeqSpace.apply_norm_le (x - y) (n - 1)
  have hv : S (n - 1) (v (n - 1)) ≤ ‖v‖ := BoundedSeqSpace.apply_norm_le v (n - 1)
  have hL : 0 ≤ L := hf.2.1.le; gcongr

/-- `seqNonlinearShift S B hB hf` is `C^1` on `BoundedSeqSpace S`. -/
theorem contDiff_seqNonlinearShift (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} {f : ℤ → X → X}
    (hf : IsSeqC11Perturbation S η L f) : ContDiff ℝ 1 (seqNonlinearShift S B hB hf) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_seqNonlinearShift S B hB hf x).differentiableAt, ?_⟩
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hf.2.1.le⟩) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  change ‖fderiv ℝ (seqNonlinearShift S B hB hf) x -
      fderiv ℝ (seqNonlinearShift S B hB hf) y‖ ≤ L * ‖x - y‖
  exact norm_fderiv_seqNonlinearShift_sub_fderiv_le S B hB hf x y

/-- The identically zero map `(n, x) ↦ 0` satisfies `IsSeqC11Perturbation S η L` for all `η > 0`
and `L > 0`. -/
theorem isSeqC11Perturbation_zero (S : ℤ → ModuleNorm ℝ X) {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    IsSeqC11Perturbation S η L (fun _ _ ↦ (0 : X)) := by
  have hf0 : ∀ x : X, fderiv ℝ (fun _ : X ↦ (0 : X)) x = 0 := fun x ↦
    (hasFDerivAt_const (0 : X) x).fderiv
  have hc1 : ContDiff ℝ 1 (fun _ : X ↦ (0 : X)) :=
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hasFDerivAt_const (0 : X) x).differentiableAt,
      (continuous_const : Continuous fun _ : X ↦ (0 : X →L[ℝ] X)).congr fun x ↦ (hf0 x).symm⟩
  refine ⟨hη, hL, fun _ ↦ hc1, fun _ ↦ ⟨rfl, hf0 0⟩, fun n x v ↦ ?_, fun n x y v ↦ ?_⟩
  · rw [hf0 x, zero_apply, (S (n + 1)).apply_zero]
    exact mul_nonneg hη.le ((S n).apply_nonneg v)
  · rw [hf0 x, hf0 y, sub_self, zero_apply, (S (n + 1)).apply_zero]
    exact mul_nonneg (mul_nonneg hL.le ((S n).apply_nonneg (x - y))) ((S n).apply_nonneg v)

/-- For the zero perturbation, `seqNonlinearShift` coincides with `seqShiftCLE`. -/
@[simp] theorem seqNonlinearShift_of_zero (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S]
    (B : ℤ → (X ≃L[ℝ] X)) (hB : HasSeqExpGrowth S B) {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    seqNonlinearShift S B hB (isSeqC11Perturbation_zero S hη hL) = seqShiftCLE S B hB := by
  ext x n; simp

end NonlinearShift

end Dynamics
