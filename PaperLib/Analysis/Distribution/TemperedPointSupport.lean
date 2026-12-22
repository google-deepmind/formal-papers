/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.HyperplaneSupport

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Support

/-!
# Multidimensional Point-Supported Tempered Distributions

This module establishes Laurent Schwartz's structure theorem for tempered distributions supported
at a point in finite-dimensional Euclidean and real normed spaces, together with multi-index
differential calculus on Schwartz space and tempered distributions.

## Main declarations

* `LineDeriv.multiIndexDirections`, `LineDeriv.iteratedLineDerivOp_multiIndexDirections`.
* `SchwartzMap.multiIndexDeriv`, `SchwartzMap.multiIndexDeriv_def`,
  `SchwartzMap.multiIndexDeriv_zero`, `SchwartzMap.multiIndexDeriv_single`,
  `SchwartzMap.multiIndexDeriv_single_apply`, `SchwartzMap.multiIndexDeriv_add`,
  `SchwartzMap.multiIndexDeriv_add_single`, `SchwartzMap.multiIndexDeriv_apply`,
  `SchwartzMap.multiIndexDeriv_eq_iteratedLineDerivOp`,
  `SchwartzMap.tsupport_multiIndexDeriv_subset`,
  `SchwartzMap.lineDerivOp_compSubConstCLM_tempered_point_support`,
  `SchwartzMap.multiIndexDeriv_compSubConstCLM`, `SchwartzMap.fourier_multiIndexDeriv_apply`.
* `TemperedDistribution.multiIndexDeriv`, `TemperedDistribution.multiIndexDeriv_def`,
  `TemperedDistribution.multiIndexDeriv_apply_apply`, `TemperedDistribution.multiIndexDeriv_zero`,
  `TemperedDistribution.multiIndexDeriv_single`,
  `TemperedDistribution.multiIndexDeriv_single_apply`,
  `TemperedDistribution.multiIndexDeriv_add`, `TemperedDistribution.multiIndexDeriv_apply`,
  `TemperedDistribution.multiIndexDeriv_eq_iteratedLineDerivOp`,
  `TemperedDistribution.dsupport_multiIndexDeriv_subset`,
  `TemperedDistribution.hasTemperateGrowth_fourierPoly`,
  `TemperedDistribution.fourier_multiIndexDeriv`,
  `TemperedDistribution.fourier_multiIndexDeriv_delta_zero`.
* `SchwartzMap.constOfSubsingleton`, `SchwartzMap.constOfSubsingleton_apply`,
  `TemperedDistribution.eq_apply_constOfSubsingleton_of_subsingleton`,
  `TemperedDistribution.eq_smul_delta_zero_of_subsingleton`,
  `SchwartzMap.lineDerivOp_hyperplaneRestrictCLM`, `SchwartzMap.lineDerivOp_hyperplaneJetSliceCLM`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_succ_left`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_lineDerivOp`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_zero_delta_zero`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_multiIndexDeriv_delta`,
  `TemperedDistribution.dsupport_sliceCoeff_subset_singleton_zero`,
  `TemperedDistribution.exists_eq_sum_hyperplaneDiracDerivTensor_of_dsupport_subset_singleton_zero`.
* `TemperedDistribution.dsupport_subset_singleton_zero_iff`,
  `TemperedDistribution.dsupport_subset_singleton_iff`,
  `TemperedDistribution.eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero`,
  `TemperedDistribution.linearIndependent_multiIndexDeriv_delta`,
  `TemperedDistribution.exists_eq_sum_iteratedLineDerivOp_delta_of_dsupport_subset_singleton`,
  `TemperedDistribution.dsupport_subset_singleton_iff_basis`,
  `TemperedDistribution.linearIndependent_basis_iteratedLineDerivOp_delta`.
* `TemperedDistribution.dsupport_multiIndexDeriv_delta`,
  `TemperedDistribution.multiIndexDeriv_delta_dimTwo_witness`,
  `TemperedDistribution.not_dsupport_delta_single_subset_zero`.

## References

* Satyajyoti Achar, Md Hasan Ali Biswas, Ramesh Manna, *Characterization of Fourier transform of
  Hilbert space Valued functions*, arXiv:2610.36957 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter LineDeriv LocallyConvex MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff FourierTransform NNReal Real SchwartzMap Topology

/-! ### Shared private helpers and multi-index directional sequences -/

section PrivateHelpers

private lemma map_iterate_eq {X Y : Type*} (Φ : X → Y) (f : X → X) (g : Y → Y)
    (hf : ∀ x, Φ (f x) = g (Φ x)) (k : ℕ) (x : X) :
    Φ (f^[k] x) = g^[k] (Φ x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

private lemma map_foldr_iterate {X Y : Type*} (Φ : X → Y) {n : ℕ}
    (op₁ : Fin n → X → X) (op₂ : Fin n → Y → Y) (m : Fin n → ℕ)
    (hstep : ∀ i x, Φ (op₁ i x) = op₂ i (Φ x)) (x : X) :
    Φ (Fin.foldr n (fun i acc ↦ (op₁ i)^[m i] acc) x) =
      Fin.foldr n (fun i acc ↦ (op₂ i)^[m i] acc) (Φ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Fin.foldr_succ]
    rw [map_iterate_eq Φ (op₁ 0) (op₂ 0) (hstep 0),
      ih (fun i ↦ op₁ i.succ) (fun i ↦ op₂ i.succ) (fun i ↦ m i.succ) (fun i ↦ hstep i.succ)]

private lemma apply_sum_pi_single {X : Type*} {d : ℕ} (op : (Fin d → ℕ) → X → X)
    (v : Fin d → X → X) (h0 : ∀ x, op 0 x = x) (hadd : ∀ α β x, op (α + β) x = op α (op β x))
    (hsing : ∀ j k x, op (Pi.single j k) x = (v j)^[k] x) (α : Fin d → ℕ) (x : X) :
    op α x = Fin.foldr d (fun j acc ↦ (v j)^[α j] acc) x := by
  suffices h : ∀ (n : ℕ) (ι : Fin n → Fin d) (m : Fin n → ℕ) (y : X),
      op (∑ i : Fin n, Pi.single (ι i) (m i)) y =
        Fin.foldr n (fun i acc ↦ (v (ι i))^[m i] acc) y by
    have hα : α = ∑ j : Fin d, Pi.single j (α j) := by ext j; simp
    conv_lhs => rw [hα]
    exact h d id α x
  intro n
  induction n with
  | zero => intro ι m y; simpa using h0 y
  | succ n ih =>
    intro ι m y
    rw [Fin.sum_univ_succ, hadd, Fin.foldr_succ,
      ih (fun i ↦ ι i.succ) (fun i ↦ m i.succ) y, hsing]

private lemma notMem_tsupport_of_open_vanish {X F : Type*} [TopologicalSpace X] [Zero F]
    {g : X → F} {U : Set X} (hU : IsOpen U) (h0 : ∀ x ∈ U, g x = 0) {a : X} (ha : a ∈ U) :
    a ∉ tsupport g := by
  have hsub : Function.support g ⊆ Uᶜ := fun x hx hxU ↦ hx (h0 x hxU)
  exact fun hmem ↦ (closure_minimal hsub hU.isClosed_compl hmem) ha

end PrivateHelpers

namespace LineDeriv

section MultiIndexDirections

private def multiIndexDirsList {V : Type*} {d : ℕ} (v : Fin d → V) (α : Fin d → ℕ) : List V :=
  Fin.foldr d (fun j acc ↦ List.replicate (α j) (v j) ++ acc) []

private theorem length_multiIndexDirsList {V : Type*} {d : ℕ} (v : Fin d → V) (α : Fin d → ℕ) :
    (multiIndexDirsList v α).length = ∑ j : Fin d, α j := by
  induction d with
  | zero => simp [multiIndexDirsList]
  | succ d ih =>
    simp only [multiIndexDirsList, Fin.foldr_succ, List.length_append, List.length_replicate,
      Fin.sum_univ_succ]
    congr 1
    exact ih (v ∘ Fin.succ) (α ∘ Fin.succ)

/-- The canonical list-ordered tuple of `∑ j, α j` directions obtained by repeating each `v j`
exactly `α j` times. -/
def multiIndexDirections {V : Type*} {d : ℕ} (v : Fin d → V) (α : Fin d → ℕ) :
    Fin (∑ j : Fin d, α j) → V :=
  fun i ↦ (multiIndexDirsList v α)[Fin.cast (length_multiIndexDirsList v α).symm i]

private theorem iteratedLineDerivOp_cast {V X : Type*} [LineDeriv V X X] {a b : ℕ} (h : a = b)
    (m : Fin a → V) (x : X) :
    ∂^{fun i : Fin b ↦ m (Fin.cast h.symm i)} x = ∂^{m} x := by subst h; rfl

private theorem iteratedLineDerivOp_list {V X : Type*} [LineDeriv V X X] (l : List V) (x : X) :
    ∂^{fun i : Fin l.length ↦ l[i]} x = l.foldr (fun v acc ↦ ∂_{v} acc) x := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldr_cons, iteratedLineDerivOp_succ_left]
    change ∂_{v} (∂^{fun i : Fin l.length ↦ l[i]} x) = ∂_{v} (l.foldr (fun w acc ↦ ∂_{w} acc) x)
    rw [ih]

private theorem foldr_append {V X : Type*} (f : V → X → X) (l₁ l₂ : List V) (x : X) :
    (l₁ ++ l₂).foldr f x = l₁.foldr f (l₂.foldr f x) := by
  induction l₁ with
  | nil => rfl
  | cons v l₁ ih => simp [ih]

private theorem foldr_replicate {V X : Type*} [LineDeriv V X X] (k : ℕ) (v : V) (x : X) :
    (List.replicate k v).foldr (fun w acc ↦ ∂_{w} acc) x = (∂_{v})^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

/-- Iterating directional derivatives along `multiIndexDirections v α` agrees with folding the
iterated directional derivatives `(∂_{v j})^[α j]` over `j : Fin d`. -/
theorem iteratedLineDerivOp_multiIndexDirections {V X : Type*} [LineDeriv V X X] {d : ℕ}
    (v : Fin d → V) (α : Fin d → ℕ) (x : X) :
    ∂^{multiIndexDirections v α} x = Fin.foldr d (fun j acc ↦ (∂_{v j})^[α j] acc) x := by
  unfold multiIndexDirections
  rw [iteratedLineDerivOp_cast (length_multiIndexDirsList v α)
    (fun i ↦ (multiIndexDirsList v α)[i]) x, iteratedLineDerivOp_list]
  induction d with
  | zero => simp [multiIndexDirsList]
  | succ d ih =>
    simp only [multiIndexDirsList, Fin.foldr_succ, foldr_append, foldr_replicate]
    congr 1
    exact ih (v ∘ Fin.succ) (α ∘ Fin.succ)

end MultiIndexDirections

end LineDeriv

/-! ### Multi-index partial derivatives on Schwartz space -/

namespace SchwartzMap

section MultiIndexDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem pow_lineDerivOpCLM_apply (v : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F) v) ^ k) f = (∂_{v})^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      LineDeriv.lineDerivOpCLM_apply, Function.iterate_succ_apply']

private theorem commute_lineDerivOpCLM (v w : EuclideanSpace ℝ (Fin d)) :
    Commute
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F) v)
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F) w) := by
  ext f x
  change ∂_{v} (∂_{w} f) x = ∂_{w} (∂_{v} f) x
  rw [SchwartzMap.lineDerivOp_comm f v w]

private theorem commute_pow_single_lineDerivOpCLM (α : Fin d → ℕ) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      (Function.onFun Commute fun j ↦
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
          (EuclideanSpace.single j (1 : ℝ))) ^ α j) :=
  fun i _ j _ _ ↦ (commute_lineDerivOpCLM _ _).pow_pow (α i) (α j)

/-- The multi-index partial derivative `∂^α` on `𝓢(EuclideanSpace ℝ (Fin d), F)` as a continuous
`ℂ`-linear endomorphism. -/
def multiIndexDeriv (α : Fin d → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), F) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), F) :=
  Finset.univ.noncommProd
    (fun j ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
      (EuclideanSpace.single j (1 : ℝ))) ^ α j)
    (commute_pow_single_lineDerivOpCLM α)

/-- Definitional unfolding of `SchwartzMap.multiIndexDeriv`. -/
theorem multiIndexDeriv_def (α : Fin d → ℕ) :
    multiIndexDeriv (d := d) (F := F) α =
      Finset.univ.noncommProd
        (fun j ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
          (EuclideanSpace.single j (1 : ℝ))) ^ α j)
        (fun i _ j _ _ ↦ _root_.Commute.pow_pow (by
          ext f x
          change ∂_{EuclideanSpace.single i (1 : ℝ)}
              (∂_{EuclideanSpace.single j (1 : ℝ)} f) x =
            ∂_{EuclideanSpace.single j (1 : ℝ)}
              (∂_{EuclideanSpace.single i (1 : ℝ)} f) x
          rw [SchwartzMap.lineDerivOp_comm f _ _]) (α i) (α j)) := by
  rfl

/-- The zeroth multi-index derivative is the identity operator. -/
@[simp]
theorem multiIndexDeriv_zero :
    multiIndexDeriv (d := d) (F := F) 0 = ContinuousLinearMap.id ℂ _ :=
  (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ pow_zero _).trans (one_pow _)

/-- A multi-index derivative supported at a single coordinate `j` is the `k`-th power of the
`j`-th coordinate directional derivative. -/
@[simp]
theorem multiIndexDeriv_single (j : Fin d) (k : ℕ) :
    multiIndexDeriv (d := d) (F := F) (Pi.single j k) =
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
        (EuclideanSpace.single j (1 : ℝ))) ^ k := by
  classical
  refine (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j)
    (fun i ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
      (EuclideanSpace.single i (1 : ℝ))) ^ Pi.single j k i)
    (commute_pow_single_lineDerivOpCLM (Pi.single j k))).symm.trans ?_
  refine (congrArg (_ * ·) (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi ↦ by
    simp [Finset.ne_of_mem_erase hi])).trans ?_
  simp

/-- Evaluation of `SchwartzMap.multiIndexDeriv (Pi.single j k)` as an iterate of
`∂_{single j 1}`. -/
theorem multiIndexDeriv_single_apply (j : Fin d) (k : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv (Pi.single j k) f =
      (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[k] f := by
  rw [multiIndexDeriv_single, pow_lineDerivOpCLM_apply]

/-- Multi-index derivatives on Schwartz space compose by adding multi-indices. -/
theorem multiIndexDeriv_add (α β : Fin d → ℕ) :
    multiIndexDeriv (d := d) (F := F) (α + β) =
      multiIndexDeriv α ∘L multiIndexDeriv β := by
  change multiIndexDeriv (α + β) = multiIndexDeriv α * multiIndexDeriv β
  calc multiIndexDeriv (α + β)
      = Finset.univ.noncommProd
          ((fun j ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
            (EuclideanSpace.single j (1 : ℝ))) ^ α j) *
            fun j ↦ (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), F)
              (EuclideanSpace.single j (1 : ℝ))) ^ β j)
          (Finset.noncommProd_mul_distrib_aux (commute_pow_single_lineDerivOpCLM α)
            (commute_pow_single_lineDerivOpCLM β) fun i _ j _ _ ↦
              (commute_lineDerivOpCLM _ _).pow_pow _ _) :=
        Finset.noncommProd_congr rfl (fun j _ ↦ by simp [pow_add]) _
    _ = multiIndexDeriv α * multiIndexDeriv β :=
        Finset.noncommProd_mul_distrib _ _ (commute_pow_single_lineDerivOpCLM α)
          (commute_pow_single_lineDerivOpCLM β) fun i _ j _ _ ↦
            (commute_lineDerivOpCLM _ _).pow_pow _ _

/-- Incrementing a multi-index at coordinate `j` composes with `∂_{single j 1}`. -/
theorem multiIndexDeriv_add_single (α : Fin d → ℕ) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv (α + Pi.single j 1) f =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (multiIndexDeriv α f) := by
  rw [add_comm α (Pi.single j 1), multiIndexDeriv_add, ContinuousLinearMap.comp_apply,
    multiIndexDeriv_single_apply, Function.iterate_one]

/-- Explicit coordinate-fold evaluation of `SchwartzMap.multiIndexDeriv α`. -/
theorem multiIndexDeriv_apply (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv α f =
      Fin.foldr d
        (fun j g ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[α j] g) f :=
  apply_sum_pi_single (fun γ g ↦ multiIndexDeriv γ g)
    (fun j g ↦ LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) g)
    (fun g ↦ by simp)
    (fun γ δ g ↦ by rw [multiIndexDeriv_add, ContinuousLinearMap.comp_apply])
    (fun j k g ↦ multiIndexDeriv_single_apply j k g) α f

/-- `SchwartzMap.multiIndexDeriv α` agrees with the iterated directional derivative along
`LineDeriv.multiIndexDirections (fun j ↦ EuclideanSpace.single j 1) α`. -/
theorem multiIndexDeriv_eq_iteratedLineDerivOp (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv α f =
      ∂^{LineDeriv.multiIndexDirections (fun j ↦ EuclideanSpace.single j (1 : ℝ)) α} f := by
  rw [multiIndexDeriv_apply, LineDeriv.iteratedLineDerivOp_multiIndexDirections]

/-- Multi-index differentiation does not enlarge the topological support of a Schwartz function. -/
theorem tsupport_multiIndexDeriv_subset (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    tsupport (multiIndexDeriv α f : EuclideanSpace ℝ (Fin d) → F) ⊆ tsupport f := by
  rw [multiIndexDeriv_eq_iteratedLineDerivOp]
  exact tsupport_iteratedLineDerivOp_subset _ f

/-- Spatial translation commutes with directional differentiation on Schwartz space. -/
theorem lineDerivOp_compSubConstCLM_tempered_point_support {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m a : E) (φ : 𝓢(E, F)) :
    ∂_{m} (φ.compSubConstCLM ℂ a) = (∂_{m} φ).compSubConstCLM ℂ a := by
  ext x
  rw [lineDerivOp_apply_eq_fderiv, compSubConstCLM_apply, lineDerivOp_apply_eq_fderiv]
  have hcoe : ⇑(φ.compSubConstCLM ℂ a) = fun z : E ↦ φ (z - a) := rfl
  rw [hcoe, fderiv_comp_sub]

/-- Spatial translation commutes with multi-index differentiation on Schwartz space. -/
theorem multiIndexDeriv_compSubConstCLM (α : Fin d → ℕ) (a : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv α (φ.compSubConstCLM ℂ a) = (multiIndexDeriv α φ).compSubConstCLM ℂ a := by
  rw [multiIndexDeriv_apply, multiIndexDeriv_apply]
  exact (map_foldr_iterate (fun ψ : 𝓢(EuclideanSpace ℝ (Fin d), F) ↦ ψ.compSubConstCLM ℂ a)
    (fun j ↦ LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))
    (fun j ↦ LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))) α
    (fun j ψ ↦ (lineDerivOp_compSubConstCLM_tempered_point_support _ a ψ).symm) φ).symm

/-- Pointwise Fourier transform of a multi-index derivative of a Schwartz function. -/
theorem fourier_multiIndexDeriv_apply (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (multiIndexDeriv α f) ξ =
      (∏ j : Fin d, ((2 * π * Complex.I * (ξ j : ℂ)) ^ (α j))) • 𝓕 f ξ := by
  classical
  have hstep : ∀ (j : Fin d) (k : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), F)),
      𝓕 (multiIndexDeriv (Pi.single j k) g) ξ =
        ((2 * π * Complex.I * (ξ j : ℂ)) ^ k) • 𝓕 g ξ := by
    intro j k g
    rw [multiIndexDeriv_single_apply]
    induction k generalizing g with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', fourier_lineDerivOp_apply, ih, smul_smul,
        EuclideanSpace.inner_single_right]
      congr 1; simp only [one_mul, RCLike.conj_to_real, pow_succ']
  suffices h : ∀ s : Finset (Fin d),
      𝓕 (multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) f) ξ =
        (∏ j ∈ s, (2 * π * Complex.I * (ξ j : ℂ)) ^ (α j)) • 𝓕 f ξ by
    have hα : (∑ j : Fin d, Pi.single j (α j)) = α := by ext j; simp
    have h' := h Finset.univ
    rwa [hα] at h'
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, multiIndexDeriv_add, ContinuousLinearMap.comp_apply,
      hstep, ih, smul_smul, Finset.prod_insert hj]

end MultiIndexDeriv

end SchwartzMap

/-! ### Multi-index partial derivatives on tempered distributions -/

namespace TemperedDistribution

section MultiIndexDeriv

variable {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- The multi-index partial derivative `∂^α` on `𝓢'(EuclideanSpace ℝ (Fin d), F)` as a
continuous `ℂ`-linear endomorphism. -/
def multiIndexDeriv (α : Fin d → ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin d), F) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), F) :=
  ((-1 : ℂ) ^ (∑ j : Fin d, α j)) •
    PointwiseConvergenceCLM.precomp F (SchwartzMap.multiIndexDeriv α)

/-- Definitional unfolding of `TemperedDistribution.multiIndexDeriv`. -/
theorem multiIndexDeriv_def (α : Fin d → ℕ) :
    multiIndexDeriv (d := d) (F := F) α =
      ((-1 : ℂ) ^ (∑ j : Fin d, α j)) •
        PointwiseConvergenceCLM.precomp F (SchwartzMap.multiIndexDeriv α) := by
  rfl

/-- Evaluation of `TemperedDistribution.multiIndexDeriv α` on a tempered distribution and a
Schwartz test function. -/
@[simp]
theorem multiIndexDeriv_apply_apply (α : Fin d → ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), F))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    multiIndexDeriv α T φ =
      (-1 : ℂ) ^ (∑ j : Fin d, α j) • T (SchwartzMap.multiIndexDeriv α φ) := by
  rfl

/-- The zeroth multi-index derivative on tempered distributions is the identity operator. -/
@[simp]
theorem multiIndexDeriv_zero :
    multiIndexDeriv (d := d) (F := F) 0 = ContinuousLinearMap.id ℂ _ := by
  ext T φ; simp

/-- A multi-index derivative supported at a single coordinate `j` is the `k`-th power of the
`j`-th coordinate directional derivative. -/
@[simp]
theorem multiIndexDeriv_single (j : Fin d) (k : ℕ) :
    multiIndexDeriv (d := d) (F := F) (Pi.single j k) =
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), F)
        (EuclideanSpace.single j (1 : ℝ))) ^ k := by
  classical
  ext T φ
  induction k generalizing T φ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      LineDeriv.lineDerivOpCLM_apply, lineDerivOp_apply_apply, map_neg, ← ih T]
    simp only [multiIndexDeriv_apply_apply, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    rw [SchwartzMap.multiIndexDeriv_single_apply, Function.iterate_succ_apply,
      ← SchwartzMap.multiIndexDeriv_single_apply, pow_succ', neg_one_mul, neg_smul]

/-- Evaluation of `TemperedDistribution.multiIndexDeriv (Pi.single j k)` as an iterate of
`∂_{single j 1}`. -/
theorem multiIndexDeriv_single_apply (j : Fin d) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv (Pi.single j k) T =
      (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[k] T := by
  rw [multiIndexDeriv_single]
  have hpow : ∀ (m : ℕ) (S : 𝓢'(EuclideanSpace ℝ (Fin d), F)),
      ((LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin d), F)
        (EuclideanSpace.single j (1 : ℝ))) ^ m) S =
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[m] S := fun m S ↦ by
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ihm,
        LineDeriv.lineDerivOpCLM_apply, Function.iterate_succ_apply']
  exact hpow k T

/-- Multi-index derivatives on tempered distributions compose by adding multi-indices. -/
theorem multiIndexDeriv_add (α β : Fin d → ℕ) :
    multiIndexDeriv (d := d) (F := F) (α + β) =
      multiIndexDeriv α ∘L multiIndexDeriv β := by
  ext T φ
  simp only [ContinuousLinearMap.comp_apply, multiIndexDeriv_apply_apply, Pi.add_apply, smul_smul]
  conv_lhs => rw [add_comm α β, SchwartzMap.multiIndexDeriv_add, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_add_distrib, pow_add]

/-- Explicit coordinate-fold evaluation of `TemperedDistribution.multiIndexDeriv α`. -/
theorem multiIndexDeriv_apply (α : Fin d → ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv α T =
      Fin.foldr d
        (fun j S ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[α j] S) T :=
  apply_sum_pi_single (fun γ S ↦ multiIndexDeriv γ S)
    (fun j S ↦ LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) S)
    (fun S ↦ by simp)
    (fun γ δ S ↦ by rw [multiIndexDeriv_add, ContinuousLinearMap.comp_apply])
    (fun j k S ↦ multiIndexDeriv_single_apply j k S) α T

/-- `TemperedDistribution.multiIndexDeriv α` agrees with the iterated directional derivative along
`LineDeriv.multiIndexDirections (fun j ↦ EuclideanSpace.single j 1) α`. -/
theorem multiIndexDeriv_eq_iteratedLineDerivOp (α : Fin d → ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    multiIndexDeriv α T =
      ∂^{LineDeriv.multiIndexDirections (fun j ↦ EuclideanSpace.single j (1 : ℝ)) α} T := by
  rw [multiIndexDeriv_apply, LineDeriv.iteratedLineDerivOp_multiIndexDirections]

/-- Multi-index differentiation does not enlarge the distributional support of a tempered
distribution. -/
theorem dsupport_multiIndexDeriv_subset (α : Fin d → ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    Distribution.dsupport (multiIndexDeriv α T) ⊆ Distribution.dsupport T :=
  Distribution.dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by
    rw [multiIndexDeriv_apply_apply,
      hs (SchwartzMap.multiIndexDeriv α φ)
        ((SchwartzMap.tsupport_multiIndexDeriv_subset α φ).trans hφ), smul_zero]

end MultiIndexDeriv

section FourierMultiIndex

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma hasTemperateGrowth_finset_prod {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i ∈ s, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∏ a ∈ insert i s, f a x) = f i * fun x ↦ ∏ a ∈ s, f a x := by
      ext x; simp [Finset.prod_insert hi]
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

private lemma hasTemperateGrowth_fourierCoord (j : Fin d) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * π * Complex.I * (x j : ℂ)) :=
  (Function.HasTemperateGrowth.const (2 * π * Complex.I)).mul
    (Complex.hasTemperateGrowth_ofReal.comp
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasTemperateGrowth)

/-- The Fourier polynomial `x ↦ ∏ j, (2 * π * i * x j) ^ (α j)` has temperate growth on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasTemperateGrowth_fourierPoly (α : Fin d → ℕ) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ j : Fin d, (2 * π * Complex.I * (x j : ℂ)) ^ (α j)) :=
  hasTemperateGrowth_finset_prod Finset.univ _ fun j _ ↦
    (hasTemperateGrowth_fourierCoord j).pow (α j)

/-- The Fourier transform turns `TemperedDistribution.multiIndexDeriv α` into multiplication by
the polynomial `x ↦ ∏ j, (2 * π * i * x j) ^ (α j)`. -/
theorem fourier_multiIndexDeriv (α : Fin d → ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    𝓕 (multiIndexDeriv α T) =
      smulLeftCLM F
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (2 * π * Complex.I * (x j : ℂ)) ^ (α j))
        (𝓕 T) := by
  classical
  have hstep : ∀ (j : Fin d) (S : 𝓢'(EuclideanSpace ℝ (Fin d), F)),
      𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} S) =
        smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * π * Complex.I * (x j : ℂ))
          (𝓕 S) := by
    intro j S
    rw [fourier_lineDerivOp_eq]
    ext φ
    rw [smul_apply, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply, ← map_smul]
    congr 1
    have hinner :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    ext x
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hinner,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierCoord j)]
    simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, smul_eq_mul]
    ring
  have hsingle : ∀ (j : Fin d) (k : ℕ) (S : 𝓢'(EuclideanSpace ℝ (Fin d), F)),
      𝓕 (multiIndexDeriv (Pi.single j k) S) =
        smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * π * Complex.I * (x j : ℂ)) ^ k)
          (𝓕 S) := by
    intro j k S
    rw [multiIndexDeriv_single_apply]
    induction k with
    | zero =>
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * π * Complex.I * (x j : ℂ)) ^ 0) =
          fun _ ↦ (1 : ℂ) := funext fun _ ↦ pow_zero _
      rw [h1]
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
      change smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * π * Complex.I * (x j : ℂ))
          (smulLeftCLM F ((fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * π * Complex.I * (x j : ℂ)) ^ k)
            (𝓕 S)) = _
      rw [smulLeftCLM_smulLeftCLM_apply ((hasTemperateGrowth_fourierCoord j).pow k)
        (hasTemperateGrowth_fourierCoord j)]
      congr 1
  suffices h : ∀ s : Finset (Fin d),
      𝓕 (multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) T) =
        smulLeftCLM F
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, (2 * π * Complex.I * (x j : ℂ)) ^ (α j))
          (𝓕 T) by
    have hα : (∑ j : Fin d, Pi.single j (α j)) = α := by ext j; simp
    have h' := h Finset.univ
    rwa [hα] at h'
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have htg : Function.HasTemperateGrowth
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (2 * π * Complex.I * (x i : ℂ)) ^ (α i)) :=
      hasTemperateGrowth_finset_prod s _ fun i _ ↦ (hasTemperateGrowth_fourierCoord i).pow (α i)
    rw [Finset.sum_insert hj, multiIndexDeriv_add, ContinuousLinearMap.comp_apply, hsingle, ih]
    change smulLeftCLM F ((fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * π * Complex.I * (x j : ℂ)) ^ α j)
        (smulLeftCLM F (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ i ∈ s, (2 * π * Complex.I * (x i : ℂ)) ^ (α i)) (𝓕 T)) = _
    rw [smulLeftCLM_smulLeftCLM_apply htg ((hasTemperateGrowth_fourierCoord j).pow (α j))]
    refine congrArg (fun f ↦ smulLeftCLM F f (𝓕 T)) (funext fun x ↦ ?_)
    simp [Finset.prod_insert hj, mul_comm]

/-- The Fourier transform of `multiIndexDeriv α (delta 0)` is the polynomial
`x ↦ ∏ j, (2 * π * i * x j) ^ (α j)` regarded as a tempered distribution. -/
theorem fourier_multiIndexDeriv_delta_zero (α : Fin d → ℕ) :
    𝓕 (multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin d)))) =
      (hasTemperateGrowth_fourierPoly α).toTemperedDistribution := by
  rw [fourier_multiIndexDeriv, fourier_delta_zero]
  ext φ
  rw [smulLeftCLM_apply_apply]
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).toTemperedDistribution
      ((SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (2 * π * Complex.I * (x j : ℂ)) ^ α j))
        φ) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ j : Fin d, (2 * π * Complex.I * (x j : ℂ)) ^ α j)) φ) x :=
    MeasureTheory.Measure.toTemperedDistribution_apply (μ := volume) _
  rw [h1, Function.HasTemperateGrowth.toTemperedDistribution_apply volume
      (hasTemperateGrowth_fourierPoly α) φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierPoly α)]
  simp [smul_eq_mul, mul_comm]

end FourierMultiIndex

end TemperedDistribution

/-! ### Subsingleton base case and coordinate-slice lifting -/

namespace SchwartzMap

/-- Constant Schwartz function on a subsingleton normed space. -/
def constOfSubsingleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) : 𝓢(E, F) where
  toFun _ := c
  smooth' := contDiff_const
  decay' k n := ⟨‖c‖, fun x ↦ by
    rw [Subsingleton.elim x 0, norm_zero]
    cases k with
    | zero => cases n <;> simp [iteratedFDeriv_succ_const]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]⟩

/-- Pointwise evaluation of `SchwartzMap.constOfSubsingleton`. -/
@[simp]
theorem constOfSubsingleton_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : E) :
    constOfSubsingleton c x = c := by rfl

private lemma insertNth_zero_single {d : ℕ} (j : Fin (d + 1)) (i : Fin d) :
    WithLp.toLp 2 (j.insertNth (0 : ℝ) (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)))) =
      EuclideanSpace.single (j.succAbove i) (1 : ℝ) := by
  ext r
  refine j.succAboveCases ?_ ?_ r
  · simp [(Fin.succAbove_ne j i).symm]
  · intro k
    simp [Pi.single_apply, Fin.succAbove_right_injective.eq_iff]

/-- Coordinate restriction to `H_j` intertwines `∂_{single i 1}` with
`∂_{single (j.succAbove i) 1}`. -/
theorem lineDerivOp_hyperplaneRestrictCLM {d : ℕ} (j : Fin (d + 1)) (i : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (hyperplaneRestrictCLM j φ) =
      hyperplaneRestrictCLM j (∂_{EuclideanSpace.single (j.succAbove i) (1 : ℝ)} φ) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ({ toFun := fun x' ↦ WithLp.toLp 2 (j.insertNth (0 : ℝ) (WithLp.ofLp x'))
       map_add' := fun _ _ ↦ by ext r; refine j.succAboveCases (by simp) (fun _ ↦ by simp) r
       map_smul' := fun _ _ ↦ by ext r; refine j.succAboveCases (by simp) (fun _ ↦ by simp) r } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap
  ext x'
  rw [lineDerivOp_apply_eq_fderiv, hyperplaneRestrictCLM_apply, lineDerivOp_apply_eq_fderiv]
  have hcoe : ⇑(hyperplaneRestrictCLM j φ) = (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ∘ L :=
    funext fun y' ↦ hyperplaneRestrictCLM_apply j φ y'
  rw [hcoe, ((φ.differentiableAt (x := L x')).hasFDerivAt.comp x' L.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ ⇑φ (L x') (L (EuclideanSpace.single i (1 : ℝ))) =
    fderiv ℝ ⇑φ (L x') (EuclideanSpace.single (j.succAbove i) (1 : ℝ))
  congr 1; exact insertNth_zero_single j i

private theorem lineDerivOp_iterate_comm_schwartz {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v w : V) (k : ℕ) (φ : 𝓢(V, F)) :
    ∂_{v} ((∂_{w})^[k] φ) = (∂_{w})^[k] (∂_{v} φ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, lineDerivOp_comm]

/-- Transverse jet slices along `H_j` intertwine `∂_{single i 1}` with
`∂_{single (j.succAbove i) 1}`. -/
theorem lineDerivOp_hyperplaneJetSliceCLM {d : ℕ} (j : Fin (d + 1)) (i : Fin d) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (hyperplaneJetSliceCLM j k φ) =
      hyperplaneJetSliceCLM j k (∂_{EuclideanSpace.single (j.succAbove i) (1 : ℝ)} φ) := by
  rw [hyperplaneJetSliceCLM_def, hyperplaneJetSliceCLM_def,
    LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    lineDerivOp_hyperplaneRestrictCLM, lineDerivOp_iterate_comm_schwartz]

end SchwartzMap

namespace TemperedDistribution

section SliceLifting

/-- Any tempered distribution on a subsingleton real normed space acts via evaluation on the
constant Schwartz function `1`. -/
theorem eq_apply_constOfSubsingleton_of_subsingleton {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (T : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    T φ = φ 0 • T (SchwartzMap.constOfSubsingleton 1) := by
  have hφ : φ = φ 0 • SchwartzMap.constOfSubsingleton (1 : ℂ) := by
    ext x; rw [Subsingleton.elim x 0]; simp
  conv_lhs => rw [hφ, map_smul]

/-- Every complex tempered distribution on a subsingleton real normed space (in particular on
`EuclideanSpace ℝ (Fin 0)`) is a scalar multiple of `delta 0`. -/
theorem eq_smul_delta_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] (T : 𝓢'(E, ℂ)) :
    T = T (SchwartzMap.constOfSubsingleton 1) • delta (0 : E) := by
  ext φ
  rw [eq_apply_constOfSubsingleton_of_subsingleton, smul_apply, delta_apply, smul_eq_mul, mul_comm]
  rfl

/-- Stepping the transverse order of `hyperplaneDiracDerivTensor` differentiates along `e_j`. -/
theorem hyperplaneDiracDerivTensor_succ_left {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j (k + 1) T =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (hyperplaneDiracDerivTensor j k T) := by
  ext φ
  rw [hyperplaneDiracDerivTensor_apply, SchwartzMap.hyperplaneJetSliceCLM_succ,
    lineDerivOp_apply_apply, map_neg, hyperplaneDiracDerivTensor_apply, pow_succ', neg_one_mul,
    neg_mul]

/-- Tangential differentiation of the slice distribution lifts to `hyperplaneDiracDerivTensor`. -/
theorem hyperplaneDiracDerivTensor_lineDerivOp {d : ℕ} (j : Fin (d + 1)) (i : Fin d) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (∂_{EuclideanSpace.single i (1 : ℝ)} T) =
      ∂_{EuclideanSpace.single (j.succAbove i) (1 : ℝ)} (hyperplaneDiracDerivTensor j k T) := by
  ext φ
  rw [hyperplaneDiracDerivTensor_apply, lineDerivOp_apply_apply, lineDerivOp_apply_apply, map_neg,
    hyperplaneDiracDerivTensor_apply, SchwartzMap.lineDerivOp_hyperplaneJetSliceCLM, map_neg,
    map_neg]

/-- Tensoring `δ_0` at `0` in coordinate `j` with `δ_0` on `ℝ^d` yields `δ_0` on `ℝ^{d+1}`. -/
@[simp]
theorem hyperplaneDiracDerivTensor_zero_delta_zero {d : ℕ} (j : Fin (d + 1)) :
    hyperplaneDiracDerivTensor j 0 (delta (0 : EuclideanSpace ℝ (Fin d))) =
      delta (0 : EuclideanSpace ℝ (Fin (d + 1))) := by
  ext φ
  rw [hyperplaneDiracDerivTensor_apply, pow_zero, one_mul, delta_apply,
    SchwartzMap.hyperplaneJetSliceCLM_apply, Function.iterate_zero_apply, delta_apply]
  congr 1; ext r; refine j.succAboveCases (by simp) (fun _ ↦ by simp) r

/-- Lifting a multi-index Dirac derivative on `ℝ^d` by `hyperplaneDiracDerivTensor 0 k` yields
`multiIndexDeriv (Fin.cons k β) (delta 0)` on `ℝ^{d+1}`. -/
@[simp]
theorem hyperplaneDiracDerivTensor_multiIndexDeriv_delta {d : ℕ} (k : ℕ) (β : Fin d → ℕ) :
    hyperplaneDiracDerivTensor 0 k (multiIndexDeriv β (delta (0 : EuclideanSpace ℝ (Fin d)))) =
      multiIndexDeriv (Fin.cons k β) (delta (0 : EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hleft : ∀ (m : ℕ) (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      hyperplaneDiracDerivTensor (0 : Fin (d + 1)) m S =
        (LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)))^[m]
          (hyperplaneDiracDerivTensor (0 : Fin (d + 1)) 0 S) := fun m S ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [hyperplaneDiracDerivTensor_succ_left, ih, Function.iterate_succ_apply']
  have hfold := map_foldr_iterate (hyperplaneDiracDerivTensor (0 : Fin (d + 1)) 0)
    (fun i : Fin d ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
    (fun i : Fin d ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i.succ (1 : ℝ))) β
    (fun i S ↦ by rw [hyperplaneDiracDerivTensor_lineDerivOp, Fin.succAbove_zero])
    (delta (0 : EuclideanSpace ℝ (Fin d)))
  rw [hleft, multiIndexDeriv_apply, hfold, hyperplaneDiracDerivTensor_zero_delta_zero,
    multiIndexDeriv_apply, Fin.foldr_succ]
  rfl

/-- If `T` is supported in `{0}` and decomposed along hyperplane `H_j` as
`∑ k : Fin (N + 1), hyperplaneDiracDerivTensor j k.val (T_coeff k)`, then every slice distribution
`T_coeff k` is also supported in `{0}`. -/
theorem dsupport_sliceCoeff_subset_singleton_zero {d N : ℕ} {j : Fin (d + 1)}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    {T_coeff : Fin (N + 1) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hT_supp : Distribution.dsupport T ⊆ {0})
    (hT_eq : T = ∑ k : Fin (N + 1), hyperplaneDiracDerivTensor j k.val (T_coeff k))
    (k : Fin (N + 1)) :
    Distribution.dsupport (T_coeff k) ⊆ {0} := by
  intro x' hx'
  by_contra hx'0
  let p : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ({ toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ x (j.succAbove i)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap
  have hvan : Distribution.IsVanishingOn (T_coeff k) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
    intro ψ hψ
    have h0ψ : (0 : EuclideanSpace ℝ (Fin d)) ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :=
      fun h ↦ hψ h rfl
    let φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
      SchwartzMap.completedCoordTensorCLE j
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ (SchwartzMap.taylorCutoff1D k.val) ψ)
    let W : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      p ⁻¹' (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ))ᶜ
    have h0φ : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉
        tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
      notMem_tsupport_of_open_vanish ((isClosed_tsupport _).isOpen_compl.preimage p.continuous)
        (fun x hx ↦ by
          change SchwartzMap.completedCoordTensorCLE j
            (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _
              (SchwartzMap.taylorCutoff1D k.val) ψ) x = 0
          rw [SchwartzMap.completedCoordTensorCLE_tmul]
          change _ * ψ (p x) = 0
          have hψ0 : ψ (p x) = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [hψ0, mul_zero])
        (by simpa [W, p] using h0ψ)
    have hdisj : Disjoint (tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        (Distribution.dsupport T) :=
      Set.disjoint_right.mpr fun x hx hmem ↦ by
        obtain rfl : x = 0 := mem_singleton_iff.mp (hT_supp hx)
        exact h0φ hmem
    have hT0 : T φ = 0 := apply_eq_zero_of_disjoint_dsupport hdisj
    have hsum_eval : T φ = (-1 : ℂ) ^ k.val * T_coeff k ψ := by
      rw [hT_eq, sum_apply]
      calc ∑ m : Fin (N + 1), hyperplaneDiracDerivTensor j m.val (T_coeff m) φ
          = ∑ m : Fin (N + 1), if m = k then (-1 : ℂ) ^ k.val * T_coeff k ψ else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp only [φ]
            rw [hyperplaneDiracDerivTensor_completedCoordTensorCLE_tmul,
              diracDeriv1D_taylorCutoff1D]
            by_cases hmk : m = k
            · subst hmk; simp
            · have hne : m.val ≠ k.val := fun h ↦ hmk (Fin.ext h)
              simp [hmk, hne]
        _ = (-1 : ℂ) ^ k.val * T_coeff k ψ := by simp
    rw [hsum_eval] at hT0
    exact (mul_eq_zero.mp hT0).resolve_left (pow_ne_zero k.val (by norm_num))
  exact Set.disjoint_left.mp (hvan.disjoint_dsupport isClosed_singleton.isOpen_compl) hx'0 hx'

/-- Every `T ∈ 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` with `dsupport T ⊆ {0}` expands as a
finite sum of hyperplane Dirac-derivative tensors `hyperplaneDiracDerivTensor 0 k.val (T_coeff k)`
whose slice coefficients `T_coeff k` satisfy `dsupport (T_coeff k) ⊆ {0}`. -/
theorem exists_eq_sum_hyperplaneDiracDerivTensor_of_dsupport_subset_singleton_zero {d : ℕ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)} (hT : Distribution.dsupport T ⊆ {0}) :
    ∃ (N : ℕ) (T_coeff : Fin (N + 1) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      T = ∑ k : Fin (N + 1), hyperplaneDiracDerivTensor 0 k.val (T_coeff k) ∧
      ∀ k : Fin (N + 1), Distribution.dsupport (T_coeff k) ⊆ {0} := by
  have hflat : T ∈ flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) 0) :=
    mem_flatAnnihilator_of_support_subset
      (hT.trans (singleton_subset_iff.mpr (by simp [SchwartzMap.mem_coordHyperplane_iff])))
  obtain ⟨N, T_coeff, hEq⟩ := exists_eq_sum_hyperplaneDiracDerivTensor_of_mem_flatAnnihilator hflat
  exact ⟨N, T_coeff, hEq, fun k ↦ dsupport_sliceCoeff_subset_singleton_zero hT hEq k⟩

end SliceLifting

end TemperedDistribution

/-! ### Multidimensional point-support structure theorem and linear independence -/

namespace TemperedDistribution

section SupportAndTranslation

private lemma dsupport_add_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (T U : 𝓢'(E, F)) :
    Distribution.dsupport (T + U) ⊆ Distribution.dsupport T ∪ Distribution.dsupport U := by
  intro x hx; by_contra hnot; simp only [mem_union, not_or] at hnot
  obtain ⟨s₁, hs₁, ho₁, hx₁⟩ := (Distribution.notMem_dsupport_iff x).mp hnot.1
  obtain ⟨s₂, hs₂, ho₂, hx₂⟩ := (Distribution.notMem_dsupport_iff x).mp hnot.2
  refine (Distribution.notMem_dsupport_iff x).mpr ⟨s₁ ∩ s₂, ?_, ho₁.inter ho₂, ⟨hx₁, hx₂⟩⟩ hx
  intro φ hφ; change T φ + U φ = 0
  rw [hs₁ φ (hφ.trans inter_subset_left), hs₂ φ (hφ.trans inter_subset_right), add_zero]

private lemma dsupport_sum_subset {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (s : Finset ι) (f : ι → 𝓢'(E, F)) :
    Distribution.dsupport ((∑ i ∈ s, f i : 𝓢'(E, F))) ⊆ ⋃ i ∈ s, Distribution.dsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (∑ i ∈ (∅ : Finset ι), f i) = 0 := Finset.sum_empty
    rw [h0]
    change Distribution.dsupport (0 : 𝓢(E, ℂ) → F) ⊆ _
    rw [Distribution.dsupport_zero]
    exact empty_subset _
  | insert i s hi ih =>
    have hadd : (∑ j ∈ insert i s, f j) = f i + ∑ j ∈ s, f j := Finset.sum_insert hi
    rw [hadd]
    refine (dsupport_add_subset _ _).trans (union_subset
      (subset_iUnion₂_of_subset i (Finset.mem_insert_self i s) Subset.rfl)
      (ih.trans (iUnion₂_subset fun j hj ↦
        subset_iUnion₂_of_subset j (Finset.mem_insert_of_mem hj) Subset.rfl)))

private def shiftDist {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (a : E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ a)

private lemma shiftDist_comp_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (a : E) (T : 𝓢'(E, F)) :
    shiftDist (-a) (shiftDist a T) = T := by
  ext φ; change T ((φ.compSubConstCLM ℂ (-a)).compSubConstCLM ℂ a) = T φ
  rw [SchwartzMap.compSubConstCLM_comp, neg_add_cancel, SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply]

private lemma shiftDist_neg_delta_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) : shiftDist (-a) (delta (0 : E)) = delta a := by
  ext φ
  change delta (0 : E) (φ.compSubConstCLM ℂ (-a)) = delta a φ
  rw [delta_apply, delta_apply, SchwartzMap.compSubConstCLM_apply, zero_sub, neg_neg]

private lemma shiftDist_delta_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) : shiftDist a (delta a) = delta (0 : E) := by
  ext φ
  change delta a (φ.compSubConstCLM ℂ a) = delta (0 : E) φ
  rw [delta_apply, delta_apply, SchwartzMap.compSubConstCLM_apply, sub_self]

private lemma shiftDist_multiIndexDeriv {d : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
    (b : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), F)) :
    shiftDist b (multiIndexDeriv α T) = multiIndexDeriv α (shiftDist b T) := by
  ext φ
  change (multiIndexDeriv α T) (φ.compSubConstCLM ℂ b) =
    multiIndexDeriv α (shiftDist b T) φ
  rw [multiIndexDeriv_apply_apply, multiIndexDeriv_apply_apply,
    SchwartzMap.multiIndexDeriv_compSubConstCLM]
  rfl

private lemma dsupport_shiftDist_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : E} {T : 𝓢'(E, F)} (hT : Distribution.dsupport T ⊆ {a}) :
    Distribution.dsupport (shiftDist b T) ⊆ {a - b} := by
  intro x hx; by_contra hne
  have hvan : Distribution.IsVanishingOn (shiftDist b T) ({a - b}ᶜ) := by
    intro φ hφ
    have ha_not : a ∉ tsupport (φ.compSubConstCLM ℂ b : E → ℂ) :=
      notMem_tsupport_of_open_vanish
        ((isClosed_tsupport _).isOpen_compl.preimage (continuous_id.sub continuous_const))
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz) (fun h ↦ hφ h rfl)
    change T (φ.compSubConstCLM ℂ b) = 0
    exact apply_eq_zero_of_disjoint_dsupport (u := T) (φ := φ.compSubConstCLM ℂ b)
      (Set.disjoint_right.mpr fun y hy hm ↦ ha_not ((mem_singleton_iff.mp (hT hy)) ▸ hm))
  exact Set.disjoint_left.mp (hvan.disjoint_dsupport isClosed_singleton.isOpen_compl) hne hx

private lemma dsupport_shiftDist_subset_singleton_zero_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : E) (T : 𝓢'(E, F)) :
    Distribution.dsupport T ⊆ {a} ↔ Distribution.dsupport (shiftDist a T) ⊆ {0} :=
  ⟨fun h ↦ by simpa [sub_self] using dsupport_shiftDist_subset (b := a) h, fun h ↦ by
    have hback := dsupport_shiftDist_subset (b := -a) h
    rwa [shiftDist_comp_neg, zero_sub, neg_neg] at hback⟩

end SupportAndTranslation

section StructureTheorem

private lemma hyperplaneDiracDerivTensor_sum {d : ℕ} {ι : Type*} (j : Fin (d + 1)) (k : ℕ)
    (s : Finset ι) (T : ι → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (∑ i ∈ s, T i) =
      ∑ i ∈ s, hyperplaneDiracDerivTensor j k (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hyperplaneDiracDerivTensor_add, ih, Finset.sum_insert hi]

/-- **Multidimensional point-support structure theorem at `0`**: a tempered distribution `T` on
`EuclideanSpace ℝ (Fin d)` has distributional support contained in `{0}` if and only if `T` is a
finite linear combination of multi-index derivatives `multiIndexDeriv α (delta 0)`. -/
theorem dsupport_subset_singleton_zero_iff {d : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    Distribution.dsupport T ⊆ {0} ↔
      ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
        T = ∑ α ∈ s, c α • multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin d))) := by
  constructor
  · induction d with
    | zero =>
      intro _
      refine ⟨{Fin.elim0}, fun _ ↦ T (SchwartzMap.constOfSubsingleton 1), ?_⟩
      have h0 : (Fin.elim0 : Fin 0 → ℕ) = 0 := Subsingleton.elim _ _
      rw [Finset.sum_singleton, h0, multiIndexDeriv_zero, ContinuousLinearMap.id_apply]
      exact eq_smul_delta_zero_of_subsingleton T
    | succ d ih =>
      intro hT
      obtain ⟨N, T_coeff, hEq, hcoeff⟩ :=
        exists_eq_sum_hyperplaneDiracDerivTensor_of_dsupport_subset_singleton_zero hT
      have hexp : ∀ k : Fin (N + 1), ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
          T_coeff k = ∑ β ∈ s, c β • multiIndexDeriv β (delta (0 : EuclideanSpace ℝ (Fin d))) :=
        fun k ↦ ih (T_coeff k) (hcoeff k)
      choose s_k c_k hT_k using hexp
      let liftIdx : Fin (N + 1) → (Fin d → ℕ) → (Fin (d + 1) → ℕ) := fun k β ↦ Fin.cons k.val β
      let s : Finset (Fin (d + 1) → ℕ) :=
        Finset.univ.biUnion fun k : Fin (N + 1) ↦ (s_k k).image (liftIdx k)
      let c : (Fin (d + 1) → ℕ) → ℂ := fun α ↦
        if hk : α 0 < N + 1 then c_k ⟨α 0, hk⟩ (Fin.tail α) else 0
      refine ⟨s, c, ?_⟩
      have hdisj : ((Finset.univ : Finset (Fin (N + 1))) : Set (Fin (N + 1))).PairwiseDisjoint
          fun k : Fin (N + 1) ↦ (s_k k).image (liftIdx k) := by
        intro k₁ _ k₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        rintro α h₁ h₂
        obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨β₂, _, heq⟩ := Finset.mem_image.mp h₂
        exact hne (Fin.ext (by simpa [liftIdx] using congrArg (fun f ↦ f 0) heq.symm))
      rw [hEq]
      calc ∑ k : Fin (N + 1), hyperplaneDiracDerivTensor 0 k.val (T_coeff k)
          = ∑ k : Fin (N + 1), ∑ β ∈ s_k k,
              c_k k β • multiIndexDeriv (liftIdx k β)
                (delta (0 : EuclideanSpace ℝ (Fin (d + 1)))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hT_k k, hyperplaneDiracDerivTensor_sum]
            exact Finset.sum_congr rfl fun β _ ↦ by
              rw [hyperplaneDiracDerivTensor_smul, hyperplaneDiracDerivTensor_multiIndexDeriv_delta]
        _ = ∑ k : Fin (N + 1), ∑ α ∈ (s_k k).image (liftIdx k),
              c α • multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin (d + 1)))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_image (fun β₁ _ β₂ _ heq ↦
              funext fun i ↦ by simpa [liftIdx] using congrFun heq i.succ)]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            have hk_lt : liftIdx k β 0 < N + 1 := k.isLt
            have hc_eq : c (liftIdx k β) = c_k k β := by
              dsimp only [c, liftIdx]
              split_ifs with h
              · simp [Fin.tail_cons]
              · exact absurd k.isLt h
            rw [hc_eq]
        _ = ∑ α ∈ s, c α • multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin (d + 1)))) :=
            (Finset.sum_biUnion hdisj).symm
  · rintro ⟨s, c, rfl⟩
    refine (dsupport_sum_subset s
      (fun α ↦ c α • multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin d))))).trans
      (iUnion₂_subset fun α _ ↦ ?_)
    exact (Distribution.dsupport_smul_subset (c α)
        ⇑(multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin d))))).trans
      ((dsupport_multiIndexDeriv_subset α _).trans
        (by rw [Distribution.TemperedDistribution.dsupport_delta]))

/-- **Multidimensional point-support structure theorem**: a tempered distribution `T` on
`EuclideanSpace ℝ (Fin d)` has distributional support contained in `{a}` if and only if `T` is a
finite linear combination of multi-index derivatives `multiIndexDeriv α (delta a)`. -/
theorem dsupport_subset_singleton_iff {d : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (a : EuclideanSpace ℝ (Fin d)) :
    Distribution.dsupport T ⊆ {a} ↔
      ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
        T = ∑ α ∈ s, c α • multiIndexDeriv α (delta a) := by
  rw [dsupport_shiftDist_subset_singleton_zero_iff a T, dsupport_subset_singleton_zero_iff]
  constructor
  · rintro ⟨s, c, h⟩
    refine ⟨s, c, ?_⟩
    calc T = shiftDist (-a) (shiftDist a T) := (shiftDist_comp_neg a T).symm
      _ = shiftDist (-a) (∑ α ∈ s, c α • multiIndexDeriv α (delta 0)) := by rw [h]
      _ = ∑ α ∈ s, c α • multiIndexDeriv α (delta a) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [map_smul, shiftDist_multiIndexDeriv, shiftDist_neg_delta_zero]
  · rintro ⟨s, c, rfl⟩
    refine ⟨s, c, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [map_smul, shiftDist_multiIndexDeriv, shiftDist_delta_self]

private lemma eq_zero_of_sum_smul_multiIndexDeriv_delta_zero :
    ∀ {d : ℕ} {s : Finset (Fin d → ℕ)} {c : (Fin d → ℕ) → ℂ} {α : Fin d → ℕ},
      α ∈ s →
      ∑ γ ∈ s, c γ • multiIndexDeriv γ (delta (0 : EuclideanSpace ℝ (Fin d))) = 0 →
      c α = 0
  | 0, s, c, α, hα, h0 => by
    have hα0 : α = Fin.elim0 := Subsingleton.elim α Fin.elim0
    have hs_eq : s = {Fin.elim0} := by
      ext γ
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim γ _),
        fun hγ ↦ by rw [Finset.mem_singleton.mp hγ, ← hα0]; exact hα⟩
    rw [hs_eq, Finset.sum_singleton] at h0
    have heval := congrArg (fun U : 𝓢'(EuclideanSpace ℝ (Fin 0), ℂ) ↦
      U (SchwartzMap.constOfSubsingleton 1)) h0
    have hδ0 : (Fin.elim0 : Fin 0 → ℕ) = 0 := Subsingleton.elim _ _
    have hδ : multiIndexDeriv (Fin.elim0 : Fin 0 → ℕ) (delta (0 : EuclideanSpace ℝ (Fin 0)))
        (SchwartzMap.constOfSubsingleton 1) = 1 := by
      rw [hδ0, multiIndexDeriv_zero, ContinuousLinearMap.id_apply, delta_apply,
        SchwartzMap.constOfSubsingleton_apply]
    rw [smul_apply, hδ, smul_eq_mul, mul_one, zero_apply] at heval
    rwa [hα0]
  | d + 1, s, c, α, hα, h0 => by
    classical
    let K : Finset ℕ := s.image (fun γ ↦ γ 0)
    let slice : ℕ → Finset (Fin d → ℕ) := fun k ↦ (s.filter fun γ ↦ γ 0 = k).image Fin.tail
    let T_k : ℕ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := fun k ↦
      ∑ β ∈ slice k, c (Fin.cons k β) • multiIndexDeriv β (delta (0 : EuclideanSpace ℝ (Fin d)))
    have hsplit : ∑ γ ∈ s,
          c γ • multiIndexDeriv γ (delta (0 : EuclideanSpace ℝ (Fin (d + 1)))) =
        ∑ k ∈ K, hyperplaneDiracDerivTensor 0 k (T_k k) := by
      have hfib : s = K.biUnion fun k ↦ s.filter (fun γ ↦ γ 0 = k) := by
        ext γ; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, K]
        exact ⟨fun hγ ↦ ⟨γ 0, ⟨γ, hγ, rfl⟩, hγ, rfl⟩, fun ⟨_, _, hγ, _⟩ ↦ hγ⟩
      have hdisj : (K : Set ℕ).PairwiseDisjoint fun k ↦ s.filter (fun γ ↦ γ 0 = k) := by
        intro k₁ _ k₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro γ h₁ h₂; simp only [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)
      conv_lhs => rw [hfib, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [T_k]
      rw [hyperplaneDiracDerivTensor_sum]
      have hinj :
          Set.InjOn Fin.tail
            ((s.filter fun γ ↦ γ 0 = k : Finset (Fin (d + 1) → ℕ)) :
              Set (Fin (d + 1) → ℕ)) := by
        intro γ₁ h₁ γ₂ h₂ heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h₁ h₂
        ext i; refine Fin.cases (h₁.2.trans h₂.2.symm) (fun j ↦ congrFun heq j) i
      dsimp only [slice]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hcons : Fin.cons k (Fin.tail γ) = γ := by
        ext i; refine Fin.cases ((Finset.mem_filter.mp hγ).2).symm (fun _ ↦ rfl) i
      rw [hyperplaneDiracDerivTensor_smul, hyperplaneDiracDerivTensor_multiIndexDeriv_delta, hcons]
    rw [hsplit] at h0
    have hslice0 := eq_zero_of_sum_hyperplaneDiracDerivTensor_eq_zero h0
      (Finset.mem_image_of_mem (fun γ ↦ γ 0) hα)
    have hmem : Fin.tail α ∈ slice (α 0) :=
      Finset.mem_image_of_mem Fin.tail (Finset.mem_filter.mpr ⟨hα, rfl⟩)
    have hcons : Fin.cons (α 0) (Fin.tail α) = α := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    simpa [hcons] using eq_zero_of_sum_smul_multiIndexDeriv_delta_zero hmem hslice0

/-- **Uniqueness of coefficients**: if a finite linear combination of `multiIndexDeriv α (delta a)`
vanishes, then every coefficient is zero. -/
theorem eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {s : Finset (Fin d → ℕ)} {c : (Fin d → ℕ) → ℂ}
    (h : ∑ α ∈ s, c α • multiIndexDeriv α (delta a) = 0) {α : Fin d → ℕ} (hα : α ∈ s) :
    c α = 0 := by
  have h0 : ∑ γ ∈ s, c γ • multiIndexDeriv γ (delta (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
    have hs := congrArg (shiftDist a) h
    rw [map_zero, map_sum] at hs
    refine Eq.trans ?_ hs
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [map_smul, shiftDist_multiIndexDeriv, shiftDist_delta_self]
  exact eq_zero_of_sum_smul_multiIndexDeriv_delta_zero hα h0

/-- **Linear independence of multidimensional Dirac derivatives**: for any `a` in
`EuclideanSpace ℝ (Fin d)`, the family `α ↦ multiIndexDeriv α (delta a)` is `ℂ`-linearly
independent. -/
theorem linearIndependent_multiIndexDeriv_delta {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    LinearIndependent ℂ (fun α : Fin d → ℕ ↦ multiIndexDeriv α (delta a)) :=
  linearIndependent_iff'.mpr fun _ _ h _ hα ↦ eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero h hα

section GeneralFiniteDimensional

private def basisEquivEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv b (Equiv.refl (Fin d))).toContinuousLinearEquiv

private lemma basisEquivEuclidean_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (j : Fin d) :
    basisEquivEuclidean b (EuclideanSpace.single j (1 : ℝ)) = b j := by
  change ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv b (Equiv.refl (Fin d)))
      (EuclideanSpace.single j (1 : ℝ)) = b j
  rw [← EuclideanSpace.basisFun_apply]
  exact Module.Basis.equiv_apply
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis j b (Equiv.refl (Fin d))

private def pullBasisCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    𝓢'(E, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b).symm)

private def pushBasisCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b))

private lemma pushBasisCLM_pullBasisCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (T : 𝓢'(E, ℂ)) :
    pushBasisCLM b (pullBasisCLM b T) = T := by
  ext φ
  change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b).symm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b) φ)) = T φ
  congr 1; ext x; simp

private lemma pullBasisCLM_pushBasisCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    pullBasisCLM b (pushBasisCLM b S) = S := by
  ext ψ
  change S (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b).symm ψ)) = S ψ
  congr 1; ext x; simp

private lemma pushBasisCLM_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pushBasisCLM b (delta x₀) = delta (basisEquivEuclidean b x₀) := by
  ext φ
  change delta x₀ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b) φ) =
    delta (basisEquivEuclidean b x₀) φ
  rw [delta_apply, delta_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply]

private lemma pushBasisCLM_multiIndexDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (α : Fin d → ℕ)
    (S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    pushBasisCLM b (multiIndexDeriv α S) =
      ∂^{LineDeriv.multiIndexDirections b α} (pushBasisCLM b S) := by
  have hline : ∀ (v : EuclideanSpace ℝ (Fin d)) (U : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      pushBasisCLM b (∂_{v} U) = ∂_{basisEquivEuclidean b v} (pushBasisCLM b U) := fun v U ↦ by
    ext φ
    change (∂_{v} U) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (basisEquivEuclidean b) φ) =
      ∂_{basisEquivEuclidean b v} (pushBasisCLM b U) φ
    rw [lineDerivOp_apply_apply, lineDerivOp_apply_apply,
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, map_neg, map_neg]
    rfl
  rw [multiIndexDeriv_apply, LineDeriv.iteratedLineDerivOp_multiIndexDirections]
  exact map_foldr_iterate (pushBasisCLM b)
    (fun j : Fin d ↦ LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))
    (fun j : Fin d ↦ LineDeriv.lineDerivOp (b j)) α
    (fun j U ↦ by rw [hline, basisEquivEuclidean_single]) S

private lemma dsupport_pullBasisCLM_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) {T : 𝓢'(E, ℂ)} {a : E}
    (hT : Distribution.dsupport T ⊆ {a}) :
    Distribution.dsupport (pullBasisCLM b T) ⊆ {(basisEquivEuclidean b).symm a} := by
  intro y hy; by_contra hne
  let e := basisEquivEuclidean b
  have hvan : Distribution.IsVanishingOn (pullBasisCLM b T) ({e.symm a}ᶜ) := by
    intro ψ hψ
    have ha_not : a ∉ tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm ψ : E → ℂ) :=
      notMem_tsupport_of_open_vanish
        ((isClosed_tsupport _).isOpen_compl.preimage e.symm.continuous)
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
        (fun h ↦ hψ h rfl)
    change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm ψ) = 0
    exact apply_eq_zero_of_disjoint_dsupport (u := T)
      (φ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm ψ)
      (Set.disjoint_right.mpr fun x hx hm ↦ ha_not ((mem_singleton_iff.mp (hT hx)) ▸ hm))
  exact Set.disjoint_left.mp (hvan.disjoint_dsupport isClosed_singleton.isOpen_compl) hne hy

/-- **Basis-indexed point-support structure theorem on a finite-dimensional real normed space**:
if `T : 𝓢'(E, ℂ)` has `dsupport T ⊆ {a}` and `b : Module.Basis (Fin d) ℝ E` is any basis, then `T`
is a finite linear combination of `∂^{LineDeriv.multiIndexDirections b α} (delta a)`. -/
theorem exists_eq_sum_iteratedLineDerivOp_delta_of_dsupport_subset_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (T : 𝓢'(E, ℂ)) (a : E)
    (hT : Distribution.dsupport T ⊆ {a}) :
    ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
      T = ∑ α ∈ s, c α • ∂^{LineDeriv.multiIndexDirections b α} (delta a) := by
  obtain ⟨s, c, hEq⟩ :=
    (dsupport_subset_singleton_iff (pullBasisCLM b T) ((basisEquivEuclidean b).symm a)).mp
      (dsupport_pullBasisCLM_subset b hT)
  refine ⟨s, c, ?_⟩
  calc T = pushBasisCLM b (pullBasisCLM b T) := (pushBasisCLM_pullBasisCLM b T).symm
    _ = pushBasisCLM b
          (∑ α ∈ s, c α • multiIndexDeriv α (delta ((basisEquivEuclidean b).symm a))) := by
        rw [hEq]
    _ = ∑ α ∈ s, c α • ∂^{LineDeriv.multiIndexDirections b α} (delta a) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [map_smul, pushBasisCLM_multiIndexDeriv, pushBasisCLM_delta,
            ContinuousLinearEquiv.apply_symm_apply]

/-- Full equivalence form of the basis-indexed point-support structure theorem on any
finite-dimensional real normed space `E`. -/
theorem dsupport_subset_singleton_iff_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (T : 𝓢'(E, ℂ)) (a : E) :
    Distribution.dsupport T ⊆ {a} ↔
      ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ),
        T = ∑ α ∈ s, c α • ∂^{LineDeriv.multiIndexDirections b α} (delta a) := by
  refine ⟨exists_eq_sum_iteratedLineDerivOp_delta_of_dsupport_subset_singleton b T a, ?_⟩
  rintro ⟨s, c, rfl⟩
  refine (dsupport_sum_subset s
    (fun α ↦ c α • ∂^{LineDeriv.multiIndexDirections (⇑b) α} (delta a))).trans
    (iUnion₂_subset fun α _ ↦ ?_)
  exact (Distribution.dsupport_smul_subset (c α)
      ⇑(∂^{LineDeriv.multiIndexDirections (⇑b) α} (delta a))).trans
    ((Distribution.TemperedDistribution.dsupport_iteratedLineDerivOp_subset _).trans
      (by rw [Distribution.TemperedDistribution.dsupport_delta]))

/-- Linear independence of `{∂^{multiIndexDirections b α} (delta a)}` for any basis
`b : Module.Basis (Fin d) ℝ E` on a finite-dimensional real normed space `E`. -/
theorem linearIndependent_basis_iteratedLineDerivOp_delta {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (a : E) :
    LinearIndependent ℂ (fun α : Fin d → ℕ ↦ ∂^{LineDeriv.multiIndexDirections b α} (delta a)) := by
  rw [linearIndependent_iff']
  intro s c h α hα
  have hpull : ∑ γ ∈ s, c γ • multiIndexDeriv γ (delta ((basisEquivEuclidean b).symm a)) = 0 := by
    have h0 := congrArg (pullBasisCLM b) h
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul]
    have hpush := pushBasisCLM_multiIndexDeriv b γ (delta ((basisEquivEuclidean b).symm a))
    rw [pushBasisCLM_delta, ContinuousLinearEquiv.apply_symm_apply] at hpush
    rw [← hpush, pullBasisCLM_pushBasisCLM]
  exact eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero hpull hα

end GeneralFiniteDimensional

end StructureTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Exact distributional support of `multiIndexDeriv α (delta a)`: it is the singleton `{a}`. -/
theorem dsupport_multiIndexDeriv_delta {d : ℕ} (α : Fin d → ℕ) (a : EuclideanSpace ℝ (Fin d)) :
    Distribution.dsupport (multiIndexDeriv α (delta a)) = {a} := by
  refine Subset.antisymm
    ((dsupport_multiIndexDeriv_subset α _).trans
      (by rw [Distribution.TemperedDistribution.dsupport_delta])) ?_
  rw [singleton_subset_iff]
  by_contra hnot
  have hemp : Distribution.dsupport (multiIndexDeriv α (delta a)) = ∅ :=
    Subset.antisymm (fun x hx ↦ hnot ((mem_singleton_iff.mp
      ((dsupport_multiIndexDeriv_subset α _).trans
        (by rw [Distribution.TemperedDistribution.dsupport_delta]) hx)) ▸ hx))
      (empty_subset _)
  exact (linearIndependent_multiIndexDeriv_delta a).ne_zero α
    (Distribution.TemperedDistribution.dsupport_eq_empty_iff.mp hemp)

/-- Non-vacuity witness in dimension `2`: for every multi-index `α : Fin 2 → ℕ`,
`multiIndexDeriv α (delta 0)` is nonzero and has support `{0}`. -/
theorem multiIndexDeriv_delta_dimTwo_witness (α : Fin 2 → ℕ) :
    multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin 2))) ≠ 0 ∧
      Distribution.dsupport (multiIndexDeriv α (delta (0 : EuclideanSpace ℝ (Fin 2)))) = {0} :=
  ⟨(linearIndependent_multiIndexDeriv_delta (0 : EuclideanSpace ℝ (Fin 2))).ne_zero α,
    dsupport_multiIndexDeriv_delta α 0⟩

/-- Sharpness witness: `delta (EuclideanSpace.single 0 1)` does not have support in `{0}`. -/
theorem not_dsupport_delta_single_subset_zero {d : ℕ} :
    ¬ Distribution.dsupport (delta (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))) ⊆ {0} := by
  intro hsub
  rw [Distribution.TemperedDistribution.dsupport_delta] at hsub
  have h0 : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = 0 :=
    mem_singleton_iff.mp (hsub (mem_singleton _))
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x 0) h0

end Witnesses

end TemperedDistribution
