/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Fourier.TakenakaMalmquist

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Infinite-Sequence Takenaka–Malmquist Systems, Model Spaces, and Szász Completeness

Builds on `PaperLib.Analysis.Fourier.TakenakaMalmquist` and
`PaperLib.Analysis.Complex.HardySpace.ModelSpace` to provide:

1. **Sequence and unbundled finite Takenaka–Malmquist systems**: `TauCeti.takenakaMalmquistSeq` for
   infinite pole sequences $a : \mathbb{N} \to B(0, 1)$ and `TauCeti.takenakaMalmquistFin` for
   unbundled finite pole tuples $(\sigma, h_\sigma)$, with disc-function formulas, Szegő kernel
   pairings, and orthonormality.
2. **Model-space orthonormal bases and reproducing-kernel spans**: identification of
   `TauCeti.modelSpace σ hσ` with `TauCeti.takenakaMalmquistSpan`, yielding
   `TauCeti.takenakaMalmquistModelBasis`, `TauCeti.finrank_modelSpace`, and reproducing-kernel
   linear independence and spanning when $\sigma$ is injective.
3. **Periodic systems and Möbius ratio inversion**: `TauCeti.periodicSeq`, quasi-periodic
   Blaschke-power scaling, and exact Möbius inversion of consecutive disc-function and
   reproducing-kernel ratios.
4. **Szász completeness**: `TauCeti.orthogonal_span_takenakaMalmquistSeq_eq_bot`,
   `TauCeti.takenakaMalmquistSeqBasis`, and `TauCeti.takenakaMalmquistPeriodicBasis`.

## References

* Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács, *Generalized rational
  Prony and Bernoulli methods*, arXiv:2510.03510 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Private Helpers -/

private lemma diskFunction_sub (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul]; ring

private lemma eq_of_eqOn_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  apply sub_eq_zero.mp
  refine (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_
  rw [Pi.zero_apply, diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self]

private lemma finiteBlaschkeDisk_eq_finiteBlaschkeProd {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeDisk (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) z =
      Complex.finiteBlaschkeProd σ z := by
  rw [finiteBlaschkeDisk_def, Complex.finiteBlaschkeProd_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [blaschkeFactorDisk_def, Complex.blaschkeFactor_def]

private lemma finiteBlaschkeLp_eq_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeLp (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) =
      blaschkeBoundaryMultiplier σ hσ := by
  apply Lp.ext
  filter_upwards [coeFn_finiteBlaschkeLp (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)),
    ae_blaschkeBoundaryMultiplier σ hσ] with t h1 h2
  rw [h1, h2, finiteBlaschkeDisk_eq_finiteBlaschkeProd]

private lemma finiteBlaschkeProd_ne_zero_of_forall_ne {q : ℕ} {τ : Fin q → ℂ}
    (hτ : ∀ j, τ j ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hne : ∀ j, τ j ≠ z) : Complex.finiteBlaschkeProd τ z ≠ 0 := by
  rw [Complex.finiteBlaschkeProd_apply]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [Complex.blaschkeFactor_def, div_ne_zero_iff]
  exact ⟨sub_ne_zero.mpr (Ne.symm (hne j)),
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hτ j)⟩

private lemma finiteBlaschkeProd_split_of_le (a : ℕ → ℂ) {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z =
      Complex.finiteBlaschkeProd (fun j : Fin m ↦ a j.val) z *
        Complex.finiteBlaschkeProd (fun j : Fin (n - m) ↦ a (m + j.val)) z := by
  have hm : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply,
    Complex.finiteBlaschkeProd_apply, ← Fintype.prod_equiv (finCongr hm)
      (fun j : Fin (m + (n - m)) ↦ Complex.blaschkeFactor (a j.val) z)
      (fun j : Fin n ↦ Complex.blaschkeFactor (a j.val) z) (fun _ ↦ rfl), Fin.prod_univ_add]; rfl

private lemma takenakaMalmquist_prefix_eq {a : ℕ → ℂ} (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)
    {m n : ℕ} (hmn : m < n) :
    takenakaMalmquist (fun j : Fin n ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1)) ⟨m, hmn⟩ =
      takenakaMalmquist (fun j : Fin (m + 1) ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1))
        (Fin.last m) := by
  refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [diskFunction_takenakaMalmquist _ _ hz1, diskFunction_takenakaMalmquist _ _ hz1]
  rfl

/-! ### Section 1: Takenaka–Malmquist Rational Systems -/

section DefinitionAndBasic

section Seq

variable (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)

/-- The $n$-th Takenaka–Malmquist rational vector associated to $a : \mathbb{N} \to B(0, 1)$,
defined via the length-$(n+1)$ prefix in `TauCeti.takenakaMalmquist`. -/
def takenakaMalmquistSeq (n : ℕ) : HardySpace :=
  takenakaMalmquist (fun j : Fin (n + 1) ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1))
    (Fin.last n)

/-- Definitional unfolding of `TauCeti.takenakaMalmquistSeq`. -/
theorem takenakaMalmquistSeq_def (n : ℕ) :
    takenakaMalmquistSeq a ha n =
      takenakaMalmquist (fun j : Fin (n + 1) ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1))
        (Fin.last n) := (rfl)

/-- The $0$-th Takenaka–Malmquist vector is the normalized Szegő kernel at $a_0$. -/
@[simp] theorem takenakaMalmquistSeq_zero :
    takenakaMalmquistSeq a ha 0 =
      NormedSpace.normalize (HardySpace.reproducingKernel ⟨a 0, ha 0⟩) := by
  rw [takenakaMalmquistSeq_def]
  exact takenakaMalmquist_zero_index _

/-- Disc function of the $n$-th Takenaka–Malmquist vector on $B(0, 1)$. -/
theorem diskFunction_takenakaMalmquistSeq (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (takenakaMalmquistSeq a ha n).diskFunction z =
      Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z *
        ((Real.sqrt (1 - ‖a n‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (a n) * z)) := by
  rw [takenakaMalmquistSeq_def, diskFunction_takenakaMalmquist _ _ hz]
  have hB : finiteBlaschkeDisk
      (fun j : Fin (Fin.last n).val ↦
        (⟨a (Fin.castLE (Fin.last n).isLt.le j).val,
          ha (Fin.castLE (Fin.last n).isLt.le j).val⟩ : Metric.ball (0 : ℂ) 1)) z =
      Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z :=
    finiteBlaschkeDisk_eq_finiteBlaschkeProd (fun j : Fin n ↦ a j.val) (fun j ↦ ha j.val) z
  rw [hB, div_eq_mul_inv]; rfl

end Seq

/-- Congruence of `TauCeti.takenakaMalmquistSeq`: $\Phi_n$ depends only on $a_0, \dots, a_n$. -/
theorem takenakaMalmquistSeq_congr {a b : ℕ → ℂ}
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) (hb : ∀ n, b n ∈ Metric.ball (0 : ℂ) 1)
    {n : ℕ} (hab : ∀ j ≤ n, a j = b j) :
    takenakaMalmquistSeq a ha n = takenakaMalmquistSeq b hb n :=
  eq_of_eqOn_diskFunction fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hprod : Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z =
        Complex.finiteBlaschkeProd (fun j : Fin n ↦ b j.val) z := by
      rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hab j.val j.isLt.le]
    rw [diskFunction_takenakaMalmquistSeq a ha n hz1,
      diskFunction_takenakaMalmquistSeq b hb n hz1, hab n le_rfl, hprod]

/-- Positive benchmark witness: for $a_n = 0$, `TauCeti.takenakaMalmquistSeq` reduces to
`TauCeti.hardyBasis`. -/
theorem takenakaMalmquistSeq_const_zero
    {ha : ∀ _ : ℕ, (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1} (n : ℕ) :
    takenakaMalmquistSeq (fun _ ↦ 0) ha n = hardyBasis n :=
  eq_of_eqOn_diskFunction fun z hz ↦ by
    rw [diskFunction_takenakaMalmquistSeq (fun _ ↦ 0) ha n (mem_ball_zero_iff.mp hz),
      HardySpace.diskFunction_hardyBasis, Complex.finiteBlaschkeProd_apply]
    simp [Finset.prod_const]

/-- Finite-tuple Takenaka–Malmquist vector associated to $\sigma : \mathrm{Fin}\, M \to B(0, 1)$ at
index $n : \mathrm{Fin}\, M$. -/
def takenakaMalmquistFin {M : ℕ} (σ : Fin M → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : Fin M) : HardySpace :=
  takenakaMalmquist (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) n

/-- Definitional unfolding of `TauCeti.takenakaMalmquistFin`. -/
theorem takenakaMalmquistFin_def {M : ℕ} (σ : Fin M → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : Fin M) :
    takenakaMalmquistFin σ hσ n =
      takenakaMalmquist (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) n := (rfl)

/-- Disc function of a finite-tuple Takenaka–Malmquist vector on $B(0, 1)$. -/
theorem diskFunction_takenakaMalmquistFin {M : ℕ} (σ : Fin M → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : Fin M) {z : ℂ} (hz : ‖z‖ < 1) :
    (takenakaMalmquistFin σ hσ n).diskFunction z =
      Complex.finiteBlaschkeProd (fun j : Fin n.val ↦ σ ⟨j.val, j.isLt.trans n.isLt⟩) z *
        ((Real.sqrt (1 - ‖σ n‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (σ n) * z)) := by
  rw [takenakaMalmquistFin_def, diskFunction_takenakaMalmquist _ _ hz]
  have hB : finiteBlaschkeDisk
      (fun j : Fin n.val ↦
        (⟨σ ⟨j.val, j.isLt.trans n.isLt⟩, hσ ⟨j.val, j.isLt.trans n.isLt⟩⟩ : Metric.ball
            (0 : ℂ) 1)) z =
      Complex.finiteBlaschkeProd (fun j : Fin n.val ↦ σ ⟨j.val, j.isLt.trans n.isLt⟩) z :=
    finiteBlaschkeDisk_eq_finiteBlaschkeProd _ _ z
  rw [← hB, div_eq_mul_inv]; rfl

/-- Agreement between `TauCeti.takenakaMalmquistFin` and `TauCeti.takenakaMalmquistSeq` for any
sequence extending $\sigma$. -/
theorem takenakaMalmquistFin_eq_takenakaMalmquistSeq {M : ℕ} {σ : Fin M → ℂ}
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) {a : ℕ → ℂ}
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) (hex : ∀ i : Fin M, a i.val = σ i) (n : Fin M) :
    takenakaMalmquistFin σ hσ n = takenakaMalmquistSeq a ha n.val :=
  eq_of_eqOn_diskFunction fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hprod : Complex.finiteBlaschkeProd (fun j : Fin n.val ↦ σ ⟨j.val, j.isLt.trans n.isLt⟩) z =
        Complex.finiteBlaschkeProd (fun j : Fin n.val ↦ a j.val) z := by
      rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hex ⟨j.val, j.isLt.trans n.isLt⟩]
    rw [diskFunction_takenakaMalmquistFin σ hσ n hz1,
      diskFunction_takenakaMalmquistSeq a ha n.val hz1, hex n, hprod]

/-- At index $0$, `TauCeti.takenakaMalmquistFin` is the normalized Szegő kernel at $\sigma_0$. -/
@[simp] theorem takenakaMalmquistFin_zero {M : ℕ} (σ : Fin (M + 1) → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    takenakaMalmquistFin σ hσ 0 =
      NormedSpace.normalize (HardySpace.reproducingKernel ⟨σ 0, hσ 0⟩) := by
  rw [takenakaMalmquistFin_def, takenakaMalmquist_zero_index]

end DefinitionAndBasic

/-! ### Section 2: Orthonormality and Reproducing-Kernel Pairings -/

section Orthonormality

section SeqOrtho

variable (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)

/-- Every Takenaka–Malmquist vector has unit norm in `TauCeti.HardySpace`. -/
theorem norm_takenakaMalmquistSeq (n : ℕ) : ‖takenakaMalmquistSeq a ha n‖ = 1 :=
  (orthonormal_takenakaMalmquist
    (fun j : Fin (n + 1) ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1))).1 (Fin.last n)

/-- **Orthonormality of Takenaka–Malmquist systems.** For any $a : \mathbb{N} \to B(0, 1)$,
`TauCeti.takenakaMalmquistSeq a ha` is orthonormal in `TauCeti.HardySpace`. -/
theorem orthonormal_takenakaMalmquistSeq : Orthonormal ℂ (takenakaMalmquistSeq a ha) := by
  rw [orthonormal_iff_ite]; intro m n
  let N := max m n + 1
  have hmN : m < N := Nat.lt_succ_of_le (le_max_left m n)
  have hnN : n < N := Nat.lt_succ_of_le (le_max_right m n)
  rw [takenakaMalmquistSeq_def, takenakaMalmquistSeq_def,
    ← takenakaMalmquist_prefix_eq ha hmN, ← takenakaMalmquist_prefix_eq ha hnN]
  have hfin := orthonormal_iff_ite.mp (orthonormal_takenakaMalmquist
    (fun j : Fin N ↦ (⟨a j.val, ha j.val⟩ : Metric.ball (0 : ℂ) 1))) ⟨m, hmN⟩ ⟨n, hnN⟩
  simpa [Fin.ext_iff] using hfin

/-- Inner product of a Szegő reproducing kernel with a Takenaka–Malmquist vector. -/
theorem inner_reproducingKernel_takenakaMalmquistSeq (n : ℕ) (w : Metric.ball (0 : ℂ) 1) :
    ⟪HardySpace.reproducingKernel w, takenakaMalmquistSeq a ha n⟫_ℂ =
      (takenakaMalmquistSeq a ha n).diskFunction w :=
  HardySpace.inner_reproducingKernel w (takenakaMalmquistSeq a ha n)

/-- Inner product of a Takenaka–Malmquist vector with a Szegő reproducing kernel. -/
theorem inner_takenakaMalmquistSeq_reproducingKernel (n : ℕ) (w : Metric.ball (0 : ℂ) 1) :
    ⟪takenakaMalmquistSeq a ha n, HardySpace.reproducingKernel w⟫_ℂ =
      starRingEnd ℂ ((takenakaMalmquistSeq a ha n).diskFunction w) := by
  rw [← inner_conj_symm, inner_reproducingKernel_takenakaMalmquistSeq]

end SeqOrtho

/-- Every finite-tuple Takenaka–Malmquist vector has unit norm. -/
theorem norm_takenakaMalmquistFin {M : ℕ} (σ : Fin M → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : Fin M) :
    ‖takenakaMalmquistFin σ hσ n‖ = 1 :=
  (orthonormal_takenakaMalmquist (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1))).1 n

/-- Orthonormality of the finite-tuple Takenaka–Malmquist system. -/
theorem orthonormal_takenakaMalmquistFin {M : ℕ} (σ : Fin M → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) : Orthonormal ℂ (takenakaMalmquistFin σ hσ) :=
  orthonormal_takenakaMalmquist (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1))

end Orthonormality

/-! ### Section 3: Finite-Blaschke Model Spaces and Orthonormal Bases -/

section ModelSpaceBasis

section ModelSpaceTuple

variable {M : ℕ} (σ : Fin M → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)

private lemma modelSpace_eq_takenakaMalmquistSpan :
    modelSpace σ hσ =
      takenakaMalmquistSpan (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) := by
  rw [modelSpace_def, ← finiteBlaschkeLp_eq_blaschkeBoundaryMultiplier σ hσ,
    ← orthogonal_takenakaMalmquistSpan_eq_range
      (fun i ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)),
    Submodule.orthogonal_orthogonal]

/-- Every finite Takenaka–Malmquist vector $\Phi_{\sigma, n}$ ($n < M$) belongs to $K_{B_\sigma}$,
without any distinctness assumption on $\sigma$. -/
theorem takenakaMalmquistFin_mem_modelSpace (n : Fin M) :
    takenakaMalmquistFin σ hσ n ∈ modelSpace σ hσ := by
  rw [modelSpace_eq_takenakaMalmquistSpan σ hσ, takenakaMalmquistSpan_def]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- The finite Takenaka–Malmquist vectors span the entire model space $K_{B_\sigma}$, without any
injectivity assumption on $\sigma$. -/
theorem span_takenakaMalmquistFin_eq_modelSpace :
    Submodule.span ℂ (Set.range (takenakaMalmquistFin σ hσ)) = modelSpace σ hσ := by
  rw [modelSpace_eq_takenakaMalmquistSpan σ hσ, takenakaMalmquistSpan_def]
  rfl

/-- Inside $K_{B_\sigma}$, the span of the finite Takenaka–Malmquist system has trivial
orthogonal complement. -/
theorem orthogonal_span_takenakaMalmquistFin_eq_bot :
    (Submodule.span ℂ (Set.range fun n : Fin M ↦
      (⟨takenakaMalmquistFin σ hσ n, takenakaMalmquistFin_mem_modelSpace σ hσ n⟩ :
        modelSpace σ hσ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨f, hf⟩ hperp
  have hmem : f ∈ Submodule.span ℂ (Set.range (takenakaMalmquistFin σ hσ)) := by
    rwa [span_takenakaMalmquistFin_eq_modelSpace]
  have horth : ∀ g ∈ Submodule.span ℂ (Set.range (takenakaMalmquistFin σ hσ)), ⟪g, f⟫_ℂ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨n, rfl⟩ := hx
      exact (Submodule.mem_orthogonal _ _).mp hperp
        ⟨takenakaMalmquistFin σ hσ n, takenakaMalmquistFin_mem_modelSpace σ hσ n⟩
        (Submodule.subset_span ⟨n, rfl⟩)
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  exact Subtype.ext (inner_self_eq_zero.mp (horth f hmem))

/-- The Takenaka–Malmquist orthonormal basis of the finite-Blaschke model space $K_{B_\sigma}$. -/
def takenakaMalmquistModelBasis : OrthonormalBasis (Fin M) ℂ (modelSpace σ hσ) :=
  let v : Fin M → modelSpace σ hσ := fun n ↦
    ⟨takenakaMalmquistFin σ hσ n, takenakaMalmquistFin_mem_modelSpace σ hσ n⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪takenakaMalmquistFin σ hσ i, takenakaMalmquistFin σ hσ j⟫_ℂ = if i = j then 1 else 0
    exact (orthonormal_iff_ite.mp (orthonormal_takenakaMalmquistFin σ hσ)) i j
  OrthonormalBasis.mkOfOrthogonalEqBot (v := v) hv
    (orthogonal_span_takenakaMalmquistFin_eq_bot σ hσ)

/-- Coercing `takenakaMalmquistModelBasis` to `HardySpace` gives `takenakaMalmquistFin`. -/
@[simp] theorem coe_takenakaMalmquistModelBasis (n : Fin M) :
    ((takenakaMalmquistModelBasis σ hσ n : modelSpace σ hσ) : HardySpace) =
      takenakaMalmquistFin σ hσ n := by
  simp [takenakaMalmquistModelBasis]

/-- Coordinates in `takenakaMalmquistModelBasis` are inner products with `takenakaMalmquistFin`. -/
@[simp] theorem takenakaMalmquistModelBasis_repr (x : modelSpace σ hσ) (n : Fin M) :
    (takenakaMalmquistModelBasis σ hσ).repr x n =
      ⟪takenakaMalmquistFin σ hσ n, (x : HardySpace)⟫_ℂ := by
  rw [OrthonormalBasis.repr_apply_apply]; simp

/-- Orthogonal expansion in `TauCeti.takenakaMalmquistModelBasis` inside $K_{B_\sigma}$. -/
theorem sum_repr_takenakaMalmquistModelBasis (x : modelSpace σ hσ) :
    ∑ n : Fin M, (takenakaMalmquistModelBasis σ hσ).repr x n •
        takenakaMalmquistModelBasis σ hσ n = x :=
  (takenakaMalmquistModelBasis σ hσ).sum_repr x

/-- Ambient `TauCeti.HardySpace` expansion of $f \in K_{B_\sigma}$ in the finite TM basis. -/
theorem sum_inner_smul_takenakaMalmquistFin_eq_of_mem_modelSpace {f : HardySpace}
    (hf : f ∈ modelSpace σ hσ) :
    ∑ n : Fin M, ⟪takenakaMalmquistFin σ hσ n, f⟫_ℂ • takenakaMalmquistFin σ hσ n = f := by
  have hval := congrArg Subtype.val (sum_repr_takenakaMalmquistModelBasis σ hσ ⟨f, hf⟩)
  simpa only [Submodule.coe_sum, SetLike.val_smul, coe_takenakaMalmquistModelBasis,
    takenakaMalmquistModelBasis_repr] using hval

/-- Complex dimension of $K_{B_\sigma}$ for any tuple $\sigma : \mathrm{Fin}\, M \to B(0, 1)$. -/
theorem finrank_modelSpace : Module.finrank ℂ (modelSpace σ hσ) = M := by
  rw [Module.finrank_eq_card_basis (takenakaMalmquistModelBasis σ hσ).toBasis, Fintype.card_fin]

/-- Each Szegő reproducing kernel at a point $\sigma_i$ lies in the model space $K_{B_\sigma}$. -/
theorem reproducingKernel_mem_modelSpace (i : Fin M) :
    HardySpace.reproducingKernel ⟨σ i, hσ i⟩ ∈ modelSpace σ hσ := by
  rw [modelSpace_def, Submodule.mem_orthogonal]; rintro _ ⟨g, rfl⟩
  change ⟪toeplitz (blaschkeBoundaryMultiplier σ hσ) g,
      HardySpace.reproducingKernel ⟨σ i, hσ i⟩⟫_ℂ = 0
  rw [inner_eq_zero_symm, HardySpace.inner_reproducingKernel, Subtype.coe_mk,
    diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ g (mem_ball_zero_iff.mp (hσ i)),
    Complex.finiteBlaschkeProd_apply,
    Finset.prod_eq_zero (Finset.mem_univ i) (Complex.blaschkeFactor_self (σ i)), zero_mul]

/-- Lower-triangular vanishing at poles: `(takenakaMalmquistFin σ hσ n).diskFunction (σ k) = 0`
whenever $k < n$. -/
theorem takenakaMalmquistFin_diskFunction_eq_zero_of_lt {k n : Fin M} (hkn : k < n) :
    (takenakaMalmquistFin σ hσ n).diskFunction (σ k) = 0 := by
  rw [diskFunction_takenakaMalmquistFin σ hσ n (mem_ball_zero_iff.mp (hσ k)),
    Complex.finiteBlaschkeProd_apply]
  have hzero : Complex.blaschkeFactor (σ ⟨k.val, Nat.lt_trans hkn n.isLt⟩) (σ k) = 0 := by
    have heq : (⟨k.val, Nat.lt_trans hkn n.isLt⟩ : Fin M) = k := Fin.ext rfl
    rw [heq, Complex.blaschkeFactor_self]
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨k.val, hkn⟩) hzero, zero_mul]

/-- Diagonal nonvanishing at poles: if $\sigma_j \ne \sigma_n$ for all $j < n$, then
`(takenakaMalmquistFin σ hσ n).diskFunction (σ n) ≠ 0`. -/
theorem takenakaMalmquistFin_diskFunction_ne_zero {n : Fin M} (hsep : ∀ j < n, σ j ≠ σ n) :
    (takenakaMalmquistFin σ hσ n).diskFunction (σ n) ≠ 0 := by
  rw [diskFunction_takenakaMalmquistFin σ hσ n (mem_ball_zero_iff.mp (hσ n))]
  refine mul_ne_zero (finiteBlaschkeProd_ne_zero_of_forall_ne
      (fun j ↦ hσ ⟨j.val, j.isLt.trans n.isLt⟩)
          (hσ n) fun j ↦ hsep ⟨j.val, j.isLt.trans n.isLt⟩ j.isLt)
    (div_ne_zero ?_ (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hσ n) (hσ n)))
  exact_mod_cast (Real.sqrt_pos.mpr
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hσ n)))).ne'

end ModelSpaceTuple

/-- When $\sigma : \mathrm{Fin}\, M \to B(0, 1)$ is injective, the model space $K_{B_\sigma}$ is
spanned by the Szegő reproducing kernels at $\sigma_0, \dots, \sigma_{M-1}$. -/
theorem modelSpace_eq_span_reproducingKernel {M : ℕ} {σ : Fin M → ℂ}
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (hσ_inj : Function.Injective σ) :
    modelSpace σ hσ =
      Submodule.span ℂ (Set.range fun i : Fin M ↦ HardySpace.reproducingKernel ⟨σ i, hσ i⟩) := by
  have hsub_inj : Function.Injective (fun i : Fin M ↦ (⟨σ i, hσ i⟩ : Metric.ball (0 : ℂ) 1)) :=
    fun i j hij ↦ hσ_inj (congrArg Subtype.val hij)
  rw [modelSpace_eq_takenakaMalmquistSpan σ hσ]
  exact takenakaMalmquistSpan_eq_span_reproducingKernel_of_injective hsub_inj

/-- When $\sigma : \mathrm{Fin}\, M \to B(0, 1)$ is injective, the Szegő reproducing kernels at
the entries of $\sigma$ are linearly independent in `TauCeti.HardySpace`. -/
theorem linearIndependent_reproducingKernel {M : ℕ} {σ : Fin M → ℂ}
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (hσ_inj : Function.Injective σ) :
    LinearIndependent ℂ (fun i : Fin M ↦ HardySpace.reproducingKernel ⟨σ i, hσ i⟩) := by
  have hfin : Module.Finite ℂ (modelSpace σ hσ) :=
    Module.Finite.of_basis (takenakaMalmquistModelBasis σ hσ).toBasis
  let v : Fin M → modelSpace σ hσ := fun i ↦
    ⟨HardySpace.reproducingKernel ⟨σ i, hσ i⟩, reproducingKernel_mem_modelSpace σ hσ i⟩
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    rw [modelSpace_eq_span_reproducingKernel hσ hσ_inj] at hx
    have hmap : ∀ y ∈ Submodule.span ℂ
        (Set.range fun i : Fin M ↦ HardySpace.reproducingKernel ⟨σ i, hσ i⟩),
        ∃ hy : y ∈ modelSpace σ hσ,
          (⟨y, hy⟩ : modelSpace σ hσ) ∈ Submodule.span ℂ (Set.range v) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨i, rfl⟩ := hy
        exact ⟨reproducingKernel_mem_modelSpace σ hσ i, Submodule.subset_span ⟨i, rfl⟩⟩
      | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      | add _ _ _ _ ihx ihy =>
        obtain ⟨hx1, hx2⟩ := ihx; obtain ⟨hy1, hy2⟩ := ihy
        exact ⟨Submodule.add_mem _ hx1 hy1, Submodule.add_mem _ hx2 hy2⟩
      | smul c _ _ ihx =>
        obtain ⟨hx1, hx2⟩ := ihx
        exact ⟨Submodule.smul_mem _ c hx1, Submodule.smul_mem _ c hx2⟩
    exact (hmap x hx).2
  have hcard : Fintype.card (Fin M) ≤ Module.finrank ℂ (modelSpace σ hσ) := by
    rw [finrank_modelSpace σ hσ, Fintype.card_fin]
  have hlin : LinearIndependent ℂ v :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan.ge hcard
  exact hlin.map' (modelSpace σ hσ).subtype (Submodule.ker_subtype _)

end ModelSpaceBasis

/-! ### Section 4: Periodic Takenaka–Malmquist Systems and Möbius Ratio Inversion -/

section PeriodicAndMobius

/-- Periodic extension of `a : Fin p → ℂ` (`0 < p`) to $\mathbb{N} \to \mathbb{C}$. -/
def periodicSeq {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (n : ℕ) : ℂ :=
  a ⟨n % p, Nat.mod_lt n hp⟩

/-- Definitional unfolding of `TauCeti.periodicSeq`. -/
theorem periodicSeq_def {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (n : ℕ) :
    periodicSeq hp a n = a ⟨n % p, Nat.mod_lt n hp⟩ := (rfl)

/-- For $n < p$, `TauCeti.periodicSeq hp a n` recovers `a ⟨n, hn⟩`. -/
@[simp] theorem periodicSeq_apply_lt {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) {n : ℕ} (hn : n < p) :
    periodicSeq hp a n = a ⟨n, hn⟩ := by simp [periodicSeq_def, Nat.mod_eq_of_lt hn]

/-- Shifting by a multiple of the period leaves `TauCeti.periodicSeq` invariant. -/
@[simp] theorem periodicSeq_apply_add_mul {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (n k : ℕ) :
    periodicSeq hp a (n + k * p) = periodicSeq hp a n := by
  simp [periodicSeq_def, Nat.add_mul_mod_self_right]

/-- Shifting by one period leaves `TauCeti.periodicSeq` invariant. -/
@[simp] theorem periodicSeq_apply_add_period {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (n : ℕ) :
    periodicSeq hp a (n + p) = periodicSeq hp a n := by
  simpa only [one_mul] using periodicSeq_apply_add_mul hp a n 1

/-- Every entry of `TauCeti.periodicSeq hp a` lies in `Metric.ball (0 : ℂ) 1` when `a` does. -/
theorem periodicSeq_mem_ball {p : ℕ} (hp : 0 < p) {a : Fin p → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    periodicSeq hp a n ∈ Metric.ball (0 : ℂ) 1 := ha ⟨n % p, Nat.mod_lt n hp⟩

private def shiftModEquiv {p : ℕ} (hp : 0 < p) (m : ℕ) : Fin p ≃ Fin p where
  toFun j := ⟨(m + j.val) % p, Nat.mod_lt _ hp⟩
  invFun r := ⟨(p - m % p + r.val) % p, Nat.mod_lt _ hp⟩
  left_inv j := Fin.ext <| by
    have h1 : m % p ≤ p := (Nat.mod_lt m hp).le
    set qp := (m / p) * p
    have hqp : qp + m % p = m := by dsimp only [qp]; linarith [Nat.div_add_mod m p]
    have hmul : (1 + m / p) * p = p + qp := by dsimp only [qp]; ring
    dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show p - m % p + (m + j.val) = j.val + (1 + m / p) * p by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  right_inv r := Fin.ext <| by
    have h1 : m % p ≤ p := (Nat.mod_lt m hp).le
    set qp := (m / p) * p
    have hqp : qp + m % p = m := by dsimp only [qp]; linarith [Nat.div_add_mod m p]
    have hmul : (m / p + 1) * p = qp + p := by dsimp only [qp]; ring
    dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show m + (p - m % p + r.val) = r.val + (m / p + 1) * p by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

private lemma finiteBlaschkeProd_periodicSeq_block {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (m : ℕ) (z : ℂ) :
    Complex.finiteBlaschkeProd (fun j : Fin p ↦ periodicSeq hp a (m + j.val)) z =
      Complex.finiteBlaschkeProd a z := by
  rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply]
  exact Fintype.prod_equiv (shiftModEquiv hp m) _ _ fun _ ↦ rfl

/-- **Quasi-periodicity of periodic Takenaka–Malmquist systems.** Shifting the index by $k p$
multiplies the disc function on $B(0, 1)$ by $B_a(z)^k$. -/
theorem diskFunction_takenakaMalmquistSeq_periodic_add_mul {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (n k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (takenakaMalmquistSeq (periodicSeq hp a) (periodicSeq_mem_ball hp ha)
        (n + k * p)).diskFunction z =
      (takenakaMalmquistSeq (periodicSeq hp a) (periodicSeq_mem_ball hp ha) n).diskFunction z *
        Complex.finiteBlaschkeProd a z ^ k := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [diskFunction_takenakaMalmquistSeq _ _ (n + k * p) hz1,
    diskFunction_takenakaMalmquistSeq _ _ n hz1, periodicSeq_apply_add_mul]
  have hprod : Complex.finiteBlaschkeProd (fun j : Fin (n + k * p) ↦ periodicSeq hp a j.val) z =
      Complex.finiteBlaschkeProd (fun j : Fin n ↦ periodicSeq hp a j.val) z *
        Complex.finiteBlaschkeProd a z ^ k := by
    induction k with
    | zero => rw [Nat.zero_mul, add_zero, pow_zero, mul_one]
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_succ, ← mul_assoc, ← ih]
      have hsplit := finiteBlaschkeProd_split_of_le (periodicSeq hp a)
        (Nat.le_add_right (n + k * p) p) z
      rw [Nat.add_sub_cancel_left] at hsplit
      rw [hsplit, finiteBlaschkeProd_periodicSeq_block hp a (n + k * p) z]
  rw [hprod]; ring

section MobiusRatio

variable (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)

/-- Nonvanishing of `(takenakaMalmquistSeq a ha n).diskFunction z` when $z \in B(0, 1)$ avoids
$a_0, \dots, a_{n-1}$. -/
theorem diskFunction_takenakaMalmquistSeq_ne_zero_of_forall_ne (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : ∀ j : Fin n, a j.val ≠ z) :
    (takenakaMalmquistSeq a ha n).diskFunction z ≠ 0 := by
  rw [diskFunction_takenakaMalmquistSeq a ha n (mem_ball_zero_iff.mp hz)]
  refine mul_ne_zero (finiteBlaschkeProd_ne_zero_of_forall_ne (fun j ↦ ha j.val) hz hne)
    (div_ne_zero ?_ (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (ha n)))
  exact_mod_cast (Real.sqrt_pos.mpr
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha n)))).ne'

/-- **Ratio of consecutive Takenaka–Malmquist disc functions.** When $z \in B(0, 1)$ avoids
$a_0, \dots, a_{n-1}$, $\Phi_{n+1}(z) / \Phi_n(z)$ simplifies to a scaled Möbius map of $z$. -/
theorem diskFunction_takenakaMalmquistSeq_succ_div (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : ∀ j : Fin n, a j.val ≠ z) :
    (takenakaMalmquistSeq a ha (n + 1)).diskFunction z /
        (takenakaMalmquistSeq a ha n).diskFunction z =
      (Real.sqrt ((1 - ‖a (n + 1)‖ ^ 2) / (1 - ‖a n‖ ^ 2)) : ℂ) *
        ((z - a n) / (1 - starRingEnd ℂ (a (n + 1)) * z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1n1 : 0 < 1 - ‖a (n + 1)‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha (n + 1)))
  have hdn := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (ha n)
  have hB_ne := finiteBlaschkeProd_ne_zero_of_forall_ne (fun j ↦ ha j.val) hz hne
  have hB_succ : Complex.finiteBlaschkeProd (fun j : Fin (n + 1) ↦ a j.val) z =
      Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z * Complex.blaschkeFactor (a n) z := by
    rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply,
      Fin.prod_univ_castSucc]; rfl
  rw [diskFunction_takenakaMalmquistSeq a ha (n + 1) hz1,
    diskFunction_takenakaMalmquistSeq a ha n hz1,
    hB_succ, Complex.blaschkeFactor_def, Real.sqrt_div h1n1.le, Complex.ofReal_div]
  set B := Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z
  set sn : ℂ := (Real.sqrt (1 - ‖a n‖ ^ 2) : ℂ)
  set sn1 : ℂ := (Real.sqrt (1 - ‖a (n + 1)‖ ^ 2) : ℂ)
  rw [show B * ((z - a n) / (1 - starRingEnd ℂ (a n) * z)) *
        (sn1 / (1 - starRingEnd ℂ (a (n + 1)) * z)) =
      (B / (1 - starRingEnd ℂ (a n) * z)) *
        ((z - a n) * (sn1 / (1 - starRingEnd ℂ (a (n + 1)) * z))) by ring,
    show B * (sn / (1 - starRingEnd ℂ (a n) * z)) =
      (B / (1 - starRingEnd ℂ (a n) * z)) * sn by ring,
    mul_div_mul_left _ _ (div_ne_zero hB_ne hdn)]
  ring

/-- **Möbius inversion of the Takenaka–Malmquist ratio.** Under the hypotheses of
`TauCeti.diskFunction_takenakaMalmquistSeq_succ_div`, the point $z \in B(0, 1)$ is recovered from
$U = \Phi_{n+1}(z) / \Phi_n(z)$. -/
theorem mobius_inverse_takenakaMalmquistSeq_ratio (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hne : ∀ j : Fin n, a j.val ≠ z) :
    let κ : ℝ := Real.sqrt ((1 - ‖a (n + 1)‖ ^ 2) / (1 - ‖a n‖ ^ 2))
    let U : ℂ :=
      (takenakaMalmquistSeq a ha (n + 1)).diskFunction z /
        (takenakaMalmquistSeq a ha n).diskFunction z
    1 + starRingEnd ℂ (a (n + 1)) * (U / (κ : ℂ)) ≠ 0 ∧
      (U / (κ : ℂ) + a n) / (1 + starRingEnd ℂ (a (n + 1)) * (U / (κ : ℂ))) = z := by
  intro κ U
  have h1n := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha n))
  have h1n1 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha (n + 1)))
  have hκ : (κ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (div_pos h1n1 h1n)).ne'
  have hU : U / (κ : ℂ) = (z - a n) / (1 - starRingEnd ℂ (a (n + 1)) * z) := by
    dsimp only [U]
    rw [diskFunction_takenakaMalmquistSeq_succ_div a ha n hz hne, mul_div_cancel_left₀ _ hκ]
  have hdenz := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (ha (n + 1))
  have hdena := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (ha n) (ha (n + 1))
  have hden_eq : 1 + starRingEnd ℂ (a (n + 1)) * (U / (κ : ℂ)) =
      (1 - starRingEnd ℂ (a (n + 1)) * a n) / (1 - starRingEnd ℂ (a (n + 1)) * z) := by
    rw [hU, mul_div_assoc', one_add_div hdenz]; congr 1; ring
  have hnum_eq : U / (κ : ℂ) + a n =
      (z * (1 - starRingEnd ℂ (a (n + 1)) * a n)) / (1 - starRingEnd ℂ (a (n + 1)) * z) := by
    rw [hU, div_add' _ _ _ hdenz]; congr 1; ring
  refine ⟨hden_eq ▸ div_ne_zero hdena hdenz, ?_⟩
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hdenz, mul_div_cancel_right₀ _ hdena]

/-- Conjugate / reproducing-kernel inner-product form of Möbius ratio inversion. -/
theorem mobius_inverse_inner_takenakaMalmquistSeq_ratio (n : ℕ) (z : Metric.ball (0 : ℂ) 1)
    (hne : ∀ j : Fin n, a j.val ≠ z.val) :
    let κ : ℝ := Real.sqrt ((1 - ‖a (n + 1)‖ ^ 2) / (1 - ‖a n‖ ^ 2))
    let V : ℂ :=
      ⟪takenakaMalmquistSeq a ha (n + 1), HardySpace.reproducingKernel z⟫_ℂ /
        ⟪takenakaMalmquistSeq a ha n, HardySpace.reproducingKernel z⟫_ℂ
    1 + a (n + 1) * (V / (κ : ℂ)) ≠ 0 ∧
      starRingEnd ℂ ((V / (κ : ℂ) + starRingEnd ℂ (a n)) /
        (1 + a (n + 1) * (V / (κ : ℂ)))) = z.val := by
  intro κ V
  set U : ℂ := (takenakaMalmquistSeq a ha (n + 1)).diskFunction z.val /
    (takenakaMalmquistSeq a ha n).diskFunction z.val
  have hV : V = starRingEnd ℂ U := by
    dsimp only [V, U]
    rw [inner_takenakaMalmquistSeq_reproducingKernel,
      inner_takenakaMalmquistSeq_reproducingKernel, map_div₀]
  obtain ⟨hden, hinv⟩ := mobius_inverse_takenakaMalmquistSeq_ratio a ha n z.property hne
  have hden_conj : 1 + a (n + 1) * (V / (κ : ℂ)) =
      starRingEnd ℂ (1 + starRingEnd ℂ (a (n + 1)) * (U / (κ : ℂ))) := by
    rw [hV]; simp [map_add, map_mul, map_div₀, Complex.conj_ofReal]
  refine ⟨hden_conj ▸ (map_ne_zero (starRingEnd ℂ)).mpr hden, ?_⟩
  have hconj : (starRingEnd ℂ U / (κ : ℂ) + starRingEnd ℂ (a n)) /
        (1 + a (n + 1) * (starRingEnd ℂ U / (κ : ℂ))) =
      starRingEnd ℂ ((U / (κ : ℂ) + a n) / (1 + starRingEnd ℂ (a (n + 1)) * (U / (κ : ℂ)))) := by
    simp [map_div₀, map_add, map_mul, Complex.conj_ofReal]
  rw [hV, hconj, starRingEnd_self_apply]; exact hinv

end MobiusRatio

end PeriodicAndMobius

/-! ### Section 5: Szász Completeness Theorem and Hilbert Bases -/

section SzaszCompleteness

private lemma one_sub_norm_blaschkeFactor_sq_ge {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    ((1 - ‖z‖ ^ 2) / 4) * (1 - ‖w‖) ≤ 1 - ‖Complex.blaschkeFactor w z‖ ^ 2 := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 2 := by
    have htri := norm_sub_le (1 : ℂ) (starRingEnd ℂ w * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at htri; nlinarith [norm_nonneg w, norm_nonneg z]
  have hden_sq_le : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ w * z)]
  have heq : 1 - ‖Complex.blaschkeFactor w z‖ ^ 2 =
      ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
    rw [Complex.blaschkeFactor_def, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'), Complex.norm_one_sub_conj_mul_sq_sub_norm_sub_sq]
  rw [heq]
  calc ((1 - ‖z‖ ^ 2) / 4) * (1 - ‖w‖) = ((1 - ‖w‖) * (1 - ‖z‖ ^ 2)) / 4 := by ring
    _ ≤ ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) / 4 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w]) h1z.le) (by norm_num)
    _ ≤ ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw).le h1z.le)
          (pow_pos hden_pos 2) hden_sq_le

private lemma norm_blaschkeFactor_sq_le_exp {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    ‖Complex.blaschkeFactor w z‖ ^ 2 ≤ Real.exp (-(((1 - ‖z‖ ^ 2) / 4) * (1 - ‖w‖))) := by
  linarith [one_sub_norm_blaschkeFactor_sq_ge hw hz,
    Real.add_one_le_exp (-(((1 - ‖z‖ ^ 2) / 4) * (1 - ‖w‖)))]

/-- **Szász completeness theorem (orthogonal complement characterization).** If
$a : \mathbb{N} \to B(0, 1)$ satisfies $\neg \mathrm{Summable}\,(n \mapsto 1 - \|a_n\|)$, then the
Takenaka–Malmquist span has trivial orthogonal complement in `TauCeti.HardySpace`. -/
theorem orthogonal_span_takenakaMalmquistSeq_eq_bot (a : ℕ → ℂ)
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) (hdiv : ¬ Summable (fun n ↦ 1 - ‖a n‖)) :
    (Submodule.span ℂ (Set.range (takenakaMalmquistSeq a ha)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le; intro f hf
  refine (HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have hbound : ∀ n : ℕ, ‖f.diskFunction z‖ ^ 2 ≤ (‖f‖ ^ 2 / (1 - ‖z‖ ^ 2)) *
      Real.exp (-((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖)) := fun n ↦ by
    let p : Fin n → Metric.ball (0 : ℂ) 1 := fun j ↦ ⟨a j.val, ha j.val⟩
    have hf_orth : f ∈ (takenakaMalmquistSpan p)ᗮ := by
      rw [takenakaMalmquistSpan_def, Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [takenakaMalmquist_prefix_eq ha j.isLt]
        exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨j.val, rfl⟩)
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [orthogonal_takenakaMalmquistSpan_eq_range p] at hf_orth
    obtain ⟨hn, hhn⟩ := hf_orth
    have hhn' : toeplitz (finiteBlaschkeLp p) hn = f := hhn
    have hnorm_hn : ‖hn‖ = ‖f‖ := by
      rw [← hhn',
        norm_toeplitz_apply_eq_of_isInnerMultiplier (isInnerMultiplier_finiteBlaschkeLp p)]
    have hfn_eq : f.diskFunction z =
        Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z * hn.diskFunction z := by
      rw [← hhn', diskFunction_toeplitz_finiteBlaschkeLp p hn hz1,
        finiteBlaschkeDisk_eq_finiteBlaschkeProd]
    have hB_sq : ‖Complex.finiteBlaschkeProd (fun j : Fin n ↦ a j.val) z‖ ^ 2 ≤
        Real.exp (-((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖)) := by
      rw [Complex.finiteBlaschkeProd_apply, norm_prod, ← Finset.prod_pow]
      calc ∏ j : Fin n, ‖Complex.blaschkeFactor (a j.val) z‖ ^ 2
          ≤ ∏ j : Fin n, Real.exp (-(((1 - ‖z‖ ^ 2) / 4) * (1 - ‖a j.val‖))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
              norm_blaschkeFactor_sq_le_exp (mem_ball_zero_iff.mp (ha j.val)) hz1
        _ = Real.exp (∑ j : Fin n, -(((1 - ‖z‖ ^ 2) / 4) * (1 - ‖a j.val‖))) := by
            rw [← Real.exp_sum]
        _ = Real.exp (-((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖)) := by
            congr 1; rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun j ↦ 1 - ‖a j‖), neg_mul]
    have hhn_sq : ‖hn.diskFunction z‖ ^ 2 ≤ ‖f‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
      have hle := hn.norm_diskFunction_le hz1; rw [hnorm_hn] at hle
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [div_pow, Real.sq_sqrt h1z.le] at hsq
    rw [hfn_eq, norm_mul, mul_pow, mul_comm (‖f‖ ^ 2 / (1 - ‖z‖ ^ 2))]
    exact mul_le_mul hB_sq hhn_sq (sq_nonneg _) (Real.exp_pos _).le
  have hsum_top : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 - ‖a j‖)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun j ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (ha j)).le)).mp hdiv
  have h1 := hsum_top.const_mul_atTop (show 0 < (1 - ‖z‖ ^ 2) / 4 by positivity)
  have h2 : Tendsto (fun n : ℕ ↦ -((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖))
      atTop atBot := (tendsto_neg_atTop_atBot.comp h1).congr fun n ↦ by simp [neg_mul]
  have h3 : Tendsto (fun n : ℕ ↦
      Real.exp (-((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have hexp_lim : Tendsto (fun n : ℕ ↦ (‖f‖ ^ 2 / (1 - ‖z‖ ^ 2)) *
      Real.exp (-((1 - ‖z‖ ^ 2) / 4) * ∑ j ∈ Finset.range n, (1 - ‖a j‖))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h3.const_mul (‖f‖ ^ 2 / (1 - ‖z‖ ^ 2))
  simpa using tendsto_nhds_unique tendsto_const_nhds
    (squeeze_zero (fun _ ↦ sq_nonneg _) hbound hexp_lim)

/-- **Szász completeness theorem (density form).** When $\neg \mathrm{Summable}\,(n \mapsto
1 - \|a_n\|)$, the Takenaka–Malmquist system spans a dense subspace of `TauCeti.HardySpace`. -/
theorem topologicalClosure_span_takenakaMalmquistSeq_eq_top (a : ℕ → ℂ)
    (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1) (hdiv : ¬ Summable (fun n ↦ 1 - ‖a n‖)) :
    (Submodule.span ℂ (Set.range (takenakaMalmquistSeq a ha))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    orthogonal_span_takenakaMalmquistSeq_eq_bot a ha hdiv, Submodule.bot_orthogonal_eq_top]

/-- **Takenaka–Malmquist Hilbert basis of $H^2(\mathbb{T})$.** Under the Szász divergence
condition, `TauCeti.takenakaMalmquistSeq a ha` forms a `HilbertBasis ℕ ℂ HardySpace`. -/
def takenakaMalmquistSeqBasis (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖a n‖)) : HilbertBasis ℕ ℂ HardySpace :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_takenakaMalmquistSeq a ha)
    (orthogonal_span_takenakaMalmquistSeq_eq_bot a ha hdiv)

/-- The $n$-th vector of `TauCeti.takenakaMalmquistSeqBasis` is `TauCeti.takenakaMalmquistSeq`. -/
@[simp] theorem coe_takenakaMalmquistSeqBasis (a : ℕ → ℂ) (ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖a n‖)) :
    ⇑(takenakaMalmquistSeqBasis a ha hdiv) = takenakaMalmquistSeq a ha :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Every nonempty periodic sequence in $B(0, 1)$ satisfies the Blaschke divergence condition. -/
theorem not_summable_one_sub_norm_periodic {p : ℕ} (hp : 0 < p) {a : Fin p → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) :
    ¬ Summable (fun n ↦ 1 - ‖periodicSeq hp a n‖) := by
  intro hsum
  have hlim : Tendsto (fun k : ℕ ↦ 1 - ‖periodicSeq hp a (k * p)‖) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h ↦ Nat.mul_le_mul_right p h) fun b ↦ ⟨b, by nlinarith⟩)
  have hconst : (fun k : ℕ ↦ 1 - ‖periodicSeq hp a (k * p)‖) =
      fun _ : ℕ ↦ 1 - ‖a ⟨0, hp⟩‖ := funext fun k ↦ by
    have hper : periodicSeq hp a (k * p) = a ⟨0, hp⟩ := by
      simpa only [zero_add, periodicSeq_apply_lt hp a hp] using periodicSeq_apply_add_mul hp a 0 k
    rw [hper]
  rw [hconst] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim, mem_ball_zero_iff.mp (ha ⟨0, hp⟩)]

/-- Periodic Takenaka–Malmquist Hilbert basis of `TauCeti.HardySpace`. -/
def takenakaMalmquistPeriodicBasis {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) : HilbertBasis ℕ ℂ HardySpace :=
  takenakaMalmquistSeqBasis (periodicSeq hp a) (periodicSeq_mem_ball hp ha)
    (not_summable_one_sub_norm_periodic hp ha)

/-- The $n$-th vector of `TauCeti.takenakaMalmquistPeriodicBasis` is the periodic TM vector. -/
@[simp] theorem coe_takenakaMalmquistPeriodicBasis {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) :
    ⇑(takenakaMalmquistPeriodicBasis hp a ha) =
      takenakaMalmquistSeq (periodicSeq hp a) (periodicSeq_mem_ball hp ha) :=
  coe_takenakaMalmquistSeqBasis _ _ _

end SzaszCompleteness

/-! ### Section 6: Positive and Sharpness Benchmark Witnesses -/

section Witnesses

/-- Positive witness: `takenakaMalmquistFin` at index $0$ never vanishes at $\sigma_0$. -/
theorem takenakaMalmquistFin_zero_diskFunction_ne_zero (w : ℂ)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (takenakaMalmquistFin (fun _ : Fin 1 ↦ w) (fun _ ↦ hw) 0).diskFunction w ≠ 0 :=
  takenakaMalmquistFin_diskFunction_ne_zero (fun _ : Fin 1 ↦ w) (fun _ ↦ hw)
    fun j hj ↦ absurd hj (Fin.not_lt_zero j)

/-- Sharpness witness for `TauCeti.takenakaMalmquistFin_diskFunction_ne_zero`: when $\sigma_0 =
\sigma_1$, predecessor separation fails at $n = 1$ and $\Phi_{\sigma, 1}(\sigma_1) = 0$. -/
theorem takenakaMalmquistFin_one_diskFunction_eq_zero_of_repeat :
    (takenakaMalmquistFin (fun _ : Fin 2 ↦ (0 : ℂ))
      (fun _ ↦ mem_ball_self zero_lt_one) 1).diskFunction 0 = 0 :=
  takenakaMalmquistFin_diskFunction_eq_zero_of_lt
    (fun _ : Fin 2 ↦ (0 : ℂ)) (fun _ ↦ mem_ball_self zero_lt_one)
    (show (0 : Fin 2) < 1 by decide)

/-- Sharpness witness for the pole-avoidance hypothesis `∀ j : Fin n, a j ≠ z` in
`TauCeti.diskFunction_takenakaMalmquistSeq_succ_div` and
`TauCeti.mobius_inverse_takenakaMalmquistSeq_ratio`: at $n = 1$ with $a_0 = z = 0$ and $a_1 = 1/2$,
the ratio $\Phi_2(0) / \Phi_1(0)$ collapses to $0$, failing both the target value and recovery. -/
theorem mobius_ratio_sharpness_at_pole_one :
    let a : ℕ → ℂ := fun n ↦ if n = 1 then (1 / 2 : ℂ) else 0
    have ha : ∀ n, a n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
      dsimp only [a]; split_ifs <;> norm_num
    let κ : ℝ := Real.sqrt ((1 - ‖a 2‖ ^ 2) / (1 - ‖a 1‖ ^ 2))
    let U : ℂ :=
      (takenakaMalmquistSeq a ha 2).diskFunction 0 /
        (takenakaMalmquistSeq a ha 1).diskFunction 0
    U = 0 ∧ U ≠ (κ : ℂ) * ((0 - a 1) / (1 - starRingEnd ℂ (a 2) * 0)) ∧
      (U / (κ : ℂ) + a 1) / (1 + starRingEnd ℂ (a 2) * (U / (κ : ℂ))) ≠ 0 := by
  intro a ha κ U
  have h1 : (takenakaMalmquistSeq a ha 1).diskFunction 0 = 0 := by
    rw [diskFunction_takenakaMalmquistSeq a ha 1 (by norm_num), Complex.finiteBlaschkeProd_apply]
    simp [a]
  have hU0 : U = 0 := by dsimp only [U]; rw [h1, div_zero]
  have hκ_pos : 0 < κ := by dsimp only [κ, a]; norm_num
  have ha1 : a 1 = (1 / 2 : ℂ) := by simp [a]
  have ha2 : a 2 = 0 := by simp [a]
  refine ⟨hU0, ?_, ?_⟩
  · rw [hU0, ha1, ha2]; simp only [map_zero, zero_mul, sub_zero, div_one, zero_sub, ne_eq]
    exact Ne.symm (mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ_pos.ne') (by norm_num))
  · rw [hU0, ha1, ha2]; norm_num

/-- Negative benchmark witness for the Szász divergence hypothesis: $a_n = 1 - (n + 2)^{-2}$
lies in $B(0, 1)$ yet satisfies $\mathrm{Summable}\,(n \mapsto 1 - \|a_n\|)$. -/
theorem summable_one_sub_norm_inv_sq :
    let a : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)
    (∀ n, a n ∈ Metric.ball (0 : ℂ) 1) ∧ Summable (fun n ↦ 1 - ‖a n‖) := by
  intro a
  have ha_mem : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 2) ^ 2 ∧ 1 - 1 / ((n : ℝ) + 2) ^ 2 < 1 := fun n ↦ by
    have hge : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hge
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (ha_mem n).1]; exact (ha_mem n).2
  · have heq : (fun n : ℕ ↦ 1 - ‖a n‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2 := funext fun n ↦ by
      dsimp only [a]; rw [Complex.norm_real, Real.norm_of_nonneg (ha_mem n).1]; ring
    rw [heq]
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ by positivity) fun n ↦ ?_
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((m : ℝ) + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      ((htel n).le.trans (sub_le_self 1 (by positivity)))
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ hk1.ne' hk2.ne', one_mul, mul_one,
      show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

end Witnesses

end TauCeti
