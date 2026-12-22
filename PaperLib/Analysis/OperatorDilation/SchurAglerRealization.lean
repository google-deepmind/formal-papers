/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.PolydiscModel

import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
import PaperLib.Analysis.OperatorDilation.AndoDilation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schur--Agler Realization, Bidisc Ando Theorem, and Hilbert-Space Weak Compactness

Proves Agler's representation and unitary realization theorem for `IsSchurAgler` on `polydisc d`
(`0 < d`), Ando's inequality on the bidisc (`d = 2`), and weak sequential compactness of bounded
sequences in separable complex Hilbert spaces, all under standard Lean axioms.

## Main declarations

* `OperatorDilation.exists_subseq_weaklyConvergent_of_bounded`,
  `OperatorDilation.tendsto_norm_of_weak_and_norm`,
  `OperatorDilation.PolydiscAglerDecomp.isSchurAgler`
* `OperatorDilation.IsSchurAgler.exists_separable_polydiscAglerDecomp`,
  `OperatorDilation.IsSchurAgler.exists_separable_unitaryRealization`,
  `OperatorDilation.isSchurAgler_iff_exists_polydiscAglerDecomp`,
  `OperatorDilation.isSchurAgler_iff_exists_separable_polydiscAglerDecomp`,
  `OperatorDilation.isSchurAgler_iff_exists_unitaryRealization`
* `OperatorDilation.norm_polydiscCalc_le_of_norm_le_two`,
  `OperatorDilation.IsSchurOn.isSchurAgler_two`, `OperatorDilation.isSchurAgler_two_iff_isSchurOn`
* `OperatorDilation.witness_coord_zero_bidisc_unitaryRealization`,
  `OperatorDilation.witness_const_two_ando_not_schurAgler`,
  `OperatorDilation.witness_tridisc_prod_isSchurAgler`

## References

* Jim Agler, Connor Evans, Zinaida Lykova, N. J. Young, *Boundary behavior of functions in the
  Schur-Agler class of the polydisc*, arXiv:2508.13742 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace OperatorDilation
universe u v

/-! ### Section 1: Weak Sequential Compactness in Separable Complex Hilbert Spaces -/
section WeakCompactness

/-- **Weak sequential compactness in separable complex Hilbert spaces.** Every norm-bounded
sequence `u : ℕ → H` (`‖u n‖ ≤ C`) admits a strictly increasing subsequence `u ∘ σ` converging
weakly to a vector `x ∈ H` with `‖x‖ ≤ C`. -/
theorem exists_subseq_weaklyConvergent_of_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {u : ℕ → H} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (x : H) (σ : ℕ → ℕ), StrictMono σ ∧ ‖x‖ ≤ C ∧
      ∀ y : H, Tendsto (fun n ↦ ⟪y, u (σ n)⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ) := by
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨φ, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_univ_pi fun k : ℕ ↦ isCompact_closedBall (0 : ℂ) (‖seq k‖ * C)).tendsto_subseq
      (x := fun n k ↦ ⟪seq k, u n⟫_ℂ) fun n k _ ↦ mem_closedBall_zero_iff.mpr <|
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
  have hconv_seq : ∀ k, Tendsto (fun n ↦ ⟪seq k, u (σ n)⟫_ℂ) atTop (𝓝 (φ k)) := fun k ↦
    (continuous_apply k).continuousAt.tendsto.comp hσ_lim
  have hconv : ∀ y : H, ∃ L : ℂ, Tendsto (fun n ↦ ⟪y, u (σ n)⟫_ℂ) atTop (𝓝 L) := fun y ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hseq.closure_eq ▸ mem_univ y)
      (ε / (3 * (C + 1))) (by positivity)
    rw [dist_eq_norm] at hk
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hconv_seq k).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, show ⟪y, u (σ m)⟫_ℂ - ⟪y, u (σ n)⟫_ℂ = ⟪y - seq k, u (σ m)⟫_ℂ +
      (⟪seq k, u (σ m)⟫_ℂ - ⟪seq k, u (σ n)⟫_ℂ) - ⟪y - seq k, u (σ n)⟫_ℂ by
        simp only [inner_sub_left]; ring]
    have hbd : ∀ j, ‖⟪y - seq k, u (σ j)⟫_ℂ‖ < ε / 3 := fun j ↦
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))).trans_lt
        <| (mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) (norm_nonneg _)).trans_lt <|
          (mul_lt_mul_of_pos_right hk (by positivity : 0 < C + 1)).trans_eq (by field_simp)
    have h3 : ‖⟪seq k, u (σ m)⟫_ℂ - ⟪seq k, u (σ n)⟫_ℂ‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN m hm n hn
    linarith [norm_sub_le (⟪y - seq k, u (σ m)⟫_ℂ + (⟪seq k, u (σ m)⟫_ℂ - ⟪seq k, u (σ n)⟫_ℂ))
      ⟪y - seq k, u (σ n)⟫_ℂ,
      norm_add_le ⟪y - seq k, u (σ m)⟫_ℂ (⟪seq k, u (σ m)⟫_ℂ - ⟪seq k, u (σ n)⟫_ℂ), hbd m, hbd n]
  choose L hL using hconv
  have hstar : ∀ y : H, Tendsto (fun n ↦ ⟪u (σ n), y⟫_ℂ) atTop (𝓝 (star (L y))) := fun y ↦ by
    simpa [Function.comp_def, inner_conj_symm] using (continuous_star.tendsto (L y)).comp (hL y)
  let F : H →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun y ↦ star (L y)
      map_add' := fun y₁ y₂ ↦ tendsto_nhds_unique (hstar (y₁ + y₂))
        (((hstar y₁).add (hstar y₂)).congr fun n ↦ (inner_add_right _ _ _).symm)
      map_smul' := fun c y ↦ tendsto_nhds_unique (hstar (c • y))
        (((hstar y).const_mul c).congr fun n ↦ (inner_smul_right _ _ _).symm) }
    C fun y ↦ le_of_tendsto (hstar y).norm <| Filter.Eventually.of_forall fun n ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))
  refine ⟨(InnerProductSpace.toDual ℂ H).symm F, σ, hσ_mono,
    by rw [LinearIsometryEquiv.norm_map]; exact LinearMap.mkContinuous_norm_le _ hC0 _, fun y ↦ ?_⟩
  have h1 : ⟪(InnerProductSpace.toDual ℂ H).symm F, y⟫_ℂ = star (L y) := by
    change InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm F) y = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [← inner_conj_symm, h1]; change Tendsto _ _ (𝓝 (star (star (L y)))); rw [star_star]; exact hL y

/-- **Kadets--Klee strong convergence in complex Hilbert spaces.** If `u n → x` weakly and
`‖u n‖ → ‖x‖`, then `u n → x` in norm. -/
theorem tendsto_norm_of_weak_and_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ℕ → H} {x : H}
    (hweak : ∀ y : H, Tendsto (fun n ↦ ⟪y, u n⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ))
    (hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖)) : Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hre : Tendsto (fun n ↦ (⟪x, u n⟫_ℂ).re) atTop (𝓝 (‖x‖ ^ 2)) :=
    hxx ▸ (Complex.continuous_re.tendsto ⟪x, x⟫_ℂ).comp (hweak x)
  have hsq : Tendsto (fun n ↦ ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
    have hlim := ((hnorm.pow 2).sub (hre.const_mul 2)).add (tendsto_const_nhds (x := ‖x‖ ^ 2))
    rw [show ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 = 0 by ring] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, ← inner_conj_symm x (u n), Complex.conj_re]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end WeakCompactness

/-! ### Section 2: Agler Model to Schur--Agler Class (`PolydiscAglerDecomp.isSchurAgler`) -/
section ModelToSchurAgler

private lemma ringInverse_one_sub_eq_tsum {R : Type*} [NormedRing R] [CompleteSpace R]
    {t : R} (ht : ‖t‖ < 1) : Ring.inverse (1 - t) = ∑' k : ℕ, t ^ k := by
  have hgeom : Summable fun k : ℕ ↦ t ^ k := summable_geometric_of_norm_lt_one ht
  have hmul : (1 - t) * (∑' k : ℕ, t ^ k) = 1 := by
    rw [sub_mul, one_mul, ← hgeom.tsum_mul_left, hgeom.tsum_eq_zero_add, pow_zero]
    simp_rw [← pow_succ']; abel
  have h := congrArg (Ring.inverse (1 - t) * ·) hmul
  have hu : Ring.inverse (1 - t) * (1 - t) = 1 :=
    Ring.inverse_mul_cancel _ (Units.oneSub t ht).isUnit
  rw [← mul_assoc, hu, one_mul, mul_one] at h; exact h.symm

private lemma opMonomial_succ' {m : ℕ} {R : Type*} [Monoid R] (X : Fin (m + 1) → R)
    (α : Fin (m + 1) → ℕ) :
    opMonomial X α = X 0 ^ α 0 * opMonomial (X ∘ Fin.succ) (α ∘ Fin.succ) := by
  rw [opMonomial_def, opMonomial_def, List.ofFn_succ, List.prod_cons]; rfl

private lemma opMonomial_zero_exp {m : ℕ} {R : Type*} [Monoid R] (Y : Fin m → R) :
    opMonomial Y 0 = 1 := by
  induction m with
  | zero => exact opMonomial_zero _ _
  | succ m ih => rw [opMonomial_succ', Pi.zero_apply, pow_zero, one_mul]; exact ih (Y ∘ Fin.succ)

private lemma opMonomial_mul_comm {m : ℕ} {R : Type*} [Monoid R] (Y : Fin m → R)
    (hY : ∀ i j, Commute (Y i) (Y j)) (j₀ : Fin m) (α : Fin m → ℕ) :
    Y j₀ * opMonomial Y α = opMonomial Y (fun j ↦ (if j = j₀ then 1 else 0) + α j) := by
  induction m with
  | zero => exact j₀.elim0
  | succ m ih =>
    rw [opMonomial_succ', opMonomial_succ']; refine Fin.cases ?_ (fun i ↦ ?_) j₀
    · rw [← mul_assoc, ← pow_succ']; congr 1
      · simp [add_comm]
      · congr 1; ext j; simp
    · rw [← mul_assoc, ((hY i.succ 0).pow_right (α 0)).eq, mul_assoc]
      change Y 0 ^ α 0 * ((Y ∘ Fin.succ) i * opMonomial (Y ∘ Fin.succ) (α ∘ Fin.succ)) = _
      rw [ih (Y ∘ Fin.succ) (fun _ _ ↦ hY _ _) i (α ∘ Fin.succ)]; congr 1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero i), zero_add]
      · congr 1; ext j; simp [Fin.succ_inj]

private def wordDeg {d l : ℕ} (f : Fin l → Fin d) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin l ↦ f i = j).card

private lemma sum_wordDeg {d l : ℕ} (f : Fin l → Fin d) : ∑ j : Fin d, wordDeg f j = l := by
  simp only [wordDeg, Finset.card_filter]; rw [Finset.sum_comm]; simp

private lemma listProd_comm_eq_opMonomial {d l : ℕ} {R : Type*} [Monoid R] (Y : Fin d → R)
    (hY : ∀ i j, Commute (Y i) (Y j)) (f : Fin l → Fin d) :
    (List.ofFn fun i : Fin l ↦ Y (f i)).prod = opMonomial Y (wordDeg f) := by
  induction l with
  | zero =>
    simp [show wordDeg f = (0 : Fin d → ℕ) from funext fun _ ↦ by simp [wordDeg],
      opMonomial_zero_exp]
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons]
    change Y (f 0) * (List.ofFn fun i : Fin l ↦ Y ((f ∘ Fin.succ) i)).prod = _
    rw [ih (f ∘ Fin.succ), opMonomial_mul_comm Y hY (f 0)]; congr 1; ext j
    simp only [wordDeg, Finset.card_filter, Fin.sum_univ_succ, Function.comp_apply, eq_comm]

private def finConsEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun s ↦ (s 0, Fin.tail s), fun _ ↦ Prod.ext rfl (by ext i; rfl),
   fun _ ↦ by ext i; cases i using Fin.cases <;> rfl⟩

private def degFinset (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j = m

private lemma mem_degFinset {d m : ℕ} {α : Fin d → ℕ} : α ∈ degFinset d m ↔ ∑ j, α j = m := by
  simp only [degFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j; have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma degFinset_zero (d : ℕ) : degFinset d 0 = {0} := by
  ext α; simp only [mem_degFinset, Finset.mem_singleton, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_implies]; exact ⟨fun h ↦ funext h, fun h j ↦ by simp [h]⟩

private def degFiberEquiv (d n : ℕ) :
    {α : Fin d → ℕ // ∑ j, α j = n} ≃ {α // α ∈ degFinset d n} :=
  ⟨fun p ↦ ⟨p.val, mem_degFinset.mpr p.property⟩, fun p ↦ ⟨p.val, mem_degFinset.mp p.property⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma hasSum_degFiber {d n : ℕ} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : (Fin d → ℕ) → E) :
    HasSum (fun c : {α : Fin d → ℕ // ∑ j, α j = n} ↦ f c.val) (∑ α ∈ degFinset d n, f α) := by
  have := Fintype.ofEquiv _ (degFiberEquiv d n).symm
  convert hasSum_fintype fun c : {α : Fin d → ℕ // ∑ j, α j = n} ↦ f c.val
  rw [← Finset.sum_attach (degFinset d n)]
  exact ((degFiberEquiv d n).sum_comp fun c : {α // α ∈ degFinset d n} ↦ f c.val).symm

private lemma hasSum_by_deg {d : ℕ} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [RegularSpace E] [ContinuousAdd E] {f : (Fin d → ℕ) → E} {s : E} (hf : HasSum f s) :
    HasSum (fun n : ℕ ↦ ∑ α ∈ degFinset d n, f α) s :=
  ((Equiv.sigmaFiberEquiv fun α : Fin d → ℕ ↦ ∑ j, α j).hasSum_iff.mpr hf).sigma
    fun _ ↦ hasSum_degFiber f

private lemma closedBall_pi_subset_polydisc {d : ℕ} {r : ℝ} (hr : r < 1) :
    (Set.univ.pi fun _ : Fin d ↦ closedBall (0 : ℂ) r) ⊆ polydisc d := fun _ hz ↦
  mem_polydisc.mpr fun j ↦
    (by simpa [mem_closedBall, dist_zero_right] using hz j trivial : ‖_‖ ≤ r).trans_lt hr

private def realWordCoeff {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type v} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) {k : ℕ} (f : Fin (k + 1) → Fin d) : ℂ :=
  ⟪r.β, m.decomp.P (f 0) ((List.ofFn fun i : Fin k ↦ r.D ∘L m.decomp.P (f i.succ)).prod r.γ)⟫_ℂ

private def realDegCoeff {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type v} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {m : PolydiscAglerDecomp φ L}
    (r : PolydiscRealization m) (α : Fin d → ℕ) : ℂ :=
  match ∑ j, α j with
  | 0 => r.a
  | k + 1 =>
    ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = α), realWordCoeff r f

private lemma isCompleteReinhardt_polydisc' (d : ℕ) :
    Complex.IsCompleteReinhardt (polydisc d) :=
  Complex.isCompleteReinhardt_iff.mpr fun _ _ hz hw j ↦ (hw j).trans_lt (mem_polydisc.mp hz j)

private lemma realDegCoeff_eq_holomorphicTaylorCoeff {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type v}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {m : PolydiscAglerDecomp φ L} (r : PolydiscRealization m) (α : Fin d → ℕ) :
    realDegCoeff r α = Complex.holomorphicTaylorCoeff φ 0 α := by
  by_cases hd0 : d = 0
  · subst hd0; have hα0 : α = 0 := Subsingleton.elim _ _
    have hφ0 : φ 0 = r.a := by simpa [aglerTupleOp_zero] using r.transfer_eq (zero_mem_polydisc 0)
    rw [hα0, Complex.holomorphicTaylorCoeff_zero, hφ0]; simp [realDegCoeff]
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hpow_z : ∀ (z : Fin d → ℂ) (k : ℕ) (y : L),
      ((r.D ∘L aglerTupleOp m.decomp.P z) ^ k) y =
        ∑ f : Fin k → Fin d, (∏ i, z (f i)) •
          ((List.ofFn fun i : Fin k ↦ r.D ∘L m.decomp.P (f i)).prod y) := fun z k y ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_sum]
      have hs : ∀ x : L, (r.D ∘L aglerTupleOp m.decomp.P z) x =
          ∑ j : Fin d, z j • (r.D ∘L m.decomp.P j) x := fun x ↦ by
        simp [aglerTupleOp_apply, map_sum, map_smul]
      simp_rw [map_smul, hs, Finset.smul_sum, smul_smul]
      have hsum := (finConsEquiv (Fin d) k).sum_comp fun f : Fin (k + 1) → Fin d ↦
        (∏ i, z (f i)) • ((List.ofFn fun i : Fin (k + 1) ↦ r.D ∘L m.decomp.P (f i)).prod y)
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum; rw [← hsum]
      exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [finConsEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_comm]
  have hterm_eq : ∀ (k : ℕ) (z : Fin d → ℂ),
      ⟪r.β, aglerTupleOp m.decomp.P z (((r.D ∘L aglerTupleOp m.decomp.P z) ^ k) r.γ)⟫_ℂ =
        ∑ β ∈ degFinset d (k + 1), (∏ j : Fin d, z j ^ β j) • realDegCoeff r β := fun k z ↦ by
    rw [hpow_z, map_sum, inner_sum]
    have h1 : ∀ f : Fin k → Fin d,
        ⟪r.β, aglerTupleOp m.decomp.P z ((∏ i, z (f i)) •
          ((List.ofFn fun i : Fin k ↦ r.D ∘L m.decomp.P (f i)).prod r.γ))⟫_ℂ =
        ∑ j : Fin d, realWordCoeff r (Fin.cons j f) *
          ∏ i : Fin (k + 1), z ((Fin.cons j f : Fin (k + 1) → Fin d) i) := fun f ↦ by
      rw [map_smul, aglerTupleOp_apply, inner_smul_right, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      change (∏ i, z (f i)) * (z j * realWordCoeff r (Fin.cons j f)) = _; ring
    simp_rw [h1]
    have hsum := (finConsEquiv (Fin d) k).sum_comp fun f : Fin (k + 1) → Fin d ↦
      realWordCoeff r f * ∏ i : Fin (k + 1), z (f i)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum
    simp only [finConsEquiv, Equiv.coe_fn_mk] at hsum; rw [hsum]
    have hprod : ∀ f : Fin (k + 1) → Fin d, (∏ i, z (f i)) = ∏ j, z j ^ wordDeg f j := fun f ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f)
        fun _ _ ↦ Finset.mem_univ _]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_congr rfl (fun i hi ↦ congrArg z (Finset.mem_filter.mp hi).2),
          Finset.prod_const]; rfl
    simp_rw [hprod]
    rw [← Finset.sum_fiberwise_of_maps_to (t := degFinset d (k + 1)) (g := wordDeg)
      fun f _ ↦ mem_degFinset.mpr (sum_wordDeg f)]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [realDegCoeff, mem_degFinset.mp hβ, smul_eq_mul, mul_comm (∏ j, z j ^ β j),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  have h1d : (1 : ℝ) / (4 * d) < 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_lt_div_of_pos_left zero_lt_one zero_lt_two (by linarith)
  let ρ : ℝ := 1 / (4 * d); have hρ0 : 0 < ρ := by positivity
  have hdρ : (d : ℝ) * ρ = 1 / 4 := by dsimp [ρ]; field_simp
  have hρ_sub := closedBall_pi_subset_polydisc (d := d) (h1d.trans (by norm_num))
  have hm_sum : Summable fun β : Fin d → ℕ ↦ ‖(∏ j, (ρ : ℂ) ^ β j) • realDegCoeff r β‖ := by
    rw [← (Equiv.sigmaFiberEquiv fun β : Fin d → ℕ ↦ ∑ j, β j).summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun n ↦ (hasSum_degFiber (n := n) fun β ↦
        ‖(∏ j, (ρ : ℂ) ^ β j) • realDegCoeff r β‖).summable, ?_⟩
    have hmaj : Summable fun n : ℕ ↦
        (if n = 0 then ‖r.a‖ else ‖r.β‖ * ‖r.γ‖ * (1 / 4 : ℝ) ^ n) := by
      refine (summable_nat_add_iff 1).mp ?_
      simpa [pow_succ', mul_assoc] using ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)).mul_left (‖r.β‖ * ‖r.γ‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    change (∑' y : {β : Fin d → ℕ // ∑ j, β j = n},
        ‖(∏ j, (ρ : ℂ) ^ y.val j) • realDegCoeff r y.val‖)
      ≤ _
    rw [(hasSum_degFiber (n := n) fun β ↦ ‖(∏ j, (ρ : ℂ) ^ β j) • realDegCoeff r β‖).tsum_eq]
    cases n with
    | zero => simp [degFinset_zero, realDegCoeff]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hP : ∀ j, ‖m.decomp.P j‖ ≤ 1 := fun j ↦
        (m.decomp.norm_aglerTupleOp_le_of_forall (z := Pi.single j 1) (C := 1) zero_le_one
          fun i ↦ by by_cases h : i = j <;> simp [h]).trans_eq'
          (by simp [aglerTupleOp_def, Pi.single_apply])
      have hop : ∀ (l : ℕ) (g : Fin l → Fin d),
          ‖(List.ofFn fun i : Fin l ↦ r.D ∘L m.decomp.P (g i)).prod‖ ≤ 1 := by
        intro l; induction l with
        | zero => intro _; simp [opNorm_le_bound _ zero_le_one]
        | succ l' ihl =>
          intro g; rw [List.ofFn_succ, List.prod_cons]
          refine (norm_mul_le _ _).trans <| (mul_le_mul ((opNorm_comp_le _ _).trans <|
            (mul_le_mul r.norm_D_le_one (hP _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
            (ihl (g ∘ Fin.succ)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hterm_le : ∀ β ∈ degFinset d (k + 1),
          ‖(∏ j, (ρ : ℂ) ^ β j) • realDegCoeff r β‖ ≤
            ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = β),
              ‖r.β‖ * ‖r.γ‖ * ρ ^ (k + 1) := fun β hβ ↦ by
        simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
          Finset.prod_pow_eq_pow_sum, mem_degFinset.mp hβ, realDegCoeff]
        calc ρ ^ (k + 1) * ‖∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = β),
                realWordCoeff r f‖
            ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = β),
                ρ ^ (k + 1) * ‖realWordCoeff r f‖ := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = β),
                ‖r.β‖ * ‖r.γ‖ * ρ ^ (k + 1) := Finset.sum_le_sum fun f _ ↦ by
              have hprod_le : ‖(List.ofFn fun i : Fin k ↦ r.D ∘L m.decomp.P (f i.succ)).prod r.γ‖ ≤
                  ‖r.γ‖ := (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hop k _))
              have hwc : ‖realWordCoeff r f‖ ≤ ‖r.β‖ * ‖r.γ‖ :=
                (norm_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
                  ((le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (hP _) (norm_nonneg _)).trans
                    ((one_mul _).le.trans hprod_le))) (norm_nonneg _)
              exact (mul_le_mul_of_nonneg_left hwc (by positivity)).trans_eq (mul_comm _ _)
      calc ∑ β ∈ degFinset d (k + 1), ‖(∏ j, (ρ : ℂ) ^ β j) • realDegCoeff r β‖
          ≤ ∑ β ∈ degFinset d (k + 1),
              ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin d ↦ wordDeg f = β),
                ‖r.β‖ * ‖r.γ‖ * ρ ^ (k + 1) := Finset.sum_le_sum hterm_le
        _ = ∑ _ : Fin (k + 1) → Fin d, ‖r.β‖ * ‖r.γ‖ * ρ ^ (k + 1) :=
            Finset.sum_fiberwise_of_maps_to (fun f _ ↦ mem_degFinset.mpr (sum_wordDeg f)) _
        _ = ‖r.β‖ * ‖r.γ‖ * (1 / 4 : ℝ) ^ (k + 1) := by
            simp [Finset.sum_const, Fintype.card_fin, mul_pow, ← hdρ]; ring
  let Uρ : Set (Fin d → ℂ) := Set.univ.pi fun _ : Fin d ↦ ball (0 : ℂ) ρ
  have hUρ : IsOpen Uρ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball
  have hUρ_cr : Complex.IsCompleteReinhardt Uρ :=
    Complex.isCompleteReinhardt_iff.mpr fun _ _ hz hw j _ ↦
      mem_ball_zero_iff.mpr ((hw j).trans_lt (mem_ball_zero_iff.mp (hz j trivial)))
  have hUρ_sub : Uρ ⊆ polydisc d :=
    fun _ hz ↦ hρ_sub fun j _ ↦ ball_subset_closedBall (hz j trivial)
  have hsum_Uρ : ∀ z ∈ Uρ,
      HasSum (fun β : Fin d → ℕ ↦ (∏ j, z j ^ β j) • realDegCoeff r β) (φ z) := fun z hz ↦ by
    have hzn : ∀ j, ‖z j‖ ≤ ρ := fun j ↦ (mem_ball_zero_iff.mp (hz j trivial)).le
    have hzp : z ∈ polydisc d := hUρ_sub hz
    have hsum_z : Summable fun β : Fin d → ℕ ↦ (∏ j, z j ^ β j) • realDegCoeff r β :=
      (Summable.of_norm_bounded hm_sum fun β ↦ by
        simp only [norm_smul, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦
          pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
          (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hzn j) _) (norm_nonneg _)).of_norm
    have h0 : (∑ β ∈ degFinset d 0, (∏ j, z j ^ β j) • realDegCoeff r β) = r.a := by
      simp [degFinset_zero, realDegCoeff]
    have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      ∑ β ∈ degFinset d n, (∏ j, z j ^ β j) • realDegCoeff r β)).mpr (hasSum_by_deg hsum_z.hasSum)
    simp only [Finset.sum_range_one, h0, ← hterm_eq] at hshift
    have hgeom := summable_geometric_of_norm_lt_one (r.norm_D_comp_aglerTupleOp_lt_one hzp)
    let ΦL := (innerSL ℂ r.β).comp ((aglerTupleOp m.decomp.P z).comp
      (ContinuousLinearMap.apply ℂ L r.γ))
    have hφs : φ z = r.a + ∑' k, ⟪r.β, aglerTupleOp m.decomp.P z
        (((r.D ∘L aglerTupleOp m.decomp.P z) ^ k) r.γ)⟫_ℂ := by
      rw [r.transfer_eq hzp, ringInverse_one_sub_eq_tsum (r.norm_D_comp_aglerTupleOp_lt_one hzp)]
      exact congrArg (r.a + ·) (ΦL.hasSum hgeom.hasSum).tsum_eq.symm
    exact (show (∑' β : Fin d → ℕ, (∏ j, z j ^ β j) • realDegCoeff r β) = φ z by
      rw [hφs, add_comm]; exact eq_add_of_sub_eq hshift.tsum_eq.symm) ▸ hsum_z.hasSum
  exact congrFun ((Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, fun _ _ ↦ mem_ball_self hρ0⟩ hUρ hUρ_cr
    (m.isSchurOn.differentiableOn.mono hUρ_sub)).unique hsum_Uρ
    fun z hz ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      hUρ hUρ_cr (m.isSchurOn.differentiableOn.mono hUρ_sub) hz) α

/-- **Agler model implies Schur--Agler class.** Every function `φ : (Fin d → ℂ) → ℂ` admitting a
`PolydiscAglerDecomp φ L` on any complex Hilbert space `L : Type v` belongs to
`IsSchurAgler.{u} φ`. -/
theorem PolydiscAglerDecomp.isSchurAgler {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type v}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) : IsSchurAgler.{u} φ := by
  refine ⟨m.isSchurOn.differentiableOn, fun H _ _ _ T hT hcomm s hs ↦ ?_⟩
  let X : Fin d → (H →L[ℂ] H) := fun j ↦ (s : ℂ) • T j
  have hX_le : ∀ j, ‖X j‖ ≤ s := fun j ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_right hs.1 (hT j)
  have hX_lt : ∀ j, ‖X j‖ < 1 := fun j ↦ (hX_le j).trans_lt hs.2
  have hX_comm : ∀ i j, Commute (X i) (X j) := fun i j ↦ by
    change (X i) ∘L (X j) = (X j) ∘L (X i); simp only [X, smul_comp, comp_smul, hcomm i j]
  obtain ⟨r⟩ := m.nonempty_polydiscRealization
  let LH := HilbertTensor ℂ L H; let idH : H →L[ℂ] H := 1
  have hidH : ‖idH‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun _ ↦ by simp [idH]
  have hidH_star : idH† ∘L idH = 1 := ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℂ fun _ ↦ by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  let A_H : H →L[ℂ] H := r.a • idH
  let B_H : LH →L[ℂ] H := (HilbertTensor.lidIsometry ℂ H : HilbertTensor ℂ ℂ H →L[ℂ] H) ∘L
    HilbertTensor.mapL (innerSL ℂ r.β) idH
  let C_H : H →L[ℂ] LH := HilbertTensor.tmulRight ℂ r.γ
  let D_H : LH →L[ℂ] LH := HilbertTensor.mapL r.D idH
  have hB_tmul : ∀ (y : L) (h : H), B_H (HilbertTensor.tmul ℂ y h) = ⟪r.β, y⟫_ℂ • h := fun y h ↦ by
    change (HilbertTensor.lidIsometry ℂ H) (HilbertTensor.mapL (innerSL ℂ r.β) idH
      (HilbertTensor.tmul ℂ y h)) = _
    rw [HilbertTensor.mapL_tmul, HilbertTensor.lidIsometry_tmul]; rfl
  let toK := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ L).symm.toContinuousLinearMap
  let inlK : ℂ →L[ℂ] WithLp 2 (ℂ × L) := toK ∘L ContinuousLinearMap.inl ℂ ℂ L
  let inrK : L →L[ℂ] WithLp 2 (ℂ × L) := toK ∘L ContinuousLinearMap.inr ℂ ℂ L
  have hinl_adj : inlK† ∘L inlK = 1 := ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℂ fun _ ↦ by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp [inlK, toK, WithLp.prod_inner_apply]
  have hinr_adj : inrK† ∘L inrK = 1 := ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℂ fun _ ↦ by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp [inrK, toK, WithLp.prod_inner_apply]
  have hinlr_adj : inlK† ∘L inrK = 0 := ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℂ fun _ ↦ by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp [inlK, inrK, toK, WithLp.prod_inner_apply]
  let J₁ : H →L[ℂ] HilbertTensor ℂ (WithLp 2 (ℂ × L)) H := HilbertTensor.mapL inlK idH ∘L
    ((HilbertTensor.lidIsometry ℂ H).symm : H →L[ℂ] HilbertTensor ℂ ℂ H)
  let J₂ : LH →L[ℂ] HilbertTensor ℂ (WithLp 2 (ℂ × L)) H := HilbertTensor.mapL inrK idH
  have hJ₁_eq : ∀ h : H, J₁ h = HilbertTensor.tmul ℂ (WithLp.toLp 2 (1, (0 : L))) h := fun h ↦ by
    change HilbertTensor.mapL inlK idH ((HilbertTensor.lidIsometry ℂ H).symm h) = _
    rw [HilbertTensor.lidIsometry_symm_apply, HilbertTensor.mapL_tmul]; rfl
  have hJ_norm : ∀ (h : H) (u : LH), ‖J₁ h + J₂ u‖ ^ 2 = ‖h‖ ^ 2 + ‖u‖ ^ 2 := fun h u ↦ by
    have h1 : ‖J₁ h‖ = ‖h‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
      change ⟪HilbertTensor.mapL inlK idH ((HilbertTensor.lidIsometry ℂ H).symm h),
        HilbertTensor.mapL inlK idH ((HilbertTensor.lidIsometry ℂ H).symm h)⟫_ℂ = ⟪h, h⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, HilbertTensor.adjoint_mapL,
        ← ContinuousLinearMap.comp_apply, ← HilbertTensor.mapL_comp, hinl_adj, hidH_star,
        HilbertTensor.mapL_one_one]; exact (HilbertTensor.lidIsometry ℂ H).symm.inner_map_map h h
    have h2 : ‖J₂ u‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
      change ⟪HilbertTensor.mapL inrK idH u, HilbertTensor.mapL inrK idH u⟫_ℂ = ⟪u, u⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, HilbertTensor.adjoint_mapL,
        ← ContinuousLinearMap.comp_apply, ← HilbertTensor.mapL_comp, hinr_adj, hidH_star,
        HilbertTensor.mapL_one_one]; rfl
    have horth : ⟪J₁ h, J₂ u⟫_ℂ = 0 := by
      change ⟪HilbertTensor.mapL inlK idH ((HilbertTensor.lidIsometry ℂ H).symm h),
        HilbertTensor.mapL inrK idH u⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, HilbertTensor.adjoint_mapL,
        ← ContinuousLinearMap.comp_apply, ← HilbertTensor.mapL_comp, hinlr_adj,
        HilbertTensor.mapL_zero_left, zero_apply, inner_zero_right]
    simp only [sq]; rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, h1, h2]
  let V_H := HilbertTensor.mapL (colligationCLM r.a r.β r.γ r.D) idH
  have hV₁ : V_H ∘L J₁ = J₁ ∘L A_H + J₂ ∘L C_H := ContinuousLinearMap.ext fun h ↦ by
    dsimp only [V_H, J₂]; simp only [comp_apply, add_apply, hJ₁_eq]
    change HilbertTensor.mapL (colligationCLM r.a r.β r.γ r.D) idH
        (HilbertTensor.tmul ℂ (WithLp.toLp 2 (1, (0 : L))) h) =
      HilbertTensor.tmul ℂ (WithLp.toLp 2 (1, (0 : L))) (r.a • h) +
        HilbertTensor.mapL inrK idH (HilbertTensor.tmulRight ℂ r.γ h)
    rw [HilbertTensor.tmulRight_apply, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
      ← HilbertTensor.smul_tmul, show idH h = h from rfl, ← HilbertTensor.add_tmul]
    congr 1; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [inrK, toK]) (by simp [inrK, toK])
  have hV₂ : V_H ∘L J₂ = J₁ ∘L B_H + J₂ ∘L D_H := HilbertTensor.hom_ext fun y h ↦ by
    dsimp only [V_H, D_H, J₂]; simp only [comp_apply, add_apply, hB_tmul, hJ₁_eq]
    change HilbertTensor.mapL (colligationCLM r.a r.β r.γ r.D) idH
        (HilbertTensor.mapL inrK idH (HilbertTensor.tmul ℂ y h)) =
      HilbertTensor.tmul ℂ (WithLp.toLp 2 (1, (0 : L))) (⟪r.β, y⟫_ℂ • h) +
        HilbertTensor.mapL inrK idH (HilbertTensor.mapL r.D idH (HilbertTensor.tmul ℂ y h))
    rw [HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
      HilbertTensor.mapL_tmul, ← HilbertTensor.smul_tmul, show idH h = h from rfl,
      show idH h = h from rfl, ← HilbertTensor.add_tmul]
    congr 1; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [inrK, toK]) (by simp [inrK, toK])
  have hcoll_le : ∀ (h : H) (u : LH),
      ‖A_H h + B_H u‖ ^ 2 + ‖C_H h + D_H u‖ ^ 2 ≤ ‖h‖ ^ 2 + ‖u‖ ^ 2 := fun h u ↦ by
    have heq : J₁ (A_H h + B_H u) + J₂ (C_H h + D_H u) = V_H (J₁ h + J₂ u) := by
      have h1 := congrArg (· h) hV₁; have h2 := congrArg (· u) hV₂
      simp only [comp_apply, add_apply] at h1 h2; rw [map_add, map_add, map_add, h1, h2]; abel
    rw [← hJ_norm, ← hJ_norm, heq]
    have hVn : ‖V_H‖ ≤ 1 := (HilbertTensor.norm_mapL_le _ _).trans <|
      (mul_le_mul r.norm_colligationCLM_le_one hidH (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((V_H.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hVn)) 2
  let od_LH : OrthogonalDecomp d LH :=
    { P := fun j ↦ HilbertTensor.mapL (m.decomp.P j) idH
      isSelfAdjoint := fun j ↦ by
        rw [IsSelfAdjoint, HilbertTensor.star_mapL, m.decomp.isSelfAdjoint j,
          show star idH = idH from by simp [idH]]
      idem := fun j ↦ by
        rw [← HilbertTensor.mapL_comp, m.decomp.idem j, show idH ∘L idH = idH from rfl]
      orthog := fun i j hij ↦ by
        rw [← HilbertTensor.mapL_comp, m.decomp.orthog i j hij, HilbertTensor.mapL_zero_left]
      sum_eq_one := by
        have hsum : ∀ F : Finset (Fin d), ∑ j ∈ F, HilbertTensor.mapL (m.decomp.P j) idH =
            HilbertTensor.mapL (∑ j ∈ F, m.decomp.P j) idH := fun F ↦ by
          classical
          induction F using Finset.induction_on with
          | empty => simp [HilbertTensor.mapL_zero_left]
          | @insert a F ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, HilbertTensor.mapL_add_left]
        rw [hsum Finset.univ, m.decomp.sum_eq_one, HilbertTensor.mapL_one_one] }
  let X_P : LH →L[ℂ] LH := ∑ j : Fin d, HilbertTensor.mapL (m.decomp.P j) (X j)
  have hXP_norm : ‖X_P‖ ≤ s := opNorm_le_bound _ hs.1 fun u ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.1 (norm_nonneg _)),
      od_LH.norm_sq_eq_sum (X_P u), mul_pow, od_LH.norm_sq_eq_sum u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hproj : od_LH.P j ∘L X_P = HilbertTensor.mapL (1 : L →L[ℂ] L) (X j) ∘L od_LH.P j := by
      have h1 : od_LH.P j ∘L X_P = ∑ i, od_LH.P j ∘L HilbertTensor.mapL (m.decomp.P i) (X i) := by
        ext v; simp [X_P, map_sum]
      rw [h1, Finset.sum_eq_single j]
      · dsimp only [od_LH]; rw [← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp,
          m.decomp.idem j, show idH ∘L X j = X j from rfl, show X j ∘L idH = X j from rfl,
          show (1 : L →L[ℂ] L) ∘L m.decomp.P j = m.decomp.P j from rfl]
      · intro i _ hij; dsimp only [od_LH]
        rw [← HilbertTensor.mapL_comp, m.decomp.orthog j i hij.symm, HilbertTensor.mapL_zero_left]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hXj : ‖HilbertTensor.mapL (1 : L →L[ℂ] L) (X j)‖ ≤ s :=
      (HilbertTensor.norm_mapL_le _ _).trans <| (mul_le_mul
        (opNorm_le_bound _ zero_le_one fun _ ↦ by simp) (hX_le j) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul s)
    rw [show od_LH.P j (X_P u) = HilbertTensor.mapL (1 : L →L[ℂ] L) (X j) (od_LH.P j u) from
      congrArg (· u) hproj, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hXj (norm_nonneg _))) 2
  have hD_norm : ‖D_H‖ ≤ 1 := (HilbertTensor.norm_mapL_le _ _).trans <|
    (mul_le_mul r.norm_D_le_one hidH (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDX_lt : ‖D_H ∘L X_P‖ < 1 := (opNorm_comp_le _ _).trans_lt <|
    (mul_le_of_le_one_left (norm_nonneg _) hD_norm).trans_lt (hXP_norm.trans_lt hs.2)
  let R_op := Ring.inverse ((1 : LH →L[ℂ] LH) - D_H ∘L X_P)
  let W : H →L[ℂ] H := A_H + B_H ∘L X_P ∘L R_op ∘L C_H
  have hW_norm : ‖W‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun h ↦ by
    rw [one_mul]; let v := R_op (C_H h)
    have hv : C_H h + D_H (X_P v) = v := by
      have hm := congrArg (· (C_H h)) (Ring.mul_inverse_cancel _ (Units.oneSub _ hDX_lt).isUnit)
      change v - D_H (X_P v) = C_H h at hm; rw [← hm]; abel
    have h1 := hcoll_le h (X_P v)
    rw [show A_H h + B_H (X_P v) = W h from rfl, hv] at h1
    have hXv : ‖X_P v‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((X_P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hXP_norm.trans hs.2.le))) 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hpow_tmul : ∀ (k : ℕ) (y : L) (h : H), ((D_H ∘L X_P) ^ k) (HilbertTensor.tmul ℂ y h) =
      ∑ f : Fin k → Fin d, HilbertTensor.tmul ℂ
        ((List.ofFn fun i : Fin k ↦ r.D ∘L m.decomp.P (f i)).prod y)
        ((List.ofFn fun i : Fin k ↦ X (f i)).prod h) := fun k y h ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_sum]
      have hDX : ∀ (y' : L) (h' : H), (D_H ∘L X_P) (HilbertTensor.tmul ℂ y' h') =
          ∑ j : Fin d, HilbertTensor.tmul ℂ ((r.D ∘L m.decomp.P j) y') (X j h') := fun y' h' ↦ by
        simp only [comp_apply, X_P, sum_apply, map_sum, D_H]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul]; rfl
      simp_rw [hDX]
      have hsum := (finConsEquiv (Fin d) k).sum_comp fun f : Fin (k + 1) → Fin d ↦
        HilbertTensor.tmul ℂ ((List.ofFn fun i : Fin (k + 1) ↦ r.D ∘L m.decomp.P (f i)).prod y)
          ((List.ofFn fun i : Fin (k + 1) ↦ X (f i)).prod h)
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum; rw [← hsum]
      exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [finConsEquiv, List.ofFn_succ]
  have hterm_op : ∀ k : ℕ, B_H ∘L X_P ∘L ((D_H ∘L X_P) ^ k) ∘L C_H =
      ∑ α ∈ degFinset d (k + 1), Complex.holomorphicTaylorCoeff φ 0 α • opMonomial X α := fun k ↦ by
    ext h; simp only [comp_apply, sum_apply, smul_apply]
    change B_H (X_P (((D_H ∘L X_P) ^ k) (HilbertTensor.tmulRight ℂ r.γ h))) = _
    rw [HilbertTensor.tmulRight_apply, hpow_tmul, map_sum, map_sum]
    have hBX : ∀ (y' : L) (h' : H), B_H (X_P (HilbertTensor.tmul ℂ y' h')) =
        ∑ j : Fin d, ⟪r.β, m.decomp.P j y'⟫_ℂ • X j h' := fun y' h' ↦ by
      simp only [X_P, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [HilbertTensor.mapL_tmul, hB_tmul]
    simp_rw [hBX]
    have hsum := (finConsEquiv (Fin d) k).sum_comp fun f : Fin (k + 1) → Fin d ↦
      realWordCoeff r f • ((List.ofFn fun i : Fin (k + 1) ↦ X (f i)).prod h)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum
    refine (Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [finConsEquiv, realWordCoeff, List.ofFn_succ]).trans (hsum.trans ?_)
    simp_rw [listProd_comm_eq_opMonomial X hX_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (t := degFinset d (k + 1)) (g := wordDeg)
      fun f _ ↦ mem_degFinset.mpr (sum_wordDeg f)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [← realDegCoeff_eq_holomorphicTaylorCoeff r α]
    simp only [realDegCoeff, mem_degFinset.mp hα, Finset.sum_smul]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  have hW_hasSum : HasSum (fun k : ℕ ↦ ∑ α ∈ degFinset d (k + 1),
      Complex.holomorphicTaylorCoeff φ 0 α • opMonomial X α) (W - A_H) := by
    let Lmap := ((ContinuousLinearMap.compL ℂ H LH H).flip C_H).comp
      (ContinuousLinearMap.compL ℂ LH LH H (B_H ∘L X_P))
    have hs := (Lmap.hasSum (ringInverse_one_sub_eq_tsum hDX_lt ▸
      (summable_geometric_of_norm_lt_one hDX_lt).hasSum)).congr_fun fun k ↦ by
      simpa [Lmap, ContinuousLinearMap.comp_assoc] using (hterm_op k).symm
    simpa [Lmap, W, R_op, ContinuousLinearMap.comp_assoc] using hs
  have hcalc_hasSum : HasSum (fun k : ℕ ↦ ∑ α ∈ degFinset d (k + 1),
      Complex.holomorphicTaylorCoeff φ 0 α • opMonomial X α) (polydiscCalc φ X - A_H) := by
    have h0 : (∑ α ∈ degFinset d 0, Complex.holomorphicTaylorCoeff φ 0 α • opMonomial X α) = A_H :=
      by rw [degFinset_zero, Finset.sum_singleton, Complex.holomorphicTaylorCoeff_zero,
        opMonomial_zero_exp,
        show φ 0 = r.a by simpa [aglerTupleOp_zero] using r.transfer_eq (zero_mem_polydisc d)]
    simpa [Finset.sum_range_one, h0, add_comm] using
      (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ ∑ α ∈ degFinset d n,
        Complex.holomorphicTaylorCoeff φ 0 α • opMonomial X α)).mpr
        (hasSum_by_deg (hasSum_polydiscCalc m.isSchurOn.differentiableOn hX_lt))
  exact (sub_left_inj.mp (hcalc_hasSum.unique hW_hasSum)) ▸ hW_norm

end ModelToSchurAgler

/-! ### Section 3: Schur--Agler to Separable Model and Equivalences -/
section SchurAglerToModel

private def punitLpEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E ≃ₗᵢ[ℂ] lp (fun _ : PUnit.{u + 1} ↦ E) 2 where
  toFun x := lp.single 2 PUnit.unit x
  map_add' _ _ := by ext ⟨⟩; simp
  map_smul' _ _ := by ext ⟨⟩; simp
  invFun f := f PUnit.unit
  left_inv _ := by simp
  right_inv _ := by ext ⟨⟩; simp
  norm_map' _ := by simp

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {a : ι → M} {x : Filter α}
    (h : ∀ i ∈ s, Tendsto (f i) x (𝓝 (a i))) :
    Tendsto (fun b ↦ ∑ i ∈ s, f i b) x (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma exists_agler_matrix_of_isSchurAgler {d n : ℕ} (hd : 0 < d) {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {z : Fin n → Fin d → ℂ} (hz : ∀ a, z a ∈ polydisc d) :
    ∃ Γ : Fin d → Matrix (Fin n) (Fin n) ℂ, (∀ j, (Γ j).PosSemidef) ∧
      ∀ a b : Fin n,
        1 - star (φ (z a)) * φ (z b) = ∑ j, (1 - star (z a j) * z b j) * Γ j a b := by
  let w : Fin d → Fin n → ℂ := fun j a ↦ z a j
  have hw : ∀ j a, ‖w j a‖ < 1 := fun j a ↦ mem_polydisc.mp (hz a) j
  refine exists_posSemidef_agler_decomposition_matrix hd hw (v := fun a ↦ φ (z a)) fun S hS ↦ ?_
  let En := EuclideanSpace ℂ (Fin n); let H : Type u := lp (fun _ : PUnit.{u + 1} ↦ En) 2
  let eH : En ≃ₗᵢ[ℂ] H := punitLpEquiv.{u} En
  let toE := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let Smat : Matrix (Fin n) (Fin n) ℂ := S
  let Sinv : Matrix (Fin n) (Fin n) ℂ := ↑(S⁻¹ : GL (Fin n) ℂ)
  rw [← Matrix.coe_units_inv S] at hS ⊢
  change ∀ j, ‖Smat * Matrix.diagonal (w j) * Sinv‖ ≤ 1 at hS
  change ‖Smat * Matrix.diagonal (fun a ↦ φ (z a)) * Sinv‖ ≤ 1
  let Se : En ≃L[ℂ] En :=
    { toLinearMap := (toE Smat).toLinearMap, invFun := toE Sinv
      left_inv := fun x ↦ by
        change (toE Sinv * toE Smat) x = x; rw [← map_mul, Units.inv_mul, map_one]; rfl
      right_inv := fun x ↦ by
        change (toE Smat * toE Sinv) x = x; rw [← map_mul, Units.mul_inv, map_one]; rfl
      continuous_toFun := (toE _).continuous, continuous_invFun := (toE _).continuous }
  let SH : En ≃L[ℂ] H := Se.trans eH.toContinuousLinearEquiv
  have hnorm_conj : ∀ u : Fin n → ℂ,
      ‖SH.toContinuousLinearMap ∘L diagOp u ∘L SH.symm.toContinuousLinearMap‖ =
        ‖Smat * Matrix.diagonal u * Sinv‖ := fun u ↦ by
    have heq : SH.toContinuousLinearMap ∘L diagOp u ∘L SH.symm.toContinuousLinearMap =
        eH.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          toE (Smat * Matrix.diagonal u * Sinv) ∘L
          eH.toContinuousLinearEquiv.symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x ↦ by
        change eH (toE Smat (diagOp u (toE Sinv (eH.symm x)))) =
          eH (toE (Smat * Matrix.diagonal u * Sinv) (eH.symm x))
        rw [diagOp_def, map_mul, map_mul]; rfl
    rw [heq, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖eH (toE _ (eH.symm x))‖ ≤ _; rw [eH.norm_map]
      exact (le_opNorm _ _).trans_eq (by rw [eH.symm.norm_map]))
      (opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        have h1 := (eH.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          toE (Smat * Matrix.diagonal u * Sinv) ∘L
          eH.toContinuousLinearEquiv.symm.toContinuousLinearMap).le_opNorm (eH y)
        change ‖eH (toE _ (eH.symm (eH y)))‖ ≤ _ at h1
        rw [eH.symm_apply_apply, eH.norm_map, eH.norm_map] at h1; exact h1)
  let T : Fin d → (H →L[ℂ] H) :=
    fun j ↦ SH.toContinuousLinearMap ∘L diagOp (w j) ∘L SH.symm.toContinuousLinearMap
  have hT_comm : ∀ i j, T i ∘L T j = T j ∘L T i := fun i j ↦ ContinuousLinearMap.ext fun x ↦ by
    change SH (diagOp (w i) (SH.symm (SH (diagOp (w j) (SH.symm x))))) =
      SH (diagOp (w j) (SH.symm (SH (diagOp (w i) (SH.symm x)))))
    rw [SH.symm_apply_apply, SH.symm_apply_apply]; congr 1
    exact WithLp.ofLp_injective 2 <| funext fun a ↦ by simp [diagOp_apply, mul_left_comm]
  have hr_bd : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ‖Smat * Matrix.diagonal (fun a ↦ φ (fun j ↦ (r : ℂ) * z a j)) * Sinv‖ ≤ 1 := fun r hr ↦ by
    have hrT : (fun j ↦ (r : ℂ) • T j) = fun j ↦
        SH.toContinuousLinearMap ∘L diagOp (fun a ↦ (r : ℂ) * w j a) ∘L
          SH.symm.toContinuousLinearMap := funext fun j ↦ ContinuousLinearMap.ext fun x ↦ by
      change (r : ℂ) • SH (diagOp (w j) (SH.symm x)) =
        SH (diagOp (fun a ↦ (r : ℂ) * w j a) (SH.symm x))
      rw [← map_smul]; congr 1; refine WithLp.ofLp_injective 2 <| funext fun a ↦ ?_
      change (r : ℂ) * (diagOp (w j) (SH.symm x)).ofLp a = _
      rw [diagOp_apply, diagOp_apply, mul_assoc]
    have hrw : ∀ j a, ‖(r : ℂ) * w j a‖ < 1 := fun j a ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt (hw j a)
    have hle := hφ.2 H T (fun j ↦ (hnorm_conj (w j)).symm ▸ hS j) hT_comm r hr
    rw [hrT, polydiscCalc_conj_diagOp hφ.1 hrw SH, hnorm_conj] at hle; exact hle
  have htend : Tendsto (fun r : ℝ ↦ Smat *
      Matrix.diagonal (fun a ↦ φ (fun j ↦ (r : ℂ) * z a j)) * Sinv) (𝓝[<] 1)
      (𝓝 (Smat * Matrix.diagonal (fun a ↦ φ (z a)) * Sinv)) := by
    have hdiag : Tendsto (fun r : ℝ ↦ fun a : Fin n ↦ φ (fun j ↦ (r : ℂ) * z a j)) (𝓝[<] 1)
        (𝓝 (fun a : Fin n ↦ φ (z a))) := tendsto_pi_nhds.mpr fun a ↦ by
      have hc := hφ.1.continuousOn.continuousAt ((isOpen_polydisc d).mem_nhds (hz a))
      have hp : Continuous fun r : ℝ ↦ fun j : Fin d ↦ (r : ℂ) * z a j :=
        continuous_pi fun j ↦ Complex.continuous_ofReal.mul continuous_const
      have hp1 : Tendsto (fun r : ℝ ↦ fun j : Fin d ↦ (r : ℂ) * z a j) (𝓝 1) (𝓝 (z a)) := by
        simpa using hp.continuousAt (x := (1 : ℝ)) |>.tendsto
      exact (hc.tendsto.comp hp1).mono_left nhdsWithin_le_nhds
    have hmat : Continuous fun u : Fin n → ℂ ↦ Smat * Matrix.diagonal u * Sinv :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_iff_continuousAt.mpr fun u₀ ↦ by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
        refine tendsto_finset_sum' _ fun k _ ↦ Tendsto.mul ?_ tendsto_const_nhds
        refine tendsto_finset_sum' _ fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]
          exact tendsto_const_nhds.mul ((continuous_apply i).tendsto u₀)
        · simp [hik]
    exact (hmat.tendsto _).comp hdiag
  exact le_of_tendsto htend.norm (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) hr_bd)

private lemma exists_interp_polydiscAglerDecomp {d n : ℕ} (hd : 0 < d) {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsSchurAgler.{u} φ) {z : Fin n → Fin d → ℂ} (hz : ∀ a, z a ∈ polydisc d) :
    ∃ (f : (Fin d → ℂ) → ℂ)
      (_ : PolydiscAglerDecomp f (PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n))),
      ∀ a : Fin n, f (z a) = φ (z a) := by
  classical
  obtain ⟨Γ, hΓ_psd, hdecomp⟩ := exists_agler_matrix_of_isSchurAgler hd hφ hz
  let B : Fin d → Matrix (Fin n) (Fin n) ℂ := fun j ↦ CFC.sqrt (Γ j)
  have hB_prod : ∀ j a b, ∑ k : Fin n, star (B j k a) * B j k b = Γ j a b := fun j a b ↦ by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b)
      (CFC.sqrt_mul_sqrt_self (Γ j) (hΓ_psd j).nonneg)
    rw [Matrix.mul_apply] at h; refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    exact congrArg (· * B j k b)
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Γ j))).isHermitian.apply a k)
  let L := PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n)
  let decomp : OrthogonalDecomp d L := OrthogonalDecomp.piLp _; let K := WithLp 2 (ℂ × L)
  let u : Fin n → L := fun a ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ B j k a
  let ξ : Fin n → K := fun a ↦ WithLp.toLp 2 (1, aglerTupleOp decomp.P (z a) (u a))
  let η : Fin n → K := fun a ↦ WithLp.toLp 2 (φ (z a), u a)
  have hu_inner : ∀ j a b, ⟪decomp.P j (u a), decomp.P j (u b)⟫_ℂ = Γ j a b := fun j a b ↦ by
    have hP : ∀ w i, (decomp.P j (u w)).ofLp i =
        Pi.single (M := fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n)) j ((u w).ofLp j) i :=
      fun _ _ ↦ rfl
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · rw [hP, hP, Pi.single_eq_same, PiLp.inner_apply]
      simpa [u, RCLike.inner_apply', RCLike.star_def, mul_comm] using hB_prod j a b
    · intro i _ hij; rw [hP, Pi.single_eq_of_ne hij, inner_zero_left]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hinner : ∀ a b : Fin n, ⟪ξ a, ξ b⟫_ℂ = ⟪η a, η b⟫_ℂ := fun a b ↦ by
    have hid := decomp.inner_one_sub_aglerTupleOp (z a) (z b) (u a) (u b)
    simp only [hu_inner, ← hdecomp a b] at hid
    dsimp only [K, ξ, η]; rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change 1 * (starRingEnd ℂ) 1 +
        ⟪aglerTupleOp decomp.P (z a) (u a), aglerTupleOp decomp.P (z b) (u b)⟫_ℂ =
      φ (z b) * (starRingEnd ℂ) (φ (z a)) + ⟪u a, u b⟫_ℂ
    rw [map_one, mul_one]
    change ⟪u a, u b - ((aglerTupleOp decomp.P (z a))†) (aglerTupleOp decomp.P (z b) (u b))⟫_ℂ =
      1 - (starRingEnd ℂ) (φ (z a)) * φ (z b) at hid
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right] at hid; linear_combination -hid
  let mkF : (Fin n → K) → (Fin n → ℂ) →ₗ[ℂ] K := fun w ↦
    { toFun := fun c ↦ ∑ a, c a • w a
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  let F₁ := mkF ξ; let F₂ := mkF η
  have hnorm_F : ∀ c : Fin n → ℂ, ‖F₁ c‖ = ‖F₂ c‖ := fun c ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
      simp only [F₁, F₂, mkF, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner]
  have hF₂_eq : ∀ {c₁ c₂}, F₁ c₁ = F₁ c₂ → F₂ c₁ = F₂ c₂ := fun {c₁ c₂} h ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp <| by rw [← map_sub, ← hnorm_F, map_sub, h, sub_self, norm_zero]
  let S₁ := LinearMap.range F₁; let S₂ := LinearMap.range F₂
  let pick : S₁ → (Fin n → ℂ) := fun y ↦ (LinearMap.mem_range.mp y.property).choose
  have hpick : ∀ y : S₁, F₁ (pick y) = y.val :=
    fun y ↦ (LinearMap.mem_range.mp y.property).choose_spec
  let U₀_isom : S₁ →ₗᵢ[ℂ] S₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), ⟨pick y, rfl⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂); rw [← map_add]
        exact hF₂_eq (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y); rw [← map_smul]
        exact hF₂_eq (by rw [map_smul, hpick, hpick, Submodule.coe_smul])
      norm_map' := fun y ↦ by change ‖F₂ (pick y)‖ = ‖y.val‖; rw [← hnorm_F, hpick] }
  let U₀ : S₁ ≃ₗᵢ[ℂ] S₂ := LinearIsometryEquiv.ofSurjective U₀_isom fun ⟨w, c, hc⟩ ↦
    ⟨⟨F₁ c, ⟨c, rfl⟩⟩, Subtype.ext (hc ▸ hF₂_eq (hpick ⟨F₁ c, ⟨c, rfl⟩⟩))⟩
  have hdim : Module.finrank ℂ S₁ᗮ = Module.finrank ℂ S₂ᗮ := by
    have := S₁.finrank_add_finrank_orthogonal; have := S₂.finrank_add_finrank_orthogonal
    have := U₀.toLinearEquiv.finrank_eq; omega
  let U₁ : S₁ᗮ ≃ₗᵢ[ℂ] S₂ᗮ :=
    (stdOrthonormalBasis ℂ S₁ᗮ).equiv (stdOrthonormalBasis ℂ S₂ᗮ) (finCongr hdim)
  let U : K ≃ₗᵢ[ℂ] K := S₁.orthogonalDecomposition.trans
    ((U₀.withLpProdCongr 2 U₁).trans S₂.orthogonalDecomposition.symm)
  let inl₂ : L →L[ℂ] K := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ L).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ ℂ L
  let V : K →L[ℂ] K := U.toContinuousLinearEquiv.toContinuousLinearMap
  let e₀ : K := WithLp.toLp 2 (1, 0); let a0 : ℂ := (V e₀).fst
  let β : L := (InnerProductSpace.toDual ℂ L).symm ((WithLp.fstL 2 ℂ ℂ L).comp (V.comp inl₂))
  let γ : L := (V e₀).snd; let D : L →L[ℂ] L := (WithLp.sndL 2 ℂ ℂ L).comp (V.comp inl₂)
  have hcoll : colligationCLM a0 β γ D = V := ContinuousLinearMap.ext fun p ↦ by
    have hp : p = p.fst • e₀ + inl₂ p.snd := WithLp.ofLp_injective 2 <|
      Prod.ext (by change p.fst = p.fst * 1 + 0; ring)
        (by change p.snd = p.fst • (0 : L) + p.snd; simp)
    have hβ : ∀ x : L, ⟪β, x⟫_ℂ = (V (inl₂ x)).fst := fun x ↦ by
      change InnerProductSpace.toDual ℂ L β x = _; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    conv_rhs => rw [hp, map_add, map_smul]
    exact WithLp.ofLp_injective 2 <| Prod.ext (by
      change a0 * p.fst + ⟪β, p.snd⟫_ℂ = p.fst * a0 + (V (inl₂ p.snd)).fst; rw [hβ, mul_comm]) rfl
  let m := PolydiscAglerDecomp.ofIsometryColligation decomp a0 β γ D (hcoll ▸ U.isometry)
  refine ⟨_, m, fun a ↦ ?_⟩
  have hξa : ξ a ∈ S₁ := ⟨Pi.single a 1, by simp [F₁, mkF, Pi.single_apply]⟩
  have hVξ : colligationCLM a0 β γ D (ξ a) = η a := by
    rw [hcoll]
    have hdec : S₁.orthogonalDecomposition (ξ a) = WithLp.toLp 2 (⟨ξ a, hξa⟩, (0 : S₁ᗮ)) :=
      S₁.orthogonalDecomposition.symm.injective <|
        (LinearIsometryEquiv.symm_apply_apply _ _).trans (add_zero (ξ a)).symm
    change S₂.orthogonalDecomposition.symm
      ((U₀.withLpProdCongr 2 U₁) (S₁.orthogonalDecomposition (ξ a))) = η a
    rw [hdec]; change (U₀ ⟨ξ a, hξa⟩ : K) + (U₁ 0 : K) = η a
    rw [map_zero, Submodule.coe_zero, add_zero]
    exact (hF₂_eq (c₁ := pick ⟨ξ a, hξa⟩) (c₂ := Pi.single a 1)
      (by rw [hpick]; simp [F₁, mkF, Pi.single_apply])).trans (by simp [F₂, mkF, Pi.single_apply])
  have hfst := congrArg Prod.fst (congrArg WithLp.ofLp hVξ)
  have hsnd := congrArg Prod.snd (congrArg WithLp.ofLp hVξ)
  change a0 * 1 + ⟪β, aglerTupleOp decomp.P (z a) (u a)⟫_ℂ = φ (z a) at hfst
  change (1 : ℂ) • γ + D (aglerTupleOp decomp.P (z a) (u a)) = u a at hsnd
  have hD_le : ‖D‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    have h1 : ‖D x‖ ≤ ‖V (inl₂ x)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (V (inl₂ x))
      change ‖V (inl₂ x)‖ ^ 2 = ‖(V (inl₂ x)).fst‖ ^ 2 + ‖D x‖ ^ 2 at hsq
      linarith [sq_nonneg ‖(V (inl₂ x)).fst‖]
    have h2 : ‖V (inl₂ x)‖ = ‖x‖ := (U.norm_map (inl₂ x)).trans <|
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 (inl₂ x)
        change ‖inl₂ x‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖x‖ ^ 2 at hsq; simpa using hsq
    exact h1.trans_eq h2
  have hunit : IsUnit ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P (z a)) :=
    (Units.oneSub _ <| (opNorm_comp_le _ _).trans_lt <| (mul_le_of_le_one_left (norm_nonneg _)
      hD_le).trans_lt (decomp.norm_aglerTupleOp_lt_one (hz a))).isUnit
  have hu_eq : u a = Ring.inverse ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P (z a)) γ := by
    have hsub : ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P (z a)) (u a) = γ := by
      rw [one_smul] at hsnd; exact sub_eq_of_eq_add hsnd.symm
    have hinv := congrArg (· (u a)) (Ring.inverse_mul_cancel _ hunit)
    change Ring.inverse ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P (z a))
      (((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P (z a)) (u a)) = u a at hinv
    rw [hsub] at hinv; exact hinv.symm
  rw [← hu_eq, ← mul_one a0]; exact hfst

private lemma separableSpace_of_dense_span_countable {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Countable ι] (f : ι → E)
    (hd : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) : SeparableSpace E := by
  classical
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℂ
  let q0 : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => q k
  let S : Set E := Set.range fun l : List (ι × ℕ) ↦ (l.map fun p ↦ q0 p.2 • f p.1).sum
  refine ⟨⟨S, Set.countable_range _, fun x ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  have hxs : x ∈ closure (Submodule.span ℂ (Set.range f) : Set E) := by
    change x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure; rw [hd]; trivial
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxs (ε / 2) (half_pos hε)
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have happrox : ∀ i : w.support, ∃ k : ℕ,
      ‖q k - w i‖ * ‖f i‖ < ε / (2 * (w.support.card + 1 : ℝ)) := fun i ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hq.closure_eq ▸ mem_univ (w i))
      (ε / (2 * (w.support.card + 1 : ℝ) * (‖f i‖ + 1))) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hk; refine ⟨k, ?_⟩
    have hmul : ‖q k - w i‖ * ‖f i‖ <
        ε / (2 * (w.support.card + 1 : ℝ) * (‖f i‖ + 1)) * (‖f i‖ + 1) :=
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (‖f i‖ + 1) ≠ 0)] at hmul
  choose k hk using happrox
  let l : List (ι × ℕ) := w.support.attach.toList.map fun i ↦ (i.val, k i + 1)
  refine ⟨(l.map fun p ↦ q0 p.2 • f p.1).sum, ⟨l, rfl⟩,
    (dist_triangle x (w.sum fun i a ↦ a • f i) _).trans_lt ?_⟩
  have hl_sum : (l.map fun p ↦ q0 p.2 • f p.1).sum =
      ∑ i ∈ w.support.attach, q (k i) • f i.val := by
    simp only [l, List.map_map, Function.comp_def, q0]
    exact Finset.sum_map_toList w.support.attach fun i ↦ q (k i) • f i.val
  have hws : (w.sum fun i a ↦ a • f i) = ∑ i ∈ w.support.attach, w i.val • f i.val :=
    (Finset.sum_attach w.support fun i ↦ w i • f i).symm
  have hdist : dist (w.sum fun i a ↦ a • f i) (l.map fun p ↦ q0 p.2 • f p.1).sum < ε / 2 := by
    rw [dist_eq_norm, norm_sub_rev, hl_sum, hws, ← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ w.support.attach, (q (k i) • f i.val - w i.val • f i.val)‖
        ≤ ∑ i ∈ w.support.attach, ‖q (k i) - w i.val‖ * ‖f i.val‖ :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by rw [← sub_smul, norm_smul]
      _ ≤ ∑ _ ∈ w.support.attach, (ε / (2 * (w.support.card + 1 : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ (hk i).le
      _ < ε / 2 := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          have hlt : (w.support.card : ℝ) < (w.support.card : ℝ) + 1 := lt_add_one _
          exact (mul_lt_mul_of_pos_right hlt (by positivity)).trans_eq (by field_simp)
  linarith

private lemma norm_taylorCoeff_le_of_schur {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ (polydisc d)) {M : ℝ} (hbd : ∀ z ∈ polydisc d, ‖φ z‖ ≤ M)
    (α : Fin d → ℕ) : ‖Complex.holomorphicTaylorCoeff φ 0 α‖ ≤ M := by
  have hr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖Complex.holomorphicTaylorCoeff φ 0 α‖ ≤ M * (r ^ (∑ j, α j))⁻¹ := fun r ⟨hr0, hr1⟩ ↦ by
    have hsub := closedBall_pi_subset_polydisc (d := d) hr1
    simpa [inv_pow, Finset.prod_pow_eq_pow_sum] using Complex.norm_holomorphicTaylorCoeff_le
      (c := 0) (R := fun _ ↦ r) (isOpen_polydisc d) hφ (fun _ ↦ hr0) hsub
      (fun ζ hζ ↦ hbd ζ (hsub fun j _ ↦ sphere_subset_closedBall (hζ j trivial))) α
  have ht : Tendsto (fun r : ℝ ↦ M * (r ^ (∑ j, α j))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 M) := by
    have h1 : ContinuousAt (fun r : ℝ ↦ (r ^ (∑ j, α j))⁻¹) 1 :=
      ((continuous_pow (∑ j, α j)).continuousAt (x := (1 : ℝ))).inv₀ (by simp)
    simpa using ((by simpa using h1.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ ↦ (r ^ (∑ j, α j))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 1)).const_mul M)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hr)

private lemma summable_polydisc_majorant {d : ℕ} {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) :
    Summable (fun α : Fin d → ℕ ↦ ∏ j : Fin d, r j ^ α j) :=
  (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr0 j)] using hr1 j).summable

private lemma prod_pow_mul_inv_eq {d : ℕ} (a b : ℝ) (α : Fin d → ℕ) :
    (∏ i : Fin d, a ^ α i) * (∏ i : Fin d, b⁻¹ ^ α i) = ∏ i : Fin d, (a / b) ^ α i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [← mul_pow, div_eq_mul_inv]

private lemma norm_prod_pow_le {d : ℕ} {w : Fin d → ℂ} {s : Fin d → ℝ} (hw : ∀ i, ‖w i‖ ≤ s i)
    (α : Fin d → ℕ) : ‖∏ i : Fin d, w i ^ α i‖ ≤ ∏ i : Fin d, s i ^ α i := by
  rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) _

private lemma inner_tsum_prod_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {c : (Fin d → ℕ) → E} {μ z : Fin d → ℂ}
    (hμ : Summable fun α : Fin d → ℕ ↦ ‖(∏ i, μ i ^ α i) • c α‖)
    (hz : Summable fun α : Fin d → ℕ ↦ ‖(∏ i, z i ^ α i) • c α‖) :
    ⟪∑' α : Fin d → ℕ, (∏ i, μ i ^ α i) • c α, ∑' β : Fin d → ℕ, (∏ i, z i ^ β i) • c β⟫_ℂ =
      ∑' p : (Fin d → ℕ) × (Fin d → ℕ),
        star (∏ i, μ i ^ p.1 i) * (∏ i, z i ^ p.2 i) * ⟪c p.1, c p.2⟫_ℂ := by
  have hprod : Summable fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      star (∏ i, μ i ^ p.1 i) * (∏ i, z i ^ p.2 i) * ⟪c p.1, c p.2⟫_ℂ :=
    Summable.of_norm_bounded (hμ.mul_of_nonneg hz (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)
      fun p ↦ by
        simp only [norm_mul, norm_star, norm_smul]
        calc ‖∏ i, μ i ^ p.1 i‖ * ‖∏ i, z i ^ p.2 i‖ * ‖⟪c p.1, c p.2⟫_ℂ‖
            ≤ ‖∏ i, μ i ^ p.1 i‖ * ‖∏ i, z i ^ p.2 i‖ * (‖c p.1‖ * ‖c p.2‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
          _ = (‖∏ i, μ i ^ p.1 i‖ * ‖c p.1‖) * (‖∏ i, z i ^ p.2 i‖ * ‖c p.2‖) := by ring
  rw [hprod.tsum_prod]; let w := ∑' β : Fin d → ℕ, (∏ i, z i ^ β i) • c β
  have hrow : ∀ α : Fin d → ℕ,
      (∑' β : Fin d → ℕ, star (∏ i, μ i ^ α i) * (∏ i, z i ^ β i) * ⟪c α, c β⟫_ℂ) =
        ⟪(∏ i, μ i ^ α i) • c α, w⟫_ℂ := fun α ↦ by
    have hs := ((innerSL ℂ ((∏ i, μ i ^ α i) • c α)).hasSum hz.of_norm.hasSum).tsum_eq
    refine (tsum_congr fun β ↦ ?_).trans hs
    simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right, RCLike.star_def]; ring
  simp_rw [hrow]
  have hw : HasSum (fun α ↦ ⟪(∏ i, μ i ^ α i) • c α, w⟫_ℂ) ⟪∑' α, (∏ i, μ i ^ α i) • c α, w⟫_ℂ := by
    have h1 := (continuous_star.tendsto _).comp ((innerSL ℂ w).hasSum hμ.of_norm.hasSum)
    rw [HasSum, ← inner_conj_symm (∑' α, (∏ i, μ i ^ α i) • c α) w]
    exact h1.congr fun s ↦ by
      simp only [Function.comp_def, RCLike.star_def, map_sum, innerSL_apply_apply, inner_conj_symm]
  exact hw.tsum_eq.symm

/-- **Schur--Agler implies existence of a separable Agler decomposition (`0 < d`).** Every
`φ ∈ IsSchurAgler.{u}` on `polydisc d` (`0 < d`) admits a `PolydiscAglerDecomp φ L` on a
separable complex Hilbert space `L : Type`. -/
theorem IsSchurAgler.exists_separable_polydiscAglerDecomp {d : ℕ} (hd : 0 < d)
    {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurAgler.{u} φ) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L), SeparableSpace L ∧ Nonempty (PolydiscAglerDecomp φ L) := by
  have : Nonempty (polydisc d) := ⟨⟨0, zero_mem_polydisc d⟩⟩
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq (polydisc d)
  have happrox : ∀ k : ℕ, ∃ (f : (Fin d → ℂ) → ℂ)
      (_ : PolydiscAglerDecomp f (PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℂ (Fin (k + 1)))),
      ∀ i : Fin (k + 1), f (seq i : Fin d → ℂ) = φ (seq i : Fin d → ℂ) := fun k ↦
    exists_interp_polydiscAglerDecomp hd hφ (z := fun i : Fin (k + 1) ↦ (seq i : Fin d → ℂ))
      fun i ↦ (seq i).property
  choose fk mk hinterp using happrox
  let ak : ℕ → (Fin d → ℕ) → ℂ := fun k α ↦ Complex.holomorphicTaylorCoeff (fk k) 0 α
  let ck : ∀ k, Fin d → (Fin d → ℕ) → PiLp 2 fun _ : Fin d ↦ EuclideanSpace ℂ (Fin (k + 1)) :=
    fun k j α ↦ Complex.holomorphicTaylorCoeff (fun z ↦ (mk k).decomp.P j ((mk k).v z)) 0 α
  let Gk : ℕ → Fin d → (Fin d → ℕ) → (Fin d → ℕ) → ℂ := fun k j α β ↦ ⟪ck k j α, ck k j β⟫_ℂ
  have hak_bd : ∀ k α, ‖ak k α‖ ≤ 1 := fun k α ↦ norm_taylorCoeff_le_of_schur
    (mk k).isSchurOn.differentiableOn (fun _ hz ↦ (mk k).isSchurOn.norm_le_one hz) α
  have hck_bd : ∀ (k : ℕ) (j : Fin d) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → ∀ α : Fin d → ℕ,
      ‖ck k j α‖ ≤ (Real.sqrt (1 - r ^ 2))⁻¹ * ∏ i : Fin d, r⁻¹ ^ α i := fun k j r ⟨hr0, hr1⟩ α ↦ by
    have hsub := closedBall_pi_subset_polydisc (d := d) hr1
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    refine Complex.norm_holomorphicTaylorCoeff_le (isOpen_polydisc d)
      (((mk k).decomp.P j).differentiable.comp_differentiableOn (mk k).differentiableOn_v)
      (fun _ ↦ hr0) hsub (fun ζ hζ ↦ ?_) α
    have hproj := (mk k).norm_proj_sq_le (hsub fun i _ ↦ sphere_subset_closedBall (hζ i trivial)) j
    rw [show ‖ζ j‖ = r by simpa [mem_sphere_zero_iff_norm] using hζ j trivial] at hproj
    have hsq : ‖(mk k).decomp.P j ((mk k).v ζ)‖ ^ 2 ≤ (1 - r ^ 2)⁻¹ := by
      simpa [one_div] using (le_div_iff₀ h1r).mpr (by linarith [sq_nonneg ‖fk k ζ‖] :
        ‖(mk k).decomp.P j ((mk k).v ζ)‖ ^ 2 * (1 - r ^ 2) ≤ 1)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), inv_pow, Real.sq_sqrt h1r.le]; exact hsq
  have hGk_bd : ∀ (k : ℕ) (j : Fin d) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → ∀ α β : Fin d → ℕ,
      ‖Gk k j α β‖ ≤ (1 - r ^ 2)⁻¹ * (∏ i, r⁻¹ ^ α i) * (∏ i, r⁻¹ ^ β i) := fun k j r hr α β ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsr : 0 ≤ (Real.sqrt (1 - r ^ 2))⁻¹ * ∏ i : Fin d, r⁻¹ ^ α i :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hr.1.le) _)
    refine (norm_inner_le_norm _ _).trans <| (mul_le_mul (hck_bd k j r hr α) (hck_bd k j r hr β)
      (norm_nonneg _) hsr).trans_eq ?_
    have hs : (Real.sqrt (1 - r ^ 2))⁻¹ * (Real.sqrt (1 - r ^ 2))⁻¹ = (1 - r ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h1r.le]
    linear_combination ((∏ i, r⁻¹ ^ α i) * (∏ i, r⁻¹ ^ β i)) * hs
  let Idx := (Fin d → ℕ) ⊕ (Fin d × (Fin d → ℕ) × (Fin d → ℕ))
  let rad : Idx → ℝ := Sum.elim (fun _ ↦ 1) fun p ↦
    (1 - (1 / 2 : ℝ) ^ 2)⁻¹ * (∏ i, (1 / 2 : ℝ)⁻¹ ^ p.2.1 i) * (∏ i, (1 / 2 : ℝ)⁻¹ ^ p.2.2 i)
  let seqP : ℕ → Idx → ℂ := fun k ↦ Sum.elim (ak k) fun p ↦ Gk k p.1 p.2.1 p.2.2
  obtain ⟨limP, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_univ_pi fun idx : Idx ↦ isCompact_closedBall (0 : ℂ) (rad idx)).tendsto_subseq
      (x := seqP) fun k idx _ ↦ by
        rw [mem_closedBall_zero_iff]
        cases idx with
        | inl α => exact hak_bd k α
        | inr p => exact hGk_bd k p.1 (1 / 2) ⟨by norm_num, by norm_num⟩ p.2.1 p.2.2
  let a : (Fin d → ℕ) → ℂ := fun α ↦ limP (Sum.inl α)
  let G : Fin d → (Fin d → ℕ) → (Fin d → ℕ) → ℂ := fun j α β ↦ limP (Sum.inr (j, α, β))
  have ha_lim : ∀ α, Tendsto (fun n ↦ ak (σ n) α) atTop (𝓝 (a α)) := fun α ↦
    (continuous_apply (Sum.inl α)).continuousAt.tendsto.comp hσ_lim
  have hG_lim : ∀ j α β, Tendsto (fun n ↦ Gk (σ n) j α β) atTop (𝓝 (G j α β)) := fun j α β ↦
    (continuous_apply (Sum.inr (j, α, β))).continuousAt.tendsto.comp hσ_lim
  have ha_bd : ∀ α, ‖a α‖ ≤ 1 := fun α ↦
    le_of_tendsto (ha_lim α).norm (Filter.Eventually.of_forall fun n ↦ hak_bd (σ n) α)
  have hfk_lim : ∀ z ∈ polydisc d, Tendsto (fun n ↦ fk (σ n) z) atTop (𝓝 (polydiscSeries a z)) :=
    fun z hz ↦ (tendsto_tsum_of_dominated_convergence
      (summable_polydisc_majorant (fun _ ↦ norm_nonneg _) hz)
      (fun α ↦ (ha_lim α).mul tendsto_const_nhds) (Filter.Eventually.of_forall fun n α ↦ by
        rw [norm_mul]; exact (mul_le_mul (hak_bd (σ n) α)
          (norm_prod_pow_le (s := fun i ↦ ‖z i‖) (fun _ ↦ le_rfl) α)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).congr fun n ↦
      ((Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_polydisc d)
        (isCompleteReinhardt_polydisc' d) (mk (σ n)).isSchurOn.differentiableOn hz).congr_fun
        fun α ↦ mul_comm _ _).tsum_eq
  have hfk_φ : ∀ z ∈ polydisc d, Tendsto (fun n ↦ fk (σ n) z) atTop (𝓝 (φ z)) := fun z hz ↦ by
    have ha_eq : polydiscSeries a z = φ z := congrFun (hseq.equalizer
      (differentiableOn_polydiscSeries ha_bd).continuousOn.domRestrict
      hφ.1.continuousOn.domRestrict (funext fun i ↦
        tendsto_nhds_unique (hfk_lim (seq i).val (seq i).property)
          (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun n hn ↦
            (hinterp (σ n) ⟨i, Nat.lt_succ_of_le (hn.trans (hσ_mono.id_le n))⟩).symm⟩)))) ⟨z, hz⟩
    exact ha_eq ▸ hfk_lim z hz
  have hG_psd : ∀ j : Fin d, Matrix.PosSemidef (G j) := fun j ↦
    TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr
      ⟨fun α β ↦ tendsto_nhds_unique ((continuous_star.tendsto _).comp (hG_lim j α β))
          ((hG_lim j β α).congr fun n ↦ by
            change ⟪ck (σ n) j β, ck (σ n) j α⟫_ℂ = star ⟪ck (σ n) j α, ck (σ n) j β⟫_ℂ
            rw [RCLike.star_def]; exact (inner_conj_symm _ _).symm),
        fun {ι} _ v x ↦ by
          have hsum_lim : Tendsto (fun n ↦ ∑ p : ι, ∑ q : ι,
              star (x p) * Gk (σ n) j (v p) (v q) * x q) atTop
              (𝓝 (∑ p : ι, ∑ q : ι, star (x p) * G j (v p) (v q) * x q)) :=
            tendsto_finset_sum' _ fun p _ ↦ tendsto_finset_sum' _ fun q _ ↦
              ((hG_lim j (v p) (v q)).const_mul _).mul_const _
          have heq : ∀ n, (∑ p : ι, ∑ q : ι, star (x p) * Gk (σ n) j (v p) (v q) * x q) =
              ⟪∑ p : ι, x p • ck (σ n) j (v p), ∑ q : ι, x q • ck (σ n) j (v q)⟫_ℂ := fun n ↦ by
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Gk,
              RCLike.star_def, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          have hre_nn : 0 ≤ (∑ p : ι, ∑ q : ι, star (x p) * G j (v p) (v q) * x q).re :=
            le_of_tendsto_of_tendsto tendsto_const_nhds
              ((Complex.continuous_re.tendsto _).comp hsum_lim)
              (Filter.Eventually.of_forall fun n ↦ by
                change 0 ≤ (∑ p : ι, ∑ q : ι, star (x p) * Gk (σ n) j (v p) (v q) * x q).re
                rw [heq n]; exact inner_self_nonneg (𝕜 := ℂ))
          have him_eq : (∑ p : ι, ∑ q : ι, star (x p) * G j (v p) (v q) * x q).im = 0 :=
            tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hsum_lim)
              (tendsto_const_nhds.congr fun n ↦ by
                change (0 : ℝ) = (∑ p : ι, ∑ q : ι, star (x p) * Gk (σ n) j (v p) (v q) * x q).im
                rw [heq n]; exact (inner_self_im (𝕜 := ℂ) _).symm)
          exact RCLike.le_iff_re_im.mpr ⟨hre_nn, him_eq.symm⟩⟩
  obtain ⟨Lj, instN, instI, instC, c, hc_inner, hc_dense⟩ :
      ∃ (Lj : Fin d → Type) (_ : ∀ j, NormedAddCommGroup (Lj j))
        (_ : ∀ j, InnerProductSpace ℂ (Lj j)) (_ : ∀ j, CompleteSpace (Lj j))
        (c : ∀ j, (Fin d → ℕ) → Lj j), (∀ j α β, ⟪c j α, c j β⟫_ℂ = G j α β) ∧
        (∀ j, (Submodule.span ℂ (Set.range (c j))).topologicalClosure = ⊤) :=
    ⟨fun j ↦ Matrix.PosSemidef.KolmogorovSpace (hG_psd j), fun _ ↦ inferInstance,
     fun _ ↦ inferInstance, fun _ ↦ inferInstance,
     fun j ↦ Matrix.PosSemidef.kolmogorovFeature (hG_psd j),
     fun j α β ↦ Matrix.PosSemidef.inner_kolmogorovFeature (hG_psd j) α β,
     fun j ↦ Matrix.PosSemidef.kolmogorovFeature_dense (hG_psd j)⟩
  have hc_bd : ∀ (j : Fin d) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → ∀ α : Fin d → ℕ,
      ‖c j α‖ ≤ (Real.sqrt (1 - r ^ 2))⁻¹ * ∏ i, r⁻¹ ^ α i := fun j r hr α ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hGs : ‖G j α α‖ ≤ (1 - r ^ 2)⁻¹ * (∏ i, r⁻¹ ^ α i) ^ 2 := by
      simpa [sq, mul_assoc] using le_of_tendsto (hG_lim j α α).norm
        (Filter.Eventually.of_forall fun n ↦ hGk_bd (σ n) j r hr α α)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hr.1.le) _)),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      RCLike.re_to_complex, hc_inner, mul_pow, inv_pow, Real.sq_sqrt h1r.le]
    exact (Complex.re_le_norm (G j α α)).trans hGs
  let vj : ∀ j : Fin d, (Fin d → ℂ) → Lj j := fun j z ↦ ∑' α, (∏ i, z i ^ α i) • c j α
  have hvj_diff : ∀ j : Fin d, DifferentiableOn ℂ (vj j) (polydisc d) := fun j z₀ hz₀ ↦ by
    let s : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ ‖z₀ i‖
    have hs0 : 0 ≤ s := (norm_nonneg (z₀ ⟨0, hd⟩)).trans
      (Finset.le_sup' (fun i ↦ ‖z₀ i‖) (Finset.mem_univ _))
    have hs1 : s < 1 := (Finset.sup'_lt_iff _).mpr fun i _ ↦ mem_polydisc.mp hz₀ i
    let ρ : ℝ := (s + 1) / 2; let r : ℝ := (ρ + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
    have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r, ρ]; linarith, by dsimp [r, ρ]; linarith⟩
    let Uρ : Set (Fin d → ℂ) := Set.univ.pi fun _ ↦ ball (0 : ℂ) ρ
    have hUρ : IsOpen Uρ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball
    have hz₀U : z₀ ∈ Uρ := fun i _ ↦ by
      simpa [mem_ball, dist_zero_right, ρ] using
        (Finset.le_sup' (fun i ↦ ‖z₀ i‖) (Finset.mem_univ i)).trans_lt (by linarith)
    have hmaj := (summable_polydisc_majorant (d := d) (r := fun _ ↦ ρ / r)
      (fun _ ↦ div_nonneg hρ0.le hr_Ioo.1.le)
      fun _ ↦ by rw [div_lt_one hr_Ioo.1]; dsimp [r, ρ]; linarith).mul_left
      (Real.sqrt (1 - r ^ 2))⁻¹
    have hunif := tendstoUniformlyOn_tsum hmaj
      (f := fun (α : Fin d → ℕ) (z : Fin d → ℂ) ↦ (∏ i, z i ^ α i) • c j α) (s := Uρ)
      fun α z hz ↦ by
        rw [norm_smul, ← prod_pow_mul_inv_eq ρ r α, mul_left_comm]
        exact mul_le_mul (norm_prod_pow_le (s := fun _ ↦ ρ)
          (fun i ↦ (mem_ball_zero_iff.mp (hz i trivial)).le) α) (hc_bd j r hr_Ioo α)
          (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _)
    have hdiff_U : DifferentiableOn ℂ (vj j) Uρ := hunif.differentiableOn
      (Filter.Eventually.of_forall fun A ↦ DifferentiableOn.fun_sum fun α _ ↦ by
        have hp : DifferentiableOn ℂ (fun z : Fin d → ℂ ↦ ∏ i, z i ^ α i) Uρ := by
          classical
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp [differentiableOn_const]
          | @insert i F hi ih =>
            simp_rw [Finset.prod_insert hi]
            exact ((differentiable_apply i).differentiableOn.pow _).mul ih
        exact hp.smul_const (c j α)) hUρ
    exact ((hdiff_U z₀ hz₀U).differentiableAt (hUρ.mem_nhds hz₀U)).differentiableWithinAt
  have hinner_lim : ∀ (j : Fin d) {μ z : Fin d → ℂ}, μ ∈ polydisc d → z ∈ polydisc d →
      Tendsto (fun n ↦ ⟪(mk (σ n)).decomp.P j ((mk (σ n)).v μ),
        (mk (σ n)).decomp.P j ((mk (σ n)).v z)⟫_ℂ) atTop (𝓝 ⟪vj j μ, vj j z⟫_ℂ) :=
    fun j μ z hμ hz ↦ by
    let s : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ ‖μ i‖)
      (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ ‖z i‖)
    have hs1 : s < 1 := max_lt ((Finset.sup'_lt_iff _).mpr fun i _ ↦ mem_polydisc.mp hμ i)
      ((Finset.sup'_lt_iff _).mpr fun i _ ↦ mem_polydisc.mp hz i)
    have hμs : ∀ i, ‖μ i‖ ≤ s := fun i ↦
      (Finset.le_sup' (fun i ↦ ‖μ i‖) (Finset.mem_univ i)).trans (le_max_left _ _)
    have hzs : ∀ i, ‖z i‖ ≤ s := fun i ↦
      (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hs0 : 0 ≤ s := (norm_nonneg (μ ⟨0, hd⟩)).trans (hμs _)
    let r : ℝ := (s + 1) / 2
    have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hs_pow : ∀ (α : Fin d → ℕ), 0 ≤ ∏ i : Fin d, s ^ α i :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hs0 _
    have hsr_pow : ∀ (α : Fin d → ℕ), 0 ≤ ∏ i : Fin d, (s / r) ^ α i :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg hs0 hr_Ioo.1.le) _
    have hsr := summable_polydisc_majorant (d := d) (r := fun _ ↦ s / r)
      (fun _ ↦ div_nonneg hs0 hr_Ioo.1.le)
      fun _ ↦ by rw [div_lt_one hr_Ioo.1]; dsimp [r]; linarith
    have hsum_bd : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g : (Fin d → ℕ) → E),
        (∀ α, ‖g α‖ ≤ (Real.sqrt (1 - r ^ 2))⁻¹ * ∏ i, r⁻¹ ^ α i) →
        ∀ (w : Fin d → ℂ), (∀ i, ‖w i‖ ≤ s) →
        Summable fun α : Fin d → ℕ ↦ ‖(∏ i, w i ^ α i) • g α‖ := fun E _ _ g hg w hw ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ by
        rw [norm_smul, ← prod_pow_mul_inv_eq s r α, mul_left_comm]
        exact mul_le_mul (norm_prod_pow_le (s := fun _ ↦ s) hw α) (hg α)
          (norm_nonneg _) (hs_pow α)) (hsr.mul_left _)
    have hdom := tendsto_tsum_of_dominated_convergence
      ((hsr.mul_of_nonneg hsr hsr_pow hsr_pow).mul_left (1 - r ^ 2)⁻¹)
      (f := fun n (p : (Fin d → ℕ) × (Fin d → ℕ)) ↦
        star (∏ i, μ i ^ p.1 i) * (∏ i, z i ^ p.2 i) * Gk (σ n) j p.1 p.2)
      (g := fun p ↦ star (∏ i, μ i ^ p.1 i) * (∏ i, z i ^ p.2 i) * G j p.1 p.2)
      (fun p ↦ (hG_lim j p.1 p.2).const_mul _) (Filter.Eventually.of_forall fun n p ↦ by
        rw [norm_mul, norm_mul, norm_star]
        calc ‖∏ i, μ i ^ p.1 i‖ * ‖∏ i, z i ^ p.2 i‖ * ‖Gk (σ n) j p.1 p.2‖
            ≤ (∏ i, s ^ p.1 i) * (∏ i, s ^ p.2 i) *
                ((1 - r ^ 2)⁻¹ * (∏ i, r⁻¹ ^ p.1 i) * (∏ i, r⁻¹ ^ p.2 i)) :=
              mul_le_mul (mul_le_mul (norm_prod_pow_le (s := fun _ ↦ s) hμs _)
                (norm_prod_pow_le (s := fun _ ↦ s) hzs _) (norm_nonneg _) (hs_pow p.1))
                (hGk_bd (σ n) j r hr_Ioo p.1 p.2) (norm_nonneg _)
                (mul_nonneg (hs_pow p.1) (hs_pow p.2))
          _ = (1 - r ^ 2)⁻¹ * ((∏ i, (s / r) ^ p.1 i) * (∏ i, (s / r) ^ p.2 i)) := by
              rw [← prod_pow_mul_inv_eq s r p.1, ← prod_pow_mul_inv_eq s r p.2]; ring)
    rw [show ⟪vj j μ, vj j z⟫_ℂ = ∑' p : (Fin d → ℕ) × (Fin d → ℕ),
        star (∏ i, μ i ^ p.1 i) * (∏ i, z i ^ p.2 i) * G j p.1 p.2 from
      (inner_tsum_prod_eq (hsum_bd (Lj j) (c j) (hc_bd j r hr_Ioo) μ hμs)
        (hsum_bd (Lj j) (c j) (hc_bd j r hr_Ioo) z hzs)).trans
        (tsum_congr fun p ↦ congrArg _ (hc_inner j p.1 p.2))]
    refine hdom.congr fun n ↦ ?_
    have hdn : DifferentiableOn ℂ (fun w ↦ (mk (σ n)).decomp.P j ((mk (σ n)).v w)) (polydisc d) :=
      ((mk (σ n)).decomp.P j).differentiable.comp_differentiableOn (mk (σ n)).differentiableOn_v
    rw [← (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_polydisc d)
        (isCompleteReinhardt_polydisc' d) hdn hμ).tsum_eq,
      ← (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_polydisc d)
        (isCompleteReinhardt_polydisc' d) hdn hz).tsum_eq]
    exact (inner_tsum_prod_eq (hsum_bd _ (ck (σ n) j) (hck_bd (σ n) j r hr_Ioo) μ hμs)
      (hsum_bd _ (ck (σ n) j) (hck_bd (σ n) j r hr_Ioo) z hzs)).symm
  have _ : ∀ j : Fin d, SeparableSpace (Lj j) := fun j ↦
    separableSpace_of_dense_span_countable (c j) (hc_dense j)
  let L := PiLp 2 Lj; let decomp := OrthogonalDecomp.piLp Lj
  let v : (Fin d → ℂ) → L := fun z ↦ WithLp.toLp 2 fun j ↦ vj j z
  refine ⟨L, inferInstance, inferInstance, inferInstance,
    (PiLp.continuousLinearEquiv 2 ℂ Lj).symm.surjective.denseRange.separableSpace
      (PiLp.continuousLinearEquiv 2 ℂ Lj).symm.continuous, ⟨{
    decomp := decomp, v := v
    differentiableOn_v := (PiLp.continuousLinearEquiv 2 ℂ Lj).symm.toContinuousLinearMap
      |>.differentiable.comp_differentiableOn (differentiableOn_pi.mpr hvj_diff)
    model_eq := fun μ hμ z hz ↦ ?_ }⟩⟩
  rw [decomp.inner_one_sub_aglerTupleOp]
  have hL : Tendsto (fun n ↦ 1 - star (fk (σ n) μ) * fk (σ n) z) atTop (𝓝 (1 - star (φ μ) * φ z)) :=
    tendsto_const_nhds.sub (((continuous_star.tendsto _).comp (hfk_φ μ hμ)).mul (hfk_φ z hz))
  have hR : Tendsto (fun n ↦ ∑ j : Fin d, (1 - star (μ j) * z j) *
      ⟪(mk (σ n)).decomp.P j ((mk (σ n)).v μ), (mk (σ n)).decomp.P j ((mk (σ n)).v z)⟫_ℂ) atTop
      (𝓝 (∑ j : Fin d, (1 - star (μ j) * z j) * ⟪decomp.P j (v μ), decomp.P j (v z)⟫_ℂ)) :=
    tendsto_finset_sum' _ fun j _ ↦ by
      have hp : ∀ w i, (decomp.P j (v w)).ofLp i = Pi.single j (vj j w) i := fun _ _ ↦ rfl
      have hpj : ⟪decomp.P j (v μ), decomp.P j (v z)⟫_ℂ = ⟪vj j μ, vj j z⟫_ℂ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · rw [hp, hp, Pi.single_eq_same, Pi.single_eq_same]
        · intro i _ hij; rw [hp, Pi.single_eq_of_ne hij, inner_zero_left]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hpj]; exact (hinner_lim j hμ hz).const_mul _
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ ((mk (σ n)).kernel_sum_eq hμ hz).symm)

private def PolydiscAglerDecomp.mapEquiv {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L L' : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
    (m : PolydiscAglerDecomp φ L) (e : L ≃ₗᵢ[ℂ] L') : PolydiscAglerDecomp φ L' :=
  let eL := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eR := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he_adj : eL† = eR := ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪y, e x⟫_ℂ = ⟪e.symm y, x⟫_ℂ
    rw [← e.inner_map_map (e.symm y) x, e.apply_symm_apply]
  let decomp' : OrthogonalDecomp d L' :=
    { P := fun j ↦ eL ∘L m.decomp.P j ∘L eR
      isSelfAdjoint := fun j ↦ by
        change (eL ∘L m.decomp.P j ∘L eR)† = _
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, m.decomp.adjoint_eq,
          he_adj, show eR† = eL by rw [← he_adj, adjoint_adjoint], ContinuousLinearMap.comp_assoc]
      idem := fun j ↦ ContinuousLinearMap.ext fun x ↦ by
        change e (m.decomp.P j (e.symm (e (m.decomp.P j (e.symm x))))) = _
        rw [e.symm_apply_apply]; exact congrArg e (congrArg (· (e.symm x)) (m.decomp.idem j))
      orthog := fun i j hij ↦ ContinuousLinearMap.ext fun x ↦ by
        change e (m.decomp.P i (e.symm (e (m.decomp.P j (e.symm x))))) = 0
        rw [e.symm_apply_apply, show m.decomp.P i (m.decomp.P j (e.symm x)) = 0 from
          congrArg (· (e.symm x)) (m.decomp.orthog i j hij), map_zero]
      sum_eq_one := ContinuousLinearMap.ext fun x ↦ by
        simp only [sum_apply, comp_apply]; change ∑ j, e (m.decomp.P j (e.symm x)) = x
        rw [← map_sum, show ∑ j, m.decomp.P j (e.symm x) = e.symm x by
          simpa using congrArg (· (e.symm x)) m.decomp.sum_eq_one, e.apply_symm_apply] }
  { decomp := decomp', v := fun z ↦ e (m.v z)
    differentiableOn_v := eL.differentiable.comp_differentiableOn m.differentiableOn_v
    model_eq := fun μ hμ z hz ↦ by
      rw [m.model_eq μ hμ z hz, m.decomp.inner_one_sub_aglerTupleOp,
        decomp'.inner_one_sub_aglerTupleOp]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      change ⟪m.decomp.P j (m.v μ), m.decomp.P j (m.v z)⟫_ℂ =
        ⟪e (m.decomp.P j (e.symm (e (m.v μ)))), e (m.decomp.P j (e.symm (e (m.v z))))⟫_ℂ
      rw [e.symm_apply_apply, e.symm_apply_apply, e.inner_map_map] }

private def PolydiscUnitaryRealization.mapEquiv {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L L' : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
    {m : PolydiscAglerDecomp φ L} (u : PolydiscUnitaryRealization m) (e : L ≃ₗᵢ[ℂ] L') :
    PolydiscUnitaryRealization (m.mapEquiv e) :=
  let eL := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eR := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let eK := (LinearIsometryEquiv.refl ℂ ℂ).withLpProdCongr 2 e
  have hcoll : colligationCLM u.a (e u.β) (e u.γ) (eL ∘L u.D ∘L eR) =
      eK.toContinuousLinearEquiv.toContinuousLinearMap ∘L colligationCLM u.a u.β u.γ u.D ∘L
        eK.symm.toContinuousLinearEquiv.toContinuousLinearMap := ContinuousLinearMap.ext fun p ↦
    WithLp.ofLp_injective 2 <| Prod.ext
      (by change u.a * p.fst + ⟪e u.β, p.snd⟫_ℂ = u.a * p.fst + ⟪u.β, e.symm p.snd⟫_ℂ
          rw [← e.inner_map_map u.β (e.symm p.snd), e.apply_symm_apply])
      (by change p.fst • e u.γ + e (u.D (e.symm p.snd)) = e (p.fst • u.γ + u.D (e.symm p.snd))
          rw [map_add, map_smul])
  { a := u.a, β := e u.β, γ := e u.γ, D := eL ∘L u.D ∘L eR
    isometry_colligationCLM :=
      hcoll ▸ eK.isometry.comp (u.isometry_colligationCLM.comp eK.symm.isometry)
    surjective_colligationCLM :=
      hcoll ▸ eK.surjective.comp (u.surjective_colligationCLM.comp eK.symm.surjective)
    apply_model := fun z hz ↦ by
      rw [hcoll]
      have hz_eq : aglerTupleOp (m.mapEquiv e).decomp.P z ((m.mapEquiv e).v z) =
          e (aglerTupleOp m.decomp.P z (m.v z)) := by
        simp only [aglerTupleOp_apply, map_sum, map_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change z j • e (m.decomp.P j (e.symm (e (m.v z)))) = _; rw [e.symm_apply_apply]
      change eK (colligationCLM u.a u.β u.γ u.D (eK.symm _)) = _
      rw [show eK.symm (WithLp.toLp 2
          (1, aglerTupleOp (m.mapEquiv e).decomp.P z ((m.mapEquiv e).v z))) =
          WithLp.toLp 2 (1, aglerTupleOp m.decomp.P z (m.v z)) from
        WithLp.ofLp_injective 2 <| Prod.ext rfl (by
          change e.symm (aglerTupleOp (m.mapEquiv e).decomp.P z ((m.mapEquiv e).v z)) = _
          rw [hz_eq, e.symm_apply_apply]), u.apply_model z hz]; rfl }

/-- **Agler unitary realization theorem (`0 < d`).** Every `φ ∈ IsSchurAgler.{u}` on `polydisc d`
(`0 < d`) admits a `PolydiscAglerDecomp φ L` on a separable complex Hilbert space `L : Type`
together with a unitary block-colligation realization `PolydiscUnitaryRealization`. -/
theorem IsSchurAgler.exists_separable_unitaryRealization {d : ℕ} (hd : 0 < d)
    {φ : (Fin d → ℂ) → ℂ} (hφ : IsSchurAgler.{u} φ) :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L), SeparableSpace L ∧
      ∃ (m : PolydiscAglerDecomp φ L), Nonempty (PolydiscUnitaryRealization m) := by
  obtain ⟨L, _, _, _, _, ⟨m⟩⟩ := hφ.exists_separable_polydiscAglerDecomp hd
  obtain ⟨_, m', _, _, hunit⟩ := m.exists_enlarged_polydiscUnitaryRealization hd
  let eq2 := (WithLp.prodContinuousLinearEquiv 2 ℂ L (WithLp 2 (ℂ × L))).symm
  exact ⟨EnlargedModelSpace L, inferInstance, inferInstance, inferInstance,
    eq2.surjective.denseRange.separableSpace eq2.continuous, m', hunit⟩

/-- **Separable Agler representation theorem (`0 < d`).** A function `φ : (Fin d → ℂ) → ℂ`
belongs to `IsSchurAgler.{u}` if and only if it admits a `PolydiscAglerDecomp φ L` on a separable
complex Hilbert space `L : Type v`. -/
theorem isSchurAgler_iff_exists_separable_polydiscAglerDecomp {d : ℕ} (hd : 0 < d)
    {φ : (Fin d → ℂ) → ℂ} :
    IsSchurAgler.{u} φ ↔
      ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L), SeparableSpace L ∧ Nonempty (PolydiscAglerDecomp φ L) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨_, _, _, _, _, ⟨m⟩⟩ ↦ m.isSchurAgler⟩
  obtain ⟨L, _, _, _, _, ⟨m⟩⟩ := hφ.exists_separable_polydiscAglerDecomp hd
  let e := punitLpEquiv.{v} L
  exact ⟨lp (fun _ : PUnit.{v + 1} ↦ L) 2, inferInstance, inferInstance, inferInstance,
    e.surjective.denseRange.separableSpace e.continuous, ⟨m.mapEquiv e⟩⟩

/-- **Agler representation theorem (`0 < d`).** A function `φ : (Fin d → ℂ) → ℂ` belongs to
`IsSchurAgler.{u}` if and only if it admits a `PolydiscAglerDecomp φ L` on some complex Hilbert
space `L : Type v`. -/
theorem isSchurAgler_iff_exists_polydiscAglerDecomp {d : ℕ} (hd : 0 < d) {φ : (Fin d → ℂ) → ℂ} :
    IsSchurAgler.{u} φ ↔
      ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L), Nonempty (PolydiscAglerDecomp φ L) :=
  ⟨fun hφ ↦ let ⟨L, iN, iI, iC, _, hm⟩ :=
    (isSchurAgler_iff_exists_separable_polydiscAglerDecomp.{u, v} hd).mp hφ; ⟨L, iN, iI, iC, hm⟩,
   fun ⟨_, _, _, _, ⟨m⟩⟩ ↦ m.isSchurAgler⟩

/-- **Unitary realization equivalence (`0 < d`).** A function `φ : (Fin d → ℂ) → ℂ` belongs to
`IsSchurAgler.{u}` if and only if it admits an Agler model with a unitary colligation realization
on some complex Hilbert space `L : Type v`. -/
theorem isSchurAgler_iff_exists_unitaryRealization {d : ℕ} (hd : 0 < d) {φ : (Fin d → ℂ) → ℂ} :
    IsSchurAgler.{u} φ ↔
      ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L) (m : PolydiscAglerDecomp φ L),
        Nonempty (PolydiscUnitaryRealization m) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨_, _, _, _, m, _⟩ ↦ m.isSchurAgler⟩
  obtain ⟨L, _, _, _, _, m, ⟨ur⟩⟩ := hφ.exists_separable_unitaryRealization hd
  let e := punitLpEquiv.{v} L
  exact ⟨lp (fun _ : PUnit.{v + 1} ↦ L) 2, inferInstance, inferInstance, inferInstance,
    m.mapEquiv e, ⟨ur.mapEquiv e⟩⟩

end SchurAglerToModel

/-! ### Section 4: Bidisc Ando's Inequality (`d = 2`) -/
section BidiscAndo

/-- **Ando's bidisc inequality for `polydiscCalc`.** If `φ` is complex differentiable on
`polydisc 2` with `∀ z ∈ polydisc 2, ‖φ z‖ ≤ M` (`0 ≤ M`), then for every commuting pair of
contractions `T : Fin 2 → (H →L[ℂ] H)` on a complex Hilbert space `H : Type u` and every
`r ∈ [0, 1)`, one has `‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ M`. -/
theorem norm_polydiscCalc_le_of_norm_le_two {φ : (Fin 2 → ℂ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : DifferentiableOn ℂ φ (polydisc 2)) (hbound : ∀ z ∈ polydisc 2, ‖φ z‖ ≤ M)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Fin 2 → (H →L[ℂ] H)) (hT : ∀ j, ‖T j‖ ≤ 1)
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ M := by
  let e₂ : (Fin 2 → ℕ) ≃ ℕ × ℕ := ⟨fun α ↦ (α 0, α 1), fun k ↦ ![k.1, k.2],
    fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let c : ℕ × ℕ → ℂ := fun k ↦ Complex.holomorphicTaylorCoeff φ 0 (e₂.symm k)
  have hc_sum : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, Summable fun k : ℕ × ℕ ↦ ‖c k‖ * ρ ^ (k.1 + k.2) :=
    fun ρ ⟨hρ0, hρ1⟩ ↦ by
      have hg := summable_geometric_of_lt_one hρ0.le hρ1
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left M)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (norm_taylorCoeff_le_of_schur hφ hbound _) (by positivity)
  have hc_bound : ∀ z₁ z₂ : ℂ, ‖z₁‖ < 1 → ‖z₂‖ < 1 →
      ‖∑' k : ℕ × ℕ, c k * z₁ ^ k.1 * z₂ ^ k.2‖ ≤ (⟨M, hM⟩ : NNReal) := fun z₁ z₂ hz₁ hz₂ ↦ by
    have hz : ![z₁, z₂] ∈ polydisc 2 := mem_polydisc.mpr fun j ↦ by fin_cases j <;> assumption
    have hsum := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_polydisc 2) (isCompleteReinhardt_polydisc' 2) hφ hz
    have heq : (∑' k : ℕ × ℕ, c k * z₁ ^ k.1 * z₂ ^ k.2) = φ ![z₁, z₂] := by
      rw [← hsum.tsum_eq, ← e₂.symm.tsum_eq]; exact tsum_congr fun k ↦ by
        simp only [c, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e₂,
          Equiv.coe_fn_symm_mk, smul_eq_mul]; ring
    exact heq ▸ hbound ![z₁, z₂] hz
  let X : Fin 2 → (H →L[ℂ] H) := fun j ↦ (r : ℂ) • T j
  have hX_lt : ∀ j, ‖X j‖ < 1 := fun j ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 (hT j)).trans_lt hr.2
  have hX_op : ∀ k : ℕ × ℕ, opMonomial X (e₂.symm k) = (X 0 ^ k.1) ∘L (X 1 ^ k.2) := fun k ↦ by
    rw [opMonomial_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; simp [e₂]; rfl
  have hT_sum : Summable fun k : ℕ × ℕ ↦ c k • ((X 0 ^ k.1) ∘L (X 1 ^ k.2)) :=
    (e₂.symm.summable_iff.mpr (summable_polydiscCalc hφ hX_lt).of_norm).congr fun k ↦ by
      simp [c, hX_op]
  rw [show polydiscCalc φ X = ∑' k : ℕ × ℕ, c k • ((X 0 ^ k.1) ∘L (X 1 ^ k.2)) by
    rw [polydiscCalc_def, ← e₂.symm.tsum_eq]; exact tsum_congr fun k ↦ by simp [c, hX_op]]
  exact ando_doublePowerSeries_norm_le c hc_sum ⟨M, hM⟩ hc_bound (X 0) (X 1)
    (hX_lt 0).le (hX_lt 1).le (by simp [X, hcomm 0 1]) hT_sum

/-- **Bidisc Schur--Agler coincidence (`d = 2`).** Every Schur function on `polydisc 2` belongs
to `IsSchurAgler.{u}` by Ando's inequality. -/
theorem IsSchurOn.isSchurAgler_two {φ : (Fin 2 → ℂ) → ℂ} (hφ : IsSchurOn (polydisc 2) φ) :
    IsSchurAgler.{u} φ :=
  ⟨hφ.differentiableOn, fun _ _ _ _ T hT hcomm _ hr ↦ norm_polydiscCalc_le_of_norm_le_two
    zero_le_one hφ.differentiableOn (fun _ hz ↦ hφ.norm_le_one hz) T hT hcomm hr⟩

/-- On the open unit bidisc `polydisc 2`, the Schur--Agler class coincides with the Schur class. -/
theorem isSchurAgler_two_iff_isSchurOn {φ : (Fin 2 → ℂ) → ℂ} :
    IsSchurAgler.{u} φ ↔ IsSchurOn (polydisc 2) φ :=
  ⟨IsSchurAgler.isSchurOn_polydisc, IsSchurOn.isSchurAgler_two⟩

end BidiscAndo

/-! ### Section 5: Concrete Sharpness Witnesses -/

section Witnesses

/-- **Concrete bidisc realization witness:** the first coordinate projection `z ↦ z 0` on
`polydisc 2` lies in `IsSchurAgler.{u}` and admits a separable unitary colligation realization. -/
theorem witness_coord_zero_bidisc_unitaryRealization :
    IsSchurAgler.{u} (fun z : Fin 2 → ℂ ↦ z 0) ∧
      ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L), SeparableSpace L ∧
        ∃ (m : PolydiscAglerDecomp (fun z : Fin 2 → ℂ ↦ z 0) L),
          Nonempty (PolydiscUnitaryRealization m) := by
  have hSA : IsSchurAgler.{u} (fun z : Fin 2 → ℂ ↦ z 0) := IsSchurOn.isSchurAgler_two
    ⟨(differentiable_apply 0).differentiableOn, fun _ hz ↦ (mem_polydisc.mp hz 0).le⟩
  exact ⟨hSA, hSA.exists_separable_unitaryRealization Nat.two_pos⟩

/-- **Sharpness of the norm-one bound on the bidisc:** the constant function `2` satisfies the
general Ando bound with `M = 2` on all commuting contraction pairs, yet does not belong to
`IsSchurAgler.{u}`. -/
theorem witness_const_two_ando_not_schurAgler :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : Fin 2 → (H →L[ℂ] H)), (∀ j, ‖T j‖ ≤ 1) → (∀ i j, T i ∘L T j = T j ∘L T i) →
      ∀ r ∈ Set.Ico (0 : ℝ) 1,
        ‖polydiscCalc (fun _ : Fin 2 → ℂ ↦ (2 : ℂ)) (fun j ↦ (r : ℂ) • T j)‖ ≤ 2) ∧
      ¬ IsSchurAgler.{u} (fun _ : Fin 2 → ℂ ↦ (2 : ℂ)) := by
  refine ⟨fun _ _ _ _ T hT hcomm _ hr ↦ norm_polydiscCalc_le_of_norm_le_two (by norm_num)
    (differentiableOn_const 2) (fun _ _ ↦ by norm_num) T hT hcomm hr, fun hSA ↦ ?_⟩
  have h1 := hSA.isSchurOn_polydisc.norm_le_one (zero_mem_polydisc 2); norm_num at h1

/-- **Nontrivial tridisc (`d = 3`) Schur--Agler witness:** the monomial `z ↦ z 0 * z 1 * z 2`
admits an explicit `PolydiscAglerDecomp` on `PiLp 2 (fun _ : Fin 3 ↦ ℂ)` and hence belongs to
`IsSchurAgler.{u}`. -/
theorem witness_tridisc_prod_isSchurAgler :
    IsSchurAgler.{u} (fun z : Fin 3 → ℂ ↦ z 0 * z 1 * z 2) :=
  ({ decomp := OrthogonalDecomp.piLp _, v := fun z ↦ WithLp.toLp 2 ![1, z 0, z 0 * z 1]
     differentiableOn_v :=
       (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap
         |>.differentiable.comp_differentiableOn (differentiableOn_pi.mpr fun j ↦ by
           fin_cases j
           · exact differentiableOn_const 1
           · exact (differentiable_apply 0).differentiableOn
           · exact ((differentiable_apply 0).mul (differentiable_apply 1)).differentiableOn)
     model_eq := fun μ _ z _ ↦ by
       rw [(OrthogonalDecomp.piLp _).inner_one_sub_aglerTupleOp]
       simp only [Fin.sum_univ_three, PiLp.inner_apply, OrthogonalDecomp.piLp_P_apply,
         RCLike.inner_apply', Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val, RCLike.star_def, map_mul]; simp; ring } :
    PolydiscAglerDecomp (fun z : Fin 3 → ℂ ↦ z 0 * z 1 * z 2)
      (PiLp 2 fun _ : Fin 3 ↦ ℂ)).isSchurAgler
end Witnesses
end OperatorDilation
