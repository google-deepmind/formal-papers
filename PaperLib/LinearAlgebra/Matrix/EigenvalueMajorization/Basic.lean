/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Strict Karamata Equality, Ky Fan Trace Bounds, Cauchy Interlacing, and Horn–Lidskii Majorization

This module develops strict convex majorization equality and the spectral majorization inequalities
for complex Hermitian matrices:

1. **Strict Karamata equality and reciprocal majorization**: for `x ≺ y` on a convex set `I ⊆ ℝ`
   and a strictly convex function `f : ℝ → ℝ` on `I`, equality in Karamata's inequality
   `∑ i, f (x i) = ∑ i, f (y i)` holds if and only if `x` and `y` are rearrangements of one
   another (`TauCeti.incSort x = TauCeti.incSort y`), with specialization to `f(t) = t⁻¹` on
   `(0, ∞)`.
2. **Ky Fan trace inequalities**: for a complex Hermitian `n × n` matrix `A` and an isometric
   `n × k` matrix `V` (`Vᴴ * V = 1`, `k ≤ n`), `Re tr(Vᴴ A V)` is bounded above by the sum of the
   `k` largest eigenvalues `hA.eigenvalues₀ 0 + ⋯ + hA.eigenvalues₀ (k - 1)`, with equality
   attained by selecting the first `k` orthonormal eigenvectors.
3. **Cauchy interlacing and orthogonal complement isometries**: for an `(n + 1) × n` isometric
   compression `B = Vᴴ A V` (`Vᴴ * V = 1`), the sorted eigenvalues interlace:
   `λ_{r+1}(A) ≤ λ_r(B) ≤ λ_r(A)` for every `r : Fin n`; moreover, every unit vector in `ℂ^{n+1}`
   admits an `(n + 1) × n` isometric matrix whose columns span its orthogonal complement.
4. **Horn–Lidskii majorization**: for complex Hermitian `n × n` matrices `A` and `B`, the
   decreasing eigenvalues of `A + B` majorize the sum of the decreasing eigenvalues of `A` and the
   increasing eigenvalues of `B`:
   `(fun i ↦ hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) ≺ (hA.add hB).eigenvalues₀`.

## Main declarations

* `TauCeti.MajorizedBy.sum_comp_eq_iff_of_strictConvexOn`
* `TauCeti.MajorizedBy.sum_inv_ge`
* `TauCeti.MajorizedBy.sum_inv_eq_iff`
* `Matrix.IsHermitian.re_trace_conjTranspose_mul_mul_le`
* `Matrix.IsHermitian.re_trace_conjTranspose_mul_mul_eq`
* `Matrix.IsHermitian.interlacing_eigenvalues₀`
* `Matrix.IsHermitian.exists_isometry_compl`
* `Matrix.IsHermitian.eigenvalues₀_add_majorizes`

## References

* Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, et al., *Optimal Precoding
  Design for Monostatic ISAC Systems: MSE Lower Bound and DoF Completion*, arXiv:2203.06409
  (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Strict Karamata equality and reciprocal majorization -/

namespace TauCeti.MajorizedBy

open Finset

private lemma strictConvexOn_inv_Ioi : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) Inv.inv := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  have hden : 0 < x * y * (a * x + b * y) := by positivity
  have hdiff :
      a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
        a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    have haxby : a * x + b * y ≠ 0 := by positivity
    have h1 : a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
        ((a * y + b * x) * (a * x + b * y) - x * y) / (x * y * (a * x + b * y)) := by
      field_simp
    have h2 : (a * y + b * x) * (a * x + b * y) - x * y = a * b * (x - y) ^ 2 := by
      calc
        (a * y + b * x) * (a * x + b * y) - x * y
            = (a ^ 2 + b ^ 2 - 1 ^ 2) * (x * y) + a * b * (x ^ 2 + y ^ 2) := by ring
        _ = (a ^ 2 + b ^ 2 - (a + b) ^ 2) * (x * y) + a * b * (x ^ 2 + y ^ 2) := by rw [hab]
        _ = a * b * (x - y) ^ 2 := by ring
    rw [h1, h2]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) hden

private lemma strict_sum_lt_of_monotoneRobinHoodStep {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {u v : Fin n → ℝ} (huI : ∀ k, u k ∈ I)
    (hstep : IsMonotoneRobinHoodStep u v) (hne : v ≠ u) :
    ∑ k, f (v k) < ∑ k, f (u k) := by
  obtain ⟨_, hv_mono, i, j, δ, hij, hδ0, hδle, hv_eq⟩ := isMonotoneRobinHoodStep_iff.mp hstep
  have hij_ne : i ≠ j := hij.ne
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 fun h ↦ hne (by
    rw [hv_eq, ← h]
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hij_ne.symm]
    · by_cases hki : k = i
      · subst hki; simp [hij_ne.symm]
      · simp [robinHood_apply_of_ne u hkj hki])
  have hvi : v i = u i + δ := by rw [hv_eq, robinHood_apply_right u hij_ne.symm]
  have hvj : v j = u j - δ := by rw [hv_eq, robinHood_apply_left u hij_ne.symm]
  have hvivj : v i ≤ v j := hv_mono hij.le
  have hu_lt : u i < u j := by linarith
  have hu_ne : u i ≠ u j := hu_lt.ne
  set t : ℝ := δ / (u j - u i)
  have ht0 : 0 < t := div_pos hδpos (sub_pos.mpr hu_lt)
  have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hu_lt)).mpr (by linarith)
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
  have hvi_comb : v i = (1 - t) • u i + t • u j := by
    simp only [smul_eq_mul, t]
    have hne' : u j - u i ≠ 0 := sub_ne_zero.mpr hu_ne.symm
    rw [hvi]
    field_simp
    ring
  have hvj_comb : v j = t • u i + (1 - t) • u j := by
    simp only [smul_eq_mul, t]
    have hne' : u j - u i ≠ 0 := sub_ne_zero.mpr hu_ne.symm
    rw [hvj]
    field_simp
    ring
  have hfi : f (v i) < (1 - t) * f (u i) + t * f (u j) := by
    rw [hvi_comb]
    simpa [smul_eq_mul] using hf.2 (huI i) (huI j) hu_ne h1t0 ht0 (by ring)
  have hfj : f (v j) < t * f (u i) + (1 - t) * f (u j) := by
    rw [hvj_comb]
    simpa [smul_eq_mul] using hf.2 (huI i) (huI j) hu_ne ht0 h1t0 (by ring)
  have hfij : f (v i) + f (v j) < f (u i) + f (u j) := by linarith
  have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨hij_ne.symm, mem_univ j⟩
  have hrest : ∑ k ∈ (univ.erase i).erase j, f (v k) =
      ∑ k ∈ (univ.erase i).erase j, f (u k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [hv_eq, robinHood_apply_of_ne u hkj hki]
  rw [← add_sum_erase univ (fun k ↦ f (v k)) (mem_univ i),
    ← add_sum_erase (univ.erase i) (fun k ↦ f (v k)) hjmem,
    ← add_sum_erase univ (fun k ↦ f (u k)) (mem_univ i),
    ← add_sum_erase (univ.erase i) (fun k ↦ f (u k)) hjmem, hrest]
  linarith

/-- **Strict Karamata equality:** if `x ≺ y`, `f` is strictly convex on a convex set `I`
containing all coordinates of `y`, then `∑ i, f (x i) = ∑ i, f (y i)` holds if and only if
`incSort x = incSort y`. -/
theorem sum_comp_eq_iff_of_strictConvexOn {n : ℕ} {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    (∑ i, f (x i) = ∑ i, f (y i)) ↔ incSort x = incSort y := by
  refine ⟨fun hsum ↦ ?_, fun hsort ↦ ?_⟩
  · by_contra hne
    have hxy_sort : MajorizedBy (incSort x) (incSort y) := by
      rw [incSort_def, incSort_def]
      exact (hxy.comp_perm_left (Tuple.sort x)).comp_perm_right (Tuple.sort y)
    obtain ⟨m, φ, _, _, hφ0, hφlast, _, hφstep⟩ :=
      exists_monotone_ascending_chain_of_majorizedBy (incSort_monotone x) (incSort_monotone y)
        hxy_sort
    have hφmaj : ∀ k : Fin (m + 1), MajorizedBy (φ k) (incSort y) := by
      intro k
      induction k using Fin.reverseInduction with
      | last => rw [hφlast]; exact MajorizedBy.refl _
      | cast k ih => exact (hφstep k).1.trans ih
    have hφI : ∀ (k : Fin (m + 1)) (i : Fin n), φ k i ∈ I := fun k i ↦
      (hφmaj k).mem_of_convex hf.1 (fun j ↦ by rw [incSort_def]; exact hy _) i
    have hstep_le : ∀ k : Fin m, ∑ i, f (φ k.castSucc i) ≤ ∑ i, f (φ k.succ i) := fun k ↦
      (hφstep k).1.sum_comp_le_of_convexOn hf.convexOn (hφI k.succ)
    have hle_zero : ∀ k : Fin (m + 1), ∑ i, f (φ 0 i) ≤ ∑ i, f (φ k i) := by
      intro k
      induction k using Fin.induction with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hstep_le k)
    have hle_last : ∀ k : Fin (m + 1), ∑ i, f (φ k i) ≤ ∑ i, f (φ (Fin.last m) i) := by
      intro k
      induction k using Fin.reverseInduction with
      | last => exact le_rfl
      | cast k ih => exact (hstep_le k).trans ih
    have hsum0 : ∑ i, f (φ 0 i) = ∑ i, f (x i) := by
      rw [hφ0, incSort_def]
      exact Equiv.sum_comp (Tuple.sort x) (f ∘ x)
    have hsumLast : ∑ i, f (φ (Fin.last m) i) = ∑ i, f (y i) := by
      rw [hφlast, incSort_def]
      exact Equiv.sum_comp (Tuple.sort y) (f ∘ y)
    have hstep_eq : ∀ k : Fin m, ∑ i, f (φ k.castSucc i) = ∑ i, f (φ k.succ i) := fun k ↦ by
      linarith [hle_zero k.castSucc, hle_last k.succ, hstep_le k]
    obtain ⟨s, hs⟩ : ∃ s : Fin m, φ s.castSucc ≠ φ s.succ := by
      by_contra! hall
      have hconst : ∀ k : Fin (m + 1), φ k = φ 0 := by
        intro k
        induction k using Fin.induction with
        | zero => rfl
        | succ k ih => rw [← hall k, ih]
      exact hne (by rw [← hφ0, ← hφlast, hconst (Fin.last m)])
    exact (strict_sum_lt_of_monotoneRobinHoodStep hf (hφI s.succ) (hφstep s).2 hs).ne
      (hstep_eq s)
  · obtain ⟨σ, rfl⟩ := incSort_eq_iff_exists_perm.mp hsort
    exact Equiv.sum_comp σ (f ∘ y)

/-- **Reciprocal majorization inequality:** if `x ≺ y` and every coordinate of `y` is positive,
then `∑ i, (x i)⁻¹ ≤ ∑ i, (y i)⁻¹`. -/
theorem sum_inv_ge {n : ℕ} {x y : Fin n → ℝ} (hxy : MajorizedBy x y)
    (hy : ∀ i, 0 < y i) :
    ∑ i, (x i)⁻¹ ≤ ∑ i, (y i)⁻¹ :=
  hxy.sum_comp_le_of_convexOn strictConvexOn_inv_Ioi.convexOn hy

/-- **Strict reciprocal majorization equality:** if `x ≺ y` and every coordinate of `y` is
positive, then `∑ i, (x i)⁻¹ = ∑ i, (y i)⁻¹` if and only if `incSort x = incSort y`. -/
theorem sum_inv_eq_iff {n : ℕ} {x y : Fin n → ℝ} (hxy : MajorizedBy x y)
    (hy : ∀ i, 0 < y i) :
    (∑ i, (x i)⁻¹ = ∑ i, (y i)⁻¹) ↔ incSort x = incSort y :=
  hxy.sum_comp_eq_iff_of_strictConvexOn strictConvexOn_inv_Ioi hy

end TauCeti.MajorizedBy

/-! ### 2. Ky Fan trace bounds, Cauchy interlacing, and Horn–Lidskii majorization -/

namespace Matrix

open scoped InnerProductSpace Matrix

private lemma eigenvalues₀_congr {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) :
    h₁.eigenvalues₀ = h₂.eigenvalues₀ := by
  subst h
  rfl

private lemma sum_eigenvalues₀_eq_re_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    ∑ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = Complex.re M.trace := by
  have htr : Complex.re M.trace = ∑ i, hM.eigenvalues i := by
    simpa [Matrix.trace] using congrArg Complex.re hM.trace_eq_sum_eigenvalues
  rw [htr]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine Finset.sum_bij (fun i _ ↦ e i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j _ ↦ ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩)
    (fun i _ ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm)

private lemma sum_fin_cast_card {n : ℕ} (f : Fin (Fintype.card (Fin n)) → ℝ) :
    ∑ i : Fin n, f (i.cast (Fintype.card_fin n).symm) = ∑ i, f i :=
  Finset.sum_bij (fun i _ ↦ i.cast (Fintype.card_fin n).symm)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨i.cast (Fintype.card_fin n), Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def toEuclideanIsometry {m n : ℕ} (V : Matrix (Fin n) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearMap := V.toEuclideanLin
  norm_map' x := by
    have hinner : ⟪V.toEuclideanLin x, V.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin V (1 : Matrix (Fin n) (Fin n) ℂ) x
      simpa [hV] using h
    have h1 : (‖V.toEuclideanLin x‖ : ℂ) ^ 2 = ⟪V.toEuclideanLin x, V.toEuclideanLin x⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (V.toEuclideanLin x)).symm
    have h2 : (‖x‖ : ℂ) ^ 2 = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
    have h3 : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      exact_mod_cast (h1.trans (hinner.trans h2.symm))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

/-- **Ky Fan trace upper bound:** for a complex Hermitian `n × n` matrix `A` and an isometric
`n × k` matrix `V` (`Vᴴ * V = 1`, `k ≤ n`), `Re tr(Vᴴ * A * V)` is at most the sum of the `k`
largest eigenvalues of `A`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_mul_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ n) (V : Matrix (Fin n) (Fin k) ℂ)
    (hV : Vᴴ * V = 1) :
    Complex.re ((Vᴴ * A * V).trace) ≤
      ∑ r : Fin k, hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
  let w : Fin k → EuclideanSpace ℂ (Fin n) := fun r ↦ WithLp.toLp 2 (V.col r)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro r s
    have hrs := congr_fun (congr_fun hV r) s
    simpa [w, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply,
      mul_comm] using hrs
  have htr : Complex.re ((Vᴴ * A * V).trace) =
      ∑ r : Fin k, RCLike.re ⟪A.toEuclideanLin (w r), w r⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re]
    congr 1
    simp only [w, PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, Matrix.mul_apply,
      conjTranspose_apply, RCLike.star_def, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [col_apply]
    ring
  have hkf := (isSymmetric_toEuclideanLin_iff.mpr hA).sum_re_inner_apply_self_le_sum_eigenvalues
    finrank_euclideanSpace hw
  rw [htr]
  refine hkf.trans_eq ?_
  refine Finset.sum_bij
    (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2.trans_eq (Fintype.card_fin k)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r _ ↦ ⟨⟨r.val, (Nat.lt_of_lt_of_le r.isLt hk).trans_eq (Fintype.card_fin n).symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt.trans_eq (Fintype.card_fin k).symm⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Ky Fan trace attainment:** for a complex Hermitian `n × n` matrix `A` and `k ≤ n`, there
exists an isometric `n × k` matrix `V` (`Vᴴ * V = 1`) attaining equality in Ky Fan's trace
bound. -/
theorem IsHermitian.re_trace_conjTranspose_mul_mul_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ n) :
    ∃ V : Matrix (Fin n) (Fin k) ℂ, Vᴴ * V = 1 ∧
      Complex.re ((Vᴴ * A * V).trace) =
        ∑ r : Fin k, hA.eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
  let idx : Fin k → Fin (Fintype.card (Fin n)) := fun r ↦
    Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩
  let e : Fin k → Fin n := fun r ↦
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) (idx r)
  have he : Function.Injective e :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).injective.comp
      (fun r s h ↦ Fin.ext (Fin.mk.inj (Fin.cast_injective _ h)))
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let V : Matrix (Fin n) (Fin k) ℂ := U.submatrix id e
  refine ⟨V, ?_, ?_⟩
  · ext r s
    have hUU : (star U * U) (e r) (e s) = (1 : Matrix (Fin n) (Fin n) ℂ) (e r) (e s) := by
      have hmem : star U * U = 1 :=
        (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property)
      rw [hmem]
    simpa [V, Matrix.mul_apply, Matrix.one_apply, he.eq_iff] using hUU
  · have hdiag : star U * A * U = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
    have hentry (r : Fin k) : (Vᴴ * A * V) r r = (hA.eigenvalues (e r) : ℂ) := by
      have h1 := congr_fun (congr_fun hdiag (e r)) (e r)
      simpa [V, Matrix.mul_apply, diagonal_apply] using h1
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hentry r, Complex.ofReal_re]
    exact hA.eigenvalues_apply_equivOfCardEq (idx r)

/-- **Cauchy interlacing theorem:** for a complex Hermitian `(n + 1) × (n + 1)` matrix `A` and an
isometric `(n + 1) × n` matrix `V` (`Vᴴ * V = 1`), the sorted eigenvalues of `B = Vᴴ * A * V`
interlace those of `A`: `λ_{r+1}(A) ≤ λ_r(B) ≤ λ_r(A)` for all `r : Fin n`. -/
theorem IsHermitian.interlacing_eigenvalues₀ {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (V : Matrix (Fin (n + 1)) (Fin n) ℂ) (hV : Vᴴ * V = 1) (r : Fin n) :
    hA.eigenvalues₀ (r.succ.cast (Fintype.card_fin (n + 1)).symm) ≤
        (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ (r.cast (Fintype.card_fin n).symm) ∧
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ (r.cast (Fintype.card_fin n).symm) ≤
        hA.eigenvalues₀ (r.castSucc.cast (Fintype.card_fin (n + 1)).symm) := by
  have hA' := isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul V hA)
  let ι := toEuclideanIsometry V hV
  have hST : ∀ x : EuclideanSpace ℂ (Fin n),
      ⟪(Vᴴ * A * V).toEuclideanLin x, x⟫_ℂ = ⟪A.toEuclideanLin (ι x), ι x⟫_ℂ := fun x ↦ by
    rw [hB' x x, hA' (ι x) (ι x)]
    exact (Matrix.inner_toEuclideanLin_toEuclideanLin V A x).symm
  have hle_card : Fintype.card (Fin n) ≤ Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]; exact Nat.le_succ n
  let r₀ : Fin (Fintype.card (Fin n)) := r.cast (Fintype.card_fin n).symm
  have hup := hA'.eigenvalues_le_eigenvalues_of_isometry hB' finrank_euclideanSpace
    finrank_euclideanSpace ι hST hle_card r₀
  have hlo := hA'.eigenvalues_le_eigenvalues_of_isometry' hB' finrank_euclideanSpace
    finrank_euclideanSpace ι hST hle_card r₀
  have hcast : Fin.castLE hle_card r₀ = r.castSucc.cast (Fintype.card_fin (n + 1)).symm :=
    Fin.ext rfl
  have hsucc : Fin.cast (Nat.add_sub_of_le hle_card)
      (r₀.addNat (Fintype.card (Fin (n + 1)) - Fintype.card (Fin n))) =
      r.succ.cast (Fintype.card_fin (n + 1)).symm :=
    Fin.ext (by simp [r₀])
  rw [hcast] at hup
  rw [hsucc] at hlo
  exact ⟨hlo, hup⟩

/-- **Orthogonal complement isometry:** for any unit vector `x : EuclideanSpace ℂ (Fin (n + 1))`
with `‖x‖ = 1`, there exists an `(n + 1) × n` isometric matrix `V` (`Vᴴ * V = 1`) whose columns
are orthogonal to `x`. -/
theorem IsHermitian.exists_isometry_compl {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1)))
    (hx : ‖x‖ = 1) :
    ∃ V : Matrix (Fin (n + 1)) (Fin n) ℂ,
      Vᴴ * V = 1 ∧ ∀ j : Fin n, ∑ i : Fin (n + 1), star (V i j) * x i = 0 := by
  let s : Set (Fin (n + 1)) := {Fin.last n}
  let v : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) := fun _ ↦ x
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp hb
    simp [v, hx]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hlast : b (Fin.last n) = x := hb (Fin.last n) (Set.mem_singleton _)
  let V : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun i j ↦ (b j.castSucc).ofLp i
  refine ⟨V, ?_, fun j ↦ ?_⟩
  · ext j k
    have hjk := (orthonormal_iff_ite.mp b.orthonormal) j.castSucc k.castSucc
    simp only [Fin.castSucc_inj] at hjk
    simpa [V, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply,
      mul_comm] using hjk
  · have hj : ∑ i : Fin (n + 1), star ((b j.castSucc).ofLp i) * x.ofLp i = 0 := by
      have h0 := b.inner_eq_zero (Fin.castSucc_ne_last j)
      rw [hlast, PiLp.inner_apply] at h0
      simpa [RCLike.inner_apply, RCLike.star_def, mul_comm] using h0
    exact hj

private lemma eigenvalues₀_succAbove_le_compression {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hA : A.IsHermitian)
    (j : Fin (m + 1)) (x : EuclideanSpace ℂ (Fin (m + 1))) (hx : ‖x‖ = 1)
    (hxU : x ∈ ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace).spanIndices
        ↑(Finset.Ici (j.cast (Fintype.card_fin (m + 1)).symm)))
    (V : Matrix (Fin (m + 1)) (Fin m) ℂ) (hV : Vᴴ * V = 1)
    (hVx : ∀ r : Fin m, ∑ i : Fin (m + 1), star (V i r) * x i = 0)
    (r : Fin m) :
    hA.eigenvalues₀ ((j.succAbove r).cast (Fintype.card_fin (m + 1)).symm) ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ (r.cast (Fintype.card_fin m).symm) := by
  by_cases hjr : j.val ≤ r.val
  · have hle : j ≤ r.castSucc := Fin.le_def.mpr hjr
    rw [Fin.succAbove_of_le_castSucc j r hle]
    exact (hA.interlacing_eigenvalues₀ V hV r).1
  · have hlt : r.castSucc < j := Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)
    rw [Fin.succAbove_of_castSucc_lt j r hlt]
    let E := EuclideanSpace ℂ (Fin (m + 1))
    let F := EuclideanSpace ℂ (Fin m)
    let hA' := isSymmetric_toEuclideanLin_iff.mpr hA
    let hB' := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul V hA)
    let bA := hA'.eigenvectorBasis finrank_euclideanSpace
    let j₀ : Fin (Fintype.card (Fin (m + 1))) := j.cast (Fintype.card_fin (m + 1)).symm
    let r₁ : Fin (Fintype.card (Fin (m + 1))) := r.castSucc.cast (Fintype.card_fin (m + 1)).symm
    let r₀ : Fin (Fintype.card (Fin m)) := r.cast (Fintype.card_fin m).symm
    have hr₁j₀ : r₁ < j₀ := Fin.lt_def.mpr (by
      simpa only [r₁, j₀, Fin.val_cast, Fin.val_castSucc] using Fin.lt_def.mp hlt)
    let M : Submodule ℂ E := bA.spanIndices ↑(Finset.Iic r₁)
    have hM_dim : Module.finrank ℂ M = r.val + 1 := by
      rw [bA.finrank_spanIndices, Fin.card_Iic]
      simp [r₁]
    have hM_low : ∀ v ∈ M, hA.eigenvalues₀ r₁ * ‖v‖ ^ 2 ≤
        Complex.re ⟪A.toEuclideanLin v, v⟫_ℂ := fun v hv ↦
      LinearMap.le_re_inner_of_eigenbasis A.toEuclideanLin bA
        (hA'.apply_eigenvectorBasis finrank_euclideanSpace)
        (fun p hp ↦ hA.eigenvalues₀_antitone (by simpa using hp)) hv
    have hM_ortho : ∀ v ∈ M, ⟪x, v⟫_ℂ = 0 := by
      intro v hv
      have hsub : (↑(Finset.Iic r₁) : Set (Fin (Fintype.card (Fin (m + 1))))) ⊆
          (↑(Finset.Ici j₀) : Set (Fin (Fintype.card (Fin (m + 1)))))ᶜ := by
        intro p hp
        simp only [Finset.coe_Iic, Set.mem_Iic, Set.mem_compl_iff, Finset.coe_Ici,
          Set.mem_Ici] at hp ⊢
        exact not_le.mpr (hp.trans_lt hr₁j₀)
      have hv_orth : v ∈ (bA.spanIndices ↑(Finset.Ici j₀))ᗮ := by
        rw [bA.orthogonal_spanIndices]
        exact bA.spanIndices_mono hsub hv
      exact (Submodule.mem_orthogonal _ v).mp hv_orth x hxU
    let ι := toEuclideanIsometry V hV
    have hrange_eq : LinearMap.range V.toEuclideanLin = (ℂ ∙ x)ᗮ := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have hinner_sum : ⟪V.toEuclideanLin w, x⟫_ℂ =
            ∑ i : Fin (m + 1), ∑ t : Fin m, star (w.ofLp t) * (star (V i t) * x.ofLp i) := by
          simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
            RCLike.star_def, map_sum, map_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          ring
        rw [hinner_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum, hVx, mul_zero, Finset.sum_const_zero]
      · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
        have hdimE : Fact (Module.finrank ℂ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
        have h1 : Module.finrank ℂ (ℂ ∙ x)ᗮ = m :=
          Submodule.finrank_orthogonal_span_singleton (n := m) hx0
        have h2 : Module.finrank ℂ (LinearMap.range V.toEuclideanLin) = m := by
          rw [LinearMap.range_eq_map, ← (Submodule.equivMapOfInjective V.toEuclideanLin
            ι.injective ⊤).finrank_eq, finrank_top, finrank_euclideanSpace_fin]
        omega
    have hM_range : M ≤ LinearMap.range V.toEuclideanLin := by
      rw [hrange_eq]
      intro v hv
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hM_ortho v hv
    let M' : Submodule ℂ F := M.comap V.toEuclideanLin
    have hM'_dim : Module.finrank ℂ M' = r₀.val + 1 := by
      have h := (Submodule.equivMapOfInjective V.toEuclideanLin ι.injective M').finrank_eq
      rw [Submodule.map_comap_eq_self hM_range, hM_dim] at h
      simpa [r₀] using h
    obtain ⟨w, hwM', hw1, hwle⟩ := hB'.exists_unit_vector_re_inner_le_eigenvalue
      finrank_euclideanSpace r₀ M' hM'_dim
    have hVwM : V.toEuclideanLin w ∈ M := Submodule.mem_comap.mp hwM'
    have hVw1 : ‖V.toEuclideanLin w‖ = 1 := by
      change ‖ι w‖ = 1
      rw [ι.norm_map, hw1]
    have hlow := hM_low (V.toEuclideanLin w) hVwM
    rw [hVw1, one_pow, mul_one] at hlow
    have hquad : ⟪(Vᴴ * A * V).toEuclideanLin w, w⟫_ℂ =
        ⟪A.toEuclideanLin (V.toEuclideanLin w), V.toEuclideanLin w⟫_ℂ := by
      rw [hB' w w, hA' (V.toEuclideanLin w) (V.toEuclideanLin w)]
      exact (Matrix.inner_toEuclideanLin_toEuclideanLin V A w).symm
    rw [← hquad] at hlow
    exact hlow.trans hwle

private lemma prefixSum_decSort_eq_sum_card {n m : ℕ} (hm : m ≤ n) (z : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = m ∧
      TauCeti.prefixSum m (TauCeti.decSort z) = ∑ i ∈ S, z i := by
  refine ⟨(Finset.univ.filter fun i : Fin n ↦ i.val < m).map
    (Tuple.sortDesc z).toEmbedding, by simp [Fin.card_filter_val_lt, hm], ?_⟩
  rw [TauCeti.prefixSum_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

private lemma eigenvalues₀_add_majorizes_aux :
    ∀ n : ℕ, ∀ {A B : Matrix (Fin n) (Fin n) ℂ}
      (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ} (hk : k ≤ n)
      {S : Finset (Fin n)}, S.card = k →
      ∑ i ∈ S, (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) +
          hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm)) ≤
        ∑ r : Fin k, (hA.add hB).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hA hB k hk S hS
    rcases Nat.eq_zero_or_pos k with rfl | _
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
      simp
    rcases hk.eq_or_lt with rfl | hkn
    · obtain rfl : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
      have hsumA : ∑ i : Fin k, hA.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) =
          Complex.re A.trace := by
        rw [sum_fin_cast_card, sum_eigenvalues₀_eq_re_trace hA]
      have hrevB : ∑ i : Fin k, hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin k).symm) =
          ∑ i : Fin k, hB.eigenvalues₀ (i.cast (Fintype.card_fin k).symm) :=
        Equiv.sum_comp Fin.revPerm
          (fun i : Fin k ↦ hB.eigenvalues₀ (i.cast (Fintype.card_fin k).symm))
      have hsumB : ∑ i : Fin k, hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin k).symm) =
          Complex.re B.trace := by
        rw [hrevB, sum_fin_cast_card, sum_eigenvalues₀_eq_re_trace hB]
      rw [Finset.sum_add_distrib, hsumA, hsumB, ← Complex.add_re, ← Matrix.trace_add]
      refine le_of_eq ?_
      rw [← sum_eigenvalues₀_eq_re_trace (hA.add hB), ← sum_fin_cast_card]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkm : k ≤ m := by omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), j ∉ S := by
      by_contra! hall
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hS
      omega
    let hA' := isSymmetric_toEuclideanLin_iff.mpr hA
    let hB' := isSymmetric_toEuclideanLin_iff.mpr hB
    let bA := hA'.eigenvectorBasis finrank_euclideanSpace
    let bB := hB'.eigenvectorBasis finrank_euclideanSpace
    let j₀ : Fin (Fintype.card (Fin (m + 1))) := j.cast (Fintype.card_fin (m + 1)).symm
    let j_rev₀ : Fin (Fintype.card (Fin (m + 1))) := j.rev.cast (Fintype.card_fin (m + 1)).symm
    let U := bA.spanIndices ↑(Finset.Ici j₀)
    let W := bB.spanIndices ↑(Finset.Ici j_rev₀)
    have hinf : U ⊓ W ≠ ⊥ := by
      refine Submodule.inf_ne_bot_of_finrank_lt ?_
      rw [bA.finrank_spanIndices, bB.finrank_spanIndices, Fin.card_Ici, Fin.card_Ici,
        finrank_euclideanSpace_fin]
      simp only [j₀, j_rev₀, Fin.val_cast, Fin.val_rev, Fintype.card_fin]
      omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
    let x : EuclideanSpace ℂ (Fin (m + 1)) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hx : ‖x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    obtain ⟨V, hV, hVx⟩ := IsHermitian.exists_isometry_compl x hx
    let A₁ := Vᴴ * A * V
    let B₁ := Vᴴ * B * V
    have hA₁ : A₁.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
    have hB₁ : B₁.IsHermitian := isHermitian_conjTranspose_mul_mul V hB
    have hA_dom : ∀ r : Fin m,
        hA.eigenvalues₀ ((j.succAbove r).cast (Fintype.card_fin (m + 1)).symm) ≤
          hA₁.eigenvalues₀ (r.cast (Fintype.card_fin m).symm) :=
      eigenvalues₀_succAbove_le_compression hA j x hx (U.smul_mem _ hzU) V hV hVx
    have hB_dom : ∀ r : Fin m,
        hB.eigenvalues₀ ((j.succAbove r).rev.cast (Fintype.card_fin (m + 1)).symm) ≤
          hB₁.eigenvalues₀ (r.rev.cast (Fintype.card_fin m).symm) := by
      intro r
      have hrev_eq : (j.succAbove r).rev = j.rev.succAbove r.rev := Fin.rev_succAbove j r
      rw [hrev_eq]
      exact eigenvalues₀_succAbove_le_compression hB j.rev x hx (W.smul_mem _ hzW) V hV hVx r.rev
    let S' : Finset (Fin m) := S.preimage j.succAbove Fin.succAbove_right_injective.injOn
    have hS_sub : ∀ i ∈ S, i ∈ Set.range j.succAbove := fun i hi ↦
      Fin.exists_succAbove_eq (fun hij ↦ hj (hij ▸ hi))
    have hS'card : S'.card = k := by
      rw [Finset.card_preimage, Finset.filter_true_of_mem hS_sub, hS]
    have hsum_pre :
        ∑ i ∈ S, (hA.eigenvalues₀ (i.cast (Fintype.card_fin (m + 1)).symm) +
            hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin (m + 1)).symm)) =
          ∑ r ∈ S', (hA.eigenvalues₀ ((j.succAbove r).cast (Fintype.card_fin (m + 1)).symm) +
            hB.eigenvalues₀ ((j.succAbove r).rev.cast (Fintype.card_fin (m + 1)).symm)) := by
      rw [← Finset.sum_preimage j.succAbove S Fin.succAbove_right_injective.injOn
        (fun i ↦ hA.eigenvalues₀ (i.cast (Fintype.card_fin (m + 1)).symm) +
          hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin (m + 1)).symm))
        (fun x hx hnot ↦ absurd (hS_sub x hx) hnot)]
    have hAB_eq : A₁ + B₁ = Vᴴ * (A + B) * V := by
      simp only [A₁, B₁, Matrix.mul_add, Matrix.add_mul]
    calc
      ∑ i ∈ S, (hA.eigenvalues₀ (i.cast (Fintype.card_fin (m + 1)).symm) +
            hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin (m + 1)).symm))
          = ∑ r ∈ S', (hA.eigenvalues₀ ((j.succAbove r).cast (Fintype.card_fin (m + 1)).symm) +
              hB.eigenvalues₀ ((j.succAbove r).rev.cast (Fintype.card_fin (m + 1)).symm)) :=
              hsum_pre
      _ ≤ ∑ r ∈ S', (hA₁.eigenvalues₀ (r.cast (Fintype.card_fin m).symm) +
              hB₁.eigenvalues₀ (r.rev.cast (Fintype.card_fin m).symm)) :=
              Finset.sum_le_sum fun r _ ↦ add_le_add (hA_dom r) (hB_dom r)
      _ ≤ ∑ t : Fin k, (hA₁.add hB₁).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkm⟩) :=
              ih m (Nat.lt_succ_self m) hA₁ hB₁ hkm hS'card
      _ = ∑ t : Fin k, (isHermitian_conjTranspose_mul_mul V (hA.add hB)).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkm⟩) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [eigenvalues₀_congr hAB_eq (hA₁.add hB₁)
                (isHermitian_conjTranspose_mul_mul V (hA.add hB))]
      _ ≤ ∑ t : Fin k, (hA.add hB).eigenvalues₀
              (Fin.cast (Fintype.card_fin (m + 1)).symm ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              exact ((hA.add hB).interlacing_eigenvalues₀ V hV
                ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkm⟩).2

/-- **Horn–Lidskii majorization theorem:** for complex Hermitian `n × n` matrices `A` and `B`,
the decreasing eigenvalues of `A + B` majorize `fun i ↦ hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev`.
-/
theorem IsHermitian.eigenvalues₀_add_majorizes {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.MajorizedBy (fun i ↦ hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev)
      (hA.add hB).eigenvalues₀ := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k,
      ← TauCeti.prefixSum_min k (TauCeti.decSort (hA.add hB).eigenvalues₀)]
    set m := min k (Fintype.card (Fin n))
    have hm : m ≤ Fintype.card (Fin n) := min_le_right k _
    have hmn : m ≤ n := hm.trans_eq (Fintype.card_fin n)
    obtain ⟨S₀, hS₀card, hps⟩ := prefixSum_decSort_eq_sum_card hm
      (fun i ↦ hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev)
    rw [hps, TauCeti.decSort_eq_self_of_antitone (hA.add hB).eigenvalues₀_antitone]
    let S : Finset (Fin n) := S₀.map ⟨Fin.cast (Fintype.card_fin n), Fin.cast_injective _⟩
    have hScard : S.card = m := by rw [Finset.card_map, hS₀card]
    have hsumS : ∑ i ∈ S₀, (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) =
        ∑ i ∈ S, (hA.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) +
          hB.eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm)) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk]
      have h1 : (i.cast (Fintype.card_fin n)).cast (Fintype.card_fin n).symm = i := Fin.ext rfl
      have h2 : (i.cast (Fintype.card_fin n)).rev.cast (Fintype.card_fin n).symm = i.rev :=
        Fin.ext (by simp)
      rw [h1, h2]
    have hps_ab : TauCeti.prefixSum m (hA.add hB).eigenvalues₀ =
        ∑ r : Fin m, (hA.add hB).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmn⟩) := by
      rw [TauCeti.prefixSum_def]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨Fin.cast (Fintype.card_fin n).symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsumS, hps_ab]
    exact eigenvalues₀_add_majorizes_aux n hA hB hmn hScard
  · have hrev : ∑ i : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ i.rev =
        ∑ i : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ i :=
      Equiv.sum_comp Fin.revPerm hB.eigenvalues₀
    rw [Finset.sum_add_distrib, hrev, hA.sum_eigenvalues₀_eq_re_trace,
      hB.sum_eigenvalues₀_eq_re_trace, ← map_add, ← Matrix.trace_add,
      ← (hA.add hB).sum_eigenvalues₀_eq_re_trace]

end Matrix
