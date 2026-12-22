module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trace-Norm Continuity of von Neumann Entropy (Audenaert–Fannes Inequality)

This module establishes the Lidskii–Wielandt $\ell^1$ spectral perturbation bound for Hermitian
matrices, the classical Audenaert–Fannes continuity inequality for Shannon entropy on finite
probability distributions, and the sharp Audenaert–Fannes trace-distance continuity bound for the
von Neumann entropy of finite-dimensional quantum density matrices.

## Main declarations

- `Matrix.IsHermitian.sum_abs_eigenvalues₀_sub_le_nuclear`: Lidskii–Wielandt bound comparing the
  $\ell^1$ distance of sorted eigenvalues of two Hermitian matrices to the nuclear norm of their
  difference.
- `Real.sum_abs_negMulLog_sub_le_audenaertFannes`: classical Audenaert–Fannes inequality for
  Shannon entropy with respect to total variation distance.
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_audenaertFannes`: quantum Audenaert–Fannes
  inequality bounding `|S(ρ) - S(σ)|` in terms of the trace distance
  `T = (1 / 2) * ‖ρ - σ‖₁`.
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_of_traceDist_le`: monotone form of the
  quantum Audenaert–Fannes bound for any trace-distance upper bound `T ≤ T₀ ≤ 1 - 1 / d`.

## References

* Rabsan Galib Ahmed, Graeme Smith, *No cardinality bound for squashed entanglement*,
  arXiv:2609.14031 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

section LidskiiWielandt

namespace Matrix

open scoped ComplexOrder MatrixOrder

private lemma posSemidef_cfc_of_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (cfc f A).PosSemidef :=
  nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ hf x)

private lemma sum_eigenvalues₀_eq_re_trace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues₀ i = RCLike.re A.trace := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  rw [← Equiv.sum_comp e hA.eigenvalues]
  exact Finset.sum_congr rfl fun i _ ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm

/-- **Lidskii–Wielandt spectral perturbation bound**: for any two Hermitian matrices `A` and `B`,
the $\ell^1$ distance between their decreasingly ordered real eigenvalue lists is bounded above by
the nuclear norm (trace norm) of `A - B`. -/
theorem IsHermitian.sum_abs_eigenvalues₀_sub_le_nuclear
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (A - B)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : IsEmpty (Fin (Fintype.card n)) := Fin.isEmpty_iff.mpr Fintype.card_eq_zero
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact apply_nonneg
      (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
      (toEuclideanLin (A - B))
  · set D : Matrix n n 𝕜 := A - B
    have hD : D.IsHermitian := hA.sub hB
    let posPart : ℝ → ℝ := fun x ↦ max x 0
    let negPart : ℝ → ℝ := fun x ↦ max (-x) 0
    set Cpos : Matrix n n 𝕜 := cfc posPart D
    set Cneg : Matrix n n 𝕜 := cfc negPart D
    have hCpos_psd : Cpos.PosSemidef := posSemidef_cfc_of_nonneg fun x ↦ le_max_right x 0
    have hCneg_psd : Cneg.PosSemidef := posSemidef_cfc_of_nonneg fun x ↦ le_max_right (-x) 0
    have hCneg : Cneg.IsHermitian := hCneg_psd.isHermitian
    have hD_spec : ContinuousOn posPart (spectrum ℝ D) := D.finite_real_spectrum.continuousOn _
    have hD_spec' : ContinuousOn negPart (spectrum ℝ D) :=
      D.finite_real_spectrum.continuousOn _
    have hC_sub : Cpos - Cneg = D := by
      rw [← _root_.cfc_sub posPart negPart D hD_spec hD_spec']
      have hfun : (fun x : ℝ ↦ posPart x - negPart x) = fun x : ℝ ↦ x := by
        ext x; dsimp only [posPart, negPart]; rcases le_total x 0 with hx | hx <;> simp [hx]
      rw [hfun, cfc_id' ℝ D hD.isSelfAdjoint]
    have hC_add : Cpos + Cneg = cfc (abs : ℝ → ℝ) D := by
      rw [← _root_.cfc_add (a := D) posPart negPart hD_spec hD_spec']
      have hfun : (fun x : ℝ ↦ posPart x + negPart x) = abs :=
        funext fun x ↦ max_zero_add_max_neg_zero_eq_abs_self x
      rw [hfun]
    set M : Matrix n n 𝕜 := A + Cneg
    have hMA : M.IsHermitian := hA.add hCneg
    have hMB_eq : B + Cpos = M := by
      calc B + Cpos = B + (D + Cneg) := by rw [← hC_sub, sub_add_cancel]
        _ = (B + (A - B)) + Cneg := by simp only [D, add_assoc]
        _ = A + Cneg := by rw [add_sub_cancel]
    have hMB : (B + Cpos).IsHermitian := hB.add hCpos_psd.isHermitian
    have heig_congr : ∀ {X Y : Matrix n n 𝕜}, X = Y →
        ∀ (hX : X.IsHermitian) (hY : Y.IsHermitian) (i : Fin (Fintype.card n)),
          hX.eigenvalues₀ i = hY.eigenvalues₀ i := by
      intro X Y hXY hX hY i
      cases hXY
      rfl
    let j : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    have hleA (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hMA.eigenvalues₀ i := by
      have hj : (i : ℕ) + Fintype.card n ≤ (i : ℕ) + (j : ℕ) + 1 := by
        dsimp only [j]; have hcard : 0 < Fintype.card n := Fintype.card_pos; omega
      have hW := hA.le_eigenvalues₀_add hCneg hj
      linarith [hCneg_psd.eigenvalues₀_nonneg j]
    have hleB (i : Fin (Fintype.card n)) : hB.eigenvalues₀ i ≤ hMA.eigenvalues₀ i := by
      have hj : (i : ℕ) + Fintype.card n ≤ (i : ℕ) + (j : ℕ) + 1 := by
        dsimp only [j]; have hcard : 0 < Fintype.card n := Fintype.card_pos; omega
      have hW := hB.le_eigenvalues₀_add hCpos_psd.isHermitian hj
      have heq := heig_congr hMB_eq hMB hMA i
      linarith [hCpos_psd.eigenvalues₀_nonneg j, heq]
    have hterm (i : Fin (Fintype.card n)) :
        |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤
          2 * hMA.eigenvalues₀ i - hA.eigenvalues₀ i - hB.eigenvalues₀ i :=
      abs_sub_le_iff.mpr ⟨by linarith [hleA i, hleB i], by linarith [hleA i, hleB i]⟩
    have htr : RCLike.re (Cpos + Cneg).trace =
        2 * RCLike.re M.trace - RCLike.re A.trace - RCLike.re B.trace := by
      have hmat : Cpos + Cneg = (M - A) + (M - B) := by
        have h1 : M - A = Cneg := by simp [M]
        have h2 : M - B = Cpos := by rw [← hMB_eq]; simp
        rw [h1, h2, add_comm]
      rw [hmat, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub]
      ring
    calc ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i|
        ≤ ∑ i, (2 * hMA.eigenvalues₀ i - hA.eigenvalues₀ i - hB.eigenvalues₀ i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * (∑ i, hMA.eigenvalues₀ i) - (∑ i, hA.eigenvalues₀ i) - (∑ i, hB.eigenvalues₀ i) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * RCLike.re M.trace - RCLike.re A.trace - RCLike.re B.trace := by
          rw [sum_eigenvalues₀_eq_re_trace hMA, sum_eigenvalues₀_eq_re_trace hA,
            sum_eigenvalues₀_eq_re_trace hB]
      _ = RCLike.re (Cpos + Cneg).trace := htr.symm
      _ = TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
            (toEuclideanLin (A - B)) := by
          rw [hC_add, ← nuclear_toEuclideanLin_of_isHermitian hD]

end Matrix

end LidskiiWielandt

section ClassicalAudenaertFannes

namespace Real

private lemma negMulLog_add_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    negMulLog (x + a) - negMulLog x ≤ negMulLog a := by
  rcases eq_or_ne (x + a) 0 with h0 | hne
  · have hx0 : x = 0 := by linarith
    have ha0 : a = 0 := by linarith
    simp [hx0, ha0]
  · have hs : 0 < x + a := lt_of_le_of_ne (add_nonneg hx ha) (Ne.symm hne)
    set s : ℝ := x + a
    have h1 := concaveOn_negMulLog.2 hs.le (le_refl (0 : ℝ))
      (div_nonneg hx hs.le) (div_nonneg ha hs.le) (by field_simp; ring)
    have h2 := concaveOn_negMulLog.2 hs.le (le_refl (0 : ℝ))
      (div_nonneg ha hs.le) (div_nonneg hx hs.le) (by field_simp; ring)
    have hc1 : (x / s) • s + (a / s) • (0 : ℝ) = x := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
    have hc2 : (a / s) • s + (x / s) • (0 : ℝ) = a := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
    rw [hc1, negMulLog_zero, smul_zero, add_zero, smul_eq_mul] at h1
    rw [hc2, negMulLog_zero, smul_zero, add_zero, smul_eq_mul] at h2
    have hsum : (x / s) * negMulLog s + (a / s) * negMulLog s = negMulLog s := by
      field_simp; ring
    linarith

private lemma negMulLog_sub_negMulLog_add_mono {x y b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hb : 0 ≤ b) :
    negMulLog x - negMulLog (x + b) ≤ negMulLog y - negMulLog (y + b) := by
  rcases eq_or_ne x y with rfl | hne_xy
  · exact le_rfl
  rcases eq_or_ne b 0 with rfl | hne_b
  · simp
  have hlt_xy : x < y := lt_of_le_of_ne hxy hne_xy
  have hlt_b : 0 < b := lt_of_le_of_ne hb (Ne.symm hne_b)
  set L : ℝ := (y + b) - x
  have hL : 0 < L := by linarith
  have hyb : 0 ≤ y + b := by linarith
  have h1 := concaveOn_negMulLog.2 hx hyb
    (div_nonneg (sub_nonneg.mpr hxy) hL.le) (div_nonneg hb hL.le) (by field_simp; ring)
  have h2 := concaveOn_negMulLog.2 hx hyb
    (div_nonneg hb hL.le) (div_nonneg (sub_nonneg.mpr hxy) hL.le) (by field_simp; ring)
  have hc1 : ((y - x) / L) • x + (b / L) • (y + b) = x + b := by
    simp only [smul_eq_mul]; field_simp; ring
  have hc2 : (b / L) • x + ((y - x) / L) • (y + b) = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hc1, smul_eq_mul, smul_eq_mul] at h1
  rw [hc2, smul_eq_mul, smul_eq_mul] at h2
  have hsum1 : ((y - x) / L) * negMulLog x + (b / L) * negMulLog x = negMulLog x := by
    field_simp; ring
  have hsum2 : (b / L) * negMulLog (y + b) + ((y - x) / L) * negMulLog (y + b) =
      negMulLog (y + b) := by
    field_simp; ring
  linarith

private lemma sum_negMulLog_sub_add_le {ι : Type*} (s : Finset ι) {m b : ι → ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, (negMulLog (m i) - negMulLog (m i + b i)) ≤
      negMulLog (∑ i ∈ s, m i) - negMulLog (∑ i ∈ s, m i + ∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      have hm_i : 0 ≤ m i := hm i (Finset.mem_insert_self i s)
      have hb_i : 0 ≤ b i := hb i (Finset.mem_insert_self i s)
      have hm_s : 0 ≤ ∑ j ∈ s, m j :=
        Finset.sum_nonneg fun j hj ↦ hm j (Finset.mem_insert_of_mem hj)
      have hb_s : 0 ≤ ∑ j ∈ s, b j :=
        Finset.sum_nonneg fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
      have ih' := ih (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      have h1 := negMulLog_sub_negMulLog_add_mono hm_i (le_add_of_nonneg_right hm_s) hb_i
      have h2 := negMulLog_sub_negMulLog_add_mono hm_s
        (by linarith : ∑ j ∈ s, m j ≤ m i + ∑ j ∈ s, m j + b i) hb_s
      rw [← add_assoc]
      linarith

private lemma sum_negMulLog_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, negMulLog (a i) ≤
      (∑ i ∈ s, a i) * log s.card + negMulLog (∑ i ∈ s, a i) := by
  set c : ℝ := (s.card : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr hs.card_pos
  set t : ℝ := ∑ i ∈ s, a i
  have hj := concaveOn_negMulLog.le_map_sum (w := fun _ ↦ c⁻¹) (p := a)
    (fun _ _ ↦ inv_nonneg.mpr hc.le)
    (by simp [c, hc.ne']) (fun i hi ↦ ha i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul : ∑ i ∈ s, negMulLog (a i) ≤ c * negMulLog (c⁻¹ * t) := by
    have h := mul_le_mul_of_nonneg_left hj hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
  have hprod : negMulLog t = (c⁻¹ * t) * negMulLog c + c * negMulLog (c⁻¹ * t) := by
    rw [← negMulLog_mul c (c⁻¹ * t), mul_inv_cancel_left₀ hc.ne' t]
  have hterm : (c⁻¹ * t) * negMulLog c = -(t * log c) := by
    rw [negMulLog_def]; field_simp [hc.ne']
  linarith

private noncomputable def afBound (d : ℕ) (x : ℝ) : ℝ :=
  x * log (d - 1) + negMulLog x + negMulLog (1 - x)

private lemma afBound_at_one_sub_inv {d : ℕ} (hd : 2 ≤ d) :
    afBound d (1 - 1 / (d : ℝ)) = log d := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hsub : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
  have hsub1 : 1 - (1 - 1 / (d : ℝ)) = (d : ℝ)⁻¹ := by ring
  dsimp only [afBound, negMulLog]
  rw [hsub1, hsub, log_div hd1_ne hd_ne, log_inv]
  field_simp; ring

private lemma monotoneOn_afBound {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (afBound d) (Set.Icc 0 (1 - 1 / (d : ℝ))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - 1 / (d : ℝ))) ?_ ?_ ?_
  · change ContinuousOn (fun x : ℝ ↦ x * log (d - 1) + negMulLog x + negMulLog (1 - x)) _
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by
      have hlt : 1 - 1 / (d : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr (by linarith))
      linarith [hx.2]
    exact (((differentiableAt_id.mul_const _).add (differentiableAt_negMulLog hx0)).add
      ((differentiableAt_negMulLog hx1).comp x (differentiableAt_id.const_sub 1))
      ).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    have hx_pos : 0 < x := hx.1
    have hx1_pos : 0 < 1 - x := by
      have hlt : 1 - 1 / (d : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hd_pos)
      linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y * log (d - 1)) (log (d - 1)) x := by
      simpa using (hasDerivAt_id x).mul_const (log (d - 1))
    have hd2' : HasDerivAt negMulLog (-log x - 1) x := hasDerivAt_negMulLog hx_pos.ne'
    have hd3 : HasDerivAt (fun y : ℝ ↦ negMulLog (1 - y)) ((-log (1 - x) - 1) * -1) x :=
      (hasDerivAt_negMulLog hx1_pos.ne').comp x ((hasDerivAt_id x).const_sub 1)
    have hderiv : deriv (afBound d) x = log (d - 1) + log (1 - x) - log x := by
      have h : HasDerivAt (afBound d) (log (d - 1) + (-log x - 1) + (-log (1 - x) - 1) * -1) x :=
        (hd1.add hd2').add hd3
      rw [h.deriv]
      ring
    rw [hderiv, sub_nonneg, ← log_mul hd1_pos.ne' hx1_pos.ne']
    refine log_le_log hx_pos ?_
    have hdx : (d : ℝ) * x ≤ (d : ℝ) - 1 := by
      have h1 := mul_le_mul_of_nonneg_left hx.2.le hd_pos.le
      have h2 : (d : ℝ) * (1 - 1 / (d : ℝ)) = (d : ℝ) - 1 := by field_simp
      linarith
    nlinarith

private lemma sum_negMulLog_sub_le_audenaertFannes_oneSide {d : ℕ} (hd : 2 ≤ d)
    {p q : Fin d → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    ∑ i, negMulLog (p i) - ∑ i, negMulLog (q i) ≤
      afBound d (min ((1 / 2 : ℝ) * ∑ i, |p i - q i|) (1 - 1 / (d : ℝ))) := by
  classical
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hent_le (r : Fin d → ℝ) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∑ i, r i = 1) :
      ∑ i, negMulLog (r i) ≤ log d := by
    have h := sum_negMulLog_le hne_univ fun i _ ↦ hr₀ i
    simpa [hr₁] using h
  have hent_nonneg (r : Fin d → ℝ) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∑ i, r i = 1) :
      0 ≤ ∑ i, negMulLog (r i) :=
    Finset.sum_nonneg fun i _ ↦ negMulLog_nonneg (hr₀ i)
      (hr₁ ▸ Finset.single_le_sum (fun j _ ↦ hr₀ j) (Finset.mem_univ i))
  set t : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
  rcases lt_or_ge (1 - 1 / (d : ℝ)) t with ht_gt | ht_le
  · rw [min_eq_right ht_gt.le, afBound_at_one_sub_inv hd]
    linarith [hent_le p hp₀ hp₁, hent_nonneg q hq₀ hq₁]
  · rw [min_eq_left ht_le]
    let m : Fin d → ℝ := fun i ↦ min (p i) (q i)
    let a : Fin d → ℝ := fun i ↦ p i - m i
    let b : Fin d → ℝ := fun i ↦ q i - m i
    have hm₀ (i : Fin d) : 0 ≤ m i := le_min (hp₀ i) (hq₀ i)
    have ha₀ (i : Fin d) : 0 ≤ a i := sub_nonneg.mpr (min_le_left _ _)
    have hb₀ (i : Fin d) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
    have hab_abs (i : Fin d) : a i + b i = |p i - q i| := by
      dsimp only [a, b, m]
      rcases le_total (p i) (q i) with hij | hij
      · rw [min_eq_left hij, abs_of_nonpos (sub_nonpos.mpr hij)]; ring
      · rw [min_eq_right hij, abs_of_nonneg (sub_nonneg.mpr hij)]; ring
    have ha_sum : ∑ i, a i = t := by
      have hsub : ∑ i, a i - ∑ i, b i = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : (fun i ↦ a i - b i) = fun i ↦ p i - q i := funext fun i ↦ by
          dsimp only [a, b]; ring
        rw [hpt, Finset.sum_sub_distrib, hp₁, hq₁, sub_self]
      have hadd : ∑ i, a i + ∑ i, b i = 2 * t := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hab_abs]
        dsimp only [t]; ring
      linarith
    have hb_sum : ∑ i, b i = t := by
      have hadd : ∑ i, a i + ∑ i, b i = 2 * t := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hab_abs]
        dsimp only [t]; ring
      linarith
    have hm_sum : ∑ i, m i = 1 - t := by
      have hpt : (fun i ↦ m i) = fun i ↦ p i - a i := funext fun i ↦ by
        dsimp only [a]; ring
      rw [hpt, Finset.sum_sub_distrib, hp₁, ha_sum]
    let S : Finset (Fin d) := Finset.univ.filter fun i ↦ q i < p i
    have ha_S : ∑ i ∈ S, a i = t := by
      rw [← ha_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      have hle : p i ≤ q i := not_lt.mp (by simpa [S] using hiS)
      simp [a, m, hle]
    have hb_Sc : ∑ i ∈ Sᶜ, b i = t := by
      rw [← hb_sum]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiSc ↦ ?_
      have hlt : q i < p i := by simpa [S] using hiSc
      simp [b, m, hlt.le]
    have hsplit : ∑ i, negMulLog (p i) - ∑ i, negMulLog (q i) =
        (∑ i ∈ S, (negMulLog (m i + a i) - negMulLog (m i))) +
          (∑ i ∈ Sᶜ, (negMulLog (m i) - negMulLog (m i + b i))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : q i < p i := (Finset.mem_filter.mp hi).2
        have hm_eq : m i = q i := min_eq_right hlt.le
        have hma_eq : m i + a i = p i := by dsimp only [a]; ring
        rw [hma_eq, hm_eq]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : p i ≤ q i := not_lt.mp (by simpa [S] using hi)
        have hm_eq : m i = p i := min_eq_left hle
        have hmb_eq : m i + b i = q i := by dsimp only [b]; ring
        rw [hmb_eq, hm_eq]
    have hS_sum : ∑ i ∈ S, (negMulLog (m i + a i) - negMulLog (m i)) ≤
        t * log (d - 1) + negMulLog t := by
      rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
      · have ht0 : t = 0 := by rw [← ha_S, hS_empty, Finset.sum_empty]
        simp [hS_empty, ht0]
      · have h1 : ∑ i ∈ S, (negMulLog (m i + a i) - negMulLog (m i)) ≤
            ∑ i ∈ S, negMulLog (a i) :=
          Finset.sum_le_sum fun i _ ↦ negMulLog_add_le (hm₀ i) (ha₀ i)
        have h2 := (sum_negMulLog_le hS_ne fun i _ ↦ ha₀ i).trans_eq (by rw [ha_S])
        have hS_ne_univ : S ≠ Finset.univ := fun hSu ↦ by
          have hlt := Finset.sum_lt_sum_of_nonempty hne_univ fun i hi ↦ by
            have himem : i ∈ S := hSu ▸ hi
            exact (Finset.mem_filter.mp himem).2
          linarith
        have hS_lt : S.card < d := by
          have hss : S ⊂ Finset.univ := ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS_ne_univ⟩
          simpa using Finset.card_lt_card hss
        have hS_card_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
        have hS_card_le : (S.card : ℝ) ≤ (d : ℝ) - 1 := by
          have hle_nat : S.card ≤ d - 1 := Nat.le_pred_of_lt hS_lt
          have hle_cast : (S.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at hle_cast
        have ht0 : 0 ≤ t := by rw [← ha_S]; exact Finset.sum_nonneg fun i _ ↦ ha₀ i
        have hlog : t * log S.card ≤ t * log (d - 1) :=
          mul_le_mul_of_nonneg_left (log_le_log hS_card_pos hS_card_le) ht0
        linarith
    have hSc_sum : ∑ i ∈ Sᶜ, (negMulLog (m i) - negMulLog (m i + b i)) ≤ negMulLog (1 - t) := by
      have h1 := sum_negMulLog_sub_add_le Sᶜ (fun i _ ↦ hm₀ i) (fun i _ ↦ hb₀ i)
      rw [hb_Sc] at h1
      set Mrest : ℝ := ∑ i ∈ Sᶜ, m i
      have hM0 : 0 ≤ Mrest := Finset.sum_nonneg fun i _ ↦ hm₀ i
      have hM_le : Mrest ≤ 1 - t := by
        rw [← hm_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hm₀ i
      have ht0 : 0 ≤ t := by rw [← ha_sum]; exact Finset.sum_nonneg fun i _ ↦ ha₀ i
      have h2 := negMulLog_sub_negMulLog_add_mono hM0 hM_le ht0
      have h3 : (1 - t) + t = 1 := by ring
      rw [h3, negMulLog_one, sub_zero] at h2
      exact h1.trans h2
    dsimp only [afBound]
    linarith

/-- **Classical Audenaert–Fannes inequality**: for any two probability distributions `p, q` on
`Fin d` (`d ≥ 2`), the total variation distance `t = (1 / 2) * ∑ i, |p i - q i|` satisfies `t ≤ 1`
and `|H(p) - H(q)| ≤ t' * log (d - 1) + η(t') + η(1 - t')` where `t' = min t (1 - 1 / d)` and
`η(x) = -x log x`. -/
theorem sum_abs_negMulLog_sub_le_audenaertFannes {d : ℕ} (hd : 2 ≤ d) {p q : Fin d → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let t : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
    let t' : ℝ := min t (1 - 1 / (d : ℝ))
    t ≤ 1 ∧ |∑ i, Real.negMulLog (p i) - ∑ i, Real.negMulLog (q i)| ≤
      t' * Real.log (d - 1) + Real.negMulLog t' + Real.negMulLog (1 - t') := by
  intro t t'
  have ht1 : t ≤ 1 := by
    have hsum : ∑ i, |p i - q i| ≤ 2 := by
      calc ∑ i, |p i - q i|
          ≤ ∑ i, (p i + q i) := Finset.sum_le_sum fun i _ ↦
            (abs_sub (p i) (q i)).trans_eq (by rw [abs_of_nonneg (hp₀ i), abs_of_nonneg (hq₀ i)])
        _ = ∑ i, p i + ∑ i, q i := Finset.sum_add_distrib
        _ = 2 := by rw [hp₁, hq₁]; norm_num
    dsimp only [t]
    linarith
  refine ⟨ht1, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact sum_negMulLog_sub_le_audenaertFannes_oneSide hd hp₀ hq₀ hp₁ hq₁
  · have hsym : (1 / 2 : ℝ) * ∑ i, |q i - p i| = t := by
      dsimp only [t]
      simp_rw [abs_sub_comm]
    have hqp := sum_negMulLog_sub_le_audenaertFannes_oneSide hd hq₀ hp₀ hq₁ hp₁
    dsimp only [afBound] at hqp
    simpa only [hsym] using hqp

end Real

end ClassicalAudenaertFannes

section QuantumAudenaertFannes

namespace Matrix

open scoped ComplexOrder MatrixOrder

private lemma sum_negMulLog_eigenvalues₀_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ i, Real.negMulLog (hA.eigenvalues₀ i) = A.vonNeumannEntropy := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.vonNeumannEntropy_eq_sum_negMulLog,
    ← Equiv.sum_comp e (fun i ↦ Real.negMulLog (hA.eigenvalues i))]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg Real.negMulLog (hA.eigenvalues_apply_equivOfCardEq i).symm

private lemma nuclear_toEuclideanLin_of_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin ρ) =
      RCLike.re ρ.trace := by
  have hcongr : cfc (abs : ℝ → ℝ) ρ = ρ := by
    rw [cfc_congr (f := (abs : ℝ → ℝ)) (g := fun x : ℝ ↦ x)
        fun x hx ↦ abs_of_nonneg (spectrum_nonneg_of_nonneg hρ.nonneg hx),
      cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
  rw [nuclear_toEuclideanLin_of_isHermitian hρ.isHermitian, hcongr]

/-- **Quantum Audenaert–Fannes inequality**: for any two density matrices `ρ` and `σ` on a finite
index type `n` with `1 < Fintype.card n`, the trace distance
`T = (1 / 2) * nuclear (toEuclideanLin (ρ - σ))` satisfies `T ≤ 1` and
`|S(ρ) - S(σ)| ≤ T' * log (card n - 1) + η(T') + η(1 - T')` where `T' = min T (1 - 1 / card n)`
and `η(x) = -x log x`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_le_audenaertFannes
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (hn : 1 < Fintype.card n)
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    let T : ℝ := (1 / 2 : ℝ) *
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (ρ - σ))
    let T' : ℝ := min T (1 - 1 / (Fintype.card n : ℝ))
    T ≤ 1 ∧ |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      T' * Real.log (Fintype.card n - 1) + Real.negMulLog T' + Real.negMulLog (1 - T') := by
  intro T T'
  let N := TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
  have hT_nonneg : 0 ≤ T := mul_nonneg (by norm_num) (apply_nonneg N _)
  have hT_le_one : T ≤ 1 := by
    have htri : N (toEuclideanLin (ρ - σ)) ≤
        N (toEuclideanLin ρ) + N (toEuclideanLin σ) := by
      rw [map_sub]
      exact map_sub_le_add N (toEuclideanLin ρ) (toEuclideanLin σ)
    have hNρ : N (toEuclideanLin ρ) = 1 := by
      rw [nuclear_toEuclideanLin_of_posSemidef hρ.posSemidef, hρ.re_trace]
    have hNσ : N (toEuclideanLin σ) = 1 := by
      rw [nuclear_toEuclideanLin_of_posSemidef hσ.posSemidef, hσ.re_trace]
    dsimp only [T]
    linarith
  let p : Fin (Fintype.card n) → ℝ := hρ.isHermitian.eigenvalues₀
  let q : Fin (Fintype.card n) → ℝ := hσ.isHermitian.eigenvalues₀
  have hp₀ : ∀ i, 0 ≤ p i := hρ.posSemidef.eigenvalues₀_nonneg
  have hq₀ : ∀ i, 0 ≤ q i := hσ.posSemidef.eigenvalues₀_nonneg
  have hp₁ : ∑ i, p i = 1 := by
    rw [Matrix.sum_eigenvalues₀_eq_re_trace hρ.isHermitian, hρ.re_trace]
  have hq₁ : ∑ i, q i = 1 := by
    rw [Matrix.sum_eigenvalues₀_eq_re_trace hσ.isHermitian, hσ.re_trace]
  have hcl := Real.sum_abs_negMulLog_sub_le_audenaertFannes (hd := hn) hp₀ hq₀ hp₁ hq₁
  set t : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
  set t' : ℝ := min t (1 - 1 / (Fintype.card n : ℝ))
  have ht_nonneg : 0 ≤ t :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have ht_le_T : t ≤ T := by
    have hW := hρ.isHermitian.sum_abs_eigenvalues₀_sub_le_nuclear hσ.isHermitian
    dsimp only [t, T, p, q]
    linarith
  have ht'_le_T' : t' ≤ T' := min_le_min_right _ ht_le_T
  have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card n : ℝ)) :=
    ⟨le_min ht_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast (by omega : 1 ≤ Fintype.card n)) (by positivity))), min_le_right _ _⟩
  have hT'_mem : T' ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card n : ℝ)) :=
    ⟨le_min hT_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast (by omega : 1 ≤ Fintype.card n)) (by positivity))), min_le_right _ _⟩
  have hmono := (Real.monotoneOn_afBound hn) ht'_mem hT'_mem ht'_le_T'
  have hent_eq : |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| =
      |∑ i, Real.negMulLog (p i) - ∑ i, Real.negMulLog (q i)| := by
    rw [Matrix.sum_negMulLog_eigenvalues₀_eq hρ.isHermitian,
      Matrix.sum_negMulLog_eigenvalues₀_eq hσ.isHermitian]
  refine ⟨hT_le_one, ?_⟩
  rw [hent_eq]
  exact hcl.2.trans hmono

/-- **Monotone trace-distance form of the quantum Audenaert–Fannes inequality**: if `ρ` and `σ` are
density matrices on `n` (`1 < Fintype.card n`) with trace distance at most `T₀ ≤ 1 - 1 / card n`,
then `|S(ρ) - S(σ)| ≤ T₀ * log (card n - 1) + η(T₀) + η(1 - T₀)`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_le_of_traceDist_le
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (hn : 1 < Fintype.card n)
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {T₀ : ℝ}
    (hT : (1 / 2 : ℝ) *
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
        (toEuclideanLin (ρ - σ)) ≤ T₀)
    (hT₀ : T₀ ≤ 1 - 1 / (Fintype.card n : ℝ)) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      T₀ * Real.log (Fintype.card n - 1) + Real.negMulLog T₀ + Real.negMulLog (1 - T₀) := by
  set T : ℝ := (1 / 2 : ℝ) *
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)
      (toEuclideanLin (ρ - σ))
  have hAF := hρ.abs_vonNeumannEntropy_sub_le_audenaertFannes hn hσ
  have hT_nonneg : 0 ≤ T := mul_nonneg (by norm_num)
    (apply_nonneg
      (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
      (toEuclideanLin (ρ - σ)))
  have hT_le : T ≤ 1 - 1 / (Fintype.card n : ℝ) := hT.trans hT₀
  have hmin : min T (1 - 1 / (Fintype.card n : ℝ)) = T := min_eq_left hT_le
  have hbound : |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤ Real.afBound (Fintype.card n) T := by
    change |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      T * Real.log (Fintype.card n - 1) + Real.negMulLog T + Real.negMulLog (1 - T)
    rw [← hmin]
    exact hAF.2
  have hmono := (Real.monotoneOn_afBound hn) ⟨hT_nonneg, hT_le⟩ ⟨hT_nonneg.trans hT, hT₀⟩ hT
  exact hbound.trans hmono

end Matrix

end QuantumAudenaertFannes
