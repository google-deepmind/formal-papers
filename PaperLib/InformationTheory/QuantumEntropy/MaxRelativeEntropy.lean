module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Max-Relative Entropy and Primal–Dual SDP Duality

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the quantum max-relative entropy
`D_max(P ‖ Q) = inf {λ ∈ ℝ : 2^λ • Q - P ⪰ 0}` (Datta 2009), its support/kernel finiteness
characterization, Loewner monotonicity, positive-scalar scaling, isometric invariance, and
data-processing inequality under completely positive Kraus maps, together with the associated
primal–dual semidefinite program (SDP) strong duality, primal and dual attainment, and exact
identification with `c * 2^{-D_max(P ‖ Q)}`.

## Main declarations

- `Matrix.maxRelativeEntropy`, `Matrix.maxRelativeEntropy_def`,
  `Matrix.invTwoPowMaxRelativeEntropy`, `Matrix.invTwoPowMaxRelativeEntropy_def`,
  `Matrix.sdpDualVal`, `Matrix.sdpDualVal_def`, `Matrix.sdpDualVal_zero_right`,
  `Matrix.sdpPrimalVal`, `Matrix.sdpPrimalVal_def`, `Matrix.PosSemidef.sdpPrimalVal_zero_right`.
- `Matrix.invTwoPowMaxRelativeEntropy_nonneg`,
  `Matrix.invTwoPowMaxRelativeEntropy_eq_of_eq_coe`,
  `Matrix.invTwoPowMaxRelativeEntropy_eq_one_div_of_eq_coe`,
  `Matrix.invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top`,
  `Matrix.invTwoPowMaxRelativeEntropy_eq_zero_of_eq_bot`.
- `Matrix.PosSemidef.maxRelativeEntropy_le_of_le`,
  `Matrix.PosSemidef.maxRelativeEntropy_le_coe_iff`,
  `Matrix.PosSemidef.maxRelativeEntropy_anti_right`,
  `Matrix.PosSemidef.maxRelativeEntropy_mono_left`,
  `Matrix.maxRelativeEntropy_conj_le`,
  `Matrix.maxRelativeEntropy_conj_of_conjTranspose_mul_self`,
  `Matrix.maxRelativeEntropy_kraus_le`,
  `Matrix.maxRelativeEntropy_smul`.
- `Matrix.PosSemidef.ker_le_iff_exists_smul_sub_posSemidef`,
  `Matrix.PosSemidef.maxRelativeEntropy_eq_top_iff`,
  `Matrix.PosSemidef.maxRelativeEntropy_ne_bot_of_ne_zero`,
  `Matrix.PosSemidef.maxRelativeEntropy_zero_left`,
  `Matrix.PosSemidef.maxRelativeEntropy_self`,
  `Matrix.PosSemidef.invTwoPowMaxRelativeEntropy_zero_left`,
  `Matrix.PosSemidef.invTwoPowMaxRelativeEntropy_self`,
  `Matrix.PosSemidef.maxRelativeEntropy_nonneg_of_trace_eq`,
  `Matrix.IsDensityMatrix.maxRelativeEntropy_nonneg`,
  `Matrix.PosSemidef.invTwoPowMaxRelativeEntropy_eq_zero_iff`,
  `Matrix.PosSemidef.invTwoPowMaxRelativeEntropy_pos_iff`.
- `Matrix.PosSemidef.mul_le_re_trace_mul_of_sub_posSemidef`,
  `Matrix.PosSemidef.sdpDualVal_le_sdpPrimalVal`,
  `Matrix.PosSemidef.sdpDualVal_nonneg`, `Matrix.PosSemidef.sdpPrimalVal_nonneg`,
  `Matrix.PosSemidef.sdpPrimalVal_eq_sdpDualVal`,
  `Matrix.PosSemidef.exists_sdpDualVal_attained`,
  `Matrix.PosSemidef.exists_sdpPrimalVal_attained`,
  `Matrix.PosSemidef.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy`,
  `Matrix.PosSemidef.sdpPrimalVal_eq_mul_invTwoPowMaxRelativeEntropy`,
  `Matrix.PosSemidef.sdpDualVal_one_eq_invTwoPowMaxRelativeEntropy`,
  `Matrix.PosSemidef.sdpPrimalVal_one_eq_invTwoPowMaxRelativeEntropy`,
  `Matrix.PosSemidef.sdpDualVal_eq_mul_sdpDualVal_one`,
  `Matrix.PosSemidef.sdpPrimalVal_eq_mul_sdpPrimalVal_one`,
  `Matrix.PosSemidef.sdpDualVal_mono_right`, `Matrix.PosSemidef.sdpPrimalVal_mono_right`.
- `Matrix.exists_noncommuting_maxRelativeEntropy_eq_one`,
  `Matrix.exists_noncommuting_maxRelativeEntropy_eq_top`.

## References

- N. Datta, *Min- and max-relative entropies and a new entanglement monotone*,
  IEEE Trans. Inform. Theory 55(6), 2816–2826 (2009).
- M. Tomamichel, *Quantum Information Processing with Finite Resources*,
  SpringerBriefs in Mathematical Physics 5, Springer (2016), Chapter 4.
* Yu-Ao Chen, Chenghong Zhu, Keming He, Yingjian Liu, Xin Wang, *Hypothesis testing of symmetry
  in quantum dynamics*, arXiv:2411.14292 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Section 1: Definitions and Basic Properties -/

section Defs

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- The *quantum max-relative entropy* `D_max(P ‖ Q) = inf {λ ∈ ℝ : 2^λ • Q - P ⪰ 0}` in `EReal`
(Datta 2009). It equals `⊤` when no real `λ` makes `2^λ • Q - P` positive semidefinite and `⊥`
when every real `λ` does (e.g. `P = 0` and `Q ⪰ 0`). -/
def maxRelativeEntropy (P Q : Matrix n n 𝕜) : EReal :=
  sInf {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ (((2 : ℝ) ^ lam) • Q - P).PosSemidef}

/-- The defining equation of `Matrix.maxRelativeEntropy`. -/
theorem maxRelativeEntropy_def (P Q : Matrix n n 𝕜) :
    maxRelativeEntropy P Q =
      sInf {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ (((2 : ℝ) ^ lam) • Q - P).PosSemidef} := by
  rfl

/-- The dual SDP value `sup {c * t : t ∈ ℝ, Q - t • P ⪰ 0}` associated with `D_max(P ‖ Q)`. -/
def sdpDualVal (P Q : Matrix n n 𝕜) (c : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ t : ℝ, v = c * t ∧ (Q - t • P).PosSemidef}

/-- The defining equation of `Matrix.sdpDualVal`. -/
theorem sdpDualVal_def (P Q : Matrix n n 𝕜) (c : ℝ) :
    sdpDualVal P Q c = sSup {v : ℝ | ∃ t : ℝ, v = c * t ∧ (Q - t • P).PosSemidef} := by
  rfl

/-- The primal SDP value `inf {Re Tr(Q * C) : C ⪰ 0, c ≤ Re Tr(P * C)}` associated with
`D_max(P ‖ Q)`. -/
def sdpPrimalVal [Fintype n] (P Q : Matrix n n 𝕜) (c : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ C : Matrix n n 𝕜,
    C.PosSemidef ∧ c ≤ RCLike.re (P * C).trace ∧ v = RCLike.re (Q * C).trace}

/-- The defining equation of `Matrix.sdpPrimalVal`. -/
theorem sdpPrimalVal_def [Fintype n] (P Q : Matrix n n 𝕜) (c : ℝ) :
    sdpPrimalVal P Q c = sInf {v : ℝ | ∃ C : Matrix n n 𝕜,
      C.PosSemidef ∧ c ≤ RCLike.re (P * C).trace ∧ v = RCLike.re (Q * C).trace} := by
  rfl

/-- The real exponential weight `2^{-D_max(P ‖ Q)}`, sending finite `r : ℝ` to `2 ^ (-r)` and
sending both `⊤` and `⊥` to `0`. -/
def invTwoPowMaxRelativeEntropy (P Q : Matrix n n 𝕜) : ℝ :=
  EReal.rec (0 : ℝ) (fun r : ℝ ↦ (2 : ℝ) ^ (-r)) (0 : ℝ) (maxRelativeEntropy P Q)

/-- The defining equation of `Matrix.invTwoPowMaxRelativeEntropy`. -/
theorem invTwoPowMaxRelativeEntropy_def (P Q : Matrix n n 𝕜) :
    invTwoPowMaxRelativeEntropy P Q =
      EReal.rec (0 : ℝ) (fun r : ℝ ↦ (2 : ℝ) ^ (-r)) (0 : ℝ) (maxRelativeEntropy P Q) := by
  rfl

/-- `invTwoPowMaxRelativeEntropy P Q` is always nonnegative. -/
theorem invTwoPowMaxRelativeEntropy_nonneg (P Q : Matrix n n 𝕜) :
    0 ≤ invTwoPowMaxRelativeEntropy P Q := by
  rw [invTwoPowMaxRelativeEntropy_def]
  induction maxRelativeEntropy P Q using EReal.rec with
  | bot => exact le_rfl
  | coe r => exact Real.rpow_nonneg zero_le_two (-r)
  | top => exact le_rfl

/-- When `maxRelativeEntropy P Q = (r : EReal)`, `invTwoPowMaxRelativeEntropy P Q = 2 ^ (-r)`. -/
theorem invTwoPowMaxRelativeEntropy_eq_of_eq_coe {P Q : Matrix n n 𝕜} {r : ℝ}
    (h : maxRelativeEntropy P Q = (r : EReal)) :
    invTwoPowMaxRelativeEntropy P Q = (2 : ℝ) ^ (-r) := by
  rw [invTwoPowMaxRelativeEntropy_def, h, EReal.rec_coe]

/-- When `maxRelativeEntropy P Q = (r : EReal)`,
`invTwoPowMaxRelativeEntropy P Q = 1 / 2 ^ r`. -/
theorem invTwoPowMaxRelativeEntropy_eq_one_div_of_eq_coe {P Q : Matrix n n 𝕜} {r : ℝ}
    (h : maxRelativeEntropy P Q = (r : EReal)) :
    invTwoPowMaxRelativeEntropy P Q = 1 / (2 : ℝ) ^ r := by
  rw [invTwoPowMaxRelativeEntropy_eq_of_eq_coe h, Real.rpow_neg zero_le_two, one_div]

/-- When `maxRelativeEntropy P Q = ⊤`, `invTwoPowMaxRelativeEntropy P Q = 0`. -/
theorem invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top {P Q : Matrix n n 𝕜}
    (h : maxRelativeEntropy P Q = ⊤) :
    invTwoPowMaxRelativeEntropy P Q = 0 := by
  rw [invTwoPowMaxRelativeEntropy_def, h, EReal.rec_top]

/-- When `maxRelativeEntropy P Q = ⊥`, `invTwoPowMaxRelativeEntropy P Q = 0`. -/
theorem invTwoPowMaxRelativeEntropy_eq_zero_of_eq_bot {P Q : Matrix n n 𝕜}
    (h : maxRelativeEntropy P Q = ⊥) :
    invTwoPowMaxRelativeEntropy P Q = 0 := by
  rw [invTwoPowMaxRelativeEntropy_def, h, EReal.rec_bot]

/-- When the trace threshold `c = 0`, the dual SDP value vanishes identically. -/
@[simp, grind =]
theorem sdpDualVal_zero_right (P Q : Matrix n n 𝕜) : sdpDualVal P Q 0 = 0 := by
  rw [sdpDualVal_def]
  by_cases h : ∃ t : ℝ, (Q - t • P).PosSemidef
  · have hset : {v : ℝ | ∃ t : ℝ, v = 0 * t ∧ (Q - t • P).PosSemidef} = {0} := by
      ext v
      simp only [zero_mul, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ let ⟨t, ht⟩ := h; ⟨t, hv, ht⟩⟩
    rw [hset, csSup_singleton]
  · have hset : {v : ℝ | ∃ t : ℝ, v = 0 * t ∧ (Q - t • P).PosSemidef} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, _, ht⟩
      exact h ⟨t, ht⟩
    rw [hset, Real.sSup_empty]

end Defs

/-! ### Private Matrix-Positivity Helpers -/

section Helpers

variable {n 𝕜 : Type*} [RCLike 𝕜]

private lemma trace_mul_vecMulVec [Fintype n] (A : Matrix n n 𝕜) (v : n → 𝕜) :
    (A * vecMulVec v (star v)).trace = star v ⬝ᵥ A *ᵥ v := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isHermitian_finsupp_sum_im_eq_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n →₀ 𝕜) :
    RCLike.im (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) = 0 := by
  have hconj : star (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) =
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) := by
    simp only [Finsupp.sum, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]; ring
  exact RCLike.conj_eq_iff_im.mp (by simpa only [RCLike.star_def] using hconj)

private lemma isHermitian_dotProduct_mulVec_im_eq_zero [Fintype n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (v : n → 𝕜) :
    RCLike.im (star v ⬝ᵥ A *ᵥ v) = 0 := by
  have hconj : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    conv_lhs =>
      rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec, hA.eq]
  exact RCLike.conj_eq_iff_im.mp (by simpa only [RCLike.star_def] using hconj)

private lemma posSemidef_of_isHermitian_re_dotProduct_nonneg [Fintype n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hre : ∀ v : n → 𝕜, 0 ≤ RCLike.re (star v ⬝ᵥ A *ᵥ v)) :
    A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨hA, fun v ↦ RCLike.nonneg_iff.mpr ⟨hre v, isHermitian_dotProduct_mulVec_im_eq_zero hA v⟩⟩

private lemma posSemidef_re_dotProduct_pos_of_mulVec_ne_zero [Fintype n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {v : n → 𝕜} (hv : A *ᵥ v ≠ 0) :
    0 < RCLike.re (star v ⬝ᵥ A *ᵥ v) := by
  refine lt_of_le_of_ne (hA.re_dotProduct_nonneg v) fun h0 ↦ hv ?_
  have hzero : star v ⬝ᵥ A *ᵥ v = 0 :=
    RCLike.ext (by simpa using h0.symm)
      (by simpa using isHermitian_dotProduct_mulVec_im_eq_zero hA.isHermitian v)
  exact hA.dotProduct_mulVec_zero_iff.mp hzero

private lemma re_dotProduct_sub_smul_mulVec [Fintype n] (P Q : Matrix n n 𝕜) (t : ℝ) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ (Q - t • P) *ᵥ v) =
      RCLike.re (star v ⬝ᵥ Q *ᵥ v) - t * RCLike.re (star v ⬝ᵥ P *ᵥ v) := by
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re]

private lemma posSemidef_smul_sub_iff {P Q : Matrix n n 𝕜} {s : ℝ} (hs : 0 < s) :
    (s • Q - P).PosSemidef ↔ (Q - s⁻¹ • P).PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : Q - s⁻¹ • P = s⁻¹ • (s • Q - P) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    exact heq ▸ h.smul (inv_nonneg.mpr hs.le)
  · have heq : s • Q - P = s • (Q - s⁻¹ • P) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact heq ▸ h.smul hs.le

private lemma inner_toEuclideanLin_eq_dotProduct [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma re_trace_mul_nonneg_aux [Fintype n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  set U : Matrix n n 𝕜 := (hB.1.eigenvectorUnitary : Matrix n n 𝕜)
  set D : Matrix n n 𝕜 := diagonal fun i ↦ (Real.sqrt (hB.1.eigenvalues i) : 𝕜)
  have hD : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have hDD : D * D = diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Function.comp_apply, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (hB.eigenvalues_nonneg i)]
    · simp [hij]
  have hB_eq : B = (U * D) * (U * D)ᴴ := by
    calc B = U * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hB.1.spectral_theorem
      _ = U * (D * D) * Uᴴ := by rw [hDD]
      _ = (U * D) * (U * D)ᴴ := by rw [conjTranspose_mul, hD]; simp only [Matrix.mul_assoc]
  rw [hB_eq, ← Matrix.mul_assoc, trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp (hA.conjTranspose_mul_mul_same (U * D)).trace_nonneg).1

end Helpers

/-! ### Section 2: Support Criterion, Monotonicity, Data Processing, and Finiteness -/

section SupportAndFiniteness

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- If `2^λ • Q - P` is positive semidefinite, then `maxRelativeEntropy P Q ≤ λ`. -/
theorem PosSemidef.maxRelativeEntropy_le_of_le {P Q : Matrix n n 𝕜} {lam : ℝ}
    (h : (((2 : ℝ) ^ lam) • Q - P).PosSemidef) :
    maxRelativeEntropy P Q ≤ (lam : EReal) :=
  sInf_le ⟨lam, rfl, h⟩

/-- Closedness of the defining cone for `maxRelativeEntropy`: for positive semidefinite `P` and `Q`,
`maxRelativeEntropy P Q ≤ λ` holds if and only if `2^λ • Q - P` is positive semidefinite. -/
theorem PosSemidef.maxRelativeEntropy_le_coe_iff {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ) :
    maxRelativeEntropy P Q ≤ (lam : EReal) ↔ (((2 : ℝ) ^ lam) • Q - P).PosSemidef := by
  refine ⟨fun hle ↦ ?_, PosSemidef.maxRelativeEntropy_le_of_le⟩
  have hHerm : (((2 : ℝ) ^ lam) • Q - P).IsHermitian :=
    (hQ.isHermitian.smul (IsSelfAdjoint.all _)).sub hP.isHermitian
  refine ⟨hHerm, fun x ↦ ?_⟩
  set qQ : 𝕜 := x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Q i j * xj
  set qP : 𝕜 := x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj
  have hqQ_nn : 0 ≤ RCLike.re qQ := (RCLike.nonneg_iff.mp (hQ.2 x)).1
  have heval (t : ℝ) :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (((2 : ℝ) ^ t) • Q - P) i j * xj) =
        (((2 : ℝ) ^ t : ℝ) : 𝕜) * qQ - qP := by
    simp only [qQ, qP, Finsupp.sum, Matrix.sub_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hbound : ∀ μ : ℝ, lam < μ → RCLike.re qP ≤ (2 : ℝ) ^ μ * RCLike.re qQ := by
    intro μ hμ
    obtain ⟨y, ⟨ν, rfl, hν⟩, hνlt⟩ := sInf_lt_iff.mp (lt_of_le_of_lt hle (EReal.coe_lt_coe hμ))
    have hdiff : 0 ≤ (2 : ℝ) ^ μ - (2 : ℝ) ^ ν :=
      sub_nonneg.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mpr (EReal.coe_lt_coe_iff.mp hνlt).le)
    have hμpsd : (((2 : ℝ) ^ μ) • Q - P).PosSemidef := by
      have heq : ((2 : ℝ) ^ μ) • Q - P =
          (((2 : ℝ) ^ ν) • Q - P) + ((2 : ℝ) ^ μ - (2 : ℝ) ^ ν) • Q := by rw [sub_smul]; abel
      exact heq ▸ hν.add (hQ.smul hdiff)
    have hnn := (RCLike.nonneg_iff.mp (hμpsd.2 x)).1
    rw [heval μ, map_sub, RCLike.re_ofReal_mul] at hnn
    linarith
  have hre : RCLike.re qP ≤ (2 : ℝ) ^ lam * RCLike.re qQ := by
    rcases hqQ_nn.eq_or_lt with hq0 | hqpos
    · have := hbound (lam + 1) (by linarith); rw [← hq0, mul_zero] at this ⊢; exact this
    · rcases le_or_gt (RCLike.re qP) 0 with hp0 | hppos
      · exact hp0.trans (mul_nonneg (Real.rpow_nonneg zero_le_two _) hqpos.le)
      · have hratio : 0 < RCLike.re qP / RCLike.re qQ := div_pos hppos hqpos
        have hlog : Real.logb 2 (RCLike.re qP / RCLike.re qQ) ≤ lam := by
          refine le_of_forall_gt_imp_ge_of_dense fun μ hμ ↦ ?_
          have h1 : RCLike.re qP / RCLike.re qQ ≤ (2 : ℝ) ^ μ :=
            (div_le_iff₀ hqpos).mpr (hbound μ hμ)
          rw [← Real.rpow_logb zero_lt_two (by norm_num) hratio] at h1
          exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1
        have h2 := (Real.rpow_le_rpow_left_iff one_lt_two).mpr hlog
        rw [Real.rpow_logb zero_lt_two (by norm_num) hratio] at h2
        exact (div_le_iff₀ hqpos).mp h2
  refine RCLike.nonneg_iff.mpr ⟨?_, isHermitian_finsupp_sum_im_eq_zero hHerm x⟩
  rw [heval lam, map_sub, RCLike.re_ofReal_mul]; linarith

/-- Loewner antitonicity in the second argument: if `Q₂ - Q₁` is positive semidefinite, then
`maxRelativeEntropy P Q₂ ≤ maxRelativeEntropy P Q₁`. -/
theorem PosSemidef.maxRelativeEntropy_anti_right {Q₁ Q₂ : Matrix n n 𝕜}
    (hQle : (Q₂ - Q₁).PosSemidef) (P : Matrix n n 𝕜) :
    maxRelativeEntropy P Q₂ ≤ maxRelativeEntropy P Q₁ := by
  refine le_sInf ?_
  rintro _ ⟨lam, rfl, hlam⟩
  have heq : ((2 : ℝ) ^ lam) • Q₂ - P =
      (((2 : ℝ) ^ lam) • Q₁ - P) + ((2 : ℝ) ^ lam) • (Q₂ - Q₁) := by rw [smul_sub]; abel
  exact (heq ▸ hlam.add (hQle.smul (Real.rpow_nonneg zero_le_two _))).maxRelativeEntropy_le_of_le

/-- Loewner monotonicity in the first argument: if `P₂ - P₁` is positive semidefinite, then
`maxRelativeEntropy P₁ Q ≤ maxRelativeEntropy P₂ Q`. -/
theorem PosSemidef.maxRelativeEntropy_mono_left {P₁ P₂ : Matrix n n 𝕜}
    (hPle : (P₂ - P₁).PosSemidef) (Q : Matrix n n 𝕜) :
    maxRelativeEntropy P₁ Q ≤ maxRelativeEntropy P₂ Q := by
  refine le_sInf ?_
  rintro _ ⟨lam, rfl, hlam⟩
  have heq : ((2 : ℝ) ^ lam) • Q - P₁ = (((2 : ℝ) ^ lam) • Q - P₂) + (P₂ - P₁) := by abel
  exact (heq ▸ hlam.add hPle).maxRelativeEntropy_le_of_le

/-- Congruence monotonicity: conjugating both arguments by any matrix `W` does not increase
`maxRelativeEntropy`. -/
theorem maxRelativeEntropy_conj_le {m : Type*} [Fintype n] [Finite m] (W : Matrix m n 𝕜)
    (P Q : Matrix n n 𝕜) :
    maxRelativeEntropy (W * P * Wᴴ) (W * Q * Wᴴ) ≤ maxRelativeEntropy P Q := by
  refine le_sInf ?_
  rintro _ ⟨lam, rfl, hlam⟩
  have heq : ((2 : ℝ) ^ lam) • (W * Q * Wᴴ) - W * P * Wᴴ =
      W * (((2 : ℝ) ^ lam) • Q - P) * Wᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact (heq ▸ hlam.mul_mul_conjTranspose_same W).maxRelativeEntropy_le_of_le

/-- Isometric invariance: conjugating both arguments by an isometry `W` (`Wᴴ * W = 1`) preserves
`maxRelativeEntropy`. -/
theorem maxRelativeEntropy_conj_of_conjTranspose_mul_self {m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1) (P Q : Matrix n n 𝕜) :
    maxRelativeEntropy (W * P * Wᴴ) (W * Q * Wᴴ) = maxRelativeEntropy P Q := by
  refine le_antisymm (maxRelativeEntropy_conj_le W P Q) ?_
  have hback (A : Matrix n n 𝕜) : Wᴴ * (W * A * Wᴴ) * W = A := by
    calc Wᴴ * (W * A * Wᴴ) * W = (Wᴴ * W) * A * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hW, one_mul, mul_one]
  simpa only [conjTranspose_conjTranspose, hback] using
    maxRelativeEntropy_conj_le Wᴴ (W * P * Wᴴ) (W * Q * Wᴴ)

/-- **Data-processing inequality for `D_max` under completely positive (Kraus) maps**: for any
finite family of Kraus operators `K`,
`D_max(∑ k, K k * P * (K k)ᴴ ‖ ∑ k, K k * Q * (K k)ᴴ) ≤ D_max(P ‖ Q)`. -/
theorem maxRelativeEntropy_kraus_le {ι m : Type*} [Fintype n] [Finite m] (s : Finset ι)
    (K : ι → Matrix m n 𝕜) (P Q : Matrix n n 𝕜) :
    maxRelativeEntropy (∑ k ∈ s, K k * P * (K k)ᴴ) (∑ k ∈ s, K k * Q * (K k)ᴴ) ≤
      maxRelativeEntropy P Q := by
  refine le_sInf ?_
  rintro _ ⟨lam, rfl, hlam⟩
  have hsum : (((2 : ℝ) ^ lam) • (∑ k ∈ s, K k * Q * (K k)ᴴ) -
      ∑ k ∈ s, K k * P * (K k)ᴴ).PosSemidef := by
    have heq : ((2 : ℝ) ^ lam) • (∑ k ∈ s, K k * Q * (K k)ᴴ) - ∑ k ∈ s, K k * P * (K k)ᴴ =
        ∑ k ∈ s, K k * (((2 : ℝ) ^ lam) • Q - P) * (K k)ᴴ := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq]
    exact Finset.sum_induction (fun k ↦ K k * (((2 : ℝ) ^ lam) • Q - P) * (K k)ᴴ)
      Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      (fun k _ ↦ hlam.mul_mul_conjTranspose_same (K k))
  exact hsum.maxRelativeEntropy_le_of_le

/-- Positive scalar scaling of `maxRelativeEntropy`: for `0 < a` and `0 < b`,
`D_max(a • P ‖ b • Q) = D_max(P ‖ Q) + log₂(a / b)`. -/
theorem maxRelativeEntropy_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (P Q : Matrix n n 𝕜) :
    maxRelativeEntropy (a • P) (b • Q) =
      maxRelativeEntropy P Q + ((Real.logb 2 (a / b) : ℝ) : EReal) := by
  set c : ℝ := Real.logb 2 (a / b)
  have h2c : (2 : ℝ) ^ c = a / b := Real.rpow_logb zero_lt_two (by norm_num) (div_pos ha hb)
  have hshift (lam : ℝ) :
      (((2 : ℝ) ^ (lam + c)) • (b • Q) - a • P).PosSemidef ↔
        (((2 : ℝ) ^ lam) • Q - P).PosSemidef := by
    have heq : ((2 : ℝ) ^ (lam + c)) • (b • Q) - a • P = a • (((2 : ℝ) ^ lam) • Q - P) := by
      rw [Real.rpow_add zero_lt_two, h2c, smul_smul, smul_sub, smul_smul]; congr 2
      field_simp [hb.ne']
    rw [heq]
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul ha.le⟩
    have hback : ((2 : ℝ) ^ lam) • Q - P = a⁻¹ • (a • (((2 : ℝ) ^ lam) • Q - P)) := by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact hback ▸ h.smul (inv_nonneg.mpr ha.le)
  have hleft : ∀ lam : ℝ, (((2 : ℝ) ^ lam) • Q - P).PosSemidef →
      maxRelativeEntropy (a • P) (b • Q) ≤ ((lam + c : ℝ) : EReal) := fun lam h ↦
    ((hshift lam).mpr h).maxRelativeEntropy_le_of_le
  have hright : ∀ μ : ℝ, (((2 : ℝ) ^ μ) • (b • Q) - a • P).PosSemidef →
      maxRelativeEntropy P Q ≤ ((μ - c : ℝ) : EReal) := fun μ h ↦
    ((hshift (μ - c)).mp (by simpa only [sub_add_cancel] using h)).maxRelativeEntropy_le_of_le
  cases hD : maxRelativeEntropy P Q using EReal.rec with
  | bot =>
    rw [EReal.bot_add (c : EReal)]
    refine eq_bot_iff.mpr (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_)
    cases y using EReal.rec with
    | bot => exact (lt_irrefl _ hy).elim
    | top => exact le_top
    | coe r =>
      obtain ⟨x, ⟨lam, rfl, hlam⟩, hxl⟩ :=
        sInf_lt_iff.mp (hD.symm ▸ EReal.bot_lt_coe (r - c))
      exact (hleft lam hlam).trans
        (EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hxl]))
  | top =>
    rw [EReal.top_add_coe, maxRelativeEntropy_def, sInf_eq_top]
    rintro x ⟨μ, rfl, hμ⟩
    have hle := hright μ hμ; rw [hD] at hle
    exact (not_lt_of_ge hle (EReal.coe_lt_top _)).elim
  | coe r =>
    rw [← EReal.coe_add]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
      cases y using EReal.rec with
      | bot => exact (not_lt_of_ge bot_le hy).elim
      | top => exact le_top
      | coe s =>
        have hs : r < s - c := by linarith [EReal.coe_lt_coe_iff.mp hy]
        obtain ⟨x, ⟨lam, rfl, hlam⟩, hxl⟩ :=
          sInf_lt_iff.mp (hD.symm ▸ EReal.coe_lt_coe hs)
        exact (hleft lam hlam).trans
          (EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hxl]))
    · refine le_sInf ?_
      rintro _ ⟨μ, rfl, hμ⟩
      have hle := hright μ hμ; rw [hD, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **Kernel / support domination criterion**: for positive semidefinite matrices `P` and `Q`,
`ker Q ≤ ker P` holds if and only if `P ≤ s • Q` in the Loewner order for some `s > 0`. -/
theorem PosSemidef.ker_le_iff_exists_smul_sub_posSemidef [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin ↔
      ∃ s : ℝ, 0 < s ∧ (s • Q - P).PosSemidef := by
  refine ⟨fun hker ↦ ?_, fun ⟨s, _, hs⟩ v hv ↦ ?_⟩
  · classical
    set M : ℝ := ∑ i : n, hP.1.eigenvalues i
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hP.eigenvalues_nonneg i
    have hP_bound (y : EuclideanSpace 𝕜 n) :
        RCLike.re ⟪y, P.toEuclideanLin y⟫_𝕜 ≤ M * ‖y‖ ^ 2 := by
      set c : n → 𝕜 := fun i ↦ hP.1.eigenvectorBasis.repr y i
      have hy : ∑ i, c i • hP.1.eigenvectorBasis i = y :=
        hP.1.eigenvectorBasis.sum_repr y
      have hq : ⟪y, P.toEuclideanLin y⟫_𝕜 =
          ∑ i, (hP.1.eigenvalues i : 𝕜) * (‖c i‖ : 𝕜) ^ 2 := by
        conv_lhs => rw [← hy]
        exact hP.1.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
      have hnorm : ∑ i, ‖c i‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← hP.1.eigenvectorBasis.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      rw [hq, map_sum, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ ↦ hP.eigenvalues_nonneg k) (Finset.mem_univ i))
        (sq_nonneg _)
    set S : Finset n := Finset.univ.filter fun j ↦ 0 < hQ.1.eigenvalues j
    set bmin : ℝ := if hS : S.Nonempty then S.inf' hS hQ.1.eigenvalues else 1
    have hbmin_pos : 0 < bmin := by
      dsimp only [bmin]
      split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      · exact zero_lt_one
    have hbmin_le : ∀ j ∈ S, bmin ≤ hQ.1.eigenvalues j := by
      intro j hj; dsimp only [bmin]
      split_ifs with hS
      · exact Finset.inf'_le _ hj
      · exact (hS ⟨j, hj⟩).elim
    set s : ℝ := (M + 1) / bmin
    have hs_pos : 0 < s := div_pos (by linarith) hbmin_pos
    refine ⟨s, hs_pos, posSemidef_of_isHermitian_re_dotProduct_nonneg
      ((hQ.isHermitian.smul (IsSelfAdjoint.all s)).sub hP.isHermitian) fun x ↦ ?_⟩
    set xE : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
    set d : n → 𝕜 := fun j ↦ hQ.1.eigenvectorBasis.repr xE j
    have hxE : ∑ j, d j • hQ.1.eigenvectorBasis j = xE := hQ.1.eigenvectorBasis.sum_repr xE
    set xPos : EuclideanSpace 𝕜 n := ∑ j ∈ S, d j • hQ.1.eigenvectorBasis j
    set xKer : EuclideanSpace 𝕜 n := ∑ j ∈ Sᶜ, d j • hQ.1.eigenvectorBasis j
    have hsplit : xE = xPos + xKer := by rw [← hxE, ← Finset.sum_add_sum_compl S]
    have hPxKer : P.toEuclideanLin xKer = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [map_smul]
      have hbj0 : hQ.1.eigenvalues j = 0 :=
        le_antisymm (not_lt.mp (by simpa [S] using Finset.mem_compl.mp hj))
          (hQ.eigenvalues_nonneg j)
      have hQv : Q *ᵥ (hQ.1.eigenvectorBasis j).ofLp = 0 := by
        rw [hQ.1.mulVec_eigenvectorBasis, hbj0, zero_smul]
      have hPev : P.toEuclideanLin (hQ.1.eigenvectorBasis j) = 0 := by
        ext i; simpa [toLpLin_apply] using congrFun (hker hQv) i
      rw [hPev, smul_zero]
    have hinnerP : ⟪xE, P.toEuclideanLin xE⟫_𝕜 = ⟪xPos, P.toEuclideanLin xPos⟫_𝕜 := by
      rw [hsplit, map_add, hPxKer, add_zero, inner_add_left,
        ← (isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian) xKer xPos, hPxKer, inner_zero_left,
        add_zero]
    have hnormPos : ‖xPos‖ ^ 2 = ∑ j ∈ S, ‖d j‖ ^ 2 := by
      rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow,
        ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) xPos, RCLike.ofReal_sum]
      simpa only [xPos, RCLike.conj_mul, RCLike.ofReal_pow] using
        hQ.1.eigenvectorBasis.orthonormal.inner_sum (s := S) d d
    have hinnerQ :
        RCLike.re ⟪xE, Q.toEuclideanLin xE⟫_𝕜 = ∑ j ∈ S, hQ.1.eigenvalues j * ‖d j‖ ^ 2 := by
      have hq : ⟪xE, Q.toEuclideanLin xE⟫_𝕜 =
          ∑ j, (hQ.1.eigenvalues j : 𝕜) * (‖d j‖ : 𝕜) ^ 2 := by
        conv_lhs => rw [← hxE]
        exact hQ.1.inner_toEuclideanLin_sum_smul_eigenvectorBasis d
      rw [hq, map_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      · intro j _ hjS
        have hbj0 : hQ.1.eigenvalues j = 0 :=
          le_antisymm (not_lt.mp (by simpa [S] using hjS)) (hQ.eigenvalues_nonneg j)
        simp [hbj0]
    have hQlb : bmin * ‖xPos‖ ^ 2 ≤ RCLike.re ⟪xE, Q.toEuclideanLin xE⟫_𝕜 := by
      rw [hinnerQ, hnormPos, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hbmin_le j hj) (sq_nonneg _)
    have hPub : RCLike.re ⟪xE, P.toEuclideanLin xE⟫_𝕜 ≤ (M + 1) * ‖xPos‖ ^ 2 := by
      rw [hinnerP]; exact (hP_bound xPos).trans (by nlinarith [sq_nonneg ‖xPos‖])
    have hstep :
        RCLike.re ⟪xE, P.toEuclideanLin xE⟫_𝕜 ≤ s * RCLike.re ⟪xE, Q.toEuclideanLin xE⟫_𝕜 := by
      have hsQ : s * (bmin * ‖xPos‖ ^ 2) = (M + 1) * ‖xPos‖ ^ 2 := by
        dsimp only [s]; field_simp [hbmin_pos.ne']
      exact hPub.trans (hsQ ▸ mul_le_mul_of_nonneg_left hQlb hs_pos.le)
    have hquad : RCLike.re (star x ⬝ᵥ (s • Q - P) *ᵥ x) =
        s * RCLike.re ⟪xE, Q.toEuclideanLin xE⟫_𝕜 - RCLike.re ⟪xE, P.toEuclideanLin xE⟫_𝕜 := by
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
      simp only [xE, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
        RCLike.smul_re]
    linarith
  · change P *ᵥ v = 0
    have hQv : Q *ᵥ v = 0 := hv
    exact hP.mulVec_eq_zero_of_posSemidef_sub hs (by rw [smul_mulVec, hQv, smul_zero])

/-- `maxRelativeEntropy P Q = ⊤` if and only if `ker Q` is not contained in `ker P`. -/
theorem PosSemidef.maxRelativeEntropy_eq_top_iff [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    maxRelativeEntropy P Q = ⊤ ↔ ¬ LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  rw [hP.ker_le_iff_exists_smul_sub_posSemidef hQ, maxRelativeEntropy_def, sInf_eq_top]
  constructor
  · rintro htop ⟨s, hs, hpsd⟩
    have h2 : (((2 : ℝ) ^ Real.logb 2 s) • Q - P).PosSemidef := by
      rwa [Real.rpow_logb zero_lt_two (by norm_num) hs]
    exact EReal.coe_ne_top _ (htop _ ⟨Real.logb 2 s, rfl, h2⟩)
  · rintro hno x ⟨lam, rfl, hpsd⟩
    exact (hno ⟨(2 : ℝ) ^ lam, Real.rpow_pos_of_pos zero_lt_two lam, hpsd⟩).elim

/-- For any nonzero positive semidefinite matrix `P` and any matrix `Q`, `maxRelativeEntropy P Q`
is never `⊥`. -/
theorem PosSemidef.maxRelativeEntropy_ne_bot_of_ne_zero [Finite n] {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (Q : Matrix n n 𝕜) :
    maxRelativeEntropy P Q ≠ ⊥ := by
  let _ := Fintype.ofFinite n
  have hPtr : 0 < RCLike.re P.trace := hP.re_trace_pos_of_ne_zero hPne
  by_cases hQtr : RCLike.re Q.trace ≤ 0
  · have htop : maxRelativeEntropy P Q = ⊤ := by
      rw [maxRelativeEntropy_def, sInf_eq_top]
      rintro x ⟨lam, rfl, hpsd⟩
      have htr : 0 ≤ RCLike.re (((2 : ℝ) ^ lam) • Q - P).trace :=
        (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
      rw [trace_sub, trace_smul, map_sub, RCLike.smul_re] at htr
      have hprod : (2 : ℝ) ^ lam * RCLike.re Q.trace ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) hQtr
      linarith
    rw [htop]; exact (bot_lt_top : (⊥ : EReal) < ⊤).ne'
  · push Not at hQtr
    have hlb : ((Real.logb 2 (RCLike.re P.trace / RCLike.re Q.trace) : ℝ) : EReal) ≤
        maxRelativeEntropy P Q := by
      refine le_sInf ?_
      rintro _ ⟨lam, rfl, hpsd⟩
      have htr : 0 ≤ RCLike.re (((2 : ℝ) ^ lam) • Q - P).trace :=
        (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
      rw [trace_sub, trace_smul, map_sub, RCLike.smul_re] at htr
      have h1 : RCLike.re P.trace / RCLike.re Q.trace ≤ (2 : ℝ) ^ lam :=
        (div_le_iff₀ hQtr).mpr (by linarith)
      rw [← Real.rpow_logb zero_lt_two (by norm_num) (div_pos hPtr hQtr)] at h1
      exact EReal.coe_le_coe_iff.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp h1)
    intro hbot; rw [hbot] at hlb
    exact not_lt_of_ge hlb (EReal.bot_lt_coe _)

/-- For any positive semidefinite matrix `Q`, `maxRelativeEntropy 0 Q = ⊥`. -/
@[simp, grind =]
theorem PosSemidef.maxRelativeEntropy_zero_left {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) :
    maxRelativeEntropy 0 Q = ⊥ := by
  refine eq_bot_iff.mpr (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_)
  cases y using EReal.rec with
  | bot => exact (lt_irrefl _ hy).elim
  | top => exact le_top
  | coe r =>
    have hpsd : (((2 : ℝ) ^ r) • Q - 0).PosSemidef := by
      simpa only [sub_zero] using hQ.smul (Real.rpow_nonneg zero_le_two r)
    exact hpsd.maxRelativeEntropy_le_of_le

/-- For a nonzero positive semidefinite matrix `P` and any matrix `Q` of equal real trace,
`0 ≤ maxRelativeEntropy P Q`. -/
theorem PosSemidef.maxRelativeEntropy_nonneg_of_trace_eq [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (htr : RCLike.re P.trace = RCLike.re Q.trace) :
    0 ≤ maxRelativeEntropy P Q := by
  have hPtr : 0 < RCLike.re P.trace := hP.re_trace_pos_of_ne_zero hPne
  refine le_sInf ?_
  rintro _ ⟨lam, rfl, hpsd⟩
  have htr0 : 0 ≤ RCLike.re (((2 : ℝ) ^ lam) • Q - P).trace :=
    (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  rw [trace_sub, trace_smul, map_sub, RCLike.smul_re, ← htr] at htr0
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ lam := by nlinarith
  rw [← Real.rpow_zero (2 : ℝ)] at h1
  exact EReal.coe_nonneg.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp h1)

/-- For any nonzero positive semidefinite matrix `P`, `maxRelativeEntropy P P = 0`. -/
@[simp, grind =]
theorem PosSemidef.maxRelativeEntropy_self [Finite n] {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) : maxRelativeEntropy P P = 0 := by
  let _ := Fintype.ofFinite n
  refine le_antisymm ?_ (hP.maxRelativeEntropy_nonneg_of_trace_eq hPne rfl)
  have h0 : (((2 : ℝ) ^ (0 : ℝ)) • P - P).PosSemidef := by
    simpa only [Real.rpow_zero, one_smul, sub_self] using PosSemidef.zero
  simpa only [EReal.coe_zero] using h0.maxRelativeEntropy_le_of_le

/-- For any positive semidefinite matrix `Q`, `invTwoPowMaxRelativeEntropy 0 Q = 0`. -/
@[simp, grind =]
theorem PosSemidef.invTwoPowMaxRelativeEntropy_zero_left {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) :
    invTwoPowMaxRelativeEntropy 0 Q = 0 :=
  invTwoPowMaxRelativeEntropy_eq_zero_of_eq_bot hQ.maxRelativeEntropy_zero_left

/-- For any nonzero positive semidefinite matrix `P`, `invTwoPowMaxRelativeEntropy P P = 1`. -/
@[simp, grind =]
theorem PosSemidef.invTwoPowMaxRelativeEntropy_self [Finite n] {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) : invTwoPowMaxRelativeEntropy P P = 1 := by
  rw [invTwoPowMaxRelativeEntropy_eq_of_eq_coe (r := 0)
      (by simpa only [EReal.coe_zero] using hP.maxRelativeEntropy_self hPne),
    neg_zero, Real.rpow_zero]

/-- The quantum max-relative entropy between any two density matrices is nonnegative. -/
theorem IsDensityMatrix.maxRelativeEntropy_nonneg [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.IsDensityMatrix) (hQ : Q.IsDensityMatrix) : 0 ≤ maxRelativeEntropy P Q := by
  have hPne : P ≠ 0 := fun h0 ↦ by
    have h1 := hP.trace; rw [h0, trace_zero] at h1; exact zero_ne_one h1
  exact hP.posSemidef.maxRelativeEntropy_nonneg_of_trace_eq hPne
    (hP.re_trace.trans hQ.re_trace.symm)

/-- For nonzero positive semidefinite `P` and positive semidefinite `Q`,
`invTwoPowMaxRelativeEntropy P Q = 0` if and only if `ker Q` is not contained in `ker P`. -/
theorem PosSemidef.invTwoPowMaxRelativeEntropy_eq_zero_iff [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) :
    invTwoPowMaxRelativeEntropy P Q = 0 ↔
      ¬ LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  rw [← hP.maxRelativeEntropy_eq_top_iff hQ]
  have hneBot := hP.maxRelativeEntropy_ne_bot_of_ne_zero hPne Q
  cases hD : maxRelativeEntropy P Q using EReal.rec with
  | bot => exact (hneBot hD).elim
  | top => simp [invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top hD]
  | coe r =>
    rw [invTwoPowMaxRelativeEntropy_eq_of_eq_coe hD]
    exact ⟨fun h0 ↦ ((Real.rpow_pos_of_pos zero_lt_two (-r)).ne' h0).elim,
      fun htop ↦ (EReal.coe_ne_top r htop).elim⟩

/-- For nonzero positive semidefinite `P` and positive semidefinite `Q`,
`0 < invTwoPowMaxRelativeEntropy P Q` if and only if `ker Q ≤ ker P`. -/
theorem PosSemidef.invTwoPowMaxRelativeEntropy_pos_iff [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) :
    0 < invTwoPowMaxRelativeEntropy P Q ↔
      LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [invTwoPowMaxRelativeEntropy_nonneg P Q, true_and]
  rw [ne_eq, hP.invTwoPowMaxRelativeEntropy_eq_zero_iff hPne hQ, not_not]

end SupportAndFiniteness

/-! ### Section 3: Primal–Dual SDP Strong Duality, Attainment, and Identity with `2^{-D_max}` -/

section SDPDuality

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- **SDP weak duality inequality**: for positive semidefinite `Q` and `C`, real scalar `c ≥ 0`
with `c ≤ Re Tr(P * C)`, and any `t ∈ ℝ` with `Q - t • P ⪰ 0`, one has `c * t ≤ Re Tr(Q * C)`. -/
theorem PosSemidef.mul_le_re_trace_mul_of_sub_posSemidef [Fintype n] {P Q C : Matrix n n 𝕜}
    {c t : ℝ} (hQ : Q.PosSemidef) (hC : C.PosSemidef) (hsub : (Q - t • P).PosSemidef)
    (hc : 0 ≤ c) (hPC : c ≤ RCLike.re (P * C).trace) :
    c * t ≤ RCLike.re (Q * C).trace := by
  rcases le_or_gt 0 t with ht | ht
  · have htr := re_trace_mul_nonneg_aux hsub hC
    rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, map_sub, RCLike.smul_re] at htr
    nlinarith
  · exact (mul_nonpos_of_nonneg_of_nonpos hc ht.le).trans (re_trace_mul_nonneg_aux hQ hC)

private lemma sdpPrimalSet_nonempty [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    {v : ℝ | ∃ C : Matrix n n 𝕜,
      C.PosSemidef ∧ c ≤ RCLike.re (P * C).trace ∧ v = RCLike.re (Q * C).trace}.Nonempty := by
  classical
  have hPtr : 0 < RCLike.re P.trace := hP.re_trace_pos_of_ne_zero hPne
  set C₀ : Matrix n n 𝕜 := (c / RCLike.re P.trace) • (1 : Matrix n n 𝕜)
  refine ⟨RCLike.re (Q * C₀).trace, C₀, PosSemidef.one.smul (div_nonneg hc hPtr.le), ?_, rfl⟩
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, RCLike.smul_re, div_mul_cancel₀ c hPtr.ne']

private lemma sdpPrimalSet_bddBelow [Fintype n] {P Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (c : ℝ) :
    BddBelow {v : ℝ | ∃ C : Matrix n n 𝕜,
      C.PosSemidef ∧ c ≤ RCLike.re (P * C).trace ∧ v = RCLike.re (Q * C).trace} :=
  ⟨0, fun _ ⟨_, hC, _, h⟩ ↦ h ▸ re_trace_mul_nonneg_aux hQ hC⟩

private lemma sdpDualSet_nonempty {P Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (c : ℝ) :
    {v : ℝ | ∃ t : ℝ, v = c * t ∧ (Q - t • P).PosSemidef}.Nonempty :=
  ⟨0, 0, (mul_zero c).symm, by simpa only [zero_smul, sub_zero] using hQ⟩

private lemma sdpDualSet_bddAbove [Finite n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    BddAbove {v : ℝ | ∃ t : ℝ, v = c * t ∧ (Q - t • P).PosSemidef} := by
  let _ := Fintype.ofFinite n
  obtain ⟨_, C, hC, hPC, rfl⟩ := sdpPrimalSet_nonempty (Q := Q) hP hPne hc
  exact ⟨RCLike.re (Q * C).trace, fun _ ⟨_, h, hsub⟩ ↦
    h ▸ hQ.mul_le_re_trace_mul_of_sub_posSemidef hC hsub hc hPC⟩

/-- For positive semidefinite `Q`, the primal SDP value at trace threshold `c = 0` vanishes. -/
@[simp, grind =]
theorem PosSemidef.sdpPrimalVal_zero_right [Fintype n] {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef)
    (P : Matrix n n 𝕜) : sdpPrimalVal P Q 0 = 0 := by
  rw [sdpPrimalVal_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le (sdpPrimalSet_bddBelow hQ 0) ⟨0, PosSemidef.zero, by simp, by simp⟩
  · refine le_csInf ⟨0, 0, PosSemidef.zero, by simp, by simp⟩ ?_
    rintro _ ⟨C, hC, _, rfl⟩
    exact re_trace_mul_nonneg_aux hQ hC

/-- Weak SDP duality on optimal values: `sdpDualVal P Q c ≤ sdpPrimalVal P Q c`. -/
theorem PosSemidef.sdpDualVal_le_sdpPrimalVal [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpDualVal P Q c ≤ sdpPrimalVal P Q c := by
  rw [sdpDualVal_def, sdpPrimalVal_def]
  refine csSup_le (sdpDualSet_nonempty hQ c) ?_
  rintro _ ⟨t, rfl, hsub⟩
  refine le_csInf (sdpPrimalSet_nonempty hP hPne hc) ?_
  rintro _ ⟨C, hC, hPC, rfl⟩
  exact hQ.mul_le_re_trace_mul_of_sub_posSemidef hC hsub hc hPC

/-- Nonnegativity of the dual SDP value `sdpDualVal P Q c`. -/
theorem PosSemidef.sdpDualVal_nonneg [Finite n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ sdpDualVal P Q c := by
  rw [sdpDualVal_def]
  exact le_csSup (sdpDualSet_bddAbove hP hPne hQ hc)
    ⟨0, (mul_zero c).symm, by simpa only [zero_smul, sub_zero] using hQ⟩

/-- Nonnegativity of the primal SDP value `sdpPrimalVal P Q c`. -/
theorem PosSemidef.sdpPrimalVal_nonneg [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ sdpPrimalVal P Q c :=
  (hP.sdpDualVal_nonneg hPne hQ hc).trans (hP.sdpDualVal_le_sdpPrimalVal hPne hQ hc)

private lemma exists_dual_attaining_primal [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 ≤ t ∧ (Q - t • P).PosSemidef ∧ c * t = sdpPrimalVal P Q c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · refine ⟨0, le_rfl, by simpa only [zero_smul, sub_zero] using hQ, ?_⟩
    rw [mul_zero]; symm
    refine le_antisymm ?_ (hP.sdpPrimalVal_nonneg hPne hQ le_rfl)
    rw [sdpPrimalVal_def]
    exact csInf_le (sdpPrimalSet_bddBelow hQ 0) ⟨0, PosSemidef.zero, by simp, by simp⟩
  · set p : ℝ := sdpPrimalVal P Q c
    set t : ℝ := p / c
    have hct : c * t = p := mul_div_cancel₀ p hc_pos.ne'
    refine ⟨t, div_nonneg (hP.sdpPrimalVal_nonneg hPne hQ hc_pos.le) hc_pos.le, ?_, hct⟩
    refine posSemidef_of_isHermitian_re_dotProduct_nonneg
      (hQ.isHermitian.sub (hP.isHermitian.smul (IsSelfAdjoint.all t))) fun v ↦ ?_
    rw [re_dotProduct_sub_smul_mulVec, sub_nonneg]
    set a : ℝ := RCLike.re (star v ⬝ᵥ P *ᵥ v)
    rcases (hP.re_dotProduct_nonneg v).eq_or_lt with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm
      rw [ha0', mul_zero]; exact hQ.re_dotProduct_nonneg v
    · have ha_ne : a ≠ 0 := ha_pos.ne'
      set C : Matrix n n 𝕜 := (c / a) • vecMulVec v (star v)
      have hC_psd : C.PosSemidef :=
        (posSemidef_vecMulVec_self_star v).smul (div_nonneg hc_pos.le ha_pos.le)
      have hPC : RCLike.re (P * C).trace = c := by
        rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, RCLike.smul_re]
        exact div_mul_cancel₀ c ha_ne
      have hQC : RCLike.re (Q * C).trace = (c / a) * RCLike.re (star v ⬝ᵥ Q *ᵥ v) := by
        rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, RCLike.smul_re]
      have hp_le : p ≤ RCLike.re (Q * C).trace :=
        csInf_le (sdpPrimalSet_bddBelow hQ c) ⟨C, hC_psd, hPC.ge, rfl⟩
      rw [hQC, ← hct] at hp_le
      have h1 : c * (t * a) ≤ c * RCLike.re (star v ⬝ᵥ Q *ᵥ v) := by
        have h2 := mul_le_mul_of_nonneg_right hp_le ha_pos.le
        have h3 : (c / a) * RCLike.re (star v ⬝ᵥ Q *ᵥ v) * a =
            c * RCLike.re (star v ⬝ᵥ Q *ᵥ v) := by field_simp [ha_ne]
        linarith
      exact le_of_mul_le_mul_left h1 hc_pos

/-- **Primal–dual SDP strong duality**: for positive semidefinite `P ≠ 0`, positive semidefinite
`Q`, and `c ≥ 0`, `sdpPrimalVal P Q c = sdpDualVal P Q c`. -/
theorem PosSemidef.sdpPrimalVal_eq_sdpDualVal [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpPrimalVal P Q c = sdpDualVal P Q c := by
  obtain ⟨t, _, hsub, hct⟩ := exists_dual_attaining_primal hP hPne hQ hc
  refine le_antisymm ?_ (hP.sdpDualVal_le_sdpPrimalVal hPne hQ hc)
  rw [← hct, sdpDualVal_def]
  exact le_csSup (sdpDualSet_bddAbove hP hPne hQ hc) ⟨t, rfl, hsub⟩

/-- **Dual SDP attainment**: for positive semidefinite `P ≠ 0`, positive semidefinite `Q`, and
`c ≥ 0`, there exists `t ≥ 0` with `Q - t • P ⪰ 0` and `c * t = sdpDualVal P Q c`. -/
theorem PosSemidef.exists_sdpDualVal_attained [Finite n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 ≤ t ∧ (Q - t • P).PosSemidef ∧ c * t = sdpDualVal P Q c := by
  let _ := Fintype.ofFinite n
  rw [← hP.sdpPrimalVal_eq_sdpDualVal hPne hQ hc]
  exact exists_dual_attaining_primal hP hPne hQ hc

/-- **Primal SDP attainment**: for positive semidefinite `P ≠ 0`, positive semidefinite `Q`, and
`c ≥ 0`, the primal infimum is attained by a positive semidefinite matrix `C` (in fact of rank at
most one). -/
theorem PosSemidef.exists_sdpPrimalVal_attained [Fintype n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : Matrix n n 𝕜, C.PosSemidef ∧ c ≤ RCLike.re (P * C).trace ∧
      RCLike.re (Q * C).trace = sdpPrimalVal P Q c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · refine ⟨0, PosSemidef.zero, by simp, ?_⟩
    rw [Matrix.mul_zero, trace_zero, map_zero]; symm
    refine le_antisymm ?_ (hP.sdpPrimalVal_nonneg hPne hQ le_rfl)
    rw [sdpPrimalVal_def]
    exact csInf_le (sdpPrimalSet_bddBelow hQ 0) ⟨0, PosSemidef.zero, by simp, by simp⟩
  · obtain ⟨t, _, hM, hct⟩ := exists_dual_attaining_primal hP hPne hQ hc_pos.le
    set M : Matrix n n 𝕜 := Q - t • P
    have hnotker : ¬ LinearMap.ker M.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
      intro hker
      obtain ⟨s, hs, hsM⟩ := (hP.ker_le_iff_exists_smul_sub_posSemidef hM).mp hker
      have hfeas : (Q - (t + s⁻¹) • P).PosSemidef := by
        have heq : Q - (t + s⁻¹) • P = M - s⁻¹ • P := by dsimp only [M]; rw [add_smul]; abel
        exact heq ▸ (posSemidef_smul_sub_iff hs).mp hsM
      have hle : c * (t + s⁻¹) ≤ sdpDualVal P Q c :=
        le_csSup (sdpDualSet_bddAbove hP hPne hQ hc_pos.le) ⟨t + s⁻¹, rfl, hfeas⟩
      rw [← hP.sdpPrimalVal_eq_sdpDualVal hPne hQ hc_pos.le, ← hct] at hle
      have hpos : 0 < c * s⁻¹ := mul_pos hc_pos (inv_pos.mpr hs)
      linarith
    have hex : ∃ v : n → 𝕜, M *ᵥ v = 0 ∧ P *ᵥ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hnotker fun v hv ↦ hall v hv
    obtain ⟨v, hMv, hPv⟩ := hex
    set a : ℝ := RCLike.re (star v ⬝ᵥ P *ᵥ v)
    have ha_pos : 0 < a := posSemidef_re_dotProduct_pos_of_mulVec_ne_zero hP hPv
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hQv : RCLike.re (star v ⬝ᵥ Q *ᵥ v) = t * a := by
      have h0 : RCLike.re (star v ⬝ᵥ M *ᵥ v) = 0 := by rw [hMv, dotProduct_zero, map_zero]
      have hsub := re_dotProduct_sub_smul_mulVec P Q t v
      change RCLike.re (star v ⬝ᵥ M *ᵥ v) = RCLike.re (star v ⬝ᵥ Q *ᵥ v) - t * a at hsub
      linarith
    set C : Matrix n n 𝕜 := (c / a) • vecMulVec v (star v)
    refine ⟨C, (posSemidef_vecMulVec_self_star v).smul (div_nonneg hc_pos.le ha_pos.le), ?_, ?_⟩
    · rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, RCLike.smul_re]
      exact (div_mul_cancel₀ c ha_ne).ge
    · rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, RCLike.smul_re, hQv, ← hct]
      field_simp [ha_ne]

/-- Exact identification of the dual SDP value with `c * 2^{-D_max(P ‖ Q)}`. -/
theorem PosSemidef.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy [Finite n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpDualVal P Q c = c * invTwoPowMaxRelativeEntropy P Q := by
  let _ := Fintype.ofFinite n
  have hneBot := hP.maxRelativeEntropy_ne_bot_of_ne_zero hPne Q
  cases hD : maxRelativeEntropy P Q using EReal.rec with
  | bot => exact (hneBot hD).elim
  | top =>
    rw [invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top hD, mul_zero]
    refine le_antisymm ?_ (hP.sdpDualVal_nonneg hPne hQ hc)
    obtain ⟨t, ht_nn, hsub, hct⟩ := hP.exists_sdpDualVal_attained hPne hQ hc
    rw [← hct]
    rcases ht_nn.eq_or_lt with rfl | ht_pos
    · simp
    · have hpsd : (t⁻¹ • Q - P).PosSemidef := by
        simpa only [inv_inv] using (posSemidef_smul_sub_iff (inv_pos.mpr ht_pos)).mpr
          (by simpa only [inv_inv] using hsub)
      have hker := (hP.ker_le_iff_exists_smul_sub_posSemidef hQ).mpr ⟨t⁻¹, inv_pos.mpr ht_pos, hpsd⟩
      exact (((hP.maxRelativeEntropy_eq_top_iff hQ).mp hD) hker).elim
  | coe r =>
    rw [invTwoPowMaxRelativeEntropy_eq_of_eq_coe hD]
    refine le_antisymm ?_ ?_
    · rw [sdpDualVal_def]
      refine csSup_le (sdpDualSet_nonempty hQ c) ?_
      rintro _ ⟨t, rfl, hsub⟩
      refine mul_le_mul_of_nonneg_left ?_ hc
      rcases le_or_gt t 0 with ht0 | ht_pos
      · exact ht0.trans (Real.rpow_nonneg zero_le_two (-r))
      · have hpsd : (t⁻¹ • Q - P).PosSemidef := by
          have heq : t⁻¹ • Q - P = t⁻¹ • (Q - t • P) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
          exact heq ▸ hsub.smul (inv_nonneg.mpr ht_pos.le)
        have hlam : (((2 : ℝ) ^ Real.logb 2 t⁻¹) • Q - P).PosSemidef := by
          rwa [Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr ht_pos)]
        have hle : maxRelativeEntropy P Q ≤ (Real.logb 2 t⁻¹ : EReal) :=
          hlam.maxRelativeEntropy_le_of_le
        rw [hD, EReal.coe_le_coe_iff] at hle
        have hpow : (2 : ℝ) ^ r ≤ t⁻¹ := by
          simpa only [Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr ht_pos)] using
            (Real.rpow_le_rpow_left_iff one_lt_two).mpr hle
        rw [Real.rpow_neg zero_le_two]
        exact (le_inv_comm₀ (Real.rpow_pos_of_pos zero_lt_two r) ht_pos).mp hpow
    · have hpsd : (((2 : ℝ) ^ r) • Q - P).PosSemidef :=
        (hP.maxRelativeEntropy_le_coe_iff hQ r).mp hD.le
      have hdual : (Q - ((2 : ℝ) ^ (-r)) • P).PosSemidef := by
        rw [Real.rpow_neg zero_le_two]
        exact (posSemidef_smul_sub_iff (Real.rpow_pos_of_pos zero_lt_two r)).mp hpsd
      rw [sdpDualVal_def]
      exact le_csSup (sdpDualSet_bddAbove hP hPne hQ hc) ⟨(2 : ℝ) ^ (-r), rfl, hdual⟩

/-- Exact identification of the primal SDP value with `c * 2^{-D_max(P ‖ Q)}`. -/
theorem PosSemidef.sdpPrimalVal_eq_mul_invTwoPowMaxRelativeEntropy [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpPrimalVal P Q c = c * invTwoPowMaxRelativeEntropy P Q :=
  (hP.sdpPrimalVal_eq_sdpDualVal hPne hQ hc).trans
    (hP.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy hPne hQ hc)

/-- At `c = 1`, the dual SDP value equals `2^{-D_max(P ‖ Q)}`. -/
theorem PosSemidef.sdpDualVal_one_eq_invTwoPowMaxRelativeEntropy [Finite n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) :
    sdpDualVal P Q 1 = invTwoPowMaxRelativeEntropy P Q := by
  simpa only [one_mul] using hP.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy hPne hQ zero_le_one

/-- At `c = 1`, the primal SDP value equals `2^{-D_max(P ‖ Q)}`. -/
theorem PosSemidef.sdpPrimalVal_one_eq_invTwoPowMaxRelativeEntropy [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) :
    sdpPrimalVal P Q 1 = invTwoPowMaxRelativeEntropy P Q := by
  simpa only [one_mul] using hP.sdpPrimalVal_eq_mul_invTwoPowMaxRelativeEntropy hPne hQ zero_le_one

/-- Positive homogeneity of the dual SDP value in the trace lower bound `c ≥ 0`. -/
theorem PosSemidef.sdpDualVal_eq_mul_sdpDualVal_one [Finite n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpDualVal P Q c = c * sdpDualVal P Q 1 := by
  rw [hP.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy hPne hQ hc,
    hP.sdpDualVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ]

/-- Positive homogeneity of the primal SDP value in the trace lower bound `c ≥ 0`. -/
theorem PosSemidef.sdpPrimalVal_eq_mul_sdpPrimalVal_one [Fintype n] {P Q : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpPrimalVal P Q c = c * sdpPrimalVal P Q 1 := by
  rw [hP.sdpPrimalVal_eq_mul_invTwoPowMaxRelativeEntropy hPne hQ hc,
    hP.sdpPrimalVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ]

/-- Monotonicity of `sdpDualVal` in the second matrix argument `Q` with respect to the Loewner
order. -/
theorem PosSemidef.sdpDualVal_mono_right [Finite n] {P Q₁ Q₂ : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ₁ : Q₁.PosSemidef) (hQle : (Q₂ - Q₁).PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpDualVal P Q₁ c ≤ sdpDualVal P Q₂ c := by
  have hQ₂ : Q₂.PosSemidef := (add_sub_cancel Q₁ Q₂) ▸ hQ₁.add hQle
  rw [sdpDualVal_def, sdpDualVal_def]
  refine csSup_le_csSup (sdpDualSet_bddAbove hP hPne hQ₂ hc) (sdpDualSet_nonempty hQ₁ c) ?_
  rintro _ ⟨t, rfl, hsub⟩
  refine ⟨t, rfl, ?_⟩
  have heq : Q₂ - t • P = (Q₁ - t • P) + (Q₂ - Q₁) := by abel
  exact heq ▸ hsub.add hQle

/-- Monotonicity of `sdpPrimalVal` in the second matrix argument `Q` with respect to the Loewner
order. -/
theorem PosSemidef.sdpPrimalVal_mono_right [Fintype n] {P Q₁ Q₂ : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hPne : P ≠ 0) (hQ₁ : Q₁.PosSemidef) (hQle : (Q₂ - Q₁).PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sdpPrimalVal P Q₁ c ≤ sdpPrimalVal P Q₂ c := by
  have hQ₂ : Q₂.PosSemidef := (add_sub_cancel Q₁ Q₂) ▸ hQ₁.add hQle
  rw [hP.sdpPrimalVal_eq_sdpDualVal hPne hQ₁ hc, hP.sdpPrimalVal_eq_sdpDualVal hPne hQ₂ hc]
  exact hP.sdpDualVal_mono_right hPne hQ₁ hQle hc

end SDPDuality

/-! ### Section 4: Non-Degenerate Two-Level Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Non-commuting `2 × 2` witness with finite max-relative entropy: `P = |v⟩⟨v|` (`v = (1, 2)`) and
`Q = diag(1, 4)` are positive semidefinite, do not commute, and satisfy `D_max(P ‖ Q) = 1`,
`2^{-D_max(P ‖ Q)} = 1 / 2`, and `sdpPrimalVal P Q 1 = sdpDualVal P Q 1 = 1 / 2`. -/
theorem exists_noncommuting_maxRelativeEntropy_eq_one :
    ∃ P Q : Matrix (Fin 2) (Fin 2) 𝕜,
      P.PosSemidef ∧ P ≠ 0 ∧ Q.PosSemidef ∧ P * Q ≠ Q * P ∧
      maxRelativeEntropy P Q = ((1 : ℝ) : EReal) ∧
      invTwoPowMaxRelativeEntropy P Q = 1 / 2 ∧
      sdpDualVal P Q 1 = 1 / 2 ∧ sdpPrimalVal P Q 1 = 1 / 2 := by
  let v : Fin 2 → 𝕜 := ![1, 2]
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := vecMulVec v (star v)
  let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 4]
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
  have hPne : P ≠ 0 := by
    intro h0
    have h00 : P 0 0 = 0 := congrFun₂ h0 0 0
    simp only [P, v, vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, star_one, mul_one,
      one_ne_zero] at h00
  have hQ : Q.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnc : P * Q ≠ Q * P := by
    intro hcomm
    have h01 := congrFun₂ hcomm 0 1
    simp only [P, Q, v, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, diagonal_apply,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
      ↓reduceIte, star_one, star_ofNat, mul_zero, zero_mul, zero_add, add_zero, one_mul] at h01
    norm_num at h01
  have hD_le : maxRelativeEntropy P Q ≤ ((1 : ℝ) : EReal) := by
    have h2Q : (((2 : ℝ) ^ (1 : ℝ)) • Q - P).PosSemidef := by
      let w : Fin 2 → 𝕜 := ![1, -2]
      have heq : ((2 : ℝ) ^ (1 : ℝ)) • Q - P = vecMulVec w (star w) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [P, Q, v, w, Matrix.sub_apply, Matrix.smul_apply, Real.rpow_one,
            RCLike.real_smul_eq_coe_mul, diagonal_apply, vecMulVec_apply, Pi.star_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            zero_ne_one, one_ne_zero, ↓reduceIte, star_one, star_neg, star_ofNat,
            RCLike.ofReal_ofNat] <;> norm_num
      exact heq ▸ posSemidef_vecMulVec_self_star w
    exact h2Q.maxRelativeEntropy_le_of_le
  have hD_ge : ((1 : ℝ) : EReal) ≤ maxRelativeEntropy P Q := by
    refine le_sInf ?_
    rintro _ ⟨lam, rfl, hlam⟩
    let u : Fin 2 → 𝕜 := ![2, 1]
    have hnn := hlam.re_dotProduct_nonneg u
    have hcalc : RCLike.re (star u ⬝ᵥ (((2 : ℝ) ^ lam) • Q - P) *ᵥ u) =
        8 * (2 : ℝ) ^ lam - 16 := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re]
      have hQval : star u ⬝ᵥ Q *ᵥ u = ((8 : ℝ) : 𝕜) := by
        simp only [Q, u, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, one_ne_zero,
          ↓reduceIte, star_one, star_ofNat, zero_mul, zero_add, add_zero, one_mul,
          RCLike.ofReal_ofNat]
        norm_num
      have hPval : star u ⬝ᵥ P *ᵥ u = ((16 : ℝ) : 𝕜) := by
        simp only [P, v, u, dotProduct, mulVec, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, star_one, star_ofNat,
          one_mul, mul_one, RCLike.ofReal_ofNat]
        norm_num
      rw [hQval, hPval, RCLike.ofReal_re, RCLike.ofReal_re]; ring
    rw [hcalc] at hnn
    have h2le : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ lam := by rw [Real.rpow_one]; linarith
    exact EReal.coe_le_coe_iff.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp h2le)
  have hD : maxRelativeEntropy P Q = ((1 : ℝ) : EReal) := le_antisymm hD_le hD_ge
  have hinv : invTwoPowMaxRelativeEntropy P Q = 1 / 2 := by
    rw [invTwoPowMaxRelativeEntropy_eq_one_div_of_eq_coe hD, Real.rpow_one]
  refine ⟨P, Q, hP, hPne, hQ, hnc, hD, hinv, ?_, ?_⟩
  · rw [hP.sdpDualVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ, hinv]
  · rw [hP.sdpPrimalVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ, hinv]

/-- Non-commuting `2 × 2` witness with infinite max-relative entropy: `P = |v⟩⟨v|` (`v = (1, 1)`)
and `Q = diag(1, 0)` satisfy `¬ ker Q ≤ ker P`, `D_max(P ‖ Q) = ⊤`, `2^{-D_max(P ‖ Q)} = 0`, and
`sdpPrimalVal P Q 1 = sdpDualVal P Q 1 = 0`. -/
theorem exists_noncommuting_maxRelativeEntropy_eq_top :
    ∃ P Q : Matrix (Fin 2) (Fin 2) 𝕜,
      P.PosSemidef ∧ P ≠ 0 ∧ Q.PosSemidef ∧ P * Q ≠ Q * P ∧
      ¬ LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin ∧
      maxRelativeEntropy P Q = ⊤ ∧
      invTwoPowMaxRelativeEntropy P Q = 0 ∧
      sdpDualVal P Q 1 = 0 ∧ sdpPrimalVal P Q 1 = 0 := by
  let v : Fin 2 → 𝕜 := ![1, 1]
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := vecMulVec v (star v)
  let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
  have hPne : P ≠ 0 := by
    intro h0
    have h00 : P 0 0 = 0 := congrFun₂ h0 0 0
    simp only [P, v, vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, star_one, mul_one,
      one_ne_zero] at h00
  have hQ : Q.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnc : P * Q ≠ Q * P := by
    intro hcomm
    have h01 := congrFun₂ hcomm 0 1
    simp only [P, Q, v, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, diagonal_apply,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
      ↓reduceIte, star_one, mul_zero, zero_mul, add_zero, one_mul] at h01
  have hnotker : ¬ LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    intro hker
    let e₁ : Fin 2 → 𝕜 := ![0, 1]
    have hQe : Q *ᵥ e₁ = 0 := by
      ext i; fin_cases i <;> simp [Q, e₁, mulVec, dotProduct, Fin.sum_univ_two]
    have hPe : P *ᵥ e₁ = 0 := hker hQe
    have h1 := congrFun hPe 1
    simp only [P, v, e₁, mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, star_one, mul_one, mul_zero,
      zero_add, Pi.zero_apply, one_ne_zero] at h1
  have hD : maxRelativeEntropy P Q = ⊤ := (hP.maxRelativeEntropy_eq_top_iff hQ).mpr hnotker
  have hinv : invTwoPowMaxRelativeEntropy P Q = 0 :=
    invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top hD
  refine ⟨P, Q, hP, hPne, hQ, hnc, hnotker, hD, hinv, ?_, ?_⟩
  · rw [hP.sdpDualVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ, hinv]
  · rw [hP.sdpPrimalVal_one_eq_invTwoPowMaxRelativeEntropy hPne hQ, hinv]

end Witnesses

end Matrix
