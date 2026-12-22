module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.DomainParametrix
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Localized Parametrix Pieces and Parabolic Hölder Commutator Estimates

Provides general `HolderSpace` and `ParabolicC2HolderSpace` helpers together with explicit residual
error decompositions and `C^{1/2, 1/4}` / uniform commutator and coefficient-freezing estimates for
localized interior and flattened boundary parabolic parametrix pieces on smooth bounded domains
`Q ⊂ ℝⁿ`. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.ParabolicParametrix.mkRealHolder`,
  `PaperLib.Analysis.PDE.ParabolicParametrix.mkRealHolder_apply`,
  `PaperLib.Analysis.PDE.ParabolicParametrix.norm_mkRealHolder_le`: explicit constructor and norm
  bound for `HolderSpace α X ℝ` (`0 < α`).
* `PaperLib.Analysis.PDE.ParabolicParametrix.spatialLip_holder_bound`,
  `PaperLib.Analysis.PDE.ParabolicParametrix.timeDerivL_eq_zero_of_const_zero`,
  `PaperLib.Analysis.PDE.ParabolicParametrix.domainBump_zero_outside`: spatial Lipschitz-to-Hölder
  interpolation (`α ∈ (0, 1]`), vanishing time derivative along a zero ray, and exterior vanishing
  of scaled lattice bump functions and their first two Fréchet derivatives.
* `PaperLib.Analysis.PDE.ParabolicParametrix.int_piece_estimate`,
  `PaperLib.Analysis.PDE.ParabolicParametrix.bdry_piece_estimate`: residual error decomposition and
  `C^{1/2, 1/4}` / uniform norm bounds for interior and boundary parametrix pieces.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Springer, 1995,
  DOI: `10.1007/978-3-0348-0557-5`.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  DOI: `10.1142/3302`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.ParabolicParametrix

open Filter Function Matrix Metric Set Topology Finset TauCeti TauCeti.PDE
  ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: General `HolderSpace` and `ParabolicC2HolderSpace` helpers -/

section HolderEntryHelpers

private lemma half_pos_nn : (0 : ℝ≥0) < 1 / 2 := by norm_num

private lemma half_lt_one_nn : (1 / 2 : ℝ≥0) < 1 := by norm_num

private lemma half_le_one_nn : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

private def gradEntry {τ : ℝ} (i : Fin n)
    (G : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) G

@[simp] private lemma gradEntry_apply {τ : ℝ} (i : Fin n)
    (G : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    gradEntry i G p = G p (EuclideanSpace.single i 1) := by simp [gradEntry]

private lemma norm_euc_single_one (i : Fin n) :
    ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ 1 := by rw [PiLp.norm_single]; norm_num

private lemma norm_gradEntry_le {τ : ℝ} (i : Fin n)
    (G : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) : ‖gradEntry i G‖ ≤ ‖G‖ := by
  have hop : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (norm_euc_single_one i))
  exact ((HolderSpace.compLeftL _).le_of_opNorm_le (HolderSpace.norm_compLeftL_le _) G).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg G)).trans_eq (one_mul _))

private def hessEntry {τ : ℝ} (i l : Fin n)
    (H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
    (HolderSpace.compLeftL
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))) H)

@[simp] private lemma hessEntry_apply {τ : ℝ} (i l : Fin n)
    (H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    hessEntry i l H p = H p (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
  simp [hessEntry]

private lemma norm_hessEntry_le {τ : ℝ} (i l : Fin n)
    (H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    ‖hessEntry i l H‖ ≤ ‖H‖ := by
  have h1 : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (norm_euc_single_one l))
  have h2 : ‖ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (norm_euc_single_one i))
  exact (((HolderSpace.compLeftL _).le_of_opNorm_le (HolderSpace.norm_compLeftL_le _) _).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _))).trans <|
    ((HolderSpace.compLeftL _).le_of_opNorm_le (HolderSpace.norm_compLeftL_le _) H).trans
      ((mul_le_mul_of_nonneg_right h2 (norm_nonneg H)).trans_eq (one_mul _))

private lemma norm_hessEntry_bcf_le {τ : ℝ} (i l : Fin n)
    (H : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    ‖(hessEntry i l H).toBoundedContinuousFunction‖ ≤ ‖H.toBoundedContinuousFunction‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
  rw [HolderSpace.coe_toBoundedContinuousFunction, hessEntry_apply]
  have hcoe : ‖H p‖ ≤ ‖H.toBoundedContinuousFunction‖ := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
      H.toBoundedContinuousFunction.norm_coe_le_norm p
  calc ‖H p (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)‖
      ≤ ‖H p‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i 1‖ * ‖EuclideanSpace.single (𝕜 := ℝ) l 1‖ :=
        (H p).le_opNorm₂ _ _
    _ ≤ ‖H.toBoundedContinuousFunction‖ * 1 * 1 := by
        gcongr; exacts [norm_euc_single_one i, norm_euc_single_one l]
    _ = ‖H.toBoundedContinuousFunction‖ := by ring

/-- Constructs a real-valued `α`-Hölder function (`0 < α`) on `X` from uniform and Hölder bounds. -/
def mkRealHolder {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X] (f : X → ℝ)
    {M H : ℝ} (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) : HolderSpace α X ℝ :=
  let hw : HolderWith H.toNNReal α f := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hhold x y)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f (hw.continuous hα) M fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbd x)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hw.memHolder)

/-- Pointwise evaluation of `mkRealHolder`. -/
@[simp] lemma mkRealHolder_apply {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X]
    (f : X → ℝ) {M H : ℝ} (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) (x : X) :
    mkRealHolder hα f hH hbd hhold x = f x := by
  simp [mkRealHolder, HolderSpace.ofBoundedContinuousFunction_apply]

/-- Norm bound `‖mkRealHolder hα f hH hbd hhold‖ ≤ M + H`. -/
lemma norm_mkRealHolder_le {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X] (f : X → ℝ)
    {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) :
    ‖mkRealHolder hα f hH hbd hhold‖ ≤ M + H :=
  HolderSpace.norm_le_of_norm_le_of_norm_sub_le hM hH
    (fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)
    (fun x y ↦ by simpa [Real.norm_eq_abs] using hhold x y)

/-- Interpolates a bounded spatial Lipschitz bound into a slab `α`-Hölder bound for `α ∈ (0, 1]`. -/
lemma spatialLip_holder_bound {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (f : E → ℝ)
    {M L : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |f x| ≤ M)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ∀ p q : slab (E := E) a b,
      |f p.val.space - f q.val.space| ≤ (2 * max M L) * dist p q ^ (α : ℝ) :=
  fun p q ↦ by
    set d := ‖p.val.space - q.val.space‖
    have hA : 0 ≤ max M L := hM.trans (le_max_left M L)
    have hd : 0 ≤ d := norm_nonneg _
    have hsup : |f p.val.space - f q.val.space| ≤ 2 * max M L :=
      (abs_sub _ _).trans (by linarith [hbd p.val.space, hbd q.val.space, le_max_left M L])
    have hlip' : |f p.val.space - f q.val.space| ≤ max M L * d :=
      (hlip p.val.space q.val.space).trans (mul_le_mul_of_nonneg_right (le_max_right M L) hd)
    have hi : |f p.val.space - f q.val.space| ≤ 2 * max M L * d ^ (α : ℝ) := by
      rcases le_or_gt d 1 with hle | hgt
      · rcases eq_or_lt_of_le hd with hd0 | hd_pos
        · rw [← hd0, mul_zero] at hlip'; exact hlip'.trans (by positivity)
        · have hpow : d ≤ d ^ (α : ℝ) := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hd_pos hle (show (α : ℝ) ≤ 1 from hα₁)
          have hnn : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg hd _
          nlinarith [mul_le_mul_of_nonneg_left hpow hA]
      · have hpow : 1 ≤ d ^ (α : ℝ) :=
          Real.one_le_rpow hgt.le (show (0 : ℝ) ≤ (α : ℝ) from hα₀.le)
        nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * max M L by positivity)]
    have hsp : d ≤ dist p q := by
      simpa [d, Subtype.dist_eq, dist_eq_norm] using dist_space_le p.val q.val
    exact hi.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hsp α.coe_nonneg) (by positivity))

private lemma norm_mul_sub_const_cutoff_le {τ : ℝ}
    (φ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (φ₀ : ℝ) (η M : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {S : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hη_le : ∀ p, |η p| ≤ 1) (hη_supp : ∀ p ∉ S, η p = 0)
    (hφ_S : ∀ p ∈ S, |φ p - φ₀| ≤ δ) :
    ‖(HolderSpace.const φ₀ - φ) * (η * M)‖ ≤
      δ * (‖M‖ + (nnHolderNorm (1 / 2 : ℝ≥0) (η : _ → _) : ℝ) *
          ‖M.toBoundedContinuousFunction‖) +
        ‖φ‖ * ‖M.toBoundedContinuousFunction‖ := by
  have heq : (HolderSpace.const φ₀ - φ) * (η * M) =
      -((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (φ - HolderSpace.const φ₀)
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).compHolder₂ η M)) := by
    ext p; simp; ring
  rw [heq, norm_neg]
  exact (norm_lsmul_cutoff_sub_const_compHolder₂_le (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    φ φ₀ η M hδ (fun p ↦ by simpa [Real.norm_eq_abs] using hη_le p) hη_supp
    (fun p hp ↦ by simpa [Real.norm_eq_abs] using hφ_S p hp)).trans_eq (one_mul _)

private lemma holderSpace_diff_le_slab {α : ℝ≥0} {τ : ℝ}
    (φ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |φ p - φ q| ≤ ‖φ‖ * dist p q ^ (α : ℝ) := by
  have hh := φ.holderWith p q
  rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have h2 : (nnHolderNorm α (φ : _ → _) : ℝ) ≤ ‖φ‖ := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using φ.nnHolderNorm_le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))

private lemma parabolic_dist_slabMk_le_tau {τ_max τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_max)
    (x p₀ : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    dist (slabMk x ⟨t.val, t.property.1, t.property.2.trans hτ_le⟩)
        (slabMk p₀ ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
      ‖x - p₀‖ + Real.sqrt τ := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, space_slabMk,
    time_slabMk, time_slabMk, sub_zero, dist_eq_norm, abs_of_nonneg t.property.1]
  exact add_le_add le_rfl (by rw [Real.sqrt_le_sqrt_iff hτ.le]; exact t.property.2)

/-- Time derivative vanishes along any ray `{x} × [a, b]` where `u` is identically zero. -/
lemma timeDerivL_eq_zero_of_const_zero {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (u : ParabolicC2HolderSpace α E F hab)
    {x : E} (hu : ∀ s : Icc a b, u (slabMk x s) = 0) (t : Icc a b) :
    timeDerivL u (slabMk x t) = 0 := by
  have hd := u.hasTimeDerivWithinAt x t
  have hconst : HasDerivWithinAt (timeExtension hab.le (valueL u) x) (0 : F) (Icc a b) t.val := by
    refine (hasDerivWithinAt_const t.val (Icc a b) (0 : F)).congr (fun s hs ↦ ?_) ?_
    · rw [timeExtension_of_mem hab.le (valueL u) x ⟨s, hs⟩, valueL_apply, hu ⟨s, hs⟩]
    · rw [timeExtension_of_mem hab.le (valueL u) x t, valueL_apply, hu t]
  have huniq : UniqueDiffWithinAt ℝ (Icc a b) t.val := (uniqueDiffOn_Icc hab) t.val t.property
  have heq := huniq.eq hd hconst.hasFDerivWithinAt
  simpa using congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) heq

private lemma basis_decomp_euc' (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma norm_sum_double_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {E : Type*}
    [NormedAddCommGroup E] (f : ι₁ → ι₂ → E) {C : ℝ} (hf : ∀ i l, ‖f i l‖ ≤ C) :
    ‖∑ i : ι₁, ∑ l : ι₂, f i l‖ ≤ (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * C :=
  (norm_sum_le _ _).trans <| by
    calc ∑ i : ι₁, ‖∑ l : ι₂, f i l‖
        ≤ ∑ _i : ι₁, (Fintype.card ι₂ : ℝ) * C :=
          Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans <|
            (Finset.sum_le_sum fun l _ ↦ hf i l).trans_eq (by simp)
      _ = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * C := by simp [mul_assoc]

private lemma rpow_dist_split_le {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {d : ℝ} (hd : 0 ≤ d) (hbound : d ≤ 3 * r * Real.sqrt n + Real.sqrt τ) :
    d ^ (1 / 2 : ℝ) ≤ (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ) := by
  have h1 := (Real.rpow_le_rpow hd hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (Real.rpow_add_le_add_rpow (by positivity) (Real.sqrt_nonneg τ) (by norm_num) (by norm_num))
  have h2 : (3 * r * Real.sqrt n) ^ (1 / 2 : ℝ) =
      (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [show 3 * r * Real.sqrt n = (3 * Real.sqrt n) * r by ring,
      Real.mul_rpow (by positivity) hr.le]
  have h3 : (Real.sqrt τ) ^ (1 / 2 : ℝ) = τ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; norm_num
  linarith

private lemma coeff_freezing_err_bound {τ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (φ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (φ₀ : Fin n → Fin n → ℝ)
    (ηH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {S : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)}
    {C_φ C_r C_τ K_M V : ℝ} (hCφ : 0 ≤ C_φ) (hCr : 0 ≤ C_r) (hCτ : 0 ≤ C_τ)
    (hV : 0 ≤ V)
    (hφ_n : ∀ i l, ‖φ i l‖ ≤ C_φ) (hφ₀_bd : ∀ i l, |φ₀ i l| ≤ C_φ)
    (hη_abs : ∀ p, |ηH p| ≤ 1) (hη_supp : ∀ p ∉ S, ηH p = 0)
    (hη_nn : (nnHolderNorm (1 / 2 : ℝ≥0) (ηH : _ → _) : ℝ) ≤
      2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ))
    (hφ_S : ∀ i l, ∀ p ∈ S, |φ i l p - φ₀ i l| ≤ C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ))
    (hM_n : ∀ i l, ‖M i l‖ ≤ K_M * V)
    (hM_bcf : ∀ i l, ‖(M i l).toBoundedContinuousFunction‖ ≤ τ ^ (1 / 4 : ℝ) * V) :
    let err₁ := ∑ i : Fin n, ∑ l : Fin n, (HolderSpace.const (φ₀ i l) - φ i l) * (ηH * M i l)
    ‖err₁‖ ≤ ((n : ℝ) ^ 2 * C_r * K_M * r ^ (1 / 2 : ℝ) +
        (n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n * C_r +
          C_τ * (K_M + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) + C_φ) *
          τ ^ (1 / 4 : ℝ)) * V ∧
      ‖err₁.toBoundedContinuousFunction‖ ≤
        (n : ℝ) ^ 2 * (2 * C_φ) * τ ^ (1 / 4 : ℝ) * V := by
  intro err₁
  set B := domainLatticeBumpConst n
  have hB_nn : 0 ≤ B := by linarith [one_le_domainLatticeBumpConst n]
  have hτ_le1 : τ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hτ.le hτ1 (by norm_num)
  have hrr : r ^ (1 / 2 : ℝ) * r⁻¹ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow hr.le (inv_nonneg.mpr hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow]
  refine ⟨?_, ?_⟩
  · have hterm : ∀ i l : Fin n,
        ‖(HolderSpace.const (φ₀ i l) - φ i l) * (ηH * M i l)‖ ≤
          (C_r * K_M * r ^ (1 / 2 : ℝ) +
            (2 * B * C_r + C_τ * (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ)) + C_φ) *
              τ ^ (1 / 4 : ℝ)) * V := fun i l ↦ by
      have hm := norm_mul_sub_const_cutoff_le (φ i l) (φ₀ i l) ηH (M i l) (S := S)
        (δ := C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) (by positivity) hη_abs hη_supp
        (hφ_S i l)
      have hM1 : ‖M i l‖ + (nnHolderNorm (1 / 2 : ℝ≥0) (ηH : _ → _) : ℝ) *
          ‖(M i l).toBoundedContinuousFunction‖ ≤
          (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V := by
        have h1 := mul_le_mul hη_nn (hM_bcf i l) (norm_nonneg _) (by positivity)
        linarith [hM_n i l]
      have hlt : K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ) ≤
          K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hτ_le1 (by positivity : 0 ≤ 2 * B * r⁻¹ ^ (1 / 2 : ℝ))
        linarith
      have h1 : (C_r * r ^ (1 / 2 : ℝ)) *
          (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V =
          C_r * K_M * r ^ (1 / 2 : ℝ) * V +
            2 * B * C_r * (r ^ (1 / 2 : ℝ) * r⁻¹ ^ (1 / 2 : ℝ)) * τ ^ (1 / 4 : ℝ) * V := by ring
      have hcross : (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
          ((K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) ≤
          C_r * K_M * r ^ (1 / 2 : ℝ) * V +
            (2 * B * C_r + C_τ * (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ))) * τ ^ (1 / 4 : ℝ) * V := by
        rw [show (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
            ((K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) =
            (C_r * r ^ (1 / 2 : ℝ)) *
              (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V +
            C_τ * (K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) *
              τ ^ (1 / 4 : ℝ) * V by ring, h1, hrr, mul_one]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt hCτ)
          (mul_nonneg (Real.rpow_nonneg hτ.le (1 / 4 : ℝ)) hV)
        linarith
      have hφ_t : ‖φ i l‖ * ‖(M i l).toBoundedContinuousFunction‖ ≤ C_φ * τ ^ (1 / 4 : ℝ) * V :=
        (mul_le_mul (hφ_n i l) (hM_bcf i l) (norm_nonneg (M i l).toBoundedContinuousFunction)
          hCφ).trans_eq (by ring)
      calc ‖(HolderSpace.const (φ₀ i l) - φ i l) * (ηH * M i l)‖
          ≤ (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
              ((K_M + 2 * B * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) +
              C_φ * τ ^ (1 / 4 : ℝ) * V :=
            hm.trans (add_le_add (mul_le_mul_of_nonneg_left hM1 (by positivity)) hφ_t)
        _ ≤ _ := by linarith
    simpa [err₁, Fintype.card_fin, sq] using
      (norm_sum_double_le _ hterm).trans_eq (by simp [Fintype.card_fin]; ring)
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [HolderSpace.coe_toBoundedContinuousFunction]
    simp only [err₁, HolderSpace.sum_apply, HolderSpace.mul_apply, HolderSpace.sub_apply,
      HolderSpace.const_apply]
    have hterm : ∀ i l : Fin n,
        ‖(φ₀ i l - φ i l p) * (ηH p * M i l p)‖ ≤ 2 * C_φ * τ ^ (1 / 4 : ℝ) * V := fun i l ↦ by
      have ha1 : |φ i l p| ≤ C_φ := by
        have h1 : |φ i l p| = ‖φ i l p‖ := (Real.norm_eq_abs _).symm
        rw [h1]; exact ((φ i l).norm_apply_le p).trans (hφ_n i l)
      have hdiff : |φ₀ i l - φ i l p| ≤ 2 * C_φ := (abs_sub _ _).trans (by linarith [hφ₀_bd i l])
      have hm_abs : |M i l p| ≤ τ ^ (1 / 4 : ℝ) * V := by
        have h1 : |M i l p| = ‖(M i l).toBoundedContinuousFunction p‖ := by
          rw [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs]
        rw [h1]; exact ((M i l).toBoundedContinuousFunction.norm_coe_le_norm p).trans (hM_bcf i l)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |φ₀ i l - φ i l p| * (|ηH p| * |M i l p|)
          ≤ (2 * C_φ) * (1 * (τ ^ (1 / 4 : ℝ) * V)) :=
            mul_le_mul hdiff (mul_le_mul (hη_abs p) hm_abs (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = 2 * C_φ * τ ^ (1 / 4 : ℝ) * V := by ring
    simpa [Fintype.card_fin, sq] using
      (norm_sum_double_le (fun i l ↦ (φ₀ i l - φ i l p) * (ηH p * M i l p)) hterm).trans_eq
        (by simp [Fintype.card_fin]; ring)

end HolderEntryHelpers
/-! ### Section 2: Interior and boundary parametrix pieces and residual estimates -/
section ParametrixPieces

/-- Vanishing of `domainLatticeBump r j` and its first two derivatives outside
`closedBall (domainLatticeCenter r j) (2 * r * √n)`. -/
lemma domainBump_zero_outside {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)) :
    domainLatticeBump r j x = 0 ∧
      fderiv ℝ (domainLatticeBump r j) x = 0 ∧
      fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) x = 0 := by
  have hgt : r * Real.sqrt n < ‖x - domainLatticeCenter r j‖ := by
    have hge : 2 * r * Real.sqrt n < ‖x - domainLatticeCenter r j‖ := by
      simpa [mem_closedBall, dist_eq_norm] using hx
    have hnn : 0 ≤ r * Real.sqrt n := by positivity
    linarith
  have hev : domainLatticeBump r j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) |
        r * Real.sqrt n < ‖y - domainLatticeCenter r j‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [hopen.mem_nhds hgt] with y hy
    by_contra hne
    exact not_le.mpr hy (norm_sub_domainLatticeCenter_le hr hne)
  refine ⟨hev.eq_of_nhds, ?_, ?_⟩
  · rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  · have hev1 : fderiv ℝ (domainLatticeBump r j) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy]; exact fderiv_const_apply 0
    rw [hev1.fderiv_eq]; exact fderiv_const_apply 0

private lemma err_zero_outside_bump {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ) :
    ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
      valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) p = 0 ∧
      (∀ i, gradEntry i (spatialFDerivHolderL half_le_one_nn (domainBumpC2 hτ hr j)) p = 0) ∧
      (∀ i l, hessEntry i l (spatialSecondFDerivL (domainBumpC2 hτ hr j)) p = 0) := by
  intro p hp
  obtain ⟨hη0, hD10, hD20⟩ := domainBump_zero_outside hr j hp
  refine ⟨by simp only [valueHolderL_apply, domainBumpC2_apply, hη0],
    fun i ↦ by
      simp only [gradEntry_apply, spatialFDerivHolderL_apply, spatialFDerivL_domainBumpC2, hD10,
        _root_.zero_apply],
    fun i l ↦ ?_⟩
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [hessEntry_apply, spatialSecondFDerivL_domainBumpC2]
  simp only [space_slabMk] at hD20
  simp only [hD20, _root_.zero_apply]

private lemma sum_norm_grad_bound {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖valueHolderL half_le_one_nn v‖ ≤ 24 * τ ^ (1 / 4 : ℝ) * ‖v‖ ∧
    (∀ i : Fin n, ‖gradEntry i (spatialFDerivHolderL half_le_one_nn v)‖ ≤
      24 * τ ^ (1 / 4 : ℝ) * ‖v‖) ∧
    (∀ i l : Fin n, ‖hessEntry i l (spatialSecondFDerivL v)‖ ≤ ‖v‖) ∧
    (∀ i l : Fin n, ‖(hessEntry i l (spatialSecondFDerivL v)).toBoundedContinuousFunction‖ ≤
      τ ^ (1 / 4 : ℝ) * ‖v‖) := by
  have hval : ‖valueL v‖ ≤ τ * ‖v‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := timeExtension hτ.le (valueL v) x)
      (f' := fun s ↦ timeExtension hτ.le (timeDerivL v) x s)
      (s := Icc (0 : ℝ) τ) (C := ‖v‖)
      (fun s hs ↦ by
        simpa only [timeExtension_def, projIcc_of_mem hτ.le hs, valueL_apply] using
          v.hasTimeDerivWithinAt x ⟨s, hs⟩)
      (fun s _ ↦ by
        rw [timeExtension_def]
        exact ((timeDerivL v).norm_apply_le _).trans (norm_timeDerivL_le v))
      (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.le) t.property
    rw [timeExtension_of_mem hτ.le (valueL v) x t,
      timeExtension_of_mem hτ.le (valueL v) x ⟨0, left_mem_Icc.mpr hτ.le⟩,
      valueL_apply, valueL_apply, hv0 x, sub_zero, sub_zero,
      Real.norm_of_nonneg t.property.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg v)).trans_eq
      (mul_comm _ _))
  let ε : ℝ := Real.sqrt τ
  have hε : 0 < ε := Real.sqrt_pos.mpr hτ
  have habs := norm_valueHolderL_add_norm_spatialFDerivHolderL_le half_le_one_nn v hε
    (Real.sqrt_le_one.mpr hτ1)
  have hpow1 : ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = τ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; congr 1; norm_num
  have hpow2 : ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * τ = τ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    conv_lhs => rhs; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; norm_num
  have hlow : ‖valueHolderL half_le_one_nn v‖ + ‖spatialFDerivHolderL half_le_one_nn v‖ ≤
      24 * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
    have hmul := mul_le_mul_of_nonneg_left hval
      (by positivity : 0 ≤ 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))))
    calc ‖valueHolderL half_le_one_nn v‖ + ‖spatialFDerivHolderL half_le_one_nn v‖
        ≤ 7 * ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖v‖ +
            17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * (τ * ‖v‖) := by linarith
      _ = 7 * ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖v‖ +
            17 * (ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * τ) * ‖v‖ := by ring
      _ = 24 * τ ^ (1 / 4 : ℝ) * ‖v‖ := by rw [hpow1, hpow2]; ring
  refine ⟨by linarith [norm_nonneg (spatialFDerivHolderL half_le_one_nn v)],
    fun i ↦ (norm_gradEntry_le i _).trans
      (by linarith [norm_nonneg (valueHolderL half_le_one_nn v)]),
    fun i l ↦ (norm_hessEntry_le i l _).trans (norm_spatialSecondFDerivL_le v),
    fun i l ↦ (norm_hessEntry_bcf_le i l _).trans (by
      convert norm_spatialSecondFDerivL_bcf_le_of_zero_init hτ v hv0 using 2
      norm_num)⟩

private lemma bump_holder_bounds {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ) :
    ‖valueHolderL half_le_one_nn (domainBumpC2 hτ hr j)‖ ≤
        1 + 2 * max 1 (domainBumpBound n r) ∧
    (∀ i, ‖gradEntry i (spatialFDerivHolderL half_le_one_nn (domainBumpC2 hτ hr j))‖ ≤
        3 * domainBumpBound n r) ∧
    (∀ i l, ‖hessEntry i l (spatialSecondFDerivL (domainBumpC2 hτ hr j))‖ ≤
        1 + 3 * domainBumpBound n r) ∧
    (nnHolderNorm (1 / 2 : ℝ≥0)
        (valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) : _ → _) : ℝ) ≤
      2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ) :=
  ⟨norm_valueHolderL_domainBumpC2_le hτ hr j,
    fun i ↦ (norm_gradEntry_le i _).trans (norm_spatialFDerivHolderL_domainBumpC2_le hτ hr j),
    fun i l ↦ (norm_hessEntry_le i l _).trans
      ((norm_spatialSecondFDerivL_le _).trans (norm_domainBumpC2_le hτ hr j)),
    nnHolderNorm_domainBumpC2_le hτ hr j⟩

private lemma commutator_lower_order_bound {τ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (aτ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖aτ i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖bτ i‖) ≤ M_b)
    (hc_bd : ‖cτ‖ ≤ M_c) (j : Fin n → ℤ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    let ηC2 := domainBumpC2 hτ hr j
    let ηH := valueHolderL half_le_one_nn ηC2
    let Dη := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn ηC2)
    let D2η := fun i l ↦ hessEntry i l (spatialSecondFDerivL ηC2)
    let Dw := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn w)
    let wH := valueHolderL half_le_one_nn w
    ‖-(∑ i : Fin n, ∑ l : Fin n, aτ i l *
          (Dη i * Dw l + Dη l * Dw i + D2η i l * wH)) -
        (∑ i : Fin n, bτ i * (ηH * Dw i + Dη i * wH)) -
        cτ * (ηH * wH)‖ ≤
      ((n : ℝ) ^ 2 * M_a0 * 24 *
          (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 *
          (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
  intro ηC2 ηH Dη D2η Dw wH
  obtain ⟨hwH_n, hDw_n, _, _⟩ := sum_norm_grad_bound hτ hτ1 w hw0
  obtain ⟨hη_n, hDη_n, hD2η_n, _⟩ := bump_holder_bounds hτ hr j
  have hDB_nn : 0 ≤ domainBumpBound n r := domainBumpBound_nonneg hr
  have ha_t : ‖∑ i : Fin n, ∑ l : Fin n, aτ i l *
      (Dη i * Dw l + Dη l * Dw i + D2η i l * wH)‖ ≤
      (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    have hterm : ∀ i l : Fin n,
        ‖aτ i l * (Dη i * Dw l + Dη l * Dw i + D2η i l * wH)‖ ≤
          M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) *
            τ ^ (1 / 4 : ℝ) * ‖w‖ := fun i l ↦ by
      have h1a : ‖Dη i * Dw l‖ ≤
          (3 * domainBumpBound n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hDη_n i) (hDw_n l) (norm_nonneg (Dw l)) (mul_nonneg (by norm_num) hDB_nn))
      have h1b : ‖Dη l * Dw i‖ ≤
          (3 * domainBumpBound n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hDη_n l) (hDw_n i) (norm_nonneg (Dw i)) (mul_nonneg (by norm_num) hDB_nn))
      have h2 : ‖D2η i l * wH‖ ≤
          (1 + 3 * domainBumpBound n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (hD2η_n i l) hwH_n (norm_nonneg wH) (by positivity))
      have h12 : ‖Dη i * Dw l + Dη l * Dw i + D2η i l * wH‖ ≤
          24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) *
            τ ^ (1 / 4 : ℝ) * ‖w‖ :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
      exact (norm_mul_le _ _).trans
        ((mul_le_mul (ha_bd i l) h12
          (norm_nonneg (Dη i * Dw l + Dη l * Dw i + D2η i l * wH))
          hMa0).trans_eq (by ring))
    simpa [Fintype.card_fin, sq] using
      (norm_sum_double_le _ hterm).trans_eq (by simp [Fintype.card_fin]; ring)
  have hb_t : ‖∑ i : Fin n, bτ i * (ηH * Dw i + Dη i * wH)‖ ≤
      M_b * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin n, ‖bτ i * (ηH * Dw i + Dη i * wH)‖ ≤
        ‖bτ i‖ * (24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) *
          τ ^ (1 / 4 : ℝ) * ‖w‖) := fun i ↦ by
      have h1 : ‖ηH * Dw i‖ ≤
          (1 + 2 * max 1 (domainBumpBound n r)) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hη_n (hDw_n i) (norm_nonneg (Dw i)) (by positivity))
      have h2 : ‖Dη i * wH‖ ≤
          (3 * domainBumpBound n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hDη_n i) hwH_n (norm_nonneg wH) (mul_nonneg (by norm_num) hDB_nn))
      exact (norm_mul_le _ _).trans
        (mul_le_mul le_rfl ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (norm_nonneg _))
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hb_bd (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [hDB_nn, le_max_left 1 (domainBumpBound n r)]))
      (Real.rpow_nonneg hτ.le _)) (norm_nonneg w))).trans_eq (by ring)
  have hc_t : ‖cτ * (ηH * wH)‖ ≤
      M_c * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    have h1 := (norm_mul_le ηH wH).trans
      (mul_le_mul hη_n hwH_n (norm_nonneg wH) (by positivity))
    have h2 : ‖cτ * (ηH * wH)‖ ≤
        M_c * ((1 + 2 * max 1 (domainBumpBound n r)) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖)) :=
      (norm_mul_le cτ (ηH * wH)).trans (mul_le_mul hc_bd h1 (norm_nonneg _) hMc)
    have h3 : 1 + 2 * max 1 (domainBumpBound n r) ≤
        1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r :=
      le_add_of_nonneg_right (by positivity)
    exact (h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3 (by positivity)) hMc)).trans_eq (by ring)
  exact ((norm_sub_le _ _).trans <| add_le_add
    ((norm_sub_le _ _).trans <| add_le_add ((norm_neg _).le.trans ha_t) hb_t)
    hc_t).trans_eq (by ring)

private lemma coeff_err_apply {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a M : Fin n → Fin n → HolderSpace α X ℝ) (A : Fin n → Fin n → ℝ)
    (η : HolderSpace α X ℝ) (p : X) :
    (∑ i : Fin n, ∑ l : Fin n,
      (HolderSpace.const (α := α) (X := X) (A i l) - a i l) * (η * M i l)) p =
      ∑ i : Fin n, ∑ l : Fin n, (A i l - a i l p) * (η p * M i l p) := by
  simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, HolderSpace.sub_apply,
    HolderSpace.const_apply]

private lemma commutator_err_apply {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a D2η : Fin n → Fin n → HolderSpace α X ℝ) (b Dη Dv : Fin n → HolderSpace α X ℝ)
    (c η v : HolderSpace α X ℝ) (p : X) :
    (-(∑ i : Fin n, ∑ l : Fin n, a i l * (Dη i * Dv l + Dη l * Dv i + D2η i l * v)) -
      (∑ i : Fin n, b i * (η * Dv i + Dη i * v)) - c * (η * v)) p =
      -(∑ i : Fin n, ∑ l : Fin n, a i l p *
        (Dη i p * Dv l p + Dη l p * Dv i p + D2η i l p * v p)) -
        (∑ i : Fin n, b i p * (η p * Dv i p + Dη i p * v p)) - c p * (η p * v p) := by
  simp only [HolderSpace.sub_apply, HolderSpace.neg_apply, HolderSpace.sum_apply,
    HolderSpace.add_apply, HolderSpace.mul_apply]

private lemma hess_err_apply {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a : Fin n → Fin n → HolderSpace α X ℝ) (η : HolderSpace α X ℝ)
    (H : Fin n → Fin n → Fin n → HolderSpace α X ℝ) (Dv : Fin n → HolderSpace α X ℝ) (p : X) :
    (-(∑ i : Fin n, ∑ l : Fin n, a i l * (η * ∑ m : Fin n, H i l m * Dv m))) p =
      -(∑ i : Fin n, ∑ l : Fin n, a i l p * (η p * ∑ m : Fin n, H i l m p * Dv m p)) := by
  simp only [HolderSpace.neg_apply, HolderSpace.sum_apply, HolderSpace.mul_apply]

private lemma int_pde_split {τ : ℝ} (hτ : 0 < τ)
    (aτ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A₀ : Fin n → Fin n → ℝ)
    (ηC2 v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g err₁ err₂ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (hv_pde : euclideanParabolicOperatorL half_le_one_nn (fun i l ↦ HolderSpace.const (A₀ i l))
      0 0 v = g)
    (hη_dt : timeDerivL ηC2 p = 0)
    (herr₁_eq : err₁ p = ∑ i : Fin n, ∑ l : Fin n, (A₀ i l - aτ i l p) *
      (valueL ηC2 p * (spatialSecondFDerivL v p (EuclideanSpace.single i 1))
        (EuclideanSpace.single l 1)))
    (herr₂_eq : err₂ p =
      -(∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (spatialFDerivL ηC2 p (EuclideanSpace.single i 1) *
          spatialFDerivL v p (EuclideanSpace.single l 1) +
        spatialFDerivL ηC2 p (EuclideanSpace.single l 1) *
          spatialFDerivL v p (EuclideanSpace.single i 1) +
        (spatialSecondFDerivL ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * valueL v p)) -
      (∑ i : Fin n, bτ i p * (valueL ηC2 p * spatialFDerivL v p (EuclideanSpace.single i 1) +
        spatialFDerivL ηC2 p (EuclideanSpace.single i 1) * valueL v p)) -
      cτ p * (valueL ηC2 p * valueL v p)) :
    (euclideanParabolicOperatorL half_le_one_nn aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ half_le_one_nn ηC2 v) -
      valueHolderL half_le_one_nn ηC2 * g) p = (err₁ + err₂) p := by
  have hv_p := congrArg (fun φ : HolderSpace _ _ _ ↦ φ p) hv_pde
  rw [euclideanParabolicOperatorL_apply] at hv_p
  simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at hv_p
  have hmain : valueL ηC2 p * (∑ i : Fin n, ∑ l : Fin n, A₀ i l *
        (spatialSecondFDerivL v p (EuclideanSpace.single i 1)) (EuclideanSpace.single l 1)) -
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p * (valueL ηC2 p *
        (spatialSecondFDerivL v p (EuclideanSpace.single i 1)) (EuclideanSpace.single l 1)) =
      err₁ p := by
    rw [herr₁_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS_a3 : ((∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (spatialFDerivL ηC2 p (EuclideanSpace.single i 1) *
          spatialFDerivL v p (EuclideanSpace.single l 1)) +
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (spatialFDerivL ηC2 p (EuclideanSpace.single l 1) *
          spatialFDerivL v p (EuclideanSpace.single i 1))) +
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        ((spatialSecondFDerivL ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * valueL v p)) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (spatialFDerivL ηC2 p (EuclideanSpace.single i 1) *
          spatialFDerivL v p (EuclideanSpace.single l 1) +
        spatialFDerivL ηC2 p (EuclideanSpace.single l 1) *
          spatialFDerivL v p (EuclideanSpace.single i 1) +
        (spatialSecondFDerivL ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * valueL v p) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hS_b : (∑ i : Fin n, bτ i p * (valueL ηC2 p *
        spatialFDerivL v p (EuclideanSpace.single i 1)) +
      ∑ i : Fin n, bτ i p * (spatialFDerivL ηC2 p (EuclideanSpace.single i 1) *
        valueL v p)) =
      ∑ i : Fin n, bτ i p * (valueL ηC2 p * spatialFDerivL v p (EuclideanSpace.single i 1) +
        spatialFDerivL ηC2 p (EuclideanSpace.single i 1) * valueL v p) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have h_assoc : ∀ A B C D : ℝ, ((A + B) + (C + D)) = A + ((B + C) + D) := fun _ _ _ _ ↦ by ring
  have h_alg : ∀ x0 x1 x2 x3 x4 x5 x6 : ℝ,
      x0 * x1 - (x2 + x3 + x4 + x5) - x0 * (x1 - x6) = (x0 * x6 - x2) + (-x3 - x4 - x5) :=
    fun _ _ _ _ _ _ _ ↦ by ring
  rw [HolderSpace.sub_apply, euclideanParabolicOperatorL_apply, HolderSpace.mul_apply, ← hv_p,
    valueHolderL_apply]
  simp only [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
    hη_dt, zero_mul, add_zero, mul_add, Finset.sum_add_distrib, HolderSpace.add_apply]
  rw [h_assoc (∑ i, ∑ l, aτ i l p * (valueL ηC2 p * _)), hS_a3, hS_b, ← hmain, herr₂_eq]
  exact h_alg _ _ _ _ _ _ _

/-- Residual error decomposition and norm bounds for an interior parametrix piece. -/
lemma int_piece_estimate {τ_max τ r : ℝ} (hτ_max : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_le : τ ≤ τ_max) (hr : 0 < r)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - domainLatticeCenter r j‖ ≤ r * Real.sqrt n)
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hv_pde : euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun i l ↦ HolderSpace.const
        (a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)))
      0 0 v = g) :
    ∃ err : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) → err p = 0) ∧
      (euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun i l ↦ restrictSlabHolder hτ_le (a i l))
          (fun i ↦ restrictSlabHolder hτ_le (b i))
          (restrictSlabHolder hτ_le c)
          ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (domainBumpC2 hτ hr j) v) -
        valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j) * g = err) ∧
      ‖err‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        ((n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
            M_a0 * (1 + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
          (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          τ ^ (1 / 4 : ℝ)) * ‖v‖ ∧
      ‖err.toBoundedContinuousFunction‖ ≤
        ((n : ℝ) ^ 2 * (2 * M_a0) +
          (n : ℝ) ^ 2 * M_a0 * 24 * (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
          τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hτ1 : τ ≤ 1 := hτ_le.trans hτ_max
  let ηC2 := domainBumpC2 hτ hr j
  let ηH := valueHolderL half_le_one_nn ηC2
  let aτ := fun i l ↦ restrictSlabHolder hτ_le (a i l)
  let bτ := fun i ↦ restrictSlabHolder hτ_le (b i)
  let cτ := restrictSlabHolder hτ_le c
  let D2v := fun i l ↦ hessEntry i l (spatialSecondFDerivL v)
  let Dv := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn v)
  let vH := valueHolderL half_le_one_nn v
  let Dη := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn ηC2)
  let D2η := fun i l ↦ hessEntry i l (spatialSecondFDerivL ηC2)
  let A₀ := fun i l ↦ a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
  let err₁ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ i : Fin n, ∑ l : Fin n, (HolderSpace.const (A₀ i l) - aτ i l) * (ηH * D2v i l)
  let err₂ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    -(∑ i : Fin n, ∑ l : Fin n, aτ i l *
        (Dη i * Dv l + Dη l * Dv i + D2η i l * vH)) -
      (∑ i : Fin n, bτ i * (ηH * Dv i + Dη i * vH)) -
      cτ * (ηH * vH)
  have haτ_n : ∀ i l, ‖aτ i l‖ ≤ M_a0 := fun i l ↦
    (norm_restrictSlabHolder_le hτ_le (a i l)).trans (ha_bd i l)
  have hbτ_n : (∑ i : Fin n, ‖bτ i‖) ≤ M_b :=
    (Finset.sum_le_sum fun i _ ↦ norm_restrictSlabHolder_le hτ_le (b i)).trans hb_bd
  have hcτ_n : ‖cτ‖ ≤ M_c := (norm_restrictSlabHolder_le hτ_le c).trans hc_bd
  have herr2_n := commutator_lower_order_bound hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMc
    haτ_n hbτ_n hcτ_n j v hv0
  obtain ⟨_, _, hD2_n, hD2_bcf⟩ := sum_norm_grad_bound hτ hτ1 v hv0
  obtain ⟨_, _, _, hη_nn⟩ := bump_holder_bounds hτ hr j
  have ha_diff : ∀ i l, ∀ p ∈ {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ |
        p.val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)},
      |aτ i l p - A₀ i l| ≤
        M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + M_a0 * τ ^ (1 / 4 : ℝ) := by
    intro i l p hp
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    change (slabMk x t).val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) at hp
    rw [space_slabMk, mem_closedBall, dist_eq_norm] at hp
    have hxp : ‖x - p_j‖ ≤ 3 * r * Real.sqrt n :=
      ((norm_add_le (x - domainLatticeCenter r j) (domainLatticeCenter r j - p_j)).trans'
        (by simp [sub_eq_add_neg, add_assoc])).trans
        (by rw [norm_sub_rev (domainLatticeCenter r j) p_j]; linarith)
    let t' : Icc (0 : ℝ) τ_max := ⟨t.val, t.property.1, t.property.2.trans hτ_le⟩
    have hdist : dist (slabMk x t') (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
        3 * r * Real.sqrt n + Real.sqrt τ :=
      (parabolic_dist_slabMk_le_tau hτ hτ_le x p_j t).trans (add_le_add hxp le_rfl)
    have hd := holderSpace_diff_le_slab (a i l) (slabMk x t')
      (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    simp only [restrictSlabHolder_apply, A₀, aτ]
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hd
    exact (hd.trans (mul_le_mul (ha_bd i l) (rpow_dist_split_le hτ hr dist_nonneg hdist)
      (Real.rpow_nonneg dist_nonneg _) hMa0)).trans_eq (by ring)
  obtain ⟨herr1_n, herr1_sup⟩ := coeff_freezing_err_bound hτ hτ1 hr aτ A₀ ηH D2v
    (S := {p | p.val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)})
    (C_φ := M_a0) (C_r := M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) (C_τ := M_a0) (K_M := 1)
    hMa0 (by positivity) hMa0 (norm_nonneg v) haτ_n
    (fun i l ↦ by simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l))
    (fun p ↦ by
      simp only [ηH, ηC2, valueHolderL_apply, domainBumpC2_apply]
      exact abs_le.mpr ⟨by linarith [domainLatticeBump_nonneg r j p.val.space],
        domainLatticeBump_le_one r j p.val.space⟩)
    (fun p hp ↦ (err_zero_outside_bump hτ hr j p hp).1) hη_nn ha_diff
    (fun i l ↦ (hD2_n i l).trans_eq (one_mul _).symm) hD2_bcf
  refine ⟨err₁ + err₂, fun p hp ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨hηp, hD1p, hD2p⟩ := err_zero_outside_bump hτ hr j p hp
    rw [HolderSpace.add_apply, coeff_err_apply, commutator_err_apply]
    simp [ηH, Dη, D2η, ηC2, hηp, hD1p, hD2p]
  · ext p
    refine int_pde_split hτ aτ bτ cτ A₀ ηC2 v g err₁ err₂ p hv_pde
      (by simp [ηC2, timeDerivL_domainBumpC2])
      (by rw [coeff_err_apply]; simp only [ηH, D2v, valueHolderL_apply, hessEntry_apply])
      (by rw [commutator_err_apply]; simp only [ηH, Dη, D2η, Dv, vH, valueHolderL_apply,
        spatialFDerivHolderL_apply, gradEntry_apply, hessEntry_apply])
  · exact ((norm_add_le err₁ err₂).trans (add_le_add herr1_n herr2_n)).trans_eq (by ring)
  · rw [HolderSpace.toBoundedContinuousFunction_add]
    exact ((norm_add_le _ _).trans (add_le_add herr1_sup
      (err₂.norm_toBoundedContinuousFunction_le.trans herr2_n))).trans_eq (by ring)

private lemma bdry_pde_split {τ : ℝ} (hτ : 0 < τ)
    (aτ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ηC2 w v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (J_mat : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (H_vec : Fin n → Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (D2v_m : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (Dv_m : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (a_eff : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A_flat : Fin n → Fin n → ℝ)
    (err₁ err_hess err₂ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (hη_dt : timeDerivL ηC2 (slabMk x t) = 0)
    (hw_dt : timeDerivL w (slabMk x t) = timeDerivL v (slabMk y t))
    (hD2_exp : ∀ i l : Fin n,
      spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
        (∑ m : Fin n, ∑ q : Fin n,
          J_mat m i (slabMk x t) * J_mat q l (slabMk x t) * D2v_m m q (slabMk x t)) +
        ∑ m : Fin n, H_vec i l m (slabMk x t) * Dv_m m (slabMk x t))
    (hcomm : ∑ m : Fin n, ∑ q : Fin n, a_eff m q (slabMk x t) * D2v_m m q (slabMk x t) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) * ∑ m : Fin n, ∑ q : Fin n,
        J_mat m i (slabMk x t) * J_mat q l (slabMk x t) * D2v_m m q (slabMk x t))
    (hD2m_eq : ∀ m q, D2v_m m q (slabMk x t) =
      spatialSecondFDerivL v (slabMk y t) (EuclideanSpace.single m 1) (EuclideanSpace.single q 1))
    (hv_p : timeDerivL v (slabMk y t) - ∑ m : Fin n, ∑ q : Fin n, A_flat m q *
      (spatialSecondFDerivL v (slabMk y t) (EuclideanSpace.single m 1))
        (EuclideanSpace.single q 1) = g (slabMk x t))
    (herr₁_eq : err₁ (slabMk x t) = ∑ m : Fin n, ∑ q : Fin n,
      (A_flat m q - a_eff m q (slabMk x t)) * (valueL ηC2 (slabMk x t) * D2v_m m q (slabMk x t)))
    (herr_hess_eq : err_hess (slabMk x t) = -(∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
      (valueL ηC2 (slabMk x t) * ∑ m : Fin n, H_vec i l m (slabMk x t) * Dv_m m (slabMk x t))))
    (herr₂_eq : err₂ (slabMk x t) =
      -(∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
        (spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) *
          spatialFDerivL w (slabMk x t) (EuclideanSpace.single l 1) +
        spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single l 1) *
          spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
        (spatialSecondFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * valueL w (slabMk x t))) -
      (∑ i : Fin n, bτ i (slabMk x t) *
        (valueL ηC2 (slabMk x t) * spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
        spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) * valueL w (slabMk x t))) -
      cτ (slabMk x t) * (valueL ηC2 (slabMk x t) * valueL w (slabMk x t))) :
    (euclideanParabolicOperatorL half_le_one_nn aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ half_le_one_nn ηC2 w) -
      valueHolderL half_le_one_nn ηC2 * g) (slabMk x t) =
      (err₁ + err_hess + err₂) (slabMk x t) := by
  have hmain : valueL ηC2 (slabMk x t) * (∑ m : Fin n, ∑ q : Fin n, A_flat m q *
      spatialSecondFDerivL v (slabMk y t) (EuclideanSpace.single m 1)
        (EuclideanSpace.single q 1)) -
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) * (valueL ηC2 (slabMk x t) *
        ∑ m : Fin n, ∑ q : Fin n, J_mat m i (slabMk x t) * J_mat q l (slabMk x t) *
          D2v_m m q (slabMk x t)) = err₁ (slabMk x t) := by
    have hmul : ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) * (valueL ηC2 (slabMk x t) *
        ∑ m : Fin n, ∑ q : Fin n, J_mat m i (slabMk x t) * J_mat q l (slabMk x t) *
          D2v_m m q (slabMk x t)) =
        valueL ηC2 (slabMk x t) * ∑ m : Fin n, ∑ q : Fin n,
          a_eff m q (slabMk x t) * D2v_m m q (slabMk x t) := by
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hmul, herr₁_eq]
    simp_rw [← hD2m_eq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [HolderSpace.sub_apply, euclideanParabolicOperatorL_apply, HolderSpace.mul_apply, ← hv_p,
    valueHolderL_apply]
  simp only [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.compParabolicC2Holder₂_apply,
    ContinuousLinearMap.mul_apply', hη_dt, hw_dt, zero_mul, add_zero]
  simp_rw [hD2_exp, mul_add, Finset.sum_add_distrib]
  simp only [HolderSpace.add_apply]
  rw [herr_hess_eq, herr₂_eq, ← hmain]
  have hb_eq : (∑ i : Fin n, bτ i (slabMk x t) *
        (valueL ηC2 (slabMk x t) * spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1)) +
      ∑ i : Fin n, bτ i (slabMk x t) *
        (spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) * valueL w (slabMk x t))) =
      ∑ i : Fin n, bτ i (slabMk x t) *
        (valueL ηC2 (slabMk x t) * spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
          spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) * valueL w (slabMk x t)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have ha_eq : ((∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
          (spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) *
            spatialFDerivL w (slabMk x t) (EuclideanSpace.single l 1)) +
        ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
          (spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single l 1) *
            spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1))) +
        ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
          (spatialSecondFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1)
            (EuclideanSpace.single l 1) * valueL w (slabMk x t))) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) *
        (spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1) *
          spatialFDerivL w (slabMk x t) (EuclideanSpace.single l 1) +
        spatialFDerivL ηC2 (slabMk x t) (EuclideanSpace.single l 1) *
          spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
        spatialSecondFDerivL ηC2 (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) * valueL w (slabMk x t)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [← hb_eq, ← ha_eq]
  ring

private lemma bdry_outside_zero {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ)
    (aτ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ g err : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (herr_z : err (slabMk x t) = 0) (hη0 : domainLatticeBump r j x = 0)
    (hD10 : fderiv ℝ (domainLatticeBump r j) x = 0)
    (hD20 : fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) x = 0) :
    (euclideanParabolicOperatorL half_le_one_nn aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ half_le_one_nn
          (domainBumpC2 hτ hr j) w) -
      valueHolderL half_le_one_nn (domainBumpC2 hτ hr j) * g) (slabMk x t) =
      err (slabMk x t) := by
  have hηx : valueL (domainBumpC2 hτ hr j) (slabMk x t) = 0 := by
    rw [valueL_apply, domainBumpC2_apply, space_slabMk, hη0]
  rw [herr_z, HolderSpace.sub_apply, euclideanParabolicOperatorL_apply, HolderSpace.mul_apply]
  simp [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.compParabolicC2Holder₂_apply,
    timeDerivL_domainBumpC2, spatialFDerivL_domainBumpC2, spatialSecondFDerivL_domainBumpC2,
    HolderSpace.zero_apply, valueHolderL_apply, hηx, hD10, hD20]

private lemma bdry_chartJ_eq_fderiv {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {r : ℝ} (hr : 0 < r) (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - domainLatticeCenter r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k)) :
    ∀ m' i', chartJ (cov.chart k hk) ((cov.chart k hk).e p_j) m' i' =
      fderiv ℝ (cov.fwdMap k hk) p_j (EuclideanSpace.single i' 1) m' := by
  let C := cov.chart k hk
  have hp_b2 : p_j ∈ ball k (2 * cov.rad k) := hball (mem_closedBall.mpr
    (by rw [dist_eq_norm]; linarith [hpj, show 0 ≤ r * Real.sqrt n by positivity]))
  have hp_b4 : p_j ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hp_b2
  have hfev : cov.fwdMap k hk =ᶠ[𝓝 p_j] C.e :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp_b2) fun z hz ↦
      cov.fwdMap_eq k hk (ball_subset_closedBall hz)
  have hpsi : chartPsi C (C.e p_j) = p_j := by
    rw [chartPsi_eq_of_mem_closedBall C (ball_subset_closedBall
      (ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hp_b4)))]
    exact C.e.left_inv (cov.ball4_sub_source k hk hp_b4)
  intro m' i'
  change (fderiv ℝ C.e (chartPsi C (C.e p_j)) (EuclideanSpace.single i' 1)) m' = _
  rw [hpsi, hfev.fderiv_eq]

private lemma bdry_a_eff_diff_bound {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {K_fwd : ℝ} (hKfwd1 : 1 ≤ K_fwd)
    (hD1_lip : ∀ a b, ‖fderiv ℝ (cov.fwdMap k hk) a - fderiv ℝ (cov.fwdMap k hk) b‖ ≤
      K_fwd * ‖a - b‖)
    {τ_max τ r : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    {M_a0 : ℝ} (hMa0 : 0 ≤ M_a0) (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - domainLatticeCenter r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k))
    (J_mat : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hJ_eval : ∀ m i p, J_mat m i p = (fderiv ℝ (cov.fwdMap k hk) p.val.space
      (EuclideanSpace.single i 1)) m)
    (hJ_bd : ∀ m i p, |J_mat m i p| ≤ K_fwd) :
    ∀ m q, ∀ p ∈ {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ |
        p.val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)},
      |(∑ i : Fin n, ∑ l : Fin n, J_mat m i * (restrictSlabHolder hτ_le (a i l) *
          J_mat q l)) p -
        (∑ i : Fin n, ∑ l : Fin n, chartJ (cov.chart k hk) ((cov.chart k hk).e p_j) m i *
          a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
          chartJ (cov.chart k hk) ((cov.chart k hk).e p_j) q l)| ≤
        (n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) * τ ^ (1 / 4 : ℝ) := by
  let Φ := cov.fwdMap k hk; let C := cov.chart k hk
  have hJ_pj : ∀ m' i', J_mat m' i' (slabMk p_j ⟨0, left_mem_Icc.mpr hτ.le⟩) =
      chartJ C (C.e p_j) m' i' := fun m' i' ↦ by
    rw [hJ_eval, space_slabMk, bdry_chartJ_eq_fderiv cov k hk hr p_j j hpj hball m' i']
  intro m q p hp
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  change (slabMk x t).val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) at hp
  rw [space_slabMk, mem_closedBall, dist_eq_norm] at hp
  let t' : Icc (0 : ℝ) τ_max := ⟨t.val, t.property.1, t.property.2.trans hτ_le⟩
  have hxp : ‖x - p_j‖ ≤ 3 * r * Real.sqrt n :=
    ((norm_add_le (x - domainLatticeCenter r j) (domainLatticeCenter r j - p_j)).trans'
      (by simp [sub_eq_add_neg, add_assoc])).trans
      (by rw [norm_sub_rev (domainLatticeCenter r j) p_j]; linarith)
  have hxp_pow : ‖x - p_j‖ ≤ (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    have h1 : ‖x - p_j‖ ≤ (3 * r * Real.sqrt n) ^ (1 / 2 : ℝ) := hxp.trans <| by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ 3 * r * Real.sqrt n) with h0 | hpos
      · rw [← h0]; norm_num
      · conv_lhs => rw [← Real.rpow_one (3 * r * Real.sqrt n)]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hr1 (by norm_num)
    exact h1.trans_eq (by
      rw [show 3 * r * Real.sqrt n = (3 * Real.sqrt n) * r by ring,
        Real.mul_rpow (by positivity) hr.le])
  have hdist : dist (slabMk x t') (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
      3 * r * Real.sqrt n + Real.sqrt τ :=
    (parabolic_dist_slabMk_le_tau hτ hτ_le x p_j t).trans (add_le_add hxp le_rfl)
  have ha_d : ∀ i l, |a i l (slabMk x t') -
        a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)| ≤
      M_a0 * ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ)) := fun i l ↦ by
    have hd := holderSpace_diff_le_slab (a i l) (slabMk x t')
      (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hd
    exact hd.trans (mul_le_mul (ha_bd i l) (rpow_dist_split_le hτ hr dist_nonneg hdist)
      (Real.rpow_nonneg dist_nonneg _) hMa0)
  have hJ_d : ∀ m' i', |J_mat m' i' (slabMk x t) - chartJ C (C.e p_j) m' i'| ≤
      K_fwd * ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) := fun m' i' ↦ by
    rw [← hJ_pj m' i', hJ_eval, hJ_eval, space_slabMk, space_slabMk]
    have h1 : |(fderiv ℝ Φ x (EuclideanSpace.single i' 1) -
        fderiv ℝ Φ p_j (EuclideanSpace.single i' 1)) m'| ≤
        ‖(fderiv ℝ Φ x - fderiv ℝ Φ p_j) (EuclideanSpace.single i' 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        (fderiv ℝ Φ x (EuclideanSpace.single i' 1) - fderiv ℝ Φ p_j (EuclideanSpace.single i' 1))
        m'
    exact (h1.trans (((fderiv ℝ Φ x - fderiv ℝ Φ p_j).le_opNorm _).trans (by
      simpa [PiLp.norm_single] using hD1_lip x p_j))).trans
      (mul_le_mul_of_nonneg_left hxp_pow (by positivity))
  have hterm : ∀ i l : Fin n,
      |J_mat m i (slabMk x t) * (a i l (slabMk x t') * J_mat q l (slabMk x t)) -
          chartJ C (C.e p_j) m i *
            a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            chartJ C (C.e p_j) q l| ≤
        3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_fwd ^ 2 * M_a0 * τ ^ (1 / 4 : ℝ) := fun i l ↦ by
    set x₁ := J_mat m i (slabMk x t)
    set y₁ := a i l (slabMk x t')
    set z₁ := J_mat q l (slabMk x t)
    set x₀ := chartJ C (C.e p_j) m i
    set y₀ := a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    set z₀ := chartJ C (C.e p_j) q l
    have hy₁ : |y₁| ≤ M_a0 := by
      simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
    have hy₀ : |y₀| ≤ M_a0 := by
      simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
    have hx₀ : |x₀| ≤ K_fwd := by
      simp only [x₀]
      rw [← hJ_pj m i]
      exact hJ_bd m i _
    have hsplit : x₁ * (y₁ * z₁) - x₀ * y₀ * z₀ =
        (x₁ - x₀) * (y₁ * z₁) + x₀ * (y₁ - y₀) * z₁ + x₀ * y₀ * (z₁ - z₀) := by ring
    rw [hsplit]
    have h1 : |(x₁ - x₀) * (y₁ * z₁)| ≤
        K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (hJ_d m i) (mul_le_mul hy₁ (hJ_bd q l (slabMk x t))
        (abs_nonneg _) hMa0) (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : |x₀ * (y₁ - y₀) * z₁| ≤ K_fwd ^ 2 * M_a0 *
        ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ)) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hx₀ (ha_d i l) (abs_nonneg _) (by positivity))
        (hJ_bd q l (slabMk x t)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |x₀ * y₀ * (z₁ - z₀)| ≤
        K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hx₀ hy₀ (abs_nonneg _) (by positivity)) (hJ_d q l)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hadd12 : |(x₁ - x₀) * (y₁ * z₁) + x₀ * (y₁ - y₀) * z₁ + x₀ * y₀ * (z₁ - z₀)| ≤
        |(x₁ - x₀) * (y₁ * z₁)| + |x₀ * (y₁ - y₀) * z₁| + |x₀ * y₀ * (z₁ - z₀)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [hadd12, h1, h2, h3]
  simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, restrictSlabHolder_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |∑ l : Fin n, _ - ∑ l : Fin n, _|
      ≤ ∑ i : Fin n, ∑ l : Fin n, |J_mat m i (slabMk x t) *
          (a i l (slabMk x t') * J_mat q l (slabMk x t)) -
          chartJ C (C.e p_j) m i *
            a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            chartJ C (C.e p_j) q l| := Finset.sum_le_sum fun i _ ↦ by
              rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) *
          r ^ (1 / 2 : ℝ) + K_fwd ^ 2 * M_a0 * τ ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i l
    _ = _ := by simp [sq]; ring

private lemma bdry_herr2_bound {τ r C_pb : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (aτ : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖aτ i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖bτ i‖) ≤ M_b)
    (hc_bd : ‖cτ‖ ≤ M_c) (j : Fin n → ℤ)
    (v w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw_norm : ‖w‖ ≤ C_pb * ‖v‖) :
    let ηC2 := domainBumpC2 hτ hr j
    let ηH := valueHolderL half_le_one_nn ηC2
    let Dη := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn ηC2)
    let D2η := fun i l ↦ hessEntry i l (spatialSecondFDerivL ηC2)
    let Dw := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn w)
    let wH := valueHolderL half_le_one_nn w
    ‖-(∑ i : Fin n, ∑ l : Fin n, aτ i l *
          (Dη i * Dw l + Dη l * Dw i + D2η i l * wH)) -
        (∑ i : Fin n, bτ i * (ηH * Dw i + Dη i * wH)) -
        cτ * (ηH * wH)‖ ≤
      ((n : ℝ) ^ 2 * M_a0 * 24 *
          (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
        (M_b + M_c) * 24 *
          (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
        C_pb * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hDB_nn : 0 ≤ domainBumpBound n r := domainBumpBound_nonneg hr
  have hcoeff_nn : 0 ≤ ((n : ℝ) ^ 2 * M_a0 * 24 *
        (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
      (M_b + M_c) * 24 *
        (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
      τ ^ (1 / 4 : ℝ) :=
    mul_nonneg (add_nonneg
      (mul_nonneg (by positivity) (by linarith [hDB_nn]))
      (mul_nonneg (by positivity) (by linarith [hDB_nn, le_max_left 1 (domainBumpBound n r)])))
      (Real.rpow_nonneg hτ.le _)
  exact ((commutator_lower_order_bound hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMc
    ha_bd hb_bd hc_bd j w hw0).trans
    (mul_le_mul_of_nonneg_left hw_norm hcoeff_nn)).trans_eq (by ring)

private lemma norm_bcf_sum3_le {τ : ℝ} {M1 M2 M3 M : ℝ} (hM : M1 + M2 + M3 = M)
    (e1 e2 e3 : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (h1 : ‖e1.toBoundedContinuousFunction‖ ≤ M1) (h2 : ‖e2‖ ≤ M2) (h3 : ‖e3‖ ≤ M3) :
    ‖(e1 + e2 + e3).toBoundedContinuousFunction‖ ≤ M := by
  rw [HolderSpace.toBoundedContinuousFunction_add, HolderSpace.toBoundedContinuousFunction_add]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [e2.norm_toBoundedContinuousFunction_le, e3.norm_toBoundedContinuousFunction_le])

/-- Residual error decomposition and norm bounds for a flattened boundary parametrix piece. -/
lemma bdry_piece_estimate {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {K_fwd C_pb : ℝ} (hKfwd1 : 1 ≤ K_fwd)
    (hD1 : ∀ x, ‖fderiv ℝ (cov.fwdMap k hk) x‖ ≤ K_fwd)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) x‖ ≤ K_fwd)
    (hD1_lip : ∀ a b, ‖fderiv ℝ (cov.fwdMap k hk) a - fderiv ℝ (cov.fwdMap k hk) b‖ ≤
      K_fwd * ‖a - b‖)
    (hD2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b‖ ≤ K_fwd * ‖a - b‖)
    {τ_max τ r : ℝ} (hτ_max : τ_max ≤ 1) (hτ : 0 < τ) (hτ_le : τ ≤ τ_max)
    (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - domainLatticeCenter r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k))
    (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw_norm : ‖compSmoothC2 (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (cov.fwdMap k hk)
      (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v‖ ≤ C_pb * ‖v‖)
    (g g_tilde : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_tilde : ∀ x ∈ ball k (2 * cov.rad k), ∀ t : Icc (0 : ℝ) τ,
      g_tilde (slabMk (cov.fwdMap k hk x) t) = g (slabMk x t))
    (hv_pde : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      timeDerivL v (slabMk y t) - ∑ m : Fin n, ∑ q : Fin n,
        (∑ i : Fin n, ∑ l : Fin n,
          chartJ (cov.chart k hk) ((cov.chart k hk).e p_j) m i *
            a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            chartJ (cov.chart k hk) ((cov.chart k hk).e p_j) q l) *
          spatialSecondFDerivL v (slabMk y t)
            (EuclideanSpace.single m 1) (EuclideanSpace.single q 1) =
        g_tilde (slabMk y t)) :
    ∃ err : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) → err p = 0) ∧
      (∀ p : QSlab Q τ,
        (euclideanParabolicOperatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (fun i l ↦ restrictSlabHolder hτ_le (a i l)) (fun i ↦ restrictSlabHolder hτ_le (b i))
            (restrictSlabHolder hτ_le c)
            ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
              (domainBumpC2 hτ hr j) (compSmoothC2 (by norm_num : (0 : ℝ≥0) < 1 / 2)
                (by norm_num : (1 / 2 : ℝ≥0) < 1) (cov.fwdMap k hk)
                (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v)) -
          valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j) * g)
          p.val = err p.val) ∧
      ‖err‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * K_fwd *
          r ^ (1 / 2 : ℝ) +
        ((n : ℝ) ^ 2 * (2 * domainLatticeBumpConst n *
              ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
            (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
              (K_fwd + 2 * domainLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ)) +
            (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
          (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
          ((n : ℝ) ^ 2 * M_a0 * 24 *
              (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
            (M_b + M_c) * 24 *
              (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) * C_pb) *
          τ ^ (1 / 4 : ℝ)) * ‖v‖ ∧
      ‖err.toBoundedContinuousFunction‖ ≤
        ((n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
          (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) +
          ((n : ℝ) ^ 2 * M_a0 * 24 *
              (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) +
            (M_b + M_c) * 24 *
              (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) * C_pb) *
          τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hτ1 : τ ≤ 1 := hτ_le.trans hτ_max
  let Φ := cov.fwdMap k hk
  let C := cov.chart k hk
  let w := compSmoothC2 half_pos_nn half_lt_one_nn Φ
    (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v
  have hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun x ↦ by
    simp only [w, compSmoothC2_apply, slabSpaceMap_slabMk]; exact hv0 (Φ x)
  let ηC2 := domainBumpC2 hτ hr j
  let ηH := valueHolderL half_le_one_nn ηC2
  let aτ := fun i l ↦ restrictSlabHolder hτ_le (a i l)
  let bτ := fun i ↦ restrictSlabHolder hτ_le (b i)
  let cτ := restrictSlabHolder hτ_le c
  let Dη := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn ηC2)
  let D2η := fun i l ↦ hessEntry i l (spatialSecondFDerivL ηC2)
  let Dw := fun i ↦ gradEntry i (spatialFDerivHolderL half_le_one_nn w)
  let wH := valueHolderL half_le_one_nn w
  have hm_fwd : LipschitzWith (max ⟨K_fwd, by linarith only [hKfwd1]⟩ 1)
      (slabSpaceMap (a := 0) (b := τ) Φ) :=
    lipschitzWith_slabSpaceMap (LipschitzWith.of_dist_le_mul fun a b ↦ by
      change dist (Φ a) (Φ b) ≤ K_fwd * dist a b
      simpa [dist_eq_norm, Φ] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (cov.contDiff_fwdMap k hk).differentiable (by simp) x)
        (fun x _ ↦ hD1 x) (mem_univ b) (mem_univ a))
  let D2v_m : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m q ↦ HolderSpace.compLipschitzL (slabSpaceMap Φ) hm_fwd
      (hessEntry m q (spatialSecondFDerivL v))
  let Dv_m : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m ↦ HolderSpace.compLipschitzL (slabSpaceMap Φ) hm_fwd
      (gradEntry m (spatialFDerivHolderL half_le_one_nn v))
  have hJ_bd : ∀ m i : Fin n, ∀ x, |fderiv ℝ Φ x (EuclideanSpace.single i 1) m| ≤ K_fwd :=
    fun m i x ↦ (PiLp.norm_apply_le _ m).trans <| ((fderiv ℝ Φ x).le_opNorm _).trans <| by
      simpa [PiLp.norm_single] using hD1 x
  have hJ_lip : ∀ m i : Fin n, ∀ x y,
      |fderiv ℝ Φ x (EuclideanSpace.single i 1) m -
          fderiv ℝ Φ y (EuclideanSpace.single i 1) m| ≤ K_fwd * ‖x - y‖ := fun m i x y ↦
    ((PiLp.norm_apply_le ((fderiv ℝ Φ x - fderiv ℝ Φ y) (EuclideanSpace.single i 1)) m).trans <|
      ((fderiv ℝ Φ x - fderiv ℝ Φ y).le_opNorm _).trans <| by
        simpa [PiLp.norm_single] using hD1_lip x y)
  let J_mat : Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m i ↦ mkRealHolder half_pos_nn
      (fun p ↦ (fderiv ℝ Φ p.val.space (EuclideanSpace.single i 1)) m)
      (by positivity) (fun p ↦ hJ_bd m i p.val.space)
      (spatialLip_holder_bound half_pos_nn half_le_one_nn
        (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.single i 1) m)
        (by linarith only [hKfwd1]) (hJ_bd m i) (hJ_lip m i))
  have hH_bd : ∀ i l m : Fin n, ∀ x,
      |fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m| ≤
        K_fwd := fun i l m x ↦
    (PiLp.norm_apply_le _ m).trans <| ((fderiv ℝ (fderiv ℝ Φ) x).le_opNorm₂ _ _).trans <| by
      simpa [PiLp.norm_single] using hD2 x
  have hH_lip : ∀ i l m : Fin n, ∀ x y,
      |fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m -
          fderiv ℝ (fderiv ℝ Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m| ≤
        K_fwd * ‖x - y‖ := fun i l m x y ↦
    ((PiLp.norm_apply_le ((fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) m).trans <|
      ((fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y).le_opNorm₂ _ _).trans
        (by simpa [PiLp.norm_single] using hD2_lip x y))
  let H_vec : Fin n → Fin n → Fin n →
      HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i l m ↦ mkRealHolder half_pos_nn
      (fun p ↦ (fderiv ℝ (fderiv ℝ Φ) p.val.space (EuclideanSpace.single i 1)
        (EuclideanSpace.single l 1)) m) (by positivity) (fun p ↦ hH_bd i l m p.val.space)
      (spatialLip_holder_bound half_pos_nn half_le_one_nn
        (fun x ↦ fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) m)
        (by linarith only [hKfwd1]) (hH_bd i l m) (hH_lip i l m))
  let a_eff := fun m q ↦ ∑ i : Fin n, ∑ l : Fin n, J_mat m i * (aτ i l * J_mat q l)
  let A_flat := fun m q ↦ ∑ i : Fin n, ∑ l : Fin n,
    chartJ C (C.e p_j) m i * a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
      chartJ C (C.e p_j) q l
  let err₁ := ∑ m : Fin n, ∑ q : Fin n,
    (HolderSpace.const (A_flat m q) - a_eff m q) * (ηH * D2v_m m q)
  let err_hess := -(∑ i : Fin n, ∑ l : Fin n,
    aτ i l * (ηH * ∑ m : Fin n, H_vec i l m * Dv_m m))
  let err₂ := -(∑ i : Fin n, ∑ l : Fin n, aτ i l *
      (Dη i * Dw l + Dη l * Dw i + D2η i l * wH)) -
    (∑ i : Fin n, bτ i * (ηH * Dw i + Dη i * wH)) - cτ * (ηH * wH)
  have haτ_n : ∀ i l, ‖aτ i l‖ ≤ M_a0 := fun i l ↦
    (norm_restrictSlabHolder_le hτ_le (a i l)).trans (ha_bd i l)
  have hbτ_n : (∑ i : Fin n, ‖bτ i‖) ≤ M_b :=
    (Finset.sum_le_sum fun i _ ↦ norm_restrictSlabHolder_le hτ_le (b i)).trans hb_bd
  have hcτ_n : ‖cτ‖ ≤ M_c := (norm_restrictSlabHolder_le hτ_le c).trans hc_bd
  have hJ_n : ∀ m i, ‖J_mat m i‖ ≤ 3 * K_fwd := fun m i ↦
    (norm_mkRealHolder_le half_pos_nn _ (by linarith only [hKfwd1]) (by positivity) _ _).trans
      (by linarith [max_self K_fwd])
  have hH_n : ∀ i l m, ‖H_vec i l m‖ ≤ 3 * K_fwd := fun i l m ↦
    (norm_mkRealHolder_le half_pos_nn _ (by linarith only [hKfwd1]) (by positivity) _ _).trans
      (by linarith [max_self K_fwd])
  have hclip_le : max (1 : ℝ)
      (((max ⟨K_fwd, by linarith only [hKfwd1]⟩ 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) ≤ K_fwd := by
    have hK_nn : (1 : ℝ≥0) ≤ ⟨K_fwd, by linarith only [hKfwd1]⟩ := by exact_mod_cast hKfwd1
    rw [max_eq_left hK_nn]
    exact max_le hKfwd1
      ((Real.rpow_le_rpow_of_exponent_le hKfwd1 (by norm_num)).trans_eq (Real.rpow_one _))
  obtain ⟨_, hDv_n, hD2_n, hD2_bcf⟩ := sum_norm_grad_bound hτ hτ1 v hv0
  have hD2m_n : ∀ m q, ‖D2v_m m q‖ ≤ K_fwd * ‖v‖ := fun m q ↦
    ((HolderSpace.compLipschitzL _ hm_fwd).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le (α := (1 / 2 : ℝ≥0)) (Y := ℝ) hm_fwd) _).trans
      (mul_le_mul hclip_le (hD2_n m q) (norm_nonneg _) (by positivity))
  have hD2m_bcf : ∀ m q, ‖(D2v_m m q).toBoundedContinuousFunction‖ ≤ τ ^ (1 / 4 : ℝ) * ‖v‖ :=
    fun m q ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ by
      rw [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs]
      have h1 : |hessEntry m q (spatialSecondFDerivL v) (slabSpaceMap Φ p)| ≤
          ‖(hessEntry m q (spatialSecondFDerivL v)).toBoundedContinuousFunction‖ := by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
          (hessEntry m q (spatialSecondFDerivL v)).toBoundedContinuousFunction.norm_coe_le_norm
            (slabSpaceMap Φ p)
      simpa only [D2v_m, HolderSpace.compLipschitzL_apply] using h1.trans (hD2_bcf m q)
  have hDvm_n : ∀ m, ‖Dv_m m‖ ≤ K_fwd * (24 * τ ^ (1 / 4 : ℝ) * ‖v‖) := fun m ↦
    ((HolderSpace.compLipschitzL _ hm_fwd).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le (α := (1 / 2 : ℝ≥0)) (Y := ℝ) hm_fwd) _).trans
      (mul_le_mul hclip_le (hDv_n m) (norm_nonneg _) (by positivity))
  obtain ⟨hη_n, _, _, hη_nn⟩ := bump_holder_bounds hτ hr j
  have hDB_nn : 0 ≤ domainBumpBound n r := domainBumpBound_nonneg hr
  have herr2_n : ‖err₂‖ ≤ ((n : ℝ) ^ 2 * M_a0 * 24 *
      (6 * domainBumpBound n r + (1 + 3 * domainBumpBound n r)) + (M_b + M_c) * 24 *
        (1 + 2 * max 1 (domainBumpBound n r) + 3 * domainBumpBound n r)) *
      C_pb * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
    have hw_norm' : ‖w‖ ≤ C_pb * ‖v‖ := by dsimp only [w, Φ]; convert hw_norm
    exact bdry_herr2_bound hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMb hMc haτ_n hbτ_n hcτ_n j v w
      hw0 hw_norm'
  have herr_hess_n : ‖err_hess‖ ≤ (n : ℝ) ^ 3 * M_a0 *
      (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
    dsimp only [err_hess]; rw [norm_neg]
    have hterm : ∀ i l : Fin n,
        ‖aτ i l * (ηH * ∑ m : Fin n, H_vec i l m * Dv_m m)‖ ≤
          (n : ℝ) * M_a0 * (1 + 2 * max 1 (domainBumpBound n r)) * (72 * K_fwd ^ 2) *
            τ ^ (1 / 4 : ℝ) * ‖v‖ := fun i l ↦ by
      have h1 : ∀ m : Fin n, ‖H_vec i l m * Dv_m m‖ ≤
          72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖ := fun m ↦
        (norm_mul_le _ _).trans <| (mul_le_mul (hH_n i l m) (hDvm_n m) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hs : ‖∑ m : Fin n, H_vec i l m * Dv_m m‖ ≤
          (n : ℝ) * (72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖) :=
        (norm_sum_le _ _).trans <| ((Finset.sum_le_sum fun m _ ↦ h1 m).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      have hηs : ‖ηH * ∑ m : Fin n, H_vec i l m * Dv_m m‖ ≤
          (1 + 2 * max 1 (domainBumpBound n r)) *
            ((n : ℝ) * (72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖)) :=
        (norm_mul_le ηH _).trans (mul_le_mul hη_n hs (norm_nonneg _)
          (by linarith [hDB_nn, le_max_left 1 (domainBumpBound n r)]))
      exact ((norm_mul_le (aτ i l) _).trans
        (mul_le_mul (haτ_n i l) hηs (norm_nonneg _) hMa0)).trans_eq (by ring)
    have hsum := norm_sum_double_le
      (fun i l : Fin n ↦ aτ i l * (ηH * ∑ m : Fin n, H_vec i l m * Dv_m m)) hterm
    rw [Fintype.card_fin] at hsum; exact hsum.trans_eq (by ring)
  have ha_eff_n : ∀ m q, ‖a_eff m q‖ ≤ (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0) := fun m q ↦ by
    have hterm : ∀ i l : Fin n, ‖J_mat m i * (aτ i l * J_mat q l)‖ ≤
        9 * K_fwd ^ 2 * M_a0 := fun i l ↦
      (norm_mul_le _ _).trans <| (mul_le_mul (hJ_n m i) ((norm_mul_le _ _).trans
        (mul_le_mul (haτ_n i l) (hJ_n q l) (norm_nonneg _) hMa0))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    simpa [Fintype.card_fin, sq] using norm_sum_double_le
      (fun i l : Fin n ↦ J_mat m i * (aτ i l * J_mat q l)) hterm
  have ha_eff_diff := bdry_a_eff_diff_bound cov k hk hKfwd1 hD1_lip hτ hτ_le hr hr1 a hMa0
    ha_bd p_j j hpj hball J_mat (fun m i p ↦ by simp [J_mat]; rfl) (fun m i p ↦ by
      simpa [J_mat] using hJ_bd m i p.val.space)
  have hAflat_bd : ∀ m q, |A_flat m q| ≤ (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0) := fun m q ↦ by
    have hterm : ∀ i l : Fin n, |chartJ C (C.e p_j) m i *
        a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
          chartJ C (C.e p_j) q l| ≤ 9 * K_fwd ^ 2 * M_a0 := fun i l ↦ by
      rw [bdry_chartJ_eq_fderiv cov k hk hr p_j j hpj hball m i,
        bdry_chartJ_eq_fderiv cov k hk hr p_j j hpj hball q l, abs_mul, abs_mul]
      have ha_p : |a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)| ≤ M_a0 := by
        simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
      have h0 : 0 ≤ K_fwd ^ 2 * M_a0 := by positivity
      calc _ ≤ K_fwd * M_a0 * K_fwd := mul_le_mul (mul_le_mul (hJ_bd m i p_j) ha_p
              (abs_nonneg _) (by positivity)) (hJ_bd q l p_j) (abs_nonneg _) (by positivity)
        _ = K_fwd ^ 2 * M_a0 := by ring
        _ ≤ 9 * K_fwd ^ 2 * M_a0 := by linarith
    have hsum := norm_sum_double_le (fun i l : Fin n ↦ chartJ C (C.e p_j) m i *
      a i l (slabMk p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
        chartJ C (C.e p_j) q l) (fun i l ↦ by simpa [Real.norm_eq_abs] using hterm i l)
    rw [Real.norm_eq_abs] at hsum; simpa [Fintype.card_fin, sq] using hsum
  obtain ⟨herr1_n, herr1_sup⟩ := coeff_freezing_err_bound hτ hτ1 hr a_eff A_flat ηH D2v_m
    (S := {p | p.val.space ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)})
    (C_φ := (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0))
    (C_r := (n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)))
    (C_τ := (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0)) (K_M := K_fwd)
    (by positivity) (by positivity) (by positivity) (norm_nonneg v) ha_eff_n hAflat_bd
    (fun p ↦ by
      simp only [ηH, ηC2, valueHolderL_apply, domainBumpC2_apply]
      exact abs_le.mpr ⟨by linarith [domainLatticeBump_nonneg r j p.val.space],
        domainLatticeBump_le_one r j p.val.space⟩)
    (fun p hp ↦ (err_zero_outside_bump hτ hr j p hp).1) hη_nn
    (fun m q p hp ↦ by simpa [a_eff, A_flat] using ha_eff_diff m q p hp) hD2m_n hD2m_bcf
  have herr_outside : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.val.space ∉ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) →
      (err₁ + err_hess + err₂) p = 0 := fun p hp ↦ by
    obtain ⟨hηp, hD1p, hD2p⟩ := err_zero_outside_bump hτ hr j p hp
    rw [HolderSpace.add_apply, HolderSpace.add_apply, coeff_err_apply, hess_err_apply,
      commutator_err_apply]
    simp [ηH, Dη, D2η, ηC2, hηp, hD1p, hD2p]
  refine ⟨err₁ + err_hess + err₂, herr_outside, fun p ↦ ?_, ?_, ?_⟩
  · obtain ⟨p1, hp2⟩ := p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p1 := ⟨_, _, slabMk_space_slabTime p1⟩
    by_cases hx_mem : x ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)
    · have hx_b2 : x ∈ ball k (2 * cov.rad k) := hball hx_mem
      have hx_b4 : x ∈ ball k (4 * cov.rad k) :=
        ball_subset_ball (by linarith [cov.rad_pos k hk]) hx_b2
      have hΦ_eq : Φ x = C.e x := cov.fwdMap_eq k hk (ball_subset_closedBall hx_b2)
      have hy_2R : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
        ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hx_b4)
      have hy_nn : 0 ≤ (Φ x) (lastIdx hn) := by
        rw [hΦ_eq]
        have hx_cl : C.e.symm (C.e x) ∈ closure Q := by
          rw [C.e.left_inv (cov.ball4_sub_source k hk hx_b4)]; simpa [space_slabMk] using hp2
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (lastIdx_val hn).symm
        rw [← hidx]; exact (C.symm_mem_closure_iff (C.e x) hy_2R).mp hx_cl
      have hv_p := hv_pde (Φ x) hy_nn t; rw [hg_tilde x hx_b2 t] at hv_p
      have hD2_exp : ∀ i l : Fin n, spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) = (∑ m : Fin n, ∑ q : Fin n,
          J_mat m i (slabMk x t) * J_mat q l (slabMk x t) * D2v_m m q (slabMk x t)) +
          ∑ m : Fin n, H_vec i l m (slabMk x t) * Dv_m m (slabMk x t) := fun i l ↦ by
        rw [spatialSecondFDerivL_compSmoothC2]; simp only [slabSpaceMap_slabMk, space_slabMk]
        have h1 : spatialSecondFDerivL v (slabMk (Φ x) t) (fderiv ℝ Φ x (EuclideanSpace.single i 1))
            (fderiv ℝ Φ x (EuclideanSpace.single l 1)) = ∑ m : Fin n, ∑ q : Fin n,
              J_mat m i (slabMk x t) * J_mat q l (slabMk x t) * D2v_m m q (slabMk x t) := by
          conv_lhs => rw [basis_decomp_euc' (fderiv ℝ Φ x (EuclideanSpace.single i 1)),
            basis_decomp_euc' (fderiv ℝ Φ x (EuclideanSpace.single l 1))]
          simp only [map_sum, sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [J_mat, D2v_m, mkRealHolder_apply, space_slabMk,
            HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, hessEntry_apply]; ring
        have h2 : spatialFDerivL v (slabMk (Φ x) t)
            (fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) =
            ∑ m : Fin n, H_vec i l m (slabMk x t) * Dv_m m (slabMk x t) := by
          conv_lhs => rw [basis_decomp_euc'
            (fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))]
          simp only [map_sum, map_smul, smul_eq_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [H_vec, Dv_m, mkRealHolder_apply, space_slabMk,
            HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, gradEntry_apply,
            spatialFDerivHolderL_apply]
        rw [h1, h2]
      have hcomm : ∑ m : Fin n, ∑ q : Fin n, a_eff m q (slabMk x t) * D2v_m m q (slabMk x t) =
          ∑ i : Fin n, ∑ l : Fin n, aτ i l (slabMk x t) * ∑ m : Fin n, ∑ q : Fin n,
            J_mat m i (slabMk x t) * J_mat q l (slabMk x t) * D2v_m m q (slabMk x t) := by
        simp only [a_eff, HolderSpace.sum_apply, HolderSpace.mul_apply, Finset.sum_mul]
        calc ∑ m, ∑ q, ∑ i, ∑ l, (J_mat m i (slabMk x t) *
              (aτ i l (slabMk x t) * J_mat q l (slabMk x t))) * D2v_m m q (slabMk x t)
            = ∑ m, ∑ i, ∑ q, ∑ l, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ q, ∑ l, _ := Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ l, ∑ q, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ l, ∑ m, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
      refine bdry_pde_split hτ aτ bτ cτ ηC2 w v g J_mat H_vec D2v_m Dv_m a_eff A_flat
        err₁ err_hess err₂ x (Φ x) t (by rw [timeDerivL_domainBumpC2, HolderSpace.zero_apply])
        (by rw [timeDerivL_compSmoothC2, slabSpaceMap_slabMk]) hD2_exp hcomm
        (fun m q ↦ by simp [D2v_m]) hv_p
        (by rw [coeff_err_apply]; simp only [ηH, valueHolderL_apply])
        (by rw [hess_err_apply]; simp only [ηH, valueHolderL_apply])
        (by rw [commutator_err_apply]; simp only [ηH, Dη, D2η, Dw, wH,
          valueHolderL_apply, spatialFDerivHolderL_apply, gradEntry_apply, hessEntry_apply])
    · obtain ⟨hη0, hD10, hD20⟩ := domainBump_zero_outside hr j hx_mem
      exact bdry_outside_zero hτ hr j aτ bτ cτ g (err₁ + err_hess + err₂) w x t
        (herr_outside (slabMk x t) (by simpa [space_slabMk] using hx_mem)) hη0 hD10 hD20
  · exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [herr1_n, herr_hess_n, herr2_n])
  · exact norm_bcf_sum3_le (by ring) err₁ err_hess err₂ herr1_sup herr_hess_n herr2_n
end ParametrixPieces
end PaperLib.Analysis.PDE.ParabolicParametrix
