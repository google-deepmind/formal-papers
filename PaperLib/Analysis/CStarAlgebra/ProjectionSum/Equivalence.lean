module

public import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Reflection
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Round-Trip Unitary Equivalence and Tensor Factorization for KRS Reflections

This module establishes the two main functorial equivalences of the
Kruglyak–Rabanovich–Samoilenko (KRS) reflection functors:
1. **Round-trip unitary equivalence**: applying the upward KRS reflection functor after the
   downward KRS reflection functor at any scalar $\alpha > 1$ recovers a projection-sum family
   unitarily equivalent to the original family.
2. **Functoriality and tensor-factorization preservation**: upward KRS reflection respects
   intertwining linear isometric equivalences and commutes up to canonical unitary equivalence
   with tensoring on the right by the identity on an auxiliary Hilbert space.

## Main declarations

- `CStarAlgebra.krsReflectUp_krsReflectDown_equiv`: round-trip unitary equivalence
  $\mathcal{H}' \simeq_{\mathbb{C}} (\mathcal{H}'')'$ intertwining $P_v$ with the upward reflected
  operators of the downward reflected family.
- `CStarAlgebra.krsReflectUpCongr`, `CStarAlgebra.krsReflectUpCongr_intertwines`: functorial action
  of upward KRS reflection on intertwining linear isometric equivalences.
- `CStarAlgebra.isProjectionSumFamily_tensor_one`, `CStarAlgebra.krsReflectUp_tensor_equiv`:
  stability of projection-sum families under $R_0 \mapsto R_0 \otimes 1_K$ and unitary equivalence
  $(\mathcal{H}_0 \otimes K)' \simeq_{\mathbb{C}} \mathcal{H}_0' \otimes K$ intertwining the upward
  reflected projections.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace lp TensorProduct

namespace CStarAlgebra

universe u v

/-! ### Round-Trip KRS Reflection Unitary Equivalence -/

/-- **Round-trip KRS reflection unitary equivalence.** Applying `KrsReflectUpSpace` after
`KrsReflectDownSpace` for `1 < α` recovers a space unitarily equivalent to `H'` intertwining
`P v` with `krsReflectUpOp`. -/
theorem krsReflectUp_krsReflectDown_equiv {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ} {α : ℝ}
    {P : Fin n → H' →L[ℂ] H'} (hα : 1 < α)
    (hP : IsProjectionSumFamily H' n α P) :
    let y := (n : ℝ) - α / (α - 1)
    let R := krsReflectDownOp H' n α P
    ∃ U : H' ≃ₗᵢ[ℂ] KrsReflectUpSpace (KrsReflectDownSpace H' n P) n R,
      ∀ (v : Fin n) (x : H'),
        U (P v x) = krsReflectUpOp (KrsReflectDownSpace H' n P) n y R v (U x) := by
  intro y R
  let H'' := KrsReflectDownSpace H' n P
  let E : Fin n → Submodule ℂ H' := fun w ↦ krsDownSummand (P w)
  let F : Fin n → Type u := fun w ↦ E w
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have ha1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hR_fam : IsProjectionSumFamily H'' n y R := isProjectionSumFamily_krsReflectDown hα hP
  have hy_lt : y < (n : ℝ) - 1 := by
    have hgt1 : 1 < α / (α - 1) := (one_lt_div ha1_pos).mpr (by linarith)
    linarith
  have hny_eq : (n : ℝ) - 1 - y = 1 / (α - 1) := by dsimp [y]; field_simp [ha1_pos.ne']; ring
  have h1_div_eq : 1 / ((n : ℝ) - 1 - y) = α - 1 := by rw [hny_eq, one_div_one_div]
  have h1_add_eq : 1 + 1 / ((n : ℝ) - 1 - y) = α := by rw [h1_div_eq]; ring
  set s : ℝ := 1 / Real.sqrt (α - 1)
  have hs_sq : s * s = 1 / (α - 1) := by
    dsimp [s]; rw [one_div_mul_one_div, Real.mul_self_sqrt ha1_pos.le]
  let inc : ∀ w : Fin n, H' →L[ℂ] F w := fun w ↦
    (P w).codRestrict (E w) (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  let ηAmbCLM : Fin n → H' →L[ℂ] lp F 2 := fun v ↦
    (s : ℂ) • (lp.singleContinuousLinearMap ℂ F 2 v ∘L inc v -
      ((1 / α : ℝ) : ℂ) • ∑ w : Fin n, lp.singleContinuousLinearMap ℂ F 2 w ∘L inc w ∘L P v)
  have hηAmb_coord : ∀ x v w, (((ηAmbCLM v x) w : E w) : H') =
      (s : ℂ) • ((if w = v then P v x else 0) - ((1 / α : ℝ) : ℂ) • P w (P v x)) := by
    intro x v w
    let g : ∀ u : Fin n, F u := fun u ↦ inc u (P v x)
    have happ : ηAmbCLM v x =
        (s : ℂ) • (lp.singleContinuousLinearMap ℂ F 2 v (inc v x) -
          ((1 / α : ℝ) : ℂ) • ∑ u : Fin n, lp.singleContinuousLinearMap ℂ F 2 u (g u)) := by
      dsimp only [ηAmbCLM, g]
      rw [smul_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply]
      rfl
    rw [happ, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.smul_apply, Pi.sub_apply,
      Pi.smul_apply, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_smul,
      sum_lp_single_apply g w, lp.singleContinuousLinearMap_apply]
    congr 2
    by_cases hwv : w = v
    · subst hwv; simp [inc]; rfl
    · simp [hwv]
  have hηAmb_mem :
      ∀ v x, ηAmbCLM v x ∈ LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap := by
    intro v x
    rw [LinearMap.mem_ker]
    change krsReflectDownSumCLM H' n P (ηAmbCLM v x) = 0
    rw [krsReflectDownSumCLM_apply]
    simp_rw [hηAmb_coord x v, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.smul_sum, ← sum_apply, hP.2, smul_apply,
      one_apply_eq_self, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hα_pos.ne',
      Complex.ofReal_one, one_smul, sub_self, smul_zero]
  let ηMap : Fin n → H' →L[ℂ] H'' := fun v ↦
    (ηAmbCLM v).codRestrict (LinearMap.ker (krsReflectDownSumCLM H' n P).toLinearMap) (hηAmb_mem v)
  have hη_coord : ∀ x v w, krsReflectDownCoord (ηMap v x) w =
      (s : ℂ) • ((if w = v then P v x else 0) - ((1 / α : ℝ) : ℂ) • P w (P v x)) :=
    fun x v w ↦ hηAmb_coord x v w
  have hP_idem : ∀ (u : Fin n) (z : H'), P u (P u z) = P u z :=
    fun u z ↦ (isStarProjection_clm_iff.mp (hP.1 u)).2 z
  have hη_fix : ∀ x v, (1 - R v) (ηMap v x) = ηMap v x := by
    intro x v
    have h1Rv : (1 - R v) (ηMap v x) = krsReflectDownAuxOp H' n α P v (ηMap v x) := by
      simp [R]
    rw [h1Rv]
    refine krsReflectDownSpace_ext fun w ↦ ?_
    rw [krsReflectDownCoord_auxOp hα hP v (ηMap v x) w, hη_coord x v v]
    simp only [↓reduceIte, hP_idem v x]
    have hsub_pv : P v x - ((1 / α : ℝ) : ℂ) • P v x = (((α - 1) / α : ℝ) : ℂ) • P v x := by
      nth_rw 1 [← one_smul ℂ (P v x)]
      rw [← sub_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 2; field_simp [hα_pos.ne']
    rw [hsub_pv, smul_smul, map_smul, hη_coord x v w, smul_sub]
    split_ifs with hw
    · subst hw
      rw [hP_idem w x]
      simp only [smul_smul, ← Complex.ofReal_mul]
      congr 1
      · congr 2; field_simp [ha1_pos.ne', hα_pos.ne']
      · congr 2; field_simp [ha1_pos.ne', hα_pos.ne']
    · simp only [smul_zero, zero_sub, ← neg_smul, smul_smul, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul]
      congr 2; field_simp [ha1_pos.ne', hα_pos.ne']
  let mkUp (x : H') : KrsReflectUpSpace H'' n R :=
    let gUp : ∀ u : Fin n, krsDownSummand (1 - R u) := fun u ↦
      ⟨ηMap u x, Submodule.le_topologicalClosure _ ⟨ηMap u x, hη_fix x u⟩⟩
    ⟨∑ v : Fin n, lp.singleContinuousLinearMap ℂ (fun v ↦ krsDownSummand (1 - R v)) 2 v (gUp v), by
      rw [LinearMap.mem_ker]
      change krsReflectDownSumCLM H'' n (fun v ↦ 1 - R v) _ = 0
      rw [krsReflectDownSumCLM_apply]
      have hcoord_u :
          (∑ i : Fin n,
            (((∑ u : Fin n,
                lp.singleContinuousLinearMap ℂ (fun v ↦ krsDownSummand (1 - R v)) 2 u
                  (gUp u)) i : krsDownSummand (1 - R i)) : H'')) =
            ∑ i : Fin n, ηMap i x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sum_lp_single_apply gUp i]
      rw [hcoord_u]
      refine krsReflectDownSpace_ext fun w ↦ ?_
      have hsum_c : ∀ t : Finset (Fin n),
          krsReflectDownCoord (∑ v ∈ t, ηMap v x) w =
            ∑ v ∈ t, krsReflectDownCoord (ηMap v x) w :=
        map_sum (AddMonoidHom.mk' (fun ζ : H'' ↦ krsReflectDownCoord ζ w) fun _ _ ↦ rfl) _
      rw [hsum_c]
      simp_rw [hη_coord x _ w]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, ← sum_apply,
        hP.2, smul_apply, one_apply_eq_self, map_smul, smul_smul, ← Complex.ofReal_mul,
        one_div_mul_cancel hα_pos.ne', Complex.ofReal_one, one_smul]
      have hdiag : (∑ v : Fin n, if w = v then P v x else 0) = P w x :=
        (Finset.sum_eq_single w (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)).trans
          (by simp)
      rw [hdiag, sub_self, smul_zero]
      rfl⟩
  have hmkUp_coord : ∀ (x : H') (v : Fin n), krsReflectUpCoord (mkUp x) v = ηMap v x := by
    intro x v
    let gUp : ∀ u : Fin n, krsDownSummand (1 - R u) := fun u ↦
      ⟨ηMap u x, Submodule.le_topologicalClosure _ ⟨ηMap u x, hη_fix x u⟩⟩
    change (((∑ u : Fin n, lp.singleContinuousLinearMap ℂ (fun v ↦ krsDownSummand (1 - R v)) 2 u
        (gUp u)) v : krsDownSummand (1 - R v)) : H'') = ηMap v x
    rw [sum_lp_single_apply gUp v]
  let UtoLin : H' →ₗ[ℂ] KrsReflectUpSpace H'' n R :=
    { toFun := mkUp
      map_add' x₁ x₂ := krsReflectUpSpace_ext fun v ↦ by
        have hadd : krsReflectUpCoord (mkUp x₁ + mkUp x₂) v =
            krsReflectUpCoord (mkUp x₁) v + krsReflectUpCoord (mkUp x₂) v := rfl
        rw [hadd, hmkUp_coord, hmkUp_coord, hmkUp_coord, map_add]
      map_smul' c x := krsReflectUpSpace_ext fun v ↦ by
        have hsm : krsReflectUpCoord (c • mkUp x) v = c • krsReflectUpCoord (mkUp x) v := rfl
        rw [RingHom.id_apply, hsm, hmkUp_coord, hmkUp_coord, map_smul] }
  have hUto_coord : ∀ (x : H') (v w : Fin n),
      krsReflectDownCoord (krsReflectUpCoord (UtoLin x) v) w =
        (s : ℂ) • ((if w = v then P v x else 0) - ((1 / α : ℝ) : ℂ) • P w (P v x)) := fun x v w ↦ by
    change krsReflectDownCoord (krsReflectUpCoord (mkUp x) v) w = _
    rw [hmkUp_coord, hη_coord]
  have hUto_norm : ∀ x : H', ‖UtoLin x‖ = ‖x‖ := by
    intro x
    suffices hinner : ⟪UtoLin x, UtoLin x⟫_ℂ = ⟪x, x⟫_ℂ by
      have hre := congrArg RCLike.re hinner
      simp only [inner_self_eq_norm_sq] at hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
    rw [krsReflectUpSpace_inner_eq]
    have hinner_v : ∀ v : Fin n,
        ⟪krsReflectUpCoord (UtoLin x) v, krsReflectUpCoord (UtoLin x) v⟫_ℂ =
          (((s * s * ((α - 1) / α) : ℝ) : ℂ)) * ⟪x, P v x⟫_ℂ := by
      intro v
      rw [krsReflectDownSpace_inner_eq]
      simp_rw [hUto_coord x v _, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hP_sym : ∀ (u : Fin n) (z : H'), ⟪P u z, P u z⟫_ℂ = ⟪z, P u z⟫_ℂ := fun u z ↦ by
        rw [(isStarProjection_clm_iff.mp (hP.1 u)).1, hP_idem u z]
      have hsum_ww : ∑ w : Fin n,
          ⟪if w = v then P v x else 0, if w = v then P v x else 0⟫_ℂ = ⟪x, P v x⟫_ℂ :=
        (Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp)).trans
          (by simp only [↓reduceIte, hP_sym v x])
      have hsum_w1 : ∑ w : Fin n,
          ⟪if w = v then P v x else 0, P w (P v x)⟫_ℂ = ⟪x, P v x⟫_ℂ :=
        (Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp)).trans
          (by simp only [↓reduceIte, hP_idem v x, hP_sym v x])
      have hsum_1w : ∑ w : Fin n,
          ⟪P w (P v x), if w = v then P v x else 0⟫_ℂ = ⟪x, P v x⟫_ℂ :=
        (Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp)).trans
          (by simp only [↓reduceIte, hP_idem v x, hP_sym v x])
      have hsum_PP : ∑ w : Fin n, ⟪P w (P v x), P w (P v x)⟫_ℂ = (α : ℂ) * ⟪x, P v x⟫_ℂ := by
        simp_rw [hP_sym _ (P v x), ← inner_sum, ← sum_apply, hP.2, smul_apply, one_apply_eq_self,
          inner_smul_right, hP_sym v x]
      simp_rw [← mul_assoc (s : ℂ) (s : ℂ), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_ww, hsum_w1, hsum_1w, hsum_PP]
      rw [← Complex.ofReal_mul s s, hs_sq]
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have ha1c : ((α - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1_pos.ne'
      push_cast
      field_simp [hαc, ha1c]
      ring
    simp_rw [hinner_v, ← Finset.mul_sum, ← inner_sum, ← sum_apply, hP.2, smul_apply,
      one_apply_eq_self, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, hs_sq]
    have hmul_one : 1 / (α - 1) * ((α - 1) / α) * α = 1 := by
      field_simp [ha1_pos.ne', hα_pos.ne']
    rw [hmul_one, Complex.ofReal_one, one_mul]
  let Uli : H' →ₗᵢ[ℂ] KrsReflectUpSpace H'' n R :=
    { UtoLin with norm_map' := hUto_norm }
  have hsurj : Function.Surjective Uli := by
    intro ζ
    let x : H' := (s : ℂ) • ∑ v : Fin n, krsReflectDownCoord (krsReflectUpCoord ζ v) v
    refine ⟨x, krsReflectUpSpace_ext fun v ↦ krsReflectDownSpace_ext fun w ↦ ?_⟩
    change krsReflectDownCoord (krsReflectUpCoord (UtoLin x) v) w = _
    rw [hUto_coord x v w]
    have hζ_coord : ∀ u q : Fin n,
        krsReflectDownCoord (krsReflectUpCoord ζ u) q =
          ((α / (α - 1) : ℝ) : ℂ) •
            (if q = u then krsReflectDownCoord (krsReflectUpCoord ζ u) u else 0) -
            ((1 / (α - 1) : ℝ) : ℂ) •
              P q (krsReflectDownCoord (krsReflectUpCoord ζ u) u) := by
      intro u q
      have hfix_u : krsReflectDownAuxOp H' n α P u (krsReflectUpCoord ζ u) =
          krsReflectUpCoord ζ u := by
        simpa [R] using krsReflectUpCoord_self_eq hR_fam.1 ζ u
      nth_rw 1 [← hfix_u]
      exact krsReflectDownCoord_auxOp hα hP u (krsReflectUpCoord ζ u) q
    have hP_sum_diag : ∀ q : Fin n,
        P q (∑ u : Fin n, krsReflectDownCoord (krsReflectUpCoord ζ u) u) =
          (α : ℂ) • krsReflectDownCoord (krsReflectUpCoord ζ q) q := by
      intro q
      have h0 : ∑ u : Fin n, krsReflectDownCoord (krsReflectUpCoord ζ u) q = 0 := by
        have hker_ζ := sum_krsReflectUpCoord ζ
        have hq' : krsReflectDownCoord (∑ u : Fin n, krsReflectUpCoord ζ u) q = 0 := by
          rw [hker_ζ]; rfl
        have hsum_c : ∀ t : Finset (Fin n),
            krsReflectDownCoord (∑ u ∈ t, krsReflectUpCoord ζ u) q =
              ∑ u ∈ t, krsReflectDownCoord (krsReflectUpCoord ζ u) q :=
          map_sum (AddMonoidHom.mk' (fun η : H'' ↦ krsReflectDownCoord η q) fun _ _ ↦ rfl) _
        rwa [hsum_c] at hq'
      simp_rw [hζ_coord _ q, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum] at h0
      have hfirst : (∑ u : Fin n,
          if q = u then krsReflectDownCoord (krsReflectUpCoord ζ u) u else 0) =
          krsReflectDownCoord (krsReflectUpCoord ζ q) q :=
        (Finset.sum_eq_single q (fun u _ hu ↦ by simp [Ne.symm hu]) (by simp)).trans (by simp)
      rw [hfirst, sub_eq_zero] at h0
      have hmul := congrArg (((α - 1 : ℝ) : ℂ) • ·) h0
      simp only [smul_smul, ← Complex.ofReal_mul] at hmul
      have hc1 : (α - 1) * (α / (α - 1)) = α := by field_simp [ha1_pos.ne']
      have hc2 : (α - 1) * (1 / (α - 1)) = 1 := by field_simp [ha1_pos.ne']
      rw [hc1, hc2, Complex.ofReal_one, one_smul] at hmul
      exact hmul.symm
    have hPx : ∀ q : Fin n,
        P q x = ((s * α : ℝ) : ℂ) • krsReflectDownCoord (krsReflectUpCoord ζ q) q := fun q ↦ by
      simp only [x, map_smul, hP_sum_diag q, smul_smul, ← Complex.ofReal_mul]
    rw [hPx v]
    have h1 : s * (s * α - 1 / α * (s * α)) = 1 := by
      have hss : s * (s * α - 1 / α * (s * α)) = (s * s) * (α - 1 / α * α) := by ring
      rw [hss, hs_sq, one_div_mul_cancel hα_pos.ne', one_div_mul_cancel ha1_pos.ne']
    have h2 : -(s * (1 / α * (s * α))) = -(1 / (α - 1)) := by
      have hss : s * (1 / α * (s * α)) = (s * s) * (1 / α * α) := by ring
      rw [hss, hs_sq, one_div_mul_cancel hα_pos.ne', mul_one]
    split_ifs with hw
    · subst hw
      have hfix_w : P w (krsReflectDownCoord (krsReflectUpCoord ζ w) w) =
          krsReflectDownCoord (krsReflectUpCoord ζ w) w :=
        krsReflectDownCoord_self_eq hP.1 (krsReflectUpCoord ζ w) w
      rw [map_smul, hfix_w, smul_smul, ← Complex.ofReal_mul, ← sub_smul, ← Complex.ofReal_sub,
        smul_smul, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_smul, hζ_coord w w]
    · rw [map_smul, smul_smul, ← Complex.ofReal_mul, zero_sub, smul_neg, smul_smul,
        ← Complex.ofReal_mul, ← neg_smul, ← Complex.ofReal_neg, h2, hζ_coord v w]
      simp only [hw, ↓reduceIte, smul_zero, zero_sub, ← neg_smul, ← Complex.ofReal_neg]
  refine ⟨LinearIsometryEquiv.ofSurjective Uli hsurj, fun v x ↦ ?_⟩
  refine krsReflectUpSpace_ext fun u ↦ krsReflectDownSpace_ext fun w ↦ ?_
  change krsReflectDownCoord (krsReflectUpCoord (UtoLin (P v x)) u) w =
    krsReflectDownCoord (krsReflectUpCoord (krsReflectUpOp H'' n y R v (UtoLin x)) u) w
  rw [krsReflectUpCoord_op hy_lt hR_fam v (UtoLin x) u]
  have hsub_c : ∀ a b : H'', krsReflectDownCoord (a - b) w =
      krsReflectDownCoord a w - krsReflectDownCoord b w := fun _ _ ↦ rfl
  have hsmul_c : ∀ (c : ℂ) (a : H''), krsReflectDownCoord (c • a) w =
      c • krsReflectDownCoord a w := fun _ _ ↦ rfl
  have h1Ru : (1 - R u) (krsReflectUpCoord (UtoLin x) v) =
      krsReflectDownAuxOp H' n α P u (krsReflectUpCoord (UtoLin x) v) := by
    simp [R]
  rw [hsub_c, hsmul_c, hsmul_c, h1Ru,
    krsReflectDownCoord_auxOp hα hP u (krsReflectUpCoord (UtoLin x) v) w,
    h1_add_eq, h1_div_eq, hUto_coord (P v x) u w]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, hP_idem u x]
    by_cases hwv : w = u
    · subst hwv
      rw [hUto_coord x w w]
      simp only [↓reduceIte, hP_idem w x, map_smul, smul_sub, smul_smul, ← Complex.ofReal_mul,
        ← sub_smul, ← Complex.ofReal_sub]
      congr 2; field_simp [ha1_pos.ne', hα_pos.ne']; ring
    · rw [hUto_coord x u w, hUto_coord x u u]
      simp only [hwv, ↓reduceIte, hP_idem u x, smul_zero, zero_sub, map_smul, smul_sub, smul_smul,
        ← Complex.ofReal_mul, ← neg_smul, ← Complex.ofReal_neg, ← sub_smul, ← Complex.ofReal_sub]
      congr 2; field_simp [ha1_pos.ne', hα_pos.ne']; ring
  · have hzero_c : krsReflectDownCoord (0 : H'') w = 0 := rfl
    simp only [huv, ↓reduceIte, hzero_c, smul_zero, zero_sub]
    by_cases hwu : w = u
    · subst hwu
      rw [hUto_coord x v w]
      simp only [↓reduceIte, huv, zero_sub, map_smul, hP_idem w (P v x), smul_sub, smul_smul,
        ← Complex.ofReal_mul, ← neg_smul, ← Complex.ofReal_neg, ← sub_smul, ← Complex.ofReal_sub]
      congr 2; field_simp [ha1_pos.ne', hα_pos.ne']; ring
    · rw [hUto_coord x v u]
      have hvu : (u = v) = False := propext (iff_false_intro huv)
      simp only [hvu, hwu, ↓reduceIte, smul_zero, zero_sub, smul_neg, map_neg, map_smul, neg_neg,
        smul_smul, ← Complex.ofReal_mul]
      rw [← neg_smul, ← Complex.ofReal_neg, ← neg_smul, ← Complex.ofReal_neg]
      congr 2; field_simp [ha1_pos.ne', hα_pos.ne']

/-! ### Functoriality and Tensor-Factorization Preservation -/

/-- Functoriality of `KrsReflectUpSpace` under a unitary equivalence intertwining two
projection-sum families. -/
def krsReflectUpCongr {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {n : ℕ} {R₁ : Fin n → H₁ →L[ℂ] H₁} {R₂ : Fin n → H₂ →L[ℂ] H₂}
    (W : H₁ ≃ₗᵢ[ℂ] H₂) (hW : ∀ (v : Fin n) (x : H₁), W (R₁ v x) = R₂ v (W x)) :
    KrsReflectUpSpace H₁ n R₁ ≃ₗᵢ[ℂ] KrsReflectUpSpace H₂ n R₂ :=
  let hW_symm : ∀ (v : Fin n) (y : H₂), W.symm (R₂ v y) = R₁ v (W.symm y) := fun v y ↦
    W.injective (by rw [W.apply_symm_apply, hW v (W.symm y), W.apply_symm_apply])
  let hW_mem : ∀ (v : Fin n) (x : H₁),
      x ∈ krsDownSummand (1 - R₁ v) → W x ∈ krsDownSummand (1 - R₂ v) := fun v x hx ↦ by
    have himg : (W.toHomeomorph : H₁ → H₂) '' ((1 - R₁ v).range : Set H₁) ⊆
        ((1 - R₂ v).range : Set H₂) := by
      rintro _ ⟨z, ⟨a, rfl⟩, rfl⟩
      exact ⟨W a, by simp [hW v a]⟩
    have hx' : (W.toHomeomorph : H₁ → H₂) x ∈
        (W.toHomeomorph : H₁ → H₂) '' closure ((1 - R₁ v).range : Set H₁) := ⟨x, hx, rfl⟩
    rw [W.toHomeomorph.image_closure] at hx'
    exact closure_mono himg hx'
  let hW_symm_mem : ∀ (v : Fin n) (y : H₂),
      y ∈ krsDownSummand (1 - R₂ v) → W.symm y ∈ krsDownSummand (1 - R₁ v) := fun v y hy ↦ by
    have himg : (W.symm.toHomeomorph : H₂ → H₁) '' ((1 - R₂ v).range : Set H₂) ⊆
        ((1 - R₁ v).range : Set H₁) := by
      rintro _ ⟨z, ⟨a, rfl⟩, rfl⟩
      exact ⟨W.symm a, by simp [hW_symm v a]⟩
    have hy' : (W.symm.toHomeomorph : H₂ → H₁) y ∈
        (W.symm.toHomeomorph : H₂ → H₁) '' closure ((1 - R₂ v).range : Set H₂) := ⟨y, hy, rfl⟩
    rw [W.symm.toHomeomorph.image_closure] at hy'
    exact closure_mono himg hy'
  let Wsummand : ∀ v : Fin n,
      krsDownSummand (1 - R₁ v) ≃ₗᵢ[ℂ] krsDownSummand (1 - R₂ v) := fun v ↦
    { toFun := fun ⟨x, hx⟩ ↦ ⟨W x, hW_mem v x hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨W.symm y, hW_symm_mem v y hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (W.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (W.apply_symm_apply y)
      map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ ↦ Subtype.ext (W.map_add x₁ x₂)
      map_smul' := fun c ⟨x, _⟩ ↦ Subtype.ext (W.map_smul c x)
      norm_map' := fun ⟨x, _⟩ ↦ W.norm_map x }
  let Wamb : lp (fun v : Fin n ↦ krsDownSummand (1 - R₁ v)) 2 ≃ₗᵢ[ℂ]
      lp (fun v : Fin n ↦ krsDownSummand (1 - R₂ v)) 2 :=
    (lpPiLpₗᵢ _ ℂ).trans
      ((LinearIsometryEquiv.piLpCongrRight 2 Wsummand).trans (lpPiLpₗᵢ _ ℂ).symm)
  have hWamb_ker : ∀ ξ : lp (fun v : Fin n ↦ krsDownSummand (1 - R₁ v)) 2,
      ξ ∈ LinearMap.ker (krsReflectDownSumCLM H₁ n (fun v ↦ 1 - R₁ v)).toLinearMap ↔
        Wamb ξ ∈ LinearMap.ker (krsReflectDownSumCLM H₂ n (fun v ↦ 1 - R₂ v)).toLinearMap := by
    intro ξ
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change krsReflectDownSumCLM H₁ n (fun v ↦ 1 - R₁ v) ξ = 0 ↔
      krsReflectDownSumCLM H₂ n (fun v ↦ 1 - R₂ v) (Wamb ξ) = 0
    rw [krsReflectDownSumCLM_apply, krsReflectDownSumCLM_apply]
    have hcoord : ∀ v : Fin n,
        ((Wamb ξ v : krsDownSummand (1 - R₂ v)) : H₂) =
          W ((ξ v : krsDownSummand (1 - R₁ v)) : H₁) := fun _ ↦ rfl
    simp_rw [hcoord, ← map_sum]
    exact W.map_eq_zero_iff.symm
  { toFun := fun ⟨ξ, hξ⟩ ↦ ⟨Wamb ξ, (hWamb_ker ξ).mp hξ⟩
    invFun := fun ⟨η, hη⟩ ↦ ⟨Wamb.symm η, (hWamb_ker (Wamb.symm η)).mpr (by simpa using hη)⟩
    left_inv := fun ⟨ξ, _⟩ ↦ Subtype.ext (Wamb.symm_apply_apply ξ)
    right_inv := fun ⟨η, _⟩ ↦ Subtype.ext (Wamb.apply_symm_apply η)
    map_add' := fun ⟨ξ₁, _⟩ ⟨ξ₂, _⟩ ↦ Subtype.ext (Wamb.map_add ξ₁ ξ₂)
    map_smul' := fun c ⟨ξ, _⟩ ↦ Subtype.ext (Wamb.map_smul c ξ)
    norm_map' := fun ⟨ξ, _⟩ ↦ Wamb.norm_map ξ }

@[simp]
theorem krsReflectUpCoord_congr {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {n : ℕ} {R₁ : Fin n → H₁ →L[ℂ] H₁} {R₂ : Fin n → H₂ →L[ℂ] H₂}
    (W : H₁ ≃ₗᵢ[ℂ] H₂) (hW : ∀ (v : Fin n) (x : H₁), W (R₁ v x) = R₂ v (W x))
    (η : KrsReflectUpSpace H₁ n R₁) (u : Fin n) :
    krsReflectUpCoord (krsReflectUpCongr W hW η) u = W (krsReflectUpCoord η u) := by
  rfl

/-- `krsReflectUpCongr W hW` intertwines `krsReflectUpOp` on `KrsReflectUpSpace H₁ n R₁` and
`KrsReflectUpSpace H₂ n R₂`. -/
theorem krsReflectUpCongr_intertwines {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {n : ℕ} {y : ℝ} {R₁ : Fin n → H₁ →L[ℂ] H₁} {R₂ : Fin n → H₂ →L[ℂ] H₂}
    (W : H₁ ≃ₗᵢ[ℂ] H₂) (hW : ∀ (v : Fin n) (x : H₁), W (R₁ v x) = R₂ v (W x))
    (hy : y < (n : ℝ) - 1) (hR₁ : IsProjectionSumFamily H₁ n y R₁)
    (hR₂ : IsProjectionSumFamily H₂ n y R₂)
    (v : Fin n) (ξ : KrsReflectUpSpace H₁ n R₁) :
    krsReflectUpCongr W hW (krsReflectUpOp H₁ n y R₁ v ξ) =
      krsReflectUpOp H₂ n y R₂ v (krsReflectUpCongr W hW ξ) := by
  refine krsReflectUpSpace_ext fun w ↦ ?_
  rw [krsReflectUpCoord_congr, krsReflectUpCoord_op hy hR₁ v ξ w,
    krsReflectUpCoord_op hy hR₂ v _ w, krsReflectUpCoord_congr]
  simp only [map_sub, map_smul, sub_apply, one_apply_eq_self, hW w (krsReflectUpCoord ξ v)]
  split_ifs <;> simp

/-- Tensoring a projection-sum family on `H₀` on the right by `1_K` yields a projection-sum
family on `H₀ ⊗[ℂ] K` at the same scalar `y`. -/
theorem isProjectionSumFamily_tensor_one {H₀ : Type u} {K : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CompleteSpace (H₀ ⊗[ℂ] K)] {n : ℕ} {y : ℝ}
    {R₀ : Fin n → H₀ →L[ℂ] H₀} (hR₀ : IsProjectionSumFamily H₀ n y R₀) :
    IsProjectionSumFamily (H₀ ⊗[ℂ] K) n y (fun v ↦ TensorProduct.mapL (R₀ v) 1) := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.mul_def, ← TensorProduct.mapL_comp,
        ← ContinuousLinearMap.mul_def, (hR₀.1 v).isIdempotentElem.eq]
      rfl
    · rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        (hR₀.1 v).isSelfAdjoint.star_eq, star_one]
  · have hsum_mapL : ∀ s : Finset (Fin n),
        (∑ v ∈ s, TensorProduct.mapL (R₀ v) (1 : K →L[ℂ] K)) =
          TensorProduct.mapL (∑ v ∈ s, R₀ v) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, TensorProduct.mapL_add_left]
    rw [hsum_mapL, hR₀.2, TensorProduct.mapL_smul_left,
      show TensorProduct.mapL (1 : H₀ →L[ℂ] H₀) (1 : K →L[ℂ] K) = 1 from TensorProduct.mapL_id_id]

/-- **Tensor-factorization preservation for upward KRS reflection.** For any Hilbert spaces `H₀`
and `K` with `[CompleteSpace (H₀ ⊗[ℂ] K)]` and any projection-sum family `R₀` on `H₀` at
`y < n - 1`, `KrsReflectUpSpace (H₀ ⊗[ℂ] K) n (fun v ↦ TensorProduct.mapL (R₀ v) 1)` is
unitarily equivalent to `KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K` intertwining the reflected projections
with `TensorProduct.mapL (krsReflectUpOp H₀ n y R₀ v) 1`. -/
theorem krsReflectUp_tensor_equiv {H₀ : Type u} {K : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CompleteSpace (H₀ ⊗[ℂ] K)] {n : ℕ} {y : ℝ}
    {R₀ : Fin n → H₀ →L[ℂ] H₀} (hy : y < (n : ℝ) - 1)
    (hR₀ : IsProjectionSumFamily H₀ n y R₀) :
    let R := fun v : Fin n ↦ TensorProduct.mapL (R₀ v) (1 : K →L[ℂ] K)
    ∃ U : KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R ≃ₗᵢ[ℂ] KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K,
      ∀ (v : Fin n) (ζ : KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R),
        U (krsReflectUpOp (H₀ ⊗[ℂ] K) n y R v ζ) =
          TensorProduct.mapL (krsReflectUpOp H₀ n y R₀ v) 1 (U ζ) := by
  intro R
  let F₀ : Fin n → Type u := fun w ↦ krsDownSummand (1 - R₀ w)
  have hR_fam : IsProjectionSumFamily (H₀ ⊗[ℂ] K) n y R := isProjectionSumFamily_tensor_one hR₀
  have hmem_tmul : ∀ (ξ : KrsReflectUpSpace H₀ n R₀) (k : K) (v : Fin n),
      krsReflectUpCoord ξ v ⊗ₜ[ℂ] k ∈ krsDownSummand (1 - R v) := by
    intro ξ k v
    refine Submodule.le_topologicalClosure _ ⟨krsReflectUpCoord ξ v ⊗ₜ[ℂ] k, ?_⟩
    change (1 - R v) (krsReflectUpCoord ξ v ⊗ₜ[ℂ] k) = _
    have hfix := krsReflectUpCoord_self_eq hR₀.1 ξ v
    rw [sub_apply, one_apply_eq_self] at hfix
    rw [sub_apply, one_apply_eq_self,
      show R v (krsReflectUpCoord ξ v ⊗ₜ[ℂ] k) = R₀ v (krsReflectUpCoord ξ v) ⊗ₜ[ℂ] k from rfl,
      ← TensorProduct.sub_tmul, hfix]
  let mkVec (ξ : KrsReflectUpSpace H₀ n R₀) (k : K) : KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R :=
    let g : ∀ u : Fin n, krsDownSummand (1 - R u) := fun u ↦
      ⟨krsReflectUpCoord ξ u ⊗ₜ[ℂ] k, hmem_tmul ξ k u⟩
    ⟨∑ v : Fin n, lp.singleContinuousLinearMap ℂ (fun w ↦ krsDownSummand (1 - R w)) 2 v (g v), by
      rw [LinearMap.mem_ker]
      change krsReflectDownSumCLM (H₀ ⊗[ℂ] K) n (fun w ↦ 1 - R w) _ = 0
      rw [krsReflectDownSumCLM_apply]
      have hc : ∀ v : Fin n,
          (((∑ u : Fin n, lp.singleContinuousLinearMap ℂ (fun w ↦ krsDownSummand (1 - R w)) 2 u
              (g u)) v : krsDownSummand (1 - R v)) : H₀ ⊗[ℂ] K) =
            krsReflectUpCoord ξ v ⊗ₜ[ℂ] k :=
        fun v ↦ by rw [sum_lp_single_apply g v]
      simp_rw [hc, ← TensorProduct.sum_tmul, sum_krsReflectUpCoord, TensorProduct.zero_tmul]⟩
  have hmkVec_coord : ∀ (ξ : KrsReflectUpSpace H₀ n R₀) (k : K) (v : Fin n),
      krsReflectUpCoord (mkVec ξ k) v = krsReflectUpCoord ξ v ⊗ₜ[ℂ] k := by
    intro ξ k v
    let g : ∀ u : Fin n, krsDownSummand (1 - R u) := fun u ↦
      ⟨krsReflectUpCoord ξ u ⊗ₜ[ℂ] k, hmem_tmul ξ k u⟩
    change (((∑ u : Fin n, lp.singleContinuousLinearMap ℂ (fun w ↦ krsDownSummand (1 - R w)) 2 u
        (g u)) v : krsDownSummand (1 - R v)) : H₀ ⊗[ℂ] K) = _
    rw [sum_lp_single_apply g v]
  let φBilin : KrsReflectUpSpace H₀ n R₀ →ₗ[ℂ] K →ₗ[ℂ] KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R :=
    { toFun := fun ξ ↦
        { toFun := fun k ↦ mkVec ξ k
          map_add' k₁ k₂ := krsReflectUpSpace_ext fun v ↦ by
            have hadd : krsReflectUpCoord (mkVec ξ k₁ + mkVec ξ k₂) v =
                krsReflectUpCoord (mkVec ξ k₁) v + krsReflectUpCoord (mkVec ξ k₂) v := rfl
            rw [hadd, hmkVec_coord, hmkVec_coord, hmkVec_coord, TensorProduct.tmul_add]
          map_smul' c k := krsReflectUpSpace_ext fun v ↦ by
            have hsm : krsReflectUpCoord (c • mkVec ξ k) v =
                c • krsReflectUpCoord (mkVec ξ k) v := rfl
            rw [RingHom.id_apply, hsm, hmkVec_coord, hmkVec_coord, TensorProduct.tmul_smul] }
      map_add' ξ₁ ξ₂ := by
        ext k
        refine krsReflectUpSpace_ext fun v ↦ ?_
        have hadd : krsReflectUpCoord (mkVec ξ₁ k + mkVec ξ₂ k) v =
            krsReflectUpCoord (mkVec ξ₁ k) v + krsReflectUpCoord (mkVec ξ₂ k) v := rfl
        have hadd₀ : krsReflectUpCoord (ξ₁ + ξ₂) v =
            krsReflectUpCoord ξ₁ v + krsReflectUpCoord ξ₂ v := rfl
        change krsReflectUpCoord (mkVec (ξ₁ + ξ₂) k) v =
          krsReflectUpCoord (mkVec ξ₁ k + mkVec ξ₂ k) v
        rw [hadd, hmkVec_coord, hmkVec_coord, hmkVec_coord, hadd₀, TensorProduct.add_tmul]
      map_smul' c ξ := by
        ext k
        refine krsReflectUpSpace_ext fun v ↦ ?_
        have hsm : krsReflectUpCoord (c • mkVec ξ k) v =
            c • krsReflectUpCoord (mkVec ξ k) v := rfl
        have hsm₀ : krsReflectUpCoord (c • ξ) v = c • krsReflectUpCoord ξ v := rfl
        change krsReflectUpCoord (mkVec (c • ξ) k) v = krsReflectUpCoord (c • mkVec ξ k) v
        rw [hsm, hmkVec_coord, hmkVec_coord, hsm₀, TensorProduct.smul_tmul'] }
  let Φ : KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K →ₗ[ℂ] KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R :=
    TensorProduct.lift φBilin
  have hΦ_tmul : ∀ (ξ : KrsReflectUpSpace H₀ n R₀) (k : K) (v : Fin n),
      krsReflectUpCoord (Φ (ξ ⊗ₜ[ℂ] k)) v = krsReflectUpCoord ξ v ⊗ₜ[ℂ] k := hmkVec_coord
  have hΦ_inner : ∀ z₁ z₂ : KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K,
      ⟪Φ z₁, Φ z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul ξ₁ k₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul ξ₂ k₂ =>
        rw [krsReflectUpSpace_inner_eq (Φ (ξ₁ ⊗ₜ[ℂ] k₁)) (Φ (ξ₂ ⊗ₜ[ℂ] k₂))]
        simp_rw [hΦ_tmul, TensorProduct.inner_tmul, ← Finset.sum_mul,
          ← krsReflectUpSpace_inner_eq]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]
  let Φli : KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K →ₗᵢ[ℂ] KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R :=
    Φ.isometryOfInner hΦ_inner
  have hny_pos : 0 < (n : ℝ) - y := by linarith
  let projUp₀ : ∀ (v : Fin n) (x : H₀), KrsReflectUpSpace H₀ n R₀ := fun v x ↦
    let g₀ : ∀ u : Fin n, F₀ u := fun u ↦
      ⟨(1 - R₀ u) ((1 - R₀ v) x), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
    ⟨lp.singleContinuousLinearMap ℂ F₀ 2 v
        ⟨(1 - R₀ v) x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ -
      ((1 / ((n : ℝ) - y) : ℝ) : ℂ) • ∑ w : Fin n,
        lp.singleContinuousLinearMap ℂ F₀ 2 w (g₀ w), by
      rw [LinearMap.mem_ker]
      change krsReflectDownSumCLM H₀ n (fun w ↦ 1 - R₀ w) _ = 0
      rw [krsReflectDownSumCLM_apply]
      have hcoord : ∀ w : Fin n,
          (((lp.singleContinuousLinearMap ℂ F₀ 2 v
              ⟨(1 - R₀ v) x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ -
            ((1 / ((n : ℝ) - y) : ℝ) : ℂ) • ∑ u : Fin n,
              lp.singleContinuousLinearMap ℂ F₀ 2 u (g₀ u)) w :
            F₀ w) : H₀) =
            (if w = v then (1 - R₀ v) x else 0) -
              ((1 / ((n : ℝ) - y) : ℝ) : ℂ) • (1 - R₀ w) ((1 - R₀ v) x) := by
        intro w
        rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, Submodule.coe_sub,
          Submodule.coe_smul, sum_lp_single_apply g₀ w, lp.singleContinuousLinearMap_apply]
        congr 1
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv]
      simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.smul_sum, ← sum_apply, (isProjectionSumFamily_one_sub hR₀).2, smul_apply,
        one_apply_eq_self, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hny_pos.ne',
        Complex.ofReal_one, one_smul, sub_self]⟩
  have hprojUp₀_coord : ∀ (v : Fin n) (x : H₀) (u : Fin n),
      krsReflectUpCoord (projUp₀ v x) u =
        (if u = v then (1 - R₀ v) x else 0) -
          ((1 / ((n : ℝ) - y) : ℝ) : ℂ) • (1 - R₀ u) ((1 - R₀ v) x) := by
    intro v x u
    let g₀ : ∀ q : Fin n, F₀ q := fun q ↦
      ⟨(1 - R₀ q) ((1 - R₀ v) x), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
    change (((lp.singleContinuousLinearMap ℂ F₀ 2 v
        ⟨(1 - R₀ v) x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ -
      ((1 / ((n : ℝ) - y) : ℝ) : ℂ) • ∑ w : Fin n,
        lp.singleContinuousLinearMap ℂ F₀ 2 w (g₀ w)) u : F₀ u) : H₀) = _
    rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, Submodule.coe_sub,
      Submodule.coe_smul, sum_lp_single_apply g₀ u, lp.singleContinuousLinearMap_apply]
    congr 1
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hsurj : Function.Surjective Φli := by
    intro ζ
    have hw_ex : ∀ v : Fin n, ∃ w : H₀ ⊗[ℂ] K, (1 - R v) w = krsReflectUpCoord ζ v := by
      intro v
      have hv_mem : krsReflectUpCoord ζ v ∈ (1 - R v).range := by
        rw [← (ContinuousLinearMap.IsIdempotentElem.isClosed_range
          (hR_fam.1 v).one_sub.isIdempotentElem).submodule_topologicalClosure_eq]
        exact krsReflectUpCoord_mem ζ v
      exact hv_mem
    choose w hw using hw_ex
    have hsum_ex : ∀ v : Fin n, ∃ (m : ℕ) (a : Fin m → H₀) (b : Fin m → K),
        w v = ∑ j : Fin m, a j ⊗ₜ[ℂ] b j := fun v ↦ TensorProduct.exists_sum_tmul_eq (w v)
    choose m a b hab using hsum_ex
    have hζ_decomp : ∀ v : Fin n,
        krsReflectUpCoord ζ v = ∑ j : Fin (m v), (1 - R₀ v) (a v j) ⊗ₜ[ℂ] b v j := by
      intro v
      rw [← hw v, hab v, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_apply, one_apply_eq_self,
        show R v (a v j ⊗ₜ[ℂ] b v j) = R₀ v (a v j) ⊗ₜ[ℂ] b v j from rfl,
        ← TensorProduct.sub_tmul]
      rfl
    let z : KrsReflectUpSpace H₀ n R₀ ⊗[ℂ] K :=
      ∑ v : Fin n, ∑ j : Fin (m v), projUp₀ v (a v j) ⊗ₜ[ℂ] b v j
    refine ⟨z, krsReflectUpSpace_ext fun u ↦ ?_⟩
    let coordHom : KrsReflectUpSpace (H₀ ⊗[ℂ] K) n R →+ H₀ ⊗[ℂ] K :=
      AddMonoidHom.mk' (fun η ↦ krsReflectUpCoord η u) fun _ _ ↦ rfl
    change coordHom (Φ z) = krsReflectUpCoord ζ u
    rw [show z = ∑ v : Fin n, ∑ j : Fin (m v), projUp₀ v (a v j) ⊗ₜ[ℂ] b v j from rfl,
      map_sum, map_sum]
    simp_rw [map_sum, show ∀ x, coordHom x = krsReflectUpCoord x u from fun _ ↦ rfl, hΦ_tmul,
      hprojUp₀_coord, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', Finset.sum_sub_distrib,
      ← Finset.smul_sum]
    have hfirst : (∑ v : Fin n, ∑ j : Fin (m v),
        (if u = v then (1 - R₀ v) (a v j) else 0) ⊗ₜ[ℂ] b v j) = krsReflectUpCoord ζ u := by
      have hterm : ∀ v : Fin n,
          (∑ j : Fin (m v), (if u = v then (1 - R₀ v) (a v j) else 0) ⊗ₜ[ℂ] b v j) =
            if u = v then krsReflectUpCoord ζ v else 0 := by
        intro v
        by_cases huv : u = v
        · subst huv; simp [hζ_decomp u]
        · simp [huv]
      simp_rw [hterm]
      exact (Finset.sum_eq_single u (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)).trans
        (by simp)
    have hsecond : (∑ v : Fin n, ∑ j : Fin (m v),
        (1 - R₀ u) ((1 - R₀ v) (a v j)) ⊗ₜ[ℂ] b v j) = 0 := by
      have hterm : ∀ (v : Fin n) (j : Fin (m v)),
          (1 - R₀ u) ((1 - R₀ v) (a v j)) ⊗ₜ[ℂ] b v j =
            (1 - R u) ((1 - R₀ v) (a v j) ⊗ₜ[ℂ] b v j) := fun v j ↦ by
        symm
        rw [sub_apply, one_apply_eq_self,
          show R u ((1 - R₀ v) (a v j) ⊗ₜ[ℂ] b v j) =
            R₀ u ((1 - R₀ v) (a v j)) ⊗ₜ[ℂ] b v j from rfl,
          ← TensorProduct.sub_tmul]
        rfl
      simp_rw [hterm, ← map_sum, ← hζ_decomp, sum_krsReflectUpCoord, map_zero]
    rw [hfirst, hsecond, smul_zero, sub_zero]
  let U := (LinearIsometryEquiv.ofSurjective Φli hsurj).symm
  refine ⟨U, fun v ζ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (LinearIsometryEquiv.ofSurjective Φli hsurj).surjective ζ
  apply (LinearIsometryEquiv.ofSurjective Φli hsurj).injective
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  change krsReflectUpOp (H₀ ⊗[ℂ] K) n y R v (Φ z) =
    Φ (TensorProduct.mapL (krsReflectUpOp H₀ n y R₀ v) 1 z)
  induction z using TensorProduct.inductionOn with
  | tmul ξ k =>
    refine krsReflectUpSpace_ext fun w ↦ ?_
    change krsReflectUpCoord (krsReflectUpOp (H₀ ⊗[ℂ] K) n y R v (Φ (ξ ⊗ₜ[ℂ] k))) w =
      krsReflectUpCoord (Φ ((krsReflectUpOp H₀ n y R₀ v ξ) ⊗ₜ[ℂ] k)) w
    rw [hΦ_tmul, krsReflectUpCoord_op hy hR₀ v ξ w,
      krsReflectUpCoord_op hy hR_fam v (Φ (ξ ⊗ₜ[ℂ] k)) w, hΦ_tmul, TensorProduct.sub_tmul]
    congr 1
    · rw [← TensorProduct.smul_tmul']
      split_ifs with hwv
      · subst hwv; rfl
      · simp
    · rw [← TensorProduct.smul_tmul']
      congr 1
      rw [sub_apply, one_apply_eq_self,
        show R w (krsReflectUpCoord ξ v ⊗ₜ[ℂ] k) =
          R₀ w (krsReflectUpCoord ξ v) ⊗ₜ[ℂ] k from rfl,
        ← TensorProduct.sub_tmul]
      rfl
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

end CStarAlgebra
