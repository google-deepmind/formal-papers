module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkKoszulLeading
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NilpotentPurity

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Twisted Dwork Koszul Perturbation, Cyclic Basis, and Companion Connection Matrix

Twisted Dwork Koszul perturbation, cyclic basis, and companion connection matrix in dimension
`n = m + 1`, sign `s : ℤˣ`, and radius exponent `ρ ∈ [dworkB p, p * dworkC p]`:

- Twisted relative operators `relOp hρ s i = D_{i, s} - D_{m, s}` and remainder `remOp hρ s i`
  satisfying `‖d_R ∘ s_L‖ ≤ p^{-1/4} < 1`.
- Ultrametric Neumann-series chain isomorphism `koszulIso`, contracting homotopy `koszulHomotopy`,
  and `TateDisk`-linear top cohomology projection `koszulProj` (`π_Δ`).
- Cyclic basis `cyclicBasis` (`f_j = π_Δ (D_{m, s}^j 1)`), isometric change-of-basis equivalence
  `cyclicBasisEquiv`, `TateDisk`-linear coordinates `cyclicCoord`, and companion connection matrix
  `dworkConnMatrix` (`G^s(t)`) satisfying `G^s(0) = jordanShiftMatrix ℂ_[p] (m + 1)`, restriction
  compatibility, and the `≤ p^{-1/4}` Eisenstein approximation at `ρ = dworkB p`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal Matrix

/-- Twisted scalar factor `γ_s = s · γ ∈ ℂ_[p]`. -/
def dworkGammaSigned (p : ℕ) [Fact p.Prime] (s : ℤˣ) : ℂ_[p] :=
  ((s : ℤ) : ℂ_[p]) * dworkGamma p

/-! ### Twisted Koszul Perturbation (`koszulIso`, `koszulHomotopy`, `koszulProj`) -/

section TwistedKoszul

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}

lemma norm_dworkGammaSigned (s : ℤˣ) :
    ‖dworkGammaSigned p s‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  rw [dworkGammaSigned, norm_mul, DworkSpace.norm_units_intCast, one_mul, norm_dworkGamma]

lemma dworkGammaSigned_ne_zero (s : ℤˣ) : dworkGammaSigned p s ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dworkGammaSigned]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _).ne'

private lemma rpow_neg_quarter_lt_one : (p : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)

/-- Relative twisted differential operator `D_{i, s} - D_{m, s}` for `i : Fin m`. -/
def relOp (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i : Fin m) :
    DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  DworkSpace.twistedOp hρ s i.castSucc - DworkSpace.twistedOp hρ s (Fin.last m)

/-- Perturbation remainder `relOp - (s · γ) • leadingOp`. -/
def remOp (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i : Fin m) :
    DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  (DworkSpace.eulerOp i.castSucc - DworkSpace.eulerOp (Fin.last m)) +
    DworkSpace.mulLeftCLM
      (((s : ℤ) : ℂ_[p]) •
        (DworkSpace.etaTail hρ i.castSucc - DworkSpace.etaTail hρ (Fin.last m)))

lemma relOp_eq_leading_add_rem (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i : Fin m) :
    relOp hρ s i = dworkGammaSigned p s • leadingOp i + remOp hρ s i := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [relOp, remOp, dworkGammaSigned, leadingOp_apply, FunLike.coe_sub, FunLike.coe_add,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, DworkSpace.twistedOp_apply,
    DworkSpace.mulLeftCLM_apply, DworkSpace.etaElem_eq_add_tail, smul_add, smul_sub,
    smul_mul_assoc, sub_mul, add_mul, mul_smul]
  abel

lemma relOp_comm (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i j : Fin m) :
    (relOp hρ s i).comp (relOp hρ s j) = (relOp hρ s j).comp (relOp hρ s i) := by
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 := congr_arg (fun L => L f) (DworkSpace.twistedOp_comm hρ s i.castSucc j.castSucc)
  have h2 := congr_arg (fun L => L f) (DworkSpace.twistedOp_comm hρ s i.castSucc (Fin.last m))
  have h3 := congr_arg (fun L => L f) (DworkSpace.twistedOp_comm hρ s (Fin.last m) j.castSucc)
  simp only [relOp, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, map_sub] at *
  rw [h1, h2, h3]; abel

lemma relOp_mul_ofTateDisk (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i : Fin m)
    (a : TateDisk p (dworkRadius p (m + 1) ρ)) (f : DworkSpace p (m + 1) ρ) :
    relOp hρ s i (DworkSpace.ofTateDisk a * f) = DworkSpace.ofTateDisk a * relOp hρ s i f := by
  simp only [relOp, FunLike.coe_sub, Pi.sub_apply, DworkSpace.twistedOp_mul_ofTateDisk]
  ring

lemma relOp_restrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i : Fin m)
    (f : DworkSpace p (m + 1) ρ₂) :
    DworkSpace.restrict h (relOp hρ₂ s i f) =
      relOp (h.trans_lt hρ₂) s i (DworkSpace.restrict h f) := by
  simp only [relOp, FunLike.coe_sub, Pi.sub_apply, map_sub, DworkSpace.twistedOp_restrict]

lemma norm_remOp_le (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (i : Fin m) :
    ‖remOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i‖ ≤
      max 1 ((p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-(1 : ℝ) / 2)) := by
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left zero_le_one) fun f => ?_
  have he : ‖DworkSpace.eulerOp i.castSucc f - DworkSpace.eulerOp (Fin.last m) f‖ ≤
      1 * ‖f‖ := by
    rw [one_mul, sub_eq_add_neg]
    refine (DworkSpace.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    refine max_le ?_ ?_
    · exact ((DworkSpace.eulerOp i.castSucc).le_opNorm f).trans
        ((mul_le_mul_of_nonneg_right (DworkSpace.norm_eulerOp_le _) (norm_nonneg f)).trans_eq
          (one_mul _))
    · exact ((DworkSpace.eulerOp (Fin.last m)).le_opNorm f).trans
        ((mul_le_mul_of_nonneg_right (DworkSpace.norm_eulerOp_le _) (norm_nonneg f)).trans_eq
          (one_mul _))
  have ht : ‖DworkSpace.mulLeftCLM (((s : ℤ) : ℂ_[p]) •
        (DworkSpace.etaTail hρ i.castSucc - DworkSpace.etaTail hρ (Fin.last m))) f‖ ≤
      ((p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-(1 : ℝ) / 2)) * ‖f‖ := by
    refine (norm_mul_le _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [norm_smul, DworkSpace.norm_units_intCast, one_mul, sub_eq_add_neg]
    refine (DworkSpace.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    refine max_le ?_ ?_
    · simpa [DworkSpace.norm_gamma_smul_var] using DworkSpace.norm_etaTail_le hρ_hi i.castSucc
    · simpa [DworkSpace.norm_gamma_smul_var] using DworkSpace.norm_etaTail_le hρ_hi (Fin.last m)
  exact (DworkSpace.norm_add_le_max _ _).trans
    (max_le (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
      (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f))))

/-- Scaled leading homotopy `s_L = (s · γ)⁻¹ • s̃₀`. -/
def scaledLeadingHomotopy (s : ℤˣ) (r : ℕ) :
    KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] KoszulSpace p m ρ r :=
  (dworkGammaSigned p s)⁻¹ • leadingHomotopy r

lemma norm_scaledLeadingHomotopy_le (s : ℤˣ) (r : ℕ) :
    ‖(scaledLeadingHomotopy s r : KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] _)‖ ≤
      (p : ℝ) ^ (-(ρ - 1 / ((p : ℝ) - 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [scaledLeadingHomotopy, norm_smul, norm_inv, norm_dworkGammaSigned,
    ← Real.rpow_neg hp_pos.le]
  calc (p : ℝ) ^ (-(-(1 : ℝ) / ((p : ℝ) - 1))) * ‖leadingHomotopy r‖
      ≤ (p : ℝ) ^ (-(-(1 : ℝ) / ((p : ℝ) - 1))) * (p : ℝ) ^ (-ρ) :=
        mul_le_mul_of_nonneg_left (norm_leadingHomotopy_le r) (by positivity)
    _ = (p : ℝ) ^ (-(ρ - 1 / ((p : ℝ) - 1))) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring

/-- Perturbation endomorphism `d_R r ∘ s_L r` on `KoszulSpace p m ρ (r + 1)`. -/
def koszulPerturb (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (r : ℕ) :
    KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] KoszulSpace p m ρ (r + 1) :=
  (koszulDiff (remOp hρ s) r).comp (scaledLeadingHomotopy s r)

lemma norm_koszulPerturb_le (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (r : ℕ) :
    ‖koszulPerturb (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s r‖ ≤
      (p : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  have hB : dworkB p = 1 / ((p : ℝ) - 1) + 1 / 4 := rfl
  have hR : ‖koszulDiff (m := m) (remOp hρ s) r‖ ≤
      max 1 ((p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-(1 : ℝ) / 2)) :=
    norm_koszulDiff_le (m := m) (remOp hρ s) r (le_max_of_le_left zero_le_one)
      (norm_remOp_le (m := m) hρ_hi s)
  have hS := norm_scaledLeadingHomotopy_le (p := p) (m := m) (ρ := ρ) s r
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hR hS (norm_nonneg _) (le_max_of_le_left zero_le_one)).trans ?_)
  rw [max_mul_of_nonneg _ _ (by positivity), one_mul]
  refine max_le ?_ ?_
  · exact Real.rpow_le_rpow_of_exponent_le hp1.le (by rw [hB] at hρ_lo; linarith)
  · rw [mul_right_comm, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)

/-- Chain isomorphism `U_r : (K^r, d_L) ≃L[ℂ_[p]] (K^r, d_Δ)` with `U_0 = id` and
`U_{k+1} = id + d_R k ∘ s_L k`, inverted via `neumann_isUnit_ultra`. -/
def koszulIso (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    (r : ℕ) → KoszulSpace p m ρ r ≃L[ℂ_[p]] KoszulSpace p m ρ r
  | 0 => ContinuousLinearEquiv.refl ℂ_[p] _
  | k + 1 =>
      Classical.choose (neumann_isUnit_ultra
        (koszulPerturb (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k)
        ((norm_koszulPerturb_le (m := m) hρ_lo hρ_hi s k).trans_lt
          (Real.rpow_lt_one_of_one_lt_of_neg
            (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)))
        (fun x y => IsUltrametricDist.norm_add_le_max x y))

@[simp] lemma koszulIso_zero (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    koszulIso (m := m) hρ_lo hρ_hi s 0 = ContinuousLinearEquiv.refl ℂ_[p] _ := rfl

lemma koszulIso_succ_toCLM (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (k : ℕ) :
    (koszulIso (m := m) hρ_lo hρ_hi s (k + 1)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ_[p] _ +
        koszulPerturb (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k :=
  (Classical.choose_spec (neumann_isUnit_ultra
    (koszulPerturb (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k)
    ((norm_koszulPerturb_le (m := m) hρ_lo hρ_hi s k).trans_lt rpow_neg_quarter_lt_one)
    (fun x y => IsUltrametricDist.norm_add_le_max x y))).1

lemma norm_koszulIso_symm_le (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (r : ℕ) :
    ‖(koszulIso (m := m) hρ_lo hρ_hi s r).symm.toContinuousLinearMap‖ ≤ 1 := by
  cases r with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k =>
      exact (Classical.choose_spec (neumann_isUnit_ultra
        (koszulPerturb (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k)
        ((norm_koszulPerturb_le (m := m) hρ_lo hρ_hi s k).trans_lt rpow_neg_quarter_lt_one)
        (fun x y => IsUltrametricDist.norm_add_le_max x y))).2.2.2

lemma norm_koszulIso_le (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (r : ℕ) :
    ‖(koszulIso (m := m) hρ_lo hρ_hi s r).toContinuousLinearMap‖ ≤ 1 := by
  cases r with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k =>
      rw [koszulIso_succ_toCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ω => ?_
      rw [one_mul, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl
        (((koszulPerturb _ s k).le_opNorm ω).trans
          ((mul_le_mul_of_nonneg_right ((norm_koszulPerturb_le (m := m) hρ_lo hρ_hi s k).trans
            rpow_neg_quarter_lt_one.le) (norm_nonneg ω)).trans_eq (one_mul _))))

lemma norm_koszulIso_symm_sub_id_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (r : ℕ) :
    ‖(koszulIso (m := m) hρ_lo hρ_hi s r).symm.toContinuousLinearMap -
      ContinuousLinearMap.id ℂ_[p] _‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := by
  cases r with
  | zero =>
      have : (koszulIso (p := p) (m := m) hρ_lo hρ_hi s 0).symm.toContinuousLinearMap -
          ContinuousLinearMap.id ℂ_[p] _ = 0 := sub_self _
      rw [this, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  | succ k =>
      set U := koszulIso (p := p) (m := m) hρ_lo hρ_hi s (k + 1)
      set T := koszulPerturb (p := p) (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k
      have hdiff : U.symm.toContinuousLinearMap - ContinuousLinearMap.id ℂ_[p] _ =
          -(T.comp U.symm.toContinuousLinearMap) := by
        have hcomp : U.toContinuousLinearMap.comp U.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ_[p] _ := by ext x; simp
        rw [koszulIso_succ_toCLM, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.id_comp] at hcomp
        have hcomp' : U.symm.toContinuousLinearMap + T.comp U.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ_[p] _ := hcomp
        refine eq_neg_of_add_eq_zero_left ?_
        have hre : U.symm.toContinuousLinearMap - ContinuousLinearMap.id ℂ_[p] _ +
            T.comp U.symm.toContinuousLinearMap =
            (U.symm.toContinuousLinearMap + T.comp U.symm.toContinuousLinearMap) -
            ContinuousLinearMap.id ℂ_[p] _ := by abel
        rw [hre, hcomp', sub_self]
      rw [hdiff, norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_koszulPerturb_le (m := m) hρ_lo hρ_hi s k)
          (norm_koszulIso_symm_le hρ_lo hρ_hi s (k + 1)) (norm_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)).trans_eq (mul_one _))

/-- Chain map intertwining `d_Δ ∘ U_r = U_{r+1} ∘ d_L` for all `r < m`. -/
theorem koszulDiff_comp_koszulIso (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) {r : ℕ} (hr : r < m) :
    (koszulDiff (m := m) (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) r).comp
        (koszulIso hρ_lo hρ_hi s r).toContinuousLinearMap =
      (koszulIso hρ_lo hρ_hi s (r + 1)).toContinuousLinearMap.comp
        (dworkGammaSigned p s • koszulDiff leadingOp r) := by
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  set γ := dworkGammaSigned p s
  have hγ : γ ≠ 0 := dworkGammaSigned_ne_zero s
  have hsplit : ∀ t, koszulDiff (m := m) (relOp hρ s) t =
      γ • koszulDiff leadingOp t + koszulDiff (remOp hρ s) t := fun t => by
    rw [← koszulDiff_smul, ← koszulDiff_add]
    congr 1; funext i; exact relOp_eq_leading_add_rem hρ s i
  cases r with
  | zero =>
      rw [koszulIso_succ_toCLM, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
      change koszulDiff (relOp hρ s) 0 =
        γ • koszulDiff leadingOp 0 +
          (koszulDiff (remOp hρ s) 0).comp
            ((γ⁻¹ • leadingHomotopy 0).comp (γ • koszulDiff leadingOp 0))
      have hcancel : (γ⁻¹ • leadingHomotopy (p := p) (m := m) (ρ := ρ) 0).comp
          (γ • koszulDiff leadingOp 0) = ContinuousLinearMap.id ℂ_[p] _ := by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          inv_mul_cancel₀ hγ, one_smul, leadingHomotopy_zero_comp_diff hr]
      rw [hcancel, ContinuousLinearMap.comp_id, hsplit 0]
  | succ k =>
      rw [koszulIso_succ_toCLM, koszulIso_succ_toCLM, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
      have hd2 : (koszulDiff (m := m) (relOp hρ s) (k + 1)).comp
          (koszulDiff (relOp hρ s) k) = 0 :=
        koszulDiff_comp_koszulDiff (m := m) (relOp hρ s) (relOp_comm hρ s) k
      have hdL2 : (koszulDiff (p := p) (m := m) (ρ := ρ) leadingOp (k + 1)).comp
          (koszulDiff leadingOp k) = 0 :=
        koszulDiff_comp_koszulDiff (p := p) (m := m) (ρ := ρ) leadingOp leadingOp_comm k
      have hcommR : (koszulDiff (m := m) (relOp hρ s) (k + 1)).comp
          (koszulDiff (remOp hρ s) k) =
          -((koszulDiff (remOp hρ s) (k + 1)).comp (γ • koszulDiff leadingOp k)) := by
        have hsum : (koszulDiff (m := m) (relOp hρ s) (k + 1)).comp
            (γ • koszulDiff leadingOp k) +
            (koszulDiff (relOp hρ s) (k + 1)).comp (koszulDiff (remOp hρ s) k) = 0 := by
          rw [← ContinuousLinearMap.comp_add, ← hsplit k, hd2]
        have h1 : (koszulDiff (m := m) (relOp hρ s) (k + 1)).comp
            (γ • koszulDiff leadingOp k) =
            (koszulDiff (remOp hρ s) (k + 1)).comp (γ • koszulDiff leadingOp k) := by
          rw [hsplit (k + 1), ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.comp_smul, hdL2, smul_zero, smul_zero, zero_add]
        rw [h1] at hsum; exact eq_neg_of_add_eq_zero_right hsum
      have hmid : (γ • koszulDiff (m := m) leadingOp k).comp (scaledLeadingHomotopy s k) +
          (scaledLeadingHomotopy s (k + 1)).comp (γ • koszulDiff leadingOp (k + 1)) =
          ContinuousLinearMap.id ℂ_[p] (KoszulSpace p m ρ (k + 1)) := by
        simp only [scaledLeadingHomotopy, γ, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_smul,
          mul_inv_cancel₀ (dworkGammaSigned_ne_zero s),
          inv_mul_cancel₀ (dworkGammaSigned_ne_zero s), one_smul]
        exact leadingHomotopy_middle_eq (p := p) (ρ := ρ) hr
      have hsub_id : ContinuousLinearMap.id ℂ_[p] (KoszulSpace p m ρ (k + 1)) -
          (γ • koszulDiff (m := m) leadingOp k).comp (scaledLeadingHomotopy s k) =
          (scaledLeadingHomotopy s (k + 1)).comp (γ • koszulDiff leadingOp (k + 1)) :=
        sub_eq_of_eq_add' hmid.symm
      change koszulDiff (relOp hρ s) (k + 1) +
          (koszulDiff (relOp hρ s) (k + 1)).comp
            ((koszulDiff (remOp hρ s) k).comp (scaledLeadingHomotopy s k)) =
        γ • koszulDiff leadingOp (k + 1) +
          ((koszulDiff (remOp hρ s) (k + 1)).comp (scaledLeadingHomotopy s (k + 1))).comp
            (γ • koszulDiff leadingOp (k + 1))
      rw [← ContinuousLinearMap.comp_assoc, hcommR, ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.comp_assoc (koszulDiff (remOp hρ s) (k + 1)),
        ContinuousLinearMap.comp_assoc (koszulDiff (remOp hρ s) (k + 1)),
        hsplit (k + 1), ← hsub_id, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      abel

/-- Contracting homotopy `s_Δ r = U_r ∘ s_L r ∘ U_{r+1}⁻¹` for the twisted complex. -/
def koszulHomotopy (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (r : ℕ) :
    KoszulSpace p m ρ (r + 1) →L[ℂ_[p]] KoszulSpace p m ρ r :=
  (koszulIso hρ_lo hρ_hi s r).toContinuousLinearMap.comp
    ((scaledLeadingHomotopy s r).comp
      (koszulIso hρ_lo hρ_hi s (r + 1)).symm.toContinuousLinearMap)

/-- Twisted Koszul projection `π_Δ : DworkSpace p (m + 1) ρ →L DworkSpace p (m + 1) ρ`
onto `im(leadingProj)` along `im(d_Δ (m - 1))`. -/
def koszulProj (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  leadingProj.comp
    (koszulTopEquiv.toContinuousLinearMap.comp
      ((koszulIso hρ_lo hρ_hi s m).symm.toContinuousLinearMap.comp
        koszulTopEquiv.symm.toContinuousLinearMap))

/-- Top-degree Koszul projection on `KoszulSpace p m ρ m`. -/
def koszulTopProj (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    KoszulSpace p m ρ m →L[ℂ_[p]] KoszulSpace p m ρ m :=
  (koszulLeadingProj m).comp (koszulIso hρ_lo hρ_hi s m).symm.toContinuousLinearMap

private lemma koszulIso_top_comp_proj (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    (koszulIso (m := m) hρ_lo hρ_hi s m).toContinuousLinearMap.comp (koszulLeadingProj m) =
      koszulLeadingProj m := by
  cases m with
  | zero =>
      refine ContinuousLinearMap.ext fun ω => by simp [koszulIso_zero]
  | succ k =>
      rw [koszulIso_succ_toCLM, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
      have h0 : (koszulPerturb (m := k + 1) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k).comp
          (koszulLeadingProj (k + 1)) = 0 := by
        rw [koszulPerturb, ContinuousLinearMap.comp_assoc, scaledLeadingHomotopy,
          ContinuousLinearMap.smul_comp, leadingHomotopy_top_comp_proj rfl, smul_zero,
          ContinuousLinearMap.comp_zero]
      rw [h0, add_zero]

lemma koszulTopProj_eq_conj (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    koszulTopProj (m := m) hρ_lo hρ_hi s =
      (koszulIso hρ_lo hρ_hi s m).toContinuousLinearMap.comp
        ((koszulLeadingProj m).comp (koszulIso hρ_lo hρ_hi s m).symm.toContinuousLinearMap) := by
  rw [← ContinuousLinearMap.comp_assoc, koszulIso_top_comp_proj, koszulTopProj]

lemma koszulHomotopy_zero_comp_diff (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (hm : 0 < m) :
    (koszulHomotopy (m := m) hρ_lo hρ_hi s 0).comp
      (koszulDiff (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) 0) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  have hγ := dworkGammaSigned_ne_zero (p := p) s
  have hint := koszulDiff_comp_koszulIso (m := m) hρ_lo hρ_hi s hm
  refine ContinuousLinearMap.ext fun ω => ?_
  have h0 : koszulIso (m := m) hρ_lo hρ_hi s 0 = ContinuousLinearEquiv.refl ℂ_[p] _ := rfl
  have h1 := congr_arg (fun L => L ω) hint
  simp only [koszulHomotopy, ContinuousLinearMap.comp_apply, h0, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.id_apply] at h1 ⊢
  rw [h1]
  simp only [ContinuousLinearEquiv.symm_apply_apply, scaledLeadingHomotopy,
    FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  exact congr_arg (fun L => L ω) (leadingHomotopy_zero_comp_diff hm)

lemma koszulHomotopy_middle_eq (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) {k : ℕ} (hk : k + 1 < m) :
    (koszulDiff (m := m) (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) k).comp
        (koszulHomotopy hρ_lo hρ_hi s k) +
      (koszulHomotopy hρ_lo hρ_hi s (k + 1)).comp
        (koszulDiff (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) (k + 1)) =
      ContinuousLinearMap.id ℂ_[p] _ := by
  have hγ := dworkGammaSigned_ne_zero (p := p) s
  have hint1 := koszulDiff_comp_koszulIso (m := m) hρ_lo hρ_hi s (Nat.lt_of_succ_lt hk)
  have hint2 := koszulDiff_comp_koszulIso (m := m) hρ_lo hρ_hi s hk
  refine ContinuousLinearMap.ext fun ω => ?_
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  set v := (koszulIso (m := m) hρ_lo hρ_hi s (k + 1)).symm ω
  have hω : ω = koszulIso hρ_lo hρ_hi s (k + 1) v := by simp [v]
  have h1 := congr_arg (fun L => L (scaledLeadingHomotopy s k v)) hint1
  have h2 := congr_arg (fun L => L v) hint2
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply, koszulHomotopy] at h1 h2 ⊢
  change koszulDiff (relOp hρ s) k
      (koszulIso hρ_lo hρ_hi s k (scaledLeadingHomotopy s k v)) +
    koszulIso hρ_lo hρ_hi s (k + 1)
      (scaledLeadingHomotopy s (k + 1)
        ((koszulIso hρ_lo hρ_hi s (k + 2)).symm (koszulDiff (relOp hρ s) (k + 1) ω))) = ω
  rw [h1, hω, h2]
  simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_add]
  congr 1
  simp only [scaledLeadingHomotopy, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul,
    mul_inv_cancel₀ hγ, inv_mul_cancel₀ hγ, one_smul]
  exact congr_arg (fun L => L v) (leadingHomotopy_middle_eq hk)

lemma koszulHomotopy_top_eq (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (k : ℕ) :
    (koszulDiff (m := k + 1) (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) k).comp
        (koszulHomotopy hρ_lo hρ_hi s k) =
      ContinuousLinearMap.id ℂ_[p] _ - koszulTopProj hρ_lo hρ_hi s := by
  have hγ := dworkGammaSigned_ne_zero (p := p) s
  have hint := koszulDiff_comp_koszulIso (m := k + 1) hρ_lo hρ_hi s (Nat.lt_succ_self k)
  refine ContinuousLinearMap.ext fun ω => ?_
  set v := (koszulIso (m := k + 1) hρ_lo hρ_hi s (k + 1)).symm ω
  have h1 := congr_arg (fun L => L (scaledLeadingHomotopy s k v)) hint
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, FunLike.coe_sub,
    Pi.sub_apply, ContinuousLinearMap.id_apply, koszulHomotopy, koszulTopProj_eq_conj] at h1 ⊢
  change koszulDiff (relOp _ s) k (koszulIso hρ_lo hρ_hi s k (scaledLeadingHomotopy s k v)) =
    ω - koszulIso hρ_lo hρ_hi s (k + 1) (koszulLeadingProj (k + 1) v)
  rw [h1]
  have htop := congr_arg (fun L => L v)
    (leadingHomotopy_top_eq (p := p) (ρ := ρ) (m := k + 1) rfl)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply] at htop
  have hsc : (dworkGammaSigned p s • koszulDiff leadingOp k) (scaledLeadingHomotopy s k v) =
      v - koszulLeadingProj (k + 1) v := by
    simp only [scaledLeadingHomotopy, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
    exact htop
  rw [hsc, map_sub]; simp [v]

lemma koszulProj_comp_leadingProj (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) :
    (koszulProj (m := m) hρ_lo hρ_hi s).comp leadingProj = leadingProj := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hfix : (koszulIso (m := m) hρ_lo hρ_hi s m).symm
      (koszulTopEquiv.symm (leadingProj f)) = koszulTopEquiv.symm (leadingProj f) := by
    apply (koszulIso hρ_lo hρ_hi s m).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hL : koszulTopEquiv.symm (leadingProj f) = koszulLeadingProj m (koszulTopEquiv.symm f) :=
      funext fun _ => rfl
    rw [hL]
    exact (congr_arg (fun L => L (koszulTopEquiv.symm f))
      (koszulIso_top_comp_proj (m := m) hρ_lo hρ_hi s)).symm
  simp only [ContinuousLinearMap.comp_apply, koszulProj, ContinuousLinearEquiv.coe_coe, hfix,
    koszulTopEquiv_apply, koszulTopEquiv_symm_apply]
  exact congr_arg (fun L => L f) leadingProj_comp_leadingProj

lemma leadingProj_comp_koszulProj (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) :
    leadingProj.comp (koszulProj (m := m) hρ_lo hρ_hi s) = koszulProj hρ_lo hρ_hi s := by
  rw [koszulProj, ← ContinuousLinearMap.comp_assoc, leadingProj_comp_leadingProj]

lemma koszulProj_comp_koszulProj (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) :
    (koszulProj (m := m) hρ_lo hρ_hi s).comp (koszulProj hρ_lo hρ_hi s) =
      koszulProj hρ_lo hρ_hi s := by
  calc (koszulProj (m := m) hρ_lo hρ_hi s).comp (koszulProj hρ_lo hρ_hi s)
      = (koszulProj hρ_lo hρ_hi s).comp (leadingProj.comp (koszulProj hρ_lo hρ_hi s)) := by
        rw [leadingProj_comp_koszulProj]
    _ = ((koszulProj hρ_lo hρ_hi s).comp leadingProj).comp (koszulProj hρ_lo hρ_hi s) :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = leadingProj.comp (koszulProj hρ_lo hρ_hi s) := by rw [koszulProj_comp_leadingProj]
    _ = koszulProj hρ_lo hρ_hi s := leadingProj_comp_koszulProj hρ_lo hρ_hi s

lemma norm_koszulProj_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    ‖koszulProj (m := m) hρ_lo hρ_hi s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; simp only [koszulProj, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    calc ‖leadingProj (koszulTopEquiv ((koszulIso hρ_lo hρ_hi s m).symm
            (koszulTopEquiv.symm f)))‖
        ≤ 1 * ‖koszulTopEquiv ((koszulIso hρ_lo hρ_hi s m).symm (koszulTopEquiv.symm f))‖ :=
          (leadingProj.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right norm_leadingProj_le (norm_nonneg _))
      _ = ‖(koszulIso hρ_lo hρ_hi s m).symm (koszulTopEquiv.symm f)‖ := by
          rw [one_mul, norm_koszulTopEquiv]
      _ ≤ 1 * ‖(koszulTopEquiv.symm f : KoszulSpace p m ρ m)‖ :=
          ((koszulIso hρ_lo hρ_hi s m).symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_koszulIso_symm_le hρ_lo hρ_hi s m) (norm_nonneg _))
      _ = ‖f‖ := by rw [one_mul, norm_koszulTopEquiv_symm]

lemma norm_koszulProj_sub_leadingProj_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    ‖koszulProj hρ_lo hρ_hi s f - leadingProj f‖ ≤
      (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖f‖ := by
  set D := (koszulIso (m := m) hρ_lo hρ_hi s m).symm.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ_[p] (KoszulSpace p m ρ m)
  have heq : koszulProj hρ_lo hρ_hi s f - leadingProj f =
      leadingProj (koszulTopEquiv (D (koszulTopEquiv.symm f))) := by
    simp [koszulProj, D]
  rw [heq]
  calc ‖leadingProj _‖
      ≤ 1 * ‖koszulTopEquiv (D (koszulTopEquiv.symm f))‖ :=
        (leadingProj.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right norm_leadingProj_le (norm_nonneg _))
    _ = ‖D (koszulTopEquiv.symm f)‖ := by rw [one_mul, norm_koszulTopEquiv]
    _ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖(koszulTopEquiv.symm f : KoszulSpace p m ρ m)‖ :=
        (D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_koszulIso_symm_sub_id_le hρ_lo hρ_hi s m)
            (norm_nonneg _))
    _ = (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖f‖ := by rw [norm_koszulTopEquiv_symm]

lemma koszulProj_comp_relOp (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (i : Fin m) :
    (koszulProj hρ_lo hρ_hi s).comp
      (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i) = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
      refine ContinuousLinearMap.ext fun f => ?_
      change koszulProj hρ_lo hρ_hi s (relOp _ s i f) = 0
      let S_i : KoszulIdx (k + 1) k :=
        ⟨Finset.univ.erase i, by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; rfl⟩
      let ω : KoszulSpace p (k + 1) ρ k :=
        fun S => if S = S_i then (-1 : ℂ_[p]) ^ i.val • f else 0
      have hdiff : koszulDiff (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) k ω =
          koszulTopEquiv.symm (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i f) := by
        ext T
        rw [koszulIdx_top_eq T, koszulTopEquiv_symm_apply, koszulDiff_apply]
        rw [Finset.sum_eq_single ⟨i, Finset.mem_univ i⟩]
        · have hsign : koszulSign (topKoszulIdx (k + 1)).val i = i.val :=
            koszulSign_eq_val_of_forall_lt fun _ _ => Finset.mem_univ _
          have heqS : (⟨(topKoszulIdx (k + 1)).val.erase i, by
                rw [show (topKoszulIdx (k + 1)).val = Finset.univ from rfl,
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; rfl⟩ :
                KoszulIdx (k + 1) k) = S_i := rfl
          rw [heqS, hsign]; simp only [ω, ↓reduceIte, map_smul, smul_smul, ← pow_add,
            show i.val + i.val = 2 * i.val by omega, pow_mul, neg_one_sq, one_pow, one_smul]
        · intro j _ hji
          have hneS : (⟨(topKoszulIdx (k + 1)).val.erase j.val, by
                rw [Finset.card_erase_of_mem j.property, (topKoszulIdx (k + 1)).property]; rfl⟩ :
                KoszulIdx (k + 1) k) ≠ S_i := fun h => by
            have hval : (topKoszulIdx (k + 1)).val.erase j.val = S_i.val := congr_arg Subtype.val h
            have hi_in : i ∈ (topKoszulIdx (k + 1)).val.erase j.val :=
              Finset.mem_erase.mpr ⟨fun heq => hji (Subtype.ext heq.symm), Finset.mem_univ i⟩
            rw [hval] at hi_in; exact Finset.notMem_erase i _ hi_in
          simp [ω, hneS]
        · exact fun h => absurd (Finset.mem_attach _ _) h
      have hint := koszulDiff_comp_koszulIso (m := k + 1) hρ_lo hρ_hi s (Nat.lt_succ_self k)
      have hsymm : (koszulIso hρ_lo hρ_hi s (k + 1)).symm
          (koszulDiff (relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s) k ω) =
          (dworkGammaSigned p s • koszulDiff leadingOp k)
            ((koszulIso hρ_lo hρ_hi s k).symm ω) := by
        apply (koszulIso hρ_lo hρ_hi s (k + 1)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        have := congr_arg (fun L => L ((koszulIso hρ_lo hρ_hi s k).symm ω)) hint
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] at this
        exact this
      simp only [koszulProj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ← hdiff, hsymm, FunLike.coe_smul, koszulTopEquiv_apply, Pi.smul_apply, map_smul]
      have h0 : leadingProj (koszulDiff leadingOp k ((koszulIso hρ_lo hρ_hi s k).symm ω)
          (topKoszulIdx (k + 1))) = 0 :=
        congr_fun (congr_arg (fun L => L ((koszulIso hρ_lo hρ_hi s k).symm ω))
          (koszulLeadingProj_comp_diff_leading (p := p) (ρ := ρ) (m := k + 1) k))
          (topKoszulIdx (k + 1))
      rw [h0, smul_zero]

lemma sub_koszulProj_eq_sum_relOp (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    ∃ g : Fin m → DworkSpace p (m + 1) ρ,
      f - koszulProj hρ_lo hρ_hi s f =
        ∑ i : Fin m, relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i (g i) := by
  cases m with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have : koszulProj (m := 0) hρ_lo hρ_hi s f = f := by
        simp [koszulProj, leadingProj_m_zero]
      rw [this, sub_self]
  | succ k =>
      have htop := congr_fun (congr_arg (fun L => L (koszulTopEquiv.symm f))
        (koszulHomotopy_top_eq hρ_lo hρ_hi s k)) (topKoszulIdx (k + 1))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, FunLike.coe_sub,
        ContinuousLinearMap.id_apply, Pi.sub_apply, koszulTopProj, koszulLeadingProj_apply,
        koszulTopEquiv_symm_apply] at htop
      set ω := koszulHomotopy hρ_lo hρ_hi s k (koszulTopEquiv.symm f)
      refine ⟨fun i => (-1 : ℂ_[p]) ^ i.val • ω ⟨Finset.univ.erase i, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; rfl⟩, ?_⟩
      change f - leadingProj ((koszulIso hρ_lo hρ_hi s (k + 1)).symm (koszulTopEquiv.symm f)
        (topKoszulIdx (k + 1))) = _
      rw [← htop, koszulDiff_apply]
      change ∑ i ∈ (topKoszulIdx (k + 1)).val.attach, _ =
        ∑ i ∈ (topKoszulIdx (k + 1)).val,
          relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i
            ((-1 : ℂ_[p]) ^ i.val • ω ⟨Finset.univ.erase i, by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; rfl⟩)
      rw [← Finset.sum_attach (topKoszulIdx (k + 1)).val]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsign : koszulSign (topKoszulIdx (k + 1)).val i.val = i.val.val :=
        koszulSign_eq_val_of_forall_lt fun _ _ => Finset.mem_univ _
      rw [hsign, map_smul]; rfl

/-- Uniqueness criterion: `koszulProj` is characterized by landing in `im(leadingProj)` and
vanishing on `im(relOp)`. -/
lemma koszulProj_eq_of_sub_mem (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) {f y : DworkSpace p (m + 1) ρ} (hy : leadingProj y = y)
    (hdiff : ∃ g : Fin m → DworkSpace p (m + 1) ρ,
      f - y = ∑ i : Fin m, relOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s i (g i)) :
    koszulProj hρ_lo hρ_hi s f = y := by
  obtain ⟨g, hg⟩ := hdiff
  have h0 : koszulProj hρ_lo hρ_hi s (f - y) = 0 := by
    rw [hg, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    exact congr_arg (fun L => L (g i)) (koszulProj_comp_relOp hρ_lo hρ_hi s i)
  have hpy : koszulProj hρ_lo hρ_hi s y = y := by
    rw [← hy]; exact congr_arg (fun L => L y) (koszulProj_comp_leadingProj hρ_lo hρ_hi s)
  rw [map_sub, hpy, sub_eq_zero] at h0; exact h0

lemma koszulProj_mul_ofTateDisk (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (a : TateDisk p (dworkRadius p (m + 1) ρ)) (f : DworkSpace p (m + 1) ρ) :
    koszulProj hρ_lo hρ_hi s (DworkSpace.ofTateDisk a * f) =
      DworkSpace.ofTateDisk a * koszulProj hρ_lo hρ_hi s f := by
  obtain ⟨g, hg⟩ := sub_koszulProj_eq_sum_relOp hρ_lo hρ_hi s f
  refine koszulProj_eq_of_sub_mem hρ_lo hρ_hi s ?_
    ⟨fun i => DworkSpace.ofTateDisk a * g i, ?_⟩
  · rw [leadingProj_mul_ofTateDisk]
    congr 1; exact congr_arg (fun L => L f) (leadingProj_comp_koszulProj hρ_lo hρ_hi s)
  · rw [← mul_sub, hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (relOp_mul_ofTateDisk _ s i a (g i)).symm

lemma restrict_koszulProj {ρ₁ ρ₂ : ℝ} (hρ_lo₁ : dworkB p ≤ ρ₁) (h : ρ₁ ≤ ρ₂)
    (hρ_hi₂ : ρ₂ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (f : DworkSpace p (m + 1) ρ₂) :
    DworkSpace.restrict h (koszulProj (hρ_lo₁.trans h) hρ_hi₂ s f) =
      koszulProj hρ_lo₁ (h.trans hρ_hi₂) s (DworkSpace.restrict h f) := by
  obtain ⟨g, hg⟩ := sub_koszulProj_eq_sum_relOp (hρ_lo₁.trans h) hρ_hi₂ s f
  symm
  refine koszulProj_eq_of_sub_mem hρ_lo₁ (h.trans hρ_hi₂) s ?_
    ⟨fun i => DworkSpace.restrict h (g i), ?_⟩
  · rw [← restrict_leadingProj h]
    congr 1; exact congr_arg (fun L => L f)
      (leadingProj_comp_koszulProj (hρ_lo₁.trans h) hρ_hi₂ s)
  · rw [← map_sub, hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => relOp_restrict h _ s i (g i)

lemma koszulProj_twistedOp_koszulProj (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (j : Fin (m + 1))
    (f : DworkSpace p (m + 1) ρ) :
    koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s j
        (koszulProj hρ_lo hρ_hi s f)) =
    koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s j f) := by
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  obtain ⟨g, hg⟩ := sub_koszulProj_eq_sum_relOp hρ_lo hρ_hi s f
  symm; rw [← sub_eq_zero, ← map_sub, ← map_sub, hg, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcomm : DworkSpace.twistedOp hρ s j (relOp hρ s i (g i)) =
      relOp hρ s i (DworkSpace.twistedOp hρ s j (g i)) := by
    have h1 := congr_arg (fun L => L (g i)) (DworkSpace.twistedOp_comm hρ s j i.castSucc)
    have h2 := congr_arg (fun L => L (g i)) (DworkSpace.twistedOp_comm hρ s j (Fin.last m))
    simp only [relOp, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, map_sub] at *
    rw [h1, h2]
  rw [hcomm]
  exact congr_arg (fun L => L (DworkSpace.twistedOp hρ s j (g i)))
    (koszulProj_comp_relOp hρ_lo hρ_hi s i)

lemma koszulProj_twistedOp_eq (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ρ) :
    koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m) f) =
    koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s j f) := by
  refine Fin.lastCases rfl (fun i => ?_) j
  symm; rw [← sub_eq_zero, ← map_sub]
  exact congr_arg (fun L => L f) (koszulProj_comp_relOp hρ_lo hρ_hi s i)

end TwistedKoszul

/-! ### Cyclic Basis, Change of Basis `Φ`, and Companion Connection Matrix `G^s(t)` -/

section CyclicConnection

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}

private lemma tElem_eq_monomial :
    (DworkSpace.tElem : DworkSpace p (m + 1) ρ) = DworkSpace.monomial (fun _ => 1) 1 := rfl

/-- Cyclic basis `f_j = π_Δ (D_{m, s}^j (1))` (`j : Fin (m + 1)`) of top Koszul cohomology. -/
def cyclicBasis (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    (j : Fin (m + 1)) : DworkSpace p (m + 1) ρ :=
  koszulProj hρ_lo hρ_hi s
    ((DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m))^[j.val] 1)

/-- Partial product `∏_{l < k} (s · η(x_l))` in `DworkSpace p (m + 1) ρ`. -/
def etaProd (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (k : ℕ) :
    DworkSpace p (m + 1) ρ :=
  ∏ l : Fin (m + 1) with l.val < k, (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ l)

private lemma eulerOp_etaProd_eq_zero (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ)
    (k : Fin (m + 1)) : DworkSpace.eulerOp k (etaProd hρ s k.val) = 0 := by
  have hprod : ∀ S : Finset (Fin (m + 1)), (∀ l ∈ S, l ≠ k) →
      DworkSpace.eulerOp k
        (∏ l ∈ S, ((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ l) = 0 := by
    classical
    intro S; induction S using Finset.induction with
    | empty =>
        intro _; rw [Finset.prod_empty]
        ext v; by_cases hv : v = 0 <;> simp [DworkSpace.coeff_one, hv]
    | insert a S ha ih =>
        intro hne
        rw [Finset.prod_insert ha, DworkSpace.eulerOp_mul,
          ih fun l hl => hne l (Finset.mem_insert_of_mem hl), mul_zero, add_zero, map_smul,
          DworkSpace.eulerOp_etaElem_ne hρ (hne a (Finset.mem_insert_self a S)).symm, smul_zero,
          zero_mul]
  exact hprod _ fun l hl => by
    have := (Finset.mem_filter.mp hl).2; intro h; subst h; omega

private lemma twistedOp_etaProd (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ)
    (k : Fin (m + 1)) :
    DworkSpace.twistedOp hρ s k (etaProd hρ s k.val) = etaProd hρ s (k.val + 1) := by
  rw [DworkSpace.twistedOp_apply, eulerOp_etaProd_eq_zero, zero_add]
  unfold etaProd
  have hfilt : (Finset.univ.filter fun l : Fin (m + 1) => l.val < k.val + 1) =
      insert k (Finset.univ.filter fun l : Fin (m + 1) => l.val < k.val) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.prod_insert (by simp)]

lemma koszulProj_iter_twistedOp_one (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) {k : ℕ} (hk : k ≤ m + 1) :
    koszulProj hρ_lo hρ_hi s
      ((DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m))^[k] 1) =
    koszulProj hρ_lo hρ_hi s (etaProd (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k) := by
  induction k with
  | zero => simp [etaProd]
  | succ k ih =>
      set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
      let jk : Fin (m + 1) := ⟨k, by omega⟩
      rw [Function.iterate_succ_apply',
        ← koszulProj_twistedOp_koszulProj hρ_lo hρ_hi s (Fin.last m),
        ih (Nat.le_of_succ_le hk), koszulProj_twistedOp_koszulProj,
        koszulProj_twistedOp_eq hρ_lo hρ_hi s jk, twistedOp_etaProd hρ s jk]

/-- Leading monomial product `∏_{l < k} x_l` of `etaProd hρ s k`. -/
private def varPrefixProd (k : ℕ) : DworkSpace p (m + 1) ρ :=
  ∏ l : Fin (m + 1) with l.val < k, DworkSpace.var l

private lemma varPrefixProd_eq_monomial {k : ℕ} :
    (varPrefixProd k : DworkSpace p (m + 1) ρ) =
      DworkSpace.monomial (fun l : Fin (m + 1) => if l.val < k then 1 else 0) 1 := by
  have hsub : ∀ S : Finset (Fin (m + 1)),
      ∏ l ∈ S, (DworkSpace.var l : DworkSpace p (m + 1) ρ) =
        DworkSpace.monomial (fun l => if l ∈ S then 1 else 0) 1 := by
    classical
    intro S; induction S using Finset.induction with
    | empty =>
        simp only [Finset.prod_empty, Finset.notMem_empty, ite_false]
        ext v; simp [DworkSpace.coeff_one, DworkSpace.coeff_monomial]; rfl
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, ih,
          show (DworkSpace.var a : DworkSpace p (m + 1) ρ) =
            DworkSpace.monomial (Pi.single a 1) 1 from rfl,
          DworkSpace.monomial_mul_monomial, mul_one]
        congr 1; ext l; simp only [Pi.add_apply, Finset.mem_insert]
        by_cases hla : l = a
        · subst hla; simp [ha]
        · simp [hla]
  simpa [varPrefixProd] using hsub (Finset.univ.filter fun l : Fin (m + 1) => l.val < k)

private lemma varPrefixProd_full :
    (varPrefixProd (m + 1) : DworkSpace p (m + 1) ρ) = DworkSpace.tElem := by
  rw [varPrefixProd_eq_monomial, tElem_eq_monomial]
  congr 1; ext l; simp [l.isLt]

private lemma leadingProj_varPrefixProd (j : Fin (m + 1)) :
    leadingProj (varPrefixProd j.val : DworkSpace p (m + 1) ρ) = monoBasis j := by
  rw [varPrefixProd_eq_monomial, leadingProj_monomial_indicator]

private lemma norm_etaProd_le_and_sub (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    {k : ℕ} (hk : k ≤ m + 1) :
    ‖etaProd (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k‖ ≤
        (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (k : ℝ)) ∧
    ‖etaProd (m := m) (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s k -
        (dworkGammaSigned p s) ^ k • varPrefixProd k‖ ≤
        (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (k : ℝ)) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  induction k with
  | zero =>
      have h1 : etaProd (m := m) hρ s 0 = 1 := by simp [etaProd]
      have h2 : (varPrefixProd 0 : DworkSpace p (m + 1) ρ) = 1 := by simp [varPrefixProd]
      rw [h1, h2, pow_zero, one_smul, sub_self, norm_one, norm_zero]
      exact ⟨by simp, by positivity⟩
  | succ k ih =>
      obtain ⟨ih_n, ih_s⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin (m + 1) := ⟨k, by omega⟩
      have hfilt : (Finset.univ.filter fun l : Fin (m + 1) => l.val < k + 1) =
          insert jk (Finset.univ.filter fun l : Fin (m + 1) => l.val < k) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jk]; omega
      have hEP : etaProd (m := m) hρ s (k + 1) =
          (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ jk) * etaProd hρ s k := by
        unfold etaProd; rw [hfilt, Finset.prod_insert (by simp [jk])]
      have hVP : (varPrefixProd (k + 1) : DworkSpace p (m + 1) ρ) =
          DworkSpace.var jk * varPrefixProd k := by
        unfold varPrefixProd; rw [hfilt, Finset.prod_insert (by simp [jk])]
      have hexp : (p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) *
          (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (k : ℝ)) =
          (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hp_pos]; congr 1; push_cast; ring
      have ha_norm : ‖((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ jk‖ =
          (p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) := by
        rw [norm_smul, DworkSpace.norm_units_intCast, one_mul, DworkSpace.norm_etaElem_eq hρ_hi jk,
          DworkSpace.norm_gamma_smul_var]
      have ha0_norm : ‖dworkGammaSigned p s • (DworkSpace.var jk : DworkSpace p (m + 1) ρ)‖ =
          (p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) := by
        rw [dworkGammaSigned, mul_smul, norm_smul, DworkSpace.norm_units_intCast, one_mul,
          DworkSpace.norm_gamma_smul_var]
      have hdiff_a : ‖((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ jk -
            dworkGammaSigned p s • DworkSpace.var jk‖ ≤
          (p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
        have heq : ((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ jk -
            dworkGammaSigned p s • DworkSpace.var jk =
            ((s : ℤ) : ℂ_[p]) • DworkSpace.etaTail hρ jk := by
          rw [DworkSpace.etaElem_eq_add_tail, smul_add, dworkGammaSigned, mul_smul,
            add_sub_cancel_left]
        rw [heq, norm_smul, DworkSpace.norm_units_intCast, one_mul]
        simpa [DworkSpace.norm_gamma_smul_var] using DworkSpace.norm_etaTail_le hρ_hi jk
      constructor
      · rw [hEP]
        exact (norm_mul_le _ _).trans
          ((mul_le_mul (le_of_eq ha_norm) ih_n (norm_nonneg _) (by positivity)).trans_eq hexp)
      · have hsplit : etaProd (m := m) hρ s (k + 1) -
            (dworkGammaSigned p s) ^ (k + 1) • varPrefixProd (k + 1) =
            (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ jk -
              dworkGammaSigned p s • DworkSpace.var jk) * etaProd hρ s k +
            (dworkGammaSigned p s • DworkSpace.var jk) *
              (etaProd hρ s k - (dworkGammaSigned p s) ^ k • varPrefixProd k) := by
          have h1 : (dworkGammaSigned p s) ^ (k + 1) •
              ((DworkSpace.var jk : DworkSpace p (m + 1) ρ) * varPrefixProd k) =
              (dworkGammaSigned p s • DworkSpace.var jk) *
                ((dworkGammaSigned p s) ^ k • varPrefixProd k) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
          rw [hEP, hVP, h1, sub_mul, mul_sub]; abel
        rw [hsplit]
        refine (DworkSpace.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · refine (norm_mul_le _ _).trans
            ((mul_le_mul hdiff_a ih_n (norm_nonneg _) (by positivity)).trans_eq ?_)
          rw [mul_right_comm, hexp]
        · refine (norm_mul_le _ _).trans
            ((mul_le_mul (le_of_eq ha0_norm) ih_s (norm_nonneg _) (by positivity)).trans_eq ?_)
          rw [← mul_assoc, hexp]

lemma norm_cyclicBasis_sub_leading_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (j : Fin (m + 1)) :
    ‖cyclicBasis hρ_lo hρ_hi s j - (dworkGammaSigned p s) ^ j.val • monoBasis j‖ ≤
      (p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (j.val : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
  obtain ⟨hE_norm, hE_sub⟩ := norm_etaProd_le_and_sub (m := m) hρ_hi s j.isLt.le
  have hcb : cyclicBasis hρ_lo hρ_hi s j = koszulProj hρ_lo hρ_hi s (etaProd hρ s j.val) :=
    koszulProj_iter_twistedOp_one hρ_lo hρ_hi s j.isLt.le
  have hsplit : cyclicBasis hρ_lo hρ_hi s j - (dworkGammaSigned p s) ^ j.val • monoBasis j =
      (koszulProj hρ_lo hρ_hi s (etaProd hρ s j.val) - leadingProj (etaProd hρ s j.val)) +
      leadingProj (etaProd hρ s j.val - (dworkGammaSigned p s) ^ j.val • varPrefixProd j.val) := by
    rw [hcb, map_sub, map_smul, leadingProj_varPrefixProd]; abel
  rw [hsplit]
  refine (DworkSpace.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_koszulProj_sub_leadingProj_le hρ_lo hρ_hi s _).trans
      (mul_le_mul_of_nonneg_left hE_norm (by positivity))
  · refine (leadingProj.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right norm_leadingProj_le (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact hE_sub.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 4))
      (by positivity)).trans_eq (mul_comm _ _))

/-- Perturbation operator `Φ - id` sending `x_m^j ↦ (s γ)^{-j} f_j - x_m^j` on `im(leadingProj)`
and `0` on `ker(leadingProj)`. -/
def cyclicBasisPerturb (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) : DworkSpace p (m + 1) ρ →L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  ∑ j : Fin (m + 1),
    (DworkSpace.mulLeftCLM
      ((dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j - monoBasis j)).comp
      ((LinearMap.mkContinuous (DworkSpace.ofTateDisk (p := p) (n := m + 1) (ρ := ρ)).toLinearMap
        1 fun a => by rw [one_mul]; exact le_of_eq (DworkSpace.norm_ofTateDisk a)).comp
          (projCoord j))

lemma norm_cyclicBasisPerturb_le (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) :
    ‖cyclicBasisPerturb (m := m) hρ_lo hρ_hi s‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hγ := dworkGammaSigned_ne_zero (p := p) s
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  simp only [cyclicBasisPerturb, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    DworkSpace.mulLeftCLM_apply, LinearMap.mkContinuous_apply, AlgHom.toLinearMap_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  have hvec :
      ‖(dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j - monoBasis j‖ ≤
      (p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ (ρ * (j.val : ℝ)) := by
    have hsm : (dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j - monoBasis j =
        (dworkGammaSigned p s)⁻¹ ^ j.val •
          (cyclicBasis hρ_lo hρ_hi s j - (dworkGammaSigned p s) ^ j.val • monoBasis j) := by
      rw [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hγ, one_pow, one_smul]
    rw [hsm, norm_smul, norm_pow, norm_inv, norm_dworkGammaSigned]
    refine (mul_le_mul_of_nonneg_left (norm_cyclicBasis_sub_leading_le hρ_lo hρ_hi s j)
      (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 2; ring
  have hmul :
      ‖DworkSpace.ofTateDisk (projCoord j f)‖ * (p : ℝ) ^ (ρ * (j.val : ℝ)) ≤ ‖f‖ := by
    rw [DworkSpace.norm_ofTateDisk]; exact norm_projCoord_mul_le_norm j f
  calc ‖((dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j - monoBasis j) *
          DworkSpace.ofTateDisk (projCoord j f)‖
      ≤ ((p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ (ρ * (j.val : ℝ))) *
          ‖DworkSpace.ofTateDisk (projCoord j f)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hvec (norm_nonneg _))
    _ = (p : ℝ) ^ (-(1 : ℝ) / 4) *
          (‖DworkSpace.ofTateDisk (projCoord j f)‖ * (p : ℝ) ^ (ρ * (j.val : ℝ))) := by ring
    _ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖f‖ :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Isometric automorphism `Φ = id + cyclicBasisPerturb` of `DworkSpace p (m + 1) ρ` mapping
`x_m^j ↦ (s γ)^{-j} f_j`. -/
def cyclicBasisEquiv (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    DworkSpace p (m + 1) ρ ≃L[ℂ_[p]] DworkSpace p (m + 1) ρ :=
  Classical.choose (neumann_isUnit_ultra (cyclicBasisPerturb hρ_lo hρ_hi s)
    ((norm_cyclicBasisPerturb_le hρ_lo hρ_hi s).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)))
    DworkSpace.norm_add_le_max)

lemma cyclicBasisEquiv_toCLM (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) :
    (cyclicBasisEquiv (m := m) hρ_lo hρ_hi s).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ_[p] _ + cyclicBasisPerturb hρ_lo hρ_hi s :=
  (Classical.choose_spec (neumann_isUnit_ultra (cyclicBasisPerturb (m := m) hρ_lo hρ_hi s)
    ((norm_cyclicBasisPerturb_le (m := m) hρ_lo hρ_hi s).trans_lt rpow_neg_quarter_lt_one)
    DworkSpace.norm_add_le_max)).1

lemma cyclicBasisEquiv_apply (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    cyclicBasisEquiv hρ_lo hρ_hi s f =
      (∑ j : Fin (m + 1),
        DworkSpace.ofTateDisk (projCoord j f) *
          ((dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j)) +
      (f - leadingProj f) := by
  have h1 := congr_arg (fun L => L f) (cyclicBasisEquiv_toCLM hρ_lo hρ_hi s)
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply, cyclicBasisPerturb,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, DworkSpace.mulLeftCLM_apply,
    LinearMap.mkContinuous_apply, AlgHom.toLinearMap_apply] at h1
  change (cyclicBasisEquiv hρ_lo hρ_hi s).toContinuousLinearMap f = _
  rw [h1, leadingProj_eq_sum_monoBasis f]
  have hsub : (∑ j : Fin (m + 1),
      ((dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j - monoBasis j) *
        DworkSpace.ofTateDisk (projCoord j f)) =
      (∑ j : Fin (m + 1), DworkSpace.ofTateDisk (projCoord j f) *
        ((dworkGammaSigned p s)⁻¹ ^ j.val • cyclicBasis hρ_lo hρ_hi s j)) -
      ∑ j : Fin (m + 1), DworkSpace.ofTateDisk (projCoord j f) * monoBasis j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]; abel

lemma norm_cyclicBasisEquiv_symm_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    ‖(cyclicBasisEquiv (m := m) hρ_lo hρ_hi s).symm.toContinuousLinearMap‖ ≤ 1 :=
  (Classical.choose_spec (neumann_isUnit_ultra (cyclicBasisPerturb (m := m) hρ_lo hρ_hi s)
    ((norm_cyclicBasisPerturb_le (m := m) hρ_lo hρ_hi s).trans_lt rpow_neg_quarter_lt_one)
    DworkSpace.norm_add_le_max)).2.2.2

lemma norm_cyclicBasisEquiv_symm_sub_id_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    ‖(cyclicBasisEquiv (m := m) hρ_lo hρ_hi s).symm.toContinuousLinearMap -
      ContinuousLinearMap.id ℂ_[p] _‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := by
  set Φ := cyclicBasisEquiv (p := p) (m := m) hρ_lo hρ_hi s
  set T := cyclicBasisPerturb (p := p) (m := m) hρ_lo hρ_hi s
  have hspec : Φ.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] _ + T :=
    cyclicBasisEquiv_toCLM hρ_lo hρ_hi s
  have hdiff : Φ.symm.toContinuousLinearMap - ContinuousLinearMap.id ℂ_[p] _ =
      -(T.comp Φ.symm.toContinuousLinearMap) := by
    have hcomp : Φ.toContinuousLinearMap.comp Φ.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ_[p] _ := by ext x; simp
    rw [hspec, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp] at hcomp
    have hcomp' : Φ.symm.toContinuousLinearMap + T.comp Φ.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ_[p] _ := hcomp
    refine eq_neg_of_add_eq_zero_left ?_
    have hre : Φ.symm.toContinuousLinearMap - ContinuousLinearMap.id ℂ_[p] _ +
        T.comp Φ.symm.toContinuousLinearMap =
        (Φ.symm.toContinuousLinearMap + T.comp Φ.symm.toContinuousLinearMap) -
        ContinuousLinearMap.id ℂ_[p] _ := by abel
    rw [hre, hcomp', sub_self]
  rw [hdiff, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_cyclicBasisPerturb_le hρ_lo hρ_hi s)
      (norm_cyclicBasisEquiv_symm_le hρ_lo hρ_hi s) (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _))

lemma cyclicBasisEquiv_mul_ofTateDisk (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    (a : TateDisk p (dworkRadius p (m + 1) ρ)) (f : DworkSpace p (m + 1) ρ) :
    cyclicBasisEquiv hρ_lo hρ_hi s (DworkSpace.ofTateDisk a * f) =
      DworkSpace.ofTateDisk a * cyclicBasisEquiv hρ_lo hρ_hi s f := by
  simp only [cyclicBasisEquiv_apply, projCoord_mul_ofTateDisk, leadingProj_mul_ofTateDisk, map_mul,
    mul_add, Finset.mul_sum, mul_sub, mul_assoc]

lemma cyclicBasisEquiv_symm_mul_ofTateDisk (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    (a : TateDisk p (dworkRadius p (m + 1) ρ)) (f : DworkSpace p (m + 1) ρ) :
    (cyclicBasisEquiv hρ_lo hρ_hi s).symm (DworkSpace.ofTateDisk a * f) =
      DworkSpace.ofTateDisk a * (cyclicBasisEquiv hρ_lo hρ_hi s).symm f := by
  apply (cyclicBasisEquiv hρ_lo hρ_hi s).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cyclicBasisEquiv_mul_ofTateDisk,
    ContinuousLinearEquiv.apply_symm_apply]

lemma leadingProj_cyclicBasisEquiv (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    leadingProj (cyclicBasisEquiv hρ_lo hρ_hi s f) =
      cyclicBasisEquiv hρ_lo hρ_hi s (leadingProj f) := by
  have hcb_proj : ∀ j : Fin (m + 1),
      leadingProj (cyclicBasis hρ_lo hρ_hi s j) = cyclicBasis hρ_lo hρ_hi s j := fun j =>
    congr_arg
      (fun L => L ((DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s
        (Fin.last m))^[j.val] 1))
      (leadingProj_comp_koszulProj hρ_lo hρ_hi s)
  have hLPf : leadingProj (leadingProj f) = leadingProj f :=
    congr_arg (fun L => L f) leadingProj_comp_leadingProj
  have h1 : leadingProj (f - leadingProj f) = 0 := by rw [map_sub, hLPf, sub_self]
  have h2 : leadingProj f - leadingProj (leadingProj f) = 0 := by rw [hLPf, sub_self]
  rw [cyclicBasisEquiv_apply, cyclicBasisEquiv_apply, map_add, h1, h2, add_zero, add_zero, map_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [leadingProj_mul_ofTateDisk, map_smul, hcb_proj j, projCoord_leadingProj]

lemma leadingProj_cyclicBasisEquiv_symm (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    leadingProj ((cyclicBasisEquiv hρ_lo hρ_hi s).symm f) =
      (cyclicBasisEquiv hρ_lo hρ_hi s).symm (leadingProj f) := by
  apply (cyclicBasisEquiv hρ_lo hρ_hi s).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← leadingProj_cyclicBasisEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `i`-th `TateDisk`-coordinate of `koszulProj f` in the cyclic basis `(f_i)`. -/
def cyclicCoord (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    (i : Fin (m + 1)) :
    DworkSpace p (m + 1) ρ →L[ℂ_[p]] TateDisk p (dworkRadius p (m + 1) ρ) :=
  (dworkGammaSigned p s)⁻¹ ^ i.val •
    (projCoord i).comp
      ((cyclicBasisEquiv hρ_lo hρ_hi s).symm.toContinuousLinearMap.comp
        (koszulProj hρ_lo hρ_hi s))

lemma koszulProj_eq_sum_cyclicBasis (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (f : DworkSpace p (m + 1) ρ) :
    koszulProj hρ_lo hρ_hi s f =
      ∑ i : Fin (m + 1),
        DworkSpace.ofTateDisk (cyclicCoord hρ_lo hρ_hi s i f) *
          cyclicBasis hρ_lo hρ_hi s i := by
  set g := (cyclicBasisEquiv hρ_lo hρ_hi s).symm (koszulProj hρ_lo hρ_hi s f)
  have hg_proj : leadingProj g = g := by
    rw [leadingProj_cyclicBasisEquiv_symm]
    congr 1; exact congr_arg (fun L => L f) (leadingProj_comp_koszulProj hρ_lo hρ_hi s)
  have hΦg : koszulProj hρ_lo hρ_hi s f = cyclicBasisEquiv hρ_lo hρ_hi s g := by simp [g]
  rw [hΦg, cyclicBasisEquiv_apply, hg_proj, sub_self, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cyclicCoord, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, smul_mul_assoc, mul_smul_comm, g]

lemma cyclicCoord_sum_cyclicBasis (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (a : Fin (m + 1) → TateDisk p (dworkRadius p (m + 1) ρ)) (i : Fin (m + 1)) :
    cyclicCoord hρ_lo hρ_hi s i
      (∑ j : Fin (m + 1), DworkSpace.ofTateDisk (a j) * cyclicBasis hρ_lo hρ_hi s j) = a i := by
  have hγ := dworkGammaSigned_ne_zero (p := p) s
  let w : DworkSpace p (m + 1) ρ :=
    ∑ j : Fin (m + 1), DworkSpace.ofTateDisk ((dworkGammaSigned p s) ^ j.val • a j) * monoBasis j
  have hw_proj : leadingProj w = w := by
    simp only [w, map_sum]; refine Finset.sum_congr rfl fun j _ => by
      rw [leadingProj_mul_ofTateDisk, leadingProj_monoBasis]
  have hΦw : cyclicBasisEquiv hρ_lo hρ_hi s w =
      ∑ j : Fin (m + 1), DworkSpace.ofTateDisk (a j) * cyclicBasis hρ_lo hρ_hi s j := by
    rw [cyclicBasisEquiv_apply, hw_proj, sub_self, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoord : projCoord j w = (dworkGammaSigned p s) ^ j.val • a j := by
      simp only [w, map_sum]
      rw [Finset.sum_eq_single j]
      · rw [projCoord_ofTateDisk_mul_monoBasis]; simp
      · intro l _ hlj; rw [projCoord_ofTateDisk_mul_monoBasis]; simp [hlj.symm]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [hcoord, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hγ, one_pow, one_smul]
  have hK : koszulProj hρ_lo hρ_hi s (cyclicBasisEquiv hρ_lo hρ_hi s w) =
      cyclicBasisEquiv hρ_lo hρ_hi s w := by
    have hLP : leadingProj (cyclicBasisEquiv hρ_lo hρ_hi s w) =
        cyclicBasisEquiv hρ_lo hρ_hi s w := by
      rw [leadingProj_cyclicBasisEquiv, hw_proj]
    rw [← hLP]
    simpa only [ContinuousLinearMap.comp_apply] using
      congr_arg (fun L => L (cyclicBasisEquiv hρ_lo hρ_hi s w))
        (koszulProj_comp_leadingProj hρ_lo hρ_hi s)
  rw [← hΦw]
  simp only [cyclicCoord, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hK, ContinuousLinearEquiv.symm_apply_apply]
  have hcoord : projCoord i w = (dworkGammaSigned p s) ^ i.val • a i := by
    simp only [w, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [projCoord_ofTateDisk_mul_monoBasis]; simp
    · intro l _ hli; rw [projCoord_ofTateDisk_mul_monoBasis]; simp [hli.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [hcoord, smul_smul, ← mul_pow, inv_mul_cancel₀ hγ, one_pow, one_smul]

@[simp] lemma cyclicCoord_cyclicBasis (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (i j : Fin (m + 1)) :
    cyclicCoord hρ_lo hρ_hi s i (cyclicBasis hρ_lo hρ_hi s j) = if i = j then 1 else 0 := by
  have h := cyclicCoord_sum_cyclicBasis hρ_lo hρ_hi s (fun l => if l = j then 1 else 0) i
  have hsum : (∑ l : Fin (m + 1),
      DworkSpace.ofTateDisk (if l = j then (1 : TateDisk p (dworkRadius p (m + 1) ρ)) else 0) *
        cyclicBasis hρ_lo hρ_hi s l) = cyclicBasis hρ_lo hρ_hi s j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · exact fun h => absurd (Finset.mem_univ j) h
  rwa [hsum] at h

lemma cyclicCoord_mul_ofTateDisk (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (i : Fin (m + 1)) (a : TateDisk p (dworkRadius p (m + 1) ρ))
    (f : DworkSpace p (m + 1) ρ) :
    cyclicCoord hρ_lo hρ_hi s i (DworkSpace.ofTateDisk a * f) =
      a * cyclicCoord hρ_lo hρ_hi s i f := by
  simp only [cyclicCoord, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, koszulProj_mul_ofTateDisk, cyclicBasisEquiv_symm_mul_ofTateDisk,
    projCoord_mul_ofTateDisk, mul_smul_comm]

lemma norm_cyclicCoord_sub_scaled_projCoord_le (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (i : Fin (m + 1))
    (f : DworkSpace p (m + 1) ρ) :
    ‖cyclicCoord hρ_lo hρ_hi s i f - (dworkGammaSigned p s)⁻¹ ^ i.val • projCoord i f‖ *
        (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (i.val : ℝ)) ≤
      (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖f‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsub :
      cyclicCoord hρ_lo hρ_hi s i f - (dworkGammaSigned p s)⁻¹ ^ i.val • projCoord i f =
      (dworkGammaSigned p s)⁻¹ ^ i.val •
        projCoord i ((cyclicBasisEquiv hρ_lo hρ_hi s).symm
          (koszulProj hρ_lo hρ_hi s f) - f) := by
    simp [cyclicCoord, smul_sub]
  have hcancel : ‖(dworkGammaSigned p s)⁻¹ ^ i.val‖ *
      (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (i.val : ℝ)) = (p : ℝ) ^ (ρ * (i.val : ℝ)) := by
    rw [norm_pow, norm_inv, norm_dworkGammaSigned, ← Real.rpow_neg hp_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1; ring
  rw [hsub, norm_smul, mul_right_comm, hcancel, mul_comm]
  have hcoord := norm_projCoord_mul_le i
    ((cyclicBasisEquiv hρ_lo hρ_hi s).symm (koszulProj hρ_lo hρ_hi s f) - f)
  refine hcoord.trans ?_
  set D := (cyclicBasisEquiv (m := m) hρ_lo hρ_hi s).symm.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ_[p] (DworkSpace p (m + 1) ρ)
  have hLP : leadingProj
      ((cyclicBasisEquiv hρ_lo hρ_hi s).symm (koszulProj hρ_lo hρ_hi s f) - f) =
      D (koszulProj hρ_lo hρ_hi s f) + (koszulProj hρ_lo hρ_hi s f - leadingProj f) := by
    rw [map_sub, leadingProj_cyclicBasisEquiv_symm,
      show leadingProj (koszulProj hρ_lo hρ_hi s f) = koszulProj hρ_lo hρ_hi s f from
        congr_arg (fun L => L f) (leadingProj_comp_koszulProj hρ_lo hρ_hi s)]
    simp only [D, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]; abel
  rw [hLP]
  refine (DworkSpace.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc ‖D (koszulProj hρ_lo hρ_hi s f)‖
        ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖koszulProj hρ_lo hρ_hi s f‖ :=
          (D.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_cyclicBasisEquiv_symm_sub_id_le hρ_lo hρ_hi s)
              (norm_nonneg _))
      _ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) * ‖f‖ :=
          mul_le_mul_of_nonneg_left (((koszulProj hρ_lo hρ_hi s).le_opNorm f).trans
            ((mul_le_mul_of_nonneg_right (norm_koszulProj_le hρ_lo hρ_hi s)
              (norm_nonneg f)).trans_eq (one_mul _))) (by positivity)
  · exact norm_koszulProj_sub_leadingProj_le hρ_lo hρ_hi s f

/-- Companion connection matrix `G^s(t) ∈ M_{m+1}(TateDisk p (dworkRadius p (m + 1) ρ))`
expressing `π_Δ (D_{m, s} (f_j)) = ∑_i G^s_{i, j}(t) f_i` in the cyclic basis. -/
def dworkConnMatrix (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (dworkRadius p (m + 1) ρ)) :=
  fun i j =>
    cyclicCoord hρ_lo hρ_hi s i
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m)
        (cyclicBasis hρ_lo hρ_hi s j))

/-- Action of `D_{m, s}` on the cyclic basis is given by `dworkConnMatrix`. -/
theorem dworkConnMatrix_apply_basis (hρ_lo : dworkB p ≤ ρ)
    (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (j : Fin (m + 1)) :
    koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m)
        (cyclicBasis hρ_lo hρ_hi s j)) =
      ∑ i : Fin (m + 1),
        DworkSpace.ofTateDisk (dworkConnMatrix hρ_lo hρ_hi s i j) *
          cyclicBasis hρ_lo hρ_hi s i :=
  koszulProj_eq_sum_cyclicBasis hρ_lo hρ_hi s _

/-- Columns `j < m` of `dworkConnMatrix` are exact lower-shift unit vectors. -/
theorem dworkConnMatrix_col_lt (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (i : Fin (m + 1)) {j : Fin (m + 1)} (hj : j.val < m) :
    dworkConnMatrix hρ_lo hρ_hi s i j = if i.val = j.val + 1 then 1 else 0 := by
  let j' : Fin (m + 1) := ⟨j.val + 1, by omega⟩
  have hK : koszulProj hρ_lo hρ_hi s
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m)
        (cyclicBasis hρ_lo hρ_hi s j)) = cyclicBasis hρ_lo hρ_hi s j' := by
    rw [cyclicBasis, koszulProj_twistedOp_koszulProj,
      ← Function.iterate_succ_apply'
        (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m))]
    rfl
  have hcoord : cyclicCoord hρ_lo hρ_hi s i
      (DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s (Fin.last m)
        (cyclicBasis hρ_lo hρ_hi s j)) =
      cyclicCoord hρ_lo hρ_hi s i (cyclicBasis hρ_lo hρ_hi s j') := by
    have hpp : koszulProj hρ_lo hρ_hi s (cyclicBasis hρ_lo hρ_hi s j') =
        cyclicBasis hρ_lo hρ_hi s j' :=
      congr_arg
        (fun L => L ((DworkSpace.twistedOp (hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt) s
          (Fin.last m))^[j'.val] 1))
        (koszulProj_comp_koszulProj hρ_lo hρ_hi s)
    simp only [cyclicCoord, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hK, hpp]
  change cyclicCoord hρ_lo hρ_hi s i _ = _
  rw [hcoord, cyclicCoord_cyclicBasis]
  simp [Fin.ext_iff, j']

private lemma etaProd_full_dvd_tElem (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) :
    ∃ q : DworkSpace p (m + 1) ρ, etaProd hρ s (m + 1) = DworkSpace.tElem * q := by
  have hvan : ∀ (v : Fin (m + 1) → ℕ) (l : Fin (m + 1)), v l = 0 →
      (etaProd hρ s (m + 1)).coeff v = 0 := by
    intro v l hvl
    have hsplit : etaProd hρ s (m + 1) =
        (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ l) *
          ∏ j ∈ (Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).erase l,
            (((s : ℤ) : ℂ_[p]) • DworkSpace.etaElem hρ j) := by
      unfold etaProd
      exact (Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, l.isLt⟩)).symm
    rw [hsplit, DworkSpace.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hul : u l = 0 := Nat.eq_zero_of_le_zero (hvl ▸ mem_multiIic.mp hu l)
    rw [DworkSpace.coeff_smul, DworkSpace.coeff_etaElem_eq_zero_of_zero hρ hul, mul_zero, zero_mul]
  let ones : Fin (m + 1) → ℕ := fun _ => 1
  have ht : Filter.Tendsto (fun v : Fin (m + 1) → ℕ =>
      ‖(etaProd hρ s (m + 1)).coeff (v + ones)‖ * (dworkWeight p (m + 1) ρ v).val)
      Filter.cofinite (nhds 0) := by
    have hinj : Function.Injective (fun v : Fin (m + 1) → ℕ => v + ones) := by
      intro v₁ v₂ h; ext l; have := congr_fun h l; simp only [Pi.add_apply, ones] at this; omega
    have h0 := (DworkSpace.tendsto_coeff_zero (etaProd hρ s (m + 1))).comp hinj.tendsto_cofinite
    have hpos : (0 : ℝ) < (dworkWeight p (m + 1) ρ ones).val :=
        (dworkWeight p (m + 1) ρ ones).property
    have hmul : Filter.Tendsto (fun v : Fin (m + 1) → ℕ =>
        (‖(etaProd hρ s (m + 1)).coeff (v + ones)‖ * (dworkWeight p (m + 1) ρ (v + ones)).val) *
          (dworkWeight p (m + 1) ρ ones).val⁻¹) Filter.cofinite (nhds 0) := by
      simpa only [Function.comp_def, zero_mul] using
        h0.mul_const (dworkWeight p (m + 1) ρ ones).val⁻¹
    refine hmul.congr fun v => ?_
    rw [dworkWeight_add]; field_simp [hpos.ne']
  refine ⟨DworkSpace.ofFun (fun v => (etaProd hρ s (m + 1)).coeff (v + ones)) ht, ?_⟩
  ext v; rw [tElem_eq_monomial, DworkSpace.coeff_mul]
  have hmon : (DworkSpace.monomial (fun _ : Fin (m + 1) => 1) 1 : DworkSpace p (m + 1) ρ) =
      DworkSpace.monomial ones 1 := rfl
  rw [hmon]
  by_cases hge : ones ≤ v
  · rw [Finset.sum_eq_single ones]
    · rw [DworkSpace.coeff_monomial_same, one_mul, DworkSpace.coeff_ofFun]
      congr 1; funext l; have := hge l; simp only [Pi.add_apply, Pi.sub_apply, ones] at *; omega
    · intro u _ hu; rw [DworkSpace.coeff_monomial_ne hu, zero_mul]
    · exact fun h => absurd (mem_multiIic.mpr hge) h
  · have hex : ∃ l : Fin (m + 1), v l = 0 := by
      by_contra hall; push Not at hall
      exact hge fun l => Nat.pos_of_ne_zero (hall l)
    obtain ⟨l, hvl⟩ := hex
    rw [hvan v l hvl]
    symm; refine Finset.sum_eq_zero fun u hu => ?_
    have hne : u ≠ ones := fun h => hge (h ▸ mem_multiIic.mp hu)
    rw [DworkSpace.coeff_monomial_ne hne, zero_mul]

/-- At `t = 0`, `dworkConnMatrix` equals the exact lower-shift Jordan block `jordanShiftMatrix`. -/
theorem dworkConnMatrix_evalZero (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (i j : Fin (m + 1)) :
    TateDisk.evalZero (dworkConnMatrix hρ_lo hρ_hi s i j) =
      jordanShiftMatrix ℂ_[p] (m + 1) i j := by
  by_cases hj : j.val < m
  · rw [dworkConnMatrix_col_lt hρ_lo hρ_hi s i hj, jordanShiftMatrix_apply]
    split_ifs <;> simp
  · have hjm : j = Fin.last m := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
    subst hjm
    have hne : i.val ≠ (Fin.last m).val + 1 := by simp; omega
    rw [jordanShiftMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    set hρ := hρ_hi.trans_lt DworkSpace.p_mul_dworkC_lt
    have hK : koszulProj hρ_lo hρ_hi s
        (DworkSpace.twistedOp hρ s (Fin.last m) (cyclicBasis hρ_lo hρ_hi s (Fin.last m))) =
        koszulProj hρ_lo hρ_hi s (etaProd hρ s (m + 1)) := by
      rw [cyclicBasis, koszulProj_twistedOp_koszulProj,
        ← Function.iterate_succ_apply' (DworkSpace.twistedOp hρ s (Fin.last m))]
      exact koszulProj_iter_twistedOp_one hρ_lo hρ_hi s le_rfl
    obtain ⟨q, hq⟩ := etaProd_full_dvd_tElem hρ s
    have hcoord : dworkConnMatrix hρ_lo hρ_hi s i (Fin.last m) =
        TateDisk.T * cyclicCoord hρ_lo hρ_hi s i q := by
      change cyclicCoord hρ_lo hρ_hi s i _ = _
      have h1 : cyclicCoord hρ_lo hρ_hi s i
          (DworkSpace.twistedOp hρ s (Fin.last m) (cyclicBasis hρ_lo hρ_hi s (Fin.last m))) =
          cyclicCoord hρ_lo hρ_hi s i (etaProd hρ s (m + 1)) := by
        simp only [cyclicCoord, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hK]
      rw [h1, hq, ← DworkSpace.ofTateDisk_T, cyclicCoord_mul_ofTateDisk]
    rw [hcoord, map_mul, TateDisk.evalZero_apply, TateDisk.coeff_T]; simp

/-- Restriction compatibility of `dworkConnMatrix` on `[dworkB p, p * dworkC p]`. -/
theorem dworkConnMatrix_restrict {ρ₁ ρ₂ : ℝ} (hρ_lo₁ : dworkB p ≤ ρ₁)
    (h : ρ₁ ≤ ρ₂) (hρ_hi₂ : ρ₂ ≤ (p : ℝ) * dworkC p)
    (s : ℤˣ) (i j : Fin (m + 1)) :
    TateDisk.restrict (dworkRadius_mono h)
        (dworkConnMatrix (m := m) (hρ_lo₁.trans h) hρ_hi₂ s i j) =
      dworkConnMatrix hρ_lo₁ (h.trans hρ_hi₂) s i j := by
  have hcb_res : ∀ l : Fin (m + 1),
      DworkSpace.restrict h (cyclicBasis (hρ_lo₁.trans h) hρ_hi₂ s l) =
        cyclicBasis hρ_lo₁ (h.trans hρ_hi₂) s l := fun l => by
    unfold cyclicBasis
    rw [restrict_koszulProj hρ_lo₁ h hρ_hi₂ s]
    congr 1
    induction l.val with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          DworkSpace.twistedOp_restrict, ih]
  have hact := congr_arg (DworkSpace.restrict h)
    (dworkConnMatrix_apply_basis (m := m) (hρ_lo₁.trans h) hρ_hi₂ s j)
  rw [restrict_koszulProj hρ_lo₁ h hρ_hi₂ s, DworkSpace.twistedOp_restrict, hcb_res j,
    map_sum] at hact
  have hrhs : (∑ l : Fin (m + 1),
      DworkSpace.restrict h
        (DworkSpace.ofTateDisk (dworkConnMatrix (hρ_lo₁.trans h) hρ_hi₂ s l j) *
          cyclicBasis (hρ_lo₁.trans h) hρ_hi₂ s l)) =
      ∑ l : Fin (m + 1),
        DworkSpace.ofTateDisk (TateDisk.restrict (dworkRadius_mono h)
          (dworkConnMatrix (hρ_lo₁.trans h) hρ_hi₂ s l j)) *
        cyclicBasis hρ_lo₁ (h.trans hρ_hi₂) s l :=
    Finset.sum_congr rfl fun l _ => by
      rw [map_mul, DworkSpace.restrict_ofTateDisk, hcb_res l]
  rw [hrhs] at hact
  have hcoord := congr_arg (cyclicCoord hρ_lo₁ (h.trans hρ_hi₂) s i) hact
  rw [cyclicCoord_sum_cyclicBasis] at hcoord
  rw [← hcoord]
  set v := DworkSpace.twistedOp ((h.trans hρ_hi₂).trans_lt DworkSpace.p_mul_dworkC_lt) s
    (Fin.last m) (cyclicBasis hρ_lo₁ (h.trans hρ_hi₂) s j)
  have hpp : koszulProj hρ_lo₁ (h.trans hρ_hi₂) s
      (koszulProj hρ_lo₁ (h.trans hρ_hi₂) s v) =
      koszulProj hρ_lo₁ (h.trans hρ_hi₂) s v :=
    congr_arg (fun L => L v) (koszulProj_comp_koszulProj hρ_lo₁ (h.trans hρ_hi₂) s)
  simp only [dworkConnMatrix, cyclicCoord, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hpp, v]

/-- Eisenstein approximation at `ρ = dworkB p`: for `c₀ ∈ ℂ_[p]` with `‖c₀‖ = p^{1/4}`,
`c₀⁻¹ S⁻¹ G^s S` is within `p^{-1/4}` of `jordanShiftMatrix + u E_{0,m}`,
where `u = (s γ / c₀)^{m+1} · T` has unit norm `‖u‖ = 1`. -/
theorem dworkConnMatrix_norm_approx_at_b (s : ℤˣ) {c₀ : ℂ_[p]}
    (hc₀ : ‖c₀‖ = (p : ℝ) ^ ((1 : ℝ) / 4)) :
    let hlo : dworkB p ≤ dworkB p := le_rfl
    let hhi : dworkB p ≤ (p : ℝ) * dworkC p := by
      linarith [dworkB_add_quarter_le_p_mul_dworkC (p := p)]
    let u : TateDisk p (dworkRadius p (m + 1) (dworkB p)) :=
      (dworkGammaSigned p s / c₀) ^ (m + 1) • TateDisk.T
    ‖u‖ = 1 ∧
    ∀ i j : Fin (m + 1),
      ‖(c₀⁻¹ * c₀ ^ i.val * c₀⁻¹ ^ j.val) • dworkConnMatrix hlo hhi s i j -
        (jordanShiftMatrix (TateDisk p (dworkRadius p (m + 1) (dworkB p))) (m + 1) i j +
          if i = 0 ∧ j = Fin.last m then u else 0)‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hc₀_ne : c₀ ≠ 0 := by rw [← norm_ne_zero_iff, hc₀]; positivity
  have hB_eq : dworkB p = 1 / ((p : ℝ) - 1) + 1 / 4 := rfl
  have hB_sub : dworkB p - 1 / ((p : ℝ) - 1) = (1 : ℝ) / 4 := by rw [hB_eq]; ring
  set hlo : dworkB p ≤ dworkB p := le_rfl
  set hhi : dworkB p ≤ (p : ℝ) * dworkC p := by
    linarith [dworkB_add_quarter_le_p_mul_dworkC (p := p)]
  set hρ := hhi.trans_lt DworkSpace.p_mul_dworkC_lt
  set u : TateDisk p (dworkRadius p (m + 1) (dworkB p)) :=
    (dworkGammaSigned p s / c₀) ^ (m + 1) • TateDisk.T
  refine ⟨?_, fun i j => ?_⟩
  · rw [norm_smul, norm_pow, norm_div, norm_dworkGammaSigned, hc₀, TateDisk.norm_T,
      dworkRadius_val, ← Real.rpow_sub hp_pos, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos]
    have hexp : (-(1 : ℝ) / ((p : ℝ) - 1) - 1 / 4) * ((m + 1 : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * dworkB p = 0 := by rw [hB_eq]; ring
    rw [hexp, Real.rpow_zero]
  · by_cases hj : j.val < m
    · have hne_last : j ≠ Fin.last m := fun h => by subst h; simp at hj
      have hzero : (if i = 0 ∧ j = Fin.last m then u else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd h.2 hne_last)
      rw [dworkConnMatrix_col_lt hlo hhi s i hj, jordanShiftMatrix_apply, hzero, add_zero]
      by_cases hij : i.val = j.val + 1
      · simp only [hij, ↓reduceIte]
        have hcoef : c₀⁻¹ * c₀ ^ (j.val + 1) * c₀⁻¹ ^ j.val = 1 := by
          rw [pow_succ', inv_pow]; field_simp [hc₀_ne]
        rw [hcoef, one_smul, sub_self, norm_zero]; positivity
      · simp only [hij, ↓reduceIte, smul_zero, sub_self, norm_zero]; positivity
    · have hjm : j = Fin.last m := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
      subst hjm
      have hne_j : i.val ≠ (Fin.last m).val + 1 := by simp; omega
      rw [jordanShiftMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h hne_j), zero_add]
      have hK : koszulProj hlo hhi s
          (DworkSpace.twistedOp hρ s (Fin.last m) (cyclicBasis hlo hhi s (Fin.last m))) =
          koszulProj hlo hhi s (etaProd hρ s (m + 1)) := by
        rw [cyclicBasis, koszulProj_twistedOp_koszulProj,
          ← Function.iterate_succ_apply' (DworkSpace.twistedOp hρ s (Fin.last m))]
        exact koszulProj_iter_twistedOp_one hlo hhi s le_rfl
      have hG : dworkConnMatrix hlo hhi s i (Fin.last m) =
          cyclicCoord hlo hhi s i (etaProd hρ s (m + 1)) := by
        simp only [dworkConnMatrix, cyclicCoord, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hK]
      rw [hG]
      have hlead_coord : (dworkGammaSigned p s)⁻¹ ^ i.val •
          projCoord i ((dworkGammaSigned p s) ^ (m + 1) • DworkSpace.tElem) =
          if i = 0 then (dworkGammaSigned p s) ^ (m + 1) •
            (TateDisk.T : TateDisk p (dworkRadius p (m + 1) (dworkB p))) else 0 := by
        have ht0 : (DworkSpace.tElem : DworkSpace p (m + 1) (dworkB p)) =
            DworkSpace.ofTateDisk TateDisk.T * monoBasis 0 := by
          rw [monoBasis_zero, mul_one, DworkSpace.ofTateDisk_T]
        rw [ht0, map_smul, projCoord_ofTateDisk_mul_monoBasis]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [hi0]
      have hu_eq : (if i = 0 ∧ Fin.last m = Fin.last m then u else 0) =
          (c₀⁻¹ * c₀ ^ i.val * c₀⁻¹ ^ (Fin.last m).val) •
            ((dworkGammaSigned p s)⁻¹ ^ i.val •
              projCoord i ((dworkGammaSigned p s) ^ (m + 1) • DworkSpace.tElem)) := by
        rw [hlead_coord]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [and_self, ↓reduceIte, u, Fin.val_zero, pow_zero, mul_one, Fin.val_last,
            smul_smul]
          congr 1; rw [div_pow, inv_pow, pow_succ']; field_simp [hc₀_ne]; ring
        · simp [hi0]
      rw [hu_eq, ← smul_sub, norm_smul]
      obtain ⟨hE_norm, hE_sub⟩ := norm_etaProd_le_and_sub (m := m) hhi s le_rfl
      rw [hB_sub] at hE_norm hE_sub
      rw [varPrefixProd_full] at hE_sub
      have hdiff_bound :
          ‖cyclicCoord hlo hhi s i (etaProd hρ s (m + 1)) -
            (dworkGammaSigned p s)⁻¹ ^ i.val •
              projCoord i ((dworkGammaSigned p s) ^ (m + 1) • DworkSpace.tElem)‖ *
            (p : ℝ) ^ ((1 / 4 : ℝ) * (i.val : ℝ)) ≤
          (p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ ((1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        have htri : cyclicCoord hlo hhi s i (etaProd hρ s (m + 1)) -
            (dworkGammaSigned p s)⁻¹ ^ i.val •
              projCoord i ((dworkGammaSigned p s) ^ (m + 1) • DworkSpace.tElem) =
            (cyclicCoord hlo hhi s i (etaProd hρ s (m + 1)) -
              (dworkGammaSigned p s)⁻¹ ^ i.val • projCoord i (etaProd hρ s (m + 1))) +
            (dworkGammaSigned p s)⁻¹ ^ i.val •
              projCoord i (etaProd hρ s (m + 1) -
                (dworkGammaSigned p s) ^ (m + 1) • DworkSpace.tElem) := by
          rw [map_sub, smul_sub]; abel
        rw [htri]
        refine ((mul_le_mul_of_nonneg_right (TateDisk.norm_add_le_max _ _) (by positivity)).trans_eq
          (max_mul_of_nonneg _ _ (by positivity))).trans (max_le ?_ ?_)
        · have h1 := norm_cyclicCoord_sub_scaled_projCoord_le hlo hhi s i (etaProd hρ s (m + 1))
          rw [hB_sub] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hE_norm (by positivity))
        · have hcancel : ‖(dworkGammaSigned p s)⁻¹ ^ i.val‖ *
              (p : ℝ) ^ ((1 / 4 : ℝ) * (i.val : ℝ)) = (p : ℝ) ^ (dworkB p * (i.val : ℝ)) := by
            rw [norm_pow, norm_inv, norm_dworkGammaSigned, ← Real.rpow_neg hp_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
            congr 1; rw [hB_eq]; ring
          rw [norm_smul, mul_right_comm, hcancel, mul_comm]
          exact (norm_projCoord_mul_le_norm i _).trans
            (hE_sub.trans ((mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp1
                (by norm_num : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 4))
              (by positivity)).trans_eq (mul_comm _ _)))
      have hsc_norm : ‖c₀⁻¹ * c₀ ^ i.val * c₀⁻¹ ^ (Fin.last m).val‖ =
          (p : ℝ) ^ ((1 / 4 : ℝ) * (i.val : ℝ)) /
            (p : ℝ) ^ ((1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, norm_inv, hc₀, Fin.val_last,
          ← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
          ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
        congr 1; push_cast; ring
      rw [hsc_norm, div_mul_eq_mul_div, mul_comm ((p : ℝ) ^ ((1 / 4 : ℝ) * (i.val : ℝ))),
        div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      exact hdiff_bound

end CyclicConnection

end Dwork
