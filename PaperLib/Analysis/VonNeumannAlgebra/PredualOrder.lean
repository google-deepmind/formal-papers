module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.VonNeumannAlgebra.Predual
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Self-Adjoint Predual Order and Akemann Weak Compactness

This module formalizes the canonical partial order on the self-adjoint predual
$M_{*,\mathrm{sa}}$ (`VonNeumannAlgebra.SelfAdjointPredual M`) of a concrete von Neumann algebra
$M \subseteq \mathcal{B}(\mathcal{H})$, proves that its positive cone $M_{*,\mathrm{sa},+}$ is
norm-closed, generating, and normal with constant $1$, proves **Akemann's weak compactness
theorem** showing that every order interval $[u, v] \subseteq M_{*,\mathrm{sa}}$ is weakly
compact, and constructs non-degenerate concrete witnesses on $\mathcal{B}(\mathbb{C}^2)$.

## Main declarations

* `VonNeumannAlgebra.SelfAdjointPredual.instPartialOrder`,
  `VonNeumannAlgebra.SelfAdjointPredual.le_def`,
  `VonNeumannAlgebra.SelfAdjointPredual.le_iff`,
  `VonNeumannAlgebra.SelfAdjointPredual.nonneg_iff`,
  `VonNeumannAlgebra.SelfAdjointPredual.instIsOrderedAddMonoid`,
  `VonNeumannAlgebra.SelfAdjointPredual.instPosSMulMono`,
  `VonNeumannAlgebra.SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg`,
  `VonNeumannAlgebra.isClosed_nonneg_selfAdjointPredual`,
  `VonNeumannAlgebra.isGeneratingCone_selfAdjointPredual`,
  `VonNeumannAlgebra.isNormalCone_selfAdjointPredual`: the canonical positive cone on
  $M_{*,\mathrm{sa}}$.
* `VonNeumannAlgebra.isCompact_toWeakSpace_Icc_selfAdjointPredual`,
  `VonNeumannAlgebra.isCompact_toWeakSpace_Icc_zero_selfAdjointPredual`: Akemann's theorem
  establishing that every order interval $[u, v]$ in $M_{*,\mathrm{sa}}$ is weakly compact.
* `VonNeumannAlgebra.trStateTwo`, `VonNeumannAlgebra.rankOneStateZero`,
  `VonNeumannAlgebra.trStateTwo_nonneg`, `VonNeumannAlgebra.norm_trStateTwo`,
  `VonNeumannAlgebra.rankOneStateZero_nonneg`,
  `VonNeumannAlgebra.rankOneStateZero_le_two_smul_trStateTwo`,
  `VonNeumannAlgebra.not_rankOneStateZero_le_trStateTwo`,
  `VonNeumannAlgebra.isCompact_toWeakSpace_Icc_trStateTwo`: non-degenerate concrete witnesses on
  $\top \subseteq \mathcal{B}(\mathbb{C}^2)$.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Collective order boundedness of
  sets of operators between ordered vector spaces*, arXiv:2410.17030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal lp

namespace VonNeumannAlgebra

private lemma weakSpace_le_induced_of_dual_factor
    {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [TopologicalSpace F]
    (ι : WeakSpace ℝ E → F)
    (h : ∀ Φ : StrongDual ℝ E, ∃ g : F → ℝ, Continuous g ∧
      ∀ y, g (ι y) = Φ ((toWeakSpace ℝ E).symm y)) :
    TopologicalSpace.induced ι inferInstance ≤
      (inferInstance : TopologicalSpace (WeakSpace ℝ E)) := by
  rw [← continuous_id_iff_le]
  refine @WeakSpace.continuous_of_continuous_eval (WeakSpace ℝ E) ℝ E _ _ _ _ _ _ _
    (TopologicalSpace.induced ι inferInstance) (fun y : WeakSpace ℝ E ↦ y) fun Φ ↦ ?_
  obtain ⟨g, hg, hEq⟩ := h Φ
  have hcomp : (fun y : WeakSpace ℝ E ↦ WeakSpace.pairing ℝ E y Φ) = fun y ↦ g (ι y) := by
    ext y
    rw [← WeakSpace.pairing_apply_apply, hEq]
  rw [hcomp]
  exact @Continuous.comp (WeakSpace ℝ E) F ℝ (TopologicalSpace.induced ι inferInstance)
    inferInstance inferInstance ι g hg (@continuous_induced_dom (WeakSpace ℝ E) F ι inferInstance)

private lemma isCompact_toWeakSpace_Icc_of_Icc_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [IsOrderedAddMonoid E] {u v : E} (_huv : u ≤ v)
    (hzero : IsCompact (toWeakSpace ℝ E '' Set.Icc 0 (v - u))) :
    IsCompact (toWeakSpace ℝ E '' Set.Icc u v) := by
  let φ : E := v - u
  have htrans : Set.Icc u v = (fun w ↦ u + w) '' Set.Icc 0 φ := by
    ext w
    simp only [Set.mem_Icc, Set.mem_image]
    refine ⟨fun ⟨huw, hwv⟩ ↦ ⟨w - u, ⟨sub_nonneg.mpr huw, sub_le_sub_right hwv u⟩,
        add_sub_cancel u w⟩, ?_⟩
    rintro ⟨z, ⟨hz0, hzφ⟩, rfl⟩
    have huv_eq : u + φ = v := add_sub_cancel u v
    exact ⟨le_add_of_nonneg_right hz0, (add_le_add_right hzφ u).trans_eq huv_eq⟩
  have himg : toWeakSpace ℝ E '' Set.Icc u v =
      (fun y ↦ toWeakSpace ℝ E u + y) '' (toWeakSpace ℝ E '' Set.Icc 0 φ) := by
    simp only [htrans, Set.image_image, map_add]
  rw [himg]
  exact hzero.image (continuous_const.add continuous_id)

section PredualOrderAndAkemann

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma lp_summable_norm_sq (u : lp (fun _ : ℕ ↦ H) 2) :
    Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma lp_norm_sq_eq_tsum (u : lp (fun _ : ℕ ↦ H) 2) :
    ‖u‖ ^ 2 = ∑' n : ℕ, ‖u n‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

omit [CompleteSpace H] in
private lemma summable_inner_op (T : H →L[ℂ] H) (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    Summable (fun n : ℕ ↦ ⟪η n, T (ξ n)⟫_ℂ) := by
  simpa [lp.ampliation_apply_apply] using lp.summable_inner (𝕜 := ℂ) η (lp.ampliation ℕ 2 T ξ)

/-! ### 1. Canonical Order Structure on `SelfAdjointPredual M` -/

private lemma norm_apply_sq_le_of_star_mul_self_nonneg {M : VonNeumannAlgebra H}
    (g : StrongDual ℂ M) (hg_star : ∀ x : M, g (star x) = star (g x))
    (hg_pos : ∀ z : M, 0 ≤ (g (star z * z)).re) (x : M) :
    ‖g x‖ ^ 2 ≤ (g 1).re * (g (star x * x)).re := by
  have h1 : 0 ≤ (g 1).re := by simpa using hg_pos 1
  have h2 : 0 ≤ (g (star x * x)).re := hg_pos x
  by_cases hgx : g x = 0
  · simp only [hgx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg h1 h2
  · let u : ℂ := star (g x) / (‖g x‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_ne_zero_iff.mpr hgx]
    have hugx : u * g x = (‖g x‖ : ℂ) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, starRingEnd_apply, Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgx))]
    have hquad : ∀ r : ℝ, 0 ≤ (g 1).re + 2 * r * ‖g x‖ + r ^ 2 * (g (star x * x)).re := fun r ↦ by
      let t : ℂ := (r : ℂ) * u
      have hpos := hg_pos (1 + t • x)
      have hexp : star (1 + t • x) * (1 + t • x) =
          1 + t • x + star t • star x + (star t * t) • (star x * x) := by
        simp only [star_add, star_one, star_smul, add_mul, mul_add, one_mul, mul_one,
          smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm t (star t)]
        abel
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        Complex.add_re, Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul,
        smul_eq_mul] at hpos
      have hterm1 : (t * g x).re = r * ‖g x‖ := by
        dsimp [t]; rw [mul_assoc, hugx, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hterm2 : (star t * g (star x)).re = r * ‖g x‖ := by
        have hcomm : star t * g (star x) = star (t * g x) := by
          rw [hg_star x, ← star_mul, mul_comm]
        rw [hcomm, Complex.star_def, Complex.conj_re, hterm1]
      have hterm3 : ((star t * t) * g (star x * x)).re = r ^ 2 * (g (star x * x)).re := by
        have hsu : star u * u = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
        have hst : star t * t = ((r ^ 2 : ℝ) : ℂ) := by
          calc star ((r : ℂ) * u) * ((r : ℂ) * u)
              = (star u * u) * ((r : ℂ) * (r : ℂ)) := by
                  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
            _ = ((r ^ 2 : ℝ) : ℂ) := by rw [hsu, one_mul]; push_cast; ring
        rw [hst, Complex.re_ofReal_mul]
      rw [hterm1, hterm2, hterm3] at hpos; linarith
    rcases h2.eq_or_lt with h20 | h2pos
    · rw [← h20, mul_zero]
      by_contra hlt; push Not at hlt
      have hneg := hquad (-((g 1).re + 1) / (2 * ‖g x‖))
      rw [← h20, mul_zero, add_zero] at hneg
      have hne : (2 : ℝ) * ‖g x‖ ≠ 0 := by positivity
      have hcalc : (g 1).re + 2 * (-((g 1).re + 1) / (2 * ‖g x‖)) * ‖g x‖ = -1 := by
        field_simp [hne]; ring
      linarith
    · have hmin := hquad (-(‖g x‖ / (g (star x * x)).re))
      have hne : (g (star x * x)).re ≠ 0 := h2pos.ne'
      have hcalc : (g 1).re + 2 * (-(‖g x‖ / (g (star x * x)).re)) * ‖g x‖ +
          (-(‖g x‖ / (g (star x * x)).re)) ^ 2 * (g (star x * x)).re =
          (g 1).re - ‖g x‖ ^ 2 / (g (star x * x)).re := by
        field_simp [hne]; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ h2pos] at hmin; linarith

namespace SelfAdjointPredual

variable {M : VonNeumannAlgebra H}

private lemma four_smul_eq_sum_star_mul_self (x : M) :
    (4 : ℂ) • x =
      star (1 + x) * (1 + x) - star (1 - x) * (1 - x) +
      Complex.I • (star (1 - Complex.I • x) * (1 - Complex.I • x) -
        star (1 + Complex.I • x) * (1 + Complex.I • x)) := by
  have h1 : star (1 + x) * (1 + x) - star (1 - x) * (1 - x) = (2 : ℂ) • (star x + x) := by
    simp only [star_add, star_sub, star_one, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    module
  have h2 : star (1 - Complex.I • x) * (1 - Complex.I • x) -
      star (1 + Complex.I • x) * (1 + Complex.I • x) = (2 : ℂ) • (Complex.I • (star x - x)) := by
    simp only [star_add, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_I,
      add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul]; module
  rw [h1, h2, smul_smul, smul_smul]
  have hI2 : Complex.I * (2 : ℂ) * Complex.I = (-2 : ℂ) := by
    rw [mul_comm Complex.I 2, mul_assoc, Complex.I_mul_I]; ring
  rw [hI2]
  module

private lemma star_mul_self_nonneg (z : M) : (0 : M) ≤ star z * z := by
  change (0 : H →L[ℂ] H) ≤ (star z * z : M)
  have hcoe : ((star z * z : M) : H →L[ℂ] H) = (z : H →L[ℂ] H).adjoint ∘L (z : H →L[ℂ] H) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
  rw [hcoe]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-- Canonical partial order on `SelfAdjointPredual M` induced by the positive cone of `M`:
`f ≤ g ↔ ∀ x : M, 0 ≤ x → (f.toPredual.toStrongDual x).re ≤ (g.toPredual.toStrongDual x).re`. -/
instance instPartialOrder : PartialOrder (SelfAdjointPredual M) where
  le f g := ∀ x : M, 0 ≤ x → (f.toPredual.toStrongDual x).re ≤ (g.toPredual.toStrongDual x).re
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hfg hgh x hx := (hfg x hx).trans (hgh x hx)
  le_antisymm f g hfg hgf := by
    refine SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun x ↦ ?_))
    let diff : SelfAdjointPredual M := g - f
    let φ : StrongDual ℂ M := diff.toPredual.toStrongDual
    have hpos_zero : ∀ y : M, 0 ≤ y → φ y = 0 := fun y hy ↦ by
      have hy_sa : star y = y :=
        Subtype.ext (ContinuousLinearMap.nonneg_iff_isPositive.mp hy).isSelfAdjoint.star_eq
      have hreal : (φ y).im = 0 := by
        have h1 : φ (star y) = star (φ y) := diff.map_star' y
        rwa [hy_sa, Complex.star_def, eq_comm, Complex.conj_eq_iff_im] at h1
      have hre : (φ y).re = 0 := by
        have hle1 := hfg y hy; have hle2 := hgf y hy
        change (g.toPredual.toStrongDual y - f.toPredual.toStrongDual y).re = 0
        rw [Complex.sub_re]; linarith
      exact Complex.ext hre hreal
    have h4 : φ ((4 : ℂ) • x) = 0 := by
      rw [four_smul_eq_sum_star_mul_self x, map_add, map_sub, map_smul, map_sub,
        hpos_zero _ (star_mul_self_nonneg _), hpos_zero _ (star_mul_self_nonneg _),
        hpos_zero _ (star_mul_self_nonneg _), hpos_zero _ (star_mul_self_nonneg _)]
      simp
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h4
    rcases h4 with h40 | hsub0
    · norm_num at h40
    · exact (sub_eq_zero.mp hsub0).symm

/-- Characterization of `≤` on `SelfAdjointPredual M`. -/
@[simp, grind =]
theorem le_iff {f g : SelfAdjointPredual M} :
    f ≤ g ↔ ∀ x : M, 0 ≤ x → (f.toPredual.toStrongDual x).re ≤ (g.toPredual.toStrongDual x).re :=
  Iff.rfl

/-- Definitional unfolding of `≤` on `SelfAdjointPredual M`. -/
theorem le_def {f g : SelfAdjointPredual M} :
    (f ≤ g) = ∀ x : M, 0 ≤ x →
      (f.toPredual.toStrongDual x).re ≤ (g.toPredual.toStrongDual x).re := by
  rw [le_iff]

/-- Characterization of `0 ≤ f` in `SelfAdjointPredual M`. -/
@[grind =]
theorem nonneg_iff {f : SelfAdjointPredual M} :
    0 ≤ f ↔ ∀ x : M, 0 ≤ x → 0 ≤ (f.toPredual.toStrongDual x).re := by
  simp only [le_iff, toPredual_zero, Predual.toStrongDual_zero, zero_apply, Complex.zero_re]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SelfAdjointPredual M) where
  add_le_add_left f g hfg h := by
    rw [le_iff] at hfg ⊢
    intro x hx
    change (f.toPredual.toStrongDual x + h.toPredual.toStrongDual x).re ≤
      (g.toPredual.toStrongDual x + h.toPredual.toStrongDual x).re
    rw [Complex.add_re, Complex.add_re]
    linarith [hfg x hx]

instance instPosSMulMono : PosSMulMono ℝ (SelfAdjointPredual M) where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rw [le_iff] at hfg ⊢
    intro x hx
    change ((c : ℂ) * f.toPredual.toStrongDual x).re ≤ ((c : ℂ) * g.toPredual.toStrongDual x).re
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hfg x hx) hc

private lemma re_apply_star_mul_self_le {f : SelfAdjointPredual M} (hf : 0 ≤ f) (x : M) :
    0 ≤ (f.toPredual.toStrongDual (star x * x)).re ∧
      (f.toPredual.toStrongDual (star x * x)).re ≤ ‖x‖ ^ 2 * (f.toPredual.toStrongDual 1).re := by
  refine ⟨nonneg_iff.mp hf _ (star_mul_self_nonneg x), ?_⟩
  have hle : star x * x ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) := by
    change ((star x * x : M) : H →L[ℂ] H) ≤
      ((((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) : M) : H →L[ℂ] H)
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun v ↦ ?_⟩
    · have h1 : ((((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) : M) : H →L[ℂ] H) =
          ((‖x‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H := rfl
      have h2 : ((star x * x : M) : H →L[ℂ] H) =
          star (x : H →L[ℂ] H) * (x : H →L[ℂ] H) := rfl
      have hstar_id : star (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ H := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
      rw [IsSelfAdjoint, h1, h2, star_sub, star_smul, star_mul, star_star,
        hstar_id, Complex.star_def, Complex.conj_ofReal]
    · simp only [sub_apply, inner_sub_left]
      have h1 : ⟪((((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) : M) : H →L[ℂ] H) v, v⟫_ℂ =
          ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
        change ⟪((‖x‖ ^ 2 : ℝ) : ℂ) • v, v⟫_ℂ = _
        rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
      have hmul : ((star x * x : M) : H →L[ℂ] H) =
          (x : H →L[ℂ] H).adjoint ∘L (x : H →L[ℂ] H) := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
      rw [h1, hmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      have hre : 0 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 - ‖(x : H →L[ℂ] H) v‖ ^ 2 := by
        have hxv : ‖(x : H →L[ℂ] H) v‖ ≤ ‖x‖ * ‖v‖ := (x : H →L[ℂ] H).le_opNorm v
        have hsq : ‖(x : H →L[ℂ] H) v‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hxv
        linarith [show (‖x‖ * ‖v‖) ^ 2 = ‖x‖ ^ 2 * ‖v‖ ^ 2 by ring]
      rw [← Complex.coe_algebraMap]
      have h0 : (0 : ℂ) ≤ ((‖x‖ ^ 2 * ‖v‖ ^ 2 - ‖(x : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨hre, rfl⟩
      convert h0 using 2
      push_cast; rfl
  have hdiff := nonneg_iff.mp hf _ (sub_nonneg.mpr hle)
  rw [map_sub, map_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, sub_nonneg] at hdiff
  exact hdiff

/-- For every positive functional `0 ≤ f` in `SelfAdjointPredual M`,
`‖f‖ = (f.toPredual.toStrongDual 1).re`. -/
theorem norm_eq_re_apply_one_of_nonneg {f : SelfAdjointPredual M} (hf : 0 ≤ f) :
    ‖f‖ = (f.toPredual.toStrongDual 1).re := by
  have h1 : 0 ≤ (f.toPredual.toStrongDual 1).re := nonneg_iff.mp hf 1 zero_le_one
  refine le_antisymm ?_ ?_
  · refine f.toPredual.toStrongDual.opNorm_le_bound h1 fun x ↦ ?_
    have hcs := norm_apply_sq_le_of_star_mul_self_nonneg f.toPredual.toStrongDual f.map_star'
      (fun z ↦ nonneg_iff.mp hf _ (star_mul_self_nonneg z)) x
    have hsq := hcs.trans (mul_le_mul_of_nonneg_left (re_apply_star_mul_self_le hf x).2 h1)
    have hsq' : ‖f.toPredual.toStrongDual x‖ ^ 2 ≤ ((f.toPredual.toStrongDual 1).re * ‖x‖) ^ 2 := by
      linarith [show (f.toPredual.toStrongDual 1).re *
        (‖x‖ ^ 2 * (f.toPredual.toStrongDual 1).re) =
        ((f.toPredual.toStrongDual 1).re * ‖x‖) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1 (norm_nonneg _))).mp hsq'
  · have hnorm_coe : ‖f.toPredual.toStrongDual‖ = ‖f‖ := rfl
    calc (f.toPredual.toStrongDual 1).re ≤ ‖f.toPredual.toStrongDual 1‖ := Complex.re_le_norm _
      _ ≤ ‖f.toPredual.toStrongDual‖ * ‖((1 : M) : H →L[ℂ] H)‖ :=
        f.toPredual.toStrongDual.le_opNorm 1
      _ ≤ ‖f‖ * 1 := by
        rw [hnorm_coe]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      _ = ‖f‖ := mul_one _

end SelfAdjointPredual

/-- The positive cone `{ f : SelfAdjointPredual M | 0 ≤ f }` is norm-closed. -/
theorem isClosed_nonneg_selfAdjointPredual (M : VonNeumannAlgebra H) :
    IsClosed { f : SelfAdjointPredual M | 0 ≤ f } := by
  have heq : { f : SelfAdjointPredual M | 0 ≤ f } =
      ⋂ (x : M) (_ : 0 ≤ x),
        { f : SelfAdjointPredual M | 0 ≤ (f.toPredual.toStrongDual x).re } := by
    ext f; simp
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    (isClosed_Ici (a := (0 : ℝ))).preimage ?_
  exact Complex.continuous_re.comp
    (((ContinuousLinearMap.apply ℂ ℂ x : StrongDual ℂ M →L[ℂ] ℂ).continuous).comp
      ((Predual.continuous_toStrongDual M).comp (SelfAdjointPredual.continuous_toPredual M)))

omit [CompleteSpace H] in
private lemma inner_polarization_re_part (T : H →L[ℂ] H) (u v : H) :
    (1 / 2 : ℂ) * (⟪v, T u⟫_ℂ + ⟪u, T v⟫_ℂ) =
      (1 / 4 : ℂ) * ⟪u + v, T (u + v)⟫_ℂ - (1 / 4 : ℂ) * ⟪u - v, T (u - v)⟫_ℂ := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

private noncomputable def diagVectorState (M : VonNeumannAlgebra H)
    (ζ : lp (fun _ : ℕ ↦ H) 2) : SelfAdjointPredual M :=
  ⟨(1 / 4 : ℂ) • Predual.vectorSeries M ζ ζ, fun x ↦ by
    simp only [Predual.toStrongDual_smul, smul_apply, Predual.vectorSeries_apply,
      smul_eq_mul, star_mul, star_div₀, star_one, star_ofNat]
    rw [mul_comm _ (1 / 4 : ℂ)]
    refine congrArg (fun z : ℂ ↦ (1 / 4 : ℂ) * z) ?_
    have hsumm : Summable (fun n : ℕ ↦ ⟪ζ n, (x : H →L[ℂ] H) (ζ n)⟫_ℂ) :=
      summable_inner_op (x : H →L[ℂ] H) ζ ζ
    have hstar_sum : HasSum (fun n : ℕ ↦ (starRingEnd ℂ) ⟪ζ n, (x : H →L[ℂ] H) (ζ n)⟫_ℂ)
        ((starRingEnd ℂ) (∑' n : ℕ, ⟪ζ n, (x : H →L[ℂ] H) (ζ n)⟫_ℂ)) := by
      rw [HasSum]
      simp_rw [← map_sum (starRingEnd ℂ)]
      exact (Complex.continuous_conj.tendsto _).comp hsumm.hasSum
    rw [← starRingEnd_apply, ← hstar_sum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change ⟪ζ n, (x : H →L[ℂ] H).adjoint (ζ n)⟫_ℂ = (starRingEnd ℂ) ⟪ζ n, (x : H →L[ℂ] H) (ζ n)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]⟩

private lemma diagVectorState_nonneg (M : VonNeumannAlgebra H)
    (ζ : lp (fun _ : ℕ ↦ H) 2) : (0 : SelfAdjointPredual M) ≤ diagVectorState M ζ := by
  rw [SelfAdjointPredual.nonneg_iff]
  intro x hx
  have hx_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hx
  simp only [diagVectorState, Predual.toStrongDual_smul, smul_apply, Predual.vectorSeries_apply,
    smul_eq_mul]
  have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [h14, Complex.re_ofReal_mul, Complex.re_tsum (summable_inner_op (x : H →L[ℂ] H) ζ ζ)]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ hx_pos.re_inner_nonneg_right (ζ n))

/-- The positive cone of `SelfAdjointPredual M` is generating (`IsGeneratingCone`), proved via
real polarization on the `ℓ²(ℕ, H)` vector-series representation. -/
theorem isGeneratingCone_selfAdjointPredual (M : VonNeumannAlgebra H) :
    IsGeneratingCone (SelfAdjointPredual M) := by
  intro f
  obtain ⟨ξ, η, hf_rep⟩ := Predual.exists_vectorSeries_eq f.toPredual
  refine ⟨diagVectorState M (ξ + η), diagVectorState M (ξ - η),
    diagVectorState_nonneg M (ξ + η), diagVectorState_nonneg M (ξ - η), ?_⟩
  refine SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun x ↦ ?_))
  have hstar_x : f.toPredual.toStrongDual x =
      (1 / 2 : ℂ) * (f.toPredual.toStrongDual x + star (f.toPredual.toStrongDual (star x))) := by
    rw [f.map_star' x, star_star]; ring
  have hconj_tsum :
      star (f.toPredual.toStrongDual (star x)) = ∑' n : ℕ, ⟪ξ n, (x : H →L[ℂ] H) (η n)⟫_ℂ := by
    have hsumm : Summable (fun n : ℕ ↦ ⟪η n, ((star x : M) : H →L[ℂ] H) (ξ n)⟫_ℂ) :=
      summable_inner_op ((star x : M) : H →L[ℂ] H) ξ η
    have hstar_sum : HasSum
        (fun n : ℕ ↦ (starRingEnd ℂ) ⟪η n, ((star x : M) : H →L[ℂ] H) (ξ n)⟫_ℂ)
        ((starRingEnd ℂ) (∑' n : ℕ, ⟪η n, ((star x : M) : H →L[ℂ] H) (ξ n)⟫_ℂ)) := by
      rw [HasSum]
      simp_rw [← map_sum (starRingEnd ℂ)]
      exact (Complex.continuous_conj.tendsto _).comp hsumm.hasSum
    rw [hf_rep (star x), ← starRingEnd_apply, ← hstar_sum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change (starRingEnd ℂ) ⟪η n, (x : H →L[ℂ] H).adjoint (ξ n)⟫_ℂ = ⟪ξ n, (x : H →L[ℂ] H) (η n)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have hlhs : f.toPredual.toStrongDual x =
      (1 / 2 : ℂ) * ((∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ) +
        (∑' n : ℕ, ⟪ξ n, (x : H →L[ℂ] H) (η n)⟫_ℂ)) := by
    calc f.toPredual.toStrongDual x =
          (1 / 2 : ℂ) * (f.toPredual.toStrongDual x + star (f.toPredual.toStrongDual (star x))) :=
        hstar_x
      _ = (1 / 2 : ℂ) * ((∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ) +
            (∑' n : ℕ, ⟪ξ n, (x : H →L[ℂ] H) (η n)⟫_ℂ)) := by rw [hf_rep x, hconj_tsum]
  have hrhs : (diagVectorState M (ξ + η) - diagVectorState M (ξ - η)).toPredual.toStrongDual x =
      (1 / 4 : ℂ) * (∑' n : ℕ, ⟪(ξ + η) n, (x : H →L[ℂ] H) ((ξ + η) n)⟫_ℂ) -
        (1 / 4 : ℂ) * (∑' n : ℕ, ⟪(ξ - η) n, (x : H →L[ℂ] H) ((ξ - η) n)⟫_ℂ) := by
    simp only [diagVectorState, SelfAdjointPredual.toPredual_sub, Predual.toStrongDual_sub,
      Predual.toStrongDual_smul, sub_apply, smul_apply, Predual.vectorSeries_apply, smul_eq_mul]
  change f.toPredual.toStrongDual x =
    (diagVectorState M (ξ + η) - diagVectorState M (ξ - η)).toPredual.toStrongDual x
  rw [hlhs, hrhs]
  have hs1 := summable_inner_op (x : H →L[ℂ] H) ξ η
  have hs2 := summable_inner_op (x : H →L[ℂ] H) η ξ
  have hsp := summable_inner_op (x : H →L[ℂ] H) (ξ + η) (ξ + η)
  have hsm := summable_inner_op (x : H →L[ℂ] H) (ξ - η) (ξ - η)
  rw [← hs1.tsum_add hs2, ← mul_sub, ← hsp.tsum_sub hsm,
    ← (hs1.add hs2).tsum_mul_left, ← (hsp.sub hsm).tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpt := inner_polarization_re_part (x : H →L[ℂ] H) (ξ n) (η n)
  simpa only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply, ← mul_sub] using hpt

/-- The positive cone of `SelfAdjointPredual M` is normal (`IsNormalCone`) with constant `1`:
`0 ≤ f ≤ g` implies `‖f‖ ≤ ‖g‖`. -/
theorem isNormalCone_selfAdjointPredual (M : VonNeumannAlgebra H) :
    IsNormalCone (SelfAdjointPredual M) := by
  refine ⟨1, zero_lt_one, fun f g hf hfg ↦ ?_⟩
  rw [one_mul, SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg hf,
    SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg (hf.trans hfg)]
  exact SelfAdjointPredual.le_iff.mp hfg 1 zero_le_one

/-! ### 2. Akemann's Weak Compactness Theorem for Order Intervals in `SelfAdjointPredual M` -/

private noncomputable def toStrongDualReal (M : VonNeumannAlgebra H)
    (ψ : SelfAdjointPredual M) : StrongDual ℝ M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (ψ.toPredual.toStrongDual x).re
      map_add' := fun x y ↦ by rw [map_add, Complex.add_re]
      map_smul' := fun c x ↦ by
        change (ψ.toPredual.toStrongDual ((c : ℂ) • x)).re = c * (ψ.toPredual.toStrongDual x).re
        rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
    ‖ψ‖
    fun x ↦ (Complex.abs_re_le_norm _).trans (ψ.toPredual.toStrongDual.le_opNorm x)

private noncomputable def toWeakDualReal (M : VonNeumannAlgebra H) :
    SelfAdjointPredual M →ₗ[ℝ] WeakDual ℝ M where
  toFun ψ := StrongDual.toWeakDual (toStrongDualReal M ψ)
  map_add' ψ₁ ψ₂ := by
    apply WeakDual.toStrongDual.injective; ext x
    change (ψ₁.toPredual.toStrongDual x + ψ₂.toPredual.toStrongDual x).re =
      (ψ₁.toPredual.toStrongDual x).re + (ψ₂.toPredual.toStrongDual x).re
    rw [Complex.add_re]
  map_smul' c ψ := by
    apply WeakDual.toStrongDual.injective; ext x
    change ((c : ℂ) * ψ.toPredual.toStrongDual x).re = c * (ψ.toPredual.toStrongDual x).re
    rw [Complex.re_ofReal_mul]

private lemma isEmbedding_toWeakDualReal (M : VonNeumannAlgebra H) :
    IsEmbedding (fun y : WeakSpace ℝ (SelfAdjointPredual M) ↦
      toWeakDualReal M ((toWeakSpace ℝ (SelfAdjointPredual M)).symm y)) := by
  let ι : WeakSpace ℝ (SelfAdjointPredual M) → WeakDual ℝ M :=
    fun y ↦ toWeakDualReal M ((toWeakSpace ℝ (SelfAdjointPredual M)).symm y)
  have hinj : Function.Injective ι := fun y₁ y₂ h ↦ by
    apply (toWeakSpace ℝ (SelfAdjointPredual M)).symm.injective
    refine le_antisymm ?_ ?_
    · rw [SelfAdjointPredual.le_iff]; intro x _; exact le_of_eq (DFunLike.congr_fun h x)
    · rw [SelfAdjointPredual.le_iff]; intro x _; exact le_of_eq (DFunLike.congr_fun h x).symm
  have hcont : Continuous ι := by
    refine WeakDual.continuous_of_continuous_eval fun x ↦ ?_
    let Φx : StrongDual ℝ (SelfAdjointPredual M) :=
      LinearMap.mkContinuous
        { toFun := fun ψ ↦ (ψ.toPredual.toStrongDual x).re
          map_add' := fun ψ₁ ψ₂ ↦ by
            change (ψ₁.toPredual.toStrongDual x + ψ₂.toPredual.toStrongDual x).re =
              (ψ₁.toPredual.toStrongDual x).re + (ψ₂.toPredual.toStrongDual x).re
            rw [Complex.add_re]
          map_smul' := fun c ψ ↦ by
            change ((c : ℂ) * ψ.toPredual.toStrongDual x).re =
              c * (ψ.toPredual.toStrongDual x).re
            rw [Complex.re_ofReal_mul] }
        ‖x‖
        fun ψ ↦ (Complex.abs_re_le_norm _).trans
          ((ψ.toPredual.toStrongDual.le_opNorm x).trans_eq (mul_comm _ _))
    exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (SelfAdjointPredual M)) Φx
  have hind : TopologicalSpace.induced ι inferInstance ≤
      (inferInstance : TopologicalSpace (WeakSpace ℝ (SelfAdjointPredual M))) := by
    refine @weakSpace_le_induced_of_dual_factor (SelfAdjointPredual M) (WeakDual ℝ M)
      _ _ _ _ ι fun Φ ↦ ?_
    obtain ⟨a, ⟨_, ha⟩, -⟩ :=
      existsUnique_isSelfAdjoint_eq_re_apply_of_strongDual_selfAdjointPredual M Φ
    exact ⟨fun Λ : WeakDual ℝ M ↦ Λ a, WeakDual.continuous_eval continuous_id a,
      fun y ↦ (ha ((toWeakSpace ℝ (SelfAdjointPredual M)).symm y)).symm⟩
  exact ⟨IsInducing.mk (le_antisymm (continuous_iff_le_induced.mp hcont) hind), hinj⟩

private noncomputable def complexifyWeakDualReal (M : VonNeumannAlgebra H)
    (Λ : WeakDual ℝ M) : StrongDual ℂ M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (Λ x : ℂ) - Complex.I * (Λ (Complex.I • x) : ℂ)
      map_add' := fun x y ↦ by rw [smul_add, map_add, map_add]; push_cast; ring
      map_smul' := fun c x ↦ by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hre_smul : ∀ (r : ℝ) (y : M), Λ ((r : ℂ) • y) = r * Λ y := fun r y ↦ by
          change Λ (r • y) = r * Λ y; rw [map_smul, smul_eq_mul]
        have hre_I_smul : ∀ (r : ℝ) (y : M), Λ (Complex.I • ((r : ℂ) • y)) =
            r * Λ (Complex.I • y) := fun r y ↦ by
          rw [smul_smul, mul_comm, ← smul_smul]; exact hre_smul r (Complex.I • y)
        have hIm_smul : ∀ (r : ℝ) (y : M), Λ (((r : ℂ) * Complex.I) • y) =
            r * Λ (Complex.I • y) := fun r y ↦ by
          rw [← smul_smul]; exact hre_smul r (Complex.I • y)
        have hIIm_smul : ∀ (r : ℝ) (y : M),
            Λ (Complex.I • (((r : ℂ) * Complex.I) • y)) = - (r * Λ y) := fun r y ↦ by
          rw [smul_smul, mul_left_comm, Complex.I_mul_I, mul_neg_one, neg_smul, map_neg,
            hre_smul]
        have h1 : Λ (c • x) = c.re * Λ x + c.im * Λ (Complex.I • x) := by
          conv_lhs => rw [hc]
          rw [add_smul, map_add, hre_smul, hIm_smul]
        have h2 : Λ (Complex.I • (c • x)) = c.re * Λ (Complex.I • x) - c.im * Λ x := by
          conv_lhs => rw [hc]
          rw [add_smul, smul_add, map_add, hre_I_smul, hIIm_smul]; ring
        rw [h1, h2, RingHom.id_apply]
        conv_rhs => rw [hc]
        push_cast; ring_nf; simp only [Complex.I_sq]; ring }
    (2 * ‖WeakDual.toStrongDual Λ‖)
    fun x ↦ by
      calc ‖(Λ x : ℂ) - Complex.I * (Λ (Complex.I • x) : ℂ)‖
          ≤ ‖(Λ x : ℂ)‖ + ‖Complex.I * (Λ (Complex.I • x) : ℂ)‖ := norm_sub_le _ _
        _ = ‖Λ x‖ + ‖Λ (Complex.I • x)‖ := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        _ ≤ ‖WeakDual.toStrongDual Λ‖ * ‖x‖ +
              ‖WeakDual.toStrongDual Λ‖ * ‖Complex.I • x‖ :=
            add_le_add ((WeakDual.toStrongDual Λ).le_opNorm x)
              ((WeakDual.toStrongDual Λ).le_opNorm _)
        _ = 2 * ‖WeakDual.toStrongDual Λ‖ * ‖x‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]; ring

private lemma complexifyWeakDualReal_re (M : VonNeumannAlgebra H)
    (Λ : WeakDual ℝ M) (x : M) : (complexifyWeakDualReal M Λ x).re = Λ x := by
  change ((Λ x : ℂ) - Complex.I * (Λ (Complex.I • x) : ℂ)).re = Λ x; simp

private lemma complexifyWeakDualReal_star (M : VonNeumannAlgebra H)
    {Λ : WeakDual ℝ M} (hΛ_star : ∀ x : M, Λ (star x) = Λ x) (x : M) :
    complexifyWeakDualReal M Λ (star x) = star (complexifyWeakDualReal M Λ x) := by
  have hIstar : star (Complex.I • x) = -(Complex.I • star x) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]
  have hΛI : Λ (Complex.I • star x) = -Λ (Complex.I • x) := by
    have := hΛ_star (Complex.I • x); rw [hIstar, map_neg] at this; linarith
  change (Λ (star x) : ℂ) - Complex.I * (Λ (Complex.I • star x) : ℂ) =
    star ((Λ x : ℂ) - Complex.I * (Λ (Complex.I • x) : ℂ))
  rw [hΛ_star x, hΛI]; simp

private lemma exists_mem_Icc_toWeakDualReal_eq (M : VonNeumannAlgebra H)
    (φ : SelfAdjointPredual M) {Λ : WeakDual ℝ M}
    (hΛ_star : ∀ x : M, Λ (star x) = Λ x)
    (hΛ_ord : ∀ x : M, 0 ≤ x → 0 ≤ Λ x ∧ Λ x ≤ (φ.toPredual.toStrongDual x).re) :
    ∃ ψ ∈ Set.Icc (0 : SelfAdjointPredual M) φ, toWeakDualReal M ψ = Λ := by
  let Λ_c : StrongDual ℂ M := complexifyWeakDualReal M Λ
  have hΛc_re : ∀ x : M, (Λ_c x).re = Λ x := complexifyWeakDualReal_re M Λ
  have hΛc_star : ∀ x : M, Λ_c (star x) = star (Λ_c x) :=
    complexifyWeakDualReal_star M hΛ_star
  have hΛc_cs : ∀ x : M, ‖Λ_c x‖ ^ 2 ≤ Λ 1 * Λ (star x * x) := fun x ↦ by
    have h := norm_apply_sq_le_of_star_mul_self_nonneg Λ_c hΛc_star
      (fun z ↦ by rw [hΛc_re]; exact (hΛ_ord _ (SelfAdjointPredual.star_mul_self_nonneg z)).1) x
    rwa [hΛc_re, hΛc_re] at h
  obtain ⟨ξ, η, hφ_rep⟩ := Predual.exists_vectorSeries_eq φ.toPredual
  let ξ_vec : Fin 2 → lp (fun _ : ℕ ↦ H) 2 := fun i ↦ if i = 0 then η else ξ
  let C : ℝ := √((1 / 2 : ℝ) * Λ 1) + 1
  have hΛ1 : 0 ≤ Λ 1 := (hΛ_ord 1 zero_le_one).1
  have hΛc_bound : ∀ x : M, ‖Λ_c x‖ ≤ C * ‖WithLp.toLp 2 fun i : Fin 2 ↦
      lp.ampliation ℕ 2 (x : H →L[ℂ] H) (ξ_vec i)‖ := fun x ↦ by
    let Θx : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ H) 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ lp.ampliation ℕ 2 (x : H →L[ℂ] H) (ξ_vec i)
    change ‖Λ_c x‖ ≤ C * ‖Θx‖
    have hdom : Λ (star x * x) ≤ (φ.toPredual.toStrongDual (star x * x)).re :=
      (hΛ_ord (star x * x) (SelfAdjointPredual.star_mul_self_nonneg x)).2
    have hφ_bound : (φ.toPredual.toStrongDual (star x * x)).re ≤ (1 / 2 : ℝ) * ‖Θx‖ ^ 2 := by
      rw [hφ_rep (star x * x), Complex.re_tsum (summable_inner_op _ ξ η)]
      have hsumm_η : Summable (fun n : ℕ ↦ ‖(x : H →L[ℂ] H) (η n)‖ ^ 2) := by
        simpa [lp.ampliation_apply_apply] using
          lp_summable_norm_sq (lp.ampliation ℕ 2 (x : H →L[ℂ] H) η)
      have hsumm_ξ : Summable (fun n : ℕ ↦ ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2) := by
        simpa [lp.ampliation_apply_apply] using
          lp_summable_norm_sq (lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ)
      have hterm : ∀ n : ℕ, (⟪η n, ((star x * x : M) : H →L[ℂ] H) (ξ n)⟫_ℂ).re ≤
          (1 / 2 : ℝ) * (‖(x : H →L[ℂ] H) (η n)‖ ^ 2 + ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2) :=
        fun n ↦ by
          have hmul : ((star x * x : M) : H →L[ℂ] H) =
              (x : H →L[ℂ] H).adjoint ∘L (x : H →L[ℂ] H) := by
            rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
          rw [hmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
          have hcs := (Complex.re_le_norm _).trans
            (norm_inner_le_norm ((x : H →L[ℂ] H) (η n)) ((x : H →L[ℂ] H) (ξ n)))
          nlinarith [sq_nonneg (‖(x : H →L[ℂ] H) (η n)‖ - ‖(x : H →L[ℂ] H) (ξ n)‖)]
      have htsum_le : ∑' n : ℕ, (⟪η n, ((star x * x : M) : H →L[ℂ] H) (ξ n)⟫_ℂ).re ≤
          (1 / 2 : ℝ) * ((∑' n : ℕ, ‖(x : H →L[ℂ] H) (η n)‖ ^ 2) +
            (∑' n : ℕ, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2)) := by
        rw [← hsumm_η.tsum_add hsumm_ξ, ← (hsumm_η.add hsumm_ξ).tsum_mul_left]
        exact Summable.tsum_le_tsum hterm
          (Complex.reCLM.summable (summable_inner_op _ ξ η))
          ((hsumm_η.add hsumm_ξ).mul_left _)
      have hΘ_sq : ‖Θx‖ ^ 2 = (∑' n : ℕ, ‖(x : H →L[ℂ] H) (η n)‖ ^ 2) +
          (∑' n : ℕ, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2) := by
        have hsq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ H) 2) Θx
        rw [Fin.sum_univ_two] at hsq
        have hsq0 : ‖Θx.ofLp 0‖ ^ 2 = ∑' n : ℕ, ‖(x : H →L[ℂ] H) (η n)‖ ^ 2 := by
          simpa [Θx, ξ_vec, lp.ampliation_apply_apply] using lp_norm_sq_eq_tsum (Θx.ofLp 0)
        have hsq1 : ‖Θx.ofLp 1‖ ^ 2 = ∑' n : ℕ, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2 := by
          simpa [Θx, ξ_vec, lp.ampliation_apply_apply] using lp_norm_sq_eq_tsum (Θx.ofLp 1)
        change ‖Θx‖ ^ 2 = ‖Θx.ofLp 0‖ ^ 2 + ‖Θx.ofLp 1‖ ^ 2 at hsq
        rw [hsq, hsq0, hsq1]
      rw [hΘ_sq]; exact htsum_le
    have hsq_bound : ‖Λ_c x‖ ^ 2 ≤ C ^ 2 * ‖Θx‖ ^ 2 := by
      have h0 : ‖Λ_c x‖ ^ 2 ≤ ((1 / 2 : ℝ) * Λ 1) * ‖Θx‖ ^ 2 := by
        calc ‖Λ_c x‖ ^ 2 ≤ Λ 1 * Λ (star x * x) := hΛc_cs x
          _ ≤ Λ 1 * (φ.toPredual.toStrongDual (star x * x)).re := mul_le_mul_of_nonneg_left hdom hΛ1
          _ ≤ Λ 1 * ((1 / 2 : ℝ) * ‖Θx‖ ^ 2) := mul_le_mul_of_nonneg_left hφ_bound hΛ1
          _ = ((1 / 2 : ℝ) * Λ 1) * ‖Θx‖ ^ 2 := by ring
      have hC_sq : (1 / 2 : ℝ) * Λ 1 ≤ C ^ 2 := by
        dsimp [C]
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ (1 / 2 : ℝ) * Λ 1)
        nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * Λ 1)]
      exact h0.trans (mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _))
    have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mp
      (hsq_bound.trans_eq (by ring))
  obtain ⟨ζ₁, ζ₂, hΛc_rep⟩ :=
    exists_vectorSeries_of_fin_ampliation_bound Λ_c (by omega : 0 < 2) ξ_vec C hΛc_bound
  have hΛc_uw : M.IsUltraweakContinuousFunctional Λ_c := by
    have heq : (Λ_c : M → ℂ) = vectorSeriesFunctional M ζ₁ ζ₂ := by
      ext x; rw [vectorSeriesFunctional_apply]; exact hΛc_rep x
    rw [heq]; exact isUltraweakContinuousFunctional_vectorSeriesFunctional M ζ₁ ζ₂
  refine ⟨⟨⟨Λ_c, hΛc_uw⟩, hΛc_star⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [SelfAdjointPredual.nonneg_iff]
    intro x hx; change 0 ≤ (Λ_c x).re; rw [hΛc_re]; exact (hΛ_ord x hx).1
  · rw [SelfAdjointPredual.le_iff]
    intro x hx; change (Λ_c x).re ≤ (φ.toPredual.toStrongDual x).re; rw [hΛc_re]
    exact (hΛ_ord x hx).2
  · apply WeakDual.toStrongDual.injective; ext x; exact hΛc_re x

private lemma isCompact_toWeakSpace_Icc_zero_of_nonneg (M : VonNeumannAlgebra H)
    {φ : SelfAdjointPredual M} (hφ : 0 ≤ φ) :
    IsCompact (toWeakSpace ℝ (SelfAdjointPredual M) '' Set.Icc 0 φ) := by
  let ι : WeakSpace ℝ (SelfAdjointPredual M) → WeakDual ℝ M :=
    fun y ↦ toWeakDualReal M ((toWeakSpace ℝ (SelfAdjointPredual M)).symm y)
  rw [(isEmbedding_toWeakDualReal M).isCompact_iff]
  let K : Set (WeakDual ℝ M) := toWeakDualReal M '' Set.Icc 0 φ
  have hK_eq : ι '' (toWeakSpace ℝ (SelfAdjointPredual M) '' Set.Icc 0 φ) = K := by
    rw [Set.image_image]; rfl
  rw [hK_eq]
  have hB : IsCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ M) ‖φ‖ : Set (WeakDual ℝ M)) :=
    WeakDual.isCompact_closedBall 0 ‖φ‖
  have hKB : K ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ M) ‖φ‖ := by
    rintro _ ⟨ψ, ⟨h0ψ, hψφ⟩, rfl⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ‖ψ‖ ≤ ‖φ‖ := by
      rw [SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg h0ψ,
        SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg hφ]
      exact SelfAdjointPredual.le_iff.mp hψφ 1 zero_le_one
    have hmk : ‖toStrongDualReal M ψ‖ ≤ ‖ψ‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) _
    exact hmk.trans hnorm_le
  refine IsCompact.of_isClosed_subset hB ?_ hKB
  let S : Set (WeakDual ℝ M) :=
    { Λ : WeakDual ℝ M | (∀ x : M, Λ (star x) = Λ x) ∧
      (∀ x : M, 0 ≤ x → 0 ≤ Λ x ∧ Λ x ≤ (φ.toPredual.toStrongDual x).re) }
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ x : M, { Λ : WeakDual ℝ M | Λ (star x) = Λ x }) ∩
        (⋂ (x : M) (_ : 0 ≤ x),
          { Λ : WeakDual ℝ M | 0 ≤ Λ x } ∩
            { Λ : WeakDual ℝ M | Λ x ≤ (φ.toPredual.toStrongDual x).re }) := by
      ext Λ; simp [S]
    rw [hS_eq]
    exact (isClosed_iInter fun x ↦
      isClosed_eq (WeakDual.continuous_eval continuous_id (star x))
        (WeakDual.continuous_eval continuous_id x)).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        ((isClosed_Ici (a := (0 : ℝ))).preimage
          (WeakDual.continuous_eval continuous_id x)).inter
          ((isClosed_Iic (a := (φ.toPredual.toStrongDual x).re)).preimage
            (WeakDual.continuous_eval continuous_id x)))
  have hKS : K = S := Set.Subset.antisymm
    (by rintro _ ⟨ψ, ⟨h0ψ, hψφ⟩, rfl⟩
        refine ⟨fun x ↦ ?_, fun x hx ↦
          ⟨SelfAdjointPredual.nonneg_iff.mp h0ψ x hx, SelfAdjointPredual.le_iff.mp hψφ x hx⟩⟩
        change (ψ.toPredual.toStrongDual (star x)).re = (ψ.toPredual.toStrongDual x).re
        rw [ψ.map_star' x, Complex.star_def, Complex.conj_re])
    (fun Λ ⟨hΛ_star, hΛ_ord⟩ ↦ exists_mem_Icc_toWeakDualReal_eq M φ hΛ_star hΛ_ord)
  exact hKS.symm ▸ hS_closed

/-- **Akemann's weak compactness theorem**: for every `u v : SelfAdjointPredual M`, the order
interval `Set.Icc u v` is weakly compact in `WeakSpace ℝ (SelfAdjointPredual M)`. -/
theorem isCompact_toWeakSpace_Icc_selfAdjointPredual (M : VonNeumannAlgebra H)
    (u v : SelfAdjointPredual M) :
    IsCompact (toWeakSpace ℝ (SelfAdjointPredual M) '' Set.Icc u v) := by
  by_cases huv : u ≤ v
  · exact isCompact_toWeakSpace_Icc_of_Icc_zero huv
      (isCompact_toWeakSpace_Icc_zero_of_nonneg M (sub_nonneg.mpr huv))
  · have hemp : Set.Icc u v = ∅ := Set.ext fun w ↦ ⟨fun ⟨h1, h2⟩ ↦ huv (h1.trans h2), False.elim⟩
    rw [hemp, Set.image_empty]
    exact isCompact_empty

/-- Corollary of Akemann's theorem for positive order intervals `[0, φ]` (`0 ≤ φ`). -/
theorem isCompact_toWeakSpace_Icc_zero_selfAdjointPredual (M : VonNeumannAlgebra H)
    {φ : SelfAdjointPredual M} (_ : 0 ≤ φ) :
    IsCompact (toWeakSpace ℝ (SelfAdjointPredual M) '' Set.Icc 0 φ) :=
  isCompact_toWeakSpace_Icc_selfAdjointPredual M 0 φ

end PredualOrderAndAkemann

/-! ### 3. Non-Degenerate Concrete Witness on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` -/

section ConcreteWitness

private lemma inner_star_self_eq_star
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))
    (v : EuclideanSpace ℂ (Fin 2)) :
    ⟪v, ((star x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v⟫_ℂ =
      star ⟪v, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v⟫_ℂ := by
  change ⟪v, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]

/-- Normalized trace state `(1/2)(⟪e₀, x e₀⟫ + ⟪e₁, x e₁⟫)` on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
noncomputable def trStateTwo :
    SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  ⟨(1 / 2 : ℂ) •
      (Predual.vector (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        Predual.vector (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)),
    fun x ↦ by
      simp only [Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply, add_apply,
        Predual.vector_apply, inner_star_self_eq_star, smul_eq_mul,
        star_mul, star_add, star_div₀, star_one, star_ofNat]
      ring⟩

/-- Pure vector state `x ↦ ⟪e₀, x e₀⟫` on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
noncomputable def rankOneStateZero :
    SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  ⟨Predual.vector (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
    fun x ↦ by
      simp only [Predual.vector_apply, inner_star_self_eq_star]⟩

theorem trStateTwo_nonneg :
    (0 : SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≤ trStateTwo := by
  rw [SelfAdjointPredual.nonneg_iff]
  intro x hx
  have hx_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hx
  simp only [trStateTwo, Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply,
    add_apply, Predual.vector_apply, smul_eq_mul]
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h12, Complex.re_ofReal_mul, Complex.add_re]
  exact mul_nonneg (by norm_num)
    (add_nonneg (hx_pos.re_inner_nonneg_right _) (hx_pos.re_inner_nonneg_right _))

theorem norm_trStateTwo : ‖trStateTwo‖ = 1 := by
  rw [SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg trStateTwo_nonneg]
  simp only [trStateTwo, Predual.toStrongDual_smul, Predual.toStrongDual_add, smul_apply,
    add_apply, Predual.vector_apply, smul_eq_mul, OneMemClass.coe_one, one_apply_eq_self,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, PiLp.single_apply]
  norm_num

theorem rankOneStateZero_nonneg :
    (0 : SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≤
      rankOneStateZero := by
  rw [SelfAdjointPredual.nonneg_iff]
  intro x hx
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).re_inner_nonneg_right _

theorem rankOneStateZero_le_two_smul_trStateTwo :
    rankOneStateZero ≤ (2 : ℝ) • trStateTwo := by
  rw [SelfAdjointPredual.le_iff]
  intro x hx
  have hx_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hx
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  simp only [rankOneStateZero, trStateTwo, SelfAdjointPredual.toPredual_smul,
    Predual.toStrongDual_smul_real, Predual.toStrongDual_smul, Predual.toStrongDual_add,
    smul_apply, add_apply, Predual.vector_apply, smul_eq_mul]
  change (⟪e0, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e0⟫_ℂ).re ≤
    ((2 : ℂ) * ((1 / 2 : ℂ) *
      (⟪e0, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e0⟫_ℂ +
        ⟪e1, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e1⟫_ℂ))).re
  have hcancel : (2 : ℂ) * ((1 / 2 : ℂ) *
      (⟪e0, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e0⟫_ℂ +
        ⟪e1, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e1⟫_ℂ)) =
      ⟪e0, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e0⟫_ℂ +
        ⟪e1, (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e1⟫_ℂ := by ring
  rw [hcancel, Complex.add_re, le_add_iff_nonneg_right]
  exact hx_pos.re_inner_nonneg_right _

theorem not_rankOneStateZero_le_trStateTwo : ¬ (rankOneStateZero ≤ trStateTwo) := by
  intro hle
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let p₀ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    ⟨InnerProductSpace.rankOne ℂ e0 e0, by simp⟩
  have hp₀_nonneg : (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≤ p₀ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  have h := SelfAdjointPredual.le_iff.mp hle p₀ hp₀_nonneg
  simp only [rankOneStateZero, trStateTwo, Predual.toStrongDual_smul, Predual.toStrongDual_add,
    smul_apply, add_apply, Predual.vector_apply, smul_eq_mul, p₀, e0,
    InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_one, one_mul, PiLp.single_apply] at h
  norm_num at h

/-- Weak compactness of the non-degenerate order interval `[0, 2 • trStateTwo]` in
`SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))`. -/
theorem isCompact_toWeakSpace_Icc_trStateTwo :
    IsCompact (toWeakSpace ℝ
      (SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ''
      Set.Icc 0 ((2 : ℝ) • trStateTwo)) :=
  isCompact_toWeakSpace_Icc_selfAdjointPredual
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) 0 ((2 : ℝ) • trStateTwo)

end ConcreteWitness

end VonNeumannAlgebra
