module

public import PaperLib.Analysis.SectorialCalculus.BoundedCalculus
public import PaperLib.Analysis.SectorialCalculus.ReflexiveReduction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Extended $H^\infty$-Functional Calculus and Reflexive Antidual Duality

Extension of the Dunford–Riesz functional calculus from the decaying ideal
$H^\infty_0(\Sigma_\theta)$ to the unital subalgebra
$\widetilde{H}^\infty_0(\Sigma_\theta) = H^\infty_0(\Sigma_\theta) \oplus
\mathrm{span}_{\mathbb{C}}\{1, R_{-1}\}$, equivalence of a bounded $H^\infty(\Sigma_\theta)$
calculus with continuity of the extended algebra homomorphism $u_A$, and antidual duality of the
$H^\infty$-calculus on reflexive complex Banach spaces.

## Main declarations

- Extended subalgebra: `Complex.neg_one_notMem_closedSector`, `Complex.sectorResolvent_neg_one_sq`,
  `Complex.sectorResolvent_decomp`, `Complex.extendedHInftySubalg`,
  `Complex.mem_extendedHInftySubalg_iff`, `Complex.extendedHInftySubalg_def`,
  `Complex.hInftyZeroIdeal_le_extendedHInftySubalg`,
  `Complex.sectorResolvent_mem_extendedHInftySubalg`,
  `Complex.extendedHInftySubalg_decomp_unique`,
  `Complex.norm_components_le_of_extendedHInftySubalg`.
- Extended calculus: `LinearPMap.extendedSectorCalc`, `LinearPMap.extendedSectorCalc_def`,
  `LinearPMap.extendedSectorCalc_eq_of_decomp`, `LinearPMap.extendedSectorCalc_one`,
  `LinearPMap.extendedSectorCalc_of_mem_hInftyZeroIdeal`,
  `LinearPMap.IsSectorialOfAngle.extendedSectorCalcAlgHom`,
  `LinearPMap.IsSectorialOfAngle.extendedSectorCalc_sectorResolvent`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_iff_extended`.
- Reflexive antidual duality: `LinearPMap.IsSectorialOfAngle.sectorCalc_antidualAdjoint`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_antidualAdjoint`,
  `LinearPMap.IsSectorialOfAngle.hasBoundedHInftyCalculus_antidualAdjoint_iff`.
- Witnesses: `LinearPMap.one_mem_extendedHInftySubalg_and_notMem_hInftyZeroIdeal`,
  `LinearPMap.continuous_extendedSectorCalcAlgHom_diagOneTwoPMap`,
  `LinearPMap.hasBoundedHInftyCalculus_antidualAdjoint_diagOneTwoPMap`,
  `LinearPMap.not_hasBoundedHInftyCalculus_antidualAdjoint_negIdPMap`.

## References

- M. Haase (2006), *The Functional Calculus for Sectorial Operators*, Birkhäuser, Ch. 2 & 5.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis (2016), *Analysis in Banach Spaces*, Vol. II,
  Springer, Ch. 10.
- M. Cowling, I. Doust, A. McIntosh, and A. Yagi (1996), *Banach space operators with a bounded
  $H^\infty$ functional calculus*, J. Aust. Math. Soc. Ser. A 60(1), 51–89.
- N. Kalton and L. Weis (2001), *The $H^\infty$-calculus and sums of closed operators*, Math. Ann.
- F. Lancien, G. Lancien, and C. Le Merdy (1998), *A joint functional calculus for sectorial
  operators with commuting resolvents*, Proc. Lond. Math. Soc. 77(2), 387–414.
-/

public section

open Filter MeasureTheory Metric Set Topology

/-! ### Extended subalgebra $\widetilde{H}^\infty_0(\Sigma_\theta)$ -/

namespace Complex

section ExtendedSubalgebra

/-- For $\theta < \pi$, $-1$ lies outside the closed sector $\overline{\Sigma}_\theta$. -/
lemma neg_one_notMem_closedSector {θ : ℝ} (hθ : θ < Real.pi) : -(1 : ℂ) ∉ closedSector θ := by
  simpa using neg_ofReal_notMem_closedSector zero_lt_one hθ

/-- Algebraic identity $R_{-1}^2 = -\varphi - R_{-1}$ in $H^\infty(\Sigma_\theta)$. -/
lemma sectorResolvent_neg_one_sq {θ : ℝ} (hθ : θ < Real.pi) :
    sectorResolvent θ (neg_one_notMem_closedSector hθ) *
        sectorResolvent θ (neg_one_notMem_closedSector hθ) =
      -sectorRegularizer θ hθ - sectorResolvent θ (neg_one_notMem_closedSector hθ) := by
  ext z
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_neg, FunLike.coe_mul,
    FunLike.coe_sub, FunLike.coe_neg, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply,
    coe_sectorResolvent_apply, coe_sectorRegularizer_apply]
  have h1z : 1 + z.val ≠ 0 := fun h0 ↦ neg_one_notMem_closedSector hθ
    ((show -(1 : ℂ) =
        z.val by linear_combination -h0) ▸ openSector_subset_closedSector θ z.property)
  have hnz : (-1 : ℂ) - z.val ≠ 0 := fun h0 ↦ h1z (by linear_combination -h0)
  field_simp [h1z, hnz]; ring

/-- Explicit decomposition of any scalar resolvent symbol $R_\zeta$ ($\zeta \notin
\overline{\Sigma}_\theta$, $\theta < \pi$) into $H^\infty_0(\Sigma_\theta) \oplus
\mathrm{span}\{1, R_{-1}\}$. -/
lemma sectorResolvent_decomp {θ : ℝ} (hθ : θ < Real.pi) {ζ : ℂ} (hζ : ζ ∉ closedSector θ) :
    sectorResolvent θ hζ =
      (((ζ + 1) / ζ) • ((ζ + 1) • sectorResolvent θ hζ - 1)) * sectorRegularizer θ hθ +
        (0 : ℂ) • (1 : HInftyBanachAlg (openSector θ)) +
        (-ζ⁻¹) • sectorResolvent θ (neg_one_notMem_closedSector hθ) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ (h ▸ zero_mem_closedSector θ)
  ext z
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul,
    Subalgebra.coe_one, FunLike.coe_add, FunLike.coe_mul, FunLike.coe_sub, FunLike.coe_smul,
    FunLike.coe_one, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, zero_mul, add_zero, coe_sectorResolvent_apply, coe_sectorRegularizer_apply]
  have hζz : ζ - z.val ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hζ (h ▸ openSector_subset_closedSector θ z.property)
  have h1z : 1 + z.val ≠ 0 := fun h0 ↦ neg_one_notMem_closedSector hθ
    ((show -(1 : ℂ) =
        z.val by linear_combination -h0) ▸ openSector_subset_closedSector θ z.property)
  have hnz : (-1 : ℂ) - z.val ≠ 0 := fun h0 ↦ h1z (by linear_combination -h0)
  field_simp [hζ0, hζz, h1z, hnz]; ring

/-- The extended subalgebra $\widetilde{H}^\infty_0(\Sigma_\theta) = H^\infty_0(\Sigma_\theta)
\oplus \mathrm{span}_{\mathbb{C}}\{1, R_{-1}\} \subseteq H^\infty(\Sigma_\theta)$. -/
noncomputable def extendedHInftySubalg (θ : ℝ) (hθ : θ < Real.pi) :
    Subalgebra ℂ (HInftyBanachAlg (openSector θ)) where
  carrier := {f | ∃ f₀ ∈ HInftyZeroIdeal θ, ∃ c d : ℂ,
    f = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
      d • sectorResolvent θ (neg_one_notMem_closedSector hθ)}
  zero_mem' := ⟨0, Ideal.zero_mem _, 0, 0, by simp⟩
  one_mem' := ⟨0, Ideal.zero_mem _, 1, 0, by simp⟩
  algebraMap_mem' a := ⟨0, Ideal.zero_mem _, a, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  add_mem' := by
    rintro _ _ ⟨f₀, hf₀, c₁, d₁, rfl⟩ ⟨g₀, hg₀, c₂, d₂, rfl⟩
    exact ⟨f₀ + g₀, Ideal.add_mem _ hf₀ hg₀, c₁ + c₂, d₁ + d₂, by rw [add_smul, add_smul]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨f₀, hf₀, c₁, d₁, rfl⟩ ⟨g₀, hg₀, c₂, d₂, rfl⟩
    set R₁ := sectorResolvent θ (neg_one_notMem_closedSector hθ)
    have hsm : (d₁ * d₂) • sectorRegularizer θ hθ ∈ HInftyZeroIdeal θ := by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (sectorRegularizer_mem_hInftyZeroIdeal θ hθ)
    refine ⟨f₀ * (g₀ + c₂ • 1 + d₂ • R₁) + (c₁ • 1 + d₁ • R₁) * g₀ -
        (d₁ * d₂) • sectorRegularizer θ hθ,
      Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf₀) (Ideal.mul_mem_left _ _ hg₀))
        hsm, c₁ * c₂, c₁ * d₂ + d₁ * c₂ - d₁ * d₂, ?_⟩
    calc (f₀ + c₁ • 1 + d₁ • R₁) * (g₀ + c₂ • 1 + d₂ • R₁)
        = f₀ * (g₀ + c₂ • 1 + d₂ • R₁) + (c₁ • 1 + d₁ • R₁) * g₀ +
            (c₁ * c₂) • (1 : HInftyBanachAlg (openSector θ)) +
            (c₁ * d₂ + d₁ * c₂) • R₁ + (d₁ * d₂) • (R₁ * R₁) := by
          simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_smul, add_smul, mul_comm c₂, mul_comm d₂]; abel
      _ = _ := by rw [sectorResolvent_neg_one_sq hθ, smul_sub, smul_neg, sub_smul]; abel

@[grind =]
lemma mem_extendedHInftySubalg_iff {θ : ℝ} {hθ : θ < Real.pi}
    {f : HInftyBanachAlg (openSector θ)} :
    f ∈ extendedHInftySubalg θ hθ ↔
      ∃ f₀ ∈ HInftyZeroIdeal θ, ∃ c d : ℂ,
        f = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
          d • sectorResolvent θ (neg_one_notMem_closedSector hθ) := by rfl

lemma extendedHInftySubalg_def (θ : ℝ) (hθ : θ < Real.pi) :
    (extendedHInftySubalg θ hθ : Set (HInftyBanachAlg (openSector θ))) =
      {f | ∃ f₀ ∈ HInftyZeroIdeal θ, ∃ c d : ℂ,
        f = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
          d • sectorResolvent θ (neg_one_notMem_closedSector hθ)} := by rfl

/-- The ideal $H^\infty_0(\Sigma_\theta)$ is contained in
$\widetilde{H}^\infty_0(\Sigma_\theta)$. -/
lemma hInftyZeroIdeal_le_extendedHInftySubalg {θ : ℝ} (hθ : θ < Real.pi)
    {f : HInftyBanachAlg (openSector θ)} (hf : f ∈ HInftyZeroIdeal θ) :
    f ∈ extendedHInftySubalg θ hθ := mem_extendedHInftySubalg_iff.mpr ⟨f, hf, 0, 0, by simp⟩

/-- Every scalar resolvent symbol $R_\zeta(z) = (\zeta - z)^{-1}$ ($\zeta \notin
\overline{\Sigma}_\theta$) belongs to $\widetilde{H}^\infty_0(\Sigma_\theta)$. -/
theorem sectorResolvent_mem_extendedHInftySubalg {θ : ℝ} (hθ : θ < Real.pi)
    {ζ : ℂ} (hζ : ζ ∉ closedSector θ) :
    sectorResolvent θ hζ ∈ extendedHInftySubalg θ hθ :=
  mem_extendedHInftySubalg_iff.mpr
    ⟨_, Ideal.mul_mem_left _ _ (sectorRegularizer_mem_hInftyZeroIdeal θ hθ), 0, -ζ⁻¹,
      sectorResolvent_decomp hθ hζ⟩

private lemma bcfZeroExtend_extended_of_pos {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) (ht : 0 < t)
    (f₀ : HInftyBanachAlg (openSector θ)) (c d : ℂ) :
    bcfZeroExtend (f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
        d • sectorResolvent θ (neg_one_notMem_closedSector hθ)).val (t : ℂ) =
      bcfZeroExtend f₀.val (t : ℂ) + c + d * (-1 - (t : ℂ))⁻¹ := by
  have hm := ofReal_mem_openSector ht hθ0
  rw [bcfZeroExtend_add_of_mem _ _ hm, bcfZeroExtend_add_of_mem _ _ hm,
    bcfZeroExtend_smul_of_mem _ _ hm, bcfZeroExtend_one_of_mem hm, bcfZeroExtend_smul_of_mem _ _ hm,
    bcfZeroExtend_of_mem (sectorResolvent θ (neg_one_notMem_closedSector hθ)).val hm,
    coe_sectorResolvent_apply, mul_one]

private lemma tendsto_extended_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {f₀ : HInftyBanachAlg (openSector θ)} (hf₀ : f₀ ∈ HInftyZeroIdeal θ) (c d : ℂ) :
    Tendsto (fun t : ℝ ↦ bcfZeroExtend (f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
        d • sectorResolvent θ (neg_one_notMem_closedSector hθ)).val (t : ℂ)) atTop (𝓝 c) := by
  obtain ⟨s, hs, M, hM, hb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
  have hf₀_lim : Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.val (t : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop hs).const_mul M)
    have h := hb (t : ℂ) (ofReal_mem_openSector ht hθ0)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)
  have hR_lim : Tendsto (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    dsimp only [id]; rw [norm_inv, one_div]; refine inv_anti₀ ht ?_
    have h := (abs_le.mp (Complex.abs_re_le_norm ((-1 : ℂ) - (t : ℂ)))).1
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re] at h; linarith
  exact (show Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.val (t : ℂ) + c + d * (-1 - (t : ℂ))⁻¹)
      atTop (𝓝 c) by simpa only [zero_add, mul_zero, add_zero] using
        (hf₀_lim.add (tendsto_const_nhds (x := c))).add (hR_lim.const_mul d)).congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
      (bcfZeroExtend_extended_of_pos hθ0 hθ ht f₀ c d).symm)

private lemma tendsto_extended_nhdsWithin_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {f₀ : HInftyBanachAlg (openSector θ)} (hf₀ : f₀ ∈ HInftyZeroIdeal θ) (c d : ℂ) :
    Tendsto (fun t : ℝ ↦ bcfZeroExtend (f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
        d • sectorResolvent θ (neg_one_notMem_closedSector hθ)).val (t : ℂ))
      (𝓝[>] 0) (𝓝 (c - d)) := by
  obtain ⟨s, hs, M, hM, hb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
  have hf₀_lim : Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.val (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      (by simpa [Real.zero_rpow hs.ne'] using
        ((Real.continuous_rpow_const hs.le).tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul M)
    have h := hb (t : ℂ) (ofReal_mem_openSector ht hθ0)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le)
  have hR_lim : Tendsto (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) 0 :=
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt).inv₀ (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact (show Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.val (t : ℂ) + c + d * (-1 - (t : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (c - d)) by simpa only [zero_add, mul_neg, mul_one, ← sub_eq_add_neg] using
        (hf₀_lim.add (tendsto_const_nhds (x := c))).add (hR_lim.const_mul d)).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
      (bcfZeroExtend_extended_of_pos hθ0 hθ ht f₀ c d).symm)

/-- **Direct-sum uniqueness** in $\widetilde{H}^\infty_0(\Sigma_\theta) = H^\infty_0(\Sigma_\theta)
\oplus \mathrm{span}\{1, R_{-1}\}$ for $0 < \theta < \pi$. -/
theorem extendedHInftySubalg_decomp_unique {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {f₀ g₀ : HInftyBanachAlg (openSector θ)}
    (hf₀ : f₀ ∈ HInftyZeroIdeal θ) (hg₀ : g₀ ∈ HInftyZeroIdeal θ) {c₁ d₁ c₂ d₂ : ℂ}
    (heq : f₀ + c₁ • (1 : HInftyBanachAlg (openSector θ)) +
        d₁ • sectorResolvent θ (neg_one_notMem_closedSector hθ) =
      g₀ + c₂ • (1 : HInftyBanachAlg (openSector θ)) +
        d₂ • sectorResolvent θ (neg_one_notMem_closedSector hθ)) :
    f₀ = g₀ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hc : c₁ = c₂ := tendsto_nhds_unique
    (heq ▸ tendsto_extended_atTop hθ0 hθ hf₀ c₁ d₁) (tendsto_extended_atTop hθ0 hθ hg₀ c₂ d₂)
  have hcd : c₁ - d₁ = c₂ - d₂ := tendsto_nhds_unique
    (heq ▸ tendsto_extended_nhdsWithin_zero hθ0 hθ hf₀ c₁ d₁)
    (tendsto_extended_nhdsWithin_zero hθ0 hθ hg₀ c₂ d₂)
  have hd : d₁ = d₂ := by linear_combination hc - hcd
  subst hc; subst hd
  refine ⟨?_, rfl, rfl⟩
  simpa only [add_assoc, add_sub_cancel_right] using congrArg
    (fun x ↦ x - (c₁ • 1 + d₁ • sectorResolvent θ (neg_one_notMem_closedSector hθ))) heq

/-- Uniform norm bounds on the direct-sum components $(f_0, c, d)$ of an element
$f = f_0 + c \cdot 1 + d \cdot R_{-1} \in \widetilde{H}^\infty_0(\Sigma_\theta)$. -/
theorem norm_components_le_of_extendedHInftySubalg {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {f f₀ : HInftyBanachAlg (openSector θ)} (hf₀ : f₀ ∈ HInftyZeroIdeal θ) {c d : ℂ}
    (heq : f = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
      d • sectorResolvent θ (neg_one_notMem_closedSector hθ)) :
    ‖c‖ ≤ ‖f‖ ∧ ‖d‖ ≤ 2 * ‖f‖ ∧
      ‖f₀‖ ≤ (2 + 2 * ‖sectorResolvent θ (neg_one_notMem_closedSector hθ)‖) * ‖f‖ := by
  have hlim1 := (tendsto_extended_atTop hθ0 hθ hf₀ c d).norm; rw [← heq] at hlim1
  have hc_le : ‖c‖ ≤ ‖f‖ := le_of_tendsto hlim1 (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
    norm_bcfZeroExtend_le_of_mem_openSector f (ofReal_mem_openSector ht hθ0))
  have hlim2 := (tendsto_extended_nhdsWithin_zero hθ0 hθ hf₀ c d).norm; rw [← heq] at hlim2
  have hcd_le : ‖c - d‖ ≤ ‖f‖ := le_of_tendsto hlim2
    (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
      norm_bcfZeroExtend_le_of_mem_openSector f (ofReal_mem_openSector ht hθ0))
  have hd_le : ‖d‖ ≤ 2 * ‖f‖ := by
    rw [show d = c - (c - d) by ring]; exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨hc_le, hd_le, ?_⟩
  rw [show f₀ = f - c • 1 - d • sectorResolvent θ (neg_one_notMem_closedSector hθ) by
    rw [heq]; abel]
  have h1 := norm_sub_le (f - c • (1 : HInftyBanachAlg (openSector θ)))
    (d • sectorResolvent θ (neg_one_notMem_closedSector hθ))
  have h2 := norm_sub_le f (c • (1 : HInftyBanachAlg (openSector θ)))
  rw [norm_smul, norm_one_hInfty_openSector hθ0, mul_one] at h2; rw [norm_smul] at h1
  linarith [mul_le_mul_of_nonneg_right hd_le
    (norm_nonneg (sectorResolvent θ (neg_one_notMem_closedSector hθ)))]

end ExtendedSubalgebra

end Complex

/-! ### Extended functional calculus on $\widetilde{H}^\infty_0(\Sigma_\theta)$ -/

namespace LinearPMap

section ExtendedCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma neg_one_mem_resolventSet {A : X →ₗ.[ℂ] X} {ω : ℝ} (hA : A.IsSectorialOfAngle ω) :
    (-1 : ℂ) ∈ A.continuousResolventSet := by
  simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one

/-- The extended functional calculus $u_A : \widetilde{H}^\infty_0(\Sigma_\theta) \to
\mathcal{B}(X)$ mapping $f_0 + c \cdot 1 + d \cdot R_{-1} \mapsto f_0(A) + c I + d R(-1, A)$. -/
noncomputable def extendedSectorCalc (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) : X →L[ℂ] X :=
  let h := Complex.mem_extendedHInftySubalg_iff.mp f.property
  A.sectorCalc ω θ (Complex.bcfZeroExtend h.choose.val) +
    h.choose_spec.2.choose • ContinuousLinearMap.id ℂ X +
    h.choose_spec.2.choose_spec.choose • A.resolvent (-1)

lemma extendedSectorCalc_def (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (hθ : θ < Real.pi)
    (f : Complex.extendedHInftySubalg θ hθ) :
    A.extendedSectorCalc ω θ hθ f =
      let h := Complex.mem_extendedHInftySubalg_iff.mp f.property
      A.sectorCalc ω θ (Complex.bcfZeroExtend h.choose.val) +
        h.choose_spec.2.choose • ContinuousLinearMap.id ℂ X +
        h.choose_spec.2.choose_spec.choose • A.resolvent (-1) := by rfl

/-- Evaluation of `extendedSectorCalc` on any valid decomposition
$f = f_0 + c \cdot 1 + d \cdot R_{-1}$ ($0 < \theta < \pi$). -/
theorem extendedSectorCalc_eq_of_decomp (A : X →ₗ.[ℂ] X) (ω : ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ)
    {f₀ : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf₀ : f₀ ∈ Complex.HInftyZeroIdeal θ) {c d : ℂ}
    (heq : f.val = f₀ + c • (1 : Complex.HInftyBanachAlg (Complex.openSector θ)) +
      d • Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ)) :
    A.extendedSectorCalc ω θ hθ f =
      A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.val) +
        c • ContinuousLinearMap.id ℂ X + d • A.resolvent (-1) := by
  have h := Complex.mem_extendedHInftySubalg_iff.mp f.property
  obtain ⟨hf_eq, hc_eq, hd_eq⟩ := Complex.extendedHInftySubalg_decomp_unique hθ0 hθ
    h.choose_spec.1 hf₀ (h.choose_spec.2.choose_spec.choose_spec.symm.trans heq)
  rw [extendedSectorCalc_def]; dsimp only
  congr 1
  · congr 1
    · rw [hf_eq]
    · rw [hc_eq]
  · rw [hd_eq]

private lemma bcfZeroExtend_hInfty_zero (θ : ℝ) :
    Complex.bcfZeroExtend (0 : Complex.HInftyBanachAlg (Complex.openSector θ)).val = 0 := by
  ext z; by_cases hz : z ∈ Complex.openSector θ <;>
    simp [Complex.bcfZeroExtend_of_mem, Complex.bcfZeroExtend_of_notMem, hz]

/-- For $0 < \theta < \pi$, the extended calculus maps $1$ to $\mathrm{id}_X$. -/
@[simp]
lemma extendedSectorCalc_one (A : X →ₗ.[ℂ] X) (ω : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    A.extendedSectorCalc ω θ hθ 1 = ContinuousLinearMap.id ℂ X := by
  rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ 1 (Ideal.zero_mem _) (c := 1) (d := 0) (by simp),
    bcfZeroExtend_hInfty_zero, sectorCalc_zero, zero_add, one_smul, zero_smul, add_zero]

/-- On $H^\infty_0(\Sigma_\theta)$, `extendedSectorCalc` agrees with `sectorCalc`. -/
lemma extendedSectorCalc_of_mem_hInftyZeroIdeal (A : X →ₗ.[ℂ] X) (ω : ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) {f : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    A.extendedSectorCalc ω θ hθ ⟨f, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf⟩ =
      A.sectorCalc ω θ (Complex.bcfZeroExtend f.val) := by
  rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ _ hf (c := 0) (d := 0) (by simp)]; simp

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma sectorCalc_hInfty_add (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    (hθ : θ ≤ Real.pi) {p q : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hp : p ∈ Complex.HInftyZeroIdeal θ) (hq : q ∈ Complex.HInftyZeroIdeal θ) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (p + q).val) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend p.val) +
        A.sectorCalc ω θ (Complex.bcfZeroExtend q.val) := by
  rw [sectorCalc_congr hA.nonneg hωθ fun z hz ↦ Complex.bcfZeroExtend_add_of_mem p q hz]
  exact sectorCalc_add hA hωθ hθ (Complex.mem_hInftyZeroIdeal_iff.mp hp) p.property.continuousOn
    (Complex.mem_hInftyZeroIdeal_iff.mp hq) q.property.continuousOn

private lemma sectorCalc_hInfty_sub (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    (hθ : θ ≤ Real.pi) {p q : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hp : p ∈ Complex.HInftyZeroIdeal θ) (hq : q ∈ Complex.HInftyZeroIdeal θ) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (p - q).val) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend p.val) -
        A.sectorCalc ω θ (Complex.bcfZeroExtend q.val) := by
  rw [sectorCalc_congr (g := fun z ↦ Complex.bcfZeroExtend p.val z - Complex.bcfZeroExtend q.val z)
    hA.nonneg hωθ fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem (p - q).val hz, Complex.bcfZeroExtend_of_mem p.val hz,
        Complex.bcfZeroExtend_of_mem q.val hz]; rfl]
  exact sectorCalc_sub hA hωθ hθ (Complex.mem_hInftyZeroIdeal_iff.mp hp) p.property.continuousOn
    (Complex.mem_hInftyZeroIdeal_iff.mp hq) q.property.continuousOn

private lemma sectorCalc_hInfty_smul (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    (a : ℂ) (p : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (a • p).val) =
      a • A.sectorCalc ω θ (Complex.bcfZeroExtend p.val) := by
  rw [sectorCalc_congr hA.nonneg hωθ fun z hz ↦ Complex.bcfZeroExtend_smul_of_mem a p hz,
    sectorCalc_smul]

private lemma sectorCalc_hInfty_mul_resolvent [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∉ Complex.closedSector θ)
    {p : Complex.HInftyBanachAlg (Complex.openSector θ)} (hp : p ∈ Complex.HInftyZeroIdeal θ) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (p * Complex.sectorResolvent θ hζ).val) =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend p.val)).comp (A.resolvent ζ) := by
  rw [sectorCalc_congr (g := fun z ↦ Complex.bcfZeroExtend p.val z * (ζ - z)⁻¹) hA.nonneg hωθ
    fun z hz ↦ by
      rw [Complex.bcfZeroExtend_mul_of_mem p _ hz,
        Complex.bcfZeroExtend_of_mem (Complex.sectorResolvent θ hζ).val hz,
        Complex.coe_sectorResolvent_apply]]
  exact hA.sectorCalc_mul_resolvent hωθ hθ hζ p.property (Complex.mem_hInftyZeroIdeal_iff.mp hp)

/-- The extended holomorphic functional calculus as a unital $\mathbb{C}$-algebra homomorphism
$u_A : \widetilde{H}^\infty_0(\Sigma_\theta) \to_{\mathrm{Alg}} \mathcal{B}(X)$. -/
noncomputable def extendedSectorCalcAlgHom [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    Complex.extendedHInftySubalg θ hθ →ₐ[ℂ] (X →L[ℂ] X) where
  toFun := A.extendedSectorCalc ω θ hθ
  map_one' := A.extendedSectorCalc_one ω (lt_of_le_of_lt hA.nonneg hωθ) hθ
  map_zero' := by
    rw [A.extendedSectorCalc_eq_of_decomp ω (lt_of_le_of_lt hA.nonneg hωθ) hθ 0 (Ideal.zero_mem _)
      (c := 0) (d := 0) (by simp), bcfZeroExtend_hInfty_zero, sectorCalc_zero]; simp
  map_add' f g := by
    have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
    obtain ⟨f₀, hf₀, c₁, d₁, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.property
    obtain ⟨g₀, hg₀, c₂, d₂, hg_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp g.property
    rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ f hf₀ hf_eq,
      A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ g hg₀ hg_eq,
      A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ (f + g) (Ideal.add_mem _ hf₀ hg₀)
        (c := c₁ + c₂) (d := d₁ + d₂)
        (by change f.val + g.val = _; rw [hf_eq, hg_eq, add_smul, add_smul]; abel),
      hA.sectorCalc_hInfty_add hωθ hθ.le hf₀ hg₀, add_smul, add_smul]; abel
  commutes' a := by
    rw [A.extendedSectorCalc_eq_of_decomp ω (lt_of_le_of_lt hA.nonneg hωθ) hθ _
      (Ideal.zero_mem _) (c := a) (d := 0) (by simp [Algebra.algebraMap_eq_smul_one]),
      bcfZeroExtend_hInfty_zero, sectorCalc_zero, zero_add, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one]; rfl
  map_mul' f g := by
    have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
    obtain ⟨f₀, hf₀, c₁, d₁, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.property
    obtain ⟨g₀, hg₀, c₂, d₂, hg_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp g.property
    set R₁ := Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ)
    set φ := Complex.sectorRegularizer θ hθ
    have hsm : ∀ (a : ℂ) {p : Complex.HInftyBanachAlg (Complex.openSector θ)},
        p ∈ Complex.HInftyZeroIdeal θ → a • p ∈ Complex.HInftyZeroIdeal θ :=
      fun _ _ hp ↦ by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hp
    have h1 := Ideal.mul_mem_right g₀ _ hf₀; have h2 := hsm c₂ hf₀
    have h3 := hsm d₂ (Ideal.mul_mem_right R₁ _ hf₀); have h4 := hsm c₁ hg₀
    have h5 := hsm d₁ (Ideal.mul_mem_left _ R₁ hg₀)
    have h6 := hsm (d₁ * d₂) (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)
    have h12 := Ideal.add_mem _ h1 h2; have h13 := Ideal.add_mem _ h12 h3
    have h14 := Ideal.add_mem _ h13 h4; have h15 := Ideal.add_mem _ h14 h5
    set h₀ := f₀ * g₀ + c₂ • f₀ + d₂ • (f₀ * R₁) + c₁ • g₀ + d₁ • (R₁ * g₀) - (d₁ * d₂) • φ
    have hfg_eq : (f * g).val = h₀ + (c₁ * c₂) • 1 + (c₁ * d₂ + d₁ * c₂ - d₁ * d₂) • R₁ := by
      change f.val * g.val = _; rw [hf_eq, hg_eq]; dsimp only [h₀]
      calc (f₀ + c₁ • 1 + d₁ • R₁) * (g₀ + c₂ • 1 + d₂ • R₁)
          = f₀ * g₀ + c₂ • f₀ + d₂ • (f₀ * R₁) + c₁ • g₀ + d₁ • (R₁ * g₀) +
              (c₁ * c₂) • (1 : Complex.HInftyBanachAlg (Complex.openSector θ)) +
              (c₁ * d₂ + d₁ * c₂) • R₁ + (d₁ * d₂) • (R₁ * R₁) := by
            simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_smul, add_smul, mul_comm c₂, mul_comm d₂]; abel
        _ = _ := by
          rw [Complex.sectorResolvent_neg_one_sq hθ, smul_sub, _root_.smul_neg, sub_smul]
          abel
    have hRm : A.sectorCalc ω θ (Complex.bcfZeroExtend (R₁ * g₀).val) =
        (A.resolvent (-1)).comp (A.sectorCalc ω θ (Complex.bcfZeroExtend g₀.val)) := by
      rw [mul_comm R₁ g₀, hA.sectorCalc_hInfty_mul_resolvent hωθ hθ.le _ hg₀,
        hA.sectorCalc_comm_resolvent hωθ hθ.le (neg_one_mem_resolventSet hA) g₀.property
          (Complex.mem_hInftyZeroIdeal_iff.mp hg₀)]
    rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ f hf₀ hf_eq,
      A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ g hg₀ hg_eq,
      A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ (f * g) (Ideal.sub_mem _ h15 h6) hfg_eq,
      hA.sectorCalc_hInfty_sub hωθ hθ.le h15 h6, hA.sectorCalc_hInfty_add hωθ hθ.le h14 h5,
      hA.sectorCalc_hInfty_add hωθ hθ.le h13 h4, hA.sectorCalc_hInfty_add hωθ hθ.le h12 h3,
      hA.sectorCalc_hInfty_add hωθ hθ.le h1 h2, hA.sectorCalc_mul hωθ hθ.le hf₀ hg₀,
      hA.sectorCalc_hInfty_smul hωθ, hA.sectorCalc_hInfty_smul hωθ, hA.sectorCalc_hInfty_smul hωθ,
      hA.sectorCalc_hInfty_smul hωθ, hA.sectorCalc_hInfty_smul hωθ,
      hA.sectorCalc_hInfty_mul_resolvent hωθ hθ.le _ hf₀, hRm,
      hA.sectorCalc_sectorRegularizer hωθ hθ, ContinuousLinearMap.mul_def]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id, smul_add, smul_sub, _root_.smul_neg, smul_smul, add_smul,
      sub_smul, mul_comm c₂, mul_comm d₂]; abel

@[simp, grind =]
lemma coe_extendedSectorCalcAlgHom_apply [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (f : Complex.extendedHInftySubalg θ hθ) :
    hA.extendedSectorCalcAlgHom hωθ hθ f = A.extendedSectorCalc ω θ hθ f := by rfl

/-- For every $\zeta \notin \overline{\Sigma}_\theta$, the extended calculus evaluates
$R_\zeta(z) = (\zeta - z)^{-1}$ to the operator resolvent $R(\zeta, A)$. -/
theorem extendedSectorCalc_sectorResolvent [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) {ζ : ℂ} (hζ : ζ ∉ Complex.closedSector θ) :
    A.extendedSectorCalc ω θ hθ
      ⟨Complex.sectorResolvent θ hζ, Complex.sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩ =
      A.resolvent ζ := by
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ (h ▸ Complex.zero_mem_closedSector θ)
  have hζ_res := hA.mem_resolventSet fun h ↦ hζ (Complex.closedSector_mono hωθ.le h)
  set φ := Complex.sectorRegularizer θ hθ
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  set f₀ := (((ζ + 1) / ζ) • ((ζ + 1) • Complex.sectorResolvent θ hζ - 1)) * φ
  rw [A.extendedSectorCalc_eq_of_decomp ω (lt_of_le_of_lt hA.nonneg hωθ) hθ _
    (Ideal.mul_mem_left _ _ hφ) (Complex.sectorResolvent_decomp hθ hζ), zero_smul, add_zero]
  change A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.val) + (-ζ⁻¹) • A.resolvent (-1) = A.resolvent ζ
  rw [show f₀ = ((ζ + 1) / ζ) • ((ζ + 1) • (φ * Complex.sectorResolvent θ hζ) - φ) by
      dsimp only [f₀]; rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, mul_comm φ],
    hA.sectorCalc_hInfty_smul hωθ,
    hA.sectorCalc_hInfty_sub hωθ hθ.le
      (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hφ)) hφ,
    hA.sectorCalc_hInfty_smul hωθ, hA.sectorCalc_hInfty_mul_resolvent hωθ hθ.le hζ hφ,
    hA.sectorCalc_sectorRegularizer hωθ hθ]
  set R₁ := A.resolvent (-1); set Rζ := A.resolvent ζ
  have hid : (ζ + 1) • (R₁.comp Rζ) = R₁ - Rζ := by
    have h := resolvent_sub_resolvent (neg_one_mem_resolventSet hA) hζ_res
    rw [show ζ - (-1 : ℂ) = ζ + 1 by ring] at h; exact h.symm
  have hinner : (ζ + 1) • ((-R₁ - R₁.comp R₁).comp Rζ) - (-R₁ - R₁.comp R₁) = Rζ + R₁.comp Rζ := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      smul_sub, _root_.smul_neg, hid, ← ContinuousLinearMap.comp_smul, hid,
      ContinuousLinearMap.comp_sub]
    abel
  rw [hinner, show (ζ + 1) / ζ = ζ⁻¹ * (ζ + 1) by ring, ← smul_smul, smul_add, hid, smul_add,
    smul_sub, smul_smul, show ζ⁻¹ * (ζ + 1) = 1 + ζ⁻¹ by field_simp [hζ0], add_smul,
    one_smul, _root_.neg_smul]; abel

/-- **Equivalence with continuity of the extended calculus**: $A$ admits a bounded
$H^\infty(\Sigma_\theta)$ functional calculus if and only if
$u_A : \widetilde{H}^\infty_0(\Sigma_\theta) \to \mathcal{B}(X)$ is continuous. -/
theorem hasBoundedHInftyCalculus_iff_extended [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.HasBoundedHInftyCalculus ω θ ↔ Continuous (hA.extendedSectorCalcAlgHom hωθ hθ) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  refine ⟨fun h ↦ ?_, fun hcont ↦ ?_⟩
  · obtain ⟨K, hK, hbound⟩ := h.exists_bound
    set R₁ := Complex.sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ)
    set C : ℝ := K * (2 + 2 * ‖R₁‖) + ‖ContinuousLinearMap.id ℂ X‖ + 2 * ‖A.resolvent (-1)‖
    refine ((hA.extendedSectorCalcAlgHom hωθ hθ).toLinearMap.mkContinuous C fun f ↦ ?_).continuous
    obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp f.property
    obtain ⟨hc_le, hd_le, hf₀_le⟩ :=
      Complex.norm_components_le_of_extendedHInftySubalg hθ0 hθ hf₀ hf_eq
    change ‖A.extendedSectorCalc ω θ hθ f‖ ≤ C * ‖f.val‖
    rw [A.extendedSectorCalc_eq_of_decomp ω hθ0 hθ f hf₀ hf_eq]
    have h1 := norm_add_le
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.val) + c • ContinuousLinearMap.id ℂ X)
      (d • A.resolvent (-1))
    have h2 := norm_add_le (A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.val))
      (c • ContinuousLinearMap.id ℂ X)
    rw [norm_smul] at h1 h2
    have hb0 : ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f₀.val)‖ ≤ K * (2 + 2 * ‖R₁‖) * ‖f.val‖ :=
      (hbound f₀ hf₀).trans ((mul_le_mul_of_nonneg_left hf₀_le hK.le).trans_eq (by ring))
    have hb1 : ‖c‖ * ‖ContinuousLinearMap.id ℂ X‖ ≤ ‖ContinuousLinearMap.id ℂ X‖ * ‖f.val‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
    have hb2 : ‖d‖ * ‖A.resolvent (-1)‖ ≤ 2 * ‖A.resolvent (-1)‖ * ‖f.val‖ :=
      (mul_le_mul_of_nonneg_right hd_le (norm_nonneg (A.resolvent (-1)))).trans_eq (by ring)
    linarith
  · obtain ⟨C, hC, hbound⟩ :=
      SemilinearMapClass.bound_of_continuous (hA.extendedSectorCalcAlgHom hωθ hθ).toLinearMap hcont
    rw [hasBoundedHInftyCalculus_iff]
    refine ⟨hA, hωθ, hθ, C, hC, fun f hf ↦ ?_⟩
    have h := hbound ⟨f, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ hf⟩
    change ‖A.extendedSectorCalc ω θ hθ ⟨f, _⟩‖ ≤ C * ‖f‖ at h
    rwa [A.extendedSectorCalc_of_mem_hInftyZeroIdeal ω hθ0 hθ hf] at h

end IsSectorialOfAngle

end ExtendedCalculus

/-! ### Reflexive Banach-space antidual duality -/

section AntidualDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable abbrev antidualRayOp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : Y →ₗ.[ℂ] Y) (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) : Y →L[ℂ] Y :=
  (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
    B.resolvent (Complex.sectorRay γ t)

private lemma dunfordSectorIntegral_eq_antidualRayOp {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (B : Y →ₗ.[ℂ] Y) (γ : ℝ) (f : ℂ → ℂ) :
    B.dunfordSectorIntegral γ f = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∫ t in Set.Ioi (0 : ℝ), antidualRayOp B (-γ) f t - antidualRayOp B γ f t := by
  simp only [LinearPMap.dunfordSectorIntegral_def, antidualRayOp, Complex.ofReal_neg, neg_mul]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- **Antidual duality for the Dunford–Riesz calculus**: for every complex Banach space $X$,
sectorial operator $A$ of angle $\omega$, and $f \in H^\infty_0(\Sigma_\theta)$
($\omega < \theta \le \pi$), the antidual adjoint satisfies $f^\#(A^*) = f(A)^*$ on
`X →L⋆[ℂ] ℂ`, where $f^\#(z) = \overline{f(\bar z)}$. -/
theorem sectorCalc_antidualAdjoint [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    (A.antidualAdjoint hA.dense_domain).sectorCalc ω θ
        (Complex.bcfZeroExtend (Complex.hInftyConjReflect θ f).val) =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f.val)).antidualAdjoint := by
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hi1 : IntegrableOn (antidualRayOp A (-γ) (Complex.bcfZeroExtend f.val)) (Set.Ioi 0) :=
    hA.integrableOn_dunfordRay (γ := -γ) (by rwa [abs_neg, abs_of_pos hγ0])
      (by rwa [abs_neg, abs_of_pos hγ0]) hθ (Complex.mem_hInftyZeroIdeal_iff.mp hf)
      f.property.continuousOn
  have hi2 : IntegrableOn (antidualRayOp A γ (Complex.bcfZeroExtend f.val)) (Set.Ioi 0) :=
    hA.integrableOn_dunfordRay (γ := γ) (by rwa [abs_of_pos hγ0])
      (by rwa [abs_of_pos hγ0]) hθ (Complex.mem_hInftyZeroIdeal_iff.mp hf)
      f.property.continuousOn
  have hint : IntegrableOn (fun t : ℝ ↦ antidualRayOp A (-γ) (Complex.bcfZeroExtend f.val) t -
      antidualRayOp A γ (Complex.bcfZeroExtend f.val) t) (Set.Ioi 0) := hi1.sub hi2
  let adjR : (X →L[ℂ] X) →L[ℝ] ((X →L⋆[ℂ] ℂ) →L[ℂ] (X →L⋆[ℂ] ℂ)) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.antidualAdjoint
        map_add' := fun T S ↦ ContinuousLinearMap.antidualAdjoint_add T S
        map_smul' := fun r T ↦ by
          change ((r : ℂ) • T).antidualAdjoint = (r : ℂ) • T.antidualAdjoint
          rw [ContinuousLinearMap.antidualAdjoint_smul, Complex.conj_ofReal] }
      1
      fun T ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ContinuousLinearMap.norm_antidualAdjoint, one_mul]
  have hconj_ray : ∀ α t : ℝ, starRingEnd ℂ (Complex.sectorRay α t) = Complex.sectorRay (-α) t :=
    fun α t ↦ by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
  have hconj_rayOp : ∀ α : ℝ, |α| = γ → ∀ t ∈ Set.Ioi (0 : ℝ),
      (antidualRayOp A α (Complex.bcfZeroExtend f.val) t).antidualAdjoint =
        antidualRayOp (A.antidualAdjoint hA.dense_domain) (-α)
          (Complex.bcfZeroExtend (Complex.hInftyConjReflect θ f).val) t :=
    fun α hα t ht ↦ by
      have hres_α := hA.mem_resolventSet
        (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))
      dsimp only [antidualRayOp]
      rw [ContinuousLinearMap.antidualAdjoint_smul, map_mul,
        ← antidualAdjoint_resolvent_eq hA.dense_domain hres_α, hconj_ray α t,
        Complex.bcfZeroExtend_of_mem f.val (Complex.sectorRay_mem_openSector ht (by rwa [hα])),
        Complex.bcfZeroExtend_of_mem (Complex.hInftyConjReflect θ f).val
          (Complex.sectorRay_mem_openSector ht (by rwa [abs_neg, hα])),
        Complex.coe_hInftyConjReflect_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1; congr 1
      · congr 1; congr 1; exact Subtype.ext (by simpa only [neg_neg] using (hconj_ray (-α) t).symm)
      · congr 1; push_cast; ring
  rw [sectorCalc_def, sectorCalc_def, dunfordSectorIntegral_eq_antidualRayOp,
    dunfordSectorIntegral_eq_antidualRayOp, ContinuousLinearMap.antidualAdjoint_smul,
    show starRingEnd ℂ (2 * Real.pi * Complex.I : ℂ)⁻¹ = -(2 * Real.pi * Complex.I : ℂ)⁻¹ by
      rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, inv_neg], _root_.neg_smul, ← _root_.smul_neg]
  congr 1
  change _ = -(adjR (∫ t in Set.Ioi (0 : ℝ),
    antidualRayOp A (-γ) (Complex.bcfZeroExtend f.val) t -
      antidualRayOp A γ (Complex.bcfZeroExtend f.val) t))
  rw [← adjR.integral_comp_comm hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change _ = -((antidualRayOp A (-γ) _ t - antidualRayOp A γ _ t).antidualAdjoint)
  rw [ContinuousLinearMap.antidualAdjoint_sub,
    hconj_rayOp (-γ) (by rw [abs_neg, abs_of_pos hγ0]) t ht,
    hconj_rayOp γ (abs_of_pos hγ0) t ht, neg_neg, neg_sub]

/-- **Reflexive antidual duality for bounded $H^\infty$-calculus**: if $A$ admits a bounded
$H^\infty(\Sigma_\theta)$ functional calculus on a reflexive complex Banach space $X$, then so
does its antidual adjoint $A^*$ on `X →L⋆[ℂ] ℂ`. -/
theorem hasBoundedHInftyCalculus_antidualAdjoint (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) :
    (A.antidualAdjoint hA.dense_domain).HasBoundedHInftyCalculus ω θ := by
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  rw [hasBoundedHInftyCalculus_iff]
  refine ⟨hA.antidualAdjoint href, h.angle_lt, h.lt_pi, K, hK, fun g hg ↦ ?_⟩
  let f := Complex.hInftyConjReflect θ g
  have hf : f ∈ Complex.HInftyZeroIdeal θ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hg
  conv_lhs => rw [← Complex.hInftyConjReflect_involutive θ g]
  rw [hA.sectorCalc_antidualAdjoint h.angle_lt h.lt_pi.le hf,
    ContinuousLinearMap.norm_antidualAdjoint]
  exact (hbound f hf).trans_eq (by rw [Complex.norm_hInftyConjReflect])

/-- On a reflexive complex Banach space $X$, a sectorial operator $A$ of angle $\omega$ admits a
bounded $H^\infty(\Sigma_\theta)$ functional calculus if and only if its antidual adjoint $A^*$
on `X →L⋆[ℂ] ℂ` does. -/
theorem hasBoundedHInftyCalculus_antidualAdjoint_iff (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {θ : ℝ} :
    (A.antidualAdjoint hA.dense_domain).HasBoundedHInftyCalculus ω θ ↔
      A.HasBoundedHInftyCalculus ω θ := by
  refine ⟨fun h ↦ ?_, hA.hasBoundedHInftyCalculus_antidualAdjoint href⟩
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  rw [hasBoundedHInftyCalculus_iff]
  refine ⟨hA, h.angle_lt, h.lt_pi, K, hK, fun f hf ↦ ?_⟩
  let g := Complex.hInftyConjReflect θ f
  have hg : g ∈ Complex.HInftyZeroIdeal θ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hf
  rw [← ContinuousLinearMap.norm_antidualAdjoint,
    ← hA.sectorCalc_antidualAdjoint h.angle_lt h.lt_pi.le hf]
  exact (hbound g hg).trans_eq (by rw [Complex.norm_hInftyConjReflect])

end IsSectorialOfAngle

end AntidualDuality

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Separation witness: for every $0 < \theta < \pi$, the unit $1$ belongs to
$\widetilde{H}^\infty_0(\Sigma_\theta)$ but not to the decaying ideal
$H^\infty_0(\Sigma_\theta)$. -/
theorem one_mem_extendedHInftySubalg_and_notMem_hInftyZeroIdeal {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    (1 : Complex.HInftyBanachAlg (Complex.openSector θ)) ∈ Complex.extendedHInftySubalg θ hθ ∧
      (1 : Complex.HInftyBanachAlg (Complex.openSector θ)) ∉ Complex.HInftyZeroIdeal θ := by
  refine ⟨(Complex.extendedHInftySubalg θ hθ).one_mem, fun h1 ↦ ?_⟩
  have hlim := Complex.extendedHInftySubalg_decomp_unique hθ0 hθ h1 (Ideal.zero_mem _)
    (c₁ := 0) (d₁ := 0) (c₂ := 1) (d₂ := 0) (by simp)
  exact zero_ne_one hlim.2.1

/-- Positive witness: the extended functional calculus of `diagOneTwoPMap` on $\mathbb{C}^2$ is
continuous for every $0 < \theta < \pi$. -/
theorem continuous_extendedSectorCalcAlgHom_diagOneTwoPMap {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    Continuous (isSectorialOfAngle_diagOneTwoPMap.extendedSectorCalcAlgHom hθ0 hθ) :=
  (isSectorialOfAngle_diagOneTwoPMap.hasBoundedHInftyCalculus_iff_extended hθ0 hθ).mp
    (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ)

/-- Positive witness: the antidual adjoint of `diagOneTwoPMap` on $\mathbb{C}^2$ admits a bounded
$H^\infty(\Sigma_\theta)$ functional calculus for every $0 < \theta < \pi$. -/
theorem hasBoundedHInftyCalculus_antidualAdjoint_diagOneTwoPMap {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    (diagOneTwoPMap.antidualAdjoint
      isSectorialOfAngle_diagOneTwoPMap.dense_domain).HasBoundedHInftyCalculus 0 θ :=
  isSectorialOfAngle_diagOneTwoPMap.hasBoundedHInftyCalculus_antidualAdjoint
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (hasBoundedHInftyCalculus_diagOneTwoPMap hθ0 hθ)

/-- Negative witness: on any nontrivial reflexive complex Banach space `X`, whenever
`negIdPMap X` is closed and densely defined, its antidual adjoint fails to admit a bounded
$H^\infty(\Sigma_\theta)$ functional calculus for all $\omega, \theta$. -/
theorem not_hasBoundedHInftyCalculus_antidualAdjoint_negIdPMap (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (hAd : Dense ((negIdPMap X).domain : Set X)) (hAc : (negIdPMap X).IsClosed)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (ω θ : ℝ) :
    ¬ ((negIdPMap X).antidualAdjoint hAd).HasBoundedHInftyCalculus ω θ :=
  fun h ↦ not_isSectorialOfAngle_antidualAdjoint_negIdPMap X hAd hAc href ω h.isSectorialOfAngle

end Witnesses

end LinearPMap
