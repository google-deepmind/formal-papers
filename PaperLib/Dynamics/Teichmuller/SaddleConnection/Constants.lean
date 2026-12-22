module

public import PaperLib.Dynamics.Teichmuller.SaddleConnection.Measure
public import PaperLib.Dynamics.Teichmuller.SiegelVeech.Formula

import PaperLib.Dynamics.Teichmuller.LatticeCounting
import PaperLib.Dynamics.Teichmuller.PlanarLattice.CountingBounds

/-!
# Exact Cusp Tail, Siegel–Veech Constants, and Quadratic Counting Asymptotics on $\mathcal{H}_1(0)$

Building on `PaperLib.Dynamics.Teichmuller.SaddleConnection.Measure` and
`PaperLib.Dynamics.Teichmuller.SiegelVeech.Formula`, we identify the holonomy systole along
`Dynamics.unitTorusConeProj`, prove the exact thin-part cusp tail
$\nu_0(\{\ell_{\min} \le \varepsilon\}) = \frac{3}{\pi}\varepsilon^2$ for
$\varepsilon \in (0, 1)$, establish $L^1(\nu_0)$ integrability of the reciprocal systole and ball
counts, prove that `Dynamics.unitTorusAllHolonomy` and `Dynamics.unitTorusPrimHolonomy` are
$\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy configurations, and compute the exact
Siegel–Veech constants $c_{\mathcal{S}_{\mathrm{all}}}(\nu_0) = 1$ and
$c_{\mathcal{S}_{\mathrm{prim}}}(\nu_0) = 6 / \pi^2$ together with pointwise quadratic counting
asymptotics on every point of $\mathcal{H}_1(0)$.

## Main declarations

- `Dynamics.holonomySystole_unitTorusAllHolonomy_coneProj`,
  `Dynamics.exists_reduced_rep_unitAreaTorusStratum`,
  `Dynamics.holonomySystole_unitTorusAllHolonomy_le_iff`.
- `Dynamics.torusMasurVeechProb_systole_le`, `Dynamics.torusMasurVeechProb_exists_norm_le`,
  `Dynamics.integrable_inv_holonomySystole_unitTorusAllHolonomy`,
  `Dynamics.holonomyBallCount_unitTorusAllHolonomy_le`.
- `Dynamics.isEquivariantHolonomyConfig_unitTorusAllHolonomy`,
  `Dynamics.isEquivariantHolonomyConfig_unitTorusPrimHolonomy`.
- `Dynamics.tendsto_holonomyBallCount_unitTorusAllHolonomy_div_pi_sq`,
  `Dynamics.tendsto_holonomyBallCount_unitTorusPrimHolonomy_div_pi_sq`,
  `Dynamics.siegelVeechConst_unitTorusAllHolonomy`,
  `Dynamics.siegelVeechConst_unitTorusPrimHolonomy`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set UpperHalfPlane
open scoped Dynamics ENNReal MatrixGroups Topology

namespace Dynamics

/-! ### Section 1: Exact cusp tail, $L^1$ reciprocal-systole bound, and equivariant configs -/

section CuspTailAndEquivariantConfig

private theorem planarBasisDet_sl2ColVec_ne_zero (g : SL(2, ℝ)) :
    planarBasisDet (sl2ColVec₀ g) (sl2ColVec₁ g) ≠ 0 := by
  rw [planarBasisDet_sl2ColVec]; exact one_ne_zero

private theorem continuous_sl2ColVec_lattice (p : ℤ × ℤ) :
    Continuous (fun g : SL(2, ℝ) ↦ planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p) := by
  have hcol0 : Continuous sl2ColVec₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
      have h : (fun g : SL(2, ℝ) ↦ (sl2ColVec₀ g).ofLp i) = fun g ↦ g.val i 0 :=
        funext fun g ↦ sl2ColVec₀_apply g i
      exact h ▸ (continuous_apply_apply i (0 : Fin 2)).comp continuous_subtypeVal
  have hcol1 : Continuous sl2ColVec₁ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
      have h : (fun g : SL(2, ℝ) ↦ (sl2ColVec₁ g).ofLp i) = fun g ↦ g.val i 1 :=
        funext fun g ↦ sl2ColVec₁_apply g i
      exact h ▸ (continuous_apply_apply i (1 : Fin 2)).comp continuous_subtypeVal
  have hfun : (fun g : SL(2, ℝ) ↦ planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p) =
      fun g ↦ (p.1 : ℝ) • sl2ColVec₀ g + (p.2 : ℝ) • sl2ColVec₁ g :=
    funext fun g ↦ planarLatticeVec_def _ _ _
  rw [hfun]
  exact ((continuous_const : Continuous fun _ : SL(2, ℝ) ↦ (p.1 : ℝ)).smul hcol0).add
    ((continuous_const : Continuous fun _ : SL(2, ℝ) ↦ (p.2 : ℝ)).smul hcol1)

private theorem norm_toLp_re_im (w : ℂ) : ‖WithLp.toLp 2 ![w.re, w.im]‖ = ‖w‖ := by
  have hsq : ‖WithLp.toLp 2 ![w.re, w.im]‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ![w.re, w.im]), norm_nonneg w]

/-- For every positively oriented period pair `z ∈ torusPeriodDomain`, the holonomy systole of
`unitTorusConeProj z` equals `torusNormalizedSystole z`. -/
theorem holonomySystole_unitTorusAllHolonomy_coneProj {z : ℂ × ℂ} (hz : z ∈ torusPeriodDomain) :
    holonomySystole unitTorusAllHolonomy (unitTorusConeProj z) = torusNormalizedSystole z := by
  have hs_pos : 0 < (Real.sqrt (torusPeriodArea z))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mem_torusPeriodDomain_iff.mp hz))
  have hdet_ne := planarBasisDet_sl2ColVec_ne_zero (torusNormalizeSL2 z)
  have hnorm_p : ∀ p : ℤ × ℤ,
      ‖planarLatticeVec (sl2ColVec₀ (torusNormalizeSL2 z)) (sl2ColVec₁ (torusNormalizeSL2 z)) p‖ =
        (Real.sqrt (torusPeriodArea z))⁻¹ * ‖(p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2‖ := fun p ↦ by
    rw [planarLatticeVec_def, sl2ColVec₀_torusNormalizeSL2 hz, sl2ColVec₁_torusNormalizeSL2 hz,
      smul_comm (p.1 : ℝ), smul_comm (p.2 : ℝ), ← smul_add, norm_smul,
      Real.norm_of_nonneg hs_pos.le]
    congr 1
    rw [← norm_toLp_re_im ((p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2)]
    congr 1; ext i; fin_cases i <;>
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hset : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) ''
        unitTorusAllHolonomy (unitTorusConeProj z) =
      ((Real.sqrt (torusPeriodArea z))⁻¹ * ·) ''
        ((fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2‖) '' {p : ℤ × ℤ | p ≠ (0, 0)}) := by
    ext r
    simp only [unitTorusConeProj_def, unitTorusAllHolonomy_mk, mem_image, mem_planarLatticeAll_iff,
      mem_planarLatticeSet_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨⟨p, rfl⟩, hv0⟩, hr⟩ ↦
        ⟨‖(p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2‖,
          ⟨p, fun hp ↦ hv0 (hp ▸ planarLatticeVec_zero_zero _ _), rfl⟩, (hnorm_p p).symm.trans hr⟩,
      fun ⟨_, ⟨p, hp0, rfl⟩, hr⟩ ↦
        ⟨planarLatticeVec (sl2ColVec₀ (torusNormalizeSL2 z)) (sl2ColVec₁ (torusNormalizeSL2 z)) p,
          ⟨⟨p, rfl⟩, (planarLatticeVec_eq_zero_iff hdet_ne).not.mpr hp0⟩, (hnorm_p p).trans hr⟩⟩
  rw [holonomySystole_def, hset, torusNormalizedSystole_def, torusHolonomySystole_def]
  exact Real.sInf_smul_of_nonneg hs_pos.le _

/-- Every point `x : UnitAreaTorusStratum` admits a reduced representative `g : SL(2, ℝ)` whose
first column realizes the holonomy systole `‖sl2ColVec₀ g‖ = holonomySystole unitTorusAllHolonomy x`
and satisfies the sharp hexagonal upper bound `≤ (4 / 3) ^ (1 / 4)`. -/
theorem exists_reduced_rep_unitAreaTorusStratum (x : UnitAreaTorusStratum) :
    ∃ g : SL(2, ℝ), QuotientGroup.mk g = x ∧
      ‖sl2ColVec₀ g‖ = holonomySystole unitTorusAllHolonomy x ∧
      0 < holonomySystole unitTorusAllHolonomy x ∧
      holonomySystole unitTorusAllHolonomy x ≤ (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨z, hz_fd, hz_proj⟩ := exists_mem_torusUnitConeFundDomain_unitTorusConeProj_eq x
  have hz_dom : z ∈ torusPeriodDomain :=
    mem_torusPeriodDomain_iff.mpr
      (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain hz_fd)).1
  obtain ⟨⟨r, θ, τ⟩, ⟨hr, _, hτ, _⟩, hz_eq⟩ :=
    (torusUnitConeFundDomain_def ▸ hz_fd :
      z ∈ (fun p : ℝ × ℝ × ℍ ↦ torusModularParam p.1 p.2.1 p.2.2) '' torusUnitConeParamSet)
  dsimp only at hr hτ
  have hsys_eq : holonomySystole unitTorusAllHolonomy x = (Real.sqrt τ.im)⁻¹ := by
    rw [← hz_proj, holonomySystole_unitTorusAllHolonomy_coneProj hz_dom, ← hz_eq,
      torusNormalizedSystole_torusModularParam hr θ hτ]
  refine ⟨torusNormalizeSL2 z, by rw [← unitTorusConeProj_def, hz_proj], ?_,
    hsys_eq ▸ inv_pos.mpr (Real.sqrt_pos.mpr τ.im_pos), ?_⟩
  · rw [sl2ColVec₀_torusNormalizeSL2 hz_dom, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hsys_eq]
    rw [norm_toLp_re_im, ← hz_eq, torusModularParam_fst, torusPeriodArea_torusModularParam,
      norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
  · rw [← hz_proj, holonomySystole_unitTorusAllHolonomy_coneProj hz_dom, ← hz_eq]
    exact torusNormalizedSystole_torusModularParam_le hr θ hτ

/-- The holonomy systole of `Dynamics.unitTorusAllHolonomy` is attained by a vector in the lattice,
hence `holonomySystole unitTorusAllHolonomy x ≤ ε ↔ ∃ v ∈ unitTorusAllHolonomy x, ‖v‖ ≤ ε`. -/
theorem holonomySystole_unitTorusAllHolonomy_le_iff (x : UnitAreaTorusStratum) (ε : ℝ) :
    holonomySystole unitTorusAllHolonomy x ≤ ε ↔ ∃ v ∈ unitTorusAllHolonomy x, ‖v‖ ≤ ε := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, hv, hvn⟩ ↦ (holonomySystole_le_norm hv).trans hvn⟩
  obtain ⟨g, rfl, hcol, -, -⟩ := exists_reduced_rep_unitAreaTorusStratum x
  exact ⟨sl2ColVec₀ g,
    by rw [unitTorusAllHolonomy_mk]
       exact fst_mem_planarLatticeAll (planarBasisDet_sl2ColVec_ne_zero g),
    hcol.le.trans hle⟩

private theorem mem_unitTorusAllHolonomy_mk_iff (g : SL(2, ℝ)) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ unitTorusAllHolonomy (QuotientGroup.mk g) ↔
      ∃ p : ℤ × ℤ, p ≠ (0, 0) ∧ planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p = v := by
  rw [unitTorusAllHolonomy_mk, mem_planarLatticeAll_iff, mem_planarLatticeSet_iff]
  exact ⟨fun ⟨⟨p, hpv⟩, hv0⟩ ↦ ⟨p, fun hp ↦ hv0 (hpv ▸ hp ▸ planarLatticeVec_zero_zero _ _), hpv⟩,
    fun ⟨p, hp0, hpv⟩ ↦ ⟨⟨p, hpv⟩, hpv ▸
      (planarLatticeVec_eq_zero_iff (planarBasisDet_sl2ColVec_ne_zero g)).not.mpr hp0⟩⟩

private theorem measurable_holonomySystole_unitTorusAllHolonomy :
    Measurable (holonomySystole unitTorusAllHolonomy) := by
  rw [measurable_from_unitAreaTorusStratum_iff]
  let _ : MeasurableSpace (SL(2, ℝ)) := Subtype.instMeasurableSpace
  have _ : BorelSpace (SL(2, ℝ)) :=
    inferInstanceAs (BorelSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})
  have hfun : (holonomySystole unitTorusAllHolonomy ∘ QuotientGroup.mk) =
      fun g : SL(2, ℝ) ↦ ⨅ p : {p : ℤ × ℤ // p ≠ (0, 0)},
        ‖planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p.val‖ := by
    ext g; simp only [Function.comp_apply, holonomySystole_def]
    rw [show (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) '' unitTorusAllHolonomy (QuotientGroup.mk g) =
        Set.range (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
          ‖planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p.val‖) by
      ext r; simp only [mem_image, mem_unitTorusAllHolonomy_mk_iff, mem_range, Subtype.exists]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hr⟩ ↦ ⟨p, hp, hr⟩, fun ⟨p, hp, hr⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, hr⟩⟩,
      sInf_range]
  rw [hfun]
  exact Measurable.iInf fun p ↦ (continuous_sl2ColVec_lattice p.val).norm.measurable

/-- **Exact thin-part cusp tail on $\mathcal{H}_1(0)$**: for every $\varepsilon \in (0, 1)$,
$\nu_0(\{x \in \mathcal{H}_1(0) \mid \ell_{\min}(x) \le \varepsilon\}) =
\frac{3}{\pi}\varepsilon^2$. -/
theorem torusMasurVeechProb_systole_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    torusMasurVeechProb {x : UnitAreaTorusStratum | holonomySystole unitTorusAllHolonomy x ≤ ε} =
      ENNReal.ofReal (3 / Real.pi * ε ^ 2) := by
  rw [torusMasurVeechProb_apply
    (measurableSet_le measurable_holonomySystole_unitTorusAllHolonomy measurable_const)]
  have hset : unitTorusConeProj ⁻¹'
        {x : UnitAreaTorusStratum | holonomySystole unitTorusAllHolonomy x ≤ ε} ∩
        torusUnitConeFundDomain =
      torusCuspCone ε := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_torusCuspCone_iff]
    exact ⟨fun ⟨hle, hfd⟩ ↦ ⟨hfd, by
        have hdom : z ∈ torusPeriodDomain := mem_torusPeriodDomain_iff.mpr
          (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain hfd)).1
        rwa [holonomySystole_unitTorusAllHolonomy_coneProj hdom] at hle⟩,
      fun ⟨hfd, hle⟩ ↦ ⟨by
        have hdom : z ∈ torusPeriodDomain := mem_torusPeriodDomain_iff.mpr
          (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain hfd)).1
        rwa [holonomySystole_unitTorusAllHolonomy_coneProj hdom], hfd⟩⟩
  rw [hset, volume_torusCuspCone hε, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Exact thin-part cusp measure for the existence of a short holonomy vector on $\mathcal{H}_1(0)$:
for every $\varepsilon \in (0, 1)$,
$\nu_0(\{x \mid \exists v \in \mathcal{S}_{\mathrm{all}}(x),\; \|v\|_2 \le \varepsilon\}) =
\frac{3}{\pi}\varepsilon^2$. -/
theorem torusMasurVeechProb_exists_norm_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    torusMasurVeechProb {x : UnitAreaTorusStratum | ∃ v ∈ unitTorusAllHolonomy x, ‖v‖ ≤ ε} =
      ENNReal.ofReal (3 / Real.pi * ε ^ 2) := by
  rw [show {x : UnitAreaTorusStratum | ∃ v ∈ unitTorusAllHolonomy x, ‖v‖ ≤ ε} =
      {x : UnitAreaTorusStratum | holonomySystole unitTorusAllHolonomy x ≤ ε} by
    ext x; exact (holonomySystole_unitTorusAllHolonomy_le_iff x ε).symm,
    torusMasurVeechProb_systole_le hε]

/-- Reciprocal holonomy systole $\ell_{\min}^{-1}$ belongs to $L^1(\mathcal{H}_1(0), \nu_0)$. -/
theorem integrable_inv_holonomySystole_unitTorusAllHolonomy :
    Integrable (fun x : UnitAreaTorusStratum ↦ (holonomySystole unitTorusAllHolonomy x)⁻¹)
      torusMasurVeechProb := by
  let δ : UnitAreaTorusStratum → ℝ := holonomySystole unitTorusAllHolonomy
  have hδ_meas : Measurable δ := measurable_holonomySystole_unitTorusAllHolonomy
  have hδ_pos : ∀ x, 0 < δ x := fun x ↦
    (exists_reduced_rep_unitAreaTorusStratum x).choose_spec.2.2.1
  let A₀ : Set UnitAreaTorusStratum := {x | (1 / 2 : ℝ) < δ x}
  let A : ℕ → Set UnitAreaTorusStratum :=
    fun k ↦ {x | ((2 : ℝ) ^ (k + 2))⁻¹ < δ x ∧ δ x ≤ ((2 : ℝ) ^ (k + 1))⁻¹}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_lt measurable_const hδ_meas
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_lt measurable_const hδ_meas).inter (measurableSet_le hδ_meas measurable_const)
  have hpw : ∀ x : UnitAreaTorusStratum,
      ENNReal.ofReal (δ x)⁻¹ ≤
        A₀.indicator (fun _ ↦ (2 : ℝ≥0∞)) x +
          ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2))) x := fun x ↦ by
    by_cases hx0 : (1 / 2 : ℝ) < δ x
    · have hle : (δ x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (hδ_pos x)]; linarith
      calc ENNReal.ofReal (δ x)⁻¹
          ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hle
        _ = A₀.indicator (fun _ ↦ (2 : ℝ≥0∞)) x := by rw [indicator_of_mem hx0]; norm_num
        _ ≤ _ := le_self_add
    · push Not at hx0
      obtain ⟨N, hN⟩ := exists_nat_gt (δ x)⁻¹
      have hex : ∃ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ < δ x := by
        refine ⟨N, (inv_lt_comm₀ (by positivity) (hδ_pos x)).mpr (hN.trans_le ?_)⟩
        have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      classical
      let m := Nat.find hex
      have hm_lt : ((2 : ℝ) ^ (m + 1))⁻¹ < δ x := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0] at hm_lt; norm_num at hm_lt; linarith
      let k := m - 1
      have hk_gt : ((2 : ℝ) ^ (k + 2))⁻¹ < δ x := by rwa [show k + 2 = m + 1 by omega]
      have hx_mem : x ∈ A k :=
        ⟨hk_gt, by by_contra! hlt; exact Nat.find_min hex (show k < m by omega) hlt⟩
      have hinv_le : (δ x)⁻¹ ≤ (2 : ℝ) ^ (k + 2) :=
        ((inv_lt_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2)) (hδ_pos x)).mp hk_gt).le
      calc ENNReal.ofReal (δ x)⁻¹
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) := ENNReal.ofReal_le_ofReal hinv_le
        _ = (A k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2))) x :=
            (indicator_of_mem hx_mem (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)))).symm
        _ ≤ ∑' j : ℕ, (A j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 2))) x :=
            le_tsum (fun j ↦ (A j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (j + 2))) x) k
        _ ≤ _ := le_add_self
  have hlint_lt : ∫⁻ x, ENNReal.ofReal (δ x)⁻¹ ∂torusMasurVeechProb < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono hpw) ?_
    rw [lintegral_add_left (measurable_const.indicator hA₀_meas),
      lintegral_indicator hA₀_meas, setLIntegral_const,
      lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _), ?_⟩
    have hterm : ∀ k : ℕ,
        ∫⁻ x, (A k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (k + 2))) x ∂torusMasurVeechProb ≤
          ENNReal.ofReal (3 / Real.pi) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
      rw [lintegral_indicator (hA_meas k), setLIntegral_const]
      have hε : ((2 : ℝ) ^ (k + 1))⁻¹ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, inv_lt_one_iff₀.mpr (Or.inr ?_)⟩
        rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
      have hsub : A k ⊆ {x | δ x ≤ ((2 : ℝ) ^ (k + 1))⁻¹} := fun _ hx ↦ hx.2
      calc ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) * torusMasurVeechProb (A k)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) *
              torusMasurVeechProb {x | δ x ≤ ((2 : ℝ) ^ (k + 1))⁻¹} :=
            mul_le_mul_right (measure_mono hsub) _
        _ = ENNReal.ofReal (3 / Real.pi * ((2 : ℝ)⁻¹) ^ k) := by
            rw [torusMasurVeechProb_systole_le hε, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [pow_succ, pow_succ, inv_pow, inv_pow]
            field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0), Real.pi_ne_zero]
        _ = ENNReal.ofReal (3 / Real.pi) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)))
  exact (integrable_toReal_of_lintegral_ne_top
    (ENNReal.measurable_ofReal.comp hδ_meas.inv).aemeasurable hlint_lt.ne).congr
    (Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (inv_nonneg.mpr (hδ_pos x).le))

/-- Pointwise quadratic upper bound on `holonomyBallCount unitTorusAllHolonomy x R` for every
`x : UnitAreaTorusStratum` and every `R ≥ 1`. -/
theorem holonomyBallCount_unitTorusAllHolonomy_le (x : UnitAreaTorusStratum) {R : ℝ} (hR : 1 ≤ R) :
    (holonomyBallCount unitTorusAllHolonomy x R : ℝ) ≤
      (4 + 2 * (4 / 3 : ℝ) ^ (1 / 4 : ℝ) + 2 * (holonomySystole unitTorusAllHolonomy x)⁻¹) *
        R ^ 2 := by
  obtain ⟨g, rfl, hcol, _, hle⟩ := exists_reduced_rep_unitAreaTorusStratum x
  have hdet : |planarBasisDet (sl2ColVec₀ g) (sl2ColVec₁ g)| = 1 := by
    rw [planarBasisDet_sl2ColVec, abs_one]
  have hbound := ncard_planarLatticeAll_inter_closedBall_le hdet hR
  rw [holonomyBallCount_def, unitTorusAllHolonomy_mk]
  rw [hcol, div_eq_mul_inv] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R))

private theorem measurable_siegelVeechENNReal_of_pred
    {S : UnitAreaTorusStratum → Set (EuclideanSpace ℝ (Fin 2))}
    {P : ℤ × ℤ → Prop}
    (hS : ∀ (g : SL(2, ℝ)) (v : EuclideanSpace ℝ (Fin 2)),
      v ∈ S (QuotientGroup.mk g) ↔
        ∃ p : ℤ × ℤ, P p ∧ planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p = v)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    Measurable (fun x : UnitAreaTorusStratum ↦
      ∑' v : S x, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) := by
  rw [measurable_from_unitAreaTorusStratum_iff]
  let _ : MeasurableSpace (SL(2, ℝ)) := Subtype.instMeasurableSpace
  have _ : BorelSpace (SL(2, ℝ)) :=
    inferInstanceAs (BorelSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})
  have hfun : (fun g : SL(2, ℝ) ↦
        ∑' v : S (QuotientGroup.mk g), B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) =
      fun g : SL(2, ℝ) ↦
        ∑' p : {p : ℤ × ℤ // P p},
          B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
            (planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p.val) := by
    ext g
    let e : {p : ℤ × ℤ // P p} ≃ ↑(S (QuotientGroup.mk g)) :=
      Equiv.ofBijective
        (fun p ↦ ⟨planarLatticeVec (sl2ColVec₀ g) (sl2ColVec₁ g) p.val,
          (hS g _).mpr ⟨p.val, p.property, rfl⟩⟩)
        ⟨fun p₁ p₂ hp ↦ Subtype.ext <|
            planarLatticeVec_injective (planarBasisDet_sl2ColVec_ne_zero g)
              (congrArg Subtype.val hp),
         fun ⟨v, hv⟩ ↦ by obtain ⟨p, hp, rfl⟩ := (hS g v).mp hv; exact ⟨⟨p, hp⟩, rfl⟩⟩
    exact (Equiv.tsum_eq e _).symm
  change Measurable (fun g : SL(2, ℝ) ↦
    ∑' v : S (QuotientGroup.mk g), B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val)
  rw [hfun]
  exact Measurable.tsum fun p ↦
    (measurable_const.indicator hB).comp (continuous_sl2ColVec_lattice p.val).measurable

private theorem measurable_ballCount_of_siegelVeechENNReal
    {S : UnitAreaTorusStratum → Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : ∀ x R, (S x ∩ Metric.closedBall 0 R).Finite)
    (hmeas : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet B →
      Measurable (fun x : UnitAreaTorusStratum ↦
        ∑' v : S x, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val))
    (R : ℝ) :
    Measurable (fun x : UnitAreaTorusStratum ↦ ((S x ∩ Metric.closedBall 0 R).ncard : ℝ)) := by
  classical
  have hfun : (fun x : UnitAreaTorusStratum ↦ ((S x ∩ Metric.closedBall 0 R).ncard : ℝ)) =
      fun x ↦ (∑' v : S x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val).toReal := by
    ext x
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    let e : ↑{v : S x | v.val ∈ B} ≃ ↑(S x ∩ B) :=
      ⟨fun v ↦ ⟨v.val.val, v.val.property, v.property⟩, fun v ↦ ⟨⟨v.val, v.property.1⟩,
          v.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcongr : (∑' v : S x, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) =
        ∑' v : S x, ({w : S x | w.val ∈ B}).indicator (fun _ : S x ↦ (1 : ℝ≥0∞)) v :=
      tsum_congr fun v ↦ by
        by_cases hv : v.val ∈ B
        · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ {w : S x | w.val ∈ B} from hv)]; rfl
        · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ {w : S x | w.val ∈ B} from hv)]
    rw [hcongr, (tsum_subtype (s := {w : S x | w.val ∈ B}) (f := fun _ : S x ↦ (1 : ℝ≥0∞))).symm,
      Equiv.tsum_eq e (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_set_one, ← (hfin x R).cast_ncard_eq,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [hfun]
  exact ENNReal.measurable_toReal.comp (hmeas measurableSet_closedBall)

/-- `Dynamics.unitTorusAllHolonomy` is an $\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy
configuration on `(UnitAreaTorusStratum, torusMasurVeechProb)`. -/
theorem isEquivariantHolonomyConfig_unitTorusAllHolonomy :
    IsEquivariantHolonomyConfig unitTorusAllHolonomy torusMasurVeechProb := by
  rw [isEquivariantHolonomyConfig_iff]
  have hmeas_sv : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet B →
      Measurable (fun x : UnitAreaTorusStratum ↦
        ∑' v : unitTorusAllHolonomy x, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) :=
    fun hB ↦ measurable_siegelVeechENNReal_of_pred mem_unitTorusAllHolonomy_mk_iff hB
  refine ⟨zero_notMem_unitTorusAllHolonomy, countable_unitTorusAllHolonomy,
    unitTorusAllHolonomy_smul, fun _ hB _ ↦ hmeas_sv hB,
    fun R _ ↦ Eventually.of_forall fun x ↦ finite_unitTorusAllHolonomy_inter_closedBall x R,
    fun R _ ↦ ?_⟩
  let R₁ : ℝ := max R 1
  have hbound_int : Integrable
      (fun x : UnitAreaTorusStratum ↦
        (4 + 2 * (4 / 3 : ℝ) ^ (1 / 4 : ℝ) +
          2 * (holonomySystole unitTorusAllHolonomy x)⁻¹) * R₁ ^ 2)
      torusMasurVeechProb :=
    ((integrable_const _).add
      (integrable_inv_holonomySystole_unitTorusAllHolonomy.const_mul 2)).mul_const (R₁ ^ 2)
  refine hbound_int.mono'
    (measurable_ballCount_of_siegelVeechENNReal finite_unitTorusAllHolonomy_inter_closedBall
      hmeas_sv R).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hmono : (unitTorusAllHolonomy x ∩ Metric.closedBall 0 R).ncard ≤
      holonomyBallCount unitTorusAllHolonomy x R₁ := by
    rw [holonomyBallCount_def]
    exact Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (le_max_left R 1)))
      (finite_unitTorusAllHolonomy_inter_closedBall x R₁)
  exact (Nat.cast_le.mpr hmono).trans
    (holonomyBallCount_unitTorusAllHolonomy_le x (le_max_right R 1))

/-- `Dynamics.unitTorusPrimHolonomy` is an $\mathrm{SL}_2(\mathbb{R})$-equivariant holonomy
configuration on `(UnitAreaTorusStratum, torusMasurVeechProb)`. -/
theorem isEquivariantHolonomyConfig_unitTorusPrimHolonomy :
    IsEquivariantHolonomyConfig unitTorusPrimHolonomy torusMasurVeechProb := by
  rw [isEquivariantHolonomyConfig_iff]
  have hmeas_sv : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet B →
      Measurable (fun x : UnitAreaTorusStratum ↦
        ∑' v : unitTorusPrimHolonomy x, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) v.val) :=
    fun hB ↦ measurable_siegelVeechENNReal_of_pred (P := fun p : ℤ × ℤ ↦ Int.gcd p.1 p.2 = 1)
      (fun g v ↦ by rw [unitTorusPrimHolonomy_mk]; exact mem_planarLatticePrim_iff) hB
  refine ⟨zero_notMem_unitTorusPrimHolonomy, countable_unitTorusPrimHolonomy,
    unitTorusPrimHolonomy_smul, fun _ hB _ ↦ hmeas_sv hB,
    fun R _ ↦ Eventually.of_forall fun x ↦ finite_unitTorusPrimHolonomy_inter_closedBall x R,
    fun R hR ↦ ?_⟩
  refine (isEquivariantHolonomyConfig_unitTorusAllHolonomy.integrable_holonomyBallCount hR).mono'
    (measurable_ballCount_of_siegelVeechENNReal finite_unitTorusPrimHolonomy_inter_closedBall
      hmeas_sv R).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), holonomyBallCount_def]
  exact Nat.cast_le.mpr <| Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (unitTorusPrimHolonomy_subset_unitTorusAllHolonomy x))
    (finite_unitTorusAllHolonomy_inter_closedBall x R)

end CuspTailAndEquivariantConfig

/-! ### Section 2: Exact Siegel–Veech constants and pointwise quadratic counting asymptotics -/

section SiegelVeechConstantsAndAsymptotics

/-- **Pointwise quadratic counting asymptotics for all nonzero saddle-connection holonomies** on
`Dynamics.UnitAreaTorusStratum`: for every $x \in \mathcal{H}_1(0)$,
$N_{\mathcal{S}_{\mathrm{all}}}(x, R) / (\pi R^2) \to 1$ as $R \to +\infty$. -/
theorem tendsto_holonomyBallCount_unitTorusAllHolonomy_div_pi_sq (x : UnitAreaTorusStratum) :
    Tendsto (fun R : ℝ ↦
      (holonomyBallCount unitTorusAllHolonomy x R : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 1) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    simpa only [holonomyBallCount_def, unitTorusAllHolonomy_mk] using
      tendsto_ncard_planarLatticeAll_div_pi_sq_of_det_eq_one (planarBasisDet_sl2ColVec g)

/-- **Pointwise quadratic counting asymptotics for primitive saddle-connection holonomies** on
`Dynamics.UnitAreaTorusStratum`: for every $x \in \mathcal{H}_1(0)$,
$N_{\mathcal{S}_{\mathrm{prim}}}(x, R) / (\pi R^2) \to 6 / \pi^2$ as $R \to +\infty$. -/
theorem tendsto_holonomyBallCount_unitTorusPrimHolonomy_div_pi_sq (x : UnitAreaTorusStratum) :
    Tendsto (fun R : ℝ ↦
      (holonomyBallCount unitTorusPrimHolonomy x R : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    simpa only [holonomyBallCount_def, unitTorusPrimHolonomy_mk] using
      tendsto_ncard_planarLatticePrim_div_pi_sq_of_det_eq_one (planarBasisDet_sl2ColVec g)

/-- **Exact Siegel–Veech constant for all nonzero torus holonomies**:
$c_{\mathcal{S}_{\mathrm{all}}}(\nu_0) = 1$. -/
theorem siegelVeechConst_unitTorusAllHolonomy :
    siegelVeechConst unitTorusAllHolonomy torusMasurVeechProb = 1 := by
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_ge1 : ∀ n : ℕ, 1 ≤ R n := fun n ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ lt_of_lt_of_le zero_lt_one (hR_ge1 n)
  let F : ℕ → UnitAreaTorusStratum → ℝ := fun n x ↦
    (holonomyBallCount unitTorusAllHolonomy x (R n) : ℝ) / (Real.pi * (R n) ^ 2)
  let bound : UnitAreaTorusStratum → ℝ := fun x ↦
    (4 + 2 * (4 / 3 : ℝ) ^ (1 / 4 : ℝ) + 2 * (holonomySystole unitTorusAllHolonomy x)⁻¹) / Real.pi
  have hbound_int : Integrable bound torusMasurVeechProb :=
    ((integrable_const _).add
      (integrable_inv_holonomySystole_unitTorusAllHolonomy.const_mul 2)).div_const Real.pi
  have hlim_int : Tendsto (fun n ↦ ∫ x, F n x ∂torusMasurVeechProb) atTop
      (𝓝 (∫ _ : UnitAreaTorusStratum, (1 : ℝ) ∂torusMasurVeechProb)) :=
    tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ((isEquivariantHolonomyConfig_unitTorusAllHolonomy.integrable_holonomyBallCount
      (hR_pos n)).div_const (Real.pi * (R n) ^ 2)).aestronglyMeasurable)
    hbound_int
    (fun n ↦ Eventually.of_forall fun x ↦ by
      have hden_pos : 0 < Real.pi * (R n) ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (hR_pos n))
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
      calc (holonomyBallCount unitTorusAllHolonomy x (R n) : ℝ) / (Real.pi * (R n) ^ 2)
          ≤ ((4 + 2 * (4 / 3 : ℝ) ^ (1 / 4 : ℝ) +
                2 * (holonomySystole unitTorusAllHolonomy x)⁻¹) * (R n) ^ 2) /
              (Real.pi * (R n) ^ 2) :=
            div_le_div_of_nonneg_right (holonomyBallCount_unitTorusAllHolonomy_le x (hR_ge1 n))
              hden_pos.le
        _ = bound x := by dsimp only [bound]; field_simp [(hR_pos n).ne', Real.pi_ne_zero])
    (Eventually.of_forall fun x ↦
      (tendsto_holonomyBallCount_unitTorusAllHolonomy_div_pi_sq x).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hconst_int : ∀ n : ℕ,
      ∫ x, F n x ∂torusMasurVeechProb =
        siegelVeechConst unitTorusAllHolonomy torusMasurVeechProb := fun n ↦ by
    dsimp only [F]
    rw [integral_div, integral_holonomyBallCount isEquivariantHolonomyConfig_unitTorusAllHolonomy
      measurePreserving_smul_torusMasurVeechProb (hR_pos n)]
    field_simp [(hR_pos n).ne', Real.pi_ne_zero]
  simp_rw [hconst_int] at hlim_int
  rw [show ∫ _ : UnitAreaTorusStratum, (1 : ℝ) ∂torusMasurVeechProb = 1 by
    rw [integral_const, smul_eq_mul, mul_one, probReal_univ]] at hlim_int
  exact tendsto_nhds_unique tendsto_const_nhds hlim_int

/-- **Exact Siegel–Veech constant for primitive torus holonomies**:
$c_{\mathcal{S}_{\mathrm{prim}}}(\nu_0) = 6 / \pi^2$. -/
theorem siegelVeechConst_unitTorusPrimHolonomy :
    siegelVeechConst unitTorusPrimHolonomy torusMasurVeechProb = 6 / Real.pi ^ 2 := by
  let ε : ℝ := 1 / 2
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  let E : Set UnitAreaTorusStratum := {x | holonomySystole unitTorusAllHolonomy x ≤ ε}
  have hpw : (fun x : UnitAreaTorusStratum ↦ (holonomyBallCount unitTorusPrimHolonomy x ε : ℝ)) =
      E.indicator (fun _ ↦ (2 : ℝ)) := by
    classical
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hdet : |planarBasisDet (sl2ColVec₀ g) (sl2ColVec₁ g)| = 1 := by
        rw [planarBasisDet_sl2ColVec, abs_one]
      have hcard := ncard_planarLatticePrim_inter_closedBall_of_lt_one hdet hε0 hε1
      have hiff : (QuotientGroup.mk g : UnitAreaTorusStratum) ∈ E ↔
          ∃ w ∈ planarLatticeAll (sl2ColVec₀ g) (sl2ColVec₁ g), ‖w‖ ≤ ε := by
        simpa only [E, mem_ofPred_eq, unitTorusAllHolonomy_mk] using
          holonomySystole_unitTorusAllHolonomy_le_iff (QuotientGroup.mk g) ε
      rw [holonomyBallCount_def, unitTorusPrimHolonomy_mk, hcard]
      by_cases hxE : (QuotientGroup.mk g : UnitAreaTorusStratum) ∈ E
      · rw [indicator_of_mem hxE, ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp hxE) hn]; norm_num
      · rw [indicator_of_notMem hxE, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hxE]; norm_num
  have hint_sv := integral_holonomyBallCount isEquivariantHolonomyConfig_unitTorusPrimHolonomy
    measurePreserving_smul_torusMasurVeechProb hε0
  rw [hpw, integral_indicator_const _
      (measurableSet_le measurable_holonomySystole_unitTorusAllHolonomy measurable_const),
    smul_eq_mul, Measure.real, torusMasurVeechProb_systole_le ⟨hε0, hε1⟩,
    ENNReal.toReal_ofReal (by positivity)] at hint_sv
  apply mul_left_cancel₀ Real.pi_ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 2 hε0.ne')
  calc Real.pi * siegelVeechConst unitTorusPrimHolonomy torusMasurVeechProb * ε ^ 2
      = 3 / Real.pi * ε ^ 2 * 2 := hint_sv.symm
    _ = Real.pi * (6 / Real.pi ^ 2) * ε ^ 2 := by field_simp [Real.pi_ne_zero]; ring

end SiegelVeechConstantsAndAsymptotics

end Dynamics
