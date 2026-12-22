module

public import PaperLib.Analysis.Complex.BohrRadius.Basic

/-!
# Shifted Discs, the Evdoridis--Ponnusamy--Rasila Bound, and the Shifted-Disc Bohr Radius

Complex-analytic theory for the asymmetric shifted-disc domains
$\Omega_{\gamma} = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| < 1 / (1 - \gamma)\}$
($\gamma \in [0, 1)$) containing the open unit disc: conformal parametrizations and pullbacks,
shifted-disc Möbius extremals, the sharp Evdoridis--Ponnusamy--Rasila Taylor coefficient inequality
$|a_n(f)| \le (1 - |f(0)|^2) / (1 + \gamma)$, and the Fournier--Ruscheweyh theorem establishing
that the Bohr radius of $\Omega_{\gamma}$ equals $(1 + \gamma) / (3 + \gamma)$.

## Main definitions

- `PaperLib.Complex.shiftedDisc`: the shifted open disc $\Omega_{\gamma}$ with center
  $-\gamma / (1 - \gamma)$ and radius $1 / (1 - \gamma)$.
- `PaperLib.Complex.shiftedDiscAffine`, `PaperLib.Complex.shiftedDiscParam`,
  `PaperLib.Complex.shiftedDiscPullback`: the affine normalization
  $G_{\gamma}(z) = (1 - \gamma) z + \gamma$, the origin-fixing conformal parametrization
  $w_{\gamma}(u) = (1 + \gamma) u / (1 + \gamma u)$, and the pullback map
  $u_{\gamma}(z) = z / (1 + \gamma - \gamma z)$.
- `PaperLib.Complex.shiftedDiscMoebius`: the shifted-disc Möbius extremal family
  $f_{\gamma, a}(z) = \psi_a(G_{\gamma}(z))$ together with its Taylor series and coefficient norms.

## Main results

- `PaperLib.Complex.IsBoundedAnalyticOn.norm_taylorCoeffZero_le_div_one_add`,
  `PaperLib.Complex.norm_taylorCoeffZero_shiftedDiscMoebius_one`: the sharp
  Evdoridis--Ponnusamy--Rasila coefficient bound $|a_n(f)| \le (1 - |f(0)|^2) / (1 + \gamma)$ for
  $f \in \mathcal{B}(\Omega_\gamma)$.
- `PaperLib.Complex.IsBoundedAnalyticOn.majorantSeries_le_one_of_shiftedDisc`,
  `PaperLib.Complex.exists_isBoundedAnalyticOn_shiftedDisc_one_lt_majorantSeries`,
  `PaperLib.Complex.bohrRadius_shiftedDisc`: the Fournier--Ruscheweyh shifted-disc Bohr radius
  theorem $R_{\Omega_{\gamma}} = (1 + \gamma) / (3 + \gamma)$.

## References

- S. Evdoridis, S. Ponnusamy, and A. Rasila, *Improved Bohr's Inequality for Shifted Disks*,
  Results Math. **76** (2021), 14, DOI `10.1007/s00025-020-01325-x`.
- H. Bohr, *A Theorem Concerning Power Series*, Proc. London Math. Soc. (2) **13** (1914), 1–5,
  DOI `10.1112/plms/s2-13.1.1`.
- V. I. Paulsen, G. Popescu, and D. Singh, *On Bohr's Inequality*, Proc. London Math. Soc. (3)
  **85** (2002), 493–512, DOI `10.1112/s0024611502013692`.
- A. Defant, D. García, M. Maestre, and P. Sevilla-Peris, *Dirichlet Series and Holomorphic
  Functions in High Dimensions*, Cambridge University Press, 2019, DOI `10.1017/9781108691611`.
- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007, DOI `10.1007/0-387-49763-3`.
* Vasudevarao Allu, Nirupam Ghosh, *Bohr type inequality for {C}es\'{a}ro and {B}ernardi
  integral operator on simply connected domain*, arXiv:2106.10735 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace PaperLib.Complex

open _root_.Complex

/-! ### Shifted-disc domains, biholomorphisms, and extremal Möbius maps -/

/-- The shifted open disc
$\Omega_{\gamma} = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| < 1 / (1 - \gamma)\}$ of real
parameter `γ`. -/
noncomputable def shiftedDisc (γ : ℝ) : Set ℂ :=
  Metric.ball (-(((γ / (1 - γ) : ℝ) : ℂ))) (1 / (1 - γ))

/-- Definitional formula for `PaperLib.Complex.shiftedDisc`. -/
theorem shiftedDisc_def (γ : ℝ) :
    shiftedDisc γ = Metric.ball (-(((γ / (1 - γ) : ℝ) : ℂ))) (1 / (1 - γ)) := by
  rfl

/-- Membership characterization for `PaperLib.Complex.shiftedDisc γ` in terms of complex norm. -/
@[simp, grind =]
theorem mem_shiftedDisc_iff {γ : ℝ} {z : ℂ} :
    z ∈ shiftedDisc γ ↔ ‖z + ((γ / (1 - γ) : ℝ) : ℂ)‖ < 1 / (1 - γ) := by
  rw [shiftedDisc_def, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]

/-- The affine normalization $G_{\gamma}(z) = (1 - \gamma) z + \gamma$ mapping `shiftedDisc γ` onto
the open unit disc when `γ < 1`. -/
noncomputable def shiftedDiscAffine (γ : ℝ) (z : ℂ) : ℂ :=
  ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)

/-- Definitional formula for `PaperLib.Complex.shiftedDiscAffine`. -/
theorem shiftedDiscAffine_def (γ : ℝ) :
    shiftedDiscAffine γ = fun z ↦ ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.shiftedDiscAffine`. -/
@[simp, grind =]
theorem shiftedDiscAffine_apply (γ : ℝ) (z : ℂ) :
    shiftedDiscAffine γ z = ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) := by
  rfl

/-- The origin-fixing Möbius parametrization $w_{\gamma}(u) = (1 + \gamma) u / (1 + \gamma u)$ of
`shiftedDisc γ` from `Metric.ball (0 : ℂ) 1`. -/
noncomputable def shiftedDiscParam (γ : ℝ) (u : ℂ) : ℂ :=
  ((1 + γ : ℝ) : ℂ) * u / (1 + (γ : ℂ) * u)

/-- Definitional formula for `PaperLib.Complex.shiftedDiscParam`. -/
theorem shiftedDiscParam_def (γ : ℝ) :
    shiftedDiscParam γ = fun u ↦ ((1 + γ : ℝ) : ℂ) * u / (1 + (γ : ℂ) * u) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.shiftedDiscParam`. -/
@[simp, grind =]
theorem shiftedDiscParam_apply (γ : ℝ) (u : ℂ) :
    shiftedDiscParam γ u = ((1 + γ : ℝ) : ℂ) * u / (1 + (γ : ℂ) * u) := by
  rfl

/-- `PaperLib.Complex.shiftedDiscParam γ` fixes the origin. -/
@[simp high]
theorem shiftedDiscParam_zero (γ : ℝ) : shiftedDiscParam γ 0 = 0 := by
  simp [shiftedDiscParam_apply]

/-- The pullback map $u_{\gamma}(z) = z / (1 + \gamma - \gamma z)$ inverting
`PaperLib.Complex.shiftedDiscParam γ`. -/
noncomputable def shiftedDiscPullback (γ : ℝ) (z : ℂ) : ℂ :=
  z / ((1 + γ : ℂ) - (γ : ℂ) * z)

/-- Definitional formula for `PaperLib.Complex.shiftedDiscPullback`. -/
theorem shiftedDiscPullback_def (γ : ℝ) :
    shiftedDiscPullback γ = fun z ↦ z / ((1 + γ : ℂ) - (γ : ℂ) * z) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.shiftedDiscPullback`. -/
@[simp, grind =]
theorem shiftedDiscPullback_apply (γ : ℝ) (z : ℂ) :
    shiftedDiscPullback γ z = z / ((1 + γ : ℂ) - (γ : ℂ) * z) := by
  rfl

/-- `PaperLib.Complex.shiftedDiscPullback γ` fixes the origin. -/
@[simp high]
theorem shiftedDiscPullback_zero (γ : ℝ) : shiftedDiscPullback γ 0 = 0 := by
  simp [shiftedDiscPullback_apply]

/-- The shifted-disc Möbius extremal function $f_{\gamma, a}(z) = \psi_a(G_{\gamma}(z))$. -/
noncomputable def shiftedDiscMoebius (γ a : ℝ) (z : ℂ) : ℂ :=
  unitDiscMoebiusReal a (shiftedDiscAffine γ z)

/-- Definitional formula for `PaperLib.Complex.shiftedDiscMoebius`. -/
theorem shiftedDiscMoebius_def (γ a : ℝ) :
    shiftedDiscMoebius γ a = fun z ↦ unitDiscMoebiusReal a (shiftedDiscAffine γ z) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Complex.shiftedDiscMoebius`. -/
@[simp, grind =]
theorem shiftedDiscMoebius_apply (γ a : ℝ) (z : ℂ) :
    shiftedDiscMoebius γ a z = unitDiscMoebiusReal a (shiftedDiscAffine γ z) := by
  rfl

/-- Explicit rational-function formula for `PaperLib.Complex.shiftedDiscMoebius`:
$f_{\gamma, a}(z) = ((a - \gamma) - (1 - \gamma) z) / ((1 - a\gamma) - a(1 - \gamma) z)$. -/
theorem shiftedDiscMoebius_eq (γ a : ℝ) (z : ℂ) :
    shiftedDiscMoebius γ a z =
      (((a - γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * z) /
        (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z) := by
  rw [shiftedDiscMoebius_apply, unitDiscMoebiusReal_apply, shiftedDiscAffine_apply]
  congr 1 <;> push_cast <;> ring

/-! ### Geometry, biholomorphisms, and Taylor coefficients on `shiftedDisc γ` -/

/-- At `γ = 0`, `PaperLib.Complex.shiftedDisc 0` coincides with the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem shiftedDisc_zero : shiftedDisc 0 = Metric.ball (0 : ℂ) 1 := by
  rw [shiftedDisc_def]
  norm_num

/-- `PaperLib.Complex.shiftedDisc γ` is an open subset of `ℂ`. -/
theorem isOpen_shiftedDisc (γ : ℝ) : IsOpen (shiftedDisc γ) := by
  rw [shiftedDisc_def]
  exact Metric.isOpen_ball

/-- `PaperLib.Complex.shiftedDisc γ` is convex over `ℝ`. -/
theorem convex_shiftedDisc (γ : ℝ) : Convex ℝ (shiftedDisc γ) := by
  rw [shiftedDisc_def]
  exact convex_ball _ _

/-- For `γ < 1`, `PaperLib.Complex.shiftedDisc γ` is a connected subset of `ℂ`. -/
theorem isConnected_shiftedDisc {γ : ℝ} (hγ : γ < 1) : IsConnected (shiftedDisc γ) := by
  refine ⟨?_, (convex_shiftedDisc γ).isPreconnected⟩
  rw [shiftedDisc_def, Metric.nonempty_ball]
  exact one_div_pos.mpr (sub_pos.mpr hγ)

/-- For `γ ∈ [0, 1)`, a point `z : ℂ` lies in `PaperLib.Complex.shiftedDisc γ` if and only if
`‖shiftedDiscAffine γ z‖ < 1`. -/
theorem mem_shiftedDisc_iff_norm_lt_one {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} :
    z ∈ shiftedDisc γ ↔ ‖shiftedDiscAffine γ z‖ < 1 := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1mγ_c : (1 : ℂ) - (γ : ℂ) ≠ 0 := by exact_mod_cast h1mγ.ne'
  have hfac : shiftedDiscAffine γ z =
      ((1 - γ : ℝ) : ℂ) * (z + ((γ / (1 - γ) : ℝ) : ℂ)) := by
    rw [shiftedDiscAffine_apply]
    push_cast
    field_simp [h1mγ_c]
  rw [mem_shiftedDisc_iff, hfac, norm_mul, norm_real, Real.norm_of_nonneg h1mγ.le]
  exact lt_div_iff₀' h1mγ

/-- For `γ ∈ [0, 1)`, the open unit disc `Metric.ball (0 : ℂ) 1` is contained in
`PaperLib.Complex.shiftedDisc γ`. -/
theorem ball_subset_shiftedDisc {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Metric.ball (0 : ℂ) 1 ⊆ shiftedDisc γ := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [mem_shiftedDisc_iff_norm_lt_one hγ, shiftedDiscAffine_apply]
  calc ‖((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)‖
      ≤ ‖((1 - γ : ℝ) : ℂ) * z‖ + ‖(γ : ℂ)‖ := norm_add_le _ _
    _ = (1 - γ) * ‖z‖ + γ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg h1mγ.le, norm_real, Real.norm_of_nonneg hγ.1]
    _ < (1 - γ) * 1 + γ := by gcongr
    _ = 1 := by ring

/-- For `γ ∈ [0, 1)`, the origin `0` belongs to `PaperLib.Complex.shiftedDisc γ`. -/
theorem zero_mem_shiftedDisc {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    (0 : ℂ) ∈ shiftedDisc γ :=
  ball_subset_shiftedDisc hγ (mem_ball_self one_pos)

/-- `PaperLib.Complex.shiftedDiscAffine γ` is complex differentiable on any set `s : Set ℂ`. -/
theorem differentiableOn_shiftedDiscAffine (γ : ℝ) {s : Set ℂ} :
    DifferentiableOn ℂ (shiftedDiscAffine γ) s := by
  rw [shiftedDiscAffine_def]
  exact (differentiableOn_id.const_mul _).add (differentiableOn_const _)

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscAffine γ` maps `PaperLib.Complex.shiftedDisc γ`
into the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_shiftedDiscAffine {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (shiftedDiscAffine γ) (shiftedDisc γ) (Metric.ball 0 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr ((mem_shiftedDisc_iff_norm_lt_one hγ).mp hz)

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscAffine γ` is a bijection from
`PaperLib.Complex.shiftedDisc γ` onto `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_shiftedDiscAffine {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.BijOn (shiftedDiscAffine γ) (shiftedDisc γ) (Metric.ball 0 1) := by
  have h1mγ_c : ((1 - γ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hγ.2).ne'
  let invG : ℂ → ℂ := fun w ↦ (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)
  have hleft : ∀ z : ℂ, invG (shiftedDiscAffine γ z) = z := fun z ↦ by
    dsimp only [invG]
    rw [shiftedDiscAffine_apply, add_sub_cancel_right, mul_div_cancel_left₀ z h1mγ_c]
  have hright : ∀ w : ℂ, shiftedDiscAffine γ (invG w) = w := fun w ↦ by
    dsimp only [invG]
    rw [shiftedDiscAffine_apply, mul_div_cancel₀ _ h1mγ_c, sub_add_cancel]
  refine Set.InvOn.bijOn ⟨fun z _ ↦ hleft z, fun w _ ↦ hright w⟩ (mapsTo_shiftedDiscAffine hγ) ?_
  intro w hw
  rw [mem_shiftedDisc_iff_norm_lt_one hγ, hright w]
  exact mem_ball_zero_iff.mp hw

private lemma one_add_mul_ne_zero_of_mem_ball {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    1 + (γ : ℂ) * u ≠ 0 := by
  intro h0
  have hnorm : ‖(γ : ℂ) * u‖ = 1 := by
    have heq : (γ : ℂ) * u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one]
  have hlt : ‖(γ : ℂ) * u‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hγ.1]
    calc γ * ‖u‖ ≤ γ * 1 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le hγ.1
      _ = γ := mul_one γ
      _ < 1 := hγ.2
  exact hlt.ne hnorm

private lemma shiftedDiscPullback_eq_neg_moebius_comp {γ : ℝ} (hγ : γ < 1) (z : ℂ) :
    shiftedDiscPullback γ z = -unitDiscSymmMoebius (γ : ℂ) (shiftedDiscAffine γ z) := by
  have h1mγ_c : ((1 - γ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hγ).ne'
  rw [shiftedDiscPullback_apply, unitDiscSymmMoebius_apply, shiftedDiscAffine_apply, conj_ofReal]
  have hnum : (γ : ℂ) - (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) = -(((1 - γ : ℝ) : ℂ) * z) := by ring
  have hden : 1 - (γ : ℂ) * (((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)) =
      ((1 - γ : ℝ) : ℂ) * ((1 + γ : ℂ) - (γ : ℂ) * z) := by
    push_cast
    ring
  rw [hnum, hden, neg_div, neg_neg, mul_div_mul_left _ _ h1mγ_c]

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscParam γ` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_shiftedDiscParam {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    DifferentiableOn ℂ (shiftedDiscParam γ) (Metric.ball 0 1) := by
  rw [shiftedDiscParam_def]
  exact (differentiableOn_id.const_mul _).div
    ((differentiableOn_const 1).add (differentiableOn_id.const_mul _))
    fun _ hu ↦ one_add_mul_ne_zero_of_mem_ball hγ hu

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscParam γ` maps `Metric.ball (0 : ℂ) 1` into
`PaperLib.Complex.shiftedDisc γ`. -/
theorem mapsTo_shiftedDiscParam {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (shiftedDiscParam γ) (Metric.ball 0 1) (shiftedDisc γ) := by
  intro u hu
  have hden : 1 + (γ : ℂ) * u ≠ 0 := one_add_mul_ne_zero_of_mem_ball hγ hu
  have hγ_norm : ‖(γ : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg hγ.1]
    exact hγ.2
  have hu_neg : -u ∈ Metric.ball (0 : ℂ) 1 := by simpa using hu
  have hmem := (bijOn_unitDiscSymmMoebius_unitDisc hγ_norm).mapsTo hu_neg
  have heq : shiftedDiscAffine γ (shiftedDiscParam γ u) = unitDiscSymmMoebius (γ : ℂ) (-u) := by
    rw [shiftedDiscAffine_apply, shiftedDiscParam_apply, unitDiscSymmMoebius_apply, conj_ofReal]
    have hden' : 1 - (γ : ℂ) * -u = 1 + (γ : ℂ) * u := by ring
    rw [hden']
    push_cast
    field_simp [hden]
    ring
  rw [mem_shiftedDisc_iff_norm_lt_one hγ, heq]
  exact mem_ball_zero_iff.mp hmem

private lemma mapsTo_shiftedDiscPullback_shiftedDisc {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (shiftedDiscPullback γ) (shiftedDisc γ) (Metric.ball 0 1) := by
  intro z hz
  have hγ_norm : ‖(γ : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg hγ.1]
    exact hγ.2
  have hw := (bijOn_unitDiscSymmMoebius_unitDisc hγ_norm).mapsTo (mapsTo_shiftedDiscAffine hγ hz)
  rw [shiftedDiscPullback_eq_neg_moebius_comp hγ.2 z, mem_ball_zero_iff, norm_neg]
  exact mem_ball_zero_iff.mp hw

private lemma shiftedDiscParam_shiftedDiscPullback_of_mem_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ shiftedDisc γ) :
    shiftedDiscParam γ (shiftedDiscPullback γ z) = z := by
  have h1pγ_c : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [hγ.1] : (1 : ℝ) + γ ≠ 0)
  have hw_neg : -shiftedDiscAffine γ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp (mapsTo_shiftedDiscAffine hγ hz)
  have hprod_ne : 1 - (γ : ℂ) * shiftedDiscAffine γ z ≠ 0 := by
    have h1 := one_add_mul_ne_zero_of_mem_ball hγ hw_neg
    rwa [mul_neg, ← sub_eq_add_neg] at h1
  have hfac : ((1 - γ : ℝ) : ℂ) * ((1 + γ : ℂ) - (γ : ℂ) * z) =
      1 - (γ : ℂ) * shiftedDiscAffine γ z := by
    rw [shiftedDiscAffine_apply]
    push_cast
    ring
  have hden_z : (1 + γ : ℂ) - (γ : ℂ) * z ≠ 0 :=
    fun h0 ↦ hprod_ne (by rw [← hfac, h0, mul_zero])
  have hden_u : 1 + (γ : ℂ) * (z / ((1 + γ : ℂ) - (γ : ℂ) * z)) =
      (1 + (γ : ℂ)) / ((1 + γ : ℂ) - (γ : ℂ) * z) := by
    field_simp [hden_z]
    ring
  rw [shiftedDiscParam_apply, shiftedDiscPullback_apply, hden_u]
  push_cast
  field_simp [hden_z, h1pγ_c]

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscParam γ` is a bijection from
`Metric.ball (0 : ℂ) 1` onto `PaperLib.Complex.shiftedDisc γ`. -/
theorem bijOn_shiftedDiscParam {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.BijOn (shiftedDiscParam γ) (Metric.ball 0 1) (shiftedDisc γ) := by
  have h1pγ_c : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [hγ.1] : (1 : ℝ) + γ ≠ 0)
  refine Set.InvOn.bijOn ⟨fun u hu ↦ ?_, fun z hz ↦
    shiftedDiscParam_shiftedDiscPullback_of_mem_shiftedDisc hγ hz⟩
    (mapsTo_shiftedDiscParam hγ) (mapsTo_shiftedDiscPullback_shiftedDisc hγ)
  have hden : 1 + (γ : ℂ) * u ≠ 0 := one_add_mul_ne_zero_of_mem_ball hγ hu
  have hden₂ : (1 + γ : ℂ) - (γ : ℂ) * (((1 + γ : ℝ) : ℂ) * u / (1 + (γ : ℂ) * u)) =
      (1 + (γ : ℂ)) / (1 + (γ : ℂ) * u) := by
    push_cast
    field_simp [hden]
    ring
  rw [shiftedDiscPullback_apply, shiftedDiscParam_apply, hden₂]
  push_cast
  field_simp [hden, h1pγ_c]

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscPullback γ` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_shiftedDiscPullback {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    DifferentiableOn ℂ (shiftedDiscPullback γ) (Metric.ball 0 1) := by
  have hγ_norm : ‖(γ : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg hγ.1]
    exact hγ.2
  have hd : DifferentiableOn ℂ
      (fun z ↦ -unitDiscSymmMoebius (γ : ℂ) (shiftedDiscAffine γ z)) (shiftedDisc γ) :=
    ((isBoundedAnalyticOn_unitDiscSymmMoebius hγ_norm).differentiableOn.comp
      (differentiableOn_shiftedDiscAffine γ) (mapsTo_shiftedDiscAffine hγ)).neg
  exact (hd.congr fun z _ ↦ shiftedDiscPullback_eq_neg_moebius_comp hγ.2 z).mono
    (ball_subset_shiftedDisc hγ)

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscPullback γ` maps `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem mapsTo_shiftedDiscPullback {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (shiftedDiscPullback γ) (Metric.ball 0 1) (Metric.ball 0 1) :=
  (mapsTo_shiftedDiscPullback_shiftedDisc hγ).mono_left (ball_subset_shiftedDisc hγ)

/-- For `γ ∈ [0, 1)`, `PaperLib.Complex.shiftedDiscPullback γ` is a right inverse to
`PaperLib.Complex.shiftedDiscParam γ` on `Metric.ball (0 : ℂ) 1`. -/
theorem shiftedDiscParam_shiftedDiscPullback {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    shiftedDiscParam γ (shiftedDiscPullback γ z) = z :=
  shiftedDiscParam_shiftedDiscPullback_of_mem_shiftedDisc hγ (ball_subset_shiftedDisc hγ hz)

/-- For `γ ∈ [0, 1)` and `|a| < 1`, `PaperLib.Complex.shiftedDiscMoebius γ a` belongs to
`PaperLib.Complex.IsBoundedAnalyticOn (shiftedDisc γ)`. -/
theorem isBoundedAnalyticOn_shiftedDiscMoebius {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : |a| < 1) :
    IsBoundedAnalyticOn (shiftedDisc γ) (shiftedDiscMoebius γ a) := by
  rw [shiftedDiscMoebius_def]
  exact (isBoundedAnalyticOn_unitDiscMoebiusReal ha).comp_mapsTo
    (differentiableOn_shiftedDiscAffine γ) (mapsTo_shiftedDiscAffine hγ)

private lemma abs_mul_one_sub_lt_one_sub_mul {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : |a| < 1) :
    |a| * (1 - γ) < 1 - a * γ := by
  obtain ⟨ha_gt, ha_lt⟩ := abs_lt.mp ha
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [abs_of_nonneg ha0]
    nlinarith [hγ.1, hγ.2]
  · rw [abs_of_neg ha0]
    have hmul : a * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0.le hγ.1
    nlinarith

/-- Convergent Taylor expansion of `PaperLib.Complex.shiftedDiscMoebius γ a` on
`Metric.ball (0 : ℂ) 1` for `γ ∈ [0, 1)` and `|a| < 1`:
$$f_{\gamma, a}(z) = \frac{a - \gamma}{1 - a\gamma}
  - \sum_{n=1}^{\infty} \frac{(1 - a^2)(1 - \gamma)}{(1 - a\gamma)^2}
    \left(\frac{a(1 - \gamma)}{1 - a\gamma}\right)^{n-1} z^n.$$ -/
theorem hasSum_shiftedDiscMoebius {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (ha : |a| < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
         else -((((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 *
           (a * (1 - γ) / (1 - a * γ)) ^ (n - 1) : ℝ) : ℂ))) * z ^ n)
      (shiftedDiscMoebius γ a z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hlt_den : |a| * (1 - γ) < 1 - a * γ := abs_mul_one_sub_lt_one_sub_mul hγ ha
  have hden_pos : 0 < 1 - a * γ :=
    (mul_nonneg (abs_nonneg a) h1mγ.le).trans_lt hlt_den
  let c : ℝ := a * (1 - γ) / (1 - a * γ)
  have hc_abs : |c| < 1 := by
    dsimp only [c]
    rw [abs_div, abs_mul, abs_of_pos h1mγ, abs_of_pos hden_pos, div_lt_one hden_pos]
    exact hlt_den
  have hcz_lt : ‖(c : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc |c| * ‖z‖ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hz_lt.le (abs_nonneg c)
      _ = |c| := mul_one |c|
      _ < 1 := hc_abs
  have h1mcz_ne : 1 - (c : ℂ) * z ≠ 0 := by
    intro h0
    have h1 : ‖(1 : ℂ)‖ = ‖(c : ℂ) * z‖ := congrArg norm (sub_eq_zero.mp h0)
    simp only [norm_one] at h1
    linarith
  have hden_c : (1 : ℂ) - (a : ℂ) * (γ : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hden_full_ne : ((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z ≠ 0 := by
    intro h0
    apply h1mcz_ne
    dsimp only [c]
    push_cast at h0 ⊢
    field_simp [hden_c]
    linear_combination h0
  have hgeom := (hasSum_geometric_of_norm_lt_one hcz_lt).mul_left
    (-((((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ)) * z)
  have hval : -((((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ)) * z *
        (1 - (c : ℂ) * z)⁻¹ =
      shiftedDiscMoebius γ a z - (((a - γ) / (1 - a * γ) : ℝ) : ℂ) := by
    rw [shiftedDiscMoebius_eq, div_eq_mul_inv]
    dsimp only [c]
    push_cast at hden_full_ne ⊢
    field_simp [hden_c, h1mcz_ne, hden_full_ne]
    ring
  rw [hval] at hgeom
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one]
  simpa only [↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] using hgeom.congr_fun fun n ↦ by
      dsimp only [c]
      push_cast
      rw [mul_pow, pow_succ]
      ring

/-- The `0`-th Taylor coefficient of `PaperLib.Complex.shiftedDiscMoebius γ a` at `0` equals
`(a - γ) / (1 - a * γ)`. -/
theorem taylorCoeffZero_shiftedDiscMoebius_zero (γ a : ℝ) :
    taylorCoeffZero (shiftedDiscMoebius γ a) 0 = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) := by
  rw [taylorCoeffZero_zero, shiftedDiscMoebius_eq]
  simp [Complex.ofReal_div]

/-- For `γ ∈ [0, 1)` and `|a| < 1`, the `(n + 1)`-th Taylor coefficient of
`PaperLib.Complex.shiftedDiscMoebius γ a` at `0` equals
`-((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * (a * (1 - γ) / (1 - a * γ)) ^ n)`. -/
@[simp]
theorem taylorCoeffZero_shiftedDiscMoebius_succ {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : |a| < 1) (n : ℕ) :
    taylorCoeffZero (shiftedDiscMoebius γ a) (n + 1) =
      -((((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 *
        (a * (1 - γ) / (1 - a * γ)) ^ n : ℝ) : ℂ)) := by
  have h := taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_shiftedDiscMoebius hγ ha hz) (n + 1)
  simpa using h

/-- For `γ ∈ [0, 1)` and `|a| < 1`, the norm of the `(n + 1)`-th Taylor coefficient of
`PaperLib.Complex.shiftedDiscMoebius γ a` at `0` equals
`(1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * (|a| * (1 - γ) / (1 - a * γ)) ^ n`. -/
theorem norm_taylorCoeffZero_shiftedDiscMoebius_succ {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : |a| < 1) (n : ℕ) :
    ‖taylorCoeffZero (shiftedDiscMoebius γ a) (n + 1)‖ =
      (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * (|a| * (1 - γ) / (1 - a * γ)) ^ n := by
  have h1ma2 : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one a).mpr ha).le
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hden_pos : 0 < 1 - a * γ :=
    (mul_nonneg (abs_nonneg a) h1mγ.le).trans_lt (abs_mul_one_sub_lt_one_sub_mul hγ ha)
  have hpref : 0 ≤ (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 :=
    div_nonneg (mul_nonneg h1ma2 h1mγ.le) (sq_nonneg _)
  rw [taylorCoeffZero_shiftedDiscMoebius_succ hγ ha, norm_neg, norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hpref, abs_pow, abs_div, abs_mul, abs_of_pos h1mγ,
    abs_of_pos hden_pos]

/-! ### Evdoridis--Ponnusamy--Rasila coefficient inequality -/

private lemma sum_range_choose_add (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i = Nat.choose (k + 1 + m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show k + (m + 1) = k + 1 + m by omega]
    exact (Nat.choose_succ_succ (k + 1 + m) m).symm

private lemma hasSum_choose_mul_pow_and_summable_norm (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦ (Nat.choose (k + m) m : ℂ) * w ^ m) (((1 - w)⁻¹) ^ (k + 1)) ∧
      Summable (fun m : ℕ ↦ ‖(Nat.choose (k + m) m : ℂ) * w ^ m‖) := by
  have hg_hasSum : HasSum (fun m : ℕ ↦ w ^ m) ((1 - w)⁻¹) := hasSum_geometric_of_norm_lt_one hw
  have hg_norm : Summable (fun m : ℕ ↦ ‖w ^ m‖) :=
    (hasSum_geometric_of_lt_one (norm_nonneg w) hw).summable.congr fun m ↦ (norm_pow w m).symm
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [pow_one] using hg_hasSum
    · simpa using hg_norm
  | succ k ih =>
    have hconv : ∀ m : ℕ,
        ∑ i ∈ Finset.range (m + 1),
          ((Nat.choose (k + i) i : ℂ) * w ^ i) * w ^ (m - i) =
            (Nat.choose (k + 1 + m) m : ℂ) * w ^ m := fun m ↦ by
      have hterm : ∀ i ∈ Finset.range (m + 1),
          ((Nat.choose (k + i) i : ℂ) * w ^ i) * w ^ (m - i) =
            (Nat.choose (k + i) i : ℂ) * w ^ m := fun i hi ↦ by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_choose_add]
    have hs := hasSum_sum_range_mul_of_summable_norm ih.2 hg_norm
    rw [ih.1.tsum_eq, hg_hasSum.tsum_eq, ← pow_succ] at hs
    refine ⟨hs.congr_fun fun m ↦ (hconv m).symm, ?_⟩
    exact (summable_norm_sum_mul_range_of_summable_norm ih.2 hg_norm).congr fun m ↦
      congrArg norm (hconv m)

private lemma sum_antidiagonal_choose_mul_pow (γ : ℝ) (n : ℕ) :
    ∑ km ∈ Finset.antidiagonal n, (Nat.choose n km.2 : ℝ) * γ ^ km.2 = (1 + γ) ^ n := by
  have hswap : ∑ km ∈ Finset.antidiagonal n, (Nat.choose n km.2 : ℝ) * γ ^ km.2 =
      ∑ km ∈ Finset.antidiagonal n, (Nat.choose n km.1 : ℝ) * γ ^ km.1 :=
    Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ (Nat.choose n p.1 : ℝ) * γ ^ p.1)
  rw [hswap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m _ ↦ (Nat.choose n m : ℝ) * γ ^ m,
    add_comm 1 γ, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

/-- **Evdoridis--Ponnusamy--Rasila coefficient inequality**: for every `γ ∈ [0, 1)`, every bounded
analytic function `f ∈ ℬ(shiftedDisc γ)`, and every integer `n ≥ 1`, the `n`-th Taylor coefficient
of `f` at the origin satisfies `‖taylorCoeffZero f n‖ ≤ (1 - ‖f 0‖ ^ 2) / (1 + γ)`. -/
theorem IsBoundedAnalyticOn.norm_taylorCoeffZero_le_div_one_add {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (1 - ‖f 0‖ ^ 2) / (1 + γ) := by
  let h : ℂ → ℂ := f ∘ shiftedDiscParam γ
  have hh : IsBoundedAnalyticOn (Metric.ball 0 1) h :=
    hf.comp_mapsTo (differentiableOn_shiftedDiscParam hγ) (mapsTo_shiftedDiscParam hγ)
  have hh0 : h 0 = f 0 := by
    dsimp only [h, Function.comp_apply]
    rw [shiftedDiscParam_zero]
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have h1pγ_c : ((1 + γ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1pγ.ne'
  let c : ℕ → ℂ := fun m ↦
    (((1 + γ : ℝ) : ℂ) ^ (m + 1))⁻¹ *
      ∑ km ∈ Finset.antidiagonal m,
        taylorCoeffZero h (km.1 + 1) * (Nat.choose m km.2 : ℂ) * (γ : ℂ) ^ km.2
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then f 0 else c (m - 1)) * z ^ m) (f z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let u : ℂ := shiftedDiscPullback γ z
    have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 := mapsTo_shiftedDiscPullback hγ hz
    have hfu : h u = f z := by
      dsimp only [h, Function.comp_apply, u]
      rw [shiftedDiscParam_shiftedDiscPullback hγ hz]
    have hh_tail : HasSum (fun k : ℕ ↦ taylorCoeffZero h (k + 1) * u ^ (k + 1)) (f z - f 0) := by
      have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hh.differentiableOn
        hu_mem)
      rwa [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one, hh0, hfu] at hs
    let w : ℂ := ((γ / (1 + γ) : ℝ) : ℂ) * z
    have hw_lt : ‖w‖ < 1 := by
      dsimp only [w]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hγ.1 h1pγ.le)]
      have hq_lt : γ / (1 + γ) < 1 := (div_lt_one h1pγ).mpr (by linarith)
      calc γ / (1 + γ) * ‖z‖
          ≤ γ / (1 + γ) * 1 := mul_le_mul_of_nonneg_left hz_lt.le (div_nonneg hγ.1 h1pγ.le)
        _ < 1 := by linarith
    have hu_eq : u = z / ((1 + γ : ℝ) : ℂ) * (1 - w)⁻¹ := by
      dsimp only [u, w]
      rw [shiftedDiscPullback_apply]
      have h1pγ_c' : (1 : ℂ) + (γ : ℂ) ≠ 0 := by simpa using h1pγ_c
      have hden_eq : (1 + γ : ℂ) - (γ : ℂ) * z =
          ((1 + γ : ℝ) : ℂ) * (1 - ((γ / (1 + γ) : ℝ) : ℂ) * z) := by
        push_cast
        field_simp [h1pγ_c']
      rw [hden_eq, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    let F : ℕ × ℕ → ℂ := fun km ↦
      taylorCoeffZero h (km.1 + 1) * (Nat.choose (km.1 + km.2) km.2 : ℂ) *
        ((γ : ℂ) ^ km.2 / ((1 + γ : ℝ) : ℂ) ^ (km.1 + km.2 + 1)) * z ^ (km.1 + km.2 + 1)
    have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (k, m)) (taylorCoeffZero h (k + 1) * u ^ (k + 1)) :=
      fun k ↦ by
        have hbin := ((hasSum_choose_mul_pow_and_summable_norm k hw_lt).1).mul_left
          (taylorCoeffZero h (k + 1) * (z / ((1 + γ : ℝ) : ℂ)) ^ (k + 1))
        rw [hu_eq, mul_pow, ← mul_assoc]
        refine hbin.congr_fun fun m ↦ ?_
        dsimp only [F, w]
        rw [mul_pow, div_pow, ofReal_div, div_pow]
        have hpow1 : ((1 + γ : ℝ) : ℂ) ^ (k + m + 1) =
            ((1 + γ : ℝ) : ℂ) ^ (k + 1) * ((1 + γ : ℝ) : ℂ) ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have hpowz : z ^ (k + m + 1) = z ^ (k + 1) * z ^ m := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow1, hpowz]
        ring
    let e : (Σ m : ℕ, Finset.antidiagonal m) ≃ ℕ × ℕ :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
    have hF_sigma_norm : Summable (fun x : Σ m : ℕ, Finset.antidiagonal m ↦ ‖F (e x)‖) := by
      rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
      refine ⟨fun m ↦ (hasSum_fintype _).summable, ?_⟩
      have hmaj : Summable (fun m : ℕ ↦ ‖z‖ ^ (m + 1)) := by
        simpa [pow_succ'] using
          (hasSum_geometric_of_lt_one (norm_nonneg z) hz_lt).summable.mul_left ‖z‖
      refine hmaj.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [tsum_fintype]
      have hsum_eq : ∑ b : Finset.antidiagonal m, ‖F (e ⟨m, b⟩)‖ =
          ∑ km ∈ Finset.antidiagonal m, ‖F km‖ := by
        simpa [e] using Finset.sum_coe_sort (Finset.antidiagonal m) fun km ↦ ‖F km‖
      rw [hsum_eq]
      have hterm_le : ∀ km ∈ Finset.antidiagonal m,
          ‖F km‖ ≤ ((Nat.choose m km.2 : ℝ) * γ ^ km.2) / (1 + γ) ^ (m + 1) * ‖z‖ ^ (m + 1) := by
        intro km hkm
        have hm_eq : km.1 + km.2 = m := Finset.mem_antidiagonal.mp hkm
        dsimp only [F]
        rw [hm_eq, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_div, norm_pow,
          norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hγ.1, norm_real,
          Real.norm_of_nonneg h1pγ.le]
        have hh_le : ‖taylorCoeffZero h (km.1 + 1)‖ ≤ 1 := hh.norm_taylorCoeffZero_le_one _
        have hfrac_nonneg : 0 ≤ γ ^ km.2 / (1 + γ) ^ (m + 1) :=
          div_nonneg (pow_nonneg hγ.1 _) (pow_nonneg h1pγ.le _)
        calc ‖taylorCoeffZero h (km.1 + 1)‖ * (Nat.choose m km.2 : ℝ) *
              (γ ^ km.2 / (1 + γ) ^ (m + 1)) * ‖z‖ ^ (m + 1)
            ≤ 1 * (Nat.choose m km.2 : ℝ) * (γ ^ km.2 / (1 + γ) ^ (m + 1)) * ‖z‖ ^ (m + 1) := by
              gcongr
          _ = ((Nat.choose m km.2 : ℝ) * γ ^ km.2) / (1 + γ) ^ (m + 1) * ‖z‖ ^ (m + 1) := by ring
      calc ∑ km ∈ Finset.antidiagonal m, ‖F km‖
          ≤ ∑ km ∈ Finset.antidiagonal m,
              ((Nat.choose m km.2 : ℝ) * γ ^ km.2) / (1 + γ) ^ (m + 1) * ‖z‖ ^ (m + 1) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ km ∈ Finset.antidiagonal m, (Nat.choose m km.2 : ℝ) * γ ^ km.2) /
              (1 + γ) ^ (m + 1) * ‖z‖ ^ (m + 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = (1 + γ) ^ m / (1 + γ) ^ (m + 1) * ‖z‖ ^ (m + 1) := by
            rw [sum_antidiagonal_choose_mul_pow]
        _ ≤ 1 * ‖z‖ ^ (m + 1) := by
            gcongr
            rw [div_le_one (pow_pos h1pγ (m + 1)), pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg h1pγ.le m) (by linarith [hγ.1])
        _ = ‖z‖ ^ (m + 1) := one_mul _
    have hF_summable : Summable F :=
      ((e.summable_iff (f := fun km ↦ ‖F km‖)).mp hF_sigma_norm).of_norm
    have hF_eq : ∑' km : ℕ × ℕ, F km = f z - f 0 :=
      (hF_summable.hasSum.prod_fiberwise hrow).unique hh_tail
    have hF_hasSum : HasSum F (f z - f 0) := hF_eq ▸ hF_summable.hasSum
    have hanti : HasSum (fun m : ℕ ↦ c m * z ^ (m + 1)) (f z - f 0) := by
      refine ((e.hasSum_iff.mpr hF_hasSum).sigma fun m ↦ hasSum_fintype _).congr_fun fun m ↦ ?_
      have hsum_eq : ∑ b : Finset.antidiagonal m, (F ∘ e) ⟨m, b⟩ =
          ∑ km ∈ Finset.antidiagonal m, F km := by
        simpa [e] using Finset.sum_coe_sort (Finset.antidiagonal m) fun km ↦ F km
      rw [hsum_eq]
      dsimp only [c, F]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun km hkm ↦ ?_
      rw [Finset.mem_antidiagonal.mp hkm, div_eq_mul_inv]
      ring
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one]
    simpa only [↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel] using hanti
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hcoeff : taylorCoeffZero f (m + 1) = c m := by
    have hc_eq := taylorCoeffZero_eq_of_hasSum_on_ball hf_sum (m + 1)
    simpa using hc_eq
  rw [hcoeff]
  dsimp only [c]
  rw [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg h1pγ.le]
  have hsum_norm : ‖∑ km ∈ Finset.antidiagonal m,
      taylorCoeffZero h (km.1 + 1) * (Nat.choose m km.2 : ℂ) * (γ : ℂ) ^ km.2‖ ≤
        (1 - ‖f 0‖ ^ 2) * (1 + γ) ^ m := by
    calc ‖∑ km ∈ Finset.antidiagonal m,
          taylorCoeffZero h (km.1 + 1) * (Nat.choose m km.2 : ℂ) * (γ : ℂ) ^ km.2‖
        ≤ ∑ km ∈ Finset.antidiagonal m,
            ‖taylorCoeffZero h (km.1 + 1) * (Nat.choose m km.2 : ℂ) * (γ : ℂ) ^ km.2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ km ∈ Finset.antidiagonal m,
            (1 - ‖f 0‖ ^ 2) * ((Nat.choose m km.2 : ℝ) * γ ^ km.2) := by
          refine Finset.sum_le_sum fun km _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_real,
            Real.norm_of_nonneg hγ.1, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ.1 _))
          simpa only [hh0] using hh.norm_taylorCoeffZero_le_one_sub_norm_sq (Nat.succ_pos km.1)
      _ = (1 - ‖f 0‖ ^ 2) * ∑ km ∈ Finset.antidiagonal m, (Nat.choose m km.2 : ℝ) * γ ^ km.2 := by
          rw [← Finset.mul_sum]
      _ = (1 - ‖f 0‖ ^ 2) * (1 + γ) ^ m := by rw [sum_antidiagonal_choose_mul_pow]
  calc ((1 + γ) ^ (m + 1))⁻¹ *
        ‖∑ km ∈ Finset.antidiagonal m,
          taylorCoeffZero h (km.1 + 1) * (Nat.choose m km.2 : ℂ) * (γ : ℂ) ^ km.2‖
      ≤ ((1 + γ) ^ (m + 1))⁻¹ * ((1 - ‖f 0‖ ^ 2) * (1 + γ) ^ m) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr (pow_nonneg h1pγ.le _))
    _ = (1 - ‖f 0‖ ^ 2) / (1 + γ) := by
        rw [pow_succ]
        field_simp [h1pγ.ne', (pow_pos h1pγ m).ne']

/-- Sharpness of the Evdoridis--Ponnusamy--Rasila inequality at `n = 1`: for every `γ ∈ [0, 1)` and
every `a ∈ (-1, 1)`, `PaperLib.Complex.shiftedDiscMoebius γ a` attains
`‖taylorCoeffZero (shiftedDiscMoebius γ a) 1‖ = (1 - ‖shiftedDiscMoebius γ a 0‖ ^ 2) / (1 + γ)`. -/
theorem norm_taylorCoeffZero_shiftedDiscMoebius_one {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : |a| < 1) :
    ‖taylorCoeffZero (shiftedDiscMoebius γ a) 1‖ =
      (1 - ‖shiftedDiscMoebius γ a 0‖ ^ 2) / (1 + γ) := by
  have h1 := norm_taylorCoeffZero_shiftedDiscMoebius_succ hγ ha 0
  simp only [Nat.zero_add, pow_zero, mul_one] at h1
  have h0 : shiftedDiscMoebius γ a 0 = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) := by
    rw [← taylorCoeffZero_zero (shiftedDiscMoebius γ a), taylorCoeffZero_shiftedDiscMoebius_zero]
  have hden_pos : 0 < 1 - a * γ :=
    (mul_nonneg (abs_nonneg a) (sub_pos.mpr hγ.2).le).trans_lt
      (abs_mul_one_sub_lt_one_sub_mul hγ ha)
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  rw [h1, h0, norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hden_pos.ne', h1pγ.ne']
  ring

/-! ### Fournier--Ruscheweyh shifted-disc Bohr radius theorem -/

/-- **Shifted-disc Bohr majorant inequality**: for every `γ ∈ [0, 1)`, every bounded analytic
function `f ∈ ℬ(shiftedDisc γ)`, and every radius `r ∈ [0, (1 + γ) / (3 + γ)]`, the majorant series
satisfies `majorantSeries f r ≤ 1`. -/
theorem IsBoundedAnalyticOn.majorantSeries_le_one_of_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ (1 + γ) / (3 + γ)) :
    majorantSeries f r ≤ 1 := by
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have h3pγ : 0 < 3 + γ := by linarith [hγ.1]
  have hr1 : r < 1 := hr.trans_lt ((div_lt_one h3pγ).mpr (by linarith))
  have hf_ball : IsBoundedAnalyticOn (Metric.ball 0 1) f := hf.mono (ball_subset_shiftedDisc hγ)
  have hsum : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) (majorantSeries f r) := by
    rw [majorantSeries_def]
    exact (summable_majorantSeries_term hf_ball.differentiableOn ⟨hr₀, hr1⟩).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at hshift
  have hgeom := (hasSum_geometric_of_lt_one hr₀ hr1).mul_left
    ((1 - ‖f 0‖ ^ 2) / (1 + γ) * r)
  have hle_tail : majorantSeries f r - ‖f 0‖ ≤
      ((1 - ‖f 0‖ ^ 2) / (1 + γ) * r) * (1 - r)⁻¹ := by
    refine hasSum_le (fun n ↦ ?_) hshift hgeom
    rw [pow_succ]
    calc ‖taylorCoeffZero f (n + 1)‖ * (r ^ n * r)
        ≤ (1 - ‖f 0‖ ^ 2) / (1 + γ) * (r ^ n * r) :=
          mul_le_mul_of_nonneg_right
            (hf.norm_taylorCoeffZero_le_div_one_add hγ (Nat.succ_pos n))
            (mul_nonneg (pow_nonneg hr₀ n) hr₀)
      _ = ((1 - ‖f 0‖ ^ 2) / (1 + γ) * r) * r ^ n := by ring
  have hx1 : ‖f 0‖ ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisc hγ)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h2r : 2 * r ≤ (1 + γ) * (1 - r) := by
    have hmul : r * (3 + γ) ≤ 1 + γ := (le_div_iff₀ h3pγ).mp hr
    linarith
  have hden : 0 < (1 + γ) * (1 - r) := mul_pos h1pγ h1mr
  have hquad : ‖f 0‖ + ((1 - ‖f 0‖ ^ 2) / (1 + γ) * r) * (1 - r)⁻¹ ≤ 1 := by
    have heq : ((1 - ‖f 0‖ ^ 2) / (1 + γ) * r) * (1 - r)⁻¹ =
        ((1 - ‖f 0‖ ^ 2) * r) / ((1 + γ) * (1 - r)) := by
      field_simp [h1pγ.ne', h1mr.ne']
    rw [heq, add_div' _ _ _ hden.ne', div_le_one hden]
    have hfac : (1 - ‖f 0‖ ^ 2) * r ≤ (1 - ‖f 0‖) * ((1 + γ) * (1 - r)) := by
      calc (1 - ‖f 0‖ ^ 2) * r
          = (1 - ‖f 0‖) * ((1 + ‖f 0‖) * r) := by ring
        _ ≤ (1 - ‖f 0‖) * (2 * r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hr₀) (sub_nonneg.mpr hx1)
        _ ≤ (1 - ‖f 0‖) * ((1 + γ) * (1 - r)) :=
            mul_le_mul_of_nonneg_left h2r (sub_nonneg.mpr hx1)
    linarith
  linarith

/-- Sharpness of the shifted-disc Bohr radius `(1 + γ) / (3 + γ)`: for every `γ ∈ [0, 1)` and every
`r ∈ ((1 + γ) / (3 + γ), 1)`, there exists `a ∈ (γ, 1)` such that
`PaperLib.Complex.shiftedDiscMoebius γ a` belongs to `ℬ(shiftedDisc γ)`, its majorant series at `r`
is summable, and `1 < majorantSeries (shiftedDiscMoebius γ a) r`. -/
theorem exists_isBoundedAnalyticOn_shiftedDisc_one_lt_majorantSeries {γ r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo ((1 + γ) / (3 + γ)) 1) :
    ∃ a ∈ Set.Ioo γ 1,
      IsBoundedAnalyticOn (shiftedDisc γ) (shiftedDiscMoebius γ a) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero (shiftedDiscMoebius γ a) n‖ * r ^ n) ∧
        1 < majorantSeries (shiftedDiscMoebius γ a) r := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have h3pγ : 0 < 3 + γ := by linarith [hγ.1]
  have hr_pos : 0 < r := (div_pos h1pγ h3pγ).trans hr.1
  have hexcess : 0 < (3 + γ) * r - (1 + γ) := by
    have hmul : 1 + γ < (3 + γ) * r := by
      have h' := (div_lt_iff₀ h3pγ).mp hr.1
      linarith
    linarith
  let K : ℝ := (2 + γ) * (1 - γ) * r + γ * (1 + γ)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have h1 : 0 < (2 + γ) * (1 - γ) * r :=
      mul_pos (mul_pos (by linarith [hγ.1]) h1mγ) hr_pos
    have h2 : 0 ≤ γ * (1 + γ) := mul_nonneg hγ.1 h1pγ.le
    linarith
  let δ : ℝ := (1 - γ) * ((3 + γ) * r - (1 + γ)) / K
  have hδ_pos : 0 < δ := div_pos (mul_pos h1mγ hexcess) hK_pos
  have hlt_one : max γ (1 - δ) < 1 := max_lt hγ.2 (by linarith)
  obtain ⟨a, ha_gt, ha1⟩ := exists_between hlt_one
  obtain ⟨haγ, ha_lb⟩ := max_lt_iff.mp ha_gt
  have ha_pos : 0 < a := hγ.1.trans_lt haγ
  have habs_a : |a| < 1 := by
    rw [abs_of_pos ha_pos]
    exact ha1
  have hbdd := isBoundedAnalyticOn_shiftedDiscMoebius hγ habs_a
  have hsum_maj := summable_majorantSeries_term
    (hbdd.mono (ball_subset_shiftedDisc hγ)).differentiableOn ⟨hr_pos.le, hr.2⟩
  refine ⟨a, ⟨haγ, ha1⟩, hbdd, hsum_maj, ?_⟩
  have hden1 : 0 < 1 - a * γ :=
    (mul_nonneg (abs_nonneg a) h1mγ.le).trans_lt (abs_mul_one_sub_lt_one_sub_mul hγ habs_a)
  let c : ℝ := a * (1 - γ) / (1 - a * γ)
  have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg ha_pos.le h1mγ.le) hden1.le
  have hcr_lt : c * r < 1 := by
    have hc_lt : c < 1 := by
      dsimp only [c]
      rw [div_lt_one hden1]
      have h := abs_mul_one_sub_lt_one_sub_mul hγ habs_a
      rwa [abs_of_pos ha_pos] at h
    calc c * r ≤ c * 1 := mul_le_mul_of_nonneg_left hr.2.le hc_nonneg
      _ = c := mul_one c
      _ < 1 := hc_lt
  have hhas : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero (shiftedDiscMoebius γ a) n‖ * r ^ n)
      ((a - γ) / (1 - a * γ) +
        (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * r / (1 - c * r)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h0_eq : ‖taylorCoeffZero (shiftedDiscMoebius γ a) 0‖ = (a - γ) / (1 - a * γ) := by
      rw [taylorCoeffZero_shiftedDiscMoebius_zero, norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (sub_pos.mpr haγ) hden1)]
    rw [Finset.sum_range_one, h0_eq, pow_zero, mul_one, add_sub_cancel_left]
    have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hc_nonneg hr_pos.le) hcr_lt).mul_left
      ((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * r)
    rw [← div_eq_mul_inv] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    rw [norm_taylorCoeffZero_shiftedDiscMoebius_succ hγ habs_a, abs_of_pos ha_pos, pow_succ,
      mul_pow]
    dsimp only [c]
    ring
  have hmaj_eq : majorantSeries (shiftedDiscMoebius γ a) r =
      (a - γ) / (1 - a * γ) +
        (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * r / (1 - c * r) := by
    rw [majorantSeries_def]
    exact hhas.tsum_eq
  rw [hmaj_eq]
  have h1mcr : 0 < 1 - c * r := sub_pos.mpr hcr_lt
  have hD_pos : 0 < 1 - a * γ - a * (1 - γ) * r := by
    have hD_eq : 1 - a * γ - a * (1 - γ) * r = (1 - a * γ) * (1 - c * r) := by
      dsimp only [c]
      field_simp [hden1.ne']
    rw [hD_eq]
    exact mul_pos hden1 h1mcr
  have hcomb : (a - γ) / (1 - a * γ) +
        (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * r / (1 - c * r) - 1 =
      (1 - a) * ((1 - γ) * ((3 + γ) * r - (1 + γ)) - (1 - a) * K) /
        ((1 - a * γ) * (1 - a * γ - a * (1 - γ) * r)) := by
    dsimp only [c, K]
    field_simp [hden1.ne', h1mcr.ne', hD_pos.ne']
    ring
  have h1ma_mul : (1 - a) * K < (1 - γ) * ((3 + γ) * r - (1 + γ)) := by
    have hlt_δ : 1 - a < δ := by linarith
    exact (lt_div_iff₀ hK_pos).mp hlt_δ
  have hpos_diff : 0 < (a - γ) / (1 - a * γ) +
      (1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 * r / (1 - c * r) - 1 := by
    rw [hcomb]
    exact div_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr h1ma_mul)) (mul_pos hden1 hD_pos)
  linarith

/-- **Fournier--Ruscheweyh theorem**: for every `γ ∈ [0, 1)`, the Bohr radius of the shifted disc
`PaperLib.Complex.shiftedDisc γ` equals `(1 + γ) / (3 + γ)`. -/
theorem bohrRadius_shiftedDisc {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    bohrRadius (shiftedDisc γ) = (1 + γ) / (3 + γ) := by
  let R : ℝ := (1 + γ) / (3 + γ)
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have h3pγ : 0 < 3 + γ := by linarith [hγ.1]
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos h1pγ h3pγ, (div_lt_one h3pγ).mpr (by linarith)⟩
  let S : Set ℝ :=
    {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn (shiftedDisc γ) f → majorantSeries f r ≤ 1}
  have hmem : R ∈ S :=
    ⟨hR_Ioo, fun f hf ↦ hf.majorantSeries_le_one_of_shiftedDisc hγ hR_Ioo.1.le le_rfl⟩
  have hle : ∀ r ∈ S, r ≤ R := by
    intro r hr
    by_contra! hgt
    obtain ⟨a, -, hf, -, hlt⟩ :=
      exists_isBoundedAnalyticOn_shiftedDisc_one_lt_majorantSeries hγ ⟨hgt, hr.1.2⟩
    linarith [hr.2 (shiftedDiscMoebius γ a) hf]
  rw [bohrRadius_def]
  exact le_antisymm (csSup_le ⟨R, hmem⟩ hle) (le_csSup ⟨R, hle⟩ hmem)

end PaperLib.Complex
