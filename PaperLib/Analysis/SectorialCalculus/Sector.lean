module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Sectors, Rays, $H^\infty(\Sigma_\theta)$, and $H^\infty_0(\Sigma_\theta)$

Geometric and function-algebraic foundations for the sectorial $H^\infty$-functional calculus on
open sectors $\Sigma_\theta = \{z \in \mathbb{C} \setminus \{0\} : |\arg z| < \theta\}$, built
directly on `Complex.HInftyBanachAlg` from
`PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra`.

## Main declarations

- `Complex.openSector`, `Complex.closedSector`, `Complex.truncatedSector`, `Complex.sectorRay`:
  open/closed/truncated complex sectors and oriented rays $t \mapsto t e^{i\gamma}$.
- `Complex.isOpen_openSector`, `Complex.isPreconnected_openSector`, `Complex.isClosed_closedSector`,
  `Complex.closure_openSector_eq_closedSector`, `Complex.openSector_subset_slitPlane`:
  topological and geometric structure of complex sectors.
- `Complex.instCompleteSpaceHInftyOpenSector`, `Complex.norm_one_hInfty_openSector`,
  `Complex.norm_hInfty_openSector_eq_sSup`, `Complex.IsSectorDecay`,
  `Complex.isSectorDecay_iff_min_rpow`, `Complex.HInftyZeroIdeal`:
  the Banach algebra $H^\infty(\Sigma_\theta)$ and its decaying ideal $H^\infty_0(\Sigma_\theta)$.
- `Complex.hInftyRestrict`, `Complex.hInftyConjReflect`, `Complex.hInftyDilate`,
  `Complex.hInftyRealDilate`: restriction, conjugate reflection, complex dilation, and
  isometric positive real dilation on $H^\infty(\Sigma_\theta)$.
- `Complex.sectorRegularizer`, `Complex.sectorResolvent`, `Complex.imaginaryPowerSymbol`,
  `Complex.heatMonomial`, `Complex.norm_imaginaryPowerSymbol`, `Complex.one_notMem_hInftyZeroIdeal`,
  `Complex.exists_mem_hInftyZeroIdeal_ne_zero`: canonical symbols and non-vacuity witnesses.

## References

* Eugenio Regazzini, *On the number of elements beyond the ones actually observed*,
  arXiv:2409.11364 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Metric Filter BoundedContinuousFunction Ideal
open scoped Topology Nat

namespace Complex

/-! ### Private auxiliary estimates -/

private lemma abs_arg_eq_arccos {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  rw [← Complex.cos_arg hz, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi z)]

private lemma continuousAt_abs_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ |w.arg|) z :=
  (Real.continuous_arccos.continuousAt.comp
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hz))).congr <| by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (abs_arg_eq_arccos hw).symm

private lemma abs_arg_conj (z : ℂ) : |(starRingEnd ℂ z).arg| = |z.arg| := by
  rw [arg_conj]; split_ifs with h
  · rw [h]
  · exact abs_neg z.arg

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp; ring_nf
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv

private lemma one_sub_inv_add_two_mem_Ioo (n : ℕ) :
    1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n],
   sub_lt_self 1 (by positivity)⟩

private lemma rpow_div_one_add_le_min {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r ^ s / (1 + r) ^ (2 * s) ≤ min (r ^ s) (r ^ (-s)) := by
  have h2s : 0 ≤ 2 * s := by linarith
  refine le_min (div_le_self (Real.rpow_nonneg hr.le s) (Real.one_le_rpow (by linarith) h2s)) ?_
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le s) (Real.rpow_pos_of_pos hr _)
    (Real.rpow_le_rpow hr.le (by linarith) h2s)).trans_eq ?_
  rw [← Real.rpow_sub hr]; congr 1; ring

private lemma min_rpow_le_rpow_div_one_add {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    min (r ^ s) (r ^ (-s)) ≤ 2 ^ (2 * s) * (r ^ s / (1 + r) ^ (2 * s)) := by
  have h1r : 0 < 1 + r := by linarith
  have h2s : 0 ≤ 2 * s := by linarith
  have h1rp : 0 < (1 + r) ^ (2 * s) := Real.rpow_pos_of_pos h1r _
  rcases le_total r 1 with hr1 | hr1
  · calc min (r ^ s) (r ^ (-s)) ≤ r ^ s := min_le_left _ _
      _ = (1 + r) ^ (2 * s) * (r ^ s / (1 + r) ^ (2 * s)) := by field_simp [h1rp.ne']
      _ ≤ 2 ^ (2 * s) * (r ^ s / (1 + r) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1r.le (by linarith) h2s)
            (div_nonneg (Real.rpow_nonneg hr.le _) h1rp.le)
  · have hden : (1 + r) ^ (2 * s) ≤ 2 ^ (2 * s) * r ^ (2 * s) := by
      rw [← Real.mul_rpow (by norm_num) hr.le]; exact Real.rpow_le_rpow h1r.le (by linarith) h2s
    have hinv : r ^ (-s) = r ^ s / r ^ (2 * s) := by rw [← Real.rpow_sub hr]; congr 1; ring
    have hrp : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
    calc min (r ^ s) (r ^ (-s)) ≤ r ^ (-s) := min_le_right _ _
      _ = 2 ^ (2 * s) * (r ^ s / (2 ^ (2 * s) * r ^ (2 * s))) := by
          rw [hinv]
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * s)).ne', hrp.ne']
      _ ≤ 2 ^ (2 * s) * (r ^ s / (1 + r) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) h1rp hden)
            (Real.rpow_nonneg (by norm_num) _)

private lemma rpow_div_one_add_anti_exp {r s t : ℝ} (hr : 0 < r) (hst : s ≤ t) :
    r ^ t / (1 + r) ^ (2 * t) ≤ r ^ s / (1 + r) ^ (2 * s) := by
  have h1r : 0 < 1 + r := by linarith
  have hrew : ∀ u : ℝ, r ^ u / (1 + r) ^ (2 * u) = (r / (1 + r) ^ 2) ^ u := fun u ↦ by
    rw [Real.div_rpow hr.le (sq_nonneg (1 + r)), ← Real.rpow_natCast (1 + r) 2,
      ← Real.rpow_mul h1r.le, Nat.cast_ofNat]
  rw [hrew t, hrew s]
  refine Real.rpow_le_rpow_of_exponent_ge (div_pos hr (sq_pos_of_pos h1r)) ?_ hst
  rw [div_le_one (sq_pos_of_pos h1r)]; nlinarith

private lemma pow_mul_exp_neg_mul_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (m : ℕ) :
    r ^ m * Real.exp (-(c * r)) ≤ (m ! : ℝ) / c ^ m := by
  have hfact : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : c ^ m * r ^ m ≤ (m ! : ℝ) * Real.exp (c * r) := by
    rw [← mul_pow]
    exact ((div_le_iff₀ hfact).mp
      (Real.pow_div_factorial_le_exp (c * r) (mul_nonneg hc.le hr) m)).trans_eq (mul_comm _ _)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]
  linarith

private lemma norm_one_add_ge_cos_half {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ≠ 0 ∧ |z.arg| < θ) :
    Real.cos (θ / 2) * (1 + ‖z‖) ≤ ‖1 + z‖ := by
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz.2
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le hz.2.le
  have hsq : (Real.cos (θ / 2) * (1 + ‖z‖)) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
    have hnorm_sq : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_add, Complex.sq_norm, Complex.normSq_apply]; ring
    have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
      have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h; linarith
    rw [hnorm_sq, ← Complex.norm_mul_cos_arg z, mul_pow, hhalf]
    have h1 : 0 ≤ 2 * ‖z‖ * (Real.cos z.arg - Real.cos θ) :=
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z)) (sub_nonneg.mpr hcos_le)
    have h2 : 0 ≤ (1 - Real.cos θ) / 2 * (1 - ‖z‖) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (by norm_num)) (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (1 + z), mul_nonneg hcos_pos.le (show (0 : ℝ) ≤ 1 + ‖z‖ by positivity)]

private lemma norm_div_one_add_sq_le {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ≠ 0 ∧ |z.arg| < θ) :
    ‖z / (1 + z) ^ 2‖ ≤ (Real.cos (θ / 2))⁻¹ ^ 2 * (‖z‖ / (1 + ‖z‖) ^ 2) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz.2
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1z : 0 < 1 + ‖z‖ := by positivity
  rw [norm_div, norm_pow]
  calc ‖z‖ / ‖1 + z‖ ^ 2
      ≤ ‖z‖ / (Real.cos (θ / 2) * (1 + ‖z‖)) ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg z) (sq_pos_of_pos (mul_pos hcos h1z))
          (pow_le_pow_left₀ (mul_nonneg hcos.le h1z.le) (norm_one_add_ge_cos_half hθ hz) 2)
    _ = (Real.cos (θ / 2))⁻¹ ^ 2 * (‖z‖ / (1 + ‖z‖) ^ 2) := by field_simp [hcos.ne', h1z.ne']

private lemma re_ge_cos_mul_norm {θ : ℝ} (hθ : θ < Real.pi / 2) {z : ℂ} (hz : |z.arg| < θ) :
    Real.cos θ * ‖z‖ ≤ z.re := by
  have hcos_le : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz.le
  rw [← Complex.norm_mul_cos_arg z, mul_comm]
  exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg z)

/-! ### Complex sectors and rays -/

section SectorsAndRays

/-- The open sector $\Sigma_\omega = \{z \in \mathbb{C} \setminus \{0\} : |\arg z| < \omega\}$
of half-opening angle $\omega \in \mathbb{R}$. -/
def openSector (ω : ℝ) : Set ℂ := {z : ℂ | z ≠ 0 ∧ |z.arg| < ω}

@[simp, grind =]
lemma mem_openSector_iff {ω : ℝ} {z : ℂ} : z ∈ openSector ω ↔ z ≠ 0 ∧ |z.arg| < ω := by rfl

lemma openSector_def (ω : ℝ) : openSector ω = {z : ℂ | z ≠ 0 ∧ |z.arg| < ω} := by rfl

/-- Every open sector $\Sigma_\omega$ is an open subset of $\mathbb{C}$. -/
theorem isOpen_openSector (ω : ℝ) : IsOpen (openSector ω) :=
  isOpen_iff_mem_nhds.mpr fun _ hz ↦
    Filter.inter_mem (isOpen_ne.mem_nhds hz.1)
      ((continuousAt_abs_arg hz.1).eventually (gt_mem_nhds hz.2))

/-- Every open sector $\Sigma_\omega$ is Borel measurable. -/
theorem measurableSet_openSector (ω : ℝ) : MeasurableSet (openSector ω) :=
  (isOpen_openSector ω).measurableSet

lemma openSector_mono {ω₁ ω₂ : ℝ} (h : ω₁ ≤ ω₂) : openSector ω₁ ⊆ openSector ω₂ :=
  fun _ hz ↦ ⟨hz.1, lt_of_lt_of_le hz.2 h⟩

lemma ofReal_mem_openSector {ω t : ℝ} (ht : 0 < t) (hω : 0 < ω) : (t : ℂ) ∈ openSector ω := by
  rw [mem_openSector_iff, ofReal_ne_zero, arg_ofReal_of_nonneg ht.le, abs_zero]
  exact ⟨ht.ne', hω⟩

lemma openSector_nonempty {ω : ℝ} (hω : 0 < ω) : (openSector ω).Nonempty :=
  ⟨1, by simpa using ofReal_mem_openSector zero_lt_one hω⟩

lemma ofReal_mul_mem_openSector_iff {ω t : ℝ} (ht : 0 < t) {z : ℂ} :
    (t : ℂ) * z ∈ openSector ω ↔ z ∈ openSector ω := by
  simp only [mem_openSector_iff, mul_ne_zero_iff, ofReal_ne_zero, ht.ne', ne_eq,
    not_false_eq_true, true_and, arg_ofReal_mul ht z]

lemma mul_mem_openSector_add {α β : ℝ} {z w : ℂ}
    (hz : z ∈ openSector α) (hw : w ∈ openSector β) (hαβ : α + β ≤ Real.pi) :
    z * w ∈ openSector (α + β) := by
  have hsum : |z.arg + w.arg| < α + β := (abs_add_le z.arg w.arg).trans_lt (add_lt_add hz.2 hw.2)
  have h := abs_lt.mp (hsum.trans_le hαβ)
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  rwa [arg_mul hz.1 hw.1 ⟨h.1, h.2.le⟩]

lemma conj_mem_openSector_iff {ω : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ openSector ω ↔ z ∈ openSector ω := by
  simp only [mem_openSector_iff, map_ne_zero, abs_arg_conj]

lemma inv_mem_openSector_iff {ω : ℝ} {z : ℂ} : z⁻¹ ∈ openSector ω ↔ z ∈ openSector ω := by
  simp only [mem_openSector_iff, ne_eq, inv_eq_zero, abs_arg_inv]

lemma exp_mul_I_mem_openSector {ω s : ℝ} (hs : |s| < ω) :
    Complex.exp ((s : ℂ) * Complex.I) ∈ openSector ω := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rcases le_or_gt ω Real.pi with hω | hω
  · have h := abs_lt.mp (hs.trans_le hω)
    have harg : (Complex.exp ((s : ℂ) * Complex.I)).arg = s := by
      rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩
    rwa [harg]
  · exact (abs_arg_le_pi _).trans_lt hω

lemma openSector_subset_slitPlane {ω : ℝ} (hω : ω ≤ Real.pi) :
    openSector ω ⊆ slitPlane := fun z hz ↦ by
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun hpi ↦ ?_, hz.1⟩
  have hlt : |z.arg| < Real.pi := hz.2.trans_le hω
  rw [hpi, abs_of_pos Real.pi_pos] at hlt; exact lt_irrefl _ hlt

/-- Every open sector $\Sigma_\omega$ is preconnected. -/
theorem isPreconnected_openSector (ω : ℝ) : IsPreconnected (openSector ω) := by
  rcases le_or_gt ω 0 with hω | hω
  · have hempty : openSector ω = ∅ := by
      ext z; simp only [mem_openSector_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun _ ↦ hω.trans (abs_nonneg z.arg)
    rw [hempty]; exact isPreconnected_empty
  · let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hcont : Continuous Φ :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    let I : Set ℝ := if ω ≤ Real.pi then Set.Ioo (-ω) ω else Set.Ioc (-Real.pi) Real.pi
    have hI : IsPreconnected I := by
      dsimp only [I]; split_ifs
      · exact (convex_Ioo (-ω) ω).isPreconnected
      · exact (convex_Ioc (-Real.pi) Real.pi).isPreconnected
    have himg : Φ '' (Set.Ioi (0 : ℝ) ×ˢ I) = openSector ω := by
      ext z; dsimp only [I]; split_ifs with hωπ <;> constructor
      · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
        exact (ofReal_mul_mem_openSector_iff hr).mpr (exp_mul_I_mem_openSector (abs_lt.mpr ht))
      · intro hz; exact ⟨(‖z‖, z.arg), ⟨norm_pos_iff.mpr hz.1, abs_lt.mp hz.2⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨r, t⟩, ⟨hr, _⟩, rfl⟩
        exact ⟨mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _),
          (abs_arg_le_pi _).trans_lt (not_le.mp hωπ)⟩
      · intro hz; exact ⟨(‖z‖, z.arg), ⟨norm_pos_iff.mpr hz.1, arg_mem_Ioc z⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
    rw [← himg]
    exact ((convex_Ioi (0 : ℝ)).isPreconnected.prod hI).image Φ hcont.continuousOn

/-- The closed sector
$\overline{\Sigma}_\omega = \{0\} \cup \{z \in \mathbb{C} : |\arg z| \le \omega\}$. -/
def closedSector (ω : ℝ) : Set ℂ := {z : ℂ | z = 0 ∨ |z.arg| ≤ ω}

@[simp, grind =]
lemma mem_closedSector_iff {ω : ℝ} {z : ℂ} : z ∈ closedSector ω ↔ z = 0 ∨ |z.arg| ≤ ω := by rfl

lemma closedSector_def (ω : ℝ) : closedSector ω = {z : ℂ | z = 0 ∨ |z.arg| ≤ ω} := by rfl

lemma zero_mem_closedSector (ω : ℝ) : (0 : ℂ) ∈ closedSector ω := Or.inl rfl

lemma openSector_subset_closedSector (ω : ℝ) : openSector ω ⊆ closedSector ω :=
  fun _ hz ↦ Or.inr hz.2.le

lemma closedSector_mono {ω₁ ω₂ : ℝ} (h : ω₁ ≤ ω₂) : closedSector ω₁ ⊆ closedSector ω₂ :=
  fun _ hz ↦ hz.imp_right fun harg ↦ harg.trans h

lemma conj_mem_closedSector_iff {ω : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ closedSector ω ↔ z ∈ closedSector ω := by
  simp only [mem_closedSector_iff, map_eq_zero, abs_arg_conj]

/-- Every closed sector $\overline{\Sigma}_\omega$ is a closed subset of $\mathbb{C}$. -/
theorem isClosed_closedSector (ω : ℝ) : IsClosed (closedSector ω) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  rw [mem_compl_iff, mem_closedSector_iff, not_or, not_le] at hz
  filter_upwards [isOpen_ne.mem_nhds hz.1,
    (continuousAt_abs_arg hz.1).eventually (lt_mem_nhds hz.2)] with w hw0 hwarg
  rw [mem_compl_iff, mem_closedSector_iff, not_or, not_le]; exact ⟨hw0, hwarg⟩

/-- For $\omega > 0$, the closure of $\Sigma_\omega$ equals $\overline{\Sigma}_\omega$. -/
theorem closure_openSector_eq_closedSector {ω : ℝ} (hω : 0 < ω) :
    closure (openSector ω) = closedSector ω := by
  refine Set.Subset.antisymm
    (closure_minimal (openSector_subset_closedSector ω) (isClosed_closedSector ω)) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    have htend : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact mem_closure_of_tendsto htend
      (Filter.Eventually.of_forall fun _ ↦ ofReal_mem_openSector (by positivity) hω)
  · have harg : |z.arg| ≤ ω := hz.resolve_left hz0
    let a : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * z.arg
    have ha : Tendsto a atTop (𝓝 z.arg) := by
      simpa only [one_mul] using tendsto_one_sub_inv_add_two.mul_const z.arg
    have hseq : Tendsto (fun n ↦ (‖z‖ : ℂ) * Complex.exp ((a n : ℂ) * Complex.I)) atTop (𝓝 z) := by
      have h := (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha).mul_const Complex.I)).const_mul
        (‖z‖ : ℂ)
      simpa [Complex.norm_mul_exp_arg_mul_I z] using h
    refine mem_closure_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hc0, hc1⟩ := one_sub_inv_add_two_mem_Ioo n
    have habs : |a n| < ω := by
      rw [abs_mul, abs_of_pos hc0]
      rcases eq_or_lt_of_le (abs_nonneg z.arg) with h0 | hpos
      · rw [← h0, mul_zero]; exact hω
      · exact (mul_lt_of_lt_one_left hpos hc1).trans_le harg
    exact (ofReal_mul_mem_openSector_iff (norm_pos_iff.mpr hz0)).mpr (exp_mul_I_mem_openSector habs)

lemma neg_ofReal_notMem_closedSector {ω t : ℝ} (ht : 0 < t) (hω : ω < Real.pi) :
    -(t : ℂ) ∉ closedSector ω := by
  rw [mem_closedSector_iff, not_or, not_le]
  have hneg : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨by rw [hneg]; exact ofReal_ne_zero.mpr (by linarith), ?_⟩
  rw [hneg, arg_ofReal_of_neg (by linarith), abs_of_pos Real.pi_pos]; exact hω

lemma closedSector_zero_eq : closedSector 0 = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
  ext z
  simp only [mem_closedSector_iff, abs_nonpos_iff, Set.mem_ofPred_eq, ← arg_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun hz ↦ hz ▸ arg_zero) id, Or.inr⟩

/-- The truncated open sector $\{z \in \Sigma_\alpha : \|z\| > \delta\}$. -/
def truncatedSector (α δ : ℝ) : Set ℂ := {z : ℂ | δ < ‖z‖ ∧ z ∈ openSector α}

@[simp, grind =]
lemma mem_truncatedSector_iff {α δ : ℝ} {z : ℂ} :
    z ∈ truncatedSector α δ ↔ δ < ‖z‖ ∧ z ∈ openSector α := by rfl

lemma truncatedSector_def (α δ : ℝ) :
    truncatedSector α δ = {z : ℂ | δ < ‖z‖ ∧ z ∈ openSector α} := by rfl

/-- Every truncated sector is open in $\mathbb{C}$. -/
theorem isOpen_truncatedSector (α δ : ℝ) : IsOpen (truncatedSector α δ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_openSector α)

/-- Every truncated sector is Borel measurable. -/
theorem measurableSet_truncatedSector (α δ : ℝ) : MeasurableSet (truncatedSector α δ) :=
  (isOpen_truncatedSector α δ).measurableSet

lemma truncatedSector_subset_openSector (α δ : ℝ) : truncatedSector α δ ⊆ openSector α :=
  fun _ hz ↦ hz.2

lemma truncatedSector_anti {α δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    truncatedSector α δ₂ ⊆ truncatedSector α δ₁ :=
  fun _ hz ↦ ⟨lt_of_le_of_lt h hz.1, hz.2⟩

/-- The oriented ray $t \mapsto t e^{i\gamma}$ at angle $\gamma \in \mathbb{R}$. -/
noncomputable def sectorRay (γ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)

lemma sectorRay_def (γ t : ℝ) :
    sectorRay γ t = (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by rfl

lemma norm_sectorRay (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖sectorRay γ t‖ = t := by
  rw [sectorRay_def, norm_mul, norm_real, Real.norm_of_nonneg ht, norm_exp_ofReal_mul_I, mul_one]

lemma sectorRay_mem_openSector {γ θ t : ℝ} (ht : 0 < t) (hγ : |γ| < θ) :
    sectorRay γ t ∈ openSector θ :=
  (ofReal_mul_mem_openSector_iff ht).mpr (exp_mul_I_mem_openSector hγ)

lemma sectorRay_notMem_closedSector {γ ω t : ℝ}
    (ht : 0 < t) (hω : ω < |γ|) (hγ : |γ| ≤ Real.pi) :
    sectorRay γ t ∉ closedSector ω := by
  have hne : sectorRay γ t ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.ne') (Complex.exp_ne_zero _)
  rw [mem_closedSector_iff, not_or, not_le]
  refine ⟨hne, ?_⟩
  rw [abs_arg_eq_arccos hne, norm_sectorRay γ ht.le]
  have hre : (sectorRay γ t).re = t * Real.cos γ := by
    rw [sectorRay_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  rw [hre, mul_div_cancel_left₀ _ ht.ne', ← Real.cos_abs, Real.arccos_cos (abs_nonneg γ) hγ]
  exact hω

end SectorsAndRays

/-! ### Bounded holomorphic Banach algebra $H^\infty(\Sigma_\theta)$ and decaying ideal -/

section HInftyAndDecayingIdeal

/-- Completeness of $H^\infty(\Sigma_\theta)$ for every $\theta \in \mathbb{R}$. -/
instance instCompleteSpaceHInftyOpenSector (θ : ℝ) :
    CompleteSpace (HInftyBanachAlg (openSector θ)) :=
  (isClosed_HInftyBanachAlg (isOpen_openSector θ)).completeSpace_coe

lemma norm_one_hInfty_openSector {θ : ℝ} (hθ : 0 < θ) :
    ‖(1 : HInftyBanachAlg (openSector θ))‖ = 1 := by
  obtain ⟨z, hz⟩ := openSector_nonempty hθ
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp) ?_
  calc (1 : ℝ) = ‖(1 : HInftyBanachAlg (openSector θ)).val ⟨z, hz⟩‖ := by simp
    _ ≤ ‖(1 : HInftyBanachAlg (openSector θ))‖ := BoundedContinuousFunction.norm_coe_le_norm _ _

/-- For $\theta > 0$, the norm on $H^\infty(\Sigma_\theta)$ equals the supremum of pointwise
moduli over $\Sigma_\theta$. -/
lemma norm_hInfty_openSector_eq_sSup {θ : ℝ} (hθ : 0 < θ)
    (f : HInftyBanachAlg (openSector θ)) :
    ‖f‖ = sSup (Set.range (fun z : openSector θ ↦ ‖f.val z‖)) := by
  obtain ⟨z₀, hz₀⟩ := openSector_nonempty hθ
  have hbdd : BddAbove (Set.range (fun z : openSector θ ↦ ‖f.val z‖)) :=
    ⟨‖f‖, by rintro _ ⟨z, rfl⟩; exact BoundedContinuousFunction.norm_coe_le_norm f.val z⟩
  refine le_antisymm
    ((BoundedContinuousFunction.norm_le
      (le_csSup_of_le hbdd ⟨⟨z₀, hz₀⟩, rfl⟩ (norm_nonneg _))).mpr fun z ↦ le_csSup hbdd ⟨z, rfl⟩)
    (csSup_le ⟨_, ⟨⟨z₀, hz₀⟩, rfl⟩⟩ ?_)
  rintro _ ⟨z, rfl⟩
  exact BoundedContinuousFunction.norm_coe_le_norm f.val z

lemma norm_bcfZeroExtend_le_of_mem_openSector {θ : ℝ}
    (f : HInftyBanachAlg (openSector θ)) {z : ℂ} (hz : z ∈ openSector θ) :
    ‖bcfZeroExtend f.val z‖ ≤ ‖f‖ := by
  rw [bcfZeroExtend_of_mem f.val hz]
  exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨z, hz⟩

/-- Polynomial-rate decay at $0$ and $\infty$ on $\Sigma_\theta$:
there exist $s, c > 0$ with $\|f(z)\| \le c \|z\|^s / (1 + \|z\|)^{2s}$ on $\Sigma_\theta$. -/
def IsSectorDecay (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ openSector θ, ‖f z‖ ≤ c * (‖z‖ ^ s / (1 + ‖z‖) ^ (2 * s))

@[simp, grind =]
lemma isSectorDecay_iff {θ : ℝ} {f : ℂ → ℂ} :
    IsSectorDecay θ f ↔
      ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧
        ∀ z ∈ openSector θ, ‖f z‖ ≤ c * (‖z‖ ^ s / (1 + ‖z‖) ^ (2 * s)) := by rfl

/-- Equivalent characterization of `IsSectorDecay` using $\min(\|z\|^s, \|z\|^{-s})$. -/
theorem isSectorDecay_iff_min_rpow {θ : ℝ} {f : ℂ → ℂ} :
    IsSectorDecay θ f ↔
      ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧
        ∀ z ∈ openSector θ, ‖f z‖ ≤ c * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := by
  constructor
  · rintro ⟨s, hs, c, hc, hf⟩
    exact ⟨s, hs, c, hc, fun z hz ↦ (hf z hz).trans
      (mul_le_mul_of_nonneg_left (rpow_div_one_add_le_min (norm_pos_iff.mpr hz.1) hs) hc.le)⟩
  · rintro ⟨s, hs, c, hc, hf⟩
    refine ⟨s, hs, c * 2 ^ (2 * s), mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _),
      fun z hz ↦ (hf z hz).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (min_rpow_le_rpow_div_one_add (norm_pos_iff.mpr hz.1) hs) hc.le

/-- The decaying ideal $H^\infty_0(\Sigma_\theta) \subseteq H^\infty(\Sigma_\theta)$. -/
noncomputable def HInftyZeroIdeal (θ : ℝ) : Ideal (HInftyBanachAlg (openSector θ)) where
  carrier := {f : HInftyBanachAlg (openSector θ) | IsSectorDecay θ (bcfZeroExtend f.val)}
  zero_mem' := ⟨1, zero_lt_one, 1, zero_lt_one, fun z hz ↦ by
    rw [bcfZeroExtend_of_mem _ hz]; change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨s₁, hs₁, c₁, hc₁, hfb⟩; rcases hg with ⟨s₂, hs₂, c₂, hc₂, hgb⟩
    refine ⟨min s₁ s₂, lt_min hs₁ hs₂, c₁ + c₂, add_pos hc₁ hc₂, fun z hz ↦ ?_⟩
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
    rw [bcfZeroExtend_add_of_mem f g hz]
    have h1 := (hfb z hz).trans (mul_le_mul_of_nonneg_left
      (rpow_div_one_add_anti_exp hr (min_le_left s₁ s₂)) hc₁.le)
    have h2 := (hgb z hz).trans (mul_le_mul_of_nonneg_left
      (rpow_div_one_add_anti_exp hr (min_le_right s₁ s₂)) hc₂.le)
    exact (norm_add_le _ _).trans (by linarith)
  smul_mem' g {f} hf := by
    rcases hf with ⟨s, hs, c, hc, hfb⟩
    have hg : 0 < ‖g‖ + 1 := by linarith [norm_nonneg g]
    refine ⟨s, hs, (‖g‖ + 1) * c, mul_pos hg hc, fun z hz ↦ ?_⟩
    change ‖bcfZeroExtend (g * f).val z‖ ≤ _
    rw [bcfZeroExtend_mul_of_mem g f hz, norm_mul, mul_assoc]
    exact mul_le_mul ((norm_bcfZeroExtend_le_of_mem_openSector g hz).trans (by linarith))
      (hfb z hz) (norm_nonneg _) hg.le

@[simp, grind =]
lemma mem_hInftyZeroIdeal_iff {θ : ℝ} {f : HInftyBanachAlg (openSector θ)} :
    f ∈ HInftyZeroIdeal θ ↔ IsSectorDecay θ (bcfZeroExtend f.val) := by rfl

lemma hInftyZeroIdeal_def (θ : ℝ) :
    (HInftyZeroIdeal θ : Set (HInftyBanachAlg (openSector θ))) =
      {f : HInftyBanachAlg (openSector θ) | IsSectorDecay θ (bcfZeroExtend f.val)} := by rfl

end HInftyAndDecayingIdeal

/-! ### Operations on $H^\infty(\Sigma_\theta)$ -/

section HInftyOperations

private noncomputable def hInftyPullback {α β : ℝ} {g : ℂ → ℂ}
    (hmap : ∀ z ∈ openSector α, g z ∈ openSector β)
    (hg : DifferentiableOn ℂ g (openSector α))
    (f : HInftyBanachAlg (openSector β)) : HInftyBanachAlg (openSector α) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : openSector α ↦ f.val ⟨g z.val, hmap z.val z.property⟩)
    (f.val.continuous.comp
      ((hg.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property).subtype_mk
        fun z ↦ hmap z.val z.property))
    ‖f‖ (fun z ↦ BoundedContinuousFunction.norm_coe_le_norm f.val ⟨g z.val, hmap z.val z.property⟩),
   (f.property.comp hg hmap).congr fun z hz ↦ by
     dsimp only [Function.comp_def]
     rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ (hmap z hz)]; rfl⟩

private lemma norm_hInftyPullback_le {α β : ℝ} {g : ℂ → ℂ}
    (hmap : ∀ z ∈ openSector α, g z ∈ openSector β)
    (hg : DifferentiableOn ℂ g (openSector α))
    (f : HInftyBanachAlg (openSector β)) :
    ‖hInftyPullback hmap hg f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ ↦
    BoundedContinuousFunction.norm_coe_le_norm f.val _

private lemma isSectorDecay_mul_left {θ α : ℝ} {z : ℂ} (hz0 : z ≠ 0) {f : ℂ → ℂ}
    (hf : IsSectorDecay θ f) (hmap : ∀ w ∈ openSector α, z * w ∈ openSector θ) :
    IsSectorDecay α (fun w ↦ f (z * w)) := by
  rw [isSectorDecay_iff_min_rpow] at hf ⊢
  rcases hf with ⟨s, hs, c, hc, hfb⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let M : ℝ := max (‖z‖ ^ s) (‖z‖ ^ (-s))
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hr s) (le_max_left _ _)
  refine ⟨s, hs, c * M, mul_pos hc hM, fun w hw ↦ ?_⟩
  have hmin : min (‖z * w‖ ^ s) (‖z * w‖ ^ (-s)) ≤ M * min (‖w‖ ^ s) (‖w‖ ^ (-s)) := by
    rw [norm_mul, Real.mul_rpow hr.le (norm_nonneg w), Real.mul_rpow hr.le (norm_nonneg w),
      mul_min_of_nonneg _ _ hM.le]
    exact le_min
      ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg w) _)))
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (norm_nonneg w) _)))
  exact (hfb (z * w) (hmap w hw)).trans
    ((mul_le_mul_of_nonneg_left hmin hc.le).trans_eq (mul_assoc _ _ _).symm)

/-- Restriction $\mathbb{C}$-algebra homomorphism $H^\infty(\Sigma_{\theta_2}) \to
H^\infty(\Sigma_{\theta_1})$ for $\theta_1 \le \theta_2$. -/
noncomputable def hInftyRestrict {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    HInftyBanachAlg (openSector θ₂) →ₐ[ℂ] HInftyBanachAlg (openSector θ₁) where
  toFun f := hInftyPullback (openSector_mono h) differentiableOn_id f
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp, grind =]
lemma coe_hInftyRestrict_apply {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (f : HInftyBanachAlg (openSector θ₂)) (z : openSector θ₁) :
    (hInftyRestrict h f).val z = f.val ⟨z.val, openSector_mono h z.property⟩ := by rfl

lemma norm_hInftyRestrict_le {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (f : HInftyBanachAlg (openSector θ₂)) :
    ‖hInftyRestrict h f‖ ≤ ‖f‖ :=
  norm_hInftyPullback_le (openSector_mono h) differentiableOn_id f

lemma hInftyRestrict_mem_hInftyZeroIdeal {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    {f : HInftyBanachAlg (openSector θ₂)} (hf : f ∈ HInftyZeroIdeal θ₂) :
    hInftyRestrict h f ∈ HInftyZeroIdeal θ₁ := by
  rcases hf with ⟨s, hs, c, hc, hfb⟩
  refine ⟨s, hs, c, hc, fun z hz ↦ ?_⟩
  rw [bcfZeroExtend_of_mem _ hz, coe_hInftyRestrict_apply,
    ← bcfZeroExtend_of_mem f.val (openSector_mono h hz)]
  exact hfb z (openSector_mono h hz)

/-- Conjugate reflection $f^\#(z) = \overline{f(\bar z)}$ on $H^\infty(\Sigma_\theta)$. -/
noncomputable def hInftyConjReflect (θ : ℝ) (f : HInftyBanachAlg (openSector θ)) :
    HInftyBanachAlg (openSector θ) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : openSector θ ↦
      starRingEnd ℂ (f.val ⟨starRingEnd ℂ z.val, conj_mem_openSector_iff.mpr z.property⟩))
    (Complex.continuous_conj.comp (f.val.continuous.comp
      ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk fun z ↦
        conj_mem_openSector_iff.mpr z.property)))
    ‖f‖ (fun _ ↦ by
      rw [Complex.norm_conj]
      exact BoundedContinuousFunction.norm_coe_le_norm f.val _),
   by
     have hdiff : DifferentiableOn ℂ
         (fun z : ℂ ↦ starRingEnd ℂ (bcfZeroExtend f.val (starRingEnd ℂ z))) (openSector θ) :=
       fun _ hz ↦ (differentiableAt_conj_conj_iff.mpr
         (f.property.differentiableAt ((isOpen_openSector θ).mem_nhds
           (conj_mem_openSector_iff.mpr hz)))).differentiableWithinAt
     exact hdiff.congr fun z hz ↦ by
       rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ (conj_mem_openSector_iff.mpr hz)]; rfl⟩

@[simp, grind =]
lemma coe_hInftyConjReflect_apply (θ : ℝ) (f : HInftyBanachAlg (openSector θ))
    (z : openSector θ) :
    (hInftyConjReflect θ f).val z =
      starRingEnd ℂ (f.val ⟨starRingEnd ℂ z.val, conj_mem_openSector_iff.mpr z.property⟩) := by rfl

lemma hInftyConjReflect_involutive (θ : ℝ) : Function.Involutive (hInftyConjReflect θ) := by
  intro f; ext z; simp [coe_hInftyConjReflect_apply]

lemma norm_hInftyConjReflect (θ : ℝ) (f : HInftyBanachAlg (openSector θ)) :
    ‖hInftyConjReflect θ f‖ = ‖f‖ := by
  have hle : ∀ g : HInftyBanachAlg (openSector θ), ‖hInftyConjReflect θ g‖ ≤ ‖g‖ := fun g ↦
    (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun z ↦ by
      change ‖(hInftyConjReflect θ g).val z‖ ≤ ‖g‖
      rw [coe_hInftyConjReflect_apply, Complex.norm_conj]
      exact BoundedContinuousFunction.norm_coe_le_norm g.val _
  exact le_antisymm (hle f) (by
    simpa only [hInftyConjReflect_involutive θ f] using hle (hInftyConjReflect θ f))

@[simp]
lemma hInftyConjReflect_zero (θ : ℝ) : hInftyConjReflect θ 0 = 0 := by
  ext z; simp [coe_hInftyConjReflect_apply]

@[simp]
lemma hInftyConjReflect_one (θ : ℝ) : hInftyConjReflect θ 1 = 1 := by
  ext z; simp [coe_hInftyConjReflect_apply]

@[simp]
lemma hInftyConjReflect_add (θ : ℝ) (f g : HInftyBanachAlg (openSector θ)) :
    hInftyConjReflect θ (f + g) = hInftyConjReflect θ f + hInftyConjReflect θ g := by
  ext z; simp [coe_hInftyConjReflect_apply]

@[simp]
lemma hInftyConjReflect_mul (θ : ℝ) (f g : HInftyBanachAlg (openSector θ)) :
    hInftyConjReflect θ (f * g) = hInftyConjReflect θ f * hInftyConjReflect θ g := by
  ext z; simp [coe_hInftyConjReflect_apply]

@[simp]
lemma hInftyConjReflect_smul (θ : ℝ) (c : ℂ) (f : HInftyBanachAlg (openSector θ)) :
    hInftyConjReflect θ (c • f) = (starRingEnd ℂ c) • hInftyConjReflect θ f := by
  ext z; simp [coe_hInftyConjReflect_apply]

lemma hInftyConjReflect_mem_hInftyZeroIdeal {θ : ℝ} {f : HInftyBanachAlg (openSector θ)}
    (hf : f ∈ HInftyZeroIdeal θ) :
    hInftyConjReflect θ f ∈ HInftyZeroIdeal θ := by
  rcases hf with ⟨s, hs, c, hc, hfb⟩
  refine ⟨s, hs, c, hc, fun z hz ↦ ?_⟩
  have hcz : starRingEnd ℂ z ∈ openSector θ := conj_mem_openSector_iff.mpr hz
  rw [bcfZeroExtend_of_mem _ hz, coe_hInftyConjReflect_apply, Complex.norm_conj,
    ← bcfZeroExtend_of_mem f.val hcz]
  simpa only [Complex.norm_conj] using hfb (starRingEnd ℂ z) hcz

/-- Complex dilation $w \mapsto f(z w)$ mapping $H^\infty(\Sigma_\theta)$ to
$H^\infty(\Sigma_{\theta - \alpha})$ for $z \in \Sigma_\alpha$ and $\theta \le \pi$. -/
noncomputable def hInftyDilate {θ α : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ} (hz : z ∈ openSector α)
    (f : HInftyBanachAlg (openSector θ)) : HInftyBanachAlg (openSector (θ - α)) :=
  hInftyPullback (g := fun w ↦ z * w)
    (fun _ hw ↦ by simpa only [add_sub_cancel] using mul_mem_openSector_add hz hw (by linarith))
    ((differentiableOn_const z).mul differentiableOn_id) f

@[simp, grind =]
lemma coe_hInftyDilate_apply {θ α : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ} (hz : z ∈ openSector α)
    (f : HInftyBanachAlg (openSector θ)) (w : openSector (θ - α)) :
    (hInftyDilate hθ hz f).val w =
      f.val ⟨z * w.val, by
        simpa only [add_sub_cancel] using mul_mem_openSector_add hz w.property (by linarith)⟩ :=
            by rfl

lemma norm_hInftyDilate_le {θ α : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ} (hz : z ∈ openSector α)
    (f : HInftyBanachAlg (openSector θ)) :
    ‖hInftyDilate hθ hz f‖ ≤ ‖f‖ :=
  norm_hInftyPullback_le _ _ f

lemma hInftyDilate_mul {θ α : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ} (hz : z ∈ openSector α)
    (f g : HInftyBanachAlg (openSector θ)) :
    hInftyDilate hθ hz (f * g) = hInftyDilate hθ hz f * hInftyDilate hθ hz g := by
  ext w; rfl

lemma hInftyDilate_mem_hInftyZeroIdeal {θ α : ℝ} (hθ : θ ≤ Real.pi) {z : ℂ}
    (hz : z ∈ openSector α) {f : HInftyBanachAlg (openSector θ)}
    (hf : f ∈ HInftyZeroIdeal θ) :
    hInftyDilate hθ hz f ∈ HInftyZeroIdeal (θ - α) := by
  have hmap : ∀ w ∈ openSector (θ - α), z * w ∈ openSector θ := fun _ hw ↦ by
    simpa only [add_sub_cancel] using mul_mem_openSector_add hz hw (by linarith)
  rcases isSectorDecay_mul_left hz.1 hf hmap with ⟨s, hs, c, hc, hb⟩
  refine ⟨s, hs, c, hc, fun w hw ↦ ?_⟩
  rw [bcfZeroExtend_of_mem _ hw, coe_hInftyDilate_apply, ← bcfZeroExtend_of_mem f.val (hmap w hw)]
  exact hb w hw

/-- Positive real dilation $\mathbb{C}$-algebra endomorphism $w \mapsto f(t w)$ on
$H^\infty(\Sigma_\theta)$ for $t > 0$. -/
noncomputable def hInftyRealDilate {θ t : ℝ} (ht : 0 < t) :
    HInftyBanachAlg (openSector θ) →ₐ[ℂ] HInftyBanachAlg (openSector θ) where
  toFun f := hInftyPullback (g := fun w ↦ (t : ℂ) * w)
    (fun _ hw ↦ (ofReal_mul_mem_openSector_iff ht).mpr hw)
    ((differentiableOn_const (t : ℂ)).mul differentiableOn_id) f
  map_one' := by ext w; rfl
  map_mul' _ _ := by ext w; rfl
  map_zero' := by ext w; rfl
  map_add' _ _ := by ext w; rfl
  commutes' _ := by ext w; rfl

@[simp, grind =]
lemma coe_hInftyRealDilate_apply {θ t : ℝ} (ht : 0 < t)
    (f : HInftyBanachAlg (openSector θ)) (w : openSector θ) :
    (hInftyRealDilate ht f).val w =
      f.val ⟨(t : ℂ) * w.val, (ofReal_mul_mem_openSector_iff ht).mpr w.property⟩ := by rfl

/-- Positive real dilation is an isometry on $H^\infty(\Sigma_\theta)$. -/
lemma norm_hInftyRealDilate {θ t : ℝ} (ht : 0 < t) (f : HInftyBanachAlg (openSector θ)) :
    ‖hInftyRealDilate ht f‖ = ‖f‖ := by
  have hle : ∀ {s : ℝ} (hs : 0 < s) (g : HInftyBanachAlg (openSector θ)),
      ‖hInftyRealDilate hs g‖ ≤ ‖g‖ := fun _ g ↦
    (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun _ ↦
      BoundedContinuousFunction.norm_coe_le_norm g.val _
  have hinv : hInftyRealDilate (inv_pos.mpr ht) (hInftyRealDilate ht f) = f := by
    ext w; simp only [coe_hInftyRealDilate_apply]; congr 1; apply Subtype.ext; simp [ht.ne']
  exact le_antisymm (hle ht f) (by
    simpa only [hinv] using hle (inv_pos.mpr ht) (hInftyRealDilate ht f))

lemma hInftyRealDilate_mem_hInftyZeroIdeal {θ t : ℝ} (ht : 0 < t)
    {f : HInftyBanachAlg (openSector θ)} (hf : f ∈ HInftyZeroIdeal θ) :
    hInftyRealDilate ht f ∈ HInftyZeroIdeal θ := by
  have hmap : ∀ w ∈ openSector θ, (t : ℂ) * w ∈ openSector θ := fun _ hw ↦
    (ofReal_mul_mem_openSector_iff ht).mpr hw
  rcases isSectorDecay_mul_left (ofReal_ne_zero.mpr ht.ne') hf hmap with ⟨s, hs, c, hc, hb⟩
  refine ⟨s, hs, c, hc, fun w hw ↦ ?_⟩
  rw [bcfZeroExtend_of_mem _ hw, coe_hInftyRealDilate_apply, ← bcfZeroExtend_of_mem f.val
      (hmap w hw)]
  exact hb w hw

end HInftyOperations

/-! ### Canonical symbols and non-vacuity witnesses -/

section CanonicalSymbols

/-- The canonical regularizer $\varphi(z) = z (1 + z)^{-2}$ in $H^\infty(\Sigma_\theta)$
for $\theta < \pi$. -/
noncomputable def sectorRegularizer (θ : ℝ) (hθ : θ < Real.pi) :
    HInftyBanachAlg (openSector θ) :=
  toHInftyBanachAlg (f := fun z : ℂ ↦ z / (1 + z) ^ 2) <| by
    have hne : ∀ z ∈ openSector θ, (1 + z) ^ 2 ≠ 0 := fun z hz ↦ by
      have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz.2
      have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact pow_ne_zero 2 (norm_pos_iff.mp
        (lt_of_lt_of_le (mul_pos hcos (by positivity)) (norm_one_add_ge_cos_half hθ hz)))
    refine ⟨differentiableOn_id.div (((differentiableOn_const 1).add differentiableOn_id).pow 2)
      hne, ?_⟩
    by_cases hθ0 : 0 < θ
    · refine ⟨(Real.cos (θ / 2))⁻¹ ^ 2, by positivity, fun z hz ↦
        (norm_div_one_add_sq_le hθ hz).trans ?_⟩
      have h1 : ‖z‖ / (1 + ‖z‖) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (by positivity))]; nlinarith [norm_nonneg z]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
    · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hθ0 (lt_of_le_of_lt (abs_nonneg z.arg) hz.2))⟩

@[simp, grind =]
lemma coe_sectorRegularizer_apply (θ : ℝ) (hθ : θ < Real.pi) (z : openSector θ) :
    (sectorRegularizer θ hθ).val z = z.val / (1 + z.val) ^ 2 := by rfl

/-- The regularizer $\varphi(z) = z(1 + z)^{-2}$ belongs to $H^\infty_0(\Sigma_\theta)$. -/
lemma sectorRegularizer_mem_hInftyZeroIdeal (θ : ℝ) (hθ : θ < Real.pi) :
    sectorRegularizer θ hθ ∈ HInftyZeroIdeal θ := by
  by_cases hθ0 : 0 < θ
  · have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨1, zero_lt_one, (Real.cos (θ / 2))⁻¹ ^ 2, by positivity, fun z hz ↦ ?_⟩
    rw [bcfZeroExtend_of_mem _ hz, coe_sectorRegularizer_apply, Real.rpow_one,
      show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact norm_div_one_add_sq_le hθ hz
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun z hz ↦
      False.elim (hθ0 (lt_of_le_of_lt (abs_nonneg z.arg) hz.2))⟩

lemma sectorRegularizer_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    sectorRegularizer θ hθ ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) ∈ openSector θ := by simpa using ofReal_mem_openSector zero_lt_one hθ0
  have hev := congr_arg (fun f : HInftyBanachAlg (openSector θ) ↦ f.val ⟨1, h1⟩) h
  simp only [coe_sectorRegularizer_apply, ZeroMemClass.coe_zero, FunLike.coe_zero,
    Pi.zero_apply] at hev
  norm_num at hev

/-- The scalar resolvent symbol $R_\zeta(z) = (\zeta - z)^{-1}$ in $H^\infty(\Sigma_\theta)$
for $\zeta \notin \overline{\Sigma}_\theta$. -/
noncomputable def sectorResolvent (θ : ℝ) {ζ : ℂ} (hζ : ζ ∉ closedSector θ) :
    HInftyBanachAlg (openSector θ) :=
  toHInftyBanachAlg (f := fun z : ℂ ↦ (ζ - z)⁻¹) <| by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_closedSector θ).isOpen_compl ζ hζ
    have hlb : ∀ z ∈ openSector θ, r ≤ ‖ζ - z‖ := fun z hz ↦ by
      by_contra hlt; push Not at hlt
      exact hball (by rwa [Metric.mem_ball, dist_comm, Complex.dist_eq])
        (openSector_subset_closedSector θ hz)
    exact ⟨((differentiableOn_const ζ).sub differentiableOn_id).inv fun z hz ↦
        norm_pos_iff.mp (hr.trans_le (hlb z hz)),
      r⁻¹, inv_nonneg.mpr hr.le, fun z hz ↦ by rw [norm_inv]; exact inv_anti₀ hr (hlb z hz)⟩

@[simp, grind =]
lemma coe_sectorResolvent_apply (θ : ℝ) {ζ : ℂ} (hζ : ζ ∉ closedSector θ) (z : openSector θ) :
    (sectorResolvent θ hζ).val z = (ζ - z.val)⁻¹ := by rfl

/-- The imaginary power symbol $f_s(z) = z^{is}$ in $H^\infty(\Sigma_\theta)$ for
$\theta \le \pi$ and $s \in \mathbb{R}$. -/
noncomputable def imaginaryPowerSymbol (θ : ℝ) (hθ : θ ≤ Real.pi) (s : ℝ) :
    HInftyBanachAlg (openSector θ) :=
  toHInftyBanachAlg (f := fun z : ℂ ↦ z ^ ((s : ℂ) * Complex.I)) <| by
    refine ⟨differentiableOn_id.cpow_const fun z hz ↦ openSector_subset_slitPlane hθ hz,
      Real.exp (max 0 θ * |s|), (Real.exp_pos _).le, fun z hz ↦ ?_⟩
    rw [Complex.norm_cpow_of_ne_zero hz.1 ((s : ℂ) * Complex.I)]
    have hre : ((s : ℂ) * Complex.I).re = 0 := by simp
    have him : ((s : ℂ) * Complex.I).im = s := by simp
    rw [hre, him, Real.rpow_zero, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr <| (neg_le_abs _).trans ?_
    rw [abs_mul, max_eq_right ((abs_nonneg z.arg).trans hz.2.le)]
    exact mul_le_mul_of_nonneg_right hz.2.le (abs_nonneg s)

@[simp, grind =]
lemma coe_imaginaryPowerSymbol_apply (θ : ℝ) (hθ : θ ≤ Real.pi) (s : ℝ) (z : openSector θ) :
    (imaginaryPowerSymbol θ hθ s).val z = z.val ^ ((s : ℂ) * Complex.I) := by rfl

/-- Exact $H^\infty$-norm of the imaginary power symbol:
$\|z \mapsto z^{is}\|_{H^\infty(\Sigma_\theta)} = e^{\theta |s|}$ for $0 < \theta \le \pi$. -/
theorem norm_imaginaryPowerSymbol {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi) (s : ℝ) :
    ‖imaginaryPowerSymbol θ hθ s‖ = Real.exp (θ * |s|) := by
  have hre : ((s : ℂ) * Complex.I).re = 0 := by simp
  have him : ((s : ℂ) * Complex.I).im = s := by simp
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (Real.exp_pos _).le).mpr fun z ↦ ?_
    change ‖(imaginaryPowerSymbol θ hθ s).val z‖ ≤ Real.exp (θ * |s|)
    rw [coe_imaginaryPowerSymbol_apply, Complex.norm_cpow_of_ne_zero z.property.1 _,
      hre, him, Real.rpow_zero, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr <| (neg_le_abs _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right z.property.2.le (abs_nonneg s)
  · have hbound : ∀ t : ℝ, 0 < t → t < θ →
        Real.exp (t * |s|) ≤ ‖imaginaryPowerSymbol θ hθ s‖ := fun t ht0 htθ ↦ by
      let σ : ℝ := if 0 ≤ s then -1 else 1
      let γ : ℝ := σ * t
      have hγ_lt : |γ| < θ := by dsimp only [γ, σ]; split_ifs <;> simpa [abs_of_pos ht0] using htθ
      have harg : (Complex.exp ((γ : ℂ) * Complex.I)).arg = γ := by
        have h := abs_lt.mp (hγ_lt.trans_le hθ)
        rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩
      have hneg : -(γ * s) = t * |s| := by
        dsimp only [γ, σ]; split_ifs with hs
        · rw [abs_of_nonneg hs]; ring
        · push Not at hs; rw [abs_of_neg hs]; ring
      have hev := BoundedContinuousFunction.norm_coe_le_norm (imaginaryPowerSymbol θ hθ s).val
        ⟨Complex.exp ((γ : ℂ) * Complex.I), exp_mul_I_mem_openSector hγ_lt⟩
      rw [coe_imaginaryPowerSymbol_apply, Complex.norm_cpow_of_ne_zero (Complex.exp_ne_zero _) _,
        hre, him, Real.rpow_zero, one_div, ← Real.exp_neg, harg, hneg] at hev
      exact hev
    have hseq : Tendsto (fun n : ℕ ↦ Real.exp ((1 - 1 / ((n : ℝ) + 2)) * θ * |s|))
        atTop (𝓝 (Real.exp (θ * |s|))) :=
      Real.continuous_exp.continuousAt.tendsto.comp <| by
        simpa only [one_mul] using (tendsto_one_sub_inv_add_two.mul_const θ).mul_const |s|
    refine le_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hc0, hc1⟩ := one_sub_inv_add_two_mem_Ioo n
    exact hbound _ (mul_pos hc0 hθ0) (mul_lt_of_lt_one_left hθ0 hc1)

/-- The heat monomial symbol $G_k(z) = z^k e^{-z}$ in $H^\infty(\Sigma_\theta)$ for
$\theta < \pi / 2$ and $k \in \mathbb{N}$. -/
noncomputable def heatMonomial (θ : ℝ) (hθ : θ < Real.pi / 2) (k : ℕ) :
    HInftyBanachAlg (openSector θ) :=
  toHInftyBanachAlg (f := fun z : ℂ ↦ z ^ k * Complex.exp (-z)) <| by
    refine ⟨(differentiableOn_id.pow k).mul differentiableOn_id.neg.cexp, ?_⟩
    by_cases hθ0 : 0 < θ
    · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
      refine ⟨(k ! : ℝ) / (Real.cos θ) ^ k, by positivity, fun z hz ↦ ?_⟩
      rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (re_ge_cos_mul_norm hθ hz.2))) (by positivity)).trans
        (pow_mul_exp_neg_mul_le hcos (norm_nonneg z) k)
    · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hθ0 (lt_of_le_of_lt (abs_nonneg z.arg) hz.2))⟩

@[simp, grind =]
lemma coe_heatMonomial_apply (θ : ℝ) (hθ : θ < Real.pi / 2) (k : ℕ) (z : openSector θ) :
    (heatMonomial θ hθ k).val z = z.val ^ k * Complex.exp (-z.val) := by rfl

/-- For $k \ge 1$, the heat monomial $G_k(z) = z^k e^{-z}$ belongs to
$H^\infty_0(\Sigma_\theta)$. -/
lemma heatMonomial_mem_hInftyZeroIdeal (θ : ℝ) (hθ : θ < Real.pi / 2) {k : ℕ} (hk : 1 ≤ k) :
    heatMonomial θ hθ k ∈ HInftyZeroIdeal θ := by
  by_cases hθ0 : 0 < θ
  · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
    set c : ℝ := Real.cos θ
    set C : ℝ := ((k - 1)! : ℝ) / c ^ (k - 1) + 2 * ((k ! : ℝ) / c ^ k) +
      (((k + 1)! : ℝ) / c ^ (k + 1))
    refine ⟨1, zero_lt_one, C, by positivity, fun z hz ↦ ?_⟩
    rw [bcfZeroExtend_of_mem _ hz, coe_heatMonomial_apply, norm_mul, norm_pow,
      Complex.norm_exp, Complex.neg_re, Real.rpow_one,
      show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1z : 0 < 1 + ‖z‖ := by positivity
    have hsplit : ‖z‖ ^ k = ‖z‖ * ‖z‖ ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hstep2 : (1 + ‖z‖) ^ 2 * ‖z‖ ^ (k - 1) * Real.exp (-(c * ‖z‖)) ≤ C := by
      have hk1 : ‖z‖ ^ (k + 1) = ‖z‖ ^ 2 * ‖z‖ ^ (k - 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      have hexp : (1 + ‖z‖) ^ 2 * ‖z‖ ^ (k - 1) * Real.exp (-(c * ‖z‖)) =
          ‖z‖ ^ (k - 1) * Real.exp (-(c * ‖z‖)) + 2 * (‖z‖ ^ k * Real.exp (-(c * ‖z‖))) +
            ‖z‖ ^ (k + 1) * Real.exp (-(c * ‖z‖)) := by rw [hk1, hsplit]; ring
      rw [hexp]
      have hb0 := pow_mul_exp_neg_mul_le hcos (norm_nonneg z) (k - 1)
      have hb1 := pow_mul_exp_neg_mul_le hcos (norm_nonneg z) k
      have hb2 := pow_mul_exp_neg_mul_le hcos (norm_nonneg z) (k + 1)
      dsimp only [C]; linarith
    calc ‖z‖ ^ k * Real.exp (-z.re)
        ≤ ‖z‖ ^ k * Real.exp (-(c * ‖z‖)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (re_ge_cos_mul_norm hθ hz.2))) (by positivity)
      _ = ((1 + ‖z‖) ^ 2 * ‖z‖ ^ (k - 1) * Real.exp (-(c * ‖z‖))) * (‖z‖ / (1 + ‖z‖) ^ 2) := by
          rw [hsplit]; field_simp [h1z.ne']
      _ ≤ C * (‖z‖ / (1 + ‖z‖) ^ 2) := mul_le_mul_of_nonneg_right hstep2 (by positivity)
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun z hz ↦
      False.elim (hθ0 (lt_of_le_of_lt (abs_nonneg z.arg) hz.2))⟩

lemma heatMonomial_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (k : ℕ) :
    heatMonomial θ hθ k ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) ∈ openSector θ := by simpa using ofReal_mem_openSector zero_lt_one hθ0
  have hev := congr_arg (fun f : HInftyBanachAlg (openSector θ) ↦ f.val ⟨1, h1⟩) h
  simp only [coe_heatMonomial_apply, one_pow, one_mul, ZeroMemClass.coe_zero, FunLike.coe_zero,
    Pi.zero_apply] at hev
  exact Complex.exp_ne_zero (-1) hev

/-- Non-vacuity (negative witness): for $\theta > 0$, $1 \notin H^\infty_0(\Sigma_\theta)$. -/
lemma one_notMem_hInftyZeroIdeal {θ : ℝ} (hθ : 0 < θ) :
    (1 : HInftyBanachAlg (openSector θ)) ∉ HInftyZeroIdeal θ := by
  intro hmem
  rw [mem_hInftyZeroIdeal_iff, isSectorDecay_iff_min_rpow] at hmem
  rcases hmem with ⟨s, hs, c, hc, hbound⟩
  let t : ℝ := (2 * c) ^ s⁻¹ + 1
  have ht0 : 0 < t := by positivity
  have hts : 2 * c < t ^ s := by
    have hpow : ((2 * c) ^ s⁻¹) ^ s = 2 * c := by
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one]
    exact hpow ▸ Real.rpow_lt_rpow (by positivity) (by linarith) hs
  have hmem_t : (t : ℂ) ∈ openSector θ := ofReal_mem_openSector ht0 hθ
  have h1 := hbound (t : ℂ) hmem_t
  rw [bcfZeroExtend_one_of_mem hmem_t, norm_one, norm_real, Real.norm_of_nonneg ht0.le] at h1
  have hle : (1 : ℝ) ≤ c * (t ^ s)⁻¹ := by
    rw [← Real.rpow_neg ht0.le]
    exact h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
  have hlt : c * (t ^ s)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos ht0 s)]; linarith
  linarith

/-- Non-vacuity (positive witness): for $0 < \theta < \pi$, $H^\infty_0(\Sigma_\theta)$ contains
a nonzero element. -/
lemma exists_mem_hInftyZeroIdeal_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    ∃ f : HInftyBanachAlg (openSector θ), f ∈ HInftyZeroIdeal θ ∧ f ≠ 0 :=
  ⟨sectorRegularizer θ hθ, sectorRegularizer_mem_hInftyZeroIdeal θ hθ,
    sectorRegularizer_ne_zero hθ0 hθ⟩

end CanonicalSymbols

end Complex
