module

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import PaperLib.Probability.RandomWalk.LatticeWalk.TorusHeatKernel

import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.HolderLocalLimit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Lattice Quantization and Uniform $L^1(\mathbb{T}^d)$ Local Central Limit Theorem

Develops under standard Lean axioms the coordinatewise lattice quantization map `torusFloor` from
the continuum flat torus `UnitAddTorus (Fin d)` onto the discrete torus `Fin d → ZMod N` and proves
the uniform $L^1(\mathbb{T}^d)$ Local Central Limit Theorem comparing the diffusively rescaled
discrete torus heat kernel `(N : ℝ) ^ d * discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)`
with the continuum periodic heat kernel `UnitAddTorus.torusHeatKernel d (2 * α * t)`:
1. Coordinatewise quantization `torusFloor`, measurability, origin preservation, exact grid
   recovery along `ZMod.toAddCircle`, uniform `1 / N` approximation in metric distance, and the
   exact Haar integral identity for piecewise-constant `torusFloor` pullbacks.
2. Tensor factorization of `UnitAddTorus.torusHeatKernel` into one-dimensional periodic heat
   kernels, integrated discrete exponential tail bounds via the lattice moment generating function,
   and the one-dimensional uniform $L^1(\mathbb{T}^1)$ Local Central Limit Theorem.
3. Multi-dimensional tensorization on `UnitAddTorus (Fin d)` yielding the uniform
   $L^1(\mathbb{T}^d)$ Local Central Limit Theorem in $\varepsilon$–$N_0$, `TendstoUniformlyOn`,
   and `iSup` filter forms across all dimensions `d : ℕ`.

## Main declarations

- `PaperLib.Probability.torusFloor`, `PaperLib.Probability.torusFloor_apply`,
  `PaperLib.Probability.torusFloor_zero`, `PaperLib.Probability.measurable_torusFloor`,
  `PaperLib.Probability.torusFloor_toAddCircle`.
- `PaperLib.Probability.dist_toAddCircle_torusFloor_apply_le`,
  `PaperLib.Probability.dist_toAddCircle_torusFloor_le`,
  `PaperLib.Probability.integrable_torusFloor_comp`, `PaperLib.Probability.integral_torusFloor_eq`.
- `PaperLib.Probability.torusHeatKernel_eq_prod`,
  `PaperLib.Probability.exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt`.
- `PaperLib.Probability.tendstoUniformlyOn_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel`
  and `PaperLib.Probability.tendsto_iSup_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel`.

## References

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  `DOI: 10.1002/9780470316962`.
- D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  `DOI: 10.1090/mbk/058`.
- P. Diaconis and L. Saloff-Coste, *Nash inequalities for finite Markov chains*, J. Theor. Probab.
  **9** (1996), 459–510, `DOI: 10.1007/bf02214660`.
- P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. **6** (1996), 695–750, `DOI: 10.1214/aoap/1034968224`.
* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace PaperLib.Probability

open MeasureTheory ProbabilityTheory.DiscreteHeat Filter Set
open scoped Topology Finset Real

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### 1. Lattice Quantization on `UnitAddTorus (Fin d)` and Piecewise Haar Integration -/

/-- Coordinatewise lattice quantization of `UnitAddTorus (Fin d)` onto `Fin d → ZMod N`, sending
each coordinate `x m ∈ ℝ / ℤ` via its canonical `[0, 1)` lift to `⌊N * x̃_m⌋ mod N`. -/
def torusFloor {d : ℕ} (N : ℕ) (x : UnitAddTorus (Fin d)) : Fin d → ZMod N :=
  fun m ↦ (⌊(N : ℝ) * (AddCircle.equivIco 1 0 (x m) : ℝ)⌋ : ZMod N)

/-- Coordinatewise evaluation of `torusFloor`. -/
theorem torusFloor_apply {d : ℕ} (N : ℕ) (x : UnitAddTorus (Fin d)) (m : Fin d) :
    torusFloor N x m = (⌊(N : ℝ) * (AddCircle.equivIco 1 0 (x m) : ℝ)⌋ : ZMod N) := by rfl

private abbrev circleFloor (N : ℕ) (u : UnitAddCircle) : ZMod N :=
  (⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ : ZMod N)

private lemma measurable_circleFloor (N : ℕ) : Measurable (circleFloor N) :=
  (measurable_of_countable (Int.cast : ℤ → ZMod N)).comp <| Int.measurable_floor.comp <|
    (measurable_const.mul measurable_subtypeVal).comp (AddCircle.measurableEquivIco 1 0).measurable

/-- The lattice quantization `torusFloor N` maps the torus origin `0` to `0`. -/
@[simp, grind =]
theorem torusFloor_zero {d : ℕ} (N : ℕ) : torusFloor (d := d) N 0 = 0 := by
  ext m
  rw [torusFloor_apply, Pi.zero_apply, Pi.zero_apply, ← QuotientAddGroup.mk_zero,
    AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨le_rfl, by norm_num⟩]
  simp

/-- Measurability of the lattice quantization map `torusFloor N`. -/
@[fun_prop]
theorem measurable_torusFloor {d : ℕ} (N : ℕ) : Measurable (torusFloor (d := d) N) :=
  measurable_pi_iff.mpr fun m ↦ (measurable_circleFloor N).comp (measurable_pi_apply m)

private lemma circleFloor_val_cast_int {N : ℕ} [NeZero N] (u : UnitAddCircle) :
    ((circleFloor N u).val : ℤ) = ⌊(N : ℝ) * (AddCircle.equivIco 1 0 u : ℝ)⌋ := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set r : ℝ := (AddCircle.equivIco 1 0 u : ℝ)
  have hr0 : 0 ≤ r := (AddCircle.equivIco 1 0 u).property.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco 1 0 u).property.2
  set k : ℤ := ⌊(N : ℝ) * r⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hN_real.le hr0)
  have hkN : k < (N : ℤ) := Int.floor_lt.mpr (by simpa using mul_lt_of_lt_one_right hN_real hr1)
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hzmod : (k : ZMod N) = (k.toNat : ZMod N) := by
    conv_lhs => rw [← hk_eq, Int.cast_natCast]
  change ((k : ZMod N).val : ℤ) = k
  conv_lhs => rw [hzmod, ZMod.val_natCast_of_lt (by omega)]
  exact hk_eq

/-- Exact grid recovery: `torusFloor N` is a left inverse to coordinatewise `ZMod.toAddCircle`. -/
@[simp]
theorem torusFloor_toAddCircle {d N : ℕ} [NeZero N] (i : Fin d → ZMod N) :
    torusFloor N (fun m ↦ ZMod.toAddCircle (i m)) = i := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  ext m
  have hmem : ((i m).val : ℝ) / (N : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hN_pos]; exact Nat.cast_lt.mpr (ZMod.val_lt (i m))⟩
  rw [torusFloor_apply, ZMod.toAddCircle_apply,
    AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) hmem]
  dsimp only
  rw [mul_div_cancel₀ _ hN_pos.ne', Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Coordinatewise `1 / N` approximation bound for `ZMod.toAddCircle (torusFloor N x m)`. -/
theorem dist_toAddCircle_torusFloor_apply_le {d : ℕ} (N : ℕ) [NeZero N]
    (x : UnitAddTorus (Fin d)) (m : Fin d) :
    dist (ZMod.toAddCircle (torusFloor N x m)) (x m) ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let r : ℝ := (AddCircle.equivIco 1 0 (x m) : ℝ)
  have hxm : ((r : ℝ) : UnitAddCircle) = x m := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  change dist (ZMod.toAddCircle (⌊(N : ℝ) * r⌋ : ZMod N)) (x m) ≤ 1 / (N : ℝ)
  rw [ZMod.toAddCircle_intCast, ← hxm, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hrd : |((⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) - r) -
      round ((⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) - r)| ≤
      |(⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) - r| := by
    simpa using round_le ((⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) - r) 0
  refine hrd.trans ?_
  have hle : (⌊(N : ℝ) * r⌋ : ℝ) ≤ (N : ℝ) * r := Int.floor_le _
  have hlt : (N : ℝ) * r < (⌊(N : ℝ) * r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : r - 1 / (N : ℝ) ≤ (⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos, sub_mul, one_div, inv_mul_cancel₀ hN_pos.ne']; linarith
  have h2 : (⌊(N : ℝ) * r⌋ : ℝ) / (N : ℝ) ≤ r := (div_le_iff₀ hN_pos).mpr (by linarith)
  have hN_inv : 0 ≤ 1 / (N : ℝ) := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform `1 / N` metric approximation of `x : UnitAddTorus (Fin d)` by its quantized grid lift
`fun m ↦ ZMod.toAddCircle (torusFloor N x m)`. -/
theorem dist_toAddCircle_torusFloor_le {d : ℕ} (N : ℕ) [NeZero N] (x : UnitAddTorus (Fin d)) :
    dist (fun m ↦ ZMod.toAddCircle (torusFloor N x m)) x ≤ 1 / (N : ℝ) :=
  (dist_pi_le_iff (by positivity)).mpr (dist_toAddCircle_torusFloor_apply_le N x)

private def circleCellInd (N : ℕ) (r : ZMod N) (u : UnitAddCircle) : ℝ :=
  if circleFloor N u = r then 1 else 0

private lemma circleCellInd_eq_indicator (N : ℕ) (r : ZMod N) :
    circleCellInd N r =
      ({u : UnitAddCircle | circleFloor N u = r}).indicator (fun _ ↦ (1 : ℝ)) := by
  ext u; by_cases h : circleFloor N u = r <;> simp [circleCellInd, h]

private lemma integrable_circleCellInd (N : ℕ) (r : ZMod N) : Integrable (circleCellInd N r) := by
  rw [circleCellInd_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator (measurable_circleFloor N (measurableSet_singleton r))

private lemma integral_circleCellInd_eq {N : ℕ} [NeZero N] (r : ZMod N) :
    ∫ u : UnitAddCircle, circleCellInd N r u = (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcell_ge (k : ZMod N) : (N : ℝ)⁻¹ ≤ ∫ u : UnitAddCircle, circleCellInd N k u := by
    let S : Set UnitAddCircle := {u | circleFloor N u = k}
    have hS : MeasurableSet S := measurable_circleFloor N (measurableSet_singleton k)
    rw [circleCellInd_eq_indicator, integral_indicator_const _ hS, smul_eq_mul, mul_one,
      Measure.real_def]
    let J : Set ℝ := Ioo ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))
    have hJ_sub : J ⊆ (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Ioc 0 (0 + 1) := fun a ha ↦ by
      have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha.1
      have ha1 : a < 1 := ha.2.trans_le <| (div_le_one hN_pos).mpr (by exact_mod_cast ZMod.val_lt k)
      refine ⟨?_, ⟨ha0, by linarith⟩⟩
      change circleFloor N (a : UnitAddCircle) = k
      have heq : (AddCircle.equivIco (1 : ℝ) 0 (a : UnitAddCircle) : ℝ) = a := by
        rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨ha0.le, by linarith⟩]
      have hfl : ⌊(N : ℝ) * a⌋ = (k.val : ℤ) := Int.floor_eq_iff.mpr
        ⟨by simpa [mul_comm] using ((div_lt_iff₀ hN_pos).mp ha.1).le,
         by simpa [mul_comm] using (lt_div_iff₀ hN_pos).mp ha.2⟩
      simp [circleFloor, heq, hfl]
    have hpre : volume S = volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ Ioc 0 (0 + 1)) := by
      rw [← (UnitAddCircle.measurePreserving_mk 0).measure_preimage hS.nullMeasurableSet,
        Measure.restrict_apply (AddCircle.measurable_mk' hS)]
    have hvolJ : volume J = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [Real.volume_Ioo]; congr 1; field_simp [hN_pos.ne']; ring
    exact (ENNReal.toReal_ofReal (by positivity : 0 ≤ (N : ℝ)⁻¹)) ▸
      ENNReal.toReal_mono (measure_ne_top volume S) (hpre ▸ hvolJ ▸ measure_mono hJ_sub)
  have hsum_eq : (∑ k : ZMod N, ∫ u : UnitAddCircle, circleCellInd N k u) =
      ∑ _k : ZMod N, (N : ℝ)⁻¹ := by
    rw [← integral_finset_sum' Finset.univ (fun k _ ↦ integrable_circleCellInd N k)]
    simp_rw [show ∀ u : UnitAddCircle, (∑ k : ZMod N, circleCellInd N k u) = 1 from
      fun u ↦ by simp [circleCellInd]]
    simp [hN_pos.ne']
  exact ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hcell_ge k).mp hsum_eq.symm r
    (Finset.mem_univ r)).symm

private lemma torusFloor_comp_eq_sum {d N : ℕ} [NeZero N] (g : (Fin d → ZMod N) → ℝ)
    (y : UnitAddTorus (Fin d)) :
    g (torusFloor N y) =
      ∑ j : Fin d → ZMod N, g j * ∏ m : Fin d, circleCellInd N (j m) (y m) := by
  have hprod (j : Fin d → ZMod N) :
      (∏ m : Fin d, circleCellInd N (j m) (y m)) = if torusFloor N y = j then 1 else 0 := by
    by_cases hj : torusFloor N y = j
    · subst hj; simp [circleCellInd, circleFloor, torusFloor_apply]
    · obtain ⟨m, hm⟩ : ∃ m : Fin d, torusFloor N y m ≠ j m := by
        contrapose! hj; ext m; exact hj m
      rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (ite_eq_right_iff.mpr fun h ↦ (hm h).elim)
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  simp

/-- Any function on `Fin d → ZMod N` pulled back along `torusFloor N` is Haar-integrable on
`UnitAddTorus (Fin d)`. -/
theorem integrable_torusFloor_comp {d N : ℕ} [NeZero N] (g : (Fin d → ZMod N) → ℝ) :
    Integrable (fun y : UnitAddTorus (Fin d) ↦ g (torusFloor N y)) := by
  rw [funext (torusFloor_comp_eq_sum g)]
  refine integrable_finset_sum' Finset.univ fun j _ ↦ Integrable.const_mul ?_ (g j)
  have hpi := Integrable.fintype_prod (f := fun m ↦ circleCellInd N (j m)) fun m ↦
    integrable_circleCellInd N (j m)
  rwa [← volume_pi] at hpi

/-- Exact Haar integral identity for piecewise-constant pullbacks along `torusFloor N`. -/
theorem integral_torusFloor_eq {d N : ℕ} [NeZero N] (g : (Fin d → ZMod N) → ℝ) :
    (∫ y : UnitAddTorus (Fin d), g (torusFloor N y)) =
      ((N : ℝ) ^ d)⁻¹ * ∑ j : Fin d → ZMod N, g j := by
  have hprod_int (j : Fin d → ZMod N) :
      Integrable (fun y : UnitAddTorus (Fin d) ↦ ∏ m : Fin d, circleCellInd N (j m) (y m)) := by
    have hpi := Integrable.fintype_prod (f := fun m ↦ circleCellInd N (j m)) fun m ↦
      integrable_circleCellInd N (j m)
    rwa [← volume_pi] at hpi
  simp_rw [torusFloor_comp_eq_sum g]
  rw [integral_finset_sum' Finset.univ fun j _ ↦ (hprod_int j).const_mul (g j)]
  have hterm (j : Fin d → ZMod N) :
      (∫ y : UnitAddTorus (Fin d), g j * ∏ m : Fin d, circleCellInd N (j m) (y m)) =
        g j * ((N : ℝ) ^ d)⁻¹ := by
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun m ↦ circleCellInd N (j m))]
    simp_rw [integral_circleCellInd_eq]
    rw [Finset.prod_const, Finset.card_fin, inv_pow]
  simp_rw [hterm, ← Finset.sum_mul, mul_comm]

private lemma integral_circleFloor_eq {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    (∫ u : UnitAddCircle, h (circleFloor N u)) = (N : ℝ)⁻¹ * ∑ r : ZMod N, h r := by
  simp_rw [show ∀ u : UnitAddCircle, h (circleFloor N u) = ∑ r : ZMod N, h r * circleCellInd N r u
    from fun u ↦ by simp [circleCellInd]]
  rw [integral_finset_sum' Finset.univ fun r _ ↦ (integrable_circleCellInd N r).const_mul (h r)]
  simp_rw [integral_const_mul, integral_circleCellInd_eq, ← Finset.sum_mul, mul_comm]

private lemma integrable_circleFloor_comp {N : ℕ} [NeZero N] (h : ZMod N → ℝ) :
    Integrable (fun u : UnitAddCircle ↦ h (circleFloor N u)) := by
  rw [show (fun u : UnitAddCircle ↦ h (circleFloor N u)) =
    fun u ↦ ∑ r : ZMod N, h r * circleCellInd N r u from funext fun u ↦ by simp [circleCellInd]]
  exact integrable_finset_sum' Finset.univ fun r _ ↦ (integrable_circleCellInd N r).const_mul (h r)

/-! ### 2. Tensor Factorization of `torusHeatKernel` and 1D Local Central Limit Theorem -/

private def circleHeatKernel (s : ℝ) (u : UnitAddCircle) : ℝ :=
  UnitAddTorus.torusHeatKernel 1 s (fun _ : Fin 1 ↦ u)

private lemma summable_and_tsum_exp_neg_abs_int :
    Summable (fun z : ℤ ↦ Real.exp (-|(z : ℝ)|)) ∧
      (∑' z : ℤ, Real.exp (-|(z : ℝ)|)) ≤ 4 := by
  have hpos : HasSum (fun n : ℕ ↦ (Real.exp (-1)) ^ n) ((1 - Real.exp (-1))⁻¹) :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have heq : (fun z : ℤ ↦ Real.exp (-|(z : ℝ)|)) =
      Int.rec (fun n : ℕ ↦ (Real.exp (-1)) ^ n)
        (fun n : ℕ ↦ Real.exp (-1) * (Real.exp (-1)) ^ n) := by
    ext (n | n)
    · change Real.exp (-|((n : ℤ) : ℝ)|) = (Real.exp (-1)) ^ n
      rw [Int.cast_natCast, abs_of_nonneg
          (Nat.cast_nonneg _), ← Real.exp_natCast_mul]; congr 1; ring
    · change Real.exp (-|((Int.negSucc n) : ℝ)|) = Real.exp (-1) * (Real.exp (-1)) ^ n
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, abs_neg, abs_of_nonneg (by positivity),
        ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have hsum : Summable (fun z : ℤ ↦ Real.exp (-|(z : ℝ)|)) := by
    rw [heq]; exact Summable.int_rec hpos.summable (hpos.summable.mul_left _)
  refine ⟨hsum, ?_⟩
  rw [heq, tsum_int_rec hpos.summable (hpos.summable.mul_left _), tsum_mul_left, hpos.tsum_eq]
  have hexp_inv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv_le : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
    rw [← inv_inv (2 : ℝ), inv_le_inv₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hmul_le : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ ≤ (1 / 2) * 2 :=
    mul_le_mul hexp_inv hinv_le (inv_nonneg.mpr (by linarith)) (by norm_num)
  linarith

private lemma summable_heatKernel_shift_int {s : ℝ} (hs : 0 < s) (r : ℝ) :
    Summable fun z : ℤ ↦ TauCeti.heatKernel s (r + (z : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (8 * s + |r| + 2)
  set C : ℝ := (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * Real.exp ((M : ℝ) + 1)
  refine Summable.of_nonneg_of_le (fun z ↦ (TauCeti.heatKernel_pos hs (r + (z : ℝ))).le)
    (fun z ↦ ?_) (summable_and_tsum_exp_neg_abs_int.1.mul_left C)
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, show -(r + (z : ℝ)) ^ 2 / (4 * s) =
      -((r + (z : ℝ)) ^ 2 / (4 * s)) by ring]
  dsimp only [C]; rw [mul_assoc ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ))), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  by_cases hz : |(z : ℝ)| ≤ (M : ℝ) + 1
  · linarith [show 0 ≤ (r + (z : ℝ)) ^ 2 / (4 * s) by positivity]
  · push Not at hz
    have hrz : |(z : ℝ)| - |r| ≤ |r + (z : ℝ)| := by
      have htri := abs_add_le (-r) (r + (z : ℝ))
      rw [neg_add_cancel_left, abs_neg] at htri; linarith
    have hsq : 8 * s * (|(z : ℝ)| - |r|) ≤ (r + (z : ℝ)) ^ 2 := by
      rw [← sq_abs (r + (z : ℝ)), sq]
      exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
        (mul_self_le_mul_self (by linarith) hrz)
    have hdiv : 2 * (|(z : ℝ)| - |r|) ≤ (r + (z : ℝ)) ^ 2 / (4 * s) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

private lemma heatKernel_euclidean_eq_prod {d : ℕ} {s : ℝ} (hs : 0 < s) (v : Fin d → ℝ) :
    TauCeti.heatKernel s (WithLp.toLp 2 v) = ∏ i : Fin d, TauCeti.heatKernel s (v i) := by
  have h4s : 0 < 4 * Real.pi * s := by positivity
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, hnorm]
  simp_rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul h4s.le, ← Real.exp_sum]
  congr 1
  · congr 1; ring
  · congr 1; rw [neg_div, Finset.sum_div]
    exact (Finset.sum_neg_distrib _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma summable_and_tsum_pi_prod :
    ∀ (d : ℕ) (f : Fin d → ℤ → ℝ), (∀ i z, 0 ≤ f i z) → (∀ i, Summable (f i)) →
      Summable (fun m : Fin d → ℤ ↦ ∏ i : Fin d, f i (m i)) ∧
        (∑' m : Fin d → ℤ, ∏ i : Fin d, f i (m i)) = ∏ i : Fin d, ∑' z : ℤ, f i z
  | 0, f, _, _ => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype (L := .unconditional _)]
      simp
  | d + 1, f, hnn, hsum => by
      obtain ⟨hsum_tail, htsum_tail⟩ := summable_and_tsum_pi_prod d (fun j ↦ f j.succ)
        (fun j z ↦ hnn j.succ z) (fun j ↦ hsum j.succ)
      let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℤ) 0).toEquiv.symm
      have he_prod (p : ℤ × (Fin d → ℤ)) :
          (∏ i : Fin (d + 1), f i (e p i)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
        dsimp only [e]; rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hprod_sum : Summable (fun p : ℤ × (Fin d → ℤ) ↦
          f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) :=
        Summable.mul_of_nonneg (hsum 0) hsum_tail (fun z ↦ hnn 0 z)
          (fun m' ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (m' j))
      refine ⟨e.summable_iff.mp (hprod_sum.congr fun p ↦ (he_prod p).symm), ?_⟩
      rw [← e.tsum_eq (fun m : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), f i (m i))]
      simp_rw [he_prod]
      rw [hprod_sum.tsum_prod]
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right, htsum_tail, Fin.prod_univ_succ]

/-- Tensor product factorization of `UnitAddTorus.torusHeatKernel d s w` into `d` copies of the
one-dimensional periodic heat kernel `UnitAddTorus.torusHeatKernel 1 s`. -/
theorem torusHeatKernel_eq_prod {d : ℕ} {s : ℝ} (hs : 0 < s) (w : UnitAddTorus (Fin d)) :
    UnitAddTorus.torusHeatKernel d s w =
      ∏ i : Fin d, UnitAddTorus.torusHeatKernel 1 s (fun _ : Fin 1 ↦ w i) := by
  let f : Fin d → ℤ → ℝ := fun i z ↦
    TauCeti.heatKernel s ((AddCircle.equivIco 1 0 (w i) : ℝ) + (z : ℝ))
  have h1D (u : UnitAddCircle) :
      UnitAddTorus.torusHeatKernel 1 s (fun _ : Fin 1 ↦ u) =
        ∑' z : ℤ, TauCeti.heatKernel s ((AddCircle.equivIco 1 0 u : ℝ) + (z : ℝ)) := by
    rw [UnitAddTorus.torusHeatKernel_def]
    simp_rw [heatKernel_euclidean_eq_prod hs, Fin.prod_univ_one]
    refine (tsum_congr fun m : Fin 1 → ℤ ↦ by simp [Equiv.funUnique_apply]).trans
      ((Equiv.funUnique (Fin 1) ℤ).tsum_eq fun z : ℤ ↦
        TauCeti.heatKernel s ((AddCircle.equivIco 1 0 u : ℝ) + (z : ℝ)))
  rw [UnitAddTorus.torusHeatKernel_def]
  simp_rw [heatKernel_euclidean_eq_prod hs]
  rw [(summable_and_tsum_pi_prod d f (fun _ _ ↦ (TauCeti.heatKernel_pos hs _).le)
    (fun _ ↦ summable_heatKernel_shift_int hs _)).2]
  exact Finset.prod_congr rfl fun i _ ↦ (h1D (w i)).symm

private lemma circleHeatKernel_coe_sub {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    circleHeatKernel s (((a - b : ℝ) : UnitAddCircle)) =
      ∑' z : ℤ, TauCeti.heatKernel s ((a + (z : ℝ)) - b) := by
  dsimp only [circleHeatKernel]
  rw [UnitAddTorus.torusHeatKernel_coe s (WithLp.toLp 2 (fun _ : Fin 1 ↦ a - b))]
  have hpt (m : Fin 1 → ℤ) :
      TauCeti.heatKernel s (WithLp.toLp 2 (fun _ : Fin 1 ↦ a - b) +
          WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ))) =
        TauCeti.heatKernel s ((a + (m 0 : ℝ)) - b) := by
    have hv : WithLp.toLp 2 (fun _ : Fin 1 ↦ a - b) + WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (a + (m 0 : ℝ)) - b) := by ext i; fin_cases i; simp; ring
    rw [hv, heatKernel_euclidean_eq_prod hs, Fin.prod_univ_one]
  simp_rw [hpt]
  refine (tsum_congr fun m : Fin 1 → ℤ ↦ by simp [Equiv.funUnique_apply]).trans
    ((Equiv.funUnique (Fin 1) ℤ).tsum_eq fun z : ℤ ↦
      TauCeti.heatKernel s ((a + (z : ℝ)) - b))

private lemma integral_circleHeatKernel_sub {s : ℝ} (hs : 0 < s) (x : UnitAddCircle) :
    (∫ y : UnitAddCircle, circleHeatKernel s (x - y)) = 1 := by
  rw [integral_sub_left_eq_self _ volume x,
    ← Fin.prod_univ_one (fun _ : Fin 1 ↦ ∫ y : UnitAddCircle, circleHeatKernel s y),
    ← integral_fintype_prod_volume_eq_prod (fun _ : Fin 1 ↦ circleHeatKernel s)]
  dsimp only [circleHeatKernel]
  simp_rw [← torusHeatKernel_eq_prod hs]
  exact UnitAddTorus.integral_torusHeatKernel hs

private lemma cosh_inv_nat_sub_one_mul_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (Real.cosh (N : ℝ)⁻¹ - 1) * (N : ℝ) ^ 2 ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set u : ℝ := (N : ℝ)⁻¹
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)
  have hexp_le (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have hb := Real.exp_bound hx (n := 3) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      at hb
    simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      div_one, zero_add] at hb
    have hcube : |x| ^ 3 ≤ x ^ 2 := by
      calc |x| ^ 3 = x ^ 2 * |x| := by rw [ ← sq_abs x]; ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    nlinarith [(abs_sub_le_iff.mp hb).1]
  have h1 := hexp_le u (by rwa [abs_of_nonneg hu0])
  have h2 := hexp_le (-u) (by rwa [abs_neg, abs_of_nonneg hu0])
  calc (Real.cosh u - 1) * (N : ℝ) ^ 2
      ≤ u ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by rw [Real.cosh_eq]; nlinarith)
        (sq_nonneg _)
    _ = 1 := by dsimp [u]; field_simp [hN_pos.ne']

private lemma discrete_tail_sum_le {N : ℕ} [NeZero N] {α t τ : ℝ} (hα : 0 < α)
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (M : ℕ) (i : ZMod N) :
    let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    (N : ℝ)⁻¹ * (∑ r : ZMod N, ∑' z : ℤ,
      if z ∈ S then (0 : ℝ) else
        (N : ℝ) * discreteHeatKernel (4 * α) ((N : ℝ) ^ 2 * t)
          ((i.val : ℤ) - (r.val : ℤ) + (N : ℤ) * z)) ≤
      2 * Real.exp (-(M : ℝ) + 4 * α * τ) := by
  intro S
  have hN1 : 1 ≤ N := NeZero.pos N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let p : ℤ → ℝ := discreteHeatKernel (4 * α) ((N : ℝ) ^ 2 * t)
  let e : ZMod N × ℤ → ℤ := fun q ↦ (i.val : ℤ) - (q.1.val : ℤ) + (N : ℤ) * q.2
  have he_inj : Function.Injective e := fun ⟨r₁, z₁⟩ ⟨r₂, z₂⟩ heq ↦ by
    have hmod : i - ((e (r₁, z₁) : ℤ) : ZMod N) = i - ((e (r₂, z₂) : ℤ) : ZMod N) := by
      rw [heq]
    have hr : r₁ = r₂ := by simpa [e] using hmod
    subst hr
    exact Prod.ext rfl (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)) (add_left_cancel heq))
  let g : ZMod N × ℤ → ℝ := fun q ↦ if q.2 ∈ S then 0 else p (e q)
  let h : ℤ → ℝ := fun ℓ ↦ if (N : ℝ) * (M : ℝ) ≤ |(ℓ : ℝ)| then p ℓ else 0
  have hp_nn (ℓ : ℤ) : 0 ≤ p ℓ := discreteHeatKernel_nonneg _ _ ℓ
  have hp_sum : Summable p := summable_discreteHeatKernel _ _
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun q ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact hp_nn _])
    (fun q ↦ by dsimp [g]; split_ifs <;> [exact hp_nn _; exact le_rfl])
    (hp_sum.comp_injective he_inj)
  have hh_sum : Summable h := Summable.of_nonneg_of_le
    (fun ℓ ↦ by dsimp [h]; split_ifs <;> [exact hp_nn _; exact le_rfl])
    (fun ℓ ↦ by dsimp [h]; split_ifs <;> [exact le_rfl; exact hp_nn _]) hp_sum
  have hpull (r : ZMod N) :
      (∑' z : ℤ, if z ∈ S then (0 : ℝ) else (N : ℝ) * p (e (r, z))) =
        (N : ℝ) * ∑' z : ℤ, g (r, z) := by
    rw [← tsum_mul_left]; exact tsum_congr fun z ↦ by dsimp [g]; split_ifs <;> ring
  change (N : ℝ)⁻¹ * (∑ r : ZMod N, ∑' z : ℤ,
    if z ∈ S then (0 : ℝ) else (N : ℝ) * p (e (r, z))) ≤ _
  simp_rw [hpull, ← Finset.mul_sum, inv_mul_cancel_left₀ hN_pos.ne']
  rw [← tsum_fintype (L := .unconditional _), ← hg_sum.tsum_prod]
  have hgh (q : ZMod N × ℤ) : g q ≤ h (e q) := by
    dsimp only [g, h]
    by_cases hq : q.2 ∈ S
    · simp only [hq, ↓reduceIte]; split_ifs <;> [exact hp_nn _; exact le_rfl]
    · have hge : (N : ℝ) * (M : ℝ) ≤ |(e q : ℝ)| := by
        have hz_gt : (M : ℤ) < |q.2| := by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
          rcases hq with h1 | h2
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        have hz_ge : (M : ℝ) + 1 ≤ |(q.2 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.add_one_le_iff.mpr hz_gt
        have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
        have hr0 : (0 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_nonneg q.1.val
        have hi_lt : (i.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt i)
        have hr_lt : (q.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt q.1)
        have hdiff_le : |(i.val : ℝ) - (q.1.val : ℝ)| ≤ (N : ℝ) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        dsimp only [e]; push_cast
        have htri := abs_add_le (-((i.val : ℝ) - (q.1.val : ℝ)))
          (((i.val : ℝ) - (q.1.val : ℝ)) + (N : ℝ) * (q.2 : ℝ))
        rw [neg_add_cancel_left, abs_neg, abs_mul, abs_of_pos hN_pos] at htri
        nlinarith
      simp only [hq, hge, ↓reduceIte, le_rfl]
  have hle_tsum : (∑' q : ZMod N × ℤ, g q) ≤ ∑' ℓ : ℤ, h ℓ :=
    hg_sum.tsum_le_tsum_of_inj e he_inj
      (fun ℓ _ ↦ by dsimp [h]; split_ifs <;> [exact hp_nn _; exact le_rfl]) hgh hh_sum
  refine hle_tsum.trans ?_
  let β : ℝ := (N : ℝ)⁻¹
  have hmarkov (ℓ : ℤ) : h ℓ ≤ Real.exp (-(M : ℝ)) * (p ℓ * Real.exp (β * |(ℓ : ℝ)|)) := by
    dsimp only [h]
    split_ifs with hℓ
    · have hexp1 : 1 ≤ Real.exp (-(M : ℝ)) * Real.exp (β * |(ℓ : ℝ)|) := by
        rw [← Real.exp_add]; refine Real.one_le_exp ?_
        have hmul : (M : ℝ) ≤ β * |(ℓ : ℝ)| := by
          dsimp [β]; rw [inv_mul_eq_div, le_div_iff₀ hN_pos, mul_comm]; exact hℓ
        linarith
      nlinarith [hp_nn ℓ]
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp_nn ℓ) (Real.exp_pos _).le)
  have hdom : Summable (fun ℓ : ℤ ↦ Real.exp (-(M : ℝ)) * (p ℓ * Real.exp (β * |(ℓ : ℝ)|))) :=
    (summable_discreteHeatKernel_mul_exp_abs (4 * α) ((N : ℝ) ^ 2 * t) β).mul_left _
  calc (∑' ℓ : ℤ, h ℓ)
      ≤ Real.exp (-(M : ℝ)) * ∑' ℓ : ℤ, p ℓ * Real.exp (β * |(ℓ : ℝ)|) :=
        (hh_sum.tsum_le_tsum hmarkov hdom).trans_eq tsum_mul_left
    _ ≤ Real.exp (-(M : ℝ)) *
          (2 * Real.exp ((4 * α) * (Real.cosh β - 1) * ((N : ℝ) ^ 2 * t))) :=
        mul_le_mul_of_nonneg_left
          (tsum_discreteHeatKernel_mul_exp_abs_le (by positivity) (by positivity) β)
          (Real.exp_pos _).le
    _ = 2 * Real.exp (-(M : ℝ) + 4 * α * t * ((Real.cosh β - 1) * (N : ℝ) ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-(M : ℝ) + 4 * α * τ) := by
        gcongr 2 * Real.exp ?_
        dsimp only [β]
        have hc := cosh_inv_nat_sub_one_mul_sq_le hN1
        have h1 : (4 * α * t) * ((Real.cosh (N : ℝ)⁻¹ - 1) * (N : ℝ) ^ 2) ≤ (4 * α * t) * 1 :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        have h2 : 4 * α * t ≤ 4 * α * τ := mul_le_mul_of_nonneg_left htτ (by positivity)
        linarith

private lemma tsum_split_finset {f : ℤ → ℝ} (hf : Summable f) (S : Finset ℤ) :
    (∑' z : ℤ, f z) = (∑ z ∈ S, f z) + ∑' z : ℤ, if z ∈ S then 0 else f z := by
  have h1 : Summable (fun z : ℤ ↦ if z ∈ S then f z else 0) :=
    summable_of_ne_finset_zero fun _ hz ↦ ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  have h2 : Summable (fun z : ℤ ↦ if z ∈ S then 0 else f z) :=
    (hf.sub h1).congr fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]
  have hadd : f = fun z : ℤ ↦ (if z ∈ S then f z else 0) + (if z ∈ S then 0 else f z) := by
    ext z; by_cases hz : z ∈ S <;> simp [hz]
  conv_lhs => rw [hadd]
  rw [h1.tsum_add h2, tsum_eq_sum fun _ hz ↦ ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]

private lemma abs_heatKernel_shift_floor_lt {α ε t δ a b : ℝ} {M N : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (htε : ε ≤ t) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hN_pos : 0 < (N : ℝ))
    (hN_gt : (8 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) * (2 * ((M : ℝ) + 2)) /
      (8 * α * ε * δ) < (N : ℝ))
    (hδ : 0 < δ) {z : ℤ} (hz : z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    |TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ)) -
      TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)| < δ := by
  have ht_pos : 0 < t := hε.trans_le htε
  set C₀ : ℝ := (8 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  set w₁ : ℝ := (a + (z : ℝ)) - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ)
  set w₂ : ℝ := (a + (z : ℝ)) - b
  have hz_abs : |(z : ℝ)| ≤ (M : ℝ) := by
    rw [Finset.mem_Icc] at hz; exact abs_le.mpr ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
  have hfl_nn : (0 : ℝ) ≤ (⌊(N : ℝ) * b⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  have hbN0 : 0 ≤ (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ) := div_nonneg hfl_nn hN_pos.le
  have hbN1 : (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ) ≤ b :=
    (div_le_iff₀ hN_pos).mpr (by linarith [Int.floor_le ((N : ℝ) * b)])
  have hw1_abs : |w₁| ≤ (M : ℝ) + 2 := abs_le.mpr
    ⟨by dsimp [w₁]; linarith [(abs_le.mp hz_abs).1],
     by dsimp [w₁]; linarith [(abs_le.mp hz_abs).2]⟩
  have hw2_abs : |w₂| ≤ (M : ℝ) + 2 := abs_le.mpr
    ⟨by dsimp [w₂]; linarith [(abs_le.mp hz_abs).1],
     by dsimp [w₂]; linarith [(abs_le.mp hz_abs).2]⟩
  have hw_diff : |w₁ - w₂| ≤ 1 / (N : ℝ) := by
    have hsub_le : b - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
      linarith [Int.lt_floor_add_one ((N : ℝ) * b)]
    rw [show w₁ - w₂ = b - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ) by dsimp [w₁, w₂]; ring,
      abs_of_nonneg (sub_nonneg.mpr hbN1)]
    exact hsub_le
  have hsq_diff : |w₁ ^ 2 - w₂ ^ 2| ≤ 2 * ((M : ℝ) + 2) / (N : ℝ) := by
    rw [show w₁ ^ 2 - w₂ ^ 2 = (w₁ - w₂) * (w₁ + w₂) by ring, abs_mul]
    have hsum_w : |w₁ + w₂| ≤ 2 * ((M : ℝ) + 2) := (abs_add_le w₁ w₂).trans (by linarith)
    exact (mul_le_mul hw_diff hsum_w (abs_nonneg _) (by positivity)).trans_eq
      (by rw [one_div]; ring)
  have hhk_eq (w : ℝ) : TauCeti.heatKernel (2 * α * t) w =
      (8 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(w ^ 2 / (8 * α * t))) := by
    have h := tauCeti_heatKernel_half_mul_eq (4 * α) t w
    rw [show (4 * α) * t / 2 = 2 * α * t by ring,
      show 2 * Real.pi * (4 * α) * t = 8 * Real.pi * α * t by ring,
      show 2 * (4 * α) * t = 8 * α * t by ring, neg_div] at h
    exact h
  have hpref_le : (8 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) ≤ C₀ :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left htε (by positivity : 0 ≤ 8 * Real.pi * α)) (by norm_num)
  have hexp_diff :
      |Real.exp (-(w₁ ^ 2 / (8 * α * t))) - Real.exp (-(w₂ ^ 2 / (8 * α * t)))| ≤
        2 * ((M : ℝ) + 2) / (8 * α * ε * (N : ℝ)) := by
    have h1 := abs_exp_neg_sub_exp_neg_le_rpow (A := w₁ ^ 2 / (8 * α * t))
      (B := w₂ ^ 2 / (8 * α * t)) (by positivity) (by positivity) (u := 1) ⟨zero_le_one, le_rfl⟩
    rw [Real.rpow_one, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 8 * α * t)] at h1
    refine h1.trans ((div_le_div_of_nonneg_right hsq_diff (by positivity)).trans ?_)
    rw [div_div, mul_comm (N : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htε (by positivity)) hN_pos.le)
  rw [hhk_eq w₁, hhk_eq w₂, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine ((mul_le_mul hpref_le hexp_diff (abs_nonneg _) hC₀_pos.le).trans_eq
    (by rw [← mul_div_assoc])).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)] at hN_gt ⊢
  linarith

private lemma continuum_tail_tsum_le {α ε τ t a b : ℝ} {M : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (ht : t ∈ Icc ε τ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hM1 : 16 * α * τ + 2 < (M : ℝ)) :
    (∑' z : ℤ, if z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then (0 : ℝ)
      else TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)) ≤
      4 * (8 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) * Real.exp (-((M : ℝ) - 1)) := by
  have ht_pos : 0 < t := hε.trans_le ht.1
  have hτ_pos : 0 < τ := ht_pos.trans_le ht.2
  have hs_pos : 0 < 2 * α * t := by positivity
  set C₀ : ℝ := (8 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hterm_c (z : ℤ) :
      (if z ∈ S then 0 else TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)) ≤
        (C₀ * Real.exp (-((M : ℝ) - 1))) * Real.exp (-|(z : ℝ)|) := by
    split_ifs with hz
    · positivity
    · have hz_gt : (M : ℤ) < |z| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with h1 | h2
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hz_ge : (M : ℝ) + 1 ≤ |(z : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.add_one_le_iff.mpr hz_gt
      have hw_ge : |(z : ℝ)| - 1 ≤ |(a + (z : ℝ)) - b| := by
        have htri := abs_add_le (-(a - b)) ((a - b) + (z : ℝ))
        have hab_le : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [neg_add_cancel_left, abs_neg,
          show (a - b) + (z : ℝ) = (a + (z : ℝ)) - b by ring] at htri
        linarith
      have hsq : 16 * α * τ * (|(z : ℝ)| - 1) ≤ ((a + (z : ℝ)) - b) ^ 2 := by
        rw [← sq_abs ((a + (z : ℝ)) - b), sq]
        exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
          (mul_self_le_mul_self (by linarith) hw_ge)
      have hexp_ge : ((M : ℝ) - 1) + |(z : ℝ)| ≤ ((a + (z : ℝ)) - b) ^ 2 / (8 * α * t) := by
        rw [le_div_iff₀ (by positivity)]
        calc (((M : ℝ) - 1) + |(z : ℝ)|) * (8 * α * t)
            ≤ (((M : ℝ) - 1) + |(z : ℝ)|) * (8 * α * τ) :=
              mul_le_mul_of_nonneg_left (by nlinarith [ht.2]) (by linarith)
          _ ≤ (2 * (|(z : ℝ)| - 1)) * (8 * α * τ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 16 * α * τ * (|(z : ℝ)| - 1) := by ring
          _ ≤ ((a + (z : ℝ)) - b) ^ 2 := hsq
      have hhk : TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b) =
          (8 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(((a + (z : ℝ)) - b) ^ 2 / (8 * α * t))) := by
        have h := tauCeti_heatKernel_half_mul_eq (4 * α) t ((a + (z : ℝ)) - b)
        rw [show (4 * α) * t / 2 = 2 * α * t by ring,
          show 2 * Real.pi * (4 * α) * t = 8 * Real.pi * α * t by ring,
          show 2 * (4 * α) * t = 8 * α * t by ring, neg_div] at h
        exact h
      have hpref_le : (8 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) ≤ C₀ :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 8 * Real.pi * α)) (by norm_num)
      rw [hhk, mul_assoc C₀, ← Real.exp_add]
      exact mul_le_mul hpref_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hC₀_pos.le
  have hc_sum : Summable (fun z : ℤ ↦ TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)) :=
    (summable_heatKernel_shift_int hs_pos (a - b)).congr fun z ↦ by congr 1; ring
  have hc_tail_sum : Summable (fun z : ℤ ↦
      if z ∈ S then 0 else TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact (TauCeti.heatKernel_pos hs_pos _).le])
      (fun _ ↦ by split_ifs <;> [exact (TauCeti.heatKernel_pos hs_pos _).le; exact le_rfl]) hc_sum
  calc (∑' z : ℤ, if z ∈ S then 0 else TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b))
      ≤ (C₀ * Real.exp (-((M : ℝ) - 1))) * ∑' z : ℤ, Real.exp (-|(z : ℝ)|) :=
        (hc_tail_sum.tsum_le_tsum hterm_c
          (summable_and_tsum_exp_neg_abs_int.1.mul_left _)).trans_eq tsum_mul_left
    _ ≤ 4 * C₀ * Real.exp (-((M : ℝ) - 1)) :=
        (mul_le_mul_of_nonneg_left summable_and_tsum_exp_neg_abs_int.2 (by positivity)).trans_eq
          (by ring)

private lemma exists_nat_circle_localCLT_l1_lt {α ε τ η : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hετ : ε ≤ τ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc ε τ, ∀ u : UnitAddCircle,
      ∫ v : UnitAddCircle,
        |(N : ℝ) * discreteCircleHeatKernel N (4 * α) ((N : ℝ) ^ 2 * t)
            (circleFloor N u) (circleFloor N v) -
          circleHeatKernel (2 * α * t) (u - v)| < η := by
  set C₀ : ℝ := (8 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  have hτ_pos : 0 < τ := hε.trans_le hετ
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (16 * α * τ + 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 * α * τ + Real.log (6 / η) + 1)
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (Real.log (12 * C₀ / η) + 2)
  let M : ℕ := max M₁ (max M₂ M₃)
  have hM_M1 : 16 * α * τ + 2 < (M : ℝ) :=
    hM₁.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hM_M2 : 4 * α * τ + Real.log (6 / η) + 1 < (M : ℝ) :=
    hM₂.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right M₁ _)))
  have hM_M3 : Real.log (12 * C₀ / η) + 2 < (M : ℝ) :=
    hM₃.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right M₁ _)))
  have hM_pos : 0 < M :=
    Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 16 * α * τ + 2).trans hM_M1)
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hScard_pos : 0 < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  let δ : ℝ := η / (6 * (S.card : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁_ge1, hN₁⟩ :=
    exists_nat_abs_localCLT_sub_lt (show 0 < 4 * α by positivity) hε τ hδ_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C₀ * (2 * ((M : ℝ) + 2)) / (8 * α * ε * δ))
  refine ⟨max N₁ N₂, hN₁_ge1.trans (le_max_left _ _), fun N hN t ht u ↦ ?_⟩
  have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_N2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := hN₁_ge1.trans hN_N1
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have ht_pos : 0 < t := hε.trans_le ht.1
  have hs_pos : 0 < 2 * α * t := by positivity
  set a : ℝ := (AddCircle.equivIco 1 0 u : ℝ)
  have ha0 : 0 ≤ a := (AddCircle.equivIco 1 0 u).property.1
  have ha1 : a < 1 := by simpa using (AddCircle.equivIco 1 0 u).property.2
  let D_tail : ZMod N → ℝ := fun r ↦ ∑' z : ℤ,
    if z ∈ S then 0 else (N : ℝ) * discreteHeatKernel (4 * α) ((N : ℝ) ^ 2 * t)
      (((circleFloor N u).val : ℤ) - (r.val : ℤ) + (N : ℤ) * z)
  let E : UnitAddCircle → ℝ := fun v ↦
    |(N : ℝ) * discreteCircleHeatKernel N (4 * α) ((N : ℝ) ^ 2 * t)
        (circleFloor N u) (circleFloor N v) - circleHeatKernel (2 * α * t) (u - v)|
  have hE_int : Integrable E := by
    refine ((integrable_circleFloor_comp fun r ↦ (N : ℝ) * discreteCircleHeatKernel N (4 * α)
      ((N : ℝ) ^ 2 * t) (circleFloor N u) r).sub ?_).abs
    exact (((UnitAddTorus.continuous_torusHeatKernel hs_pos).comp
      (continuous_pi fun _ ↦ continuous_id)).comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt_bound (v : UnitAddCircle) : E v ≤ (2 * η / 3) + D_tail (circleFloor N v) := by
    set b : ℝ := (AddCircle.equivIco 1 0 v : ℝ)
    have hb0 : 0 ≤ b := (AddCircle.equivIco 1 0 v).property.1
    have hb1 : b < 1 := by simpa using (AddCircle.equivIco 1 0 v).property.2
    have huv : u - v = (((a - b : ℝ) : UnitAddCircle)) := by
      have hu_c : ((a : ℝ) : UnitAddCircle) = u := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
      have hv_c : ((b : ℝ) : UnitAddCircle) = v := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
      rw [← hu_c, ← hv_c, AddCircle.coe_sub]
    let dTerm : ℤ → ℝ := fun z ↦ (N : ℝ) * discreteHeatKernel (4 * α) ((N : ℝ) ^ 2 * t)
      (((circleFloor N u).val : ℤ) - ((circleFloor N v).val : ℤ) + (N : ℤ) * z)
    let cTerm : ℤ → ℝ := fun z ↦ TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - b)
    have hd_sum : Summable dTerm := ((summable_discreteHeatKernel (4 * α)
      ((N : ℝ) ^ 2 * t)).comp_injective (fun _ _ hz ↦ mul_left_cancel₀
        (Nat.cast_ne_zero.mpr (NeZero.ne N)) (add_left_cancel hz))).mul_left (N : ℝ)
    have hc_sum : Summable cTerm :=
      (summable_heatKernel_shift_int hs_pos (a - b)).congr fun z ↦ by dsimp [cTerm]; congr 1; ring
    have hcore_le : (∑ z ∈ S, |dTerm z - cTerm z|) ≤ η / 3 := by
      have hterm_le (z : ℤ) (hz : z ∈ S) : |dTerm z - cTerm z| ≤ 2 * δ := by
        have hfl_eq : ((circleFloor N u).val : ℤ) - ((circleFloor N v).val : ℤ) + (N : ℤ) * z =
            ⌊(N : ℝ) * (a + (z : ℝ))⌋ - ⌊(N : ℝ) * b⌋ := by
          rw [circleFloor_val_cast_int u, circleFloor_val_cast_int v,
            show (N : ℝ) * (a + (z : ℝ)) = (N : ℝ) * a + (((N : ℤ) * z : ℤ) : ℝ) by
              push_cast; ring, Int.floor_add_intCast]; ring
        have hd_clt : |dTerm z - TauCeti.heatKernel (2 * α * t)
            ((a + (z : ℝ)) - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ))| < δ := by
          dsimp only [dTerm]; rw [hfl_eq, show (2 * α * t : ℝ) = (4 * α) * t / 2 by ring]
          exact hN₁ N hN_N1 t ht (a + (z : ℝ)) ⌊(N : ℝ) * b⌋
        have hsh := abs_heatKernel_shift_floor_lt hα hε ht.1 ha0 ha1 hb0 hb1 hN_pos
          (hN₂.trans_le (Nat.cast_le.mpr hN_N2)) hδ_pos hz
        linarith [abs_sub_le (dTerm z)
          (TauCeti.heatKernel (2 * α * t) ((a + (z : ℝ)) - (⌊(N : ℝ) * b⌋ : ℝ) / (N : ℝ)))
          (cTerm z)]
      calc (∑ z ∈ S, |dTerm z - cTerm z|) ≤ ∑ _z ∈ S, 2 * δ := Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * (2 * δ) := by simp
        _ = η / 3 := by dsimp [δ]; field_simp [hScard_pos.ne']; ring
    have hctail_le : (∑' z : ℤ, if z ∈ S then 0 else cTerm z) ≤ η / 3 := by
      have hb_tail : (∑' z : ℤ, if z ∈ S then 0 else cTerm z) ≤
          4 * C₀ * Real.exp (-((M : ℝ) - 1)) :=
        continuum_tail_tsum_le hα hε ht ha0 ha1 hb0 hb1 hM_M1
      refine hb_tail.trans ?_
      have hexp_lt : Real.exp (-((M : ℝ) - 1)) < η / (12 * C₀) := by
        rw [← Real.exp_log (by positivity : 0 < η / (12 * C₀)), Real.exp_lt_exp,
          show η / (12 * C₀) = (12 * C₀ / η)⁻¹ by field_simp, Real.log_inv]; linarith
      exact (mul_lt_mul_of_pos_left hexp_lt (by positivity : 0 < 4 * C₀)).le.trans_eq
        (by field_simp [hC₀_pos.ne']; ring)
    have hd_nn : 0 ≤ ∑' z : ℤ, if z ∈ S then 0 else dTerm z := tsum_nonneg fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg hN_pos.le (discreteHeatKernel_nonneg _ _ _)]
    have hc_nn : 0 ≤ ∑' z : ℤ, if z ∈ S then 0 else cTerm z := tsum_nonneg fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact (TauCeti.heatKernel_pos hs_pos _).le]
    dsimp only [E]
    rw [discreteCircleHeatKernel_def, ← tsum_mul_left, huv, circleHeatKernel_coe_sub hs_pos a b,
      tsum_split_finset hd_sum S, tsum_split_finset hc_sum S]
    set X := (∑ z ∈ S, dTerm z) - ∑ z ∈ S, cTerm z
    set Y := ∑' z : ℤ, if z ∈ S then 0 else dTerm z
    set Z := ∑' z : ℤ, if z ∈ S then 0 else cTerm z
    have htri : |((∑ z ∈ S, dTerm z) + Y) - ((∑ z ∈ S, cTerm z) + Z)| ≤ |X| + Y + Z := by
      rw [show ((∑ z ∈ S, dTerm z) + Y) - ((∑ z ∈ S, cTerm z) + Z) = (X + Y) - Z by
        dsimp [X]; ring]
      exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans_eq
        (by rw [abs_of_nonneg hd_nn, abs_of_nonneg hc_nn]))
    have hX_le : |X| ≤ ∑ z ∈ S, |dTerm z - cTerm z| := by
      dsimp only [X]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    have hYD : Y = D_tail (circleFloor N v) := rfl
    linarith
  have hint_le : (∫ v : UnitAddCircle, E v) ≤
      (2 * η / 3) + ∫ v : UnitAddCircle, D_tail (circleFloor N v) := by
    have hsum_int := integral_add (μ := (volume : Measure UnitAddCircle))
      (integrable_const (2 * η / 3)) (integrable_circleFloor_comp D_tail)
    refine (integral_mono hE_int ((integrable_const _).add (integrable_circleFloor_comp D_tail))
      hpt_bound).trans_eq ?_
    simp only [Pi.add_apply]
    rw [hsum_int, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hdtail_lt : (∫ v : UnitAddCircle, D_tail (circleFloor N v)) < η / 3 := by
    rw [integral_circleFloor_eq]
    refine (discrete_tail_sum_le hα ht_pos.le ht.2 M (circleFloor N u)).trans_lt ?_
    have hexp_lt : Real.exp (-(M : ℝ) + 4 * α * τ) < η / 6 := by
      rw [← Real.exp_log (by positivity : 0 < η / 6), Real.exp_lt_exp,
        show η / 6 = (6 / η)⁻¹ by field_simp, Real.log_inv]; linarith
    linarith
  linarith

/-! ### 3. Multi-Dimensional Tensorization and Uniform $L^1(\mathbb{T}^d)$ Local CLT -/

private def prodHybrid {d : ℕ} (a b : Fin d → ℝ) (k m : Fin d) : ℝ :=
  if m < k then a m else if k < m then b m else |a k - b k|

private lemma abs_prod_sub_prod_le_sum_prodHybrid :
    ∀ {d : ℕ} (a b : Fin d → ℝ), (∀ m, 0 ≤ a m) → (∀ m, 0 ≤ b m) →
      |(∏ m : Fin d, a m) - ∏ m : Fin d, b m| ≤
        ∑ k : Fin d, ∏ m : Fin d, prodHybrid a b k m
  | 0, _, _, _, _ => by simp
  | d + 1, a, b, ha, hb => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      set P_a : ℝ := ∏ j : Fin d, a j.succ
      set P_b : ℝ := ∏ j : Fin d, b j.succ
      have hPb_nn : 0 ≤ P_b := Finset.prod_nonneg fun j _ ↦ hb j.succ
      have htri : |a 0 * P_a - b 0 * P_b| ≤ |a 0 - b 0| * P_b + a 0 * |P_a - P_b| := by
        rw [show a 0 * P_a - b 0 * P_b = (a 0 - b 0) * P_b + a 0 * (P_a - P_b) by ring]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg hPb_nn, abs_of_nonneg (ha 0)])
      have h0_eq : |a 0 - b 0| * P_b = ∏ m : Fin (d + 1), prodHybrid a b 0 m := by
        rw [Fin.prod_univ_succ]
        have h00 : prodHybrid a b 0 0 = |a 0 - b 0| := by simp [prodHybrid]
        have h0s : (∏ j : Fin d, prodHybrid a b 0 j.succ) = P_b :=
          Finset.prod_congr rfl fun j _ ↦ by simp [prodHybrid, not_lt_of_gt (Fin.succ_pos j)]
        rw [h00, h0s]
      have hsucc_eq (k : Fin d) :
          a 0 * (∏ j : Fin d, prodHybrid (a ∘ Fin.succ) (b ∘ Fin.succ) k j) =
            ∏ m : Fin (d + 1), prodHybrid a b k.succ m := by
        rw [Fin.prod_univ_succ]
        have hs0 : prodHybrid a b k.succ 0 = a 0 := by simp [prodHybrid]
        have hss : (∏ j : Fin d, prodHybrid a b k.succ j.succ) =
            ∏ j : Fin d, prodHybrid (a ∘ Fin.succ) (b ∘ Fin.succ) k j :=
          Finset.prod_congr rfl fun j _ ↦ by simp [prodHybrid, Fin.succ_lt_succ_iff]
        rw [hs0, hss]
      have hih := abs_prod_sub_prod_le_sum_prodHybrid (a ∘ Fin.succ) (b ∘ Fin.succ)
        (fun j ↦ ha j.succ) (fun j ↦ hb j.succ)
      refine (htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hih (ha 0)))).trans_eq ?_
      rw [h0_eq, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ hsucc_eq k)

private lemma integral_abs_prod_sub_prod_le {d : ℕ} (f g : Fin d → UnitAddCircle → ℝ)
    (hf_nn : ∀ m u, 0 ≤ f m u) (hg_nn : ∀ m u, 0 ≤ g m u)
    (hf_int : ∀ m, Integrable (f m)) (hg_int : ∀ m, Integrable (g m))
    (hf_one : ∀ m, ∫ u : UnitAddCircle, f m u = 1)
    (hg_one : ∀ m, ∫ u : UnitAddCircle, g m u = 1) :
    (∫ y : UnitAddTorus (Fin d), |(∏ m : Fin d, f m (y m)) - ∏ m : Fin d, g m (y m)|) ≤
      ∑ k : Fin d, ∫ u : UnitAddCircle, |f k u - g k u| := by
  let H : Fin d → Fin d → UnitAddCircle → ℝ := fun k m u ↦
    if m < k then f m u else if k < m then g m u else |f k u - g k u|
  have hH_int (k m : Fin d) : Integrable (H k m) := by
    dsimp only [H]; split_ifs; exacts [hf_int m, hg_int m, ((hf_int k).sub (hg_int k)).abs]
  have hprod_f : Integrable (fun y : UnitAddTorus (Fin d) ↦ ∏ m : Fin d, f m (y m)) := by
    have hpi := Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      hf_int
    rwa [← volume_pi] at hpi
  have hprod_g : Integrable (fun y : UnitAddTorus (Fin d) ↦ ∏ m : Fin d, g m (y m)) := by
    have hpi := Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      hg_int
    rwa [← volume_pi] at hpi
  have hprod_H (k : Fin d) :
      Integrable (fun y : UnitAddTorus (Fin d) ↦ ∏ m : Fin d, H k m (y m)) := by
    have hpi := Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      (hH_int k)
    rwa [← volume_pi] at hpi
  refine (integral_mono (hprod_f.sub hprod_g).abs
    (integrable_finset_sum' Finset.univ fun k _ ↦ hprod_H k) fun y ↦
      (abs_prod_sub_prod_le_sum_prodHybrid (fun m ↦ f m (y m)) (fun m ↦ g m (y m))
        (fun m ↦ hf_nn m (y m)) (fun m ↦ hg_nn m (y m))).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun m _ ↦ by
          dsimp only [H, prodHybrid]
          split_ifs with h1 h2
          · rfl
          · rfl
          · obtain rfl : m = k := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            rfl)).trans_eq ?_
  rw [integral_finset_sum' Finset.univ fun k _ ↦ hprod_H k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_fintype_prod_volume_eq_prod (H k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have herase : (∏ m ∈ Finset.univ.erase k, ∫ u : UnitAddCircle, H k m u) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hm).1 with hlt | hgt
    · simp [H, hlt, hf_one m]
    · simp [H, not_lt_of_gt hgt, hgt, hg_one m]
  rw [herase, mul_one]; simp [H]

/-- Uniform $L^1(\mathbb{T}^d)$ Local Central Limit Theorem: for any dimension `d : ℕ`, diffusivity
`0 < α`, compact positive time window `0 < ε ≤ τ`, and tolerance `0 < η`, for all sufficiently
large `N`, the $L^1(\mathbb{T}^d)$ discrepancy between
`(N : ℝ) ^ d * discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t) (torusFloor N x)`
applied to `torusFloor N ·` and `UnitAddTorus.torusHeatKernel d (2 * α * t) (x - ·)` is strictly
less than `η` uniformly over `t ∈ [ε, τ]` and `x ∈ UnitAddTorus (Fin d)`. -/
theorem exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt (d : ℕ)
    {α ε τ η : ℝ} (hα : 0 < α) (hε : 0 < ε) (hετ : ε ≤ τ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc ε τ, ∀ x : UnitAddTorus (Fin d),
      ∫ y : UnitAddTorus (Fin d),
        |(N : ℝ) ^ d *
            discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)
              (torusFloor N x) (torusFloor N y) -
          UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)| < η := by
  cases d with
  | zero =>
      refine ⟨1, le_rfl, fun N _ t ht x ↦ ?_⟩
      have ht_pos : 0 < t := hε.trans_le ht.1
      have hs : 0 < 2 * α * t := by positivity
      have hpt (y : UnitAddTorus (Fin 0)) :
          |(N : ℝ) ^ 0 *
              discreteTorusHeatKernel 0 N (4 * α) ((N : ℝ) ^ 2 * t)
                (torusFloor N x) (torusFloor N y) -
            UnitAddTorus.torusHeatKernel 0 (2 * α * t) (x - y)| = 0 := by
        rw [pow_zero, discreteTorusHeatKernel_def, torusHeatKernel_eq_prod hs]; simp
      simp_rw [hpt, integral_zero]; exact hη
  | succ d' =>
      set d := d' + 1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d')
      obtain ⟨N₀, hN₀_ge1, hN₀⟩ :=
        exists_nat_circle_localCLT_l1_lt hα hε hετ (div_pos hη hd_pos)
      refine ⟨N₀, hN₀_ge1, fun N hN t ht x ↦ ?_⟩
      have : NeZero N := ⟨by omega⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hN₀_ge1.trans hN)
      have ht_pos : 0 < t := hε.trans_le ht.1
      have hs_pos : 0 < 2 * α * t := by positivity
      let f : Fin d → UnitAddCircle → ℝ := fun m u ↦
        (N : ℝ) * discreteCircleHeatKernel N (4 * α) ((N : ℝ) ^ 2 * t)
          (torusFloor N x m) (circleFloor N u)
      let g : Fin d → UnitAddCircle → ℝ := fun m u ↦ circleHeatKernel (2 * α * t) (x m - u)
      have hf_nn (m : Fin d) (u : UnitAddCircle) : 0 ≤ f m u :=
        mul_nonneg hN_pos.le (discreteCircleHeatKernel_nonneg _ _ _ _ _)
      have hg_nn (m : Fin d) (u : UnitAddCircle) : 0 ≤ g m u :=
        (UnitAddTorus.torusHeatKernel_pos hs_pos (fun _ : Fin 1 ↦ x m - u)).le
      have hf_int (m : Fin d) : Integrable (f m) := integrable_circleFloor_comp fun r ↦
        (N : ℝ) * discreteCircleHeatKernel N (4 * α) ((N : ℝ) ^ 2 * t) (torusFloor N x m) r
      have hg_int (m : Fin d) : Integrable (g m) :=
        (((UnitAddTorus.continuous_torusHeatKernel hs_pos).comp
          (continuous_pi fun _ ↦ continuous_id)).comp
          (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hf_one (m : Fin d) : ∫ u : UnitAddCircle, f m u = 1 := by
        dsimp only [f]
        rw [integral_const_mul, integral_circleFloor_eq, ← mul_assoc,
          mul_inv_cancel₀ hN_pos.ne', one_mul]
        exact sum_discreteCircleHeatKernel_eq_one (by positivity) (by positivity) (torusFloor N x m)
      have hg_one (m : Fin d) : ∫ u : UnitAddCircle, g m u = 1 :=
        integral_circleHeatKernel_sub hs_pos (x m)
      have hker_eq (y : UnitAddTorus (Fin d)) :
          |(N : ℝ) ^ d *
              discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)
                (torusFloor N x) (torusFloor N y) -
              UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)| =
            |(∏ m : Fin d, f m (y m)) - ∏ m : Fin d, g m (y m)| := by
        congr 2
        · rw [discreteTorusHeatKernel_def]; dsimp only [f]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          rfl
        · rw [torusHeatKernel_eq_prod hs_pos]; rfl
      simp_rw [hker_eq]
      calc (∫ y : UnitAddTorus (Fin d), |(∏ m : Fin d, f m (y m)) - ∏ m : Fin d, g m (y m)|)
          ≤ ∑ k : Fin d, ∫ u : UnitAddCircle, |f k u - g k u| :=
            integral_abs_prod_sub_prod_le f g hf_nn hg_nn hf_int hg_int hf_one hg_one
        _ < ∑ _k : Fin d, (η / (d : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hN₀ N hN t ht (x k)
        _ = η := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne']

/-- Uniform-convergence (`TendstoUniformlyOn`) formulation of the $L^1(\mathbb{T}^d)$ Local Central
Limit Theorem on `Icc ε τ ×ˢ univ` as `N → ∞`. -/
theorem tendstoUniformlyOn_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel (d : ℕ)
    {α ε τ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hετ : ε ≤ τ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × UnitAddTorus (Fin d)) ↦
        ∫ y : UnitAddTorus (Fin d),
          |(N : ℝ) ^ d *
              discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * p.1)
                (torusFloor N p.2) (torusFloor N y) -
            UnitAddTorus.torusHeatKernel d (2 * α * p.1) (p.2 - y)|)
      0 atTop (Icc ε τ ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨N₀, _, hN₀⟩ :=
    exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt d hα hε hετ hη
  refine eventually_atTop.mpr ⟨N₀, fun N hN ⟨t, x⟩ hp ↦ ?_⟩
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact hN₀ N hN t hp.1 x

/-- Supremum (`iSup`) filter formulation of the uniform $L^1(\mathbb{T}^d)$ Local Central Limit
Theorem on `Icc ε τ × UnitAddTorus (Fin d)` as `N → ∞`. -/
theorem tendsto_iSup_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel (d : ℕ)
    {α ε τ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hετ : ε ≤ τ) :
    Tendsto
      (fun N : ℕ ↦ ⨆ (t ∈ Icc ε τ) (x : UnitAddTorus (Fin d)),
        ∫ y : UnitAddTorus (Fin d),
          |(N : ℝ) ^ d *
              discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)
                (torusFloor N x) (torusFloor N y) -
            UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt d
    hα hε hετ (half_pos hη)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ (t ∈ Icc ε τ) (x : UnitAddTorus (Fin d)),
      ∫ y : UnitAddTorus (Fin d),
        |(N : ℝ) ^ d *
            discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)
              (torusFloor N x) (torusFloor N y) -
          UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)| :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hsup_le : (⨆ (t ∈ Icc ε τ) (x : UnitAddTorus (Fin d)),
      ∫ y : UnitAddTorus (Fin d),
        |(N : ℝ) ^ d *
            discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t)
              (torusFloor N x) (torusFloor N y) -
          UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)|) ≤ η / 2 :=
    Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦
      Real.iSup_le (fun x ↦ (hN₀ N hN t ht x).le) (half_pos hη).le) (half_pos hη).le)
      (half_pos hη).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith

/-! ### 4. Concrete Non-Vacuity Examples in Dimensions `1` and `2` -/

example :
    torusFloor (d := 1) 4 0 = 0 ∧
      torusFloor 4 (fun m ↦ ZMod.toAddCircle ((Pi.single 0 3 : Fin 1 → ZMod 4) m)) =
        (Pi.single 0 3 : Fin 1 → ZMod 4) ∧
      (∀ x : UnitAddTorus (Fin 1),
        dist (fun m ↦ ZMod.toAddCircle (torusFloor 4 x m)) x ≤ 1 / 4) ∧
      (∫ y : UnitAddTorus (Fin 1), ((torusFloor 4 y 0).val : ℝ)) = 3 / 2 := by
  refine ⟨torusFloor_zero 4, torusFloor_toAddCircle _, fun x ↦ ?_, ?_⟩
  · simpa using dist_toAddCircle_torusFloor_le 4 x
  · rw [integral_torusFloor_eq (d := 1) (N := 4) (fun j ↦ ((j 0).val : ℝ)),
      ← (Equiv.funUnique (Fin 1) (ZMod 4)).symm.sum_comp
        (fun j : Fin 1 → ZMod 4 ↦ ((j 0).val : ℝ))]
    have hsum : (∑ r : ZMod 4, (((Equiv.funUnique (Fin 1) (ZMod 4)).symm r 0).val : ℝ)) = 6 := by
      simp only [Equiv.funUnique_symm_apply]
      exact_mod_cast (by decide : (∑ r : ZMod 4, r.val) = 6)
    rw [hsum]; norm_num

example :
    torusFloor 5 (fun m ↦ ZMod.toAddCircle (![(2 : ZMod 5), 4] m)) = ![(2 : ZMod 5), 4] ∧
      (∫ y : UnitAddTorus (Fin 2),
        discreteTorusHeatKernel 2 5 4 ((5 : ℝ) ^ 2 * 1) 0 (torusFloor 5 y)) = 1 / 25 ∧
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc (1 / 2 : ℝ) 2,
        ∀ x : UnitAddTorus (Fin 2),
          ∫ y : UnitAddTorus (Fin 2),
            |(N : ℝ) ^ 2 *
                discreteTorusHeatKernel 2 N 4 ((N : ℝ) ^ 2 * t)
                  (torusFloor N x) (torusFloor N y) -
              UnitAddTorus.torusHeatKernel 2 (2 * t) (x - y)| < 1 / 100) ∧
      Tendsto
        (fun N : ℕ ↦ ⨆ (t ∈ Icc (1 / 2 : ℝ) 2) (x : UnitAddTorus (Fin 2)),
          ∫ y : UnitAddTorus (Fin 2),
            |(N : ℝ) ^ 2 *
                discreteTorusHeatKernel 2 N 4 ((N : ℝ) ^ 2 * t)
                  (torusFloor N x) (torusFloor N y) -
              UnitAddTorus.torusHeatKernel 2 (2 * t) (x - y)|)
        atTop (𝓝 0) := by
  refine ⟨torusFloor_toAddCircle _, ?_, ?_, ?_⟩
  · rw [integral_torusFloor_eq,
      sum_discreteTorusHeatKernel_eq_one (show (0 : ℝ) < 4 by norm_num)
        (show (0 : ℝ) ≤ (5 : ℝ) ^ 2 * 1 by norm_num) 0]
    norm_num
  · simpa only [mul_one] using
      exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt 2
        (α := 1) (ε := 1 / 2) (τ := 2) (η := 1 / 100)
        zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  · simpa only [mul_one] using
      tendsto_iSup_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel 2
        (α := 1) (ε := 1 / 2) (τ := 2) zero_lt_one (by norm_num) (by norm_num)

end PaperLib.Probability
