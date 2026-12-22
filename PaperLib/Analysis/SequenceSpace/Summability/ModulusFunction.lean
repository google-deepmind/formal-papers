module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Nakano–Maddox Modulus Functions and Compatible Moduli

This module develops the real-analytic theory of Nakano–Maddox modulus functions on $[0, \infty)$,
their elementary calculus and cone/composition closure laws, concavity criteria, unbounded moduli,
upper asymptotic dilation ratios $\varphi_f(\varepsilon) := \limsup_{n \to \infty}
f(n \varepsilon) / f(n)$, and León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa
compatibility ($\lim_{\varepsilon \to 0^+} \varphi_f(\varepsilon) = 0$), together with the
canonical compatible and non-compatible benchmark families ($t \mapsto t$, $t \mapsto t^p$,
$t \mapsto t^p + t^q$, $t \mapsto t / (t + 1)$, $t \mapsto t + t / (t + 1)$, $t \mapsto \ln(t + 1)$,
$t \mapsto t^p + \ln(t + 1)$, and the principal Lambert $W$ branch `Real.lambertW`).

## Main definitions

* `PaperLib.SequenceSpace.IsModulusFunction`, `PaperLib.SequenceSpace.IsUnboundedModulus`,
  `PaperLib.SequenceSpace.modulusRatioLimsup`, `PaperLib.SequenceSpace.IsCompatibleModulus`:
  Nakano–Maddox modulus function predicate on `ℝ → ℝ`, unboundedness, guarded `ℝ`-valued upper
  asymptotic dilation ratio $\varphi_f(\varepsilon)$, and compatibility.

## Main results

* `PaperLib.SequenceSpace.isModulusFunction_def`, `PaperLib.SequenceSpace.isModulusFunction_iff`,
  `PaperLib.SequenceSpace.IsModulusFunction.natMul_le`,
  `PaperLib.SequenceSpace.IsModulusFunction.div_nat_ge`,
  `PaperLib.SequenceSpace.IsModulusFunction.sum_le`,
  `PaperLib.SequenceSpace.IsModulusFunction.abs_sub_le`,
  `PaperLib.SequenceSpace.IsModulusFunction.continuousOn`,
  `PaperLib.SequenceSpace.IsModulusFunction.const_mul`,
  `PaperLib.SequenceSpace.IsModulusFunction.add`, `PaperLib.SequenceSpace.IsModulusFunction.comp`,
  `PaperLib.SequenceSpace.IsModulusFunction.of_concaveOn`: discrete dilation bounds, finite
  subadditivity, subadditive modulus of continuity on $[0, \infty)$, cone and composition closure,
  and the concavity criterion.
* `PaperLib.SequenceSpace.IsModulusFunction.isCompatibleModulus_iff_eventually`,
  `PaperLib.SequenceSpace.IsModulusFunction.isUnboundedModulus_of_isCompatibleModulus`:
  eventual $\varepsilon$–$\delta$ characterization and automatic unboundedness of compatible
  moduli.
* `PaperLib.SequenceSpace.isModulusFunction_id`, `PaperLib.SequenceSpace.isCompatibleModulus_id`,
  `PaperLib.SequenceSpace.isModulusFunction_rpow`,
  `PaperLib.SequenceSpace.modulusRatioLimsup_rpow`,
  `PaperLib.SequenceSpace.isCompatibleModulus_rpow`,
  `PaperLib.SequenceSpace.isModulusFunction_rpow_add_rpow`,
  `PaperLib.SequenceSpace.isCompatibleModulus_rpow_add_rpow`,
  `PaperLib.SequenceSpace.isModulusFunction_div_add_one`,
  `PaperLib.SequenceSpace.not_isUnboundedModulus_div_add_one`,
  `PaperLib.SequenceSpace.not_isCompatibleModulus_div_add_one`,
  `PaperLib.SequenceSpace.isModulusFunction_add_div_add_one`,
  `PaperLib.SequenceSpace.isCompatibleModulus_add_div_add_one`,
  `PaperLib.SequenceSpace.isModulusFunction_log_add_one`,
  `PaperLib.SequenceSpace.tendsto_log_one_add_mul_div_log_one_add`,
  `PaperLib.SequenceSpace.not_isCompatibleModulus_log_add_one`,
  `PaperLib.SequenceSpace.isModulusFunction_rpow_add_log_add_one`,
  `PaperLib.SequenceSpace.isCompatibleModulus_rpow_add_log_add_one`,
  `PaperLib.SequenceSpace.tendsto_add_log_div_add_log`,
  `PaperLib.SequenceSpace.isModulusFunction_lambertW`,
  `PaperLib.SequenceSpace.tendsto_lambertW_mul_div_lambertW`,
  `PaperLib.SequenceSpace.not_isCompatibleModulus_lambertW`: canonical compatible and
  non-compatible examples.

## References

* H. Nakano, *Concave modulars*, J. Math. Soc. Japan **5** (1953), 29–49.
* C. G. Lascarides, *A study of certain sequence spaces of Maddox and a generalization of a theorem
  of Iyer*, Pacific J. Math. **38** (1971), no. 2, 487–500, `doi:10.2140/pjm.1971.38.487`.
* I. J. Maddox, *Sequence spaces defined by a modulus*, Math. Proc. Cambridge Philos. Soc. **100**
  (1986), no. 1, 161–166, `doi:10.1017/s0305004100065968`.
* J. Connor, *On strong matrix summability with respect to a modulus and statistical convergence*,
  Canad. Math. Bull. **32** (1989), no. 2, 194–198, `doi:10.4153/cmb-1989-029-3`.
* A. Aizpuru, M. C. Listán-García, and F. Rambla-Barreno, *Density by moduli and statistical
  convergence*, Quaest. Math. **37** (2014), no. 4, 525–530, `doi:10.2989/16073606.2014.894682`.
* F. León-Saavedra, M. C. Listán-García, F. J. Pérez Fernández, and M. P. Romero de la Rosa,
  *On statistical convergence with respect to a modulus*, 2020.
* María del Pilar Romero de la Rosa, *On lacunary statistical convergence and lacunary stron
  Ces\`aro convergence by moduli*, arXiv:2302.10218 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.SequenceSpace

/-! ### Definition and basic projections of Nakano–Maddox modulus functions -/

/-- A Nakano–Maddox modulus function on $[0, \infty)$, represented as a function $f : \mathbb{R} \to
\mathbb{R}$ that is non-negative on $[0, \infty)$, vanishes on $[0, \infty)$ exclusively at $0$, is
subadditive and monotone on $[0, \infty)$, and is right-continuous at $0$. -/
def IsModulusFunction (f : ℝ → ℝ) : Prop :=
  (∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ f x) ∧
  (∀ ⦃x : ℝ⦄, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
  (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
  MonotoneOn f (Set.Ici 0) ∧
  ContinuousWithinAt f (Set.Ici 0) 0

/-- Definitional unfolding of `PaperLib.SequenceSpace.IsModulusFunction`. -/
theorem isModulusFunction_def (f : ℝ → ℝ) :
    IsModulusFunction f ↔
      (∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ f x) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
      MonotoneOn f (Set.Ici 0) ∧
      ContinuousWithinAt f (Set.Ici 0) 0 :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SequenceSpace.IsModulusFunction`. -/
@[grind =]
theorem isModulusFunction_iff {f : ℝ → ℝ} :
    IsModulusFunction f ↔
      (∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ f x) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
      MonotoneOn f (Set.Ici 0) ∧
      ContinuousWithinAt f (Set.Ici 0) 0 :=
  Iff.rfl

/-- A modulus function is non-negative on $[0, \infty)$. -/
theorem IsModulusFunction.nonneg {f : ℝ → ℝ} (hf : IsModulusFunction f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x :=
  hf.1 hx

/-- Every modulus function vanishes at $0$. -/
theorem IsModulusFunction.map_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) : f 0 = 0 :=
  (hf.2.1 le_rfl).mpr rfl

/-- On $[0, \infty)$, a modulus function vanishes if and only if its argument vanishes. -/
theorem IsModulusFunction.eq_zero_iff {f : ℝ → ℝ} (hf : IsModulusFunction f) {x : ℝ}
    (hx : 0 ≤ x) : f x = 0 ↔ x = 0 :=
  hf.2.1 hx

/-- On $[0, \infty)$, a modulus function is strictly positive if and only if its argument is
strictly positive. -/
theorem IsModulusFunction.pos_iff {f : ℝ → ℝ} (hf : IsModulusFunction f) {x : ℝ} (hx : 0 ≤ x) :
    0 < f x ↔ 0 < x := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ⟨hx, fun hx0 ↦ hne ((hf.eq_zero_iff hx).mpr hx0.symm).symm⟩,
    fun ⟨_, hne⟩ ↦ ⟨hf.nonneg hx, fun hfx ↦ hne ((hf.eq_zero_iff hx).mp hfx.symm).symm⟩⟩

/-- Every modulus function is strictly positive on $(0, \infty)$. -/
theorem IsModulusFunction.pos {f : ℝ → ℝ} (hf : IsModulusFunction f) {x : ℝ} (hx : 0 < x) :
    0 < f x :=
  (hf.pos_iff hx.le).mpr hx

/-- Every modulus function is non-zero on $(0, \infty)$. -/
theorem IsModulusFunction.ne_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) {x : ℝ} (hx : 0 < x) :
    f x ≠ 0 :=
  (hf.pos hx).ne'

/-- Subadditivity of a modulus function on $[0, \infty)$. -/
theorem IsModulusFunction.add_le {f : ℝ → ℝ} (hf : IsModulusFunction f) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x + y) ≤ f x + f y :=
  hf.2.2.1 hx hy

/-- Monotonicity of a modulus function on $[0, \infty)$. -/
theorem IsModulusFunction.monotoneOn {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    MonotoneOn f (Set.Ici 0) :=
  hf.2.2.2.1

/-- Pointwise monotonicity of a modulus function for $0 \le x \le y$. -/
theorem IsModulusFunction.mono {f : ℝ → ℝ} (hf : IsModulusFunction f) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y :=
  hf.monotoneOn hx (hx.trans hxy) hxy

/-- Right-continuity of a modulus function at $0$ within $[0, \infty)$. -/
theorem IsModulusFunction.continuousWithinAt_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    ContinuousWithinAt f (Set.Ici 0) 0 :=
  hf.2.2.2.2

/-- A modulus function tends to $0$ along $\mathcal{N}_{\ge}(0)$. -/
theorem IsModulusFunction.tendsto_nhdsWithin_Ici_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    Tendsto f (𝓝[≥] 0) (𝓝 0) := by
  simpa [hf.map_zero] using hf.continuousWithinAt_zero.tendsto

/-- Right-hand limit at the origin: $\lim_{x \to 0^+} f(x) = 0$. -/
theorem IsModulusFunction.tendsto_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    Tendsto f (𝓝[>] 0) (𝓝 0) :=
  hf.tendsto_nhdsWithin_Ici_zero.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-! ### Elementary calculus, continuity, closure laws, and concavity criterion -/

/-- Discrete sublinearity: $f(m x) \le m f(x)$ for every $m \in \mathbb{N}$ and $x \ge 0$. -/
theorem IsModulusFunction.natMul_le {f : ℝ → ℝ} (hf : IsModulusFunction f) (m : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : f ((m : ℝ) * x) ≤ (m : ℝ) * f x := by
  induction m with
  | zero => simp [hf.map_zero]
  | succ m ih =>
    push_cast
    rw [add_one_mul, add_one_mul]
    linarith [hf.add_le (mul_nonneg (Nat.cast_nonneg m) hx) hx, ih]

/-- Lower bound under integer division: $f(x) / m \le f(x / m)$ for every integer $m \ge 1$ and
$x \ge 0$. -/
theorem IsModulusFunction.div_nat_ge {f : ℝ → ℝ} (hf : IsModulusFunction f) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : 0 ≤ x) : f x / (m : ℝ) ≤ f (x / (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_iff₀' hm']
  have hmul := hf.natMul_le m (div_nonneg hx hm'.le)
  rwa [mul_div_cancel₀ x hm'.ne'] at hmul

/-- Finite subadditivity of a modulus function over any `Finset` of non-negative reals. -/
theorem IsModulusFunction.sum_le {ι : Type*} {f : ℝ → ℝ} (hf : IsModulusFunction f)
    (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, g i :=
      Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    linarith [hf.add_le ha0 hs0, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Subadditive modulus-of-continuity bound: $|f(x) - f(y)| \le f(|x - y|)$ for all
$x, y \ge 0$. -/
theorem IsModulusFunction.abs_sub_le {f : ℝ → ℝ} (hf : IsModulusFunction f) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |f x - f y| ≤ f |x - y| := by
  have aux : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → |f u - f v| ≤ f |u - v| := by
    intro u v hv hvu
    have hsub : 0 ≤ u - v := sub_nonneg.mpr hvu
    have hfvu : 0 ≤ f u - f v := sub_nonneg.mpr (hf.mono hv hvu)
    rw [abs_of_nonneg hfvu, abs_of_nonneg hsub]
    have hadd := hf.add_le hv hsub
    rw [add_sub_cancel] at hadd
    linarith
  rcases le_total y x with hxy | hyx
  · exact aux hy hxy
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact aux hx hyx

/-- Every modulus function is continuous on $[0, \infty)$. -/
theorem IsModulusFunction.continuousOn {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    ContinuousOn f (Set.Ici 0) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have habs_tendsto : Tendsto (fun y : ℝ ↦ |y - x|) (𝓝[Ici 0] x) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun y ↦ abs_nonneg (y - x))
    have hcont : Continuous fun y : ℝ ↦ |y - x| := (continuous_id.sub continuous_const).abs
    simpa using hcont.tendsto x |>.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hf.tendsto_nhdsWithin_Ici_zero.comp habs_tendsto)
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa [Real.norm_eq_abs] using hf.abs_sub_le hy hx

/-- Positive scalar multiples of a modulus function are modulus functions. -/
theorem IsModulusFunction.const_mul {f : ℝ → ℝ} (hf : IsModulusFunction f) {c : ℝ} (hc : 0 < c) :
    IsModulusFunction (fun x ↦ c * f x) := by
  refine ⟨fun _ hx ↦ mul_nonneg hc.le (hf.nonneg hx),
    fun _ hx ↦ (mul_eq_zero_iff_left hc.ne').trans (hf.eq_zero_iff hx),
    fun _ _ hx hy ↦ ?_,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hf.monotoneOn hx hy hxy) hc.le,
    hf.continuousWithinAt_zero.const_mul c⟩
  calc c * f (_ + _) ≤ c * (f _ + f _) := mul_le_mul_of_nonneg_left (hf.add_le hx hy) hc.le
    _ = c * f _ + c * f _ := mul_add c _ _

/-- Pointwise sums of modulus functions are modulus functions. -/
theorem IsModulusFunction.add {f g : ℝ → ℝ} (hf : IsModulusFunction f)
    (hg : IsModulusFunction g) : IsModulusFunction (fun x ↦ f x + g x) := by
  refine ⟨fun _ hx ↦ add_nonneg (hf.nonneg hx) (hg.nonneg hx), fun x hx ↦ ?_,
    fun x y hx hy ↦ by linarith [hf.add_le hx hy, hg.add_le hx hy],
    hf.monotoneOn.add hg.monotoneOn,
    hf.continuousWithinAt_zero.add hg.continuousWithinAt_zero⟩
  rw [add_eq_zero_iff_of_nonneg (hf.nonneg hx) (hg.nonneg hx), hf.eq_zero_iff hx,
    hg.eq_zero_iff hx, and_self]

/-- Compositions of modulus functions are modulus functions. -/
theorem IsModulusFunction.comp {f g : ℝ → ℝ} (hf : IsModulusFunction f)
    (hg : IsModulusFunction g) : IsModulusFunction (f ∘ g) := by
  refine ⟨fun _ hx ↦ hf.nonneg (hg.nonneg hx),
    fun _ hx ↦ (hf.eq_zero_iff (hg.nonneg hx)).trans (hg.eq_zero_iff hx),
    fun x y hx hy ↦ ?_,
    hf.monotoneOn.comp hg.monotoneOn fun _ hx ↦ hg.nonneg hx, ?_⟩
  · calc f (g (x + y)) ≤ f (g x + g y) :=
          hf.mono (hg.nonneg (add_nonneg hx hy)) (hg.add_le hx hy)
      _ ≤ f (g x) + f (g y) := hf.add_le (hg.nonneg hx) (hg.nonneg hy)
  · have hf0 : ContinuousWithinAt f (Ici 0) (g 0) := by
      simpa [hg.map_zero] using hf.continuousWithinAt_zero
    exact hf0.comp hg.continuousWithinAt_zero fun _ hx ↦ hg.nonneg hx

/-- Every concave, strictly increasing function on $[0, \infty)$ vanishing and right-continuous at
$0$ is a Nakano–Maddox modulus function. -/
theorem IsModulusFunction.of_concaveOn {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hmono : StrictMonoOn f (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hcont : ContinuousWithinAt f (Set.Ici 0) 0) : IsModulusFunction f := by
  have hnonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ f x := fun x hx ↦
    hf0 ▸ hmono.monotoneOn self_mem_Ici hx hx
  have heq0 : ∀ ⦃x : ℝ⦄, 0 ≤ x → (f x = 0 ↔ x = 0) := fun x hx ↦
    ⟨fun h ↦ hmono.injOn hx self_mem_Ici (h.trans hf0.symm), fun h ↦ h.symm ▸ hf0⟩
  refine ⟨hnonneg, heq0, fun x y hx hy ↦ ?_, hmono.monotoneOn, hcont⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hf0]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [hf0]
  have hs_pos : 0 < x + y := add_pos hx_pos hy_pos
  have h1 : (x / (x + y)) * f (x + y) ≤ f x := by
    have hc := hconc.2 hs_pos.le self_mem_Ici (div_nonneg hx hs_pos.le) (div_nonneg hy hs_pos.le)
      (by rw [← add_div, div_self hs_pos.ne'])
    simpa [smul_eq_mul, hf0, div_mul_cancel₀ _ hs_pos.ne'] using hc
  have h2 : (y / (x + y)) * f (x + y) ≤ f y := by
    have hc := hconc.2 hs_pos.le self_mem_Ici (div_nonneg hy hs_pos.le) (div_nonneg hx hs_pos.le)
      (by rw [← add_div, add_comm y x, div_self hs_pos.ne'])
    simpa [smul_eq_mul, hf0, div_mul_cancel₀ _ hs_pos.ne'] using hc
  calc f (x + y) = ((x + y) / (x + y)) * f (x + y) := by rw [div_self hs_pos.ne', one_mul]
    _ = (x / (x + y)) * f (x + y) + (y / (x + y)) * f (x + y) := by rw [add_div, add_mul]
    _ ≤ f x + f y := add_le_add h1 h2

private lemma isModulusFunction_of_antitoneOn_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hpos : ∀ x > 0, 0 < f' x) (hanti : AntitoneOn f' (Ioi 0)) : IsModulusFunction f := by
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) := by
    rw [interior_Ici]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hderiv x hx).deriv]
    exact hpos x hx
  have hconc : ConcaveOn ℝ (Ici 0) f := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont hdiff ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact hanti hx hy hxy
  exact IsModulusFunction.of_concaveOn hf0 hmono hconc (hcont 0 self_mem_Ici)

/-! ### Unboundedness, upper asymptotic dilation ratio, and compatibility -/

/-- An unbounded modulus function: a Nakano–Maddox modulus function $f$ satisfying
$\lim_{x \to \infty} f(x) = \infty$. -/
def IsUnboundedModulus (f : ℝ → ℝ) : Prop :=
  IsModulusFunction f ∧ Tendsto f atTop atTop

/-- Definitional unfolding of `PaperLib.SequenceSpace.IsUnboundedModulus`. -/
theorem isUnboundedModulus_def (f : ℝ → ℝ) :
    IsUnboundedModulus f ↔ IsModulusFunction f ∧ Tendsto f atTop atTop :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SequenceSpace.IsUnboundedModulus`. -/
@[grind =]
theorem isUnboundedModulus_iff {f : ℝ → ℝ} :
    IsUnboundedModulus f ↔ IsModulusFunction f ∧ Tendsto f atTop atTop :=
  Iff.rfl

/-- An unbounded modulus function is a modulus function. -/
theorem IsUnboundedModulus.isModulusFunction {f : ℝ → ℝ} (hf : IsUnboundedModulus f) :
    IsModulusFunction f :=
  hf.1

/-- An unbounded modulus function tends to $+\infty$ at $+\infty$. -/
theorem IsUnboundedModulus.tendsto_atTop {f : ℝ → ℝ} (hf : IsUnboundedModulus f) :
    Tendsto f atTop atTop :=
  hf.2

/-- The upper asymptotic dilation ratio $\varphi_f(\varepsilon) := \limsup_{n \to \infty}
f(n \varepsilon) / f(n)$ of $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def modulusRatioLimsup (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) atTop

/-- Definitional unfolding of `PaperLib.SequenceSpace.modulusRatioLimsup`. -/
theorem modulusRatioLimsup_def (f : ℝ → ℝ) (ε : ℝ) :
    modulusRatioLimsup f ε = Filter.limsup (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) atTop := by
  rfl

/-- Non-negativity of the dilation quotient $f(x \varepsilon) / f(x)$ for $x, \varepsilon \ge 0$.
-/
theorem IsModulusFunction.ratio_nonneg {f : ℝ → ℝ} (hf : IsModulusFunction f) {x ε : ℝ}
    (hx : 0 ≤ x) (hε : 0 ≤ ε) : 0 ≤ f (x * ε) / f x :=
  div_nonneg (hf.nonneg (mul_nonneg hx hε)) (hf.nonneg hx)

/-- Uniform upper bound $f(x \varepsilon) / f(x) \le \lfloor \varepsilon \rfloor + 1$ for every
$x > 0$ and $\varepsilon \ge 0$. -/
theorem IsModulusFunction.ratio_le_floor_succ {f : ℝ → ℝ} (hf : IsModulusFunction f) {x ε : ℝ}
    (hx : 0 < x) (hε : 0 ≤ ε) : f (x * ε) / f x ≤ (⌊ε⌋₊ + 1 : ℝ) := by
  rw [div_le_iff₀ (hf.pos hx)]
  have hε_le : ε ≤ ((⌊ε⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one ε).le
  calc f (x * ε) ≤ f (x * ((⌊ε⌋₊ + 1 : ℕ) : ℝ)) :=
        hf.mono (mul_nonneg hx.le hε) (mul_le_mul_of_nonneg_left hε_le hx.le)
    _ = f (((⌊ε⌋₊ + 1 : ℕ) : ℝ) * x) := by rw [mul_comm]
    _ ≤ ((⌊ε⌋₊ + 1 : ℕ) : ℝ) * f x := hf.natMul_le (⌊ε⌋₊ + 1) hx.le
    _ = (⌊ε⌋₊ + 1 : ℝ) * f x := by push_cast; rfl

/-- Eventual upper boundedness of $n \mapsto f(n \varepsilon) / f(n)$ for $\varepsilon \ge 0$. -/
theorem IsModulusFunction.isBoundedUnder_le_ratio {f : ℝ → ℝ} (hf : IsModulusFunction f) {ε : ℝ}
    (hε : 0 ≤ ε) : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) :=
  isBoundedUnder_of_eventually_le <|
    (eventually_gt_atTop 0).mono fun _ hn ↦ hf.ratio_le_floor_succ (Nat.cast_pos.mpr hn) hε

/-- Eventual lower boundedness of $n \mapsto f(n \varepsilon) / f(n)$ for $\varepsilon \ge 0$. -/
theorem IsModulusFunction.isBoundedUnder_ge_ratio {f : ℝ → ℝ} (hf : IsModulusFunction f) {ε : ℝ}
    (hε : 0 ≤ ε) : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) :=
  isBoundedUnder_of_eventually_ge <|
    Eventually.of_forall fun n ↦ hf.ratio_nonneg (Nat.cast_nonneg n) hε

/-- Coboundedness from below of $n \mapsto f(n \varepsilon) / f(n)$ for $\varepsilon \ge 0$,
guarding `Filter.limsup` in `ℝ`. -/
theorem IsModulusFunction.isCoboundedUnder_le_ratio {f : ℝ → ℝ} (hf : IsModulusFunction f) {ε : ℝ}
    (hε : 0 ≤ ε) : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) :=
  (hf.isBoundedUnder_ge_ratio hε).isCoboundedUnder_le

/-- Coboundedness from above of $n \mapsto f(n \varepsilon) / f(n)$ for $\varepsilon \ge 0$. -/
theorem IsModulusFunction.isCoboundedUnder_ge_ratio {f : ℝ → ℝ} (hf : IsModulusFunction f) {ε : ℝ}
    (hε : 0 ≤ ε) : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) :=
  (hf.isBoundedUnder_le_ratio hε).isCoboundedUnder_ge

/-- At $\varepsilon = 0$, the upper asymptotic dilation ratio of a modulus function vanishes. -/
theorem IsModulusFunction.modulusRatioLimsup_zero {f : ℝ → ℝ} (hf : IsModulusFunction f) :
    modulusRatioLimsup f 0 = 0 := by
  simp [modulusRatioLimsup, hf.map_zero]

/-- For every $\varepsilon \ge 0$, the upper asymptotic dilation ratio $\varphi_f(\varepsilon)$ is
non-negative. -/
theorem IsModulusFunction.modulusRatioLimsup_nonneg {f : ℝ → ℝ} (hf : IsModulusFunction f) {ε : ℝ}
    (hε : 0 ≤ ε) : 0 ≤ modulusRatioLimsup f ε :=
  le_limsup_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun n ↦ hf.ratio_nonneg (Nat.cast_nonneg n) hε))
    (hf.isBoundedUnder_le_ratio hε)

/-- Finite upper bound $\varphi_f(\varepsilon) \le \lfloor \varepsilon \rfloor + 1$ for every
$\varepsilon \ge 0$. -/
theorem IsModulusFunction.modulusRatioLimsup_le_floor_succ {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {ε : ℝ} (hε : 0 ≤ ε) : modulusRatioLimsup f ε ≤ (⌊ε⌋₊ + 1 : ℝ) :=
  limsup_le_of_le (hf.isCoboundedUnder_le_ratio hε) <|
    (eventually_gt_atTop 0).mono fun _ hn ↦ hf.ratio_le_floor_succ (Nat.cast_pos.mpr hn) hε

/-- Monotonicity of $\varphi_f$ on $[0, \infty)$: if $0 \le \varepsilon_1 \le \varepsilon_2$, then
$\varphi_f(\varepsilon_1) \le \varphi_f(\varepsilon_2)$. -/
theorem IsModulusFunction.modulusRatioLimsup_mono {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    modulusRatioLimsup f ε₁ ≤ modulusRatioLimsup f ε₂ := by
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (hf.isCoboundedUnder_le_ratio h₁) (hf.isBoundedUnder_le_ratio (h₁.trans h₁₂))
  exact div_le_div_of_nonneg_right
    (hf.mono (mul_nonneg (Nat.cast_nonneg n) h₁)
      (mul_le_mul_of_nonneg_left h₁₂ (Nat.cast_nonneg n)))
    (hf.nonneg (Nat.cast_nonneg n))

/-- Compatibility of a modulus function (León-Saavedra–Listán-García–Pérez Fernández–Romero de la
Rosa): the upper asymptotic dilation ratio $\varphi_f(\varepsilon)$ tends to $0$ as
$\varepsilon \to 0^+$. -/
def IsCompatibleModulus (f : ℝ → ℝ) : Prop :=
  Tendsto (modulusRatioLimsup f) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `PaperLib.SequenceSpace.IsCompatibleModulus`. -/
theorem isCompatibleModulus_def (f : ℝ → ℝ) :
    IsCompatibleModulus f ↔ Tendsto (modulusRatioLimsup f) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SequenceSpace.IsCompatibleModulus`. -/
@[grind =]
theorem isCompatibleModulus_iff {f : ℝ → ℝ} :
    IsCompatibleModulus f ↔ Tendsto (modulusRatioLimsup f) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Eventual $\varepsilon$–$\delta$ characterization of compatibility for a modulus function: $f$
is compatible if and only if for every $\delta > 0$ there exists $\varepsilon > 0$ such that
$f(n \varepsilon) / f(n) < \delta$ for all sufficiently large $n$. -/
theorem IsModulusFunction.isCompatibleModulus_iff_eventually {f : ℝ → ℝ}
    (hf : IsModulusFunction f) :
    IsCompatibleModulus f ↔
      ∀ δ > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, f ((n : ℝ) * ε) / f (n : ℝ) < δ := by
  rw [isCompatibleModulus_def]
  constructor
  · intro hcomp δ hδ
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ modulusRatioLimsup f ε < δ :=
      eventually_mem_nhdsWithin.and (hcomp.eventually (Iio_mem_nhds hδ))
    obtain ⟨ε, hε, hlt⟩ := hev.exists
    exact ⟨ε, hε, eventually_lt_of_limsup_lt hlt (hf.isBoundedUnder_le_ratio hε.le)⟩
  · intro h
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun δ hδ ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ha.trans_le (hf.modulusRatioLimsup_nonneg hε.le)
    · obtain ⟨ε₀, hε₀, hev⟩ := h (δ / 2) (half_pos hδ)
      have hle₀ : modulusRatioLimsup f ε₀ ≤ δ / 2 :=
        limsup_le_of_le (hf.isCoboundedUnder_le_ratio hε₀.le) (hev.mono fun _ ↦ le_of_lt)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (hf.modulusRatioLimsup_mono hε.1.le hε.2.le).trans_lt (hle₀.trans_lt (half_lt_self hδ))

/-- Every compatible modulus function is unbounded. -/
theorem IsModulusFunction.isUnboundedModulus_of_isCompatibleModulus {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (hcomp : IsCompatibleModulus f) : IsUnboundedModulus f := by
  refine ⟨hf, ?_⟩
  let g : ℝ → ℝ := fun x ↦ f (max 0 x)
  have hg_mono : Monotone g := fun x y hxy ↦
    hf.mono (le_max_left 0 x) (max_le_max_left 0 hxy)
  have hgf : g =ᶠ[atTop] f :=
    (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ congrArg f (max_eq_right hx)
  rcases tendsto_atTop_of_monotone hg_mono with htop | ⟨L, hL⟩
  · exact htop.congr' hgf
  · exfalso
    have hfL : Tendsto f atTop (𝓝 L) := hL.congr' hgf
    have hf1_le : f 1 ≤ L :=
      ge_of_tendsto hfL ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ hf.mono zero_le_one hx)
    have hL_pos : 0 < L := (hf.pos zero_lt_one).trans_le hf1_le
    obtain ⟨ε, hε, hev⟩ := (hf.isCompatibleModulus_iff_eventually.mp hcomp) (1 / 2) (by norm_num)
    have hlim : Tendsto (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun n : ℕ ↦ f ((n : ℝ) * ε)) atTop (𝓝 L) :=
        hfL.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε)
      have hden : Tendsto (fun n : ℕ ↦ f (n : ℝ)) atTop (𝓝 L) :=
        hfL.comp tendsto_natCast_atTop_atTop
      have hdiv := Filter.Tendsto.div hnum hden hL_pos.ne'
      rwa [div_self hL_pos.ne'] at hdiv
    have hgt : ∀ᶠ n : ℕ in atTop, (3 / 4 : ℝ) < f ((n : ℝ) * ε) / f (n : ℝ) :=
      hlim.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hev.and hgt).exists
    linarith

/-- Compatibility is preserved under addition of two compatible modulus functions. -/
theorem IsModulusFunction.isCompatibleModulus_add {f g : ℝ → ℝ} (hf : IsModulusFunction f)
    (hg : IsModulusFunction g) (hcf : IsCompatibleModulus f) (hcg : IsCompatibleModulus g) :
    IsCompatibleModulus (fun x ↦ f x + g x) := by
  rw [(hf.add hg).isCompatibleModulus_iff_eventually]
  intro δ hδ
  obtain ⟨ε₁, hε₁, hev₁⟩ := hf.isCompatibleModulus_iff_eventually.mp hcf (δ / 2) (half_pos hδ)
  obtain ⟨ε₂, hε₂, hev₂⟩ := hg.isCompatibleModulus_iff_eventually.mp hcg (δ / 2) (half_pos hδ)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hev₁, hev₂] with n hn h1 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε_pos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hfn : 0 < f n := hf.pos hn_pos
  have hgn : 0 < g n := hg.pos hn_pos
  have hle1 : f ((n : ℝ) * min ε₁ ε₂) / (f n + g n) ≤ f ((n : ℝ) * ε₁) / f n := by
    calc f ((n : ℝ) * min ε₁ ε₂) / (f n + g n)
        ≤ f ((n : ℝ) * min ε₁ ε₂) / f n :=
          div_le_div_of_nonneg_left (hf.nonneg (mul_nonneg hn_pos.le hε_pos.le)) hfn
            (le_add_of_nonneg_right hgn.le)
      _ ≤ f ((n : ℝ) * ε₁) / f n :=
          div_le_div_of_nonneg_right
            (hf.mono (mul_nonneg hn_pos.le hε_pos.le)
              (mul_le_mul_of_nonneg_left (min_le_left ε₁ ε₂) hn_pos.le))
            hfn.le
  have hle2 : g ((n : ℝ) * min ε₁ ε₂) / (f n + g n) ≤ g ((n : ℝ) * ε₂) / g n := by
    calc g ((n : ℝ) * min ε₁ ε₂) / (f n + g n)
        ≤ g ((n : ℝ) * min ε₁ ε₂) / g n :=
          div_le_div_of_nonneg_left (hg.nonneg (mul_nonneg hn_pos.le hε_pos.le)) hgn
            (le_add_of_nonneg_left hfn.le)
      _ ≤ g ((n : ℝ) * ε₂) / g n :=
          div_le_div_of_nonneg_right
            (hg.mono (mul_nonneg hn_pos.le hε_pos.le)
              (mul_le_mul_of_nonneg_left (min_le_right ε₁ ε₂) hn_pos.le))
            hgn.le
  rw [add_div]
  linarith

/-- Perturbation stability of compatibility: adding a modulus $g$ with $g(x) / f(x) \to 0$ as
$x \to \infty$ to a compatible modulus $f$ preserves compatibility. -/
theorem IsModulusFunction.isCompatibleModulus_add_of_tendsto_div_zero {f g : ℝ → ℝ}
    (hf : IsModulusFunction f) (hg : IsModulusFunction g) (hcf : IsCompatibleModulus f)
    (hdiv : Tendsto (fun x : ℝ ↦ g x / f x) atTop (𝓝 0)) :
    IsCompatibleModulus (fun x ↦ f x + g x) := by
  rw [(hf.add hg).isCompatibleModulus_iff_eventually]
  intro δ hδ
  obtain ⟨ε, hε, hev⟩ := hf.isCompatibleModulus_iff_eventually.mp hcf (δ / 2) (half_pos hδ)
  have hg_ev : ∀ᶠ n : ℕ in atTop, g ((n : ℝ) * ε) / f ((n : ℝ) * ε) < 1 :=
    (hdiv.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε)).eventually
      (Iio_mem_nhds zero_lt_one)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hev, hg_ev] with n hn hfn_lt hgf_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfn_pos : 0 < f n := hf.pos hn_pos
  have hfnε_pos : 0 < f ((n : ℝ) * ε) := hf.pos (mul_pos hn_pos hε)
  have hg_lt : g ((n : ℝ) * ε) < f ((n : ℝ) * ε) := (div_lt_one hfnε_pos).mp hgf_lt
  have hsum_nonneg : 0 ≤ f ((n : ℝ) * ε) + g ((n : ℝ) * ε) :=
    add_nonneg hfnε_pos.le (hg.nonneg (mul_nonneg hn_pos.le hε.le))
  calc (f ((n : ℝ) * ε) + g ((n : ℝ) * ε)) / (f n + g n)
      ≤ (f ((n : ℝ) * ε) + g ((n : ℝ) * ε)) / f n :=
        div_le_div_of_nonneg_left hsum_nonneg hfn_pos (le_add_of_nonneg_right (hg.nonneg hn_pos.le))
    _ = f ((n : ℝ) * ε) / f n + g ((n : ℝ) * ε) / f n := add_div _ _ _
    _ ≤ f ((n : ℝ) * ε) / f n + f ((n : ℝ) * ε) / f n :=
        add_le_add_right (div_le_div_of_nonneg_right hg_lt.le hfn_pos.le) _
    _ < δ / 2 + δ / 2 := add_lt_add hfn_lt hfn_lt
    _ = δ := add_halves δ

private lemma not_isCompatibleModulus_of_forall_pos {f : ℝ → ℝ}
    (h : ∀ ε > 0, modulusRatioLimsup f ε = 1) : ¬ IsCompatibleModulus f := by
  intro hcomp
  have h1 : Tendsto (modulusRatioLimsup f) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (h ε hε).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hcomp)

/-! ### Canonical compatible and non-compatible modulus examples -/

/-- The identity map $x \mapsto x$ is a Nakano–Maddox modulus function. -/
theorem isModulusFunction_id : IsModulusFunction (fun x : ℝ ↦ x) :=
  ⟨fun _ hx ↦ hx, fun _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ le_rfl, monotoneOn_id, continuousWithinAt_id⟩

/-- The identity map $x \mapsto x$ is an unbounded modulus function. -/
theorem isUnboundedModulus_id : IsUnboundedModulus (fun x : ℝ ↦ x) :=
  ⟨isModulusFunction_id, tendsto_id⟩

/-- For every $\varepsilon \in \mathbb{R}$, the upper asymptotic dilation ratio of $x \mapsto x$ is
$\varepsilon$. -/
theorem modulusRatioLimsup_id (ε : ℝ) :
    modulusRatioLimsup (fun x : ℝ ↦ x) ε = ε := by
  have hev : ∀ᶠ n : ℕ in atTop, ε = ((n : ℝ) * ε) / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_left₀ ε (Nat.cast_ne_zero.mpr hn.ne')).symm
  exact (tendsto_const_nhds.congr' hev).limsup_eq

/-- The identity map $x \mapsto x$ is a compatible modulus function. -/
theorem isCompatibleModulus_id : IsCompatibleModulus (fun x : ℝ ↦ x) := by
  rw [isCompatibleModulus_def]
  refine (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact (modulusRatioLimsup_id ε).symm

/-- For every $p \in (0, 1]$, the power function $x \mapsto x^p$ is a Nakano–Maddox modulus
function. -/
theorem isModulusFunction_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsModulusFunction (fun x : ℝ ↦ x ^ p) :=
  IsModulusFunction.of_concaveOn (Real.zero_rpow hp0.ne')
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp0)
    (Real.concaveOn_rpow hp0.le hp1)
    (Real.continuous_rpow_const hp0.le).continuousWithinAt

/-- For every $p \in (0, 1]$, the power function $x \mapsto x^p$ is an unbounded modulus function.
-/
theorem isUnboundedModulus_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsUnboundedModulus (fun x : ℝ ↦ x ^ p) :=
  ⟨isModulusFunction_rpow hp0 hp1, tendsto_rpow_atTop hp0⟩

/-- For every $p \in \mathbb{R}$ and $\varepsilon \ge 0$, the upper asymptotic dilation ratio of
$x \mapsto x^p$ equals $\varepsilon^p$. -/
theorem modulusRatioLimsup_rpow {p ε : ℝ} (hε : 0 ≤ ε) :
    modulusRatioLimsup (fun x : ℝ ↦ x ^ p) ε = ε ^ p := by
  have hev : ∀ᶠ n : ℕ in atTop, ε ^ p = ((n : ℝ) * ε) ^ p / (n : ℝ) ^ p := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.mul_rpow hn_pos.le hε, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hn_pos p).ne']
  exact (tendsto_const_nhds.congr' hev).limsup_eq

/-- For every $p > 0$, the power function $x \mapsto x^p$ satisfies compatibility
$\lim_{\varepsilon \to 0^+} \varphi_{x^p}(\varepsilon) = 0$. -/
theorem isCompatibleModulus_rpow {p : ℝ} (hp0 : 0 < p) :
    IsCompatibleModulus (fun x : ℝ ↦ x ^ p) := by
  rw [isCompatibleModulus_def]
  have hcont : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using
      ((Real.continuous_rpow_const hp0.le).tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (modulusRatioLimsup_rpow (mem_Ioi.mp hε).le).symm

/-- For $0 < p \le 1$ and $0 < q \le 1$, $x \mapsto x^p + x^q$ is a Nakano–Maddox modulus function.
-/
theorem isModulusFunction_rpow_add_rpow {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : IsModulusFunction (fun x : ℝ ↦ x ^ p + x ^ q) :=
  (isModulusFunction_rpow hp0 hp1).add (isModulusFunction_rpow hq0 hq1)

/-- For $0 < p \le 1$ and $0 < q \le 1$, $x \mapsto x^p + x^q$ is a compatible modulus function. -/
theorem isCompatibleModulus_rpow_add_rpow {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : IsCompatibleModulus (fun x : ℝ ↦ x ^ p + x ^ q) :=
  (isModulusFunction_rpow hp0 hp1).isCompatibleModulus_add (isModulusFunction_rpow hq0 hq1)
    (isCompatibleModulus_rpow hp0) (isCompatibleModulus_rpow hq0)

/-- The bounded rational function $x \mapsto x / (x + 1)$ is a Nakano–Maddox modulus function. -/
theorem isModulusFunction_div_add_one : IsModulusFunction (fun x : ℝ ↦ x / (x + 1)) := by
  refine isModulusFunction_of_antitoneOn_deriv (f' := fun x ↦ 1 / (x + 1) ^ 2)
    (by simp) ?_ ?_ (fun x hx ↦ by positivity) ?_
  · exact continuousOn_id.div (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      linarith [mem_Ici.mp hx]
  · intro x hx
    have hden : x + 1 ≠ 0 := by linarith
    exact (((hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const (1 : ℝ)) hden)).congr_deriv
      (by ring)
  · intro x hx y _ hxy
    have hx1 : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hx1)
      (pow_le_pow_left₀ hx1.le (by linarith) 2)

/-- The modulus function $x \mapsto x / (x + 1)$ is bounded above by $1$, hence not unbounded. -/
theorem not_isUnboundedModulus_div_add_one : ¬ IsUnboundedModulus (fun x : ℝ ↦ x / (x + 1)) := by
  intro h
  have hev := (h.tendsto_atTop.eventually_gt_atTop 1).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨x, hx_gt, hx_nonneg⟩ := hev.exists
  have hx_le : x / (x + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

/-- Because $x \mapsto x / (x + 1)$ is bounded, it is not a compatible modulus function. -/
theorem not_isCompatibleModulus_div_add_one : ¬ IsCompatibleModulus (fun x : ℝ ↦ x / (x + 1)) :=
  fun h ↦ not_isUnboundedModulus_div_add_one
    (isModulusFunction_div_add_one.isUnboundedModulus_of_isCompatibleModulus h)

/-- Perturbing the identity by $x / (x + 1)$ yields a modulus function
$x \mapsto x + x / (x + 1)$. -/
theorem isModulusFunction_add_div_add_one : IsModulusFunction (fun x : ℝ ↦ x + x / (x + 1)) :=
  isModulusFunction_id.add isModulusFunction_div_add_one

/-- The perturbed linear modulus $x \mapsto x + x / (x + 1)$ is compatible. -/
theorem isCompatibleModulus_add_div_add_one :
    IsCompatibleModulus (fun x : ℝ ↦ x + x / (x + 1)) := by
  refine isModulusFunction_id.isCompatibleModulus_add_of_tendsto_div_zero
    isModulusFunction_div_add_one isCompatibleModulus_id ?_
  have hinv : Tendsto (fun x : ℝ ↦ (x + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne', (show x + 1 ≠ 0 by linarith)]

/-- The logarithmic function $x \mapsto \ln(x + 1)$ is a Nakano–Maddox modulus function. -/
theorem isModulusFunction_log_add_one : IsModulusFunction (fun x : ℝ ↦ Real.log (x + 1)) := by
  refine isModulusFunction_of_antitoneOn_deriv (f' := fun x ↦ (x + 1)⁻¹)
    (by simp) ?_ ?_ (fun x hx ↦ inv_pos.mpr (by linarith)) ?_
  · exact Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun x hx ↦
      (by linarith [mem_Ici.mp hx] : x + 1 ≠ 0)
  · intro x hx
    have h := ((hasDerivAt_id' x).add_const (1 : ℝ)).log (by linarith)
    simpa [one_div] using h
  · intro x hx y _ hxy
    exact inv_anti₀ (by linarith [mem_Ioi.mp hx]) (by linarith)

/-- The logarithmic modulus $x \mapsto \ln(x + 1)$ is unbounded. -/
theorem isUnboundedModulus_log_add_one : IsUnboundedModulus (fun x : ℝ ↦ Real.log (x + 1)) :=
  ⟨isModulusFunction_log_add_one,
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

/-- For every $\varepsilon > 0$, $\lim_{n \to \infty} \ln(1 + n \varepsilon) / \ln(1 + n) = 1$. -/
theorem tendsto_log_one_add_mul_div_log_one_add {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ) * ε) / Real.log (1 + (n : ℝ))) atTop (𝓝 1) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log (1 + x * ε) / Real.log (1 + x)) atTop (𝓝 1) := by
    have hnum_rem : Tendsto (fun x : ℝ ↦ Real.log (ε + x⁻¹) / Real.log x) atTop (𝓝 0) := by
      have hlog_ε : Tendsto (fun x : ℝ ↦ Real.log (ε + x⁻¹)) atTop (𝓝 (Real.log ε)) := by
        have hsum : Tendsto (fun x : ℝ ↦ ε + x⁻¹) atTop (𝓝 ε) := by
          simpa using (tendsto_const_nhds (x := ε)).add tendsto_inv_atTop_zero
        exact (Real.continuousAt_log hε.ne').tendsto.comp hsum
      exact hlog_ε.div_atTop Real.tendsto_log_atTop
    have hden_rem : Tendsto (fun x : ℝ ↦ Real.log (1 + x⁻¹) / Real.log x) atTop (𝓝 0) := by
      have hlog_1 : Tendsto (fun x : ℝ ↦ Real.log (1 + x⁻¹)) atTop (𝓝 (Real.log 1)) := by
        have hsum : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp hsum
      exact hlog_1.div_atTop Real.tendsto_log_atTop
    have hquot : Tendsto
        (fun x : ℝ ↦ (1 + Real.log (ε + x⁻¹) / Real.log x) /
          (1 + Real.log (1 + x⁻¹) / Real.log x)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.log (ε + x⁻¹) / Real.log x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hnum_rem
      have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + x⁻¹) / Real.log x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hden_rem
      have hdiv := Filter.Tendsto.div h1 h2 one_ne_zero
      rwa [div_one] at hdiv
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hlog1x_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    have hε_pos : 0 < ε + x⁻¹ := add_pos hε (inv_pos.mpr hx_pos)
    have h1_pos : 0 < 1 + x⁻¹ := add_pos zero_lt_one (inv_pos.mpr hx_pos)
    have hid1 : 1 + x * ε = x * (ε + x⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hx_pos.ne', add_comm]
    have hid2 : 1 + x = x * (1 + x⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hx_pos.ne', add_comm]
    have hl1 : Real.log (1 + x * ε) = Real.log x + Real.log (ε + x⁻¹) := by
      rw [hid1, Real.log_mul hx_pos.ne' hε_pos.ne']
    have hl2 : Real.log (1 + x) = Real.log x + Real.log (1 + x⁻¹) := by
      rw [hid2, Real.log_mul hx_pos.ne' h1_pos.ne']
    have hden_ne : 1 + Real.log (1 + x⁻¹) / Real.log x ≠ 0 := by
      have : 1 + Real.log (1 + x⁻¹) / Real.log x = Real.log (1 + x) / Real.log x := by
        rw [hl2, add_div, div_self hlog_pos.ne']
      rw [this]
      exact (div_pos hlog1x_pos hlog_pos).ne'
    rw [hl1, hl2]
    field_simp [hlog_pos.ne', hden_ne]
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- For every $\varepsilon > 0$, $\varphi_{\ln(\cdot + 1)}(\varepsilon) = 1$. -/
theorem modulusRatioLimsup_log_add_one {ε : ℝ} (hε : 0 < ε) :
    modulusRatioLimsup (fun x : ℝ ↦ Real.log (x + 1)) ε = 1 := by
  have h := (tendsto_log_one_add_mul_div_log_one_add hε).congr fun n ↦ by
    rw [add_comm 1 ((n : ℝ) * ε), add_comm 1 (n : ℝ)]
  exact h.limsup_eq

/-- The logarithmic modulus $x \mapsto \ln(x + 1)$ is not compatible. -/
theorem not_isCompatibleModulus_log_add_one :
    ¬ IsCompatibleModulus (fun x : ℝ ↦ Real.log (x + 1)) :=
  not_isCompatibleModulus_of_forall_pos fun _ hε ↦ modulusRatioLimsup_log_add_one hε

private lemma tendsto_log_add_one_div_rpow_atTop {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x ^ p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log 2 / x ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp0)
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp0).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦ Real.log 2 / x ^ p + Real.log x / x ^ p) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) p)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hle : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul two_ne_zero hx_pos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hx_pos.le p)

/-- For every $p \in (0, 1]$, $x \mapsto x^p + \ln(x + 1)$ is a Nakano–Maddox modulus function. -/
theorem isModulusFunction_rpow_add_log_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsModulusFunction (fun x : ℝ ↦ x ^ p + Real.log (x + 1)) :=
  (isModulusFunction_rpow hp0 hp1).add isModulusFunction_log_add_one

/-- For every $p \in (0, 1]$, $x \mapsto x^p + \ln(x + 1)$ is a compatible modulus function. -/
theorem isCompatibleModulus_rpow_add_log_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsCompatibleModulus (fun x : ℝ ↦ x ^ p + Real.log (x + 1)) :=
  (isModulusFunction_rpow hp0 hp1).isCompatibleModulus_add_of_tendsto_div_zero
    isModulusFunction_log_add_one (isCompatibleModulus_rpow hp0)
    (tendsto_log_add_one_div_rpow_atTop hp0)

/-- Exact asymptotic dilation limit for $x \mapsto x + \ln(x + 1)$: for every $\varepsilon > 0$,
$\lim_{n \to \infty} \frac{n \varepsilon + \ln(1 + n \varepsilon)}{n + \ln(n + 1)} = \varepsilon$.
-/
theorem tendsto_add_log_div_add_log {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) * ε + Real.log (1 + (n : ℝ) * ε)) / ((n : ℝ) + Real.log ((n : ℝ) + 1)))
      atTop (𝓝 ε) := by
  have hlog_id : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_log_add_one_div_rpow_atTop zero_lt_one
  have hnum : Tendsto (fun n : ℕ ↦ ε + ε * (Real.log ((n : ℝ) * ε + 1) / ((n : ℝ) * ε)))
      atTop (𝓝 ε) := by
    have hcomp := hlog_id.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hcomp)
  have hden : Tendsto (fun n : ℕ ↦ 1 + Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog_id.comp tendsto_natCast_atTop_atTop)
  have hquot : Tendsto
      (fun n : ℕ ↦ (ε + ε * (Real.log ((n : ℝ) * ε + 1) / ((n : ℝ) * ε))) /
        (1 + Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 ε) := by
    have hdiv := Filter.Tendsto.div hnum hden one_ne_zero
    rwa [div_one] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < (n : ℝ) + Real.log ((n : ℝ) + 1) :=
    add_pos_of_pos_of_nonneg hn_pos (Real.log_nonneg (by linarith))
  have hden1_pos : 0 < 1 + Real.log ((n : ℝ) + 1) / (n : ℝ) := by
    have hrew : 1 + Real.log ((n : ℝ) + 1) / (n : ℝ) =
        ((n : ℝ) + Real.log ((n : ℝ) + 1)) / (n : ℝ) := by
      rw [add_div, div_self hn_pos.ne']
    rw [hrew]
    exact div_pos hden_pos hn_pos
  rw [add_comm 1 ((n : ℝ) * ε)]
  field_simp [hn_pos.ne', hε.ne', hden_pos.ne', hden1_pos.ne']

/-- The principal branch `Real.lambertW` ($W_0$) of the Lambert $W$ function is a Nakano–Maddox
modulus function. -/
theorem isModulusFunction_lambertW : IsModulusFunction Real.lambertW := by
  have hneg : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  refine isModulusFunction_of_antitoneOn_deriv
    (f' := fun x ↦ Real.exp (-Real.lambertW x) / (1 + Real.lambertW x))
    Real.lambertW_zero
    (Real.continuousOn_lambertW.mono (Ici_subset_Ici.mpr hneg.le))
    (fun x hx ↦ Real.hasDerivAt_lambertW (hneg.trans hx))
    (fun x hx ↦ div_pos (Real.exp_pos _) (by linarith [Real.lambertW_pos hx])) ?_
  intro x hx y hy hxy
  dsimp only
  have hWx : 0 ≤ Real.lambertW x := Real.lambertW_nonneg (mem_Ioi.mp hx).le
  have hWxy : Real.lambertW x ≤ Real.lambertW y :=
    Real.lambertW_monoOn (hneg.le.trans (mem_Ioi.mp hx).le)
      (hneg.le.trans (mem_Ioi.mp hy).le) hxy
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hWxy))
    (inv_anti₀ (by linarith) (by linarith)) (inv_nonneg.mpr (by linarith))
    (Real.exp_pos _).le

/-- The principal Lambert $W$ branch `Real.lambertW` is an unbounded modulus function. -/
theorem isUnboundedModulus_lambertW : IsUnboundedModulus Real.lambertW :=
  ⟨isModulusFunction_lambertW, Real.tendsto_lambertW_atTop⟩

/-- For every $\varepsilon > 0$, $\lim_{n \to \infty} W_0(n \varepsilon) / W_0(n) = 1$. -/
theorem tendsto_lambertW_mul_div_lambertW {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.lambertW ((n : ℝ) * ε) / Real.lambertW (n : ℝ)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.lambertW (x * ε) / Real.lambertW x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.lambertW (x * ε) / Real.log (x * ε)) atTop (𝓝 1) :=
      Real.tendsto_lambertW_div_log_atTop.comp (tendsto_id.atTop_mul_const hε)
    have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.log ε / Real.log x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have h3 : Tendsto (fun x : ℝ ↦ (Real.lambertW x / Real.log x)⁻¹) atTop (𝓝 1) := by
      simpa using Real.tendsto_lambertW_div_log_atTop.inv₀ one_ne_zero
    have hprod : Tendsto
        (fun x : ℝ ↦ (Real.lambertW (x * ε) / Real.log (x * ε)) *
          (1 + Real.log ε / Real.log x) * (Real.lambertW x / Real.log x)⁻¹) atTop (𝓝 1) := by
      simpa using (h1.mul h2).mul h3
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 ε⁻¹)] with x hx
    have hx_gt1 : 1 < x := lt_of_le_of_lt (le_max_left 1 ε⁻¹) hx
    have hx_gt_inv : ε⁻¹ < x := lt_of_le_of_lt (le_max_right 1 ε⁻¹) hx
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hxε_gt1 : 1 < x * ε := by
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ < x * ε := mul_lt_mul_of_pos_right hx_gt_inv hε
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hlogxε_pos : 0 < Real.log (x * ε) := Real.log_pos hxε_gt1
    have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    have hratio : 1 + Real.log ε / Real.log x = Real.log (x * ε) / Real.log x := by
      rw [Real.log_mul hx_pos.ne' hε.ne', add_div, div_self hlogx_pos.ne']
    rw [hratio]
    field_simp [hlogx_pos.ne', hlogxε_pos.ne', hWx_pos.ne']
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- For every $\varepsilon > 0$, $\varphi_{W_0}(\varepsilon) = 1$. -/
theorem modulusRatioLimsup_lambertW {ε : ℝ} (hε : 0 < ε) :
    modulusRatioLimsup Real.lambertW ε = 1 :=
  (tendsto_lambertW_mul_div_lambertW hε).limsup_eq

/-- The principal Lambert $W$ branch `Real.lambertW` is not a compatible modulus function. -/
theorem not_isCompatibleModulus_lambertW : ¬ IsCompatibleModulus Real.lambertW :=
  not_isCompatibleModulus_of_forall_pos fun _ hε ↦ modulusRatioLimsup_lambertW hε

end PaperLib.SequenceSpace
