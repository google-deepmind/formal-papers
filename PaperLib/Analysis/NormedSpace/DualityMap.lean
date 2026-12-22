module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General $p$-Duality Mappings and $p$-Convex Normed Spaces

This module extends `PaperLib.Analysis.NormedSpace.Smoothness` and
`TauCeti.Analysis.Normed.Module.DualitySet` with set-valued and single-valued $p$-duality
mappings (gauge $t \mapsto t^{p - 1}$), Gâteaux differentiability of $\frac{1}{p} \|\cdot\|^p$,
norm-to-weak* demicontinuity of the $p$-duality map on smooth spaces, and $p$-convex normed
spaces.

## Main declarations

* `NormedSpace.dualitySetP`: set-valued $p$-duality mapping
  $J_p(x) = \{f \in E^* : f(x) = \|x\| \|f\| \wedge \|f\| = \|x\|^{p - 1}\}$.
* `NormedSpace.dualitySetP_two_eq_dualitySet`, `NormedSpace.dualitySetP_zero`,
  `NormedSpace.dualitySetP_nonempty`, `NormedSpace.convex_dualitySetP`: coincidence with
  `TauCeti.dualitySet` at $p = 2$, nonemptiness via Hahn--Banach, and convexity for $p > 1$.
* `NormedSpace.isSmoothNorm_iff_existsUnique_unit_dual`,
  `NormedSpace.isSmoothNorm_iff_forall_dualitySetP_subsingleton`,
  `NormedSpace.strictConvexSpace_iff_dualitySetP_strictMono`: characterizations of smoothness
  and strict convexity via $J_p$.
* `NormedSpace.dualityMapP`: single-valued $p$-duality map on smooth seminormed spaces, with
  homogeneity, norm, pairing, strict monotonicity, and injectivity properties.
* `NormedSpace.hasDerivAt_norm_rpow_div_add_smul`: Gâteaux differentiability of
  $x \mapsto \frac{1}{p} \|x\|^p$ with directional derivative `dualityMapP p x h`.
* `NormedSpace.continuous_toWeakDual_dualityMapP`, `NormedSpace.continuous_dualityMapP_eval`:
  norm-to-weak* continuity (demicontinuity) of `dualityMapP p` on smooth spaces.
* `NormedSpace.IsPConvexWith`, `NormedSpace.IsPConvex`: $p$-convex normed spaces, implying
  `UniformConvexSpace` for $p > 1$ and forcing $p \ge 2$ on nontrivial normed spaces.
* `InnerProductSpace.dualityMapP_two_eq_toDualMap`, `InnerProductSpace.dualityMapP_two_eq_toDual`,
  `InnerProductSpace.isPConvexWith_two_one`: identification of $J_2$ with Riesz duality and
  $2$-convexity with constant $1$ on real inner product spaces.
* `NormedSpace.isPConvexWith_real_two_one`, `NormedSpace.isPConvex_real_two`,
  `NormedSpace.not_isPConvex_pi_fin_two`, `NormedSpace.not_convex_dualitySetP_one_zero`,
  `NormedSpace.not_strictMono_dualitySetP_one_real`: non-vacuity and sharpness witnesses.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace NormedSpace

/-! ### Set-valued $p$-duality mapping -/

section DualitySetP

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set-valued **$p$-duality mapping** $J_p(x)$ of a vector `x` in a real seminormed space,
consisting of all continuous linear functionals `f` satisfying `f x = ‖x‖ * ‖f‖` and
`‖f‖ = ‖x‖ ^ (p - 1)`. -/
def dualitySetP (p : ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {f | f x = ‖x‖ * ‖f‖ ∧ ‖f‖ = ‖x‖ ^ (p - 1)}

/-- Defining set-comprehension formula for `NormedSpace.dualitySetP`. -/
theorem dualitySetP_def (p : ℝ) (x : E) :
    dualitySetP p x = {f | f x = ‖x‖ * ‖f‖ ∧ ‖f‖ = ‖x‖ ^ (p - 1)} := by
  rfl

@[simp, grind =]
theorem mem_dualitySetP_iff {p : ℝ} {x : E} {f : StrongDual ℝ E} :
    f ∈ dualitySetP p x ↔ f x = ‖x‖ * ‖f‖ ∧ ‖f‖ = ‖x‖ ^ (p - 1) := by
  rfl

omit [NormedSpace ℝ E] in
private lemma norm_mul_rpow_sub_one {p : ℝ} (hp : 0 < p) (x : E) :
    ‖x‖ * ‖x‖ ^ (p - 1) = ‖x‖ ^ p := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, zero_mul, Real.zero_rpow hp.ne']
  · calc
      ‖x‖ * ‖x‖ ^ (p - 1) = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (p - 1) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
      _ = ‖x‖ ^ p := by ring_nf

private lemma eq_zero_of_norm_eq_zero {f : StrongDual ℝ E} (hf : ‖f‖ = 0) : f = 0 := by
  ext y
  have h : ‖f y‖ ≤ 0 := by simpa [hf] using f.le_opNorm y
  exact norm_le_zero_iff.mp h

/-- For `1 < p`, membership in `dualitySetP p x` is equivalent to `f x = ‖x‖ ^ p` and
`‖f‖ = ‖x‖ ^ (p - 1)`. -/
theorem mem_dualitySetP_iff_of_one_lt {p : ℝ} (hp : 1 < p) {x : E} {f : StrongDual ℝ E} :
    f ∈ dualitySetP p x ↔ f x = ‖x‖ ^ p ∧ ‖f‖ = ‖x‖ ^ (p - 1) := by
  rw [mem_dualitySetP_iff]
  constructor
  · rintro ⟨hfx, hfn⟩
    refine ⟨?_, hfn⟩
    rw [hfx, hfn, norm_mul_rpow_sub_one (by linarith : 0 < p)]
  · rintro ⟨hfx, hfn⟩
    refine ⟨?_, hfn⟩
    rw [hfx, hfn, norm_mul_rpow_sub_one (by linarith : 0 < p)]

/-- For `1 < p`, the norm equality in `dualitySetP p x` may be relaxed to `‖f‖ ≤ ‖x‖ ^ (p - 1)`. -/
theorem mem_dualitySetP_iff_norm_le_of_one_lt {p : ℝ} (hp : 1 < p) {x : E} {f : StrongDual ℝ E} :
    f ∈ dualitySetP p x ↔ f x = ‖x‖ ^ p ∧ ‖f‖ ≤ ‖x‖ ^ (p - 1) := by
  rw [mem_dualitySetP_iff_of_one_lt hp]
  refine ⟨fun ⟨hfx, hfn⟩ ↦ ⟨hfx, hfn.le⟩, fun ⟨hfx, hle⟩ ↦ ⟨hfx, le_antisymm hle ?_⟩⟩
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    exact norm_nonneg f
  · have hop : ‖x‖ ^ p ≤ ‖f‖ * ‖x‖ := by
      calc
        ‖x‖ ^ p = f x := hfx.symm
        _ ≤ ‖f x‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    rw [← norm_mul_rpow_sub_one (by linarith : 0 < p) x, mul_comm ‖x‖] at hop
    exact le_of_mul_le_mul_right hop hx

/-- At `p = 2`, `dualitySetP 2 x` coincides with `TauCeti.dualitySet ℝ x`. -/
theorem dualitySetP_two_eq_dualitySet (x : E) :
    dualitySetP 2 x = TauCeti.dualitySet ℝ x := by
  ext f
  rw [mem_dualitySetP_iff_of_one_lt one_lt_two, TauCeti.mem_dualitySet_iff]
  norm_num

/-- For `1 < p`, the $p$-duality set of the zero vector is `{0}`. -/
theorem dualitySetP_zero {p : ℝ} (hp : 1 < p) : dualitySetP p (0 : E) = {0} := by
  ext f
  rw [mem_dualitySetP_iff_of_one_lt hp, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hfn⟩
    rw [norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] at hfn
    exact eq_zero_of_norm_eq_zero hfn
  · rintro rfl
    simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]

/-- For `1 < p`, the $p$-duality set `dualitySetP p x` is nonempty by Hahn--Banach. -/
theorem dualitySetP_nonempty {p : ℝ} (hp : 1 < p) (x : E) : (dualitySetP p x).Nonempty := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
  have hgx' : g x = ‖x‖ := by simpa using hgx
  refine ⟨‖x‖ ^ (p - 1) • g, (mem_dualitySetP_iff_norm_le_of_one_lt hp).mpr ⟨?_, ?_⟩⟩
  · simp only [smul_apply, smul_eq_mul, hgx']
    rw [mul_comm, norm_mul_rpow_sub_one (by linarith : 0 < p)]
  · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg x) _) hg

/-- For `1 < p`, the $p$-duality set `dualitySetP p x` is convex. -/
theorem convex_dualitySetP {p : ℝ} (hp : 1 < p) (x : E) : Convex ℝ (dualitySetP p x) := by
  intro f hf g hg a b ha hb hab
  obtain ⟨hfx, hfn⟩ := (mem_dualitySetP_iff_norm_le_of_one_lt hp).mp hf
  obtain ⟨hgx, hgn⟩ := (mem_dualitySetP_iff_norm_le_of_one_lt hp).mp hg
  refine (mem_dualitySetP_iff_norm_le_of_one_lt hp).mpr ⟨?_, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, hfx, hgx]
    calc
      a * ‖x‖ ^ p + b * ‖x‖ ^ p = (a + b) * ‖x‖ ^ p := (add_mul a b _).symm
      _ = ‖x‖ ^ p := by rw [hab, one_mul]
  · calc
      ‖a • f + b • g‖ ≤ ‖a • f‖ + ‖b • g‖ := norm_add_le _ _
      _ = a * ‖f‖ + b * ‖g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ‖x‖ ^ (p - 1) + b * ‖x‖ ^ (p - 1) := by gcongr
      _ = ‖x‖ ^ (p - 1) := by rw [← add_mul, hab, one_mul]

/-- For `1 < p`, a real seminormed space has a smooth norm if and only if `dualitySetP p x` is a
subsingleton for every `x : E`. -/
theorem isSmoothNorm_iff_forall_dualitySetP_subsingleton {p : ℝ} (hp : 1 < p) :
    IsSmoothNorm E ↔ ∀ x : E, (dualitySetP p x).Subsingleton := by
  rw [isSmoothNorm_iff]
  refine forall_congr' fun x ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · have h1 : (TauCeti.dualitySet ℝ x).Subsingleton := by
      intro f₁ hf₁ f₂ hf₂
      rw [eq_zero_of_norm_eq_zero ((TauCeti.mem_dualitySet_iff.mp hf₁).2.trans hx.symm),
        eq_zero_of_norm_eq_zero ((TauCeti.mem_dualitySet_iff.mp hf₂).2.trans hx.symm)]
    have h2 : (dualitySetP p x).Subsingleton := by
      intro f₁ hf₁ f₂ hf₂
      have hn1 : ‖f₁‖ = 0 := by
        rw [(mem_dualitySetP_iff_of_one_lt hp).mp hf₁ |>.2, ← hx,
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      have hn2 : ‖f₂‖ = 0 := by
        rw [(mem_dualitySetP_iff_of_one_lt hp).mp hf₂ |>.2, ← hx,
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      rw [eq_zero_of_norm_eq_zero hn1, eq_zero_of_norm_eq_zero hn2]
    exact iff_of_true h1 h2
  · have hmap : ∀ {f : StrongDual ℝ E}, f ∈ TauCeti.dualitySet ℝ x →
        ‖x‖ ^ (p - 2) • f ∈ dualitySetP p x := by
      intro f hf
      obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      refine (mem_dualitySetP_iff_of_one_lt hp).mpr ⟨?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul, hfx]
        calc
          ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) * ‖x‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
          _ = ‖x‖ ^ (p - 2 + 2) := (Real.rpow_add hx (p - 2) 2).symm
          _ = ‖x‖ ^ p := by ring_nf
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), hfn]
        calc
          ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ (p - 2 + 1) := (Real.rpow_add hx (p - 2) 1).symm
          _ = ‖x‖ ^ (p - 1) := by ring_nf
    have hinv : ∀ {g : StrongDual ℝ E}, g ∈ dualitySetP p x →
        ‖x‖ ^ (2 - p) • g ∈ TauCeti.dualitySet ℝ x := by
      intro g hg
      obtain ⟨hgx, hgn⟩ := (mem_dualitySetP_iff_of_one_lt hp).mp hg
      refine TauCeti.mem_dualitySet_iff.mpr ⟨?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul, hgx]
        calc
          ‖x‖ ^ (2 - p) * ‖x‖ ^ p = ‖x‖ ^ (2 - p + p) := (Real.rpow_add hx (2 - p) p).symm
          _ = ‖x‖ ^ (2 : ℝ) := by ring_nf
          _ = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), hgn]
        calc
          ‖x‖ ^ (2 - p) * ‖x‖ ^ (p - 1) = ‖x‖ ^ (2 - p + (p - 1)) :=
            (Real.rpow_add hx (2 - p) (p - 1)).symm
          _ = ‖x‖ ^ (1 : ℝ) := by ring_nf
          _ = ‖x‖ := Real.rpow_one ‖x‖
    constructor
    · intro hs g₁ hg₁ g₂ hg₂
      have heq := hs (hinv hg₁) (hinv hg₂)
      have hsc : ‖x‖ ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      exact smul_right_injective (StrongDual ℝ E) hsc heq
    · intro hs f₁ hf₁ f₂ hf₂
      have heq := hs (hmap hf₁) (hmap hf₂)
      have hsc : ‖x‖ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      exact smul_right_injective (StrongDual ℝ E) hsc heq

end DualitySetP

section DualitySetPNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real normed space has a smooth norm if and only if every nonzero vector admits a unique
unit-norm supporting functional. -/
theorem isSmoothNorm_iff_existsUnique_unit_dual :
    IsSmoothNorm E ↔ ∀ x : E, x ≠ 0 → ∃! f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = ‖x‖ := by
  constructor
  · intro hE x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨‖x‖⁻¹ • dualityMap ℝ x, ⟨?_, ?_⟩, fun g ⟨hgn, hgx⟩ ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), norm_dualityMap,
        inv_mul_cancel₀ hxn.ne']
    · simp only [smul_apply, smul_eq_mul, dualityMap_apply_self, sq]
      exact inv_mul_cancel_left₀ hxn.ne' ‖x‖
    · have hmem : ‖x‖ • g ∈ TauCeti.dualitySet ℝ x := TauCeti.smul_mem_dualitySet hgn.le hgx
      have heq : ‖x‖ • g = dualityMap ℝ x := eq_dualityMap_of_mem_dualitySet hmem
      rw [← heq, inv_smul_smul₀ hxn.ne']
  · intro huniq
    rw [isSmoothNorm_iff]
    intro x f₁ hf₁ f₂ hf₂
    by_cases hx : x = 0
    · subst hx
      rw [TauCeti.dualitySet_zero] at hf₁ hf₂
      exact hf₁.trans hf₂.symm
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
      obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
      have hu₁ : ‖‖x‖⁻¹ • f₁‖ = 1 ∧ (‖x‖⁻¹ • f₁) x = ‖x‖ := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), hf₁n,
            inv_mul_cancel₀ hxn.ne']
        · simp only [smul_apply, smul_eq_mul, hf₁x, sq]
          exact inv_mul_cancel_left₀ hxn.ne' ‖x‖
      have hu₂ : ‖‖x‖⁻¹ • f₂‖ = 1 ∧ (‖x‖⁻¹ • f₂) x = ‖x‖ := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), hf₂n,
            inv_mul_cancel₀ hxn.ne']
        · simp only [smul_apply, smul_eq_mul, hf₂x, sq]
          exact inv_mul_cancel_left₀ hxn.ne' ‖x‖
      obtain ⟨f₀, _, hf₀_uniq⟩ := huniq x hx
      have heq : ‖x‖⁻¹ • f₁ = ‖x‖⁻¹ • f₂ := (hf₀_uniq _ hu₁).trans (hf₀_uniq _ hu₂).symm
      exact smul_right_injective (StrongDual ℝ E) (inv_ne_zero hxn.ne') heq

/-- For `1 < p`, a real normed space `E` is strictly convex if and only if its set-valued
$p$-duality mapping `dualitySetP p` is strictly monotone. -/
theorem strictConvexSpace_iff_dualitySetP_strictMono {p : ℝ} (hp : 1 < p) :
    StrictConvexSpace ℝ E ↔
      ∀ x y : E, x ≠ y → ∀ f ∈ dualitySetP p x, ∀ g ∈ dualitySetP p y, 0 < (f - g) (x - y) := by
  constructor
  · intro _ x y hxy f hf g hg
    obtain ⟨hfx, hfn⟩ := (mem_dualitySetP_iff_of_one_lt hp).mp hf
    obtain ⟨hgx, hgn⟩ := (mem_dualitySetP_iff_of_one_lt hp).mp hg
    have hfy : f y ≤ ‖x‖ ^ (p - 1) * ‖y‖ := by
      calc
        f y ≤ ‖f y‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ = ‖x‖ ^ (p - 1) * ‖y‖ := by rw [hfn]
    have hgy : g x ≤ ‖y‖ ^ (p - 1) * ‖x‖ := by
      calc
        g x ≤ ‖g x‖ := le_abs_self _
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ = ‖y‖ ^ (p - 1) * ‖x‖ := by rw [hgn]
    have hexp : (f - g) (x - y) = ‖x‖ ^ p + ‖y‖ ^ p - f y - g x := by
      simp only [sub_apply, map_sub, hfx, hgx]
      ring
    have hfact :
        (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) =
          ‖x‖ ^ p + ‖y‖ ^ p - ‖x‖ ^ (p - 1) * ‖y‖ - ‖y‖ ^ (p - 1) * ‖x‖ := by
      have hx' := norm_mul_rpow_sub_one (by linarith : 0 < p) x
      have hy' := norm_mul_rpow_sub_one (by linarith : 0 < p) y
      nlinarith
    have hprod_nonneg : 0 ≤ (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) := by
      rcases le_total ‖x‖ ‖y‖ with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg x) hle (by linarith)))
          (sub_nonpos.mpr hle)
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg y) hle (by linarith)))
          (sub_nonneg.mpr hle)
    have hge : (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) ≤ (f - g) (x - y) := by
      linarith
    by_contra hnotpos
    push Not at hnotpos
    have hprod_eq : (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) = 0 :=
      le_antisymm (hge.trans hnotpos) hprod_nonneg
    have hnorm_eq : ‖x‖ = ‖y‖ := by
      rcases mul_eq_zero.mp hprod_eq with h1 | h2
      · have heq_rpow : ‖x‖ ^ (p - 1) = ‖y‖ ^ (p - 1) := sub_eq_zero.mp h1
        exact Real.rpow_left_injOn (by linarith : p - 1 ≠ 0) (norm_nonneg x) (norm_nonneg y)
          heq_rpow
      · exact sub_eq_zero.mp h2
    have hxn : 0 < ‖x‖ := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
      · exfalso
        have hx_eq : x = 0 := norm_eq_zero.mp hx0.symm
        have hy_eq : y = 0 := norm_eq_zero.mp (hnorm_eq.symm.trans hx0.symm)
        exact hxy (hx_eq.trans hy_eq.symm)
      · exact hxpos
    have hfy_eq : f y = ‖x‖ ^ (p - 1) * ‖y‖ := by linarith
    have hfxy : f (x + y) = 2 * ‖x‖ ^ p := by
      rw [map_add, hfx, hfy_eq, ← hnorm_eq, mul_comm, norm_mul_rpow_sub_one (by linarith : 0 < p)]
      ring
    have hop : 2 * ‖x‖ ^ p ≤ ‖x‖ ^ (p - 1) * ‖x + y‖ := by
      calc
        2 * ‖x‖ ^ p = f (x + y) := hfxy.symm
        _ ≤ ‖f (x + y)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm (x + y)
        _ = ‖x‖ ^ (p - 1) * ‖x + y‖ := by rw [hfn]
    have h2le : 2 * ‖x‖ ≤ ‖x + y‖ := by
      have hpos : 0 < ‖x‖ ^ (p - 1) := Real.rpow_pos_of_pos hxn (p - 1)
      have hop' : ‖x‖ ^ (p - 1) * (2 * ‖x‖) ≤ ‖x‖ ^ (p - 1) * ‖x + y‖ := by
        have hx' := norm_mul_rpow_sub_one (by linarith : 0 < p) x
        linarith
      exact le_of_mul_le_mul_left hop' hpos
    have hadd_eq : ‖x + y‖ = ‖x‖ + ‖y‖ :=
      le_antisymm (norm_add_le x y) (by linarith [hnorm_eq])
    exact hxy (eq_of_norm_eq_of_norm_add_eq hnorm_eq hadd_eq)
  · intro hmono
    refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hxy hadd ↦ ?_
    have hxy_ne : ‖x + y‖ ≠ 0 := by
      rw [hadd]
      norm_num
    obtain ⟨h, hhn, hhxy⟩ := exists_dual_vector ℝ (x + y) hxy_ne
    have hhxy' : h (x + y) = 2 := by simpa [hadd] using hhxy
    have hhx_le : h x ≤ 1 := by
      calc
        h x ≤ ‖h x‖ := le_abs_self _
        _ ≤ ‖h‖ * ‖x‖ := h.le_opNorm x
        _ = 1 := by rw [hhn, hx, mul_one]
    have hhy_le : h y ≤ 1 := by
      calc
        h y ≤ ‖h y‖ := le_abs_self _
        _ ≤ ‖h‖ * ‖y‖ := h.le_opNorm y
        _ = 1 := by rw [hhn, hy, mul_one]
    have hsum : h x + h y = 2 := by simpa [map_add] using hhxy'
    have hhx : h x = 1 := by linarith
    have hhy : h y = 1 := by linarith
    have hmemx : h ∈ dualitySetP p x := by
      rw [mem_dualitySetP_iff_of_one_lt hp, hx, Real.one_rpow, Real.one_rpow]
      exact ⟨hhx, hhn⟩
    have hmemy : h ∈ dualitySetP p y := by
      rw [mem_dualitySetP_iff_of_one_lt hp, hy, Real.one_rpow, Real.one_rpow]
      exact ⟨hhy, hhn⟩
    have hpos := hmono x y hxy h hmemx h hmemy
    simp at hpos

end DualitySetPNormed

/-! ### Single-valued $p$-duality map on smooth spaces -/

section DualityMapP

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- The single-valued **$p$-duality map** on a smooth real seminormed space, given by
`dualityMapP p x = ‖x‖ ^ (p - 2) • dualityMap ℝ x`. -/
noncomputable def dualityMapP (p : ℝ) (x : E) : StrongDual ℝ E :=
  ‖x‖ ^ (p - 2) • dualityMap ℝ x

/-- Defining rescaling formula for `NormedSpace.dualityMapP`. -/
theorem dualityMapP_def (p : ℝ) (x : E) :
    dualityMapP p x = ‖x‖ ^ (p - 2) • dualityMap ℝ x := by
  rfl

@[simp, grind =]
theorem dualityMapP_zero (p : ℝ) : dualityMapP p (0 : E) = 0 := by
  simp [dualityMapP_def]

@[simp, grind =]
theorem dualityMapP_two (x : E) : dualityMapP 2 x = dualityMap ℝ x := by
  simp [dualityMapP_def]

@[simp, grind =]
theorem dualityMapP_neg (p : ℝ) (x : E) : dualityMapP p (-x) = -dualityMapP p x := by
  simp [dualityMapP_def]

/-- For `1 < p`, `dualityMapP p x` belongs to `dualitySetP p x`. -/
theorem dualityMapP_mem_dualitySetP {p : ℝ} (hp : 1 < p) (x : E) :
    dualityMapP p x ∈ dualitySetP p x := by
  rw [mem_dualitySetP_iff_of_one_lt hp, dualityMapP_def]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · have hzero : dualityMap ℝ x = 0 := eq_zero_of_norm_eq_zero ((norm_dualityMap x).trans hx.symm)
    rw [hzero, smul_zero, ← hx]
    simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · refine ⟨?_, ?_⟩
    · simp only [smul_apply, smul_eq_mul, dualityMap_apply_self]
      calc
        ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) * ‖x‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = ‖x‖ ^ (p - 2 + 2) := (Real.rpow_add hx (p - 2) 2).symm
        _ = ‖x‖ ^ p := by ring_nf
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), norm_dualityMap]
      calc
        ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ (p - 2 + 1) := (Real.rpow_add hx (p - 2) 1).symm
        _ = ‖x‖ ^ (p - 1) := by ring_nf

/-- For `1 < p` in a smooth space, every element of `dualitySetP p x` equals `dualityMapP p x`. -/
theorem eq_dualityMapP_of_mem_dualitySetP {p : ℝ} (hp : 1 < p) {x : E} {f : StrongDual ℝ E}
    (hf : f ∈ dualitySetP p x) : f = dualityMapP p x :=
  (isSmoothNorm_iff_forall_dualitySetP_subsingleton hp).mp ‹_› x hf
    (dualityMapP_mem_dualitySetP hp x)

/-- For `1 < p` in a smooth space, membership in `dualitySetP p x` is equality with
`dualityMapP p x`. -/
theorem mem_dualitySetP_iff_eq_dualityMapP {p : ℝ} (hp : 1 < p) {x : E} {f : StrongDual ℝ E} :
    f ∈ dualitySetP p x ↔ f = dualityMapP p x :=
  ⟨eq_dualityMapP_of_mem_dualitySetP hp, fun h ↦ h ▸ dualityMapP_mem_dualitySetP hp x⟩

/-- For `1 < p`, the operator norm of `dualityMapP p x` equals `‖x‖ ^ (p - 1)`. -/
theorem norm_dualityMapP {p : ℝ} (hp : 1 < p) (x : E) :
    ‖dualityMapP p x‖ = ‖x‖ ^ (p - 1) :=
  ((mem_dualitySetP_iff_of_one_lt hp).mp (dualityMapP_mem_dualitySetP hp x)).2

/-- For `1 < p`, evaluating `dualityMapP p x` at `x` yields `‖x‖ ^ p`. -/
theorem dualityMapP_apply_self {p : ℝ} (hp : 1 < p) (x : E) :
    dualityMapP p x x = ‖x‖ ^ p :=
  ((mem_dualitySetP_iff_of_one_lt hp).mp (dualityMapP_mem_dualitySetP hp x)).1

/-- For `1 < p`, `dualityMapP p x y ≤ ‖x‖ ^ (p - 1) * ‖y‖`. -/
theorem dualityMapP_apply_le {p : ℝ} (hp : 1 < p) (x y : E) :
    dualityMapP p x y ≤ ‖x‖ ^ (p - 1) * ‖y‖ := by
  calc
    dualityMapP p x y ≤ ‖dualityMapP p x y‖ := le_abs_self _
    _ ≤ ‖dualityMapP p x‖ * ‖y‖ := (dualityMapP p x).le_opNorm y
    _ = ‖x‖ ^ (p - 1) * ‖y‖ := by rw [norm_dualityMapP hp]

/-- For `1 < p` and `0 ≤ c`, `dualityMapP p` is `(p - 1)`-positively homogeneous. -/
theorem dualityMapP_smul_of_nonneg {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    dualityMapP p (c • x) = c ^ (p - 1) • dualityMapP p x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · symm
    refine eq_dualityMapP_of_mem_dualitySetP hp ((mem_dualitySetP_iff_of_one_lt hp).mpr ⟨?_, ?_⟩)
    · simp only [smul_apply, map_smul, smul_eq_mul, dualityMapP_apply_self hp,
        norm_smul, Real.norm_of_nonneg hc]
      rw [Real.mul_rpow hc (norm_nonneg x), ← mul_assoc]
      have hc' : c * c ^ (p - 1) = c ^ p := by
        calc
          c * c ^ (p - 1) = c ^ (1 : ℝ) * c ^ (p - 1) := by rw [Real.rpow_one]
          _ = c ^ (1 + (p - 1)) := (Real.rpow_add hc_pos 1 (p - 1)).symm
          _ = c ^ p := by ring_nf
      rw [hc']
    · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc _), norm_dualityMapP hp, norm_smul,
        Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg x)]

end DualityMapP

section DualityMapPStrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- On a smooth and strictly convex real normed space, `dualityMapP p` is strictly monotone for
`1 < p`. -/
theorem dualityMapP_strictMono {p : ℝ} (hp : 1 < p) {x y : E} (hxy : x ≠ y) :
    0 < (dualityMapP p x - dualityMapP p y) (x - y) :=
  (strictConvexSpace_iff_dualitySetP_strictMono hp).mp ‹_› x y hxy
    (dualityMapP p x) (dualityMapP_mem_dualitySetP hp x)
    (dualityMapP p y) (dualityMapP_mem_dualitySetP hp y)

/-- On a smooth and strictly convex real normed space, `dualityMapP p` is injective for `1 < p`. -/
theorem dualityMapP_injective {p : ℝ} (hp : 1 < p) :
    Function.Injective (dualityMapP (E := E) p) := by
  intro x y hxy
  by_contra hne
  have hpos := dualityMapP_strictMono hp hne
  rw [hxy, sub_self, zero_apply] at hpos
  exact lt_irrefl 0 hpos

end DualityMapPStrictConvex

/-! ### Gâteaux differentiability of `‖x‖ ^ p / p` and demicontinuity of `dualityMapP p` -/

section GateauxAndDemicontinuity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- On a smooth real seminormed space, the function `x ↦ ‖x‖ ^ p / p` (`1 < p`) is Gâteaux
differentiable everywhere with directional derivative `dualityMapP p x h`. -/
theorem hasDerivAt_norm_rpow_div_add_smul {p : ℝ} (hp : 1 < p) (x h : E) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ p / p) (dualityMapP p x h) 0 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · have hx0 : ‖x‖ = 0 := hx.symm
    have hd0 : dualityMapP p x h = 0 := by
      have hnorm : ‖dualityMapP p x‖ = 0 := by
        rw [norm_dualityMapP hp, hx0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      rw [eq_zero_of_norm_eq_zero hnorm, zero_apply]
    rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm_add : ∀ t : ℝ, ‖x + t • h‖ = |t| * ‖h‖ := fun t ↦ by
      have h1 : ‖x + t • h‖ ≤ ‖t • h‖ := by simpa [hx0] using norm_add_le x (t • h)
      have h2 : ‖t • h‖ ≤ ‖x + t • h‖ := by
        simpa [hx0, add_sub_cancel_left] using norm_sub_le (x + t • h) x
      rw [le_antisymm h1 h2, norm_smul, Real.norm_eq_abs]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1) * (‖h‖ ^ p / p)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1) * (‖h‖ ^ p / p)) := by
        refine Continuous.mul ?_ continuous_const
        exact continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1) * (‖h‖ ^ p / p)) (𝓝[≠] 0)
          (𝓝 (|(0 : ℝ)| ^ (p - 1) * (‖h‖ ^ p / p))) :=
        (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using ht0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    rw [smul_eq_mul, zero_add, zero_smul, add_zero, hx0, Real.zero_rpow (by linarith : p ≠ 0),
      zero_div, sub_zero, hnorm_add t, Real.mul_rpow ht_abs.le (norm_nonneg h), norm_mul, norm_inv,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hrpow : |t|⁻¹ * |t| ^ p = |t| ^ (p - 1) := by
      calc
        |t|⁻¹ * |t| ^ p = |t| ^ (-1 : ℝ) * |t| ^ p := by rw [Real.rpow_neg_one]
        _ = |t| ^ (-1 + p) := (Real.rpow_add ht_abs (-1) p).symm
        _ = |t| ^ (p - 1) := by ring_nf
    rw [← hrpow]
    ring
  · let u : StrongDual ℝ E := ‖x‖⁻¹ • dualityMap ℝ x
    have hun : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), norm_dualityMap,
        inv_mul_cancel₀ hx.ne']
    have hux : u x = ‖x‖ := by
      simp only [u, smul_apply, smul_eq_mul, dualityMap_apply_self, sq]
      exact inv_mul_cancel_left₀ hx.ne' ‖x‖
    have htan_eq : normTangentNeg x h = normTangentPos x h :=
      (dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx).mp
        (IsSmoothNorm.dualitySet_subsingleton x) h
    have hle := normTangentNeg_le_apply_of_norm_le_one hun hux h
    have hge := apply_le_normTangentPos_of_norm_le_one hun hux h
    have hu_neg : u h = normTangentNeg x h := by linarith
    have hu_pos : u h = normTangentPos x h := by linarith
    have hnorm_deriv : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖) (u h) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      have hfun : slope (fun t : ℝ ↦ ‖x + t • h‖) 0 = fun t : ℝ ↦ (‖x + t • h‖ - ‖x‖) / t := by
        ext t
        simp [slope_def_field]
      rw [hfun]
      exact ⟨hu_neg ▸ tendsto_norm_sub_div_nhdsLT_zero x h,
        hu_pos ▸ tendsto_norm_sub_div_nhdsGT_zero x h⟩
    have hrpow_deriv :=
      (hnorm_deriv.rpow_const (p := p) (Or.inl (by simpa using hx.ne'))).div_const p
    have hderiv_eq :
        u h * p * ‖x + (0 : ℝ) • h‖ ^ (p - 1) / p = dualityMapP p x h := by
      simp only [u, zero_smul, add_zero, smul_apply, smul_eq_mul, dualityMapP_def]
      have hp0 : p ≠ 0 := by linarith
      have hrpow : ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 2) := by
        calc
          ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 1) * ‖x‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
          _ = ‖x‖ ^ (p - 1 + -1) := (Real.rpow_add hx (p - 1) (-1)).symm
          _ = ‖x‖ ^ (p - 2) := by ring_nf
      calc
        ‖x‖⁻¹ * dualityMap ℝ x h * p * ‖x‖ ^ (p - 1) / p =
            (‖x‖ ^ (p - 1) * ‖x‖⁻¹) * dualityMap ℝ x h := by field_simp [hp0]
        _ = ‖x‖ ^ (p - 2) * dualityMap ℝ x h := by rw [hrpow]
    exact hderiv_eq ▸ hrpow_deriv

/-- **Demicontinuity of the $p$-duality map**: on a smooth real seminormed space, for `1 < p`,
`dualityMapP p` is continuous from the norm topology on `E` to the weak* topology on
`WeakDual ℝ E`. -/
theorem continuous_toWeakDual_dualityMapP {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : E ↦ StrongDual.toWeakDual (dualityMapP p x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let φ : E → WeakDual ℝ E := fun y ↦ StrongDual.toWeakDual (dualityMapP p y)
  have hmem : ∀ᶠ y in 𝓝 x,
      φ y ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E)
        ((‖x‖ + 1) ^ (p - 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, φ]
    change ‖dualityMapP p y‖ ≤ (‖x‖ + 1) ^ (p - 1)
    rw [norm_dualityMapP hp]
    have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
      have hsub : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
      calc
        ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    exact Real.rpow_le_rpow (norm_nonneg y) hy_norm (by linarith)
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E)
    ((‖x‖ + 1) ^ (p - 1))).tendsto_nhds_of_unique_mapClusterPt hmem fun g _ hg ↦ ?_
  have hgnorm : ‖WeakDual.toStrongDual g‖ ≤ ‖x‖ ^ (p - 1) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : Continuous (fun y : E ↦ ‖y‖ ^ (p - 1)) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have hev : ∀ᶠ y in 𝓝 x,
        φ y ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E)
          (‖x‖ ^ (p - 1) + ε) := by
      filter_upwards [(hcont.tendsto x).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))]
        with y hy
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, φ]
      change ‖dualityMapP p y‖ ≤ ‖x‖ ^ (p - 1) + ε
      rw [norm_dualityMapP hp]
      exact hy.le
    have hcl := (WeakDual.isClosed_closedBall (0 : StrongDual ℝ E)
      (‖x‖ ^ (p - 1) + ε)).mem_of_mapClusterPt hg hev
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hgeval : (WeakDual.toStrongDual g) x = ‖x‖ ^ p := by
    have hmap_eval : MapClusterPt (g x) (𝓝 x) (fun y : E ↦ φ y x) :=
      hg.continuousAt_comp (WeakDual.continuous_eval continuous_id x).continuousAt
    have htend : Tendsto (fun y : E ↦ φ y x) (𝓝 x) (𝓝 (‖x‖ ^ p)) := by
      have hterm1 : Tendsto (fun y : E ↦ ‖y‖ ^ p) (𝓝 x) (𝓝 (‖x‖ ^ p)) :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).tendsto x
      have hterm2 : Tendsto (fun y : E ↦ dualityMapP p y (x - y)) (𝓝 x) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun y : E ↦ ‖y‖ ^ (p - 1) * ‖x - y‖) (fun y ↦ ?_) ?_
        · calc
            ‖dualityMapP p y (x - y)‖ ≤ ‖dualityMapP p y‖ * ‖x - y‖ :=
              (dualityMapP p y).le_opNorm (x - y)
            _ = ‖y‖ ^ (p - 1) * ‖x - y‖ := by rw [norm_dualityMapP hp]
        · have h1 : Tendsto (fun y : E ↦ ‖y‖ ^ (p - 1)) (𝓝 x) (𝓝 (‖x‖ ^ (p - 1))) :=
            (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).tendsto x
          have h2 : Tendsto (fun y : E ↦ ‖x - y‖) (𝓝 x) (𝓝 0) := by
            simpa [sub_self] using ((continuous_const (y := x)).sub continuous_id).norm.tendsto x
          simpa using h1.mul h2
      have hsum : Tendsto (fun y : E ↦ ‖y‖ ^ p + dualityMapP p y (x - y)) (𝓝 x) (𝓝 (‖x‖ ^ p)) := by
        simpa using hterm1.add hterm2
      refine hsum.congr fun y ↦ ?_
      change ‖y‖ ^ p + dualityMapP p y (x - y) = dualityMapP p y x
      rw [map_sub, dualityMapP_apply_self hp]
      ring
    exact eq_of_nhds_neBot (h := hmap_eval.clusterPt.mono htend)
  have hmem_set : WeakDual.toStrongDual g ∈ dualitySetP p x :=
    (mem_dualitySetP_iff_norm_le_of_one_lt hp).mpr ⟨hgeval, hgnorm⟩
  have heq_strong : WeakDual.toStrongDual g = dualityMapP p x :=
    eq_dualityMapP_of_mem_dualitySetP hp hmem_set
  exact WeakDual.toStrongDual.injective heq_strong

/-- Pointwise evaluation of `dualityMapP p` is continuous on a smooth real seminormed space for
`1 < p`. -/
theorem continuous_dualityMapP_eval {p : ℝ} (hp : 1 < p) (y : E) :
    Continuous (fun x : E ↦ dualityMapP p x y) :=
  WeakDual.continuous_eval (continuous_toWeakDual_dualityMapP hp) y

end GateauxAndDemicontinuity

/-! ### $p$-convex normed spaces -/

section PConvex

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` is **$p$-convex with constant `C`** if `0 < C` and
`‖x‖ ^ p / p - j y + C / p * ‖y‖ ^ p ≤ ‖x - y‖ ^ p / p` for all `x, y : E` and all
`j ∈ dualitySetP p x`. -/
def IsPConvexWith (p C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : E, ∀ j ∈ dualitySetP p x,
    ‖x‖ ^ p / p - j y + C / p * ‖y‖ ^ p ≤ ‖x - y‖ ^ p / p

/-- A real seminormed space `E` is **$p$-convex** if it is $p$-convex with some constant `C > 0`. -/
def IsPConvex (p : ℝ) : Prop :=
  ∃ C, IsPConvexWith E p C

variable {E}

/-- Characterization of `NormedSpace.IsPConvexWith`. -/
theorem isPConvexWith_iff {p C : ℝ} :
    IsPConvexWith E p C ↔
      0 < C ∧ ∀ x y : E, ∀ j ∈ dualitySetP p x,
        ‖x‖ ^ p / p - j y + C / p * ‖y‖ ^ p ≤ ‖x - y‖ ^ p / p := by
  rfl

/-- Characterization of `NormedSpace.IsPConvex`. -/
theorem isPConvex_iff {p : ℝ} : IsPConvex E p ↔ ∃ C, IsPConvexWith E p C := by
  rfl

/-- For `1 < p`, every $p$-convex real seminormed space is uniformly convex. -/
theorem IsPConvexWith.uniformConvexSpace {p C : ℝ} (hp : 1 < p) (h : IsPConvexWith E p C) :
    UniformConvexSpace E := by
  obtain ⟨hC, hineq⟩ := h
  refine ⟨fun ε hε ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  let a : ℝ := min (1 / 2) (C * (ε / 2) ^ p)
  have ha_pos : 0 < a := lt_min (by norm_num) (mul_pos hC (Real.rpow_pos_of_pos (by linarith) p))
  have ha_le : a ≤ 1 / 2 := min_le_left _ _
  have h1a_pos : 0 < 1 - a := by linarith
  have h1a_lt : 1 - a < 1 := by linarith
  let δ : ℝ := 2 * (1 - (1 - a) ^ p⁻¹)
  have hrpow_lt : (1 - a) ^ p⁻¹ < 1 :=
    Real.rpow_lt_one h1a_pos.le h1a_lt (inv_pos.mpr hp_pos)
  refine ⟨δ, by linarith, fun x hx y hy hxy ↦ ?_⟩
  let m : E := (2 : ℝ)⁻¹ • (x + y)
  let d : E := (2 : ℝ)⁻¹ • (x - y)
  obtain ⟨j, hj⟩ := dualitySetP_nonempty hp m
  have hmd1 : m - (-d) = x := by
    dsimp [m, d]
    rw [sub_neg_eq_add, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hmd2 : m - d = y := by
    dsimp [m, d]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ y, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h1 := hineq m (-d) j hj
  have h2 := hineq m d j hj
  rw [hmd1, hx, Real.one_rpow, map_neg, norm_neg] at h1
  rw [hmd2, hy, Real.one_rpow] at h2
  have hsum : ‖m‖ ^ p + C * ‖d‖ ^ p ≤ 1 := by
    have hadd : 2 * (‖m‖ ^ p / p) + 2 * (C / p * ‖d‖ ^ p) ≤ 2 * (1 / p) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ p / 2)
    have hlhs : p / 2 * (2 * (‖m‖ ^ p / p) + 2 * (C / p * ‖d‖ ^ p)) = ‖m‖ ^ p + C * ‖d‖ ^ p := by
      field_simp [hp_pos.ne']
    have hrhs : p / 2 * (2 * (1 / p)) = 1 := by field_simp [hp_pos.ne']
    linarith
  have hm_norm : ‖m‖ = ‖x + y‖ / 2 := by
    dsimp [m]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hd_norm : ε / 2 ≤ ‖d‖ := by
    dsimp [d]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    linarith
  have hd_pow : C * (ε / 2) ^ p ≤ C * ‖d‖ ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hd_norm hp_pos.le) hC.le
  have hm_pow : (‖x + y‖ / 2) ^ p ≤ 1 - a := by
    have ha_le2 : a ≤ C * (ε / 2) ^ p := min_le_right _ _
    rw [← hm_norm]
    linarith
  have hinv_le : ((‖x + y‖ / 2) ^ p) ^ p⁻¹ ≤ (1 - a) ^ p⁻¹ :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hm_pow (inv_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hinv_le
  dsimp [δ]
  linarith

/-- For `1 < p`, `IsPConvex E p` implies `UniformConvexSpace E`. -/
theorem IsPConvex.uniformConvexSpace {p : ℝ} (hp : 1 < p) (h : IsPConvex E p) :
    UniformConvexSpace E :=
  let ⟨_, hC⟩ := h
  hC.uniformConvexSpace hp

end PConvex

section PConvexLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any nontrivial $p$-convex real normed space with `1 ≤ p` must satisfy `2 ≤ p`. -/
theorem IsPConvexWith.two_le_of_nontrivial [Nontrivial E] {p C : ℝ} (hp : 1 ≤ p)
    (h : IsPConvexWith E p C) : 2 ≤ p := by
  obtain ⟨hC, hineq⟩ := h
  by_contra hlt
  push Not at hlt
  have hp_pos : 0 < p := by linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he_ne : ‖e‖ ≠ 0 := by
    rw [he_norm]
    norm_num
  obtain ⟨j, hjn, hje⟩ := exists_dual_vector ℝ e he_ne
  have hje' : j e = 1 := by simpa [he_norm] using hje
  have hj_mem : j ∈ dualitySetP p e := by
    rw [mem_dualitySetP_iff, he_norm, hjn, hje', mul_one, Real.one_rpow]
    exact ⟨rfl, rfl⟩
  have hquad : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - t) ^ p - 1 + p * t ≤ p / 2 * t ^ 2 := by
    let g : ℝ → ℝ := fun t ↦ 1 - p * t + p / 2 * t ^ 2 - (1 - t) ^ p
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (p * ((1 - t) ^ (p - 1) - (1 - t))) t := by
      intro t ht
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - p * s + p / 2 * s ^ 2) (-p + p * t) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 1 - p * s) (-p) t := by
          simpa using ((hasDerivAt_id t).const_mul p).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun s : ℝ ↦ p / 2 * s ^ 2) (p / 2 * (1 * t + t * 1)) t := by
          simpa [sq] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (p / 2)
        convert ha.add hb using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hrp := hsub.rpow_const (p := p) (Or.inl h1t_pos.ne')
        convert hrp using 1
        ring
      convert hd1.sub hd2 using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
      have h1t_pos : 0 < 1 - t := by linarith [ht'.2]
      have h1t_le : 1 - t ≤ 1 := by linarith [ht'.1]
      have hrpow_ge : 1 - t ≤ (1 - t) ^ (p - 1) := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge h1t_pos h1t_le (by linarith : p - 1 ≤ 1)
      exact mul_nonneg hp_pos.le (sub_nonneg.mpr hrpow_ge)
    intro t ht
    have h0le := hg_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    dsimp [g] at h0le
    norm_num at h0le
    linarith
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), C ≤ p / 2 * t ^ (2 - p) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hspec := hineq e (t • e) j hj_mem
    have hnorm_te : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
    have hnorm_sub : ‖e - t • e‖ = 1 - t := by
      have hsub_eq : e - t • e = (1 - t) • e := by rw [sub_smul, one_smul]
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg h1t_pos.le, he_norm, mul_one]
    rw [he_norm, Real.one_rpow, map_smul, smul_eq_mul, hje', mul_one, hnorm_te, hnorm_sub] at hspec
    have hmul := mul_le_mul_of_nonneg_left hspec hp_pos.le
    have hCt : C * t ^ p ≤ (1 - t) ^ p - 1 + p * t := by
      have h1 : p * (1 / p - t + C / p * t ^ p) = 1 - p * t + C * t ^ p := by
        field_simp [hp_pos.ne']
      have h2 : p * ((1 - t) ^ p / p) = (1 - t) ^ p := by field_simp [hp_pos.ne']
      linarith
    have hCt2 : C * t ^ p ≤ p / 2 * t ^ 2 :=
      hCt.trans (hquad t ⟨ht_pos.le, ht.2⟩)
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hrpow_div : t ^ 2 = t ^ (2 - p) * t ^ p := by
      rw [← Real.rpow_add ht_pos (2 - p) p]
      norm_num
    rw [hrpow_div, ← mul_assoc] at hCt2
    exact le_of_mul_le_mul_right hCt2 htp_pos
  have hlim : Tendsto (fun t : ℝ ↦ p / 2 * t ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ p / 2 * t ^ (2 - p)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
    have ht0 : Tendsto (fun t : ℝ ↦ p / 2 * t ^ (2 - p)) (𝓝[>] 0)
        (𝓝 (p / 2 * (0 : ℝ) ^ (2 - p))) :=
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by linarith : 2 - p ≠ 0)] using ht0
  have hC_le : C ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact hbound t ⟨ht.1, ht.2.le⟩
  linarith

end PConvexLowerBound

end NormedSpace

/-! ### Inner product spaces -/

namespace InnerProductSpace

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, the $2$-duality map agrees with the canonical Riesz embedding
`InnerProductSpace.toDualMap ℝ H`. -/
theorem dualityMapP_two_eq_toDualMap (x : H) :
    NormedSpace.dualityMapP 2 x = InnerProductSpace.toDualMap ℝ H x := by
  symm
  refine NormedSpace.eq_dualityMapP_of_mem_dualitySetP one_lt_two ?_
  rw [NormedSpace.dualitySetP_two_eq_dualitySet, TauCeti.mem_dualitySet_iff]
  exact ⟨by simp [toDualMap_apply_apply], (toDualMap ℝ H).norm_map x⟩

/-- Every real inner product space is $2$-convex with constant `1`. -/
theorem isPConvexWith_two_one : NormedSpace.IsPConvexWith H 2 1 := by
  refine ⟨zero_lt_one, fun x y j hj ↦ ?_⟩
  have hjeq : j = InnerProductSpace.toDualMap ℝ H x :=
    (NormedSpace.eq_dualityMapP_of_mem_dualitySetP one_lt_two hj).trans
      (dualityMapP_two_eq_toDualMap x)
  rw [hjeq, toDualMap_apply_apply, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    norm_sub_sq_real]
  linarith

end Seminormed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space, `NormedSpace.dualityMapP 2 x` coincides with the Fréchet--Riesz
isometry `InnerProductSpace.toDual ℝ H x`. -/
theorem dualityMapP_two_eq_toDual (x : H) :
    NormedSpace.dualityMapP 2 x = InnerProductSpace.toDual ℝ H x :=
  dualityMapP_two_eq_toDualMap x

end Hilbert

end InnerProductSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace NormedSpace

/-- `ℝ` is $2$-convex with constant `1`. -/
theorem isPConvexWith_real_two_one : IsPConvexWith ℝ 2 1 :=
  InnerProductSpace.isPConvexWith_two_one

/-- `ℝ` is $2$-convex. -/
theorem isPConvex_real_two : IsPConvex ℝ 2 :=
  ⟨1, isPConvexWith_real_two_one⟩

/-- For every `1 < p`, `Fin 2 → ℝ` with the supremum norm is not $p$-convex. -/
theorem not_isPConvex_pi_fin_two {p : ℝ} (hp : 1 < p) : ¬ IsPConvex (Fin 2 → ℝ) p := by
  intro h
  have huc : UniformConvexSpace (Fin 2 → ℝ) := h.uniformConvexSpace hp
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := Fin 2 → ℝ) zero_lt_one
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by
    rw [Pi.norm_def]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ ‖y i‖₊) = (1 : NNReal) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [y]
      · exact le_trans (by simp [y])
          (Finset.le_sup (f := fun i : Fin 2 ↦ ‖y i‖₊) (Finset.mem_univ 0))
    simp [h1]
  have hsub : 1 ≤ ‖x - y‖ := by
    have h1 : (1 : ℝ) = ‖(x - y) 1‖ := by simp [x, y]
    rw [h1]
    exact norm_le_pi_norm (x - y) 1
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 : (2 : ℝ) = ‖(x + y) 0‖ := by simp [x, y]; norm_num
    rw [h0]
    exact norm_le_pi_norm (x + y) 0
  have hle := hball hx hy hsub
  linarith

/-- Sharpness of `1 < p` in `convex_dualitySetP`: at `p = 1`, `dualitySetP (E := ℝ) 1 0` is the
unit sphere in `StrongDual ℝ ℝ` and fails to be convex. -/
theorem not_convex_dualitySetP_one_zero : ¬ Convex ℝ (dualitySetP (E := ℝ) 1 0) := by
  intro hconv
  let f : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hfn : ‖f‖ = 1 := ContinuousLinearMap.norm_id
  have hf : f ∈ dualitySetP (E := ℝ) 1 0 := by
    rw [mem_dualitySetP_iff]
    simp [hfn]
  have hnf : -f ∈ dualitySetP (E := ℝ) 1 0 := by
    rw [mem_dualitySetP_iff]
    simp [hfn]
  have hmid := hconv hf hnf (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (-f) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, mem_dualitySetP_iff] at hmid
  norm_num at hmid

/-- Sharpness of `1 < p` in `strictConvexSpace_iff_dualitySetP_strictMono`: on the strictly convex
space `ℝ`, `dualitySetP 1` is not strictly monotone. -/
theorem not_strictMono_dualitySetP_one_real :
    ¬ (∀ x y : ℝ, x ≠ y → ∀ f ∈ dualitySetP 1 x, ∀ g ∈ dualitySetP 1 y, 0 < (f - g) (x - y)) := by
  intro hmono
  let f : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hfn : ‖f‖ = 1 := ContinuousLinearMap.norm_id
  have hf1 : f ∈ dualitySetP 1 (1 : ℝ) := by
    rw [mem_dualitySetP_iff]
    simp [f, hfn]
  have hf2 : f ∈ dualitySetP 1 (2 : ℝ) := by
    rw [mem_dualitySetP_iff]
    simp [f, hfn]
  have hpos := hmono 1 2 (by norm_num) f hf1 f hf2
  simp at hpos

end NormedSpace
