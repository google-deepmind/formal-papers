module

public import PaperLib.Analysis.Quasiregular.ZorichRegularity

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Zorich Power Maps and the Standard Zorich Base Map

This module develops two complementary components of the theory of spatial Zorich maps on
$\mathbb{R}^3$:

1. **Uniformly quasiregular Zorich power maps** (`MeasureTheory.zorichPowerMap`): given any
   orientation-preserving bi-Lipschitz hemisphere base map `h : ZorichBaseMap` and any odd degree
   $d \in \mathbb{N}$, strong automorphy of `zorichMap h` under `zorichGroup` and conjugation
   invariance of `zorichGroup` under odd dilations yield a unique map
   $p_{h, d} : \mathbb{R}^3 \to \mathbb{R}^3$ satisfying $p_{h, d}(0) = 0$ and the Schröder
   equation $p_{h, d}(\mathcal{Z}_h(y)) = \mathcal{Z}_h(d \cdot y)$ for all $y \in \mathbb{R}^3$
   (S. Mayer, *Uniformly quasiregular mappings of Lattès type*, Conform. Geom. Dyn. 1 (1997),
   104–111; T. Iwaniec and G. Martin, *Geometric Function Theory and Non-linear Analysis*, Oxford
   Univ. Press 2001, §21.4.1; A. Fletcher and D. Macclure, *Strongly automorphic mappings and Julia
   sets of uniformly quasiregular mappings*, J. Anal. Math. 141 (2020)). We prove uniqueness,
   functoriality, homogeneity, norm/axis/sphere/ring identities, surjectivity, Lipschitz regularity
   on closed balls, openness, almost-everywhere invertible Fréchet differentiability with
   $d$-independent dilatation bound `zorichPowerDilatation h`, and analytic quasiregularity.
2. **The standard sinusoidal Zorich base map** (`MeasureTheory.stdZorichBaseMap`): following
   S. Rickman (*Quasiregular Mappings*, Springer 1993, I.3.3), we construct the explicit radial
   square-to-hemisphere bijection $h_{\mathrm{std}} : [-1, 1]^2 \to S^2_+$ given for $u \ne 0$ by
   $h_{\mathrm{std}}(u) = (\frac{u_1}{\|u\|} \sin\frac{\pi M}{2}, \frac{u_2}{\|u\|}
   \sin\frac{\pi M}{2}, \cos\frac{\pi M}{2})$ with $M = \max(|u_1|, |u_2|)$, verify all
   `ZorichBaseMap` axioms, and instantiate `stdZorichMap` and `stdPowerMap`.

## Main declarations

- `MeasureTheory.zorichPowerMap`, `MeasureTheory.zorichPowerMap_def`,
  `MeasureTheory.zorichPowerMap_zero`: Zorich power maps $p_{h, d}$.
- `MeasureTheory.zorichPowerMap_comp_zorichMap`, `MeasureTheory.zorichPowerMap_unique`,
  `MeasureTheory.zorichPowerMap_one`, `MeasureTheory.zorichPowerMap_comp`: Schröder equation,
  uniqueness, identity at degree $1$, and multiplicativity for odd degrees.
- `MeasureTheory.norm_zorichPowerMap`, `MeasureTheory.zorichPowerMap_eq_zero_iff`,
  `MeasureTheory.zorichPowerMap_smul`, `MeasureTheory.zorichPowerMap_comp_smul_zorichMap`,
  `MeasureTheory.zorichPowerMap_zaxis`, `MeasureTheory.zorichPowerMap_image_sphere`,
  `MeasureTheory.zorichPowerMap_image_ring`, `MeasureTheory.surjOn_zorichPowerMap`: norm,
  homogeneity, vertical-axis, sphere, ring, and surjectivity identities.
- `MeasureTheory.lipschitzOnWith_zorichPowerMap_closedBall`,
  `MeasureTheory.locallyLipschitzOn_zorichPowerMap`, `MeasureTheory.continuous_zorichPowerMap`,
  `MeasureTheory.isOpenMap_zorichPowerMap`, `MeasureTheory.zorichPowerMap_ae_fderiv_equiv`,
  `MeasureTheory.isQuasiregularOn_zorichPowerMap`,
  `MeasureTheory.maxDilatationOn_zorichPowerMap_le`: Lipschitz regularity, openness, and uniform
  $d$-independent quasiregularity.
- `MeasureTheory.stdZorichBaseFun`, `MeasureTheory.stdZorichBaseFun_def`,
  `MeasureTheory.stdZorichBaseFun_zero`, `MeasureTheory.stdZorichBaseMap`,
  `MeasureTheory.stdZorichBaseMap_apply`, `MeasureTheory.stdZorichMap`,
  `MeasureTheory.stdZorichMap_def`, `MeasureTheory.stdPowerMap`, `MeasureTheory.stdPowerMap_def`:
  Rickman's explicit sinusoidal Zorich base map, standard Zorich map, and standard power maps.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma real_inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma real_inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]

private lemma plane_z_eq_zero_measure_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) {x | x 2 = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  refine measure_mono_null
    (fun x hx ↦ hx : {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} ⊆ (S : Set _))
    (Measure.addHaar_submodule volume S fun htop ↦ ?_)
  have hmem : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ S := htop ▸ trivial
  have h0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := hmem
  simp at h0

end Helpers

section ZorichPowerMap

variable (h : ZorichBaseMap)

/-- The spatial Zorich power map $p_{h, d} : \mathbb{R}^3 \to \mathbb{R}^3$ of degree $d \in
\mathbb{N}$, sending $0 \mapsto 0$ and lifting each nonzero $x = \mathcal{Z}_h(y)$ to
$\mathcal{Z}_h(d \cdot y)$. For odd $d$, this is independent of the choice of lift $y$. -/
noncomputable def zorichPowerMap (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if hx : x = 0 then 0
  else zorichMap h ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx))

/-- Defining formula for `MeasureTheory.zorichPowerMap`. -/
lemma zorichPowerMap_def (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichPowerMap h d x =
      if hx : x = 0 then 0
      else zorichMap h ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx)) := rfl

/-- Every Zorich power map fixes the origin. -/
@[simp] theorem zorichPowerMap_zero (d : ℕ) : zorichPowerMap h d 0 = 0 := by
  simp [zorichPowerMap]

/-- Schröder functional equation: for odd $d \in \mathbb{N}$ and all $y \in \mathbb{R}^3$,
$p_{h, d}(\mathcal{Z}_h(y)) = \mathcal{Z}_h(d \cdot y)$. -/
theorem zorichPowerMap_comp_zorichMap {d : ℕ} (hd : Odd d) (y : EuclideanSpace ℝ (Fin 3)) :
    zorichPowerMap h d (zorichMap h y) = zorichMap h ((d : ℝ) • y) := by
  have hne : zorichMap h y ≠ 0 := zorichMap_ne_zero h y
  rw [zorichPowerMap_def, dite_eq_right hne]
  have hw : zorichMap h (Classical.choose (surjOn_zorichMap h hne)) = zorichMap h y :=
    Classical.choose_spec (surjOn_zorichMap h hne)
  obtain ⟨R, hR, hwy⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp hw
  obtain ⟨R', hR', hconj⟩ := zorichGroup_conj_odd_nat_smul hd hR
  rw [hwy, hconj y]
  exact zorichMap_comp_zorichGroup h hR' ((d : ℝ) • y)

/-- Uniqueness of the Zorich power map of odd degree $d$: any self-map of $\mathbb{R}^3$ fixing
$0$ and satisfying the Schröder equation $p(\mathcal{Z}_h(y)) = \mathcal{Z}_h(d \cdot y)$ equals
`zorichPowerMap h d`. -/
theorem zorichPowerMap_unique {d : ℕ} (hd : Odd d)
    {p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 = 0)
    (hpZ : ∀ y, p (zorichMap h y) = zorichMap h ((d : ℝ) • y)) :
    p = zorichPowerMap h d := by
  funext x
  by_cases hx : x = 0
  · subst hx; rw [hp0, zorichPowerMap_zero]
  · obtain ⟨y, rfl⟩ := surjOn_zorichMap h hx
    rw [hpZ y, zorichPowerMap_comp_zorichMap h hd y]

/-- The degree-$1$ Zorich power map is the identity on $\mathbb{R}^3$. -/
theorem zorichPowerMap_one : zorichPowerMap h 1 = id :=
  (zorichPowerMap_unique h odd_one rfl fun y ↦ by simp).symm

/-- Composition law for odd-degree Zorich power maps:
$p_{h, d_1}(p_{h, d_2}(x)) = p_{h, d_1 d_2}(x)$. -/
theorem zorichPowerMap_comp {d₁ d₂ : ℕ} (hd₁ : Odd d₁) (hd₂ : Odd d₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    zorichPowerMap h d₁ (zorichPowerMap h d₂ x) = zorichPowerMap h (d₁ * d₂) x := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨y, rfl⟩ := surjOn_zorichMap h hx
    rw [zorichPowerMap_comp_zorichMap h hd₂ y, zorichPowerMap_comp_zorichMap h hd₁,
      zorichPowerMap_comp_zorichMap h (hd₁.mul hd₂) y, smul_smul, Nat.cast_mul]

/-- Radial norm law: $\lVert p_{h, d}(x) \rVert = \lVert x \rVert^d$ for odd $d \in \mathbb{N}$
and $x \in \mathbb{R}^3$. -/
theorem norm_zorichPowerMap {d : ℕ} (hd : Odd d) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖zorichPowerMap h d x‖ = ‖x‖ ^ d := by
  by_cases hx : x = 0
  · subst hx; rw [zorichPowerMap_zero, norm_zero, zero_pow hd.pos.ne']
  · obtain ⟨y, rfl⟩ := surjOn_zorichMap h hx
    rw [zorichPowerMap_comp_zorichMap h hd y, norm_zorichMap, norm_zorichMap]
    exact Real.exp_natCast_mul d (y 2)

/-- For odd $d \in \mathbb{N}$, the origin is the unique zero of `zorichPowerMap h d`. -/
theorem zorichPowerMap_eq_zero_iff {d : ℕ} (hd : Odd d) {x : EuclideanSpace ℝ (Fin 3)} :
    zorichPowerMap h d x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ zorichPowerMap_zero h d⟩
  have hn := norm_zorichPowerMap h hd x
  rw [h0, norm_zero] at hn
  exact norm_eq_zero.mp ((pow_eq_zero_iff hd.pos.ne').mp hn.symm)

/-- Positive degree-$d$ homogeneity of `zorichPowerMap h d`: for odd $d$ and $r \ge 0$,
$p_{h, d}(r \cdot x) = r^d \cdot p_{h, d}(x)$. -/
theorem zorichPowerMap_smul {d : ℕ} (hd : Odd d) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    zorichPowerMap h d (r • x) = (r ^ d) • zorichPowerMap h d x := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [zero_pow hd.pos.ne']
  · by_cases hx : x = 0
    · subst hx; simp
    · obtain ⟨y, rfl⟩ := surjOn_zorichMap h hx
      have hshift : r • zorichMap h y = zorichMap h (y + WithLp.toLp 2 ![0, 0, Real.log r]) := by
        rw [zorichMap_add_z, Real.exp_log hr_pos]
      have hvec : (d : ℝ) • (WithLp.toLp 2 ![0, 0, Real.log r] : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![0, 0, (d : ℝ) * Real.log r] := by ext j; fin_cases j <;> simp
      rw [hshift, zorichPowerMap_comp_zorichMap h hd, zorichPowerMap_comp_zorichMap h hd y,
        smul_add, hvec, zorichMap_add_z, Real.exp_natCast_mul, Real.exp_log hr_pos]

/-- Positive scalar multiples of `zorichPowerMap h d ∘ zorichMap h` act by vertical translation
inside `zorichMap h`. -/
theorem zorichPowerMap_comp_smul_zorichMap {d : ℕ} (hd : Odd d) {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin 3)) :
    c • zorichPowerMap h d (zorichMap h y) =
      zorichMap h ((d : ℝ) • y + WithLp.toLp 2 ![0, 0, Real.log c]) := by
  rw [zorichPowerMap_comp_zorichMap h hd y, zorichMap_add_z, Real.exp_log hc]

/-- Action on the positive vertical half-axis: $p_{h, d}(0, 0, t) = (0, 0, t^d)$ for $t \ge 0$ and
odd $d$. -/
theorem zorichPowerMap_zaxis {d : ℕ} (hd : Odd d) {t : ℝ} (ht : 0 ≤ t) :
    zorichPowerMap h d (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, t ^ d] := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : (WithLp.toLp 2 ![0, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext j; fin_cases j <;> simp
    rw [zero_pow hd.pos.ne', h0, zorichPowerMap_zero]
  · have hlog : WithLp.toLp 2 ![0, 0, t] = zorichMap h (WithLp.toLp 2 ![0, 0, Real.log t]) := by
      rw [zorichMap_zaxis, Real.exp_log ht_pos]
    have hsmul : (d : ℝ) • (WithLp.toLp 2 ![0, 0, Real.log t] : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 ![0, 0, (d : ℝ) * Real.log t] := by ext j; fin_cases j <;> simp
    rw [hlog, zorichPowerMap_comp_zorichMap h hd, hsmul, zorichMap_zaxis, Real.exp_natCast_mul,
      Real.exp_log ht_pos]

/-- Every odd-degree Zorich power map is surjective onto $\mathbb{R}^3$. -/
theorem surjOn_zorichPowerMap {d : ℕ} (hd : Odd d) :
    Function.Surjective (zorichPowerMap h d) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, hy ▸ zorichPowerMap_zero h d⟩
  · obtain ⟨w, rfl⟩ := surjOn_zorichMap h hy
    refine ⟨zorichMap h ((d : ℝ)⁻¹ • w), ?_⟩
    rw [zorichPowerMap_comp_zorichMap h hd, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.pos.ne'), one_smul]

/-- For odd $d$ and $r \ge 0$, `zorichPowerMap h d` maps the sphere $S(0, r)$ onto $S(0, r^d)$. -/
theorem zorichPowerMap_image_sphere {d : ℕ} (hd : Odd d) {r : ℝ} (hr : 0 ≤ r) :
    zorichPowerMap h d '' sphere 0 r = sphere 0 (r ^ d) := by
  ext y; simp only [mem_image, mem_sphere_zero_iff_norm]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx ▸ norm_zorichPowerMap h hd x, fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjOn_zorichPowerMap h hd y
  rw [norm_zorichPowerMap h hd x] at hy
  exact ⟨x, (pow_left_inj₀ (norm_nonneg x) hr hd.pos.ne').mp hy, rfl⟩

/-- For odd $d$ and $0 \le r \le s$, `zorichPowerMap h d` maps the closed spherical ring
$\{x \mid r \le \lVert x \rVert \le s\}$ onto $\{y \mid r^d \le \lVert y \rVert \le s^d\}$. -/
theorem zorichPowerMap_image_ring {d : ℕ} (hd : Odd d) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    zorichPowerMap h d '' {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ s} = {y | r ^ d ≤ ‖y‖ ∧ ‖y‖ ≤ s ^ d} := by
  ext y; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hxy⟩ ↦ hxy ▸ norm_zorichPowerMap h hd x ▸
    ⟨pow_le_pow_left₀ hr h1 d, pow_le_pow_left₀ (norm_nonneg x) h2 d⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjOn_zorichPowerMap h hd y
  rw [norm_zorichPowerMap h hd x] at h1 h2
  refine ⟨x, ⟨?_, ?_⟩, rfl⟩
  · by_contra hlt; push Not at hlt
    exact absurd (pow_lt_pow_left₀ hlt (norm_nonneg x) hd.pos.ne') (not_lt.mpr h1)
  · by_contra hlt; push Not at hlt
    exact absurd (pow_lt_pow_left₀ hlt (hr.trans hrs) hd.pos.ne') (not_lt.mpr h2)

end ZorichPowerMap

section ZorichPowerRegularity

variable (h : ZorichBaseMap)

private lemma exists_lipschitz_zorichPowerMap_wedge {d : ℕ} (hd : Odd d) (b_up : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        (1 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → (if b_up then 0 ≤ u 2 else u 2 ≤ 0) →
        (1 / 4 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 → (if b_up then 0 ≤ v 2 else v 2 ≤ 0) →
        dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ C * dist u v := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨L, g, hL_pos, hg_right, hg_lip⟩ :=
    exists_lift_dist_le h (r₁ := 1 / 4) (r₂ := 1) (by norm_num) b_up
  let u₀ : E3 := if b_up then WithLp.toLp 2 ![0, 0, 1] else WithLp.toLp 2 ![0, 0, -1]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by cases b_up <;> (rw [norm_sq_fin3]; simp [u₀])
    nlinarith [norm_nonneg u₀]
  have hu₀_z : if b_up then 0 ≤ u₀ 2 else u₀ 2 ≤ 0 := by cases b_up <;> simp [u₀]
  let M : ℝ := ‖(d : ℝ) • g u₀‖ + (d : ℝ) * (2 * L)
  obtain ⟨K_Z, hK_Z⟩ :=
    ((locallyLipschitzOn_zorichMap h).mono (subset_univ _)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E3) M)
  have hg_ball : ∀ w : E3, (1 / 4 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 1 →
      (if b_up then 0 ≤ w 2 else w 2 ≤ 0) → (d : ℝ) • g w ∈ closedBall (0 : E3) M := by
    intro w hw1 hw2 hwz
    rw [mem_closedBall_zero_iff]
    have hdw : dist w u₀ ≤ 2 := by
      have := dist_triangle w 0 u₀; rw [dist_zero_right, dist_zero_left, hu₀_norm] at this
      linarith
    have hdg : dist (g w) (g u₀) ≤ 2 * L :=
      (hg_lip w u₀ hw1 hw2 hwz (by linarith [hu₀_norm]) hu₀_norm.le hu₀_z).trans
        (by nlinarith [hL_pos])
    have hdiff : ‖(d : ℝ) • (g w - g u₀)‖ = (d : ℝ) * dist (g w) (g u₀) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d), dist_eq_norm]
    have htri := norm_add_le ((d : ℝ) • g u₀) ((d : ℝ) • (g w - g u₀))
    rw [← smul_add, add_sub_cancel, hdiff] at htri
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨(K_Z : ℝ) * (d : ℝ) * L, by positivity, fun u v hu1 hu2 huz hv1 hv2 hvz ↦ ?_⟩
  have hpu : zorichPowerMap h d u = zorichMap h ((d : ℝ) • g u) := by
    conv_lhs => rw [← hg_right u hu1 hu2 huz]
    exact zorichPowerMap_comp_zorichMap h hd (g u)
  have hpv : zorichPowerMap h d v = zorichMap h ((d : ℝ) • g v) := by
    conv_lhs => rw [← hg_right v hv1 hv2 hvz]
    exact zorichPowerMap_comp_zorichMap h hd (g v)
  rw [hpu, hpv]
  calc dist (zorichMap h ((d : ℝ) • g u)) (zorichMap h ((d : ℝ) • g v))
      ≤ (K_Z : ℝ) * dist ((d : ℝ) • g u) ((d : ℝ) • g v) :=
        hK_Z.dist_le_mul _ (hg_ball u hu1 hu2 huz) _ (hg_ball v hv1 hv2 hvz)
    _ = (K_Z : ℝ) * ((d : ℝ) * dist (g u) (g v)) := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg d), ← dist_eq_norm]
    _ ≤ (K_Z : ℝ) * ((d : ℝ) * (L * dist u v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg_lip u v hu1 hu2 huz hv1 hv2 hvz) (Nat.cast_nonneg d))
          K_Z.coe_nonneg
    _ = (K_Z : ℝ) * (d : ℝ) * L * dist u v := by ring

private lemma exists_lipschitz_zorichPowerMap_annulus {d : ℕ} (hd : Odd d) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 →
        dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ K * dist u v := by
  obtain ⟨C₁, _, hlip_up⟩ := exists_lipschitz_zorichPowerMap_wedge h hd true
  obtain ⟨C₂, _, hlip_dn⟩ := exists_lipschitz_zorichPowerMap_wedge h hd false
  let C : ℝ := max C₁ C₂
  have hup : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (1 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → 0 ≤ u 2 → (1 / 4 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 → 0 ≤ v 2 →
      dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ C * dist u v :=
    fun u v a1 a2 a3 b1 b2 b3 ↦ (hlip_up u v a1 a2 a3 b1 b2 b3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hdn : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (1 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → u 2 ≤ 0 → (1 / 4 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 → v 2 ≤ 0 →
      dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ C * dist u v :=
    fun u v a1 a2 a3 b1 b2 b3 ↦ (hlip_dn u v a1 a2 a3 b1 b2 b3).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hcross : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → 0 ≤ u 2 → (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 → v 2 ≤ 0 →
      dist u v < 1 / 4 → dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ C * dist u v := by
    intro u v hu1 hu2 huz hv1 hv2 hvz hduv
    rcases huz.eq_or_lt with huz0 | huz_pos
    · exact hdn u v (by linarith) hu2 huz0.ge (by linarith) hv2 hvz
    rcases hvz.eq_or_lt with hvz0 | hvz_neg
    · exact hup u v (by linarith) hu2 huz (by linarith) hv2 hvz0.ge
    set t : ℝ := u 2 / (u 2 - v 2)
    have hden : 0 < u 2 - v 2 := by linarith
    have ht0 : 0 ≤ t := div_nonneg huz_pos.le hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let w : EuclideanSpace ℝ (Fin 3) := (1 - t) • u + t • v
    have hwz : w 2 = 0 := by
      change (1 - t) * u 2 + t * v 2 = 0; simp only [t]; field_simp [hden.ne']; ring
    have hw_hi : ‖w‖ ≤ 1 := by
      have htri := norm_add_le ((1 - t) • u) (t • v)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at htri
      nlinarith
    have hduw : dist u w = t * dist u v := by
      rw [dist_eq_norm, dist_eq_norm,
        show u - w = t • (u - v) by simp only [w, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hdwv : dist w v = (1 - t) * dist u v := by
      rw [dist_eq_norm, dist_eq_norm,
        show w - v = (1 - t) • (u - v) by simp only [w, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    have hw_lo : (1 / 4 : ℝ) ≤ ‖w‖ := by
      have htri := norm_add_le (u - w) w; rw [sub_add_cancel, ← dist_eq_norm] at htri
      nlinarith [dist_nonneg (x := u) (y := v)]
    calc dist (zorichPowerMap h d u) (zorichPowerMap h d v)
        ≤ dist (zorichPowerMap h d u) (zorichPowerMap h d w) +
            dist (zorichPowerMap h d w) (zorichPowerMap h d v) := dist_triangle _ _ _
      _ ≤ C * dist u w + C * dist w v :=
          add_le_add (hup u w (by linarith) hu2 huz hw_lo hw_hi hwz.ge)
            (hdn w v hw_lo hw_hi hwz.le (by linarith) hv2 hvz)
      _ = C * dist u v := by rw [hduw, hdwv]; ring
  refine ⟨max C 8, le_max_of_le_right (by norm_num), fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
  by_cases hfar : (1 / 4 : ℝ) ≤ dist u v
  · have hpu : ‖zorichPowerMap h d u‖ ≤ 1 := by
      rw [norm_zorichPowerMap h hd u]; exact pow_le_one₀ (norm_nonneg u) hu2
    have hpv : ‖zorichPowerMap h d v‖ ≤ 1 := by
      rw [norm_zorichPowerMap h hd v]; exact pow_le_one₀ (norm_nonneg v) hv2
    have htri := norm_sub_le (zorichPowerMap h d u) (zorichPowerMap h d v)
    rw [← dist_eq_norm] at htri
    exact htri.trans ((by linarith : _ ≤ 8 * dist u v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  · push Not at hfar
    have hle : dist (zorichPowerMap h d u) (zorichPowerMap h d v) ≤ C * dist u v := by
      rcases le_total 0 (u 2) with huz | huz <;> rcases le_total 0 (v 2) with hvz | hvz
      · exact hup u v (by linarith) hu2 huz (by linarith) hv2 hvz
      · exact hcross u v hu1 hu2 huz hv1 hv2 hvz hfar
      · rw [dist_comm, dist_comm u v]
        exact hcross v u hv1 hv2 hvz hu1 hu2 huz (by rwa [dist_comm])
      · exact hdn u v (by linarith) hu2 huz (by linarith) hv2 hvz
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- For every odd $d \in \mathbb{N}$ and radius $R \ge 0$, `zorichPowerMap h d` is Lipschitz on the
closed ball $\overline{B}(0, R)$. -/
theorem lipschitzOnWith_zorichPowerMap_closedBall {d : ℕ} (hd : Odd d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (zorichPowerMap h d) (closedBall 0 R) := by
  obtain ⟨K_A, hK_A, hann⟩ := exists_lipschitz_zorichPowerMap_annulus h hd
  let L : ℝ := max K_A 4 * R ^ (d - 1)
  have hL_nonneg : 0 ≤ L := mul_nonneg (le_max_of_le_right (by norm_num)) (pow_nonneg hR _)
  refine ⟨⟨L, hL_nonneg⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hstep : ∀ a b : EuclideanSpace ℝ (Fin 3), ‖a‖ ≤ R → ‖b‖ ≤ ‖a‖ →
      dist (zorichPowerMap h d a) (zorichPowerMap h d b) ≤ L * dist a b := by
    intro a b ha hba
    set r := ‖a‖
    rcases (norm_nonneg a).eq_or_lt with hr0 | hr_pos
    · have ha0 : a = 0 := norm_eq_zero.mp hr0.symm
      have hb0 : b = 0 := norm_eq_zero.mp (le_antisymm (hr0 ▸ hba) (norm_nonneg b))
      simp [ha0, hb0]
    · have hr_ne : r ≠ 0 := hr_pos.ne'
      have hd_pow : r ^ d = r ^ (d - 1) * r := by
        conv_lhs => rw [show d = (d - 1) + 1 by have := hd.pos; omega, pow_succ]
      have hr_pow_le : r ^ (d - 1) ≤ R ^ (d - 1) := pow_le_pow_left₀ hr_pos.le ha (d - 1)
      by_cases hhalf : ‖b‖ ≤ r / 2
      · have hdist_lo : r / 2 ≤ dist a b := by
          have htri := norm_add_le (a - b) b; rw [sub_add_cancel, ← dist_eq_norm] at htri
          linarith
        have hpb : ‖zorichPowerMap h d b‖ ≤ r ^ d := by
          rw [norm_zorichPowerMap h hd b]; exact pow_le_pow_left₀ (norm_nonneg b) hba d
        have htri := norm_sub_le (zorichPowerMap h d a) (zorichPowerMap h d b)
        rw [← dist_eq_norm, norm_zorichPowerMap h hd a] at htri
        calc dist (zorichPowerMap h d a) (zorichPowerMap h d b)
            ≤ 2 * r ^ d := by linarith
          _ = 4 * r ^ (d - 1) * (r / 2) := by rw [hd_pow]; ring
          _ ≤ 4 * R ^ (d - 1) * dist a b :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_pow_le (by norm_num)) hdist_lo
                (by linarith) (by positivity)
          _ ≤ L * dist a b :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR _)) dist_nonneg
      · push Not at hhalf
        let u := r⁻¹ • a; let v := r⁻¹ • b
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_ne]
        have hv_norm : ‖v‖ = r⁻¹ * ‖b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
        have hv_lo : (1 / 2 : ℝ) ≤ ‖v‖ := by
          rw [hv_norm, inv_mul_eq_div, le_div_iff₀ hr_pos]; linarith
        have hv_hi : ‖v‖ ≤ 1 := by rw [hv_norm, inv_mul_eq_div, div_le_one hr_pos]; exact hba
        have hp_dist : dist (zorichPowerMap h d a) (zorichPowerMap h d b) =
            r ^ d * dist (zorichPowerMap h d u) (zorichPowerMap h d v) := by
          rw [show a = r • u from (smul_inv_smul₀ hr_ne a).symm,
            show b = r • v from (smul_inv_smul₀ hr_ne b).symm,
            zorichPowerMap_smul h hd hr_pos.le u, zorichPowerMap_smul h hd hr_pos.le v,
            dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (pow_pos hr_pos d), dist_eq_norm]
        have huv_dist : dist u v = r⁻¹ * dist a b := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
            dist_eq_norm]
        calc dist (zorichPowerMap h d a) (zorichPowerMap h d b)
            = r ^ d * dist (zorichPowerMap h d u) (zorichPowerMap h d v) := hp_dist
          _ ≤ r ^ d * (K_A * dist u v) :=
              mul_le_mul_of_nonneg_left
                (hann u v (by linarith [hu_norm]) hu_norm.le hv_lo hv_hi) (pow_nonneg hr_pos.le d)
          _ = K_A * r ^ (d - 1) * dist a b := by
              rw [huv_dist, hd_pow]; field_simp [hr_ne]
          _ ≤ L * dist a b :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (le_max_left _ _) hr_pow_le (pow_nonneg hr_pos.le _)
                  (le_max_of_le_left hK_A)) dist_nonneg
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact hstep x y hx hyx
  · rw [dist_comm, dist_comm x y]; exact hstep y x hy hxy

/-- Every odd-degree Zorich power map is locally Lipschitz on $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_zorichPowerMap {d : ℕ} (hd : Odd d) :
    LocallyLipschitzOn univ (zorichPowerMap h d) := by
  intro x _
  obtain ⟨K, hK⟩ :=
    lipschitzOnWith_zorichPowerMap_closedBall h hd (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)
  have hsub : ball x 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ + 1) := by
    intro y hy; rw [mem_closedBall_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
    have := norm_add_le (y - x) x; rw [sub_add_cancel] at this; linarith
  exact ⟨K, closedBall 0 (‖x‖ + 1),
    Filter.mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds x one_pos)) hsub, hK⟩

/-- Every odd-degree Zorich power map is continuous on $\mathbb{R}^3$. -/
theorem continuous_zorichPowerMap {d : ℕ} (hd : Odd d) : Continuous (zorichPowerMap h d) :=
  continuousOn_univ.mp (locallyLipschitzOn_zorichPowerMap h hd).continuousOn

/-- Every odd-degree Zorich power map is an open mapping $\mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem isOpenMap_zorichPowerMap {d : ℕ} (hd : Odd d) : IsOpenMap (zorichPowerMap h d) := by
  rw [isOpenMap_iff_nhds_le]
  intro x s hs
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hs
  by_cases hx : x = 0
  · subst hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 hxU
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) (ε ^ d) ⊆ s := by
      intro y hy; rw [mem_ball_zero_iff] at hy
      obtain ⟨w, rfl⟩ := surjOn_zorichPowerMap h hd y
      rw [norm_zorichPowerMap h hd w] at hy
      have hw : ‖w‖ < ε := by
        by_contra hge; push Not at hge
        exact absurd (pow_le_pow_left₀ hε.le hge d) (not_le.mpr hy)
      exact hU_sub (hball (mem_ball_zero_iff.mpr hw))
    rw [zorichPowerMap_zero]
    exact Filter.mem_of_superset (ball_mem_nhds 0 (pow_pos hε d)) hsub
  · obtain ⟨y, rfl⟩ := surjOn_zorichMap h hx
    let S_d : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (d : ℝ) (Nat.cast_ne_zero.mpr hd.pos.ne'))
    have himg_open : IsOpen (zorichMap h '' (S_d '' (zorichMap h ⁻¹' U))) :=
      isOpenMap_zorichMap h _
        (S_d.toHomeomorph.isOpenMap _ (hU_open.preimage (continuous_zorichMap h)))
    have hmem : zorichPowerMap h d (zorichMap h y) ∈ zorichMap h '' (S_d '' (zorichMap h ⁻¹' U)) :=
      by rw [zorichPowerMap_comp_zorichMap h hd y]; exact ⟨S_d y, ⟨y, hxU, rfl⟩, rfl⟩
    refine Filter.mem_of_superset (himg_open.mem_nhds hmem) ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change zorichMap h ((d : ℝ) • v) ∈ s
    rw [← zorichPowerMap_comp_zorichMap h hd v]; exact hU_sub hv

/-- Almost-everywhere invertible Fréchet differentiability of `zorichPowerMap h d` on
$\mathbb{R}^3$ with positive Jacobian determinant and $d$-independent outer and inner linear
dilatation bounds `zorichPowerDilatation h`. -/
theorem zorichPowerMap_ae_fderiv_equiv {d : ℕ} (hd : Odd d) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivAt (zorichPowerMap h d)
          (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x ∧
        0 < (e : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
        e.outerDilatation ≤ zorichPowerDilatation h ∧
        e.innerDilatation ≤ zorichPowerDilatation h := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let GoodZ : Set E3 := {y | ∃ e : E3 ≃L[ℝ] E3, HasFDerivAt (zorichMap h) (e : E3 →L[ℝ] E3) y ∧
    0 < (e : E3 →ₗ[ℝ] E3).det ∧ e.outerDilatation ≤ zorichDilatation h ∧
    e.innerDilatation ≤ zorichDilatation h}
  have hBad1 : (volume : Measure E3) GoodZᶜ = 0 := ae_iff.mp (zorichMap_ae_fderiv_equiv h)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  let Bad2 : Set E3 := (fun y : E3 ↦ (d : ℝ) • y) ⁻¹' GoodZᶜ
  have hBad2 : (volume : Measure E3) Bad2 = 0 := by
    let T : E3 →L[ℝ] E3 := (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E3
    have hpre : Bad2 = T '' GoodZᶜ := by
      ext y; simp only [Bad2, T, mem_preimage, mem_image, smul_apply, ContinuousLinearMap.id_apply]
      refine ⟨fun hy ↦ ⟨(d : ℝ) • y, hy, inv_smul_smul₀ hd_pos.ne' y⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩; rwa [smul_inv_smul₀ hd_pos.ne']
    rw [hpre]
    exact measure_image_eq_zero_of_locallyLipschitzOn isOpen_univ
      T.lipschitzWith.locallyLipschitz.locallyLipschitzOn (subset_univ _) hBad1
  let BadY : Set E3 := GoodZᶜ ∪ Bad2
  have hImgBad : (volume : Measure E3) (zorichMap h '' BadY) = 0 :=
    measure_image_eq_zero_of_locallyLipschitzOn isOpen_univ (locallyLipschitzOn_zorichMap h)
      (subset_univ _) (measure_union_null hBad1 hBad2)
  have hae1 : ∀ᵐ x ∂(volume : Measure E3), x ∉ zorichMap h '' BadY :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hImgBad)
  have hae2 : ∀ᵐ x ∂(volume : Measure E3), x 2 ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not] using plane_z_eq_zero_measure_zero)
  filter_upwards [hae1, hae2] with x hx_good hx2
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hx2 (by simp [h0])
  let b : Bool := decide (0 < x 2)
  obtain ⟨L, g, hL_pos, hg_right, hg_lip⟩ :=
    exists_lift_dist_le h (r₁ := ‖x‖ / 2) (r₂ := 2 * ‖x‖) (half_pos hnx) b
  let W : Set E3 := {y | ‖x‖ / 2 < ‖y‖} ∩ ({y | ‖y‖ < 2 * ‖x‖} ∩
    {y | if b then 0 < y 2 else y 2 < 0})
  have hW_open : IsOpen W := by
    refine (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter ?_)
    rcases Bool.eq_false_or_eq_true b with hb | hb
    · simp only [hb, ↓reduceIte]
      exact isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    · simp only [hb]
      exact isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
  have hxW : x ∈ W := by
    refine ⟨show ‖x‖ / 2 < ‖x‖ by linarith, show ‖x‖ < 2 * ‖x‖ by linarith, ?_⟩
    change if b then 0 < x 2 else x 2 < 0
    by_cases hpos : 0 < x 2
    · simp [b, hpos]
    · simp only [b, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hpos) hx2
  have hW_cond : ∀ y ∈ W, ‖x‖ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖ ∧ (if b then 0 ≤ y 2 else y 2 ≤ 0) := by
    intro y hy
    simp only [W, mem_inter_iff, mem_ofPred_eq] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨hy1.le, hy2.le, ?_⟩
    rcases Bool.eq_false_or_eq_true b with hb | hb
    · simp only [hb, ↓reduceIte] at hy3 ⊢; exact hy3.le
    · simp only [hb] at hy3 ⊢; exact hy3.le
  have hZg_ev : ∀ᶠ y in 𝓝 x, zorichMap h (g y) = y := by
    filter_upwards [hW_open.mem_nhds hxW] with y hy
    obtain ⟨h1, h2, h3⟩ := hW_cond y hy; exact hg_right y h1 h2 h3
  have hlip_W : LipschitzOnWith ⟨L, hL_pos.le⟩ g W :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
      obtain ⟨a1, a2, a3⟩ := hW_cond y₁ hy₁; obtain ⟨b1, b2, b3⟩ := hW_cond y₂ hy₂
      exact hg_lip y₁ y₂ a1 a2 a3 b1 b2 b3
  set y₀ := g x
  have hZy₀ : zorichMap h y₀ = x := by
    obtain ⟨h1, h2, h3⟩ := hW_cond x hxW; exact hg_right x h1 h2 h3
  have hy₀_not_bad : y₀ ∉ BadY := fun hmem ↦ hx_good ⟨y₀, hmem, hZy₀⟩
  obtain ⟨e₁, he₁_fd, he₁_det, he₁_out, he₁_in⟩ : y₀ ∈ GoodZ := by
    by_contra hnot; exact hy₀_not_bad (Or.inl hnot)
  obtain ⟨e₂, he₂_fd, he₂_det, he₂_out, he₂_in⟩ : (d : ℝ) • y₀ ∈ GoodZ := by
    by_contra hnot; exact hy₀_not_bad (Or.inr hnot)
  have hg_fd : HasFDerivAt g (e₁.symm : E3 →L[ℝ] E3) x :=
    he₁_fd.of_local_left_inverse (hlip_W.continuousOn.continuousAt (hW_open.mem_nhds hxW)) hZg_ev
  let S_d : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 (d : ℝ) hd_pos.ne')
  have hp_ev : zorichPowerMap h d =ᶠ[𝓝 x] zorichMap h ∘ S_d ∘ g := by
    filter_upwards [hZg_ev] with y hy
    conv_lhs => rw [← hy]
    exact zorichPowerMap_comp_zorichMap h hd (g y)
  let e : E3 ≃L[ℝ] E3 := e₁.symm.trans (S_d.trans e₂)
  have he_clm : (e : E3 →L[ℝ] E3) =
      (e₂ : E3 →L[ℝ] E3).comp ((S_d : E3 →L[ℝ] E3).comp (e₁.symm : E3 →L[ℝ] E3)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have he₂_fd' : HasFDerivAt (zorichMap h) (e₂ : E3 →L[ℝ] E3) (S_d (g x)) := he₂_fd
  have he_fd : HasFDerivAt (zorichPowerMap h d) (e : E3 →L[ℝ] E3) x := by
    rw [he_clm]
    exact (he₂_fd'.comp x (S_d.hasFDerivAt.comp x hg_fd)).congr_of_eventuallyEq hp_ev
  have he₁_symm_det : 0 < (e₁.symm : E3 →ₗ[ℝ] E3).det := by
    have hmul : (e₁.symm : E3 →ₗ[ℝ] E3).det * (e₁ : E3 →ₗ[ℝ] E3).det = 1 := by
      rw [← LinearMap.det_comp, show (e₁.symm : E3 →ₗ[ℝ] E3).comp (e₁ : E3 →ₗ[ℝ] E3) =
        LinearMap.id from LinearMap.ext fun v ↦ e₁.symm_apply_apply v, LinearMap.det_id]
    nlinarith
  have he_det : 0 < (e : E3 →ₗ[ℝ] E3).det := by
    have hS : (S_d : E3 →ₗ[ℝ] E3).det = (d : ℝ) ^ 3 := by
      rw [show (S_d : E3 →ₗ[ℝ] E3) = (d : ℝ) • (LinearMap.id : E3 →ₗ[ℝ] E3) from
        LinearMap.ext fun _ ↦ rfl, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin]
    have hlm : (e : E3 →ₗ[ℝ] E3) =
        (e₂ : E3 →ₗ[ℝ] E3).comp ((S_d : E3 →ₗ[ℝ] E3).comp (e₁.symm : E3 →ₗ[ℝ] E3)) :=
      LinearMap.ext fun _ ↦ rfl
    rw [hlm, LinearMap.det_comp, LinearMap.det_comp, hS]
    exact mul_pos he₂_det (mul_pos (pow_pos hd_pos 3) he₁_symm_det)
  have he_out : e.outerDilatation ≤ zorichPowerDilatation h := by
    rw [zorichPowerDilatation_def, sq]
    calc e.outerDilatation
        ≤ e₁.symm.outerDilatation * (S_d.trans e₂).outerDilatation :=
          ContinuousLinearEquiv.outerDilatation_trans_le _ _
      _ = e₁.innerDilatation * e₂.outerDilatation := by
          rw [ContinuousLinearEquiv.outerDilatation_symm,
            ContinuousLinearEquiv.outerDilatation_smulLeft_trans]
      _ ≤ zorichDilatation h * zorichDilatation h :=
          mul_le_mul he₁_in he₂_out e₂.outerDilatation_nonneg
            (e₁.innerDilatation_nonneg.trans he₁_in)
  have he_in : e.innerDilatation ≤ zorichPowerDilatation h := by
    rw [zorichPowerDilatation_def, sq]
    calc e.innerDilatation
        ≤ e₁.symm.innerDilatation * (S_d.trans e₂).innerDilatation :=
          ContinuousLinearEquiv.innerDilatation_trans_le _ _
      _ = e₁.outerDilatation * e₂.innerDilatation := by
          rw [← ContinuousLinearEquiv.outerDilatation_symm e₁.symm, ContinuousLinearEquiv.symm_symm,
            ContinuousLinearEquiv.innerDilatation_smulLeft_trans]
      _ ≤ zorichDilatation h * zorichDilatation h :=
          mul_le_mul he₁_out he₂_in e₂.innerDilatation_nonneg
            (e₁.outerDilatation_nonneg.trans he₁_out)
  exact ⟨e, he_fd, he_det, he_out, he_in⟩

/-- Uniform quasiregularity of odd-degree Zorich power maps: `zorichPowerMap h d` is
`zorichPowerDilatation h`-quasiregular on $\mathbb{R}^3$, with dilatation bound independent of the
odd degree $d$. -/
theorem isQuasiregularOn_zorichPowerMap {d : ℕ} (hd : Odd d) :
    IsKQuasiregularOn (zorichPowerDilatation h) (zorichPowerMap h d) univ := by
  set K := zorichPowerDilatation h
  have hK1 : 1 ≤ K := one_le_pow₀ (isQuasiregularOn_zorichMap h).one_le_outer
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ (zorichPowerMap h d) x‖ ^ 3 ≤
          K * (fderiv ℝ (zorichPowerMap h d) x).toLinearMap.det ∧
        (fderiv ℝ (zorichPowerMap h d) x).toLinearMap.det ≤
          K * (fderiv ℝ (zorichPowerMap h d) x).minNorm ^ 3 := by
    filter_upwards [zorichPowerMap_ae_fderiv_equiv h hd] with x ⟨e, hd', hdet, hout, hin⟩
    rw [hd'.fderiv]
    exact ⟨(e.opNorm_pow_le_outerDilatation_mul_det hdet).trans
        (mul_le_mul_of_nonneg_right hout hdet.le),
      (e.det_le_innerDilatation_mul_minNorm_pow hdet).trans
        (mul_le_mul_of_nonneg_right hin (pow_nonneg (ContinuousLinearMap.minNorm_nonneg _) 3))⟩
  refine isQuasiregularOn_of_locallyLipschitzOn hK1 hK1 isOpen_univ
    (locallyLipschitzOn_zorichPowerMap h hd) ?_ ?_
  · rw [Measure.restrict_univ]; exact hae.mono fun _ hx ↦ hx.1
  · rw [Measure.restrict_univ]; exact hae.mono fun _ hx ↦ hx.2

/-- Uniform upper bound `maxDilatationOn (zorichPowerMap h d) univ ≤ zorichPowerDilatation h` for
every odd degree $d \in \mathbb{N}$. -/
theorem maxDilatationOn_zorichPowerMap_le {d : ℕ} (hd : Odd d) :
    maxDilatationOn (zorichPowerMap h d) univ ≤ zorichPowerDilatation h :=
  maxDilatationOn_le_of_isKQuasiregularOn (isQuasiregularOn_zorichPowerMap h hd)

end ZorichPowerRegularity

section StandardZorichBaseMap

/-- The standard sinusoidal hemisphere base function of Rickman (I.3.3), mapping $(0, 0) \mapsto
(0, 0, 1)$ and each nonzero $u = (u_1, u_2) \in \mathbb{R}^2$ with $M = \max(|u_1|, |u_2|)$ and
$r = \lVert u \rVert$ to
$(u_1 \sin(\pi M / 2) / r,\; u_2 \sin(\pi M / 2) / r,\; \cos(\pi M / 2))$. -/
noncomputable def stdZorichBaseFun (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  if u = 0 then WithLp.toLp 2 ![0, 0, 1]
  else
    let M := max |u 0| |u 1|
    let r := ‖u‖
    WithLp.toLp 2
      ![u 0 * Real.sin (Real.pi * M / 2) / r,
        u 1 * Real.sin (Real.pi * M / 2) / r,
        Real.cos (Real.pi * M / 2)]

/-- Defining formula for `MeasureTheory.stdZorichBaseFun`. -/
lemma stdZorichBaseFun_def (u : EuclideanSpace ℝ (Fin 2)) :
    stdZorichBaseFun u =
      if u = 0 then WithLp.toLp 2 ![0, 0, 1]
      else
        let M := max |u 0| |u 1|
        let r := ‖u‖
        WithLp.toLp 2
          ![u 0 * Real.sin (Real.pi * M / 2) / r,
            u 1 * Real.sin (Real.pi * M / 2) / r,
            Real.cos (Real.pi * M / 2)] := rfl

/-- Normalization `stdZorichBaseFun 0 = (0, 0, 1)`. -/
@[simp] theorem stdZorichBaseFun_zero :
    stdZorichBaseFun 0 = WithLp.toLp 2 ![0, 0, 1] := by simp [stdZorichBaseFun]

private def supNorm2 (u : EuclideanSpace ℝ (Fin 2)) : ℝ := max |u 0| |u 1|

private lemma supNorm2_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ supNorm2 u :=
  le_max_of_le_left (abs_nonneg _)

private lemma supNorm2_pos_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < supNorm2 u := by
  by_contra hle; push Not at hle
  have h0 : u 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have h1 : u 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  exact hu (by ext j; fin_cases j <;> simp [h0, h1])

private lemma supNorm2_le_norm (u : EuclideanSpace ℝ (Fin 2)) : supNorm2 u ≤ ‖u‖ := by
  refine max_le ?_ ?_ <;>
    (rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_fin2];
     linarith [sq_nonneg (u 0), sq_nonneg (u 1)])

private lemma norm_le_sqrt_two_mul_supNorm2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ≤ Real.sqrt 2 * supNorm2 u := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (supNorm2_nonneg _)),
    mul_pow, Real.sq_sqrt two_pos.le, norm_sq_fin2]
  have h0 : u 0 ^ 2 ≤ supNorm2 u ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h1 : u 1 ^ 2 ≤ supNorm2 u ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  linarith

private lemma supNorm2_smul {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin 2)) :
    supNorm2 (c • u) = c * supNorm2 u := by
  simp only [supNorm2, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

private lemma abs_supNorm2_sub_le_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |supNorm2 u - supNorm2 v| ≤ ‖u - v‖ := by
  have h1 : ∀ a b : EuclideanSpace ℝ (Fin 2), supNorm2 a - supNorm2 b ≤ ‖a - b‖ := fun a b ↦ by
    have hc : ∀ i : Fin 2, |a i| ≤ supNorm2 b + ‖a - b‖ := fun i ↦ by
      have ha := abs_sub_abs_le_abs_sub (a i) (b i)
      have hb : |a i - b i| ≤ ‖a - b‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) i
      have hm : |b i| ≤ supNorm2 b := by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      linarith
    have : supNorm2 a ≤ supNorm2 b + ‖a - b‖ := max_le (hc 0) (hc 1)
    linarith
  rw [abs_le]; exact ⟨by linarith [h1 v u, norm_sub_rev v u], h1 u v⟩

private noncomputable def stdSquareToDisc (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if u = 0 then 0 else (supNorm2 u / ‖u‖) • u

private noncomputable def stdDiscToSquare (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then 0 else (‖v‖ / supNorm2 v) • v

private lemma stdSquareToDisc_of_ne {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    stdSquareToDisc u = (supNorm2 u / ‖u‖) • u := by simp [stdSquareToDisc, hu]

private lemma stdDiscToSquare_of_ne {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    stdDiscToSquare v = (‖v‖ / supNorm2 v) • v := by simp [stdDiscToSquare, hv]

private lemma norm_stdSquareToDisc (u : EuclideanSpace ℝ (Fin 2)) :
    ‖stdSquareToDisc u‖ = supNorm2 u := by
  by_cases hu : u = 0
  · subst hu; simp [stdSquareToDisc, supNorm2]
  · rw [stdSquareToDisc_of_ne hu, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (supNorm2_pos_of_ne_zero hu) (norm_pos_iff.mpr hu)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

private lemma supNorm2_stdDiscToSquare (v : EuclideanSpace ℝ (Fin 2)) :
    supNorm2 (stdDiscToSquare v) = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [stdDiscToSquare, supNorm2]
  · have hM : 0 < supNorm2 v := supNorm2_pos_of_ne_zero hv
    rw [stdDiscToSquare_of_ne hv, supNorm2_smul (div_nonneg (norm_nonneg v) hM.le),
      div_mul_cancel₀ _ hM.ne']

private lemma stdDiscToSquare_stdSquareToDisc (u : EuclideanSpace ℝ (Fin 2)) :
    stdDiscToSquare (stdSquareToDisc u) = u := by
  by_cases hu : u = 0
  · subst hu; simp [stdSquareToDisc, stdDiscToSquare]
  · set v := stdSquareToDisc u
    have hM := supNorm2_pos_of_ne_zero hu; have hr := norm_pos_iff.mpr hu
    have hv_norm : ‖v‖ = supNorm2 u := norm_stdSquareToDisc u
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hM.ne')
    have hMv : supNorm2 v = supNorm2 u / ‖u‖ * supNorm2 u := by
      rw [show v = (supNorm2 u / ‖u‖) • u from stdSquareToDisc_of_ne hu]
      exact supNorm2_smul (div_nonneg hM.le hr.le) u
    rw [stdDiscToSquare_of_ne hv_ne, hv_norm, hMv,
      show v = (supNorm2 u / ‖u‖) • u from stdSquareToDisc_of_ne hu, smul_smul,
      show supNorm2 u / (supNorm2 u / ‖u‖ * supNorm2 u) * (supNorm2 u / ‖u‖) = 1 by
        field_simp [hM.ne', hr.ne'], one_smul]

private lemma stdSquareToDisc_stdDiscToSquare (v : EuclideanSpace ℝ (Fin 2)) :
    stdSquareToDisc (stdDiscToSquare v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [stdSquareToDisc, stdDiscToSquare]
  · set u := stdDiscToSquare v
    have hM := supNorm2_pos_of_ne_zero hv; have hr := norm_pos_iff.mpr hv
    have hu_M : supNorm2 u = ‖v‖ := supNorm2_stdDiscToSquare v
    have hu_ne : u ≠ 0 := fun h0 ↦ hr.ne' (by rw [← hu_M, h0]; simp [supNorm2])
    have hru : ‖u‖ = ‖v‖ / supNorm2 v * ‖v‖ := by
      rw [show u = (‖v‖ / supNorm2 v) • v from stdDiscToSquare_of_ne hv, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hr hM)]
    rw [stdSquareToDisc_of_ne hu_ne, hu_M, hru,
      show u = (‖v‖ / supNorm2 v) • v from stdDiscToSquare_of_ne hv, smul_smul,
      show ‖v‖ / (‖v‖ / supNorm2 v * ‖v‖) * (‖v‖ / supNorm2 v) = 1 by
        field_simp [hM.ne', hr.ne'], one_smul]

private lemma norm_stdSquareToDisc_sub_le (u w : EuclideanSpace ℝ (Fin 2)) :
    ‖stdSquareToDisc u - stdSquareToDisc w‖ ≤ 3 * ‖u - w‖ := by
  have hstep : ∀ p q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ ‖p‖ →
      ‖stdSquareToDisc p - stdSquareToDisc q‖ ≤ 3 * ‖p - q‖ := by
    intro p q hqp
    by_cases hq : q = 0
    · subst hq; rw [show stdSquareToDisc 0 = 0 by simp [stdSquareToDisc], sub_zero, sub_zero,
        norm_stdSquareToDisc]; linarith [supNorm2_le_norm p, norm_nonneg p]
    · have hp : p ≠ 0 := fun h0 ↦ hq (norm_eq_zero.mp
        (le_antisymm (by simpa [h0] using hqp) (norm_nonneg q)))
      set a := supNorm2 p; set b := supNorm2 q; set r := ‖p‖; set s := ‖q‖
      have hr := norm_pos_iff.mpr hp; have hs := norm_pos_iff.mpr hq
      rw [show stdSquareToDisc p - stdSquareToDisc q = (a / r) • (p - q) + (a / r - b / s) • q by
        rw [stdSquareToDisc_of_ne hp, stdSquareToDisc_of_ne hq, smul_sub, sub_smul]; abel]
      have h1 : ‖(a / r) • (p - q)‖ ≤ ‖p - q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (supNorm2_nonneg p) hr.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hr).mpr (supNorm2_le_norm p))
      have h2 : ‖(a / r - b / s) • q‖ ≤ 2 * ‖p - q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hr' : r ≠ 0 := hr.ne'; have hs' : s ≠ 0 := hs.ne'
        have hval : (a / r - b / s) * s = ((a - b) * s + b * (s - r)) / r := by
          field_simp [hr', hs']; ring
        have heq : |a / r - b / s| * s = |(a - b) * s + b * (s - r)| / r := by
          have := congrArg abs hval; rwa [abs_mul, abs_div, abs_of_pos hs, abs_of_pos hr] at this
        rw [heq, div_le_iff₀ hr]
        have hab := abs_supNorm2_sub_le_norm p q
        have hsr : |s - r| ≤ ‖p - q‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le p q
        calc |(a - b) * s + b * (s - r)| ≤ |(a - b) * s| + |b * (s - r)| := abs_add_le _ _
          _ = |a - b| * s + b * |s - r| := by
              rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg (supNorm2_nonneg q)]
          _ ≤ ‖p - q‖ * r + r * ‖p - q‖ :=
              add_le_add (mul_le_mul hab hqp hs.le (norm_nonneg _))
                (mul_le_mul ((supNorm2_le_norm q).trans hqp) hsr (abs_nonneg _) hr.le)
          _ = 2 * ‖p - q‖ * r := by ring
      linarith [norm_add_le ((a / r) • (p - q)) ((a / r - b / s) • q)]
  rcases le_total ‖w‖ ‖u‖ with hwu | huw
  · exact hstep u w hwu
  · rw [norm_sub_rev, norm_sub_rev u w]; exact hstep w u huw

private lemma norm_stdDiscToSquare_sub_le (v z : EuclideanSpace ℝ (Fin 2)) :
    ‖stdDiscToSquare v - stdDiscToSquare z‖ ≤ 5 * ‖v - z‖ := by
  have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hstep : ∀ p q : EuclideanSpace ℝ (Fin 2), supNorm2 q ≤ supNorm2 p →
      ‖stdDiscToSquare p - stdDiscToSquare q‖ ≤ 5 * ‖p - q‖ := by
    intro p q hqp
    by_cases hq : q = 0
    · subst hq; rw [show stdDiscToSquare 0 = 0 by simp [stdDiscToSquare], sub_zero, sub_zero]
      by_cases hp : p = 0
      · subst hp; simp [stdDiscToSquare]
      · have hMp := supNorm2_pos_of_ne_zero hp
        rw [stdDiscToSquare_of_ne hp, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg p) hMp.le)]
        have : ‖p‖ / supNorm2 p ≤ Real.sqrt 2 :=
          (div_le_iff₀ hMp).mpr (norm_le_sqrt_two_mul_supNorm2 p)
        nlinarith [norm_nonneg p, Real.sqrt_nonneg 2]
    · have hMq := supNorm2_pos_of_ne_zero hq; have hMp := hMq.trans_le hqp
      have hp : p ≠ 0 := fun h0 ↦ hMp.ne' (by simp [h0, supNorm2])
      set a := supNorm2 p; set b := supNorm2 q; set r := ‖p‖; set s := ‖q‖
      rw [show stdDiscToSquare p - stdDiscToSquare q = (r / a) • (p - q) + (r / a - s / b) • q by
        rw [stdDiscToSquare_of_ne hp, stdDiscToSquare_of_ne hq, smul_sub, sub_smul]; abel]
      have hra : r / a ≤ Real.sqrt 2 := (div_le_iff₀ hMp).mpr (norm_le_sqrt_two_mul_supNorm2 p)
      have hsb : s / b ≤ Real.sqrt 2 := (div_le_iff₀ hMq).mpr (norm_le_sqrt_two_mul_supNorm2 q)
      have hsa : s ≤ Real.sqrt 2 * a := (norm_le_sqrt_two_mul_supNorm2 q).trans
        (mul_le_mul_of_nonneg_left hqp (Real.sqrt_nonneg 2))
      have h1 : ‖(r / a) • (p - q)‖ ≤ Real.sqrt 2 * ‖p - q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg p) hMp.le)]
        exact mul_le_mul_of_nonneg_right hra (norm_nonneg _)
      have h2 : ‖(r / a - s / b) • q‖ ≤ (2 + Real.sqrt 2) * ‖p - q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hval : (r / a - s / b) * s = (((r - s) * b + s * (b - a)) / a) * (s / b) := by
          field_simp [hMp.ne', hMq.ne']; ring
        have heq : |r / a - s / b| * s = (|(r - s) * b + s * (b - a)| / a) * (s / b) := by
          have := congrArg abs hval
          rwa [abs_mul, abs_mul, abs_div, abs_of_nonneg (norm_nonneg q), abs_of_pos hMp,
            abs_of_nonneg (div_nonneg (norm_nonneg q) hMq.le)] at this
        rw [heq]
        have hrs := abs_norm_sub_norm_le p q
        have hba : |b - a| ≤ ‖p - q‖ := by rw [abs_sub_comm]; exact abs_supNorm2_sub_le_norm p q
        have hnum : |(r - s) * b + s * (b - a)| / a ≤ (1 + Real.sqrt 2) * ‖p - q‖ := by
          rw [div_le_iff₀ hMp]
          calc |(r - s) * b + s * (b - a)| ≤ |(r - s) * b| + |s * (b - a)| := abs_add_le _ _
            _ = |r - s| * b + s * |b - a| := by
                rw [abs_mul, abs_mul, abs_of_pos hMq, abs_of_nonneg (norm_nonneg q)]
            _ ≤ ‖p - q‖ * a + (Real.sqrt 2 * a) * ‖p - q‖ :=
                add_le_add (mul_le_mul hrs hqp hMq.le (norm_nonneg _))
                  (mul_le_mul hsa hba (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hMp.le))
            _ = (1 + Real.sqrt 2) * ‖p - q‖ * a := by ring
        calc (|(r - s) * b + s * (b - a)| / a) * (s / b)
            ≤ ((1 + Real.sqrt 2) * ‖p - q‖) * Real.sqrt 2 :=
              mul_le_mul hnum hsb (div_nonneg (norm_nonneg q) hMq.le)
                (mul_nonneg (by positivity) (norm_nonneg _))
          _ = (Real.sqrt 2 + Real.sqrt 2 ^ 2) * ‖p - q‖ := by ring
          _ = (2 + Real.sqrt 2) * ‖p - q‖ := by rw [Real.sq_sqrt two_pos.le]; ring
      nlinarith [norm_add_le ((r / a) • (p - q)) ((r / a - s / b) • q), norm_nonneg (p - q)]
  rcases le_total (supNorm2 z) (supNorm2 v) with hzv | hvz
  · exact hstep v z hzv
  · rw [norm_sub_rev, norm_sub_rev v z]; exact hstep z v hvz

private noncomputable def stdHemiMap (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  if v = 0 then WithLp.toLp 2 ![0, 0, 1]
  else WithLp.toLp 2
    ![v 0 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2),
      v 1 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2),
      Real.cos (Real.pi * ‖v‖ / 2)]

private lemma stdHemiMap_of_ne {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    stdHemiMap v = WithLp.toLp 2
      ![v 0 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2),
        v 1 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2),
        Real.cos (Real.pi * ‖v‖ / 2)] := by simp [stdHemiMap, hv]

private noncomputable def stdHemiInv (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, y 1]
  if w = 0 then 0 else (2 * Real.arccos (y 2) / (Real.pi * ‖w‖)) • w

private lemma stdHemiInv_of_eq_zero {y : EuclideanSpace ℝ (Fin 3)}
    (hw : (WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2)) = 0) :
    stdHemiInv y = 0 := by simp [stdHemiInv, hw]

private lemma stdHemiInv_of_ne {y : EuclideanSpace ℝ (Fin 3)}
    (hw : (WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    stdHemiInv y =
      (2 * Real.arccos (y 2) /
          (Real.pi * ‖(WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2))‖)) •
        (WithLp.toLp 2 ![y 0, y 1] : EuclideanSpace ℝ (Fin 2)) := by
  dsimp only [stdHemiInv]; simp [hw]

private lemma stdHemiMap_comp_stdSquareToDisc (u : EuclideanSpace ℝ (Fin 2)) :
    stdHemiMap (stdSquareToDisc u) = stdZorichBaseFun u := by
  by_cases hu : u = 0
  · subst hu; simp [stdHemiMap, stdSquareToDisc, stdZorichBaseFun]
  · set v := stdSquareToDisc u
    have hM := supNorm2_pos_of_ne_zero hu; have hr := norm_pos_iff.mpr hu
    have hv_norm : ‖v‖ = supNorm2 u := norm_stdSquareToDisc u
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hM.ne')
    have hv_eq : v = (supNorm2 u / ‖u‖) • u := stdSquareToDisc_of_ne hu
    have hbase : stdZorichBaseFun u = WithLp.toLp 2
        ![u 0 * Real.sin (Real.pi * supNorm2 u / 2) / ‖u‖,
          u 1 * Real.sin (Real.pi * supNorm2 u / 2) / ‖u‖,
          Real.cos (Real.pi * supNorm2 u / 2)] := by simp [stdZorichBaseFun, hu, supNorm2]
    rw [stdHemiMap_of_ne hv_ne, hbase]
    ext j; fin_cases j
    · change v 0 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2) =
        u 0 * Real.sin (Real.pi * supNorm2 u / 2) / ‖u‖
      rw [hv_norm, hv_eq, PiLp.smul_apply, smul_eq_mul]
      set s := Real.sin (Real.pi * supNorm2 u / 2); field_simp [hM.ne', hr.ne']
    · change v 1 / ‖v‖ * Real.sin (Real.pi * ‖v‖ / 2) =
        u 1 * Real.sin (Real.pi * supNorm2 u / 2) / ‖u‖
      rw [hv_norm, hv_eq, PiLp.smul_apply, smul_eq_mul]
      set s := Real.sin (Real.pi * supNorm2 u / 2); field_simp [hM.ne', hr.ne']
    · change Real.cos (Real.pi * ‖v‖ / 2) = Real.cos (Real.pi * supNorm2 u / 2); rw [hv_norm]

private lemma stdHemiMap_mem_upperHemisphere {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    stdHemiMap v ∈ upperHemisphere := by
  rw [mem_closedBall_zero_iff] at hv
  by_cases hv0 : v = 0
  · subst hv0; refine ⟨?_, by simp [stdHemiMap]⟩
    have hsq : ‖stdHemiMap 0‖ ^ 2 = 1 := by rw [norm_sq_fin3]; simp [stdHemiMap]
    nlinarith [norm_nonneg (stdHemiMap 0)]
  · have hr := norm_pos_iff.mpr hv0
    refine ⟨?_, ?_⟩
    · have hsq : ‖stdHemiMap v‖ ^ 2 = 1 := by
        rw [norm_sq_fin3, stdHemiMap_of_ne hv0]
        set s := Real.sin (Real.pi * ‖v‖ / 2)
        change (v 0 / ‖v‖ * s) ^ 2 + (v 1 / ‖v‖ * s) ^ 2 + Real.cos (Real.pi * ‖v‖ / 2) ^ 2 = 1
        have hvn : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_fin2 v).symm
        have htrig : s ^ 2 + Real.cos (Real.pi * ‖v‖ / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (Real.pi * ‖v‖ / 2)
        have h1 : (v 0 / ‖v‖ * s) ^ 2 + (v 1 / ‖v‖ * s) ^ 2 = s ^ 2 := by
          field_simp [hr.ne']; linear_combination s ^ 2 * hvn
        linarith
      nlinarith [norm_nonneg (stdHemiMap v)]
    · rw [stdHemiMap_of_ne hv0]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma stdHemiMap_third_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (stdHemiMap v) 2 = 0 ↔ ‖v‖ = 1 := by
  rw [mem_closedBall_zero_iff] at hv
  by_cases hv0 : v = 0
  · subst hv0; simp [stdHemiMap]
  · rw [stdHemiMap_of_ne hv0]
    change Real.cos (Real.pi * ‖v‖ / 2) = 0 ↔ ‖v‖ = 1
    refine ⟨fun hcos ↦ ?_, fun h1 ↦ by rw [h1, mul_one, Real.cos_pi_div_two]⟩
    rcases hv.eq_or_lt with h1 | hlt
    · exact h1
    · exfalso
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, norm_nonneg v], by nlinarith [Real.pi_pos]⟩).ne' hcos

private lemma stdHemiMap_bijOn :
    Set.BijOn stdHemiMap (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) upperHemisphere := by
  refine ⟨fun v hv ↦ stdHemiMap_mem_upperHemisphere hv, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have hinv : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        stdHemiInv (stdHemiMap v) = v := by
      intro v hv; rw [mem_closedBall_zero_iff] at hv
      by_cases hv0 : v = 0
      · subst hv0; exact stdHemiInv_of_eq_zero (by ext j; fin_cases j <;> simp [stdHemiMap])
      · have hr := norm_pos_iff.mpr hv0; set t := Real.pi * ‖v‖ / 2
        have ht_pos : 0 < t := by positivity
        have ht_le : t ≤ Real.pi / 2 := show Real.pi * ‖v‖ / 2 ≤ Real.pi / 2 by
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin t :=
          Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
        set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(stdHemiMap v) 0, (stdHemiMap v) 1]
        have hw_eq : w = (Real.sin t / ‖v‖) • v := by
          ext j; fin_cases j <;>
            (change (stdHemiMap v) _ = _; rw [stdHemiMap_of_ne hv0]; simp [t]; ring)
        have hw_norm : ‖w‖ = Real.sin t := by
          rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsin_pos hr),
            div_mul_cancel₀ _ hr.ne']
        have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm ▸ hsin_pos.ne')
        have hy2 : (stdHemiMap v) 2 = Real.cos t := by rw [stdHemiMap_of_ne hv0]; rfl
        rw [stdHemiInv_of_ne hw_ne, hy2, Real.arccos_cos ht_pos.le (by linarith [Real.pi_pos])]
        change (2 * t / (Real.pi * ‖w‖)) • w = v
        rw [hw_norm, hw_eq, smul_smul, show 2 * t / (Real.pi * Real.sin t) * (Real.sin t / ‖v‖) = 1
          by rw [show 2 * t = Real.pi * ‖v‖ by simp only [t]; ring]
             field_simp [Real.pi_pos.ne', hsin_pos.ne', hr.ne'], one_smul]
    rw [← hinv v₁ hv₁, ← hinv v₂ hv₂, heq]
  · intro y ⟨hny, hy2⟩
    set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, y 1]
    have hw_sq : ‖w‖ ^ 2 + y 2 ^ 2 = 1 := by
      have := norm_sq_fin3 y; rw [hny, one_pow] at this
      rw [norm_sq_fin2]; change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1; linarith
    have hy2_le : y 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    refine ⟨stdHemiInv y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      by_cases hw0 : w = 0
      · rw [stdHemiInv_of_eq_zero hw0, norm_zero]; exact zero_le_one
      · have hnw := norm_pos_iff.mpr hw0
        have harc_nn : 0 ≤ Real.arccos (y 2) := Real.arccos_nonneg (y 2)
        have harc_le : Real.arccos (y 2) ≤ Real.pi / 2 :=
          Real.arccos_zero ▸ Real.arccos_le_arccos hy2
        rw [stdHemiInv_of_ne hw0]
        change ‖(2 * Real.arccos (y 2) / (Real.pi * ‖w‖)) • w‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg Real.pi_pos.le hnw.le)),
          show 2 * Real.arccos (y 2) / (Real.pi * ‖w‖) * ‖w‖ =
            2 * Real.arccos (y 2) / Real.pi by field_simp [hnw.ne'], div_le_one Real.pi_pos]
        linarith
    · by_cases hw0 : w = 0
      · have hy0 : y 0 = 0 := by
          simpa [w] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw0
        have hy1 : y 1 = 0 := by
          simpa [w] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw0
        have hy2_eq : y 2 = 1 := by
          rw [hw0, norm_zero, zero_pow two_ne_zero, zero_add] at hw_sq; nlinarith
        rw [stdHemiInv_of_eq_zero hw0, show stdHemiMap 0 = WithLp.toLp 2 ![0, 0, 1] by
          simp [stdHemiMap]]
        ext j; fin_cases j <;> simp [hy0, hy1, hy2_eq]
      · have hnw := norm_pos_iff.mpr hw0
        have harc_pos : 0 < Real.arccos (y 2) :=
          Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) (by nlinarith) le_rfl
        set v := stdHemiInv y
        have hv_eq : v = (2 * Real.arccos (y 2) / (Real.pi * ‖w‖)) • w := stdHemiInv_of_ne hw0
        have hv_norm : ‖v‖ = 2 * Real.arccos (y 2) / Real.pi := by
          rw [hv_eq, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (by positivity) (mul_pos Real.pi_pos hnw))]; field_simp [hnw.ne']
        have hv_ne : v ≠ 0 :=
          norm_ne_zero_iff.mp (hv_norm ▸ (div_pos (by positivity) Real.pi_pos).ne')
        have hangle : Real.pi * ‖v‖ / 2 = Real.arccos (y 2) := by
          rw [hv_norm]; field_simp [Real.pi_pos.ne']
        have hsin_eq : Real.sin (Real.arccos (y 2)) = ‖w‖ := by
          rw [Real.sin_arccos, show 1 - y 2 ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq hnw.le]
        rw [stdHemiMap_of_ne hv_ne, hangle, hsin_eq, Real.cos_arccos (by linarith) hy2_le]
        ext j; fin_cases j
        · change v 0 / ‖v‖ * ‖w‖ = y 0
          rw [hv_norm, hv_eq, PiLp.smul_apply, smul_eq_mul]; change _ = y 0
          field_simp [Real.pi_pos.ne', harc_pos.ne', hnw.ne']; rfl
        · change v 1 / ‖v‖ * ‖w‖ = y 1
          rw [hv_norm, hv_eq, PiLp.smul_apply, smul_eq_mul]; change _ = y 1
          field_simp [Real.pi_pos.ne', harc_pos.ne', hnw.ne']; rfl
        · rfl

private lemma stdHemiMap_biLipschitz {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖v - w‖ ≤ ‖stdHemiMap v - stdHemiMap w‖ ∧
      ‖stdHemiMap v - stdHemiMap w‖ ≤ (Real.pi / 2) * ‖v - w‖ := by
  have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hHv : ‖stdHemiMap v‖ = 1 := (stdHemiMap_mem_upperHemisphere hv).1
  have hHw : ‖stdHemiMap w‖ = 1 := (stdHemiMap_mem_upperHemisphere hw).1
  have hsq_sin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t ^ 2 ≤ 4 * Real.sin (Real.pi * t / 4) ^ 2 ∧
        4 * Real.sin (Real.pi * t / 4) ^ 2 ≤ (Real.pi / 2) ^ 2 * t ^ 2 := fun t ht0 ht1 ↦ by
    have hx0 : 0 ≤ Real.pi * t / 4 := by positivity
    have hlo : t / 2 ≤ Real.sin (Real.pi * t / 4) := by
      have := Real.mul_le_sin hx0 (by nlinarith [Real.pi_pos])
      linarith [show 2 / Real.pi * (Real.pi * t / 4) = t / 2 by field_simp [Real.pi_pos.ne']; ring]
    have hhi := Real.sin_le hx0
    exact ⟨by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t / 2) hlo 2],
      by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ Real.sin (Real.pi * t / 4)) hhi 2]⟩
  have hsin_half : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      r ≤ Real.sin (Real.pi * r / 2) ∧ Real.sin (Real.pi * r / 2) ≤ (Real.pi / 2) * r :=
    fun r hr0 hr1 ↦ by
      have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * r / 2) (by nlinarith [Real.pi_pos])
      have h2 := Real.sin_le (by positivity : 0 ≤ Real.pi * r / 2)
      have hcalc : 2 / Real.pi * (Real.pi * r / 2) = r := by field_simp [Real.pi_pos.ne']
      exact ⟨by linarith, by linarith⟩
  have hzero_case : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ‖z‖ ≤ ‖stdHemiMap z - stdHemiMap 0‖ ∧
        ‖stdHemiMap z - stdHemiMap 0‖ ≤ (Real.pi / 2) * ‖z‖ := by
    intro z hz
    have hHz := (stdHemiMap_mem_upperHemisphere hz).1
    have hH0 : stdHemiMap 0 = WithLp.toLp 2 ![0, 0, 1] := by simp [stdHemiMap]
    have hcos_eq : (stdHemiMap z) 2 = Real.cos (Real.pi * ‖z‖ / 2) := by
      by_cases hz0 : z = 0
      · subst hz0; simp [hH0]
      · rw [stdHemiMap_of_ne hz0]; rfl
    have hsq : ‖stdHemiMap z - stdHemiMap 0‖ ^ 2 = 4 * Real.sin (Real.pi * ‖z‖ / 4) ^ 2 := by
      have hH0n := (stdHemiMap_mem_upperHemisphere (mem_closedBall_self zero_le_one)).1
      rw [norm_sub_sq_real, hHz, hH0n, real_inner_fin3, hH0]
      change 1 ^ 2 - 2 * ((stdHemiMap z) 0 * 0 + (stdHemiMap z) 1 * 0 + (stdHemiMap z) 2 * 1) +
        1 ^ 2 = _
      rw [mul_zero, mul_zero, mul_one, zero_add, zero_add, hcos_eq]
      have h2 := Real.cos_two_mul' (Real.pi * ‖z‖ / 4)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * ‖z‖ / 4)
      rw [show 2 * (Real.pi * ‖z‖ / 4) = Real.pi * ‖z‖ / 2 by ring] at h2; linarith
    obtain ⟨hb1, hb2⟩ := hsq_sin ‖z‖ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)
    rw [← hsq] at hb1 hb2
    exact ⟨(sq_le_sq₀ (norm_nonneg z) (norm_nonneg _)).mp hb1,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rwa [mul_pow])⟩
  by_cases hw0 : w = 0
  · subst hw0; simpa using hzero_case v hv
  by_cases hv0 : v = 0
  · subst hv0; simpa [norm_sub_rev] using hzero_case w hw
  set a := ‖v‖; set b := ‖w‖; set α := Real.pi * a / 2; set β := Real.pi * b / 2
  have ha := norm_pos_iff.mpr hv0; have hb := norm_pos_iff.mpr hw0
  have ha' : a ≠ 0 := ha.ne'; have hb' : b ≠ 0 := hb.ne'
  set c := @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w / (a * b)
  have h1c_nn : 0 ≤ 1 - c :=
    sub_nonneg.mpr ((div_le_one (mul_pos ha hb)).mpr (real_inner_le_norm v w))
  have hinner_H : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (stdHemiMap v) (stdHemiMap w) =
      c * Real.sin α * Real.sin β + Real.cos α * Real.cos β := by
    rw [real_inner_fin3, stdHemiMap_of_ne hv0, stdHemiMap_of_ne hw0]
    change (v 0 / a * Real.sin α) * (w 0 / b * Real.sin β) +
        (v 1 / a * Real.sin α) * (w 1 / b * Real.sin β) + Real.cos α * Real.cos β = _
    simp only [c, real_inner_fin2]; field_simp [ha', hb']
  have hnorm_H_sq : ‖stdHemiMap v - stdHemiMap w‖ ^ 2 =
      4 * Real.sin ((α - β) / 2) ^ 2 + 2 * Real.sin α * Real.sin β * (1 - c) := by
    rw [norm_sub_sq_real, hHv, hHw, hinner_H]
    have hcos_sub := Real.cos_sub α β
    have h2 := Real.cos_two_mul' ((α - β) / 2)
    have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h2; linarith
  have hnorm_vw_sq : ‖v - w‖ ^ 2 = (a - b) ^ 2 + 2 * a * b * (1 - c) := by
    rw [norm_sub_sq_real, show @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w = c * (a * b) by
      simp only [c]; field_simp [ha', hb']]; ring
  have hterm1 : (a - b) ^ 2 ≤ 4 * Real.sin ((α - β) / 2) ^ 2 ∧
      4 * Real.sin ((α - β) / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 * (a - b) ^ 2 := by
    obtain ⟨t1, t2⟩ := hsq_sin |a - b| (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hsin_eq : Real.sin ((α - β) / 2) ^ 2 = Real.sin (Real.pi * |a - b| / 4) ^ 2 := by
      rcases le_total b a with hba | hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; congr 2; simp only [α, β]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr hab),
          show (α - β) / 2 = -(Real.pi * -(a - b) / 4) by simp only [α, β]; ring,
          Real.sin_neg, neg_sq]
    rw [hsin_eq, ← sq_abs (a - b)]; exact ⟨t1, t2⟩
  obtain ⟨hsa_lo, hsa_hi⟩ := hsin_half a ha.le hv_le
  obtain ⟨hsb_lo, hsb_hi⟩ := hsin_half b hb.le hw_le
  have hprod_lo : a * b ≤ Real.sin α * Real.sin β :=
    mul_le_mul hsa_lo hsb_lo hb.le (ha.le.trans hsa_lo)
  have hprod_hi : Real.sin α * Real.sin β ≤ (Real.pi / 2) ^ 2 * (a * b) := by
    have := mul_le_mul hsa_hi hsb_hi (hb.le.trans hsb_lo) (by positivity)
    linarith [show (Real.pi / 2 * a) * (Real.pi / 2 * b) = (Real.pi / 2) ^ 2 * (a * b) by ring]
  have hsq_lo : ‖v - w‖ ^ 2 ≤ ‖stdHemiMap v - stdHemiMap w‖ ^ 2 := by
    rw [hnorm_vw_sq, hnorm_H_sq]; nlinarith [hterm1.1]
  have hsq_hi : ‖stdHemiMap v - stdHemiMap w‖ ^ 2 ≤ ((Real.pi / 2) * ‖v - w‖) ^ 2 := by
    rw [mul_pow, hnorm_vw_sq, hnorm_H_sq]; nlinarith [hterm1.2]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lo,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_hi⟩

private lemma stdZorichBaseFun_orient_of_sector {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ interior zorichSquare) (a b : ℝ) (hlin_pos : 0 < a * u 0 + b * u 1)
    (heq : ∀ᶠ w in 𝓝 u, max |w 0| |w 1| = a * w 0 + b * w 1) :
    0 ≤ det3 (fderiv ℝ stdZorichBaseFun u (EuclideanSpace.single 0 1))
      (fderiv ℝ stdZorichBaseFun u (EuclideanSpace.single 1 1)) (stdZorichBaseFun u) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := a • p₀ + b • p₁
  have hm_u : max |u 0| |u 1| = m u := heq.self_of_nhds
  have hu_ne : u ≠ 0 := fun h0 ↦ hlin_pos.ne' (by simp [h0])
  have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hmu_lt : m u < 1 := by
    rw [interior_zorichSquare] at hu; rw [← hm_u]
    exact max_lt (abs_lt.mpr hu.1) (abs_lt.mpr hu.2)
  set k : ℝ := Real.pi / 2
  let S_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sin (k * m w)
  let C_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.cos (k * m w)
  let r_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (w 0 * w 0 + w 1 * w 1)
  have hr_eq : ∀ w : EuclideanSpace ℝ (Fin 2), r_fn w = ‖w‖ := fun w ↦ by
    simp only [r_fn, ← sq, ← norm_sq_fin2, Real.sqrt_sq (norm_nonneg w)]
  have hkm_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ k * m w) (k • m) u :=
    (k • m).hasFDerivAt
  have hS_fd : HasFDerivAt S_fn (Real.cos (k * m u) • (k • m)) u := hkm_fd.sin
  have hC_fd : HasFDerivAt C_fn (-(Real.sin (k * m u)) • (k • m)) u := hkm_fd.cos
  have hsq_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 0 + w 1 * w 1)
      ((u 0 • p₀ + u 0 • p₀) + (u 1 • p₁ + u 1 • p₁)) u :=
    (p₀.hasFDerivAt.mul p₀.hasFDerivAt).add (p₁.hasFDerivAt.mul p₁.hasFDerivAt)
  have hr_sq_ne : u 0 * u 0 + u 1 * u 1 ≠ 0 := by rw [← sq, ← sq, ← norm_sq_fin2]; positivity
  let dr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / (2 * r_fn u)) • ((u 0 • p₀ + u 0 • p₀) + (u 1 • p₁ + u 1 • p₁))
  have hr_fd : HasFDerivAt r_fn dr u :=
    (Real.hasDerivAt_sqrt hr_sq_ne).comp_hasFDerivAt u hsq_fd
  have hinv_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (r_fn w)⁻¹)
      ((-(r_fn u ^ 2)⁻¹) • dr) u :=
    (hasDerivAt_inv (hr_eq u ▸ hr_pos.ne')).comp_hasFDerivAt u hr_fd
  let f_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ S_fn w * (r_fn w)⁻¹
  let df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    S_fn u • ((-(r_fn u ^ 2)⁻¹) • dr) + (r_fn u)⁻¹ • (Real.cos (k * m u) • (k • m))
  have hf_fd : HasFDerivAt f_fn df u := hS_fd.mul hinv_fd
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun w ↦ (w 0 * f_fn w) • e₀ + (w 1 * f_fn w) • e₁ + C_fn w • e₂
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (u 0 • df + f_fn u • p₀).smulRight e₀ + (u 1 • df + f_fn u • p₁).smulRight e₁ +
      (-(Real.sin (k * m u)) • (k • m)).smulRight e₂
  have hG_fd : HasFDerivAt G L u :=
    (((p₀.hasFDerivAt.mul hf_fd).smul_const e₀).add
      ((p₁.hasFDerivAt.mul hf_fd).smul_const e₁)).add (hC_fd.smul_const e₂)
  have hG_ev : stdZorichBaseFun =ᶠ[𝓝 u] G := by
    filter_upwards [heq, (isOpen_lt continuous_const m.continuous).mem_nhds hlin_pos] with w hwm hmw
    have hw_ne : w ≠ 0 := fun h0 ↦ hmw.ne' (by simp [h0, m, p₀, p₁])
    have hbase : stdZorichBaseFun w = WithLp.toLp 2
        ![w 0 * Real.sin (Real.pi * max |w 0| |w 1| / 2) / ‖w‖,
          w 1 * Real.sin (Real.pi * max |w 0| |w 1| / 2) / ‖w‖,
          Real.cos (Real.pi * max |w 0| |w 1| / 2)] := by simp [stdZorichBaseFun, hw_ne]
    rw [hbase]
    have harg : Real.pi * (a * w 0 + b * w 1) / 2 = Real.pi / 2 * (a * w 0 + b * w 1) := by ring
    ext j; fin_cases j
    · simp only [G, e₀, e₁, e₂, f_fn, S_fn, hr_eq, hwm, k, m, p₀, p₁]; simp [harg, div_eq_mul_inv,
        mul_assoc]
    · simp only [G, e₀, e₁, e₂, f_fn, S_fn, hr_eq, hwm, k, m, p₀, p₁]; simp [harg, div_eq_mul_inv,
        mul_assoc]
    · simp only [G, e₀, e₁, e₂, C_fn, hwm, k, m, p₀, p₁]; simp [harg]
  rw [(hG_fd.congr_of_eventuallyEq hG_ev).fderiv, hG_ev.self_of_nhds]
  set x := u 0; set y := u 1; set r := ‖u‖
  set S := Real.sin (k * m u); set C := Real.cos (k * m u)
  have hru : r_fn u = r := hr_eq u
  have hfu : f_fn u = S / r := by simp [f_fn, hru, S_fn, S, div_eq_mul_inv]
  have hr' : r ≠ 0 := hr_pos.ne'
  have hfx : df (EuclideanSpace.single 0 1) = (k * a * C * r - S * (x / r)) / r ^ 2 := by
    have h1 : df (EuclideanSpace.single 0 1) =
        S * (-(r ^ 2)⁻¹ * ((1 / (2 * r)) * (x + x))) + r⁻¹ * (C * (k * a)) := by
      simp [df, dr, hru, S_fn, S, C, m, p₀, p₁, x]; ring
    rw [h1]; field_simp [hr']; ring
  have hfy : df (EuclideanSpace.single 1 1) = (k * b * C * r - S * (y / r)) / r ^ 2 := by
    have h1 : df (EuclideanSpace.single 1 1) =
        S * (-(r ^ 2)⁻¹ * ((1 / (2 * r)) * (y + y))) + r⁻¹ * (C * (k * b)) := by
      simp [df, dr, hru, S_fn, S, C, m, p₀, p₁, y]; ring
    rw [h1]; field_simp [hr']; ring
  have hL0 : ∀ j : Fin 3, L (EuclideanSpace.single 0 1) j =
      if j = 0 then x * df (EuclideanSpace.single 0 1) + S / r
      else if j = 1 then y * df (EuclideanSpace.single 0 1) else -(k * a * S) := fun j ↦ by
    fin_cases j <;> simp [L, e₀, e₁, e₂, hfu, m, p₀, p₁, x, y, S]; ring
  have hL1 : ∀ j : Fin 3, L (EuclideanSpace.single 1 1) j =
      if j = 0 then x * df (EuclideanSpace.single 1 1)
      else if j = 1 then y * df (EuclideanSpace.single 1 1) + S / r else -(k * b * S) := fun j ↦ by
    fin_cases j <;> simp [L, e₀, e₁, e₂, hfu, m, p₀, p₁, x, y, S]; ring
  have hdet_eq : det3 (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) (G u) =
      k * m u * S / r ^ 2 := by
    rw [det3_def, hL0 0, hL0 1, hL0 2, hL1 0, hL1 1, hL1 2,
      show (G u) 0 = x * (S / r) by simp [G, e₀, e₁, e₂, hfu, x],
      show (G u) 1 = y * (S / r) by simp [G, e₀, e₁, e₂, hfu, y],
      show (G u) 2 = C by simp [G, e₀, e₁, e₂, C_fn, C]]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, hfx, hfy]
    have hxy : x ^ 2 + y ^ 2 = r ^ 2 := (norm_sq_fin2 u).symm
    have hsc : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq (k * m u)
    change _ = k * (a * x + b * y) * S / r ^ 2
    field_simp [hr']
    linear_combination k * (a * x + b * y) * S * r ^ 4 * hsc - S ^ 2 * C * r ^ 2 * hxy
  rw [hdet_eq]
  have hsin_nn : 0 ≤ S := by
    have hk : k = Real.pi / 2 := rfl
    have hlin_lt : a * x + b * y < 1 := hmu_lt
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (half_pos Real.pi_pos) hlin_pos)
      (by nlinarith [Real.pi_pos, hlin_lt])).le
  exact div_nonneg (mul_nonneg (mul_nonneg (half_pos Real.pi_pos).le hlin_pos.le) hsin_nn)
    (sq_nonneg r)

private lemma diag_lines_measure_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {u | u 0 = u 1 ∨ u 0 = -u 1} = 0 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let p₀ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  let p₁ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  let S₁ : Submodule ℝ E2 := LinearMap.ker (p₀ - p₁)
  let S₂ : Submodule ℝ E2 := LinearMap.ker (p₀ + p₁)
  have hS₁ : (volume : Measure E2) (S₁ : Set E2) = 0 :=
    Measure.addHaar_submodule volume S₁ fun htop ↦ by
      have hmem : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ S₁ := htop ▸ trivial
      simp [S₁, p₀, p₁] at hmem
  have hS₂ : (volume : Measure E2) (S₂ : Set E2) = 0 :=
    Measure.addHaar_submodule volume S₂ fun htop ↦ by
      have hmem : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ S₂ := htop ▸ trivial
      simp [S₂, p₀, p₁] at hmem
  refine measure_mono_null (fun u hu ↦ ?_ : {u : E2 | u 0 = u 1 ∨ u 0 = -u 1} ⊆
    (S₁ : Set E2) ∪ (S₂ : Set E2)) (measure_union_null hS₁ hS₂)
  rcases hu with h | h
  · left; change u 0 - u 1 = 0; linarith
  · right; change u 0 + u 1 = 0; linarith

/-- The concrete Rickman (I.3.3) standard Zorich base map packaged as a `ZorichBaseMap`. -/
noncomputable def stdZorichBaseMap : ZorichBaseMap where
  toFun := stdZorichBaseFun
  bijOn := by
    have hsq_eq : Set.BijOn stdSquareToDisc zorichSquare (closedBall 0 1) := by
      refine ⟨fun u hu ↦ ?_, fun u₁ _ u₂ _ heq ↦ ?_, fun v hv ↦ ?_⟩
      · rw [mem_closedBall_zero_iff, norm_stdSquareToDisc]
        exact max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2)
      · rw [← stdDiscToSquare_stdSquareToDisc u₁, ← stdDiscToSquare_stdSquareToDisc u₂, heq]
      · refine ⟨stdDiscToSquare v, ?_, stdSquareToDisc_stdDiscToSquare v⟩
        have hM : supNorm2 (stdDiscToSquare v) ≤ 1 := by
          rw [supNorm2_stdDiscToSquare]; exact mem_closedBall_zero_iff.mp hv
        exact ⟨abs_le.mp ((le_max_left _ _).trans hM), abs_le.mp ((le_max_right _ _).trans hM)⟩
    exact (stdHemiMap_bijOn.comp hsq_eq).congr fun u _ ↦ stdHemiMap_comp_stdSquareToDisc u
  map_zero := stdZorichBaseFun_zero
  bilipConst := 1 / 5
  bilipConst_pos := by norm_num
  lipConst := 3 * Real.pi / 2
  lipConst_pos := by positivity
  biLipschitz := fun u hu v hv ↦ by
    have hmem : ∀ w ∈ zorichSquare,
        stdSquareToDisc w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun w hw ↦ by
      rw [mem_closedBall_zero_iff, norm_stdSquareToDisc]
      exact max_le (abs_le.mpr hw.1) (abs_le.mpr hw.2)
    obtain ⟨hH_lo, hH_hi⟩ := stdHemiMap_biLipschitz (hmem u hu) (hmem v hv)
    rw [stdHemiMap_comp_stdSquareToDisc, stdHemiMap_comp_stdSquareToDisc] at hH_lo hH_hi
    have hsq_hi := norm_stdSquareToDisc_sub_le u v
    have hsq_lo : ‖u - v‖ ≤ 5 * ‖stdSquareToDisc u - stdSquareToDisc v‖ := by
      simpa only [stdDiscToSquare_stdSquareToDisc] using
        norm_stdDiscToSquare_sub_le (stdSquareToDisc u) (stdSquareToDisc v)
    simp only [dist_eq_norm]
    exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
  equator_iff := fun u hu ↦ by
    have hu_d : stdSquareToDisc u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, norm_stdSquareToDisc]
      exact max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2)
    rw [← stdHemiMap_comp_stdSquareToDisc u, stdHemiMap_third_eq_zero_iff hu_d,
      norm_stdSquareToDisc, supNorm2]
  orient_pos := by
    rw [ae_restrict_iff' isOpen_interior.measurableSet]
    have hdiag : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ¬(u 0 = u 1 ∨ u 0 = -u 1) :=
      ae_iff.mpr (by simpa only [not_not] using diag_lines_measure_zero)
    filter_upwards [hdiag] with u hnd hu
    have habs_ne : |u 0| ≠ |u 1| := fun heq ↦ hnd (abs_eq_abs.mp heq)
    have hsec : ∀ (i j : Fin 2) (s : ℝ), i ≠ j → s * s = 1 → |u i| < s * u j →
        0 ≤ det3 (fderiv ℝ stdZorichBaseFun u (EuclideanSpace.single 0 1))
          (fderiv ℝ stdZorichBaseFun u (EuclideanSpace.single 1 1)) (stdZorichBaseFun u) := by
      intro i j s hij hs hlt
      let a : ℝ := if j = 0 then s else 0
      let b : ℝ := if j = 1 then s else 0
      have hlin : ∀ w : EuclideanSpace ℝ (Fin 2), a * w 0 + b * w 1 = s * w j := fun w ↦ by
        fin_cases j <;> simp [a, b]
      refine stdZorichBaseFun_orient_of_sector hu a b
        (by rw [hlin]; exact (abs_nonneg _).trans_lt hlt) ?_
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | |w i| < s * w j} :=
        isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous)
          (continuous_const.mul (EuclideanSpace.proj j).continuous)
      filter_upwards [hopen.mem_nhds hlt] with w hw
      have hsj : |w j| = s * w j := by
        have hpos : 0 < s * w j := (abs_nonneg _).trans_lt hw
        have habs_s : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
        rw [← one_mul |w j|, ← habs_s, ← abs_mul, abs_of_pos hpos]
      rw [hlin]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue] at hij hw hsj ⊢
      · exact absurd rfl hij
      · rw [max_eq_right (by linarith), hsj]
      · rw [max_eq_left (by linarith), hsj]
      · exact absurd rfl hij
    rcases lt_or_gt_of_ne habs_ne with h01 | h10
    · rcases lt_or_gt_of_ne (abs_pos.mp ((abs_nonneg (u 0)).trans_lt h01)) with hneg | hpos
      · exact hsec 0 1 (-1) (by decide) (by norm_num) (by rw [abs_of_neg hneg] at h01; linarith)
      · exact hsec 0 1 1 (by decide) (by norm_num) (by rw [abs_of_pos hpos] at h01; linarith)
    · rcases lt_or_gt_of_ne (abs_pos.mp ((abs_nonneg (u 1)).trans_lt h10)) with hneg | hpos
      · exact hsec 1 0 (-1) (by decide) (by norm_num) (by rw [abs_of_neg hneg] at h10; linarith)
      · exact hsec 1 0 1 (by decide) (by norm_num) (by rw [abs_of_pos hpos] at h10; linarith)

/-- Evaluation of `MeasureTheory.stdZorichBaseMap` equals `MeasureTheory.stdZorichBaseFun`. -/
@[simp] theorem stdZorichBaseMap_apply (u : EuclideanSpace ℝ (Fin 2)) :
    stdZorichBaseMap u = stdZorichBaseFun u := rfl

/-- The standard spatial Zorich map $\mathcal{Z} : \mathbb{R}^3 \to \mathbb{R}^3 \setminus \{0\}$
built from Rickman's sinusoidal base map `MeasureTheory.stdZorichBaseMap`. -/
noncomputable def stdZorichMap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  zorichMap stdZorichBaseMap

/-- Defining formula for `MeasureTheory.stdZorichMap`. -/
lemma stdZorichMap_def : stdZorichMap = zorichMap stdZorichBaseMap := rfl

/-- The standard uniformly quasiregular power map $p_d : \mathbb{R}^3 \to \mathbb{R}^3$ of degree
$d \in \mathbb{N}$ associated with `MeasureTheory.stdZorichBaseMap`. -/
noncomputable def stdPowerMap (d : ℕ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  zorichPowerMap stdZorichBaseMap d

/-- Defining formula for `MeasureTheory.stdPowerMap`. -/
lemma stdPowerMap_def (d : ℕ) : stdPowerMap d = zorichPowerMap stdZorichBaseMap d := rfl

end StandardZorichBaseMap

end MeasureTheory
