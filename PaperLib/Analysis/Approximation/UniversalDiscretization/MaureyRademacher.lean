module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Maurey Empirical Method, Rademacher Maxima, and Symmetrization Primitives

Self-contained probabilistic and analytical primitives used in the proof of universal
$L_p$-sampling discretization ($2 < p < \infty$):

* `PaperLib.UniversalDiscretization.rpow_sub_abs_le`: mean-value Lipschitz bound for $z^p$.
* `PaperLib.UniversalDiscretization.truncLayer`: dyadic truncation layers and telescoping.
* `PaperLib.UniversalDiscretization.maurey_net_in_subset`: Maurey's empirical method in
  $\ell_\infty^m$.
* `PaperLib.UniversalDiscretization.convex_hull_complex_l1`: $\ell_1$-ball convex hull atoms.
* `PaperLib.UniversalDiscretization.rademacher_max_le`: sub-Gaussian Rademacher maximum bound.
* `PaperLib.UniversalDiscretization.symmetrization_iSup_le`: Giné–Zinn symmetrization.
* `PaperLib.UniversalDiscretization.integral_sqrt_le_sqrt_integral`: Jensen bound for
  $\sqrt{\cdot}$.

## References

* F. Dai and V. N. Temlyakov, *Universal sampling discretization*, Constr. Approx. **58** (2023),
  589–605 (DOI: `10.1007/s00365-023-09644-2`).
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. **23**, Springer, 1991 (DOI: `10.1007/978-3-642-20212-4`).
-/

open scoped BigOperators
open MeasureTheory

public section

namespace PaperLib.UniversalDiscretization

private lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [add_comm, neg_sq] using h (-x) (neg_nonneg.mpr hx)
  intro y hy
  let k : ℝ → ℝ := fun t ↦ t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hneg_exp : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, mul_neg_one] using h
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (t * (Real.exp t - Real.exp (-t))) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 := hneg_exp t
    exact (((hasDerivAt_id t).fun_mul (h1.fun_add h2)).fun_sub (h1.fun_sub h2)).congr_deriv
      (by dsimp only [id]; ring)
  have hk_mono : MonotoneOn k (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hk_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact mul_nonneg ht0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hk_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ k t := fun t ht ↦ by
    simpa [k] using hk_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  let g : ℝ → ℝ := fun t ↦ ((Real.exp t + Real.exp (-t)) / 2) * Real.exp (-(t ^ 2 / 2))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(k t) / 2 * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 := hneg_exp t
    have h3 : HasDerivAt (fun s ↦ (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t - Real.exp (-t)) / 2) t :=
      ((h1.fun_add h2).div_const 2).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
      have hfun : (fun s : ℝ ↦ id s * id s) = (fun s : ℝ ↦ s ^ 2) := funext fun s ↦ (sq s).symm
      rw [hfun] at h
      exact h.congr_deriv (by dsimp only [id]; ring)
    have h4 : HasDerivAt (fun s ↦ -(s ^ 2 / 2)) (-t) t :=
      ((hsq_d.div_const 2).fun_neg).congr_deriv (by ring)
    have h5 : HasDerivAt (fun s ↦ Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      by simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(t ^ 2 / 2))).comp t h4
    exact (h3.fun_mul h5).congr_deriv (by dsimp [k]; ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        have hkt := hk_nonneg t ht0
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hgy : g y ≤ 1 := by simpa [g] using hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  have hmul := mul_le_mul_of_nonneg_right hgy (Real.exp_pos (y ^ 2 / 2)).le
  simpa [g, mul_assoc, ← Real.exp_add] using hmul

private lemma hoeffding_mgf_sum {V : Type*} [Fintype V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (f : V → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v, |f v| ≤ B) (hmean : ∑ v, p v * f v = 0) (t : ℝ) :
    ∑ v, p v * Real.exp (t * f v) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hf0 : ∀ v, f v = 0 := fun v ↦ abs_nonpos_iff.mp (hfB v)
    simp [hf0, hp1]
  · have hpt : ∀ v, Real.exp (t * f v) ≤
        ((B - f v) / (2 * B)) * Real.exp (-(t * B)) +
        ((B + f v) / (2 * B)) * Real.exp (t * B) := fun v ↦ by
      have hfv := abs_le.mp (hfB v)
      have ha : 0 ≤ (B - f v) / (2 * B) := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ (B + f v) / (2 * B) := div_nonneg (by linarith) (by positivity)
      have hab : (B - f v) / (2 * B) + (B + f v) / (2 * B) = 1 := by
        field_simp [hBpos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-(t * B))) (Set.mem_univ (t * B)) ha hb hab
      have heq : (B - f v) / (2 * B) * (-(t * B)) + (B + f v) / (2 * B) * (t * B) = t * f v := by
        field_simp [hBpos.ne']; ring
      simp only [smul_eq_mul] at hconv
      rwa [heq] at hconv
    calc
      ∑ v, p v * Real.exp (t * f v)
        ≤ ∑ v, p v * (((B - f v) / (2 * B)) * Real.exp (-(t * B)) +
            ((B + f v) / (2 * B)) * Real.exp (t * B)) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpt v) (hp0 v)
      _ = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by
          have hrew : ∀ v,
              p v * (((B - f v) / (2 * B)) * Real.exp (-(t * B)) +
                ((B + f v) / (2 * B)) * Real.exp (t * B)) =
              p v * ((Real.exp (t * B) + Real.exp (-(t * B))) / 2) +
              (p v * f v) * ((Real.exp (t * B) - Real.exp (-(t * B))) / (2 * B)) := fun v ↦ by
            field_simp [hBpos.ne']; ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, hmean]
          ring
      _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_half_sq (t * B)
      _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by ring_nf

/-- Mean-value Lipschitz bound for $z \mapsto z^p$ on $[0, T]$ ($p \ge 1$). -/
lemma rpow_sub_abs_le {p T x y : ℝ} (hp : 1 ≤ p)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxT : x ≤ T) (hyT : y ≤ T) :
    |x ^ p - y ^ p| ≤ p * T ^ (p - 1) * |x - y| := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b ^ p - a ^ p ≤ p * T ^ (p - 1) * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hxy (by linarith))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h x y hx0 hxy hyT
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy0 hyx (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hy0 hyx hxT
  intro a b ha hab hbT
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun z : ℝ ↦ z ^ p) (Set.Icc a b) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
    have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt (fun w : ℝ ↦ w ^ p) (p * z ^ (p - 1)) z :=
      fun z _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp)
    rcases exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ p) (fun z ↦ p * z ^ (p - 1))
      hlt hcont hderiv with ⟨c, ⟨hac, hcb⟩, hslope⟩
    have hsub : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith
    rw [hsub]
    have hcp : c ^ (p - 1) ≤ T ^ (p - 1) :=
      Real.rpow_le_rpow (ha.trans hac.le) (hcb.le.trans hbT) (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcp (by linarith)) (sub_nonneg.mpr hab)

/-- Dyadic truncation layer $(z \wedge b)^p - (z \wedge a)^p$. -/
noncomputable def truncLayer (p a b z : ℝ) : ℝ := (min z b) ^ p - (min z a) ^ p

/-- Nonnegativity of a truncation layer for $0 \le a \le b$ and $z \ge 0$. -/
lemma truncLayer_nonneg {p a b z : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : 0 ≤ z) : 0 ≤ truncLayer p a b z :=
  sub_nonneg.mpr (Real.rpow_le_rpow (le_min hz ha) (min_le_min_left z hab) hp)

/-- Upper bound `truncLayer p a b z ≤ b ^ p`. -/
lemma truncLayer_le_b_rpow {p a b z : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : 0 ≤ z) : truncLayer p a b z ≤ b ^ p := by
  have h1 : (min z b) ^ p ≤ b ^ p :=
    Real.rpow_le_rpow (le_min hz (ha.trans hab)) (min_le_right z b) hp
  have h2 : 0 ≤ (min z a) ^ p := Real.rpow_nonneg (le_min hz ha) p
  dsimp [truncLayer]; linarith

/-- Upper bound `truncLayer p a b z ≤ z ^ p`. -/
lemma truncLayer_le_z_rpow {p a b z : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : 0 ≤ z) : truncLayer p a b z ≤ z ^ p := by
  have h1 : (min z b) ^ p ≤ z ^ p :=
    Real.rpow_le_rpow (le_min hz (ha.trans hab)) (min_le_left z b) hp
  have h2 : 0 ≤ (min z a) ^ p := Real.rpow_nonneg (le_min hz ha) p
  dsimp [truncLayer]; linarith

/-- Vanishing of `truncLayer p a b z` below the lower threshold $a$. -/
lemma truncLayer_eq_zero_of_le {p a b z : ℝ} (hab : a ≤ b) (hz : z ≤ a) :
    truncLayer p a b z = 0 := by
  dsimp [truncLayer]
  rw [min_eq_left (hz.trans hab), min_eq_left hz, sub_self]

private lemma truncLayer_eq_clamp {p a b z : ℝ} (hab : a ≤ b) :
    truncLayer p a b z = (max a (min z b)) ^ p - a ^ p := by
  dsimp [truncLayer]
  rcases le_total z a with hza | haz
  · rw [min_eq_left (hza.trans hab), min_eq_left hza, max_eq_left hza, sub_self, sub_self]
  · rw [min_eq_right haz, max_eq_right (le_min haz hab)]

/-- Lipschitz regularity of `truncLayer p a b` with constant $p b^{p-1}$. -/
lemma truncLayer_lipschitz {p a b x y : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    |truncLayer p a b x - truncLayer p a b y| ≤ p * b ^ (p - 1) * |x - y| := by
  rw [truncLayer_eq_clamp hab, truncLayer_eq_clamp hab]
  set cx : ℝ := max a (min x b)
  set cy : ℝ := max a (min y b)
  have hsub : (cx ^ p - a ^ p) - (cy ^ p - a ^ p) = cx ^ p - cy ^ p := by ring
  rw [hsub]
  have hcx0 : 0 ≤ cx := ha.trans (le_max_left a _)
  have hcy0 : 0 ≤ cy := ha.trans (le_max_left a _)
  have hcxT : cx ≤ b := max_le hab (min_le_right x b)
  have hcyT : cy ≤ b := max_le hab (min_le_right y b)
  have hlip_c : |cx - cy| ≤ |x - y| := by
    have h1 : |max a (min x b) - max a (min y b)| ≤ |min x b - min y b| := by
      rw [abs_le]
      have hsub := le_abs_self (min x b - min y b)
      have hneg := neg_le_abs (min x b - min y b)
      constructor
      · have hle1 : a ≤ max a (min y b) + |min x b - min y b| := by
          linarith [le_max_left a (min y b), abs_nonneg (min x b - min y b)]
        have hle2 : min x b ≤ max a (min y b) + |min x b - min y b| := by
          linarith [le_max_right a (min y b)]
        have hle3 : a ≤ max a (min x b) + |min x b - min y b| := by
          linarith [le_max_left a (min x b), abs_nonneg (min x b - min y b)]
        have hle4 : min y b ≤ max a (min x b) + |min x b - min y b| := by
          linarith [le_max_right a (min x b)]
        linarith [max_le hle3 hle4]
      · have hle1 : a ≤ max a (min y b) + |min x b - min y b| := by
          linarith [le_max_left a (min y b), abs_nonneg (min x b - min y b)]
        have hle2 : min x b ≤ max a (min y b) + |min x b - min y b| := by
          linarith [le_max_right a (min y b)]
        linarith [max_le hle1 hle2]
    have h2 : |min x b - min y b| ≤ |x - y| := by
      rw [abs_le]
      have hsub := le_abs_self (x - y)
      have hneg := neg_le_abs (x - y)
      constructor
      · have hle1 : min y b - |x - y| ≤ x := by linarith [min_le_left y b]
        have hle2 : min y b - |x - y| ≤ b := by linarith [min_le_right y b, abs_nonneg (x - y)]
        linarith [le_min hle1 hle2]
      · have hle1 : min x b - |x - y| ≤ y := by linarith [min_le_left x b]
        have hle2 : min x b - |x - y| ≤ b := by linarith [min_le_right x b, abs_nonneg (x - y)]
        linarith [le_min hle1 hle2]
    exact h1.trans h2
  have hb0 : 0 ≤ b := ha.trans hab
  exact (rpow_sub_abs_le hp hcx0 hcy0 hcxT hcyT).trans
    (mul_le_mul_of_nonneg_left hlip_c (mul_nonneg (by linarith) (Real.rpow_nonneg hb0 _)))

/-- Telescoping decomposition of $z^p$ across a decreasing threshold sequence. -/
lemma truncLayer_telescope {p M : ℝ} (t : ℕ → ℝ) (ht0 : t 0 = M)
    {z : ℝ} (hzM : z ≤ M) (K : ℕ) :
    z ^ p = (min z (t K)) ^ p + ∑ k ∈ Finset.range K, truncLayer p (t (k + 1)) (t k) z := by
  have htel : ∑ k ∈ Finset.range K, truncLayer p (t (k + 1)) (t k) z =
      (min z (t 0)) ^ p - (min z (t K)) ^ p :=
    Finset.sum_range_sub' (fun k ↦ (min z (t k)) ^ p) K
  rw [htel, ht0, min_eq_left hzM]
  ring

private lemma maurey_real_tail {V : Type*} [Fintype V] (p : V → ℝ)
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (h : V → ℝ) {B s : ℝ}
    (hB : 0 < B) (hs : 0 < s) (hhB : ∀ v, |h v| ≤ 2 * B) (hmean : ∑ v, p v * h v = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, h (g a)),
        (∏ a : Fin k, p (g a)) ≤
      Real.exp (-s ^ 2 / (8 * (k : ℝ) * B ^ 2)) := by
  let t : ℝ := s / (4 * (k : ℝ) * B ^ 2)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by positivity
  let W : (Fin k → V) → ℝ := fun g ↦ ∏ a : Fin k, p (g a)
  have hW_nn : ∀ g, 0 ≤ W g := fun g ↦ Finset.prod_nonneg fun a _ ↦ hp0 (g a)
  have hmgf_prod : ∑ g : Fin k → V, W g * Real.exp (t * ∑ a : Fin k, h (g a)) =
      (∑ v : V, p v * Real.exp (t * h v)) ^ k := by
    have hrew : ∀ g : Fin k → V, W g * Real.exp (t * ∑ a : Fin k, h (g a)) =
        ∏ a : Fin k, (p (g a) * Real.exp (t * h (g a))) := fun g ↦ by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (v : V) ↦ p v * Real.exp (t * h v)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmgf_le : (∑ v : V, p v * Real.exp (t * h v)) ^ k ≤
      Real.exp (2 * (k : ℝ) * t ^ 2 * B ^ 2) := by
    have h1 := hoeffding_mgf_sum p hp0 hp1 h (by positivity : (0 : ℝ) ≤ 2 * B) hhB hmean t
    have h2 : t ^ 2 * (2 * B) ^ 2 / 2 = 2 * t ^ 2 * B ^ 2 := by ring
    rw [h2] at h1
    have hpow := pow_le_pow_left₀
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp0 v) (Real.exp_pos _).le) h1 k
    rw [← Real.exp_natCast_mul] at hpow
    have h3 : (k : ℝ) * (2 * t ^ 2 * B ^ 2) = 2 * (k : ℝ) * t ^ 2 * B ^ 2 := by ring
    rwa [h3] at hpow
  let F := Finset.univ.filter (fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, h (g a))
  have hmarkov : Real.exp (t * s) * ∑ g ∈ F, W g ≤ Real.exp (2 * (k : ℝ) * t ^ 2 * B ^ 2) := by
    calc
      Real.exp (t * s) * ∑ g ∈ F, W g
        = ∑ g ∈ F, W g * Real.exp (t * s) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
      _ ≤ ∑ g ∈ F, W g * Real.exp (t * ∑ a : Fin k, h (g a)) :=
          Finset.sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hg).2 ht_pos.le))
            (hW_nn g)
      _ ≤ ∑ g : Fin k → V, W g * Real.exp (t * ∑ a : Fin k, h (g a)) :=
          Finset.sum_le_univ_sum_of_nonneg fun g ↦ mul_nonneg (hW_nn g) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * (k : ℝ) * t ^ 2 * B ^ 2) := hmgf_prod ▸ hmgf_le
  have hdiv : ∑ g ∈ F, W g ≤ Real.exp (2 * (k : ℝ) * t ^ 2 * B ^ 2 - t * s) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
  have hexp_eq : 2 * (k : ℝ) * t ^ 2 * B ^ 2 - t * s = -s ^ 2 / (8 * (k : ℝ) * B ^ 2) := by
    dsimp [t]; field_simp [hk_pos.ne', hB.ne']; ring
  rwa [hexp_eq] at hdiv

private lemma maurey_exists_avg {V : Type*} [Fintype V] {m k : ℕ}
    (hk : 1 ≤ k) (v : V → Fin m → ℂ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hvB : ∀ i j, ‖v i j‖ ≤ B)
    (hcond : 4 * (m : ℝ) * Real.exp (-(k : ℝ) * η ^ 2 / (16 * B ^ 2)) < 1)
    (p : V → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃ g : Fin k → V, ∀ j : Fin m,
      ‖((k : ℂ)⁻¹ * ∑ a : Fin k, v (g a) j) - ∑ i : V, (p i : ℂ) * v i j‖ ≤ η := by
  classical
  let f : Fin m → ℂ := fun j ↦ ∑ i : V, (p i : ℂ) * v i j
  have hfB : ∀ j, ‖f j‖ ≤ B := fun j ↦ by
    calc
      ‖f j‖ ≤ ∑ i : V, ‖(p i : ℂ) * v i j‖ := norm_sum_le _ _
      _ = ∑ i : V, p i * ‖v i j‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 i)]
      _ ≤ ∑ i : V, p i * B :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvB i j) (hp0 i)
      _ = B := by rw [← Finset.sum_mul, hp1, one_mul]
  let W : (Fin k → V) → ℝ := fun g ↦ ∏ a : Fin k, p (g a)
  have hW_nn : ∀ g, 0 ≤ W g := fun g ↦ Finset.prod_nonneg fun a _ ↦ hp0 (g a)
  have hW_sum : ∑ g : Fin k → V, W g = 1 := by
    dsimp [W]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : V) ↦ p i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hp1, one_pow]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let s : ℝ := (k : ℝ) * η / Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  have hs_eq : -s ^ 2 / (8 * (k : ℝ) * B ^ 2) = -(k : ℝ) * η ^ 2 / (16 * B ^ 2) := by
    dsimp [s]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hk_pos.ne', hB.ne']
    rw [hsq2]; ring
  let bad_j : Fin m → Finset (Fin k → V) := fun j ↦
    Finset.univ.filter fun g : Fin k → V ↦
      s ≤ ∑ a : Fin k, (v (g a) j - f j).re ∨
      s ≤ ∑ a : Fin k, (-(v (g a) j - f j).re) ∨
      s ≤ ∑ a : Fin k, (v (g a) j - f j).im ∨
      s ≤ ∑ a : Fin k, (-(v (g a) j - f j).im)
  have hbad_j : ∀ j : Fin m, ∑ g ∈ bad_j j, W g ≤
      4 * Real.exp (-(k : ℝ) * η ^ 2 / (16 * B ^ 2)) := by
    intro j
    have hre_mean : ∑ i : V, p i * (v i j - f j).re = 0 := by
      have h1 : ∑ i : V, p i * (v i j).re = (f j).re := by
        simp [f, Complex.re_sum, Complex.mul_re]
      simp_rw [Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, h1]
      ring
    have him_mean : ∑ i : V, p i * (v i j - f j).im = 0 := by
      have h1 : ∑ i : V, p i * (v i j).im = (f j).im := by
        simp [f, Complex.im_sum, Complex.mul_im]
      simp_rw [Complex.sub_im, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, h1]
      ring
    have hre_bd : ∀ i, |(v i j - f j).re| ≤ 2 * B := fun i ↦
      (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hvB i j, hfB j]))
    have him_bd : ∀ i, |(v i j - f j).im| ≤ 2 * B := fun i ↦
      (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hvB i j, hfB j]))
    have h1 := maurey_real_tail p hp0 hp1 (fun i ↦ (v i j - f j).re) hB hs_pos hre_bd hre_mean hk
    have h2 := maurey_real_tail p hp0 hp1 (fun i ↦ -(v i j - f j).re) hB hs_pos
      (fun i ↦ by simpa only [abs_neg] using hre_bd i)
      (by simp_rw [mul_neg, Finset.sum_neg_distrib, hre_mean, neg_zero]) hk
    have h3 := maurey_real_tail p hp0 hp1 (fun i ↦ (v i j - f j).im) hB hs_pos him_bd him_mean hk
    have h4 := maurey_real_tail p hp0 hp1 (fun i ↦ -(v i j - f j).im) hB hs_pos
      (fun i ↦ by simpa only [abs_neg] using him_bd i)
      (by simp_rw [mul_neg, Finset.sum_neg_distrib, him_mean, neg_zero]) hk
    rw [hs_eq] at h1 h2 h3 h4
    set F1 := Finset.univ.filter fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, (v (g a) j - f j).re
    set F2 := Finset.univ.filter fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, -(v (g a) j - f j).re
    set F3 := Finset.univ.filter fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, (v (g a) j - f j).im
    set F4 := Finset.univ.filter fun g : Fin k → V ↦ s ≤ ∑ a : Fin k, -(v (g a) j - f j).im
    have hbad_j_sub : ∀ g ∈ bad_j j,
        W g ≤ (if g ∈ F1 then W g else 0) + (if g ∈ F2 then W g else 0) +
          (if g ∈ F3 then W g else 0) + (if g ∈ F4 then W g else 0) := fun g hg ↦ by
      have hW0 := hW_nn g
      simp only [bad_j, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hg with h | h | h | h
      · have hm : g ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [hm, ↓reduceIte]
        linarith [show 0 ≤ if g ∈ F2 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F3 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F4 then W g else 0 by split_ifs <;> linarith]
      · have hm : g ∈ F2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [hm, ↓reduceIte]
        linarith [show 0 ≤ if g ∈ F1 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F3 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F4 then W g else 0 by split_ifs <;> linarith]
      · have hm : g ∈ F3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [hm, ↓reduceIte]
        linarith [show 0 ≤ if g ∈ F1 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F2 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F4 then W g else 0 by split_ifs <;> linarith]
      · have hm : g ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [hm, ↓reduceIte]
        linarith [show 0 ≤ if g ∈ F1 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F2 then W g else 0 by split_ifs <;> linarith,
          show 0 ≤ if g ∈ F3 then W g else 0 by split_ifs <;> linarith]
    have hsum_ite : ∀ F : Finset (Fin k → V),
        ∑ g : Fin k → V, (if g ∈ F then W g else 0) = ∑ g ∈ F, W g := fun F ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext g; simp
    calc
      ∑ g ∈ bad_j j, W g
        ≤ ∑ g ∈ bad_j j, ((if g ∈ F1 then W g else 0) + (if g ∈ F2 then W g else 0) +
            (if g ∈ F3 then W g else 0) + (if g ∈ F4 then W g else 0)) :=
            Finset.sum_le_sum hbad_j_sub
      _ ≤ ∑ g : Fin k → V, ((if g ∈ F1 then W g else 0) + (if g ∈ F2 then W g else 0) +
            (if g ∈ F3 then W g else 0) + (if g ∈ F4 then W g else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ ↦ by
              have hW0 := hW_nn g
              linarith [show 0 ≤ if g ∈ F1 then W g else 0 by split_ifs <;> linarith,
                show 0 ≤ if g ∈ F2 then W g else 0 by split_ifs <;> linarith,
                show 0 ≤ if g ∈ F3 then W g else 0 by split_ifs <;> linarith,
                show 0 ≤ if g ∈ F4 then W g else 0 by split_ifs <;> linarith]
      _ = (∑ g ∈ F1, W g) + (∑ g ∈ F2, W g) + (∑ g ∈ F3, W g) + (∑ g ∈ F4, W g) := by
            simp only [Finset.sum_add_distrib, hsum_ite]
      _ ≤ 4 * Real.exp (-(k : ℝ) * η ^ 2 / (16 * B ^ 2)) := by linarith
  let bad : Finset (Fin k → V) := Finset.univ.filter fun g ↦ ∃ j : Fin m, g ∈ bad_j j
  have hbad_lt : ∑ g ∈ bad, W g < 1 := by
    have hpt : ∀ g ∈ bad, W g ≤ ∑ j : Fin m, if g ∈ bad_j j then W g else 0 := fun g hg ↦ by
      rcases (Finset.mem_filter.mp hg).2 with ⟨j₀, hj₀⟩
      calc
        W g = if g ∈ bad_j j₀ then W g else 0 := (by simp only [hj₀, ↓reduceIte])
        _ ≤ ∑ j : Fin m, if g ∈ bad_j j then W g else 0 :=
            Finset.single_le_sum (f := fun j ↦ if g ∈ bad_j j then W g else 0)
              (fun j _ ↦ by split_ifs <;> linarith [hW_nn g]) (Finset.mem_univ j₀)
    have hsum_j : ∀ j : Fin m,
        ∑ g : Fin k → V, (if g ∈ bad_j j then W g else 0) = ∑ g ∈ bad_j j, W g := fun j ↦ by
      rw [← Finset.sum_filter]; congr 1; ext g; simp
    calc
      ∑ g ∈ bad, W g ≤ ∑ g ∈ bad, ∑ j : Fin m, if g ∈ bad_j j then W g else 0 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ g : Fin k → V, ∑ j : Fin m, if g ∈ bad_j j then W g else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ ↦
            Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith [hW_nn g]
      _ = ∑ j : Fin m, ∑ g ∈ bad_j j, W g := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ hsum_j j
      _ ≤ ∑ _j : Fin m, 4 * Real.exp (-(k : ℝ) * η ^ 2 / (16 * B ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hbad_j j
      _ = 4 * (m : ℝ) * Real.exp (-(k : ℝ) * η ^ 2 / (16 * B ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 := hcond
  have hex : ∃ g : Fin k → V, g ∉ bad := by
    by_contra hall
    push Not at hall
    have huniv : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, hW_sum] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  rcases hex with ⟨g, hg⟩
  refine ⟨g, fun j ↦ ?_⟩
  have hng : g ∉ bad_j j := fun hmem ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hmem⟩⟩)
  simp only [bad_j, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hng
  rcases hng with ⟨hre1, hre2, him1, him2⟩
  set z : ℂ := ((k : ℂ)⁻¹ * ∑ a : Fin k, v (g a) j) - f j
  have hz_eq : z = (k : ℂ)⁻¹ * ∑ a : Fin k, (v (g a) j - f j) := by
    dsimp [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_mul]
  have hre_abs : |z.re| ≤ η / Real.sqrt 2 := by
    have hzre : z.re = (k : ℝ)⁻¹ * ∑ a : Fin k, (v (g a) j - f j).re := by
      rw [hz_eq, Complex.mul_re]
      simp [Complex.re_sum]
    rw [hzre, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have habs : |∑ a : Fin k, (v (g a) j - f j).re| ≤ s := by
      rw [abs_le]
      have hneg : -(∑ a : Fin k, (v (g a) j - f j).re) = ∑ a : Fin k, -(v (g a) j - f j).re := by
        simp
      constructor <;> linarith
    calc
      (k : ℝ)⁻¹ * |∑ a : Fin k, (v (g a) j - f j).re| ≤ (k : ℝ)⁻¹ * s :=
          mul_le_mul_of_nonneg_left habs (inv_pos.mpr hk_pos).le
      _ = η / Real.sqrt 2 := by dsimp [s]; field_simp [hk_pos.ne']
  have him_abs : |z.im| ≤ η / Real.sqrt 2 := by
    have hzim : z.im = (k : ℝ)⁻¹ * ∑ a : Fin k, (v (g a) j - f j).im := by
      rw [hz_eq, Complex.mul_im]
      simp [Complex.im_sum]
    rw [hzim, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    have habs : |∑ a : Fin k, (v (g a) j - f j).im| ≤ s := by
      rw [abs_le]
      have hneg : -(∑ a : Fin k, (v (g a) j - f j).im) = ∑ a : Fin k, -(v (g a) j - f j).im := by
        simp
      constructor <;> linarith
    calc
      (k : ℝ)⁻¹ * |∑ a : Fin k, (v (g a) j - f j).im| ≤ (k : ℝ)⁻¹ * s :=
          mul_le_mul_of_nonneg_left habs (inv_pos.mpr hk_pos).le
      _ = η / Real.sqrt 2 := by dsimp [s]; field_simp [hk_pos.ne']
  have hsq : ‖z‖ ^ 2 ≤ η ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : z.re * z.re ≤ (η / Real.sqrt 2) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
    have h2 : z.im * z.im ≤ (η / Real.sqrt 2) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have h3 : (η / Real.sqrt 2) ^ 2 + (η / Real.sqrt 2) ^ 2 = η ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) hη.le).mp hsq

/-- Sub-Gaussian finite-class Rademacher maximum inequality (Massart's finite lemma). -/
lemma rademacher_max_le {α : Type*} {m : ℕ} (A : Finset α) (hA : A.Nonempty)
    (a : α → Fin m → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hvar : ∀ g ∈ A, ∑ j : Fin m, (a g j) ^ 2 ≤ v ^ 2) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        (A.sup' hA fun g ↦ |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * a g j|) ≤
      v * Real.sqrt (2 * Real.log (2 * (A.card : ℝ))) := by
  let S : (Fin m → Bool) → α → ℝ := fun σ g ↦ ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * a g j
  let M : (Fin m → Bool) → ℝ := fun σ ↦ A.sup' hA fun g ↦ |S σ g|
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have ha0 : ∀ g ∈ A, ∀ j : Fin m, a g j = 0 := fun g hg j ↦ by
      have hsum := hvar g hg
      have hj : (a g j) ^ 2 ≤ ∑ i : Fin m, (a g i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hsq0 : (a g j) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hM0 : ∀ σ, M σ = 0 := fun σ ↦ by
      apply le_antisymm
      · refine Finset.sup'_le hA _ fun g hg ↦ ?_
        simp [S, ha0 g hg]
      · rcases hA with ⟨g₀, hg₀⟩
        exact (abs_nonneg _).trans (Finset.le_sup' (fun g ↦ |S σ g|) hg₀)
    have hsum0 : ∑ σ : Fin m → Bool, M σ = 0 := Finset.sum_eq_zero fun σ _ ↦ hM0 σ
    change ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, M σ ≤ 0 * _
    rw [hsum0, mul_zero, zero_mul]
  · have hA_pos : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr hA.card_pos
    have hlog_pos : 0 < Real.log (2 * (A.card : ℝ)) := Real.log_pos (by linarith)
    let lam : ℝ := Real.sqrt (2 * Real.log (2 * (A.card : ℝ))) / v
    have hlam_pos : 0 < lam := by positivity
    let w : (Fin m → Bool) → ℝ := fun _ ↦ ((2 : ℝ) ^ m)⁻¹
    have hw_nn : ∀ σ ∈ (Finset.univ : Finset (Fin m → Bool)), 0 ≤ w σ := fun _ _ ↦ by positivity
    have hw_sum : ∑ σ : Fin m → Bool, w σ = 1 := by
      simp [w, Fintype.card_bool]
    have hjensen := convexOn_exp.map_sum_le hw_nn hw_sum (p := fun σ ↦ lam * M σ)
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, w, ← Finset.mul_sum] at hjensen
    have hmgf_g : ∀ g ∈ A, ∀ sgn : ℝ, |sgn| = 1 →
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Real.exp (lam * (sgn * S σ g)) ≤
          Real.exp (lam ^ 2 * v ^ 2 / 2) := by
      intro g hg sgn hsgn
      have hrew : ∀ σ : Fin m → Bool,
          Real.exp (lam * (sgn * S σ g)) =
            ∏ j : Fin m, Real.exp (lam * sgn * (if σ j then (1 : ℝ) else -1) * a g j) := fun σ ↦ by
        simp only [S, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ ↦ by ring_nf
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) ↦
          Real.exp (lam * sgn * (if b then (1 : ℝ) else -1) * a g j))]
      have hcard : ((2 : ℝ) ^ m)⁻¹ = ∏ _j : Fin m, (2 : ℝ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [hcard, ← Finset.prod_mul_distrib]
      calc
        ∏ j : Fin m, (2 : ℝ)⁻¹ * ∑ b : Bool,
            Real.exp (lam * sgn * (if b then (1 : ℝ) else -1) * a g j)
          ≤ ∏ j : Fin m, Real.exp ((lam * a g j) ^ 2 / 2) := by
            refine Finset.prod_le_prod₀
              (fun j _ ↦ mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)) fun j _ ↦ ?_
            have hbool : (2 : ℝ)⁻¹ * ∑ b : Bool,
                Real.exp (lam * sgn * (if b then (1 : ℝ) else -1) * a g j) =
                (Real.exp (lam * sgn * a g j) + Real.exp (-(lam * sgn * a g j))) / 2 := by
              rw [Fintype.sum_bool]
              simp only [↓reduceIte, Bool.false_eq_true]
              ring_nf
            rw [hbool]
            have hsq : (lam * sgn * a g j) ^ 2 = (lam * a g j) ^ 2 := by
              have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
              calc
                (lam * sgn * a g j) ^ 2 = sgn ^ 2 * (lam * a g j) ^ 2 := by ring
                _ = (lam * a g j) ^ 2 := by rw [hsgn2, one_mul]
            simpa only [hsq] using cosh_le_exp_half_sq (lam * sgn * a g j)
        _ = Real.exp (∑ j : Fin m, (lam * a g j) ^ 2 / 2) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (lam ^ 2 * v ^ 2 / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_eq : ∑ j : Fin m, (lam * a g j) ^ 2 / 2 =
                (lam ^ 2 / 2) * ∑ j : Fin m, (a g j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_eq]
            have hmul := mul_le_mul_of_nonneg_left (hvar g hg) (by positivity : 0 ≤ lam ^ 2 / 2)
            linarith
    have hpt_exp : ∀ σ : Fin m → Bool,
        Real.exp (lam * M σ) ≤
          ∑ g ∈ A, (Real.exp (lam * (1 * S σ g)) + Real.exp (lam * ((-1) * S σ g))) := fun σ ↦ by
      rcases Finset.exists_mem_eq_sup' hA (fun g ↦ |S σ g|) with ⟨g₀, hg₀, hEq⟩
      have h1 : Real.exp (lam * M σ) = Real.exp (lam * |S σ g₀|) := by
        rw [show M σ = |S σ g₀| from hEq]
      rw [h1]
      have h2 : Real.exp (lam * |S σ g₀|) ≤
          Real.exp (lam * (1 * S σ g₀)) + Real.exp (lam * ((-1) * S σ g₀)) := by
        rcases le_total 0 (S σ g₀) with hs | hs
        · rw [abs_of_nonneg hs, one_mul]
          linarith [Real.exp_pos (lam * ((-1) * S σ g₀))]
        · rw [abs_of_nonpos hs]
          have : lam * (-S σ g₀) = lam * ((-1) * S σ g₀) := by ring
          rw [this]
          linarith [Real.exp_pos (lam * (1 * S σ g₀))]
      exact h2.trans (Finset.single_le_sum
        (f := fun g ↦ Real.exp (lam * (1 * S σ g)) + Real.exp (lam * ((-1) * S σ g)))
        (fun g _ ↦ by positivity) hg₀)
    have havg_exp : Real.exp (lam * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, M σ)) ≤
        (2 * (A.card : ℝ)) * Real.exp (lam ^ 2 * v ^ 2 / 2) := by
      have hlin : ((2 : ℝ) ^ m)⁻¹ * (lam * ∑ σ : Fin m → Bool, M σ) =
          lam * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, M σ) := by ring
      rw [← hlin]
      calc
        Real.exp (((2 : ℝ) ^ m)⁻¹ * (lam * ∑ σ : Fin m → Bool, M σ))
          ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Real.exp (lam * M σ) := hjensen
        _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
              ∑ g ∈ A, (Real.exp (lam * (1 * S σ g)) + Real.exp (lam * ((-1) * S σ g))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hpt_exp σ) (by positivity)
        _ = ∑ g ∈ A, (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Real.exp (lam * (1 * S σ g)) +
              ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Real.exp (lam * ((-1) * S σ g))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_add_distrib, mul_add]
        _ ≤ ∑ _g ∈ A, (Real.exp (lam ^ 2 * v ^ 2 / 2) + Real.exp (lam ^ 2 * v ^ 2 / 2)) :=
            Finset.sum_le_sum fun g hg ↦ add_le_add (hmgf_g g hg 1 (by norm_num))
              (hmgf_g g hg (-1) (by norm_num))
        _ = (2 * (A.card : ℝ)) * Real.exp (lam ^ 2 * v ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlog_le := Real.log_le_log (Real.exp_pos _) havg_exp
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hdiv := (le_div_iff₀' hlam_pos).mpr hlog_le
    have hopt : (Real.log (2 * (A.card : ℝ)) + lam ^ 2 * v ^ 2 / 2) / lam =
        v * Real.sqrt (2 * Real.log (2 * (A.card : ℝ))) := by
      have hsq : Real.sqrt (2 * Real.log (2 * (A.card : ℝ))) ^ 2 =
          2 * Real.log (2 * (A.card : ℝ)) := Real.sq_sqrt (by positivity)
      have hrt_ne : Real.sqrt (2 * Real.log (2 * (A.card : ℝ))) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp [lam]
      field_simp [hv_pos.ne', hrt_ne]
      rw [hsq]; ring
    linarith

/-! ### 2. Maurey nets, dyadic truncation Rademacher bound, and symmetrization -/

/-- Maurey's empirical method: internal $\ell_\infty^m$ net inside a subset of a convex hull. -/
lemma maurey_net_in_subset {V Idx : Type*} [Fintype V] [Nonempty Idx]
    {m k : ℕ} (hk : 1 ≤ k) {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hcond : 4 * (m : ℝ) * Real.exp (-(k : ℝ) * (η / 2) ^ 2 / (16 * B ^ 2)) < 1)
    (v : V → Fin m → ℂ) (hvB : ∀ i j, ‖v i j‖ ≤ B)
    (F : Idx → Fin m → ℂ)
    (hconv : ∀ idx : Idx, ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : V, w i = 1) ∧
      ∀ j : Fin m, F idx j = ∑ i : V, (w i : ℂ) * v i j) :
    ∃ N : Finset Idx, N.Nonempty ∧ N.card ≤ (Fintype.card V) ^ k ∧
      ∀ idx : Idx, ∃ y ∈ N, ∀ j : Fin m, ‖F idx j - F y j‖ ≤ η := by
  classical
  have hex : ∀ idx : Idx, ∃ g : Fin k → V,
      ∀ j : Fin m, ‖((k : ℂ)⁻¹ * ∑ a : Fin k, v (g a) j) - F idx j‖ ≤ η / 2 := fun idx ↦ by
    rcases hconv idx with ⟨w, hw0, hw1, hF⟩
    have havg := maurey_exists_avg hk v hB (by positivity : 0 < η / 2) hvB hcond w hw0 hw1
    rcases havg with ⟨g, hg⟩
    exact ⟨g, fun j ↦ by simpa only [← hF j] using hg j⟩
  choose φ hφ using hex
  let R : Finset (Fin k → V) := Finset.univ.filter fun g : Fin k → V ↦ ∃ idx : Idx, φ idx = g
  let rep : (Fin k → V) → Idx := fun g ↦
    if h : ∃ idx : Idx, φ idx = g then Classical.choose h else Classical.arbitrary Idx
  have hrep : ∀ g ∈ R, φ (rep g) = g := fun g hg ↦ by
    have h : ∃ idx : Idx, φ idx = g := (Finset.mem_filter.mp hg).2
    simpa [rep, h] using Classical.choose_spec h
  let N : Finset Idx := R.image rep
  have hN_ne : N.Nonempty := by
    let idx₀ : Idx := Classical.arbitrary Idx
    have hmem : φ idx₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx₀, rfl⟩⟩
    exact ⟨rep (φ idx₀), Finset.mem_image_of_mem rep hmem⟩
  have hN_card : N.card ≤ (Fintype.card V) ^ k := by
    calc
      N.card ≤ R.card := Finset.card_image_le
      _ ≤ Fintype.card (Fin k → V) := Finset.card_le_univ R
      _ = (Fintype.card V) ^ k := by rw [Fintype.card_fun, Fintype.card_fin]
  refine ⟨N, hN_ne, hN_card, fun idx ↦ ?_⟩
  have hmem : φ idx ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, rfl⟩⟩
  refine ⟨rep (φ idx), Finset.mem_image_of_mem rep hmem, fun j ↦ ?_⟩
  have h1 := hφ idx j
  have h2 := hφ (rep (φ idx)) j
  rw [hrep (φ idx) hmem] at h2
  set avg : ℂ := (k : ℂ)⁻¹ * ∑ a : Fin k, v (φ idx a) j
  calc
    ‖F idx j - F (rep (φ idx)) j‖ = ‖-(avg - F idx j) + (avg - F (rep (φ idx)) j)‖ := by
        congr 1; ring
    _ ≤ ‖-(avg - F idx j)‖ + ‖avg - F (rep (φ idx)) j‖ := norm_add_le _ _
    _ = ‖avg - F idx j‖ + ‖avg - F (rep (φ idx)) j‖ := by rw [norm_neg]
    _ ≤ η / 2 + η / 2 := add_le_add h1 h2
    _ = η := add_halves η

/-- Expresses complex $\ell_1$-bounded linear combinations as convex combinations of
$4|I| + 1$ atoms. -/
lemma convex_hull_complex_l1 {I : Type*} [Fintype I] {m : ℕ} {M : ℝ} (hM : 0 < M)
    (D : I → Fin m → ℂ) (hD : ∀ i j, ‖D i j‖ ≤ 1) :
    ∃ v : Option (I × Fin 4) → Fin m → ℂ, (∀ e j, ‖v e j‖ ≤ 2 * M) ∧
      ∀ a : I → ℂ, ∑ i : I, ‖a i‖ ≤ M →
        ∃ w : Option (I × Fin 4) → ℝ, (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧
          ∀ j : Fin m, ∑ i : I, a i * D i j = ∑ e, (w e : ℂ) * v e j := by
  let v : Option (I × Fin 4) → Fin m → ℂ := fun e j ↦
    match e with
    | none => 0
    | some (i, ⟨0, _⟩) => ((2 * M : ℝ) : ℂ) * D i j
    | some (i, ⟨1, _⟩) => -((2 * M : ℝ) : ℂ) * D i j
    | some (i, ⟨2, _⟩) => ((2 * M : ℝ) : ℂ) * Complex.I * D i j
    | some (i, ⟨3, _⟩) => -((2 * M : ℝ) : ℂ) * Complex.I * D i j
  have hvB : ∀ e j, ‖v e j‖ ≤ 2 * M := fun e j ↦ by
    have h2M : 0 ≤ 2 * M := by linarith
    match e with
    | none => simp [v, h2M]
    | some (i, ⟨0, _⟩) =>
        dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2M]
        simpa using mul_le_mul_of_nonneg_left (hD i j) h2M
    | some (i, ⟨1, _⟩) =>
        dsimp [v]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h2M]
        simpa using mul_le_mul_of_nonneg_left (hD i j) h2M
    | some (i, ⟨2, _⟩) =>
        dsimp [v]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2M,
          Complex.norm_I, mul_one]
        simpa using mul_le_mul_of_nonneg_left (hD i j) h2M
    | some (i, ⟨3, _⟩) =>
        dsimp [v]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h2M,
          Complex.norm_I, mul_one]
        simpa using mul_le_mul_of_nonneg_left (hD i j) h2M
  refine ⟨v, hvB, fun a ha ↦ ?_⟩
  let part : I × Fin 4 → ℝ := fun p ↦
    match p.2 with
    | ⟨0, _⟩ => max (a p.1).re 0
    | ⟨1, _⟩ => max (-(a p.1).re) 0
    | ⟨2, _⟩ => max (a p.1).im 0
    | ⟨3, _⟩ => max (-(a p.1).im) 0
  have hpart_nn : ∀ p, 0 ≤ part p := fun ⟨i, k⟩ ↦ by
    fin_cases k <;> simp [part]
  have hpart_sum_i : ∀ i : I,
      ∑ k : Fin 4, part (i, k) = |(a i).re| + |(a i).im| := fun i ↦ by
    rw [Fin.sum_univ_four]
    have hr : max (a i).re 0 + max (-(a i).re) 0 = |(a i).re| := by
      rcases le_total 0 (a i).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    have hi : max (a i).im 0 + max (-(a i).im) 0 = |(a i).im| := by
      rcases le_total 0 (a i).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    simp only [part]; linarith
  have hS_le : ∑ p : I × Fin 4, part p ≤ 2 * M := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : I, ∑ k : Fin 4, part (i, k) = ∑ i : I, (|(a i).re| + |(a i).im|) :=
          Finset.sum_congr rfl fun i _ ↦ hpart_sum_i i
      _ ≤ ∑ i : I, (‖a i‖ + ‖a i‖) :=
          Finset.sum_le_sum fun i _ ↦
            add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      _ = 2 * ∑ i : I, ‖a i‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2 * M := by linarith
  let w : Option (I × Fin 4) → ℝ := fun e ↦
    match e with
    | none => 1 - (∑ p : I × Fin 4, part p) / (2 * M)
    | some p => part p / (2 * M)
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦ by
    cases e with
    | none =>
        have : (∑ p : I × Fin 4, part p) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr hS_le
        dsimp [w]; linarith
    | some p => exact div_nonneg (hpart_nn p) (by positivity)
  have hw1 : ∑ e : Option (I × Fin 4), w e = 1 := by
    rw [Fintype.sum_option]
    dsimp [w]
    rw [← Finset.sum_div]
    ring
  refine ⟨w, hw0, hw1, fun j ↦ ?_⟩
  rw [Fintype.sum_option]
  simp only [v, mul_zero, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_four]
  have h2M_ne : ((2 * M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hre : max (a i).re 0 - max (-(a i).re) 0 = (a i).re := by
    rcases le_total 0 (a i).re with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have him : max (a i).im 0 - max (-(a i).im) 0 = (a i).im := by
    rcases le_total 0 (a i).im with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hcoef : ((w (some (i, 0)) : ℂ) * ((2 * M : ℝ) : ℂ) +
      (w (some (i, 1)) : ℂ) * -((2 * M : ℝ) : ℂ) +
      (w (some (i, 2)) : ℂ) * (((2 * M : ℝ) : ℂ) * Complex.I) +
      (w (some (i, 3)) : ℂ) * (-((2 * M : ℝ) : ℂ) * Complex.I)) = a i := by
    simp only [w, part, Complex.ofReal_div]
    have hsimp : ∀ x : ℝ, ((x : ℂ) / ((2 * M : ℝ) : ℂ)) * ((2 * M : ℝ) : ℂ) = (x : ℂ) :=
      fun x ↦ div_mul_cancel₀ _ h2M_ne
    calc
      (((max (a i).re 0 : ℝ) : ℂ) / ((2 * M : ℝ) : ℂ)) * ((2 * M : ℝ) : ℂ) +
          (((max (-(a i).re) 0 : ℝ) : ℂ) / ((2 * M : ℝ) : ℂ)) * -((2 * M : ℝ) : ℂ) +
          (((max (a i).im 0 : ℝ) : ℂ) / ((2 * M : ℝ) : ℂ)) * (((2 * M : ℝ) : ℂ) * Complex.I) +
          (((max (-(a i).im) 0 : ℝ) : ℂ) / ((2 * M : ℝ) : ℂ)) * (-((2 * M : ℝ) : ℂ) * Complex.I)
        = ((max (a i).re 0 : ℝ) : ℂ) - ((max (-(a i).re) 0 : ℝ) : ℂ) +
          (((max (a i).im 0 : ℝ) : ℂ) - ((max (-(a i).im) 0 : ℝ) : ℂ)) * Complex.I := by
          have h1 := hsimp (max (a i).re 0)
          have h2 := hsimp (max (-(a i).re) 0)
          have h3 := hsimp (max (a i).im 0)
          have h4 := hsimp (max (-(a i).im) 0)
          linear_combination h1 - h2 + Complex.I * h3 - Complex.I * h4
      _ = (((max (a i).re 0 - max (-(a i).re) 0 : ℝ) : ℂ)) +
          (((max (a i).im 0 - max (-(a i).im) 0 : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
      _ = ((a i).re : ℂ) + ((a i).im : ℂ) * Complex.I := by rw [hre, him]
      _ = a i := Complex.re_add_im (a i)
  calc
    a i * D i j = ((w (some (i, 0)) : ℂ) * ((2 * M : ℝ) : ℂ) +
        (w (some (i, 1)) : ℂ) * -((2 * M : ℝ) : ℂ) +
        (w (some (i, 2)) : ℂ) * (((2 * M : ℝ) : ℂ) * Complex.I) +
        (w (some (i, 3)) : ℂ) * (-((2 * M : ℝ) : ℂ) * Complex.I)) * D i j := by rw [hcoef]
    _ = _ := by
        dsimp [v]
        ring


/-- Giné–Zinn Rademacher symmetrization inequality for a countable bounded family. -/
lemma symmetrization_iSup_le {Ω Idx : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    [Countable Idx] [Nonempty Idx] (g : Idx → Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg_meas : ∀ idx, Measurable (g idx))
    (hg_nn : ∀ idx x, 0 ≤ g idx x)
    (hg_bd : ∀ idx x, g idx x ≤ B) :
    let μm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
    let Z : (Fin m → Ω) → ℝ := fun ξ ↦
      ⨆ idx : Idx, |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ|
    let W : (Fin m → Ω) → ℝ := fun ξ ↦
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        ⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|
    Integrable Z μm ∧ Integrable W μm ∧ ∫ ξ, Z ξ ∂μm ≤ 2 * ∫ ξ, W ξ ∂μm := by
  intro μm Z W
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have havg_nn : ∀ idx (ξ : Fin m → Ω), 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) := fun idx ξ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hg_nn idx (ξ j))
  have havg_le : ∀ idx (ξ : Fin m → Ω), (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ B := fun idx ξ ↦ by
    calc
      (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hg_bd idx (ξ j)) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hint_nn : ∀ idx, 0 ≤ ∫ x, g idx x ∂μ := fun idx ↦ integral_nonneg fun x ↦ hg_nn idx x
  have hint_le : ∀ idx, ∫ x, g idx x ∂μ ≤ B := fun idx ↦ by
    have hg_int : Integrable (g idx) μ := Integrable.of_bound (hg_meas idx).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn idx x)]; exact hg_bd idx x)
    calc
      ∫ x, g idx x ∂μ ≤ ∫ _, B ∂μ := integral_mono hg_int (integrable_const B) (hg_bd idx)
      _ = B := by simp
  have hZ_meas : Measurable Z := Measurable.iSup fun idx ↦
    continuous_abs.measurable.comp
      (((Finset.measurable_sum Finset.univ fun j _ ↦
        (hg_meas idx).comp (measurable_pi_apply j)).const_mul _).sub measurable_const)
  have hZ_bd : ∀ ξ, ‖Z ξ‖ ≤ B := fun ξ ↦ by
    have hnn : 0 ≤ Z ξ := by
      let idx₀ : Idx := Classical.arbitrary Idx
      refine le_trans (abs_nonneg _) (le_ciSup (f := fun idx : Idx ↦
        |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ|) ?_ idx₀)
      refine ⟨B, ?_⟩
      rintro _ ⟨idx, rfl⟩
      rw [abs_le]
      constructor <;> linarith [havg_nn idx ξ, havg_le idx ξ, hint_nn idx, hint_le idx]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine ciSup_le fun idx ↦ ?_
    rw [abs_le]
    constructor <;> linarith [havg_nn idx ξ, havg_le idx ξ, hint_nn idx, hint_le idx]
  have hZ_int : Integrable Z μm :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable B (Filter.Eventually.of_forall hZ_bd)
  have hW_term_meas : ∀ σ : Fin m → Bool, Measurable fun ξ : Fin m → Ω ↦
      ⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)| :=
    fun σ ↦ Measurable.iSup fun idx ↦
      continuous_abs.measurable.comp
        ((Finset.measurable_sum Finset.univ fun j _ ↦
          ((hg_meas idx).comp (measurable_pi_apply j)).const_mul _).const_mul _)
  have hW_meas : Measurable W :=
    (Finset.measurable_sum Finset.univ fun σ _ ↦ hW_term_meas σ).const_mul _
  have hW_term_bd : ∀ (σ : Fin m → Bool) (ξ : Fin m → Ω),
      0 ≤ (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|) ∧
      (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|) ≤ B :=
    fun σ ξ ↦ by
      have hidx_bd : ∀ idx,
          |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)| ≤ B := fun idx ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
        calc
          (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|
            ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(if σ j then (1 : ℝ) else -1) * g idx (ξ j)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                rw [abs_mul, show |(if σ j then (1 : ℝ) else -1)| = 1 by cases σ j <;> norm_num,
                  one_mul, abs_of_nonneg (hg_nn idx (ξ j))]
                exact hg_bd idx (ξ j)
          _ = B := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      refine ⟨?_, ciSup_le hidx_bd⟩
      let idx₀ : Idx := Classical.arbitrary Idx
      exact le_trans (abs_nonneg _) (le_ciSup (f := fun idx : Idx ↦
        |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|)
        ⟨B, by rintro _ ⟨idx, rfl⟩; exact hidx_bd idx⟩ idx₀)
  have hW_int : Integrable W μm := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hnn : 0 ≤ W ξ := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ ↦ (hW_term_bd σ ξ).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      W ξ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _σ : Fin m → Bool, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ (hW_term_bd σ ξ).2) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          push_cast; rw [inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨hZ_int, hW_int, ?_⟩
  -- Define ghost-sample difference functional D_σ
  let Dσ : (Fin m → Bool) → (Fin m → Ω) × (Fin m → Ω) → ℝ := fun σ p ↦
    ⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m,
      (if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j))|
  let σ₁ : Fin m → Bool := fun _ ↦ true
  have hDσ_meas : ∀ σ, Measurable (Dσ σ) := fun σ ↦ Measurable.iSup fun idx ↦
    continuous_abs.measurable.comp
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (((hg_meas idx).comp ((measurable_pi_apply j).comp measurable_fst)).sub
          ((hg_meas idx).comp ((measurable_pi_apply j).comp measurable_snd))).const_mul _).const_mul
        _)
  have hDσ_bd : ∀ σ p, 0 ≤ Dσ σ p ∧ Dσ σ p ≤ 2 * B := fun σ p ↦ by
    have hidx_bd : ∀ idx, |(m : ℝ)⁻¹ * ∑ j : Fin m,
        (if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j))| ≤ 2 * B := fun idx ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      calc
        (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j))|
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              |(if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (2 * B) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
              rw [abs_mul, show |(if σ j then (1 : ℝ) else -1)| = 1 by cases σ j <;> norm_num,
                one_mul, abs_le]
              constructor <;> linarith [hg_nn idx (p.1 j), hg_bd idx (p.1 j),
                hg_nn idx (p.2 j), hg_bd idx (p.2 j)]
        _ = 2 * B := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    refine ⟨?_, ciSup_le hidx_bd⟩
    let idx₀ : Idx := Classical.arbitrary Idx
    exact le_trans (abs_nonneg _) (le_ciSup (f := fun idx : Idx ↦
      |(m : ℝ)⁻¹ * ∑ j : Fin m,
        (if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j))|)
      ⟨2 * B, by rintro _ ⟨idx, rfl⟩; exact hidx_bd idx⟩ idx₀)
  have hDσ_int : ∀ σ, Integrable (Dσ σ) (μm.prod μm) := fun σ ↦
    Integrable.of_bound (hDσ_meas σ).aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hDσ_bd σ p).1]; exact (hDσ_bd σ p).2)
  -- Step 1: Z ξ ≤ ∫ η, Dσ σ₁ (ξ, η) ∂μm
  have hZ_le_ghost : ∀ ξ : Fin m → Ω, Z ξ ≤ ∫ η, Dσ σ₁ (ξ, η) ∂μm := fun ξ ↦ by
    have hD_η_int : Integrable (fun η ↦ Dσ σ₁ (ξ, η)) μm :=
      Integrable.of_bound
        ((hDσ_meas σ₁).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * B)
        (Filter.Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hDσ_bd σ₁ (ξ, η)).1]; exact (hDσ_bd σ₁ (ξ, η)).2)
    refine ciSup_le fun idx ↦ ?_
    have hη_int_j : ∀ j : Fin m, Integrable (fun η : Fin m → Ω ↦ g idx (η j)) μm := fun j ↦
      Integrable.of_bound ((hg_meas idx).comp (measurable_pi_apply j)).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn idx (η j))]; exact hg_bd idx (η j))
    have hη_eval : ∀ j : Fin m, ∫ η, g idx (η j) ∂μm = ∫ x, g idx x ∂μ := fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) j
      have haes : AEStronglyMeasurable (g idx) (Measure.map (Function.eval j) μm) := by
        rw [hmp.map_eq]; exact (hg_meas idx).aestronglyMeasurable
      have h := integral_map hmp.measurable.aemeasurable haes
      rw [hmp.map_eq] at h
      exact h.symm
    have hmean_eq : (m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ =
        ∫ η, ((m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))) ∂μm := by
      have hint_sum : ∫ η, ((m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))) ∂μm =
          (m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - ∫ x, g idx x ∂μ) := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ (f := fun j (η : Fin m → Ω) ↦ g idx (ξ j) - g idx (η j))
            fun j _ ↦ (integrable_const _).sub (hη_int_j j)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_sub (integrable_const _) (hη_int_j j), integral_const, probReal_univ, one_smul,
          hη_eval j]
      rw [hint_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    have hdiff_int :
        Integrable (fun η ↦ |(m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))|) μm :=
      Integrable.of_bound
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.sub
              ((hg_meas idx).comp (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
        (2 * B) (Filter.Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have h := (hDσ_bd σ₁ (ξ, η)).2
          have hle : |(m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))| ≤ Dσ σ₁ (ξ, η) := by
            have h1 : |(m : ℝ)⁻¹ * ∑ j : Fin m,
                (if σ₁ j then (1 : ℝ) else -1) * (g idx (ξ j) - g idx (η j))| =
                |(m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))| := by
              simp [σ₁]
            rw [← h1]
            exact le_ciSup (f := fun i' : Idx ↦ |(m : ℝ)⁻¹ * ∑ j : Fin m,
              (if σ₁ j then (1 : ℝ) else -1) * (g i' (ξ j) - g i' (η j))|) ⟨2 * B, by
              rintro _ ⟨i', rfl⟩; dsimp only
              rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
              calc
                (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ₁ j then (1 : ℝ) else -1) *
                    (g i' (ξ j) - g i' (η j))|
                  ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(if σ₁ j then (1 : ℝ) else -1) *
                      (g i' (ξ j) - g i' (η j))| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (2 * B) := by
                    refine mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                    simp only [σ₁, ↓reduceIte, one_mul, abs_le]
                    constructor <;> linarith [hg_nn i' (ξ j), hg_bd i' (ξ j),
                      hg_nn i' (η j), hg_bd i' (η j)]
                _ = 2 * B := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]⟩ idx
          exact hle.trans h)
    calc
      |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ|
        = |∫ η, ((m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))) ∂μm| := by rw [hmean_eq]
      _ ≤ ∫ η, |(m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))| ∂μm :=
          abs_integral_le_integral_abs
      _ ≤ ∫ η, Dσ σ₁ (ξ, η) ∂μm := by
          refine integral_mono hdiff_int hD_η_int fun η ↦ ?_
          have h1 : |(m : ℝ)⁻¹ * ∑ j : Fin m,
              (if σ₁ j then (1 : ℝ) else -1) * (g idx (ξ j) - g idx (η j))| =
              |(m : ℝ)⁻¹ * ∑ j : Fin m, (g idx (ξ j) - g idx (η j))| := by simp [σ₁]
          rw [← h1]
          exact le_ciSup (f := fun i' : Idx ↦ |(m : ℝ)⁻¹ * ∑ j : Fin m,
              (if σ₁ j then (1 : ℝ) else -1) * (g i' (ξ j) - g i' (η j))|) ⟨2 * B, by
            rintro _ ⟨i', rfl⟩; dsimp only
            exact (by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
              calc
                (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ₁ j then (1 : ℝ) else -1) *
                    (g i' (ξ j) - g i' (η j))|
                  ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(if σ₁ j then (1 : ℝ) else -1) *
                      (g i' (ξ j) - g i' (η j))| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (2 * B) := by
                    refine mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                    simp only [σ₁, ↓reduceIte, one_mul, abs_le]
                    constructor <;> linarith [hg_nn i' (ξ j), hg_bd i' (ξ j),
                      hg_nn i' (η j), hg_bd i' (η j)]
                _ = 2 * B := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])⟩ idx
  have hZ_int_le : ∫ ξ, Z ξ ∂μm ≤ ∫ p, Dσ σ₁ p ∂(μm.prod μm) := by
    rw [integral_prod (Dσ σ₁) (hDσ_int σ₁)]
    exact integral_mono hZ_int (hDσ_int σ₁).integral_prod_left hZ_le_ghost
  -- Step 2: Sign-swap invariance ∫ Dσ σ = ∫ Dσ σ₁
  have hswap_eq : ∀ σ : Fin m → Bool, ∫ p, Dσ σ p ∂(μm.prod μm) = ∫ p, Dσ σ₁ p ∂(μm.prod μm) := by
    intro σ
    let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin m)
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin m ↦ μ.prod μ) (μm.prod μm) :=
      measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin m) (fun _ ↦ μ) (fun _ ↦ μ)
    have hmid_mp : MeasurePreserving
        (fun (f : Fin m → Ω × Ω) (j : Fin m) ↦ if σ j then f j else Prod.swap (f j))
        (Measure.pi fun _ : Fin m ↦ μ.prod μ) (Measure.pi fun _ : Fin m ↦ μ.prod μ) := by
      refine measurePreserving_pi (fun _ ↦ μ.prod μ) (fun _ ↦ μ.prod μ)
        (f := fun j (x : Ω × Ω) ↦ if σ j then x else Prod.swap x) fun j ↦ ?_
      cases hσ : σ j
      · simpa [hσ] using (Measure.measurePreserving_swap (μ := μ) (ν := μ))
      · simp only [↓reduceIte]
        exact MeasurePreserving.id (μ.prod μ)
    let swapσ : (Fin m → Ω) × (Fin m → Ω) → (Fin m → Ω) × (Fin m → Ω) :=
      fun p ↦ e (fun j ↦ if σ j then e.symm p j else Prod.swap (e.symm p j))
    have hswap_mp : MeasurePreserving swapσ (μm.prod μm) (μm.prod μm) :=
      (he_mp.comp hmid_mp).comp (he_mp.symm e)
    have hcomp : ∀ p, Dσ σ₁ (swapσ p) = Dσ σ p := fun p ↦ by
      dsimp [Dσ, σ₁, swapσ, e]
      congr 1; ext idx; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases hσ : σ j
      · simp [MeasurableEquiv.arrowProdEquivProdArrow, hσ]
      · simp [MeasurableEquiv.arrowProdEquivProdArrow, hσ]
    have haes : AEStronglyMeasurable (Dσ σ₁) (Measure.map swapσ (μm.prod μm)) := by
      rw [hswap_mp.map_eq]; exact (hDσ_meas σ₁).aestronglyMeasurable
    have hmp_int := integral_map hswap_mp.measurable.aemeasurable haes
    rw [hswap_mp.map_eq] at hmp_int
    simpa only [hcomp] using hmp_int.symm
  -- Step 3: Average over σ and apply pointwise triangle inequality Dσ σ (ξ, η) ≤ W_σ ξ + W_σ η
  have havg_eq : ∫ p, Dσ σ₁ p ∂(μm.prod μm) =
      ∫ p, (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Dσ σ p) ∂(μm.prod μm) := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hDσ_int σ]
    simp_rw [hswap_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast; rw [inv_mul_cancel₀ (by positivity), one_mul]
  have hpt_tri : ∀ p : (Fin m → Ω) × (Fin m → Ω),
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Dσ σ p ≤ W p.1 + W p.2 := fun p ↦ by
    have hσ_tri : ∀ σ : Fin m → Bool, Dσ σ p ≤
        (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.1 j)|) +
        (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.2 j)|) :=
      fun σ ↦ by
        have hbdd : ∀ (ξ : Fin m → Ω), BddAbove (Set.range fun idx : Idx ↦
            |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|) := fun ξ ↦ by
          refine ⟨B, ?_⟩
          rintro _ ⟨idx, rfl⟩; dsimp only
          rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
          calc
            (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|
              ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(if σ j then (1 : ℝ) else -1) * g idx (ξ j)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
                rw [abs_mul, show |(if σ j then (1 : ℝ) else -1)| = 1 by cases σ j <;> norm_num,
                  one_mul, abs_of_nonneg (hg_nn idx (ξ j))]
                exact hg_bd idx (ξ j)
            _ = B := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        refine ciSup_le fun idx ↦ ?_
        have hsub : (m : ℝ)⁻¹ * ∑ j : Fin m,
            (if σ j then (1 : ℝ) else -1) * (g idx (p.1 j) - g idx (p.2 j)) =
            ((m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.1 j)) -
            ((m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.2 j)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        rw [hsub]
        exact (abs_sub _ _).trans (add_le_add (le_ciSup (hbdd p.1) idx) (le_ciSup (hbdd p.2) idx))
    calc
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Dσ σ p
        ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
            ((⨆ idx : Idx,
                |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.1 j)|) +
             (⨆ idx : Idx,
                |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (p.2 j)|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_tri σ) (by positivity)
      _ = W p.1 + W p.2 := by dsimp [W]; rw [Finset.sum_add_distrib, mul_add]
  have hW1_int : Integrable (fun p : (Fin m → Ω) × (Fin m → Ω) ↦ W p.1) (μm.prod μm) :=
    hW_int.comp_fst μm
  have hW2_int : Integrable (fun p : (Fin m → Ω) × (Fin m → Ω) ↦ W p.2) (μm.prod μm) :=
    hW_int.comp_snd μm
  have hsum_int : Integrable (fun p ↦ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Dσ σ p) (μm.prod μm) :=
    (integrable_finsetSum _ fun σ _ ↦ hDσ_int σ).const_mul _
  calc
    ∫ ξ, Z ξ ∂μm ≤ ∫ p, Dσ σ₁ p ∂(μm.prod μm) := hZ_int_le
    _ = ∫ p, (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Dσ σ p) ∂(μm.prod μm) := havg_eq
    _ ≤ ∫ p, (W p.1 + W p.2) ∂(μm.prod μm) := integral_mono hsum_int (hW1_int.add hW2_int) hpt_tri
    _ = (∫ p, W p.1 ∂(μm.prod μm)) + (∫ p, W p.2 ∂(μm.prod μm)) := integral_add hW1_int hW2_int
    _ = (∫ ξ, W ξ ∂μm) + (∫ η, W η ∂μm) := by
          rw [integral_prod (fun p ↦ W p.1) hW1_int, integral_prod (fun p ↦ W p.2) hW2_int]
          simp
    _ = 2 * ∫ ξ, W ξ ∂μm := by ring

/-- Jensen inequality for `Real.sqrt` on a probability space. -/
lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf_int : Integrable f ν) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, Real.sqrt (f x) ∂ν ≤ Real.sqrt (∫ x, f x ∂ν) := by
  have hint_nn : 0 ≤ ∫ x, f x ∂ν := integral_nonneg hf_nn
  set c : ℝ := Real.sqrt (∫ x, f x ∂ν)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = ∫ x, f x ∂ν := Real.sq_sqrt hint_nn
  have hsqrt_int : Integrable (fun x ↦ Real.sqrt (f x)) ν := by
    refine Integrable.mono' (hf_int.add (integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (f x) - 1) ^ 2 := sq_nonneg _
    have hsq' : (Real.sqrt (f x)) ^ 2 = f x := Real.sq_sqrt (hf_nn x)
    simp only [Pi.add_apply]; nlinarith
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hzero : ∫ x, f x ∂ν = 0 := by rw [← hc_sq, ← hc0, zero_pow two_ne_zero]
    have hae : f =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hzero
    have hae_s : (fun x ↦ Real.sqrt (f x)) =ᵐ[ν] 0 :=
      hae.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx ⊢; rw [hx, Real.sqrt_zero]
    rw [integral_congr_ae hae_s]; simp only [Pi.zero_apply, integral_zero, ← hc0, le_rfl]
  · have hquad_nn : ∀ x, 0 ≤ f x - 2 * c * Real.sqrt (f x) + c ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt (f x) - c) ^ 2 := sq_nonneg _
      have hsq' : (Real.sqrt (f x)) ^ 2 = f x := Real.sq_sqrt (hf_nn x)
      nlinarith
    have hint_quad : 0 ≤ ∫ x, (f x - 2 * c * Real.sqrt (f x) + c ^ 2) ∂ν :=
      integral_nonneg hquad_nn
    have heq : ∫ x, (f x - 2 * c * Real.sqrt (f x) + c ^ 2) ∂ν =
        (∫ x, f x ∂ν) - 2 * c * (∫ x, Real.sqrt (f x) ∂ν) + c ^ 2 := by
      have h1 : Integrable (fun x ↦ f x - 2 * c * Real.sqrt (f x)) ν :=
        hf_int.sub (hsqrt_int.const_mul (2 * c))
      rw [integral_add h1 (integrable_const (c ^ 2)),
        integral_sub hf_int (hsqrt_int.const_mul (2 * c)), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [heq, ← hc_sq] at hint_quad
    nlinarith

end PaperLib.UniversalDiscretization
