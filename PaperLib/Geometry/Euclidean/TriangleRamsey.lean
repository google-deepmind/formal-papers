module

public import PaperLib.Geometry.Euclidean.GeometricRamsey
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Color Euclidean Ramsey Theorem for Arbitrary Triangles in $\mathbb{R}^3$

Unconditional proof of Theorem 8 of Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus
(1973) under standard Lean axioms: for every non-collinear triangle $T$ in any real inner product
space $V$, every two-coloring of $\mathbb{R}^3$ contains a monochromatic isometric copy of $T$.

## Main declarations

* `EuclideanSpace.exists_isIsometricCopy_triple_finThree`
* `EuclideanSpace.obtuseTriangle_twoColorRamsey_finThree`
* `EuclideanSpace.triangle_twoColorRamsey_finThree`
* `EuclideanSpace.affineTriangle_twoColorRamsey_finThree`
* `EuclideanSpace.hasRamseyArrow_obtuseTriangle_finThree_witness`
* `EuclideanSpace.not_hasRamseyArrow_equilateral_finTwo_witness`

## References

* Panna Gehér, Arsenii Sagdeev, Géza Tóth, *Canonical theorems in geometric Ramsey theory*,
  arXiv:2404.11454 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EuclideanSpace

/-! ### Three-Dimensional Metric, Isometry, and Sphere-Chaining Helpers -/

private lemma finThree_dist_sq_pts (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma finThree_dist_eq_of_sq {a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = r ^ 2) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) = r :=
  (sq_eq_sq₀ dist_nonneg hr).mp ((finThree_dist_sq_pts a₀ a₁ a₂ b₀ b₁ b₂).trans h)

private lemma finThree_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, mul_comm]

private lemma exists_isometry_map_pair {n : ℕ} {p₀ p₁ q₀ q₁ : EuclideanSpace ℝ (Fin n)}
    (hdist : dist p₀ p₁ = dist q₀ q₁) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Isometry f ∧ f p₀ = q₀ ∧ f p₁ = q₁ := by
  let u := p₁ - p₀; let v := q₁ - q₀; let w := u - v
  have huv : ‖u‖ = ‖v‖ := by simpa only [u, v, dist_eq_norm, norm_sub_rev] using hdist
  by_cases hw : w = 0
  · refine ⟨fun z ↦ (z - p₀) + q₀, Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm],
      by simp, ?_⟩
    change u + q₀ = q₁; rw [sub_eq_zero.mp hw]; simp [v]
  · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ z - (2 * inner ℝ z w / ‖w‖ ^ 2) • w
    have hH_iso : Isometry H := by
      refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      have hsub : H x - H y = (x - y) - (2 * inner ℝ (x - y) w / ‖w‖ ^ 2) • w := by
        simp only [H, inner_sub_left]; module
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right]
      have hcancel : -2 * (2 * inner ℝ (x - y) w / ‖w‖ ^ 2 * inner ℝ (x - y) w) +
          (2 * inner ℝ (x - y) w / ‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2 = 0 := by field_simp [hw2]; ring
      linarith
    have hHu : H u = v := by
      have hw_sq : ‖w‖ ^ 2 = 2 * inner ℝ u w := by
        have h1 : ‖w‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by simp [w, norm_sub_sq_real]
        have h2 : inner ℝ u w = ‖u‖ ^ 2 - inner ℝ u v := by simp [w, inner_sub_right]
        linarith [congrArg (· ^ 2) huv]
      have hdiv : 2 * inner ℝ u w / ‖w‖ ^ 2 = 1 := by rw [← hw_sq, div_self hw2]
      simp only [H, hdiv, one_smul, w, sub_sub_cancel]
    refine ⟨fun z ↦ H (z - p₀) + q₀, ?_, by simp [H], ?_⟩
    · have hadd : Isometry (fun z : EuclideanSpace ℝ (Fin n) ↦ z + q₀) :=
        Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
      have hsub : Isometry (fun z : EuclideanSpace ℝ (Fin n) ↦ z - p₀) :=
        Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
      exact hadd.comp (hH_iso.comp hsub)
    · change H u + q₀ = q₁; rw [hHu]; simp [v]

private lemma constant_of_dist_eq_imp_color_eq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {κ : Type*} (c : EuclideanSpace ℝ (Fin n) → κ)
    (hconst : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = d → c x = c y) :
    ∀ x y : EuclideanSpace ℝ (Fin n), c x = c y := by
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin n), 0 < dist x y → dist x y ≤ 2 * d → c x = c y := by
    intro x y hpos hle; set r := dist x y
    set h := Real.sqrt (d ^ 2 - (r / 2) ^ 2)
    have hh2 : h ^ 2 = d ^ 2 - (r / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
    let e₀ := EuclideanSpace.single i₀ (1 : ℝ); let e₁ := EuclideanSpace.single i₁ (1 : ℝ)
    have hnorm2 : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
      have hin : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi01.symm]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hin]; ring
    let p₀ : EuclideanSpace ℝ (Fin n) := 0; let q₀ : EuclideanSpace ℝ (Fin n) := r • e₀
    let m₀ : EuclideanSpace ℝ (Fin n) := (r / 2) • e₀ + h • e₁
    have hdpq : dist p₀ q₀ = dist x y := by
      rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hpos.le,
        PiLp.norm_single, norm_one, mul_one]
    have hdpm : dist p₀ m₀ = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_zero_left, hnorm2]; linarith [hh2])
    have hdqm : dist q₀ m₀ = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_eq_norm, show q₀ - m₀ = (r / 2) • e₀ + (-h) • e₁ from by simp [q₀, m₀]; module,
        hnorm2]; ring_nf; linarith [hh2])
    obtain ⟨Φ, hΦ_iso, hΦp, hΦq⟩ := exists_isometry_map_pair hdpq
    exact (hconst x (Φ m₀) (by rw [← hΦp, hΦ_iso.dist_eq, hdpm])).trans
      (hconst y (Φ m₀) (by rw [← hΦq, hΦ_iso.dist_eq, hdqm])).symm
  intro x y; by_cases hxy : x = y
  · subst hxy; rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x y / d)
  let pts : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ x + ((i : ℝ) / (k + 1 : ℝ)) • (y - x)
  have hpts_chain : ∀ i ≤ k + 1, c (pts i) = c x := fun i hi ↦ by
    induction i with
    | zero => simp [pts]
    | succ i ih =>
      have hstep_dist : dist (pts i) (pts (i + 1)) = dist x y / (k + 1 : ℝ) := by
        have hdiff : pts i - pts (i + 1) = (-(1 / ((k : ℝ) + 1))) • (y - x) := by
          simp only [pts, Nat.cast_add, Nat.cast_one]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, one_div]; ring
      have hle_d : dist (pts i) (pts (i + 1)) ≤ 2 * d := by
        rw [hstep_dist]; have hlt : dist x y < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
        have h1 : dist x y / ((k : ℝ) + 1) ≤ d :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      exact (hstep (pts i) (pts (i + 1))
        (by rw [hstep_dist]; exact div_pos (dist_pos.mpr hxy) (by positivity))
        hle_d).symm.trans (ih (Nat.le_of_succ_le hi))
  have hlast : pts (k + 1) = y := by simp [pts, div_self (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [← hlast]; exact (hpts_chain (k + 1) le_rfl).symm

/-! ### Collinearity and Planar Realization of Inner-Product Triples -/

private lemma isIsometricCopy_pair_of_dist_eq {M N : Type*} [MetricSpace M] [MetricSpace N]
    {p₀ p₁ : M} {q₀ q₁ : N} (h : dist p₀ p₁ = dist q₀ q₁) :
    Metric.IsIsometricCopy ({p₀, p₁} : Set M) ({q₀, q₁} : Set N) := by
  classical
  by_cases hp : p₀ = p₁
  · have hq : q₀ = q₁ := dist_eq_zero.mp (by rw [← h, hp, dist_self])
    subst hp; subst hq
    simp only [Set.pair_eq_singleton]
    refine Metric.isIsometricCopy_iff_dist.mpr ⟨fun _ ↦ ⟨q₀, rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩ _; exact Subtype.ext (hx.trans hy.symm)
    · rintro ⟨y, rfl⟩; exact ⟨⟨p₀, rfl⟩, rfl⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩; subst hx; subst hy; simp
  · have hq : q₀ ≠ q₁ := fun hq0 ↦ hp (dist_eq_zero.mp (by rw [h, hq0, dist_self]))
    let f : ({p₀, p₁} : Set M) → ({q₀, q₁} : Set N) :=
      fun x ↦ if (x : M) = p₀ then ⟨q₀, by simp⟩ else ⟨q₁, by simp⟩
    refine Metric.isIsometricCopy_iff_dist.mpr ⟨f, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩ hxy
      · rfl
      · simp [f, Ne.symm hp, hq] at hxy
      · simp [f, Ne.symm hp, hq.symm] at hxy
      · rfl
    · rintro ⟨y, rfl | rfl⟩
      · exact ⟨⟨p₀, by simp⟩, by simp [f]⟩
      · exact ⟨⟨p₁, by simp⟩, by simp [f, Ne.symm hp]⟩
    · rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩
      · simp [f]
      · simp [f, Ne.symm hp, Subtype.dist_eq, h]
      · simpa [f, Ne.symm hp, Subtype.dist_eq, dist_comm] using h.symm
      · simp [f, Ne.symm hp]

private lemma isIsometricCopy_triple_of_dist_eq_all {M N : Type*} [MetricSpace M] [MetricSpace N]
    {p₀ p₁ p₂ : M} {q₀ q₁ q₂ : N}
    (h₀₁ : dist p₀ p₁ = dist q₀ q₁) (h₀₂ : dist p₀ p₂ = dist q₀ q₂)
    (h₁₂ : dist p₁ p₂ = dist q₁ q₂) :
    Metric.IsIsometricCopy ({p₀, p₁, p₂} : Set M) ({q₀, q₁, q₂} : Set N) := by
  by_cases hp01 : p₀ = p₁
  · have hq01 : q₀ = q₁ := dist_eq_zero.mp (by rw [← h₀₁, hp01, dist_self])
    subst hp01; subst hq01
    have hp_set : ({p₀, p₀, p₂} : Set M) = {p₀, p₂} := by ext x; simp
    have hq_set : ({q₀, q₀, q₂} : Set N) = {q₀, q₂} := by ext x; simp
    rw [hp_set, hq_set]; exact isIsometricCopy_pair_of_dist_eq h₀₂
  by_cases hp02 : p₀ = p₂
  · have hq02 : q₀ = q₂ := dist_eq_zero.mp (by rw [← h₀₂, hp02, dist_self])
    subst hp02; subst hq02
    have hp_set : ({p₀, p₁, p₀} : Set M) = {p₀, p₁} := by ext x; simp [or_comm]
    have hq_set : ({q₀, q₁, q₀} : Set N) = {q₀, q₁} := by ext x; simp [or_comm]
    rw [hp_set, hq_set]; exact isIsometricCopy_pair_of_dist_eq h₀₁
  by_cases hp12 : p₁ = p₂
  · have hq12 : q₁ = q₂ := dist_eq_zero.mp (by rw [← h₁₂, hp12, dist_self])
    subst hp12; subst hq12
    have hp_set : ({p₀, p₁, p₁} : Set M) = {p₀, p₁} := by ext x; simp
    have hq_set : ({q₀, q₁, q₁} : Set N) = {q₀, q₁} := by ext x; simp
    rw [hp_set, hq_set]; exact isIsometricCopy_pair_of_dist_eq h₀₁
  exact Metric.isIsometricCopy_triple_of_dist_eq hp01 hp02 hp12 h₀₁ h₀₂ h₁₂

private lemma dist_sq_polar_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p₀ p₁ p₂ : V) :
    dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2 = 2 * inner ℝ (p₁ - p₀) (p₂ - p₀) := by
  have hsub : p₁ - p₂ = (p₁ - p₀) - (p₂ - p₀) := by abel
  have h1 := norm_sub_sq_real (p₁ - p₀) (p₂ - p₀)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev p₀ p₁, norm_sub_rev p₀ p₂, hsub, h1]
  ring

private lemma collinear_triple_iff_inner_sq_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p₀ p₁ p₂ : V) :
    Collinear ℝ ({p₀, p₁, p₂} : Set V) ↔
      inner ℝ (p₁ - p₀) (p₂ - p₀) ^ 2 = ‖p₁ - p₀‖ ^ 2 * ‖p₂ - p₀‖ ^ 2 := by
  refine ⟨fun hcol ↦ ?_, fun hsq ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (collinear_iff_of_mem (k := ℝ) (p₀ := p₀) (by simp)).mp hcol
    obtain ⟨r₁, hr₁⟩ := hw p₁ (by simp)
    obtain ⟨r₂, hr₂⟩ := hw p₂ (by simp)
    have hu : p₁ - p₀ = r₁ • w := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
    have hv : p₂ - p₀ = r₂ • w := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
    rw [hu, hv, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    ring
  · set u := p₁ - p₀
    set v := p₂ - p₀
    by_cases hu : u = 0
    · have hp : p₁ = p₀ := sub_eq_zero.mp hu
      subst hp
      have hset : ({p₁, p₁, p₂} : Set V) = {p₁, p₂} := by ext x; simp
      rw [hset]; exact collinear_pair ℝ p₁ p₂
    · have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
      let z : V := (‖u‖ ^ 2) • v - inner ℝ u v • u
      have hz_sq : ‖z‖ ^ 2 = 0 := by
        dsimp only [z]
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          real_inner_smul_left, real_inner_smul_right]
        simp only [mul_pow, sq_abs]
        have hcomm : inner ℝ v u = inner ℝ u v := real_inner_comm u v
        rw [hcomm]
        linear_combination ‖u‖ ^ 2 * hsq.symm
      have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz_sq)
      have hv_eq : v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
        have h1 : (‖u‖ ^ 2) • v = inner ℝ u v • u := sub_eq_zero.mp hz0
        calc v = (‖u‖ ^ 2)⁻¹ • ((‖u‖ ^ 2) • v) := by rw [inv_smul_smul₀ hu2.ne']
          _ = (‖u‖ ^ 2)⁻¹ • (inner ℝ u v • u) := by rw [h1]
          _ = (inner ℝ u v / ‖u‖ ^ 2) • u := by rw [smul_smul, div_eq_inv_mul]
      refine (collinear_iff_of_mem (k := ℝ) (p₀ := p₀) (by simp)).mpr ⟨u, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [u]⟩
      · exact ⟨inner ℝ u v / ‖u‖ ^ 2, by rw [vadd_eq_add, ← hv_eq]; simp [v]⟩

private lemma collinear_triple_iff_dist_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p₀ p₁ p₂ : V) :
    Collinear ℝ ({p₀, p₁, p₂} : Set V) ↔
      (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 =
        4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 := by
  rw [collinear_triple_iff_inner_sq_eq, dist_sq_polar_real, dist_eq_norm, dist_eq_norm,
    norm_sub_rev p₀ p₁, norm_sub_rev p₀ p₂]
  constructor <;> intro h <;> linarith

private lemma heron_pos_of_not_collinear {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p₀ p₁ p₂ : V} (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set V)) :
    0 < 4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 -
      (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 := by
  have hne : (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 ≠
      4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 :=
    fun h ↦ hnc ((collinear_triple_iff_dist_sq p₀ p₁ p₂).mpr h)
  have hcs := abs_real_inner_le_norm (p₁ - p₀) (p₂ - p₀)
  have hcs_sq : inner ℝ (p₁ - p₀) (p₂ - p₀) ^ 2 ≤ ‖p₁ - p₀‖ ^ 2 * ‖p₂ - p₀‖ ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg _) hcs
    simpa [sq, mul_mul_mul_comm] using h1
  have hle : (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 ≤
      4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 := by
    rw [dist_sq_polar_real, dist_eq_norm, dist_eq_norm, norm_sub_rev p₀ p₁, norm_sub_rev p₀ p₂]
    linarith
  exact sub_pos.mpr (lt_of_le_of_ne hle hne)

private lemma pairwise_ne_and_strict_tri_of_not_collinear {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p₀ p₁ p₂ : V} (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set V)) :
    p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ dist p₁ p₂ < dist p₀ p₁ + dist p₀ p₂ := by
  have hheron := heron_pos_of_not_collinear hnc
  set a := dist p₀ p₁; set b := dist p₀ p₂; set c := dist p₁ p₂
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have ha0 : a = 0 := dist_eq_zero.mpr h
    rw [ha0] at hheron; linarith [sq_nonneg (b ^ 2 - c ^ 2)]
  have hp02 : p₀ ≠ p₂ := fun h ↦ by
    have hb0 : b = 0 := dist_eq_zero.mpr h
    rw [hb0] at hheron; linarith [sq_nonneg (a ^ 2 - c ^ 2)]
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have hc0 : c = 0 := dist_eq_zero.mpr h
    rw [hc0] at hheron
    have hsq : 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - 0 ^ 2) ^ 2 = -(a ^ 2 - b ^ 2) ^ 2 := by ring
    linarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have htri : c ≤ a + b := dist_triangle_left p₁ p₂ p₀
  have hc_ne : c ≠ a + b := fun h ↦ by
    rw [h] at hheron
    have h0 : 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - (a + b) ^ 2) ^ 2 = 0 := by ring
    linarith
  exact ⟨hp01, hp02, hp12, lt_of_le_of_ne htri hc_ne⟩

/-- Every triple of points in a real inner product space $V$ admits a planar realization in
$\mathbb{R}^3$ matching all pairwise distances, preserving collinearity, and forming a metric
isometric copy. -/
theorem exists_isIsometricCopy_triple_finThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p₀ p₁ p₂ : V) :
    ∃ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
      dist q₀ q₁ = dist p₀ p₁ ∧ dist q₀ q₂ = dist p₀ p₂ ∧ dist q₁ q₂ = dist p₁ p₂ ∧
      (Collinear ℝ ({q₀, q₁, q₂} : Set (EuclideanSpace ℝ (Fin 3))) ↔
        Collinear ℝ ({p₀, p₁, p₂} : Set V)) ∧
      Metric.IsIsometricCopy ({p₀, p₁, p₂} : Set V) {q₀, q₁, q₂} := by
  set c := dist p₀ p₁; set b := dist p₀ p₂; set a := dist p₁ p₂
  by_cases hp01 : p₀ = p₁
  · have hc0 : c = 0 := dist_eq_zero.mpr hp01
    have hab : a = b := by simp [a, b, hp01]
    let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let q₂ : EuclideanSpace ℝ (Fin 3) := !₂[b, 0, 0]
    have hd01 : dist q₀ q₁ = c := by rw [hc0]; exact dist_self q₀
    have hd02 : dist q₀ q₂ = b := finThree_dist_eq_of_sq dist_nonneg (by ring)
    have hd12 : dist q₁ q₂ = a := by rw [hab]; exact hd02
    refine ⟨q₀, q₁, q₂, hd01, hd02, hd12, ?_,
      isIsometricCopy_triple_of_dist_eq_all hd01.symm hd02.symm hd12.symm⟩
    rw [collinear_triple_iff_dist_sq, collinear_triple_iff_dist_sq]
    have hq_lhs : (dist q₀ q₁ ^ 2 + dist q₀ q₂ ^ 2 - dist q₁ q₂ ^ 2) ^ 2 =
        (c ^ 2 + b ^ 2 - a ^ 2) ^ 2 := by rw [hd01, hd02, hab]
    have hq_rhs : 4 * dist q₀ q₁ ^ 2 * dist q₀ q₂ ^ 2 = 4 * c ^ 2 * b ^ 2 := by rw [hd01, hd02]
    have hp_lhs : (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 =
        (c ^ 2 + b ^ 2 - a ^ 2) ^ 2 := rfl
    have hp_rhs : 4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 = 4 * c ^ 2 * b ^ 2 := rfl
    rw [hq_lhs, hq_rhs, hp_lhs, hp_rhs]
  · have hc_pos : 0 < c := dist_pos.mpr hp01
    let x₂ : ℝ := (c ^ 2 + b ^ 2 - a ^ 2) / (2 * c)
    have hcx₂ : c * x₂ = inner ℝ (p₁ - p₀) (p₂ - p₀) := by
      have hpol := dist_sq_polar_real p₀ p₁ p₂
      have hmul : 2 * c * x₂ = c ^ 2 + b ^ 2 - a ^ 2 := by
        dsimp only [x₂]; field_simp [hc_pos.ne']
      linarith
    have hx₂_le : x₂ ^ 2 ≤ b ^ 2 := by
      have hcs := abs_real_inner_le_norm (p₁ - p₀) (p₂ - p₀)
      have h1 : (c * x₂) ^ 2 ≤ (c * b) ^ 2 := by
        rw [hcx₂, show c * b = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ from by
          simp [c, b, dist_eq_norm, norm_sub_rev]]
        have h2 := mul_self_le_mul_self (abs_nonneg _) hcs
        simpa [sq] using h2
      have hdiff : 0 ≤ c ^ 2 * (b ^ 2 - x₂ ^ 2) := by
        linarith [show (c * x₂) ^ 2 = c ^ 2 * x₂ ^ 2 from by ring,
          show (c * b) ^ 2 = c ^ 2 * b ^ 2 from by ring]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff (pow_pos hc_pos 2))
    let y₂ : ℝ := Real.sqrt (b ^ 2 - x₂ ^ 2)
    have hy₂_sq : y₂ ^ 2 = b ^ 2 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂_le)
    let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[c, 0, 0]
    let q₂ : EuclideanSpace ℝ (Fin 3) := !₂[x₂, y₂, 0]
    have hd01 : dist q₀ q₁ = c := finThree_dist_eq_of_sq hc_pos.le (by ring)
    have hd02 : dist q₀ q₂ = b :=
      finThree_dist_eq_of_sq dist_nonneg (by ring_nf; linarith [hy₂_sq])
    have hd12 : dist q₁ q₂ = a := finThree_dist_eq_of_sq dist_nonneg (by
      have h2cx : 2 * c * x₂ = c ^ 2 + b ^ 2 - a ^ 2 := by
        dsimp only [x₂]; field_simp [hc_pos.ne']
      calc (c - x₂) ^ 2 + (0 - y₂) ^ 2 + (0 - 0) ^ 2
          = c ^ 2 - 2 * c * x₂ + (x₂ ^ 2 + y₂ ^ 2) := by ring
        _ = a ^ 2 := by linarith [hy₂_sq, h2cx])
    refine ⟨q₀, q₁, q₂, hd01, hd02, hd12, ?_,
      isIsometricCopy_triple_of_dist_eq_all hd01.symm hd02.symm hd12.symm⟩
    rw [collinear_triple_iff_dist_sq, collinear_triple_iff_dist_sq]
    have hq_lhs : (dist q₀ q₁ ^ 2 + dist q₀ q₂ ^ 2 - dist q₁ q₂ ^ 2) ^ 2 =
        (c ^ 2 + b ^ 2 - a ^ 2) ^ 2 := by rw [hd01, hd02, hd12]
    have hq_rhs : 4 * dist q₀ q₁ ^ 2 * dist q₀ q₂ ^ 2 = 4 * c ^ 2 * b ^ 2 := by rw [hd01, hd02]
    have hp_lhs : (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 =
        (c ^ 2 + b ^ 2 - a ^ 2) ^ 2 := rfl
    have hp_rhs : 4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 = 4 * c ^ 2 * b ^ 2 := rfl
    rw [hq_lhs, hq_rhs, hp_lhs, hp_rhs]

/-! ### Polar Bipyramid Geometry and Obtuse Triangle Ramsey Theorem -/

private noncomputable def polarPt (r θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos θ, r * Real.sin θ, 0]

private lemma dist_apex_polarPt {r z s : ℝ} (hs : 0 ≤ s) (hsq : r ^ 2 + z ^ 2 = s ^ 2)
    (θ : ℝ) : dist (!₂[(0 : ℝ), 0, z] : EuclideanSpace ℝ (Fin 3)) (polarPt r θ) = s := by
  refine finThree_dist_eq_of_sq hs ?_
  calc (0 - r * Real.cos θ) ^ 2 + (0 - r * Real.sin θ) ^ 2 + (z - 0) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + z ^ 2 := by ring
    _ = r ^ 2 * 1 + z ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = s ^ 2 := by linarith

private lemma dist_polarPt_eq {r₁ r₂ θ₁ θ₂ s : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hs : 0 ≤ s)
    (hcos : Real.cos (θ₂ - θ₁) = (r₁ ^ 2 + r₂ ^ 2 - s ^ 2) / (2 * r₁ * r₂)) :
    dist (polarPt r₁ θ₁) (polarPt r₂ θ₂) = s := by
  refine finThree_dist_eq_of_sq hs ?_
  have hprod : 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) = r₁ ^ 2 + r₂ ^ 2 - s ^ 2 := by
    rw [hcos]; field_simp [hr₁.ne', hr₂.ne']
  calc (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 +
        (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2 + (0 - 0) ^ 2
      = r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) +
          r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
          2 * r₁ * r₂ * (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) := by ring
    _ = r₁ ^ 2 * 1 + r₂ ^ 2 * 1 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
    _ = s ^ 2 := by linarith

private lemma arccos_lt_pi_div_two_of_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.arccos x < Real.pi / 2 := by
  by_contra hge
  push Not at hge
  have hle_pi : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
  have hcos_nonpos : Real.cos (Real.arccos x) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
  rw [Real.cos_arccos (by linarith) hx1] at hcos_nonpos
  linarith

private lemma sum_arccos_law_of_cosines_eq_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hobt : a ^ 2 + b ^ 2 < c ^ 2) (htri : c < a + b) :
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) +
      Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) +
      Real.arccos ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)) = Real.pi := by
  have hbc : b < c := by
    have : b ^ 2 < c ^ 2 := by linarith [pow_pos ha 2]
    exact lt_of_pow_lt_pow_left₀ 2 hc.le this
  have hac : a < c := by
    have : a ^ 2 < c ^ 2 := by linarith [pow_pos hb 2]
    exact lt_of_pow_lt_pow_left₀ 2 hc.le this
  set cab := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  set cbc := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)
  set cca := (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)
  have hcab_gt : -1 < cab := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : c ^ 2 < (a + b) ^ 2 := pow_lt_pow_left₀ htri hc.le (by decide)
    have hexp : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
    linarith
  have hcab_lt : cab < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hcbc_pos : 0 < cbc := by
    have ha_sq : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ hac ha.le (by decide)
    exact div_pos (by linarith [pow_pos hb 2]) (by positivity)
  have hcbc_lt : cbc < 1 := (div_lt_one (by positivity)).mpr (by
    have hcb : c - b < a := by linarith
    have hsq : (c - b) ^ 2 < a ^ 2 := pow_lt_pow_left₀ hcb (by linarith) (by decide)
    have hexp : (c - b) ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c := by ring
    linarith)
  have hcca_pos : 0 < cca := by
    have hb_sq : b ^ 2 < c ^ 2 := pow_lt_pow_left₀ hbc hb.le (by decide)
    exact div_pos (by linarith [pow_pos ha 2]) (by positivity)
  have hcca_lt : cca < 1 := (div_lt_one (by positivity)).mpr (by
    have hca : c - a < b := by linarith
    have hsq : (c - a) ^ 2 < b ^ 2 := pow_lt_pow_left₀ hca (by linarith) (by decide)
    have hexp : (c - a) ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a := by ring
    linarith)
  set α := Real.arccos cab
  set β := Real.arccos cbc
  set γ := Real.arccos cca
  have hα_pos : 0 ≤ α := Real.arccos_nonneg cab
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr hcab_gt
  have hβ_pos : 0 < β := Real.arccos_pos.mpr hcbc_lt
  have hβ_lt : β < Real.pi / 2 := arccos_lt_pi_div_two_of_pos hcbc_pos hcbc_lt.le
  have hγ_pos : 0 < γ := Real.arccos_pos.mpr hcca_lt
  have hγ_lt : γ < Real.pi / 2 := arccos_lt_pi_div_two_of_pos hcca_pos hcca_lt.le
  suffices h : β + γ = Real.pi - α by linarith
  refine Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
  rw [Real.cos_add, Real.cos_pi_sub, Real.cos_arccos hcab_gt.le (by linarith),
    Real.cos_arccos (by linarith) hcbc_lt.le, Real.cos_arccos (by linarith) hcca_lt.le,
    Real.sin_arccos, Real.sin_arccos]
  set Δ : ℝ := 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2
  have hΔ_nonneg : 0 ≤ Δ := by
    have hfac : Δ = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
      dsimp only [Δ]; ring
    rw [hfac]
    have h1 : 0 < a + b + c := by linarith
    have h2 : 0 < a + b - c := by linarith
    have h3 : 0 < a - b + c := by linarith
    have h4 : 0 < -a + b + c := by linarith
    positivity
  have h1_cbc : 0 ≤ 1 - cbc ^ 2 := by
    have : cbc ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hcbc_lt hcbc_pos.le (by decide)
    linarith
  have hprod_sq : (1 - cbc ^ 2) * (1 - cca ^ 2) = (Δ / (4 * a * b * c ^ 2)) ^ 2 := by
    dsimp only [cbc, cca, Δ]
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  have hsqrt : Real.sqrt (1 - cbc ^ 2) * Real.sqrt (1 - cca ^ 2) = Δ / (4 * a * b * c ^ 2) := by
    rw [← Real.sqrt_mul h1_cbc, hprod_sq, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  dsimp only [cab, cbc, cca, Δ]
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

private lemma exists_obtuse_bipyramid_params {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hc_sq : a ^ 2 + b ^ 2 < c ^ 2) (hc_lt : c < a + b) :
    ∃ (m : ℕ) (zD raD rbD rcD α β γ : ℝ),
      0 < zD ∧ 0 < raD ∧ 0 < rbD ∧ 0 < rcD ∧
      raD ^ 2 + zD ^ 2 = a ^ 2 ∧ rbD ^ 2 + zD ^ 2 = b ^ 2 ∧ rcD ^ 2 + zD ^ 2 = c ^ 2 ∧
      Real.cos α = (raD ^ 2 + rbD ^ 2 - c ^ 2) / (2 * raD * rbD) ∧
      Real.cos β = (rbD ^ 2 + rcD ^ 2 - a ^ 2) / (2 * rbD * rcD) ∧
      Real.cos γ = (rcD ^ 2 + raD ^ 2 - b ^ 2) / (2 * rcD * raD) ∧
      α + β + γ + 2 * (m : ℝ) * (Real.pi - α) = 2 * Real.pi := by
  have hab_sq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
  have hb_lt_c : b < c := lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith [pow_pos ha 2])
  let ra : ℝ → ℝ := fun z ↦ Real.sqrt (a ^ 2 - z ^ 2)
  let rb : ℝ → ℝ := fun z ↦ Real.sqrt (b ^ 2 - z ^ 2)
  let rc : ℝ → ℝ := fun z ↦ Real.sqrt (c ^ 2 - z ^ 2)
  have hra_cont : Continuous ra := Continuous.sqrt (by fun_prop)
  have hrb_cont : Continuous rb := Continuous.sqrt (by fun_prop)
  have hrc_cont : Continuous rc := Continuous.sqrt (by fun_prop)
  have hra0 : ra 0 = a := by simp [ra, Real.sqrt_sq ha.le]
  have hrb0 : rb 0 = b := by simp [rb, Real.sqrt_sq hb.le]
  have hrc0 : rc 0 = c := by simp [rc, Real.sqrt_sq hc.le]
  have hg_a : ra a + rb a < c := by
    have hra_a : ra a = 0 := by simp [ra]
    have hrb_a_le : rb a ≤ b := by
      simpa only [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt (by linarith [pow_pos ha 2] :
        b ^ 2 - a ^ 2 ≤ b ^ 2)
    linarith
  have hg_0 : c < ra 0 + rb 0 := by rw [hra0, hrb0]; exact hc_lt
  obtain ⟨z₁, ⟨hz₁_nonneg, hz₁_le_a⟩, hz₁_eq_raw⟩ :=
    intermediate_value_Icc' (f := fun z ↦ ra z + rb z) ha.le
      (hra_cont.add hrb_cont).continuousOn ⟨hg_a.le, hg_0.le⟩
  have hz₁_eq : ra z₁ + rb z₁ = c := hz₁_eq_raw
  have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁_nonneg fun h ↦ by subst h; linarith
  have hz₁_lt_a : z₁ < a := lt_of_le_of_ne hz₁_le_a fun h ↦ by subst h; linarith
  have hz₁_sq_lt_a : z₁ ^ 2 < a ^ 2 := pow_lt_pow_left₀ hz₁_lt_a hz₁_pos.le (by decide)
  have hra_z₁_sq : ra z₁ ^ 2 = a ^ 2 - z₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hrb_z₁_sq : rb z₁ ^ 2 = b ^ 2 - z₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hra_z₁_pos : 0 < ra z₁ := Real.sqrt_pos.mpr (by linarith)
  have hrb_z₁_pos : 0 < rb z₁ := Real.sqrt_pos.mpr (by linarith)
  have hra_z₁_lt : ra z₁ < a :=
    lt_of_pow_lt_pow_left₀ 2 ha.le (by linarith [pow_pos hz₁_pos 2])
  have hrb_z₁_lt : rb z₁ < b :=
    lt_of_pow_lt_pow_left₀ 2 hb.le (by linarith [pow_pos hz₁_pos 2])
  have hc2_z₁ : c ^ 2 - a ^ 2 - b ^ 2 = 2 * (ra z₁ * rb z₁) - 2 * z₁ ^ 2 := by
    have hsq : (ra z₁ + rb z₁) ^ 2 = c ^ 2 := by rw [hz₁_eq]
    have hexp : (ra z₁ + rb z₁) ^ 2 = ra z₁ ^ 2 + rb z₁ ^ 2 + 2 * (ra z₁ * rb z₁) := by ring
    linarith
  have hz_props : ∀ z ∈ Set.Icc 0 z₁,
      0 < ra z ∧ 0 < rb z ∧ 0 < rc z ∧
      ra z ^ 2 = a ^ 2 - z ^ 2 ∧ rb z ^ 2 = b ^ 2 - z ^ 2 ∧ rc z ^ 2 = c ^ 2 - z ^ 2 ∧
      ra z₁ ≤ ra z ∧ rb z₁ ≤ rb z ∧ c ≤ ra z + rb z := by
    rintro z ⟨hz0, hz1⟩
    have hz_sq : z ^ 2 ≤ z₁ ^ 2 := pow_le_pow_left₀ hz0 hz1 2
    have h1 : 0 < a ^ 2 - z ^ 2 := by linarith
    have h2 : 0 < b ^ 2 - z ^ 2 := by linarith
    have h3 : 0 < c ^ 2 - z ^ 2 := by linarith [pow_pos hb 2]
    have hle_a : ra z₁ ≤ ra z := Real.sqrt_le_sqrt (by linarith)
    have hle_b : rb z₁ ≤ rb z := Real.sqrt_le_sqrt (by linarith)
    exact ⟨Real.sqrt_pos.mpr h1, Real.sqrt_pos.mpr h2, Real.sqrt_pos.mpr h3,
      Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, Real.sq_sqrt h3.le,
      hle_a, hle_b, by linarith⟩
  let cab : ℝ → ℝ := fun z ↦ (ra z ^ 2 + rb z ^ 2 - c ^ 2) / (2 * ra z * rb z)
  let cbc : ℝ → ℝ := fun z ↦ (rb z ^ 2 + rc z ^ 2 - a ^ 2) / (2 * rb z * rc z)
  let cca : ℝ → ℝ := fun z ↦ (rc z ^ 2 + ra z ^ 2 - b ^ 2) / (2 * rc z * ra z)
  have hcos_bounds : ∀ z ∈ Set.Icc 0 z₁,
      -1 ≤ cab z ∧ cab z < 0 ∧ 0 < cbc z ∧ cbc z < 1 ∧ 0 < cca z ∧ cca z < 1 := by
    intro z hz
    obtain ⟨hra_p, hrb_p, hrc_p, hra2, hrb2, hrc2, hra_ge, hrb_ge, hsum_ge⟩ := hz_props z hz
    have hcab_lo : -1 ≤ cab z := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : c ^ 2 ≤ (ra z + rb z) ^ 2 := pow_le_pow_left₀ hc.le hsum_ge 2
      have hexp : (ra z + rb z) ^ 2 = ra z ^ 2 + rb z ^ 2 + 2 * ra z * rb z := by ring
      linarith
    have hcab_hi : cab z < 0 := div_neg_of_neg_of_pos
      (by linarith [sq_nonneg z]) (by positivity)
    have hcbc_lo : 0 < cbc z := by
      have hnum : 0 < rb z ^ 2 + rc z ^ 2 - a ^ 2 := by linarith [pow_pos hrb_p 2]
      exact div_pos hnum (by positivity)
    have hcbc_hi : cbc z < 1 := by
      rw [div_lt_one (by positivity)]
      have hm1 : ra z₁ * rb z₁ < a * rb z := by
        calc ra z₁ * rb z₁ < a * rb z₁ := mul_lt_mul_of_pos_right hra_z₁_lt hrb_z₁_pos
          _ ≤ a * rb z := mul_le_mul_of_nonneg_left hrb_ge ha.le
      have hlt1 : c ^ 2 - a ^ 2 - b ^ 2 < 2 * (a * rb z) := by
        linarith [pow_pos hz₁_pos 2]
      have hrc_lt : rc z ^ 2 < (a + rb z) ^ 2 := by
        have hexp : (a + rb z) ^ 2 = a ^ 2 + rb z ^ 2 + 2 * (a * rb z) := by ring
        linarith
      have hrc_lt' : rc z < a + rb z :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hrc_lt
      have hrc_gt : rb z < rc z := by
        have hrb_sq : rb z ^ 2 < rc z ^ 2 := by linarith [pow_pos ha 2]
        exact lt_of_pow_lt_pow_left₀ 2 hrc_p.le hrb_sq
      have hsub_sq : (rc z - rb z) ^ 2 < a ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
      have hexp2 : (rc z - rb z) ^ 2 = rb z ^ 2 + rc z ^ 2 - 2 * rb z * rc z := by ring
      linarith
    have hcca_lo : 0 < cca z := by
      have hnum : 0 < rc z ^ 2 + ra z ^ 2 - b ^ 2 := by linarith [pow_pos hra_p 2]
      exact div_pos hnum (by positivity)
    have hcca_hi : cca z < 1 := by
      rw [div_lt_one (by positivity)]
      have hm1 : ra z₁ * rb z₁ < ra z * b := by
        calc ra z₁ * rb z₁ < ra z₁ * b := mul_lt_mul_of_pos_left hrb_z₁_lt hra_z₁_pos
          _ ≤ ra z * b := mul_le_mul_of_nonneg_right hra_ge hb.le
      have hlt1 : c ^ 2 - a ^ 2 - b ^ 2 < 2 * (b * ra z) := by
        linarith [pow_pos hz₁_pos 2, show ra z * b = b * ra z from mul_comm _ _]
      have hrc_lt : rc z ^ 2 < (b + ra z) ^ 2 := by
        have hexp : (b + ra z) ^ 2 = b ^ 2 + ra z ^ 2 + 2 * (b * ra z) := by ring
        linarith
      have hrc_lt' : rc z < b + ra z :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hrc_lt
      have hrc_gt : ra z < rc z := by
        have hra_sq : ra z ^ 2 < rc z ^ 2 := by linarith [pow_pos hb 2]
        exact lt_of_pow_lt_pow_left₀ 2 hrc_p.le hra_sq
      have hsub_sq : (rc z - ra z) ^ 2 < b ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
      have hexp2 : (rc z - ra z) ^ 2 = rc z ^ 2 + ra z ^ 2 - 2 * rc z * ra z := by ring
      linarith
    exact ⟨hcab_lo, hcab_hi, hcbc_lo, hcbc_hi, hcca_lo, hcca_hi⟩
  let αab : ℝ → ℝ := fun z ↦ Real.arccos (cab z)
  let αbc : ℝ → ℝ := fun z ↦ Real.arccos (cbc z)
  let αca : ℝ → ℝ := fun z ↦ Real.arccos (cca z)
  have hcab0_gt : -1 < cab 0 := by
    rw [lt_div_iff₀ (by rw [hra0, hrb0]; positivity), hra0, hrb0]
    have hsq : c ^ 2 < (a + b) ^ 2 := pow_lt_pow_left₀ hc_lt hc.le (by decide)
    have hexp : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
    linarith
  have hαab0_lt : αab 0 < Real.pi := Real.arccos_lt_pi.mpr hcab0_gt
  have hsum0 : αab 0 + αbc 0 + αca 0 = Real.pi := by
    simp only [αab, αbc, αca, cab, cbc, cca, hra0, hrb0, hrc0]
    exact sum_arccos_law_of_cosines_eq_pi ha hb hc hc_sq hc_lt
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi / (2 * (Real.pi - αab 0)))
  have hm_ineq : Real.pi < 2 * (m : ℝ) * (Real.pi - αab 0) := by
    have hpos : 0 < 2 * (Real.pi - αab 0) := by linarith
    have h1 := (div_lt_iff₀ hpos).mp hm
    linarith
  let Ψ : ℝ → ℝ := fun z ↦ αab z + αbc z + αca z + 2 * (m : ℝ) * (Real.pi - αab z)
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 z₁) := by
    have hcab_c : ContinuousOn cab (Set.Icc 0 z₁) :=
      ((hra_cont.pow 2 |>.add (hrb_cont.pow 2) |>.sub continuous_const).continuousOn).div
        ((continuous_const.mul hra_cont |>.mul hrb_cont).continuousOn)
        fun z hz ↦ by obtain ⟨h1, h2, _⟩ := hz_props z hz; positivity
    have hcbc_c : ContinuousOn cbc (Set.Icc 0 z₁) :=
      ((hrb_cont.pow 2 |>.add (hrc_cont.pow 2) |>.sub continuous_const).continuousOn).div
        ((continuous_const.mul hrb_cont |>.mul hrc_cont).continuousOn)
        fun z hz ↦ by obtain ⟨_, h2, h3, _⟩ := hz_props z hz; positivity
    have hcca_c : ContinuousOn cca (Set.Icc 0 z₁) :=
      ((hrc_cont.pow 2 |>.add (hra_cont.pow 2) |>.sub continuous_const).continuousOn).div
        ((continuous_const.mul hrc_cont |>.mul hra_cont).continuousOn)
        fun z hz ↦ by obtain ⟨h1, _, h3, _⟩ := hz_props z hz; positivity
    exact (((hcab_c.arccos.add hcbc_c.arccos).add hcca_c.arccos).add
      (continuousOn_const.mul (continuousOn_const.sub hcab_c.arccos)))
  have hΨ0 : 2 * Real.pi < Ψ 0 := by dsimp only [Ψ]; linarith [hsum0, hm_ineq]
  have hΨz₁ : Ψ z₁ < 2 * Real.pi := by
    have hcab_z₁ : cab z₁ = -1 := by
      dsimp only [cab]
      rw [div_eq_iff (by positivity)]
      have hsq : (ra z₁ + rb z₁) ^ 2 = c ^ 2 := by rw [hz₁_eq]
      have hexp : (ra z₁ + rb z₁) ^ 2 = ra z₁ ^ 2 + rb z₁ ^ 2 + 2 * ra z₁ * rb z₁ := by ring
      linarith
    have hαab_z₁ : αab z₁ = Real.pi := by simp [αab, hcab_z₁]
    obtain ⟨_, _, hcbc1_pos, hcbc1_lt, hcca1_pos, hcca1_lt⟩ :=
      hcos_bounds z₁ ⟨hz₁_pos.le, le_rfl⟩
    have hβ1 : αbc z₁ < Real.pi / 2 := arccos_lt_pi_div_two_of_pos hcbc1_pos hcbc1_lt.le
    have hγ1 : αca z₁ < Real.pi / 2 := arccos_lt_pi_div_two_of_pos hcca1_pos hcca1_lt.le
    have hΨ_eval : Ψ z₁ = αab z₁ + αbc z₁ + αca z₁ + 2 * (m : ℝ) * (Real.pi - αab z₁) := rfl
    rw [hΨ_eval, hαab_z₁]; linarith
  obtain ⟨zD, hzD_mem, hΨ_zD⟩ :=
    intermediate_value_Icc' hz₁_pos.le hΨ_cont ⟨hΨz₁.le, hΨ0.le⟩
  have hzD_pos : 0 < zD := lt_of_le_of_ne hzD_mem.1 fun h ↦ by subst h; linarith
  obtain ⟨hraD, hrbD, hrcD, hraD2, hrbD2, hrcD2, _⟩ := hz_props zD hzD_mem
  obtain ⟨hcabD_lo, hcabD_hi, hcbcD_lo, hcbcD_hi, hccaD_lo, hccaD_hi⟩ :=
    hcos_bounds zD hzD_mem
  refine ⟨m, zD, ra zD, rb zD, rc zD, αab zD, αbc zD, αca zD,
    hzD_pos, hraD, hrbD, hrcD,
    by linarith, by linarith, by linarith,
    Real.cos_arccos hcabD_lo (by linarith),
    Real.cos_arccos (by linarith) hcbcD_hi.le,
    Real.cos_arccos (by linarith) hccaD_hi.le,
    hΨ_zD⟩

private lemma finTwo_eq_or_eq_of_ne {x d₀ d₁ : Fin 2} (hne : d₀ ≠ d₁) : x = d₀ ∨ x = d₁ := by
  fin_cases x <;> fin_cases d₀ <;> fin_cases d₁ <;> simp_all

private lemma finTwo_eq_of_ne_ne {x y z : Fin 2} (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private lemma finTwo_odd_cycle_false {M : ℕ} {f : ℕ → Fin 2}
    (hwrap : f (2 * M + 1) = f 0) (hstep : ∀ j < 2 * M + 1, f j ≠ f (j + 1)) : False := by
  have heven : ∀ k ≤ M, f (2 * k) = f 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : f (2 * k) ≠ f (2 * k + 1) := hstep (2 * k) (by omega)
      have h2 : f (2 * k + 1) ≠ f (2 * (k + 1)) := by
        simpa [Nat.mul_add] using hstep (2 * k + 1) (by omega)
      exact (finTwo_eq_of_ne_ne h1 h2).symm.trans (ih (Nat.le_of_succ_le hk))
  have hlast : f (2 * M) = f (2 * M + 1) := (heven M le_rfl).trans hwrap.symm
  exact hstep (2 * M) (by omega) hlast

private lemma obtuseTriangle_twoColorRamsey_finThree_le {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hobt : inner ℝ (p₀ - p₁) (p₀ - p₂) < 0)
    (hab : dist p₀ p₁ ≤ dist p₀ p₂) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  rw [Metric.hasRamseyArrow_univ_iff]; intro col; by_contra hnone; push Not at hnone
  obtain ⟨hp01, hp02, hp12, hc_lt⟩ := pairwise_ne_and_strict_tri_of_not_collinear hnc
  set a := dist p₀ p₁; set b := dist p₀ p₂; set c := dist p₁ p₂
  have ha : 0 < a := dist_pos.mpr hp01
  have hb : 0 < b := dist_pos.mpr hp02
  have hc : 0 < c := dist_pos.mpr hp12
  have hc_sq : a ^ 2 + b ^ 2 < c ^ 2 := by
    have hpol := norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner p₀ p₁ p₂
    simp only [← dist_eq_norm] at hpol
    linarith
  obtain ⟨m, zD, raD, rbD, rcD, α, β, γ,
    hzD_pos, hraD, hrbD, hrcD, hraD2, hrbD2, hrcD2, hcos_α, hcos_β, hcos_γ, hΨ_zD⟩ :=
    exists_obtuse_bipyramid_params ha hb hc hab hc_sq hc_lt
  let D₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, zD]
  let D₀' : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -zD]
  have hdDD' : dist D₀ D₀' = 2 * zD := finThree_dist_eq_of_sq (by positivity) (by ring)
  have hdD_pos : 0 < dist D₀ D₀' := by rw [hdDD']; positivity
  have hapex_a : ∀ E, (E = D₀ ∨ E = D₀') → ∀ θ, dist E (polarPt raD θ) = a := by
    rintro E (rfl | rfl) θ <;> exact dist_apex_polarPt ha.le (by linarith [hraD2]) θ
  have hapex_b : ∀ E, (E = D₀ ∨ E = D₀') → ∀ θ, dist E (polarPt rbD θ) = b := by
    rintro E (rfl | rfl) θ <;> exact dist_apex_polarPt hb.le (by linarith [hrbD2]) θ
  have hapex_c : ∀ E, (E = D₀ ∨ E = D₀') → ∀ θ, dist E (polarPt rcD θ) = c := by
    rintro E (rfl | rfl) θ <;> exact dist_apex_polarPt hc.le (by linarith [hrcD2]) θ
  let V : ℕ → EuclideanSpace ℝ (Fin 3) := fun j ↦
    if j ≤ 2 * m then
      polarPt (if Even j then raD else rbD) (-(j : ℝ) * α)
    else if j = 2 * m + 1 then
      polarPt rbD ((1 - 2 * (m : ℝ)) * α)
    else if j = 2 * m + 2 then
      polarPt rcD ((1 - 2 * (m : ℝ)) * α + β)
    else
      polarPt raD 0
  have hV_wrap : V (2 * m + 3) = V 0 := by
    have h0 : V 0 = polarPt raD 0 := by simp [V]
    have hlast : V (2 * m + 3) = polarPt raD 0 := by simp [V]
    exact hlast.trans h0.symm
  have hedge : ∀ j < 2 * m + 3, ∀ E, (E = D₀ ∨ E = D₀') →
      ∃ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
        q₀ ∈ ({E, V j, V (j + 1)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        q₁ ∈ ({E, V j, V (j + 1)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        q₂ ∈ ({E, V j, V (j + 1)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        dist q₀ q₁ = a ∧ dist q₀ q₂ = b ∧ dist q₁ q₂ = c := by
    intro j hj E hE
    by_cases hj1 : j < 2 * m
    · have hj_le : j ≤ 2 * m := hj1.le
      have hj1_le : j + 1 ≤ 2 * m := hj1
      have hVj : V j = polarPt (if Even j then raD else rbD) (-(j : ℝ) * α) := by
        simp [V, hj_le]
      have hVj1 : V (j + 1) = polarPt (if Even (j + 1) then raD else rbD)
          (-((j + 1 : ℕ) : ℝ) * α) := by simp [V, hj1_le]; congr 1; ring
      have hdiff : -((j + 1 : ℕ) : ℝ) * α - (-(j : ℝ) * α) = -α := by push_cast; ring
      by_cases hev : Even j
      · have hnot_ev : ¬ Even (j + 1) := by simpa [Nat.even_add_one] using hev
        have hVj' : V j = polarPt raD (-(j : ℝ) * α) := by simpa [hev] using hVj
        have hVj1' : V (j + 1) = polarPt rbD (-((j + 1 : ℕ) : ℝ) * α) := by
          simpa [hnot_ev] using hVj1
        refine ⟨E, V j, V (j + 1), by simp, by simp, by simp,
          by rw [hVj']; exact hapex_a E hE _,
          by rw [hVj1']; exact hapex_b E hE _, ?_⟩
        rw [hVj', hVj1']
        exact dist_polarPt_eq hraD hrbD hc.le (by rw [hdiff, Real.cos_neg, hcos_α])
      · have hev1 : Even (j + 1) := Nat.even_add_one.mpr hev
        have hVj' : V j = polarPt rbD (-(j : ℝ) * α) := by simpa [hev] using hVj
        have hVj1' : V (j + 1) = polarPt raD (-((j + 1 : ℕ) : ℝ) * α) := by
          simpa [hev1] using hVj1
        refine ⟨E, V (j + 1), V j, by simp, by simp, by simp,
          by rw [hVj1']; exact hapex_a E hE _,
          by rw [hVj']; exact hapex_b E hE _, ?_⟩
        rw [dist_comm, hVj', hVj1']
        refine dist_polarPt_eq hrbD hraD hc.le ?_
        rw [hdiff, Real.cos_neg, hcos_α]; ring
    · by_cases hj2 : j = 2 * m
      · subst hj2
        have hV1 : V (2 * m) = polarPt raD (-(2 * (m : ℝ)) * α) := by simp [V]
        have hV2 : V (2 * m + 1) = polarPt rbD ((1 - 2 * (m : ℝ)) * α) := by simp [V]
        refine ⟨E, V (2 * m), V (2 * m + 1), by simp, by simp, by simp,
          by rw [hV1]; exact hapex_a E hE _,
          by rw [hV2]; exact hapex_b E hE _, ?_⟩
        rw [hV1, hV2]
        refine dist_polarPt_eq hraD hrbD hc.le ?_
        rw [show (1 - 2 * (m : ℝ)) * α - -(2 * (m : ℝ)) * α = α by ring, hcos_α]
      · by_cases hj3 : j = 2 * m + 1
        · subst hj3
          have hV1 : V (2 * m + 1) = polarPt rbD ((1 - 2 * (m : ℝ)) * α) := by simp [V]
          have hV2 : V (2 * m + 2) = polarPt rcD ((1 - 2 * (m : ℝ)) * α + β) := by simp [V]
          refine ⟨V (2 * m + 1), V (2 * m + 2), E, by simp, by simp, by simp, ?_,
            by rw [dist_comm, hV1]; exact hapex_b E hE _,
            by rw [dist_comm, hV2]; exact hapex_c E hE _⟩
          rw [hV1, hV2]
          refine dist_polarPt_eq hrbD hrcD ha.le ?_
          rw [show (1 - 2 * (m : ℝ)) * α + β - (1 - 2 * (m : ℝ)) * α = β by ring, hcos_β]
        · have hj4 : j = 2 * m + 2 := by omega
          subst hj4
          have hV1 : V (2 * m + 2) = polarPt rcD ((1 - 2 * (m : ℝ)) * α + β) := by simp [V]
          have hV2 : V (2 * m + 3) = polarPt raD 0 := by simp [V]
          refine ⟨V (2 * m + 3), E, V (2 * m + 2), by simp, by simp, by simp,
            by rw [dist_comm, hV2]; exact hapex_a E hE _, ?_,
            by rw [hV1]; exact hapex_c E hE _⟩
          rw [dist_comm, hV1, hV2]
          refine dist_polarPt_eq hrcD hraD hb.le ?_
          have hang : 0 - ((1 - 2 * (m : ℝ)) * α + β) =
              γ + (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; linarith [hΨ_zD]
          rw [hang, Real.cos_add_int_mul_two_pi, hcos_γ]
  have hsame_d : ∀ D D' : EuclideanSpace ℝ (Fin 3), dist D D' = dist D₀ D₀' → col D = col D' := by
    intro D D' hDD'
    by_contra hne
    obtain ⟨Φ, hΦ_iso, hΦ0, hΦ1⟩ := exists_isometry_map_pair hDD'.symm
    let f : ℕ → Fin 2 := fun j ↦ col (Φ (V j))
    have hf_wrap : f (2 * m + 1 + 1 + 1) = f 0 := by simp only [f, hV_wrap]
    have hf_step : ∀ j < 2 * (m + 1) + 1, f j ≠ f (j + 1) := by
      intro j hj hfeq
      have hexE : ∃ E, (E = D₀ ∨ E = D₀') ∧ col (Φ E) = col (Φ (V j)) := by
        rcases finTwo_eq_or_eq_of_ne hne (x := col (Φ (V j))) with h1 | h1
        · exact ⟨D₀, Or.inl rfl, by rw [hΦ0, h1]⟩
        · exact ⟨D₀', Or.inr rfl, by rw [hΦ1, h1]⟩
      obtain ⟨E, hE, hcolE⟩ := hexE
      obtain ⟨q₀, q₁, q₂, hq0, hq1, hq2, hd01, hd02, hd12⟩ := hedge j (by omega) E hE
      have hmono_pt : ∀ q ∈ ({E, V j, V (j + 1)} : Set (EuclideanSpace ℝ (Fin 3))),
          col (Φ q) = col (Φ (V j)) := by
        rintro q (rfl | rfl | rfl)
        · exact hcolE
        · rfl
        · exact hfeq.symm
      exact hnone {Φ q₀, Φ q₁, Φ q₂}
        (Metric.isIsometricCopy_triple_of_dist_eq hp01 hp02 hp12
          ((hΦ_iso.dist_eq q₀ q₁).trans hd01).symm
          ((hΦ_iso.dist_eq q₀ q₂).trans hd02).symm
          ((hΦ_iso.dist_eq q₁ q₂).trans hd12).symm)
        ⟨col (Φ (V j)), fun z hz ↦ by
          rcases hz with rfl | rfl | rfl
          · exact hmono_pt q₀ hq0
          · exact hmono_pt q₁ hq1
          · exact hmono_pt q₂ hq2⟩
    exact finTwo_odd_cycle_false (M := m + 1)
      (by simpa [Nat.mul_add] using hf_wrap) hf_step
  have hconst_all := constant_of_dist_eq_imp_color_eq (by norm_num) hdD_pos col hsame_d
  exact hnone {p₀, p₁, p₂} (Metric.IsIsometricCopy.refl _) ⟨col p₀, fun z _ ↦ hconst_all z p₀⟩

/-- **Two-color Ramsey theorem for obtuse triangles in $\mathbb{R}^3$**: for every non-collinear
triple $\{p_0, p_1, p_2\} \subset \mathbb{R}^3$ with obtuse angle at $p_0$
($\langle p_0 - p_1, p_0 - p_2 \rangle < 0$), every two-coloring of $\mathbb{R}^3$ contains a
monochromatic isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem obtuseTriangle_twoColorRamsey_finThree {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (hobt : inner ℝ (p₀ - p₁) (p₀ - p₂) < 0) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  rcases le_total (dist p₀ p₁) (dist p₀ p₂) with hab | hba
  · exact obtuseTriangle_twoColorRamsey_finThree_le hnc hobt hab
  · have hset : ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))) = {p₀, p₂, p₁} := by
      rw [Set.pair_comm p₁ p₂]
    rw [hset] at hnc ⊢
    exact obtuseTriangle_twoColorRamsey_finThree_le hnc (by rw [real_inner_comm]; exact hobt) hba

/-! ### Unconditional Two-Color Ramsey Theorem for All Non-Degenerate Triangles -/

private lemma triangle_twoColorRamsey_finThree_r3 {q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({q₀, q₁, q₂} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {q₀, q₁, q₂} 2 := by
  obtain ⟨hq01, hq02, hq12, _⟩ := pairwise_ne_and_strict_tri_of_not_collinear hnc
  have hperm102 : ({q₀, q₁, q₂} : Set (EuclideanSpace ℝ (Fin 3))) = {q₁, q₀, q₂} := by
    ext x; simp [or_left_comm]
  have hperm201 : ({q₀, q₁, q₂} : Set (EuclideanSpace ℝ (Fin 3))) = {q₂, q₀, q₁} := by
    ext x; simp; tauto
  rcases lt_trichotomy (inner ℝ (q₀ - q₁) (q₀ - q₂)) 0 with h0_neg | h0_zero | h0_pos
  · exact obtuseTriangle_twoColorRamsey_finThree hnc h0_neg
  · exact rightTriangle_twoColorRamsey_finThree_of_inner hq01 hq02 h0_zero
  · rcases lt_trichotomy (inner ℝ (q₁ - q₀) (q₁ - q₂)) 0 with h1_neg | h1_zero | h1_pos
    · rw [hperm102] at hnc ⊢
      exact obtuseTriangle_twoColorRamsey_finThree hnc h1_neg
    · rw [hperm102]
      exact rightTriangle_twoColorRamsey_finThree_of_inner hq01.symm hq12 h1_zero
    · rcases lt_trichotomy (inner ℝ (q₂ - q₀) (q₂ - q₁)) 0 with h2_neg | h2_zero | h2_pos
      · rw [hperm201] at hnc ⊢
        exact obtuseTriangle_twoColorRamsey_finThree hnc h2_neg
      · rw [hperm201]
        exact rightTriangle_twoColorRamsey_finThree_of_inner hq02.symm hq12.symm h2_zero
      · exact acuteTriangle_twoColorRamsey_finThree
          (isAcuteTriangle_iff.mpr ⟨hasAcuteAngleAt_iff.mpr h0_pos,
            hasAcuteAngleAt_iff.mpr h1_pos, hasAcuteAngleAt_iff.mpr h2_pos⟩)

/-- **Two-color Euclidean Ramsey theorem for all non-collinear triangles in $\mathbb{R}^3$**
(Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, 1973): for any real inner product space $V$
and any non-collinear triple $\{p_0, p_1, p_2\} \subseteq V$, every two-coloring of $\mathbb{R}^3$
contains a monochromatic isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem triangle_twoColorRamsey_finThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p₀ p₁ p₂ : V}
    (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set V)) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  obtain ⟨q₀, q₁, q₂, _, _, _, hcol_iff, hcopy⟩ :=
    exists_isIsometricCopy_triple_finThree p₀ p₁ p₂
  have hq_nc : ¬ Collinear ℝ ({q₀, q₁, q₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun h ↦ hnc (hcol_iff.mp h)
  exact (triangle_twoColorRamsey_finThree_r3 hq_nc).of_isIsometricCopy_right hcopy.symm

/-- Bundled `Affine.Triangle` formulation of `EuclideanSpace.triangle_twoColorRamsey_finThree`:
every non-degenerate affine triangle $T$ in any real inner product space $V$ satisfies
$\mathbb{R}^3 \xrightarrow{2} \mathrm{range}(T)$. -/
theorem affineTriangle_twoColorRamsey_finThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (T : Affine.Triangle ℝ V) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (Set.range T.points) 2 := by
  have hset : Set.range T.points = {T.points 0, T.points 1, T.points 2} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hi]; fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  have hnc : ¬ Collinear ℝ (Set.range T.points) :=
    affineIndependent_iff_not_collinear.mp T.independent
  rw [hset] at hnc ⊢
  exact triangle_twoColorRamsey_finThree hnc

/-! ### Positive and Planar Counterexample Witnesses -/

/-- Concrete positive witness: the obtuse triangle $\{(0, 0, 0), (1, 0, 0), (-1, 1, 0)\}$ in
$\mathbb{R}^3$ satisfies $\mathbb{R}^3 \xrightarrow{2} T$. -/
theorem hasRamseyArrow_obtuseTriangle_finThree_witness :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      {!₂[(0 : ℝ), 0, 0], !₂[1, 0, 0], !₂[-1, 1, 0]} 2 := by
  refine obtuseTriangle_twoColorRamsey_finThree ?_ ?_
  · rw [collinear_triple_iff_dist_sq]
    have hd01 := finThree_dist_sq_pts 0 0 0 1 0 0
    have hd02 := finThree_dist_sq_pts 0 0 0 (-1) 1 0
    have hd12 := finThree_dist_sq_pts 1 0 0 (-1) 1 0
    rw [hd01, hd02, hd12]; norm_num
  · simp only [finThree_inner, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num

private lemma equilateral_y_diffs_rel {u₁ v₁ u₂ v₂ : ℝ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 = 1)
    (h12 : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 = 1) :
    v₁ + (v₂ - v₁) + (-v₂) = 0 ∧ v₁ ^ 2 + (v₂ - v₁) ^ 2 + (-v₂) ^ 2 = 3 / 2 := by
  refine ⟨by ring, ?_⟩
  have huv : 2 * (u₁ * u₂ + v₁ * v₂) = 1 := by linarith
  have h4u : 4 * (u₁ * u₂) ^ 2 = 4 * (1 - v₁ ^ 2) * (1 - v₂ ^ 2) := by
    calc 4 * (u₁ * u₂) ^ 2 = 4 * u₁ ^ 2 * u₂ ^ 2 := by ring
      _ = 4 * (1 - v₁ ^ 2) * (1 - v₂ ^ 2) := by
          rw [show u₁ ^ 2 = 1 - v₁ ^ 2 by linarith, show u₂ ^ 2 = 1 - v₂ ^ 2 by linarith]
  have h4u' : 4 * (u₁ * u₂) ^ 2 = (1 - 2 * v₁ * v₂) ^ 2 := by
    calc 4 * (u₁ * u₂) ^ 2 = (2 * (u₁ * u₂)) ^ 2 := by ring
      _ = (1 - 2 * v₁ * v₂) ^ 2 := by rw [show 2 * (u₁ * u₂) = 1 - 2 * v₁ * v₂ by linarith]
  linarith

private lemma strip_pair_bounds {x y h : ℝ} (hh_pos : 0 < h) (hh2 : h ^ 2 = 3 / 4)
    (hpar_ev : Even (Int.floor (x / h)) ↔ Even (Int.floor (y / h)))
    (hle1 : (y - x) ^ 2 ≤ 1) :
    Int.floor (x / h) % 2 = Int.floor (y / h) % 2 ∧
    Int.floor (y / h) ≤ Int.floor (x / h) + 2 ∧
    Int.floor (x / h) ≤ Int.floor (y / h) + 2 ∧
    (Int.floor (x / h) = Int.floor (y / h) → (y - x) ^ 2 < 3 / 4) ∧
    (Int.floor (y / h) = Int.floor (x / h) + 2 ∨
      Int.floor (x / h) = Int.floor (y / h) + 2 → 3 / 4 < (y - x) ^ 2) := by
  generalize hkx_eq : Int.floor (x / h) = kx at hpar_ev ⊢
  generalize hky_eq : Int.floor (y / h) = ky at hpar_ev ⊢
  have hpar : kx % 2 = ky % 2 := by rw [Int.even_iff, Int.even_iff] at hpar_ev; omega
  have hkx_lo : (kx : ℝ) * h ≤ x :=
    (le_div_iff₀ hh_pos).mp (hkx_eq ▸ Int.floor_le (x / h))
  have hkx_hi : x < ((kx : ℝ) + 1) * h :=
    (div_lt_iff₀ hh_pos).mp (hkx_eq ▸ Int.lt_floor_add_one (x / h))
  have hky_lo : (ky : ℝ) * h ≤ y :=
    (le_div_iff₀ hh_pos).mp (hky_eq ▸ Int.floor_le (y / h))
  have hky_hi : y < ((ky : ℝ) + 1) * h :=
    (div_lt_iff₀ hh_pos).mp (hky_eq ▸ Int.lt_floor_add_one (y / h))
  have h2h : 1 < 2 * h := by
    have : 1 ^ 2 < (2 * h) ^ 2 := by linarith [hh2]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have habs1 : |y - x| ≤ 1 := by
    have : |y - x| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
    exact le_of_pow_le_pow_left₀ (by decide) zero_le_one this
  have hky_le : ky ≤ kx + 2 := by
    have h1 : ((ky : ℝ) - ((kx : ℝ) + 1)) * h < 2 * h := by linarith [(abs_le.mp habs1).2]
    have hcast : (ky : ℝ) < (kx : ℝ) + 3 := by
      have := lt_of_mul_lt_mul_right h1 hh_pos.le; linarith
    have hlt3 : ky < kx + 3 := by exact_mod_cast hcast
    omega
  have hkx_le : kx ≤ ky + 2 := by
    have h1 : ((kx : ℝ) - ((ky : ℝ) + 1)) * h < 2 * h := by linarith [(abs_le.mp habs1).1]
    have hcast : (kx : ℝ) < (ky : ℝ) + 3 := by
      have := lt_of_mul_lt_mul_right h1 hh_pos.le; linarith
    have hlt3 : kx < ky + 3 := by exact_mod_cast hcast
    omega
  refine ⟨hpar, hky_le, hkx_le, fun heq ↦ ?_, fun htwo ↦ ?_⟩
  · have hcast : (ky : ℝ) = (kx : ℝ) := by exact_mod_cast heq.symm
    have hkx_lo' : (ky : ℝ) * h ≤ x := by rw [hcast]; exact hkx_lo
    have hkx_hi' : x < ((ky : ℝ) + 1) * h := by rw [hcast]; exact hkx_hi
    have habs : |y - x| < h := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : |y - x| ^ 2 < h ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg _) (by decide)
    rw [sq_abs, hh2] at hsq; exact hsq
  · rcases htwo with h2 | h2
    · have hcast : (ky : ℝ) = (kx : ℝ) + 2 := by exact_mod_cast h2
      have hky_lo' : ((kx : ℝ) + 2) * h ≤ y := by rw [← hcast]; exact hky_lo
      have hgt : h < y - x := by linarith
      have hsq : h ^ 2 < (y - x) ^ 2 := pow_lt_pow_left₀ hgt hh_pos.le (by decide)
      linarith
    · have hcast : (kx : ℝ) = (ky : ℝ) + 2 := by exact_mod_cast h2
      have hkx_lo' : ((ky : ℝ) + 2) * h ≤ x := by rw [← hcast]; exact hkx_lo
      have hgt : h < x - y := by linarith
      have hsq : h ^ 2 < (x - y) ^ 2 := pow_lt_pow_left₀ hgt hh_pos.le (by decide)
      have heq_sq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
      linarith

private lemma strip_triple_contra {k₀ k₁ k₂ : ℤ} {s₁ s₂ s₃ : ℝ}
    (hs_sum : s₁ + s₂ + s₃ = 0) (hs_sq : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = 3 / 2)
    (hp01 : k₀ % 2 = k₁ % 2) (hp12 : k₁ % 2 = k₂ % 2)
    (_hk10 : k₁ ≤ k₀ + 2) (_hk01 : k₀ ≤ k₁ + 2)
    (_hk21 : k₂ ≤ k₁ + 2) (_hk12 : k₁ ≤ k₂ + 2)
    (_hk02 : k₀ ≤ k₂ + 2) (_hk20 : k₂ ≤ k₀ + 2)
    (hlt1 : k₀ = k₁ → s₁ ^ 2 < 3 / 4) (hlt2 : k₁ = k₂ → s₂ ^ 2 < 3 / 4)
    (hlt3 : k₂ = k₀ → s₃ ^ 2 < 3 / 4)
    (hgt1 : k₁ = k₀ + 2 ∨ k₀ = k₁ + 2 → 3 / 4 < s₁ ^ 2)
    (hgt2 : k₂ = k₁ + 2 ∨ k₁ = k₂ + 2 → 3 / 4 < s₂ ^ 2)
    (hgt3 : k₀ = k₂ + 2 ∨ k₂ = k₀ + 2 → 3 / 4 < s₃ ^ 2) : False := by
  have hk_cases : (k₀ = k₁ ∧ k₁ = k₂ ∧ k₂ = k₀) ∨
      ((k₁ = k₀ + 2 ∨ k₀ = k₁ + 2) ∧ (k₀ = k₂ + 2 ∨ k₂ = k₀ + 2)) ∨
      ((k₁ = k₀ + 2 ∨ k₀ = k₁ + 2) ∧ (k₂ = k₁ + 2 ∨ k₁ = k₂ + 2)) ∨
      ((k₂ = k₁ + 2 ∨ k₁ = k₂ + 2) ∧ (k₀ = k₂ + 2 ∨ k₂ = k₀ + 2)) := by omega
  rcases hk_cases with ⟨he01, he12, he20⟩ | ⟨ht1, ht3⟩ | ⟨ht1, ht2⟩ | ⟨ht2, ht3⟩
  · have hs1_lt : s₁ ^ 2 < 3 / 4 := hlt1 he01
    have hs2_lt : s₂ ^ 2 < 3 / 4 := hlt2 he12
    have hs3_lt : s₃ ^ 2 < 3 / 4 := hlt3 he20
    have h12_eq : 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = 3 / 2 := by
      have h3 : s₃ = -(s₁ + s₂) := by linarith
      rw [h3] at hs_sq; linarith [show (-(s₁ + s₂)) ^ 2 = s₁ ^ 2 + 2 * (s₁ * s₂) + s₂ ^ 2
        from by ring]
    rcases le_total 0 s₁ with ha1 | ha1 <;> rcases le_total 0 s₂ with ha2 | ha2
    · have hp : 0 ≤ s₁ * s₂ := mul_nonneg ha1 ha2
      have h3 : s₃ ^ 2 = s₁ ^ 2 + 2 * (s₁ * s₂) + s₂ ^ 2 := by
        have : s₃ = -(s₁ + s₂) := by linarith
        rw [this]; ring
      linarith
    · rcases le_total 0 s₃ with ha3 | ha3
      · have hp : 0 ≤ s₁ * s₃ := mul_nonneg ha1 ha3
        have h2 : s₂ ^ 2 = s₁ ^ 2 + 2 * (s₁ * s₃) + s₃ ^ 2 := by
          have : s₂ = -(s₁ + s₃) := by linarith
          rw [this]; ring
        linarith
      · have hp : 0 ≤ s₂ * s₃ := mul_nonneg_of_nonpos_of_nonpos ha2 ha3
        have h1 : s₁ ^ 2 = s₂ ^ 2 + 2 * (s₂ * s₃) + s₃ ^ 2 := by
          have : s₁ = -(s₂ + s₃) := by linarith
          rw [this]; ring
        linarith
    · rcases le_total 0 s₃ with ha3 | ha3
      · have hp : 0 ≤ s₂ * s₃ := mul_nonneg ha2 ha3
        have h1 : s₁ ^ 2 = s₂ ^ 2 + 2 * (s₂ * s₃) + s₃ ^ 2 := by
          have : s₁ = -(s₂ + s₃) := by linarith
          rw [this]; ring
        linarith
      · have hp : 0 ≤ s₁ * s₃ := mul_nonneg_of_nonpos_of_nonpos ha1 ha3
        have h2 : s₂ ^ 2 = s₁ ^ 2 + 2 * (s₁ * s₃) + s₃ ^ 2 := by
          have : s₂ = -(s₁ + s₃) := by linarith
          rw [this]; ring
        linarith
    · have hp : 0 ≤ s₁ * s₂ := mul_nonneg_of_nonpos_of_nonpos ha1 ha2
      have h3 : s₃ ^ 2 = s₁ ^ 2 + 2 * (s₁ * s₂) + s₂ ^ 2 := by
        have : s₃ = -(s₁ + s₂) := by linarith
        rw [this]; ring
      linarith
  · linarith [hgt1 ht1, hgt3 ht3, sq_nonneg s₂, hs_sq]
  · linarith [hgt1 ht1, hgt2 ht2, sq_nonneg s₃, hs_sq]
  · linarith [hgt2 ht2, hgt3 ht3, sq_nonneg s₁, hs_sq]

/-- Concrete planar counterexample witness: coloring $\mathbb{R}^2$ by horizontal strips of height
$\sqrt{3}/2$ avoids monochromatic isometric copies of the unit equilateral triangle
$\{(0, 0), (1, 0), (1/2, \sqrt{3}/2)\}$. -/
theorem not_hasRamseyArrow_equilateral_finTwo_witness :
    ¬ Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      {!₂[(0 : ℝ), 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} 2 := by
  classical
  rw [Metric.hasRamseyArrow_univ_iff]; push Not
  set h : ℝ := Real.sqrt 3 / 2
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh2 : h ^ 2 = 3 / 4 := by dsimp only [h]; rw [div_pow, h3]; norm_num
  let col : EuclideanSpace ℝ (Fin 2) → Fin 2 :=
    fun x ↦ if Even (Int.floor (x 1 / h)) then 0 else 1
  refine ⟨col, fun A' hcopy ⟨c₀, hc₀⟩ ↦ ?_⟩
  obtain ⟨f, _, hf_iso⟩ := Metric.isIsometricCopy_iff.mp hcopy
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, h]
  have hd_finTwo : ∀ a₀ a₁ b₀ b₁ : ℝ,
      dist (!₂[a₀, a₁] : EuclideanSpace ℝ (Fin 2)) (!₂[b₀, b₁]) ^ 2 =
        (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 := fun a₀ a₁ b₀ b₁ ↦ by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
  have hp01 : dist p₀ p₁ = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hd_finTwo]; norm_num)
  have hp02 : dist p₀ p₂ = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hd_finTwo]; linarith [hh2])
  have hp12 : dist p₁ p₂ = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hd_finTwo]; linarith [hh2])
  let q₀ := (f ⟨p₀, by simp [p₀]⟩).val
  let q₁ := (f ⟨p₁, by simp [p₁]⟩).val
  let q₂ := (f ⟨p₂, by simp [p₂]⟩).val
  have hq01 : dist q₀ q₁ = 1 := by
    simpa [q₀, q₁, Subtype.dist_eq, hp01] using
      hf_iso.dist_eq ⟨p₀, by simp [p₀]⟩ ⟨p₁, by simp [p₁]⟩
  have hq02 : dist q₀ q₂ = 1 := by
    simpa [q₀, q₂, Subtype.dist_eq, hp02] using
      hf_iso.dist_eq ⟨p₀, by simp [p₀]⟩ ⟨p₂, by simp [p₂]⟩
  have hq12 : dist q₁ q₂ = 1 := by
    simpa [q₁, q₂, Subtype.dist_eq, hp12] using
      hf_iso.dist_eq ⟨p₁, by simp [p₁]⟩ ⟨p₂, by simp [p₂]⟩
  have hsq_pair : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 1 →
      (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1 := fun x y hd ↦ by
    have h1 : dist x y ^ 2 = 1 := by rw [hd]; norm_num
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at h1
    linarith
  obtain ⟨hs_sum_raw, hs_sq_raw⟩ := equilateral_y_diffs_rel
    (hsq_pair q₀ q₁ hq01) (hsq_pair q₀ q₂ hq02)
    (by
      have h12 := hsq_pair q₁ q₂ hq12
      calc ((q₁ 0 - q₀ 0) - (q₂ 0 - q₀ 0)) ^ 2 + ((q₁ 1 - q₀ 1) - (q₂ 1 - q₀ 1)) ^ 2
          = (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 := by ring
        _ = 1 := h12)
  have hcol_ev : ∀ x y : EuclideanSpace ℝ (Fin 2), col x = col y →
      (Even (Int.floor (x 1 / h)) ↔ Even (Int.floor (y 1 / h))) := fun x y hxy ↦ by
    dsimp only [col] at hxy
    by_cases hx : Even (Int.floor (x 1 / h)) <;>
      by_cases hy : Even (Int.floor (y 1 / h)) <;> simp [hx, hy] at hxy ⊢
  have hc01 : col q₀ = col q₁ :=
    (hc₀ q₀ (f ⟨p₀, by simp [p₀]⟩).property).trans (hc₀ q₁ (f ⟨p₁, by simp [p₁]⟩).property).symm
  have hc12 : col q₁ = col q₂ :=
    (hc₀ q₁ (f ⟨p₁, by simp [p₁]⟩).property).trans (hc₀ q₂ (f ⟨p₂, by simp [p₂]⟩).property).symm
  have hc20 : col q₂ = col q₀ :=
    (hc₀ q₂ (f ⟨p₂, by simp [p₂]⟩).property).trans (hc₀ q₀ (f ⟨p₀, by simp [p₀]⟩).property).symm
  obtain ⟨hp01_m, hk10, hk01, hlt1, hgt1⟩ := strip_pair_bounds hh_pos hh2 (hcol_ev q₀ q₁ hc01)
    (by linarith [sq_nonneg (q₁ 0 - q₀ 0), hsq_pair q₀ q₁ hq01])
  obtain ⟨hp12_m, hk21, hk12, hlt2, hgt2⟩ := strip_pair_bounds hh_pos hh2 (hcol_ev q₁ q₂ hc12)
    (by linarith [sq_nonneg (q₂ 0 - q₁ 0), hsq_pair q₁ q₂ hq12])
  obtain ⟨_, hk02, hk20, hlt3, hgt3⟩ := strip_pair_bounds hh_pos hh2 (hcol_ev q₂ q₀ hc20)
    (by linarith [sq_nonneg (q₀ 0 - q₂ 0), hsq_pair q₂ q₀ (dist_comm q₀ q₂ ▸ hq02)])
  exact strip_triple_contra
    (by linear_combination hs_sum_raw) (by linear_combination hs_sq_raw)
    hp01_m hp12_m hk10 hk01 hk21 hk12 hk02 hk20 hlt1 hlt2 hlt3 hgt1 hgt2 hgt3

end EuclideanSpace
