module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LoomisWhitney

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Guth's Elementary Induction-on-Scales Proof of Multilinear Kakeya

Pure-proof under standard Lean axioms of the transverse multilinear Kakeya inequality in all
dimensions `d + 2 ≥ 2` via
Guth's (2015) induction-on-scales argument built on `MeasureTheory.affineLoomisWhitney_infTube`.

## Main declarations

* `MeasureTheory.multilinearKakeya_aligned`: Guth's induction-on-scales multilinear Kakeya bound
  for `θ`-aligned transverse cylinder families.
* `MeasureTheory.multilinearKakeya_general`: full transverse multilinear Kakeya inequality with
  `S ^ ε` loss across all scales `S ≥ 1` and all dimensions `d + 2 ≥ 2`.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal RealInnerProductSpace

/-! ### Guth's Elementary Induction-on-Scales Proof of Multilinear Kakeya -/

section MultilinearKakeya

/-- Subadditivity of `x ↦ x ^ r` on finite sums in `ℝ≥0∞` for `0 < r ≤ 1`. -/
private lemma ennreal_rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add_right ih _)

/-- Covering a closed radius-`R` infinite cylinder by a finite family of unit-radius cylinders
with the same direction `v`: for any `m ≥ R * √n`, the shifts form a grid of `(2 * m + 1) ^ n`
vectors. -/
private lemma infTube_subset_biUnion_unit {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    {m : ℕ} (hm : R * Real.sqrt n ≤ (m : ℝ)) :
    infTube a v R ⊆
      ⋃ s : Fin n → Fin (2 * m + 1),
        infTube (a + WithLp.toLp 2 fun i : Fin n ↦
          (((s i : ℝ) - (m : ℝ)) / Real.sqrt n)) v 1 := by
  intro x ⟨t, ht⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine Set.mem_iUnion.mpr ⟨fun i ↦ i.elim0, ⟨t, ?_⟩⟩
    rw [Subsingleton.elim (x - _) 0, norm_zero]
    exact zero_le_one
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  let u : EuclideanSpace ℝ (Fin n) := x - (a + t • v)
  have hu : ‖u‖ ≤ R := ht
  have hm_ge : R * Real.sqrt n ≤ (m : ℝ) := hm
  -- For each coordinate `i`, pick `k_i ∈ {0, ..., 2m}` with `|(k_i - m) - u_i * √n| ≤ 1`
  have hpick : ∀ i : Fin n, ∃ s : Fin (2 * m + 1),
      |(((s : ℝ) - (m : ℝ)) / Real.sqrt n) - u i| ≤ 1 / Real.sqrt n := fun i ↦ by
    have hui : |u i| ≤ R := (by simpa using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans hu
    have hscaled : |u i * Real.sqrt n| ≤ (m : ℝ) := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact (mul_le_mul_of_nonneg_right hui hn_pos.le).trans hm_ge
    have hlow : 0 ≤ u i * Real.sqrt n + (m : ℝ) := by linarith [(abs_le.mp hscaled).1]
    have hhigh : u i * Real.sqrt n + (m : ℝ) ≤ (2 * m : ℕ) := by
      push_cast; linarith [(abs_le.mp hscaled).2]
    let k : ℕ := ⌊u i * Real.sqrt n + (m : ℝ)⌋₊
    have hk_le : k ≤ 2 * m := Nat.floor_le_of_le hhigh
    refine ⟨⟨k, by omega⟩, ?_⟩
    have hk1 : (k : ℝ) ≤ u i * Real.sqrt n + (m : ℝ) := Nat.floor_le hlow
    have hk2 : u i * Real.sqrt n + (m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [show (((k : ℝ) - (m : ℝ)) / Real.sqrt n) - u i =
        ((k : ℝ) - (u i * Real.sqrt n + (m : ℝ))) / Real.sqrt n by
      field_simp [hn_pos.ne']; ring, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
  choose s hs using hpick
  refine Set.mem_iUnion.mpr ⟨s, ⟨t, ?_⟩⟩
  let shift : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (((s i : ℝ) - (m : ℝ)) / Real.sqrt n)
  have hdiff : x - (a + shift + t • v) = u - shift := by dsimp [u]; abel
  rw [hdiff]
  have hsq : ‖u - shift‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(u - shift) i‖ ^ 2
        = ∑ i : Fin n, |shift i - u i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, abs_sub_comm]
      _ ≤ ∑ _ : Fin n, (1 / Real.sqrt n) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
      _ = (n : ℝ) * (1 / Real.sqrt n) ^ 2 := by simp
      _ = 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          field_simp [(Nat.cast_ne_zero.mpr hn)]
  exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)

/-- Single-scale step of Guth's induction-on-scales: on a cube `Q(c₀, R₁)` of side `R₁ = θ⁻¹`,
if every tube direction satisfies `‖v j k - e j‖ ≤ θ`, then each tube intersecting `Q(c₀, R₁)` is
contained inside an infinite cylinder of radius `√(d + 2) + 2` parallel to `e j`. -/
private lemma aligned_smallCube_bound {d : ℕ}
    (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))) (he : ∀ j, ‖e j‖ = 1)
    {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (hdet : ν ≤ |(Matrix.of fun i j ↦ e j i).det|)
    {ι : Fin (d + 2) → Type*} [∀ j, Fintype (ι j)]
    (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
    (w : ∀ j, ι j → ℝ≥0∞)
    (hv_norm : ∀ j k, ‖v j k‖ = 1)
    (halign : ∀ j k, ‖v j k - e j‖ ≤ θ)
    (c₀ : EuclideanSpace ℝ (Fin (d + 2))) :
    ∫⁻ x in hypersurfaceCube c₀ θ⁻¹,
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
          (1 / (d + 1 : ℝ)) ≤
      ENNReal.ofReal (ν ^ (-(1 / (d + 1 : ℝ))) *
          ((2 * (Real.sqrt (d + 2 : ℕ) + 2)) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
        ∏ j : Fin (d + 2),
          (∑ k : ι j,
            {k' : ι j | (infTube (a j k') (v j k') 1 ∩
              hypersurfaceCube c₀ θ⁻¹).Nonempty}.indicator (w j) k) ^ (1 / (d + 1 : ℝ)) := by
  classical
  let R_cyl : ℝ := Real.sqrt (d + 2 : ℕ) + 2
  have hR_nn : 0 ≤ R_cyl := by positivity
  -- For each `j, k`, pick a point `p j k ∈ T ∩ Q` if nonempty, else `c₀`
  let p : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)) := fun j k ↦
    if h : (infTube (a j k) (v j k) 1 ∩ hypersurfaceCube c₀ θ⁻¹).Nonempty
    then h.choose else c₀
  let w' : ∀ j, ι j → ℝ≥0∞ := fun j k ↦
    {k' : ι j | (infTube (a j k') (v j k') 1 ∩
      hypersurfaceCube c₀ θ⁻¹).Nonempty}.indicator (w j) k
  -- Containment: on `Q(c₀, θ⁻¹)`, `T_{j, k} ∩ Q ⊆ infTube (p j k) (e j) R_cyl`
  have hsub : ∀ j k x, x ∈ hypersurfaceCube c₀ θ⁻¹ → x ∈ infTube (a j k) (v j k) 1 →
      x ∈ infTube (p j k) (e j) R_cyl := fun j k x hxQ hxT ↦ by
    have hne : (infTube (a j k) (v j k) 1 ∩ hypersurfaceCube c₀ θ⁻¹).Nonempty := ⟨x, hxT, hxQ⟩
    have hp_mem : p j k ∈ infTube (a j k) (v j k) 1 ∩ hypersurfaceCube c₀ θ⁻¹ := by
      simp only [p, hne, ↓reduceDIte]; exact hne.choose_spec
    rcases hxT with ⟨tx, htx⟩
    rcases hp_mem.1 with ⟨tp, htp⟩
    have hxp : ‖x - p j k‖ ≤ Real.sqrt (d + 2 : ℕ) * θ⁻¹ := by
      have hsq : ‖x - p j k‖ ^ 2 ≤ ((d + 2 : ℕ) : ℝ) * (θ⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (d + 2), ‖(x - p j k) i‖ ^ 2
            ≤ ∑ _ : Fin (d + 2), (θ⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
              have h1 := mem_hypersurfaceCube_iff.mp hxQ i
              have h2 := mem_hypersurfaceCube_iff.mp hp_mem.2 i
              have hdiff : |x i - p j k i| ≤ θ⁻¹ := by
                calc |x i - p j k i| = |(x i - c₀ i) - (p j k i - c₀ i)| := by ring_nf
                  _ ≤ |x i - c₀ i| + |p j k i - c₀ i| := abs_sub _ _
                  _ ≤ θ⁻¹ / 2 + θ⁻¹ / 2 := add_le_add h1 h2
                  _ = θ⁻¹ := by ring
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = ((d + 2 : ℕ) : ℝ) * (θ⁻¹) ^ 2 := by simp
      have hprod : (Real.sqrt (d + 2 : ℕ) * θ⁻¹) ^ 2 = ((d + 2 : ℕ) : ℝ) * (θ⁻¹) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)
    let s : ℝ := ⟪x - p j k, v j k⟫
    have hs_abs : |s| ≤ Real.sqrt (d + 2 : ℕ) * θ⁻¹ := by
      calc |s| ≤ ‖x - p j k‖ * ‖v j k‖ := abs_real_inner_le_norm _ _
        _ = ‖x - p j k‖ := by rw [hv_norm j k, mul_one]
        _ ≤ Real.sqrt (d + 2 : ℕ) * θ⁻¹ := hxp
    have horth_le : ‖(x - p j k) - s • v j k‖ ≤ 2 := by
      have h2 : ‖(x - p j k) - (tx - tp) • v j k‖ ≤ 2 := by
        have hEq : (x - p j k) - (tx - tp) • v j k =
            (x - (a j k + tx • v j k)) - (p j k - (a j k + tp • v j k)) := by
          rw [sub_smul]; abel
        rw [hEq]
        exact (norm_sub_le _ _).trans (by linarith)
      have hmem : x ∈ infTube (p j k) (v j k) 2 := ⟨tx - tp, by simpa [sub_sub] using h2⟩
      exact (mem_infTube_iff_of_norm_eq_one (hv_norm j k)).mp hmem
    refine ⟨s, ?_⟩
    have hEq : x - (p j k + s • e j) =
        ((x - p j k) - s • v j k) + s • (v j k - e j) := by
      rw [smul_sub]; abel
    rw [hEq]
    calc ‖((x - p j k) - s • v j k) + s • (v j k - e j)‖
        ≤ ‖(x - p j k) - s • v j k‖ + ‖s • (v j k - e j)‖ := norm_add_le _ _
      _ ≤ 2 + |s| * θ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add horth_le (mul_le_mul_of_nonneg_left (halign j k) (abs_nonneg _))
      _ ≤ 2 + (Real.sqrt (d + 2 : ℕ) * θ⁻¹) * θ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hs_abs hθ.le) _
      _ = R_cyl := by
          rw [mul_assoc, inv_mul_cancel₀ hθ.ne', mul_one, add_comm]
  calc ∫⁻ x in hypersurfaceCube c₀ θ⁻¹,
          ∏ j : Fin (d + 2),
            (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
              (1 / (d + 1 : ℝ))
      ≤ ∫⁻ x in hypersurfaceCube c₀ θ⁻¹,
          ∏ j : Fin (d + 2),
            (∑ k : ι j, w' j k * (infTube (p j k) (e j) R_cyl).indicator 1 x) ^
              (1 / (d + 1 : ℝ)) := by
        refine setLIntegral_mono' (isClosed_hypersurfaceCube c₀ θ⁻¹).measurableSet fun x hxQ ↦ ?_
        refine Finset.prod_le_prod fun j _ ↦
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        by_cases hxT : x ∈ infTube (a j k) (v j k) 1
        · have hne : k ∈ {k' | (infTube (a j k') (v j k') 1 ∩ hypersurfaceCube c₀ θ⁻¹).Nonempty} :=
            ⟨x, hxT, hxQ⟩
          simp only [w', Set.indicator_of_mem hne, Set.indicator_of_mem hxT,
            Set.indicator_of_mem (hsub j k x hxQ hxT), le_rfl]
        · simp [Set.indicator_of_notMem hxT]
    _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
          ∏ j : Fin (d + 2),
            (∑ k : ι j, w' j k * (infTube (p j k) (e j) R_cyl).indicator 1 x) ^
              (1 / (d + 1 : ℝ)) := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (ν ^ (-(1 / (d + 1 : ℝ))) *
            ((2 * R_cyl) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w' j k) ^ (1 / (d + 1 : ℝ)) :=
        affineLoomisWhitney_infTube e he hν hR_nn hdet p w'

/-- Rescaling `y = θ • x` in the multilinear tube integral cancels `(θ⁻¹)^(d+2)`. -/
private lemma aligned_rescale_eq {d : ℕ} {θ R_thick : ℝ} (hθ : 0 < θ) (M : ℕ)
    (c_big : EuclideanSpace ℝ (Fin (d + 2)))
    (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
    (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
    (w : ∀ j, ι j → ℝ≥0∞) (hv_norm : ∀ j k, ‖v j k‖ = 1) :
    ENNReal.ofReal ((θ⁻¹ ^ (d + 2))⁻¹) *
      ∫⁻ x in hypersurfaceCube c_big ((M : ℝ) * θ⁻¹),
        ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
            (1 / (d + 1 : ℝ)) =
    ∫⁻ y in hypersurfaceCube (θ • c_big) (M : ℝ),
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 y) ^
          (1 / (d + 1 : ℝ)) := by
  have hθinv_pos : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hR₁_pow_pos : 0 < θ⁻¹ ^ (d + 2) := pow_pos hθinv_pos _
  let L : EuclideanSpace ℝ (Fin (d + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) := θ • LinearMap.id
  have hL_det : LinearMap.det L = θ ^ (d + 2) := by
    simp [L, LinearMap.det_smul, finrank_euclideanSpace]
  have hL_det_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; positivity
  have hL_map : Measure.map L volume = ENNReal.ofReal (θ⁻¹ ^ (d + 2)) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_det_ne, hL_det,
      abs_inv, abs_of_pos (pow_pos hθ _), inv_pow]
  have hpre_cube : L ⁻¹' hypersurfaceCube (θ • c_big) (M : ℝ) =
      hypersurfaceCube c_big ((M : ℝ) * θ⁻¹) := by
    ext x
    simp only [Set.mem_preimage, L, LinearMap.smul_apply, LinearMap.id_apply,
      mem_hypersurfaceCube_iff, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hθ,
      show (M : ℝ) * θ⁻¹ / 2 = ((M : ℝ) / 2) * θ⁻¹ by ring, le_mul_inv_iff₀ hθ, mul_comm]
  have hmeas_g : Measurable fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (hypersurfaceCube (θ • c_big) (M : ℝ)).indicator
        (fun y ↦ ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 y) ^
            (1 / (d + 1 : ℝ))) y :=
    (Finset.measurable_prod _ fun j _ ↦
      (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.indicator
          (measurableSet_infTube (hv_norm j k)))).pow_const _).indicator
      (isClosed_hypersurfaceCube _ _).measurableSet
  have hmap_eq := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))))
    hmeas_g L.continuous_of_finiteDimensional.measurable
  rw [hL_map, lintegral_smul_measure, smul_eq_mul] at hmap_eq
  have hcomp_eq : (fun x ↦ (hypersurfaceCube (θ • c_big) (M : ℝ)).indicator
        (fun y ↦ ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 y) ^
            (1 / (d + 1 : ℝ))) (L x)) =
      (hypersurfaceCube c_big ((M : ℝ) * θ⁻¹)).indicator
        (fun x ↦ ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
            (1 / (d + 1 : ℝ))) := by
    ext x
    rw [← hpre_cube]
    by_cases hx : L x ∈ hypersurfaceCube (θ • c_big) (M : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx)]; simp [L]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ _ from hx)]
  rw [← lintegral_indicator (isClosed_hypersurfaceCube _ _).measurableSet,
    ← lintegral_indicator (isClosed_hypersurfaceCube _ _).measurableSet,
    ← hcomp_eq, ← hmap_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hR₁_pow_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Grid decomposition and thickening step for `θ`-aligned tubes: passing from scale `S`
to thickened tubes on the rescaled cube of side `M = ⌈S * θ⌉₊`. -/
private lemma aligned_grid_rescale_step {d : ℕ}
    (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))) (he : ∀ j, ‖e j‖ = 1)
    {ν θ S : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (hS : 0 < S)
    (hdet : ν ≤ |(Matrix.of fun i j ↦ e j i).det|)
    (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
    (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
    (w : ∀ j, ι j → ℝ≥0∞)
    (hv_norm : ∀ j k, ‖v j k‖ = 1) (halign : ∀ j k, ‖v j k - e j‖ ≤ θ)
    (c₀ : EuclideanSpace ℝ (Fin (d + 2))) :
    let M : ℕ := ⌈S / θ⁻¹⌉₊
    let c_big : EuclideanSpace ℝ (Fin (d + 2)) :=
      WithLp.toLp 2 fun i ↦ (c₀ i - S / 2) + ((M : ℝ) * θ⁻¹) / 2
    let C₁ : ℝ := ν ^ (-(1 / (d + 1 : ℝ))) *
      ((2 * (Real.sqrt (d + 2 : ℕ) + 2)) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))
    ∫⁻ x in hypersurfaceCube c₀ S,
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ)) ≤
    ENNReal.ofReal C₁ *
      ∫⁻ y in hypersurfaceCube (θ • c_big) (M : ℝ),
        ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k *
            (infTube (θ • a j k) (v j k) (Real.sqrt (d + 2 : ℕ) + 1)).indicator 1 y) ^
              (1 / (d + 1 : ℝ)) := by
  classical
  intro M c_big C₁
  let R₁ : ℝ := θ⁻¹
  let R_thick : ℝ := Real.sqrt (d + 2 : ℕ) + 1
  have hθinv_pos : 0 < R₁ := inv_pos.mpr hθ
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos hS hθinv_pos)
  have hMR_ge : S ≤ (M : ℝ) * R₁ := (div_le_iff₀ hθinv_pos).mp (Nat.le_ceil (S / R₁))
  let subCenter : (Fin (d + 2) → Fin M) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun idx ↦ WithLp.toLp 2 fun i ↦ (c₀ i - S / 2) + ((idx i : ℝ) + 1 / 2) * R₁
  have hcover : hypersurfaceCube c₀ S ⊆
      ⋃ idx : Fin (d + 2) → Fin M, hypersurfaceCube (subCenter idx) R₁ := by
    intro x hx
    let idx : Fin (d + 2) → Fin M := fun i ↦
      ⟨min (M - 1) ⌊(x i - (c₀ i - S / 2)) / R₁⌋₊, by omega⟩
    refine Set.mem_iUnion.mpr ⟨idx, fun i ↦ ?_⟩
    have hxi := abs_le.mp (mem_hypersurfaceCube_iff.mp hx i)
    have hnn : 0 ≤ (x i - (c₀ i - S / 2)) / R₁ := div_nonneg (by linarith) hθinv_pos.le
    have hup : (x i - (c₀ i - S / 2)) / R₁ ≤ (M : ℝ) := (div_le_iff₀ hθinv_pos).mpr (by linarith)
    simp only [subCenter, idx]
    rcases lt_or_ge ⌊(x i - (c₀ i - S / 2)) / R₁⌋₊ M with hlt | hge
    · rw [min_eq_right (by omega), abs_le]
      have hfl1 := (le_div_iff₀ hθinv_pos).mp (Nat.floor_le hnn)
      have hfl2 := (div_lt_iff₀ hθinv_pos).mp (Nat.lt_floor_add_one ((x i - (c₀ i - S / 2)) / R₁))
      exact ⟨by linarith, by linarith⟩
    · have hfl_eq : ⌊(x i - (c₀ i - S / 2)) / R₁⌋₊ = M :=
        le_antisymm (Nat.floor_le_of_le hup) hge
      have htop : x i - (c₀ i - S / 2) = (M : ℝ) * R₁ :=
        (div_eq_iff hθinv_pos.ne').mp (le_antisymm hup (hfl_eq ▸ Nat.floor_le hnn))
      rw [min_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hdisj : Pairwise fun idx₁ idx₂ : Fin (d + 2) → Fin M ↦
      Disjoint (interior (hypersurfaceCube (subCenter idx₁) R₁))
        (interior (hypersurfaceCube (subCenter idx₂) R₁)) := by
    intro idx₁ idx₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [interior_hypersurfaceCube_eq] at hx₁ hx₂
    have h1 := abs_lt.mp (hx₁ i); have h2 := abs_lt.mp (hx₂ i)
    simp only [subCenter] at h1 h2
    have hdiff : 1 ≤ |(idx₁ i : ℝ) - (idx₂ i : ℝ)| := by
      rcases (Fin.val_ne_of_ne hi).lt_or_gt with hlt | hgt
      · have hle : (idx₁ i : ℝ) + 1 ≤ (idx₂ i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (idx₂ i : ℝ) + 1 ≤ (idx₁ i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have habs : |((idx₁ i : ℝ) - (idx₂ i : ℝ)) * R₁| < R₁ := by
      rw [show ((idx₁ i : ℝ) - (idx₂ i : ℝ)) * R₁ =
        ((c₀ i - S / 2) + ((idx₁ i : ℝ) + 1 / 2) * R₁) -
          ((c₀ i - S / 2) + ((idx₂ i : ℝ) + 1 / 2) * R₁) by ring, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hθinv_pos] at habs
    linarith [mul_le_mul_of_nonneg_right hdiff hθinv_pos.le]
  have hsub_big : ∀ idx : Fin (d + 2) → Fin M,
      hypersurfaceCube (subCenter idx) R₁ ⊆ hypersurfaceCube c_big ((M : ℝ) * R₁) := by
    intro idx x hx i
    have hxi := abs_le.mp (mem_hypersurfaceCube_iff.mp hx i)
    simp only [subCenter, c_big] at hxi ⊢
    have hk_nn : 0 ≤ (idx i : ℝ) * R₁ := mul_nonneg (Nat.cast_nonneg _) hθinv_pos.le
    have hk_le : ((idx i : ℝ) + 1) * R₁ ≤ (M : ℝ) * R₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (idx i).isLt) hθinv_pos.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hthick : ∀ (idx : Fin (d + 2) → Fin M) (j : Fin (d + 2)) (k : ι j),
      (infTube (a j k) (v j k) 1 ∩ hypersurfaceCube (subCenter idx) R₁).Nonempty →
      ∀ x ∈ hypersurfaceCube (subCenter idx) R₁,
        θ • x ∈ infTube (θ • a j k) (v j k) R_thick := by
    rintro idx j k ⟨p, ⟨tp, htp⟩, hpQ⟩ x hxQ
    refine ⟨θ * tp, ?_⟩
    have hxp : ‖x - p‖ ≤ Real.sqrt (d + 2 : ℕ) * R₁ := by
      have hsq : ‖x - p‖ ^ 2 ≤ ((d + 2 : ℕ) : ℝ) * R₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (d + 2), ‖(x - p) i‖ ^ 2
            ≤ ∑ _ : Fin (d + 2), R₁ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
              have h1 := mem_hypersurfaceCube_iff.mp hxQ i
              have h2 := mem_hypersurfaceCube_iff.mp hpQ i
              have hdiff : |x i - p i| ≤ R₁ := by
                calc |x i - p i| = |(x i - subCenter idx i) - (p i - subCenter idx i)| := by
                      ring_nf
                  _ ≤ |x i - subCenter idx i| + |p i - subCenter idx i| := abs_sub _ _
                  _ ≤ R₁ / 2 + R₁ / 2 := add_le_add h1 h2
                  _ = R₁ := by ring
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = ((d + 2 : ℕ) : ℝ) * R₁ ^ 2 := by simp
      have hprod : (Real.sqrt (d + 2 : ℕ) * R₁) ^ 2 = ((d + 2 : ℕ) : ℝ) * R₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)
    have hEq : θ • x - (θ • a j k + (θ * tp) • v j k) =
        θ • ((x - p) + (p - (a j k + tp • v j k))) := by
      rw [mul_smul, ← smul_add, ← smul_sub]; congr 1; abel
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
    calc θ * ‖(x - p) + (p - (a j k + tp • v j k))‖
        ≤ θ * (‖x - p‖ + ‖p - (a j k + tp • v j k)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hθ.le
      _ ≤ θ * (Real.sqrt (d + 2 : ℕ) * R₁ + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hxp htp) hθ.le
      _ = Real.sqrt (d + 2 : ℕ) + θ := by
          rw [mul_add, mul_left_comm, mul_inv_cancel₀ hθ.ne', mul_one, mul_one]
      _ ≤ R_thick := by dsimp [R_thick]; linarith
  let hitW : (Fin (d + 2) → Fin M) → ∀ j, ι j → ℝ≥0∞ := fun idx j k ↦
    {k' : ι j | (infTube (a j k') (v j k') 1 ∩
      hypersurfaceCube (subCenter idx) R₁).Nonempty}.indicator (w j) k
  have hstep_sum :
      ∫⁻ x in hypersurfaceCube c₀ S,
        ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
            (1 / (d + 1 : ℝ)) ≤
      ENNReal.ofReal C₁ *
        ∑ idx : Fin (d + 2) → Fin M,
          ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) := by
    calc ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ))
        ≤ ∫⁻ x in ⋃ idx : Fin (d + 2) → Fin M, hypersurfaceCube (subCenter idx) R₁,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                (1 / (d + 1 : ℝ)) :=
          lintegral_mono_set hcover
      _ ≤ ∑ idx : Fin (d + 2) → Fin M,
            ∫⁻ x in hypersurfaceCube (subCenter idx) R₁,
              ∏ j : Fin (d + 2),
                (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                  (1 / (d + 1 : ℝ)) :=
          (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
      _ ≤ ∑ idx : Fin (d + 2) → Fin M,
            ENNReal.ofReal C₁ *
              ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) :=
          Finset.sum_le_sum fun idx _ ↦
            aligned_smallCube_bound e he hν hθ hdet a v w hv_norm halign (subCenter idx)
      _ = ENNReal.ofReal C₁ *
            ∑ idx : Fin (d + 2) → Fin M,
              ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) := by
          rw [Finset.mul_sum]
  have hvol_sub : ∀ idx, volume (interior (hypersurfaceCube (subCenter idx) R₁)) =
      ENNReal.ofReal (R₁ ^ (d + 2)) := fun idx ↦
    volume_interior_hypersurfaceCube (subCenter idx) hθinv_pos.le
  have hR₁_pow_pos : 0 < R₁ ^ (d + 2) := pow_pos hθinv_pos _
  have hstep_avg :
      ∑ idx : Fin (d + 2) → Fin M,
        ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) ≤
      ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
        ∫⁻ x in hypersurfaceCube c_big ((M : ℝ) * R₁),
          ∏ j : Fin (d + 2),
            (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
              (1 / (d + 1 : ℝ)) := by
    have hterm : ∀ idx : Fin (d + 2) → Fin M,
        ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) ≤
        ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
          ∫⁻ x in interior (hypersurfaceCube (subCenter idx) R₁),
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ)) := fun idx ↦ by
      have hconst :
          ENNReal.ofReal (R₁ ^ (d + 2)) *
            ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ)) ≤
          ∫⁻ x in interior (hypersurfaceCube (subCenter idx) R₁),
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ)) := by
        rw [← hvol_sub idx, mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' isOpen_interior.measurableSet fun x hx ↦ ?_
        refine Finset.prod_le_prod fun j _ ↦
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        by_cases hne :
            k ∈ {k' | (infTube (a j k') (v j k') 1 ∩
              hypersurfaceCube (subCenter idx) R₁).Nonempty}
        · simp only [hitW, Set.indicator_of_mem hne,
            Set.indicator_of_mem (hthick idx j k hne x (interior_subset hx)),
            Pi.one_apply, mul_one, le_rfl]
        · simp only [hitW, Set.indicator_of_notMem hne]; exact zero_le
      calc ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ))
          = ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
              (ENNReal.ofReal (R₁ ^ (d + 2)) *
                ∏ j : Fin (d + 2), (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ hR₁_pow_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
              ∫⁻ x in interior (hypersurfaceCube (subCenter idx) R₁),
                ∏ j : Fin (d + 2),
                  (∑ k : ι j, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                    (1 / (d + 1 : ℝ)) := by gcongr
    calc ∑ idx, ∏ j, (∑ k : ι j, hitW idx j k) ^ (1 / (d + 1 : ℝ))
        ≤ ∑ idx, ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
            ∫⁻ x in interior (hypersurfaceCube (subCenter idx) R₁),
              ∏ j, (∑ k, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ)) := Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
            ∫⁻ x in ⋃ idx, interior (hypersurfaceCube (subCenter idx) R₁),
              ∏ j, (∑ k, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ)) := by
          rw [← Finset.mul_sum, lintegral_iUnion (fun _ ↦ isOpen_interior.measurableSet) hdisj,
            tsum_fintype]
      _ ≤ ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
            ∫⁻ x in hypersurfaceCube c_big ((M : ℝ) * R₁),
              ∏ j, (∑ k, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ)) := by
          gcongr
          exact Set.iUnion_subset fun idx ↦ interior_subset.trans (hsub_big idx)
  calc ∫⁻ x in hypersurfaceCube c₀ S,
          ∏ j, (∑ k, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ))
      ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal ((R₁ ^ (d + 2))⁻¹) *
            ∫⁻ x in hypersurfaceCube c_big ((M : ℝ) * R₁),
              ∏ j, (∑ k, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 (θ • x)) ^
                (1 / (d + 1 : ℝ))) :=
        hstep_sum.trans (mul_le_mul_right hstep_avg _)
    _ = ENNReal.ofReal C₁ *
          ∫⁻ y in hypersurfaceCube (θ • c_big) (M : ℝ),
            ∏ j, (∑ k, w j k * (infTube (θ • a j k) (v j k) R_thick).indicator 1 y) ^
              (1 / (d + 1 : ℝ)) := by
        rw [aligned_rescale_eq hθ M c_big ι a v w hv_norm]

/-- Thickened-tube covering step: reducing radius-`R_thick` tubes on a cube of side `M` to
unit-radius tubes on `2^(d+2)` half-side cubes of side `M / 2`. -/
private lemma aligned_thick_cover_step {d : ℕ}
    (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))) {θ B_prev R_thick : ℝ}
    {m_cov : ℕ} (hm_cov : R_thick * Real.sqrt (d + 2 : ℕ) ≤ (m_cov : ℝ))
    (M : ℕ) (c_m_center : EuclideanSpace ℝ (Fin (d + 2)))
    (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
    (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
    (w : ∀ j, ι j → ℝ≥0∞)
    (hv_norm : ∀ j k, ‖v j k‖ = 1) (halign : ∀ j k, ‖v j k - e j‖ ≤ θ)
    (hih : ∀ (ι' : Fin (d + 2) → Type) [∀ j, Fintype (ι' j)]
      (a' v' : ∀ j, ι' j → EuclideanSpace ℝ (Fin (d + 2)))
      (w' : ∀ j, ι' j → ℝ≥0∞),
      (∀ j k, ‖v' j k‖ = 1) → (∀ j k, ‖v' j k - e j‖ ≤ θ) →
      ∀ c : EuclideanSpace ℝ (Fin (d + 2)),
        ∫⁻ y in hypersurfaceCube c ((M : ℝ) / 2),
          ∏ j : Fin (d + 2),
            (∑ k : ι' j, w' j k * (infTube (a' j k) (v' j k) 1).indicator 1 y) ^
              (1 / (d + 1 : ℝ)) ≤
        ENNReal.ofReal B_prev *
          ∏ j : Fin (d + 2), (∑ k : ι' j, w' j k) ^ (1 / (d + 1 : ℝ))) :
    ∫⁻ y in hypersurfaceCube c_m_center (M : ℝ),
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k *
          (infTube (a j k) (v j k) R_thick).indicator 1 y) ^
            (1 / (d + 1 : ℝ)) ≤
    ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) * ENNReal.ofReal B_prev *
      ENNReal.ofReal ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
      ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  let Shift := Fin (d + 2) → Fin (2 * m_cov + 1)
  let shiftVec : Shift → EuclideanSpace ℝ (Fin (d + 2)) := fun s ↦
    WithLp.toLp 2 fun i ↦ (((s i : ℝ) - (m_cov : ℝ)) / Real.sqrt (d + 2 : ℕ))
  let ι' : Fin (d + 2) → Type := fun j ↦ ι j × Shift
  let a' : ∀ j, ι' j → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun j ks ↦ a j ks.1 + shiftVec ks.2
  let v' : ∀ j, ι' j → EuclideanSpace ℝ (Fin (d + 2)) := fun j ks ↦ v j ks.1
  let w' : ∀ j, ι' j → ℝ≥0∞ := fun j ks ↦ w j ks.1
  have htube_cov : ∀ (j : Fin (d + 2)) (k : ι j) (y : EuclideanSpace ℝ (Fin (d + 2))),
      (infTube (a j k) (v j k) R_thick).indicator
        (1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞) y ≤
        ∑ s : Shift, (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator 1 y := fun j k y ↦ by
    by_cases hy : y ∈ infTube (a j k) (v j k) R_thick
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (infTube_subset_biUnion_unit (a j k) (v j k) hm_cov hy)
      calc (1 : ℝ≥0∞)
          = (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator
              (1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞) y := by
            rw [Set.indicator_of_mem hs, Pi.one_apply]
        _ ≤ ∑ s : Shift, (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator 1 y :=
            Finset.single_le_sum (f := fun s : Shift ↦
              (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator 1 y)
              (fun _ _ ↦ zero_le) (Finset.mem_univ s)
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  let halfCenter : (Fin (d + 2) → Fin 2) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun b ↦ WithLp.toLp 2 fun i ↦
      c_m_center i + (if b i = 0 then -(M : ℝ) / 4 else (M : ℝ) / 4)
  have hhalf_cover : hypersurfaceCube c_m_center (M : ℝ) ⊆
      ⋃ b : Fin (d + 2) → Fin 2, hypersurfaceCube (halfCenter b) ((M : ℝ) / 2) := by
    intro y hy
    let b : Fin (d + 2) → Fin 2 := fun i ↦ if y i ≤ c_m_center i then 0 else 1
    refine Set.mem_iUnion.mpr ⟨b, fun i ↦ ?_⟩
    have hyi := abs_le.mp (mem_hypersurfaceCube_iff.mp hy i)
    by_cases hle : y i ≤ c_m_center i
    · simp only [halfCenter, b, hle, ↓reduceIte, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hgt : c_m_center i < y i := not_le.mp hle
      simp only [halfCenter, b, hle, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hpt : ∀ y,
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (v j k) R_thick).indicator 1 y) ^
          (1 / (d + 1 : ℝ)) ≤
      ∏ j : Fin (d + 2),
        (∑ ks : ι' j, w' j ks * (infTube (a' j ks) (v' j ks) 1).indicator 1 y) ^
          (1 / (d + 1 : ℝ)) := fun y ↦ by
    refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∑ k : ι j, w j k * (infTube (a j k) (v j k) R_thick).indicator 1 y
        ≤ ∑ k : ι j, w j k *
            ∑ s : Shift, (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator 1 y :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (htube_cov j k y) _
      _ = ∑ k : ι j, ∑ s : Shift,
            w' j (k, s) * (infTube (a' j (k, s)) (v' j (k, s)) 1).indicator 1 y :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
      _ = ∑ ks : ι' j, w' j ks * (infTube (a' j ks) (v' j ks) 1).indicator 1 y := by
          exact (Fintype.sum_prod_type fun ks : ι j × Shift ↦
            w' j ks * (infTube (a' j ks) (v' j ks) 1).indicator 1 y).symm
  have hsum_w' : ∀ j : Fin (d + 2),
      ∑ ks : ι' j, w' j ks =
        ENNReal.ofReal (((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) * ∑ k : ι j, w j k := fun j ↦ by
    rw [Fintype.sum_prod_type]
    simp only [w', Shift, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ENNReal.ofReal_natCast]
  calc ∫⁻ y in hypersurfaceCube c_m_center (M : ℝ),
          ∏ j, (∑ k, w j k * (infTube (a j k) (v j k) R_thick).indicator 1 y) ^
            (1 / (d + 1 : ℝ))
      ≤ ∫⁻ y in ⋃ b : Fin (d + 2) → Fin 2, hypersurfaceCube (halfCenter b) ((M : ℝ) / 2),
          ∏ j, (∑ ks : ι' j, w' j ks * (infTube (a' j ks) (v' j ks) 1).indicator 1 y) ^
            (1 / (d + 1 : ℝ)) :=
        (lintegral_mono hpt).trans (lintegral_mono_set hhalf_cover)
    _ ≤ ∑ b : Fin (d + 2) → Fin 2,
          ∫⁻ y in hypersurfaceCube (halfCenter b) ((M : ℝ) / 2),
            ∏ j, (∑ ks : ι' j, w' j ks * (infTube (a' j ks) (v' j ks) 1).indicator 1 y) ^
              (1 / (d + 1 : ℝ)) :=
        (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    _ ≤ ∑ _ : Fin (d + 2) → Fin 2,
          ENNReal.ofReal B_prev *
            ∏ j : Fin (d + 2), (∑ ks : ι' j, w' j ks) ^ (1 / (d + 1 : ℝ)) :=
        Finset.sum_le_sum fun b _ ↦
          hih ι' a' v' w' (fun j ks ↦ hv_norm j ks.1) (fun j ks ↦ halign j ks.1) (halfCenter b)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) * ENNReal.ofReal B_prev *
          ENNReal.ofReal ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^
            ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        let c_m : ℝ≥0∞ := ENNReal.ofReal (((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ)
        have hsplit : ∀ j : Fin (d + 2),
            (∑ ks : ι' j, w' j ks) ^ (1 / (d + 1 : ℝ)) =
              c_m ^ (1 / (d + 1 : ℝ)) * (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := fun j ↦ by
          rw [hsum_w' j]
          exact ENNReal.mul_rpow_of_nonneg c_m _ (by positivity)
        simp_rw [hsplit]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          show (((2 ^ (d + 2) : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) by
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
        have hexp : (1 / (d + 1 : ℝ)) * ((d + 2 : ℕ) : ℝ) = (d + 2 : ℝ) / (d + 1 : ℝ) := by
          push_cast; ring
        rw [hexp, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ← mul_assoc, ← mul_assoc]

/-- Core Guth (2015) induction-on-scales step for `θ`-aligned infinite tubes:
for any `θ ∈ (0, 1/4]` and any `N : ℕ`, on a cube of side `S ≤ θ⁻¹ ^ N`, the multilinear Kakeya
integral is bounded by `B ^ N` times the RHS, where `B = B(d, ν)` is independent of `θ` and `N`. -/
private lemma multilinearKakeya_aligned_pow (d : ℕ)
    (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))) (he : ∀ j, ‖e j‖ = 1)
    {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4)
    (hdet : ν ≤ |(Matrix.of fun i j ↦ e j i).det|) :
    let m_cov : ℕ := ⌈(Real.sqrt (d + 2 : ℕ) + 1) * Real.sqrt (d + 2 : ℕ)⌉₊
    let B : ℝ :=
      (ν ^ (-(1 / (d + 1 : ℝ))) *
          ((2 * (Real.sqrt (d + 2 : ℕ) + 2)) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
        ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
        ((2 : ℝ) ^ (d + 2))
    ∀ (N : ℕ) (S : ℝ), 0 < S → S ≤ (θ⁻¹) ^ N →
      ∀ (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
        (w : ∀ j, ι j → ℝ≥0∞),
        (∀ j k, ‖v j k‖ = 1) →
        (∀ j k, ‖v j k - e j‖ ≤ θ) →
        ∀ c₀ : EuclideanSpace ℝ (Fin (d + 2)),
          ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                (1 / (d + 1 : ℝ)) ≤
            ENNReal.ofReal (B ^ N) *
              ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  intro m_cov B N
  have hθinv_ge : 4 ≤ θ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hθ]; simpa only [one_div] using hθ1
  have hθinv_pos : 0 < θ⁻¹ := by linarith
  have hB_pos : 0 < B := by dsimp [B]; positivity
  induction N with
  | zero =>
    intro S hS hS1 ι _ a v w _ _ c₀
    rw [pow_zero] at hS1 ⊢
    rw [ENNReal.ofReal_one, one_mul]
    calc ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                (1 / (d + 1 : ℝ))
        ≤ ∫⁻ _ in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
          refine setLIntegral_mono' (isClosed_hypersurfaceCube c₀ S).measurableSet fun x _ ↦ ?_
          refine Finset.prod_le_prod fun j _ ↦
            ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
          by_cases hx : x ∈ infTube (a j k) (v j k) 1 <;> simp [hx]
      _ = volume (hypersurfaceCube c₀ S) *
            ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ 1 * ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
          gcongr
          rw [volume_hypersurfaceCube c₀ hS.le]
          exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ hS.le hS1)
      _ = ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := one_mul _
  | succ N ih =>
    intro S hS hS_le ι _ a v w hv_norm halign c₀
    let M : ℕ := ⌈S / θ⁻¹⌉₊
    let c_big : EuclideanSpace ℝ (Fin (d + 2)) :=
      WithLp.toLp 2 fun i ↦ (c₀ i - S / 2) + ((M : ℝ) * θ⁻¹) / 2
    let C₁ : ℝ := ν ^ (-(1 / (d + 1 : ℝ))) *
      ((2 * (Real.sqrt (d + 2 : ℕ) + 2)) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos hS hθinv_pos)
    have hM_half_pos : 0 < (M : ℝ) / 2 := by
      have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos; positivity
    have hM_half_le : (M : ℝ) / 2 ≤ θ⁻¹ ^ N := by
      have hSR : S / θ⁻¹ ≤ θ⁻¹ ^ N := by
        rw [div_le_iff₀ hθinv_pos]; rwa [← pow_succ]
      have hM_lt : (M : ℝ) < θ⁻¹ ^ N + 1 :=
        (Nat.ceil_lt_add_one (div_pos hS hθinv_pos).le).trans_le (by linarith)
      have hR₁N_ge : 1 ≤ θ⁻¹ ^ N := one_le_pow₀ (by linarith)
      linarith
    have hstep1 := aligned_grid_rescale_step e he hν hθ hθ1 hS hdet ι a v w hv_norm halign c₀
    have hstep2 := aligned_thick_cover_step (B_prev := B ^ N) e
      (hm_cov := Nat.le_ceil ((Real.sqrt (d + 2 : ℕ) + 1) * Real.sqrt (d + 2 : ℕ))) M (θ • c_big) ι
      (fun j k ↦ θ • a j k) v w hv_norm halign
      (fun ι' _ a' v' w' hv' ha' c ↦ ih ((M : ℝ) / 2) hM_half_pos hM_half_le ι' a' v' w' hv' ha' c)
    have hB_eq : ENNReal.ofReal C₁ *
        (ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) * ENNReal.ofReal (B ^ N) *
          ENNReal.ofReal ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^ ((d + 2 : ℝ) / (d + 1 : ℝ)))) =
        ENNReal.ofReal (B ^ (N + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hC₁_pos.le]
      congr 1; dsimp [B, C₁]; rw [pow_succ]; ring
    calc ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j, (∑ k, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ))
        ≤ ENNReal.ofReal C₁ *
            ∫⁻ y in hypersurfaceCube (θ • c_big) (M : ℝ),
              ∏ j, (∑ k, w j k *
                (infTube (θ • a j k) (v j k) (Real.sqrt (d + 2 : ℕ) + 1)).indicator 1 y) ^
                  (1 / (d + 1 : ℝ)) := hstep1
      _ ≤ ENNReal.ofReal C₁ *
            (ENNReal.ofReal ((2 : ℝ) ^ (d + 2)) * ENNReal.ofReal (B ^ N) *
              ENNReal.ofReal ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^
                ((d + 2 : ℝ) / (d + 1 : ℝ))) *
              ∏ j, (∑ k, w j k) ^ (1 / (d + 1 : ℝ))) := by gcongr
      _ = ENNReal.ofReal (B ^ (N + 1)) *
            ∏ j, (∑ k, w j k) ^ (1 / (d + 1 : ℝ)) := by
          rw [← mul_assoc, hB_eq]

/-- **Aligned Multilinear Kakeya Inequality**: for any `ε > 0`, `ν > 0`, there exists `θ ∈ (0, 1/4]`
and `C > 0` such that any `θ`-aligned transverse family of infinite unit-radius cylinders satisfies
the `S ^ ε` multilinear Kakeya bound on every cube of side `S ≥ 1`. -/
theorem multilinearKakeya_aligned (d : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2))), (∀ j, ‖e j‖ = 1) →
        ν ≤ |(Matrix.of fun i j ↦ e j i).det| →
        ∀ (S : ℝ), 1 ≤ S →
          ∀ (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
            (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
            (w : ∀ j, ι j → ℝ≥0∞),
            (∀ j k, ‖v j k‖ = 1) →
            (∀ j k, ‖v j k - e j‖ ≤ θ) →
            ∀ c₀ : EuclideanSpace ℝ (Fin (d + 2)),
              ∫⁻ x in hypersurfaceCube c₀ S,
                ∏ j : Fin (d + 2),
                  (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                    (1 / (d + 1 : ℝ)) ≤
                ENNReal.ofReal (C * S ^ ε) *
                  ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  let m_cov : ℕ := ⌈(Real.sqrt (d + 2 : ℕ) + 1) * Real.sqrt (d + 2 : ℕ)⌉₊
  let B : ℝ :=
    (ν ^ (-(1 / (d + 1 : ℝ))) *
        ((2 * (Real.sqrt (d + 2 : ℕ) + 2)) ^ (d + 1)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
      ((((2 * m_cov + 1) ^ (d + 2) : ℕ) : ℝ) ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
      ((2 : ℝ) ^ (d + 2))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let B₁ : ℝ := max B 1
  have hB₁_ge1 : 1 ≤ B₁ := le_max_right _ _
  have hB_le : B ≤ B₁ := le_max_left _ _
  let θ : ℝ := min (1 / 4) (B₁ ^ (-(1 / ε)))
  have hθ_pos : 0 < θ := lt_min (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  have hθ_le : θ ≤ 1 / 4 := min_le_left _ _
  have hB_le_θ : B ≤ (θ⁻¹) ^ ε := by
    have hθ_le2 : θ ≤ B₁ ^ (-(1 / ε)) := min_le_right _ _
    have hinv_ge : B₁ ^ (1 / ε) ≤ θ⁻¹ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ B₁)] at hθ_le2
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos (by linarith) _) hθ_pos).mpr hθ_le2
    calc B ≤ B₁ := hB_le
      _ = (B₁ ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by linarith : 0 ≤ B₁), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (θ⁻¹) ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hinv_ge hε.le
  refine ⟨θ, (θ⁻¹) ^ ε, hθ_pos, hθ_le, Real.rpow_pos_of_pos (inv_pos.mpr hθ_pos) _,
    fun e he hdet S hS ι _ a v w hv_norm halign c₀ ↦ ?_⟩
  have hθinv_gt1 : 1 < θ⁻¹ := by
    have : (4 : ℝ) ≤ θ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hθ_pos]; simpa only [one_div] using hθ_le
    linarith
  have hlog_pos : 0 < Real.log (θ⁻¹) := Real.log_pos hθinv_gt1
  let N : ℕ := ⌈Real.log S / Real.log (θ⁻¹)⌉₊
  have hN_ge : Real.log S / Real.log (θ⁻¹) ≤ (N : ℝ) := Nat.le_ceil _
  have hS_le_pow : S ≤ (θ⁻¹) ^ N := by
    have h1 : Real.log S ≤ (N : ℝ) * Real.log (θ⁻¹) := (div_le_iff₀ hlog_pos).mp hN_ge
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by linarith) (pow_pos (by linarith) N)).mp h1
  have hpow_le : B ^ N ≤ (θ⁻¹) ^ ε * S ^ ε := by
    have hN_lt : (N : ℝ) < Real.log S / Real.log (θ⁻¹) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hS) hlog_pos.le)
    have hpow_θ : (θ⁻¹) ^ N ≤ θ⁻¹ * S := by
      rw [← Real.log_le_log_iff (pow_pos (by linarith) N) (by positivity),
        Real.log_pow, Real.log_mul (inv_pos.mpr hθ_pos).ne' (by linarith)]
      have hmul := (mul_lt_mul_of_pos_right hN_lt hlog_pos).le
      rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at hmul
      linarith
    calc B ^ N ≤ ((θ⁻¹) ^ ε) ^ N := pow_le_pow_left₀ hB_pos.le hB_le_θ N
      _ = ((θ⁻¹) ^ N) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      _ ≤ (θ⁻¹ * S) ^ ε := Real.rpow_le_rpow (pow_nonneg (by positivity) N) hpow_θ hε.le
      _ = (θ⁻¹) ^ ε * S ^ ε := Real.mul_rpow (by positivity) (by linarith)
  exact (multilinearKakeya_aligned_pow d e he hν hθ_pos hθ_le hdet N S (by linarith) hS_le_pow
    ι a v w hv_norm halign c₀).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow_le) _)

/-- Finite grid cell assignment on the unit sphere in `ℝ^{d + 2}` with diameter `≤ θ`. -/
private lemma exists_unitSphere_cell_partition (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (G : ℕ) (cellIdx : EuclideanSpace ℝ (Fin (d + 2)) → (Fin (d + 2) → Fin G)),
      0 < G ∧ ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2)),
        ‖u₁‖ = 1 → ‖u₂‖ = 1 → cellIdx u₁ = cellIdx u₂ → ‖u₁ - u₂‖ ≤ θ := by
  let r_cell : ℝ := θ / Real.sqrt (d + 2 : ℕ)
  have hr_pos : 0 < r_cell := div_pos hθ (Real.sqrt_pos.mpr (by positivity))
  let G : ℕ := ⌈2 / r_cell⌉₊
  have hG_pos : 0 < G := Nat.ceil_pos.mpr (div_pos zero_lt_two hr_pos)
  let cellIdx : EuclideanSpace ℝ (Fin (d + 2)) → (Fin (d + 2) → Fin G) := fun u i ↦
    ⟨min (G - 1) ⌊(u i + 1) / r_cell⌋₊, by omega⟩
  refine ⟨G, cellIdx, hG_pos, fun u₁ u₂ hu₁ hu₂ hEq ↦ ?_⟩
  have hcoord : ∀ i : Fin (d + 2), |u₁ i - u₂ i| ≤ r_cell := fun i ↦ by
    have hval : (cellIdx u₁ i).val = (cellIdx u₂ i).val := congrArg (fun f ↦ (f i).val) hEq
    have hbound : ∀ u : EuclideanSpace ℝ (Fin (d + 2)), ‖u‖ = 1 →
        ((cellIdx u i).val : ℝ) * r_cell ≤ u i + 1 ∧
          u i + 1 ≤ (((cellIdx u i).val : ℝ) + 1) * r_cell := fun u hu ↦ by
      have hui : |u i| ≤ 1 := by
        simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u i
      have hnn : 0 ≤ (u i + 1) / r_cell := div_nonneg (by linarith [(abs_le.mp hui).1]) hr_pos.le
      have hGr : 2 ≤ (G : ℝ) * r_cell := (div_le_iff₀ hr_pos).mp (Nat.le_ceil _)
      have hup : (u i + 1) / r_cell ≤ (G : ℝ) :=
        (div_le_iff₀ hr_pos).mpr (by linarith [(abs_le.mp hui).2])
      simp only [cellIdx]
      rcases lt_or_ge ⌊(u i + 1) / r_cell⌋₊ G with hlt | hge
      · rw [min_eq_right (by omega)]
        exact ⟨(le_div_iff₀ hr_pos).mp (Nat.floor_le hnn),
          ((div_lt_iff₀ hr_pos).mp (Nat.lt_floor_add_one _)).le⟩
      · have hfl : ⌊(u i + 1) / r_cell⌋₊ = G := le_antisymm (Nat.floor_le_of_le hup) hge
        have htop : u i + 1 = (G : ℝ) * r_cell :=
          (div_eq_iff hr_pos.ne').mp (le_antisymm hup (hfl ▸ Nat.floor_le hnn))
        rw [min_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ G), Nat.cast_one]
        exact ⟨by linarith, by linarith⟩
    have h1 := hbound u₁ hu₁; have h2 := hbound u₂ hu₂
    rw [hval] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖u₁ - u₂‖ ^ 2 ≤ θ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin (d + 2), ‖(u₁ - u₂) i‖ ^ 2
        ≤ ∑ _ : Fin (d + 2), r_cell ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = ((d + 2 : ℕ) : ℝ) * r_cell ^ 2 := by simp
      _ = θ ^ 2 := by
          dsimp [r_cell]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          field_simp [(show ((d + 2 : ℕ) : ℝ) ≠ 0 by positivity)]
  exact nonneg_le_nonneg_of_sq_le_sq hθ.le (by linarith)

/-- **General Transverse Multilinear Kakeya Inequality** in `ℝ^{d + 2}` ($d + 2 \ge 2$):
for every `ε > 0` and `ν > 0`, there exists `C > 0` such that for all scales `S ≥ 1` and all
finite families of unit-radius cylinders whose directions satisfy `|det(v_0, ..., v_{d+1})| ≥ ν`,
`∫⁻_{Q(c₀, S)} ∏_j (∑_k w_{j,k} 1_{T_{j,k}})^{1/(d+1)} ≤ C S^ε ∏_j (∑_k w_{j,k})^{1/(d+1)}`. -/
theorem multilinearKakeya_general (d : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ), 1 ≤ S →
      ∀ (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
        (w : ∀ j, ι j → ℝ≥0∞),
        (∀ j k, ‖v j k‖ = 1) →
        (∀ k : ∀ j, ι j, ν ≤ |(Matrix.of fun i j ↦ v j (k j) i).det|) →
        ∀ c₀ : EuclideanSpace ℝ (Fin (d + 2)),
          ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
                (1 / (d + 1 : ℝ)) ≤
            ENNReal.ofReal (C * S ^ ε) *
              ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  classical
  obtain ⟨θ, C₀, hθ_pos, _, hC₀_pos, haligned⟩ := multilinearKakeya_aligned d hε hν
  obtain ⟨G, cellIdx, hG_pos, hcell_diam⟩ := exists_unitSphere_cell_partition d hθ_pos
  let Cell := Fin (d + 2) → Fin G
  let N_cells : ℕ := Fintype.card (Fin (d + 2) → Cell)
  have hN_pos : 0 < (N_cells : ℝ) := by
    have : 0 < N_cells := by
      dsimp [N_cells]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact pow_pos (pow_pos hG_pos _) _
    exact_mod_cast this
  refine ⟨(N_cells : ℝ) * C₀, mul_pos hN_pos hC₀_pos,
    fun S hS ι _ a v w hv_norm hdet c₀ ↦ ?_⟩
  let cellSub : ∀ j, Cell → Finset (ι j) :=
    fun j c ↦ Finset.univ.filter fun k : ι j ↦ cellIdx (v j k) = c
  let termCell : (Fin (d + 2) → Cell) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞ :=
    fun g x ↦ ∏ j : Fin (d + 2),
      (∑ k ∈ cellSub j (g j), w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
        (1 / (d + 1 : ℝ))
  -- Pointwise subadditivity over cell tuples `g : Fin (d + 2) → Cell`
  have hsubadd : ∀ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ)) ≤
      ∑ g : Fin (d + 2) → Cell, termCell g x := fun x ↦ by
    have hfactor : ∀ j : Fin (d + 2),
        (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ)) ≤
        ∑ c : Cell,
          (∑ k ∈ cellSub j c, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
            (1 / (d + 1 : ℝ)) := fun j ↦ by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (ι j)) (fun k ↦ cellIdx (v j k))]
      exact ennreal_rpow_sum_le_sum_rpow Finset.univ _ (by positivity)
        (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (d + 1 : ℝ)) (by positivity))
    calc ∏ j : Fin (d + 2),
            (∑ k : ι j, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ))
        ≤ ∏ j : Fin (d + 2), ∑ c : Cell,
            (∑ k ∈ cellSub j c, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^
              (1 / (d + 1 : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ hfactor j
      _ = ∑ g : Fin (d + 2) → Cell, termCell g x := Fintype.prod_sum _
  -- Bound each tuple `g : Fin (d + 2) → Cell`
  have htuple : ∀ g : Fin (d + 2) → Cell,
      ∫⁻ x in hypersurfaceCube c₀ S, termCell g x ≤
        ENNReal.ofReal (C₀ * S ^ ε) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := fun g ↦ by
    by_cases hall : ∀ j : Fin (d + 2), (cellSub j (g j)).Nonempty
    · let k₀ : ∀ j, ι j := fun j ↦ (hall j).choose
      have hk₀_mem : ∀ j, cellIdx (v j (k₀ j)) = g j := fun j ↦
        (Finset.mem_filter.mp (hall j).choose_spec).2
      let e : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) := fun j ↦ v j (k₀ j)
      have he : ∀ j, ‖e j‖ = 1 := fun j ↦ hv_norm j (k₀ j)
      have he_det : ν ≤ |(Matrix.of fun i j ↦ e j i).det| := hdet k₀
      let ιg : Fin (d + 2) → Type := fun j ↦ {k : ι j // k ∈ cellSub j (g j)}
      have halign : ∀ j (k : ιg j), ‖v j k.val - e j‖ ≤ θ := fun j k ↦
        hcell_diam _ _ (hv_norm j k.val) (he j)
          ((Finset.mem_filter.mp k.property).2.trans (hk₀_mem j).symm)
      have hterm_eq : ∀ x, termCell g x =
          ∏ j : Fin (d + 2),
            (∑ k : ιg j, w j k.val * (infTube (a j k.val) (v j k.val) 1).indicator 1 x) ^
              (1 / (d + 1 : ℝ)) := fun x ↦ by
        refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ (1 / (d + 1 : ℝ))) ?_
        exact (Finset.sum_coe_sort (cellSub j (g j))
          (fun k ↦ w j k * (infTube (a j k) (v j k) 1).indicator 1 x)).symm
      simp_rw [hterm_eq]
      have hb := haligned e he he_det S hS ιg
        (fun j k ↦ a j k.val) (fun j k ↦ v j k.val) (fun j k ↦ w j k.val)
        (fun j k ↦ hv_norm j k.val) halign c₀
      refine hb.trans (mul_le_mul_right (Finset.prod_le_prod fun j _ ↦
        ENNReal.rpow_le_rpow ?_ (by positivity)) _)
      rw [Finset.sum_coe_sort (cellSub j (g j)) (w j)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      have hzero : ∀ x, termCell g x = 0 := fun x ↦ by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hj₀, Finset.sum_empty, ENNReal.zero_rpow_of_pos (by positivity)]
      simp_rw [hzero]; simp
  have hmeas_g : ∀ g ∈ (Finset.univ : Finset (Fin (d + 2) → Cell)),
      Measurable (termCell g) := fun g _ ↦
    Finset.measurable_prod _ fun j _ ↦
      (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.indicator
          (measurableSet_infTube (hv_norm j k)))).pow_const _
  calc ∫⁻ x in hypersurfaceCube c₀ S,
          ∏ j, (∑ k, w j k * (infTube (a j k) (v j k) 1).indicator 1 x) ^ (1 / (d + 1 : ℝ))
      ≤ ∫⁻ x in hypersurfaceCube c₀ S, ∑ g : Fin (d + 2) → Cell, termCell g x :=
        setLIntegral_mono' (isClosed_hypersurfaceCube c₀ S).measurableSet fun x _ ↦ hsubadd x
    _ = ∑ g : Fin (d + 2) → Cell, ∫⁻ x in hypersurfaceCube c₀ S, termCell g x :=
        lintegral_finsetSum Finset.univ hmeas_g
    _ ≤ ∑ _ : Fin (d + 2) → Cell,
          ENNReal.ofReal (C₀ * S ^ ε) *
            ∏ j, (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) :=
        Finset.sum_le_sum fun g _ ↦ htuple g
    _ = ENNReal.ofReal ((N_cells : ℝ) * C₀ * S ^ ε) *
          ∏ j, (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          show (N_cells : ℝ≥0∞) = ENNReal.ofReal (N_cells : ℝ) from (ENNReal.ofReal_natCast _).symm,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

end MultilinearKakeya

end MeasureTheory
