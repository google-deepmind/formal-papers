module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon

/-!
# Colorful Carathéodory, Colorful Helly, Tverberg's Theorem, and Centerpoints

This module formalizes the colorful and partition theorems of combinatorial convexity in
finite-dimensional real vector spaces:

- **Bárány's colorful Carathéodory theorem** (`Convex.colorful_caratheodory`,
  `Convex.colorful_caratheodory_fintype`): if a point $x \in E$ lies in the convex hulls of
  $\dim_{\mathbb{R}} E + 1$ color classes, then $x$ lies in the convex hull of a rainbow
  transversal choosing one point from each color class.
- **The Lovász–Bárány colorful Helly theorem** (`Convex.colorful_helly`): if
  $\dim_{\mathbb{R}} E + 1$ nonempty finite families of convex subsets of $E$ have the property
  that every rainbow selection intersects nontrivially, then at least one entire color family has a
  common point.
- **Tverberg's partition theorem and simplex-multiplicity sharpness**
  (`Convex.tverberg_partition`, `Convex.exists_not_tverberg_partition`): every family of at least
  $(r - 1)(\dim_{\mathbb{R}} E + 1) + 1$ points in $E$ partitions into $r$ pairwise disjoint
  nonempty parts whose image convex hulls share a common point, whereas $(r - 1)(d + 1)$ points in
  $\mathbb{R}^d$ formed by repeating the $d + 1$ vertices of the standard simplex $r - 1$ times
  each admit no $r$ pairwise disjoint subsets with intersecting image convex hulls.
- **Centerpoints and Rado's centerpoint theorem** (`Convex.IsCenterpoint`,
  `Convex.exists_isCenterpoint`, `Convex.exists_mem_convexHull_isCenterpoint`,
  `Convex.exists_linearMap_card_le_one_stdEuclideanVertices`): every finite point family in $E$
  admits a centerpoint (inside $\mathrm{conv}(f(I))$ when $I$ is nonempty), and the factor
  $\dim_{\mathbb{R}} E + 1$ is sharp on the standard simplex `Affine.Simplex.stdEuclideanVertices`
  in $\mathbb{R}^d$ ($d \ge 1$), together with nontrivial positive and negative centerpoint
  witnesses (`Convex.isCenterpoint_barycenter_stdEuclideanVertices`,
  `Convex.not_isCenterpoint_two_smul_single_stdEuclideanVertices`,
  `Convex.exists_isCenterpoint_stdEuclideanVertices`,
  `Convex.exists_not_isCenterpoint_stdEuclideanVertices`).

## Main declarations

- `Convex.colorful_caratheodory`, `Convex.colorful_caratheodory_fintype`: Bárány's colorful
  Carathéodory theorem for `Fin (Module.finrank ℝ E + 1)` and general `[Fintype ι]` indexings.
- `Convex.colorful_helly`: the Lovász–Bárány colorful Helly theorem.
- `Convex.tverberg_partition`: Tverberg's $(r - 1)(d + 1) + 1$ partition theorem via Sarkaria's
  lifting.
- `Convex.exists_not_tverberg_partition`: simplex-multiplicity sharpness of Tverberg's bound.
- `Convex.IsCenterpoint`: half-space depth predicate characterizing centerpoints of finite point
  families via linear functionals.
- `Convex.exists_isCenterpoint`, `Convex.exists_mem_convexHull_isCenterpoint`: Rado's centerpoint
  existence theorem.
- `Convex.exists_linearMap_card_le_one_stdEuclideanVertices`: sharpness of the factor $d + 1$ in
  Rado's centerpoint bound on `Affine.Simplex.stdEuclideanVertices`.
- `Convex.isCenterpoint_barycenter_stdEuclideanVertices`,
  `Convex.not_isCenterpoint_two_smul_single_stdEuclideanVertices`,
  `Convex.exists_isCenterpoint_stdEuclideanVertices`,
  `Convex.exists_not_isCenterpoint_stdEuclideanVertices`: positive and negative centerpoint
  witnesses on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$).
-/

public section

open Function Set Finset
open scoped Pointwise

namespace Convex

/-! ### Metric-projection helpers in Euclidean spaces -/

private lemma exists_min_norm_of_isCompact_convex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {M : Set F} (hne : M.Nonempty) (hcomp : IsCompact M)
    (hconv : Convex ℝ M) :
    ∃ x ∈ M, (∀ w ∈ M, ‖x‖ ≤ ‖w‖) ∧ ∀ w ∈ M, ‖x‖ ^ 2 ≤ inner ℝ x w := by
  obtain ⟨x, hx_mem, hx_min⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv 0
  refine ⟨x, hx_mem, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hbdd : BddBelow (Set.range fun y : M ↦ ‖(0 : F) - y‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hle := ciInf_le hbdd ⟨w, hw⟩
    rw [← hx_min] at hle
    simpa only [zero_sub, norm_neg] using hle
  · have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hx_mem).mp hx_min w hw
    have h2 : inner ℝ (0 - x) (w - x) = ‖x‖ ^ 2 - inner ℝ x w := by
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    linarith

private lemma unique_min_norm_of_convex {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : Set F} (hconv : Convex ℝ M) {x z : F} (hx : x ∈ M) (hz : z ∈ M)
    (hmin : ∀ w ∈ M, ‖x‖ ≤ ‖w‖) (hle : ‖z‖ ≤ ‖x‖) : z = x := by
  by_contra hne
  let mid : F := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
  have hmid_ge : ‖x‖ ≤ ‖mid‖ := hmin mid (hconv hx hz (by norm_num) (by norm_num) (by norm_num))
  have hpar := parallelogram_law_with_norm_mul ℝ x z
  have hsum_eq : x + z = (2 : ℝ) • mid := by
    rw [show mid = (1 / 2 : ℝ) • (x + z) from (smul_add _ _ _).symm, smul_smul]; norm_num
  have hsum_norm : ‖x + z‖ = 2 * ‖mid‖ := by
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hdiff_pos : 0 < ‖x - z‖ * ‖x - z‖ :=
    mul_self_pos.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  rw [hsum_norm] at hpar
  linarith [mul_self_le_mul_self (norm_nonneg z) hle,
    mul_self_le_mul_self (norm_nonneg x) hmid_ge]

private lemma exists_fintype_weights_of_mem_convexHull_range {E ι : Type*} [AddCommGroup E]
    [Module ℝ E] [Fintype ι] {c : ι → E} {p : E} (hp : p ∈ convexHull ℝ (Set.range c)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • c i = p := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hp
  refine ⟨fun i ↦ if i ∈ s then w i else 0,
    fun i ↦ by dsimp only; split_ifs with hi; exacts [hw0 i hi, le_rfl],
    by rw [Finset.sum_ite_mem, Finset.univ_inter, hw1], ?_⟩
  rw [affineCombination_eq_linear_combination s c w hw1] at hcomb
  simpa [ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hcomb

/-! ### Bárány's colorful Carathéodory theorem -/

private lemma exists_unused_color_of_inner_ge_norm_sq {d : ℕ}
    {c : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {p : EuclideanSpace ℝ (Fin d)}
    (hp0 : p ≠ 0) (hp_mem : p ∈ convexHull ℝ (Set.range c))
    (hinner : ∀ i, ‖p‖ ^ 2 ≤ inner ℝ p (c i)) :
    ∃ k : Fin (d + 1), p ∈ convexHull ℝ (c '' {i | i ≠ k}) := by
  classical
  obtain ⟨lw, hlw0, hlw1, hlwsum⟩ := exists_fintype_weights_of_mem_convexHull_range hp_mem
  let J : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ 0 < lw i)
  have hJ_eq : ∀ i ∈ J, inner ℝ p (c i) = ‖p‖ ^ 2 := by
    intro i hi
    have hpos : 0 < lw i := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hlt : ‖p‖ ^ 2 < inner ℝ p (c i) := lt_of_le_of_ne (hinner i) (Ne.symm hne)
    have h1 : ∑ j, lw j * ‖p‖ ^ 2 < ∑ j, lw j * inner ℝ p (c j) :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hinner j) (hlw0 j))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hpos⟩
    have hsum_gt : ‖p‖ ^ 2 < ∑ j, lw j * inner ℝ p (c j) := by
      simpa [← Finset.sum_mul, hlw1] using h1
    have hsum_eq : ∑ j, lw j * inner ℝ p (c j) = ‖p‖ ^ 2 := by
      calc ∑ j, lw j * inner ℝ p (c j)
          = ∑ j, inner ℝ p (lw j • c j) := by simp_rw [real_inner_smul_right]
        _ = inner ℝ p (∑ j, lw j • c j) := (inner_sum _ _ _).symm
        _ = ‖p‖ ^ 2 := by rw [hlwsum, real_inner_self_eq_norm_sq]
    linarith
  have hJ_zero : ∀ i ∉ J, lw i = 0 := fun i hiJ ↦ by
    have : ¬ 0 < lw i := fun h ↦ hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    linarith [hlw0 i]
  have hp_in_J : p ∈ convexHull ℝ (c '' (J : Set (Fin (d + 1)))) := by
    have hlwJ1 : ∑ i ∈ J, lw i = 1 := by
      rw [← hlw1]; exact Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ hJ_zero i hiJ
    have hlwJsum : ∑ i ∈ J, lw i • c i = p := by
      rw [← hlwsum]
      exact Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by simp [hJ_zero i hiJ]
    rw [← hlwJsum, ← Finset.centerMass_eq_of_sum_1 J c hlwJ1]
    exact J.centerMass_mem_convexHull (fun i _ ↦ hlw0 i) (by linarith)
      (fun i hi ↦ Set.mem_image_of_mem c hi)
  obtain ⟨ι, _, z, w, hzs, hz_aff, hw0, hw1, hwsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp_in_J
  have horth : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker (innerSL ℝ p).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨ia, rfl⟩, _, ⟨ib, rfl⟩, rfl⟩
    obtain ⟨ja, hja, hza⟩ := hzs (mem_range_self ia)
    obtain ⟨jb, hjb, hzb⟩ := hzs (mem_range_self ib)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, vsub_eq_sub, inner_sub_right]
    rw [← hza, ← hzb, hJ_eq ja hja, hJ_eq jb hjb, sub_self]
  have hker_ne_top : LinearMap.ker (innerSL ℝ p).toLinearMap ≠ ⊤ := fun htop ↦ by
    have : p ∈ LinearMap.ker (innerSL ℝ p).toLinearMap := htop ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact hp0 this
  have hfin_lt : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) < d :=
    (Submodule.finrank_mono horth).trans_lt
      ((Submodule.finrank_lt hker_ne_top).trans_eq finrank_euclideanSpace_fin)
  have hcard_le : Fintype.card ι ≤ d := by
    have h1 := hz_aff.card_le_finrank_succ; omega
  choose g _ hgc using fun a : ι ↦ hzs (mem_range_self a)
  have hcard_im : #(Finset.univ.image g) < #(Finset.univ : Finset (Fin (d + 1))) :=
    Finset.card_image_le.trans_lt (hcard_le.trans_lt (by simp))
  obtain ⟨k, -, hk_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_im
  refine ⟨k, mem_convexHull_of_exists_fintype w z (fun a ↦ (hw0 a).le) hw1 (fun a ↦ ?_) hwsum⟩
  exact ⟨g a, fun h ↦ hk_not_mem (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)), hgc a⟩

private lemma exists_segment_norm_lt_of_inner_nonpos {d : ℕ}
    {p u : EuclideanSpace ℝ (Fin d)} (hp0 : p ≠ 0) (hu : inner ℝ p u ≤ 0) :
    ∃ q ∈ segment ℝ p u, ‖q‖ < ‖p‖ := by
  have hnorm_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp0)
  have hdiff_ne : u - p ≠ 0 := fun h0_diff ↦ by
    rw [sub_eq_zero.mp h0_diff, real_inner_self_eq_norm_sq] at hu; linarith
  have hdiff_pos : 0 < ‖u - p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiff_ne)
  let t : ℝ := min (1 / 2) (‖p‖ ^ 2 / ‖u - p‖ ^ 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hnorm_pos hdiff_pos)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q : EuclideanSpace ℝ (Fin d) := (1 - t) • p + t • u
  refine ⟨q, ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩, ?_⟩
  have hq_eq : q = p + t • (u - p) := by simp only [q, smul_sub, sub_smul, one_smul]; abel
  have hq_sq : ‖q‖ ^ 2 < ‖p‖ ^ 2 := by
    have hexp : ‖q‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * inner ℝ p (u - p) + t ^ 2 * ‖u - p‖ ^ 2 := by
      rw [hq_eq, @norm_add_sq_real (EuclideanSpace ℝ (Fin d)), real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le]; ring
    have hinner_diff : inner ℝ p (u - p) ≤ -‖p‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
    have ht_bound : t * ‖u - p‖ ^ 2 ≤ ‖p‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hdiff_pos.le).trans_eq
        (div_mul_cancel₀ _ hdiff_pos.ne')
    calc ‖q‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * inner ℝ p (u - p) + t * (t * ‖u - p‖ ^ 2) := by
          linarith [hexp]
      _ ≤ ‖p‖ ^ 2 + 2 * t * (-‖p‖ ^ 2) + t * ‖p‖ ^ 2 := by gcongr
      _ = ‖p‖ ^ 2 - t * ‖p‖ ^ 2 := by ring
      _ < ‖p‖ ^ 2 := sub_lt_self _ (mul_pos ht_pos hnorm_pos)
  by_contra! hle
  linarith [sq_le_sq' (by linarith [norm_nonneg q, norm_nonneg p]) hle]

private lemma euclid_zero_colorful_caratheodory {d : ℕ}
    {S : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (h0 : ∀ i, (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S i)) :
    ∃ z : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, z i ∈ S i) ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range z) := by
  classical
  have hfin : ∀ i, ∃ F : Finset (EuclideanSpace ℝ (Fin d)),
      (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ S i ∧
        (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
    intro i
    have hi := h0 i
    rw [convexHull_eq_union_convexHull_finite_subsets] at hi
    simpa only [mem_iUnion, exists_prop] using hi
  choose F hFS hF0 using hfin
  have hFne : ∀ i, (F i).Nonempty := fun i ↦ by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨0, hF0 i⟩
  let Ω : Finset (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Fintype.piFinset F
  choose p hp_mem hp_norm hp_inner using fun c : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦
    exists_min_norm_of_isCompact_convex ⟨c 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
      ((Set.finite_range c).isCompact_convexHull ℝ) (convex_convexHull ℝ (Set.range c))
  obtain ⟨c, hcΩ, hc_min⟩ := Ω.exists_min_image (fun c ↦ ‖p c‖) (Fintype.piFinset_nonempty.mpr hFne)
  have hcF : ∀ i, c i ∈ F i := fun i ↦ Fintype.mem_piFinset.mp hcΩ i
  refine ⟨c, fun i ↦ hFS i (hcF i), ?_⟩
  by_cases hp0 : p c = 0
  · exact hp0 ▸ hp_mem c
  exfalso
  obtain ⟨k, hpk⟩ := exists_unused_color_of_inner_ge_norm_sq hp0 (hp_mem c)
    (fun i ↦ hp_inner c (c i) (subset_convexHull ℝ _ (mem_range_self i)))
  have hu_ex : ∃ u ∈ F k, inner ℝ (p c) u ≤ 0 := by
    by_contra! hall
    have h0_pos : 0 < inner ℝ (p c) (0 : EuclideanSpace ℝ (Fin d)) := by
      have hx := hF0 k
      rw [Finset.mem_convexHull'] at hx
      obtain ⟨μ, hμ0, hμ1, hμsum⟩ := hx
      obtain ⟨u₀, hu₀, hμpos⟩ : ∃ u₀ ∈ F k, 0 < μ u₀ := by
        by_contra! hle
        have : ∑ y ∈ F k, μ y = 0 := Finset.sum_eq_zero fun y hy ↦ le_antisymm (hle y hy) (hμ0 y hy)
        linarith
      rw [← hμsum, inner_sum]
      simp_rw [real_inner_smul_right]
      exact lt_of_lt_of_le (mul_pos hμpos (hall u₀ hu₀))
        (Finset.single_le_sum (fun y hy ↦ mul_nonneg (hμ0 y hy) (hall y hy).le) hu₀)
    simp at h0_pos
  obtain ⟨u, huF, hu_le⟩ := hu_ex
  let c' : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Function.update c k u
  have hc'Ω : c' ∈ Ω := Fintype.mem_piFinset.mpr fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [c'] using huF
    · simpa [c', hik] using hcF i
  have hp_in_c' : p c ∈ convexHull ℝ (Set.range c') :=
    convexHull_mono (by rintro _ ⟨i, hik, rfl⟩; exact ⟨i, by simp [c', Function.update_of_ne hik]⟩)
      hpk
  have hu_in_c' : u ∈ convexHull ℝ (Set.range c') := subset_convexHull ℝ _ ⟨k, by simp [c']⟩
  obtain ⟨q, hq_seg, hq_lt⟩ := exists_segment_norm_lt_of_inner_nonpos hp0 hu_le
  have hq_mem : q ∈ convexHull ℝ (Set.range c') :=
    (convex_convexHull ℝ _).segment_subset hp_in_c' hu_in_c' hq_seg
  linarith [hp_norm c' q hq_mem, hc_min c' hc'Ω]

/-- **Bárány's colorful Carathéodory theorem**: in a finite-dimensional real vector space `E`, if a
point `x` belongs to the convex hulls of `Module.finrank ℝ E + 1` subsets `S 0, …, S d`, then there
exists a rainbow transversal `z` with `z i ∈ S i` for every `i` such that `x` belongs to the convex
hull of `Set.range z`. -/
theorem colorful_caratheodory {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Fin (Module.finrank ℝ E + 1) → Set E} {x : E}
    (hx : ∀ i, x ∈ convexHull ℝ (S i)) :
    ∃ z : Fin (Module.finrank ℝ E + 1) → E,
      (∀ i, z i ∈ S i) ∧ x ∈ convexHull ℝ (Set.range z) := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let S' : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ e.toLinearMap '' ((-x) +ᵥ S i)
  have h0 : ∀ i, (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S' i) := fun i ↦ by
    have h1 : (0 : E) ∈ (-x) +ᵥ convexHull ℝ (S i) := ⟨x, hx i, neg_add_cancel x⟩
    rw [← convexHull_vadd] at h1
    rw [← LinearMap.image_convexHull]
    exact ⟨0, h1, e.map_zero⟩
  obtain ⟨z', hz'S, h0z'⟩ := euclid_zero_colorful_caratheodory h0
  have hz_ex : ∀ i, ∃ y ∈ S i, e (-x + y) = z' i := fun i ↦ by
    rcases hz'S i with ⟨w, ⟨y, hy, hwy⟩, hwz⟩
    exact ⟨y, hy, by simpa [← hwy] using hwz⟩
  choose z hzS hzeq using hz_ex
  refine ⟨z, hzS, ?_⟩
  have hmem : e.symm 0 ∈ e.symm.toLinearMap '' convexHull ℝ (Set.range z') := ⟨0, h0z', rfl⟩
  rw [e.symm.map_zero, LinearMap.image_convexHull, ← Set.range_comp] at hmem
  have hcomp : (e.symm.toLinearMap ∘ z') = fun i ↦ (-x) +ᵥ z i := by
    ext i; change e.symm (z' i) = -x + z i; rw [← hzeq i, LinearEquiv.symm_apply_apply]
  have hrange : Set.range (fun i ↦ (-x) +ᵥ z i) = (-x) +ᵥ Set.range z := by
    ext y; simp only [Set.mem_range, Set.mem_vadd_set]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨z i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [hcomp, hrange, convexHull_vadd] at hmem
  obtain ⟨y, hy, hy0⟩ := hmem
  have hyx : y = x := by
    change -x + y = 0 at hy0; simpa using congrArg (x + ·) hy0
  exact hyx ▸ hy

/-- Indexed finite-type form of **Bárány's colorful Carathéodory theorem**: if at least
`Module.finrank ℝ E + 1` color classes indexed by a `Fintype` `ι` each contain `x` in their convex
hull, then `x` lies in the convex hull of a rainbow selection choosing one point from each color
class. -/
theorem colorful_caratheodory_fintype {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (hcard : Module.finrank ℝ E + 1 ≤ Fintype.card ι) {S : ι → Set E} {x : E}
    (hx : ∀ i, x ∈ convexHull ℝ (S i)) :
    ∃ z : ι → E, (∀ i, z i ∈ S i) ∧ x ∈ convexHull ℝ (Set.range z) := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Module.finrank ℝ E + 1)) ≤ Fintype.card ι by simpa using hcard)
  obtain ⟨z₀, hz₀S, hxz₀⟩ := colorful_caratheodory (S := fun k ↦ S (emb k)) (fun k ↦ hx (emb k))
  have hne : ∀ i : ι, (S i).Nonempty := fun i ↦ by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨x, hx i⟩
  choose defPt hdefPt using hne
  let z : ι → E := Function.extend emb z₀ defPt
  have hz_emb : ∀ k, z (emb k) = z₀ k := emb.injective.extend_apply z₀ defPt
  refine ⟨z, fun i ↦ ?_, convexHull_mono (by rintro _ ⟨k, rfl⟩; exact ⟨emb k, hz_emb k⟩) hxz₀⟩
  by_cases hi : ∃ k, emb k = i
  · obtain ⟨k, rfl⟩ := hi; rw [hz_emb k]; exact hz₀S k
  · change Function.extend emb z₀ defPt i ∈ S i
    rw [Function.extend_apply' z₀ defPt i hi]; exact hdefPt i

/-! ### The Lovász–Bárány colorful Helly theorem -/

private lemma euclid_colorful_helly {d : ℕ}
    {I : Fin (d + 1) → Type*} [∀ k, Finite (I k)] [∀ k, Nonempty (I k)]
    {C : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ k i, Convex ℝ (C k i))
    (hrainbow : ∀ sel : (∀ k, I k), (⋂ k, C k (sel k)).Nonempty) :
    ∃ k : Fin (d + 1), (⋂ i : I k, C k i).Nonempty := by
  classical
  let _ : ∀ k, Fintype (I k) := fun k ↦ Fintype.ofFinite (I k)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨0, 0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    let sel : ∀ k : Fin 1, I k := fun k ↦ (Subsingleton.elim k 0).symm ▸ i
    obtain ⟨y, hy⟩ := hrainbow sel
    have hy0 : y = 0 := Subsingleton.elim y 0
    have hmem : y ∈ C 0 (sel 0) := Set.mem_iInter.mp hy 0
    exact hy0 ▸ hmem
  choose p hp using hrainbow
  have hp_mem : ∀ (sel : ∀ k, I k) (k : Fin (d + 1)), p sel ∈ C k (sel k) :=
    fun sel k ↦ Set.mem_iInter.mp (hp sel) k
  let K : ∀ k : Fin (d + 1), I k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k j ↦ convexHull ℝ (p '' {sel : ∀ k, I k | sel k = j})
  have hK_sub : ∀ k j, K k j ⊆ C k j := fun k j ↦
    convexHull_min (by rintro _ ⟨sel, rfl, rfl⟩; exact hp_mem sel k) (hconv k j)
  have hK_conv : ∀ k j, Convex ℝ (K k j) := fun k j ↦ convex_convexHull ℝ _
  have hK_comp : ∀ k j, IsCompact (K k j) :=
    fun k j ↦ ((Set.toFinite _).image p).isCompact_convexHull ℝ
  have hp_K : ∀ (sel : ∀ k, I k) (k : Fin (d + 1)), p sel ∈ K k (sel k) :=
    fun sel k ↦ subset_convexHull ℝ _ ⟨sel, rfl, rfl⟩
  let M : Fin (d + 1) → (∀ k, I k) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun c g ↦ ⋂ k ∈ (Finset.univ.erase c), K k (g k)
  have hM_ne : ∀ c g, (M c g).Nonempty :=
    fun c g ↦ ⟨p g, Set.mem_iInter₂.mpr fun k _ ↦ hp_K g k⟩
  have hM_conv : ∀ c g, Convex ℝ (M c g) :=
    fun c g ↦ convex_iInter₂ fun k _ ↦ hK_conv k (g k)
  have hM_comp : ∀ c g, IsCompact (M c g) := fun c g ↦ by
    have : Nontrivial (Fin (d + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp [hd_pos])
    obtain ⟨k₀, hk₀c⟩ := exists_ne c
    have hk₀ : k₀ ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hk₀c, Finset.mem_univ k₀⟩
    have heq : M c g = K k₀ (g k₀) ∩ M c g :=
      (Set.inter_eq_right.mpr (Set.biInter_subset_of_mem hk₀)).symm
    rw [heq]
    exact (hK_comp k₀ (g k₀)).inter_right (isClosed_biInter fun k _ ↦ (hK_comp k (g k)).isClosed)
  choose x hx_mem hx_min _ using fun (cg : Fin (d + 1) × (∀ k, I k)) ↦
    exists_min_norm_of_isCompact_convex (hM_ne cg.1 cg.2) (hM_comp cg.1 cg.2) (hM_conv cg.1 cg.2)
  obtain ⟨⟨c, g⟩, -, hcg_max⟩ :=
    (Finset.univ : Finset (Fin (d + 1) × (∀ k, I k))).exists_max_image
      (fun cg ↦ ‖x cg‖) Finset.univ_nonempty
  let xstar := x (c, g)
  let R := ‖xstar‖
  refine ⟨c, xstar, Set.mem_iInter.mpr fun b ↦ hK_sub c b ?_⟩
  let g_b : ∀ k, I k := fun k ↦ if h : k = c then h ▸ b else g k
  let F : Option (Fin (d + 1)) → Set (EuclideanSpace ℝ (Fin d)) := fun o ↦
    match o with
    | none => Metric.closedBall 0 R
    | some k => K k (g_b k)
  have hF_conv : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 1)))), Convex ℝ (F o) := by
    rintro (_ | k) _
    · exact convex_closedBall 0 R
    · exact hK_conv k (g_b k)
  have hF_card : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 ≤
      #(Finset.univ : Finset (Option (Fin (d + 1)))) := by simp
  have hF_inter : ∀ J ⊆ (Finset.univ : Finset (Option (Fin (d + 1)))),
      #J = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 → (⋂ o ∈ J, F o).Nonempty := by
    intro J _ hJcard
    rw [finrank_euclideanSpace_fin] at hJcard
    obtain ⟨o₀, -, ho₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show #J < #(Finset.univ : Finset (Option (Fin (d + 1)))) by simp [hJcard])
    have hJsub : J ⊆ Finset.univ.erase o₀ :=
      fun o ho ↦ Finset.mem_erase.mpr ⟨fun h ↦ ho₀ (h ▸ ho), Finset.mem_univ o⟩
    refine Set.Nonempty.mono (Set.biInter_mono hJsub fun _ _ ↦ Set.Subset.rfl) ?_
    cases o₀ with
    | none =>
      refine ⟨p g_b, Set.mem_iInter₂.mpr ?_⟩
      rintro (_ | k) ho
      · exact absurd rfl (Finset.mem_erase.mp ho).1
      · exact hp_K g_b k
    | some k₀ =>
      by_cases hk₀c : k₀ = c
      · subst hk₀c
        refine ⟨xstar, Set.mem_iInter₂.mpr ?_⟩
        rintro (_ | k) ho
        · simp [F, R]
        · have hkc : k ≠ k₀ := fun h ↦ (Finset.mem_erase.mp ho).1 (congrArg some h)
          have hgb : g_b k = g k := dite_eq_right_iff.mpr fun h ↦ absurd h hkc
          simpa only [F, hgb] using
            Set.mem_iInter₂.mp (hx_mem (k₀, g)) k (Finset.mem_erase.mpr ⟨hkc, Finset.mem_univ k⟩)
      · refine ⟨x (k₀, g_b), Set.mem_iInter₂.mpr ?_⟩
        rintro (_ | k) ho
        · simpa only [F, Metric.mem_closedBall, dist_zero_right] using
            hcg_max (k₀, g_b) (Finset.mem_univ _)
        · have hkk₀ : k ≠ k₀ := fun h ↦ (Finset.mem_erase.mp ho).1 (congrArg some h)
          exact Set.mem_iInter₂.mp (hx_mem (k₀, g_b)) k
            (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ k⟩)
  obtain ⟨z, hz⟩ := Convex.helly_theorem hF_card hF_conv hF_inter
  have hz_all : ∀ o, z ∈ F o := fun o ↦ Set.mem_iInter₂.mp hz o (Finset.mem_univ o)
  have hz_ball : ‖z‖ ≤ R := by simpa [F, Metric.mem_closedBall, dist_zero_right] using hz_all none
  have hz_B : z ∈ K c b := by
    have hgb_c : g_b c = b := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
    simpa [F, hgb_c] using hz_all (some c)
  have hz_M : z ∈ M c g := Set.mem_iInter₂.mpr fun k hk ↦ by
    have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
    have hgb_k : g_b k = g k := dite_eq_right_iff.mpr fun h ↦ absurd h hkc
    simpa [F, hgb_k] using hz_all (some k)
  have hz_eq : z = xstar :=
    unique_min_norm_of_convex (hM_conv c g) (hx_mem (c, g)) hz_M (hx_min (c, g)) hz_ball
  rwa [← hz_eq]

/-- **Lovász–Bárány colorful Helly theorem**: given `Module.finrank ℝ E + 1` nonempty finite
families `(C k i)_{i : I k}` of convex subsets of a finite-dimensional real vector space `E`, if
every rainbow selection `sel : ∀ k, I k` has nonempty intersection `⋂ k, C k (sel k)`, then there
exists a color `k` whose entire family `⋂ i : I k, C k i` has nonempty intersection. -/
theorem colorful_helly {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {I : Fin (Module.finrank ℝ E + 1) → Type*} [∀ k, Finite (I k)] [∀ k, Nonempty (I k)]
    {C : ∀ k, I k → Set E} (hconv : ∀ k i, Convex ℝ (C k i))
    (hrainbow : ∀ sel : (∀ k, I k), (⋂ k, C k (sel k)).Nonempty) :
    ∃ k : Fin (Module.finrank ℝ E + 1), (⋂ i : I k, C k i).Nonempty := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hconv' : ∀ k (i : I k), Convex ℝ (e '' C k i) :=
    fun k i ↦ (hconv k i).linear_image e.toLinearMap
  have hrainbow' : ∀ sel : (∀ k, I k), (⋂ k, e '' C k (sel k)).Nonempty := fun sel ↦ by
    obtain ⟨y, hy⟩ := hrainbow sel
    exact ⟨e y, Set.mem_iInter.mpr fun k ↦ ⟨y, Set.mem_iInter.mp hy k, rfl⟩⟩
  obtain ⟨k, z, hz⟩ := euclid_colorful_helly hconv' hrainbow'
  refine ⟨k, e.symm z, Set.mem_iInter.mpr fun i ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hz i
  simpa using hy

/-! ### Tverberg's partition theorem and simplex-multiplicity sharpness -/

private lemma sarkaria_vec_sum {r : ℕ} (hr : 2 ≤ r) (a : Fin (r - 1)) :
    ∑ k : Fin r, (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
  let k_last : Fin r := ⟨r - 1, by omega⟩
  let k_a : Fin r := ⟨a.val, by omega⟩
  have hka_mem : k_a ∈ Finset.univ.erase k_last :=
    Finset.mem_erase.mpr ⟨fun heq ↦ by have : a.val = r - 1 := congrArg Fin.val heq; omega,
      Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_last), ← Finset.add_sum_erase _ _ hka_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase k_last).erase k_a,
      (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne_a : k ≠ k_a := (Finset.mem_erase.mp hk).1
    have hne_last : k ≠ k_last := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    have hlt : k.val < r - 1 := by
      have := k.isLt; have : k.val ≠ r - 1 := fun h ↦ hne_last (Fin.ext h); omega
    have hne_val : k.val ≠ a.val := fun h ↦ hne_a (Fin.ext h)
    simp [hlt, hne_val]
  rw [hrest]
  simp [k_last, k_a, a.isLt]

private lemma sarkaria_vec_rel {r : ℕ} (hr : 2 ≤ r) (c : Fin r → ℝ)
    (hc : ∀ a : Fin (r - 1),
      ∑ k : Fin r, c k * (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0)
    (k₁ k₂ : Fin r) : c k₁ = c k₂ := by
  let k_last : Fin r := ⟨r - 1, by omega⟩
  suffices h_eq_last : ∀ k : Fin r, c k = c k_last from (h_eq_last k₁).trans (h_eq_last k₂).symm
  intro k
  by_cases hlt : k.val < r - 1
  · let a : Fin (r - 1) := ⟨k.val, hlt⟩
    have h0 := hc a
    have hk_mem : k ∈ Finset.univ.erase k_last :=
      Finset.mem_erase.mpr ⟨fun heq ↦ by have : k.val = r - 1 := congrArg Fin.val heq; omega,
        Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_last),
      ← Finset.add_sum_erase _ _ hk_mem] at h0
    have hrest : ∑ j ∈ (Finset.univ.erase k_last).erase k,
        c j * (if j.val < r - 1 then (if j.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
      have hne_last : j ≠ k_last := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hjlt : j.val < r - 1 := by
        have := j.isLt; have : j.val ≠ r - 1 := fun h ↦ hne_last (Fin.ext h); omega
      have hne_val : j.val ≠ k.val := fun h ↦ hne_k (Fin.ext h)
      simp [a, hjlt, hne_val]
    rw [hrest] at h0
    simp only [k_last, lt_self_iff_false, ↓reduceIte, a, hlt] at h0
    linarith
  · exact congrArg c (Fin.ext (by change k.val = r - 1; have := k.isLt; omega))

/-- **Tverberg's partition theorem**: in a finite-dimensional real vector space `E` of dimension
`d = Module.finrank ℝ E`, for any `r ≥ 1`, any finite index type `I` with
`(r - 1) * (d + 1) + 1 ≤ Fintype.card I`, and any map `f : I → E`, there exists a partition `P` of
`I` into `r` pairwise disjoint nonempty subsets whose image convex hulls `convexHull ℝ (f '' P k)`
have nonempty intersection. -/
theorem tverberg_partition {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I] {r : ℕ} (hr : 1 ≤ r)
    (hcard : (r - 1) * (Module.finrank ℝ E + 1) + 1 ≤ Fintype.card I) (f : I → E) :
    ∃ P : Fin r → Set I, Pairwise (Disjoint on P) ∧ (∀ k, (P k).Nonempty) ∧
      (⋃ k, P k) = Set.univ ∧ (⋂ k, convexHull ℝ (f '' P k)).Nonempty := by
  classical
  set d := Module.finrank ℝ E
  by_cases hr1 : r = 1
  · subst hr1
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, -⟩ := (Set.univ_nonempty : (Set.univ : Set I).Nonempty)
    exact ⟨fun _ ↦ Set.univ, fun a b hab ↦ absurd (Subsingleton.elim a b) hab,
      fun _ ↦ ⟨i₀, Set.mem_univ i₀⟩, Set.iUnion_const Set.univ,
      f i₀, Set.mem_iInter.mpr fun _ ↦ subset_convexHull ℝ _ ⟨i₀, Set.mem_univ i₀, rfl⟩⟩
  have hr2 : 2 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  let eE : E ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun
  let N := (r - 1) * (d + 1) + 1
  obtain ⟨J, -, hJcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (n := N)
      (by simpa [N] using hcard)
  let y : I → Fin (d + 1) → ℝ := fun i ↦ Fin.lastCases 1 (eE (f i))
  let v : Fin r → Fin (r - 1) → ℝ := fun k a ↦
    if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1
  let U := Fin (r - 1) × Fin (d + 1) → ℝ
  let tensor : (Fin (r - 1) → ℝ) → (Fin (d + 1) → ℝ) → U := fun u w p ↦ u p.1 * w p.2
  let S : J → Set U := fun i ↦ Set.range (fun k : Fin r ↦ tensor (v k) (y i.val))
  have h0_in_S : ∀ i : J, (0 : U) ∈ convexHull ℝ (S i) := fun i ↦ by
    let w_unif : Fin r → ℝ := fun _ ↦ (r : ℝ)⁻¹
    have hw1 : ∑ k : Fin r, w_unif k = 1 := by simp [w_unif, Nat.cast_ne_zero.mpr hr_pos.ne']
    refine mem_convexHull_of_exists_fintype w_unif
      (fun k ↦ tensor (v k) (y i.val)) (fun _ ↦ by positivity) hw1 (fun k ↦ mem_range_self k) ?_
    ext ⟨a, b⟩
    rw [Finset.sum_apply]
    change ∑ k : Fin r, (r : ℝ)⁻¹ * (v k a * y i.val b) = 0
    calc ∑ k : Fin r, (r : ℝ)⁻¹ * (v k a * y i.val b)
        = (r : ℝ)⁻¹ * (∑ k : Fin r, v k a) * y i.val b := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [sarkaria_vec_sum hr2 a]; ring
  have hfinU : Module.finrank ℝ U + 1 ≤ Fintype.card J := by
    have hrankU : Module.finrank ℝ U = (r - 1) * (d + 1) := by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hrankU, Fintype.card_coe, hJcard]
  obtain ⟨z, hzS, h0z⟩ := colorful_caratheodory_fintype hfinU h0_in_S
  choose κ hκ using hzS
  obtain ⟨α, hα0, hα1, hαsum⟩ := exists_fintype_weights_of_mem_convexHull_range h0z
  let Jpart : Fin r → Finset J := fun k ↦ Finset.univ.filter (fun i : J ↦ κ i = k)
  have hc_const : ∀ (b : Fin (d + 1)) (k₁ k₂ : Fin r),
      (∑ i ∈ Jpart k₁, α i * y i.val b) = ∑ i ∈ Jpart k₂, α i * y i.val b := fun b ↦
    sarkaria_vec_rel hr2 (fun k ↦ ∑ i ∈ Jpart k, α i * y i.val b) fun a ↦ by
      have h0ab : ∑ i : J, α i * z i (a, b) = 0 := by
        have h0 : (∑ i : J, α i • z i : Fin (r - 1) × Fin (d + 1) → ℝ) (a, b) = 0 := by
          rw [hαsum]; rfl
        rwa [Finset.sum_apply] at h0
      have hrew : ∀ i : J, α i * z i (a, b) = α i * y i.val b * v (κ i) a := fun i ↦ by
        rw [← hκ i]; dsimp only [tensor]; ring
      simp_rw [hrew] at h0ab
      rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)] at h0ab
      exact Eq.trans (Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]) h0ab
  let k0 : Fin r := ⟨0, hr_pos⟩
  have hβ_val : ∀ k : Fin r, ∑ i ∈ Jpart k, α i = (r : ℝ)⁻¹ := fun k ↦ by
    have hβ_eq : ∀ m : Fin r, ∑ i ∈ Jpart m, α i = ∑ i ∈ Jpart k, α i := fun m ↦ by
      have h := hc_const (Fin.last d) m k
      have hy_last : ∀ i : J, y i.val (Fin.last d) = 1 := fun _ ↦ Fin.lastCases_last
      simpa only [hy_last, mul_one] using h
    have hsum_all : ∑ m : Fin r, ∑ i ∈ Jpart m, α i = 1 := by
      rw [Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), hα1]
    have hconst : ∑ m : Fin r, ∑ i ∈ Jpart m, α i = (r : ℝ) * ∑ i ∈ Jpart k, α i := by
      rw [Finset.sum_congr rfl fun m _ ↦ hβ_eq m]; simp
    rw [hconst] at hsum_all
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    exact mul_left_cancel₀ hr_ne (hsum_all.trans (mul_inv_cancel₀ hr_ne).symm)
  have hJpart_ne : ∀ k : Fin r, (Jpart k).Nonempty := fun k ↦ by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hval := hβ_val k
    rw [hemp, Finset.sum_empty] at hval
    linarith [inv_pos.mpr (Nat.cast_pos.mpr hr_pos : (0 : ℝ) < r)]
  let p_common : E := eE.symm (fun j : Fin d ↦ (r : ℝ) * ∑ i ∈ Jpart k0, α i * eE (f i.val) j)
  have hp_in_Jpart : ∀ k : Fin r,
      p_common ∈ convexHull ℝ (f '' ((Jpart k).image Subtype.val : Set I)) := fun k ↦ by
    have hw_sum1 : ∑ i ∈ Jpart k, (r : ℝ) * α i = 1 := by
      rw [← Finset.mul_sum, hβ_val k, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr_pos.ne')]
    have hp_eq : ∑ i ∈ Jpart k, ((r : ℝ) * α i) • f i.val = p_common := by
      apply eE.injective; ext j
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p_common,
        LinearEquiv.apply_symm_apply]
      have hcj := hc_const j.castSucc k k0
      have hy_cast : ∀ i : J, y i.val j.castSucc = eE (f i.val) j :=
          fun _ ↦ Fin.lastCases_castSucc j
      simp_rw [hy_cast] at hcj
      rw [← hcj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hp_eq, ← Finset.centerMass_eq_of_sum_1 (Jpart k) (fun i : J ↦ f i.val) hw_sum1]
    exact (Jpart k).centerMass_mem_convexHull (fun i _ ↦ mul_nonneg (by positivity) (hα0 i))
      (by linarith) fun i hi ↦
        Set.mem_image_of_mem f (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hi))
  let baseP : Fin r → Set I := fun k ↦ ((Jpart k).image Subtype.val : Set I)
  let P : Fin r → Set I := fun k ↦ if k = k0 then baseP k0 ∪ (J : Set I)ᶜ else baseP k
  have hbase_sub_J : ∀ k, baseP k ⊆ (J : Set I) := fun k x hx ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact y.property
  have hbase_disj : Pairwise (Disjoint on baseP) := fun k₁ k₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_iff]
    rintro _ ⟨h₁, h₂⟩
    obtain ⟨x₁, hx₁, hval₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨x₂, hx₂, hval₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    have hx_eq : x₁ = x₂ := Subtype.ext (hval₁.trans hval₂.symm)
    subst hx_eq
    exact hne (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2)
  refine ⟨P, ?_, ?_, ?_, p_common, Set.mem_iInter.mpr fun k ↦ ?_⟩
  · intro k₁ k₂ hne
    dsimp only [Function.onFun, P]
    by_cases h₁ : k₁ = k0 <;> by_cases h₂ : k₂ = k0
    · exact absurd (h₁.trans h₂.symm) hne
    · subst h₁; simp only [↓reduceIte, h₂]
      exact (hbase_disj hne).union_left (Set.disjoint_compl_left_iff_subset.mpr (hbase_sub_J k₂))
    · subst h₂; simp only [h₁, ↓reduceIte]
      exact (hbase_disj hne).union_right (Set.disjoint_compl_right_iff_subset.mpr (hbase_sub_J k₁))
    · simp only [h₁, h₂, ↓reduceIte]; exact hbase_disj hne
  · intro k; dsimp only [P]
    obtain ⟨x, hx⟩ := hJpart_ne k
    have hne_k : (baseP k).Nonempty :=
      ⟨x.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hx)⟩
    split_ifs with hk
    · exact hk ▸ hne_k.mono Set.subset_union_left
    · exact hne_k
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
    by_cases hxJ : x ∈ (J : Set I)
    · let xJ : J := ⟨x, hxJ⟩
      refine ⟨κ xJ, ?_⟩
      have hmem : x ∈ baseP (κ xJ) :=
        mem_coe.mpr (mem_image.mpr ⟨xJ, mem_filter.mpr ⟨mem_univ xJ, rfl⟩, rfl⟩)
      split_ifs with hk
      · exact Or.inl (hk ▸ hmem)
      · exact hmem
    · exact ⟨k0, by simp [hxJ]⟩
  · refine convexHull_mono (Set.image_mono ?_) (hp_in_Jpart k)
    dsimp only [P]; split_ifs with hk
    · exact hk ▸ Set.subset_union_left
    · exact Set.Subset.rfl

private lemma coord_mem_convexHull_stdEuclideanVertices {d : ℕ} {S : Set (Fin (d + 1))}
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ convexHull ℝ (Affine.Simplex.stdEuclideanVertices d '' S)) :
    (0 ≤ 1 - ∑ j : Fin d, p j) ∧ (∀ j : Fin d, 0 ≤ p j) ∧
      (0 < 1 - ∑ j : Fin d, p j → (0 : Fin (d + 1)) ∈ S) ∧
      (∀ j : Fin d, 0 < p j → j.succ ∈ S) := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | (0 ≤ 1 - ∑ j : Fin d, x j) ∧ (∀ j : Fin d, 0 ≤ x j) ∧
      (0 < 1 - ∑ j : Fin d, x j → (0 : Fin (d + 1)) ∈ S) ∧
      (∀ j : Fin d, 0 < x j → j.succ ∈ S)}
  suffices hsub : convexHull ℝ (Affine.Simplex.stdEuclideanVertices d '' S) ⊆ C from hsub hp
  refine convexHull_min ?_ ?_
  · rintro _ ⟨m, hmS, rfl⟩
    revert hmS
    refine Fin.cases (fun hmS ↦ ⟨by simp, fun _ ↦ by simp, fun _ ↦ hmS, fun j hj ↦ by simp at hj⟩)
      (fun i hmS ↦ ?_) m
    have hsum : ∑ j : Fin d, Affine.Simplex.stdEuclideanVertices d i.succ j = 1 := by simp
    refine ⟨by linarith, fun j ↦ ?_, fun hlt ↦ by linarith, fun j hj ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · by_cases hji : j = i
      · subst hji; exact hmS
      · simp [hji] at hj
  · rintro x ⟨hx0, hxj, hxS0, hxSj⟩ y ⟨hy0, hyj, hyS0, hySj⟩ a b ha hb hab
    have h1_sub : 1 - ∑ j : Fin d, (a • x + b • y) j =
        a * (1 - ∑ j : Fin d, x j) + b * (1 - ∑ j : Fin d, y j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]; linarith
    refine ⟨h1_sub ▸ add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
      fun j ↦ add_nonneg (mul_nonneg ha (hxj j)) (mul_nonneg hb (hyj j)), fun hpos0 ↦ ?_,
      fun j hposj ↦ ?_⟩
    · rw [h1_sub] at hpos0
      by_contra hnot
      have h1 : 1 - ∑ j : Fin d, x j ≤ 0 := by by_contra! h; exact hnot (hxS0 h)
      have h2 : 1 - ∑ j : Fin d, y j ≤ 0 := by by_contra! h; exact hnot (hyS0 h)
      linarith [mul_nonpos_of_nonneg_of_nonpos ha h1, mul_nonpos_of_nonneg_of_nonpos hb h2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hposj
      by_contra hnot
      have h1 : x j ≤ 0 := by by_contra! h; exact hnot (hxSj j h)
      have h2 : y j ≤ 0 := by by_contra! h; exact hnot (hySj j h)
      linarith [mul_nonpos_of_nonneg_of_nonpos ha h1, mul_nonpos_of_nonneg_of_nonpos hb h2]

/-- **Simplex-multiplicity sharpness of Tverberg's theorem**: for every dimension `d ≥ 0` and every
`r ≥ 2`, there exists a family `f` of `(r - 1) * (d + 1)` points in `EuclideanSpace ℝ (Fin d)` such
that for every family `P` of `r` pairwise disjoint subsets of `Fin ((r - 1) * (d + 1))`, the
intersection `⋂ k, convexHull ℝ (f '' P k)` is empty. -/
theorem exists_not_tverberg_partition (d : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ f : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      ∀ P : Fin r → Set (Fin ((r - 1) * (d + 1))),
        Pairwise (Disjoint on P) → ⋂ k, convexHull ℝ (f '' P k) = ∅ := by
  classical
  let eqv : Fin ((r - 1) * (d + 1)) ≃ Fin (r - 1) × Fin (d + 1) := finProdFinEquiv.symm
  let f : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun idx ↦ Affine.Simplex.stdEuclideanVertices d (eqv idx).2
  refine ⟨f, fun P hdisj ↦ Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_⟩
  have hp_all : ∀ k : Fin r,
      p ∈ convexHull ℝ (Affine.Simplex.stdEuclideanVertices d '' ((Prod.snd ∘ eqv) '' P k)) :=
    fun k ↦ by
      have hk := Set.mem_iInter.mp hp k; rwa [← Set.image_comp]
  have hex_m : ∃ m : Fin (d + 1), ∀ k : Fin r, m ∈ (Prod.snd ∘ eqv) '' P k := by
    by_cases hex : ∃ j : Fin d, 0 < p j
    · obtain ⟨j, hj⟩ := hex
      exact ⟨j.succ, fun k ↦ (coord_mem_convexHull_stdEuclideanVertices (hp_all k)).2.2.2 j hj⟩
    · push Not at hex
      have h0 : 0 < 1 - ∑ j : Fin d, p j := by
        linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hex j]
      exact ⟨0, fun k ↦ (coord_mem_convexHull_stdEuclideanVertices (hp_all k)).2.2.1 h0⟩
  obtain ⟨m, hm⟩ := hex_m
  choose idx hidx_mem hidx_eq using hm
  have hinj : Function.Injective (fun k : Fin r ↦ (eqv (idx k)).1) := fun k₁ k₂ heq ↦ by
    by_contra hne
    have hidx_same : idx k₁ = idx k₂ :=
      eqv.injective (Prod.ext heq ((hidx_eq k₁).trans (hidx_eq k₂).symm))
    exact Set.disjoint_left.mp (hdisj hne) (hidx_mem k₁) (hidx_same ▸ hidx_mem k₂)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-! ### Centerpoints and Rado's centerpoint theorem -/

/-- A point `c : E` is a **centerpoint** of a finite point family `f : I → E` in a real vector
space `E` if every real linear functional `φ : E →ₗ[ℝ] ℝ` satisfies the division-free cardinal
depth bound
`(Fintype.card I : Cardinal) ≤ (Module.rank ℝ E + 1) * Nat.card {i : I // φ c ≤ φ (f i)}`
(which in finite dimension `[FiniteDimensional ℝ E]` reduces to
`Fintype.card I ≤ (Module.finrank ℝ E + 1) * Nat.card {i : I // φ c ≤ φ (f i)}`). -/
def IsCenterpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : Type*} [Fintype I] (f : I → E) (c : E) : Prop :=
  ∀ φ : E →ₗ[ℝ] ℝ,
    (Fintype.card I : Cardinal) ≤
      (Module.rank ℝ E + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal)

/-- Definitional unfolding of `Convex.IsCenterpoint`. -/
theorem isCenterpoint_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : Type*} [Fintype I] (f : I → E) (c : E) :
    IsCenterpoint f c =
      ∀ φ : E →ₗ[ℝ] ℝ,
        (Fintype.card I : Cardinal) ≤
          (Module.rank ℝ E + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal) := by
  rfl

/-- Characterization of `Convex.IsCenterpoint` via the cardinal half-space depth bound for all
linear functionals `φ : E →ₗ[ℝ] ℝ`. -/
@[simp, grind =]
theorem isCenterpoint_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : Type*} [Fintype I] {f : I → E} {c : E} :
    IsCenterpoint f c ↔
      ∀ φ : E →ₗ[ℝ] ℝ,
        (Fintype.card I : Cardinal) ≤
          (Module.rank ℝ E + 1) * (Nat.card {i : I // φ c ≤ φ (f i)} : Cardinal) := by
  rfl

/-- Finite-dimensional `Module.finrank` characterization of `Convex.IsCenterpoint`. -/
theorem isCenterpoint_iff_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {I : Type*} [Fintype I] {f : I → E} {c : E} :
    IsCenterpoint f c ↔
      ∀ φ : E →ₗ[ℝ] ℝ,
        Fintype.card I ≤ (Module.finrank ℝ E + 1) * Nat.card {i : I // φ c ≤ φ (f i)} := by
  simp only [isCenterpoint_iff, ← Module.finrank_eq_rank ℝ E]
  refine forall_congr' fun _ ↦ ?_
  norm_cast

/-- Characterization of `Convex.IsCenterpoint` in finite dimension via the cardinality of the
filtered `Finset.univ`. -/
theorem isCenterpoint_iff_card_filter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {I : Type*} [Fintype I] {f : I → E} {c : E} :
    IsCenterpoint f c ↔
      ∀ φ : E →ₗ[ℝ] ℝ,
        Fintype.card I ≤
          (Module.finrank ℝ E + 1) * (Finset.univ.filter (fun i : I ↦ φ c ≤ φ (f i))).card := by
  simp only [isCenterpoint_iff_finrank]
  refine forall_congr' fun φ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma exists_mem_le_linearMap_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {I : Type*} {S : Set I} {f : I → E} {c : E}
    (hc : c ∈ convexHull ℝ (f '' S)) (φ : E →ₗ[ℝ] ℝ) :
    ∃ i ∈ S, φ c ≤ φ (f i) := by
  by_contra! hall
  have hsub : convexHull ℝ (f '' S) ⊆ {x : E | φ x < φ c} := by
    refine convexHull_min (by rintro _ ⟨i, hiS, rfl⟩; exact hall i hiS) ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * φ x + b * φ y < a * φ c + b * φ c :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hapos)
              (mul_le_mul_of_nonneg_left hy.le hb)
        _ = φ c := by rw [← add_mul, hab, one_mul]
  exact lt_irrefl (φ c) (hsub hc)

/-- **Rado's centerpoint theorem** (convex-hull refinement): for every nonempty finite index type
`I` and every map `f : I → E` into a finite-dimensional real vector space `E`, there exists a
centerpoint `c ∈ convexHull ℝ (Set.range f)` of `f`. -/
theorem exists_mem_convexHull_isCenterpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {I : Type*} [Fintype I] [Nonempty I] (f : I → E) :
    ∃ c ∈ convexHull ℝ (Set.range f), IsCenterpoint f c := by
  classical
  let d := Module.finrank ℝ E
  let n := Fintype.card I
  have hn : 1 ≤ n := Fintype.card_pos
  let r := (n + d) / (d + 1)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by omega)
  have htverb : (r - 1) * (d + 1) + 1 ≤ n := by
    have hmul : r * (d + 1) ≤ n + d := Nat.div_mul_le_self (n + d) (d + 1)
    have hsub : (r - 1) * (d + 1) + (d + 1) = r * (d + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hr]
    omega
  have hr_ge : n ≤ (d + 1) * r := by
    have hdiv_mod := Nat.div_add_mod (n + d) (d + 1)
    have hmod_lt : (n + d) % (d + 1) < d + 1 := Nat.mod_lt (n + d) (Nat.succ_pos d)
    change n ≤ (d + 1) * ((n + d) / (d + 1)); omega
  obtain ⟨P, hP_disj, _, _, c, hc_inter⟩ := tverberg_partition hr htverb f
  have hc_hull : c ∈ convexHull ℝ (Set.range f) :=
    convexHull_mono (Set.image_subset_range f _) (Set.mem_iInter.mp hc_inter ⟨0, by omega⟩)
  refine ⟨c, hc_hull, isCenterpoint_iff_card_filter.mpr fun φ ↦ ?_⟩
  choose idx hidx_P hidx_le using fun k : Fin r ↦
    exists_mem_le_linearMap_of_mem_convexHull (Set.mem_iInter.mp hc_inter k) φ
  have hinj : Function.Injective idx := fun k₁ k₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj hne) (hidx_P k₁) (heq ▸ hidx_P k₂)
  have hsub : Finset.univ.image idx ⊆ Finset.univ.filter (fun i : I ↦ φ c ≤ φ (f i)) := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_le k⟩
  have hcard_ge : r ≤ (Finset.univ.filter (fun i : I ↦ φ c ≤ φ (f i))).card := by
    calc r = #(Finset.univ.image idx) := by rw [Finset.card_image_of_injective _ hinj]; simp
      _ ≤ (Finset.univ.filter (fun i : I ↦ φ c ≤ φ (f i))).card := Finset.card_le_card hsub
  exact hr_ge.trans (Nat.mul_le_mul_left (d + 1) hcard_ge)

/-- **Rado's centerpoint theorem**: every finite point family `f : I → E` in a finite-dimensional
real vector space `E` admits a centerpoint `c : E`. -/
theorem exists_isCenterpoint {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I] (f : I → E) :
    ∃ c : E, IsCenterpoint f c := by
  rcases isEmpty_or_nonempty I with hEmpty | hNe
  · exact ⟨0, isCenterpoint_iff.mpr fun _ ↦ by simp⟩
  · obtain ⟨c, -, hc⟩ := exists_mem_convexHull_isCenterpoint f
    exact ⟨c, hc⟩

/-- **Standard-simplex sharpness of Rado's centerpoint theorem**: for every `d ≥ 1` and every point
`c : EuclideanSpace ℝ (Fin d)`, there exists a linear functional
`φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ` such that at most one vertex `m : Fin (d + 1)` of the
standard simplex `Affine.Simplex.stdEuclideanVertices d` satisfies
`φ c ≤ φ (Affine.Simplex.stdEuclideanVertices d m)`. -/
theorem exists_linearMap_card_le_one_stdEuclideanVertices {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
      Nat.card {m : Fin (d + 1) // φ c ≤ φ (Affine.Simplex.stdEuclideanVertices d m)} ≤ 1 := by
  classical
  let proj : Fin d → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) := fun j ↦
    (LinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
  by_cases hex : ∃ j : Fin d, 0 < c j
  · obtain ⟨j, hj⟩ := hex
    refine ⟨proj j, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter
        (fun m : Fin (d + 1) ↦ proj j c ≤ proj j (Affine.Simplex.stdEuclideanVertices d m)) ⊆
          {j.succ} := by
      intro m hm
      have hle : c j ≤ (Affine.Simplex.stdEuclideanVertices d m) j := (Finset.mem_filter.mp hm).2
      revert hle
      refine Fin.cases (fun hle ↦ ?_) (fun i hle ↦ ?_) m
      · simp only [Affine.Simplex.stdEuclideanVertices_zero, PiLp.zero_apply] at hle; linarith
      · by_cases hij : j = i
        · subst hij; exact Finset.mem_singleton_self _
        · simp only [Affine.Simplex.stdEuclideanVertices_succ, PiLp.single_apply, hij,
            ↓reduceIte] at hle
          linarith
    exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at hex
    let j₀ : Fin d := ⟨0, hd⟩
    let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := -∑ j ∈ insert j₀ Finset.univ, proj j
    refine ⟨φ, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter
        (fun m : Fin (d + 1) ↦ φ c ≤ φ (Affine.Simplex.stdEuclideanVertices d m)) ⊆ {0} := by
      intro m hm
      have hle : φ c ≤ φ (Affine.Simplex.stdEuclideanVertices d m) := (Finset.mem_filter.mp hm).2
      have hφ_apply : ∀ x : EuclideanSpace ℝ (Fin d), φ x = -∑ j : Fin d, x j := fun x ↦ by
        simp [φ, proj]
      rw [hφ_apply, hφ_apply] at hle
      have hsum_c : ∑ j : Fin d, c j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hex j
      revert hle
      refine Fin.cases (fun _ ↦ Finset.mem_singleton_self 0) (fun i hle ↦ ?_) m
      have hsum_i : ∑ j : Fin d, (Affine.Simplex.stdEuclideanVertices d i.succ) j = 1 := by
        simp
      linarith
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Positive centerpoint witness on `EuclideanSpace ℝ (Fin d)`: the barycenter
`((d + 1 : ℝ)⁻¹ • ∑ m, Affine.Simplex.stdEuclideanVertices d m)` of the standard simplex is a
centerpoint of `Affine.Simplex.stdEuclideanVertices d`. -/
theorem isCenterpoint_barycenter_stdEuclideanVertices {d : ℕ} :
    IsCenterpoint (Affine.Simplex.stdEuclideanVertices d)
      (((d + 1 : ℝ)⁻¹) • ∑ m : Fin (d + 1), Affine.Simplex.stdEuclideanVertices d m) := by
  set b := ((d + 1 : ℝ)⁻¹) • ∑ m : Fin (d + 1), Affine.Simplex.stdEuclideanVertices d m
  have hb_hull : b ∈ convexHull ℝ
      (Affine.Simplex.stdEuclideanVertices d '' (Set.univ : Set (Fin (d + 1)))) := by
    let w : Fin (d + 1) → ℝ := fun _ ↦ (d + 1 : ℝ)⁻¹
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hw1 : ∑ _m : Fin (d + 1), w _m = 1 := by simp [w, hd_pos.ne']
    have hbeq : Finset.univ.centerMass w (Affine.Simplex.stdEuclideanVertices d) = b := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; simp [w, b, Finset.smul_sum]
    rw [← hbeq]
    exact Finset.univ.centerMass_mem_convexHull (fun _ _ ↦ by positivity) (by linarith)
      (fun m _ ↦ ⟨m, Set.mem_univ m, rfl⟩)
  refine isCenterpoint_iff_card_filter.mpr fun φ ↦ ?_
  obtain ⟨m₀, -, hm₀⟩ := exists_mem_le_linearMap_of_mem_convexHull hb_hull φ
  have hpos : 1 ≤ (Finset.univ.filter
      (fun m : Fin (d + 1) ↦ φ b ≤ φ (Affine.Simplex.stdEuclideanVertices d m))).card :=
    Finset.card_pos.mpr ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
  rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  exact (mul_one (d + 1)).symm.le.trans (Nat.mul_le_mul_left (d + 1) hpos)

/-- Negative centerpoint witness on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`): the point
`2 • EuclideanSpace.single ⟨0, hd⟩ 1` is not a centerpoint of
`Affine.Simplex.stdEuclideanVertices d`. -/
theorem not_isCenterpoint_two_smul_single_stdEuclideanVertices {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsCenterpoint (Affine.Simplex.stdEuclideanVertices d)
      ((2 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) := by
  classical
  rw [isCenterpoint_iff_card_filter]
  push Not
  let j₀ : Fin d := ⟨0, hd⟩
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    (LinearMap.proj j₀).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
  refine ⟨φ, ?_⟩
  have hφc : φ ((2 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)) = 2 := by simp [φ, j₀]
  have hempty : Finset.univ.filter
      (fun m : Fin (d + 1) ↦
        φ ((2 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)) ≤
          φ (Affine.Simplex.stdEuclideanVertices d m)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m _; rw [hφc]
    refine Fin.cases (by simp [φ]) (fun i ↦ ?_) m
    by_cases hij : j₀ = i
    · subst hij; simp [φ]
    · simp [φ, hij]
  rw [hempty, Finset.card_empty, mul_zero, Fintype.card_fin]
  omega

/-- Existential positive witness for `Convex.IsCenterpoint` on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isCenterpoint_stdEuclideanVertices {d : ℕ} :
    ∃ c : EuclideanSpace ℝ (Fin d), IsCenterpoint (Affine.Simplex.stdEuclideanVertices d) c :=
  ⟨_, isCenterpoint_barycenter_stdEuclideanVertices⟩

/-- Existential negative witness for `Convex.IsCenterpoint` on the nontrivial carrier
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem exists_not_isCenterpoint_stdEuclideanVertices {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : EuclideanSpace ℝ (Fin d), ¬ IsCenterpoint (Affine.Simplex.stdEuclideanVertices d) c :=
  ⟨_, not_isCenterpoint_two_smul_single_stdEuclideanVertices hd⟩

end Convex
