/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull

/-!
# Tropical Projection and Uniform Orthant Dissimilarity Optimality

This module develops uniform orthant dissimilarities and the tropical projection onto nonempty
closed $\max$-tropically convex subsets of the tropical projective torus
$\mathbb{T}(\iota) = \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$:

1. **Uniform orthant dissimilarities**: `PaperLib.Tropical.orthantDissim` and
   `PaperLib.Tropical.orthantSetDissim`, translation invariance, lower bounds under `MonotoneOn`
   on `PaperLib.Tropical.orthantNonneg`, and specializations connecting `orthantDissim` to
   `PaperLib.Tropical.simplexGauge`, `PaperLib.Tropical.asymDist`, `PaperLib.Tropical.lpGauge`,
   and `PaperLib.Tropical.symmDist` (with `MonotoneOn` and `StrictMonoOn` criteria).
2. **Lifted and quotient tropical projections**: `PaperLib.Tropical.liftedTropProj` and
   `PaperLib.Tropical.tropProj`, establishing the greatest lower-cone characterization
   `PaperLib.Tropical.isGreatest_liftedTropProj`, coordinate supremum attainment, fixed-point and
   idempotence laws, pointwise canonical-coordinate dominance
   `PaperLib.Tropical.canonCoord_sub_tropProj_le`, closest-point optimality under monotone and
   strictly monotone orthant dissimilarities, and `1`-Lipschitz continuity
   (`PaperLib.Tropical.lipschitzWith_liftedTropProj`, `PaperLib.Tropical.continuous_tropProj`).
3. **Concrete witnesses on `ProjTorus (Fin 3)`**: computing `tropProj` onto a closed
   `max`-tropically convex box polytrope and exhibiting unique closest points for `asymDist`
   (`lpGauge 1`) and `lpGauge 2` alongside non-unique closest points for `symmDist` (`lpGauge ⊤`).

## Main declarations

* `PaperLib.Tropical.orthantDissim`, `PaperLib.Tropical.orthantDissim_def`,
  `PaperLib.Tropical.orthantDissim_self`, `PaperLib.Tropical.orthantDissim_add_right`,
  `PaperLib.Tropical.orthantDissim_add_left`, `PaperLib.Tropical.apply_zero_le_orthantDissim`,
  `PaperLib.Tropical.bddBelow_orthantDissim_image`, `PaperLib.Tropical.orthantSetDissim`,
  `PaperLib.Tropical.orthantSetDissim_def`, `PaperLib.Tropical.orthantSetDissim_le_of_mem`,
  `PaperLib.Tropical.le_orthantSetDissim`, `PaperLib.Tropical.orthantSetDissim_singleton`,
  `PaperLib.Tropical.orthantDissim_simplexGauge`,
  `PaperLib.Tropical.orthantDissim_sum_eq_asymDist`,
  `PaperLib.Tropical.orthantDissim_toLp_eq_lpGauge`,
  `PaperLib.Tropical.orthantDissim_toLp_top_eq_symmDist`,
  `PaperLib.Tropical.orthantDissim_sup'_eq_symmDist`,
  `PaperLib.Tropical.monotoneOn_simplexGauge_coord`,
  `PaperLib.Tropical.strictMonoOn_simplexGauge_coord`,
  `PaperLib.Tropical.strictMonoOn_sum_orthantNonneg`, `PaperLib.Tropical.monotoneOn_toLp_norm`,
  `PaperLib.Tropical.strictMonoOn_toLp_norm`, `PaperLib.Tropical.monotoneOn_sup'_orthantNonneg`.
* `PaperLib.Tropical.liftedTropProj`, `PaperLib.Tropical.liftedTropProj_def`,
  `PaperLib.Tropical.nonempty_liftedTropProj_coord_image`,
  `PaperLib.Tropical.bddAbove_liftedTropProj_coord_image`,
  `PaperLib.Tropical.liftedTropProj_le_self`,
  `PaperLib.Tropical.le_liftedTropProj_of_mem_of_le`,
  `PaperLib.Tropical.liftedTropProj_add_smul_one`, `PaperLib.Tropical.tropProj`,
  `PaperLib.Tropical.tropProj_projTorusMk`, `PaperLib.Tropical.liftedTropProj_mem_preimage`,
  `PaperLib.Tropical.isGreatest_liftedTropProj`,
  `PaperLib.Tropical.inf'_sub_liftedTropProj_eq_zero`,
  `PaperLib.Tropical.isGreatest_liftedTropProj_coord_val`, `PaperLib.Tropical.tropProj_mem`,
  `PaperLib.Tropical.tropProj_eq_self_iff`, `PaperLib.Tropical.tropProj_idem`,
  `PaperLib.Tropical.canonCoord_sub_tropProj`, `PaperLib.Tropical.canonCoord_sub_tropProj_le`,
  `PaperLib.Tropical.orthantDissim_tropProj_le`,
  `PaperLib.Tropical.isLeast_orthantDissim_tropProj`,
  `PaperLib.Tropical.orthantSetDissim_eq_tropProj`,
  `PaperLib.Tropical.eq_tropProj_iff_orthantDissim_eq`,
  `PaperLib.Tropical.existsUnique_mem_orthantDissim_eq`,
  `PaperLib.Tropical.lipschitzWith_liftedTropProj`,
  `PaperLib.Tropical.continuous_liftedTropProj`, `PaperLib.Tropical.lipschitzWith_tropProj`,
  `PaperLib.Tropical.continuous_tropProj`.

## References

* Andrei Comăneci, *Tropical convexity in location problems*, arXiv:2307.04465 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Tropical

open scoped ENNReal

/-! ### 1. Uniform Orthant Dissimilarities -/

section OrthantDissimilarity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The uniform orthant dissimilarity `d_γ(a, x) = γ (canonCoord (x - a))` induced by a
function `γ : (ι → ℝ) → ℝ`. -/
noncomputable def orthantDissim (γ : (ι → ℝ) → ℝ) (a x : ProjTorus ι) : ℝ :=
  γ (canonCoord (x - a))

/-- Definitional expansion of `PaperLib.Tropical.orthantDissim`. -/
theorem orthantDissim_def (γ : (ι → ℝ) → ℝ) (a x : ProjTorus ι) :
    orthantDissim γ a x = γ (canonCoord (x - a)) := by rfl

@[simp, grind =]
theorem orthantDissim_self (γ : (ι → ℝ) → ℝ) (a : ProjTorus ι) :
    orthantDissim γ a a = γ 0 := by
  rw [orthantDissim_def, sub_self, canonCoord_zero]

@[simp, grind =]
theorem orthantDissim_add_right (γ : (ι → ℝ) → ℝ) (a x v : ProjTorus ι) :
    orthantDissim γ (a + v) (x + v) = orthantDissim γ a x := by
  rw [orthantDissim_def, orthantDissim_def, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem orthantDissim_add_left (γ : (ι → ℝ) → ℝ) (v a x : ProjTorus ι) :
    orthantDissim γ (v + a) (v + x) = orthantDissim γ a x := by
  rw [orthantDissim_def, orthantDissim_def, add_sub_add_left_eq_sub]

/-- Lower bound `γ 0 ≤ orthantDissim γ a x` when `γ` is monotone on `orthantNonneg ι`. -/
theorem apply_zero_le_orthantDissim {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι))
    (a x : ProjTorus ι) : γ 0 ≤ orthantDissim γ a x := by
  rw [orthantDissim_def]
  exact hγ (mem_orthantNonneg_iff.mpr fun _ ↦ le_rfl) (canonCoord_mem_orthantNonneg (x - a))
    (canonCoord_nonneg (x - a))

/-- Lower boundedness of `{orthantDissim γ a x | a ∈ A}` by `γ 0` when `γ` is monotone on
`orthantNonneg ι`. -/
theorem bddBelow_orthantDissim_image {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι))
    (A : Set (ProjTorus ι)) (x : ProjTorus ι) :
    BddBelow ((fun a ↦ orthantDissim γ a x) '' A) := by
  refine ⟨γ 0, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  exact apply_zero_le_orthantDissim hγ a x

/-- The orthant set dissimilarity `d_γ(A, x) = sInf {d_γ(a, x) | a ∈ A}` from a subset
`A ⊆ ProjTorus ι` to `x : ProjTorus ι`. -/
noncomputable def orthantSetDissim (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι))
    (x : ProjTorus ι) : ℝ :=
  sInf ((fun a ↦ orthantDissim γ a x) '' A)

/-- Definitional expansion of `PaperLib.Tropical.orthantSetDissim`. -/
theorem orthantSetDissim_def (γ : (ι → ℝ) → ℝ) (A : Set (ProjTorus ι)) (x : ProjTorus ι) :
    orthantSetDissim γ A x = sInf ((fun a ↦ orthantDissim γ a x) '' A) := by rfl

/-- Upper bound `orthantSetDissim γ A x ≤ orthantDissim γ a x` for any `a ∈ A` when `γ` is
monotone on `orthantNonneg ι`. -/
theorem orthantSetDissim_le_of_mem {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι))
    {A : Set (ProjTorus ι)} {a x : ProjTorus ι} (ha : a ∈ A) :
    orthantSetDissim γ A x ≤ orthantDissim γ a x :=
  csInf_le (bddBelow_orthantDissim_image hγ A x) ⟨a, ha, rfl⟩

/-- Lower bound `c ≤ orthantSetDissim γ A x` from `A.Nonempty` and a uniform lower bound `c`
on `A`. -/
theorem le_orthantSetDissim {γ : (ι → ℝ) → ℝ} {A : Set (ProjTorus ι)} (hA : A.Nonempty)
    {x : ProjTorus ι} {c : ℝ} (hc : ∀ a ∈ A, c ≤ orthantDissim γ a x) :
    c ≤ orthantSetDissim γ A x := by
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hc a ha

@[simp, grind =]
theorem orthantSetDissim_singleton (γ : (ι → ℝ) → ℝ) (a x : ProjTorus ι) :
    orthantSetDissim γ {a} x = orthantDissim γ a x := by
  simp [orthantSetDissim_def]

/-- Specialization of `orthantDissim` to `simplexGauge`. -/
theorem orthantDissim_simplexGauge (w : ι → ℝ) (a x : ProjTorus ι) :
    orthantDissim (fun z ↦ ∑ i, w i * z i) a x = simplexGauge w (x - a) := by
  rw [orthantDissim_def, simplexGauge_def]

/-- Specialization of `orthantDissim` to the asymmetric tropical distance `asymDist`. -/
theorem orthantDissim_sum_eq_asymDist (a x : ProjTorus ι) :
    orthantDissim (fun z ↦ ∑ i, z i) a x = asymDist a x := by
  rw [orthantDissim_def, asymDist_def, simplexGauge_def]
  simp

/-- Specialization of `orthantDissim` to the tropical `L^p` gauge `lpGauge p`. -/
theorem orthantDissim_toLp_eq_lpGauge (p : ℝ≥0∞) (a x : ProjTorus ι) :
    orthantDissim (fun z ↦ ‖WithLp.toLp p z‖) a x = lpGauge p (x - a) := by
  rw [orthantDissim_def, lpGauge_def]

/-- Specialization of `orthantDissim` to the symmetric tropical metric `symmDist` via
`WithLp.toLp ⊤`. -/
theorem orthantDissim_toLp_top_eq_symmDist (a x : ProjTorus ι) :
    orthantDissim (fun z ↦ ‖WithLp.toLp ⊤ z‖) a x = symmDist a x := by
  rw [orthantDissim_toLp_eq_lpGauge, symmDist_def]

/-- Specialization of `orthantDissim` to the symmetric tropical metric `symmDist` via
`Finset.univ.sup'`. -/
theorem orthantDissim_sup'_eq_symmDist (a x : ProjTorus ι) :
    orthantDissim (fun z ↦ Finset.univ.sup' Finset.univ_nonempty z) a x = symmDist a x := by
  rw [orthantDissim_def, symmDist_def, lpGauge_top_eq_sup']

/-- Monotonicity of `Finset.univ.sup'` on `orthantNonneg ι`. -/
theorem monotoneOn_sup'_orthantNonneg :
    MonotoneOn (fun z : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) (orthantNonneg ι) := by
  intro x _ y _ hxy
  exact Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦
    (hxy i).trans (Finset.le_sup' y hi)

end OrthantDissimilarity

section OrthantMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Monotonicity of weighted coordinate sums on `orthantNonneg ι` for nonnegative weights. -/
theorem monotoneOn_simplexGauge_coord {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    MonotoneOn (fun z : ι → ℝ ↦ ∑ i, w i * z i) (orthantNonneg ι) := by
  intro x _ y _ hxy
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hw i)

/-- Strict monotonicity of weighted coordinate sums on `orthantNonneg ι` for strictly positive
weights. -/
theorem strictMonoOn_simplexGauge_coord {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    StrictMonoOn (fun z : ι → ℝ ↦ ∑ i, w i * z i) (orthantNonneg ι) := by
  intro x _ y _ hxy
  rw [Pi.lt_def] at hxy
  obtain ⟨hle, i₀, hi₀⟩ := hxy
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw i₀)⟩

/-- Strict monotonicity of the coordinate sum on `orthantNonneg ι`. -/
theorem strictMonoOn_sum_orthantNonneg :
    StrictMonoOn (fun z : ι → ℝ ↦ ∑ i, z i) (orthantNonneg ι) := by
  simpa using strictMonoOn_simplexGauge_coord (w := (1 : ι → ℝ)) (fun _ ↦ zero_lt_one)

/-- Monotonicity of the `ℓ^p` coordinate norm on `orthantNonneg ι` for every `p : ℝ≥0∞`. -/
theorem monotoneOn_toLp_norm (p : ℝ≥0∞) :
    MonotoneOn (fun z : ι → ℝ ↦ ‖WithLp.toLp p z‖) (orthantNonneg ι) := by
  intro x hx y hy hxy
  rw [mem_orthantNonneg_iff] at hx hy
  dsimp only
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [PiLp.norm_eq_card]
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, norm_ne_zero_iff] at hi ⊢
    have hxi : 0 < x i := (hx i).lt_of_ne' hi
    exact (hxi.trans_le (hxy i)).ne'
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
      rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i),
        Real.norm_of_nonneg (hy i)]
      exact hxy i
    · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
        (by positivity)
      rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i),
        Real.norm_of_nonneg (hy i)]
      exact hxy i

/-- Strict monotonicity of the `ℓ^p` coordinate norm on `orthantNonneg ι` for `0 < p < ⊤`. -/
theorem strictMonoOn_toLp_norm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    StrictMonoOn (fun z : ι → ℝ ↦ ‖WithLp.toLp p z‖) (orthantNonneg ι) := by
  intro x hx y hy hxy
  rw [mem_orthantNonneg_iff] at hx hy
  dsimp only
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [Pi.lt_def] at hxy
  obtain ⟨hle, i₀, hi₀⟩ := hxy
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
  refine Real.rpow_lt_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
  refine Finset.sum_lt_sum (fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_lt_rpow (norm_nonneg _) ?_ hp⟩
  · rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i),
      Real.norm_of_nonneg (hy i)]
    exact hle i
  · rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i₀),
      Real.norm_of_nonneg (hy i₀)]
    exact hi₀

end OrthantMonotonicity

/-! ### 2. Lifted and Quotient Tropical Projections -/

section TropicalProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma inf'_sub_add_smul_one_left (x a : ι → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (x + c • (1 : ι → ℝ) - a) =
      Finset.univ.inf' Finset.univ_nonempty (x - a) + c := by
  have hEq : x + c • (1 : ι → ℝ) - a = (x - a) + c • (1 : ι → ℝ) := by
    ext i
    simp
    ring
  rw [hEq]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x - a)
    refine (Finset.inf'_le ((x - a) + c • (1 : ι → ℝ)) (Finset.mem_univ i₀)).trans_eq ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← show (x - a) i₀ = x i₀ - a i₀ from rfl, ← hi₀]
    rfl
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact Finset.inf'_le (x - a) (Finset.mem_univ i)

/-- The lifted tropical projection `Π_A(x)_i = sSup {a i + min_j (x j - a j) | a ∈ q⁻¹(A)}`
on `ι → ℝ`. -/
noncomputable def liftedTropProj (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) : ℝ :=
  sSup ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
    (projTorusMk ⁻¹' A))

/-- Definitional expansion of `PaperLib.Tropical.liftedTropProj`. -/
theorem liftedTropProj_def (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    liftedTropProj A x i =
      sSup ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
        (projTorusMk ⁻¹' A)) := by rfl

/-- Nonemptiness of the coordinate supremum set defining `liftedTropProj A x i` whenever
`A.Nonempty`. -/
theorem nonempty_liftedTropProj_coord_image {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (x : ι → ℝ) (i : ι) :
    ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
      (projTorusMk ⁻¹' A)).Nonempty := by
  obtain ⟨u, hu⟩ := hA_ne
  obtain ⟨a, rfl⟩ := projTorusMk_surjective u
  exact ⟨_, a, hu, rfl⟩

/-- Upper boundedness of the coordinate supremum set defining `liftedTropProj A x i` by `x i`. -/
theorem bddAbove_liftedTropProj_coord_image (A : Set (ProjTorus ι)) (x : ι → ℝ) (i : ι) :
    BddAbove ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
      (projTorusMk ⁻¹' A)) := by
  refine ⟨x i, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty (x - a) ≤ (x - a) i :=
    Finset.inf'_le (x - a) (Finset.mem_univ i)
  linarith [show (x - a) i = x i - a i from rfl]

/-- Componentwise bound `liftedTropProj A x ≤ x` whenever `A.Nonempty`. -/
theorem liftedTropProj_le_self {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (x : ι → ℝ) :
    liftedTropProj A x ≤ x := by
  intro i
  rw [liftedTropProj_def]
  refine csSup_le (nonempty_liftedTropProj_coord_image hA_ne x i) ?_
  rintro _ ⟨a, _, rfl⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty (x - a) ≤ (x - a) i :=
    Finset.inf'_le (x - a) (Finset.mem_univ i)
  linarith [show (x - a) i = x i - a i from rfl]

/-- Lower bound `a ≤ liftedTropProj A x` for every `a ∈ projTorusMk ⁻¹' A` with `a ≤ x`. -/
theorem le_liftedTropProj_of_mem_of_le {A : Set (ProjTorus ι)} {a x : ι → ℝ}
    (ha : a ∈ projTorusMk ⁻¹' A) (hax : a ≤ x) :
    a ≤ liftedTropProj A x := by
  intro i
  rw [liftedTropProj_def]
  have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (x - a) :=
    Finset.le_inf' Finset.univ_nonempty (x - a) fun j _ ↦ sub_nonneg.mpr (hax j)
  have hle : a i ≤ a i + Finset.univ.inf' Finset.univ_nonempty (x - a) :=
    le_add_of_nonneg_right hinf
  exact hle.trans (le_csSup (bddAbove_liftedTropProj_coord_image A x i) ⟨a, ha, rfl⟩)

/-- Shift equivariance of `liftedTropProj` under constant-line translations when `A.Nonempty`. -/
theorem liftedTropProj_add_smul_one {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    liftedTropProj A (x + c • (1 : ι → ℝ)) = liftedTropProj A x + c • (1 : ι → ℝ) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, liftedTropProj_def]
  set S : Set ℝ :=
    (fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) '' (projTorusMk ⁻¹' A)
  have hS_ne : S.Nonempty := nonempty_liftedTropProj_coord_image hA_ne x i
  have hS_bdd : BddAbove S := bddAbove_liftedTropProj_coord_image A x i
  have hEq : (fun a : ι → ℝ ↦
        a i + Finset.univ.inf' Finset.univ_nonempty (x + c • (1 : ι → ℝ) - a)) ''
        (projTorusMk ⁻¹' A) =
      (fun r : ℝ ↦ r + c) '' S := by
    ext y
    simp only [Set.mem_image, S]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a i + Finset.univ.inf' Finset.univ_nonempty (x - a), ⟨a, ha, rfl⟩, ?_⟩
      rw [inf'_sub_add_smul_one_left]
      ring
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      rw [inf'_sub_add_smul_one_left]
      ring
  rw [hEq]
  exact ((OrderIso.addRight c).map_csSup' hS_ne hS_bdd).symm

private lemma liftedTropProj_empty (x : ι → ℝ) :
    liftedTropProj (∅ : Set (ProjTorus ι)) x = 0 := by
  ext i
  simp [liftedTropProj_def]

private lemma projTorusMk_liftedTropProj_add_smul_one (A : Set (ProjTorus ι)) (x : ι → ℝ)
    (c : ℝ) :
    projTorusMk (liftedTropProj A (x + c • (1 : ι → ℝ))) = projTorusMk (liftedTropProj A x) := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · rw [liftedTropProj_empty, liftedTropProj_empty]
  · rw [liftedTropProj_add_smul_one hA_ne x c, projTorusMk_add_smul_one]

/-- The tropical projection `π_A : ProjTorus ι → ProjTorus ι` onto `A ⊆ ProjTorus ι`, induced on
representatives by `projTorusMk ∘ liftedTropProj A`. -/
noncomputable def tropProj (A : Set (ProjTorus ι)) (u : ProjTorus ι) : ProjTorus ι :=
  Quotient.liftOn' u (fun x ↦ projTorusMk (liftedTropProj A x)) fun x y hxy ↦ by
    obtain ⟨c, hc⟩ := mem_constLine_iff.mp ((constLine ι).quotientRel_def.mp hxy)
    rw [sub_eq_iff_eq_add, add_comm] at hc
    rw [hc, projTorusMk_liftedTropProj_add_smul_one]

@[simp, grind =]
theorem tropProj_projTorusMk (A : Set (ProjTorus ι)) (x : ι → ℝ) :
    tropProj A (projTorusMk x) = projTorusMk (liftedTropProj A x) := by
  rw [tropProj]
  conv_lhs => arg 1; rw [projTorusMk_def]
  rfl

/-- For a nonempty closed `max`-tropically convex set `A`, `liftedTropProj A x` belongs to
`projTorusMk ⁻¹' A`. -/
theorem liftedTropProj_mem_preimage {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    liftedTropProj A x ∈ projTorusMk ⁻¹' A := by
  classical
  set K : Set (ι → ℝ) := projTorusMk ⁻¹' A
  have hK_cone : IsMaxTropCone K := isMaxTropConvex_iff_preimage.mp hA_conv
  set v : ι → ℝ := liftedTropProj A x
  have happrox : ∀ (k : ℕ) (i : ι), ∃ a : ι → ℝ,
      a ∈ K ∧ a ≤ x ∧ v i - 1 / ((k : ℝ) + 1) < a i := by
    intro k i
    have hlt : v i - 1 / ((k : ℝ) + 1) <
        sSup ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) '' K) := by
      rw [← liftedTropProj_def]
      exact sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨a, haK, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (nonempty_liftedTropProj_coord_image hA_ne x i) hlt
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (x - a)
    set a' : ι → ℝ := a + m • (1 : ι → ℝ)
    refine ⟨a', hK_cone.add_smul_one_mem haK m, fun j ↦ ?_, ?_⟩
    · have hj : m ≤ (x - a) j := Finset.inf'_le (x - a) (Finset.mem_univ j)
      change a j + m * 1 ≤ x j
      linarith [show (x - a) j = x j - a j from rfl]
    · simpa [a', m] using hgt
  choose a haK hax ha_gt using happrox
  set b : ℕ → ι → ℝ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty (a k)
  have hb_mem : ∀ k : ℕ, b k ∈ K := fun k ↦
    hK_cone.finset_sup'_mem Finset.univ Finset.univ_nonempty fun i _ ↦ haK k i
  have hb_le_x : ∀ k : ℕ, b k ≤ x := fun k j ↦ by
    dsimp only [b]
    rw [Finset.sup'_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hax k i j
  have hb_le_v : ∀ k : ℕ, b k ≤ v := fun k ↦
    le_liftedTropProj_of_mem_of_le (hb_mem k) (hb_le_x k)
  have hv_sub_lt : ∀ (k : ℕ) (i : ι), v i - 1 / ((k : ℝ) + 1) ≤ b k i := fun k i ↦ by
    refine (ha_gt k i).le.trans ?_
    dsimp only [b]
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (f := fun j ↦ a k j i) (Finset.mem_univ i)
  have htend : Filter.Tendsto b Filter.atTop (nhds v) := by
    rw [tendsto_pi_nhds]
    intro i
    have hlow : Filter.Tendsto (fun k : ℕ ↦ v i - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (v i)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ hv_sub_lt k i) (fun k ↦ hb_le_v k i)
  have hK_closed : IsClosed K := hA_closed.preimage continuous_projTorusMk
  exact hK_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hb_mem)

/-- Greatest-element characterization of `liftedTropProj A x` in `{a ∈ projTorusMk ⁻¹' A | a ≤ x}`.
-/
theorem isGreatest_liftedTropProj {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    IsGreatest {a ∈ projTorusMk ⁻¹' A | a ≤ x} (liftedTropProj A x) :=
  ⟨⟨liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x, liftedTropProj_le_self hA_ne x⟩,
    fun _ ha ↦ le_liftedTropProj_of_mem_of_le ha.1 ha.2⟩

/-- The minimum difference `Finset.univ.inf' (x - liftedTropProj A x)` vanishes when `A` is
nonempty, closed, and `max`-tropically convex. -/
theorem inf'_sub_liftedTropProj_eq_zero {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (x - liftedTropProj A x) = 0 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hv_mem := liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x
    have hle : liftedTropProj A x i₀ +
          Finset.univ.inf' Finset.univ_nonempty (x - liftedTropProj A x) ≤
        liftedTropProj A x i₀ := by
      rw [liftedTropProj_def]
      exact le_csSup (bddAbove_liftedTropProj_coord_image A x i₀) ⟨_, hv_mem, rfl⟩
    linarith
  · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      sub_nonneg.mpr (liftedTropProj_le_self hA_ne x j)

/-- Attainment of the coordinate supremum in `liftedTropProj A x i` at `a = liftedTropProj A x`. -/
theorem isGreatest_liftedTropProj_coord_val {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) (i : ι) :
    IsGreatest
      ((fun a : ι → ℝ ↦ a i + Finset.univ.inf' Finset.univ_nonempty (x - a)) ''
        (projTorusMk ⁻¹' A))
      (liftedTropProj A x i) := by
  refine ⟨⟨liftedTropProj A x, liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x, ?_⟩, ?_⟩
  · dsimp only
    rw [inf'_sub_liftedTropProj_eq_zero hA_ne hA_closed hA_conv x, add_zero]
  · intro y hy
    rw [liftedTropProj_def]
    exact le_csSup (bddAbove_liftedTropProj_coord_image A x i) hy

/-- The tropical projection `tropProj A u` always lies in `A` when `A` is nonempty, closed, and
`max`-tropically convex. -/
theorem tropProj_mem {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_conv : IsMaxTropConvex A) (u : ProjTorus ι) :
    tropProj A u ∈ A := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  rw [tropProj_projTorusMk]
  exact liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x

/-- The tropical projection fixes `u` if and only if `u` lies in `A`. -/
theorem tropProj_eq_self_iff {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {u : ProjTorus ι} :
    tropProj A u = u ↔ u ∈ A := by
  refine ⟨fun h ↦ h ▸ tropProj_mem hA_ne hA_closed hA_conv u, fun hu ↦ ?_⟩
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  have hx : liftedTropProj A x = x :=
    le_antisymm (liftedTropProj_le_self hA_ne x) (le_liftedTropProj_of_mem_of_le hu le_rfl)
  rw [tropProj_projTorusMk, hx]

/-- Idempotence of the tropical projection `tropProj A`. -/
theorem tropProj_idem {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_conv : IsMaxTropConvex A) (u : ProjTorus ι) :
    tropProj A (tropProj A u) = tropProj A u :=
  (tropProj_eq_self_iff hA_ne hA_closed hA_conv).mpr (tropProj_mem hA_ne hA_closed hA_conv u)

/-- Canonical coordinates of `projTorusMk x - tropProj A (projTorusMk x)` coincide with
`x - liftedTropProj A x`. -/
theorem canonCoord_sub_tropProj {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) (x : ι → ℝ) :
    canonCoord (projTorusMk x - tropProj A (projTorusMk x)) = x - liftedTropProj A x := by
  rw [tropProj_projTorusMk, ← map_sub]
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (x - liftedTropProj A x)
  have hinf := inf'_sub_liftedTropProj_eq_zero hA_ne hA_closed hA_conv x
  exact canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr
    ⟨fun j ↦ sub_nonneg.mpr (liftedTropProj_le_self hA_ne x j), i₀, hi₀.symm.trans hinf⟩)

/-- Pointwise canonical-coordinate dominance: for every `a ∈ A`,
`canonCoord (u - tropProj A u) ≤ canonCoord (u - a)`. -/
theorem canonCoord_sub_tropProj_le {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {u a : ProjTorus ι} (ha : a ∈ A) :
    canonCoord (u - tropProj A u) ≤ canonCoord (u - a) := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  obtain ⟨y, rfl⟩ := projTorusMk_surjective a
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (x - y)
  set y' : ι → ℝ := y + m • (1 : ι → ℝ)
  have hy'_mem : y' ∈ projTorusMk ⁻¹' A := by
    change projTorusMk (y + m • (1 : ι → ℝ)) ∈ A
    rwa [projTorusMk_add_smul_one]
  have hy'_le : y' ≤ x := fun j ↦ by
    have hj : m ≤ (x - y) j := Finset.inf'_le (x - y) (Finset.mem_univ j)
    change y j + m * 1 ≤ x j
    linarith [show (x - y) j = x j - y j from rfl]
  have hy'_proj := le_liftedTropProj_of_mem_of_le hy'_mem hy'_le
  rw [canonCoord_sub_tropProj hA_ne hA_closed hA_conv x]
  intro i
  rw [← map_sub, canonCoord_projTorusMk]
  change x i - liftedTropProj A x i ≤ (x i - y i) - m
  have hi := hy'_proj i
  change y i + m * 1 ≤ liftedTropProj A x i at hi
  linarith

/-- Closest-point inequality for any orthant dissimilarity induced by a `MonotoneOn` function
`γ` on `orthantNonneg ι`. -/
theorem orthantDissim_tropProj_le {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) {u a : ProjTorus ι} (ha : a ∈ A) :
    orthantDissim γ (tropProj A u) u ≤ orthantDissim γ a u := by
  rw [orthantDissim_def, orthantDissim_def]
  exact hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _)
    (canonCoord_sub_tropProj_le hA_ne hA_closed hA_conv ha)

/-- `orthantDissim γ (tropProj A u) u` is the least value of `a ↦ orthantDissim γ a u` on `A`
whenever `γ` is monotone on `orthantNonneg ι`. -/
theorem isLeast_orthantDissim_tropProj {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (u : ProjTorus ι) :
    IsLeast ((fun a ↦ orthantDissim γ a u) '' A) (orthantDissim γ (tropProj A u) u) := by
  refine ⟨⟨tropProj A u, tropProj_mem hA_ne hA_closed hA_conv u, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact orthantDissim_tropProj_le hA_ne hA_closed hA_conv hγ ha

/-- The orthant set dissimilarity `orthantSetDissim γ A u` is attained at `tropProj A u` whenever
`γ` is monotone on `orthantNonneg ι`. -/
theorem orthantSetDissim_eq_tropProj {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (u : ProjTorus ι) :
    orthantSetDissim γ A u = orthantDissim γ (tropProj A u) u :=
  (isLeast_orthantDissim_tropProj hA_ne hA_closed hA_conv hγ u).csInf_eq

/-- Uniqueness characterization of closest points in `A` under a strictly monotone function `γ` on
`orthantNonneg ι`. -/
theorem eq_tropProj_iff_orthantDissim_eq {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantNonneg ι)) {u a : ProjTorus ι} (ha : a ∈ A) :
    orthantDissim γ a u = orthantSetDissim γ A u ↔ a = tropProj A u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸
    (orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv hγ.monotoneOn u).symm⟩
  rw [orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv hγ.monotoneOn u,
    orthantDissim_def, orthantDissim_def] at h
  have hle : canonCoord (u - tropProj A u) ≤ canonCoord (u - a) :=
    canonCoord_sub_tropProj_le hA_ne hA_closed hA_conv ha
  have hcoord : canonCoord (u - tropProj A u) = canonCoord (u - a) := by
    by_contra hne
    have hlt : canonCoord (u - tropProj A u) < canonCoord (u - a) := lt_of_le_of_ne hle hne
    have hγ_lt := hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _) hlt
    linarith
  have hsub := canonCoord_injective hcoord
  have hdiff : tropProj A u - a = 0 := by
    calc
      tropProj A u - a = (u - a) - (u - tropProj A u) := by abel
      _ = 0 := by rw [← hsub, sub_self]
  exact (sub_eq_zero.mp hdiff).symm

/-- Unique existence of the `orthantDissim γ`-closest point in `A` to `u` when `γ` is strictly
monotone on `orthantNonneg ι`. -/
theorem existsUnique_mem_orthantDissim_eq {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A) {γ : (ι → ℝ) → ℝ}
    (hγ : StrictMonoOn γ (orthantNonneg ι)) (u : ProjTorus ι) :
    ∃! a, a ∈ A ∧ orthantDissim γ a u = orthantSetDissim γ A u := by
  refine ⟨tropProj A u, ⟨tropProj_mem hA_ne hA_closed hA_conv u,
    (orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv hγ.monotoneOn u).symm⟩, ?_⟩
  rintro a ⟨ha, heq⟩
  exact (eq_tropProj_iff_orthantDissim_eq hA_ne hA_closed hA_conv hγ ha).mp heq

private lemma liftedTropProj_coord_sub_le_dist {A : Set (ProjTorus ι)} (hA_ne : A.Nonempty)
    (x y : ι → ℝ) (i : ι) :
    liftedTropProj A x i - liftedTropProj A y i ≤ dist x y := by
  rw [sub_le_iff_le_add, liftedTropProj_def]
  refine csSup_le (nonempty_liftedTropProj_coord_image hA_ne x i) ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (y - a)
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty (x - a) ≤
      Finset.univ.inf' Finset.univ_nonempty (y - a) + dist x y := by
    have h1 : Finset.univ.inf' Finset.univ_nonempty (x - a) ≤ (x - a) j₀ :=
      Finset.inf'_le (x - a) (Finset.mem_univ j₀)
    have h2 : (x - a) j₀ - (y - a) j₀ ≤ dist x y := by
      calc
        (x - a) j₀ - (y - a) j₀ = x j₀ - y j₀ := by dsimp only [Pi.sub_apply]; ring
        _ ≤ |x j₀ - y j₀| := le_abs_self _
        _ = dist (x j₀) (y j₀) := (Real.dist_eq (x j₀) (y j₀)).symm
        _ ≤ dist x y := dist_le_pi_dist x y j₀
    linarith [show (y - a) j₀ = Finset.univ.inf' Finset.univ_nonempty (y - a) from hj₀.symm]
  have hy_le : a i + Finset.univ.inf' Finset.univ_nonempty (y - a) ≤ liftedTropProj A y i := by
    rw [liftedTropProj_def]
    exact le_csSup (bddAbove_liftedTropProj_coord_image A y i) ⟨a, ha, rfl⟩
  linarith

/-- For every subset `A ⊆ ProjTorus ι`, `liftedTropProj A` is `1`-Lipschitz in `ℓ^∞`. -/
theorem lipschitzWith_liftedTropProj (A : Set (ProjTorus ι)) :
    LipschitzWith 1 (liftedTropProj A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · rw [liftedTropProj_empty, liftedTropProj_empty, dist_self]
    exact dist_nonneg
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨liftedTropProj_coord_sub_le_dist hA_ne x y i,
      (liftedTropProj_coord_sub_le_dist hA_ne y x i).trans_eq (dist_comm y x)⟩

/-- Continuity of `liftedTropProj A` for any `A : Set (ProjTorus ι)`. -/
@[continuity, fun_prop]
theorem continuous_liftedTropProj (A : Set (ProjTorus ι)) :
    Continuous (liftedTropProj A) :=
  (lipschitzWith_liftedTropProj A).continuous

/-- For every subset `A ⊆ ProjTorus ι`, `tropProj A` is `1`-Lipschitz on `ProjTorus ι`. -/
theorem lipschitzWith_tropProj (A : Set (ProjTorus ι)) :
    LipschitzWith 1 (tropProj A) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, rfl⟩ := projTorusMk_surjective v
  obtain ⟨z, hz, hz_lt⟩ := Submodule.Quotient.norm_mk_lt (u - projTorusMk y) hε
  have hz' : projTorusMk z = u - projTorusMk y := by
    simpa [projTorusMk_def] using hz
  have hu : u = projTorusMk (y + z) := by
    rw [map_add, hz']
    abel
  rw [hu, tropProj_projTorusMk, tropProj_projTorusMk, dist_eq_norm, ← map_sub]
  calc
    ‖projTorusMk (liftedTropProj A (y + z) - liftedTropProj A y)‖
        ≤ ‖liftedTropProj A (y + z) - liftedTropProj A y‖ := by
          rw [projTorusMk_def, Submodule.mkQ_apply]
          exact Submodule.Quotient.norm_mk_le (constLine ι) _
    _ = dist (liftedTropProj A (y + z)) (liftedTropProj A y) := (dist_eq_norm _ _).symm
    _ ≤ dist (y + z) y := by
          simpa using (lipschitzWith_liftedTropProj A).dist_le_mul (y + z) y
    _ = ‖z‖ := by simp [dist_eq_norm]
    _ ≤ dist (projTorusMk (y + z)) (projTorusMk y) + ε := by
          rw [← hu, dist_eq_norm]
          exact hz_lt.le

/-- Continuity of `tropProj A` for any `A : Set (ProjTorus ι)`. -/
@[continuity, fun_prop]
theorem continuous_tropProj (A : Set (ProjTorus ι)) :
    Continuous (tropProj A) :=
  (lipschitzWith_tropProj A).continuous

end TropicalProjection

/-! ### 3. Concrete Intended-Domain Witnesses on `ProjTorus (Fin 3)` -/

section Witnesses

private lemma canonCoord_fin3 {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

/-- Concrete witnesses on `ProjTorus (Fin 3)` constructing a non-degenerate closed `max`-tropically
convex box polytrope `A`, computing `tropProj A u` explicitly for an external point `u ∉ A`,
verifying unique closest-point optimality for `asymDist` (`lpGauge 1`) and `lpGauge 2`, and
demonstrating non-unique closest points for `symmDist` (`lpGauge ⊤`) alongside failure of
`StrictMonoOn` on `orthantNonneg (Fin 3)`. -/
private theorem exists_tropProj_fin_three_witnesses :
    ∃ (A : Set (ProjTorus (Fin 3))) (u p q : ProjTorus (Fin 3)),
      A.Nonempty ∧ IsClosed A ∧ IsMaxTropConvex A ∧
      u ∉ A ∧ p ∈ A ∧ q ∈ A ∧ q ≠ p ∧
      tropProj A u = p ∧
      asymDist p u = 1 ∧ asymDist q u = 2 ∧
      (∀ a ∈ A, asymDist a u = orthantSetDissim (fun z ↦ ∑ i, z i) A u ↔ a = p) ∧
      (∃! a, a ∈ A ∧ asymDist a u = orthantSetDissim (fun z ↦ ∑ i, z i) A u) ∧
      lpGauge 2 (u - p) = 1 ∧
      (∀ a ∈ A, lpGauge 2 (u - a) = orthantSetDissim (fun z ↦ ‖WithLp.toLp 2 z‖) A u ↔
        a = p) ∧
      (∃! a, a ∈ A ∧
        lpGauge 2 (u - a) = orthantSetDissim (fun z ↦ ‖WithLp.toLp 2 z‖) A u) ∧
      symmDist p u = orthantSetDissim (fun z ↦ ‖WithLp.toLp ⊤ z‖) A u ∧
      symmDist q u = orthantSetDissim (fun z ↦ ‖WithLp.toLp ⊤ z‖) A u ∧
      symmDist p u = 1 ∧ symmDist q u = 1 ∧
      ¬StrictMonoOn (fun z : Fin 3 → ℝ ↦ ‖WithLp.toLp ⊤ z‖) (orthantNonneg (Fin 3)) := by
  set lo : Fin 3 → ℝ := ![0, 0, 0]
  set hi : Fin 3 → ℝ := ![0, 1, 1]
  set A : Set (ProjTorus (Fin 3)) := boxPolytrope lo hi
  set u : ProjTorus (Fin 3) := projTorusMk ![0, 1, 2]
  set p : ProjTorus (Fin 3) := projTorusMk hi
  set q : ProjTorus (Fin 3) := projTorusMk ![0, 0, 1]
  have hp_mem : p ∈ A := by
    rw [show A = boxPolytrope lo hi from rfl, boxPolytrope_def]
    exact ⟨hi, ⟨fun i ↦ by dsimp [lo, hi]; fin_cases i <;> norm_num, fun _ ↦ le_rfl⟩, rfl⟩
  have hq_mem : q ∈ A := by
    rw [show A = boxPolytrope lo hi from rfl, boxPolytrope_def]
    exact ⟨![0, 0, 1], ⟨fun i ↦ by dsimp [lo]; fin_cases i <;> norm_num,
      fun i ↦ by dsimp [hi]; fin_cases i <;> norm_num⟩, rfl⟩
  have hA_ne : A.Nonempty := ⟨p, hp_mem⟩
  have hA_closed : IsClosed A := isClosed_boxPolytrope lo hi
  have hA_conv : IsMaxTropConvex A := isMaxTropConvex_boxPolytrope lo hi
  have hup_coord : canonCoord (u - p) = ![0, 0, 1] := by
    have hEq : u - p = projTorusMk ![0, 0, 1] := by
      rw [← map_sub]
      congr 1
      ext i
      dsimp [hi]
      fin_cases i <;> norm_num
    rw [hEq]
    exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have huq_coord : canonCoord (u - q) = ![0, 1, 1] := by
    have hEq : u - q = projTorusMk ![0, 1, 1] := by
      rw [← map_sub]
      congr 1
      ext i
      fin_cases i <;> norm_num
    rw [hEq]
    exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hp_coord : canonCoord p = hi :=
    canonCoord_fin3 (fun i ↦ by dsimp [hi]; fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hq_coord : canonCoord q = ![0, 0, 1] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hqp_ne : q ≠ p := fun h ↦ by
    have h1 := congrFun (congrArg canonCoord h) 1
    simp [hq_coord, hp_coord, hi] at h1
  have hu_not_mem : u ∉ A := by
    intro huA
    rw [show A = boxPolytrope lo hi from rfl, boxPolytrope_def] at huA
    obtain ⟨y, hy, hyu⟩ := huA
    obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hyu
    have hc0 : y 0 = 0 + c := by simpa using congrFun hc 0
    have hc2 : y 2 = 2 + c := by simpa using congrFun hc 2
    have hy0 : (0 : ℝ) ≤ y 0 := by simpa [lo] using hy.1 0
    have hy2 : y 2 ≤ (1 : ℝ) := by simpa [hi] using hy.2 2
    linarith
  have hlifted : liftedTropProj A ![0, 1, 2] = hi := by
    have hlo_le : hi ≤ liftedTropProj A ![0, 1, 2] :=
      le_liftedTropProj_of_mem_of_le hp_mem fun i ↦ by dsimp [hi]; fin_cases i <;> norm_num
    have hv_mem := liftedTropProj_mem_preimage hA_ne hA_closed hA_conv ![0, 1, 2]
    have hv_le := liftedTropProj_le_self hA_ne ![0, 1, 2]
    have hv_mem' : projTorusMk (liftedTropProj A ![0, 1, 2]) ∈ boxPolytrope lo hi := hv_mem
    rw [boxPolytrope_def] at hv_mem'
    obtain ⟨y, hy, hy_eq⟩ := hv_mem'
    obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hy_eq.symm
    have hc0 : c ≤ 0 := by
      have hv0 : liftedTropProj A ![0, 1, 2] 0 ≤ 0 := hv_le 0
      have h0 : liftedTropProj A ![0, 1, 2] 0 = y 0 + c := by simpa using congrFun hc 0
      have hy0 : (0 : ℝ) ≤ y 0 := by simpa [lo] using hy.1 0
      linarith
    refine le_antisymm (fun i ↦ ?_) hlo_le
    have hvi : liftedTropProj A ![0, 1, 2] i = y i + c := by simpa using congrFun hc i
    have hyi : y i ≤ hi i := hy.2 i
    linarith
  have htrop : tropProj A u = p := by
    rw [tropProj_projTorusMk, hlifted]
  have hasym_pu : asymDist p u = 1 := by
    rw [asymDist_def, simplexGauge_def, hup_coord, Fin.sum_univ_three]
    norm_num
  have hasym_qu : asymDist q u = 2 := by
    rw [asymDist_def, simplexGauge_def, huq_coord, Fin.sum_univ_three]
    norm_num
  have hl2_pu : lpGauge 2 (u - p) = 1 := by
    rw [lpGauge_of_lt_top (by norm_num) (by simp), hup_coord, Fin.sum_univ_three]
    norm_num
  have hsymm_pu : symmDist p u = 1 := by
    rw [symmDist_def, lpGauge_top_eq_sup', hup_coord]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (Finset.le_sup' (f := (![0, 0, 1] : Fin 3 → ℝ)) (Finset.mem_univ 2))
    fin_cases i <;> norm_num
  have hsymm_qu : symmDist q u = 1 := by
    rw [symmDist_def, lpGauge_top_eq_sup', huq_coord]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (Finset.le_sup' (f := (![0, 1, 1] : Fin 3 → ℝ)) (Finset.mem_univ 2))
    fin_cases i <;> norm_num
  refine ⟨A, u, p, q, hA_ne, hA_closed, hA_conv, hu_not_mem, hp_mem, hq_mem, hqp_ne, htrop,
    hasym_pu, hasym_qu, ?_, ?_, hl2_pu, ?_, ?_, ?_, ?_, hsymm_pu, hsymm_qu, ?_⟩
  · intro a ha
    rw [← orthantDissim_sum_eq_asymDist a u,
      eq_tropProj_iff_orthantDissim_eq hA_ne hA_closed hA_conv strictMonoOn_sum_orthantNonneg ha,
      htrop]
  · simp_rw [← orthantDissim_sum_eq_asymDist _ u]
    exact existsUnique_mem_orthantDissim_eq hA_ne hA_closed hA_conv strictMonoOn_sum_orthantNonneg u
  · intro a ha
    rw [← orthantDissim_toLp_eq_lpGauge 2 a u,
      eq_tropProj_iff_orthantDissim_eq hA_ne hA_closed hA_conv
        (strictMonoOn_toLp_norm (p := 2) (by norm_num) (by simp)) ha,
      htrop]
  · simp_rw [← orthantDissim_toLp_eq_lpGauge 2 _ u]
    exact existsUnique_mem_orthantDissim_eq hA_ne hA_closed hA_conv
      (strictMonoOn_toLp_norm (p := 2) (by norm_num) (by simp)) u
  · rw [orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv (monotoneOn_toLp_norm ⊤) u,
      orthantDissim_toLp_top_eq_symmDist, htrop]
  · rw [orthantSetDissim_eq_tropProj hA_ne hA_closed hA_conv (monotoneOn_toLp_norm ⊤) u,
      orthantDissim_toLp_top_eq_symmDist, htrop, hsymm_qu, hsymm_pu]
  · intro hstrict
    have hlt : (![0, 0, 1] : Fin 3 → ℝ) < ![0, 1, 1] := by
      rw [Pi.lt_def]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, 1, by norm_num⟩
    have h1 := hstrict (mem_orthantNonneg_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
      (mem_orthantNonneg_iff.mpr fun i ↦ by fin_cases i <;> norm_num) hlt
    have hl : ‖WithLp.toLp ⊤ (![0, 0, 1] : Fin 3 → ℝ)‖ = 1 := by
      rw [← hup_coord, ← lpGauge_def, ← symmDist_def, hsymm_pu]
    have hr : ‖WithLp.toLp ⊤ (![0, 1, 1] : Fin 3 → ℝ)‖ = 1 := by
      rw [← huq_coord, ← lpGauge_def, ← symmDist_def, hsymm_qu]
    linarith

end Witnesses

end PaperLib.Tropical
