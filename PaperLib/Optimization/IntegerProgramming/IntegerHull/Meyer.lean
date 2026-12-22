module

public import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.NumberTheory.Real.Irrational

/-!
# Meyer's Theorem on Mixed-Integer and Pure Integer Hulls

This module proves Meyer's theorem on rational polyhedrality of mixed-integer and pure integer
hulls of rational polyhedra in finite-dimensional coordinate spaces, together with `[Nontrivial]`
separation and active witnesses:

- Mixed-integer Meyer's theorem (`isRationalPolyhedron_mixedIntegerHull`,
  `recessionCone_mixedIntegerHull`): for any finite coordinate type `n`, subset `I : Set n`, and
  rational polyhedron `P`, `mixedIntegerHull I P` is a rational polyhedron, and whenever
  `P ∩ mixedIntPoints I` is nonempty its recession cone coincides with `Set.recessionCone ℝ P`.
- Pure integer hull and product specializations (`isRationalPolyhedron_integerHull`,
  `recessionCone_integerHull`, `isRationalPolyhedron_mixedIntegerHull_sum`,
  `recessionCone_mixedIntegerHull_sum`).
- Non-vacuity and separation witnesses (`half_mem_ratPoints_fin_two`,
  `sqrt_two_notMem_ratPoints_fin_two`, `exists_nontrivial_ratPoints_separation`,
  `exists_nontrivial_integerHull_strict_subset_isRationalPolyhedron`).

## Main declarations

- `isRationalPolyhedron_mixedIntegerHull`, `recessionCone_mixedIntegerHull`: Meyer's theorem for
  mixed-integer hulls.
- `isRationalPolyhedron_integerHull`, `recessionCone_integerHull`: Meyer's theorem for pure
  integer hulls.
- `isRationalPolyhedron_mixedIntegerHull_sum`, `recessionCone_mixedIntegerHull_sum`: product
  specialization on `n₁ ⊕ n₂`.
- `half_mem_ratPoints_fin_two`, `sqrt_two_notMem_ratPoints_fin_two`,
  `exists_nontrivial_ratPoints_separation`,
  `exists_nontrivial_integerHull_strict_subset_isRationalPolyhedron`: separation and active
  witnesses on `Fin 2 → ℝ`.

## References

* Haoran Zhu, *On the Polyhedrality of the Chvatal-Gomory Closure*, arXiv:2106.00295 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### Meyer's theorem on mixed-integer and integer hulls -/

section Meyer

private lemma sum_mem_intPoints {n ι : Type*} (s : Finset ι) (f : ι → n → ℝ)
    (hf : ∀ i ∈ s, f i ∈ intPoints n) :
    (∑ i ∈ s, f i) ∈ intPoints n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_intPoints (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma ray_mem_recessionCone_mixedIntegerHull {n : Type*} {I : Set n}
    {P : Set (n → ℝ)} {r : n → ℝ} (hr_int : r ∈ intPoints n)
    (hr_rec : r ∈ Set.recessionCone ℝ P) :
    r ∈ Set.recessionCone ℝ (mixedIntegerHull I P) := by
  rw [Set.mem_recessionCone, mixedIntegerHull_def]
  intro u hu α hα
  let S : Set (n → ℝ) := P ∩ mixedIntPoints I
  let K : ℤ := ⌊α⌋ + 1
  have hK_pos_int : 0 < K := add_pos_of_nonneg_of_pos (Int.floor_nonneg.mpr hα) zero_lt_one
  have hK_pos : 0 < (K : ℝ) := Int.cast_pos.mpr hK_pos_int
  have hα_lt : α < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Int.lt_floor_add_one α
  have hS_shift : S ⊆ {y : n → ℝ | y + (K : ℝ) • r ∈ convexHull ℝ S} := by
    rintro s ⟨hsP, hsI⟩
    apply subset_convexHull ℝ S
    refine ⟨Set.mem_recessionCone.mp hr_rec s hsP (K : ℝ) hK_pos.le, ?_⟩
    rw [mem_mixedIntPoints_iff] at hsI ⊢
    intro i hi
    obtain ⟨zs, hzs⟩ := hsI i hi
    obtain ⟨zr, hzr⟩ := mem_intPoints_iff.mp (zsmul_mem_intPoints hr_int K) i
    refine ⟨zs + zr, ?_⟩
    rw [Int.cast_add, hzs, hzr, ← Int.cast_smul_eq_zsmul ℝ K r]
    rfl
  have hshift_conv : Convex ℝ {y : n → ℝ | y + (K : ℝ) • r ∈ convexHull ℝ S} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    have heq : (a • y₁ + b • y₂) + (K : ℝ) • r =
        a • (y₁ + (K : ℝ) • r) + b • (y₂ + (K : ℝ) • r) := by
      calc
        (a • y₁ + b • y₂) + (K : ℝ) • r =
            (a • y₁ + b • y₂) + (a + b) • ((K : ℝ) • r) := by rw [hab, one_smul]
        _ = a • (y₁ + (K : ℝ) • r) + b • (y₂ + (K : ℝ) • r) := by module
    rw [heq]
    exact (convex_convexHull ℝ S) hy₁ hy₂ ha hb hab
  have huK : u + (K : ℝ) • r ∈ convexHull ℝ S := convexHull_min hS_shift hshift_conv hu
  let θ : ℝ := α / (K : ℝ)
  have hθ_nonneg : 0 ≤ θ := div_nonneg hα hK_pos.le
  have hθ_le : θ ≤ 1 := (div_le_one hK_pos).mpr hα_lt.le
  have hcomb : (1 - θ) • u + θ • (u + (K : ℝ) • r) = u + α • r := by
    have hmul : θ * (K : ℝ) = α := div_mul_cancel₀ α hK_pos.ne'
    calc
      (1 - θ) • u + θ • (u + (K : ℝ) • r) =
          ((1 - θ) + θ) • u + (θ * (K : ℝ)) • r := by module
      _ = u + α • r := by rw [sub_add_cancel, one_smul, hmul]
  rw [← hcomb]
  exact (convex_convexHull ℝ S) hu huK (sub_nonneg.mpr hθ_le) hθ_nonneg (sub_add_cancel 1 θ)

private lemma exists_bounded_mixedInt_rep_of_conv_add_cone {n : Type*} [Finite n]
    (I : Set n) {P : Set (n → ℝ)} {V R : Finset (n → ℝ)}
    (hR_int : (R : Set (n → ℝ)) ⊆ intPoints n)
    (hP_eq : P = convexHull ℝ (V : Set (n → ℝ)) +
      (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ))) :
    ∃ U₀ : ℤ, ∀ x ∈ P ∩ mixedIntPoints I,
      ∃ x_bar ∈ P ∩ mixedIntPoints I,
        (∀ j : n, |x_bar j| ≤ (U₀ : ℝ)) ∧
        ∃ z_cone ∈ PointedCone.hull ℝ (R : Set (n → ℝ)), x = x_bar + z_cone := by
  let _ := Fintype.ofFinite n
  let M_V : ℝ := ∑ v ∈ V, ∑ j : n, |v j|
  let M_R : ℝ := ∑ r ∈ R, ∑ j : n, |r j|
  let U₀ : ℤ := ⌈M_V + M_R⌉
  have hconv_V_bound : convexHull ℝ (V : Set (n → ℝ)) ⊆
      Set.Icc (fun _ : n ↦ -M_V) (fun _ : n ↦ M_V) := by
    refine convexHull_min ?_ (convex_Icc _ _)
    intro v₀ hv₀
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    have hv_le (j : n) : |v₀ j| ≤ M_V :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v₀ k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)) hv₀)
    exact ⟨fun j ↦ (abs_le.mp (hv_le j)).1, fun j ↦ (abs_le.mp (hv_le j)).2⟩
  refine ⟨U₀, ?_⟩
  rintro x ⟨hxP, hxI⟩
  rw [hP_eq] at hxP
  rcases hxP with ⟨v_part, hv_part, y_cone, hy_cone, rfl⟩
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hy_cone
  let x_bar : n → ℝ := v_part + ∑ r ∈ R, Int.fract (μ r : ℝ) • r
  let z_cone : n → ℝ := ∑ r ∈ R, (⌊(μ r : ℝ)⌋ : ℝ) • r
  have hx_sum : v_part + y_cone = x_bar + z_cone := by
    have hy_eq : ∑ r ∈ R, (μ r : ℝ) • r = y_cone := by simpa only [← Nonneg.coe_smul] using hμ
    rw [← hy_eq]
    dsimp only [x_bar, z_cone]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← add_smul, add_comm, Int.floor_add_fract]
  have hx_bar_P : x_bar ∈ P := by
    rw [hP_eq]
    refine ⟨v_part, hv_part, ∑ r ∈ R, Int.fract (μ r : ℝ) • r, ?_, rfl⟩
    exact Submodule.sum_mem _ fun r hr ↦
      PointedCone.smul_mem _ (Int.fract_nonneg _) (PointedCone.subset_hull hr)
  have hz_cone_hull : z_cone ∈ PointedCone.hull ℝ (R : Set (n → ℝ)) :=
    Submodule.sum_mem _ fun r hr ↦
      PointedCone.smul_mem _ (by exact_mod_cast Int.floor_nonneg.mpr (μ r).val_nonneg)
        (PointedCone.subset_hull hr)
  have hz_cone_int : z_cone ∈ intPoints n := by
    refine sum_mem_intPoints R (fun r ↦ (⌊(μ r : ℝ)⌋ : ℝ) • r) fun r hr ↦ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem_intPoints (hR_int hr) ⌊(μ r : ℝ)⌋
  have hx_bar_I : x_bar ∈ mixedIntPoints I := by
    rw [mem_mixedIntPoints_iff] at hxI ⊢
    intro i hi
    obtain ⟨zx, hzx⟩ := hxI i hi
    obtain ⟨zz, hzz⟩ := mem_intPoints_iff.mp hz_cone_int i
    refine ⟨zx - zz, ?_⟩
    have hsub : x_bar i = (v_part + y_cone) i - z_cone i := by rw [hx_sum]; simp
    rw [Int.cast_sub, hzx, hzz, hsub]
  have hx_bar_box (j : n) : |x_bar j| ≤ (U₀ : ℝ) := by
    have hv_b := hconv_V_bound hv_part
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def] at hv_b
    have hv_abs : |v_part j| ≤ M_V := abs_le.mpr ⟨hv_b.1 j, hv_b.2 j⟩
    have hr_abs : |(∑ r ∈ R, Int.fract (μ r : ℝ) • r) j| ≤ M_R := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        |∑ r ∈ R, Int.fract (μ r : ℝ) * r j| ≤ ∑ r ∈ R, |Int.fract (μ r : ℝ) * r j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ R, ∑ k : n, |r k| := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
          have hle1 : Int.fract (μ r : ℝ) * |r j| ≤ 1 * |r j| :=
            mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (abs_nonneg _)
          rw [one_mul] at hle1
          exact hle1.trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (r k)) (Finset.mem_univ j))
    calc
      |x_bar j| = |v_part j + (∑ r ∈ R, Int.fract (μ r : ℝ) • r) j| := rfl
      _ ≤ |v_part j| + |(∑ r ∈ R, Int.fract (μ r : ℝ) • r) j| := abs_add_le _ _
      _ ≤ M_V + M_R := add_le_add hv_abs hr_abs
      _ ≤ (U₀ : ℝ) := Int.le_ceil _
  exact ⟨x_bar, ⟨hx_bar_P, hx_bar_I⟩, hx_bar_box, z_cone, hz_cone_hull, hx_sum⟩

private lemma exists_finset_mixedIntegerHull_eq_conv_add_cone {n : Type*} [Finite n]
    (I : Set n) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hne : (P ∩ mixedIntPoints I).Nonempty) :
    ∃ W R : Finset (n → ℝ),
      W.Nonempty ∧
      (W : Set (n → ℝ)) ⊆ ratPoints n ∧
      (R : Set (n → ℝ)) ⊆ intPoints n ∧
      mixedIntegerHull I P =
        convexHull ℝ (W : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) ∧
      (Set.recessionCone ℝ P : Set (n → ℝ)) =
        (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨V, R, _, _, hR_int, hP_eq, hrecP⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hP hne.left
  obtain ⟨U₀, hrep⟩ := exists_bounded_mixedInt_rep_of_conv_add_cone I hR_int hP_eq
  let BoxInt : Finset (n → ℤ) :=
    Fintype.piFinset fun j : n ↦ if j ∈ I then Finset.Icc (-U₀) U₀ else {0}
  let ℓ_z (z : n → ℤ) : n → ℤ := fun j ↦ if j ∈ I then z j else -U₀
  let u_z (z : n → ℤ) : n → ℤ := fun j ↦ if j ∈ I then z j else U₀
  let B (z : n → ℤ) : Set (n → ℝ) :=
    P ∩ Set.Icc (fun j ↦ (ℓ_z z j : ℝ)) (fun j ↦ (u_z z j : ℝ))
  have hB_poly (z : n → ℤ) :
      TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (B z) :=
    hP.inter (isRationalPolyhedron_pi_Icc_int (ℓ_z z) (u_z z))
  have hB_bdd (z : n → ℤ) : Bornology.IsBounded (B z) := by
    refine Bornology.IsBounded.subset ?_ Set.inter_subset_right
    have hpi : Set.Icc (fun j ↦ (ℓ_z z j : ℝ)) (fun j ↦ (u_z z j : ℝ)) =
        Set.univ.pi fun j ↦ Set.Icc (ℓ_z z j : ℝ) (u_z z j : ℝ) := by
      ext y; simp [Set.mem_Icc, Pi.le_def]
    rw [hpi, Bornology.isBounded_pi]
    exact Or.inr fun j ↦ Metric.isBounded_Icc _ _
  have hB_sub_S (z : n → ℤ) : B z ⊆ P ∩ mixedIntPoints I := by
    rintro y ⟨hyP, hy_box⟩
    refine ⟨hyP, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def] at hy_box
    have h1 := hy_box.1 i
    have h2 := hy_box.2 i
    simp only [ℓ_z, u_z, hi, ite_true] at h1 h2
    exact ⟨z i, le_antisymm h1 h2⟩
  have hdecomp : ∀ x ∈ P ∩ mixedIntPoints I,
      ∃ z ∈ BoxInt, ∃ x_bar ∈ B z, ∃ z_cone ∈ PointedCone.hull ℝ (R : Set (n → ℝ)),
        x = x_bar + z_cone := by
    intro x hx
    obtain ⟨x_bar, ⟨hx_bar_P, hx_bar_I⟩, hx_bar_box, z_cone, hz_cone_hull, hx_sum⟩ := hrep x hx
    let z : n → ℤ := fun j ↦ if j ∈ I then ⌊x_bar j⌋ else 0
    have hz_floor (i : n) (hi : i ∈ I) : (z i : ℝ) = x_bar i := by
      obtain ⟨zi, hzi⟩ := mem_mixedIntPoints_iff.mp hx_bar_I i hi
      simp only [z, hi, ite_true, ← hzi, Int.floor_intCast]
    have hz_mem : z ∈ BoxInt := by
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j ∈ I
      · simp only [hj, ite_true, Finset.mem_Icc]
        have habs := abs_le.mp (hx_bar_box j)
        rw [← hz_floor j hj] at habs
        exact ⟨Int.cast_le.mp (by simpa using habs.1), Int.cast_le.mp habs.2⟩
      · simp [z, hj]
    have hx_bar_Bz : x_bar ∈ B z := by
      refine ⟨hx_bar_P, ?_⟩
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j ∈ I
        · simp [ℓ_z, hj, hz_floor j hj]
        · simpa [ℓ_z, hj] using (abs_le.mp (hx_bar_box j)).1
      · by_cases hj : j ∈ I
        · simp [u_z, hj, hz_floor j hj]
        · simpa [u_z, hj] using (abs_le.mp (hx_bar_box j)).2
    exact ⟨z, hz_mem, x_bar, hx_bar_Bz, z_cone, hz_cone_hull, hx_sum⟩
  let Wz (z : n → ℤ) : Finset (n → ℝ) :=
    (extremePoints_finite_of_isRationalPolyhedron (hB_poly z)).toFinset
  let W : Finset (n → ℝ) := (BoxInt.filter fun z ↦ (B z).Nonempty).biUnion Wz
  have hWz_sub (z : n → ℤ) : (Wz z : Set (n → ℝ)) = Set.extremePoints ℝ (B z) :=
    Set.Finite.coe_toFinset _
  have hW_sub_S : (W : Set (n → ℝ)) ⊆ P ∩ mixedIntPoints I := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_biUnion] at hw
    obtain ⟨z, _, hwz⟩ := hw
    exact hB_sub_S z ((hWz_sub z ▸ hwz : w ∈ Set.extremePoints ℝ (B z)).1)
  have hW_rat : (W : Set (n → ℝ)) ⊆ ratPoints n := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_biUnion] at hw
    obtain ⟨z, _, hwz⟩ := hw
    exact extremePoints_subset_ratPoints_of_isRationalPolyhedron (hB_poly z) (hWz_sub z ▸ hwz)
  have hWne : W.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨z₀, hz₀, x₀_bar, hx₀_bar, _, _, _⟩ := hdecomp x₀ hx₀
    have hBz₀_ne : (B z₀).Nonempty := ⟨x₀_bar, hx₀_bar⟩
    obtain ⟨⟨w₀, hw₀⟩, _⟩ :=
      convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded
        (hB_poly z₀) (hB_bdd z₀) hBz₀_ne
    exact ⟨w₀, Finset.mem_biUnion.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hBz₀_ne⟩,
      (Set.Finite.mem_toFinset _).mpr hw₀⟩⟩
  refine ⟨W, R, hWne, hW_rat, hR_int, ?_, hrecP⟩
  apply Set.Subset.antisymm
  · rw [mixedIntegerHull_def]
    refine convexHull_min ?_
      ((convex_convexHull ℝ _).add (PointedCone.convex (PointedCone.hull ℝ (R : Set (n → ℝ)))))
    intro x hx
    obtain ⟨z, hz, x_bar, hx_bar, z_cone, hz_cone, rfl⟩ := hdecomp x hx
    have hBz_ne : (B z).Nonempty := ⟨x_bar, hx_bar⟩
    obtain ⟨_, hconvBz⟩ :=
      convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded (hB_poly z) (hB_bdd z) hBz_ne
    have hWz_sub_W : Set.extremePoints ℝ (B z) ⊆ (W : Set (n → ℝ)) := by
      rw [← hWz_sub z]
      exact fun w hw ↦ Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hBz_ne⟩, hw⟩)
    rw [← hconvBz] at hx_bar
    exact ⟨x_bar, convexHull_mono hWz_sub_W hx_bar, z_cone, hz_cone, rfl⟩
  · rintro _ ⟨u, hu, y, hy, rfl⟩
    have hu_MI : u ∈ mixedIntegerHull I P := by
      rw [mixedIntegerHull_def]; exact convexHull_mono hW_sub_S hu
    have hcone_rec : PointedCone.hull ℝ (R : Set (n → ℝ)) ≤
        Set.recessionCone ℝ (mixedIntegerHull I P) := by
      refine Submodule.span_le.mpr fun r hr ↦
        ray_mem_recessionCone_mixedIntegerHull (hR_int hr) ?_
      change r ∈ (Set.recessionCone ℝ P : Set (n → ℝ))
      rw [hrecP]
      exact PointedCone.subset_hull hr
    simpa using (Set.mem_recessionCone.mp (hcone_rec hy)) u hu_MI 1 zero_le_one

/-- **Meyer's theorem (mixed-integer hull polyhedrality).** For any finite index type `n`, subset
`I : Set n` of integer-constrained coordinates, and rational polyhedron `P` in `n → ℝ`, the
mixed-integer hull `mixedIntegerHull I P` is a rational polyhedron. -/
theorem isRationalPolyhedron_mixedIntegerHull {n : Type*} [Finite n] (I : Set n)
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (mixedIntegerHull I P) := by
  rcases (P ∩ mixedIntPoints I).eq_empty_or_nonempty with hemp | hne
  · rw [mixedIntegerHull_def, hemp, convexHull_empty]
    exact TauCeti.IsRationalPolyhedron.empty (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
  · obtain ⟨W, R, hWne, hW, hR, hMI_eq, _⟩ :=
      exists_finset_mixedIntegerHull_eq_conv_add_cone I hP hne
    rw [hMI_eq]
    exact isRationalPolyhedron_convexHull_add_cone hW (hR.trans (intPoints_subset_ratPoints n))

/-- **Meyer's theorem (recession cone of mixed-integer hull).** Whenever a rational polyhedron `P`
in `n → ℝ` contains at least one mixed-integer point relative to `I`, the recession cone of
`mixedIntegerHull I P` coincides with `Set.recessionCone ℝ P`. -/
theorem recessionCone_mixedIntegerHull {n : Type*} [Finite n] (I : Set n)
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hne : (P ∩ mixedIntPoints I).Nonempty) :
    Set.recessionCone ℝ (mixedIntegerHull I P) = Set.recessionCone ℝ P := by
  obtain ⟨W, R, hWne, hW, hR, hMI_eq, hrecP⟩ :=
    exists_finset_mixedIntegerHull_eq_conv_add_cone I hP hne
  apply SetLike.ext'
  rw [hMI_eq, recessionCone_convexHull_add_cone hWne hW (hR.trans (intPoints_subset_ratPoints n)),
    hrecP]

/-- **Meyer's theorem for pure integer hulls.** The integer hull `integerHull P` of any rational
polyhedron `P` in `n → ℝ` is a rational polyhedron. -/
theorem isRationalPolyhedron_integerHull {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (integerHull P) := by
  rw [← mixedIntegerHull_univ]
  exact isRationalPolyhedron_mixedIntegerHull Set.univ hP

/-- Whenever a rational polyhedron `P` in `n → ℝ` contains an integer point, the recession cone of
`integerHull P` equals `Set.recessionCone ℝ P`. -/
theorem recessionCone_integerHull {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hne : (P ∩ intPoints n).Nonempty) :
    Set.recessionCone ℝ (integerHull P) = Set.recessionCone ℝ P := by
  rw [← mixedIntegerHull_univ]
  refine recessionCone_mixedIntegerHull Set.univ hP ?_
  rwa [mixedIntPoints_univ]

/-- **Product specialization of Meyer's theorem.** On a disjoint coordinate sum `n₁ ⊕ n₂`,
constraining the `n₁`-coordinates of a rational polyhedron `P` to integers yields a rational
polyhedron. -/
theorem isRationalPolyhedron_mixedIntegerHull_sum {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {P : Set ((n₁ ⊕ n₂) → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (n₁ ⊕ n₂)) P) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft (n₁ ⊕ n₂))
      (mixedIntegerHull (Set.range Sum.inl) P) :=
  isRationalPolyhedron_mixedIntegerHull (Set.range Sum.inl) hP

/-- On `n₁ ⊕ n₂`, whenever `P` contains a point integral on `Set.range Sum.inl`, the recession
cone of `mixedIntegerHull (Set.range Sum.inl) P` equals `Set.recessionCone ℝ P`. -/
theorem recessionCone_mixedIntegerHull_sum {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {P : Set ((n₁ ⊕ n₂) → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (n₁ ⊕ n₂)) P)
    (hne : (P ∩ mixedIntPoints (Set.range Sum.inl)).Nonempty) :
    Set.recessionCone ℝ (mixedIntegerHull (Set.range Sum.inl) P) = Set.recessionCone ℝ P :=
  recessionCone_mixedIntegerHull (Set.range Sum.inl) hP hne

end Meyer

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the half-integer vector `(1/2, 1/2)` lies in
`ratPoints (Fin 2)` while lying outside `intPoints (Fin 2)`. -/
theorem half_mem_ratPoints_fin_two :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ ratPoints (Fin 2) :=
  mem_ratPoints_iff.mpr fun _ ↦ ⟨1 / 2, by norm_num⟩

/-- Negative witness on `Fin 2 → ℝ`: `(√2, √2)` does not belong to `ratPoints (Fin 2)`. -/
theorem sqrt_two_notMem_ratPoints_fin_two :
    (fun _ : Fin 2 ↦ Real.sqrt 2) ∉ ratPoints (Fin 2) := by
  intro h
  obtain ⟨q, hq⟩ := mem_ratPoints_iff.mp h 0
  exact irrational_sqrt_two ⟨q, hq⟩

/-- Nontrivial positive and negative separation witness for `ratPoints` (and strict separation
between `intPoints` and `ratPoints`). -/
theorem exists_nontrivial_ratPoints_separation :
    ∃ (n : Type) (_ : Fintype n) (x y : n → ℝ),
      Nontrivial (n → ℝ) ∧ x ∈ ratPoints n ∧ x ∉ intPoints n ∧ y ∉ ratPoints n :=
  ⟨Fin 2, inferInstance, fun _ ↦ 1 / 2, fun _ ↦ Real.sqrt 2, inferInstance,
    half_mem_ratPoints_fin_two, half_notMem_intPoints_fin_two, sqrt_two_notMem_ratPoints_fin_two⟩

/-- Active witness for Meyer's theorem on `Fin 2 → ℝ`: the rational box `[0, 1/2]^2` is a nonempty
rational polyhedron whose integer hull `{0}` is a nonempty rational polyhedron strictly contained
in `[0, 1/2]^2`. -/
theorem exists_nontrivial_integerHull_strict_subset_isRationalPolyhedron :
    ∃ (n : Type) (_ : Fintype n) (P : Set (n → ℝ)),
      Nontrivial (n → ℝ) ∧
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ∧
        (integerHull P).Nonempty ∧
        integerHull P ⊂ P ∧
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
          (integerHull P) := by
  let P : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)
  have hP_rat : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2)) P := by
    have h0 : (fun _ : Fin 2 ↦ ((0 : ℚ) : ℝ)) = 0 := by ext; simp
    have hhalf : (fun _ : Fin 2 ↦ ((1 / 2 : ℚ) : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by ext; norm_num
    dsimp [P]
    rw [← h0, ← hhalf]
    exact isRationalPolyhedron_pi_Icc_rat 0 (fun _ ↦ 1 / 2)
  have h0_mem : (0 : Fin 2 → ℝ) ∈ P ∩ intPoints (Fin 2) :=
    ⟨⟨le_rfl, fun _ ↦ by norm_num⟩, zero_mem_intPoints⟩
  have hne : (integerHull P).Nonempty := integerHull_nonempty_iff.mpr ⟨0, h0_mem⟩
  have hsub : integerHull P ⊆ P := integerHull_subset_of_convex (convex_Icc _ _)
  have hPint_eq : P ∩ intPoints (Fin 2) = {0} := by
    ext x
    simp only [P, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, mem_intPoints_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h0, h1⟩, hint⟩ ↦ ?_, fun hx ↦ ?_⟩
    · ext i
      obtain ⟨z, hz⟩ := hint i
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := hz ▸ h0 i
      have hz1 : (z : ℝ) ≤ 1 / 2 := hz ▸ h1 i
      have h0z : (0 : ℤ) ≤ z := by exact_mod_cast hz0
      have hz_lt1 : z < 1 := by
        by_contra hge
        push Not at hge
        have h1z : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
        linarith
      have hz_zero : z = 0 := by omega
      simp [← hz, hz_zero]
    · subst hx
      exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ ⟨0, by simp⟩⟩
  have hhalf_P : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ P :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩
  have hhalf_not_hull : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∉ integerHull P := by
    rw [integerHull_def, hPint_eq, convexHull_singleton, Set.mem_singleton_iff]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  exact ⟨Fin 2, inferInstance, P, inferInstance, hP_rat, hne,
    ⟨hsub, fun h ↦ hhalf_not_hull (h hhalf_P)⟩,
    isRationalPolyhedron_integerHull hP_rat⟩

end Witnesses
