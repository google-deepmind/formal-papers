module

public import PaperLib.Optimization.IntegerProgramming.Basic

import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Rational Coordinate Points and Simultaneous `ℚ`/`ℝ` Weyl–Minkowski Cone Duality

This module develops rational coordinate points (`ratPoints`) in `n → ℝ` and simultaneous
rational/real Weyl–Minkowski polyhedral cone duality:

- Rational coordinate vectors (`ratPoints`) in `n → ℝ` and their algebraic closure properties
  (`intPoints_subset_ratPoints`, `zero_mem_ratPoints`, `add_mem_ratPoints`, `neg_mem_ratPoints`,
  `sub_mem_ratPoints`, `rat_smul_mem_ratPoints`).
- Simultaneous rational and real Minkowski cone generation
  (`exists_finset_int_pointedCone_hull_eq`): every homogeneous rational half-space cone
  `{z | A *ᵥ z ≤ 0}` is generated simultaneously over `ℚ` and over `ℝ` by a single finite set of
  integer vectors.
- Simultaneous rational and real Weyl cone representation
  (`exists_rat_matrix_pointedCone_hull_eq`): every finitely generated rational cone is cut out
  simultaneously over `ℚ` and over `ℝ` by a single finite rational linear inequality system
  `{z | H *ᵥ z ≤ 0}`.

## Main declarations

- `ratPoints`, `ratPoints_def`, `mem_ratPoints_iff`, `ratCast_mem_ratPoints`,
  `intPoints_subset_ratPoints`, `zero_mem_ratPoints`, `add_mem_ratPoints`, `neg_mem_ratPoints`,
  `sub_mem_ratPoints`, `rat_smul_mem_ratPoints`: rational coordinate vectors in `n → ℝ`.
- `exists_finset_int_pointedCone_hull_eq`: simultaneous `ℚ`/`ℝ` Minkowski cone generation by
  integer rays.
- `exists_rat_matrix_pointedCone_hull_eq`: simultaneous `ℚ`/`ℝ` Weyl cone representation by
  rational half-spaces.
-/

@[expose] public section

open scoped Matrix Pointwise

/-! ### Rational coordinate points -/

section RatPoints

/-- The set of vectors in `n → ℝ` whose coordinates all lie in the image of `ℚ`. -/
def ratPoints (n : Type*) : Set (n → ℝ) :=
  {x | ∀ i, ∃ q : ℚ, (q : ℝ) = x i}

/-- Definitional equality for `ratPoints`. -/
lemma ratPoints_def (n : Type*) :
    ratPoints n = {x | ∀ i, ∃ q : ℚ, (q : ℝ) = x i} :=
  rfl

/-- Membership in `ratPoints n` means every coordinate lies in the image of `ℚ` in `ℝ`. -/
@[grind =]
lemma mem_ratPoints_iff {n : Type*} {x : n → ℝ} :
    x ∈ ratPoints n ↔ ∀ i, ∃ q : ℚ, (q : ℝ) = x i :=
  Iff.rfl

/-- Any coordinatewise rational-cast vector belongs to `ratPoints n`. -/
@[simp]
lemma ratCast_mem_ratPoints {n : Type*} (q : n → ℚ) :
    (fun i ↦ (q i : ℝ)) ∈ ratPoints n :=
  fun i ↦ ⟨q i, rfl⟩

/-- Every integer point in `n → ℝ` is a rational point. -/
lemma intPoints_subset_ratPoints (n : Type*) :
    intPoints n ⊆ ratPoints n := by
  intro x hx
  rw [mem_ratPoints_iff]
  intro i
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx i
  exact ⟨z, by simpa using hz⟩

/-- The zero vector belongs to `ratPoints n`. -/
@[simp]
lemma zero_mem_ratPoints {n : Type*} :
    (0 : n → ℝ) ∈ ratPoints n :=
  fun _ ↦ ⟨0, Rat.cast_zero⟩

/-- `ratPoints n` is closed under vector addition. -/
lemma add_mem_ratPoints {n : Type*} {x y : n → ℝ}
    (hx : x ∈ ratPoints n) (hy : y ∈ ratPoints n) :
    x + y ∈ ratPoints n := by
  intro i
  obtain ⟨qx, hqx⟩ := hx i
  obtain ⟨qy, hqy⟩ := hy i
  exact ⟨qx + qy, by simp [hqx, hqy]⟩

/-- `ratPoints n` is closed under negation. -/
lemma neg_mem_ratPoints {n : Type*} {x : n → ℝ} (hx : x ∈ ratPoints n) :
    -x ∈ ratPoints n := by
  intro i
  obtain ⟨q, hq⟩ := hx i
  exact ⟨-q, by simp [hq]⟩

/-- `ratPoints n` is closed under vector subtraction. -/
lemma sub_mem_ratPoints {n : Type*} {x y : n → ℝ}
    (hx : x ∈ ratPoints n) (hy : y ∈ ratPoints n) :
    x - y ∈ ratPoints n := by
  intro i
  obtain ⟨qx, hqx⟩ := hx i
  obtain ⟨qy, hqy⟩ := hy i
  exact ⟨qx - qy, by simp [hqx, hqy]⟩

/-- `ratPoints n` is closed under scalar multiplication by rational scalars cast to `ℝ`. -/
lemma rat_smul_mem_ratPoints {n : Type*} {x : n → ℝ} (hx : x ∈ ratPoints n) (q : ℚ) :
    (q : ℝ) • x ∈ ratPoints n := by
  intro i
  obtain ⟨qx, hqx⟩ := hx i
  exact ⟨q * qx, by simp [hqx]⟩

end RatPoints

/-! ### Simultaneous rational and real Weyl–Minkowski cone duality -/

section ConeDuality

private def ratDotLinear {d : Type*} [Fintype d] (a : d → ℚ) : (d → ℚ) →ₗ[ℚ] ℚ :=
  ∑ j : d, a j • LinearMap.proj j

private lemma ratDotLinear_apply {d : Type*} [Fintype d] (a x : d → ℚ) :
    ratDotLinear a x = a ⬝ᵥ x := by
  simp [ratDotLinear, dotProduct]

private def realDotLinear {d : Type*} [Fintype d] (a : d → ℚ) : (d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : d, (a j : ℝ) • LinearMap.proj j

private lemma realDotLinear_apply {d : Type*} [Fintype d] (a : d → ℚ) (x : d → ℝ) :
    realDotLinear a x = (fun j ↦ (a j : ℝ)) ⬝ᵥ x := by
  simp [realDotLinear, dotProduct]

private def castRatVec {d : Type*} (x : d → ℚ) : d → ℝ :=
  fun j ↦ (x j : ℝ)

private lemma realDotLinear_castRatVec {d : Type*} [Fintype d] (a x : d → ℚ) :
    realDotLinear a (castRatVec x) = (ratDotLinear a x : ℝ) := by
  simp [realDotLinear_apply, ratDotLinear_apply, castRatVec, dotProduct]

private lemma boundaryCombination_castRatVec {d : Type*} [Fintype d] (a u v : d → ℚ) :
    (realDotLinear a).boundaryCombination (castRatVec u) (castRatVec v) =
      castRatVec ((ratDotLinear a).boundaryCombination u v) := by
  rw [LinearMap.boundaryCombination_def, LinearMap.boundaryCombination_def,
    realDotLinear_castRatVec, realDotLinear_castRatVec]
  ext j
  simp [castRatVec]

private lemma image_halfspaceGenerators_castRatVec {d : Type*} [Fintype d]
    (s : Finset (d → ℚ)) (a : d → ℚ) :
    (by classical exact (s.halfspaceGenerators (ratDotLinear a)).image castRatVec) =
      (by classical exact (s.image castRatVec).halfspaceGenerators (realDotLinear a)) := by
  classical
  ext y
  rw [Finset.mem_image, Finset.mem_halfspaceGenerators_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Finset.mem_halfspaceGenerators_iff.mp hx with ⟨hxs, hfx⟩ | ⟨u, hu, v, hv, hfu, hfv, rfl⟩
    · left
      refine ⟨Finset.mem_image_of_mem _ hxs, ?_⟩
      rw [realDotLinear_castRatVec]
      exact_mod_cast hfx
    · right
      refine ⟨castRatVec u, Finset.mem_image_of_mem _ hu, castRatVec v,
        Finset.mem_image_of_mem _ hv, ?_, ?_, boundaryCombination_castRatVec a u v⟩
      · rw [realDotLinear_castRatVec]
        exact_mod_cast hfu
      · rw [realDotLinear_castRatVec]
        exact_mod_cast hfv
  · rintro (⟨hy, hfy⟩ | ⟨u', hu', v', hv', hfu', hfv', rfl⟩)
    · rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
      refine ⟨x, Finset.mem_halfspaceGenerators_iff.mpr (Or.inl ⟨hxs, ?_⟩), rfl⟩
      rw [realDotLinear_castRatVec] at hfy
      exact_mod_cast hfy
    · rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      refine ⟨(ratDotLinear a).boundaryCombination u v,
        Finset.mem_halfspaceGenerators_iff.mpr (Or.inr ⟨u, hu, v, hv, ?_, ?_, rfl⟩),
        (boundaryCombination_castRatVec a u v).symm⟩
      · rw [realDotLinear_castRatVec] at hfu'
        exact_mod_cast hfu'
      · rw [realDotLinear_castRatVec] at hfv'
        exact_mod_cast hfv'

private noncomputable def signedBasis (K : Type*) [Ring K] (d : Type*) [Fintype d] :
    Finset (d → K) := by
  classical
  exact Finset.univ.image (fun j : d ↦ Pi.single j (1 : K)) ∪
    Finset.univ.image (fun j : d ↦ -Pi.single j (1 : K))

private lemma mem_signedBasis_iff {K : Type*} [Ring K] {d : Type*} [Fintype d] {v : d → K} :
    v ∈ signedBasis K d ↔
      (∃ j : d, (by classical exact Pi.single j (1 : K)) = v) ∨
        (∃ j : d, -(by classical exact Pi.single j (1 : K)) = v) := by
  classical
  simp [signedBasis]

private lemma hull_signedBasis_eq_top (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : Type*) [Fintype d] :
    PointedCone.hull K (signedBasis K d : Set (d → K)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rcases le_or_gt 0 (x j) with hxj | hxj
  · refine PointedCone.smul_mem _ hxj (PointedCone.subset_hull ?_)
    exact Finset.mem_coe.mpr (mem_signedBasis_iff.mpr (Or.inl ⟨j, by congr⟩))
  · have hneg : x j • Pi.single j (1 : K) = (-x j) • (-Pi.single j (1 : K)) := by
      rw [smul_neg, neg_smul, neg_neg]
    rw [hneg]
    refine PointedCone.smul_mem _ (neg_nonneg.mpr hxj.le) (PointedCone.subset_hull ?_)
    exact Finset.mem_coe.mpr (mem_signedBasis_iff.mpr (Or.inr ⟨j, by congr⟩))

private lemma image_signedBasis_castRatVec (d : Type*) [Fintype d] :
    (by classical exact (signedBasis ℚ d).image castRatVec) = signedBasis ℝ d := by
  classical
  ext y
  rw [Finset.mem_image, mem_signedBasis_iff]
  have hpos (j : d) :
      castRatVec (by classical exact Pi.single j (1 : ℚ)) =
        (by classical exact Pi.single j (1 : ℝ)) := by
    ext k; simp [castRatVec, Pi.single_apply, apply_ite]
  have hneg (j : d) :
      castRatVec (-(by classical exact Pi.single j (1 : ℚ))) =
        -(by classical exact Pi.single j (1 : ℝ)) := by
    ext k; simp [castRatVec, Pi.single_apply, apply_ite]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_signedBasis_iff.mp hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨j, (hpos j).symm⟩
    · exact Or.inr ⟨j, (hneg j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, mem_signedBasis_iff.mpr (Or.inl ⟨j, rfl⟩), hpos j⟩
    · exact ⟨_, mem_signedBasis_iff.mpr (Or.inr ⟨j, rfl⟩), hneg j⟩

private lemma exists_finset_rat_dual_hull_eq {d : Type*} [Fintype d] (F : Finset (d → ℚ)) :
    ∃ G : Finset (d → ℚ),
      (PointedCone.hull ℚ (G : Set (d → ℚ)) : Set (d → ℚ)) =
        {z : d → ℚ | ∀ a ∈ F, 0 ≤ a ⬝ᵥ z} ∧
      (PointedCone.hull ℝ (castRatVec '' (G : Set (d → ℚ))) : Set (d → ℝ)) =
        {z : d → ℝ | ∀ a ∈ F, 0 ≤ castRatVec a ⬝ᵥ z} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨signedBasis ℚ d, ?_, ?_⟩
    · simp [hull_signedBasis_eq_top]
    · rw [← Finset.coe_image, image_signedBasis_castRatVec]
      simp [hull_signedBasis_eq_top]
  | @insert a F _ ih =>
    obtain ⟨G, hG_rat, hG_real⟩ := ih
    refine ⟨G.halfspaceGenerators (ratDotLinear a), ?_, ?_⟩
    · ext z
      rw [SetLike.mem_coe, Finset.hull_halfspaceGenerators, Submodule.mem_inf]
      have hmemG : z ∈ PointedCone.hull ℚ (G : Set (d → ℚ)) ↔ ∀ b ∈ F, 0 ≤ b ⬝ᵥ z := by
        simpa using congrArg (z ∈ ·) hG_rat
      have hmemA : z ∈ PointedCone.dual LinearMap.id {ratDotLinear a} ↔ 0 ≤ a ⬝ᵥ z := by
        simp [ratDotLinear_apply]
      rw [hmemG, hmemA]
      simp [and_comm]
    · rw [← Finset.coe_image, image_halfspaceGenerators_castRatVec]
      ext z
      rw [SetLike.mem_coe, Finset.hull_halfspaceGenerators, Submodule.mem_inf]
      have hmemG : z ∈ PointedCone.hull ℝ ((G.image castRatVec : Finset (d → ℝ)) : Set (d → ℝ)) ↔
          ∀ b ∈ F, 0 ≤ castRatVec b ⬝ᵥ z := by
        rw [Finset.coe_image]
        simpa using congrArg (z ∈ ·) hG_real
      have hmemA : z ∈ PointedCone.dual LinearMap.id {realDotLinear a} ↔ 0 ≤ castRatVec a ⬝ᵥ z := by
        simp only [PointedCone.mem_dual, LinearMap.id_coe, id_eq, Set.mem_singleton_iff, forall_eq,
          realDotLinear_apply]
        rfl
      rw [hmemG, hmemA]
      simp [and_comm]

private lemma hull_image_comp_pos_smul_eq {K α V : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]
    (S : Set α) (f : α → V) (c : α → K) (hc : ∀ a ∈ S, 0 < c a) :
    PointedCone.hull K ((fun a ↦ c a • f a) '' S) = PointedCone.hull K (f '' S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact PointedCone.smul_mem _ (hc a ha).le (PointedCone.subset_hull ⟨a, ha, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hpos : 0 < c a := hc a ha
    have hm := PointedCone.smul_mem (PointedCone.hull K ((fun b ↦ c b • f b) '' S))
      (inv_nonneg.mpr hpos.le) (PointedCone.subset_hull ⟨a, ha, rfl⟩)
    simpa [inv_smul_smul₀ hpos.ne'] using hm

/-- **Simultaneous rational and real Minkowski cone generation.** For any finite row type `m` and
rational matrix `A : Matrix m d ℚ`, there exists a finite set `G : Finset (d → ℤ)` of integer
vectors generating `{z | A *ᵥ z ≤ 0}` simultaneously over `ℚ` and over `ℝ`. -/
theorem exists_finset_int_pointedCone_hull_eq {m d : Type*} [Finite m] [Fintype d]
    (A : Matrix m d ℚ) :
    ∃ G : Finset (d → ℤ),
      {z : d → ℚ | A *ᵥ z ≤ 0} =
        (PointedCone.hull ℚ ((fun g : d → ℤ ↦ fun j ↦ (g j : ℚ)) '' (G : Set (d → ℤ))) :
          Set (d → ℚ)) ∧
      {z : d → ℝ | A.map (Rat.cast : ℚ → ℝ) *ᵥ z ≤ 0} =
        (PointedCone.hull ℝ ((fun g : d → ℤ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (d → ℤ))) :
          Set (d → ℝ)) := by
  classical
  let _ := Fintype.ofFinite m
  let F : Finset (d → ℚ) := Finset.univ.image fun i : m ↦ -A i
  obtain ⟨G₀, hG₀_rat, hG₀_real⟩ := exists_finset_rat_dual_hull_eq F
  let denom : (d → ℚ) → ℕ := fun g ↦ ∏ j : d, (g j).den
  have hdenom_pos (g : d → ℚ) : 0 < denom g :=
    Finset.prod_pos fun j _ ↦ (g j).den_pos
  let clearVec : (d → ℚ) → (d → ℤ) :=
    fun g j ↦ (g j).num * ((denom g / (g j).den : ℕ) : ℤ)
  have hclear_rat (g : d → ℚ) :
      (fun j ↦ (clearVec g j : ℚ)) = (denom g : ℚ) • g := by
    ext j
    have hdvd : (g j).den ∣ denom g := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (g j).den * (denom g / (g j).den) = denom g := Nat.mul_div_cancel' hdvd
    have hden_ne : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).den_ne_zero
    have hq : ((g j).num : ℚ) = g j * ((g j).den : ℚ) := by
      rw [← div_mul_cancel₀ ((g j).num : ℚ) hden_ne, Rat.num_div_den]
    calc
      (clearVec g j : ℚ) = ((g j).num : ℚ) * ((denom g / (g j).den : ℕ) : ℚ) := by
        dsimp only [clearVec]; push_cast; rfl
      _ = g j * (((g j).den * (denom g / (g j).den) : ℕ) : ℚ) := by
        rw [hq, Nat.cast_mul, mul_assoc]
      _ = (denom g : ℚ) * g j := by rw [hmul, mul_comm]
  have hclear_real (g : d → ℚ) :
      (fun j ↦ (clearVec g j : ℝ)) = (denom g : ℝ) • castRatVec g := by
    ext j
    have hcj : (clearVec g j : ℚ) = (denom g : ℚ) * g j := congrFun (hclear_rat g) j
    have hcj' : ((clearVec g j : ℚ) : ℝ) = (((denom g : ℚ) * g j : ℚ) : ℝ) :=
      congrArg Rat.cast hcj
    simpa [castRatVec] using hcj'
  let G : Finset (d → ℤ) := G₀.image clearVec
  refine ⟨G, ?_, ?_⟩
  · have himg : (fun g : d → ℤ ↦ fun j ↦ (g j : ℚ)) '' (G : Set (d → ℤ)) =
        (fun g : d → ℚ ↦ (denom g : ℚ) • id g) '' (G₀ : Set (d → ℚ)) := by
      simp only [G, Finset.coe_image, Set.image_image, hclear_rat, id_eq]
    have hhull : PointedCone.hull ℚ ((fun g : d → ℚ ↦ (denom g : ℚ) • id g) '' (G₀ : Set (d → ℚ))) =
        PointedCone.hull ℚ (G₀ : Set (d → ℚ)) := by
      simpa using hull_image_comp_pos_smul_eq (G₀ : Set (d → ℚ)) id (fun g ↦ (denom g : ℚ))
        (fun g _ ↦ Nat.cast_pos.mpr (hdenom_pos g))
    rw [himg, hhull, hG₀_rat]
    ext z
    simp only [Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Matrix.mulVec, F, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, neg_dotProduct,
      neg_nonneg]
  · have himg : (fun g : d → ℤ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (d → ℤ)) =
        (fun g : d → ℚ ↦ (denom g : ℝ) • castRatVec g) '' (G₀ : Set (d → ℚ)) := by
      simp only [G, Finset.coe_image, Set.image_image, hclear_real]
    have hhull :
        PointedCone.hull ℝ ((fun g : d → ℚ ↦ (denom g : ℝ) • castRatVec g) '' (G₀ : Set (d → ℚ))) =
          PointedCone.hull ℝ (castRatVec '' (G₀ : Set (d → ℚ))) :=
      hull_image_comp_pos_smul_eq (G₀ : Set (d → ℚ)) castRatVec (fun g ↦ (denom g : ℝ))
        (fun g _ ↦ Nat.cast_pos.mpr (hdenom_pos g))
    rw [himg, hhull, hG₀_real]
    ext z
    simp only [Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Matrix.mulVec, F, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun i ↦ ?_
    have hneg : castRatVec (-A i) = -((A.map (Rat.cast : ℚ → ℝ)) i) := by
      ext j
      simp [castRatVec]
    rw [hneg, neg_dotProduct, neg_nonneg]

private lemma mem_hull_iff_exists_nonneg_transpose_mulVec
    {K d : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset (d → K)) (z : d → K) :
    z ∈ PointedCone.hull K (s : Set (d → K)) ↔
      ∃ u : s → K, 0 ≤ u ∧ (Matrix.of fun (g : s) j ↦ g.val j)ᵀ *ᵥ u = z := by
  constructor
  · intro hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      classical
      refine ⟨Pi.single ⟨x, hx⟩ 1, fun g ↦ ?_, ?_⟩
      · by_cases hg : g = ⟨x, hx⟩
        · subst hg; simp
        · simp [hg]
      · ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro g _ hgx
          simp [Pi.single_eq_of_ne hgx]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
    · exact ⟨0, le_rfl, Matrix.mulVec_zero _⟩
    · rintro x₁ x₂ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      exact ⟨u₁ + u₂, add_nonneg hu₁ hu₂, Matrix.mulVec_add _ u₁ u₂⟩
    · rintro t x _ ⟨u, hu, rfl⟩
      exact ⟨(t : K) • u, fun g ↦ mul_nonneg t.val_nonneg (hu g), Matrix.mulVec_smul _ (t : K) u⟩
  · rintro ⟨u, hu, rfl⟩
    have hsum : (Matrix.of fun (g : s) j ↦ g.val j)ᵀ *ᵥ u = ∑ g : s, u g • g.val := by
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun g _ ↦
      PointedCone.smul_mem _ (hu g) (PointedCone.subset_hull g.property)

private lemma forall_mem_hull_dotProduct_nonpos_iff
    {K d : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype d]
    (S : Set (d → K)) (z : d → K) :
    (∀ y ∈ PointedCone.hull K S, z ⬝ᵥ y ≤ 0) ↔ ∀ h ∈ S, z ⬝ᵥ h ≤ 0 := by
  refine ⟨fun hy h hh ↦ hy h (PointedCone.subset_hull hh), fun hh y hy ↦ ?_⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · exact hh
  · simp
  · intro y₁ y₂ _ _ ih₁ ih₂
    rw [dotProduct_add]
    exact add_nonpos ih₁ ih₂
  · intro t y _ ih
    rw [← Nonneg.coe_smul, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos t.val_nonneg ih

/-- **Simultaneous rational and real Weyl cone representation.** For every finite set
`G : Finset (d → ℚ)` of rational generators, there exist `k : ℕ` and a rational matrix
`H : Matrix (Fin k) d ℚ` cutting out the conic hull of `G` simultaneously over `ℚ` and over `ℝ`. -/
theorem exists_rat_matrix_pointedCone_hull_eq {d : Type*} [Fintype d]
    (G : Finset (d → ℚ)) :
    ∃ (k : ℕ) (H : Matrix (Fin k) d ℚ),
      (PointedCone.hull ℚ (G : Set (d → ℚ)) : Set (d → ℚ)) = {z : d → ℚ | H *ᵥ z ≤ 0} ∧
      (PointedCone.hull ℝ ((fun g : d → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (d → ℚ))) :
        Set (d → ℝ)) = {z : d → ℝ | H.map (Rat.cast : ℚ → ℝ) *ᵥ z ≤ 0} := by
  classical
  let B_rat : Matrix G d ℚ := Matrix.of fun g j ↦ g.val j
  obtain ⟨H_int, hH_rat, hH_real⟩ := exists_finset_int_pointedCone_hull_eq B_rat
  let e : Fin H_int.card ≃ H_int := H_int.equivFin.symm
  let H : Matrix (Fin H_int.card) d ℚ := Matrix.of fun i j ↦ ((e i).val j : ℚ)
  refine ⟨H_int.card, H, ?_, ?_⟩
  · ext z
    change z ∈ PointedCone.hull ℚ (G : Set (d → ℚ)) ↔ H *ᵥ z ≤ 0
    rw [mem_hull_iff_exists_nonneg_transpose_mulVec, B_rat.farkas_homogeneous z]
    change (∀ y ∈ {y : d → ℚ | B_rat *ᵥ y ≤ 0}, z ⬝ᵥ y ≤ 0) ↔ H *ᵥ z ≤ 0
    rw [hH_rat]
    simp only [SetLike.mem_coe, forall_mem_hull_dotProduct_nonpos_iff, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pi.le_def, Pi.zero_apply,
      Matrix.mulVec, H, Matrix.of_apply]
    constructor
    · intro hz i
      rw [dotProduct_comm]
      exact hz (e i).val (e i).property
    · intro hz h hh
      rw [dotProduct_comm]
      simpa [e] using hz (H_int.equivFin ⟨h, hh⟩)
  · ext z
    have himg : ((G.image castRatVec : Finset (d → ℝ)) : Set (d → ℝ)) =
        (fun g : d → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G : Set (d → ℚ)) := Finset.coe_image
    rw [← himg]
    change z ∈ PointedCone.hull ℝ ((G.image castRatVec : Finset (d → ℝ)) : Set (d → ℝ)) ↔
      H.map (Rat.cast : ℚ → ℝ) *ᵥ z ≤ 0
    rw [mem_hull_iff_exists_nonneg_transpose_mulVec,
      (Matrix.of fun (g : G.image castRatVec) j ↦ g.val j).farkas_homogeneous z]
    have hB_equiv : ∀ y : d → ℝ,
        (Matrix.of fun (g : G.image castRatVec) j ↦ g.val j) *ᵥ y ≤ 0 ↔
          B_rat.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ 0 := by
      intro y
      simp only [Pi.le_def, Pi.zero_apply, Matrix.mulVec, Matrix.of_apply, Subtype.forall,
        Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro hy g hg
        exact hy g hg
      · intro hy g hg
        exact hy g hg
    simp_rw [hB_equiv]
    change (∀ y ∈ {y : d → ℝ | B_rat.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ 0}, z ⬝ᵥ y ≤ 0) ↔ _
    rw [hH_real]
    simp only [SetLike.mem_coe, forall_mem_hull_dotProduct_nonpos_iff, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pi.le_def, Pi.zero_apply,
      Matrix.mulVec, H, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast]
    constructor
    · intro hz i
      rw [dotProduct_comm]
      exact hz (e i).val (e i).property
    · intro hz h hh
      rw [dotProduct_comm]
      simpa [e] using hz (H_int.equivFin ⟨h, hh⟩)

end ConeDuality
