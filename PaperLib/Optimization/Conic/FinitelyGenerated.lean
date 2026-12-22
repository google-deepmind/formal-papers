module

public import PaperLib.Optimization.LinearProgramming.StandardForm

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Finitely Generated Proper Cones, Polyhedral LP Attainment, and Perturbation Stability

This module develops the finite-dimensional topological, duality, linear-programming attainment,
and perturbation-stability theory of finitely generated convex cones:

1. **Closedness and `ProperCone` promotion of finitely generated cones**: every finitely generated
   pointed cone `C : PointedCone ℝ E` in a finite-dimensional real normed space is closed
   (`PointedCone.isClosed_of_fg`), promoting directly to `ProperCone.ofFG` and the finite conic
   hull `ProperCone.fgSpan` together with its finite-dimensional inner dual characterization
   (`ProperCone.mem_innerDual_fgSpan_iff`).
2. **Closedness of nonnegative linear images and unconditional standard-form LP attainment**: the
   image of the nonnegative orthant under any linear map into a finite-dimensional real normed
   space is closed (`LinearMap.isClosed_image_nonneg`), implying closedness of the primal objective
   image of every finite-dimensional standard-form LP over `ℝ`
   (`LinearProgramming.isClosed_primalObj_image`) and unconditional attainment of the optimal value
   whenever the LP is feasible and bounded below (`LinearProgramming.isLeast_primalObj_image`,
   `LinearProgramming.exists_isPrimalOptimal_of_bddBelow`).
3. **Orthant-augmented finitely generated cones, Berman dual-interior salience, and perturbation
   stability**: `ProperCone.orthantAugmented`, its exact Minkowski-sum and dual-interior
   characterizations (`ProperCone.coe_orthantAugmented_eq_add`,
   `ProperCone.mem_interior_innerDual_orthantAugmented_iff`), unconditional and normalized salience
   criteria (`ProperCone.isSalient_orthantAugmented_iff_exists_pos_inner`,
   `ProperCone.isSalient_orthantAugmented_iff_exists_ge_one_inner`), and open-ball / ray-shift
   perturbation stability (`ProperCone.exists_pos_forall_isSalient_orthantAugmented`,
   `ProperCone.exists_pos_forall_Icc_isSalient_orthantAugmented_sub_smul`).
4. **Phase-I LP zero-optimum characterization**: `ProperCone.IsPhaseOneFeasible`,
   `ProperCone.phaseOneOptVal`, LP attainment (`ProperCone.isLeast_phaseOneOptVal`,
   `ProperCone.exists_isPhaseOneFeasible_eq_phaseOneOptVal`), and the exact unconditional
   equivalence `ProperCone.phaseOneOptVal_eq_zero_iff`.
5. **Nontrivial planar witnesses**: salient, non-salient, and zero-generator sharpness witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PointedCone.isClosed_of_fg`, `ProperCone.ofFG`, `ProperCone.fgSpan`,
  `ProperCone.mem_fgSpan_iff`, `ProperCone.mem_innerDual_fgSpan_iff`.
- `LinearMap.isClosed_image_nonneg`, `LinearProgramming.isClosed_primalObj_image`,
  `LinearProgramming.isLeast_primalObj_image`,
  `LinearProgramming.exists_isPrimalOptimal_of_bddBelow`.
- `ProperCone.orthantAugmented`, `ProperCone.mem_orthantAugmented_iff`,
  `ProperCone.coe_orthantAugmented_eq_add`, `ProperCone.mem_innerDual_orthantAugmented_iff`,
  `ProperCone.mem_interior_innerDual_orthantAugmented_iff`,
  `ProperCone.isSalient_orthantAugmented_iff_exists_pos_inner`,
  `ProperCone.isSalient_orthantAugmented_iff_exists_ge_one_inner`,
  `ProperCone.exists_pos_forall_isSalient_orthantAugmented`,
  `ProperCone.exists_pos_forall_Icc_isSalient_orthantAugmented_sub_smul`.
- `ProperCone.IsPhaseOneFeasible`, `ProperCone.phaseOneOptVal`,
  `ProperCone.isLeast_phaseOneOptVal`,
  `ProperCone.exists_isPhaseOneFeasible_eq_phaseOneOptVal`,
  `ProperCone.phaseOneOptVal_eq_zero_iff`,
  `ProperCone.isSalient_orthantAugmented_of_phaseOneOptVal_eq_zero`,
  `ProperCone.isSalient_orthantAugmented_iff_phaseOneOptVal_eq_zero`.

## References

* Zahed Shahmoradi, Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse
  Linear Programming*, arXiv:1908.02376 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise InnerProductSpace Matrix

/-! ### Closedness and `ProperCone` promotion of finitely generated cones -/

namespace PointedCone

section ClosedFG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every finitely generated pointed cone in a finite-dimensional real normed space is closed,
via Minkowski–Weyl duality into a finite intersection of closed halfspaces. -/
theorem isClosed_of_fg {C : PointedCone ℝ E} (hC : C.FG) : IsClosed (C : Set E) := by
  obtain ⟨s, hs⟩ := hC.cone_dualFG
  rw [← hs]
  exact PointedCone.isClosed_dual fun f ↦ f.continuous_of_finiteDimensional

end ClosedFG

end PointedCone

namespace ProperCone

section OfFG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Promotes a finitely generated pointed cone `C : PointedCone ℝ E` in a finite-dimensional real
normed space to a `ProperCone ℝ E`. -/
def ofFG (C : PointedCone ℝ E) (hC : C.FG) : ProperCone ℝ E where
  toSubmodule := C
  isClosed' := PointedCone.isClosed_of_fg hC

/-- Definitional equality for `ProperCone.ofFG`. -/
lemma ofFG_def (C : PointedCone ℝ E) (hC : C.FG) :
    ofFG C hC = ⟨C, PointedCone.isClosed_of_fg hC⟩ := rfl

@[simp, grind =] lemma mem_ofFG_iff {C : PointedCone ℝ E} {hC : C.FG} {x : E} :
    x ∈ ofFG C hC ↔ x ∈ C := .rfl

@[simp] lemma coe_ofFG (C : PointedCone ℝ E) (hC : C.FG) :
    (ofFG C hC : Set E) = (C : Set E) := rfl

/-- The finitely generated proper cone spanned by a finite family `g : ι → E` in a
finite-dimensional real normed space. -/
noncomputable def fgSpan {ι : Type*} [Fintype ι] (g : ι → E) : ProperCone ℝ E :=
  ofFG (PointedCone.hull ℝ (Set.range g)) (Submodule.fg_span (Set.finite_range g))

/-- Definitional equality for `ProperCone.fgSpan`. -/
lemma fgSpan_def {ι : Type*} [Fintype ι] (g : ι → E) :
    fgSpan g = ofFG (PointedCone.hull ℝ (Set.range g)) (Submodule.fg_span (Set.finite_range g)) :=
  rfl

/-- Membership in `ProperCone.fgSpan g` means being a nonnegative linear combination of `g`. -/
@[simp, grind =] lemma mem_fgSpan_iff {ι : Type*} [Fintype ι] {g : ι → E} {z : E} :
    z ∈ fgSpan g ↔ ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j • g j = z := by
  rw [fgSpan_def, mem_ofFG_iff, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun j ↦ (c j : ℝ), fun j ↦ (c j).val_nonneg, hc⟩,
    fun ⟨lam, hlam, hsum⟩ ↦ ⟨fun j ↦ ⟨lam j, hlam j⟩, hsum⟩⟩

/-- Every generator `g j` belongs to `ProperCone.fgSpan g`. -/
theorem gen_mem_fgSpan {ι : Type*} [Fintype ι] (g : ι → E) (j : ι) : g j ∈ fgSpan g :=
  PointedCone.subset_hull (Set.mem_range_self j)

end OfFG

section FgSpanDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, `d` belongs to the inner dual of
`ProperCone.fgSpan g` if and only if `0 ≤ ⟪g j, d⟫_ℝ` for every generator `g j`. -/
theorem mem_innerDual_fgSpan_iff {ι : Type*} [Fintype ι] {g : ι → E} {d : E} :
    d ∈ ProperCone.innerDual (fgSpan g : Set E) ↔ ∀ j, 0 ≤ ⟪g j, d⟫_ℝ := by
  rw [mem_innerDual]
  refine ⟨fun hd j ↦ hd (gen_mem_fgSpan g j), fun hd z hz ↦ ?_⟩
  obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hz
  rw [sum_inner]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [real_inner_smul_left]; exact mul_nonneg (hlam j) (hd j)

end FgSpanDual

end ProperCone

/-! ### Closedness of nonnegative linear images and unconditional standard-form LP attainment -/

namespace LinearMap

section ImageNonneg
variable {n F : Type*} [Finite n] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The image of the nonnegative orthant `{x : n → ℝ | ∀ j, 0 ≤ x j}` under any linear map into a
finite-dimensional real normed space is closed. -/
theorem isClosed_image_nonneg (L : (n → ℝ) →ₗ[ℝ] F) :
    IsClosed (L '' {x : n → ℝ | ∀ j, 0 ≤ x j}) := by
  classical
  let _ := Fintype.ofFinite n
  have hEq :
      L '' {x : n → ℝ | ∀ j, 0 ≤ x j} =
        (ProperCone.fgSpan (fun j : n ↦ L (Pi.single j (1 : ℝ))) : Set F) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have hsum : ∑ j : n, x j • L (Pi.single j (1 : ℝ)) = L x := by
      simp_rw [← map_smul, ← map_sum]
      congr 1; ext k; simp [Pi.single_apply]
    rw [hsum]
  rw [hEq]
  exact (ProperCone.fgSpan (fun j : n ↦ L (Pi.single j (1 : ℝ)))).isClosed

end ImageNonneg

end LinearMap

namespace LinearProgramming

section Attainment
variable {m n : Type*} [Finite m] [Fintype n]

/-- For any finite-dimensional standard-form linear program over `ℝ`, the image of the primal
feasible set under the linear objective `c ⬝ᵥ ·` is a closed subset of `ℝ`. -/
theorem isClosed_primalObj_image (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    IsClosed ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x}) := by
  let _ := Fintype.ofFinite m
  let L : (n → ℝ) →ₗ[ℝ] (m → ℝ) × ℝ :=
    { toFun := fun x ↦ (A *ᵥ x, c ⬝ᵥ x)
      map_add' := fun x y ↦ Prod.ext (Matrix.mulVec_add A x y) (dotProduct_add c x y)
      map_smul' := fun r x ↦ Prod.ext (Matrix.mulVec_smul A r x) (dotProduct_smul r c x) }
  have hpre :
      (c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x} =
        (fun t : ℝ ↦ (b, t)) ⁻¹' (L '' {x : n → ℝ | ∀ j, 0 ≤ x j}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, isPrimalFeasible_iff,
      Prod.mk.injEq, L, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨x, ⟨hAx, hx⟩, hcx⟩ ↦ ⟨x, hx, hAx, hcx⟩,
      fun ⟨x, hx, hAx, hcx⟩ ↦ ⟨x, ⟨hAx, hx⟩, hcx⟩⟩
  rw [hpre]
  exact L.isClosed_image_nonneg.preimage (continuous_const.prodMk continuous_id)

/-- Any feasible, bounded-below standard-form linear program over `ℝ` attains its infimum primal
objective value: `sInf` is the least element of the primal objective image. -/
theorem isLeast_primalObj_image (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x})) :
    IsLeast ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x})
      (sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x})) := by
  obtain ⟨x, hx⟩ := hfeas
  exact ⟨(isClosed_primalObj_image A b c).csInf_mem ⟨c ⬝ᵥ x, x, hx, rfl⟩ hbdd,
    fun _ ht ↦ csInf_le hbdd ht⟩

/-- Every feasible, bounded-below standard-form linear program over `ℝ` has a primal optimal
solution. -/
theorem exists_isPrimalOptimal_of_bddBelow (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsPrimalFeasible A b x})) :
    ∃ x, IsPrimalOptimal A b c x := by
  have hleast := isLeast_primalObj_image A b c hfeas hbdd
  obtain ⟨x, hx, hcx⟩ := hleast.1
  dsimp only at hcx
  exact ⟨x, hx, fun x' hx' ↦ hcx.trans_le (hleast.2 ⟨x', hx', rfl⟩)⟩

end Attainment

section OptimalInf
variable {m n : Type*} [Fintype n]

/-- The objective value of any primal optimal solution of a standard-form LP over `ℝ` equals the
infimum of the primal objective image. -/
theorem IsPrimalOptimal.dotProduct_eq_sInf {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    (hx : IsPrimalOptimal A b c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' {y : n → ℝ | IsPrimalFeasible A b y}) := by
  have hleast : IsLeast ((c ⬝ᵥ ·) '' {y : n → ℝ | IsPrimalFeasible A b y}) (c ⬝ᵥ x) :=
    ⟨⟨x, hx.isPrimalFeasible, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.le_dotProduct hy⟩
  exact hleast.csInf_eq.symm

end OptimalInf

end LinearProgramming

/-! ### Orthant-augmented cones, Berman dual-interior salience, and perturbation stability -/

namespace ProperCone

section OrthantAugmented
variable {p : ℕ} {ι : Type*} [Fintype ι]

private lemma sum_smul_euclideanSpace_single (u : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin p, u i • EuclideanSpace.single i (1 : ℝ) = u := by
  ext k; simp [Pi.single_apply]

/-- The orthant-augmented finitely generated proper cone in `EuclideanSpace ℝ (Fin p)` generated
by a finite family `g : ι → EuclideanSpace ℝ (Fin p)` together with the standard coordinate unit
vectors. -/
noncomputable def orthantAugmented (g : ι → EuclideanSpace ℝ (Fin p)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin p)) :=
  fgSpan (Sum.elim g (fun i : Fin p ↦ EuclideanSpace.single i (1 : ℝ)))

/-- Definitional equality for `ProperCone.orthantAugmented`. -/
lemma orthantAugmented_def (g : ι → EuclideanSpace ℝ (Fin p)) :
    orthantAugmented g = fgSpan (Sum.elim g (fun i : Fin p ↦ EuclideanSpace.single i (1 : ℝ))) :=
  rfl

/-- Membership in `ProperCone.orthantAugmented g` decomposes into a nonnegative combination of `g`
plus a vector in `ProperCone.nonnegOrthant (Fin p)`. -/
@[simp, grind =] lemma mem_orthantAugmented_iff {g : ι → EuclideanSpace ℝ (Fin p)}
    {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ orthantAugmented g ↔
      ∃ (lam : ι → ℝ) (u : EuclideanSpace ℝ (Fin p)),
        (∀ j, 0 ≤ lam j) ∧ u ∈ nonnegOrthant (Fin p) ∧ (∑ j, lam j • g j) + u = z := by
  rw [orthantAugmented_def, mem_fgSpan_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨fun j ↦ μ (.inl j), WithLp.toLp 2 (fun i ↦ μ (.inr i)),
      fun j ↦ hμ (.inl j), fun i ↦ hμ (.inr i), ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact congrArg _ (sum_smul_euclideanSpace_single (WithLp.toLp 2 (fun i ↦ μ (.inr i)))).symm
  · rintro ⟨lam, u, hlam, hu, rfl⟩
    refine ⟨Sum.elim lam (fun i ↦ u i), Sum.rec hlam hu, ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact congrArg _ (sum_smul_euclideanSpace_single u)

/-- As sets, `ProperCone.orthantAugmented g` is the Minkowski sum of `ProperCone.fgSpan g` and
`ProperCone.nonnegOrthant (Fin p)`. -/
theorem coe_orthantAugmented_eq_add (g : ι → EuclideanSpace ℝ (Fin p)) :
    (orthantAugmented g : Set (EuclideanSpace ℝ (Fin p))) =
      (fgSpan g : Set (EuclideanSpace ℝ (Fin p))) +
        (nonnegOrthant (Fin p) : Set (EuclideanSpace ℝ (Fin p))) := by
  ext z
  simp only [SetLike.mem_coe, mem_orthantAugmented_iff, Set.mem_add, mem_fgSpan_iff]
  exact ⟨fun ⟨lam, u, hlam, hu, hz⟩ ↦ ⟨∑ j, lam j • g j, ⟨lam, hlam, rfl⟩, u, hu, hz⟩,
    fun ⟨_, ⟨lam, hlam, rfl⟩, u, hu, hz⟩ ↦ ⟨lam, u, hlam, hu, hz⟩⟩

/-- `ProperCone.fgSpan g` is contained in `ProperCone.orthantAugmented g`. -/
theorem fgSpan_le_orthantAugmented (g : ι → EuclideanSpace ℝ (Fin p)) :
    fgSpan g ≤ orthantAugmented g := fun _ hz ↦ by
  obtain ⟨lam, hlam, rfl⟩ := mem_fgSpan_iff.mp hz
  exact mem_orthantAugmented_iff.mpr ⟨lam, 0, hlam, (nonnegOrthant (Fin p)).zero_mem, add_zero _⟩

/-- `ProperCone.nonnegOrthant (Fin p)` is contained in `ProperCone.orthantAugmented g`. -/
theorem nonnegOrthant_le_orthantAugmented (g : ι → EuclideanSpace ℝ (Fin p)) :
    nonnegOrthant (Fin p) ≤ orthantAugmented g := fun u hu ↦
  mem_orthantAugmented_iff.mpr ⟨0, u, fun _ ↦ le_rfl, hu, by simp⟩

/-- Every generator `g j` belongs to `ProperCone.orthantAugmented g`. -/
theorem gen_mem_orthantAugmented (g : ι → EuclideanSpace ℝ (Fin p)) (j : ι) :
    g j ∈ orthantAugmented g :=
  fgSpan_le_orthantAugmented g (gen_mem_fgSpan g j)

/-- Inner dual characterization of `ProperCone.orthantAugmented g`: `d` lies in the inner dual if
and only if `d` is coordinatewise nonnegative and pairs nonnegatively with every `g j`. -/
theorem mem_innerDual_orthantAugmented_iff {g : ι → EuclideanSpace ℝ (Fin p)}
    {d : EuclideanSpace ℝ (Fin p)} :
    d ∈ ProperCone.innerDual (orthantAugmented g : Set (EuclideanSpace ℝ (Fin p))) ↔
      (∀ i, 0 ≤ d i) ∧ (∀ j, 0 ≤ ⟪g j, d⟫_ℝ) := by
  rw [orthantAugmented_def, mem_innerDual_fgSpan_iff, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact and_comm

/-- Unconditional dual-interior characterization of `ProperCone.orthantAugmented g`: `d` lies in
the interior of the inner dual if and only if every coordinate `d i` is strictly positive and
`0 < ⟪g j, d⟫_ℝ` for every nonzero generator `g j`. -/
theorem mem_interior_innerDual_orthantAugmented_iff {g : ι → EuclideanSpace ℝ (Fin p)}
    {d : EuclideanSpace ℝ (Fin p)} :
    d ∈ interior
        (ProperCone.innerDual (orthantAugmented g : Set (EuclideanSpace ℝ (Fin p))) :
          Set (EuclideanSpace ℝ (Fin p))) ↔
      (∀ i, 0 < d i) ∧ (∀ j, g j ≠ 0 → 0 < ⟪g j, d⟫_ℝ) := by
  rw [mem_interior_iff_forall_innerDual_pos, innerDual_innerDual]
  constructor
  · intro hd
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · have hei : EuclideanSpace.single i (1 : ℝ) ∈ orthantAugmented g :=
        nonnegOrthant_le_orthantAugmented g fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
      have hne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) h0; simp at h1
      simpa [EuclideanSpace.inner_single_right] using hd (EuclideanSpace.single i (1 : ℝ)) hei hne
    · rw [real_inner_comm]
      exact hd (g j) (gen_mem_orthantAugmented g j) hj
  · rintro ⟨hdpos, hgpos⟩ x hx hx0
    obtain ⟨lam, u, hlam, hu, rfl⟩ := mem_orthantAugmented_iff.mp hx
    rw [inner_add_right, inner_sum]
    have hterm_g : ∀ j : ι, 0 ≤ ⟪d, lam j • g j⟫_ℝ := fun j ↦ by
      rw [real_inner_smul_right, real_inner_comm]
      by_cases hj : g j = 0
      · simp [hj]
      · exact mul_nonneg (hlam j) (hgpos j hj).le
    have hsum_g : 0 ≤ ∑ j : ι, ⟪d, lam j • g j⟫_ℝ := Finset.sum_nonneg fun j _ ↦ hterm_g j
    have hu_inner : ⟪d, u⟫_ℝ = ∑ i : Fin p, u i * d i := by simp [PiLp.inner_apply]
    have hterm_u : ∀ i : Fin p, 0 ≤ u i * d i := fun i ↦ mul_nonneg (hu i) (hdpos i).le
    have hsum_u : 0 ≤ ⟪d, u⟫_ℝ := by rw [hu_inner]; exact Finset.sum_nonneg fun i _ ↦ hterm_u i
    by_cases hu0 : u = 0
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [hu0, add_zero] at hx0)
      have hlam_pos : 0 < lam j₀ :=
        lt_of_le_of_ne (hlam j₀) fun h0 ↦ hj₀ (by simp [← h0])
      have hg_ne : g j₀ ≠ 0 := fun h0 ↦ hj₀ (by simp [h0])
      have hj₀_pos : 0 < ⟪d, lam j₀ • g j₀⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_comm]; exact mul_pos hlam_pos (hgpos j₀ hg_ne)
      have hpos_g : 0 < ∑ j : ι, ⟪d, lam j • g j⟫_ℝ :=
        Finset.sum_pos' (fun j _ ↦ hterm_g j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
      linarith
    · have hex : ∃ i : Fin p, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu0 (by ext i; exact hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have hpos_u : 0 < ⟪d, u⟫_ℝ := by
        rw [hu_inner]
        exact Finset.sum_pos' (fun i _ ↦ hterm_u i)
          ⟨i₀, Finset.mem_univ i₀, mul_pos (lt_of_le_of_ne (hu i₀) (Ne.symm hi₀)) (hdpos i₀)⟩
      linarith

/-- Unconditional Berman dual-interior characterization of salience for
`ProperCone.orthantAugmented g`: the cone is salient if and only if there exists `d` with
`0 < d i` for all `i` and `0 < ⟪g j, d⟫_ℝ` for all nonzero generators `g j`. -/
theorem isSalient_orthantAugmented_iff_exists_pos_inner {g : ι → EuclideanSpace ℝ (Fin p)} :
    (orthantAugmented g).IsSalient ↔
      ∃ d : EuclideanSpace ℝ (Fin p), (∀ i, 0 < d i) ∧ (∀ j, g j ≠ 0 → 0 < ⟪g j, d⟫_ℝ) := by
  rw [← isSolid_innerDual_iff_isSalient, isSolid_iff]
  exact exists_congr fun _ ↦ mem_interior_innerDual_orthantAugmented_iff

/-- Normalized salience characterization for `ProperCone.orthantAugmented g` when all generators
are nonzero: the cone is salient if and only if there exists `d` with `1 ≤ d i` and
`1 ≤ ⟪g j, d⟫_ℝ` for all `i, j`. -/
theorem isSalient_orthantAugmented_iff_exists_ge_one_inner {g : ι → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ j, g j ≠ 0) :
    (orthantAugmented g).IsSalient ↔
      ∃ d : EuclideanSpace ℝ (Fin p), (∀ i, 1 ≤ d i) ∧ (∀ j, 1 ≤ ⟪g j, d⟫_ℝ) := by
  classical
  rw [isSalient_orthantAugmented_iff_exists_pos_inner]
  constructor
  · rintro ⟨d, hdpos, hgpos⟩
    let S : Finset ℝ :=
      insert (1 : ℝ)
        (Finset.univ.image (fun i : Fin p ↦ d i) ∪ Finset.univ.image (fun j : ι ↦ ⟪g j, d⟫_ℝ))
    have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let m : ℝ := S.min' hSne
    have hm_pos : 0 < m := by
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hm_mem
      rcases hm_mem with hm1 | ⟨i, hmi⟩ | ⟨j, hmj⟩
      · rw [hm1]; exact zero_lt_one
      · rw [← hmi]; exact hdpos i
      · rw [← hmj]; exact hgpos j (hg j)
    refine ⟨m⁻¹ • d, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hle : m ≤ d i := Finset.min'_le S (d i) (by simp [S])
      change 1 ≤ m⁻¹ * d i
      exact (le_inv_mul_iff₀ hm_pos).mpr (by simpa using hle)
    · have hle : m ≤ ⟪g j, d⟫_ℝ := Finset.min'_le S ⟪g j, d⟫_ℝ (by simp [S])
      rw [real_inner_smul_right]
      exact (le_inv_mul_iff₀ hm_pos).mpr (by simpa using hle)
  · rintro ⟨d, hd1, hg1⟩
    exact ⟨d, fun i ↦ lt_of_lt_of_le zero_lt_one (hd1 i),
      fun j _ ↦ lt_of_lt_of_le zero_lt_one (hg1 j)⟩

/-- Open-ball perturbation stability of salience for `ProperCone.orthantAugmented`: if all
generators are nonzero and `orthantAugmented g` is salient, then `orthantAugmented g'` remains
salient for all sufficiently small perturbations `g'` of `g`. -/
theorem exists_pos_forall_isSalient_orthantAugmented {g : ι → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ j, g j ≠ 0) (hsal : (orthantAugmented g).IsSalient) :
    ∃ δ > 0, ∀ g' : ι → EuclideanSpace ℝ (Fin p),
      (∀ j, ‖g' j - g j‖ < δ) → (orthantAugmented g').IsSalient := by
  obtain ⟨d, hd1, hg1⟩ := (isSalient_orthantAugmented_iff_exists_ge_one_inner hg).mp hsal
  have hden : 0 < ‖d‖ + 1 := by positivity
  refine ⟨(‖d‖ + 1)⁻¹, inv_pos.mpr hden, fun g' hpert ↦ ?_⟩
  refine isSalient_orthantAugmented_iff_exists_pos_inner.mpr
    ⟨d, fun i ↦ lt_of_lt_of_le zero_lt_one (hd1 i), fun j _ ↦ ?_⟩
  have hcs : -(‖g' j - g j‖ * ‖d‖) ≤ ⟪g' j - g j, d⟫_ℝ :=
    (abs_le.mp (abs_real_inner_le_norm (g' j - g j) d)).1
  have hsmall : ‖g' j - g j‖ * ‖d‖ < 1 := by
    have h1 : ‖g' j - g j‖ * ‖d‖ ≤ (‖d‖ + 1)⁻¹ * ‖d‖ :=
      mul_le_mul_of_nonneg_right (hpert j).le (norm_nonneg d)
    have h2 : (‖d‖ + 1)⁻¹ * ‖d‖ < (‖d‖ + 1)⁻¹ * (‖d‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one ‖d‖) (inv_pos.mpr hden)
    rw [inv_mul_cancel₀ hden.ne'] at h2
    exact lt_of_le_of_lt h1 h2
  have hdecomp : ⟪g' j, d⟫_ℝ = ⟪g j, d⟫_ℝ + ⟪g' j - g j, d⟫_ℝ := by rw [inner_sub_left]; ring
  linarith [hg1 j]

/-- Ray-shift perturbation stability of salience for `ProperCone.orthantAugmented`: shifting all
nonzero generators along any direction `-ε • v` preserves salience on a nontrivial closed interval
`[0, εBar]`. -/
theorem exists_pos_forall_Icc_isSalient_orthantAugmented_sub_smul
    {g : ι → EuclideanSpace ℝ (Fin p)} (v : EuclideanSpace ℝ (Fin p))
    (hg : ∀ j, g j ≠ 0) (hsal : (orthantAugmented g).IsSalient) :
    ∃ εBar > 0, ∀ ε ∈ Set.Icc (0 : ℝ) εBar,
      (orthantAugmented (fun j ↦ g j - ε • v)).IsSalient := by
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_forall_isSalient_orthantAugmented hg hsal
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  refine ⟨δ / (2 * (‖v‖ + 1)), div_pos hδ hden, fun ε hε ↦ hstab _ fun j ↦ ?_⟩
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.1]
  have h1 : ε * ‖v‖ ≤ δ / (2 * (‖v‖ + 1)) * ‖v‖ :=
    mul_le_mul_of_nonneg_right hε.2 (norm_nonneg v)
  have h2 : δ / (2 * (‖v‖ + 1)) * ‖v‖ < δ / (2 * (‖v‖ + 1)) * (2 * (‖v‖ + 1)) :=
    mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hδ hden)
  rw [div_mul_cancel₀ _ hden.ne'] at h2
  exact lt_of_le_of_lt h1 h2

end OrthantAugmented

/-! ### Phase-I LP zero-optimum characterization of salience -/

section PhaseOne
variable {p t : ℕ}

/-- Feasibility predicate for the Phase-I linear program testing whether `orthantAugmented g` is
salient with all generators nonzero: `(d, s, r)` satisfies `⟪g j, d⟫ - s_j + r_j = 1`,
`d_i - s_{t+i} + r_{t+i} = 1`, and coordinatewise nonnegativity `s ≥ 0`, `r ≥ 0`, `d ≥ 0`. -/
def IsPhaseOneFeasible (g : Fin t → EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin p))
    (s r : Fin (t + p) → ℝ) : Prop :=
  (∀ j : Fin t, ⟪g j, d⟫_ℝ - s (Fin.castAdd p j) + r (Fin.castAdd p j) = 1) ∧
    (∀ i : Fin p, d i - s (Fin.natAdd t i) + r (Fin.natAdd t i) = 1) ∧
    (∀ k, 0 ≤ s k) ∧ (∀ k, 0 ≤ r k) ∧ (∀ i, 0 ≤ d i)

/-- Definitional equality for `ProperCone.IsPhaseOneFeasible`. -/
lemma isPhaseOneFeasible_def (g : Fin t → EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin p))
    (s r : Fin (t + p) → ℝ) :
    IsPhaseOneFeasible g d s r =
      ((∀ j : Fin t, ⟪g j, d⟫_ℝ - s (Fin.castAdd p j) + r (Fin.castAdd p j) = 1) ∧
        (∀ i : Fin p, d i - s (Fin.natAdd t i) + r (Fin.natAdd t i) = 1) ∧
        (∀ k, 0 ≤ s k) ∧ (∀ k, 0 ≤ r k) ∧ (∀ i, 0 ≤ d i)) := rfl

@[simp, grind =] lemma isPhaseOneFeasible_iff {g : Fin t → EuclideanSpace ℝ (Fin p)}
    {d : EuclideanSpace ℝ (Fin p)} {s r : Fin (t + p) → ℝ} :
    IsPhaseOneFeasible g d s r ↔
      (∀ j : Fin t, ⟪g j, d⟫_ℝ - s (Fin.castAdd p j) + r (Fin.castAdd p j) = 1) ∧
        (∀ i : Fin p, d i - s (Fin.natAdd t i) + r (Fin.natAdd t i) = 1) ∧
        (∀ k, 0 ≤ s k) ∧ (∀ k, 0 ≤ r k) ∧ (∀ i, 0 ≤ d i) := .rfl

/-- Optimal value of the Phase-I linear program for `g : Fin t → EuclideanSpace ℝ (Fin p)`,
defined as the infimum of `∑ k, r k` over all Phase-I feasible triples `(d, s, r)`. -/
noncomputable def phaseOneOptVal (g : Fin t → EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf {z : ℝ | ∃ d s r, IsPhaseOneFeasible g d s r ∧ z = ∑ k, r k}

/-- Definitional equality for `ProperCone.phaseOneOptVal`. -/
lemma phaseOneOptVal_def (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    phaseOneOptVal g = sInf {z : ℝ | ∃ d s r, IsPhaseOneFeasible g d s r ∧ z = ∑ k, r k} := rfl

/-- The trivial triple `(0, 0, fun _ ↦ 1)` is always Phase-I feasible. -/
theorem isPhaseOneFeasible_zero_zero_one (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    IsPhaseOneFeasible g 0 0 (fun _ ↦ 1) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩

/-- The Phase-I optimal value is always nonnegative. -/
theorem phaseOneOptVal_nonneg (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    0 ≤ phaseOneOptVal g := by
  rw [phaseOneOptVal_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, h, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun k _ ↦ h.2.2.2.1 k

/-- Every Phase-I feasible triple gives an upper bound `phaseOneOptVal g ≤ ∑ k, r k`. -/
theorem phaseOneOptVal_le_sum {g : Fin t → EuclideanSpace ℝ (Fin p)}
    {d : EuclideanSpace ℝ (Fin p)} {s r : Fin (t + p) → ℝ} (h : IsPhaseOneFeasible g d s r) :
    phaseOneOptVal g ≤ ∑ k, r k := by
  rw [phaseOneOptVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, h', hz⟩ ↦ hz ▸ Finset.sum_nonneg fun k _ ↦ h'.2.2.2.1 k⟩
    ⟨d, s, r, h, rfl⟩

private def phaseOneMatrix (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin (t + p)) (Fin p ⊕ Fin (t + p) ⊕ Fin (t + p)) ℝ :=
  Matrix.of fun k v ↦
    match v with
    | .inl i' => Fin.addCases (fun j ↦ g j i') (fun i ↦ if i = i' then 1 else 0) k
    | .inr (.inl k') => if k = k' then -1 else 0
    | .inr (.inr k') => if k = k' then 1 else 0

private def phaseOneCost : Fin p ⊕ Fin (t + p) ⊕ Fin (t + p) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

private lemma phaseOneMatrix_mulVec_castAdd (g : Fin t → EuclideanSpace ℝ (Fin p))
    (x : Fin p ⊕ Fin (t + p) ⊕ Fin (t + p) → ℝ) (j : Fin t) :
    (phaseOneMatrix g *ᵥ x) (Fin.castAdd p j) =
      ⟪g j, WithLp.toLp 2 (fun i ↦ x (.inl i))⟫_ℝ -
        x (.inr (.inl (Fin.castAdd p j))) + x (.inr (.inr (Fin.castAdd p j))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, phaseOneMatrix, Matrix.of_apply,
    Fin.addCases_left, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

private lemma phaseOneMatrix_mulVec_natAdd (g : Fin t → EuclideanSpace ℝ (Fin p))
    (x : Fin p ⊕ Fin (t + p) ⊕ Fin (t + p) → ℝ) (i : Fin p) :
    (phaseOneMatrix g *ᵥ x) (Fin.natAdd t i) =
      x (.inl i) - x (.inr (.inl (Fin.natAdd t i))) + x (.inr (.inr (Fin.natAdd t i))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, phaseOneMatrix, Matrix.of_apply,
    Fin.addCases_right, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma phaseOneCost_dotProduct (x : Fin p ⊕ Fin (t + p) ⊕ Fin (t + p) → ℝ) :
    phaseOneCost (p := p) (t := t) ⬝ᵥ x = ∑ k : Fin (t + p), x (.inr (.inr k)) := by
  simp [dotProduct, Fintype.sum_sum_type, phaseOneCost]

private lemma phaseOneObjSet_eq_primalObj_image (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    {z : ℝ | ∃ d s r, IsPhaseOneFeasible g d s r ∧ z = ∑ k, r k} =
      (phaseOneCost (p := p) (t := t) ⬝ᵥ ·) ''
        {x | LinearProgramming.IsPrimalFeasible (phaseOneMatrix g) (fun _ ↦ 1) x} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, LinearProgramming.isPrimalFeasible_iff]
  constructor
  · rintro ⟨d, s, r, h, rfl⟩
    refine ⟨Sum.elim (fun i ↦ d i) (Sum.elim s r), ⟨?_, ?_⟩, ?_⟩
    · ext k
      refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
      · rw [phaseOneMatrix_mulVec_castAdd]; exact h.1 j
      · rw [phaseOneMatrix_mulVec_natAdd]; exact h.2.1 i
    · rintro (i | k | k)
      · exact h.2.2.2.2 i
      · exact h.2.2.1 k
      · exact h.2.2.2.1 k
    · rw [phaseOneCost_dotProduct]; rfl
  · rintro ⟨x, ⟨hAx, hx⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ x (.inl i)),
      fun k ↦ x (.inr (.inl k)), fun k ↦ x (.inr (.inr k)), ?_, phaseOneCost_dotProduct x⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun k ↦ hx (.inr (.inl k)),
      fun k ↦ hx (.inr (.inr k)), fun i ↦ hx (.inl i)⟩
    · have hrow := congrFun hAx (Fin.castAdd p j); rwa [phaseOneMatrix_mulVec_castAdd] at hrow
    · have hrow := congrFun hAx (Fin.natAdd t i); rwa [phaseOneMatrix_mulVec_natAdd] at hrow

/-- The Phase-I optimal value `ProperCone.phaseOneOptVal g` is the least element of the Phase-I
objective image, deduced directly from unconditional standard-form LP attainment. -/
theorem isLeast_phaseOneOptVal (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    IsLeast {z : ℝ | ∃ d s r, IsPhaseOneFeasible g d s r ∧ z = ∑ k, r k} (phaseOneOptVal g) := by
  rw [phaseOneOptVal_def, phaseOneObjSet_eq_primalObj_image]
  refine LinearProgramming.isLeast_primalObj_image (phaseOneMatrix g) (fun _ ↦ 1)
    (phaseOneCost (p := p) (t := t)) ?_ ?_
  · have hmem :
        (∑ _k : Fin (t + p), (1 : ℝ)) ∈
          {z : ℝ | ∃ d s r, IsPhaseOneFeasible g d s r ∧ z = ∑ k, r k} :=
      ⟨0, 0, fun _ ↦ 1, isPhaseOneFeasible_zero_zero_one g, rfl⟩
    rw [phaseOneObjSet_eq_primalObj_image] at hmem
    obtain ⟨x, hx, -⟩ := hmem
    exact ⟨x, hx⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ phaseOneCost (p := p) (t := t) ⬝ᵥ x
    rw [phaseOneCost_dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ hx.nonneg (.inr (.inr k))

/-- There exists a Phase-I feasible triple `(d, s, r)` attaining `ProperCone.phaseOneOptVal g`. -/
theorem exists_isPhaseOneFeasible_eq_phaseOneOptVal (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    ∃ d s r, IsPhaseOneFeasible g d s r ∧ ∑ k, r k = phaseOneOptVal g := by
  obtain ⟨d, s, r, h, hz⟩ := (isLeast_phaseOneOptVal g).1
  exact ⟨d, s, r, h, hz.symm⟩

/-- Unconditional exact zero-optimum characterization of the Phase-I LP: `phaseOneOptVal g = 0`
if and only if every generator `g j` is nonzero and `ProperCone.orthantAugmented g` is salient. -/
theorem phaseOneOptVal_eq_zero_iff (g : Fin t → EuclideanSpace ℝ (Fin p)) :
    phaseOneOptVal g = 0 ↔ (∀ j, g j ≠ 0) ∧ (orthantAugmented g).IsSalient := by
  constructor
  · intro h0
    obtain ⟨d, s, r, hfeas, hsum⟩ := exists_isPhaseOneFeasible_eq_phaseOneOptVal g
    rw [h0] at hsum
    have hr0 : ∀ k, r k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hfeas.2.2.2.1 k').mp hsum k (Finset.mem_univ k)
    have hg1 : ∀ j, 1 ≤ ⟪g j, d⟫_ℝ := fun j ↦ by
      have heq := hfeas.1 j
      rw [hr0 (Fin.castAdd p j), add_zero] at heq
      linarith [hfeas.2.2.1 (Fin.castAdd p j)]
    have hd1 : ∀ i, 1 ≤ d i := fun i ↦ by
      have heq := hfeas.2.1 i
      rw [hr0 (Fin.natAdd t i), add_zero] at heq
      linarith [hfeas.2.2.1 (Fin.natAdd t i)]
    have hg_ne : ∀ j, g j ≠ 0 := fun j hgj ↦ by
      have hge := hg1 j; rw [hgj, inner_zero_left] at hge; linarith
    exact ⟨hg_ne, (isSalient_orthantAugmented_iff_exists_ge_one_inner hg_ne).mpr ⟨d, hd1, hg1⟩⟩
  · rintro ⟨hg, hsal⟩
    obtain ⟨d, hd1, hg1⟩ := (isSalient_orthantAugmented_iff_exists_ge_one_inner hg).mp hsal
    let s : Fin (t + p) → ℝ := Fin.addCases (fun j ↦ ⟪g j, d⟫_ℝ - 1) (fun i ↦ d i - 1)
    have hfeas : IsPhaseOneFeasible g d s 0 := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, fun _ ↦ le_rfl,
        fun i ↦ le_trans zero_le_one (hd1 i)⟩
      · simp only [s, Fin.addCases_left, Pi.zero_apply, add_zero]; ring
      · simp only [s, Fin.addCases_right, Pi.zero_apply, add_zero]; ring
      · refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
        · simp only [s, Fin.addCases_left]; linarith [hg1 j]
        · simp only [s, Fin.addCases_right]; linarith [hd1 i]
    exact le_antisymm (by simpa using phaseOneOptVal_le_sum hfeas) (phaseOneOptVal_nonneg g)

/-- If the Phase-I optimal value vanishes, then `ProperCone.orthantAugmented g` is salient. -/
theorem isSalient_orthantAugmented_of_phaseOneOptVal_eq_zero
    {g : Fin t → EuclideanSpace ℝ (Fin p)} (h : phaseOneOptVal g = 0) :
    (orthantAugmented g).IsSalient :=
  ((phaseOneOptVal_eq_zero_iff g).mp h).2

/-- When every generator `g j` is nonzero, salience of `ProperCone.orthantAugmented g` is
equivalent to vanishing of `ProperCone.phaseOneOptVal g`. -/
theorem isSalient_orthantAugmented_iff_phaseOneOptVal_eq_zero
    {g : Fin t → EuclideanSpace ℝ (Fin p)} (hg : ∀ j, g j ≠ 0) :
    (orthantAugmented g).IsSalient ↔ phaseOneOptVal g = 0 := by
  rw [phaseOneOptVal_eq_zero_iff]
  exact ⟨fun h ↦ ⟨hg, h⟩, fun h ↦ h.2⟩

end PhaseOne

/-! ### Nontrivial planar witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Salient witness on `ℝ²`: `orthantAugmented ![!₂[-1, 1]]` is salient. -/
theorem isSalient_orthantAugmented_witness_fin2 :
    (orthantAugmented (![!₂[-1, 1]] : Fin 1 → EuclideanSpace ℝ (Fin 2))).IsSalient := by
  refine isSalient_orthantAugmented_iff_exists_pos_inner.mpr ⟨!₂[1, 2], fun i ↦ ?_, fun j _ ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases j
    simp only [Matrix.cons_val_zero, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, Matrix.cons_val_one]
    norm_num

/-- Salient witness on `ℝ²`: the Phase-I optimal value of `![!₂[-1, 1]]` is `0`. -/
theorem phaseOneOptVal_witness_fin2 :
    phaseOneOptVal (![!₂[-1, 1]] : Fin 1 → EuclideanSpace ℝ (Fin 2)) = 0 := by
  refine (phaseOneOptVal_eq_zero_iff _).mpr ⟨fun j h0 ↦ ?_, isSalient_orthantAugmented_witness_fin2⟩
  fin_cases j
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  norm_num at hc

/-- Non-salient witness on `ℝ²`: `orthantAugmented ![!₂[-1, 1], !₂[1, -1]]` contains a nontrivial
line and is therefore not salient. -/
theorem not_isSalient_orthantAugmented_witness_fin2 :
    ¬ (orthantAugmented
        (![!₂[-1, 1], !₂[1, -1]] : Fin 2 → EuclideanSpace ℝ (Fin 2))).IsSalient := by
  intro hsal
  have h0 : (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      orthantAugmented (![!₂[-1, 1], !₂[1, -1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    gen_mem_orthantAugmented _ 0
  have h1 : -(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      orthantAugmented (![!₂[-1, 1], !₂[1, -1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
    have heq : -(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[1, -1] := by
      ext i; fin_cases i <;> norm_num
    rw [heq]; exact gen_mem_orthantAugmented _ 1
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hsal h0 h1)
  norm_num at hc

/-- Non-salient witness on `ℝ²`: the Phase-I optimal value of `![!₂[-1, 1], !₂[1, -1]]` is strictly
positive. -/
theorem phaseOneOptVal_pos_witness_fin2 :
    0 < phaseOneOptVal (![!₂[-1, 1], !₂[1, -1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
  lt_of_le_of_ne (phaseOneOptVal_nonneg _) (Ne.symm fun h0 ↦
    not_isSalient_orthantAugmented_witness_fin2
      (isSalient_orthantAugmented_of_phaseOneOptVal_eq_zero h0))

/-- Zero-generator sharpness witness on `ℝ²`: `orthantAugmented ![0]` is salient. -/
theorem isSalient_orthantAugmented_zero_witness_fin2 :
    (orthantAugmented (![0] : Fin 1 → EuclideanSpace ℝ (Fin 2))).IsSalient := by
  refine isSalient_orthantAugmented_iff_exists_pos_inner.mpr ⟨!₂[1, 1], fun i ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases j; exact False.elim (hj rfl)

/-- Zero-generator sharpness witness on `ℝ²`: even though `orthantAugmented ![0]` is salient, its
Phase-I optimal value equals `1 ≠ 0`, showing sharpness of the nonzero-generator hypothesis. -/
theorem phaseOneOptVal_zero_witness_fin2 :
    phaseOneOptVal (![0] : Fin 1 → EuclideanSpace ℝ (Fin 2)) = 1 := by
  apply le_antisymm
  · let r : Fin (1 + 2) → ℝ := Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)
    have hfeas : IsPhaseOneFeasible (![0] : Fin 1 → EuclideanSpace ℝ (Fin 2)) !₂[1, 1] 0 r := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun k ↦ ?_, fun i ↦ ?_⟩
      · simp only [r, Fin.addCases_left, Pi.zero_apply, sub_zero]; fin_cases j; simp
      · simp only [r, Fin.addCases_right, Pi.zero_apply, sub_zero, add_zero]
        fin_cases i <;> norm_num
      · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [r]
      · fin_cases i <;> norm_num
    exact (phaseOneOptVal_le_sum hfeas).trans_eq (by rw [Fin.sum_univ_add]; simp [r])
  · obtain ⟨d, s, r, hfeas, hsum⟩ :=
      exists_isPhaseOneFeasible_eq_phaseOneOptVal (![0] : Fin 1 → EuclideanSpace ℝ (Fin 2))
    rw [← hsum]
    have h0 := hfeas.1 0
    simp only [Matrix.cons_val_zero, inner_zero_left, zero_sub] at h0
    have hr0 : 1 ≤ r (Fin.castAdd 2 0) := by linarith [hfeas.2.2.1 (Fin.castAdd 2 0)]
    exact hr0.trans (Finset.single_le_sum (fun k _ ↦ hfeas.2.2.2.1 k) (Finset.mem_univ _))

/-- Positive `Fin 2` witness for `ProperCone.IsPhaseOneFeasible`. -/
theorem exists_isPhaseOneFeasible_fin2 :
    ∃ d s r, IsPhaseOneFeasible (![!₂[-1, 1]] : Fin 1 → EuclideanSpace ℝ (Fin 2)) d s r :=
  ⟨0, 0, fun _ ↦ 1, isPhaseOneFeasible_zero_zero_one _⟩

/-- Negative `Fin 2` witness for `ProperCone.IsPhaseOneFeasible`. -/
theorem exists_not_isPhaseOneFeasible_fin2 :
    ∃ d s r, ¬ IsPhaseOneFeasible (![!₂[-1, 1]] : Fin 1 → EuclideanSpace ℝ (Fin 2)) d s r :=
  ⟨0, 0, 0, fun h ↦ by have h0 := (isPhaseOneFeasible_iff.mp h).1 0; simp at h0⟩

end PlanarWitnesses

end ProperCone
