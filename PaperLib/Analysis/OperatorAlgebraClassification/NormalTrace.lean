module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

/-!
# Orthogonal Partial-Isometry Sums and Complete Additivity of Type $\mathrm{II}_1$ Traces

This module develops two foundational tools for Popa's intertwining and Cartan conjugacy theory:
strong-operator sums of pairwise doubly-orthogonal families of partial isometries in a concrete von
Neumann algebra, and uniqueness, complete additivity, and countable subadditivity of faithful
tracial states on Type $\mathrm{II}_1$ factors.

## Main declarations

* Orthogonal partial-isometry SOT sums: `VonNeumannAlgebra.exists_sotSumPartialIsometry`,
  `VonNeumannAlgebra.sotSumPartialIsometry`, `VonNeumannAlgebra.sotSumPartialIsometry_spec`,
  `VonNeumannAlgebra.exists_sotSum_indexed_partialIsometry`,
  `VonNeumannAlgebra.projSupFamily_hasSum_of_pairwise_mul_eq_zero`,
  `VonNeumannAlgebra.isStarProjection_finset_sum_of_pairwise_mul_eq_zero`.
* Trace uniqueness and complete additivity on Type $\mathrm{II}_1$ factors:
  `VonNeumannAlgebra.dim_le_iff_murrayVonNeumannSubequiv`,
  `VonNeumannAlgebra.exists_projLe_dim_eq`, `VonNeumannAlgebra.trace_eq_dim_toReal`,
  `VonNeumannAlgebra.hasSum_trace_projSupFamily_of_pairwise_mul_eq_zero`,
  `VonNeumannAlgebra.trace_projSupFamily_le_tsum`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexOrder Topology
open TauCeti Filter

namespace VonNeumannAlgebra

/-! ### Orthogonal Partial-Isometry SOT Sums -/

section OrthogonalPartialIsometrySum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma starProjection_congr_eq {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma inner_eq_zero_of_mul_eq_zero {a b : H →L[ℂ] H} (ha : IsStarProjection a)
    (hab : a * b = 0) {x y : H} (hx : x ∈ cornerSubspace a) (hy : y ∈ cornerSubspace b) :
    ⟪x, y⟫_ℂ = 0 := by
  rw [← mem_cornerSubspace_iff.mp hx, ← mem_cornerSubspace_iff.mp hy,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ha.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hab, zero_apply, inner_zero_right]

private lemma isStarProjection_coe_val {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) : IsStarProjection (p : H →L[ℂ] H) :=
  ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩

private lemma norm_eq_of_mem_initial_local {v : H →L[ℂ] H} {x : H}
    (hx : (star v * v) x = x) : ‖v x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ⟪v x, v x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hx]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

/-- Strong-operator sum existence for a pairwise doubly-orthogonal family of partial isometries
in a concrete von Neumann algebra `M`. -/
theorem exists_sotSumPartialIsometry {M : VonNeumannAlgebra H} {S : Set M}
    (hpi : ∀ v ∈ S, IsStarPartialIsometry v)
    (horth : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0) :
    ∃ W : M, IsStarPartialIsometry W ∧
      (∀ x : H, HasSum (fun v : S ↦ v.val.val x) (W.val x)) ∧
      (∀ x : H, HasSum (fun v : S ↦ (star v.val.val * v.val.val) x) ((star W * W).val x)) ∧
      (∀ x : H, HasSum (fun v : S ↦ (v.val.val * star v.val.val) x) ((W * star W).val x)) ∧
      (∀ v : S, W * (star v.val * v.val) = v.val) ∧
      (∀ v : S, (v.val * star v.val) * W = v.val) ∧
      star W * W = projSupFamily (fun v : S ↦ star v.val * v.val) ∧
      W * star W = projSupFamily (fun v : S ↦ v.val * star v.val) := by
  classical
  let U_src (v : S) := cornerSubspace (star v.val.val * v.val.val)
  let U_rng (v : S) := cornerSubspace (v.val.val * star v.val.val)
  have hU_src : OrthogonalFamily ℂ (fun v : S ↦ U_src v) (fun v ↦ (U_src v).subtypeₗᵢ) :=
    fun v w hvw x y ↦ inner_eq_zero_of_mul_eq_zero
      (isStarProjection_coe_val (hpi v.val v.property).isStarProjection_star_mul_self)
      (congrArg Subtype.val (horth v.property w.property
          (Subtype.coe_ne_coe.mpr hvw)).1) x.property y.property
  have hU_rng : OrthogonalFamily ℂ (fun v : S ↦ U_rng v) (fun v ↦ (U_rng v).subtypeₗᵢ) :=
    fun v w hvw x y ↦ inner_eq_zero_of_mul_eq_zero
      (isStarProjection_coe_val (hpi v.val v.property).isStarProjection_mul_star_self)
      (congrArg Subtype.val (horth v.property w.property
          (Subtype.coe_ne_coe.mpr hvw)).2) x.property y.property
  have hv_rng (v : S) (x : H) : v.val.val x ∈ U_rng v := mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (congrArg Subtype.val (hpi v.val v.property).mul_star_mul_self) x
  have hv_src (v : S) (x : H) : (star v.val.val * v.val.val) x ∈ U_src v :=
    mem_cornerSubspace_iff.mpr <| DFunLike.congr_fun (congrArg Subtype.val
      (hpi v.val v.property).isStarProjection_star_mul_self.isIdempotentElem.eq) x
  have hv_norm (v : S) (x : H) : ‖v.val.val x‖ = ‖(star v.val.val * v.val.val) x‖ := by
    rw [← show v.val.val ((star v.val.val * v.val.val) x) = v.val.val x from
      DFunLike.congr_fun (congrArg Subtype.val (hpi v.val v.property).mul_star_mul_self) x]
    exact norm_eq_of_mem_initial_local (mem_cornerSubspace_iff.mp (hv_src v x))
  have hs_le (x : H) (F : Finset S) : ∑ v ∈ F, ‖v.val.val x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let q (v : S) : U_src v := ⟨(star v.val.val * v.val.val) x, hv_src v x⟩
    set A : ℝ := ∑ v ∈ F, ‖v.val.val x‖ ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsn : ‖∑ v ∈ F, (q v : H)‖ ^ 2 = A := (hU_src.norm_sum q F).trans <| Finset.sum_congr rfl
      fun v _ ↦ by
        change ‖(star v.val.val * v.val.val) x‖ ^ 2 = ‖v.val.val x‖ ^ 2; rw [hv_norm v x]
    have hin : ⟪x, ∑ v ∈ F, (q v : H)⟫_ℂ = (A : ℂ) := by
      rw [inner_sum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      change ⟪x, (star v.val.val * v.val.val) x⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
    have hcs : A ≤ ‖x‖ * ‖∑ v ∈ F, (q v : H)‖ := by
      rw [← show ‖(A : ℂ)‖ = A by rw [Complex.norm_real, Real.norm_of_nonneg hA_nn], ← hin]
      exact norm_inner_le_norm _ _
    nlinarith [(pow_le_pow_left₀ hA_nn hcs 2).trans_eq (by rw [mul_pow, hsn])]
  have hsum_v (x : H) : Summable fun v : S ↦ v.val.val x :=
    (hU_rng.summable_iff_norm_sq_summable (fun v ↦ ⟨v.val.val x, hv_rng v x⟩)).mpr
      (summable_of_sum_le (fun _ ↦ sq_nonneg _) (hs_le x))
  have hmap {A : H →L[ℂ] H} {g : S → H} {y : H} (hg : HasSum g y) :
      HasSum (fun v ↦ A (g v)) (A y) := hg.map A.toLinearMap.toAddMonoidHom A.continuous
  let W : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' v : S, v.val.val x
      map_add' := fun x y ↦ by simp_rw [map_add]; exact (hsum_v x).tsum_add (hsum_v y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, RingHom.id_apply]; exact ((hsum_v x).hasSum.const_smul c).tsum_eq }
    1 fun x ↦ by
      rw [one_mul]
      refine le_of_tendsto (hsum_v x).hasSum.norm (Eventually.of_forall fun F ↦ ?_)
      have hF : ‖∑ v ∈ F, v.val.val x‖ ^ 2 = ∑ v ∈ F, ‖v.val.val x‖ ^ 2 :=
        hU_rng.norm_sum (fun v ↦ ⟨v.val.val x, hv_rng v x⟩) F
      nlinarith [hs_le x F, norm_nonneg (∑ v ∈ F, v.val.val x), norm_nonneg x]
  let Wm : M := ⟨W, M.commutant_commutant ▸ mem_commutant_iff.mpr fun B hB ↦
    ContinuousLinearMap.ext fun x ↦ by
      change B (∑' v : S, v.val.val x) = ∑' v : S, v.val.val (B x)
      rw [← (hmap (A := B) (hsum_v x).hasSum).tsum_eq]
      exact tsum_congr fun v ↦
        (DFunLike.congr_fun (mem_commutant_iff.mp hB v.val.val v.val.property) x).symm⟩
  have hW_src_v (v : S) (x : H) : W ((star v.val.val * v.val.val) x) = v.val.val x := by
    change ∑' w : S, w.val.val ((star v.val.val * v.val.val) x) = v.val.val x
    rw [tsum_eq_single v fun w hw ↦ by
      change (w.val * (star v.val * v.val)).val x = 0
      rw [show w.val * (star v.val * v.val) = 0 by
        rw [← (hpi w.val w.property).mul_star_mul_self, mul_assoc w.val, mul_assoc w.val,
          (horth w.property v.property (Subtype.coe_ne_coe.mpr hw)).1, mul_zero]]; simp]
    exact DFunLike.congr_fun (congrArg Subtype.val (hpi v.val v.property).mul_star_mul_self) x
  have hstarW_v (v : S) (x : H) : star W (v.val.val x) = (star v.val.val * v.val.val) x := by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    let g : H →+ ℂ :=
      ⟨⟨fun z ↦ ⟪z, v.val.val x⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
    have hs1 : HasSum (fun w : S ↦ ⟪w.val.val y, v.val.val x⟫_ℂ) ⟪W y, v.val.val x⟫_ℂ :=
      (hsum_v y).hasSum.map g (continuous_id.inner continuous_const)
    have hs2 : HasSum (fun w : S ↦ ⟪w.val.val y, v.val.val x⟫_ℂ) ⟪v.val.val y, v.val.val x⟫_ℂ :=
      hasSum_single v fun w hw ↦ hU_rng hw ⟨w.val.val y, hv_rng w y⟩ ⟨v.val.val x, hv_rng v x⟩
    rw [hs1.unique hs2, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum_src (x : H) :
      HasSum (fun v : S ↦ (star v.val.val * v.val.val) x) ((star W * W) x) := by
    have h := hmap (A := star W) (hsum_v x).hasSum; simp_rw [hstarW_v] at h; exact h
  have hW_pi : IsStarPartialIsometry Wm := by
    rw [isStarPartialIsometry_iff]; apply Subtype.ext; ext x
    have hs := hmap (A := W) (hsum_src x); simp_rw [hW_src_v] at hs
    exact hs.unique (hsum_v x).hasSum
  have hW_mul_src (v : S) : Wm * (star v.val * v.val) = v.val := Subtype.ext <|
    ContinuousLinearMap.ext fun x ↦ hW_src_v v x
  have hrng_mul_W (v : S) : (v.val * star v.val) * Wm = v.val := Subtype.ext <|
    ContinuousLinearMap.ext fun x ↦ by
      have hs := hmap (A := v.val.val * star v.val.val) (hsum_v x).hasSum
      have hterm : ∀ w : S,
          (v.val.val * star v.val.val) (w.val.val x) = if w = v then v.val.val x else 0 := by
        intro w; split_ifs with h
        · subst h
          exact DFunLike.congr_fun (congrArg Subtype.val (hpi w.val w.property).mul_star_mul_self) x
        · change ((v.val * star v.val) * w.val).val x = 0
          rw [show (v.val * star v.val) * w.val = 0 by
            rw [← (hpi w.val w.property).mul_star_mul_self,
              ← mul_assoc (v.val * star v.val) (w.val * star w.val),
              (horth v.property w.property (Subtype.coe_ne_coe.mpr (Ne.symm h))).2, zero_mul]]
          simp
      have hsingle : HasSum (fun w : S ↦ (v.val.val * star v.val.val) (w.val.val x))
          (v.val.val x) := by
        simpa [hterm] using hasSum_ite_eq v (v.val.val x)
      exact hs.unique hsingle
  have hstar_mul_rng (v : S) : (star v.val * v.val) * star v.val = star v.val := by
    have h := congrArg star (hpi v.val v.property).mul_star_mul_self
    simpa [star_mul, mul_assoc] using h
  have hstarW_apply (x : H) : HasSum (fun v : S ↦ (star v.val.val) x) ((star W) x) := by
    have hsum_star : Summable fun v : S ↦ (star v.val.val) x := by
      refine (hU_src.summable_iff_norm_sq_summable (fun v ↦ ⟨(star v.val.val) x, ?_⟩)).mpr ?_
      · exact mem_cornerSubspace_iff.mpr <|
          DFunLike.congr_fun (congrArg Subtype.val (hstar_mul_rng v)) x
      · refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
        have hv_norm_s (v : S) : ‖(star v.val.val) x‖ = ‖(v.val.val * star v.val.val) x‖ := by
          have h1 : (star v.val.val) ((v.val.val * star v.val.val) x) = (star v.val.val) x := by
            have := congrArg star (hpi v.val v.property).mul_star_mul_self
            simp only [star_mul, star_star, mul_assoc] at this
            exact DFunLike.congr_fun (congrArg Subtype.val this) x
          rw [← h1]
          have hmem : (star (star v.val.val) * star v.val.val) ((v.val.val * star v.val.val) x) =
              (v.val.val * star v.val.val) x := by
            rw [star_star]
            exact DFunLike.congr_fun (congrArg Subtype.val
              (hpi v.val v.property).isStarProjection_mul_star_self.isIdempotentElem.eq) x
          exact norm_eq_of_mem_initial_local hmem
        let r (v : S) : U_rng v := ⟨(v.val.val * star v.val.val) x, mem_cornerSubspace_iff.mpr <|
          DFunLike.congr_fun (congrArg Subtype.val
            (hpi v.val v.property).isStarProjection_mul_star_self.isIdempotentElem.eq) x⟩
        set A : ℝ := ∑ v ∈ F, ‖(star v.val.val) x‖ ^ 2
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsn : ‖∑ v ∈ F, (r v : H)‖ ^ 2 = A := (hU_rng.norm_sum r F).trans <|
          Finset.sum_congr rfl fun v _ ↦ by
            change ‖(v.val.val * star v.val.val) x‖ ^ 2 = ‖(star v.val.val) x‖ ^ 2
            rw [hv_norm_s v]
        have hin : ⟪x, ∑ v ∈ F, (r v : H)⟫_ℂ = (A : ℂ) := by
          rw [inner_sum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          have h1 : ⟪x, (v.val.val * star v.val.val) x⟫_ℂ =
              ⟪(star v.val.val) x, (star v.val.val) x⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint]
          rw [h1, inner_self_eq_norm_sq_to_K]; simp
        have hcs : A ≤ ‖x‖ * ‖∑ v ∈ F, (r v : H)‖ := by
          rw [← show ‖(A : ℂ)‖ = A by rw [Complex.norm_real, Real.norm_of_nonneg hA_nn], ← hin]
          exact norm_inner_le_norm _ _
        change A ≤ ‖x‖ ^ 2
        nlinarith [(pow_le_pow_left₀ hA_nn hcs 2).trans_eq (by rw [mul_pow, hsn])]
    have heq : ∑' v : S, (star v.val.val) x = (star W) x := by
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      let g : H →+ ℂ := ⟨⟨fun z ↦ ⟪y, z⟫_ℂ, inner_zero_right _⟩, fun _ _ ↦ inner_add_right _ _ _⟩
      have hs1 :
          HasSum (fun v : S ↦ ⟪y, (star v.val.val) x⟫_ℂ) ⟪y, ∑' v : S, (star v.val.val) x⟫_ℂ :=
        hsum_star.hasSum.map g (continuous_const.inner continuous_id)
      let g2 : H →+ ℂ := ⟨⟨fun z ↦ ⟪z, x⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
      have hs2 : HasSum (fun v : S ↦ ⟪v.val.val y, x⟫_ℂ) ⟪W y, x⟫_ℂ :=
        (hsum_v y).hasSum.map g2 (continuous_id.inner continuous_const)
      have hs2' : HasSum (fun v : S ↦ ⟪y, (star v.val.val) x⟫_ℂ) ⟪W y, x⟫_ℂ := by
        convert hs2 using 1; ext v
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact hs1.unique hs2'
    exact heq ▸ hsum_star.hasSum
  have hsum_rng (x : H) :
      HasSum (fun v : S ↦ (v.val.val * star v.val.val) x) ((W * star W) x) := by
    have h := hmap (A := W) (hstarW_apply x)
    have hterm (v : S) : W ((star v.val.val) x) = (v.val.val * star v.val.val) x := by
      have h1 : (star v.val.val * v.val.val) ((star v.val.val) x) = (star v.val.val) x :=
        DFunLike.congr_fun (congrArg Subtype.val (hstar_mul_rng v)) x
      rw [← h1, hW_src_v v, mul_apply_eq_comp]
    simpa [hterm] using h
  have hproj_sup_eq {P : M} (hP : IsStarProjection P) {q : S → M}
      (hq : ∀ v : S, IsStarProjection (q v))
      (hsum : ∀ x : H, HasSum (fun v : S ↦ (q v).val x) (P.val x))
      (hPq : ∀ v : S, P * q v = q v) : P = projSupFamily q := by
    apply Subtype.ext; rw [projSupFamily_def]
    obtain ⟨_, hP_eq⟩ :=
      isStarProjection_iff_eq_starProjection_range.mp (isStarProjection_coe_val hP)
    rw [hP_eq]
    have hcl_P : IsClosed ((P : H →L[ℂ] H).range : Set H) :=
      ContinuousLinearMap.IsIdempotentElem.isClosed_range
        (isStarProjection_coe_val hP).isIdempotentElem
    have hsub : (P : H →L[ℂ] H).range =
        (⨆ v : S, ((q v : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine mem_closure_of_tendsto (hsum x) (Eventually.of_forall fun F ↦ ?_)
        refine Submodule.sum_mem _ fun v _ ↦ Submodule.mem_iSup_of_mem v ?_
        exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      · refine Submodule.topologicalClosure_minimal _ (iSup_le fun v ↦
          Submodule.topologicalClosure_minimal _ ?_ hcl_P) hcl_P
        rintro _ ⟨x, rfl⟩
        exact ⟨(q v).val x, DFunLike.congr_fun (congrArg Subtype.val (hPq v)) x⟩
    exact starProjection_congr_eq hsub
  have hsrc_eq : star Wm * Wm = projSupFamily (fun v : S ↦ star v.val * v.val) :=
    hproj_sup_eq hW_pi.isStarProjection_star_mul_self
      (fun v ↦ (hpi v.val v.property).isStarProjection_star_mul_self) hsum_src fun v ↦ by
        rw [mul_assoc, hW_mul_src v]
        exact Subtype.ext (ContinuousLinearMap.ext fun x ↦ hstarW_v v x)
  have hrng_eq : Wm * star Wm = projSupFamily (fun v : S ↦ v.val * star v.val) :=
    hproj_sup_eq hW_pi.isStarProjection_mul_star_self
      (fun v ↦ (hpi v.val v.property).isStarProjection_mul_star_self) hsum_rng fun v ↦ by
        have h1 := congrArg star (hrng_mul_W v)
        simp only [star_mul,
          (hpi v.val v.property).isStarProjection_mul_star_self.isSelfAdjoint.star_eq] at h1
        apply Subtype.ext; ext x
        change W ((star W * (v.val.val * star v.val.val)) x) = (v.val.val * star v.val.val) x
        have hsw : (star W * (v.val.val * star v.val.val)) x = (star v.val.val) x :=
          DFunLike.congr_fun (congrArg Subtype.val h1) x
        rw [hsw]
        have h2 : (star v.val.val * v.val.val) ((star v.val.val) x) = (star v.val.val) x :=
          DFunLike.congr_fun (congrArg Subtype.val (hstar_mul_rng v)) x
        rw [← h2, hW_src_v v, mul_apply_eq_comp]
  exact ⟨Wm, hW_pi, fun x ↦ (hsum_v x).hasSum, hsum_src, hsum_rng, hW_mul_src, hrng_mul_W,
    hsrc_eq, hrng_eq⟩

/-- Strong-operator sum of a pairwise doubly-orthogonal family of partial isometries in `M`. -/
noncomputable def sotSumPartialIsometry {M : VonNeumannAlgebra H} {S : Set M}
    (hpi : ∀ v ∈ S, IsStarPartialIsometry v)
    (horth : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0) : M :=
  (exists_sotSumPartialIsometry hpi horth).choose

/-- Specification of `sotSumPartialIsometry`: the strong-operator sum `W` is a partial isometry
whose action, source projection, and range projection are the strong-operator sums (and projection
suprema) of those of `S`, and which restricts to each `v ∈ S` on its initial and final spaces. -/
lemma sotSumPartialIsometry_spec {M : VonNeumannAlgebra H} {S : Set M}
    (hpi : ∀ v ∈ S, IsStarPartialIsometry v)
    (horth : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0) :
    let W := sotSumPartialIsometry hpi horth
    IsStarPartialIsometry W ∧
      (∀ x : H, HasSum (fun v : S ↦ v.val.val x) (W.val x)) ∧
      (∀ x : H, HasSum (fun v : S ↦ (star v.val.val * v.val.val) x) ((star W * W).val x)) ∧
      (∀ x : H, HasSum (fun v : S ↦ (v.val.val * star v.val.val) x) ((W * star W).val x)) ∧
      (∀ v : S, W * (star v.val * v.val) = v.val) ∧
      (∀ v : S, (v.val * star v.val) * W = v.val) ∧
      star W * W = projSupFamily (fun v : S ↦ star v.val * v.val) ∧
      W * star W = projSupFamily (fun v : S ↦ v.val * star v.val) :=
  (exists_sotSumPartialIsometry hpi horth).choose_spec

/-- Strong-operator sum of an indexed pairwise doubly-orthogonal family of partial isometries in
`M` (allowing zero terms). -/
theorem exists_sotSum_indexed_partialIsometry {ι : Type*} {M : VonNeumannAlgebra H} (v : ι → M)
    (hpi : ∀ i, IsStarPartialIsometry (v i))
    (horth : ∀ i j, i ≠ j →
      (star (v i) * v i) * (star (v j) * v j) = 0 ∧
        (v i * star (v i)) * (v j * star (v j)) = 0) :
    ∃ W : M, IsStarPartialIsometry W ∧
      (∀ x : H, HasSum (fun i ↦ (v i).val x) (W.val x)) ∧
      star W * W = projSupFamily (fun i ↦ star (v i) * v i) ∧
      W * star W = projSupFamily (fun i ↦ v i * star (v i)) := by
  let S : Set M := {w | ∃ i, v i = w ∧ w ≠ 0}
  have hpiS : ∀ w ∈ S, IsStarPartialIsometry w := by rintro _ ⟨i, rfl, -⟩; exact hpi i
  have horthS : S.Pairwise fun w₁ w₂ ↦
      (star w₁ * w₁) * (star w₂ * w₂) = 0 ∧ (w₁ * star w₁) * (w₂ * star w₂) = 0 := by
    rintro _ ⟨i, rfl, -⟩ _ ⟨j, rfl, -⟩ hne
    exact horth i j fun hij ↦ hne (congrArg v hij)
  let W := sotSumPartialIsometry hpiS horthS
  obtain ⟨hWpi, hWsum, _, _, _, _, hsrc, hrng⟩ := sotSumPartialIsometry_spec hpiS horthS
  have hinj : ∀ i j, v i ≠ 0 → v i = v j → i = j := by
    intro i j hi hij
    by_contra hne
    have h0 := (horth i j hne).1
    rw [← hij, (hpi i).isStarProjection_star_mul_self.isIdempotentElem.eq] at h0
    exact hi (star_mul_self_eq_zero.mp h0)
  have hsum_idx (x : H) : HasSum (fun i ↦ (v i).val x) (W.val x) := by
    let e : {i // v i ≠ 0} ≃ S :=
      { toFun := fun i ↦ ⟨v i.val, i.val, rfl, i.property⟩
        invFun := fun w ↦ ⟨w.property.choose, w.property.choose_spec.1.symm ▸
            w.property.choose_spec.2⟩
        left_inv := fun i ↦ Subtype.ext <| by
          have hex : ∃ k, v k = v i.val ∧ v i.val ≠ 0 := ⟨i.val, rfl, i.property⟩
          exact hinj hex.choose i.val (hex.choose_spec.1.symm ▸ hex.choose_spec.2) hex.choose_spec.1
        right_inv := fun w ↦ Subtype.ext w.property.choose_spec.1 }
    have h1 : HasSum (fun i : {i // v i ≠ 0} ↦ (v i.val).val x) (W.val x) :=
      e.hasSum_iff.mpr (hWsum x)
    rw [← hasSum_subtype_iff_of_support_subset (s := {i | v i ≠ 0})
      (fun i hi ↦ by
        simp only [Function.mem_support, ne_eq] at hi
        exact fun h0 ↦ hi (by simp [h0]))]
    exact h1
  have hsup_eq (f : M → M) (hf0 : f 0 = 0) :
      projSupFamily (fun w : S ↦ f w.val) = projSupFamily (fun i ↦ f (v i)) := by
    apply Subtype.ext; rw [projSupFamily_def, projSupFamily_def]
    refine starProjection_congr_eq ?_
    congr 1; refine le_antisymm (iSup_le fun w ↦ ?_) (iSup_le fun i ↦ ?_)
    · obtain ⟨i, hi, -⟩ := w.property
      exact hi ▸ le_iSup (fun j ↦ ((f (v j) : M) : H →L[ℂ] H).range.topologicalClosure) i
    · by_cases hi : v i = 0
      · simp [hi, hf0]
      · exact le_iSup (fun w : S ↦ ((f w.val : M) : H →L[ℂ] H).range.topologicalClosure)
          ⟨v i, i, rfl, hi⟩
  exact ⟨W, hWpi, hsum_idx,
    hsrc.trans (hsup_eq (fun w ↦ star w * w) (by simp)),
    hrng.trans (hsup_eq (fun w ↦ w * star w) (by simp))⟩

/-- For pairwise orthogonal projections `p : ι → M`, `(projSupFamily p).1 x` is the Hilbert-space
sum `∑' i, (p i).1 x`. -/
theorem projSupFamily_hasSum_of_pairwise_mul_eq_zero {ι : Type*} {M : VonNeumannAlgebra H}
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (x : H) : HasSum (fun i ↦ (p i).val x) ((projSupFamily p).val x) := by
  have hpi : ∀ i, IsStarPartialIsometry (p i) := fun i ↦ (hp i).isStarPartialIsometry
  have horth' : ∀ i j, i ≠ j →
      (star (p i) * p i) * (star (p j) * p j) = 0 ∧
        (p i * star (p i)) * (p j * star (p j)) = 0 :=
    fun i j hij ↦ by
      simp only [(hp i).isSelfAdjoint.star_eq, (hp j).isSelfAdjoint.star_eq,
        (hp i).isIdempotentElem.eq, (hp j).isIdempotentElem.eq]
      exact ⟨horth i j hij, horth i j hij⟩
  obtain ⟨W, _, hsum, hsrc, _⟩ := exists_sotSum_indexed_partialIsometry p hpi horth'
  have hself : star W = W := by
    apply Subtype.ext; refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    let g1 : H →+ ℂ := ⟨⟨fun w ↦ ⟪w, z⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
    let g2 : H →+ ℂ := ⟨⟨fun w ↦ ⟪u, w⟫_ℂ, inner_zero_right _⟩, fun _ _ ↦ inner_add_right _ _ _⟩
    have hs1 : HasSum (fun i ↦ ⟪(p i).val u, z⟫_ℂ) ⟪W.val u, z⟫_ℂ :=
      (hsum u).map g1 (continuous_id.inner continuous_const)
    have hs2 : HasSum (fun i ↦ ⟪u, (p i).val z⟫_ℂ) ⟪u, W.val z⟫_ℂ :=
      (hsum z).map g2 (continuous_const.inner continuous_id)
    have heq : (fun i ↦ ⟪(p i).val u, z⟫_ℂ) = (fun i ↦ ⟪u, (p i).val z⟫_ℂ) := by
      ext i; rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (isStarProjection_coe_val (hp i)).isSelfAdjoint.star_eq]
    rw [heq] at hs1; exact hs1.unique hs2
  have hidem : W * W = W := by
    apply Subtype.ext; ext z
    have h1' : HasSum (fun i ↦ W.val ((p i).val z)) (W.val (W.val z)) :=
      (hsum z).map W.val.toLinearMap.toAddMonoidHom W.val.continuous
    have hterm (i : ι) : W.val ((p i).val z) = (p i).val z := by
      have h1 := (hsum ((p i).val z)).unique (hasSum_single i fun j hj ↦ by
        change (p j * p i).val z = 0; rw [horth j i hj]; simp)
      have h2 : (p i).val ((p i).val z) = (p i).val z :=
        DFunLike.congr_fun (congrArg Subtype.val (hp i).isIdempotentElem.eq) z
      exact h1.trans h2
    simp_rw [hterm] at h1'; exact h1'.unique (hsum z)
  have hWq : W = projSupFamily p := by
    have hWsa : W = star W * W := by rw [hself, hidem]
    rw [hWsa, hsrc]
    congr 1; ext i; rw [(hp i).isSelfAdjoint.star_eq, (hp i).isIdempotentElem.eq]
  exact hWq ▸ hsum x

/-- Finite sum of pairwise orthogonal projections is a projection bounded by `projSupFamily`. -/
lemma isStarProjection_finset_sum_of_pairwise_mul_eq_zero {ι : Type*} {M : VonNeumannAlgebra H}
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (F : Finset ι) :
    IsStarProjection (∑ i ∈ F, p i) ∧ StarProjection.ProjLe (∑ i ∈ F, p i) (projSupFamily p) := by
  have hsp : IsStarProjection (∑ i ∈ F, p i) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hp i).isIdempotentElem.eq
      · intro j _ hji; exact horth i j (Ne.symm hji)
      · intro hi'; exact absurd hi hi'
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hp i).isSelfAdjoint.star_eq
  refine ⟨hsp, ?_⟩
  rw [StarProjection.projLe_iff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : StarProjection.ProjLe (p i) (projSupFamily p) := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext; rw [MulMemClass.coe_mul, projSupFamily_def]
    obtain ⟨_, hpi_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp
      (isStarProjection_coe_val (hp i))
    rw [hpi_eq]
    exact ((Submodule.projLe_starProjection_iff).mpr
      ((Submodule.le_topologicalClosure _).trans
        ((le_iSup (fun j ↦ ((p j : M) : H →L[ℂ] H).range.topologicalClosure) i).trans
          (Submodule.le_topologicalClosure _)))).mul_eq
  exact hle.mul_eq

end OrthogonalPartialIsometrySum

/-! ### Uniqueness and Complete Additivity of the Trace on a Type II₁ Factor -/

section TypeII1Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive linear functional evaluates on any star projection to a nonnegative real number. -/
lemma positiveLinearMap_map_proj_nonneg_im_zero {M : VonNeumannAlgebra H}
    (τ : M →ₚ[ℂ] ℂ) {p : M} (hp : IsStarProjection p) :
    0 ≤ (τ p).re ∧ (τ p).im = 0 := by
  have h0 : 0 ≤ τ p := τ.map_nonneg hp.nonneg
  exact ⟨(Complex.le_def.mp h0).1, (Complex.le_def.mp h0).2.symm⟩

/-- A tracial state takes equal values on Murray–von Neumann equivalent projections. -/
lemma positiveLinearMap_re_eq_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : M}
    (h : StarProjection.MurrayVonNeumannEquiv p q) : τ p = τ q := by
  obtain ⟨v, rfl, rfl⟩ := h; exact hτ.map_mul_comm (star v) v

/-- A positive linear functional has monotone real part with respect to projection order `p ≤ q`. -/
lemma positiveLinearMap_re_le_of_projLe {M : VonNeumannAlgebra H}
    (τ : M →ₚ[ℂ] ℂ) {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hle : StarProjection.ProjLe p q) : (τ p).re ≤ (τ q).re := by
  have hsub : 0 ≤ τ (q - p) := τ.map_nonneg (hle.isStarProjection_sub hp hq).nonneg
  rw [map_sub] at hsub
  have hre : 0 ≤ (τ q - τ p).re := (Complex.le_def.mp hsub).1
  rw [Complex.sub_re] at hre; linarith

/-- A tracial state has monotone real part under Murray–von Neumann subequivalence `p ≾_M q`. -/
lemma positiveLinearMap_re_le_of_murrayVonNeumannSubequiv {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : M} (hq : IsStarProjection q)
    (hle : StarProjection.MurrayVonNeumannSubequiv p q) :
    (τ p).re ≤ (τ q).re := by
  obtain ⟨r, hr, hrq, hpr⟩ := hle
  rw [positiveLinearMap_re_eq_of_murrayVonNeumannEquiv hτ hpr]
  exact positiveLinearMap_re_le_of_projLe τ hr hq hrq

/-- On a Type $\mathrm{II}_1$ factor `(M, D)`, every projection has `D p ≤ 1`. -/
lemma dim_le_one_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {p : M} (hp : IsStarProjection p) : D p ≤ 1 := by
  have hmem : D p ∈ StarProjection.dimensionRange M D := ⟨p, hp, rfl⟩
  rw [hTM.2.2.2] at hmem
  exact StarProjection.mem_typeII1Range_iff.mp hmem

/-- On a Type $\mathrm{II}_1$ factor `(M, D)`, the identity projection satisfies `D 1 = 1`. -/
lemma dim_one_eq_one_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) : D 1 = 1 := by
  have hle : D 1 ≤ 1 := dim_le_one_of_isTypeII1Factor hTM (IsStarProjection.one M)
  have h1mem : (1 : ℝ≥0∞) ∈ StarProjection.dimensionRange M D := by
    rw [hTM.2.2.2]; exact StarProjection.mem_typeII1Range_iff.mpr le_rfl
  obtain ⟨p, hp, hp1⟩ := StarProjection.mem_dimensionRange_iff.mp h1mem
  have hD := hTM.2.2.1
  have hadd := hD.map_add_of_mul_eq_zero hp hp.one_sub (by
    rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self])
  rw [add_sub_cancel, hp1] at hadd
  exact le_antisymm hle (hadd ▸ le_self_add)

/-- On a Type $\mathrm{II}_1$ factor `(M, D)`, projections `p ≤ q` satisfy
`D (q - p) + D p = D q`. -/
lemma dim_sub_of_projLe_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hle : StarProjection.ProjLe p q) :
    D (q - p) + D p = D q := by
  have hD := hTM.2.2.1
  have hqp := hle.isStarProjection_sub hp hq
  have horth : (q - p) * p = 0 := by
    rw [sub_mul, hle.mul_eq_right hp hq, hp.isIdempotentElem.eq, sub_self]
  rw [← hD.map_add_of_mul_eq_zero hqp hp horth, sub_add_cancel]

/-- On a Type $\mathrm{II}_1$ factor `(M, D)`, `D p ≤ D q` iff `p ≾_M q`. -/
theorem dim_le_iff_murrayVonNeumannSubequiv {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : D p ≤ D q ↔ StarProjection.MurrayVonNeumannSubequiv p q := by
  have hD := hTM.2.2.1
  constructor
  · intro hle
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hTM.1 hp hq with h | h
    · exact h
    · obtain ⟨r, hr, hrp, hqr⟩ := h
      have hDr : D r = D q := (hD.congr_of_murrayVonNeumannEquiv hq hr hqr).symm
      have hadd := dim_sub_of_projLe_of_isTypeII1Factor hTM hr hp hrp
      have hfin : D r ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (dim_le_one_of_isTypeII1Factor hTM hr)
      have hzero : D (p - r) = 0 := by
        have h1 : D (p - r) + D r ≤ 0 + D r := by rw [zero_add, hadd, hDr]; exact hle
        exact le_antisymm (ENNReal.le_of_add_le_add_right hfin h1) zero_le
      have hpr0 : p - r = 0 := (hD.eq_zero_iff (hrp.isStarProjection_sub hr hp)).mp hzero
      have hpeq : p = r := sub_eq_zero.mp hpr0
      exact ⟨q, hq, StarProjection.projLe_refl hq, hpeq ▸ hqr.symm⟩
  · rintro ⟨r, hr, hrq, hpr⟩
    rw [hD.congr_of_murrayVonNeumannEquiv hp hr hpr,
      ← dim_sub_of_projLe_of_isTypeII1Factor hTM hr hq hrq]
    exact le_add_self

/-- On a Type $\mathrm{II}_1$ factor `(M, D)`, every projection `p` admits subprojections of every
dimension `r ≤ D p`. -/
theorem exists_projLe_dim_eq {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {p : M} (hp : IsStarProjection p) {r : ℝ≥0∞}
    (hr : r ≤ D p) : ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ D q = r := by
  have hr1 : r ∈ StarProjection.dimensionRange M D := by
    rw [hTM.2.2.2]
    exact StarProjection.mem_typeII1Range_iff.mpr
      (hr.trans (dim_le_one_of_isTypeII1Factor hTM hp))
  obtain ⟨q₀, hq₀, hDq₀⟩ := StarProjection.mem_dimensionRange_iff.mp hr1
  obtain ⟨q, hq, hqp, heq⟩ :=
    (dim_le_iff_murrayVonNeumannSubequiv hTM hq₀ hp).mp (hDq₀.symm ▸ hr)
  exact ⟨q, hq, hqp, (hTM.2.2.1.congr_of_murrayVonNeumannEquiv hq₀ hq heq).symm.trans hDq₀⟩

private lemma dim_finset_sum_of_pairwise_mul_eq_zero {ι : Type*} {M : VonNeumannAlgebra H}
    {D : M → ℝ≥0∞} (hD : StarProjection.IsDimensionFunction D) (e : ι → M)
    (he : ∀ i, IsStarProjection (e i)) (horth : ∀ i j, i ≠ j → e i * e j = 0) (F : Finset ι) :
    D (∑ i ∈ F, e i) = ∑ i ∈ F, D (e i) := by
  induction F using Finset.cons_induction with
  | empty => simp [hD.apply_zero]
  | cons a s ha ihF =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ihF]
    refine hD.map_add_of_mul_eq_zero (he a)
      (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth s).1 ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj ↦ horth a j (ne_of_mem_of_not_mem hj ha).symm

/-- Partition of `1` into `n` mutually orthogonal projections of dimension `1 / n`. -/
private lemma exists_partition_one_dim_inv {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) (n : ℕ) (hn : 0 < n) :
    ∃ e : Fin n → M, (∀ i, IsStarProjection (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, D (e i) = (n : ℝ≥0∞)⁻¹) ∧
      ∑ i : Fin n, e i = 1 := by
  have haux : ∀ k : ℕ, k ≤ n →
      ∃ e : Fin k → M, (∀ i, IsStarProjection (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, D (e i) = (n : ℝ≥0∞)⁻¹) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨e, he, horth, hDe⟩ := ih (Nat.le_of_succ_le hk)
      have hspS : IsStarProjection (∑ i : Fin k, e i) :=
        (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
      have hDS : D (∑ i : Fin k, e i) = (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
        rw [dim_finset_sum_of_pairwise_mul_eq_zero hTM.2.2.1 e he horth Finset.univ]; simp [hDe]
      let rem : M := 1 - ∑ i : Fin k, e i
      have hrem : IsStarProjection rem := hspS.one_sub
      have hDrem_add : D rem + (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 := by
        rw [← hDS, ← dim_one_eq_one_of_isTypeII1Factor hTM]
        exact dim_sub_of_projLe_of_isTypeII1Factor hTM hspS (IsStarProjection.one M)
          (by rw [StarProjection.projLe_iff, mul_one])
      have hinv_le : (n : ℝ≥0∞)⁻¹ ≤ D rem := by
        have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
        have hk1 : ((k + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1 := by
          rw [mul_comm, ← ENNReal.div_eq_inv_mul,
            ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hnT), one_mul]
          exact_mod_cast hk
        have hsum_le : (n : ℝ≥0∞)⁻¹ + (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤
            D rem + (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
          rw [hDrem_add]
          calc (n : ℝ≥0∞)⁻¹ + (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹
              = (1 + (k : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by ring
            _ = ((k + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by push_cast; ring
            _ ≤ 1 := hk1
        have hfin : (k : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (ENNReal.inv_ne_top.mpr hn0)
        exact ENNReal.le_of_add_le_add_right hfin hsum_le
      obtain ⟨q, hq, hqrem, hDq⟩ := exists_projLe_dim_eq hTM hrem hinv_le
      have hq_orth (i : Fin k) : q * e i = 0 := by
        have h1 : q * (∑ j : Fin k, e j) = 0 := by
          have hmul := hqrem.mul_eq
          change q * (1 - ∑ j : Fin k, e j) = q at hmul
          rw [mul_sub, mul_one, sub_eq_self] at hmul
          exact hmul
        have h2 : (∑ j : Fin k, e j) * e i = e i := by
          rw [Finset.sum_mul, Finset.sum_eq_single i]
          · exact (he i).isIdempotentElem.eq
          · intro j _ hji; exact horth j i hji
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [← h2, ← mul_assoc, h1, zero_mul]
      refine ⟨Fin.snoc e q,
        fun i ↦ Fin.lastCases (by simpa using hq) (fun j ↦ by simpa using he j) i,
        ?_, fun i ↦ Fin.lastCases (by simpa using hDq) (fun j ↦ by simpa using hDe j) i⟩
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        simpa [Fin.snoc_last, Fin.snoc_castSucc] using hq_orth j'
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h' ↦ ?_) j
        · simpa [Fin.snoc_last, Fin.snoc_castSucc] using
            StarProjection.mul_eq_zero_symm_of_isStarProjection hq (he i') (hq_orth i')
        · simpa [Fin.snoc_castSucc] using horth i' j' (fun h ↦ h' (congrArg Fin.castSucc h))
  obtain ⟨e, he, horth, hDe⟩ := haux n le_rfl
  refine ⟨e, he, horth, hDe, ?_⟩
  have hspS := (isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth Finset.univ).1
  have hDS1 : D (∑ i : Fin n, e i) = 1 := by
    rw [dim_finset_sum_of_pairwise_mul_eq_zero hTM.2.2.1 e he horth Finset.univ]
    simp [hDe, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]
  have hadd := dim_sub_of_projLe_of_isTypeII1Factor hTM hspS (IsStarProjection.one M)
    (by rw [StarProjection.projLe_iff, mul_one])
  rw [hDS1, dim_one_eq_one_of_isTypeII1Factor hTM] at hadd
  have hzero : D (1 - ∑ i : Fin n, e i) = 0 :=
    le_antisymm (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top (by rw [zero_add, hadd]))
      zero_le
  exact (sub_eq_zero.mp ((hTM.2.2.1.eq_zero_iff hspS.one_sub).mp hzero)).symm

/-- **Uniqueness of the trace on projections:** on a Type $\mathrm{II}_1$ factor `(M, D)`, every
tracial state `τ` satisfies `τ p = ((D p).toReal : ℂ)` for all projections `p ∈ M`. -/
theorem trace_eq_dim_toReal {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {p : M} (hp : IsStarProjection p) : τ p = ((D p).toReal : ℂ) := by
  have him : (τ p).im = 0 := (positiveLinearMap_map_proj_nonneg_im_zero τ hp).2
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    set m : ℕ := n + 1
    obtain ⟨e, he, horth, hDe, hsum1⟩ := exists_partition_one_dim_inv hTM m hn_pos
    have hτe : ∀ i : Fin m, (τ (e i)).re = (m : ℝ)⁻¹ := by
      have heq_all : ∀ i j : Fin m, τ (e i) = τ (e j) := fun i j ↦ by
        have hle1 : StarProjection.MurrayVonNeumannSubequiv (e i) (e j) :=
          (dim_le_iff_murrayVonNeumannSubequiv hTM (he i) (he j)).mp (by rw [hDe i, hDe j])
        have hle2 : StarProjection.MurrayVonNeumannSubequiv (e j) (e i) :=
          (dim_le_iff_murrayVonNeumannSubequiv hTM (he j) (he i)).mp (by rw [hDe i, hDe j])
        apply Complex.ext
        · exact le_antisymm
            (positiveLinearMap_re_le_of_murrayVonNeumannSubequiv hτ (he j) hle1)
            (positiveLinearMap_re_le_of_murrayVonNeumannSubequiv hτ (he i) hle2)
        · rw [(positiveLinearMap_map_proj_nonneg_im_zero τ (he i)).2,
              (positiveLinearMap_map_proj_nonneg_im_zero τ (he j)).2]
      have htot : ∑ i : Fin m, (τ (e i)).re = 1 := by
        have h1 : τ (∑ i : Fin m, e i) = 1 := by rw [hsum1, hτ.map_one]
        rw [map_sum] at h1
        simpa using congrArg Complex.re h1
      intro i
      have htot' : (m : ℝ) * (τ (e i)).re = 1 := by
        calc (m : ℝ) * (τ (e i)).re = ∑ _ : Fin m, (τ (e i)).re := by simp
          _ = ∑ j : Fin m, (τ (e j)).re :=
              Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re (heq_all i j)
          _ = 1 := htot
      exact eq_inv_of_mul_eq_one_right htot'
    have hDsum (k : ℕ) (hk : k ≤ m) :
        let F : Finset (Fin m) := Finset.univ.filter fun i ↦ i.val < k
        IsStarProjection (∑ i ∈ F, e i) ∧ D (∑ i ∈ F, e i) = (k : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ ∧
          (τ (∑ i ∈ F, e i)).re = (k : ℝ) * (m : ℝ)⁻¹ := by
      intro F
      have hcard : F.card = k := by
        let f : Fin k → Fin m := fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
        have hbij : F = Finset.univ.image f := by
          ext i; simp only [F, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [hbij,
          Finset.card_image_of_injective (f := f) Finset.univ
            (fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)),
          Finset.card_univ, Fintype.card_fin]
      refine ⟨(isStarProjection_finset_sum_of_pairwise_mul_eq_zero e he horth F).1, ?_, ?_⟩
      · rw [dim_finset_sum_of_pairwise_mul_eq_zero hTM.2.2.1 e he horth F,
          Finset.sum_congr rfl fun i _ ↦ hDe i, Finset.sum_const, nsmul_eq_mul, hcard]
      · rw [map_sum, Complex.re_sum, Finset.sum_congr rfl fun i _ ↦ hτe i, Finset.sum_const,
          nsmul_eq_mul, hcard]
    set x : ℝ := (D p).toReal
    have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
    have hx1 : x ≤ 1 := by
      have := dim_le_one_of_isTypeII1Factor hTM hp
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    set k : ℕ := Nat.floor ((m : ℝ) * x)
    have hkm : k ≤ m := by
      refine Nat.floor_le_of_le ?_
      have : (m : ℝ) * x ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg m)
      linarith
    have hkm_lo : (k : ℝ) * (m : ℝ)⁻¹ ≤ x := by
      have h1 : (k : ℝ) ≤ (m : ℝ) * x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx0)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hn_pos
      calc (k : ℝ) * (m : ℝ)⁻¹ ≤ ((m : ℝ) * x) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
        _ = x := by field_simp
    have hkm_hi : x ≤ ((k + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
      have h1 : (m : ℝ) * x ≤ (k + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one _).le
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hn_pos
      calc x = ((m : ℝ) * x) * (m : ℝ)⁻¹ := by field_simp
        _ ≤ ((k + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
    have hDp_eq : D p = ENNReal.ofReal x :=
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
        (dim_le_one_of_isTypeII1Factor hTM hp))).symm
    have hlo_tau : (k : ℝ) * (m : ℝ)⁻¹ ≤ (τ p).re := by
      obtain ⟨hsp, hDk, hτk⟩ := hDsum k hkm
      rw [← hτk]
      refine positiveLinearMap_re_le_of_murrayVonNeumannSubequiv hτ hp
        ((dim_le_iff_murrayVonNeumannSubequiv hTM hsp hp).mp ?_)
      rw [hDk, hDp_eq]
      have hcast : (k : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((k : ℝ) * (m : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn_pos), ENNReal.ofReal_natCast]
      rw [hcast]; exact ENNReal.ofReal_le_ofReal hkm_lo
    have hhi_tau : (τ p).re ≤ ((k + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
      by_cases hklt : k + 1 ≤ m
      · obtain ⟨hsp, hDk1, hτk1⟩ := hDsum (k + 1) hklt
        rw [← hτk1]
        refine positiveLinearMap_re_le_of_murrayVonNeumannSubequiv hτ hsp
          ((dim_le_iff_murrayVonNeumannSubequiv hTM hp hsp).mp ?_)
        rw [hDk1, hDp_eq]
        have hcast : ((k + 1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ =
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn_pos), ENNReal.ofReal_natCast]
        rw [hcast]; exact ENNReal.ofReal_le_ofReal hkm_hi
      · have hkeq : k = m := le_antisymm hkm (by omega)
        have hτ1 : (τ p).re ≤ 1 := by
          have := positiveLinearMap_re_le_of_projLe τ hp (IsStarProjection.one M)
            (by rw [StarProjection.projLe_iff, mul_one])
          simpa [hτ.map_one] using this
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hn_pos
          rw [le_mul_inv_iff₀ hm_pos, one_mul]; push_cast; linarith
        rw [hkeq]; exact hτ1.trans hm1
    rw [Real.dist_eq, abs_le]
    have hgap : ((k + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ - (k : ℝ) * (m : ℝ)⁻¹ = (m : ℝ)⁻¹ := by
      push_cast; ring
    have hinv_le : (m : ℝ)⁻¹ ≤ ε := by
      have : (1 : ℝ) / ((n : ℝ) + 1) < ε := hn
      rw [one_div] at this
      exact le_of_lt (by simpa [m] using this)
    constructor <;> linarith
  · simp [him]

/-- **Complete additivity of `τ` on pairwise orthogonal projections** in a Type $\mathrm{II}_1$
factor `(M, D)`. -/
theorem hasSum_trace_projSupFamily_of_pairwise_mul_eq_zero {ι : Type*}
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞} (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    HasSum (fun i ↦ (τ (p i)).re) (τ (projSupFamily p)).re := by
  have hnn (i : ι) : 0 ≤ (τ (p i)).re := (positiveLinearMap_map_proj_nonneg_im_zero τ (hp i)).1
  have hbound (F : Finset ι) : ∑ i ∈ F, (τ (p i)).re ≤ (τ (projSupFamily p)).re := by
    obtain ⟨hsp, hle⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth F
    have := positiveLinearMap_re_le_of_projLe τ hsp (isStarProjection_projSupFamily p) hle
    simpa [map_sum, Complex.re_sum] using this
  have hsumm : Summable fun i ↦ (τ (p i)).re := summable_of_sum_le hnn hbound
  have hle_sup : ∑' i, (τ (p i)).re ≤ (τ (projSupFamily p)).re :=
    hsumm.tsum_le_of_sum_le hbound
  suffices heq : ∑' i, (τ (p i)).re = (τ (projSupFamily p)).re from heq ▸ hsumm.hasSum
  by_contra hne
  have hlt : ∑' i, (τ (p i)).re < (τ (projSupFamily p)).re := lt_of_le_of_ne hle_sup hne
  have hsupp_eq : Function.support (fun i ↦ (τ (p i)).re) = {i | p i ≠ 0} := by
    ext i; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    constructor
    · intro h h0; exact h (by simp [h0])
    · intro h0 hre
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ (hp i)).2
      have hτ0 : τ (star (p i) * p i) = 0 := by
        rw [(hp i).isSelfAdjoint.star_eq, (hp i).isIdempotentElem.eq]
        exact Complex.ext hre him
      exact h0 (hfaith (p i) hτ0)
  have hcnt : ({i | p i ≠ 0} : Set ι).Countable := hsupp_eq ▸ hsumm.countable_support
  classical
  let S : Set ι := {i | p i ≠ 0}
  have _ : Countable S := hcnt.to_subtype
  obtain ⟨emb_fn, hemb_inj⟩ := Countable.exists_injective_nat S
  let r : ℕ → M := fun n ↦ if h : ∃ s : S, emb_fn s = n then p h.choose.val else 0
  have hr_proj (n : ℕ) : IsStarProjection (r n) := by
    dsimp [r]; split_ifs with h
    · exact hp h.choose.val
    · exact IsStarProjection.zero M
  have hr_orth (m n : ℕ) (hmn : m ≠ n) : r m * r n = 0 := by
    dsimp [r]; split_ifs with hm hn
    · refine horth hm.choose.val hn.choose.val fun heq ↦ hmn ?_
      rw [← hm.choose_spec, ← hn.choose_spec]; exact congrArg emb_fn (Subtype.ext heq)
    · simp
    · simp
    · simp
  have hr_emb (s : S) : r (emb_fn s) = p s.val := by
    have hex : ∃ s' : S, emb_fn s' = emb_fn s := ⟨s, rfl⟩
    have hchoose : hex.choose = s := hemb_inj hex.choose_spec
    simp only [r, dite_eq_left, hex, hchoose]
  have hr_sup : projSupFamily r = projSupFamily p := by
    apply Subtype.ext; rw [projSupFamily_def, projSupFamily_def]
    refine starProjection_congr_eq ?_
    congr 1; refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun i ↦ ?_)
    · dsimp [r]; split_ifs with h
      · exact le_iSup (fun j ↦ ((p j : M) : H →L[ℂ] H).range.topologicalClosure) h.choose.val
      · simp
    · by_cases hi : p i = 0
      · simp [hi]
      · rw [← hr_emb ⟨i, hi⟩]
        exact le_iSup (fun n ↦ ((r n : M) : H →L[ℂ] H).range.topologicalClosure) (emb_fn ⟨i, hi⟩)
  have htsum_r : ∑' n : ℕ, (τ (r n)).re = ∑' i : ι, (τ (p i)).re := by
    have h1 : ∑' i : ι, (τ (p i)).re = ∑' s : S, (τ (p s.val)).re := by
      refine (tsum_subtype_eq_of_support_subset (s := S) (fun i hi ↦ ?_)).symm
      rw [hsupp_eq] at hi; exact hi
    have h2 : ∑' n : ℕ, (τ (r n)).re = ∑' s : S, (τ (p s.val)).re := by
      have hsupp_r : Function.support (fun n : ℕ ↦ (τ (r n)).re) ⊆ Set.range emb_fn := by
        intro n hn; by_contra hnot
        have hnex : ¬ ∃ s : S, emb_fn s = n := fun ⟨s, hs⟩ ↦ hnot ⟨s, hs⟩
        have hr0 : r n = 0 := dite_eq_right_of_eq_false (eq_false hnex)
        exact hn (by simp [hr0])
      rw [← tsum_subtype_eq_of_support_subset hsupp_r]
      let e : S ≃ Set.range emb_fn := Equiv.ofInjective emb_fn hemb_inj
      rw [← e.tsum_eq (fun y : Set.range emb_fn ↦ (τ (r y.val)).re)]
      exact tsum_congr fun s ↦ by change (τ (r (emb_fn s))).re = _; rw [hr_emb s]
    rw [h2, h1]
  have hsumm_r : Summable fun n : ℕ ↦ (τ (r n)).re := by
    refine summable_of_sum_le (c := (τ (projSupFamily r)).re)
      (fun n ↦ (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj n)).1) fun F ↦ ?_
    obtain ⟨hsp, hle⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero r hr_proj hr_orth F
    have := positiveLinearMap_re_le_of_projLe τ hsp (isStarProjection_projSupFamily r) hle
    simpa [map_sum, Complex.re_sum] using this
  let q := projSupFamily p
  have hq : IsStarProjection q := isStarProjection_projSupFamily p
  have hDq : D q = ENNReal.ofReal (τ q).re := by
    have h2 : (τ q).re = (D q).toReal := by
      simpa using congrArg Complex.re (trace_eq_dim_toReal hTM hτ hq)
    rw [h2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (dim_le_one_of_isTypeII1Factor hTM hq))]
  let α : ℝ≥0∞ := ENNReal.ofReal (∑' n : ℕ, (τ (r n)).re)
  have hα_lt : α < D q := by
    rw [hDq]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (tsum_nonneg fun n ↦
        (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj n)).1)
        (htsum_r.symm ▸ hlt))).mpr (htsum_r.symm ▸ hlt)
  obtain ⟨s, hs, hsq, hDs⟩ := exists_projLe_dim_eq hTM hq hα_lt.le
  have hDr (n : ℕ) : D (r n) = ENNReal.ofReal (τ (r n)).re := by
    have h2 : (τ (r n)).re = (D (r n)).toReal := by
      simpa using congrArg Complex.re (trace_eq_dim_toReal hTM hτ (hr_proj n))
    rw [h2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (dim_le_one_of_isTypeII1Factor hTM (hr_proj n)))]
  let State (n : ℕ) := {f : Fin n → M //
    (∀ k, star (f k) * f k = r k.val) ∧
    (∀ k, StarProjection.ProjLe (f k * star (f k)) s) ∧
    (∀ j k, j ≠ k → (f j * star (f j)) * (f k * star (f k)) = 0)}
  have hex_next : ∀ n : ℕ, ∀ st : State n, ∃ v : M,
      star v * v = r n ∧ StarProjection.ProjLe (v * star v) s ∧
      ∀ k : Fin n, (v * star v) * (st.val k * star (st.val k)) = 0 := by
    intro n ⟨f, hsrc, hrng, horth_f⟩
    have hf_pi (k : Fin n) : IsStarPartialIsometry (f k) :=
      isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hsrc k ▸ hr_proj k.val)
    have hsp_sum : IsStarProjection (∑ k : Fin n, f k * star (f k)) :=
      (isStarProjection_finset_sum_of_pairwise_mul_eq_zero (fun k ↦ f k * star (f k))
        (fun k ↦ (hf_pi k).isStarProjection_mul_star_self) horth_f Finset.univ).1
    have hsum_le_s : StarProjection.ProjLe (∑ k : Fin n, f k * star (f k)) s := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ (hrng k).mul_eq
    let rem : M := s - ∑ k : Fin n, f k * star (f k)
    have hrem : IsStarProjection rem := hsum_le_s.isStarProjection_sub hsp_sum hs
    have hDsum : D (∑ k : Fin n, f k * star (f k)) =
        ENNReal.ofReal (∑ k : Fin n, (τ (r k.val)).re) := by
      rw [dim_finset_sum_of_pairwise_mul_eq_zero hTM.2.2.1 (fun k ↦ f k * star (f k))
        (fun k ↦ (hf_pi k).isStarProjection_mul_star_self) horth_f Finset.univ]
      have hterm (k : Fin n) : D (f k * star (f k)) = ENNReal.ofReal (τ (r k.val)).re := by
        rw [hTM.2.2.1.congr_of_murrayVonNeumannEquiv (hf_pi k).isStarProjection_mul_star_self
          (hr_proj k.val) ⟨star (f k), by simp, by simpa using hsrc k⟩, hDr k.val]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj k.val)).1]
    have hDrn_le : D (r n) ≤ D rem := by
      have hadd := dim_sub_of_projLe_of_isTypeII1Factor hTM hsp_sum hs hsum_le_s
      rw [hDs, hDsum] at hadd
      have hfin : ENNReal.ofReal (∑ k : Fin n, (τ (r k.val)).re) ≠ ⊤ := ENNReal.ofReal_ne_top
      refine ENNReal.le_of_add_le_add_right hfin ?_
      rw [hadd, hDr n, ← ENNReal.ofReal_add
        (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj n)).1
        (Finset.sum_nonneg fun k _ ↦
          (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj k.val)).1)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hF : (τ (r n)).re + ∑ k : Fin n, (τ (r k.val)).re =
          ∑ k ∈ Finset.range (n + 1), (τ (r k)).re := by
        rw [Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range]
      rw [hF]
      exact hsumm_r.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦
        (positiveLinearMap_map_proj_nonneg_im_zero τ (hr_proj k)).1
    obtain ⟨t, ht, ht_rem, ⟨v, hv1, hv2⟩⟩ :=
      (dim_le_iff_murrayVonNeumannSubequiv hTM (hr_proj n) hrem).mp hDrn_le
    have hvt_s : StarProjection.ProjLe (v * star v) s := by
      rw [hv2]
      exact ht_rem.trans (by
        rw [StarProjection.projLe_iff, sub_mul, hs.isIdempotentElem.eq, hsum_le_s.mul_eq])
    refine ⟨v, hv1, hvt_s, fun k ↦ ?_⟩
    have h1 : (v * star v) * (∑ j : Fin n, f j * star (f j)) = 0 := by
      have hmul := ht_rem.mul_eq
      change t * (s - ∑ j : Fin n, f j * star (f j)) = t at hmul
      rw [← hv2, mul_sub, hvt_s.mul_eq, sub_eq_self] at hmul
      exact hmul
    have h2 : (∑ j : Fin n, f j * star (f j)) * (f k * star (f k)) = f k * star (f k) := by
      rw [Finset.sum_mul, Finset.sum_eq_single k]
      · exact (hf_pi k).isStarProjection_mul_star_self.isIdempotentElem.eq
      · intro j _ hjk; exact horth_f j k hjk
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← h2, ← mul_assoc, h1, zero_mul]
  let hstep : ∀ n : ℕ, State n → State (n + 1) := fun n st ↦
    let v := (hex_next n st).choose
    have hv := (hex_next n st).choose_spec
    have hv_pi : IsStarPartialIsometry v :=
      isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hv.1 ▸ hr_proj n)
    ⟨Fin.snoc st.val v,
      fun k ↦ Fin.lastCases (by simpa using hv.1) (fun k' ↦ by simpa using st.property.1 k') k,
      fun k ↦ Fin.lastCases (by simpa using hv.2.1) (fun k' ↦ by simpa using st.property.2.1 k') k,
      fun j k ↦ by
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun k' _ ↦ ?_) k
          simpa [Fin.snoc_last, Fin.snoc_castSucc] using hv.2.2 k'
        · refine Fin.lastCases (fun _ ↦ ?_) (fun k' h' ↦ ?_) k
          · have hj_pi : IsStarPartialIsometry (st.val j') :=
              isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr
                  (st.property.1 j' ▸ hr_proj j'.val)
            simpa [Fin.snoc_last, Fin.snoc_castSucc] using
              StarProjection.mul_eq_zero_symm_of_isStarProjection
                hv_pi.isStarProjection_mul_star_self hj_pi.isStarProjection_mul_star_self
                (hv.2.2 j')
          · simpa [Fin.snoc_castSucc] using
              st.property.2.2 j' k' fun h ↦ h' (congrArg Fin.castSucc h)⟩
  let seq : ∀ n : ℕ, State n :=
    fun n ↦ Nat.rec ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩ hstep n
  have hseq_compat : ∀ m n (h : m < n), (seq n).val ⟨m, h⟩ = (seq (m + 1)).val (Fin.last m) := by
    intro m n h
    induction n with
    | zero => exact absurd h (Nat.not_lt_zero m)
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt' | rfl
      · have hsnoc : (seq (n + 1)).val ⟨m, Nat.lt_succ_of_lt hlt'⟩ = (seq n).val ⟨m, hlt'⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ M) (hex_next n (seq n)).choose (seq n).val ⟨m, hlt'⟩
        exact hsnoc.trans (ih hlt')
      · rfl
  let v : ℕ → M := fun n ↦ (seq (n + 1)).val (Fin.last n)
  have hv_src (n : ℕ) : star (v n) * v n = r n := (seq (n + 1)).property.1 (Fin.last n)
  have hv_rng_le (n : ℕ) : StarProjection.ProjLe (v n * star (v n)) s :=
    (seq (n + 1)).property.2.1 (Fin.last n)
  have hv_pi (n : ℕ) : IsStarPartialIsometry (v n) :=
    isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (hv_src n ▸ hr_proj n)
  have hv_orth (m n : ℕ) (hmn : m ≠ n) :
      (star (v m) * v m) * (star (v n) * v n) = 0 ∧
        (v m * star (v m)) * (v n * star (v n)) = 0 := by
    refine ⟨by rw [hv_src m, hv_src n]; exact hr_orth m n hmn, ?_⟩
    rcases lt_or_gt_of_ne hmn with hlt' | hgt'
    · have h1 := (seq (n + 1)).property.2.2 ⟨m, Nat.lt_succ_of_lt hlt'⟩ (Fin.last n)
        (by intro h; exact hlt'.ne (congrArg Fin.val h))
      rwa [hseq_compat m (n + 1) (Nat.lt_succ_of_lt hlt')] at h1
    · have h1 := (seq (m + 1)).property.2.2 (Fin.last m) ⟨n, Nat.lt_succ_of_lt hgt'⟩
        (by intro h; exact hgt'.ne' (congrArg Fin.val h))
      rwa [hseq_compat n (m + 1) (Nat.lt_succ_of_lt hgt')] at h1
  obtain ⟨W, hWpi, _, hWsrc, hWrng⟩ := exists_sotSum_indexed_partialIsometry v hv_pi hv_orth
  have hWsrc_eq : star W * W = q := by
    rw [hWsrc]; change projSupFamily (fun n ↦ star (v n) * v n) = projSupFamily p
    rw [← hr_sup]; exact congrArg projSupFamily (funext hv_src)
  have hWrng_le : StarProjection.ProjLe (W * star W) s := by
    rw [StarProjection.projLe_iff, hWrng]; apply Subtype.ext
    rw [MulMemClass.coe_mul, projSupFamily_def]
    obtain ⟨_, hs_eq⟩ :=
      isStarProjection_iff_eq_starProjection_range.mp (isStarProjection_coe_val hs)
    rw [hs_eq]
    have hcl_s : IsClosed ((s : H →L[ℂ] H).range : Set H) :=
      ContinuousLinearMap.IsIdempotentElem.isClosed_range
        (isStarProjection_coe_val hs).isIdempotentElem
    have hsub : (⨆ n : ℕ, ((v n * star (v n) : M) : H →L[ℂ] H).range.topologicalClosure
        ).topologicalClosure ≤ (s : H →L[ℂ] H).range := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ↦
        Submodule.topologicalClosure_minimal _ ?_ hcl_s) hcl_s
      rintro _ ⟨x, rfl⟩
      exact ⟨(v n * star (v n)).val x,
        DFunLike.congr_fun (congrArg Subtype.val ((hv_rng_le n).mul_eq_right
          (hv_pi n).isStarProjection_mul_star_self hs)) x⟩
    exact (Submodule.projLe_starProjection_iff.mpr hsub).mul_eq
  have hq_sub_s : StarProjection.MurrayVonNeumannSubequiv q s :=
    ⟨W * star W, hWpi.isStarProjection_mul_star_self, hWrng_le, ⟨W, hWsrc_eq, rfl⟩⟩
  have hDq_le : D q ≤ D s := (dim_le_iff_murrayVonNeumannSubequiv hTM hq hs).mpr hq_sub_s
  exact not_lt_of_ge (hDs ▸ hDq_le) hα_lt

private lemma projLe_projSupFamily_of_range_subset {ι₁ ι₂ : Type*} {M : VonNeumannAlgebra H}
    (p : ι₁ → M) (q : ι₂ → M) (h : ∀ i, ∃ j, p i = q j) :
    StarProjection.ProjLe (projSupFamily p) (projSupFamily q) := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  rw [MulMemClass.coe_mul, projSupFamily_def, projSupFamily_def]
  have hle : (⨆ i : ι₁, ((p i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure ≤
      (⨆ j : ι₂, ((q j : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
    refine Submodule.topologicalClosure_mono (iSup_le fun i ↦ ?_)
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact le_iSup (fun k : ι₂ ↦ ((q k : M) : H →L[ℂ] H).range.topologicalClosure) j
  exact (Submodule.projLe_starProjection_iff.mpr hle).mul_eq

/-- **Countable subadditivity of `τ` on projections** in a Type $\mathrm{II}_1$ factor. -/
theorem trace_projSupFamily_le_tsum {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) (q : ℕ → M) (hq : ∀ n, IsStarProjection (q n))
    (hsumm : Summable fun n ↦ (τ (q n)).re) :
    (τ (projSupFamily q)).re ≤ ∑' n, (τ (q n)).re := by
  let S : ℕ → M := fun n ↦ projSupFamily (fun k : Fin (n + 1) ↦ q k.val)
  have hS_proj (n : ℕ) : IsStarProjection (S n) := isStarProjection_projSupFamily _
  have hS_mono (n : ℕ) : StarProjection.ProjLe (S n) (S (n + 1)) :=
    projLe_projSupFamily_of_range_subset _ _ fun k ↦ ⟨k.castSucc, rfl⟩
  have hS_succ (n : ℕ) : S (n + 1) = projJoin (S n) (q (n + 1)) := by
    apply Subtype.ext; rw [projSupFamily_def, projJoin_def]
    refine starProjection_congr_eq ?_
    have hSn_rng : ((S n : M) : H →L[ℂ] H).range.topologicalClosure =
        (⨆ k : Fin (n + 1),
          ((q k.val : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
      rw [show ((S n : M) : H →L[ℂ] H).range =
          (⨆ k : Fin (n + 1),
            ((q k.val : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure by
        rw [projSupFamily_def]; exact Submodule.range_starProjection _]
      exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
    rw [hSn_rng]
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun k ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · exact (le_sup_right : _ ≤ _ ⊔ _).trans (Submodule.le_topologicalClosure _)
      · have hk' : q k'.castSucc.val = q k'.val := rfl
        rw [hk']
        exact ((le_iSup (fun j : Fin (n + 1) ↦
            ((q j.val : M) : H →L[ℂ] H).range.topologicalClosure) k').trans
          (Submodule.le_topologicalClosure _)).trans
          ((le_sup_left : _ ≤ _ ⊔ _).trans (Submodule.le_topologicalClosure _))
    · refine Submodule.topologicalClosure_minimal _ (sup_le ?_ ?_)
        (Submodule.isClosed_topologicalClosure _)
      · refine Submodule.topologicalClosure_mono (iSup_le fun k ↦ ?_)
        have hk : q k.val = q k.castSucc.val := rfl
        rw [hk]
        exact le_iSup (fun j : Fin (n + 2) ↦
          ((q j.val : M) : H →L[ℂ] H).range.topologicalClosure) k.castSucc
      · exact (le_iSup (fun j : Fin (n + 2) ↦
            ((q j.val : M) : H →L[ℂ] H).range.topologicalClosure) (Fin.last (n + 1))).trans
          (Submodule.le_topologicalClosure _)
  let r : ℕ → M := fun n ↦ match n with | 0 => q 0 | n + 1 => S (n + 1) - S n
  have hr_proj (n : ℕ) : IsStarProjection (r n) := by
    cases n with
    | zero => exact hq 0
    | succ n => exact (hS_mono n).isStarProjection_sub (hS_proj n) (hS_proj (n + 1))
  have hS0 : S 0 = q 0 := by
    apply Subtype.ext; rw [projSupFamily_def]
    obtain ⟨_, hq0_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp
      (isStarProjection_coe_val (hq 0))
    rw [hq0_eq]; refine starProjection_congr_eq ?_
    have hcl := ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (isStarProjection_coe_val (hq 0)).isIdempotentElem
    have hi : (⨆ k : Fin 1, ((q k.val : M) : H →L[ℂ] H).range.topologicalClosure) =
        ((q 0 : M) : H →L[ℂ] H).range.topologicalClosure := iSup_unique _
    rw [hi, hcl.submodule_topologicalClosure_eq, hcl.submodule_topologicalClosure_eq]
  have hS_sum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), r k = S n := by
    induction n with
    | zero => simp [r, hS0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; change S n + (S (n + 1) - S n) = S (n + 1); abel
  have hS_le (m n : ℕ) (h : m ≤ n) : StarProjection.ProjLe (S m) (S n) := by
    induction h with
    | refl => exact StarProjection.projLe_refl (hS_proj m)
    | step _ ih => exact ih.trans (hS_mono _)
  have hr_orth (m n : ℕ) (hmn : m ≠ n) : r m * r n = 0 := by
    have hlt_orth : ∀ a b : ℕ, a < b → r a * r b = 0 := fun a b hab ↦ by
      cases b with
      | zero => exact absurd hab (Nat.not_lt_zero a)
      | succ b =>
        have ha_le : StarProjection.ProjLe (r a) (S b) := by
          have ha_le_Sa : StarProjection.ProjLe (r a) (S a) := by
            cases a with
            | zero => rw [hS0]; exact StarProjection.projLe_refl (hq 0)
            | succ a =>
              rw [StarProjection.projLe_iff]
              change (S (a + 1) - S a) * S (a + 1) = S (a + 1) - S a
              rw [sub_mul, (hS_proj (a + 1)).isIdempotentElem.eq, (hS_mono a).mul_eq]
          exact ha_le_Sa.trans (hS_le a b (Nat.lt_succ_iff.mp hab))
        change r a * (S (b + 1) - S b) = 0
        rw [mul_sub, (ha_le.trans (hS_mono b)).mul_eq, ha_le.mul_eq, sub_self]
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt_orth m n h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hr_proj n) (hr_proj m)
        (hlt_orth n m h)
  have hsup_eq : projSupFamily r = projSupFamily q := by
    apply Subtype.ext; rw [projSupFamily_def, projSupFamily_def]
    refine starProjection_congr_eq ?_
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ↦
        Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
        (Submodule.isClosed_topologicalClosure _)
      have hr_le_Sn : StarProjection.ProjLe (r n) (S n) := by
        cases n with
        | zero => rw [hS0]; exact StarProjection.projLe_refl (hq 0)
        | succ n =>
          rw [StarProjection.projLe_iff]
          change (S (n + 1) - S n) * S (n + 1) = S (n + 1) - S n
          rw [sub_mul, (hS_proj (n + 1)).isIdempotentElem.eq, (hS_mono n).mul_eq]
      have hSn_le : ((S n : M) : H →L[ℂ] H).range ≤
          (⨆ k : ℕ, ((q k : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
        rw [show ((S n : M) : H →L[ℂ] H).range =
            (⨆ k : Fin (n + 1),
              ((q k.val : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure by
          rw [projSupFamily_def]; exact Submodule.range_starProjection _]
        exact Submodule.topologicalClosure_mono (iSup_le fun k ↦
          le_iSup (fun j : ℕ ↦ ((q j : M) : H →L[ℂ] H).range.topologicalClosure) k.val)
      rintro _ ⟨x, rfl⟩
      exact hSn_le ⟨(r n).val x, DFunLike.congr_fun
        (congrArg Subtype.val (hr_le_Sn.mul_eq_right (hr_proj n) (hS_proj n))) x⟩
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ↦
        Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨x, rfl⟩
      have hqn_le : (S n).val ((q n).val x) = (q n).val x := by
        have hmem : (q n).val x ∈ (⨆ k : Fin (n + 1),
            ((q k.val : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure :=
          Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (Fin.last n)
            (Submodule.le_topologicalClosure _ ⟨x, rfl⟩))
        exact Submodule.starProjection_eq_self_iff.mpr hmem
      let T := (⨆ i : ℕ, ((r i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
      change (q n).val x ∈ T
      rw [← hqn_le, ← hS_sum n,
        show (∑ k ∈ Finset.range (n + 1), r k).val = ∑ k ∈ Finset.range (n + 1), (r k).val from
          map_sum M.toStarSubalgebra.subtype r _,
        FunLike.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.le_topologicalClosure _ ?_
      exact Submodule.mem_iSup_of_mem k (Submodule.le_topologicalClosure _ ⟨(q n).val x, rfl⟩)
  have hhasSum := hasSum_trace_projSupFamily_of_pairwise_mul_eq_zero hTM hτ hfaith r hr_proj hr_orth
  rw [hsup_eq] at hhasSum
  rw [← hhasSum.tsum_eq]
  refine hhasSum.summable.tsum_le_tsum (fun n ↦ ?_) hsumm
  cases n with
  | zero => exact le_rfl
  | succ n =>
    change (τ (S (n + 1) - S n)).re ≤ (τ (q (n + 1))).re
    rw [hS_succ n, map_sub, Complex.sub_re]
    have hle := (Complex.le_def.mp (trace_projJoin_le_add hτ (hS_proj n) (hq (n + 1)))).1
    rw [Complex.add_re] at hle
    linarith

end TypeII1Trace

end VonNeumannAlgebra
