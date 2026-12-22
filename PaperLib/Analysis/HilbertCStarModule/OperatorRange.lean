/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HilbertCStarModule.Basic
public import PaperLib.Analysis.HilbertCStarModule.Surjectivity

import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Range Inclusion and Douglas Factorization on Hilbert `C*`-Modules

This module develops range-inclusion and operator-factorization theory for adjointable maps
`CStarModule.AdjointableMap A E F` between complete Hilbert `C*`-modules:

* Unconditional equivalence of operator majorization `T' (T')* ≤ l • (T T*)` and adjoint norm
  domination `‖(T')* x‖ ≤ μ * ‖T* x‖`
  (`CStarModule.AdjointableMap.majorization_iff_norm_adjoint_le`).
* Unconditional implication from range inclusion `Set.range T' ⊆ Set.range T` to adjoint norm
  domination and operator majorization
  (`CStarModule.AdjointableMap.norm_adjoint_le_of_range_subset`,
  `CStarModule.AdjointableMap.majorization_of_range_subset`).
* Existence of adjointable factors `T' = T ∘ D` under orthogonal complementation of
  $\overline{R(T^*)}$
  (`CStarModule.AdjointableMap.exists_factor_of_range_subset_of_isOrthComplemented`).
* Orthogonal complementation of closed-range adjoints
  (`CStarModule.AdjointableMap.isOrthComplemented_range_adjoint_of_isClosed_range`) and the full
  four-way Douglas factorization equivalence under closed range
  (`CStarModule.AdjointableMap.douglas_tfae_of_isClosed_range`).

## Main declarations

* `CStarModule.AdjointableMap.majorization_iff_norm_adjoint_le`.
* `CStarModule.AdjointableMap.norm_adjoint_le_of_range_subset`,
  `CStarModule.AdjointableMap.majorization_of_range_subset`.
* `CStarModule.AdjointableMap.exists_factor_of_range_subset_of_isOrthComplemented`.
* `CStarModule.AdjointableMap.isOrthComplemented_range_adjoint_of_isClosed_range`,
  `CStarModule.AdjointableMap.douglas_tfae_of_isClosed_range`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace NNReal
open Filter Topology

namespace CStarModule

namespace AdjointableMap

section Douglas

variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G] [CompleteSpace G]

omit [CompleteSpace F] in
private lemma norm_abs_eq (T : AdjointableMap A E F) (e : E) :
    ‖CFC.sqrt (T.symm.comp T) e‖ = ‖T e‖ := by
  let H : AdjointableEnd A E := CFC.sqrt (T.symm.comp T)
  have hTT_nn : 0 ≤ T.symm.comp T := by
    rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
    intro x
    rw [inner_symm_comp_self]
    exact inner_self_nonneg
  have hH_sq : H * H = T.symm.comp T := CFC.sqrt_mul_sqrt_self _ hTT_nn
  have hH_sa : IsSelfAdjoint H := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hH_adj : H.adjoint = H.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hH_sa.star_eq
  have hinner : ⟪H e, H e⟫_A = ⟪T e, T e⟫_A := by
    calc ⟪H e, H e⟫_A = ⟪e, H.adjoint (H e)⟫_A := by rw [H.inner_map_left]
      _ = ⟪e, (H * H) e⟫_A := by rw [hH_adj]; rfl
      _ = ⟪e, (T.symm.comp T) e⟫_A := by rw [hH_sq]
      _ = ⟪T e, T e⟫_A := inner_symm_comp_self T e
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CStarModule.norm_sq_eq A,
    CStarModule.norm_sq_eq A, hinner]

omit [StarOrderedRing A] [CompleteSpace F] in
private lemma unitization_conjugate_inner_adjoint {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
    (S : AdjointableMap A H F) (x : F) (b : Unitization ℂ A) :
    b * (⟪S.adjoint x, S.adjoint x⟫_A : Unitization ℂ A) * star b =
      (⟪S.adjoint (b.fst • x + b.snd • x), S.adjoint (b.fst • x + b.snd • x)⟫_A :
        Unitization ℂ A) := by
  let c : ℂ := b.fst
  let a : A := b.snd
  let z : H := S.adjoint x
  have hb : b = (c • (1 : Unitization ℂ A)) + (a : Unitization ℂ A) := by
    rw [← Algebra.algebraMap_eq_smul_one, Unitization.algebraMap_eq_inl,
      Unitization.inl_fst_add_inr_snd_eq]
  have hstar_b : star b = (star c • (1 : Unitization ℂ A)) + ((star a : A) : Unitization ℂ A) := by
    rw [hb, star_add, star_smul, star_one, ← Unitization.inr_star]
  have hS_act : S.adjoint (c • x + a • x) = c • z + a • z := by
    have ha_act : S.adjoint (a • x) = a • S.adjoint x := S.symm.map_op_smul a x
    rw [map_add, map_smul, ha_act]
  rw [hS_act]
  have hrhs : ⟪c • z + a • z, c • z + a • z⟫_A =
      (star c * c) • ⟪z, z⟫_A + star c • (a * ⟪z, z⟫_A) +
        c • (⟪z, z⟫_A * star a) + a * ⟪z, z⟫_A * star a := by
    simp only [CStarModule.inner_add_left, CStarModule.inner_add_right,
      CStarModule.inner_smul_left_complex, CStarModule.inner_smul_right_complex,
      inner_smul_left, inner_smul_right,
      smul_add, mul_add, smul_smul, mul_smul_comm, mul_assoc]
    rw [mul_comm c (star c)]
    abel
  rw [hrhs, Unitization.inr_add, Unitization.inr_add, Unitization.inr_add,
    Unitization.inr_smul, Unitization.inr_smul, Unitization.inr_smul,
    Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul]
  nth_rw 1 [hb]
  rw [hstar_b]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    smul_smul, Unitization.inr_mul, mul_assoc]
  abel

omit [CompleteSpace E] [CompleteSpace G] in
/-- Unconditional equivalence between operator majorization `T' (T')* ≤ l • (T T*)` and
adjoint norm domination `∀ x, ‖(T')* x‖ ≤ μ * ‖T* x‖`. -/
theorem majorization_iff_norm_adjoint_le (T : AdjointableMap A E F) (T' : AdjointableMap A G F) :
    (∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm)) ↔
      (∃ μ : ℝ, 0 < μ ∧ ∀ x : F, ‖T'.adjoint x‖ ≤ μ * ‖T.adjoint x‖) := by
  constructor
  · rintro ⟨l, hl_pos, hle⟩
    refine ⟨Real.sqrt l, Real.sqrt_pos.mpr hl_pos, fun x ↦ ?_⟩
    have hpt := (AdjointableEnd.le_iff_forall_inner_self_le _ _).mp hle x
    have hsmul : (l • (T.comp T.symm)) x = l • (T.comp T.symm) x := by
      rw [← Complex.coe_smul, AdjointableMap.smul_apply', Complex.coe_smul]
    rw [hsmul, CStarModule.inner_smul_right_real, inner_comp_symm_self,
      inner_comp_symm_self] at hpt
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hpt inner_self_nonneg
    rw [norm_smul, Real.norm_of_nonneg hl_pos.le, ← CStarModule.norm_sq_eq A,
      ← CStarModule.norm_sq_eq A] at hnorm
    have hsq : ‖T'.adjoint x‖ ^ 2 ≤ (Real.sqrt l * ‖T.adjoint x‖) ^ 2 := by
      calc ‖T'.adjoint x‖ ^ 2 ≤ l * ‖T.adjoint x‖ ^ 2 := hnorm
        _ = (Real.sqrt l * ‖T.adjoint x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hl_pos.le]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · rintro ⟨μ, hμ_pos, hbd⟩
    refine ⟨μ ^ 2, sq_pos_of_pos hμ_pos, ?_⟩
    rw [AdjointableEnd.le_iff_forall_inner_self_le]
    intro x
    have hsmul : ((μ ^ 2) • (T.comp T.symm)) x = (μ ^ 2) • (T.comp T.symm) x := by
      rw [← Complex.coe_smul, AdjointableMap.smul_apply', Complex.coe_smul]
    rw [hsmul, CStarModule.inner_smul_right_real, inner_comp_symm_self,
      inner_comp_symm_self, ← Unitization.inr_le_inr_iff ℂ, Unitization.inr_smul]
    refine CStarAlgebra.le_of_forall_norm_conjugate_le
      (Unitization.inr_nonneg ℂ _ inner_self_nonneg)
      (Unitization.inr_nonneg ℂ _ inner_self_nonneg) (sq_nonneg μ) fun b ↦ ?_
    rw [unitization_conjugate_inner_adjoint T' x b, unitization_conjugate_inner_adjoint T x b,
      Unitization.norm_inr, Unitization.norm_inr, ← CStarModule.norm_sq_eq A,
      ← CStarModule.norm_sq_eq A]
    have hstep := hbd (b.fst • x + b.snd • x)
    calc ‖T'.adjoint (b.fst • x + b.snd • x)‖ ^ 2
        ≤ (μ * ‖T.adjoint (b.fst • x + b.snd • x)‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hstep
      _ = μ ^ 2 * ‖T.adjoint (b.fst • x + b.snd • x)‖ ^ 2 := by ring

omit [CompleteSpace F] in
/-- Range inclusion `Set.range T' ⊆ Set.range T` unconditionally implies adjoint norm domination
`∀ x, ‖(T')* x‖ ≤ μ * ‖T* x‖` for some `μ > 0`. -/
theorem norm_adjoint_le_of_range_subset (T : AdjointableMap A E F) (T' : AdjointableMap A G F)
    (hrng : Set.range T' ⊆ Set.range T) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : F, ‖T'.adjoint x‖ ≤ μ * ‖T.adjoint x‖ := by
  let K : Submodule ℂ E := LinearMap.ker T.toContinuousLinearMap.toLinearMap
  have hK_closed : IsClosed (K : Set E) := T.toContinuousLinearMap.isClosed_ker
  let Tbar : (E ⧸ K) →L[ℂ] F := K.liftQL T.toContinuousLinearMap le_rfl
  have hTbar_inj : Function.Injective Tbar := by
    intro q₁ q₂ hq
    rw [← sub_eq_zero] at hq ⊢
    rw [← map_sub] at hq
    rcases Submodule.Quotient.mk_surjective K (q₁ - q₂) with ⟨e, he⟩
    rw [← he] at hq ⊢
    rw [Submodule.Quotient.mk_eq_zero]
    exact hq
  let liftVal : G → E ⧸ K := fun g ↦ Submodule.Quotient.mk (hrng ⟨g, rfl⟩).choose
  have hTbar_lift : ∀ g : G, Tbar (liftVal g) = T' g := fun g ↦
    (hrng ⟨g, rfl⟩).choose_spec
  let Dlin : G →ₗ[ℂ] (E ⧸ K) :=
    { toFun := liftVal
      map_add' := fun g₁ g₂ ↦ hTbar_inj (by rw [map_add, hTbar_lift, hTbar_lift, hTbar_lift,
        map_add])
      map_smul' := fun c g ↦ hTbar_inj (by rw [RingHom.id_apply, map_smul, hTbar_lift,
        hTbar_lift, map_smul]) }
  have hD_cont : Continuous Dlin := by
    refine Dlin.continuous_of_seq_closed_graph fun u g q hu hq ↦ hTbar_inj ?_
    have hlim1 : Tendsto (fun n ↦ T' (u n)) atTop (𝓝 (T' g)) :=
      (T'.toContinuousLinearMap.continuous.tendsto g).comp hu
    have hlim2 : Tendsto (fun n ↦ Tbar (Dlin (u n))) atTop (𝓝 (Tbar q)) :=
      (Tbar.continuous.tendsto q).comp hq
    have heq : (fun n ↦ T' (u n)) = fun n ↦ Tbar (Dlin (u n)) :=
      funext fun n ↦ (hTbar_lift (u n)).symm
    rw [heq] at hlim1
    exact (tendsto_nhds_unique hlim2 hlim1).trans (hTbar_lift g).symm
  let Dclm : G →L[ℂ] (E ⧸ K) := ⟨Dlin, hD_cont⟩
  let μ : ℝ := 2 * ‖Dclm‖ + 1
  have hμ_pos : 0 < μ := by positivity
  refine ⟨μ, hμ_pos, fun x ↦ ?_⟩
  rcases eq_or_ne (T'.adjoint x) 0 with hx0 | hx_ne
  · rw [hx0, norm_zero]
    positivity
  · let g : G := T'.adjoint x
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hx_ne
    obtain ⟨e, he_q, he_norm⟩ : ∃ e : E, T e = T' g ∧ ‖e‖ ≤ μ * ‖g‖ := by
      by_cases hDg : Dclm g = 0
      · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
        calc T 0 = 0 := map_zero _
          _ = Tbar (Dclm g) := by rw [hDg, map_zero]
          _ = Tbar (liftVal g) := rfl
          _ = T' g := hTbar_lift g
      · have hDg_pos : 0 < ‖Dclm g‖ := norm_pos_iff.mpr hDg
        obtain ⟨e, he_mk, he_lt⟩ := Submodule.Quotient.norm_mk_lt (Dclm g) hDg_pos
        refine ⟨e, ?_, ?_⟩
        · have he1 : Tbar (Submodule.Quotient.mk e) = T e := rfl
          rw [← he1, he_mk]
          exact hTbar_lift g
        · calc ‖e‖ ≤ ‖Dclm g‖ + ‖Dclm g‖ := he_lt.le
            _ = 2 * ‖Dclm g‖ := by ring
            _ ≤ 2 * (‖Dclm‖ * ‖g‖) := by gcongr; exact Dclm.le_opNorm g
            _ ≤ μ * ‖g‖ := by
              dsimp [μ]
              nlinarith [norm_nonneg g]
    have hsq : ‖g‖ ^ 2 ≤ μ * ‖g‖ * ‖T.adjoint x‖ := by
      calc ‖g‖ ^ 2 = ‖⟪g, T'.adjoint x⟫_A‖ := CStarModule.norm_sq_eq A
        _ = ‖⟪T' g, x⟫_A‖ := by rw [T'.inner_map_left]
        _ = ‖⟪T e, x⟫_A‖ := by rw [he_q]
        _ = ‖⟪e, T.adjoint x⟫_A‖ := by rw [T.inner_map_left]
        _ ≤ ‖e‖ * ‖T.adjoint x‖ := CStarModule.norm_inner_le E
        _ ≤ (μ * ‖g‖) * ‖T.adjoint x‖ := by gcongr
        _ = μ * ‖g‖ * ‖T.adjoint x‖ := by ring
    change ‖g‖ ≤ μ * ‖T.adjoint x‖
    nlinarith

/-- Range inclusion `Set.range T' ⊆ Set.range T` unconditionally implies operator majorization
`T' (T')* ≤ l • (T T*)` for some `l > 0`. -/
theorem majorization_of_range_subset (T : AdjointableMap A E F) (T' : AdjointableMap A G F)
    (hrng : Set.range T' ⊆ Set.range T) :
    ∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm) :=
  (majorization_iff_norm_adjoint_le T T').mpr (norm_adjoint_le_of_range_subset T T' hrng)

omit [CompleteSpace F] in
/-- If `(LinearMap.range T.adjoint.toLinearMap).topologicalClosure` is orthogonally complemented
in `E`, then `Set.range T' ⊆ Set.range T` if and only if there exists `D : AdjointableMap A G E`
factoring `T' = T.comp D`. -/
theorem exists_factor_of_range_subset_of_isOrthComplemented
    (T : AdjointableMap A E F) (T' : AdjointableMap A G F)
    (hcomp : IsOrthComplemented A (LinearMap.range T.adjoint.toLinearMap).topologicalClosure) :
    Set.range T' ⊆ Set.range T ↔ ∃ D : AdjointableMap A G E, T' = T.comp D := by
  constructor
  · intro hrng
    obtain ⟨μ, _, hbd⟩ := norm_adjoint_le_of_range_subset T T' hrng
    let M : Submodule ℂ E := (LinearMap.range T.adjoint.toLinearMap).topologicalClosure
    have hunique : ∀ g : G, ∃! m : E, m ∈ M ∧ T m = T' g := by
      intro g
      obtain ⟨e, he⟩ := hrng ⟨g, rfl⟩
      obtain ⟨m, hmM, n, hnO, hdecomp⟩ := hcomp e
      have hTn : T n = 0 := (mem_orthoCompl_closure_range_adjoint_iff T n).mp hnO
      have hTm : T m = T' g := by
        calc T m = T (m + n) := by rw [map_add, hTn, add_zero]
          _ = T e := by rw [← hdecomp]
          _ = T' g := he
      refine ⟨m, ⟨hmM, hTm⟩, fun m' ⟨hm'M, hm'eq⟩ ↦ ?_⟩
      have hdiff_M : m' - m ∈ M := M.sub_mem hm'M hmM
      have hdiff_T : T (m' - m) = 0 := by rw [map_sub, hm'eq, hTm, sub_self]
      have hdiff_O : m' - m ∈ orthoCompl A (M : Set E) :=
        (mem_orthoCompl_closure_range_adjoint_iff T (m' - m)).mpr hdiff_T
      exact sub_eq_zero.mp (eq_zero_of_mem_inter_orthoCompl hdiff_M hdiff_O)
    let Dfun : G → E := fun g ↦ (hunique g).choose
    have hD_mem : ∀ g : G, Dfun g ∈ M := fun g ↦ (hunique g).choose_spec.1.1
    have hD_eq : ∀ g : G, T (Dfun g) = T' g := fun g ↦ (hunique g).choose_spec.1.2
    let eMap : F →ₗ[ℂ] M :=
      { toFun := fun x ↦ ⟨T.adjoint x,
          Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)⟩
        map_add' := fun x y ↦ by ext; simp [map_add]
        map_smul' := fun c x ↦ by ext; simp [map_smul] }
    have he_dense : DenseRange eMap := by
      intro ⟨m, hm⟩
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      have hm_cl : m ∈ closure (LinearMap.range T.adjoint.toLinearMap : Set E) := by
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hm
        exact hm
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hm_cl ε hε
      rcases hy_mem with ⟨x, rfl⟩
      exact ⟨x, by simpa [eMap, Subtype.dist_eq] using hy_dist⟩
    let S_M : M →L[ℂ] G := T'.adjoint.toLinearMap.extendOfNorm eMap
    have hS_M_eq : ∀ x : F,
        S_M ⟨T.adjoint x, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)⟩ =
          T'.adjoint x := fun x ↦
      LinearMap.extendOfNorm_eq he_dense ⟨μ, hbd⟩ x
    let Sfun : E → G := fun e ↦ S_M ⟨(hcomp e).choose, (hcomp e).choose_spec.1⟩
    have hadj : IsAdjointPair A Dfun Sfun := by
      intro g e
      have hdecomp : e = (hcomp e).choose + (hcomp e).choose_spec.2.choose :=
        (hcomp e).choose_spec.2.choose_spec.2
      have hnO : (hcomp e).choose_spec.2.choose ∈ orthoCompl A (M : Set E) :=
        (hcomp e).choose_spec.2.choose_spec.1
      have hm_orth : ⟪Dfun g, (hcomp e).choose_spec.2.choose⟫_A = 0 :=
        (mem_orthoCompl_iff A).mp hnO (Dfun g) (hD_mem g)
      have hlhs : ⟪Dfun g, e⟫_A = ⟪Dfun g, (hcomp e).choose⟫_A := by
        nth_rw 1 [hdecomp]
        rw [CStarModule.inner_add_right, hm_orth, add_zero]
      rw [hlhs]
      let m0 : M := ⟨(hcomp e).choose, (hcomp e).choose_spec.1⟩
      change ⟪Dfun g, (m0 : E)⟫_A = ⟪g, S_M m0⟫_A
      refine he_dense.induction_on (p := fun y : M ↦ ⟪Dfun g, (y : E)⟫_A = ⟪g, S_M y⟫_A)
        m0 (isClosed_eq ?_ ?_) ?_
      · exact CStarModule.continuous_inner.comp
          (continuous_const.prodMk continuous_subtypeVal)
      · exact CStarModule.continuous_inner.comp
          (continuous_const.prodMk S_M.continuous)
      · intro x
        change ⟪Dfun g, T.adjoint x⟫_A = ⟪g, S_M ⟨T.adjoint x, _⟩⟫_A
        rw [← T.inner_map_left, hD_eq g, T'.inner_map_left, hS_M_eq x]
    refine ⟨AdjointableMap.ofIsAdjointPair Dfun Sfun hadj, ?_⟩
    ext g
    rw [comp_apply, ofIsAdjointPair_apply, hD_eq g]
  · rintro ⟨D, rfl⟩ y ⟨g, rfl⟩
    exact ⟨D g, rfl⟩

section ClosedRangeFactor

private lemma isClosed_range_abs_of_isClosed_range (T : AdjointableMap A E F)
    (hclosed : IsClosed (Set.range T)) :
    IsClosed (Set.range (CFC.sqrt (T.symm.comp T) : AdjointableEnd A E)) := by
  let H : AdjointableEnd A E := CFC.sqrt (T.symm.comp T)
  refine IsSeqClosed.isClosed fun u z hu hz ↦ ?_
  have hu_rng : ∀ n, ∃ e_n : E, H e_n = u n := hu
  choose e he using hu_rng
  have hTe_cauchy : CauchySeq (fun n ↦ T (e n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hz) (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, ← norm_abs_eq T (e m - e n), map_sub, he m, he n]
    have hm1 := hN m hm
    have hn1 := hN n hn
    rw [dist_eq_norm] at hm1 hn1
    calc ‖u m - u n‖ ≤ ‖u m - z‖ + ‖z - u n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖u m - z‖ + ‖u n - z‖ := by rw [norm_sub_rev z (u n)]
      _ < ε / 2 + ε / 2 := add_lt_add hm1 hn1
      _ = ε := add_halves ε
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hTe_cauchy
  have hw_mem : w ∈ Set.range T :=
    hclosed.mem_of_tendsto hw (Eventually.of_forall fun n ↦ ⟨e n, rfl⟩)
  obtain ⟨e₀, rfl⟩ := hw_mem
  have hHe_lim : Tendsto (fun n ↦ H (e n)) atTop (𝓝 (H e₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_abs_eq T (e n - e₀), map_sub]
    simpa [dist_eq_norm] using hN n hn
  have hHe_eq : (fun n ↦ H (e n)) = u := funext he
  have hz' : Tendsto (fun n ↦ H (e n)) atTop (𝓝 z) := by simpa only [hHe_eq] using hz
  exact ⟨e₀, tendsto_nhds_unique hHe_lim hz'⟩

private lemma spectrum_gap_of_isClosed_range_abs (H : AdjointableEnd A E)
    (hH_nn : 0 ≤ H) (hH_closed : IsClosed (Set.range H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ spectrum ℝ H, t = 0 ∨ 1 / (4 * C) ≤ t := by
  have hH_sa : IsSelfAdjoint H := IsSelfAdjoint.of_nonneg hH_nn
  have hH_adj : H.adjoint = H.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hH_sa.star_eq
  let M_H : Submodule ℂ E := LinearMap.range H.toContinuousLinearMap.toLinearMap
  have hM_H_closed : IsClosed (M_H : Set E) := hH_closed
  have hM_H_complete : CompleteSpace M_H := hM_H_closed.completeSpace_coe
  let H_surj : E →L[ℂ] M_H := H.toContinuousLinearMap.codRestrict M_H fun x ↦ ⟨x, rfl⟩
  have hsurj : Function.Surjective H_surj := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC_pos, hC⟩ := H_surj.exists_preimage_norm_le hsurj
  have hlow_range : ∀ y ∈ Set.range H, ‖y‖ ≤ C * ‖H y‖ := by
    rintro y hy
    rcases eq_or_ne y 0 with rfl | hy_ne
    · simp
    · obtain ⟨e, he_eq, he_norm⟩ := hC ⟨y, hy⟩
      have he_eq' : H e = y := congrArg Subtype.val he_eq
      have he_norm' : ‖e‖ ≤ C * ‖y‖ := he_norm
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hsq : ‖y‖ ^ 2 ≤ C * ‖y‖ * ‖H y‖ := by
        calc ‖y‖ ^ 2 = ‖⟪y, y⟫_A‖ := CStarModule.norm_sq_eq A
          _ = ‖⟪H e, y⟫_A‖ := by rw [he_eq']
          _ = ‖⟪e, H.adjoint y⟫_A‖ := by rw [H.inner_map_left]
          _ = ‖⟪e, H y⟫_A‖ := by rw [hH_adj]; rfl
          _ ≤ ‖e‖ * ‖H y‖ := CStarModule.norm_inner_le E
          _ ≤ (C * ‖y‖) * ‖H y‖ := by gcongr
          _ = C * ‖y‖ * ‖H y‖ := by ring
      nlinarith
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg hH_nn ht
  by_contra hcontra
  push Not at hcontra
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm hcontra.1)
  have ht_lt : t < 1 / (4 * C) := hcontra.2
  have hnt : Nontrivial (AdjointableEnd A E) := by
    refine (subsingleton_or_nontrivial _).resolve_left fun hsub ↦ ?_
    rw [spectrum.mem_iff] at ht
    exact ht ⟨1, by
      rw [Subsingleton.elim (algebraMap ℝ (AdjointableEnd A E) t - H) 1, Units.val_one]⟩
  let g0 : ℝ → ℝ := fun s ↦ max 0 (1 - 2 * |s - t| / t)
  let g1 : ℝ → ℝ := fun s ↦ min 1 (max 0 (2 - 2 * |s - t| / t))
  let h0 : ℝ → ℝ := fun s ↦ g0 s / max (t / 2) s
  have hg0_cont : Continuous g0 := by fun_prop
  have hg1_cont : Continuous g1 := by fun_prop
  have hh0_cont : Continuous h0 :=
    hg0_cont.div (continuous_const.max continuous_id) fun s ↦
      (lt_of_lt_of_le (half_pos ht_pos) (le_max_left _ _)).ne'
  have hg0_t : g0 t = 1 := by simp [g0]
  have hG0_norm : 1 ≤ ‖cfc g0 H‖ := by
    simpa [hg0_t] using norm_apply_le_norm_cfc g0 H ht hg0_cont.continuousOn hH_sa
  have hG0_ne : cfc g0 H ≠ 0 := by
    intro h0_eq
    rw [h0_eq, norm_zero] at hG0_norm
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, cfc g0 H x₀ ≠ 0 := by
    by_contra hvan
    push Not at hvan
    exact hG0_ne (AdjointableMap.ext hvan)
  let y : E := cfc g0 H x₀
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hx₀
  have hg0_mul_h0 : ∀ s : ℝ, 0 ≤ s → s * h0 s = g0 s := by
    intro s _
    dsimp [h0]
    by_cases hs : s ≤ t / 2
    · have hle : t / 2 ≤ |s - t| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hg0_zero : g0 s = 0 := by
        dsimp [g0]
        exact max_eq_left (sub_nonpos.mpr ((one_le_div ht_pos).mpr (by linarith)))
      simp [hg0_zero]
    · have hs_gt : t / 2 < s := lt_of_not_ge hs
      rw [max_eq_right hs_gt.le]
      field_simp [(lt_trans (half_pos ht_pos) hs_gt).ne']
  have hy_rng : y ∈ Set.range H := by
    refine ⟨cfc h0 H x₀, ?_⟩
    change (H * cfc h0 H) x₀ = cfc g0 H x₀
    have hmul : H * cfc h0 H = cfc g0 H := by
      have h1 : cfc (fun s : ℝ ↦ s * h0 s) H = H * cfc h0 H := by
        rw [cfc_mul (fun s : ℝ ↦ s) h0 H continuousOn_id hh0_cont.continuousOn, cfc_id' ℝ H]
      rw [← h1]
      exact cfc_congr fun s hs ↦ hg0_mul_h0 s (spectrum_nonneg_of_nonneg hH_nn hs)
    rw [hmul]
  have hlow_y : ‖y‖ ≤ C * ‖H y‖ := hlow_range y hy_rng
  have hg1_g0 : ∀ s : ℝ, g1 s * g0 s = g0 s := by
    intro s
    dsimp [g0, g1]
    by_cases hband : 2 * |s - t| / t ≤ 1
    · have h1 : 1 ≤ 2 - 2 * |s - t| / t := by linarith
      simp [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
    · have hgt : 1 < 2 * |s - t| / t := lt_of_not_ge hband
      simp [max_eq_left (sub_nonpos.mpr hgt.le)]
  have hG1_y : cfc g1 H y = y := by
    change (cfc g1 H * cfc g0 H) x₀ = cfc g0 H x₀
    rw [← cfc_mul g1 g0 H hg1_cont.continuousOn hg0_cont.continuousOn,
      cfc_congr fun s _ ↦ hg1_g0 s]
  have hHy_bd : ‖H y‖ ≤ (2 * t) * ‖y‖ := by
    have hmul : H * cfc g1 H = cfc (fun s : ℝ ↦ s * g1 s) H := by
      rw [cfc_mul (fun s : ℝ ↦ s) g1 H continuousOn_id hg1_cont.continuousOn, cfc_id' ℝ H]
    have hHy_eq : H y = cfc (fun s : ℝ ↦ s * g1 s) H y := by
      calc H y = H (cfc g1 H y) := by rw [hG1_y]
        _ = (H * cfc g1 H) y := rfl
        _ = cfc (fun s : ℝ ↦ s * g1 s) H y := by rw [hmul]
    have hcfc_norm : ‖cfc (fun s : ℝ ↦ s * g1 s) H‖ ≤ 2 * t := by
      refine norm_cfc_le (by positivity) fun s hs ↦ ?_
      have hs_nn := spectrum_nonneg_of_nonneg hH_nn hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs_nn]
      have hg1_nn : 0 ≤ g1 s := le_min zero_le_one (le_max_left _ _)
      have hg1_le1 : g1 s ≤ 1 := min_le_left _ _
      rw [abs_of_nonneg hg1_nn]
      by_cases hs2 : s ≤ 2 * t
      · calc s * g1 s ≤ (2 * t) * 1 := mul_le_mul hs2 hg1_le1 hg1_nn (by positivity)
          _ = 2 * t := mul_one _
      · have hs2_gt : 2 * t < s := lt_of_not_ge hs2
        have hband : 2 - 2 * |s - t| / t ≤ 0 := by
          rw [abs_of_nonneg (by linarith), sub_nonpos, le_div_iff₀ ht_pos]
          linarith
        have hg1_0 : g1 s = 0 := by simp [g1, max_eq_left hband]
        simp [hg1_0, (by positivity : 0 ≤ 2 * t)]
    calc ‖H y‖ = ‖cfc (fun s : ℝ ↦ s * g1 s) H y‖ := by rw [hHy_eq]
      _ ≤ ‖cfc (fun s : ℝ ↦ s * g1 s) H‖ * ‖y‖ :=
        (cfc (fun s : ℝ ↦ s * g1 s) H).le_opNorm y
      _ ≤ (2 * t) * ‖y‖ := by gcongr
  have hcontra_norm : ‖y‖ ≤ C * (2 * t * ‖y‖) := hlow_y.trans (by gcongr)
  have hCt : 2 * C * t < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at ht_lt
    linarith
  nlinarith

private lemma exists_spectral_gap_proj_of_isClosed_range (T : AdjointableMap A E F)
    (hclosed : IsClosed (Set.range T)) :
    ∃ P Q : AdjointableEnd A E,
      IsStarProjection P ∧ IsSelfAdjoint Q ∧
        T.comp P = T ∧ P.comp T.symm = T.symm ∧
        (T.symm.comp T).comp (Q * Q) = P ∧ (Q * Q).comp (T.symm.comp T) = P := by
  let H : AdjointableEnd A E := CFC.sqrt (T.symm.comp T)
  have hH_nn : 0 ≤ H := CFC.sqrt_nonneg _
  have hH_sa : IsSelfAdjoint H := IsSelfAdjoint.of_nonneg hH_nn
  have hH_sq : H * H = T.symm.comp T := by
    refine CFC.sqrt_mul_sqrt_self _ ?_
    rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
    intro x
    rw [inner_symm_comp_self]
    exact inner_self_nonneg
  obtain ⟨C, hC_pos, hgap⟩ :=
    spectrum_gap_of_isClosed_range_abs H hH_nn (isClosed_range_abs_of_isClosed_range T hclosed)
  let δ : ℝ := 1 / (8 * C)
  have hδ_pos : 0 < δ := by positivity
  let p : ℝ → ℝ := fun s ↦ min 1 (max 0 ((s - δ) / δ))
  let q : ℝ → ℝ := fun s ↦ p s / max δ s
  have hp_cont : Continuous p := by fun_prop
  have hq_cont : Continuous q :=
    hp_cont.div (continuous_const.max continuous_id) fun s ↦
      (lt_of_lt_of_le hδ_pos (le_max_left _ _)).ne'
  have hp0_zero : p 0 = 0 := by
    have hneg : (0 - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    dsimp [p]
    rw [max_eq_left hneg, min_eq_right zero_le_one]
  have hp_spec : ∀ s ∈ spectrum ℝ H, (p s = 0 ∧ s = 0) ∨ (p s = 1 ∧ 2 * δ ≤ s) := by
    intro s hs
    rcases hgap s hs with rfl | hs_ge
    · exact Or.inl ⟨hp0_zero, rfl⟩
    · have hs2δ : 2 * δ ≤ s := by
        dsimp [δ] at *
        linarith [show 2 * (1 / (8 * C)) = 1 / (4 * C) by ring]
      have hp1 : 1 ≤ (s - δ) / δ := (one_le_div hδ_pos).mpr (by linarith)
      refine Or.inr ⟨?_, hs2δ⟩
      dsimp [p]
      rw [max_eq_right (zero_le_one.trans hp1), min_eq_left hp1]
  let P : AdjointableEnd A E := cfc p H
  let Q : AdjointableEnd A E := cfc q H
  have hP_sa : IsSelfAdjoint P := cfc_predicate p H
  have hQ_sa : IsSelfAdjoint Q := cfc_predicate q H
  have hP_idem : P * P = P := by
    rw [← cfc_mul p p H hp_cont.continuousOn hp_cont.continuousOn]
    refine cfc_congr fun s hs ↦ ?_
    rcases hp_spec s hs with ⟨hp0, _⟩ | ⟨hp1, _⟩
    · rw [hp0, mul_zero]
    · rw [hp1, mul_one]
  have hHP : H * P = H := by
    rw [← cfc_id' ℝ H, ← cfc_mul (fun s : ℝ ↦ s) p H continuousOn_id hp_cont.continuousOn]
    refine cfc_congr fun s hs ↦ ?_
    rcases hp_spec s hs with ⟨hp0, hs0⟩ | ⟨hp1, _⟩
    · rw [hp0, hs0, mul_zero]
    · rw [hp1, mul_one]
  have hHQ : H * Q = P := by
    rw [← cfc_id' ℝ H, ← cfc_mul (fun s : ℝ ↦ s) q H continuousOn_id hq_cont.continuousOn]
    refine cfc_congr fun s hs ↦ ?_
    dsimp [q]
    rcases hp_spec s hs with ⟨hp0, hs0⟩ | ⟨hp1, hs2δ⟩
    · rw [hs0, hp0_zero, zero_div, mul_zero]
    · have hs_gt : δ < s := by linarith
      rw [hp1, max_eq_right hs_gt.le]
      field_simp [(hδ_pos.trans hs_gt).ne']
  have hcomm : H * Q = Q * H := by
    have h1 : cfc (fun s : ℝ ↦ s * q s) H = H * Q := by
      rw [cfc_mul (fun s : ℝ ↦ s) q H continuousOn_id hq_cont.continuousOn, cfc_id' ℝ H]
    have h2 : cfc (fun s : ℝ ↦ q s * s) H = Q * H := by
      rw [cfc_mul q (fun s : ℝ ↦ s) H hq_cont.continuousOn continuousOn_id, cfc_id' ℝ H]
    rw [← h1, ← h2]
    exact cfc_congr fun s _ ↦ mul_comm s (q s)
  have hTP : T.comp P = T := by
    ext e
    have hnorm0 : ‖T (P e - e)‖ = 0 := by
      rw [← norm_abs_eq T (P e - e)]
      change ‖H (P e - e)‖ = 0
      rw [map_sub, ← mul_apply H P e, hHP, sub_self, norm_zero]
    have hT0 : T (P e - e) = 0 := norm_eq_zero.mp hnorm0
    rw [map_sub] at hT0
    exact sub_eq_zero.mp hT0
  have hTP_symm : P.comp T.symm = T.symm := by
    have h1 := congrArg symm hTP
    rw [symm_comp, ← AdjointableMap.star_def, hP_sa.star_eq] at h1
    exact h1
  have hTT_QQ : (T.symm.comp T).comp (Q * Q) = P := by
    change (T.symm.comp T) * (Q * Q) = P
    rw [← hH_sq]
    calc (H * H) * (Q * Q) = H * (H * Q) * Q := by simp only [mul_assoc]
      _ = H * (Q * H) * Q := by rw [hcomm]
      _ = (H * Q) * (H * Q) := by simp only [mul_assoc]
      _ = P * P := by rw [hHQ]
      _ = P := hP_idem
  have hQQ_TT : (Q * Q).comp (T.symm.comp T) = P := by
    change (Q * Q) * (T.symm.comp T) = P
    rw [← hH_sq]
    calc (Q * Q) * (H * H) = Q * (Q * H) * H := by simp only [mul_assoc]
      _ = Q * (H * Q) * H := by rw [← hcomm]
      _ = (Q * H) * (Q * H) := by simp only [mul_assoc]
      _ = (H * Q) * (H * Q) := by rw [← hcomm]
      _ = P * P := by rw [hHQ]
      _ = P := hP_idem
  refine ⟨P, Q, ⟨hP_idem, hP_sa⟩, hQ_sa, hTP, hTP_symm, hTT_QQ, hQQ_TT⟩

end ClosedRangeFactor

/-- If `T : AdjointableMap A E F` has closed range in `F`, then `Set.range T.adjoint` is closed
and orthogonally complemented in `E`. -/
theorem isOrthComplemented_range_adjoint_of_isClosed_range (T : AdjointableMap A E F)
    (hclosed : IsClosed (Set.range T)) :
    IsOrthComplemented A (LinearMap.range T.adjoint.toLinearMap).topologicalClosure := by
  obtain ⟨P, Q, hP_proj, _, hTP, hTP_symm, hTT_QQ, _⟩ :=
    exists_spectral_gap_proj_of_isClosed_range T hclosed
  let M : Submodule ℂ E := (LinearMap.range T.adjoint.toLinearMap).topologicalClosure
  have hrange_eq : Set.range P = (M : Set E) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, rfl⟩
      have hpe : P e = T.adjoint (T ((Q * Q) e)) := by
        rw [← hTT_QQ]
        rfl
      rw [hpe]
      exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (T ((Q * Q) e)))
    · have hsub : (LinearMap.range T.adjoint.toLinearMap : Set E) ⊆ Set.range P := by
        rintro _ ⟨x, rfl⟩
        exact ⟨T.adjoint x, show P (T.adjoint x) = T.adjoint x by
          rw [← symm_apply T x, ← comp_apply, hTP_symm, symm_apply]⟩
      have hP_closed : IsClosed (Set.range P) := by
        have hker : Set.range P =
            ((LinearMap.ker (1 - P).toContinuousLinearMap.toLinearMap : Submodule ℂ E) :
              Set E) := by
          ext e
          refine ⟨by rintro ⟨x, rfl⟩; change P x - P (P x) = 0; rw [← mul_apply,
            hP_proj.isIdempotentElem, sub_self], fun he ↦ ⟨e, ?_⟩⟩
          change e - P e = 0 at he
          exact (sub_eq_zero.mp he).symm
        rw [hker]
        exact (1 - P).toContinuousLinearMap.isClosed_ker
      have hcl : closure (LinearMap.range T.adjoint.toLinearMap : Set E) ⊆ Set.range P :=
        hP_closed.closure_subset_iff.mpr hsub
      dsimp [M]
      exact hcl
  intro x
  have hxP : P x ∈ M := by
    rw [← SetLike.mem_coe, ← hrange_eq]
    exact ⟨x, rfl⟩
  have hxn : x - P x ∈ orthoCompl A (M : Set E) := by
    rw [mem_orthoCompl_closure_range_adjoint_iff, map_sub, ← comp_apply, hTP, sub_self]
  exact ⟨P x, hxP, x - P x, hxn, (add_sub_cancel (P x) x).symm⟩

/-- **Douglas factorization theorem in Hilbert `C*`-modules**: when `T : AdjointableMap A E F`
has closed range, operator majorization `T' (T')* ≤ l • (T T*)`, adjoint norm domination
`‖(T')* x‖ ≤ μ * ‖T* x‖`, adjointable factorization `T' = T ∘ D`, and range inclusion
`R(T') ⊆ R(T)` are all equivalent. -/
theorem douglas_tfae_of_isClosed_range (T : AdjointableMap A E F) (T' : AdjointableMap A G F)
    (hclosed : IsClosed (Set.range T)) :
    List.TFAE [
      ∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm),
      ∃ μ : ℝ, 0 < μ ∧ ∀ x : F, ‖T'.adjoint x‖ ≤ μ * ‖T.adjoint x‖,
      ∃ D : AdjointableMap A G E, T' = T.comp D,
      Set.range T' ⊆ Set.range T
    ] := by
  tfae_have 1 ↔ 2 := majorization_iff_norm_adjoint_le T T'
  tfae_have 3 → 4 := by
    rintro ⟨D, rfl⟩ y ⟨g, rfl⟩
    exact ⟨D g, rfl⟩
  tfae_have 4 → 1 := majorization_of_range_subset T T'
  tfae_have 4 → 3 :=
    (exists_factor_of_range_subset_of_isOrthComplemented T T'
      (isOrthComplemented_range_adjoint_of_isClosed_range T hclosed)).mp
  tfae_have 1 → 3 := by
    rintro ⟨l, hl_pos, hle⟩
    obtain ⟨P, Q, _, hQ_sa, hTP, _, _, hQQ_TT⟩ :=
      exists_spectral_gap_proj_of_isClosed_range T hclosed
    let P_F : AdjointableEnd A F := (T.comp (Q * Q)).comp T.symm
    have hPF_T : P_F.comp T = T := by
      dsimp [P_F]
      rw [comp_assoc, comp_assoc, hQQ_TT, hTP]
    have hPF_star : star P_F = P_F := by
      change P_F.symm = P_F
      dsimp [P_F]
      rw [symm_comp, symm_comp, symm_symm]
      have hQ_star : (Q * Q).symm = Q * Q := by
        change star (Q * Q) = Q * Q
        rw [star_mul, hQ_sa.star_eq]
      rw [hQ_star, comp_assoc]
    let R : AdjointableEnd A F := 1 - P_F
    have hR_star : star R = R := by
      dsimp [R]
      rw [star_sub, star_one, hPF_star]
    have hRT : R.comp T = 0 := by
      ext e
      change (T e - P_F (T e)) = 0
      rw [← comp_apply P_F T e, hPF_T, sub_self]
    have hconj0 : R * (T.comp T.symm) * star R = 0 := by
      have h1 : R * (T.comp T.symm) = 0 := by
        change (R.comp T).comp T.symm = 0
        rw [hRT]
        ext; simp
      rw [h1, zero_mul]
    have hconj_le : R * (T'.comp T'.symm) * star R ≤ 0 := by
      have h1 := CStarAlgebra.conjugate_le_conjugate R hle
      rw [mul_smul_comm, smul_mul_assoc, hconj0, smul_zero] at h1
      exact h1
    have hconj_nn : 0 ≤ R * (T'.comp T'.symm) * star R :=
      CStarAlgebra.conjugate_nonneg_of_nonneg' R (comp_symm_nonneg T')
    have hconj_eq0 : R * (T'.comp T'.symm) * star R = 0 :=
      le_antisymm hconj_le hconj_nn
    let W : AdjointableMap A G F := R.comp T'
    have hW_symm : W.comp W.symm = 0 := by
      have hrew : W.comp W.symm = R * (T'.comp T'.symm) * star R := by
        ext x
        simp only [W, comp_apply, symm_apply, mul_apply]
        change R (T' (T'.adjoint (R.symm x))) = R (T' (T'.adjoint ((star R) x)))
        rfl
      rw [hrew, hconj_eq0]
    have hW_adj : ∀ y : F, W.adjoint y = 0 := fun y ↦ by
      refine inner_self (A := A).mp ?_
      rw [← inner_comp_symm_self W y, hW_symm]
      simp
    have hW_zero : W = 0 := by
      ext g
      refine inner_self (A := A).mp ?_
      change ⟪W g, W g⟫_A = 0
      rw [W.inner_map_left, hW_adj (W g), inner_zero_right]
    refine ⟨((Q * Q).comp T.symm).comp T', ?_⟩
    ext g
    have hg : W g = 0 := by rw [hW_zero]; rfl
    change T' g - P_F (T' g) = 0 at hg
    rw [sub_eq_zero.mp hg]
    rfl
  tfae_finish

end Douglas

end AdjointableMap

end CStarModule
