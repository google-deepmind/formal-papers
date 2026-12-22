module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.OperatorAlgebraClassification.DyadicFactor
import PaperLib.Analysis.OperatorAlgebraClassification.FiberBorelGluing
import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Basic
import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Functoriality
import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.SpatialDecomposition
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition

/-!
# Connes–Haagerup Classification of Injective von Neumann Algebras

This module states the canonical Connes–Haagerup megatheorem on separable Hilbert spaces —
equivalence of injectivity and approximate finite-dimensionality (`IsInjective ↔ IsAFD`) — and
proves under standard Lean axioms the uniqueness up to $*$-isomorphism of injective Type
$\mathrm{II}_1$ and Type
$\mathrm{II}_\infty$ factors, together with standard `@[megatheorem_corollary]` consequences and
unmarked (under standard Lean axioms) base-case and hypothesis-sharpness witnesses.

## Main declarations

* Base-case (under standard Lean axioms) and hypothesis-sharpness witnesses (unmarked, zero
  `.megatheoremAx`):
  `VonNeumannAlgebra.isProjectionCentral_of_isFactor`,
  `VonNeumannAlgebra.isEmpty_starAlgEquiv_top_euclideanSpace_of_ne`,
  `VonNeumannAlgebra.exists_separable_injective_afd_typeI_factors_not_starAlgEquiv`,
  `VonNeumannAlgebra.isEmpty_starAlgEquiv_top_euclideanSpace_top_lp_nat`,
  `VonNeumannAlgebra.separable_base_cases_isInjective_and_isAFD`,
  `VonNeumannAlgebra.not_isAFD_top_of_not_separableSpace`,
  `VonNeumannAlgebra.nonSeparable_injective_not_isAFD_sharpness`,
  `VonNeumannAlgebra.freeGroupTwo_isProjectionCentral_and_not_isInjective`.
* Proved (under standard Lean axioms) uniqueness theorems (unmarked, zero `.megatheoremAx`):
  `VonNeumannAlgebra.connes_injective_typeII1_factor_unique`,
  `VonNeumannAlgebra.connes_injective_typeIIInfty_factor_unique`.
* Canonical `megatheorem` pillar:
  `VonNeumannAlgebra.connes_haagerup_isInjective_iff_isAFD`.
* Standard `@[megatheorem_corollary]` consequences:
  `VonNeumannAlgebra.amenable_of_isAFD_groupVonNeumannAlgebra`,
  `VonNeumannAlgebra.isAFD_typeII_factor_unique`,
  `VonNeumannAlgebra.not_isAFD_groupVonNeumannAlgebra_freeGroup_and_fin_two`.
-/

public section

open scoped ENNReal InnerProductSpace
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

/-! ### Section 1: Base-Case (under standard Lean axioms) and Hypothesis-Sharpness Witnesses -/

section StandardAxiomsWitnesses

/-- Every concrete factor `M : VonNeumannAlgebra H` on a nontrivial Hilbert space `H` is
projection-central: $1_M \ne 0$ and the only central $*$-projections in `M` are $0$ and $1_M$. -/
theorem isProjectionCentral_of_isFactor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : M.IsFactor) : StarProjection.IsProjectionCentral M := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  rw [StarProjection.isProjectionCentral_iff]
  refine ⟨fun h10 ↦ hv ?_, fun z hz ↦ ?_⟩
  · have hval : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h10
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hval
  · have hz_center : z.val ∈ M.center :=
      mem_center_iff.mpr ⟨z.property, mem_commutant_iff.mpr fun x hx ↦
        congrArg Subtype.val (hz.mul_comm ⟨x, hx⟩)⟩
    rw [isFactor_iff.mp hM, mem_bot] at hz_center
    obtain ⟨c, hc⟩ := hz_center
    have hz_eq : z = algebraMap ℂ M c := Subtype.ext hc.symm
    have hidem : (c * c) • v = c • v := by
      have hsq : z.val * z.val = z.val := congrArg Subtype.val hz.isStarProjection.isIdempotentElem
      rw [← hc, ← map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hsq
      simpa using congrArg (fun T : H →L[ℂ] H ↦ T v) hsq
    have hmul : c * (c - 1) = 0 := by
      have hsub : (c * c - c) • v = 0 := by rw [sub_smul, hidem, sub_self]
      have hcc : c * c - c = 0 := (smul_eq_zero.mp hsub).resolve_right hv
      linear_combination hcc
    rcases mul_eq_zero.mp hmul with rfl | hc1
    · left; rw [hz_eq, map_zero]
    · right; rw [hz_eq, sub_eq_zero.mp hc1, map_one]

private lemma finrank_top_euclideanSpace (n : ℕ) :
    Module.finrank ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) = n ^ 2 := by
  let H := EuclideanSpace ℂ (Fin n)
  let e₁ : (⊤ : VonNeumannAlgebra H) ≃ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := Subtype.val, invFun := fun T ↦ ⟨T, mem_top⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e₂ : (H →L[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H) :=
    { toFun := ContinuousLinearMap.toLinearMap,
      invFun := LinearMap.toContinuousLinearMap,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_linearMap, finrank_euclideanSpace_fin, sq]

/-- Distinct finite-dimensional matrix factors $\mathcal{B}(\mathbb{C}^m)$ and
$\mathcal{B}(\mathbb{C}^n)$ ($m \neq n$) are not $*$-isomorphic. -/
theorem isEmpty_starAlgEquiv_top_euclideanSpace_of_ne {m n : ℕ} (hmn : m ≠ n) :
    IsEmpty ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin m))) ≃⋆ₐ[ℂ]
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) :=
  ⟨fun e ↦ by
    have hfr := e.toAlgEquiv.toLinearEquiv.finrank_eq
    rw [finrank_top_euclideanSpace, finrank_top_euclideanSpace] at hfr
    exact hmn (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hfr)⟩

/-- **Type $\mathrm{II}_1$ hypothesis sharpness (under standard Lean axioms):** there exist two
separable, injective,
approximately finite-dimensional Type $\mathrm{I}$ factors — namely $\mathcal{B}(\mathbb{C}^1)$
and $\mathcal{B}(\mathbb{C}^2)$ — which are not $*$-isomorphic. Thus the Type $\mathrm{II}_1$
hypothesis in Connes's uniqueness theorem cannot be dropped. -/
theorem exists_separable_injective_afd_typeI_factors_not_starAlgEquiv :
    ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧
      SeparableSpace (EuclideanSpace ℂ (Fin m)) ∧
      SeparableSpace (EuclideanSpace ℂ (Fin n)) ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin m))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin m))).IsAFD ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin m))).IsFactor ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsAFD ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsFactor ∧
      IsEmpty ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin m))) ≃⋆ₐ[ℂ]
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) :=
  ⟨1, 2, le_rfl, by omega, inferInstance, inferInstance,
    isInjective_top, isAFD_top_of_finiteDimensional, isFactor_top,
    isInjective_top, isAFD_top_of_finiteDimensional, isFactor_top,
    isEmpty_starAlgEquiv_top_euclideanSpace_of_ne (by decide)⟩

/-- For every `n : ℕ`, the finite-dimensional Type $\mathrm{I}_n$ factor
$\mathcal{B}(\mathbb{C}^n)$ is not $*$-isomorphic to the infinite-dimensional Type
$\mathrm{I}_\infty$ factor $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem isEmpty_starAlgEquiv_top_euclideanSpace_top_lp_nat (n : ℕ) :
    IsEmpty ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ≃⋆ₐ[ℂ]
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin_clm : FiniteDimensional ℂ
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have hfin_dom : FiniteDimensional ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) :=
    Module.Finite.of_injective (⊤ : VonNeumannAlgebra _).toStarSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  have hfin_cod : FiniteDimensional ℂ (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    Module.Finite.equiv e.toAlgEquiv.toLinearEquiv
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  let ev : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun T ↦ T.val e₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let u : ℕ → (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    fun k ↦ ⟨InnerProductSpace.rankOne ℂ (lp.single 2 k 1) e₀, mem_top⟩
  have hcomp : ev ∘ u = fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 := by
    funext k
    change InnerProductSpace.rankOne ℂ (lp.single 2 k 1) e₀ e₀ = _
    rw [InnerProductSpace.rankOne_apply, lp.inner_single_left]; simp [e₀]
  have hli : LinearIndependent ℂ u :=
    LinearIndependent.of_comp ev (hcomp ▸ lp.linearIndependent_single_one)
  have : Finite ℕ := Cardinal.mk_lt_aleph0_iff.mp hli.lt_aleph0_of_finiteDimensional
  exact not_finite ℕ

/-- **Under standard Lean axioms, separable base cases:** on the separable Hilbert spaces
$\mathbb{C}^n$,
$\mathbb{C}^2$, and $\ell^2(\mathbb{N})$, the matrix algebras $\mathcal{B}(\mathbb{C}^n)$, the
non-factor diagonal algebra `diagVonNeumannAlgebra`, and the Type $\mathrm{I}_\infty$ factor
$\mathcal{B}(\ell^2(\mathbb{N}))$ are all both injective and approximately finite-dimensional. -/
theorem separable_base_cases_isInjective_and_isAFD (n : ℕ) :
    (SeparableSpace (EuclideanSpace ℂ (Fin n)) ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsInjective ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsAFD) ∧
    (SeparableSpace (EuclideanSpace ℂ (Fin 2)) ∧
      diagVonNeumannAlgebra.IsInjective ∧ diagVonNeumannAlgebra.IsAFD ∧
      ¬ diagVonNeumannAlgebra.IsFactor) ∧
    (SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).IsInjective ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).IsAFD) :=
  ⟨⟨inferInstance, isInjective_and_isAFD_top_euclideanSpace n⟩,
    ⟨inferInstance, isInjective_and_isAFD_and_not_isFactor_diagVonNeumannAlgebra⟩,
    ⟨lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤), isInjective_and_isAFD_top_lp_nat⟩⟩

/-- **Under standard Lean axioms, non-separable sharpness (general):** on any non-separable
complex Hilbert space
`H`, the full operator algebra $\mathcal{B}(H) = \top$ is not approximately finite-dimensional
(every increasing sequence of finite-dimensional $*$-subalgebras preserves a proper nonzero
separable closed subspace). -/
theorem not_isAFD_top_of_not_separableSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : ¬ SeparableSpace H) :
    ¬ (⊤ : VonNeumannAlgebra H).IsAFD := by
  open scoped Pointwise in
  intro ⟨F, hmono, hfin, hgen⟩
  have hnt : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hH inferInstance
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let ev (n : ℕ) : F n →ₗ[ℂ] H :=
    { toFun := fun T ↦ T.val v₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let K₀ : Submodule ℂ H :=
    { carrier := ⋃ n : ℕ, (LinearMap.range (ev n) : Set H)
      zero_mem' := Set.mem_iUnion.mpr ⟨0, ⟨0, by simp [ev]⟩⟩
      add_mem' := fun {x y} hx hy ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨m, ⟨T, rfl⟩⟩
        rcases Set.mem_iUnion.mp hy with ⟨k, ⟨S, rfl⟩⟩
        refine Set.mem_iUnion.mpr ⟨max m k,
          ⟨⟨T.val + S.val,
            add_mem (hmono (le_max_left m k) T.property) (hmono (le_max_right m k) S.property)⟩,
            by simp [ev]⟩⟩
      smul_mem' := fun c {x} hx ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨m, ⟨T, rfl⟩⟩
        exact Set.mem_iUnion.mpr ⟨m, ⟨⟨c • T.val, (F m).smul_mem T.property c⟩, by simp [ev]⟩⟩ }
  let K : Submodule ℂ H := K₀.topologicalClosure
  have hK_closed : IsClosed (K : Set H) := K₀.isClosed_topologicalClosure
  have _ : CompleteSpace K := hK_closed.completeSpace_coe
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hv₀_K : v₀ ∈ K := K₀.le_topologicalClosure (Set.mem_iUnion.mpr ⟨0, ⟨1, by simp [ev]⟩⟩)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hsep_n (n : ℕ) : SeparableSpace (LinearMap.range (ev n)) := by
      have _ := hfin n
      have _ : FiniteDimensional ℂ (LinearMap.range (ev n)) := LinearMap.finiteDimensional_range _
      have _ : ProperSpace (LinearMap.range (ev n)) := FiniteDimensional.proper ℂ _
      infer_instance
    choose D hD_count hD_dense using fun n ↦ (hsep_n n).exists_countable_dense
    let U : Set H := ⋃ n : ℕ, Subtype.val '' D n
    refine hH ⟨U, Set.countable_iUnion fun n ↦ (hD_count n).image Subtype.val, ?_⟩
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hxK : x ∈ closure (K₀ : Set H) := by
      change x ∈ (K : Set H); rw [htop]; trivial
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure hxK
    rcases Set.mem_iUnion.mp hy with ⟨n, hy_n⟩
    have hyD : (⟨y, hy_n⟩ : LinearMap.range (ev n)) ∈ closure (D n) := by
      rw [(hD_dense n).closure_eq]; trivial
    have him := image_closure_subset_closure_image continuous_subtypeVal
      (Set.mem_image_of_mem Subtype.val hyD)
    exact closure_mono (Set.subset_iUnion (fun k ↦ Subtype.val '' D k) n) him
  have hw_exists : ∃ w ∈ Kᗮ, w ≠ 0 := by
    by_contra hall; push Not at hall
    apply hK_ne_top
    rw [eq_top_iff]
    intro x _
    have hsub : x - K.starProjection x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h0 : x - K.starProjection x = 0 := hall _ hsub
    have hEq : x = K.starProjection x := sub_eq_zero.mp h0
    rw [hEq]; exact Submodule.starProjection_apply_mem K x
  obtain ⟨w, hw_orth, hw0⟩ := hw_exists
  have hinv {m : ℕ} {T : H →L[ℂ] H} (hT : T ∈ F m) : ∀ x ∈ K, T x ∈ K := fun x hx ↦ by
    have hmap : T '' (K₀ : Set H) ⊆ (K₀ : Set H) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases Set.mem_iUnion.mp hy with ⟨k, ⟨S, rfl⟩⟩
      exact Set.mem_iUnion.mpr ⟨max m k,
        ⟨⟨T * S.val,
          mul_mem (hmono (le_max_left m k) hT) (hmono (le_max_right m k) S.property)⟩, rfl⟩⟩
    exact closure_mono hmap (image_closure_subset_closure_image T.continuous
      (Set.mem_image_of_mem T hx))
  let P : H →L[ℂ] H := K.starProjection
  have hproj_zero {z : H} (hz : z ∈ Kᗮ) : P z = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero K.zero_mem fun y hy ↦ by
      rw [sub_zero]; exact (Submodule.mem_orthogonal' K _).mp hz y hy
  have hP_comm : P ∈ Set.centralizer (⋃ n : ℕ, (F n : Set (H →L[ℂ] H))) := by
    intro T hT
    rcases Set.mem_iUnion.mp hT with ⟨m, hTm⟩
    ext x
    change T (P x) = P (T x)
    have h1 : P x ∈ K := Submodule.starProjection_apply_mem K x
    have h2 : x - P x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hTPx : T (P x) ∈ K := hinv hTm _ h1
    have hTorth : T (x - P x) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hstar : star T ∈ F m := star_mem hTm
      have hadj : ⟪y, T (x - P x)⟫_ℂ = ⟪(star T) y, x - P x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left T (x - P x) y).symm
      rw [hadj]
      exact (Submodule.mem_orthogonal K _).mp h2 _ (hinv hstar y hy)
    have hsplit : T x = T (P x) + T (x - P x) := by rw [← map_add, add_sub_cancel]
    rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.mpr hTPx, hproj_zero hTorth, add_zero]
  have hS_star : star (⋃ n : ℕ, (F n : Set (H →L[ℂ] H))) ⊆
      ⋃ n : ℕ, (F n : Set (H →L[ℂ] H)) := by
    rintro T hT
    rcases Set.mem_iUnion.mp hT with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, by simpa using star_mem (r := star T) hn⟩
  have hP_mem_bot : P ∈ (⊥ : VonNeumannAlgebra H) := by
    rw [← VonNeumannAlgebra.commutant_top, ← hgen, VonNeumannAlgebra.mem_commutant_iff]
    intro T hT
    change T ∈ (VonNeumannAlgebra.adjoin
      (⋃ n : ℕ, (F n : Set (H →L[ℂ] H))) : Set (H →L[ℂ] H)) at hT
    rw [VonNeumannAlgebra.coe_adjoin_of_star_subset hS_star] at hT
    exact (hT P hP_comm).symm
  rw [VonNeumannAlgebra.mem_bot] at hP_mem_bot
  obtain ⟨c, hc⟩ := hP_mem_bot
  have hc1 : c = 1 := by
    have hPv : P v₀ = v₀ := Submodule.starProjection_eq_self_iff.mpr hv₀_K
    rw [← hc, Algebra.algebraMap_eq_smul_one] at hPv
    have hsub : (c - 1) • v₀ = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hPv
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  have hPw : P w = 0 := hproj_zero hw_orth
  rw [← hc, hc1, map_one] at hPw
  exact hw0 hPw

/-- **Connes–Haagerup separability sharpness (under standard Lean axioms):** on the non-separable
Hilbert space
$\ell^2(\mathcal{P}(\mathbb{N}))$, $\mathcal{B}(\ell^2(\mathcal{P}(\mathbb{N}))) = \top$ is
injective yet not approximately finite-dimensional, refuting `IsInjective ↔ IsAFD` without
`[SeparableSpace H]`. -/
theorem nonSeparable_injective_not_isAFD_sharpness :
    ¬ SeparableSpace (lp (fun _ : Set ℕ ↦ ℂ) 2) ∧
      (⊤ : VonNeumannAlgebra (lp (fun _ : Set ℕ ↦ ℂ) 2)).IsInjective ∧
      ¬ (⊤ : VonNeumannAlgebra (lp (fun _ : Set ℕ ↦ ℂ) 2)).IsAFD := by
  have hnotsep : ¬ SeparableSpace (lp (fun _ : Set ℕ ↦ ℂ) 2) := by
    intro hsep
    obtain ⟨D, hD_count, hD_dense⟩ := hsep.exists_countable_dense
    let e (S : Set ℕ) : lp (fun _ : Set ℕ ↦ ℂ) 2 := lp.single 2 S 1
    have hdist {S T : Set ℕ} (hST : S ≠ T) : (1 : ℝ) ≤ dist (e S) (e T) := by
      rw [dist_eq_norm]
      have hle := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (e S - e T) S
      have hval : (e S - e T) S = 1 := by
        classical
        simp [e, lp.single_apply, hST]
      rw [hval, norm_one] at hle
      exact hle
    have hex (S : Set ℕ) : ∃ g ∈ D, dist g (e S) < (1 / 2 : ℝ) := by
      have hmem := Metric.mem_closure_iff.mp
        (by rw [hD_dense.closure_eq]; trivial : e S ∈ closure D) (1 / 2) (by norm_num)
      obtain ⟨g, hgD, hgd⟩ := hmem
      exact ⟨g, hgD, by rwa [dist_comm]⟩
    choose g hgD hgd using hex
    have hinj : Function.Injective (fun S : Set ℕ ↦ (⟨g S, hgD S⟩ : D)) := fun S T hST ↦ by
      by_contra hne
      have hg_eq : g S = g T := congrArg Subtype.val hST
      have h1 := hdist hne
      have h2 : dist (e S) (e T) < 1 := calc
        dist (e S) (e T) ≤ dist (e S) (g S) + dist (g T) (e T) := by
          rw [hg_eq]; exact dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hgd S) (hgd T)
        _ = 1 := by norm_num
      linarith
    have _ : Countable D := hD_count.to_subtype
    have _ : Countable (Set ℕ) := hinj.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  exact ⟨hnotsep, isInjective_top, not_isAFD_top_of_not_separableSpace hnotsep⟩

/-- **Under standard Lean axioms, non-injective factor witness $L(\mathbb{F}_2)$:** acting on the
separable Hilbert
space $\ell^2(\mathbb{F}_2)$, the free group factor $L(\mathbb{F}_2)$ is projection-central,
infinite-dimensional, admits a faithful tracial state, and is not injective. -/
theorem freeGroupTwo_isProjectionCentral_and_not_isInjective :
    SeparableSpace (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) ∧
      StarProjection.IsProjectionCentral (groupVonNeumannAlgebra (FreeGroup (Fin 2))) ∧
      ¬ FiniteDimensional ℂ (groupVonNeumannAlgebra (FreeGroup (Fin 2))) ∧
      (groupTrace (FreeGroup (Fin 2))).IsTracialState ∧
      (groupTrace (FreeGroup (Fin 2))).IsFaithful ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsInjective := by
  obtain ⟨hsep, hinf, hfac, htr, hfaith, hninj⟩ := freeGroupTwo_factor_sharpness
  have hnt : Nontrivial (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) :=
    ⟨⟨groupDelta (1 : FreeGroup (Fin 2)), 0, fun h0 ↦ by
      have h1 := congrArg (fun ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 ↦ ξ 1) h0
      classical
      rw [groupDelta_eq_single, lp.single_apply_self] at h1
      exact one_ne_zero h1⟩⟩
  exact ⟨hsep, isProjectionCentral_of_isFactor hfac, hinf, htr, hfaith, hninj⟩

end StandardAxiomsWitnesses

/-! ### Section 2: Canonical Connes–Haagerup Megatheorems and Corollaries -/

section ConnesHaagerupMegatheorems

/-- **Connes–Haagerup theorem** (Connes 1976, *Ann. of Math.* 104(1), 73–115; Haagerup 1987,
*Acta Math.* 158, 95–148): a concrete von Neumann algebra `M` acting on a separable complex Hilbert
space `H` is injective if and only if it is approximately finite-dimensional. -/
theorem connes_haagerup_isInjective_iff_isAFD.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.IsAFD :=
  isInjective_iff_isAFD_univ M

section ConnesFactorII1_MLluqZnh

/-- **Connes's uniqueness theorem for injective Type $\mathrm{II}_1$ factors** (Connes 1976,
*Ann. of Math.* 104(1), 73–115, Theorem 7.1): any two injective Type $\mathrm{II}_1$ factors acting
on separable complex Hilbert spaces are $*$-isomorphic. -/
theorem connes_injective_typeII1_factor_unique.{u, v}
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SeparableSpace H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SeparableSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsInjective) (h₂ : M₂.IsInjective)
    {D₁ : M₁ → ℝ≥0∞} {D₂ : M₂ → ℝ≥0∞}
    (hT₁ : StarProjection.IsTypeII1Factor M₁ D₁)
    (hT₂ : StarProjection.IsTypeII1Factor M₂ D₂) :
    Nonempty (M₁ ≃⋆ₐ[ℂ] M₂) := by
  exact connes_injective_typeII1_factor_unique_aux h₁ h₂ hT₁ hT₂

end ConnesFactorII1_MLluqZnh

/-- **Connes's uniqueness theorem for injective Type $\mathrm{II}_\infty$ factors** (Connes 1976,
*Ann. of Math.* 104(1), 73–115, Corollary 7.2): any two injective Type $\mathrm{II}_\infty$ factors
acting on separable complex Hilbert spaces are $*$-isomorphic. -/
theorem connes_injective_typeIIInfty_factor_unique.{u, v}
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SeparableSpace H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SeparableSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsInjective) (h₂ : M₂.IsInjective)
    {D₁ : M₁ → ℝ≥0∞} {D₂ : M₂ → ℝ≥0∞}
    (hT₁ : StarProjection.IsTypeIIInftyFactor M₁ D₁)
    (hT₂ : StarProjection.IsTypeIIInftyFactor M₂ D₂) :
    Nonempty (M₁ ≃⋆ₐ[ℂ] M₂) := by
  obtain ⟨_, proj₁, iso₁, _, hDe₁, hcol₁⟩ :=
    exists_unit_columnPartition_of_isTypeIIInftyFactor hT₁
  obtain ⟨_, proj₂, iso₂, _, hDe₂, hcol₂⟩ :=
    exists_unit_columnPartition_of_isTypeIIInftyFactor hT₂
  have hDproj₁ : D₁ (proj₁ 0) = 1 := hcol₁.proj_zero.symm ▸ hDe₁
  have hDproj₂ : D₂ (proj₂ 0) = 1 := hcol₂.proj_zero.symm ▸ hDe₂
  obtain ⟨_, _, hinj₁, hII1₁⟩ :=
    isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one h₁ hT₁
      (hcol₁.isStarProjection_proj 0) hDproj₁
  obtain ⟨_, _, hinj₂, hII1₂⟩ :=
    isInjective_and_isTypeII1Factor_corner_of_dimension_eq_one h₂ hT₂
      (hcol₂.isStarProjection_proj 0) hDproj₂
  obtain ⟨φ₁⟩ := starAlgEquiv_lpMatrixVNA_corner M₁ proj₁ iso₁
    hcol₁.isStarProjection_proj (fun _ _ hij ↦ hcol₁.orthog_proj hij) hcol₁.hasSum_proj
    hcol₁.star_iso_mul_self hcol₁.iso_mul_star_self
  obtain ⟨φ₂⟩ := starAlgEquiv_lpMatrixVNA_corner M₂ proj₂ iso₂
    hcol₂.isStarProjection_proj (fun _ _ hij ↦ hcol₂.orthog_proj hij) hcol₂.hasSum_proj
    hcol₂.star_iso_mul_self hcol₂.iso_mul_star_self
  obtain ⟨θ⟩ := connes_injective_typeII1_factor_unique hinj₁ hinj₂ hII1₁ hII1₂
  obtain ⟨ψ⟩ := lpMatrixVNA_starAlgEquiv θ
  exact ⟨(φ₁.trans ψ).trans φ₂.symm⟩

/-- If a countable discrete group $G$ has an approximately finite-dimensional group von Neumann
algebra $L(G)$, then $G$ is amenable. -/
theorem amenable_of_isAFD_groupVonNeumannAlgebra {G : Type*} [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] (hG : (groupVonNeumannAlgebra G).IsAFD) :
    Amenable G := by
  have : SeparableSpace (lp (fun _ : G ↦ ℂ) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  exact amenable_of_isInjective_groupVonNeumannAlgebra
    ((connes_haagerup_isInjective_iff_isAFD _).mpr hG)

/-- Any two approximately finite-dimensional Type $\mathrm{II}_1$ factors (or any two AFD
Type $\mathrm{II}_\infty$ factors) on separable complex Hilbert spaces are $*$-isomorphic, and any
two injective Type $\mathrm{II}_1$ factors on separable Hilbert spaces are both AFD and
$*$-isomorphic. -/
theorem isAFD_typeII_factor_unique
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SeparableSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SeparableSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    {D₁ : M₁ → ℝ≥0∞} {D₂ : M₂ → ℝ≥0∞} :
    (M₁.IsAFD → M₂.IsAFD →
      StarProjection.IsTypeII1Factor M₁ D₁ → StarProjection.IsTypeII1Factor M₂ D₂ →
      Nonempty (M₁ ≃⋆ₐ[ℂ] M₂)) ∧
    (M₁.IsAFD → M₂.IsAFD →
      StarProjection.IsTypeIIInftyFactor M₁ D₁ → StarProjection.IsTypeIIInftyFactor M₂ D₂ →
      Nonempty (M₁ ≃⋆ₐ[ℂ] M₂)) ∧
    (M₁.IsInjective → M₂.IsInjective →
      StarProjection.IsTypeII1Factor M₁ D₁ → StarProjection.IsTypeII1Factor M₂ D₂ →
      M₁.IsAFD ∧ M₂.IsAFD ∧ Nonempty (M₁ ≃⋆ₐ[ℂ] M₂)) :=
  ⟨fun h₁ h₂ hT₁ hT₂ ↦ connes_injective_typeII1_factor_unique
      ((connes_haagerup_isInjective_iff_isAFD M₁).mpr h₁)
      ((connes_haagerup_isInjective_iff_isAFD M₂).mpr h₂) hT₁ hT₂,
   fun h₁ h₂ hT₁ hT₂ ↦ connes_injective_typeIIInfty_factor_unique
      ((connes_haagerup_isInjective_iff_isAFD M₁).mpr h₁)
      ((connes_haagerup_isInjective_iff_isAFD M₂).mpr h₂) hT₁ hT₂,
   fun h₁ h₂ hT₁ hT₂ ↦
      ⟨(connes_haagerup_isInjective_iff_isAFD M₁).mp h₁,
       (connes_haagerup_isInjective_iff_isAFD M₂).mp h₂,
       connes_injective_typeII1_factor_unique h₁ h₂ hT₁ hT₂⟩⟩

/-- **Non-hyperfiniteness of free group factors and $L(\mathbb{F}_2)$ summary:** for every
countable type `α` with at least two elements, $L(\mathbb{F}_\alpha)$ is not AFD; in particular,
$L(\mathbb{F}_2)$ on $\ell^2(\mathbb{F}_2)$ is a separable, projection-central,
infinite-dimensional factor admitting a faithful tracial state that is neither injective nor
approximately finite-dimensional. -/
theorem not_isAFD_groupVonNeumannAlgebra_freeGroup_and_fin_two.{u} :
    (∀ (α : Type u) [Countable α] [Nontrivial α],
      ¬ (groupVonNeumannAlgebra (FreeGroup α)).IsAFD) ∧
      (SeparableSpace (lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2) ∧
        (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsFactor ∧
        StarProjection.IsProjectionCentral (groupVonNeumannAlgebra (FreeGroup (Fin 2))) ∧
        ¬ FiniteDimensional ℂ (groupVonNeumannAlgebra (FreeGroup (Fin 2))) ∧
        (groupTrace (FreeGroup (Fin 2))).IsTracialState ∧
        (groupTrace (FreeGroup (Fin 2))).IsFaithful ∧
        ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsInjective ∧
        ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsAFD) := by
  have hall : ∀ (α : Type u) [Countable α] [Nontrivial α],
      ¬ (groupVonNeumannAlgebra (FreeGroup α)).IsAFD := fun α _ _ h ↦ by
    have : Countable (FreeGroup α) :=
      Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
    have : SeparableSpace (lp (fun _ : FreeGroup α ↦ ℂ) 2) :=
      lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    exact not_isInjective_groupVonNeumannAlgebra_freeGroup
      ((connes_haagerup_isInjective_iff_isAFD _).mpr h)
  obtain ⟨hsep, hpc, hinf, htr, hfaith, hninj⟩ :=
    freeGroupTwo_isProjectionCentral_and_not_isInjective
  refine ⟨hall, hsep, isFactor_groupVonNeumannAlgebra_freeGroup, hpc, hinf, htr, hfaith, hninj,
    fun h ↦ hninj ((connes_haagerup_isInjective_iff_isAFD _).mpr h)⟩

end ConnesHaagerupMegatheorems

end VonNeumannAlgebra
