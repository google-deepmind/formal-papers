module

public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.Defs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Scalar Extension for Bivariate Polynomial Interpolation

Invariance of bivariate polynomial space dimensions, `n`-independence, `n`-poisedness, and
uniqueness of `1`-dimensional vanishing curves under arbitrary field extensions `L / K`.

## Main definitions

* `PaperLib.PlaneInterpolation.embedPoint`: coordinatewise embedding `K^2 → L^2` induced by
  `algebraMap K L`.
* `PaperLib.PlaneInterpolation.mapRestrictTotalDegree`: semilinear degree-bounded polynomial map
  `Π_k(K) →ₛₗ[algebraMap K L] Π_k(L)`.

## Main results

* `PaperLib.PlaneInterpolation.eval_map_embedPoint`: compatibility of bivariate polynomial
  evaluation with `MvPolynomial.map (algebraMap K L)` and `embedPoint`.
* `PaperLib.PlaneInterpolation.finrank_range_evalMap_embedPoint`,
  `PaperLib.PlaneInterpolation.finrank_vanishingSubspace_embedPoint`: invariance of evaluation
  rank and vanishing-subspace dimension under field extensions.
* `PaperLib.PlaneInterpolation.isIndependent_embedPoint_iff`,
  `PaperLib.PlaneInterpolation.isPoised_embedPoint_iff`: invariance of `n`-independence and
  `n`-poisedness under field extensions.
* `PaperLib.PlaneInterpolation.exists_mem_vanishingSubspace_mul_eq_of_finrank_eq_one`: descent of
  a unique-up-to-scalar curve of degree `≤ k` from `L` down to `K`.

## References

* M. Gasca and J. I. Maeztu, *On Lagrange and Hermite interpolation in ℝ^k*, Numer. Math. 39
  (1982), 1–14, `doi:10.1007/bf01399308`.
* H. Hakopian, K. Jetter, and G. Zimmermann, *The Gasca–Maeztu conjecture for n = 5*, Numer. Math.
  127 (2013), 685–713, `doi:10.1007/s00211-013-0599-4`.
* Hakop Hakopian, Harutyun Kloyan, *On the dimension of spaces of algebraic curves passing
  through $n$-independent nodes*, arXiv:1903.10874 (2019) (source licensed under CC BY 4.0).
-/

open Module

namespace PaperLib.PlaneInterpolation

public section

section PointMap

variable (K L : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- Coordinatewise embedding `(Fin 2 → K) → (Fin 2 → L)` induced by `algebraMap K L`. -/
@[expose] def embedPoint (A : Fin 2 → K) : Fin 2 → L :=
  fun i ↦ algebraMap K L (A i)

/-- Definitional formula for `PaperLib.PlaneInterpolation.embedPoint`. -/
theorem embedPoint_def (A : Fin 2 → K) :
    embedPoint K L A = fun i ↦ algebraMap K L (A i) := rfl

@[simp, grind =]
theorem embedPoint_apply (A : Fin 2 → K) (i : Fin 2) :
    embedPoint K L A i = algebraMap K L (A i) := rfl

variable {K L}

theorem embedPoint_injective [FaithfulSMul K L] : Function.Injective (embedPoint K L) := by
  intro A B h
  ext i
  exact FaithfulSMul.algebraMap_injective K L (congrFun h i)

@[simp, grind =]
theorem eval₂_embedPoint (A : Fin 2 → K) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval₂ (algebraMap K L) (embedPoint K L A) p =
      algebraMap K L (MvPolynomial.eval A p) := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  simp [embedPoint_apply]

theorem eval_map_embedPoint (A : Fin 2 → K) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval (embedPoint K L A) (MvPolynomial.map (algebraMap K L) p) =
      algebraMap K L (MvPolynomial.eval A p) := by
  rw [MvPolynomial.eval_map, eval₂_embedPoint]

end PointMap

section PolyMap

variable {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- Mapping a polynomial of total degree `≤ k` over `K` gives a polynomial of total degree `≤ k`
over `L`. -/
@[expose] noncomputable def mapRestrictTotalDegree (k : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) K k →ₛₗ[algebraMap K L]
      MvPolynomial.restrictTotalDegree (Fin 2) L k where
  toFun p := ⟨MvPolynomial.map (algebraMap K L) p.val,
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr <|
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans
        ((MvPolynomial.mem_restrictTotalDegree (Fin 2) k p.val).mp p.property)⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.map (algebraMap K L)) p.val q.val)
  map_smul' c p := Subtype.ext <| by
    simp [Algebra.smul_def]

@[simp, grind =]
theorem coe_mapRestrictTotalDegree (k : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) K k) :
    (mapRestrictTotalDegree (L := L) k p : MvPolynomial (Fin 2) L) =
      MvPolynomial.map (algebraMap K L) p.val := rfl

end PolyMap

section FieldExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def evalPointEquiv [DecidableEq L] (X : Finset (Fin 2 → K)) :
    X ≃ X.image (embedPoint K L) where
  toFun x := ⟨embedPoint K L x.val, Finset.mem_image_of_mem _ x.property⟩
  invFun y := ⟨Classical.choose (Finset.mem_image.mp y.property),
    (Classical.choose_spec (Finset.mem_image.mp y.property)).1⟩
  left_inv x := Subtype.ext <| embedPoint_injective
    (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.property))).2
  right_inv y := Subtype.ext
    (Classical.choose_spec (Finset.mem_image.mp y.property)).2

private noncomputable def embedTargetFun [DecidableEq L] (X : Finset (Fin 2 → K)) :
    (X → K) →ₗ[K] (X.image (embedPoint K L) → L) where
  toFun v y := algebraMap K L (v ((evalPointEquiv (L := L) X).symm y))
  map_add' u v := funext fun y ↦ map_add _ _ _
  map_smul' c v := funext fun y ↦ by simp [Algebra.smul_def]

private theorem embedTargetFun_evalMap [DecidableEq L] {k : ℕ} (X : Finset (Fin 2 → K))
    (p : MvPolynomial.restrictTotalDegree (Fin 2) K k) :
    evalMap L k (X.image (embedPoint K L)) (mapRestrictTotalDegree k p) =
      embedTargetFun X (evalMap K k X p) := by
  ext y
  have hy : embedPoint K L ((evalPointEquiv (L := L) X).symm y).val = y.val :=
    Subtype.ext_iff.mp ((evalPointEquiv (L := L) X).apply_symm_apply y)
  simp only [evalMap_apply, coe_mapRestrictTotalDegree, embedTargetFun, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← hy, eval_map_embedPoint]

private theorem embedTargetFun_linearIndependent [DecidableEq L] {X : Finset (Fin 2 → K)}
    {ι : Type*} {v : ι → (X → K)} (hv : LinearIndependent K v) :
    LinearIndependent L (fun i ↦ embedTargetFun (L := L) X (v i)) := by
  let b := Module.Basis.ofVectorSpace K L
  let proj (α : Module.Basis.ofVectorSpaceIndex K L) :
      (X.image (embedPoint K L) → L) →ₗ[K] (X → K) :=
    { toFun := fun w x ↦ b.coord α (w (evalPointEquiv X x))
      map_add' := fun u w ↦ funext fun x ↦ by simp
      map_smul' := fun c w ↦ funext fun x ↦ by simp }
  rw [linearIndependent_iff']
  intro s c hsum j hj
  apply b.ext_elem
  intro α
  rw [map_zero]
  have hproj := congrArg (proj α) hsum
  rw [map_zero] at hproj
  have hlin : ∑ i ∈ s, b.coord α (c i) • v i = 0 := by
    rw [← hproj]
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, proj, LinearMap.coe_mk,
      AddHom.coe_mk, embedTargetFun, Equiv.symm_apply_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm : c i * algebraMap K L (v i x) = v i x • c i := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsm, map_smul, smul_eq_mul, mul_comm]
  exact linearIndependent_iff'.mp hv s (fun i ↦ b.coord α (c i)) hlin j hj

private theorem isIndependent_iff_finrank_range {F : Type*} [Field F] {n : ℕ}
    {Y : Finset (Fin 2 → F)} :
    IsIndependent F n Y ↔ finrank F (LinearMap.range (evalMap F n Y)) = Y.card := by
  rw [isIndependent_iff_surjective_evalMap, ← LinearMap.range_eq_top]
  constructor
  · intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  · intro hfin
    apply Submodule.eq_top_of_finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Evaluation maps over `K` and `L` have the same rank under scalar extension `L / K`. -/
theorem finrank_range_evalMap_embedPoint [DecidableEq L] (k : ℕ) (X : Finset (Fin 2 → K)) :
    finrank L (LinearMap.range (evalMap L k (X.image (embedPoint K L)))) =
      finrank K (LinearMap.range (evalMap K k X)) := by
  classical
  let R_K := LinearMap.range (evalMap K k X)
  let R_L := LinearMap.range (evalMap L k (X.image (embedPoint K L)))
  let b_K := Module.Basis.ofVectorSpace K R_K
  let f : Module.Basis.ofVectorSpaceIndex K R_K → R_L := fun α ↦
    ⟨embedTargetFun X (b_K α).val,
      let p := Classical.choose (b_K α).property
      ⟨mapRestrictTotalDegree k p, by
        rw [embedTargetFun_evalMap, Classical.choose_spec (b_K α).property]⟩⟩
  have hf_ind : LinearIndependent L f := by
    have hcoe : (fun α ↦ (f α : X.image (embedPoint K L) → L)) =
        fun α ↦ embedTargetFun X (b_K α : X → K) := rfl
    have h_ind_K : LinearIndependent K (fun α ↦ (b_K α : X → K)) :=
      b_K.linearIndependent.map' R_K.subtype (Submodule.ker_subtype R_K)
    have h_ind_L := embedTargetFun_linearIndependent (L := L) h_ind_K
    rw [← hcoe] at h_ind_L
    exact LinearIndependent.of_comp R_L.subtype h_ind_L
  have hf_span : ⊤ ≤ Submodule.span L (Set.range f) := by
    intro w _
    obtain ⟨q, hq⟩ := w.property
    let b_mon := MvPolynomial.basisRestrictTotalDegree (Fin 2) L k
    have hmem : ∀ s : {s : Fin 2 →₀ ℕ // s.degree ≤ k},
        (⟨evalMap L k (X.image (embedPoint K L)) (b_mon s),
          ⟨_, rfl⟩⟩ : R_L) ∈ Submodule.span L (Set.range f) := by
      intro s
      let ms : MvPolynomial.restrictTotalDegree (Fin 2) K k :=
        MvPolynomial.basisRestrictTotalDegree (Fin 2) K k s
      have hms_map : mapRestrictTotalDegree (L := L) k ms = b_mon s := by
        ext1
        simp [ms, b_mon]
      let yK : R_K := ⟨evalMap K k X ms, ⟨ms, rfl⟩⟩
      have hyK_eq : yK = ∑ α ∈ (b_K.repr yK).support, b_K.repr yK α • b_K α := by
        conv_lhs => rw [← b_K.linearCombination_repr yK, Finsupp.linearCombination_apply]
        rfl
      have hyL : (⟨evalMap L k (X.image (embedPoint K L)) (b_mon s), ⟨_, rfl⟩⟩ : R_L) =
          ∑ α ∈ (b_K.repr yK).support, algebraMap K L (b_K.repr yK α) • f α := by
        ext1
        have heval : evalMap L k (X.image (embedPoint K L)) (b_mon s) =
            embedTargetFun X yK.val := by
          rw [← hms_map, embedTargetFun_evalMap]
        change evalMap L k (X.image (embedPoint K L)) (b_mon s) =
          (∑ α ∈ (b_K.repr yK).support, algebraMap K L (b_K.repr yK α) • f α).val
        rw [heval]
        have hyK_coe : yK.val = ∑ α ∈ (b_K.repr yK).support, b_K.repr yK α • (b_K α : X → K) := by
          simpa using congrArg Subtype.val hyK_eq
        rw [hyK_coe, map_sum]
        simp only [Submodule.coe_sum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul]
        ext y
        simp [embedTargetFun, Algebra.smul_def, f]
      rw [hyL]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    have hq_span : q = ∑ s ∈ (b_mon.repr q).support, b_mon.repr q s • b_mon s := by
      conv_lhs => rw [← b_mon.linearCombination_repr q, Finsupp.linearCombination_apply]
      rfl
    have hw_eq : w = ∑ s ∈ (b_mon.repr q).support, b_mon.repr q s •
        (⟨evalMap L k (X.image (embedPoint K L)) (b_mon s), ⟨_, rfl⟩⟩ : R_L) := by
      ext1
      rw [← hq]
      conv_lhs => rw [hq_span, map_sum]
      simp [map_smul]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hmem s)
  let b_L := Module.Basis.mk hf_ind hf_span
  rw [Module.finrank_eq_nat_card_basis b_K, Module.finrank_eq_nat_card_basis b_L]

/-- Dimension of the vanishing subspace `P_{k, X}` is invariant under scalar extension `L / K`. -/
theorem finrank_vanishingSubspace_embedPoint [DecidableEq L] (k : ℕ) (X : Finset (Fin 2 → K)) :
    finrank L (vanishingSubspace L k (X.image (embedPoint K L))) =
      finrank K (vanishingSubspace K k X) := by
  have hrkK := (evalMap K k X).finrank_range_add_finrank_ker
  have hrkL := (evalMap L k (X.image (embedPoint K L))).finrank_range_add_finrank_ker
  rw [finrank_restrictTotalDegree_fin_two, ← vanishingSubspace_def] at hrkK hrkL
  have hrng := finrank_range_evalMap_embedPoint (L := L) k X
  omega

/-- A node set `X ⊂ K^2` is `n`-independent over `K` iff its image in `L^2` is `n`-independent
over `L`. -/
theorem isIndependent_embedPoint_iff [DecidableEq L] {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsIndependent L n (X.image (embedPoint K L)) ↔ IsIndependent K n X := by
  have hcard : (X.image (embedPoint K L)).card = X.card :=
    Finset.card_image_of_injective X embedPoint_injective
  rw [isIndependent_iff_finrank_range, isIndependent_iff_finrank_range,
    finrank_range_evalMap_embedPoint, hcard]

/-- A node set `X ⊂ K^2` is `n`-poised over `K` iff its image in `L^2` is `n`-poised over `L`. -/
theorem isPoised_embedPoint_iff [DecidableEq L] {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsPoised L n (X.image (embedPoint K L)) ↔ IsPoised K n X := by
  rw [isPoised_iff_isIndependent_and_card, isPoised_iff_isIndependent_and_card,
    isIndependent_embedPoint_iff, Finset.card_image_of_injective X embedPoint_injective]

/-- If `P_{k, ι(X)}(L)` is `1`-dimensional and spanned by `μL ≠ 0`, then there is a polynomial
`μK ∈ P_{k, X}(K)` (necessarily nonzero) whose scalar extension to `L[x, y]` is a nonzero
`L`-multiple of `μL`. -/
theorem exists_mem_vanishingSubspace_mul_eq_of_finrank_eq_one [DecidableEq L] {k : ℕ}
    {X : Finset (Fin 2 → K)}
    (hdim : finrank L (vanishingSubspace L k (X.image (embedPoint K L))) = 1)
    {μL : MvPolynomial.restrictTotalDegree (Fin 2) L k}
    (hμL_mem : μL ∈ vanishingSubspace L k (X.image (embedPoint K L))) (hμL_ne : μL ≠ 0) :
    ∃ μK ∈ vanishingSubspace K k X, ∃ c : L, c ≠ 0 ∧
      MvPolynomial.map (algebraMap K L) μK.val = MvPolynomial.C c * μL.val := by
  have hdimK : finrank K (vanishingSubspace K k X) = 1 := by
    rwa [← finrank_vanishingSubspace_embedPoint (L := L)]
  have hne_bot : vanishingSubspace K k X ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdimK
    omega
  obtain ⟨μK, hμK_mem, hμK_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let μK_sub : vanishingSubspace L k (X.image (embedPoint K L)) :=
    ⟨mapRestrictTotalDegree (L := L) k μK, by
      rw [mem_vanishingSubspace_iff]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [coe_mapRestrictTotalDegree, eval_map_embedPoint,
        (mem_vanishingSubspace_iff K).mp hμK_mem x hx, map_zero]⟩
  let μL_sub : vanishingSubspace L k (X.image (embedPoint K L)) := ⟨μL, hμL_mem⟩
  have hμL_sub_ne : μL_sub ≠ 0 := fun h ↦ hμL_ne (congrArg Subtype.val h)
  have hspan_all : ∀ w : vanishingSubspace L k (X.image (embedPoint K L)),
      ∃ c : L, c • μL_sub = w := by
    have : Module.Free L (vanishingSubspace L k (X.image (embedPoint K L))) :=
      Module.Free.of_divisionRing L ↥(vanishingSubspace L k (X.image (embedPoint K L)))
    obtain ⟨v, _, hv_span⟩ := (finrank_eq_one_iff' (K := L)
      (V := vanishingSubspace L k (X.image (embedPoint K L)))).mp hdim
    obtain ⟨a, ha⟩ := hv_span μL_sub
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hμL_sub_ne ha.symm
    intro w
    obtain ⟨b, hb⟩ := hv_span w
    refine ⟨b * a⁻¹, ?_⟩
    rw [← hb, ← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
  obtain ⟨c, hc⟩ := hspan_all μK_sub
  have hμK_map_ne : MvPolynomial.map (algebraMap K L) μK.val ≠ 0 := by
    intro hzero
    apply hμK_ne
    apply Subtype.ext
    exact MvPolynomial.map_injective (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
      (by simpa using hzero)
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have hval := congrArg (fun z ↦ (z.val : MvPolynomial.restrictTotalDegree (Fin 2) L k).val) hc
    exact hμK_map_ne (by simpa [μK_sub] using hval.symm)
  refine ⟨μK, hμK_mem, c, hc_ne, ?_⟩
  have hval := congrArg (fun z ↦ (z.val : MvPolynomial.restrictTotalDegree (Fin 2) L k).val) hc
  simpa [μK_sub, μL_sub, MvPolynomial.smul_eq_C_mul] using hval.symm

end FieldExtension

end

end PaperLib.PlaneInterpolation
