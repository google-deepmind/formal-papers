/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.MinimalBundle
public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationProd
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma

/-!
# Cell Peeling and Hausdorffness for Finite Simplicial Sets

This module establishes the topological building blocks needed to prove that geometric realization
of a minimal Kan fibration is a Serre fibration:

1. **Product continuity** (`continuous_toTop_prod_iff`, `continuous_prod_toTop_iff`): testing
   continuity on `|X| × Y` (for locally compact `Y`) on individual simplices.
2. **Radial retraction** (`simplexRadialRetract`): linear radial retraction of
   `StdSimplex ℝ (Fin (m + 2)) \ {barycenter}` onto its boundary `simplexBdry m`.
3. **Maximal-cell peeling** (`MaxCellPeel`, `peelMaxCell`): peeling a top-dimensional nondegenerate
   simplex `σ` from a finite simplicial set `B`, giving quotient-topology closed-set
   characterizations on both `|B|` (`isClosed_iff_peel`) and any total space `|M|` over `B`
   (`isClosed_total_iff_peel`).
4. **Hausdorffness of finite realizations** (`t2Space_toTop_of_finite`): proved by induction on
   cell count using Urysohn's lemma and the Tietze extension theorem.
-/

public section

universe u

open CategoryTheory Simplicial Limits SSet Convexity Opposite
open scoped MonoidalCategory CartesianMonoidalCategory Topology

namespace SSet

section ProductContinuity

/-- If `Y` is locally compact, a map `|X| × Y → Z` is continuous iff its precomposition with
`toTopObjMk x × id` is continuous for every simplex `x : X _⦋n⦌`. -/
theorem continuous_toTop_prod_iff {X : SSet.{u}} {Y Z : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] (f : |X| × Y → Z) :
    Continuous f ↔
      ∀ (n : ℕ) (x : X _⦋n⦌),
        Continuous (fun p : StdSimplex ℝ (Fin (n + 1)) × Y ↦ f (toTopObjMk x p.1, p.2)) := by
  constructor
  · intro hf n x
    exact hf.comp ((continuous_toTopObjMk x).prodMap continuous_id)
  · intro h
    have hslice : ∀ z : |X|, Continuous (fun y : Y ↦ f (z, y)) := by
      intro z
      obtain ⟨n, x, w, rfl⟩ := toTopObjMk_surjective X z
      exact (h n x).comp (continuous_const.prodMk continuous_id)
    let g : |X| → C(Y, Z) := fun z ↦ ⟨fun y ↦ f (z, y), hslice z⟩
    have hg : Continuous g := by
      rw [continuous_from_toTop_iff]
      intro n x
      exact ContinuousMap.continuous_of_continuous_uncurry (fun w ↦ g (toTopObjMk x w)) (h n x)
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨g, hg⟩

/-- Swapped version of `continuous_toTop_prod_iff` for `Y × |X| → Z` with `Y` locally compact. -/
theorem continuous_prod_toTop_iff {X : SSet.{u}} {Y Z : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] (f : Y × |X| → Z) :
    Continuous f ↔
      ∀ (n : ℕ) (x : X _⦋n⦌),
        Continuous (fun p : Y × StdSimplex ℝ (Fin (n + 1)) ↦ f (p.1, toTopObjMk x p.2)) := by
  have hiff := continuous_toTop_prod_iff (X := X) (Y := Y) (f := f ∘ Prod.swap)
  constructor
  · intro hf n x
    exact hf.comp (continuous_id.prodMap (continuous_toTopObjMk x))
  · intro h
    have hswap : Continuous (f ∘ Prod.swap) := hiff.2 fun n x ↦
      (h n x).comp continuous_swap
    simpa [Function.comp_def] using hswap.comp continuous_swap

end ProductContinuity

section RadialRetraction

/-- The barycenter of the `(m + 1)`-simplex `StdSimplex ℝ (Fin (m + 2))`. -/
noncomputable def simplexBary (m : ℕ) : StdSimplex ℝ (Fin (m + 2)) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ))
  nonneg i := by
    change 0 ≤ (1 : ℝ) / ((m + 2 : ℕ) : ℝ)
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hval : ∀ i : Fin (m + 2),
        (Finsupp.equivFunOnFinite.symm
          (fun _ : Fin (m + 2) ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ))) i =
          (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := fun _ ↦ rfl
    simp_rw [hval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpos]

/-- The boundary of the `(m + 1)`-simplex: points having at least one vanishing weight. -/
def simplexBdry (m : ℕ) : Set (StdSimplex ℝ (Fin (m + 2))) :=
  Set.ofPred fun w ↦ ∃ i : Fin (m + 2), w.weights i = 0

lemma isClosed_simplexBdry (m : ℕ) : IsClosed (simplexBdry m) := by
  have heq : simplexBdry m = ⋃ i : Fin (m + 2), Set.ofPred fun w ↦ w.weights i = 0 := by
    ext w; simp [simplexBdry]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const

@[simp] lemma simplexBary_notMem_simplexBdry (m : ℕ) : simplexBary m ∉ simplexBdry m := by
  rintro ⟨i, hi⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
  exact hpos.ne' hi

/-- Minimum coordinate weight on `StdSimplex ℝ (Fin (m + 2))`. -/
noncomputable def minWeight (m : ℕ) (w : StdSimplex ℝ (Fin (m + 2))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w.weights i)

lemma continuous_minWeight (m : ℕ) : Continuous (minWeight m) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    StdSimplex.continuous_weights_apply ℝ i

lemma minWeight_nonneg (m : ℕ) (w : StdSimplex ℝ (Fin (m + 2))) : 0 ≤ minWeight m w :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun i _ ↦ w.nonneg i

lemma minWeight_le_weight (m : ℕ) (w : StdSimplex ℝ (Fin (m + 2))) (i : Fin (m + 2)) :
    minWeight m w ≤ w.weights i :=
  Finset.inf'_le (fun j ↦ w.weights j) (Finset.mem_univ i)

lemma minWeight_eq_zero_iff (m : ℕ) (w : StdSimplex ℝ (Fin (m + 2))) :
    minWeight m w = 0 ↔ w ∈ simplexBdry m := by
  constructor
  · intro h0
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ w.weights j)
    exact ⟨i, hi.symm.trans h0⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm ((minWeight_le_weight m w i).trans hi.le) (minWeight_nonneg m w)

lemma minWeight_pos_of_notMem_simplexBdry (m : ℕ) {w : StdSimplex ℝ (Fin (m + 2))}
    (hw : w ∉ simplexBdry m) : 0 < minWeight m w :=
  lt_of_le_of_ne (minWeight_nonneg m w) (fun h ↦ hw ((minWeight_eq_zero_iff m w).1 h.symm))

lemma one_sub_mul_minWeight_pos (m : ℕ) {w : StdSimplex ℝ (Fin (m + 2))}
    (hne : w ≠ simplexBary m) : 0 < 1 - ((m + 2 : ℕ) : ℝ) * minWeight m w := by
  have hsum_le : ∑ _i : Fin (m + 2), minWeight m w ≤ ∑ i : Fin (m + 2), w.weights i :=
    Finset.sum_le_sum fun i _ ↦ minWeight_le_weight m w i
  have hle : ((m + 2 : ℕ) : ℝ) * minWeight m w ≤ 1 := by
    have htot := w.total_of_fintype
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htot] using hsum_le
  refine sub_pos.2 (lt_of_le_of_ne hle fun heq ↦ hne ?_)
  have hdiff_sum : ∑ i : Fin (m + 2), (w.weights i - minWeight m w) = 0 := by
    rw [Finset.sum_sub_distrib, w.total_of_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, heq, sub_self]
  have hall : ∀ i : Fin (m + 2), w.weights i = minWeight m w := fun i ↦
    sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.2 (minWeight_le_weight m w j)).1 hdiff_sum i (Finset.mem_univ i))
  have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmw : minWeight m w = (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    field_simp [hpos]
    linarith
  apply StdSimplex.weights_inj.1
  ext i
  exact (hall i).trans hmw

/-- Linear radial retraction from `StdSimplex ℝ (Fin (m + 2)) \ {barycenter}` onto its boundary. -/
noncomputable def simplexRadialRetract (m : ℕ)
    (w : { w : StdSimplex ℝ (Fin (m + 2)) // w ≠ simplexBary m }) : simplexBdry m :=
  ⟨{ weights := Finsupp.equivFunOnFinite.symm fun i ↦
       (w.val.weights i - minWeight m w.val) / (1 - ((m + 2 : ℕ) : ℝ) * minWeight m w.val)
     nonneg := fun i ↦ by
       change 0 ≤ (w.val.weights i - minWeight m w.val) / (1 - ((m +
           2 : ℕ) : ℝ) * minWeight m w.val)
       exact div_nonneg (sub_nonneg.2 (minWeight_le_weight m w.val i))
         (one_sub_mul_minWeight_pos m w.property).le
     total := by
       rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
       have hval : ∀ i : Fin (m + 2),
           (Finsupp.equivFunOnFinite.symm fun j : Fin (m + 2) ↦
             (w.val.weights j - minWeight m w.val) / (1 - ((m +
                 2 : ℕ) : ℝ) * minWeight m w.val)) i =
           (w.val.weights i - minWeight m w.val) / (1 - ((m + 2 : ℕ) : ℝ) * minWeight m w.val) :=
         fun _ ↦ rfl
       simp_rw [hval, div_eq_mul_inv]
       rw [← Finset.sum_mul, Finset.sum_sub_distrib, w.val.total_of_fintype, Finset.sum_const,
         Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       exact mul_inv_cancel₀ (one_sub_mul_minWeight_pos m w.property).ne' },
   by
     obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ w.val.weights j)
     refine ⟨i, ?_⟩
     change (w.val.weights i - minWeight m w.val) / (1 - ((m + 2 : ℕ) : ℝ) * minWeight m w.val) = 0
     rw [show w.val.weights i = minWeight m w.val from hi.symm, sub_self, zero_div]⟩

lemma continuous_simplexRadialRetract (m : ℕ) : Continuous (simplexRadialRetract m) := by
  refine Continuous.subtype_mk ?_ _
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff, continuous_pi_iff]
  intro i
  change Continuous fun w : { w : StdSimplex ℝ (Fin (m + 2)) // w ≠ simplexBary m } ↦
    (w.val.weights i - minWeight m w.val) / (1 - ((m + 2 : ℕ) : ℝ) * minWeight m w.val)
  refine Continuous.div ?_ ?_ (fun w ↦ (one_sub_mul_minWeight_pos m w.property).ne')
  · exact ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtypeVal).sub
      ((continuous_minWeight m).comp continuous_subtypeVal)
  · exact continuous_const.sub
      (continuous_const.mul ((continuous_minWeight m).comp continuous_subtypeVal))

lemma simplexRadialRetract_eq_self (m : ℕ)
    (w : { w : StdSimplex ℝ (Fin (m + 2)) // w ≠ simplexBary m })
    (hw : w.val ∈ simplexBdry m) : (simplexRadialRetract m w).val = w.val := by
  have h0 : minWeight m w.val = 0 := (minWeight_eq_zero_iff m w.val).2 hw
  apply StdSimplex.weights_inj.1
  ext i
  change (w.val.weights i - minWeight m w.val) / (1 - ((m + 2 : ℕ) : ℝ) * minWeight m w.val) =
    w.val.weights i
  simp [h0]

end RadialRetraction

section CellPeeling

/-- Every `Δ[d]` has finitely many nondegenerate simplices. -/
lemma finite_nonDegenerate_stdSimplex (d : ℕ) :
    Finite (Σ n : ℕ, (Δ[d] : SSet.{u}).nonDegenerate n) := by
  let enc (c : Σ n : ℕ, (Δ[d] : SSet.{u}).nonDegenerate n) : Finset (Fin (d + 1)) :=
    Finset.univ.image (stdSimplex.objEquiv c.2.val).toOrderHom
  refine Finite.of_injective enc ?_
  rintro ⟨n₁, ⟨x₁, hx₁⟩⟩ ⟨n₂, ⟨x₂, hx₂⟩⟩ heq
  have hm₁ : Mono (stdSimplex.objEquiv x₁) :=
    (stdSimplex.mem_nonDegenerate_iff_mono x₁).1 hx₁
  have hm₂ : Mono (stdSimplex.objEquiv x₂) :=
    (stdSimplex.mem_nonDegenerate_iff_mono x₂).1 hx₂
  have hinj₁ : Function.Injective (stdSimplex.objEquiv x₁).toOrderHom :=
    SimplexCategory.mono_iff_injective.1 hm₁
  have hinj₂ : Function.Injective (stdSimplex.objEquiv x₂).toOrderHom :=
    SimplexCategory.mono_iff_injective.1 hm₂
  have hcard := congrArg Finset.card heq
  dsimp only [enc] at hcard heq
  rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
    Finset.card_fin, Finset.card_fin] at hcard
  have hn : n₁ = n₂ := by omega
  subst hn
  have hrange : Set.range (stdSimplex.objEquiv x₁).toOrderHom =
      Set.range (stdSimplex.objEquiv x₂).toOrderHom := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun s : Finset (Fin (d + 1)) ↦ (s : Set (Fin (d + 1)))) heq
  have hsm₁ : StrictMono (stdSimplex.objEquiv x₁).toOrderHom :=
    (stdSimplex.objEquiv x₁).toOrderHom.monotone.strictMono_of_injective hinj₁
  have hsm₂ : StrictMono (stdSimplex.objEquiv x₂).toOrderHom :=
    (stdSimplex.objEquiv x₂).toOrderHom.monotone.strictMono_of_injective hinj₂
  have hfeq := (StrictMono.range_inj_of_wellFoundedLT hsm₁ hsm₂).1 hrange
  have hx : x₁ = x₂ := stdSimplex.objEquiv.injective (by
    ext i
    exact congrArg Fin.val (congrFun hfeq i))
  subst hx
  rfl

/-- Pullback square for the preimage of a subcomplex `A` along a morphism `p : M ⟶ B`. -/
lemma isPullback_preimage_fromPreimage {M B : SSet.{u}} (A : B.Subcomplex) (p : M ⟶ B) :
    IsPullback (A.preimage p).ι (A.fromPreimage p) p A.ι := by
  have sq : CommSq (A.preimage p).ι (A.fromPreimage p) p A.ι := ⟨(A.fromPreimage_ι p).symm⟩
  have hle : ∀ s : PullbackCone p A.ι, Subcomplex.range s.fst ≤ A.preimage p := by
    intro s n y hy
    obtain ⟨x, rfl⟩ := hy
    have hmem : p.app n (s.fst.app n x) = A.ι.app n (s.snd.app n x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x
    change p.app n (s.fst.app n x) ∈ A.obj n
    rw [hmem]
    exact (s.snd.app n x).property
  refine IsPullback.of_isLimit' sq ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst (hle s)) ?_ ?_ ?_
  · intro s
    exact Subcomplex.lift_ι _ _
  · intro s
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.fromPreimage_ι,
      ← Category.assoc, Subcomplex.lift_ι, s.condition]
  · intro s m hm₁ _
    rw [← cancel_mono (A.preimage p).ι, hm₁, Subcomplex.lift_ι]

/-- Fiber of `A.fromPreimage p` over a vertex `a` of `A` is isomorphic to the fiber of `p`
over `A.ι a`. -/
noncomputable def fiberPreimageIso {M B : SSet.{u}} (A : B.Subcomplex) (p : M ⟶ B)
    (a : (A : SSet.{u}) _⦋0⦌) :
    (fiber (A.fromPreimage p) a : SSet.{u}) ≅ (fiber p (A.ι.app (op ⦋0⦌) a) : SSet.{u}) :=
  have hle₁ : Subcomplex.range ((fiber (A.fromPreimage p) a).ι ≫ (A.preimage p).ι) ≤
      fiber p (A.ι.app (op ⦋0⦌) a) :=
    (range_le_fiber_iff _ p _).2 (by
      rw [Category.assoc, ← A.fromPreimage_ι p, ← Category.assoc]
      have hf := (range_le_fiber_iff _ (A.fromPreimage p) a).1 (Subfunctor.range_ι _).le
      rw [hf, const_comp])
  have hle₂ : Subcomplex.range (fiber p (A.ι.app (op ⦋0⦌) a)).ι ≤ A.preimage p := by
    intro n y hy
    obtain ⟨x, rfl⟩ := hy
    have hx : p.app n x.val = B.map (SimplexCategory.const _ ⦋0⦌ 0).op (A.ι.app (op ⦋0⦌) a) :=
      (mem_fiber_iff p _ x.val).1 x.property
    change p.app n x.val ∈ A.obj n
    rw [hx]
    exact A.map _ a.property
  have hle₃ : Subcomplex.range (Subcomplex.lift (fiber p (A.ι.app (op ⦋0⦌) a)).ι hle₂) ≤
      fiber (A.fromPreimage p) a :=
    (range_le_fiber_iff _ (A.fromPreimage p) a).2 (by
      rw [← cancel_mono A.ι, Category.assoc, A.fromPreimage_ι p, ← Category.assoc,
        Subcomplex.lift_ι, const_comp]
      exact (range_le_fiber_iff _ p _).1 (Subfunctor.range_ι _).le)
  { hom := Subcomplex.lift ((fiber (A.fromPreimage p) a).ι ≫ (A.preimage p).ι) hle₁
    inv := Subcomplex.lift (Subcomplex.lift (fiber p (A.ι.app (op ⦋0⦌) a)).ι hle₂) hle₃
    hom_inv_id := by
      rw [← cancel_mono (fiber (A.fromPreimage p) a).ι, ← cancel_mono (A.preimage p).ι]
      simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (fiber p (A.ι.app (op ⦋0⦌) a)).ι, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, Category.id_comp] }

/-- Data obtained by peeling one maximal-dimensional nondegenerate `d`-simplex `σ` from a
nonempty finite simplicial set `B`. -/
structure MaxCellPeel (B : SSet.{u}) (d : ℕ) where
  /-- The maximal-dimensional nondegenerate `d`-simplex to peel off. -/
  simplex : B.nonDegenerate d
  /-- Maximality of `d` among all nondegenerate simplices of `B`. -/
  max_dim : ∀ (n : ℕ), B.nonDegenerate n → n ≤ d
  /-- The subcomplex obtained by removing `simplex` and its degeneracies. -/
  sub : B.Subcomplex
  /-- Characterization of simplices belonging to `sub`. -/
  mem_sub_iff : ∀ {n : SimplexCategoryᵒᵖ} (x : B.obj n),
    x ∈ sub.obj n ↔ ∀ (f : n.unop ⟶ ⦋d⦌), Epi f → B.map f.op simplex.val ≠ x

private lemma simplexCategory_endo_eq_id_of_mono {d : ℕ} (f : ⦋d⦌ ⟶ ⦋d⦌) [Mono f] :
    f = 𝟙 ⦋d⦌ := by
  have hinj : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hsm : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective hinj
  have hsurj : Function.Surjective f.toOrderHom := Finite.injective_iff_surjective.1 hinj
  have hfeq : f.toOrderHom = (𝟙 ⦋d⦌ : ⦋d⦌ ⟶ ⦋d⦌).toOrderHom := by
    have hsm_id : StrictMono (𝟙 ⦋d⦌ : ⦋d⦌ ⟶ ⦋d⦌).toOrderHom := strictMono_id
    apply OrderHom.ext
    exact (StrictMono.range_inj_of_wellFoundedLT hsm hsm_id).1 (by
      rw [hsurj.range_eq]; exact Set.range_id.symm)
  ext i
  exact congrArg (fun φ : Fin (d + 1) →o Fin (d + 1) ↦ (φ i : ℕ)) hfeq

private lemma simplexCategory_endo_eq_id_of_epi {d : ℕ} (f : ⦋d⦌ ⟶ ⦋d⦌) [Epi f] :
    f = 𝟙 ⦋d⦌ := by
  have hsurj : Function.Surjective f.toOrderHom :=
    SimplexCategory.epi_iff_surjective.1 inferInstance
  have hinj : Function.Injective f.toOrderHom := Finite.injective_iff_surjective.2 hsurj
  have hmono : Mono f := SimplexCategory.mono_iff_injective.2 hinj
  exact @simplexCategory_endo_eq_id_of_mono d f hmono

private lemma isIso_of_mono_len_eq {n m : SimplexCategory} (f : n ⟶ m) [Mono f]
    (h : n.len = m.len) : IsIso f := by
  rcases n with ⟨n⟩
  rcases m with ⟨m⟩
  dsimp only [SimplexCategory.len_mk] at h
  subst h
  rw [simplexCategory_endo_eq_id_of_mono f]
  infer_instance

private lemma isIso_of_epi_len_eq {n m : SimplexCategory} (f : n ⟶ m) [Epi f]
    (h : n.len = m.len) : IsIso f := by
  rcases n with ⟨n⟩
  rcases m with ⟨m⟩
  dsimp only [SimplexCategory.len_mk] at h
  subst h
  rw [simplexCategory_endo_eq_id_of_epi f]
  infer_instance

/-- Peel a maximal-dimensional nondegenerate simplex from a nonempty finite simplicial set. -/
noncomputable def peelMaxCell (B : SSet.{u}) [Finite (Σ n : ℕ, B.nonDegenerate n)]
    [Nonempty (Σ n : ℕ, B.nonDegenerate n)] : Σ d : ℕ, MaxCellPeel B d := by
  have hex := Finite.exists_max (fun c : Σ n : ℕ, B.nonDegenerate n ↦ c.1)
  let cmax : Σ n : ℕ, B.nonDegenerate n := Classical.choose hex
  have hcmax : ∀ c : Σ n : ℕ, B.nonDegenerate n, c.1 ≤ cmax.1 := Classical.choose_spec hex
  let d := cmax.1
  let σ : B.nonDegenerate d := cmax.2
  have hmax : ∀ (n : ℕ), B.nonDegenerate n → n ≤ d := fun n y ↦ hcmax ⟨n, y⟩
  let A : B.Subcomplex :=
    { obj := fun n ↦ Set.ofPred fun x ↦ ∀ (f : n.unop ⟶ ⦋d⦌), Epi f → B.map f.op σ.val ≠ x
      map := fun {n m} g x hx ↦ by
        intro f hf heq
        obtain ⟨r, e, he, y, hy⟩ := B.exists_nonDegenerate x
        let ge : m.unop ⟶ ⦋r⦌ := g.unop ≫ e
        let e₁ : m.unop ⟶ Limits.image ge := Limits.factorThruImage ge
        let m₁ : Limits.image ge ⟶ ⦋r⦌ := Limits.image.ι ge
        have hfac : e₁ ≫ m₁ = ge := Limits.image.fac ge
        obtain ⟨r', e₂, he₂, y', hy'⟩ := B.exists_nonDegenerate (B.map m₁.op y.val)
        have he₁₂ : Epi (e₁ ≫ e₂) := epi_comp e₁ e₂
        have hcomp_eq : B.map (e₁ ≫ e₂).op y'.val = B.map f.op σ.val := by
          rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hy',
            ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hfac,
            op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hy, Quiver.Hom.op_unop, heq]
        have hr'_eq : r' = d :=
          @unique_nonDegenerate_dim B _ _ r' d (e₁ ≫ e₂) he₁₂ y' rfl f hf σ hcomp_eq
        have hy'_eq : (⟨r', y'⟩ : Σ k, B.nonDegenerate k) = ⟨d, σ⟩ := by
          cases hr'_eq
          congr 1
          exact @unique_nonDegenerate_simplex B _ _ d (e₁ ≫ e₂) he₁₂ y' rfl f σ hcomp_eq
        have hr'_le_im : r' ≤ (Limits.image ge).len := SimplexCategory.len_le_of_epi e₂
        have him_le_r : (Limits.image ge).len ≤ r := SimplexCategory.len_le_of_mono m₁
        have hr_le_d : r ≤ d := hmax r y
        have hdim_r : r = d := by omega
        have hdim_im : (Limits.image ge).len = d := by omega
        have hdim_r' : r' = d := hr'_eq
        subst hdim_r
        subst hdim_r'
        have hy'_val : y' = σ := eq_of_heq (Sigma.mk.inj hy'_eq).2
        have hm₁_iso : IsIso m₁ := isIso_of_mono_len_eq m₁ hdim_im
        have he₂_iso : IsIso e₂ := isIso_of_epi_len_eq e₂ hdim_im
        let m₁Iso : Limits.image ge ≅ ⦋d⦌ := @asIso _ _ _ _ m₁ hm₁_iso
        let e₂Iso : Limits.image ge ≅ ⦋d⦌ := @asIso _ _ _ _ e₂ he₂_iso
        have hm₁e₂ : m₁ = e₂ := by
          have hmono : Mono (e₂Iso.inv ≫ m₁) := mono_comp e₂Iso.inv m₁
          have hid : e₂Iso.inv ≫ m₁ = 𝟙 ⦋d⦌ := @simplexCategory_endo_eq_id_of_mono d _ hmono
          calc m₁ = e₂Iso.hom ≫ (e₂Iso.inv ≫ m₁) := by
                rw [← Category.assoc, e₂Iso.hom_inv_id, Category.id_comp]
            _ = e₂ := by rw [hid, Category.comp_id]; rfl
        have hy_eq_σ : y.val = σ.val := by
          have h1 : B.map m₁Iso.hom.op y.val = B.map m₁Iso.hom.op σ.val := by
            change B.map m₁.op y.val = B.map m₁.op σ.val
            rw [hy', ← hm₁e₂, hy'_val]
          have h2 := congrArg (B.map m₁Iso.inv.op) h1
          simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
            m₁Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id, types_id_apply] at h2
          exact h2
        exact hx e he (hy_eq_σ ▸ hy.symm) }
  exact ⟨d, ⟨σ, hmax, A, fun _ ↦ Iff.rfl⟩⟩

namespace MaxCellPeel

variable {B : SSet.{u}} {d : ℕ} (P : MaxCellPeel B d)

lemma mem_sub_nonDegenerate_iff {k : ℕ} (y : B.nonDegenerate k) :
    y.val ∈ P.sub.obj (op ⦋k⦌) ↔ (⟨k, y⟩ : Σ n, B.nonDegenerate n) ≠ ⟨d, P.simplex⟩ := by
  rw [P.mem_sub_iff]
  constructor
  · intro h heq
    cases heq
    exact h (𝟙 ⦋d⦌) inferInstance (by simp)
  · intro hne f hf heq
    have hdim : k = d :=
      @unique_nonDegenerate_dim B _ _ k d (𝟙 ⦋k⦌) inferInstance y (by simp) f hf P.simplex heq.symm
    subst hdim
    have hy : y = P.simplex :=
      @unique_nonDegenerate_simplex B _ _ k (𝟙 ⦋k⦌) inferInstance y (by simp) f P.simplex heq.symm
    exact hne (by subst hy; rfl)

lemma simplex_notMem_sub : P.simplex.val ∉ P.sub.obj (op ⦋d⦌) :=
  fun h ↦ ((P.mem_sub_nonDegenerate_iff P.simplex).1 h) rfl

/-- Equivalence between nondegenerate simplices of `P.sub` and those of `B` other than
`P.simplex`. -/
noncomputable def nonDegenerateSubEquiv :
    (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) ≃
      { c : Σ n : ℕ, B.nonDegenerate n // c ≠ ⟨d, P.simplex⟩ } where
  toFun a :=
    ⟨⟨a.1, ⟨a.2.val.val, (mem_nonDegenerate_subcomplex_iff P.sub a.2.val).1 a.2.property⟩⟩,
      (P.mem_sub_nonDegenerate_iff ⟨a.2.val.val,
        (mem_nonDegenerate_subcomplex_iff P.sub a.2.val).1 a.2.property⟩).1 a.2.val.property⟩
  invFun c :=
    ⟨c.val.1, ⟨⟨c.val.2.val, (P.mem_sub_nonDegenerate_iff c.val.2).2 c.property⟩,
      (mem_nonDegenerate_subcomplex_iff P.sub _).2 c.val.2.property⟩⟩
  left_inv a := by rcases a with ⟨n, ⟨⟨x, hx⟩, hnd⟩⟩; rfl
  right_inv c := by rcases c with ⟨⟨n, ⟨x, hx⟩⟩, hne⟩; rfl

lemma finite_nonDegenerate_sub [Finite (Σ n : ℕ, B.nonDegenerate n)] :
    Finite (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) :=
  Finite.of_equiv _ P.nonDegenerateSubEquiv.symm

lemma natCard_sub_add_one [Finite (Σ n : ℕ, B.nonDegenerate n)] :
    Nat.card (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) + 1 =
      Nat.card (Σ n : ℕ, B.nonDegenerate n) := by
  classical
  let e : (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) ⊕ Unit ≃
      Σ n : ℕ, B.nonDegenerate n :=
    { toFun := Sum.elim (fun a ↦ (P.nonDegenerateSubEquiv a).val) (fun _ ↦ ⟨d, P.simplex⟩)
      invFun := fun c ↦
        if h : c = ⟨d, P.simplex⟩ then Sum.inr ()
        else Sum.inl (P.nonDegenerateSubEquiv.symm ⟨c, h⟩)
      left_inv := fun s ↦ by
        cases s with
        | inl a =>
          dsimp only [Sum.elim_inl]
          split_ifs with h'
          · exact False.elim ((P.nonDegenerateSubEquiv a).property h')
          · exact congrArg Sum.inl (P.nonDegenerateSubEquiv.symm_apply_apply a)
        | inr u =>
          cases u
          simp
      right_inv := fun c ↦ by
        by_cases h : c = ⟨d, P.simplex⟩
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact congrArg Subtype.val (P.nonDegenerateSubEquiv.apply_symm_apply ⟨c, h⟩) }
  rw [← Nat.card_congr e, @Nat.card_sum _ _ P.finite_nonDegenerate_sub inferInstance,
    Nat.card_unique (α := Unit)]

lemma toTopObjMk_simplex_notMem_range_zero (P0 : MaxCellPeel B 0)
    (w : StdSimplex ℝ (Fin 1)) :
    toTopObjMk P0.simplex.val w ∉ Set.range (toTop.map P0.sub.ι) := by
  rw [mem_range_toTop_subcomplex_iff]
  have hw : ∀ j : Fin 1, w.weights j ≠ 0 := by
    intro j
    have h1 := w.total_of_fintype
    rw [Fin.sum_univ_one] at h1
    rw [Fin.eq_zero j, h1]
    exact one_ne_zero
  rw [toTopNormalForm_toTopObjMk_nonDegenerate B P0.simplex w hw]
  exact P0.simplex_notMem_sub

lemma toTopObjMk_simplex_mem_range_iff_succ {m : ℕ} (Ps : MaxCellPeel B (m + 1))
    (w : StdSimplex ℝ (Fin (m + 2))) :
    toTopObjMk Ps.simplex.val w ∈ Set.range (toTop.map Ps.sub.ι) ↔ w ∈ simplexBdry m := by
  constructor
  · intro hmem
    rw [mem_range_toTop_subcomplex_iff] at hmem
    by_contra hnb
    have hw : ∀ j : Fin (m + 2), w.weights j ≠ 0 := fun j hj ↦ hnb ⟨j, hj⟩
    rw [toTopNormalForm_toTopObjMk_nonDegenerate B Ps.simplex w hw] at hmem
    exact Ps.simplex_notMem_sub hmem
  · rintro ⟨i₀, hi₀⟩
    let w' : StdSimplex ℝ (Fin (m + 1)) :=
      { weights := Finsupp.equivFunOnFinite.symm (fun j ↦ w.weights (i₀.succAbove j))
        nonneg := fun j ↦ w.nonneg (i₀.succAbove j)
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          have hval : ∀ j : Fin (m + 1),
              (Finsupp.equivFunOnFinite.symm (fun k ↦ w.weights (i₀.succAbove k))) j =
                w.weights (i₀.succAbove j) := fun _ ↦ rfl
          simp_rw [hval]
          have htot := w.total_of_fintype
          rw [Fin.sum_univ_succAbove _ i₀, hi₀, zero_add] at htot
          exact htot }
    have hmap_w : StdSimplex.map (SimplexCategory.δ i₀) w' = w := by
      apply StdSimplex.weights_inj.1
      ext k
      change Finsupp.mapDomain i₀.succAbove w'.weights k = w.weights k
      by_cases hk : k = i₀
      · rw [hk]
        rw [Finsupp.mapDomain_of_notMem_range]
        · exact hi₀.symm
        · rintro ⟨j, hj⟩
          exact Fin.succAbove_ne i₀ j hj
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
        rfl
    have hmem_face : B.map (SimplexCategory.δ i₀).op Ps.simplex.val ∈ Ps.sub.obj (op ⦋m⦌) := by
      rw [Ps.mem_sub_iff]
      intro f hf _
      have hle := @SimplexCategory.len_le_of_epi _ _ f hf
      dsimp only [SimplexCategory.len_mk] at hle
      omega
    refine ⟨toTopObjMk (⟨B.map (SimplexCategory.δ i₀).op Ps.simplex.val, hmem_face⟩ :
        (Ps.sub : SSet.{u}) _⦋m⦌) w', ?_⟩
    rw [toTop_map_toTopObjMk]
    change toTopObjMk (B.map (SimplexCategory.δ i₀).op Ps.simplex.val) w' =
        toTopObjMk Ps.simplex.val w
    rw [toTopObjMk_map, hmap_w]

lemma exists_unique_of_notMem_range {z : |B|} (hz : z ∉ Set.range (toTop.map P.sub.ι)) :
    ∃! w : StdSimplex ℝ (Fin (d + 1)), toTopObjMk P.simplex.val w = z := by
  rcases hnf : toTopNormalForm B z with ⟨r, y, ⟨wy, hwy⟩⟩
  have hny : y.val ∉ P.sub.obj (op ⦋r⦌) := by
    intro hmem
    apply hz
    rw [mem_range_toTop_subcomplex_iff, hnf]
    exact hmem
  have hsame : (⟨r, y⟩ : Σ n, B.nonDegenerate n) = ⟨d, P.simplex⟩ := by
    by_contra hne
    exact hny ((P.mem_sub_nonDegenerate_iff y).2 hne)
  cases hsame
  refine ⟨wy, ?_, ?_⟩
  · rw [← (toTopNormalForm B).symm_apply_apply z, hnf, toTopNormalForm_symm_apply]
  · intro w' hw'
    have hw'_nz : ∀ j : Fin (d + 1), w'.weights j ≠ 0 := by
      intro j hj
      cases d with
      | zero =>
        have h1 := w'.total_of_fintype
        rw [Fin.sum_univ_one] at h1
        rw [Fin.eq_zero j] at hj
        linarith
      | succ m =>
        apply hz
        rw [← hw']
        exact (P.toTopObjMk_simplex_mem_range_iff_succ w').2 ⟨j, hj⟩
    have hnf' := toTopNormalForm_toTopObjMk_nonDegenerate B P.simplex w' hw'_nz
    rw [hw', hnf] at hnf'
    exact (congrArg (fun p ↦ p.2.val) (eq_of_heq (Sigma.mk.inj hnf').2)).symm

lemma toTopObjMk_simplex_injOn :
    Set.InjOn (toTopObjMk P.simplex.val)
      (toTopObjMk P.simplex.val ⁻¹' (Set.range (toTop.map P.sub.ι))ᶜ) := by
  intro w₁ hw₁ w₂ _ h
  exact (P.exists_unique_of_notMem_range hw₁).unique rfl h.symm

lemma isClosed_iff_peel (S : Set |B|) :
    IsClosed S ↔
      IsClosed (toTop.map P.sub.ι ⁻¹' S) ∧ IsClosed (toTopObjMk P.simplex.val ⁻¹' S) := by
  constructor
  · intro hS
    exact ⟨hS.preimage (toTop.map P.sub.ι).hom.continuous,
      hS.preimage (continuous_toTopObjMk P.simplex.val)⟩
  · rintro ⟨hA, hσ⟩
    rw [isClosed_toTop_iff]
    intro n x
    by_cases hx : x ∈ P.sub.obj (op ⦋n⦌)
    · have hcomp : toTopObjMk x =
          toTop.map P.sub.ι ∘ toTopObjMk (⟨x, hx⟩ : (P.sub : SSet.{u}) _⦋n⦌) := by
        funext w
        exact (toTop_map_toTopObjMk P.sub.ι ⟨x, hx⟩ w).symm
      rw [hcomp, Set.preimage_comp]
      exact hA.preimage (continuous_toTopObjMk (⟨x, hx⟩ : (P.sub : SSet.{u}) _⦋n⦌))
    · have hnex : ∃ (f : ⦋n⦌ ⟶ ⦋d⦌), Epi f ∧ B.map f.op P.simplex.val = x := by
        rw [P.mem_sub_iff] at hx
        push Not at hx
        exact hx
      obtain ⟨f, -, hf⟩ := hnex
      have hcomp : toTopObjMk x = toTopObjMk P.simplex.val ∘ StdSimplex.map f := by
        funext w
        rw [← hf, toTopObjMk_map]; rfl
      rw [hcomp, Set.preimage_comp]
      exact hσ.preimage (StdSimplex.continuous_map ℝ f)

lemma isOpen_iff_peel (U : Set |B|) :
    IsOpen U ↔
      IsOpen (toTop.map P.sub.ι ⁻¹' U) ∧ IsOpen (toTopObjMk P.simplex.val ⁻¹' U) := by
  rw [← isClosed_compl_iff, P.isClosed_iff_peel, Set.preimage_compl, Set.preimage_compl,
    isClosed_compl_iff, isClosed_compl_iff]

lemma continuous_from_peel_iff {Z : Type*} [TopologicalSpace Z] (φ : |B| → Z) :
    Continuous φ ↔
      Continuous (φ ∘ toTop.map P.sub.ι) ∧ Continuous (φ ∘ toTopObjMk P.simplex.val) := by
  constructor
  · intro h
    exact ⟨h.comp (toTop.map P.sub.ι).hom.continuous, h.comp (continuous_toTopObjMk P.simplex.val)⟩
  · rintro ⟨hA, hσ⟩
    rw [continuous_iff_isClosed]
    intro S hS
    rw [P.isClosed_iff_peel]
    exact ⟨hS.preimage hA, hS.preimage hσ⟩

/-- Closed-set characterization on the total space `|M|` for ANY morphism `p : M ⟶ B` over `B`. -/
lemma isClosed_total_iff_peel {M : SSet.{u}} (p : M ⟶ B) (S : Set |M|) :
    IsClosed S ↔
      IsClosed (toTop.map (P.sub.preimage p).ι ⁻¹' S) ∧
      IsClosed (toTop.map (pullback.fst p (yonedaEquiv.symm P.simplex.val)) ⁻¹' S) := by
  let σHom : Δ[d] ⟶ B := yonedaEquiv.symm P.simplex.val
  constructor
  · intro hS
    exact ⟨hS.preimage (toTop.map (P.sub.preimage p).ι).hom.continuous,
      hS.preimage (toTop.map (pullback.fst p σHom)).hom.continuous⟩
  · rintro ⟨hA, hσ⟩
    rw [isClosed_toTop_iff]
    intro n x
    by_cases hx : p.app (op ⦋n⦌) x ∈ P.sub.obj (op ⦋n⦌)
    · have hcomp : toTopObjMk x =
          toTop.map (P.sub.preimage p).ι ∘
            toTopObjMk (⟨x, hx⟩ : (P.sub.preimage p : SSet.{u}) _⦋n⦌) := by
        funext w
        exact (toTop_map_toTopObjMk (P.sub.preimage p).ι ⟨x, hx⟩ w).symm
      rw [hcomp, Set.preimage_comp]
      exact hA.preimage (continuous_toTopObjMk (⟨x, hx⟩ : (P.sub.preimage p : SSet.{u}) _⦋n⦌))
    · rw [P.mem_sub_iff] at hx
      push Not at hx
      obtain ⟨f, -, hf⟩ := hx
      have hcomm : yonedaEquiv.symm x ≫ p = SSet.stdSimplex.{u}.map f ≫ σHom := by
        apply yonedaEquiv.injective
        have hL : yonedaEquiv (yonedaEquiv.symm x ≫ p) = p.app (op ⦋n⦌) x := by
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hR : yonedaEquiv (SSet.stdSimplex.{u}.map f ≫ σHom) = B.map f.op P.simplex.val := by
          change (SSet.stdSimplex.{u}.map f ≫ σHom).app (op ⦋n⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = _
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
          have h1 : (SSet.stdSimplex.{u}.map f).app (op ⦋n⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
              SSet.stdSimplex.objEquiv.symm f := by
            apply SSet.stdSimplex.objEquiv.injective
            change 𝟙 ⦋n⦌ ≫ f = f
            rw [Category.id_comp]
          rw [h1]
          exact yonedaEquiv_symm_app_objEquiv_symm P.simplex.val f
        rw [hL, hR, hf]
      let u : Δ[n] ⟶ pullback p σHom :=
        pullback.lift (yonedaEquiv.symm x) (SSet.stdSimplex.{u}.map f) hcomm
      let y : (pullback p σHom) _⦋n⦌ := yonedaEquiv u
      have hy_fst : (pullback.fst p σHom).app (op ⦋n⦌) y = x := by
        have := yonedaEquiv_comp u (pullback.fst p σHom)
        rw [pullback.lift_fst] at this
        simpa [y] using this.symm
      have hcomp : toTopObjMk x = toTop.map (pullback.fst p σHom) ∘ toTopObjMk y := by
        funext w
        rw [← hy_fst]
        exact (toTop_map_toTopObjMk (pullback.fst p σHom) y w).symm
      rw [hcomp, Set.preimage_comp]
      exact hσ.preimage (continuous_toTopObjMk y)

end MaxCellPeel

/-- Helper lemma: given a continuous map into the image of a closed embedding `toTop.map A.ι`,
lift it continuously to `|A|`. -/
noncomputable def liftIntoSubcomplex {Z : Type*} [TopologicalSpace Z] {X : SSet.{u}}
    (A : X.Subcomplex) (f : Z → |X|) (hf : Continuous f)
    (hmem : ∀ z, f z ∈ Set.range (toTop.map A.ι)) :
    { g : C(Z, |A|) // ∀ z, toTop.map A.ι (g z) = f z } :=
  let hce := isClosedEmbedding_toTop_subcomplex A
  ⟨⟨fun z ↦ hce.isEmbedding.toHomeomorph.symm ⟨f z, hmem z⟩,
    hce.isEmbedding.toHomeomorph.symm.continuous.comp (hf.subtype_mk _)⟩,
   fun z ↦ congrArg Subtype.val (hce.isEmbedding.toHomeomorph.apply_symm_apply ⟨f z, hmem z⟩)⟩

private lemma normalSpace_of_compact_t2 {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : NormalSpace X := inferInstance

/-- For any finite simplicial set `B`, its geometric realization `|B|` is Hausdorff. -/
theorem t2Space_toTop_of_finite (B : SSet.{u}) [Finite (Σ n : ℕ, B.nonDegenerate n)] :
    T2Space |B| := by
  suffices h : ∀ (k : ℕ) (B : SSet.{u}) [Finite (Σ n : ℕ, B.nonDegenerate n)],
      Nat.card (Σ n : ℕ, B.nonDegenerate n) = k → T2Space |B| by
    exact h _ B rfl
  intro k
  induction k with
  | zero =>
    intro B _ hcard
    have hemp : IsEmpty (Σ n : ℕ, B.nonDegenerate n) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      have hpos : 0 < Nat.card (Σ n : ℕ, B.nonDegenerate n) := Nat.card_pos
      omega
    have hempTop : IsEmpty |B| :=
      ⟨fun z ↦ hemp.false ⟨(toTopNormalForm B z).1, (toTopNormalForm B z).2.1⟩⟩
    exact { t2 := fun x ↦ hempTop.elim x }
  | succ k ih =>
    intro B _ hcard
    have hne : Nonempty (Σ n : ℕ, B.nonDegenerate n) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have h0 : Nat.card (Σ n : ℕ, B.nonDegenerate n) = 0 := Nat.card_eq_zero.2 (Or.inl hemp)
      omega
    rcases peelMaxCell B with ⟨d, P⟩
    have hfinA : Finite (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) := P.finite_nonDegenerate_sub
    have hcardA : Nat.card (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) = k := by
      have := P.natCard_sub_add_one
      omega
    have ht2A : T2Space |P.sub| := @ih P.sub hfinA hcardA
    have hfinA' : (P.sub : SSet.{u}).Finite :=
      ⟨@Finite.of_injective _ _ hfinA
        (fun s : (P.sub : SSet.{u}).N ↦ (⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩ :
          Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n))
        (fun a b h ↦ by
          obtain ⟨d₁, ⟨x₁, hx₁⟩, rfl⟩ := a.mk_surjective
          obtain ⟨d₂, ⟨x₂, hx₂⟩, rfl⟩ := b.mk_surjective
          cases h
          rfl)⟩
    have hcompA : CompactSpace |P.sub| := @compactSpace_toTop_of_finite P.sub hfinA'
    have hnormA : NormalSpace |P.sub| := @normalSpace_of_compact_t2 _ _ hcompA ht2A
    have hsep_of_fn : ∀ {x y : |B|}, (∃ φ : C(|B|, ℝ), φ x ≠ φ y) →
        ∃ u v : Set |B|, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
      rintro x y ⟨φ, hne_val⟩
      obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne_val
      exact ⟨φ ⁻¹' u, φ ⁻¹' v, hu.preimage φ.continuous, hv.preimage φ.continuous, hxu, hyv,
        huv.preimage φ⟩
    have hglue : ∀ (ψ : C(|P.sub|, ℝ)) (η : C(StdSimplex ℝ (Fin (d + 1)), ℝ)),
        (∀ w (a : |P.sub|), toTopObjMk P.simplex.val w = toTop.map P.sub.ι a → η w = ψ a) →
        ∃ φ : C(|B|, ℝ), (∀ a, φ (toTop.map P.sub.ι a) = ψ a) ∧
          (∀ w, φ (toTopObjMk P.simplex.val w) = η w) := by
      intro ψ η hcompat
      classical
      let φfun : |B| → ℝ := fun z ↦
        if hz : z ∈ Set.range (toTop.map P.sub.ι) then
          ψ (Classical.choose hz)
        else
          η (Classical.choose (P.exists_unique_of_notMem_range hz).exists)
      have hφA : ∀ a, φfun (toTop.map P.sub.ι a) = ψ a := fun a ↦ by
        have hm : toTop.map P.sub.ι a ∈ Set.range (toTop.map P.sub.ι) := ⟨a, rfl⟩
        simp only [φfun, hm, ↓reduceDIte]
        congr 1
        exact toTop_map_ι_injective P.sub (Classical.choose_spec hm)
      have hφσ : ∀ w, φfun (toTopObjMk P.simplex.val w) = η w := fun w ↦ by
        by_cases hm : toTopObjMk P.simplex.val w ∈ Set.range (toTop.map P.sub.ι)
        · obtain ⟨a, ha⟩ := hm
          rw [← ha, hφA a, hcompat w a ha.symm]
        · simp only [φfun, hm, ↓reduceDIte]
          congr 1
          exact (P.exists_unique_of_notMem_range hm).unique
            (Classical.choose_spec (P.exists_unique_of_notMem_range hm).exists) rfl
      have hφcont : Continuous φfun := (P.continuous_from_peel_iff φfun).2
        ⟨by simpa [Function.comp_def, hφA] using ψ.continuous,
         by simpa [Function.comp_def, hφσ] using η.continuous⟩
      exact ⟨⟨φfun, hφcont⟩, hφA, hφσ⟩
    refine ⟨fun {x y} hxy ↦ hsep_of_fn ?_⟩
    have hsep_outside : ∀ {x y : |B|}, x ≠ y → x ∉ Set.range (toTop.map P.sub.ι) →
        ∃ φ : C(|B|, ℝ), φ x ≠ φ y := by
      intro x y hne_xy hx
      cases d with
      | zero =>
        obtain ⟨φ, hφA, hφσ⟩ := hglue (ContinuousMap.const _ (0 : ℝ))
          (ContinuousMap.const _ (1 : ℝ)) (fun w a h ↦
            False.elim (P.toTopObjMk_simplex_notMem_range_zero w ⟨a, h.symm⟩))
        obtain ⟨wx, hwx⟩ := (P.exists_unique_of_notMem_range hx).exists
        by_cases hy : y ∈ Set.range (toTop.map P.sub.ι)
        · obtain ⟨ay, rfl⟩ := hy
          refine ⟨φ, ?_⟩
          rw [← hwx, hφσ, hφA]
          exact one_ne_zero
        · obtain ⟨wy, hwy⟩ := (P.exists_unique_of_notMem_range hy).exists
          exact False.elim (hne_xy (by rw [← hwx, ← hwy, Subsingleton.elim wx wy]))
      | succ m =>
        obtain ⟨wx, hwx⟩ := (P.exists_unique_of_notMem_range hx).exists
        have hwx_nb : wx ∉ simplexBdry m := fun hb ↦
          hx (hwx ▸ (P.toTopObjMk_simplex_mem_range_iff_succ wx).2 hb)
        have hpos_x : 0 < minWeight m wx := minWeight_pos_of_notMem_simplexBdry m hwx_nb
        by_cases hy : y ∈ Set.range (toTop.map P.sub.ι)
        · obtain ⟨ay, rfl⟩ := hy
          let η : C(StdSimplex ℝ (Fin (m + 2)), ℝ) := ⟨minWeight m, continuous_minWeight m⟩
          obtain ⟨φ, hφA, hφσ⟩ := hglue (ContinuousMap.const _ (0 : ℝ)) η (fun w a h ↦
            (minWeight_eq_zero_iff m w).2
              ((P.toTopObjMk_simplex_mem_range_iff_succ w).1 ⟨a, h.symm⟩))
          refine ⟨φ, ?_⟩
          rw [← hwx, hφσ, hφA]
          exact hpos_x.ne'
        · obtain ⟨wy, hwy⟩ := (P.exists_unique_of_notMem_range hy).exists
          have hne_w : wx ≠ wy := fun heq ↦ hne_xy (by rw [← hwx, ← hwy, heq])
          have hex_i : ∃ i : Fin (m + 2), wx.weights i ≠ wy.weights i := by
            by_contra hall
            push Not at hall
            exact hne_w (StdSimplex.weights_inj.1 (Finsupp.ext hall))
          obtain ⟨i₀, hi₀⟩ := hex_i
          let η : C(StdSimplex ℝ (Fin (m + 2)), ℝ) :=
            ⟨fun w ↦ minWeight m w * (w.weights i₀ - wy.weights i₀),
              (continuous_minWeight m).mul
                ((StdSimplex.continuous_weights_apply ℝ i₀).sub continuous_const)⟩
          obtain ⟨φ, -, hφσ⟩ := hglue (ContinuousMap.const _ (0 : ℝ)) η (fun w a h ↦ by
            have h0 : minWeight m w = 0 :=
              (minWeight_eq_zero_iff m w).2 ((P.toTopObjMk_simplex_mem_range_iff_succ w).1
                ⟨a, h.symm⟩)
            simp [η, h0])
          refine ⟨φ, ?_⟩
          rw [← hwx, ← hwy, hφσ, hφσ]
          simp only [η, ContinuousMap.coe_mk, sub_self, mul_zero]
          exact mul_ne_zero hpos_x.ne' (sub_ne_zero.2 hi₀)
    by_cases hx : x ∈ Set.range (toTop.map P.sub.ι)
    · by_cases hy : y ∈ Set.range (toTop.map P.sub.ι)
      · obtain ⟨ax, rfl⟩ := hx
        obtain ⟨ay, rfl⟩ := hy
        have hne_a : ax ≠ ay := fun h ↦ hxy (congrArg _ h)
        have hcl_x : IsClosed ({ax} : Set |P.sub|) := @isClosed_singleton _ _ ht2A.t1Space ax
        have hcl_y : IsClosed ({ay} : Set |P.sub|) := @isClosed_singleton _ _ ht2A.t1Space ay
        obtain ⟨ψ, hψx, hψy, -⟩ :=
          @exists_continuous_zero_one_of_isClosed _ _ hnormA {ax} {ay} hcl_x hcl_y
            (Set.disjoint_singleton.2 hne_a)
        cases d with
        | zero =>
          obtain ⟨φ, hφA, -⟩ := hglue ψ (ContinuousMap.const _ (0 : ℝ)) (fun w a h ↦
            False.elim (P.toTopObjMk_simplex_notMem_range_zero w ⟨a, h.symm⟩))
          refine ⟨φ, ?_⟩
          rw [hφA, hφA, hψx rfl, hψy rfl]
          exact zero_ne_one
        | succ m =>
          let attPair := liftIntoSubcomplex P.sub
            (fun w : simplexBdry m ↦ toTopObjMk P.simplex.val w.val)
            ((continuous_toTopObjMk P.simplex.val).comp continuous_subtypeVal)
            (fun w ↦ (P.toTopObjMk_simplex_mem_range_iff_succ w.val).2 w.property)
          have ht2S : T2Space (StdSimplex ℝ (Fin (m + 2))) :=
            (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).t2Space
          have hnormS : NormalSpace (StdSimplex ℝ (Fin (m + 2))) :=
            @normalSpace_of_compact_t2 _ _ inferInstance ht2S
          obtain ⟨η, hη⟩ :=
            @ContinuousMap.exists_restrict_eq _ _ hnormS (simplexBdry m) ℝ _ _
              (isClosed_simplexBdry m) (ψ.comp attPair.val)
          obtain ⟨φ, hφA, -⟩ := hglue ψ η (fun w a h ↦ by
            have hb : w ∈ simplexBdry m :=
              (P.toTopObjMk_simplex_mem_range_iff_succ w).1 ⟨a, h.symm⟩
            have hval := congrFun (congrArg DFunLike.coe hη) ⟨w, hb⟩
            change η w = ψ a
            rw [show η w = ψ (attPair.val ⟨w, hb⟩) from hval]
            congr 1
            exact toTop_map_ι_injective P.sub ((attPair.property ⟨w, hb⟩).trans h))
          refine ⟨φ, ?_⟩
          rw [hφA, hφA, hψx rfl, hψy rfl]
          exact zero_ne_one
      · obtain ⟨φ, hφ⟩ := hsep_outside hxy.symm hy
        exact ⟨φ, hφ.symm⟩
    · exact hsep_outside hxy hx

end CellPeeling

end SSet
