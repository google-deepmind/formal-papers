module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.CWComplex.Abstract.ClosedEmbedding
public import TauCeti.Topology.CWComplex.Abstract.Hausdorff
public import TauCeti.Topology.CWComplex.Abstract.OpenCell
public import TauCeti.Topology.Category.TopCat.Compact
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Category.TopCat.RelativeCellComplex

import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Topology of Geometric Realizations of Simplicial Sets

This module establishes the point-set and categorical topological properties of geometric
realization `SSet.toTop : SSet.{u} ⥤ TopCat.{u}` directly in `TopCat.{u}`:

1. **Subcomplexes of `Δ[n]`**: for every subcomplex `A ⊆ Δ[n]`, `|A|` is compact and
   `|A.ι| : |A| ⟶ |Δ[n]|` is a closed embedding
   (`isClosedEmbedding_toTop_map_subcomplex_stdSimplex`), with barycentric characterizations of
   the images of `|∂Δ[n].ι|` and `|Λ[n + 1, i].ι|`.
2. **Radial collar on `Δⁿ`**: for `n ≥ 1`, `Δⁿ \ {stdSimplexBarycenter n} ≃ₜ ∂Δⁿ × [0, 1)`
   (`stdSimplexComplBarycenterHomeo`), proving `extendsDisjointOpens_toTop_boundary_ι`.
3. **Relative cell complex topology**: for every monomorphism `i : X ⟶ Y`, `|i|` is a closed
   embedding (`isClosedEmbedding_toTop_map_of_mono`); for every `X`, `|X|` is Hausdorff
   (`t2Space_toTop_obj`); for finite `X`, `|X|` is compact (`compactSpace_toTop_obj_of_finite`);
   and every compact `K ⊆ |X|` lies in `|A|` for some finite subcomplex `A`
   (`exists_fin_subcx_of_isCompact`).
4. **Preimages and fibers**: for every `q : E ⟶ B` and `A : B.Subcomplex`,
   `Set.range (toTop.map (A.preimage q).ι) = (toTop.map q) ⁻¹' Set.range (toTop.map A.ι)`,
   yielding `toTopFiberHomeomorph : |fiber q b| ≃ₜ (toTop.map q).fiber (toTopPoint b)`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Convexity
  Simplicial Topology HomotopicalAlgebra

namespace SSet

/-! ### 1. Barycentric Coordinates of `toTopObjMk` and Subcomplexes of `Δ[n]` -/

/-- `toTopObjMk a w` equals the realization of the Yoneda morphism `Δ[m] ⟶ X` applied to
`⦋m⦌.toTopHomeo.symm w`. -/
lemma toTopObjMk_eq_toTop_map_toTopHomeo_symm {X : SSet.{u}} {m : ℕ} (a : X _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    toTopObjMk a w = toTop.map (yonedaEquiv.symm a) (⦋m⦌.toTopHomeo.symm w) := by
  rw [toTopObjMk_def]
  have hdown := sSetTopAdj_unit_app_app_down X (op ⦋m⦌) a
  exact ConcreteCategory.congr_hom hdown (ULift.up w)

/-- For `x : Δ[n] _⦋m⦌`, `⦋n⦌.toTopHomeo (toTopObjMk x w)` pushes `w` forward along
`stdSimplex.objEquiv x`. -/
@[simp]
lemma toTopHomeo_toTopObjMk_stdSimplex {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (toTopObjMk x w) = StdSimplex.map (stdSimplex.objEquiv x) w := by
  rw [toTopObjMk_eq_toTop_map_toTopHomeo_symm]
  have hy : yonedaEquiv.symm x = SSet.stdSimplex.map (stdSimplex.objEquiv x) := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change stdSimplex.objEquiv x = 𝟙 ⦋m⦌ ≫ stdSimplex.objEquiv x
    rw [Category.id_comp]
  rw [hy, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

/-- The tautological simplex `𝟙 ⦋n⦌` maps `w` to `⦋n⦌.toTopHomeo.symm w`. -/
@[simp]
lemma toTopObjMk_stdSimplex_id {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{u}) _⦋n⦌) w =
      ⦋n⦌.toTopHomeo.symm w := by
  apply ⦋n⦌.toTopHomeo.injective
  simp

/-- A `(n+1)`-simplex of `Δ[d]` whose `j`-th and `(j+1)`-st vertices agree is a degeneracy
of its `(j+1)`-st face. -/
private lemma stdSimplex_σ_δ_succ_of_eq {d n : ℕ} (x : (Δ[d] : SSet.{u}) _⦋n + 1⦌)
    (j : Fin (n + 1))
    (hj : (stdSimplex.objEquiv x).toOrderHom j.castSucc =
      (stdSimplex.objEquiv x).toOrderHom j.succ) :
    (Δ[d] : SSet.{u}).σ j ((Δ[d] : SSet.{u}).δ j.succ x) = x := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  have hcomp : stdSimplex.objEquiv ((Δ[d] : SSet.{u}).σ j ((Δ[d] : SSet.{u}).δ j.succ x)) =
      SimplexCategory.σ j ≫ SimplexCategory.δ j.succ ≫ stdSimplex.objEquiv x := rfl
  rw [hcomp]
  change (stdSimplex.objEquiv x).toOrderHom (j.succ.succAbove (j.predAbove k)) =
    (stdSimplex.objEquiv x).toOrderHom k
  rcases lt_trichotomy k j.succ with hlt | rfl | hgt
  · have hle : k ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
    rw [Fin.predAbove_of_le_castSucc _ _ hle]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hlt)]
    simp
  · rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := j))]
    have hlt' : (j.succ.pred (Fin.succ_ne_zero j)).castSucc < j.succ := by
      simp
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    simpa using hj
  · rw [Fin.predAbove_of_castSucc_lt _ _ ((Fin.castSucc_lt_succ (i := j)).trans hgt)]
    have hle' : j.succ ≤ (k.pred (Fin.ne_zero_of_lt hgt)).castSucc := by
      rw [Fin.le_def]
      have : j.val + 1 < k.val := hgt
      simp [Fin.val_pred]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle']
    simp

/-- Every point of the realization of a subcomplex `A ⊆ Δ[d]` is represented by a simplex of `A`
with injective vertex map and strictly positive barycentric weights. -/
private lemma exists_injective_toTopObjMk_subcomplex_stdSimplex {d : ℕ}
    (A : (Δ[d] : SSet.{u}).Subcomplex) {n : ℕ} (x : (A : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (r : ℕ) (y : (A : SSet.{u}) _⦋r⦌) (w' : StdSimplex ℝ (Fin (r + 1))),
      Function.Injective (stdSimplex.objEquiv y.val).toOrderHom ∧ (∀ j, w'.weights j ≠ 0) ∧
      toTopObjMk x w = toTopObjMk y w' ∧
      StdSimplex.map (stdSimplex.objEquiv x.val) w =
        StdSimplex.map (stdSimplex.objEquiv y.val) w' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h0 : ∃ j, w.weights j = 0
  · obtain ⟨j, hj⟩ := h0
    obtain _ | n := n
    · simp at hj
    have hsupp : Set.BijOn j.succAbove (j.succAbove ⁻¹' ↑w.weights.support) ↑w.weights.support :=
      ⟨Set.mapsTo_preimage _ _, Fin.succAbove_right_injective.injOn, fun i hi ↦
        let ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ by simp [h, hj] at hi)
        ⟨k, by simpa [hk] using hi, hk⟩⟩
    obtain ⟨r, y, w'', hy, hw'', h₁, h₂⟩ :=
      ih n (by omega) ((A : SSet.{u}).δ j x) (StdSimplex.comap w hsupp)
    refine ⟨r, y, w'', hy, hw'', ?_, ?_⟩
    · rw [← h₁, SimplicialObject.δ, toTopObjMk_map]
      exact congrArg _ (StdSimplex.map_comap w hsupp).symm
    · rw [← h₂]
      conv_lhs => rw [← StdSimplex.map_comap w hsupp]
      rw [StdSimplex.map_map]
      congr 1
  · push Not at h0
    by_cases hi : Function.Injective (stdSimplex.objEquiv x.val).toOrderHom
    · exact ⟨n, x, w, hi, h0, rfl, rfl⟩
    obtain _ | n := n
    · exact absurd (fun a b _ ↦ Fin.ext (by
        have ha : a.val < 1 := a.isLt
        have hb : b.val < 1 := b.isLt
        omega)) hi
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1),
        (stdSimplex.objEquiv x.val).toOrderHom j.castSucc =
          (stdSimplex.objEquiv x.val).toOrderHom j.succ := by
      have h : ¬ StrictMono (stdSimplex.objEquiv x.val).toOrderHom := fun h ↦ hi h.injective
      rw [Fin.strictMono_iff_lt_succ] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, le_antisymm ((stdSimplex.objEquiv x.val).toOrderHom.monotone
        (Fin.castSucc_le_succ j)) hj⟩
    have hx : (A : SSet.{u}).σ j ((A : SSet.{u}).δ j.succ x) = x :=
      Subtype.ext (stdSimplex_σ_δ_succ_of_eq x.val j hj)
    obtain ⟨r, y, w'', hy, hw'', h₁, h₂⟩ :=
      ih n (by omega) ((A : SSet.{u}).δ j.succ x) (StdSimplex.map j.predAbove w)
    refine ⟨r, y, w'', hy, hw'', ?_, ?_⟩
    · rw [← h₁]
      conv_lhs => rw [← hx]
      rw [SimplicialObject.σ, toTopObjMk_map, SimplexCategory.coe_σ]
    · rw [← h₂, StdSimplex.map_map]
      conv_lhs => rw [← hx]
      rfl

/-- Two points of `|A|` (for `A ⊆ Δ[d]`) with the same image in `Δᵈ` are equal. -/
private lemma toTopObjMk_eq_of_map_eq_subcomplex_stdSimplex {d : ℕ}
    (A : (Δ[d] : SSet.{u}).Subcomplex) {n n' : ℕ}
    {x : (A : SSet.{u}) _⦋n⦌} {x' : (A : SSet.{u}) _⦋n'⦌}
    {w : StdSimplex ℝ (Fin (n + 1))} {w' : StdSimplex ℝ (Fin (n' + 1))}
    (h : StdSimplex.map (stdSimplex.objEquiv x.val) w =
      StdSimplex.map (stdSimplex.objEquiv x'.val) w') :
    toTopObjMk x w = toTopObjMk x' w' := by
  classical
  obtain ⟨r, y, v, hy, hv, h₁, h₂⟩ := exists_injective_toTopObjMk_subcomplex_stdSimplex A x w
  obtain ⟨r', y', v', hy', hv', h₁', h₂'⟩ :=
    exists_injective_toTopObjMk_subcomplex_stdSimplex A x' w'
  rw [h₁, h₁']
  have heq : StdSimplex.map (stdSimplex.objEquiv y.val) v =
      StdSimplex.map (stdSimplex.objEquiv y'.val) v' := h₂.symm.trans (h.trans h₂')
  have hsupp {m : ℕ} (u : StdSimplex ℝ (Fin (m + 1))) (hu : ∀ j, u.weights j ≠ 0) :
      u.weights.support = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun j ↦ by simpa using hu j
  have himage : Finset.univ.image (stdSimplex.objEquiv y.val).toOrderHom =
      Finset.univ.image (stdSimplex.objEquiv y'.val).toOrderHom := by
    have hs := congrArg (fun u ↦ u.weights.support) heq
    have hyc : Function.Injective (ConcreteCategory.hom (stdSimplex.objEquiv y.val)) := hy
    have hyc' : Function.Injective (ConcreteCategory.hom (stdSimplex.objEquiv y'.val)) := hy'
    have hs₁ : (StdSimplex.map (stdSimplex.objEquiv y.val) v).weights.support =
        Finset.univ.image (stdSimplex.objEquiv y.val).toOrderHom := by
      rw [StdSimplex.weights_map, Finsupp.mapDomain_support_of_injective hyc, hsupp v hv]
      rfl
    have hs₂ : (StdSimplex.map (stdSimplex.objEquiv y'.val) v').weights.support =
        Finset.univ.image (stdSimplex.objEquiv y'.val).toOrderHom := by
      rw [StdSimplex.weights_map, Finsupp.mapDomain_support_of_injective hyc', hsupp v' hv']
      rfl
    exact hs₁.symm.trans (hs.trans hs₂)
  obtain rfl : r = r' := by
    simpa [Finset.card_image_of_injective _ hy, Finset.card_image_of_injective _ hy'] using
      congrArg Finset.card himage
  have hsm : StrictMono (stdSimplex.objEquiv y.val).toOrderHom :=
    (stdSimplex.objEquiv y.val).toOrderHom.monotone.strictMono_of_injective hy
  have hsm' : StrictMono (stdSimplex.objEquiv y'.val).toOrderHom :=
    (stdSimplex.objEquiv y'.val).toOrderHom.monotone.strictMono_of_injective hy'
  have hrange : Set.range (stdSimplex.objEquiv y.val).toOrderHom =
      Set.range (stdSimplex.objEquiv y'.val).toOrderHom := by
    rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ← Finset.coe_image, himage]
  obtain rfl : y = y' := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hsm hsm').1 hrange) k
  obtain rfl : v = v' := by
    rw [← StdSimplex.weights_inj, StdSimplex.weights_map, StdSimplex.weights_map] at heq
    exact StdSimplex.weights_inj.1 (Finsupp.mapDomain_injective hy heq)
  rfl

/-- Every point of `|X|` is of the form `toTopObjMk x w` for some simplex `x` of `X`. -/
lemma exists_toTopObjMk_eq {X : SSet.{u}} (p : |X|) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))), toTopObjMk x w = p := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat) (denseAtUliftYoneda X)) p
  dsimp at y hy
  rw [Category.id_comp] at hy
  rcases j with ⟨m, _, f⟩
  induction m using SimplexCategory.rec with | _ n =>
  let f' : (Δ[n] : SSet.{u}) ⟶ X := f
  let w : StdSimplex ℝ (Fin (n + 1)) := ⦋n⦌.toTopHomeo y
  refine ⟨n, yonedaEquiv f', w, ?_⟩
  rw [toTopObjMk_eq_toTop_map_toTopHomeo_symm, Equiv.symm_apply_apply]
  exact (congrArg (toTop.map f') (⦋n⦌.toTopHomeo.symm_apply_apply y)).trans hy

/-- The realization of a finite simplicial set is compact. -/
theorem compactSpace_toTop_obj_of_finite (X : SSet.{u}) [X.Finite] : CompactSpace |X| := by
  let S := Σ s : X.N, StdSimplex ℝ (Fin (s.dim + 1))
  let φ : S → |X| := fun ⟨s, w⟩ ↦ toTopObjMk s.simplex w
  have hcont : Continuous φ :=
    continuous_sigma fun s ↦ continuous_toTopObjMk s.simplex
  have hsurj : Function.Surjective φ := fun p ↦ by
    obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk_eq p
    obtain ⟨m, f, _, y, rfl⟩ := X.exists_nonDegenerate x
    refine ⟨⟨N.mk y.val y.property, StdSimplex.map f w⟩, ?_⟩
    exact (toTopObjMk_map f y.val w).symm
  have : CompactSpace S := inferInstance
  exact isCompact_univ_iff.1 (hsurj.range_eq ▸ isCompact_range hcont)

/-- For every subcomplex `A ⊆ Δ[d]`, `toTop.map A.ι : |A| ⟶ |Δ[d]|` is injective. -/
theorem injective_toTop_map_subcomplex_stdSimplex {d : ℕ} (A : (Δ[d] : SSet.{u}).Subcomplex) :
    Function.Injective (toTop.map A.ι) := by
  intro p q hpq
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk_eq p
  obtain ⟨n', x', w', rfl⟩ := exists_toTopObjMk_eq q
  apply toTopObjMk_eq_of_map_eq_subcomplex_stdSimplex A
  have h := congrArg ⦋d⦌.toTopHomeo hpq
  rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
    toTopHomeo_toTopObjMk_stdSimplex] at h
  exact h

/-- For every subcomplex `A ⊆ Δ[d]`, `toTop.map A.ι : |A| ⟶ |Δ[d]|` is a closed embedding. -/
theorem isClosedEmbedding_toTop_map_subcomplex_stdSimplex {d : ℕ}
    (A : (Δ[d] : SSet.{u}).Subcomplex) :
    IsClosedEmbedding (toTop.map A.ι) := by
  have : CompactSpace |A| := compactSpace_toTop_obj_of_finite A
  have : T2Space |(Δ[d] : SSet.{u})| := ⦋d⦌.toTopHomeo.isEmbedding.t2Space
  exact (toTop.map A.ι).hom.continuous.isClosedEmbedding
    (injective_toTop_map_subcomplex_stdSimplex A)

/-- The image of `|∂Δ[d]|` in `StdSimplex ℝ (Fin (d + 1))` consists precisely of points with at
least one vanishing barycentric coordinate. -/
lemma mem_range_toTopHomeo_comp_boundary_ι_iff {d : ℕ} (w : StdSimplex ℝ (Fin (d + 1))) :
    ⦋d⦌.toTopHomeo.symm w ∈ Set.range (toTop.map (boundary.{u} d).ι) ↔
      ∃ j : Fin (d + 1), w.weights j = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨n, x, v, rfl⟩ := exists_toTopObjMk_eq p
    have hw : StdSimplex.map (stdSimplex.objEquiv x.val) v = w := by
      have h := congrArg ⦋d⦌.toTopHomeo hp
      rw [toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
        Homeomorph.apply_symm_apply] at h
      exact h
    have hnsurj : ¬ Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom := x.property
    simp only [Function.Surjective, not_forall, not_exists] at hnsurj
    obtain ⟨j, hj⟩ := hnsurj
    refine ⟨j, ?_⟩
    rw [← hw, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun hk ↦ absurd hk.symm (hj k)
  · rintro ⟨j, hj⟩
    obtain _ | d := d
    · have h1 : w.weights j = 1 := by
        have ht := w.total_of_fintype
        rw [Fin.sum_univ_one] at ht
        have hj0 : j = 0 := Fin.ext (by have : j.val < 1 := j.isLt; omega)
        rwa [hj0]
      linarith
    have hsupp : Set.BijOn j.succAbove (j.succAbove ⁻¹' ↑w.weights.support) ↑w.weights.support :=
      ⟨Set.mapsTo_preimage _ _, Fin.succAbove_right_injective.injOn, fun i hi ↦
        let ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ by simp [h, hj] at hi)
        ⟨k, by simpa [hk] using hi, hk⟩⟩
    let x : (∂Δ[d + 1] : SSet.{u}) _⦋d⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), fun hsurj ↦ by
        obtain ⟨k, hk⟩ := hsurj j
        exact Fin.succAbove_ne j k hk⟩
    refine ⟨toTopObjMk x (StdSimplex.comap w hsupp), ?_⟩
    apply ⦋d + 1⦌.toTopHomeo.injective
    rw [toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex, Homeomorph.apply_symm_apply]
    change StdSimplex.map j.succAbove (StdSimplex.comap w hsupp) = w
    exact StdSimplex.map_comap w hsupp

/-- The image of `|Λ[n + 1, i]|` in `StdSimplex ℝ (Fin (n + 2))` consists precisely of points
having a vanishing barycentric coordinate at some index `j ≠ i`. -/
lemma mem_range_toTopHomeo_comp_horn_ι_iff {n : ℕ} (i : Fin (n + 2))
    (w : StdSimplex ℝ (Fin (n + 2))) :
    ⦋n + 1⦌.toTopHomeo.symm w ∈ Set.range (toTop.map (horn.{u} (n + 1) i).ι) ↔
      ∃ j : Fin (n + 2), j ≠ i ∧ w.weights j = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨m, x, v, rfl⟩ := exists_toTopObjMk_eq p
    have hw : StdSimplex.map (stdSimplex.objEquiv x.val) v = w := by
      have h := congrArg ⦋n + 1⦌.toTopHomeo hp
      rw [toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
        Homeomorph.apply_symm_apply] at h
      exact h
    have hx := x.property
    rw [mem_horn_iff] at hx
    have hnot : ¬ ({i}ᶜ : Set (Fin (n +
        2))) ⊆ Set.range (stdSimplex.objEquiv x.val).toOrderHom := by
      intro hsub
      apply hx
      rw [Set.eq_univ_iff_forall]
      intro k
      by_cases hk : k = i
      · exact Or.inr hk
      · exact Or.inl (hsub hk)
    rw [Set.not_subset] at hnot
    obtain ⟨j, hji, hj⟩ := hnot
    refine ⟨j, hji, ?_⟩
    rw [← hw, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun hk ↦ absurd ⟨k, hk.symm⟩ hj
  · rintro ⟨j, hji, hj⟩
    have hsupp : Set.BijOn j.succAbove (j.succAbove ⁻¹' ↑w.weights.support) ↑w.weights.support :=
      ⟨Set.mapsTo_preimage _ _, Fin.succAbove_right_injective.injOn, fun k hk ↦
        let ⟨m, hm⟩ := Fin.exists_succAbove_eq (fun h ↦ by simp [h, hj] at hk)
        ⟨m, by simpa [hm] using hk, hm⟩⟩
    let x : (Λ[n + 1, i] : SSet.{u}) _⦋n⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), by
        rw [mem_horn_iff]
        intro huniv
        have hjmem : j ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.symm (SimplexCategory.δ j))) ∪ {i} := by
          rw [huniv]; trivial
        rcases hjmem with ⟨k, hk⟩ | rfl
        · exact Fin.succAbove_ne j k hk
        · exact hji rfl⟩
    refine ⟨toTopObjMk x (StdSimplex.comap w hsupp), ?_⟩
    apply ⦋n + 1⦌.toTopHomeo.injective
    rw [toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex, Homeomorph.apply_symm_apply]
    change StdSimplex.map j.succAbove (StdSimplex.comap w hsupp) = w
    exact StdSimplex.map_comap w hsupp

/-! ### 2. Barycenter and Radial Collar on `Δⁿ` -/

/-- The barycenter of `StdSimplex ℝ (Fin (n + 1))`, with all weights equal to `1 / (n + 1)`. -/
noncomputable def stdSimplexBarycenter (n : ℕ) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹)
  nonneg _ := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

@[simp]
lemma stdSimplexBarycenter_weights (n : ℕ) (k : Fin (n + 1)) :
    (stdSimplexBarycenter n).weights k = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  simp [stdSimplexBarycenter]

/-- The minimum barycentric coordinate of `w : StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def stdSimplexMinWeight {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ w.weights k)

lemma stdSimplexMinWeight_nonneg {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    0 ≤ stdSimplexMinWeight w :=
  (Finset.le_inf'_iff _ _).2 fun k _ ↦ w.weights_nonneg k

lemma stdSimplexMinWeight_le {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    stdSimplexMinWeight w ≤ w.weights k :=
  Finset.inf'_le _ (Finset.mem_univ k)

lemma exists_weights_eq_stdSimplexMinWeight {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ∃ k : Fin (n + 1), w.weights k = stdSimplexMinWeight w := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin (n + 1) ↦ w.weights k)
  exact ⟨k, hk.symm⟩

lemma stdSimplexMinWeight_eq_zero_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    stdSimplexMinWeight w = 0 ↔ ∃ k : Fin (n + 1), w.weights k = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_weights_eq_stdSimplexMinWeight w
    exact ⟨k, hk.trans h⟩
  · rintro ⟨k, hk⟩
    exact le_antisymm (hk ▸ stdSimplexMinWeight_le w k) (stdSimplexMinWeight_nonneg w)

lemma mul_stdSimplexMinWeight_le_one {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w ≤ 1 := by
  have hsum : ∑ _k : Fin (n + 1), stdSimplexMinWeight w ≤ ∑ k : Fin (n + 1), w.weights k :=
    Finset.sum_le_sum fun k _ ↦ stdSimplexMinWeight_le w k
  rw [w.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact hsum

lemma mul_stdSimplexMinWeight_eq_one_iff {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w = 1 ↔ w = stdSimplexBarycenter n := by
  constructor
  · intro h
    have hsum : ∑ k : Fin (n + 1), (w.weights k - stdSimplexMinWeight w) = 0 := by
      rw [Finset.sum_sub_distrib, w.total_of_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, h, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.2 (stdSimplexMinWeight_le w k)).1 hsum
    have hmin : stdSimplexMinWeight w = ((n + 1 : ℕ) : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right h
    apply StdSimplex.ext
    ext k
    have hk := sub_eq_zero.1 (hall k (Finset.mem_univ k))
    rw [hk, hmin, stdSimplexBarycenter_weights]
  · rintro rfl
    have hmin : stdSimplexMinWeight (stdSimplexBarycenter n) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      unfold stdSimplexMinWeight
      apply le_antisymm
      · have hle := Finset.inf'_le (f := fun k : Fin (n + 1) ↦ (stdSimplexBarycenter n).weights k)
          (Finset.mem_univ (0 : Fin (n + 1)))
        simpa only [stdSimplexBarycenter_weights] using hle
      · exact (Finset.le_inf'_iff _ _).2 fun k _ ↦ by simp
    rw [hmin]
    exact mul_inv_cancel₀ (by positivity)

/-- Continuity of the finite infimum of continuous real-valued functions. -/
private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        funext x
        exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_stdSimplexMinWeight (n : ℕ) :
    Continuous (stdSimplexMinWeight (n := n)) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty
    (fun k (w : StdSimplex ℝ (Fin (n + 1))) ↦ w.weights k)
    (fun k _ ↦ StdSimplex.continuous_weights_apply ℝ k)

/-- The radial projection of `w ≠ stdSimplexBarycenter n` onto the boundary of `Δⁿ`. -/
noncomputable def stdSimplexRadialProj {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (hw : w ≠ stdSimplexBarycenter n) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    (w.weights k - stdSimplexMinWeight w) / (1 - ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w)
  nonneg k := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hlt : ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w < 1 :=
      (mul_stdSimplexMinWeight_le_one w).lt_of_ne (mt (mul_stdSimplexMinWeight_eq_one_iff w).1 hw)
    exact div_nonneg (sub_nonneg.2 (stdSimplexMinWeight_le w k)) (sub_pos.2 hlt).le
  total := by
    have hlt : ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w < 1 :=
      (mul_stdSimplexMinWeight_le_one w).lt_of_ne (mt (mul_stdSimplexMinWeight_eq_one_iff w).1 hw)
    have hpos : 1 - ((n + 1 : ℕ) : ℝ) * stdSimplexMinWeight w ≠ 0 := (sub_pos.2 hlt).ne'
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div,
      Finset.sum_sub_distrib, w.total_of_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact div_self hpos

lemma stdSimplexRadialProj_mem_boundary {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (hw : w ≠ stdSimplexBarycenter n) :
    ∃ k : Fin (n + 1), (stdSimplexRadialProj w hw).weights k = 0 := by
  obtain ⟨k, hk⟩ := exists_weights_eq_stdSimplexMinWeight w
  exact ⟨k, by simp [stdSimplexRadialProj, hk]⟩

lemma stdSimplexRadialProj_of_boundary {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (hbd : ∃ k : Fin (n + 1), w.weights k = 0) (hw : w ≠ stdSimplexBarycenter n) :
    stdSimplexRadialProj w hw = w := by
  have hm : stdSimplexMinWeight w = 0 := (stdSimplexMinWeight_eq_zero_iff w).2 hbd
  apply StdSimplex.ext
  ext k
  simp [stdSimplexRadialProj, hm]

/-- Convex combination `(1 - t) • x + t • c_n` moving `x ∈ ∂Δⁿ` toward the barycenter `c_n`. -/
noncomputable def stdSimplexCollarPt {n : ℕ} (x : StdSimplex ℝ (Fin (n + 1)))
    (t : Set.Ico (0 : ℝ) 1) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    (1 - (t : ℝ)) * x.weights k + (t : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹
  nonneg k := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 t.property.2.le) (x.weights_nonneg k))
      (mul_nonneg t.property.1 (by positivity))
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma stdSimplexCollarPt_ne_barycenter {n : ℕ} {x : StdSimplex ℝ (Fin (n + 1))}
    (hx : ∃ k : Fin (n + 1), x.weights k = 0) (t : Set.Ico (0 : ℝ) 1) :
    stdSimplexCollarPt x t ≠ stdSimplexBarycenter n := by
  intro heq
  obtain ⟨k, hk⟩ := hx
  have h := congrArg (fun w : StdSimplex ℝ (Fin (n + 1)) ↦ w.weights k) heq
  simp only [stdSimplexCollarPt, Finsupp.equivFunOnFinite_symm_apply_apply, hk, mul_zero,
    zero_add, stdSimplexBarycenter_weights] at h
  have hpos : ((n + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
  have ht1 : (t : ℝ) = 1 := mul_right_cancel₀ hpos (h.trans (one_mul _).symm)
  exact t.property.2.ne ht1

/-- The radial collar homeomorphism `Δⁿ \ {barycenter n} ≃ₜ ∂Δⁿ × [0, 1)` for `n ≥ 1`. -/
noncomputable def stdSimplexComplBarycenterHomeo (n : ℕ) :
    ({w : StdSimplex ℝ (Fin (n + 2)) // w ≠ stdSimplexBarycenter (n + 1)} : Type) ≃ₜ
      {x : StdSimplex ℝ (Fin (n + 2)) // ∃ k, x.weights k = 0} × Set.Ico (0 : ℝ) 1 where
  toFun w :=
    (⟨stdSimplexRadialProj w.val w.property, stdSimplexRadialProj_mem_boundary w.val w.property⟩,
      ⟨((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val,
        mul_nonneg (by positivity) (stdSimplexMinWeight_nonneg w.val),
        (mul_stdSimplexMinWeight_le_one w.val).lt_of_ne
          (mt (mul_stdSimplexMinWeight_eq_one_iff w.val).1 w.property)⟩)
  invFun p := ⟨stdSimplexCollarPt p.1.val p.2, stdSimplexCollarPt_ne_barycenter p.1.property p.2⟩
  left_inv w := by
    apply Subtype.ext
    apply StdSimplex.ext
    ext k
    have hlt : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val < 1 :=
      (mul_stdSimplexMinWeight_le_one w.val).lt_of_ne
        (mt (mul_stdSimplexMinWeight_eq_one_iff w.val).1 w.property)
    have hne : 1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val ≠ 0 := (sub_pos.2 hlt).ne'
    have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    change (1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val) *
        ((w.val.weights k - stdSimplexMinWeight w.val) /
          (1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val)) +
        ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val * ((n + 2 : ℕ) : ℝ)⁻¹ = w.val.weights k
    rw [mul_div_cancel₀ _ hne, mul_assoc, mul_comm (stdSimplexMinWeight w.val), ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul, sub_add_cancel]
  right_inv p := by
    obtain ⟨⟨x, hx⟩, t⟩ := p
    have hmin : stdSimplexMinWeight (stdSimplexCollarPt x t) =
        (t : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ := by
      apply le_antisymm
      · obtain ⟨k, hk⟩ := hx
        have hle := stdSimplexMinWeight_le (stdSimplexCollarPt x t) k
        have hval : (stdSimplexCollarPt x t).weights k = (t : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ := by
          simp only [stdSimplexCollarPt, Finsupp.equivFunOnFinite_symm_apply_apply, hk, mul_zero,
            zero_add]
        exact hle.trans_eq hval
      · refine (Finset.le_inf'_iff _ _).2 fun k _ ↦ ?_
        change (t : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ ≤
          (1 - (t : ℝ)) * x.weights k + (t : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹
        linarith [mul_nonneg (sub_nonneg.2 t.property.2.le) (x.weights_nonneg k)]
    have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight (stdSimplexCollarPt x t) = t := by
      rw [hmin, ← mul_assoc, mul_comm ((n + 2 : ℕ) : ℝ), mul_assoc, mul_inv_cancel₀ hn, mul_one]
    refine Prod.ext (Subtype.ext (StdSimplex.ext ?_)) (Subtype.ext hmul)
    ext k
    have ht1 : 1 - (t : ℝ) ≠ 0 := (sub_pos.2 t.property.2).ne'
    change ((1 - (t : ℝ)) * x.weights k + (t : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ -
        stdSimplexMinWeight (stdSimplexCollarPt x t)) /
        (1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight (stdSimplexCollarPt x t)) = x.weights k
    rw [hmul, hmin, add_sub_cancel_right, mul_div_cancel_left₀ _ ht1]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff,
        continuous_pi_iff]
      intro k
      have hnum : Continuous fun w : {w : StdSimplex ℝ (Fin (n + 2)) //
          w ≠ stdSimplexBarycenter (n + 1)} ↦
          w.val.weights k - stdSimplexMinWeight w.val :=
        ((StdSimplex.continuous_weights_apply ℝ k).comp continuous_subtypeVal).sub
          ((continuous_stdSimplexMinWeight (n + 1)).comp continuous_subtypeVal)
      have hden : Continuous fun w : {w : StdSimplex ℝ (Fin (n + 2)) //
          w ≠ stdSimplexBarycenter (n + 1)} ↦
          1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val :=
        continuous_const.sub (continuous_const.mul
          ((continuous_stdSimplexMinWeight (n + 1)).comp continuous_subtypeVal))
      refine hnum.div hden fun w ↦ ?_
      have hlt : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val < 1 :=
        (mul_stdSimplexMinWeight_le_one w.val).lt_of_ne
          (mt (mul_stdSimplexMinWeight_eq_one_iff w.val).1 w.property)
      exact (sub_pos.2 hlt).ne'
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.mul
        ((continuous_stdSimplexMinWeight (n + 1)).comp continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff,
      continuous_pi_iff]
    intro k
    have hx : Continuous fun p : {x : StdSimplex ℝ (Fin (n + 2)) // ∃ k, x.weights k = 0} ×
        Set.Ico (0 : ℝ) 1 ↦ p.1.val.weights k :=
      (StdSimplex.continuous_weights_apply ℝ k).comp (continuous_subtypeVal.comp continuous_fst)
    have ht : Continuous fun p : {x : StdSimplex ℝ (Fin (n + 2)) // ∃ k, x.weights k = 0} ×
        Set.Ico (0 : ℝ) 1 ↦ (p.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)

/-- The realized boundary inclusion `|∂Δ[d].ι| : |∂Δ[d]| ⟶ |Δ[d]|` extends disjoint open sets. -/
theorem extendsDisjointOpens_toTop_boundary_ι (d : ℕ) :
    TauCeti.TopCat.extendsDisjointOpens (toTop.map (boundary.{u} d).ι) := by
  cases d with
  | zero =>
    rw [TauCeti.TopCat.extendsDisjointOpens_iff]
    intro U V _ _ _
    have hempty : IsEmpty |(∂Δ[0] : SSet.{u})| := by
      refine ⟨fun p ↦ ?_⟩
      obtain ⟨k, hk⟩ := (mem_range_toTopHomeo_comp_boundary_ι_iff
        (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p))).1 ⟨p, by simp⟩
      have h1 : (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p)).weights k = 1 := by
        have ht := (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p)).total_of_fintype
        rw [Fin.sum_univ_one] at ht
        have hk0 : k = 0 := Fin.eq_zero k
        rwa [hk0]
      linarith
    exact ⟨∅, ∅, isOpen_empty, isOpen_empty, Set.disjoint_empty _,
      Set.ext fun x ↦ hempty.elim x, Set.ext fun x ↦ hempty.elim x⟩
  | succ n =>
    let N : Set |(Δ[n + 1] : SSet.{u})| :=
      {z | ⦋n + 1⦌.toTopHomeo z ≠ stdSimplexBarycenter (n + 1)}
    have hN : IsOpen N :=
      isOpen_ne.preimage ⦋n + 1⦌.toTopHomeo.continuous
    let μ : |(∂Δ[n + 1] : SSet.{u})| → StdSimplex ℝ (Fin (n + 2)) :=
      ⦋n + 1⦌.toTopHomeo ∘ toTop.map (boundary.{u} (n + 1)).ι
    have hμ : IsInducing μ :=
      ⦋n + 1⦌.toTopHomeo.isEmbedding.isInducing.comp
        (isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} (n + 1))).isInducing
    classical
    let ρ : |(Δ[n + 1] : SSet.{u})| → StdSimplex ℝ (Fin (n + 2)) := fun z ↦
      if hz : ⦋n + 1⦌.toTopHomeo z ≠ stdSimplexBarycenter (n + 1) then
        stdSimplexRadialProj (⦋n + 1⦌.toTopHomeo z) hz
      else stdSimplexBarycenter (n + 1)
    have hρ_eq {z : |(Δ[n + 1] : SSet.{u})|} (hz : z ∈ N) :
        ρ z = stdSimplexRadialProj (⦋n + 1⦌.toTopHomeo z) hz := by
      simp only [ρ]
      exact dite_eq_left_of_eq_true (eq_true hz)
    have hρ : ContinuousOn ρ N := by
      have hcont : Continuous fun z : N ↦
          ((stdSimplexComplBarycenterHomeo n ⟨⦋n + 1⦌.toTopHomeo z.val, z.property⟩).1 :
            StdSimplex ℝ (Fin (n + 2))) :=
        continuous_subtypeVal.comp (continuous_fst.comp
          ((stdSimplexComplBarycenterHomeo n).continuous.comp
            (Continuous.subtype_mk
              (⦋n + 1⦌.toTopHomeo.continuous.comp continuous_subtypeVal) _)))
      rw [continuousOn_iff_continuous_domRestrict]
      convert hcont using 1
      funext ⟨z, hz⟩
      exact hρ_eq hz
    have hmN (x : |(∂Δ[n + 1] : SSet.{u})|) :
        toTop.map (boundary.{u} (n + 1)).ι x ∈ N := by
      intro heq
      obtain ⟨k, hk⟩ := (mem_range_toTopHomeo_comp_boundary_ι_iff
        (⦋n + 1⦌.toTopHomeo (toTop.map (boundary.{u} (n + 1)).ι x))).1 ⟨x, by simp⟩
      rw [heq, stdSimplexBarycenter_weights] at hk
      exact (inv_ne_zero (by positivity)) hk
    have hρN : Set.MapsTo ρ N (Set.range μ) := by
      intro z hz
      have hbd := stdSimplexRadialProj_mem_boundary (⦋n + 1⦌.toTopHomeo z) hz
      obtain ⟨x, hx⟩ := (mem_range_toTopHomeo_comp_boundary_ι_iff
        (stdSimplexRadialProj (⦋n + 1⦌.toTopHomeo z) hz)).2 hbd
      refine ⟨x, ?_⟩
      rw [hρ_eq hz]
      simp only [μ, Function.comp_apply, hx, Homeomorph.apply_symm_apply]
    have hρm (x : |(∂Δ[n + 1] : SSet.{u})|) :
        ρ (toTop.map (boundary.{u} (n + 1)).ι x) = μ x := by
      have hz := hmN x
      have hbd := (mem_range_toTopHomeo_comp_boundary_ι_iff
        (⦋n + 1⦌.toTopHomeo (toTop.map (boundary.{u} (n + 1)).ι x))).1 ⟨x, by simp⟩
      rw [hρ_eq hz]
      exact stdSimplexRadialProj_of_boundary _ hbd hz
    exact TauCeti.TopCat.extendsDisjointOpens_of_continuousOn _ hμ hN hρ hmN hρN hρm

/-! ### 3. Relative Cell Complex Structure of `|i|` and Hausdorffness of `|X|` -/

/-- Transport an `AttachCells` structure along a colimit-preserving functor `L`. -/
@[expose] noncomputable def mapAttachCells.{w, t, v₁, u₁, v₂, u₂}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (L : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{0, 0} L]
    {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a} {X₁ X₂ : C}
    {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f) :
    AttachCells.{w} (fun a ↦ L.map (g a)) (L.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (L.obj c.cofan₁.pt) (fun i ↦ L.map (c.cofan₁.inj i))
  cofan₂ := Cofan.mk (L.obj c.cofan₂.pt) (fun i ↦ L.map (c.cofan₂.inj i))
  isColimit₁ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₁
  isColimit₂ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₂
  m := L.map c.m
  hm i := by
    change L.map (c.cofan₁.inj i) ≫ L.map c.m = L.map (g (c.π i)) ≫ L.map (c.cofan₂.inj i)
    rw [← L.map_comp, ← L.map_comp, c.hm i]
  g₁ := L.map c.g₁
  g₂ := L.map c.g₂
  isPushout := c.isPushout.map L

/-- Transport an `ℕ`-indexed `RelativeCellComplex` along a colimit-preserving functor `L`. -/
@[expose] noncomputable def mapRelativeCellComplexNat.{w, t, v₁, u₁, v₂, u₂}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{0, 0} L]
    {α : ℕ → Type t} {A B : (n : ℕ) → α n → C}
    {basicCell : (n : ℕ) → (i : α n) → A n i ⟶ B n i} {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (J := ℕ) basicCell f) :
    RelativeCellComplex.{w} (J := ℕ) (fun n i ↦ L.map (basicCell n i)) (L.map f) where
  F := c.F ⋙ L
  isoBot := L.mapIso c.isoBot
  incl :=
    { app := fun n ↦ L.map (c.incl.app n)
      naturality := fun m n h ↦ by
        dsimp
        rw [Category.comp_id, ← L.map_comp]
        have := c.incl.naturality h
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
        rw [this] }
  isColimit :=
    IsColimit.ofIsoColimit (isColimitOfPreserves L c.isColimit)
      (Cocone.ext (Iso.refl _) fun n ↦ by simp)
  fac := by
    change L.map c.isoBot.inv ≫ L.map (c.incl.app ⊥) = L.map f
    rw [← L.map_comp, c.fac]
  attachCells n hn := mapAttachCells.{w} L (c.attachCells n hn)

/-- The geometric realization of a monomorphism of simplicial sets carries a relative cell complex
structure with basic cells `|∂Δ[n].ι|`. -/
@[expose] noncomputable def toTopRelativeCellComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    RelativeCellComplex.{u} (J := ℕ)
      (basicCell := fun (n : ℕ) (_ : Unit) ↦ toTop.map (boundary.{u} n).ι)
      (toTop.map i) :=
  mapRelativeCellComplexNat.{u} toTop (relativeCellComplexOfMono i)

lemma isClosedEmbedding_toTop_map_of_mono_aux {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    IsClosedEmbedding (toTop.map i) :=
  (toTopRelativeCellComplexOfMono i).isClosedEmbedding
    (fun s ↦ isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} s.j))

/-- Every stage inclusion `|X.skeleton n| ⟶ |X|` is a closed embedding. -/
theorem isClosedEmbedding_toTop_skeleton_ι (X : SSet.{u}) (n : ℕ) :
    IsClosedEmbedding (toTop.map (X.skeleton n).ι) :=
  isClosedEmbedding_toTop_map_of_mono_aux _

private lemma t2Space_toTop_obj_aux (X : SSet.{u}) : T2Space |X| := by
  have hEmpty : IsEmpty |(⊥ : X.Subcomplex)| := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨_, ⟨_, hx⟩, _, _⟩ := exists_toTopObjMk_eq p
    exact hx
  have hT2₀ : T2Space |(⊥ : X.Subcomplex)| := ⟨fun a _ _ ↦ hEmpty.elim a⟩
  have hT2B : ∀ (n : ℕ) (_ : Unit), T2Space |(Δ[n] : SSet.{u})| := fun n _ ↦
    ⦋n⦌.toTopHomeo.isEmbedding.t2Space
  have hRegB : ∀ (n : ℕ) (_ : Unit), RegularSpace |(Δ[n] : SSet.{u})| := fun n _ ↦
    ⦋n⦌.toTopHomeo.isEmbedding.isInducing.regularSpace
  exact @HomotopicalAlgebra.RelativeCellComplex.t2Space
    _ _ _ _ _ _ _ _ _ _ _ _
    (toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex)))
    hT2₀ hT2B hRegB
    (fun s ↦ extendsDisjointOpens_toTop_boundary_ι s.j)
    (fun s ↦ isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} s.j))

/-- The geometric realization of every simplicial set is Hausdorff. -/
instance t2Space_toTop_obj (X : SSet.{u}) : T2Space |X| :=
  t2Space_toTop_obj_aux X

/-! ### 4. Compact Subsets of `|X|` Lie in Finite Subcomplexes -/

/-- A subset of a single cell-attachment stage choosing at most one point per open cell is
closed. -/
private theorem isClosed_of_subset_range_cells {X : SSet.{u}} (n : ℕ)
    {A : Set ((toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))).attachCells
      n (not_isMax n)).ι}
    (x : A → (toTopRelativeCellComplexOfMono
      (Subcomplex.ι (⊥ : X.Subcomplex))).F.obj (n + 1))
    (hxO : ∀ i : A, x i ∈
      ((toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))).attachCells
        n (not_isMax n)).cell i.val ''
        (Set.range (toTop.map (boundary.{u} n).ι))ᶜ)
    (S : Set ((toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))).F.obj (n + 1)))
    (hS : S ⊆ Set.range x) : IsClosed S := by
  classical
  let c := toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))
  let a := c.attachCells n (not_isMax n)
  have hxout (i : A) : x i ∉ Set.range (c.F.map (homOfLE (Order.le_succ n))) :=
    a.compl_range_eq_iUnion_image_cell.symm.subset (Set.mem_iUnion_of_mem i.val (hxO i))
  have hbd (i : a.ι) (z : |(Δ[n] : SSet.{u})|)
      (hz : z ∈ Set.range (toTop.map (boundary.{u} n).ι)) :
      a.cell i z ∈ Set.range (c.F.map (homOfLE (Order.le_succ n))) := by
    obtain ⟨z, rfl⟩ := hz
    refine ⟨a.g₁ (a.cofan₁.inj i z), ?_⟩
    have h := congrArg (fun g ↦ g z) (a.hm i)
    have hw := ConcreteCategory.congr_hom a.isPushout.w (a.cofan₁.inj i z)
    simpa only [ConcreteCategory.comp_apply, AttachCells.cell_def] using hw.trans (congrArg a.g₂ h)
  have hpre (i : a.ι) : (a.cell i ⁻¹' S).Subsingleton := by
    intro z hz z' hz'
    obtain ⟨j, hj⟩ := hS hz
    obtain ⟨j', hj'⟩ := hS hz'
    have hzi : z ∈ (Set.range (toTop.map (boundary.{u} n).ι))ᶜ := fun h ↦
      hxout j (hj ▸ hbd i z h)
    have hz'i : z' ∈ (Set.range (toTop.map (boundary.{u} n).ι))ᶜ := fun h ↦
      hxout j' (hj' ▸ hbd i z' h)
    have hij : i = j.val := by
      by_contra h
      exact Set.disjoint_left.1 (a.disjoint_image_cell h) ⟨z, hzi, rfl⟩ (hj ▸ hxO j)
    have hij' : i = j'.val := by
      by_contra h
      exact Set.disjoint_left.1 (a.disjoint_image_cell h) ⟨z', hz'i, rfl⟩ (hj' ▸ hxO j')
    have hjj' : j = j' := Subtype.ext (hij.symm.trans hij')
    have heq : a.cell i z = a.cell i z' := hj.symm.trans (hjj' ▸ hj')
    have hzz' : (⟨z, hzi⟩ : ↥((Set.range (toTop.map (boundary.{u} n).ι))ᶜ)) = ⟨z', hz'i⟩ :=
      (a.isOpenEmbedding_domRestrict_cell
        (fun _ ↦ (isClosedEmbedding_toTop_map_subcomplex_stdSimplex
          (boundary.{u} n)).isClosed_range) i).injective heq
    exact congrArg Subtype.val hzz'
  refine (TauCeti.TopCat.isClosed_iff_of_isPushout a.isPushout S).2 ⟨?_, ?_⟩
  · have hempty : c.F.map (homOfLE (Order.le_succ n)) ⁻¹' S = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ by
        obtain ⟨i, hi⟩ := hS hz
        exact hxout i ⟨z, hi.symm⟩
    rw [hempty]
    exact isClosed_empty
  · refine (TopCat.isClosed_iff_of_isColimit _ a.isColimit₂ _).2 ?_
    rintro ⟨i⟩
    have : T1Space |(Δ[n] : SSet.{u})| := inferInstance
    exact (hpre i).finite.isClosed

/-- Every compact subset of `|X|` is contained in `Set.range (toTop.map A.ι)` for some finite
subcomplex `A : X.Subcomplex`. -/
theorem exists_fin_subcx_of_isCompact {X : SSet.{u}} {K : Set |X|} (hK : IsCompact K) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (toTop.map A.ι) := by
  classical
  let c := toTopRelativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))
  have hcemb (n : ℕ) : IsClosedEmbedding (c.incl.app n) :=
    c.isClosedEmbedding_incl_app
      (fun s ↦ isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} s.j)) n
  have hF (i j : ℕ) (hij : i ≤ j) : Function.Injective (c.F.map (homOfLE hij)) :=
    (c.isClosedEmbedding_map
      (fun s ↦ isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} s.j)) hij).injective
  have (n : ℕ) : T1Space (c.F.obj n) := inferInstanceAs (T1Space |(skeletonOfMono _ n : SSet.{u})|)
  obtain ⟨N, hKN⟩ := TauCeti.TopCat.exists_subset_range_ι_of_isCompact hF c.isColimit hK
  suffices hfin : ∀ (n : ℕ) (K' : Set |X|), IsCompact K' → K' ⊆ Set.range (c.incl.app n) →
      ∃ s : Finset X.N, K' ⊆ ⋃ τ ∈ s, Set.range (toTop.map (yonedaEquiv.symm τ.simplex)) by
    obtain ⟨s, hs⟩ := hfin N K hK hKN
    let A : X.Subcomplex := ⨆ τ ∈ s, Subcomplex.ofSimplex τ.simplex
    have hAfin : SSet.Finite A := by
      have : Finite s := Finset.finite_toSet s
      have hAeq : A = ⨆ τ : s, Subcomplex.ofSimplex τ.val.simplex := by
        simp [A, iSup_subtype]
      rw [hAeq, finite_iSup_iff]
      intro τ
      have hfin_r : SSet.Finite (Subcomplex.range (yonedaEquiv.symm τ.val.simplex)) := inferInstance
      rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply] at hfin_r
      exact hfin_r
    refine ⟨A, hAfin, hs.trans (Set.iUnion₂_subset fun τ hτ ↦ ?_)⟩
    have hle : Subcomplex.range (yonedaEquiv.symm τ.simplex) ≤ A := by
      rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
      exact le_iSup₂ (f := fun (τ : X.N) (_ : τ ∈ s) ↦ Subcomplex.ofSimplex τ.simplex) τ hτ
    have hfac : yonedaEquiv.symm τ.simplex =
        Subcomplex.lift (yonedaEquiv.symm τ.simplex) hle ≫ A.ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [hfac, Functor.map_comp, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  intro n
  induction n with
  | zero =>
    intro K' _ hK0
    refine ⟨∅, fun y hy ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hK0 hy
    have hz : IsEmpty |(skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) 0 : SSet.{u})| := by
      refine ⟨fun p ↦ ?_⟩
      obtain ⟨_, ⟨x, hx⟩, _, _⟩ := exists_toTopObjMk_eq p
      simp [skeletonOfMono] at hx
    exact hz.elim z
  | succ n ih =>
    intro K' hK' hKn
    let a := c.attachCells n (not_isMax n)
    let Kpre := c.incl.app (n + 1) ⁻¹' K'
    have hKpre : IsCompact Kpre := (hcemb (n + 1)).isCompact_preimage hK'
    let Iset : Set a.ι := Set.ofPred fun i : a.ι ↦
      (Kpre ∩ a.cell i '' (Set.range (toTop.map (boundary.{u} n).ι))ᶜ).Nonempty
    have hIfin : Iset.Finite := by
      choose x hx using fun i : Iset ↦ i.property
      have hxinj : Function.Injective x := fun i j hij ↦ by
        by_contra h
        exact (a.disjoint_image_cell (Subtype.val_injective.ne h)).ne_of_mem
          (hx i).2 (hx j).2 hij
      have hrange_fin : (Set.range x).Finite := by
        have hsubK : Set.range x ⊆ Kpre := by rintro _ ⟨i, rfl⟩; exact (hx i).1
        have hclosed (S : Set (c.F.obj (n + 1))) (hS : S ⊆ Set.range x) : IsClosed S :=
          isClosed_of_subset_range_cells n x (fun i ↦ (hx i).2) S hS
        have hcompT : IsCompact (Set.range x) :=
          hKpre.of_isClosed_subset (hclosed _ subset_rfl) hsubK
        let U : Iset → Set (c.F.obj (n + 1)) := fun i ↦ (Set.range x \ {x i})ᶜ
        have hUopen (i : Iset) : IsOpen (U i) :=
          (hclosed _ Set.sdiff_subset).isOpen_compl
        have hcov : Set.range x ⊆ ⋃ i : Iset, U i := by
          rintro _ ⟨i, rfl⟩
          exact Set.mem_iUnion.2 ⟨i, fun h ↦ h.2 rfl⟩
        obtain ⟨t, ht⟩ := hcompT.elim_finite_subcover U hUopen hcov
        refine (t.finite_toSet.image x).subset ?_
        rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj, hij⟩ := Set.mem_iUnion₂.1 (ht ⟨i, rfl⟩)
        have hxj : x i = x j := by
          by_contra hne
          exact hij ⟨⟨i, rfl⟩, hne⟩
        exact ⟨j, hj, hxj.symm⟩
      have : Finite Iset := (Set.finite_range_iff hxinj).1 hrange_fin
      exact Set.toFinite Iset
    have hK0 : IsCompact (K' ∩ Set.range (c.incl.app n)) :=
      hK'.inter_right (hcemb n).isClosed_range
    obtain ⟨s, hs⟩ := ih _ hK0 Set.inter_subset_right
    let toN (i : a.ι) : X.N := SSet.N.mk i.simplex i.nonDegenerate
    refine ⟨s ∪ hIfin.toFinset.image toN, fun y hy ↦ ?_⟩
    by_cases hyo : y ∈ Set.range (c.incl.app n)
    · exact (Set.iUnion₂_subset fun τ hτ ↦
        Set.subset_iUnion₂_of_subset τ (Finset.mem_union_left _ hτ) subset_rfl) (hs ⟨hy, hyo⟩)
    · obtain ⟨z, rfl⟩ := hKn hy
      have hz : z ∉ Set.range (c.F.map (homOfLE (Order.le_succ n))) := by
        rintro ⟨w, rfl⟩
        apply hyo
        exact ⟨w, (ConcreteCategory.congr_hom
          (c.incl.naturality (homOfLE (Order.le_succ n))) w).symm⟩
      obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.1 (a.compl_range_eq_iUnion_image_cell.subset hz)
      have hi : i ∈ hIfin.toFinset := hIfin.mem_toFinset.2 ⟨_, hy, ⟨w, hw, rfl⟩⟩
      refine Set.mem_iUnion₂_of_mem (i := toN i)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem toN hi)) ?_
      let i' : relativeCellComplexOfMono.Cell (Subcomplex.ι (⊥ : X.Subcomplex)) n := i
      change c.incl.app (n + 1) (a.cell i w) ∈ Set.range (toTop.map i'.map)
      refine ⟨w, ?_⟩
      have hcell : a.cell i ≫ c.incl.app (n + 1) = toTop.map i'.map := by
        change (toTop.map i'.ιSigmaStdSimplex ≫ toTop.map (relativeCellComplexOfMono.b _ n)) ≫
          toTop.map (Subcomplex.ι _) = toTop.map i'.map
        rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc,
          relativeCellComplexOfMono.Cell.ι_b_ι i']
      exact (ConcreteCategory.congr_hom hcell w).symm

/-! ### 5. Preimages of Subcomplexes and Fibers under `toTop` -/

/-- For any morphism `q : E ⟶ B` and subcomplex `A : B.Subcomplex`, the realized preimage
`|(A.preimage q).ι|` has range exactly `(toTop.map q) ⁻¹' Set.range (toTop.map A.ι)`. -/
theorem range_toTop_map_preimage_ι {E B : SSet.{u}} (q : E ⟶ B) (A : B.Subcomplex) :
    Set.range (toTop.map (A.preimage q).ι) =
      (toTop.map q) ⁻¹' Set.range (toTop.map A.ι) := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨toTop.map (A.fromPreimage q) p, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, Subcomplex.fromPreimage_ι]
  · intro hz
    obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk_eq z
    suffices hpos : ∀ (m : ℕ) (y : E _⦋m⦌) (v : StdSimplex ℝ (Fin (m + 1))),
        (∀ j, v.weights j ≠ 0) →
        toTop.map q (toTopObjMk y v) ∈ Set.range (toTop.map A.ι) →
        toTopObjMk y v ∈ Set.range (toTop.map (A.preimage q).ι) by
      have hred : ∀ (m : ℕ) (y : E _⦋m⦌) (v : StdSimplex ℝ (Fin (m + 1))),
          ∃ (r : ℕ) (y' : E _⦋r⦌) (v' : StdSimplex ℝ (Fin (r + 1))),
            (∀ j, v'.weights j ≠ 0) ∧ toTopObjMk y v = toTopObjMk y' v' := by
        intro m
        induction m with
        | zero =>
          intro y v
          refine ⟨0, y, v, fun j ↦ ?_, rfl⟩
          have ht := v.total_of_fintype
          rw [Fin.sum_univ_one] at ht
          have hj0 : j = 0 := Fin.ext (by have := j.isLt; omega)
          rw [hj0, ht]
          exact one_ne_zero
        | succ m ih =>
          intro y v
          by_cases h0 : ∃ j, v.weights j = 0
          · obtain ⟨j, hj⟩ := h0
            have hsupp : Set.BijOn j.succAbove (j.succAbove ⁻¹' ↑v.weights.support)
                ↑v.weights.support :=
              ⟨Set.mapsTo_preimage _ _, Fin.succAbove_right_injective.injOn, fun i hi ↦
                let ⟨k, hk⟩ := Fin.exists_succAbove_eq (fun h ↦ by simp [h, hj] at hi)
                ⟨k, by simpa [hk] using hi, hk⟩⟩
            obtain ⟨r, y', v', hv', heq⟩ :=
              ih (E.δ j y) (StdSimplex.comap v hsupp)
            refine ⟨r, y', v', hv', ?_⟩
            rw [← heq, SimplicialObject.δ, toTopObjMk_map]
            exact congrArg _ (StdSimplex.map_comap v hsupp).symm
          · push Not at h0
            exact ⟨m + 1, y, v, h0, rfl⟩
      obtain ⟨r, y', v', hv', heq⟩ := hred n x w
      rw [heq] at hz ⊢
      exact hpos r y' v' hv' hz
    intro m y v hv hqv
    obtain ⟨k, s, hs, b, hqb⟩ := B.exists_nonDegenerate (q.app _ y)
    have hbv : toTop.map q (toTopObjMk y v) = toTopObjMk b.val (StdSimplex.map s v) := by
      rw [toTop_map_toTopObjMk, hqb, toTopObjMk_map]
    have hpos_sv : ∀ j : Fin (k + 1), (StdSimplex.map s v).weights j ≠ 0 := by
      intro j
      have hsurj : Function.Surjective s.toOrderHom :=
        SimplexCategory.epi_iff_surjective.1 hs
      obtain ⟨i, hi⟩ := hsurj j
      have hge : v.weights i ≤ (StdSimplex.map s v).weights j := by
        rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        have hi_supp : i ∈ v.weights.support := Finsupp.mem_support_iff.2 (hv i)
        have hsing := Finset.single_le_sum (f := fun a ↦ (Finsupp.single (s a) (v.weights a)) j)
          (fun a _ ↦ by
            rw [Finsupp.single_apply]
            split_ifs
            · exact v.weights_nonneg a
            · exact le_rfl) hi_supp
        have hi' : (ConcreteCategory.hom s) i = j := hi
        have hterm : (Finsupp.single ((ConcreteCategory.hom s) i) (v.weights i)) j =
            v.weights i := by
          rw [Finsupp.single_apply, hi']
          simp only [↓reduceIte]
        simpa only [hterm] using hsing
      exact (lt_of_lt_of_le ((v.weights_nonneg i).lt_of_ne' (hv i)) hge).ne'
    have hbmem : b.val ∈ A.obj (op ⦋k⦌) := by
      by_contra hbnot
      have hbnot' : b.val ∉ Set.range (A.ι.app (op ⦋k⦌)) := by
        rintro ⟨⟨u, hu⟩, rfl⟩
        exact hbnot hu
      let c := toTopRelativeCellComplexOfMono A.ι
      let cell : relativeCellComplexOfMono.Cell A.ι k :=
        { simplex := b.val, nonDegenerate := b.property, notMem := hbnot' }
      have hdisj : Disjoint (Set.range (toTop.map A.ι))
          (((c.attachCells k (not_isMax k)).cell cell ≫ c.incl.app (k + 1)) ''
            (Set.range (toTop.map (boundary.{u} k).ι))ᶜ) := by
        have hrange0 : Set.range (toTop.map A.ι) = Set.range (c.incl.app 0) := by
          have hfac : toTop.map A.ι = c.isoBot.inv ≫ c.incl.app 0 := c.fac.symm
          conv_lhs => rw [hfac]
          rw [TopCat.coe_comp, Set.range_comp]
          have hsurj : Function.Surjective c.isoBot.inv := fun p ↦ ⟨c.isoBot.hom p, by simp⟩
          rw [hsurj.range_eq, Set.image_univ]
        have hsub : Set.range (c.incl.app 0) ⊆ Set.range (c.incl.app k) := by
          have hw := c.incl.naturality (homOfLE (Nat.zero_le k))
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hw
          rw [← hw, TopCat.coe_comp]
          exact Set.range_comp_subset_range _ _
        have hrangek : Set.range (c.incl.app k) =
            c.incl.app (Order.succ k) '' Set.range (c.F.map (homOfLE (Order.le_succ k))) := by
          have hw := c.incl.naturality (homOfLE (Order.le_succ k))
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hw
          rw [← hw, TopCat.coe_comp, Set.range_comp]
        rw [hrange0]
        refine Disjoint.mono_left hsub ?_
        rw [hrangek]
        change Disjoint (c.incl.app (Order.succ k) ''
            Set.range (c.F.map (homOfLE (Order.le_succ k))))
          ((c.incl.app (Order.succ k) ∘ (c.attachCells k (not_isMax k)).cell cell) ''
            (Set.range (toTop.map (boundary.{u} k).ι))ᶜ)
        rw [Set.image_comp,
          Set.disjoint_image_iff (c.isClosedEmbedding_incl_app
            (fun s ↦ isClosedEmbedding_toTop_map_subcomplex_stdSimplex (boundary.{u} s.j))
            (Order.succ k)).injective,
          ← Set.subset_compl_iff_disjoint_left,
          (c.attachCells k (not_isMax k)).compl_range_eq_iUnion_image_cell]
        exact Set.subset_iUnion_of_subset cell subset_rfl
      have hcell_eq : (c.attachCells k (not_isMax k)).cell cell ≫ c.incl.app (k + 1) =
          toTop.map (yonedaEquiv.symm b.val) := by
        change (toTop.map cell.ιSigmaStdSimplex ≫ toTop.map (relativeCellComplexOfMono.b A.ι k)) ≫
          toTop.map (Subcomplex.ι _) = toTop.map cell.map
        rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc,
          relativeCellComplexOfMono.Cell.ι_b_ι]
      have hint : ⦋k⦌.toTopHomeo.symm (StdSimplex.map s v) ∈
          (Set.range (toTop.map (boundary.{u} k).ι))ᶜ := by
        rw [Set.mem_compl_iff, mem_range_toTopHomeo_comp_boundary_ι_iff]
        rintro ⟨j, hj⟩
        exact hpos_sv j hj
      have hmem_open : toTopObjMk b.val (StdSimplex.map s v) ∈
          (((c.attachCells k (not_isMax k)).cell cell ≫ c.incl.app (k + 1)) ''
            (Set.range (toTop.map (boundary.{u} k).ι))ᶜ) := by
        refine ⟨⦋k⦌.toTopHomeo.symm (StdSimplex.map s v), hint, ?_⟩
        rw [hcell_eq, ← toTopObjMk_eq_toTop_map_toTopHomeo_symm]
      exact Set.disjoint_left.1 hdisj (hbv ▸ hqv) hmem_open
    have hymem : y ∈ (A.preimage q).obj (op ⦋m⦌) := by
      rw [Subcomplex.preimage_obj, Set.mem_preimage, hqb]
      exact A.map s.op hbmem
    exact ⟨toTopObjMk (⟨y, hymem⟩ : (A.preimage q : SSet.{u}) _⦋m⦌) v, by simp⟩

/-- The realization of a preimage subcomplex is a pullback in `TopCat`. -/
theorem isPullback_toTop_preimage {E B : SSet.{u}} (q : E ⟶ B) (A : B.Subcomplex) :
    IsPullback (toTop.map (A.preimage q).ι) (toTop.map (A.fromPreimage q))
      (toTop.map q) (toTop.map A.ι) :=
  TauCeti.TopCat.isPullback_of_isEmbedding_of_range_eq_preimage
    (isClosedEmbedding_toTop_map_of_mono_aux (A.preimage q).ι).isEmbedding
    (isClosedEmbedding_toTop_map_of_mono_aux A.ι).injective
    (by rw [← Functor.map_comp, ← Functor.map_comp, Subcomplex.fromPreimage_ι])
    (range_toTop_map_preimage_ι q A)

/-- The geometric realization of the simplicial fiber `SSet.fiber q b` is homeomorphic to the
topological fiber `(toTop.map q).fiber (toTopPoint b)`. -/
@[expose] noncomputable def toTopFiberHomeomorph {E B : SSet.{u}} (q : E ⟶ B) (b : B _⦋0⦌) :
    |(fiber q b : SSet.{u})| ≃ₜ (toTop.map q).fiber (toTopPoint b) := by
  have hsing : Set.range (toTop.map (Subcomplex.ofSimplex b).ι) = {toTopPoint b} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, ⟨u, hu⟩, w, rfl⟩ := exists_toTopObjMk_eq x
      rw [Subcomplex.mem_ofSimplex₀_obj_iff] at hu
      rw [Set.mem_singleton_iff, toTop_map_toTopObjMk]
      change toTopObjMk u w = toTopPoint b
      rw [hu, toTopObjMk_map, toTopPoint_eq_toTopObjMk b _]
    · rintro rfl
      exact ⟨toTopPoint ⟨b, Subcomplex.mem_ofSimplex_obj b⟩, by simp⟩
  have hrange : Set.range (toTop.map (fiber q b).ι) = (toTop.map q) ⁻¹' {toTopPoint b} := by
    have hfib : fiber q b = (Subcomplex.ofSimplex b).preimage q := by
      ext n x
      simp only [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage,
        Subcomplex.mem_ofSimplex₀_obj_iff]
    rw [hfib, range_toTop_map_preimage_ι, hsing]
  let e : |(fiber q b : SSet.{u})| ≃ₜ Set.range (toTop.map (fiber q b).ι) :=
    (isClosedEmbedding_toTop_map_of_mono_aux (fiber q b).ι).isEmbedding.toHomeomorph
  exact e.trans (Homeomorph.setCongr hrange)

@[simp]
lemma toTopFiberHomeomorph_apply_coe {E B : SSet.{u}} (q : E ⟶ B) (b : B _⦋0⦌)
    (x : |(fiber q b : SSet.{u})|) :
    (toTopFiberHomeomorph q b x : |E|) = toTop.map (fiber q b).ι x := rfl

@[simp]
lemma toTopFiberHomeomorph_toTopPoint {E B : SSet.{u}} (q : E ⟶ B) (b : B _⦋0⦌)
    (x : (fiber q b : SSet.{u}) _⦋0⦌) :
    (toTopFiberHomeomorph q b (toTopPoint x) : |E|) = toTopPoint x.val := by
  rw [toTopFiberHomeomorph_apply_coe, toTop_map_toTopPoint]
  rfl

end SSet
